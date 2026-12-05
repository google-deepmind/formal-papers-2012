/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Hassan
   Jolany, "p-adic interpolating function associated with modified Dirichlet's type of twisted
   q-euler numbers and polynomials with weight alpha", arXiv:1201.5490 (v1),
   https://arxiv.org/abs/1201.5490, DOI: https://doi.org/10.7153/jca-02-04. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1201_5490.PadicLFunction

import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Coset Distribution and Main $p$-adic Interpolation Theorem (`arxiv-1201.5490`, §4)

This module proves the general $M$-coset distribution identities, defines the second modified
twisted generalized Euler numbers $\widetilde{E}_{n,\chi_n}^{\ast(\alpha,w)}$, and proves the
repaired Main $p$-adic Interpolation Theorem at negative integers along with $F$-independence on
Washington's disc `washingtonDisc p K` (`arXiv:1201.5490v1`, Section 4, Eqs. (4.2)–(4.5) and
Theorem 10 at lines 1382–1405).

## Main declarations

* `Papers.arxiv_1201_5490.fermionicQIntegralXd_toPadicInt_eq`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerPoly_intCast_eq_distribution_of_dvd`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerSecondNumber`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerNumber_eq_distribution_of_dvd`
* `Papers.arxiv_1201_5490.sum_filter_dvd_eq_modifiedDirichletEulerSecondNumber`
* `Papers.arxiv_1201_5490.sum_filter_not_dvd_eq_sub_secondNumber`
* `Papers.arxiv_1201_5490.padicEulerLFunction_neg_natCast`
* `Papers.arxiv_1201_5490.padicEulerLFunctionNormalized_neg_natCast`
* `Papers.arxiv_1201_5490.padicEulerLFunctionNormalized_eq_of_dvd`

## Source correspondence

* Section 4, Eqs. (4.2)–(4.5) (lines 1314–1367):
  `modifiedDirichletEulerNumber_eq_distribution_of_dvd`,
  `sum_filter_dvd_eq_modifiedDirichletEulerSecondNumber`,
  `modifiedDirichletEulerSecondNumber`, `sum_filter_not_dvd_eq_sub_secondNumber`.
* Section 4, Theorem 10 (lines 1382–1405): `padicEulerLFunction_neg_natCast`,
  `padicEulerLFunctionNormalized_neg_natCast`, `padicEulerLFunctionNormalized_eq_of_dvd`.
-/

public section

open Filter Topology

namespace Papers.arxiv_1201_5490

private lemma norm_pow_sub_one_lt_one_local' {K : Type*} [NormedField K] [IsUltrametricDist K]
    {u : K} (hu : ‖u - 1‖ < 1) (m : ℕ) : ‖u ^ m - 1‖ < 1 := by
  simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hu m

private lemma norm_pow_sub_one_lt_one_of_one_sub_le_local' {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] {u : K} (hu : ‖1 - u‖ ≤ (p : ℝ)⁻¹)
    (m : ℕ) : ‖u ^ m - 1‖ < 1 :=
  norm_pow_sub_one_lt_one_local' (norm_sub_one_lt_one_of_one_sub_le hp2 hu) m

section CosetDistribution

private lemma sum_range_mul_split {G : Type*} [AddCommMonoid G] (g : ℕ → G) (k M : ℕ) :
    ∑ ξ ∈ Finset.range (k * M), g ξ =
      ∑ y ∈ Finset.range M, ∑ r ∈ Finset.range k, g (y + M * r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [Finset.sum_range_succ, mul_comm M k, add_comm y (k * M)]

private lemma sum_range_mul_split_left_local {G : Type*} [AddCommMonoid G] (g : ℕ → G)
    (d k : ℕ) :
    ∑ ξ ∈ Finset.range (d * k), g ξ =
      ∑ a₀ ∈ Finset.range d, ∑ b ∈ Finset.range k, g (a₀ + d * b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a₀ _ ↦ by rw [Finset.sum_range_succ, add_comm (d * k) a₀]

private lemma sum_range_neg_pow_odd_local {A : Type*} [CommRing A] (u : A) {k : ℕ}
    (hk : Odd k) : (1 + u) * ∑ r ∈ Finset.range k, (-u) ^ r = 1 + u ^ k := by
  rw [← show ∑ r ∈ Finset.range k, ((-u) ^ r - (-u) ^ (r + 1)) = 1 + u ^ k by
      rw [Finset.sum_range_sub' (fun r ↦ (-u) ^ r) k, pow_zero, hk.neg_pow, sub_neg_eq_add],
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_succ']; ring

/-- Projecting `fermionicQIntegralXd` along `Xd.toPadicInt` recovers `PadicInt.fermionicQIntegral`
for any odd modulus `k`. -/
theorem fermionicQIntegralXd_toPadicInt_eq {p k : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hk : Odd k) {K E : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [NormedAddCommGroup E] [NormedSpace K E]
    [IsUltrametricDist E] [CompleteSpace E] {u : K} (hu : ‖u - 1‖ < 1) (g : C(ℤ_[p], E)) :
    fermionicQIntegralXd p k hp2 hk u hu (g.comp ⟨Xd.toPadicInt, Xd.continuous_toPadicInt⟩) =
      PadicInt.fermionicQIntegral p hp2 u hu g := by
  let fXd : C(Xd p k, E) := g.comp ⟨Xd.toPadicInt, Xd.continuous_toPadicInt⟩
  refine sub_eq_zero.mp (tendsto_nhds_unique
    ((tendsto_fermionicQSumXd hp2 hk hu fXd).sub (PadicInt.tendsto_fermionicQSum hp2 hu g)) ?_)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδg⟩ := g.uniform_continuity (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := PadicInt.exists_pow_neg_lt p hδpos
  refine ⟨N₀, fun N hN ↦ ?_⟩
  set M := p ^ N
  have hoddM : Odd M := (hp.out.odd_of_ne_two hp2).pow
  have huM_ne : 1 + u ^ M ≠ 0 := by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hu M
  have hukM_ne : 1 + u ^ (k * M) ≠ 0 := by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hu ((k * M : ℕ) : ℤ)
  have hpref_norm : ‖(1 + u) / (1 + u ^ (k * M))‖ = 1 := by
    rw [norm_div, show ‖1 + u‖ = 1 by
        simpa only [zpow_one] using PadicInt.norm_one_add_zpow_eq_one hp2 hu 1,
      show ‖1 + u ^ (k * M)‖ = 1 by
        simpa only [zpow_natCast] using PadicInt.norm_one_add_zpow_eq_one hp2 hu ((k * M : ℕ) : ℤ),
      div_one]
  have hmain : ((1 + u) / (1 + u ^ (k * M))) • ∑ y ∈ Finset.range M,
      ∑ r ∈ Finset.range k, (-u) ^ (y + M * r) • g (y : ℤ_[p]) =
      PadicInt.fermionicQSum p u g N := by
    have hinner : ∑ y ∈ Finset.range M, ∑ r ∈ Finset.range k,
        (-u) ^ (y + M * r) • g (y : ℤ_[p]) =
        (∑ r ∈ Finset.range k, (-(u ^ M)) ^ r) •
          ∑ y ∈ Finset.range M, (-u) ^ y • g (y : ℤ_[p]) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_add, pow_mul, hoddM.neg_pow, mul_comm ((-u) ^ y), smul_smul]
    have hcoeff : ((1 + u) / (1 + u ^ (k * M))) * ∑ r ∈ Finset.range k, (-(u ^ M)) ^ r =
        (1 + u) / (1 + u ^ M) := by
      rw [show ∑ r ∈ Finset.range k, (-(u ^ M)) ^ r = (1 + u ^ (k * M)) / (1 + u ^ M) from
          (eq_div_iff huM_ne).mpr (by
            rw [mul_comm, sum_range_neg_pow_odd_local (u ^ M) hk, ← pow_mul, mul_comm M k]),
        div_mul_div_cancel₀ hukM_ne]
    rw [hinner, smul_smul, hcoeff, PadicInt.fermionicQSum_def]
  have hdiff : fermionicQSumXd p k hk.pos.ne' u fXd N - PadicInt.fermionicQSum p u g N =
      ((1 + u) / (1 + u ^ (k * M))) • ∑ y ∈ Finset.range M, ∑ r ∈ Finset.range k,
        (-u) ^ (y + M * r) • (g ((y + M * r : ℕ) : ℤ_[p]) - g (y : ℤ_[p])) := by
    rw [fermionicQSumXd_def, sum_range_mul_split _ k M, ← hmain, ← smul_sub,
      ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [fXd, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Xd.toPadicInt_ofNat]
    rw [smul_sub]
  rw [dist_zero_right, hdiff, norm_smul, hpref_norm, one_mul]
  refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun y _ ↦
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun r _ ↦ ?_).trans_lt
      (half_lt_self hε)
  rw [norm_smul, norm_pow, norm_neg, PadicInt.norm_eq_one_of_norm_sub_one_lt_one hu, one_pow,
    one_mul, ← dist_eq_norm]
  refine (hδg ?_).le
  rw [dist_eq_norm, show ((y + M * r : ℕ) : ℤ_[p]) - (y : ℤ_[p]) = (p : ℤ_[p]) ^ N * (r : ℤ_[p])
      by push_cast [M]; ring, norm_mul, PadicInt.norm_p_pow]
  exact ((mul_le_of_le_one_right (zpow_nonneg (by positivity) _) (PadicInt.norm_le_one _)).trans
    (zpow_le_zpow_right₀ ((mod_cast hp.out.one_lt : (1 : ℝ) < p).le) (by omega))).trans_lt hN₀

private lemma fermionicQIntegral_eq_sum_coset {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : Odd k)
    {K E : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E]
    {u : K} (hu : ‖u - 1‖ < 1) (g : C(ℤ_[p], E)) :
    PadicInt.fermionicQIntegral p hp2 u hu g =
      ((1 + u) / (1 + u ^ k)) • ∑ b ∈ Finset.range k, (-u) ^ b •
        PadicInt.fermionicQIntegral p hp2 (u ^ k) (norm_pow_sub_one_lt_one_local' hu k)
          ((g.comp ⟨Xd.toPadicInt, Xd.continuous_toPadicInt⟩).comp
            (Xd.cosetMap p k hk.pos.ne' b)) := by
  rw [← fermionicQIntegralXd_toPadicInt_eq hp2 hk hu g,
    fermionicQIntegralXd_eq_sum_fermionicQIntegral]

private lemma qInt_neg_mul {A : Type*} [CommRing A] {d k : ℕ} (hd : Odd d) (q : A) :
    QAnalogue.qInt (-q) (d * k) = QAnalogue.qInt (-q) d * QAnalogue.qInt (-(q ^ d)) k := by
  rw [QAnalogue.qInt_mul, hd.neg_pow]

private lemma one_add_mul_qInt_neg_local {M : ℕ} (hM : Odd M) {A : Type*} [CommRing A] (q : A) :
    (1 + q) * QAnalogue.qInt (-q) M = 1 + q ^ M := by
  have hmul := QAnalogue.one_sub_mul_qInt (-q) M
  rwa [sub_neg_eq_add, hM.neg_pow, sub_neg_eq_add] at hmul

private lemma qInt_neg_ne_zero_local {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {M : ℕ} (hM : Odd M)
    {q : K} (hq : ‖q - 1‖ < 1) : QAnalogue.qInt (-q) M ≠ 0 := by
  have hqM : 1 + q ^ M ≠ 0 := by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hq M
  exact right_ne_zero_of_mul (one_add_mul_qInt_neg_local hM q ▸ hqM)

private lemma padicQPow_natCast_mul_left_local {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {u : K} (hu : ‖u - 1‖ < 1) (M : ℕ)
    {huM : ‖u ^ M - 1‖ < 1} (x : ℤ_[p]) :
    PadicInt.padicQPow p u hu ((M : ℤ_[p]) * x) = PadicInt.padicQPow p (u ^ M) huM x := by
  rw [← Int.cast_natCast M, ← PadicInt.padicQPow_zpow_left hu (M : ℤ)
    (hm := by simpa only [zpow_natCast] using huM)]
  simp only [zpow_natCast]

/-- General `M`-coset distribution formula for any odd modulus `M`, any divisor `d ∣ M`, and
any `χ : DirichletCharacter K d` (without changing level):
`[M]_{-q} * modifiedDirichletEulerPoly ... χ ... n (m : ℤ_[p]) =`
`[M]_{q_α}^n * ∑ a < M, (-1)^a * w^a * χ(a) * E_{n, q^M}^{(α, w^M)}((m + a) / M)`. -/
theorem modifiedDirichletEulerPoly_intCast_eq_distribution_of_dvd {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [CompleteSpace K] {d M : ℕ} (hM : Odd M) (hdM : d ∣ M) (χ : DirichletCharacter K d)
    (q q_α w : K) (hq : ‖q - 1‖ < 1) (hq_α : ‖1 - q_α‖ < Padic.expRadius p)
    (hw : ‖w - 1‖ < 1) (n : ℕ) (m : ℤ) :
    QAnalogue.qInt (-q) M *
        modifiedDirichletEulerPoly p hp2 (hM.of_dvd_nat hdM) χ q q_α w hq
          (norm_sub_one_lt_one_of_expRadius hq_α) hw n (m : ℤ_[p]) =
      QAnalogue.qInt q_α M ^ n * ∑ a ∈ (Finset.range M).attach,
        (-1 : K) ^ a.1 * w ^ a.1 * χ a.1 *
          modifiedEulerPolyRat p hp2 (q ^ M) (q_α ^ M) (w ^ M)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq M)
            (Padic.norm_one_sub_pow_lt_expRadius hq_α M)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw M)
            n ((m + a.1 : ℚ) / M)
            (norm_ratCast_add_div_mul_pow_lt hq_α m a.1 hM.pos.ne' dvd_rfl) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨k, hk_eq⟩ := hdM
  have hd : Odd d := hM.of_dvd_nat ⟨k, hk_eq⟩
  have hk : Odd k := hM.of_dvd_nat ⟨d, by rw [hk_eq, mul_comm]⟩
  have hq_α1 := norm_sub_one_lt_one_of_expRadius hq_α
  have hqd := norm_pow_sub_one_lt_one_local' hq d
  have hqdk := norm_pow_sub_one_lt_one_local' hqd k
  have hqM := norm_pow_sub_one_lt_one_local' hq M
  have hq_αM := Padic.norm_one_sub_pow_lt_expRadius hq_α M
  have hwM := norm_pow_sub_one_lt_one_local' hw M
  have hq0 : q ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hq
  have hqM_ne : 1 + q ^ M ≠ 0 := by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hq M
  have hqd_ne : 1 + q ^ d ≠ 0 := by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hq d
  have hM0 : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM.pos.ne'
  have hqdk_eq : (q ^ d) ^ k = q ^ M := by rw [← pow_mul, ← hk_eq]
  let fXd : C(Xd p d, K) :=
    ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ ξ.toZMod *
        PadicInt.padicQPow p w hw ξ.toPadicInt *
        PadicInt.padicQBracket p q_α hq_α1 ((m : ℤ_[p]) + ξ.toPadicInt) ^ n, by fun_prop⟩
  let term (a : ℕ) : K :=
    modifiedEulerPolyRat p hp2 (q ^ M) (q_α ^ M) (w ^ M) hqM hq_αM hwM n ((m + a : ℚ) / M)
      (norm_ratCast_add_div_mul_pow_lt hq_α m a hM.pos.ne' dvd_rfl)
  rw [modifiedDirichletEulerPoly_def, fermionicQIntegralXd_eq_sum_fermionicQIntegral hp2 hd hq fXd]
  have hcoset : ∀ a₀ ∈ Finset.range d,
      (-q) ^ a₀ * PadicInt.fermionicQIntegral p hp2 (q ^ d) hqd
          (fXd.comp (Xd.cosetMap p d hd.pos.ne' a₀)) =
        ((1 + q ^ d) / (1 + q ^ M)) * ∑ b ∈ Finset.range k,
          ((-1 : K) ^ (a₀ + d * b) * w ^ (a₀ + d * b) * χ ↑(a₀ + d * b) *
            QAnalogue.qInt q_α M ^ n) * term (a₀ + d * b) := by
    intro a₀ _
    rw [fermionicQIntegral_eq_sum_coset hp2 hk hqd, smul_eq_mul,
      show (1 + q ^ d) / (1 + (q ^ d) ^ k) = (1 + q ^ d) / (1 + q ^ M) by rw [hqdk_eq],
      mul_left_comm ((-q) ^ a₀)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    set a : ℕ := a₀ + d * b
    have hc_qbr : Continuous fun η : ℤ_[p] ↦ Padic.qBracket (q_α ^ M)
        ((((m + a : ℚ) / M : ℚ) : K) + algebraMap ℚ_[p] K (η : ℚ_[p])) := by
      simpa only [one_mul] using (Padic.contDiffOne_qBracket_affine (p := p) (K := K) hq_αM
        (norm_ratCast_add_div_mul_pow_lt hq_α m a hM.pos.ne' dvd_rfl) norm_one.le).continuous
    let g_a : C(ℤ_[p], K) :=
      ⟨fun η ↦ PadicInt.padicQPow p (q ^ M) hqM (-η) * PadicInt.padicQPow p (w ^ M) hwM η *
          Padic.qBracket (q_α ^ M)
            ((((m + a : ℚ) / M : ℚ) : K) + algebraMap ℚ_[p] K (η : ℚ_[p])) ^ n,
        ((PadicInt.padicQPow p (q ^ M) hqM).continuous.comp continuous_neg |>.mul
          (PadicInt.padicQPow p (w ^ M) hwM).continuous).mul (hc_qbr.pow n)⟩
    have hfn : ((fXd.comp (Xd.cosetMap p d hd.pos.ne' a₀)).comp
          ⟨Xd.toPadicInt, Xd.continuous_toPadicInt⟩).comp (Xd.cosetMap p k hk.pos.ne' b) =
        (q⁻¹ ^ a * w ^ a * χ a * QAnalogue.qInt q_α M ^ n) • g_a := by
      ext η
      simp only [fXd, g_a, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Xd.cosetMap_apply,
        Xd.toZMod_coset, Xd.toPadicInt_coset, ContinuousMap.smul_apply, smul_eq_mul]
      have hpad : (a₀ : ℤ_[p]) + (d : ℤ_[p]) * ((b : ℤ_[p]) + (k : ℤ_[p]) * η) =
          (a : ℤ_[p]) + (M : ℤ_[p]) * η := by dsimp only [a]; rw [hk_eq]; push_cast; ring
      have hχa : χ (a₀ : ZMod d) = χ (a : ZMod d) := by congr 1; dsimp only [a]; push_cast; simp
      have hqp : PadicInt.padicQPow p q hq (-((a : ℤ_[p]) + (M : ℤ_[p]) * η)) =
          q⁻¹ ^ a * PadicInt.padicQPow p (q ^ M) hqM (-η) := by
        rw [neg_add, PadicInt.padicQPow_add, PadicInt.padicQPow_neg, PadicInt.padicQPow_natCast,
          inv_pow, ← mul_neg, padicQPow_natCast_mul_left_local hq M (-η)]
      have hwp : PadicInt.padicQPow p w hw ((a : ℤ_[p]) + (M : ℤ_[p]) * η) =
          w ^ a * PadicInt.padicQPow p (w ^ M) hwM η := by
        rw [PadicInt.padicQPow_add, PadicInt.padicQPow_natCast,
          padicQPow_natCast_mul_left_local hw M η]
      have hbr :
          PadicInt.padicQBracket p q_α hq_α1 ((m : ℤ_[p]) + ((a : ℤ_[p]) + (M : ℤ_[p]) * η)) =
          QAnalogue.qInt q_α M * Padic.qBracket (q_α ^ M)
            ((((m + a : ℚ) / M : ℚ) : K) + algebraMap ℚ_[p] K (η : ℚ_[p])) := by
        rw [← Padic.qBracket_eq_padicQBracket hq_α, show algebraMap ℚ_[p] K
            (((m : ℤ_[p]) + ((a : ℤ_[p]) + (M : ℤ_[p]) * η) : ℤ_[p]) : ℚ_[p]) =
            (M : K) * ((((m + a : ℚ) / M : ℚ) : K) + algebraMap ℚ_[p] K (η : ℚ_[p])) from by
            simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_intCast,
              PadicInt.coe_natCast, map_add, map_mul, map_intCast, map_natCast, Rat.cast_div,
              Rat.cast_add, Rat.cast_intCast, Rat.cast_natCast]; field_simp [hM0]; ring,
          Padic.qBracket_natCast_mul hq_α M]
      rw [hpad, hχa, hqp, hwp, hbr, mul_pow]; ring
    have hint_eq : PadicInt.fermionicQIntegral p hp2 ((q ^ d) ^ k) hqdk
          (((fXd.comp (Xd.cosetMap p d hd.pos.ne' a₀)).comp
            ⟨Xd.toPadicInt, Xd.continuous_toPadicInt⟩).comp (Xd.cosetMap p k hk.pos.ne' b)) =
        (q⁻¹ ^ a * w ^ a * χ a * QAnalogue.qInt q_α M ^ n) * term a := by
      rw [hfn, map_smul, smul_eq_mul]; congr 1
      have hcongr_sum : PadicInt.fermionicQIntegral p hp2 ((q ^ d) ^ k) hqdk g_a =
          PadicInt.fermionicQIntegral p hp2 (q ^ M) hqM g_a :=
        tendsto_nhds_unique (PadicInt.tendsto_fermionicQSum hp2 hqdk g_a)
          (by simpa only [hqdk_eq] using PadicInt.tendsto_fermionicQSum hp2 hqM g_a)
      rw [hcongr_sum]
      exact (modifiedEulerPolyRat_def hp2 (q ^ M) (q_α ^ M) (w ^ M) hqM hq_αM hwM n
        ((m + a : ℚ) / M) _).symm
    rw [smul_eq_mul, hint_eq]
    have hpow_neg : (-q) ^ a₀ * (-(q ^ d)) ^ b = (-1 : K) ^ a * q ^ a := by
      dsimp only [a]
      rw [neg_eq_neg_one_mul q, neg_eq_neg_one_mul (q ^ d), mul_pow, mul_pow,
        pow_add, pow_add, pow_mul (-1 : K) d b, hd.neg_one_pow, ← pow_mul q d b]
      ring
    calc (-q) ^ a₀ * ((-(q ^ d)) ^ b *
          ((q⁻¹ ^ a * w ^ a * χ a * QAnalogue.qInt q_α M ^ n) * term a))
        = ((-q) ^ a₀ * (-(q ^ d)) ^ b) * q⁻¹ ^ a *
            (w ^ a * χ a * QAnalogue.qInt q_α M ^ n * term a) := by ring
      _ = ((-1 : K) ^ a * (q ^ a * (q ^ a)⁻¹)) *
            (w ^ a * χ a * QAnalogue.qInt q_α M ^ n * term a) := by
          rw [hpow_neg, inv_pow]; ring
      _ = ((-1 : K) ^ a * w ^ a * χ a * QAnalogue.qInt q_α M ^ n) * term a := by
          rw [mul_inv_cancel₀ (pow_ne_zero a hq0), mul_one]; ring
  simp only [smul_eq_mul]
  rw [Finset.sum_congr rfl hcoset, ← Finset.mul_sum,
    ← sum_range_mul_split_left_local
      (fun a ↦ ((-1 : K) ^ a * w ^ a * χ a * QAnalogue.qInt q_α M ^ n) * term a) d k,
    ← hk_eq]
  have hfactor : ∑ a ∈ Finset.range M,
      ((-1 : K) ^ a * w ^ a * χ a * QAnalogue.qInt q_α M ^ n) * term a =
      QAnalogue.qInt q_α M ^ n * ∑ a ∈ Finset.range M, (-1 : K) ^ a * w ^ a * χ a * term a := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hfactor, ← Finset.sum_attach (Finset.range M)]
  set S : K := ∑ a ∈ (Finset.range M).attach, (-1 : K) ^ a.1 * w ^ a.1 * χ a.1 * term a.1
  calc QAnalogue.qInt (-q) M * (((1 + q) / (1 + q ^ d)) * (((1 + q ^ d) / (1 + q ^ M)) *
        (QAnalogue.qInt q_α M ^ n * S)))
      = (((1 + q) * QAnalogue.qInt (-q) M) / (1 + q ^ M)) * ((1 + q ^ d) / (1 + q ^ d)) *
          (QAnalogue.qInt q_α M ^ n * S) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
    _ = QAnalogue.qInt q_α M ^ n * S := by
        rw [one_add_mul_qInt_neg_local hM q, div_self hqM_ne, div_self hqd_ne, one_mul, one_mul]

/-- The second modified twisted generalized Euler numbers attached to `χ` (repaired Eq. (4.4)):
$$\widetilde{E}_{n,\chi_n}^{\ast(\alpha,w)} = [F/p]_{q_\alpha}^n \sum_{\eta=0}^{F/p - 1}
  (-1)^\eta (w^p)^\eta \chi_n(\eta)
  \boldsymbol{E}_{n, q^F}^{(\alpha, w^F)}\!\left(\frac{\eta}{F/p}\right).$$ -/
noncomputable def modifiedDirichletEulerSecondNumber (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {f : ℕ} (χ : DirichletCharacter K f) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ < Padic.expRadius p) (hw : ‖w - 1‖ < 1) {F : ℕ} (hpF : p ∣ F)
    (n : ℕ) : K :=
  QAnalogue.qInt q_α (F / p) ^ n * ∑ η ∈ (Finset.range (F / p)).attach,
    (-1 : K) ^ η.1 * (w ^ p) ^ η.1 * twistedPrimitiveChar p χ n η.1 *
      modifiedEulerPolyRat p hp2 (q ^ F) (q_α ^ F) (w ^ F)
        (norm_pow_sub_one_lt_one_local' hq F) (Padic.norm_one_sub_pow_lt_expRadius hq_α F)
        (norm_pow_sub_one_lt_one_local' hw F) n ((η.1 : ℚ) / ((F / p : ℕ) : ℚ))
        (norm_ratCast_div_mul_pow_lt hq_α η.1
          (Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_range.mp η.2)).ne'
          (Nat.div_dvd_of_dvd hpF))

/-- Definitional unfolding of `modifiedDirichletEulerSecondNumber`. -/
theorem modifiedDirichletEulerSecondNumber_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {f : ℕ} (χ : DirichletCharacter K f) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ < Padic.expRadius p) (hw : ‖w - 1‖ < 1) {F : ℕ} (hpF : p ∣ F)
    (n : ℕ) :
    modifiedDirichletEulerSecondNumber p hp2 χ q q_α w hq hq_α hw hpF n =
      QAnalogue.qInt q_α (F / p) ^ n * ∑ η ∈ (Finset.range (F / p)).attach,
        (-1 : K) ^ η.1 * (w ^ p) ^ η.1 * twistedPrimitiveChar p χ n η.1 *
          modifiedEulerPolyRat p hp2 (q ^ F) (q_α ^ F) (w ^ F)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq F)
            (Padic.norm_one_sub_pow_lt_expRadius hq_α F)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw F)
            n ((η.1 : ℚ) / ((F / p : ℕ) : ℚ))
            (norm_ratCast_div_mul_pow_lt hq_α η.1
              (Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_range.mp η.2)).ne'
              (Nat.div_dvd_of_dvd hpF)) := by
  rfl

/-- Repaired Eq. (4.2): for odd `F` with `f ∣ F` and `p ∣ F`,
`[F]_{-q} * E~_{n,q}^{(α,w)}(χ_n) =`
`[F]_{q_α}^n ∑_{a < F} (-1)^a w^a χ_n(a) E_{n,q^F}^{(α,w^F)}(a/F)`. -/
theorem modifiedDirichletEulerNumber_eq_distribution_of_dvd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {f : ℕ} (hf : Odd f) (χ : DirichletCharacter K f) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ < Padic.expRadius p) (hw : ‖w - 1‖ < 1) {F : ℕ} (hF_odd : Odd F)
    (hfF : f ∣ F) (hpF : p ∣ F) (n : ℕ) :
    QAnalogue.qInt (-q) F *
        modifiedDirichletEulerNumber p hp2 (odd_twistedConductor hp2 hf χ n)
          (twistedPrimitiveChar p χ n) q q_α w hq
          (norm_sub_one_lt_one_of_expRadius hq_α) hw n =
      QAnalogue.qInt q_α F ^ n * ∑ a ∈ (Finset.range F).attach,
        (-1 : K) ^ a.1 * w ^ a.1 * twistedPrimitiveChar p χ n a.1 *
          modifiedEulerPolyRat p hp2 (q ^ F) (q_α ^ F) (w ^ F)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq F)
            (Padic.norm_one_sub_pow_lt_expRadius hq_α F)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw F)
            n ((a.1 : ℚ) / F)
            (norm_ratCast_div_mul_pow_lt hq_α a.1 hF_odd.pos.ne' dvd_rfl) := by
  simpa only [modifiedDirichletEulerNumber_def, Int.cast_zero, zero_add] using
    modifiedDirichletEulerPoly_intCast_eq_distribution_of_dvd hp2 hF_odd
      (twistedConductor_dvd χ n hfF hpF) (twistedPrimitiveChar p χ n) q q_α w hq hq_α hw n 0

private lemma qInt_eq_inv_qBracket_mul_qInt_div {p : ℕ} [hp : Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {q_α : K} (hq_α : ‖1 - q_α‖ < Padic.expRadius p) {F : ℕ} (hpF : p ∣ F) :
    Padic.qBracket (q_α ^ F) ((p : K)⁻¹) ≠ 0 ∧
      QAnalogue.qInt q_α F =
        (Padic.qBracket (q_α ^ F) ((p : K)⁻¹))⁻¹ * QAnalogue.qInt q_α (F / p) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hF_eq : F = p * (F / p) := (Nat.mul_div_cancel' hpF).symm
  have hrad_F := Padic.norm_one_sub_pow_lt_expRadius hq_α F
  have hpinv_mul : ‖(p : K)⁻¹‖ * ‖1 - q_α ^ F‖ < Padic.expRadius p := by
    rw [Padic.norm_one_sub_pow_eq hq_α F, norm_inv]
    conv_lhs => rw [hF_eq, Nat.cast_mul, norm_mul]
    rw [show ‖(p : K)‖⁻¹ * (‖(p : K)‖ * ‖((F / p : ℕ) : K)‖ * ‖1 - q_α‖) =
        (‖(p : K)‖⁻¹ * ‖(p : K)‖) * (‖((F / p : ℕ) : K)‖ * ‖1 - q_α‖) by ring,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0), one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K (F / p))).trans_lt hq_α
  have hqbr_ne : Padic.qBracket (q_α ^ F) ((p : K)⁻¹) ≠ 0 := by
    rw [← norm_ne_zero_iff, Padic.norm_qBracket_eq hrad_F hpinv_mul, norm_inv]
    exact inv_ne_zero (norm_ne_zero_iff.mpr hp0)
  refine ⟨hqbr_ne, ?_⟩
  have harg : ((F / p : ℕ) : K) = (F : K) * (p : K)⁻¹ := by
    conv_rhs => rw [hF_eq, Nat.cast_mul]
    rw [mul_comm (p : K), mul_assoc, mul_inv_cancel₀ hp0, mul_one]
  rw [← Padic.qBracket_natCast hq_α (F / p), harg, Padic.qBracket_natCast_mul hq_α F]
  field_simp [hqbr_ne]

/-- Repaired Eq. (4.3): the `p ∣ a` subsum of the `F`-coset expansion equals
`([p⁻¹]_{q_α^F})⁻¹ ^ n * χ_n(p) * \widetilde{E}_{n, χ_n}^{*(α, w)}`. -/
theorem sum_filter_dvd_eq_modifiedDirichletEulerSecondNumber {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [CompleteSpace K] {f : ℕ} (χ : DirichletCharacter K f) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ < Padic.expRadius p) (hw : ‖w - 1‖ < 1) {F : ℕ} (hF_odd : Odd F)
    (hpF : p ∣ F) (n : ℕ) :
    QAnalogue.qInt q_α F ^ n * ∑ a ∈ ((Finset.range F).filter (fun a ↦ p ∣ a)).attach,
        (-1 : K) ^ a.1 * w ^ a.1 * twistedPrimitiveChar p χ n a.1 *
          modifiedEulerPolyRat p hp2 (q ^ F) (q_α ^ F) (w ^ F)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq F)
            (Padic.norm_one_sub_pow_lt_expRadius hq_α F)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw F)
            n ((a.1 : ℚ) / F)
            (norm_ratCast_div_mul_pow_lt hq_α a.1 hF_odd.pos.ne' dvd_rfl) =
      (Padic.qBracket (q_α ^ F) ((p : K)⁻¹))⁻¹ ^ n * twistedPrimitiveChar p χ n p *
        modifiedDirichletEulerSecondNumber p hp2 χ q q_α w hq hq_α hw hpF n := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hodd_p : Odd p := hp.out.odd_of_ne_two hp2
  obtain ⟨_, hq_br⟩ := qInt_eq_inv_qBracket_mul_qInt_div (p := p) hq_α hpF
  rw [hq_br, mul_pow, modifiedDirichletEulerSecondNumber_def]
  have hF_eq : F = p * (F / p) := (Nat.mul_div_cancel' hpF).symm
  have hbij : ∑ a ∈ ((Finset.range F).filter (fun a ↦ p ∣ a)).attach,
        (-1 : K) ^ a.1 * w ^ a.1 * twistedPrimitiveChar p χ n a.1 *
          modifiedEulerPolyRat p hp2 (q ^ F) (q_α ^ F) (w ^ F)
            (norm_pow_sub_one_lt_one_local' hq F) (Padic.norm_one_sub_pow_lt_expRadius hq_α F)
            (norm_pow_sub_one_lt_one_local' hw F) n ((a.1 : ℚ) / F)
            (norm_ratCast_div_mul_pow_lt hq_α a.1 hF_odd.pos.ne' dvd_rfl) =
      twistedPrimitiveChar p χ n p * ∑ η ∈ (Finset.range (F / p)).attach,
        (-1 : K) ^ η.1 * (w ^ p) ^ η.1 * twistedPrimitiveChar p χ n η.1 *
          modifiedEulerPolyRat p hp2 (q ^ F) (q_α ^ F) (w ^ F)
            (norm_pow_sub_one_lt_one_local' hq F) (Padic.norm_one_sub_pow_lt_expRadius hq_α F)
            (norm_pow_sub_one_lt_one_local' hw F) n ((η.1 : ℚ) / ((F / p : ℕ) : ℚ))
            (norm_ratCast_div_mul_pow_lt hq_α η.1
              (Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_range.mp η.2)).ne'
              (Nat.div_dvd_of_dvd hpF)) := by
    rw [Finset.mul_sum]
    have hto_lt : ∀ a : { x // x ∈ (Finset.range F).filter (fun a ↦ p ∣ a) },
        a.1 / p < F / p := fun a ↦
      Nat.div_lt_of_lt_mul (by rw [← hF_eq]; exact Finset.mem_range.mp (Finset.mem_filter.mp a.2).1)
    have hinv_lt : ∀ η : { x // x ∈ Finset.range (F / p) }, p * η.1 < F := fun η ↦
      (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp η.2) hp.out.pos).trans_eq hF_eq.symm
    refine Finset.sum_bij'
      (fun a _ ↦ ⟨a.1 / p, Finset.mem_range.mpr (hto_lt a)⟩)
      (fun η _ ↦ ⟨p * η.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hinv_lt η),
        dvd_mul_right p η.1⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun a _ ↦ Subtype.ext (Nat.mul_div_cancel' (Finset.mem_filter.mp a.2).2))
      (fun η _ ↦ Subtype.ext (Nat.mul_div_cancel_left η.1 hp.out.pos)) fun a _ ↦ ?_
    have ha_eq : a.1 = p * (a.1 / p) := (Nat.mul_div_cancel' (Finset.mem_filter.mp a.2).2).symm
    have hneg : (-1 : K) ^ a.1 = (-1 : K) ^ (a.1 / p) := by
      conv_lhs => rw [ha_eq, pow_mul, hodd_p.neg_one_pow]
    have hw_pow : w ^ a.1 = (w ^ p) ^ (a.1 / p) := by conv_lhs => rw [ha_eq, pow_mul]
    have hchar : twistedPrimitiveChar p χ n a.1 =
        twistedPrimitiveChar p χ n p * twistedPrimitiveChar p χ n (a.1 / p) := by
      conv_lhs => rw [ha_eq, Nat.cast_mul, map_mul]
    have harg : ((a.1 : ℚ) / F) = ((a.1 / p : ℕ) : ℚ) / ((F / p : ℕ) : ℚ) := by
      have ha_q : (a.1 : ℚ) = (p : ℚ) * ((a.1 / p : ℕ) : ℚ) := by exact_mod_cast ha_eq
      have hF_q : (F : ℚ) = (p : ℚ) * ((F / p : ℕ) : ℚ) := by exact_mod_cast hF_eq
      rw [ha_q, hF_q]
      have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      field_simp [hpq]
    have hrat : modifiedEulerPolyRat p hp2 (q ^ F) (q_α ^ F) (w ^ F)
          (norm_pow_sub_one_lt_one_local' hq F) (Padic.norm_one_sub_pow_lt_expRadius hq_α F)
          (norm_pow_sub_one_lt_one_local' hw F) n ((a.1 : ℚ) / F)
          (norm_ratCast_div_mul_pow_lt hq_α a.1 hF_odd.pos.ne' dvd_rfl) =
        modifiedEulerPolyRat p hp2 (q ^ F) (q_α ^ F) (w ^ F)
          (norm_pow_sub_one_lt_one_local' hq F) (Padic.norm_one_sub_pow_lt_expRadius hq_α F)
          (norm_pow_sub_one_lt_one_local' hw F) n ((a.1 / p : ℕ) / ((F / p : ℕ) : ℚ))
          (norm_ratCast_div_mul_pow_lt hq_α (a.1 / p)
            (Nat.lt_of_le_of_lt (Nat.zero_le _) (hto_lt a)).ne' (Nat.div_dvd_of_dvd hpF)) := by
      simp only [modifiedEulerPolyRat_def, harg]
    rw [hneg, hw_pow, hchar, hrat]; ring
  rw [mul_assoc, hbij]; ring

/-- Repaired Eq. (4.5): the `¬ p ∣ a` subsum equals
`[F]_{-q} * E~_{n,q}^{(α,w)}(χ_n) - ([p⁻¹]_{q_α^F})⁻¹ ^ n * χ_n(p) * E~_{n, χ_n}^{*(α, w)}`. -/
theorem sum_filter_not_dvd_eq_sub_secondNumber {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {f : ℕ}
    (hf : Odd f) (χ : DirichletCharacter K f) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ < Padic.expRadius p) (hw : ‖w - 1‖ < 1) {F : ℕ} (hF_odd : Odd F)
    (hfF : f ∣ F) (hpF : p ∣ F) (n : ℕ) :
    QAnalogue.qInt q_α F ^ n * ∑ a ∈ ((Finset.range F).filter (fun a ↦ ¬ p ∣ a)).attach,
        (-1 : K) ^ a.1 * w ^ a.1 * twistedPrimitiveChar p χ n a.1 *
          modifiedEulerPolyRat p hp2 (q ^ F) (q_α ^ F) (w ^ F)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq F)
            (Padic.norm_one_sub_pow_lt_expRadius hq_α F)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw F)
            n ((a.1 : ℚ) / F)
            (norm_ratCast_div_mul_pow_lt hq_α a.1 hF_odd.pos.ne' dvd_rfl) =
      QAnalogue.qInt (-q) F *
          modifiedDirichletEulerNumber p hp2 (odd_twistedConductor hp2 hf χ n)
            (twistedPrimitiveChar p χ n) q q_α w hq
            (norm_sub_one_lt_one_of_expRadius hq_α) hw n -
        (Padic.qBracket (q_α ^ F) ((p : K)⁻¹))⁻¹ ^ n * twistedPrimitiveChar p χ n p *
          modifiedDirichletEulerSecondNumber p hp2 χ q q_α w hq hq_α hw hpF n := by
  let g : ℕ → K := fun a ↦ (-1 : K) ^ a * w ^ a * twistedPrimitiveChar p χ n a *
    modifiedEulerPolyRat p hp2 (q ^ F) (q_α ^ F) (w ^ F)
      (norm_pow_sub_one_lt_one_local' hq F) (Padic.norm_one_sub_pow_lt_expRadius hq_α F)
      (norm_pow_sub_one_lt_one_local' hw F) n ((a : ℚ) / F)
      (norm_ratCast_div_mul_pow_lt hq_α a hF_odd.pos.ne' dvd_rfl)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range F) (fun a ↦ p ∣ a) g
  have hfull := modifiedDirichletEulerNumber_eq_distribution_of_dvd hp2 hf χ q q_α w hq hq_α hw
    hF_odd hfF hpF n
  have hdvd := sum_filter_dvd_eq_modifiedDirichletEulerSecondNumber hp2 χ q q_α w hq hq_α hw
    hF_odd hpF n
  rw [Finset.sum_attach (Finset.range F) g] at hfull
  rw [Finset.sum_attach ((Finset.range F).filter (fun a ↦ p ∣ a)) g] at hdvd
  rw [Finset.sum_attach ((Finset.range F).filter (fun a ↦ ¬ p ∣ a)) g]
  have hsc := congrArg (QAnalogue.qInt q_α F ^ n * ·) hsplit
  rw [mul_add] at hsc
  calc QAnalogue.qInt q_α F ^ n * ∑ x ∈ (Finset.range F).filter (fun a ↦ ¬ p ∣ a), g x
      = QAnalogue.qInt q_α F ^ n * ∑ x ∈ Finset.range F, g x -
          QAnalogue.qInt q_α F ^ n * ∑ x ∈ (Finset.range F).filter (fun a ↦ p ∣ a), g x :=
        eq_sub_of_add_eq' hsc
    _ = _ := by rw [← hfull, hdvd]

end CosetDistribution

section MainInterpolation

/-- **Main $p$-adic interpolation theorem** (`main.tex:1382-1405`, repaired): for odd prime
`p ≠ 2`, primitive `χ` of odd conductor `f`, odd `F` with `f ∣ F` and `p ∣ F`, `‖q - 1‖ < 1`,
`‖1 - q_α‖ ≤ p⁻¹`, `‖w - 1‖ < 1`, and every `n : ℕ`,
$$l_{p,q}^{(\alpha,w)}(-n \mid \chi) = [F]_{-q}\,\widetilde{E}_{n,q}^{(\alpha,w)}(\chi_n) -
  \frac{1}{[p^{-1}]_{q_\alpha^F}^n}\,\chi_n(p)\,\widetilde{E}_{n,\chi_n}^{\ast(\alpha,w)}.$$ -/
theorem padicEulerLFunction_neg_natCast {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {f : ℕ}
    (hf : Odd f) (χ : DirichletCharacter K f) (hχ : χ.IsPrimitive) (q q_α w : K)
    (hq : ‖q - 1‖ < 1) (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) (hw : ‖w - 1‖ < 1) {F : ℕ}
    (hF_odd : Odd F) (hfF : f ∣ F) (hpF : p ∣ F) (n : ℕ) :
    padicEulerLFunction p hp2 χ q q_α w hq hq_α hw F (-(n : K)) =
      QAnalogue.qInt (-q) F *
          modifiedDirichletEulerNumber p hp2 (odd_twistedConductor hp2 hf χ n)
            (twistedPrimitiveChar p χ n) q q_α w hq
            (norm_sub_one_lt_one_of_one_sub_le hp2 hq_α) hw n -
        (Padic.qBracket (q_α ^ F) ((p : K)⁻¹))⁻¹ ^ n * twistedPrimitiveChar p χ n p *
          modifiedDirichletEulerSecondNumber p hp2 χ q q_α w hq
            (norm_one_sub_lt_expRadius_of_le hp2 hq_α) hw hpF n := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : NeZero f := ⟨hf.pos.ne'⟩
  have hrad := norm_one_sub_lt_expRadius_of_le hp2 hq_α
  have hqF := norm_pow_sub_one_lt_one_local' hq F
  have hq_αF := Padic.norm_one_sub_pow_lt_expRadius hrad F
  have hq_αF1 := norm_pow_sub_one_lt_one_of_one_sub_le_local' hp2 hq_α F
  have hwF := norm_pow_sub_one_lt_one_local' hw F
  have hF0 : (F : K) ≠ 0 := Nat.cast_ne_zero.mpr hF_odd.pos.ne'
  rw [padicEulerLFunction_def]
  have hterm : ∀ a ∈ (Finset.range F).filter (fun a ↦ ¬ p ∣ a),
      χ a * (-1 : K) ^ a * w ^ a * Padic.qPow (padicQDiamond p q_α a) (-(-(n : K))) *
          ∑' l : ℕ, Ring.choose (-(-(n : K))) l * q_α ^ (a * l) *
            (Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)) ^ l *
            modifiedEulerNumber p hp2 (q ^ F) (q_α ^ F) (w ^ F) hqF hq_αF1 hwF l =
        QAnalogue.qInt q_α F ^ n *
          ((-1 : K) ^ a * w ^ a * twistedPrimitiveChar p χ n a *
            modifiedEulerPolyRat p hp2 (q ^ F) (q_α ^ F) (w ^ F) hqF hq_αF hwF n ((a : ℚ) / F)
              (norm_ratCast_div_mul_pow_lt hrad a hF_odd.pos.ne' dvd_rfl)) := by
    intro a haS
    have ha : ¬ p ∣ a := (Finset.mem_filter.mp haS).2
    have hdiam : ‖1 - padicQDiamond p q_α a‖ < Padic.expRadius p := by
      rw [norm_sub_rev]
      exact (norm_padicQDiamond_sub_one_le hp2 hq_α ha).trans_lt (Padic.inv_lt_expRadius hp2)
    have ha_norm : ‖(a : K)‖ = 1 := by
      rw [TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_natCast_eq_one_iff]
      exact hp.out.coprime_iff_not_dvd.mpr ha
    have ha_mul : ‖(a : K)‖ * ‖1 - q_α‖ < Padic.expRadius p := by rw [ha_norm, one_mul]; exact hrad
    have hqbr_a_ne : Padic.qBracket q_α (a : K) ≠ 0 := by
      rw [← norm_ne_zero_iff, Padic.norm_qBracket_eq hrad ha_mul, ha_norm]; exact one_ne_zero
    have hx_a := norm_ratCast_div_mul_pow_lt hrad a hF_odd.pos.ne' dvd_rfl
    have harg_a : (a : K) = (F : K) * (((a : ℚ) / F : ℚ) : K) := by
      simp only [Rat.cast_div, Rat.cast_natCast]; field_simp [hF0]
    have hqbr_a_eq : Padic.qBracket q_α (a : K) =
        QAnalogue.qInt q_α F * Padic.qBracket (q_α ^ F) (((a : ℚ) / F : ℚ) : K) := by
      conv_lhs => rw [harg_a]
      exact Padic.qBracket_natCast_mul hrad F _
    rw [neg_neg, Padic.qPow_natCast hdiam n, padicQDiamond_def, div_pow,
      show χ a * (-1 : K) ^ a * w ^ a *
          (Padic.qBracket q_α (a : K) ^ n / teichmullerChar p K a ^ n) =
        (-1 : K) ^ a * w ^ a * (χ a * (teichmullerChar p K a)⁻¹ ^ n) *
          Padic.qBracket q_α (a : K) ^ n by rw [div_eq_mul_inv, inv_pow]; ring,
      ← twistedPrimitiveChar_apply_of_not_dvd χ hχ n ha]
    have htsum : (∑' l : ℕ, Ring.choose (n : K) l * q_α ^ (a * l) *
          (Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)) ^ l *
          modifiedEulerNumber p hp2 (q ^ F) (q_α ^ F) (w ^ F) hqF hq_αF1 hwF l) =
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * q_α ^ (a * l) *
          (Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)) ^ l *
          modifiedEulerNumber p hp2 (q ^ F) (q_α ^ F) (w ^ F) hqF hq_αF1 hwF l := by
      rw [tsum_eq_sum (s := Finset.range (n + 1))]
      · exact Finset.sum_congr rfl fun l _ ↦ by rw [Ring.choose_natCast]
      · intro l hl
        simp only [Finset.mem_range, Nat.lt_succ_iff] at hl
        rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul,
          zero_mul, zero_mul]
    rw [htsum, mul_assoc ((-1 : K) ^ a * w ^ a * twistedPrimitiveChar p χ n a), Finset.mul_sum]
    have hl_eq : ∀ l ∈ Finset.range (n + 1),
        Padic.qBracket q_α (a : K) ^ n * ((n.choose l : K) * q_α ^ (a * l) *
          (Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)) ^ l *
          modifiedEulerNumber p hp2 (q ^ F) (q_α ^ F) (w ^ F) hqF hq_αF1 hwF l) =
        QAnalogue.qInt q_α F ^ n * ((n.choose l : K) *
          Padic.qPow (q_α ^ F) (((a : ℚ) / F : ℚ) : K) ^ l *
          modifiedEulerNumber p hp2 (q ^ F) (q_α ^ F) (w ^ F) hqF hq_αF1 hwF l *
          Padic.qBracket (q_α ^ F) (((a : ℚ) / F : ℚ) : K) ^ (n - l)) := by
      intro l hl
      have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hpow_split : Padic.qBracket q_α (a : K) ^ n *
          (Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)) ^ l =
          QAnalogue.qInt q_α F ^ n *
            Padic.qBracket (q_α ^ F) (((a : ℚ) / F : ℚ) : K) ^ (n - l) := by
        rw [div_pow, show Padic.qBracket q_α (a : K) ^ n =
            Padic.qBracket q_α (a : K) ^ l * Padic.qBracket q_α (a : K) ^ (n - l) by
            rw [← pow_add, Nat.add_sub_cancel' hln],
          show (Padic.qBracket q_α (a : K) ^ l * Padic.qBracket q_α (a : K) ^ (n - l)) *
              (Padic.qBracket q_α (F : K) ^ l / Padic.qBracket q_α (a : K) ^ l) =
            (Padic.qBracket q_α (a : K) ^ l / Padic.qBracket q_α (a : K) ^ l) *
              (Padic.qBracket q_α (F : K) ^ l * Padic.qBracket q_α (a : K) ^ (n - l)) by ring,
          div_self (pow_ne_zero l hqbr_a_ne), one_mul, Padic.qBracket_natCast hrad F, hqbr_a_eq,
          mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hln]
      have hq_pow_eq : q_α ^ (a * l) = Padic.qPow (q_α ^ F) (((a : ℚ) / F : ℚ) : K) ^ l := by
        rw [← Padic.qPow_natCast hrad (a * l),
          show ((a * l : ℕ) : K) = (F : K) * ((l : K) * (((a : ℚ) / F : ℚ) : K)) by
            rw [Nat.cast_mul, harg_a]; ring,
          ← Padic.qPow_pow_left hrad F _, Padic.qPow_natCast_mul hq_αF hx_a l]
      calc Padic.qBracket q_α (a : K) ^ n * ((n.choose l : K) * q_α ^ (a * l) *
            (Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)) ^ l *
            modifiedEulerNumber p hp2 (q ^ F) (q_α ^ F) (w ^ F) hqF hq_αF1 hwF l)
          = (n.choose l : K) * q_α ^ (a * l) * (Padic.qBracket q_α (a : K) ^ n *
              (Padic.qBracket q_α (F : K) / Padic.qBracket q_α (a : K)) ^ l) *
            modifiedEulerNumber p hp2 (q ^ F) (q_α ^ F) (w ^ F) hqF hq_αF1 hwF l := by ring
        _ = (n.choose l : K) * Padic.qPow (q_α ^ F) (((a : ℚ) / F : ℚ) : K) ^ l *
              (QAnalogue.qInt q_α F ^ n *
                Padic.qBracket (q_α ^ F) (((a : ℚ) / F : ℚ) : K) ^ (n - l)) *
              modifiedEulerNumber p hp2 (q ^ F) (q_α ^ F) (w ^ F) hqF hq_αF1 hwF l := by
            rw [hpow_split, hq_pow_eq]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hl_eq, ← Finset.mul_sum,
      ← modifiedEulerPolyRat_eq_sum_binomial hp2 (q ^ F) (q_α ^ F) (w ^ F) hqF hq_αF hwF n
        ((a : ℚ) / F) hx_a]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← Finset.sum_attach ((Finset.range F).filter (fun a ↦ ¬ p ∣ a))]
  exact sum_filter_not_dvd_eq_sub_secondNumber hp2 hf χ q q_α w hq hrad hw hF_odd hfF hpF n

/-- Clean $F$-independent Euler-factor interpolation formula for `padicEulerLFunctionNormalized`
at every negative integer `-n`:
$$[F]_{-q}^{-1} l_{p,q}^{(\alpha,w)}(-n \mid \chi) = \widetilde{E}_{n,q}^{(\alpha,w)}(\chi_n) -
  \frac{[p]_{q_\alpha}^n}{[p]_{-q}}\,\chi_n(p)\,
  \widetilde{E}_{n,q^p}^{(\alpha,w^p)}(\chi_n).$$ -/
theorem padicEulerLFunctionNormalized_neg_natCast {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {f : ℕ} (hf : Odd f) (χ : DirichletCharacter K f) (hχ : χ.IsPrimitive) (q q_α w : K)
    (hq : ‖q - 1‖ < 1) (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) (hw : ‖w - 1‖ < 1) {F : ℕ}
    (hF_odd : Odd F) (hfF : f ∣ F) (hpF : p ∣ F) (n : ℕ) :
    padicEulerLFunctionNormalized p hp2 χ q q_α w hq hq_α hw F (-(n : K)) =
      modifiedDirichletEulerNumber p hp2 (odd_twistedConductor hp2 hf χ n)
          (twistedPrimitiveChar p χ n) q q_α w hq
          (norm_sub_one_lt_one_of_one_sub_le hp2 hq_α) hw n -
        (QAnalogue.qInt q_α p ^ n / QAnalogue.qInt (-q) p) * twistedPrimitiveChar p χ n p *
          modifiedDirichletEulerNumber p hp2 (odd_twistedConductor hp2 hf χ n)
            (twistedPrimitiveChar p χ n) (q ^ p) (q_α ^ p) (w ^ p)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq p)
            (by simpa only [zpow_natCast] using
                  PadicInt.norm_zpow_sub_one_lt_one (norm_sub_one_lt_one_of_one_sub_le hp2 hq_α) p)
            (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw p) n := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hodd_p : Odd p := hp.out.odd_of_ne_two hp2
  have hrad := norm_one_sub_lt_expRadius_of_le hp2 hq_α
  have hqF_ne := qInt_neg_ne_zero_local hp2 hF_odd hq
  rw [padicEulerLFunctionNormalized_def,
    padicEulerLFunction_neg_natCast hp2 hf χ hχ q q_α w hq hq_α hw hF_odd hfF hpF n]
  by_cases hχp : twistedPrimitiveChar p χ n p = 0
  · simp only [hχp, mul_zero, zero_mul, sub_zero]
    rw [← mul_assoc, inv_mul_cancel₀ hqF_ne, one_mul]
  · obtain ⟨_, hdn_div⟩ := coprime_and_dvd_div_of_twistedPrimitiveChar_ne_zero χ n hχp
    have hFp_odd : Odd (F / p) := hF_odd.of_dvd_nat (Nat.div_dvd_of_dvd hpF)
    have hqp := norm_pow_sub_one_lt_one_local' hq p
    have hq_αp := Padic.norm_one_sub_pow_lt_expRadius hrad p
    have hwp := norm_pow_sub_one_lt_one_local' hw p
    have hF_eq : F = p * (F / p) := (Nat.mul_div_cancel' hpF).symm
    have hdist := modifiedDirichletEulerPoly_intCast_eq_distribution_of_dvd hp2 hFp_odd
      (hdn_div hfF hpF) (twistedPrimitiveChar p χ n) (q ^ p) (q_α ^ p) (w ^ p) hqp hq_αp hwp n 0
    have hpowF : ∀ z : K, (z ^ p) ^ (F / p) = z ^ F := fun z ↦ by rw [← pow_mul, ← hF_eq]
    have hsecond : (Padic.qBracket (q_α ^ F) ((p : K)⁻¹))⁻¹ ^ n *
          modifiedDirichletEulerSecondNumber p hp2 χ q q_α w hq hrad hw hpF n =
        QAnalogue.qInt q_α p ^ n * (QAnalogue.qInt (-(q ^ p)) (F / p) *
          modifiedDirichletEulerNumber p hp2 (odd_twistedConductor hp2 hf χ n)
            (twistedPrimitiveChar p χ n) (q ^ p) (q_α ^ p) (w ^ p) hqp
            (norm_pow_sub_one_lt_one_of_one_sub_le_local' hp2 hq_α p) hwp n) := by
      obtain ⟨_, hq_br⟩ := qInt_eq_inv_qBracket_mul_qInt_div (p := p) hrad hpF
      rw [modifiedDirichletEulerSecondNumber_def, ← mul_assoc, ← mul_pow, ← hq_br,
        show QAnalogue.qInt q_α F = QAnalogue.qInt q_α p * QAnalogue.qInt (q_α ^ p) (F / p) by
          conv_lhs => rw [hF_eq, QAnalogue.qInt_mul], mul_pow, mul_assoc]
      congr 1
      simp only [Int.cast_zero, zero_add] at hdist
      have hcongr_sum : ∑ η ∈ (Finset.range (F / p)).attach, (-1 : K) ^ η.1 * (w ^ p) ^ η.1 *
            twistedPrimitiveChar p χ n η.1 *
            modifiedEulerPolyRat p hp2 (q ^ F) (q_α ^ F) (w ^ F)
              (norm_pow_sub_one_lt_one_local' hq F) (Padic.norm_one_sub_pow_lt_expRadius hrad F)
              (norm_pow_sub_one_lt_one_local' hw F) n ((η.1 : ℚ) / ((F / p : ℕ) : ℚ))
              (norm_ratCast_div_mul_pow_lt hrad η.1
                (Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_range.mp η.2)).ne'
                (Nat.div_dvd_of_dvd hpF)) =
          ∑ η ∈ (Finset.range (F / p)).attach, (-1 : K) ^ η.1 * (w ^ p) ^ η.1 *
            twistedPrimitiveChar p χ n η.1 *
            modifiedEulerPolyRat p hp2 ((q ^ p) ^ (F / p)) ((q_α ^ p) ^ (F / p))
              ((w ^ p) ^ (F / p)) (norm_pow_sub_one_lt_one_local' hqp (F / p))
              (Padic.norm_one_sub_pow_lt_expRadius hq_αp (F / p))
              (norm_pow_sub_one_lt_one_local' hwp (F / p)) n ((η.1 : ℚ) / ((F / p : ℕ) : ℚ))
              (norm_ratCast_div_mul_pow_lt hq_αp η.1
                (Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_range.mp η.2)).ne'
                dvd_rfl) := by
        refine Finset.sum_congr rfl fun η _ ↦ ?_; congr 1
        simp only [modifiedEulerPolyRat_def, hpowF]
      rw [hcongr_sum, modifiedDirichletEulerNumber_def]; exact hdist.symm
    have hqF_mul : QAnalogue.qInt (-q) F =
        QAnalogue.qInt (-q) p * QAnalogue.qInt (-(q ^ p)) (F / p) := by
      conv_lhs => rw [hF_eq, qInt_neg_mul hodd_p]
    have hqp_ne := qInt_neg_ne_zero_local hp2 hodd_p hq
    have hqFp_ne := qInt_neg_ne_zero_local hp2 hFp_odd hqp
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hqF_ne, one_mul]
    congr 1
    rw [show (QAnalogue.qInt (-q) F)⁻¹ * ((Padic.qBracket (q_α ^ F) ((p : K)⁻¹))⁻¹ ^ n *
          twistedPrimitiveChar p χ n p *
          modifiedDirichletEulerSecondNumber p hp2 χ q q_α w hq hrad hw hpF n) =
        (QAnalogue.qInt (-q) F)⁻¹ * twistedPrimitiveChar p χ n p *
          ((Padic.qBracket (q_α ^ F) ((p : K)⁻¹))⁻¹ ^ n *
            modifiedDirichletEulerSecondNumber p hp2 χ q q_α w hq hrad hw hpF n) by ring,
      hsecond, hqF_mul, mul_inv]
    field_simp [hqp_ne, hqFp_ne]

/-- Independence of the auxiliary period `F`: for any two odd `F₁, F₂` divisible by both `f` and
`p`, `padicEulerLFunctionNormalized` agrees identically on all of `washingtonDisc p K`. -/
theorem padicEulerLFunctionNormalized_eq_of_dvd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {f : ℕ} (hf : Odd f) (χ : DirichletCharacter K f) (hχ : χ.IsPrimitive) (q q_α w : K)
    (hq : ‖q - 1‖ < 1) (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) (hw : ‖w - 1‖ < 1)
    {F₁ F₂ : ℕ} (hF₁_odd : Odd F₁) (hfF₁ : f ∣ F₁) (hpF₁ : p ∣ F₁)
    (hF₂_odd : Odd F₂) (hfF₂ : f ∣ F₂) (hpF₂ : p ∣ F₂) :
    ∀ s ∈ washingtonDisc p K,
      padicEulerLFunctionNormalized p hp2 χ q q_α w hq hq_α hw F₁ s =
        padicEulerLFunctionNormalized p hp2 χ q q_α w hq hq_α hw F₂ s := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨G₁, hG₁_bd, hG₁_ev⟩ :=
    exists_powerSeries_padicEulerLFunctionNormalized hp2 χ q q_α w hq hq_α hw hpF₁
  obtain ⟨G₂, hG₂_bd, hG₂_ev⟩ :=
    exists_powerSeries_padicEulerLFunctionNormalized hp2 χ q q_α w hq hq_α hw hpF₂
  have hw_gt1 := one_lt_washingtonRadius hp2
  let s_seq : ℕ → K := fun m ↦ -((p ^ m : ℕ) : K)
  have hsn : ∀ m : ℕ, ‖s_seq m‖ = (p : ℝ)⁻¹ ^ m := fun m ↦ by
    simp only [s_seq, norm_neg, Nat.cast_pow, norm_pow,
      TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_p]
  have hs0 : Tendsto s_seq atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [hsn]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  have hcoeff := PowerSeries.coeff_eq_of_tsum_eq_eventually zero_lt_one
    (hG₁_bd 1 zero_le_one hw_gt1) (hG₂_bd 1 zero_le_one hw_gt1) hs0
    (fun m ↦ neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero m hp.out.ne_zero)))
    (Eventually.of_forall fun m ↦ by
      have hsm : s_seq m ∈ washingtonDisc p K := by
        simpa only [s_seq, Int.cast_neg, Int.cast_natCast] using
          intCast_mem_washingtonDisc hp2 K (-(p ^ m : ℕ))
      rw [← PowerSeries.ultrametricEval_def, ← PowerSeries.ultrametricEval_def,
        (hG₁_ev _ hsm).2, (hG₂_ev _ hsm).2]
      dsimp only [s_seq]
      rw [padicEulerLFunctionNormalized_neg_natCast hp2 hf χ hχ q q_α w hq hq_α hw hF₁_odd hfF₁
          hpF₁ (p ^ m),
        padicEulerLFunctionNormalized_neg_natCast hp2 hf χ hχ q q_α w hq hq_α hw hF₂_odd hfF₂
          hpF₂ (p ^ m)])
  intro s hs
  rw [← (hG₁_ev s hs).2, ← (hG₂_ev s hs).2, PowerSeries.ultrametricEval_def,
    PowerSeries.ultrametricEval_def]
  exact tsum_congr fun k ↦ by rw [hcoeff k]

end MainInterpolation

end Papers.arxiv_1201_5490
