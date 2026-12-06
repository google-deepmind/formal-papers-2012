module

/- Source paper attribution (adapted work):
   Adapted from: Serkan Araci, Mehmet Acikgoz, Kyoung-Ho Park, and Hassan Jolany,
   "A unification of the multiple twisted Euler and Genocchi numbers and polynomials
   associated with p-adic q-integral on Z_p at q=-1", arXiv:1201.1315 (v1),
   https://arxiv.org/abs/1201.1315 (Bull. Malays. Math. Sci. Soc. 37(2) (2014) 543-554).
   Copyright (c) 2012 the authors, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
   (Sections 5-6, Disclaimer of Warranties and Limitation on Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1201_1315.FermionicCore
public import Papers.arxiv_1201_1315.OzdenIdentities
public import Papers.arxiv_1201_1315.ProfiniteDirichlet

import Papers.arxiv_1201_1315.WittBridges
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# Dirichlet-Character $p$-Adic Bridges, Rational Corollaries, and Non-Vacuity Witnesses

For an odd prime $p \ne 2$ and complete ultrametric field extension $K / \mathbb{Q}_p$
(including $\mathbb{Q}_p$ and $\mathbb{C}_p$), this module establishes the Dirichlet-character
ultrametric generating-series evaluations, $p$-adic integral proofs of `Theorems 7–8`, rational
exponent corollaries, and concrete non-vacuity witnesses on $\mathbb{Q}_3$ and $\mathbb{C}_3$
(`main.tex`, `arXiv:1201.1315v1`).

## Main declarations

* **Dirichlet bridges**: `isBoundedPadic_dirichletOzdenGenSeries`,
  `ultrametricEval_dirichletOzdenGenSeries`, `tendsto_dirichletFermionicSum_eq_ultrametricEval`,
  `tendsto_dirichletFermionicSum_hasSum`, `hasSum_dirichletOzdenNumber_Icc`,
  `dirichletOzdenPolyVal_distribution_of_padic`.
* **Counterexample**: `dirichletCharFivePadicThree`, `dirichletCharFivePadicThree_def`,
  `dirichletCharFivePadicThree_apply`, `dirichletFermionicSum_one_sub_d_counterexample_padic_three`.
* **Rational corollaries & non-vacuity witnesses**:
  `fermionicIntegral_twistedExpCont_ratPow_eq_ultrametricEval`,
  `hasSum_fermionicIntegral_twistedExpCont_ratPow_ozdenNumber`,
  `fermionicIntegral_twistedPowCont_ratPow_eq`,
  `iteratedFermionicIntegral_multiTwistedPowCont_ratPow_eq`,
  `tendsto_dirichletFermionicSum_ratPow_eq_ultrametricEval`,
  `tendsto_dirichletFermionicSum_ratPow_hasSum`,
  `exists_padic_three_euler_witness`, `exists_padic_three_two_four_witness`,
  `exists_padicComplex_three_theorem_ten_witness`.

## Source correspondence

- `Theorems 7–8` (`lines 723–857`): `tendsto_dirichletFermionicSum_eq_ultrametricEval`,
  `tendsto_dirichletFermionicSum_hasSum`, `hasSum_dirichletOzdenNumber_Icc`,
  `dirichletFermionicSum_one_sub_d_counterexample_padic_three`,
  `dirichletOzdenPolyVal_distribution_of_padic`.
- `Theorems 1, 3, 7, 10` rational-exponent specializations & intended-domain non-vacuity:
  `fermionicIntegral_twistedExpCont_ratPow_eq_ultrametricEval`,
  `fermionicIntegral_twistedPowCont_ratPow_eq`,
  `iteratedFermionicIntegral_multiTwistedPowCont_ratPow_eq`,
  `exists_padic_three_euler_witness`, `exists_padic_three_two_four_witness`,
  `exists_padicComplex_three_theorem_ten_witness`.

## Formalization notes

- **Outer exponent (`lines 731, 750, 778`)**: canceling `A^d` requires `e = -d`, not `e = 1 - d`
  (`dirichletFermionicSum_one_sub_d_counterexample_padic_three`).
-/

public section

open Filter Finset PadicInt Topology
open PowerSeries (C X coeff constantCoeff exp mk rescale)
open scoped Nat PowerSeries

namespace Papers.arxiv_1201_1315

section LocalBoundedHelpers

private lemma isBoundedPadic_rescale_of_le {K : Type*} [NormedField K] {r R₀ : ℝ} (hr : 0 ≤ r)
    {c : K} (hcr : ‖c‖ * r ≤ R₀) {f : K⟦X⟧} (hf : PowerSeries.IsBoundedPadic R₀ f) :
    PowerSeries.IsBoundedPadic r (rescale c f) := by
  obtain ⟨C, hC0, hC⟩ := hf
  refine ⟨C, hC0, fun n ↦ ?_⟩
  rw [PowerSeries.coeff_rescale, show ‖c ^ n * coeff n f‖ * r ^ n = ‖coeff n f‖ * (‖c‖ * r) ^ n
    by rw [norm_mul, norm_pow, mul_pow]; ring]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (norm_nonneg c) hr) hcr n)
    (norm_nonneg _)).trans (hC n)

private lemma isBoundedPadic_sum {K : Type*} [NormedCommRing K] {ι : Type*} (s : Finset ι)
    {r : ℝ} (hr : 0 ≤ r) {f : ι → K⟦X⟧}
    (hf : ∀ i ∈ s, PowerSeries.IsBoundedPadic r (f i)) :
    PowerSeries.IsBoundedPadic r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using PowerSeries.IsBoundedPadic.zero r
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add hr
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma ultrametricEval_rescale {K : Type*} [CommRing K] [TopologicalSpace K]
    (c t : K) (f : K⟦X⟧) :
    PowerSeries.ultrametricEval (rescale c f) t = PowerSeries.ultrametricEval f (c * t) :=
  tsum_congr fun n ↦ by rw [PowerSeries.coeff_rescale, mul_pow]; ring

private lemma ultrametricEval_sum {K : Type*} [NormedCommRing K] [CompleteSpace K]
    {ι : Type*} (s : Finset ι) {r : ℝ} {f : ι → K⟦X⟧}
    (hf : ∀ i ∈ s, PowerSeries.IsBoundedPadic r (f i)) {t : K} (ht : ‖t‖ < r) :
    PowerSeries.ultrametricEval (∑ i ∈ s, f i) t =
      ∑ i ∈ s, PowerSeries.ultrametricEval (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      PowerSeries.ultrametricEval_add (hf i (Finset.mem_insert_self i s))
        (isBoundedPadic_sum s ((norm_nonneg t).trans ht.le)
          fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) ht,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]


private lemma norm_add_natCast_le_max_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    (x : K) (j : ℕ) : ‖x + (j : K)‖ ≤ max 1 ‖x‖ :=
  (IsUltrametricDist.norm_add_le_max x (j : K)).trans
    (max_le (le_max_right 1 ‖x‖)
      ((IsUltrametricDist.norm_natCast_le_one K j).trans (le_max_left 1 ‖x‖)))

private lemma isBoundedPadic_rescale_exp_of_le {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [CharZero K] (x c : K)
    (hc : ‖c‖ ≤ max 1 ‖x‖) :
    PowerSeries.IsBoundedPadic (Padic.expRadius p / max 1 ‖x‖) (rescale c (exp K)) := by
  have hM : 0 < max 1 ‖x‖ := zero_lt_one.trans_le (le_max_left 1 ‖x‖)
  exact isBoundedPadic_rescale_of_le (div_pos Padic.expRadius_pos hM).le
    ((mul_le_mul_of_nonneg_right hc (div_nonneg Padic.expRadius_pos.le hM.le)).trans_eq
      (mul_div_cancel₀ _ hM.ne')) (Padic.isBoundedPadic_exp (p := p) (K := K))

end LocalBoundedHelpers

section DirichletBridges

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CharZero K]

private lemma isBoundedPadic_rescale_d_ozdenFactor (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d) (x : K)
    (k : ℕ) {A B : K} (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    PowerSeries.IsBoundedPadic (Padic.expRadius p / max 1 ‖x‖)
      (rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d))) := by
  have hM : 0 < max 1 ‖x‖ := zero_lt_one.trans_le (le_max_left 1 ‖x‖)
  refine (isBoundedPadic_rescale_of_le Padic.expRadius_pos.le
    (mul_le_of_le_one_left Padic.expRadius_pos.le (IsUltrametricDist.norm_natCast_le_one K d))
    (isBoundedPadic_ozdenFactorSeries hp2 k (IsPPowerRoot.one p) (pow_ne_zero d hA)
      (norm_pow_div_pow_add_one_lt_one hd hBA))).of_le
    (div_pos Padic.expRadius_pos hM).le (div_le_self Padic.expRadius_pos.le (le_max_left 1 ‖x‖))

/-- Sharp boundedness of `dirichletOzdenGenSeries` at `Padic.expRadius p / max 1 ‖x‖`. -/
theorem isBoundedPadic_dirichletOzdenGenSeries (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (x : K) (k : ℕ) {A B : K} (hA : A ≠ 0)
    (hBA : ‖B / A + 1‖ < 1) :
    PowerSeries.IsBoundedPadic (Padic.expRadius p / max 1 ‖x‖)
      (dirichletOzdenGenSeries χ x k A B) := by
  have hr0 : 0 ≤ Padic.expRadius p / max 1 ‖x‖ :=
    div_nonneg Padic.expRadius_pos.le (zero_lt_one.trans_le (le_max_left 1 ‖x‖)).le
  rw [dirichletOzdenGenSeries_def]
  exact (PowerSeries.IsBoundedPadic.C _ _).mul hr0 (isBoundedPadic_sum (range d) hr0 fun j _ ↦
    ((PowerSeries.IsBoundedPadic.C _ _).mul hr0
      (isBoundedPadic_rescale_d_ozdenFactor hp2 hd x k hA hBA)).mul hr0
      (isBoundedPadic_rescale_exp_of_le x (x + (j : K)) (norm_add_natCast_le_max_one x j)))

section CompleteDirichlet

variable [CompleteSpace K]

/-- Closed-form ultrametric evaluation of `dirichletOzdenGenSeries` on
`max 1 ‖x‖ * ‖t‖ < Padic.expRadius p`. -/
theorem ultrametricEval_dirichletOzdenGenSeries (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (x : K) (k : ℕ) {A B t : K} (hA : A ≠ 0)
    (hBA : ‖B / A + 1‖ < 1) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    PowerSeries.ultrametricEval (dirichletOzdenGenSeries χ x k A B) t =
      2 * (t / 2) ^ k * ∑ j ∈ range d,
        (χ j * (B / A) ^ j * Padic.exp ((x + (j : K)) * t)) /
          (B ^ d * Padic.exp ((d : K) * t) - A ^ d) := by
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  have hM : 0 < max 1 ‖x‖ := zero_lt_one.trans_le (le_max_left 1 ‖x‖)
  set r : ℝ := Padic.expRadius p / max 1 ‖x‖
  have hr0 : 0 ≤ r := (div_pos Padic.expRadius_pos hM).le
  have ht_r : ‖t‖ < r := (lt_div_iff₀' hM).mpr ht
  have hdt : ‖(d : K) * t‖ < Padic.expRadius p := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg t)
      (IsUltrametricDist.norm_natCast_le_one K d)).trans_lt
      ((le_mul_of_one_le_left (norm_nonneg t) (le_max_left 1 ‖x‖)).trans_lt ht)
  have hF_bdd := isBoundedPadic_rescale_d_ozdenFactor hp2 hd x k hA hBA
  have hterm_bdd : ∀ j ∈ range d, PowerSeries.IsBoundedPadic r
      (C (χ j * (B / A) ^ j) * rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) *
        rescale (x + (j : K)) (exp K)) := fun j _ ↦
    ((PowerSeries.IsBoundedPadic.C _ _).mul hr0 hF_bdd).mul hr0
      (isBoundedPadic_rescale_exp_of_le x (x + (j : K)) (norm_add_natCast_le_max_one x j))
  rw [dirichletOzdenGenSeries_def,
    PowerSeries.ultrametricEval_mul (PowerSeries.IsBoundedPadic.C _ _)
      (isBoundedPadic_sum (range d) hr0 hterm_bdd) ht_r, PowerSeries.ultrametricEval_C,
    ultrametricEval_sum (range d) hterm_bdd ht_r, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.ultrametricEval_mul ((PowerSeries.IsBoundedPadic.C _ _).mul hr0 hF_bdd)
      (isBoundedPadic_rescale_exp_of_le x (x + (j : K)) (norm_add_natCast_le_max_one x j)) ht_r,
    PowerSeries.ultrametricEval_mul (PowerSeries.IsBoundedPadic.C _ _) hF_bdd ht_r,
    PowerSeries.ultrametricEval_C, ultrametricEval_rescale, ultrametricEval_rescale,
    ultrametricEval_ozdenFactorSeries hp2 k (IsPPowerRoot.one p) (pow_ne_zero d hA)
      (norm_pow_div_pow_add_one_lt_one hd hBA) hdt, ← Padic.exp_eq_ultrametricEval, one_mul,
    mul_comm (x + (j : K)) t, show (d : K) * t / 2 = (d : K) * (t / 2) by ring, mul_pow, inv_pow]
  field_simp [pow_ne_zero k hd_ne]

/-- Limit of `dirichletFermionicSum` at odd $d$ and outer exponent $e = -d$ to
`PowerSeries.ultrametricEval (dirichletOzdenGenSeries χ x k A B) t`
(Theorem 7, Eq. (1.8) / equation 32, `main.tex:723–773`). -/
theorem tendsto_dirichletFermionicSum_eq_ultrametricEval (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) {A B x t : K} (k : ℕ) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    Tendsto (fun N : ℕ ↦ dirichletFermionicSum p d χ (-(d : ℤ)) A B x t k N) atTop
      (𝓝 (PowerSeries.ultrametricEval (dirichletOzdenGenSeries χ x k A B) t)) := by
  have hlim := tendsto_dirichletFermionicSum_odd hp2 hd χ (-(d : ℤ)) k hA hBA ht
  rwa [neg_add_cancel, zpow_zero, mul_one,
    ← ultrametricEval_dirichletOzdenGenSeries hp2 hd χ x k hA hBA ht] at hlim

/-- `HasSum` expansion of `ultrametricEval (dirichletOzdenGenSeries χ x k A B) t`
(Theorem 7, Eq. (1.8) / equation 32, `main.tex:723–773`). -/
theorem tendsto_dirichletFermionicSum_hasSum (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) {A B x t : K} (k : ℕ) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ dirichletOzdenPolyVal χ n x k A B * (t ^ n / (n.factorial : K)))
      (PowerSeries.ultrametricEval (dirichletOzdenGenSeries χ x k A B) t) :=
  ((isBoundedPadic_dirichletOzdenGenSeries hp2 hd χ x k hA hBA).hasSum
    ((lt_div_iff₀' (zero_lt_one.trans_le (le_max_left 1 ‖x‖))).mpr ht)).congr_fun
    fun n ↦ by rw [coeff_dirichletOzdenGenSeries, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- `tsum` limit of `dirichletFermionicSum` at odd $d$ and $e = -d$. -/
theorem tendsto_dirichletFermionicSum_eq_tsum (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) {A B x t : K} (k : ℕ) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    Tendsto (fun N : ℕ ↦ dirichletFermionicSum p d χ (-(d : ℤ)) A B x t k N) atTop
      (𝓝 (∑' n : ℕ, dirichletOzdenPolyVal χ n x k A B * (t ^ n / (n.factorial : K)))) := by
  rw [(tendsto_dirichletFermionicSum_hasSum hp2 hd χ k hA hBA ht).tsum_eq]
  exact tendsto_dirichletFermionicSum_eq_ultrametricEval hp2 hd χ k hA hBA ht

/-- `Icc 1 d` evaluation of `dirichletOzdenGenSeries χ 0 k A B` for odd $d \ge 2$. -/
theorem ultrametricEval_dirichletOzdenGenSeries_zero_Icc (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hd2 : 2 ≤ d) (χ : DirichletCharacter K d) {A B t : K} (k : ℕ) (hA : A ≠ 0)
    (hBA : ‖B / A + 1‖ < 1) (ht : ‖t‖ < Padic.expRadius p) :
    PowerSeries.ultrametricEval (dirichletOzdenGenSeries χ 0 k A B) t =
      2 * (t / 2) ^ k * ∑ j ∈ Icc 1 d,
        (χ (j : ZMod d) * (B / A) ^ j * Padic.exp ((j : K) * t)) /
          (B ^ d * Padic.exp ((d : K) * t) - A ^ d) :=
  tendsto_nhds_unique
    (tendsto_dirichletFermionicSum_eq_ultrametricEval hp2 hd χ k hA hBA (by simpa using ht))
    (tendsto_dirichletFermionicSum_odd_Icc hp2 hd hd2 χ k hA hBA ht)

/-- `Icc 1 d` `HasSum` expansion of `dirichletOzdenNumber` for odd $d \ge 2$. -/
theorem hasSum_dirichletOzdenNumber_Icc (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d) (hd2 : 2 ≤ d)
    (χ : DirichletCharacter K d) {A B t : K} (k : ℕ) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ dirichletOzdenNumber χ n k A B * (t ^ n / (n.factorial : K)))
      (2 * (t / 2) ^ k * ∑ j ∈ Icc 1 d,
        (χ (j : ZMod d) * (B / A) ^ j * Padic.exp ((j : K) * t)) /
          (B ^ d * Padic.exp ((d : K) * t) - A ^ d)) :=
  (ultrametricEval_dirichletOzdenGenSeries_zero_Icc hp2 hd hd2 χ k hA hBA ht) ▸
    (tendsto_dirichletFermionicSum_hasSum hp2 hd χ k hA hBA (by simpa using ht)).congr_fun
      fun n ↦ by rw [dirichletOzdenNumber_def]

/-- `Icc 1 d` `tsum` limit of `dirichletFermionicSum` at $x = 0$, odd $d \ge 2$, and $e = -d$. -/
theorem tendsto_dirichletFermionicSum_odd_Icc_eq_tsum (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hd2 : 2 ≤ d) (χ : DirichletCharacter K d) {A B t : K} (k : ℕ) (hA : A ≠ 0)
    (hBA : ‖B / A + 1‖ < 1) (ht : ‖t‖ < Padic.expRadius p) :
    Tendsto (fun N : ℕ ↦ dirichletFermionicSum p d χ (-(d : ℤ)) A B 0 t k N) atTop
      (𝓝 (∑' n : ℕ, dirichletOzdenNumber χ n k A B * (t ^ n / (n.factorial : K)))) := by
  rw [(hasSum_dirichletOzdenNumber_Icc hp2 hd hd2 χ k hA hBA ht).tsum_eq]
  exact tendsto_dirichletFermionicSum_odd_Icc hp2 hd hd2 χ k hA hBA ht

/-- Odd-modulus distribution identity for `dirichletOzdenPolyVal` via the $p$-adic integral
(Theorem 8, `main.tex:796–857`). -/
theorem dirichletOzdenPolyVal_distribution_of_padic (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (n : ℕ) (x : K) (k : ℕ) {A B : K} (hA : A ≠ 0)
    (hBA : ‖B / A + 1‖ < 1) :
    dirichletOzdenPolyVal χ n x k A B =
      (d : K) ^ ((n : ℤ) - (k : ℤ)) *
        ∑ j ∈ range d,
          χ j * (B / A) ^ j * ozdenPolyVal n ((x + (j : K)) / (d : K)) k (A ^ d) (B ^ d) := by
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  have hM : 0 < max 1 ‖x‖ := zero_lt_one.trans_le (le_max_left 1 ‖x‖)
  set r : ℝ := Padic.expRadius p / max 1 ‖x‖
  have hr_pos : 0 < r := div_pos Padic.expRadius_pos hM
  have hBAd := norm_pow_div_pow_add_one_lt_one hd hBA
  have hmax_mul : ∀ j : ℕ, max 1 ‖(x + (j : K)) / (d : K)‖ * ‖(d : K)‖ ≤ max 1 ‖x‖ := fun j ↦ by
    rw [max_mul_of_nonneg _ _ (norm_nonneg _), one_mul, norm_div,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd_ne)]
    exact max_le ((IsUltrametricDist.norm_natCast_le_one K d).trans (le_max_left 1 ‖x‖))
      (norm_add_natCast_le_max_one x j)
  have hres_bdd : ∀ j : ℕ, PowerSeries.IsBoundedPadic r
      (rescale (d : K) (ozdenGenSeries ((x + (j : K)) / (d : K)) k (A ^ d) (B ^ d))) :=
    fun j ↦ isBoundedPadic_rescale_of_le hr_pos.le (by
      rw [le_div_iff₀' (zero_lt_one.trans_le (le_max_left 1 _)), ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hmax_mul j) hr_pos.le).trans_eq
        (mul_div_cancel₀ _ hM.ne'))
      (isBoundedPadic_ozdenGenSeries hp2 ((x + (j : K)) / (d : K)) k (pow_ne_zero d hA) hBAd)
  have hterm_bdd : ∀ j ∈ range d, PowerSeries.IsBoundedPadic r (C (χ j * (B / A) ^ j) *
      rescale (d : K) (ozdenGenSeries ((x + (j : K)) / (d : K)) k (A ^ d) (B ^ d))) :=
    fun j _ ↦ (PowerSeries.IsBoundedPadic.C _ _).mul hr_pos.le (hres_bdd j)
  have hmul := congrArg ((n.factorial : K) * ·)
    (PowerSeries.coeff_eq_of_ultrametricEval_eq (p := p) hr_pos le_rfl
      (isBoundedPadic_dirichletOzdenGenSeries hp2 hd χ x k hA hBA)
      ((PowerSeries.IsBoundedPadic.C _ ((d : K)⁻¹ ^ k)).mul hr_pos.le
        (isBoundedPadic_sum (range d) hr_pos.le hterm_bdd)) (fun t ht ↦ by
        have hxt : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p := (lt_div_iff₀' hM).mp ht
        have hdt_j : ∀ j : ℕ, max 1 ‖(x + (j : K)) / (d : K)‖ * ‖(d : K) * t‖ < Padic.expRadius p :=
          fun j ↦ by
            rw [norm_mul, ← mul_assoc]
            exact (mul_le_mul_of_nonneg_right (hmax_mul j) (norm_nonneg t)).trans_lt hxt
        have hlim1 := tendsto_dirichletFermionicSum_odd hp2 hd χ (-(d : ℤ)) k hA hBA hxt
        rw [neg_add_cancel, zpow_zero, mul_one] at hlim1
        rw [tendsto_nhds_unique
          (tendsto_dirichletFermionicSum_eq_ultrametricEval hp2 hd χ k hA hBA hxt) hlim1]
        rw [PowerSeries.ultrametricEval_mul (PowerSeries.IsBoundedPadic.C _ _)
            (isBoundedPadic_sum (range d) hr_pos.le hterm_bdd) ht, PowerSeries.ultrametricEval_C,
          ultrametricEval_sum (range d) hterm_bdd ht, Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [PowerSeries.ultrametricEval_mul (PowerSeries.IsBoundedPadic.C _ _) (hres_bdd j) ht,
          PowerSeries.ultrametricEval_C, ultrametricEval_rescale]
        have hF := fermionicIntegral_twistedExpCont_eq_ultrametricEval hp2 k (IsPPowerRoot.one p)
          (pow_ne_zero d hA) hBAd (hdt_j j)
        rw [twistedOzdenGenSeries_one_w] at hF
        rw [← hF, scaled_fermionicIntegral_twistedFermionicExpCont hp2 k (IsPPowerRoot.one p)
            (pow_ne_zero d hA) hBAd (hdt_j j), one_mul,
          show (x + (j : K)) / (d : K) * ((d : K) * t) = (x + (j : K)) * t by field_simp [hd_ne],
          show (d : K) * t / 2 = (d : K) * (t / 2) by ring, mul_pow, inv_pow]
        field_simp [pow_ne_zero k hd_ne]) n)
  rw [← dirichletOzdenPolyVal_def] at hmul
  rw [hmul, PowerSeries.coeff_C_mul, map_sum, mul_left_comm, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    show (n.factorial : K) * (χ j * (B / A) ^ j * ((d : K) ^ n *
          coeff n (ozdenGenSeries ((x + (j : K)) / (d : K)) k (A ^ d) (B ^ d)))) =
      χ j * (B / A) ^ j * (d : K) ^ n * ((n.factorial : K) *
        coeff n (ozdenGenSeries ((x + (j : K)) / (d : K)) k (A ^ d) (B ^ d))) by ring,
    ← ozdenPolyVal_def, zpow_sub₀ hd_ne, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  ring

end CompleteDirichlet

end DirichletBridges

section Counterexamples

/-- Primitive quadratic Dirichlet character modulo $5$ valued in $\mathbb{Q}_3$. -/
@[expose] noncomputable def dirichletCharFivePadicThree : DirichletCharacter ℚ_[3] 5 :=
  (MulChar.ofUnitHom {
    toFun := fun u ↦ if (u : ZMod 5) = 1 ∨ (u : ZMod 5) = 4 then (1 : ℤˣ) else -1
    map_one' := by decide
    map_mul' := fun u v ↦ by revert u v; decide }).ringHomComp (Int.castRingHom ℚ_[3])

private lemma dirichletCharFivePadicThree_unit (a : ℕ) (ha : a.Coprime 5) :
    dirichletCharFivePadicThree (a : ZMod 5) =
      if (a : ZMod 5) = 1 ∨ (a : ZMod 5) = 4 then 1 else -1 := by
  rw [dirichletCharFivePadicThree, MulChar.ringHomComp_apply, ← ZMod.coe_unitOfCoprime a ha,
    MulChar.ofUnitHom_coe]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, ZMod.coe_unitOfCoprime]
  by_cases h : (a : ZMod 5) = 1 ∨ (a : ZMod 5) = 4
  · simp only [h, ite_true, Units.val_one, map_one]
  · simp only [h, ite_false, Units.val_neg, Units.val_one, map_neg, map_one]

private lemma dirichletCharFivePadicThree_nat (j : ℕ) :
    dirichletCharFivePadicThree (j : ZMod 5) =
      if j % 5 = 0 then (0 : ℚ_[3]) else if j % 5 = 1 ∨ j % 5 = 4 then 1 else -1 := by
  by_cases hj : j % 5 = 0
  · have h0 : (j : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff j 5).mpr (Nat.dvd_of_mod_eq_zero hj)
    simp [hj, h0, MulChar.map_nonunit _ (by decide : ¬ IsUnit (0 : ZMod 5))]
  · have hcop : j.Coprime 5 := Nat.Coprime.symm
      ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (Nat.dvd_iff_mod_eq_zero.not.mpr hj))
    rw [dirichletCharFivePadicThree_unit j hcop]
    have hmod : ((j : ZMod 5) = 1 ∨ (j : ZMod 5) = 4) ↔ j % 5 = 1 ∨ j % 5 = 4 := by
      rw [show (1 : ZMod 5) = ((1 : ℕ) : ZMod 5) from rfl,
        show (4 : ZMod 5) = ((4 : ℕ) : ZMod 5) from rfl,
        ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff']
    simp [hj, hmod]

/-- Definitional unfolding of `dirichletCharFivePadicThree`. -/
theorem dirichletCharFivePadicThree_def :
    dirichletCharFivePadicThree =
      (MulChar.ofUnitHom {
        toFun := fun u ↦ if (u : ZMod 5) = 1 ∨ (u : ZMod 5) = 4 then (1 : ℤˣ) else -1
        map_one' := by decide
        map_mul' := fun u v ↦ by revert u v; decide }).ringHomComp (Int.castRingHom ℚ_[3]) :=
  rfl

/-- Pointwise evaluation of `dirichletCharFivePadicThree` on `ZMod 5`. -/
@[simp, grind =]
theorem dirichletCharFivePadicThree_apply (x : ZMod 5) :
    dirichletCharFivePadicThree x =
      if x = 0 then (0 : ℚ_[3]) else if x = 1 ∨ x = 4 then 1 else -1 := by
  rcases (by revert x; decide : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) with
      rfl | rfl | rfl | rfl | rfl
  · rw [show (0 : ZMod 5) = ((0 : ℕ) : ZMod 5) from rfl, dirichletCharFivePadicThree_nat 0]; simp
  · rw [show (1 : ZMod 5) = ((1 : ℕ) : ZMod 5) from rfl, dirichletCharFivePadicThree_nat 1]
    simp [show (1 : ZMod 5) ≠ 0 by decide]
  · rw [show (2 : ZMod 5) = ((2 : ℕ) : ZMod 5) from rfl, dirichletCharFivePadicThree_nat 2]
    simp [show (2 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 1 ∧ (2 : ZMod 5) ≠ 4 by decide]
  · rw [show (3 : ZMod 5) = ((3 : ℕ) : ZMod 5) from rfl, dirichletCharFivePadicThree_nat 3]
    simp [show (3 : ZMod 5) ≠ 0 ∧ (3 : ZMod 5) ≠ 1 ∧ (3 : ZMod 5) ≠ 4 by decide]
  · rw [show (4 : ZMod 5) = ((4 : ℕ) : ZMod 5) from rfl, dirichletCharFivePadicThree_nat 4]
    simp [show (4 : ZMod 5) ≠ 0 by decide]

private lemma dirichletCharFivePadicThree_conductor :
    dirichletCharFivePadicThree.conductor = 5 := by
  refine DirichletCharacter.conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply
    (p := 5) (k := 1) (a := 1) (b := 2) (by decide) dirichletCharFivePadicThree
    isCoprime_one_left ⟨-2, 1, by norm_num⟩ (by norm_num) ?_
  rw [show dirichletCharFivePadicThree (1 : ℤ) = dirichletCharFivePadicThree 1 from rfl,
    show dirichletCharFivePadicThree (2 : ℤ) = dirichletCharFivePadicThree 2 from rfl,
    dirichletCharFivePadicThree_apply, dirichletCharFivePadicThree_apply]
  simp [show (1 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 1 ∧ (2 : ZMod 5) ≠ 4 by decide]
  norm_num

private lemma dirichletCharFivePadicThree_sum_Icc (hp3 : Fact (Nat.Prime 3)) :
    (2 : ℚ_[3]) * ((0 : ℚ_[3]) / 2) ^ 0 * ∑ j ∈ Icc (1 : ℕ) 5,
      (dirichletCharFivePadicThree (j : ZMod 5) * ((4 : ℚ_[3]) / 2) ^ j *
          Padic.exp ((j : ℚ_[3]) * 0)) /
        ((4 : ℚ_[3]) ^ 5 * Padic.exp ((5 : ℚ_[3]) * 0) - (2 : ℚ_[3]) ^ 5) = 3 / 248 := by
  rw [show Icc (1 : ℕ) 5 = Finset.Ico 1 6 by rfl, Finset.sum_Ico_succ_top (by decide),
    Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
    Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide), Finset.Ico_self,
    Finset.sum_empty]
  simp only [dirichletCharFivePadicThree_nat, mul_zero, Padic.exp_zero]; norm_num

/-- Explicit $\mathbb{Q}_3$ witness at `(p, d, A, B, k, x, t) = (3, 5, 2, 4, 1, 0, 9)` showing that
outer exponent `e = 1 - d` converges to twice the nonzero `Icc 1 5` closed form (`2 * S ≠ S`). -/
theorem dirichletFermionicSum_one_sub_d_counterexample_padic_three :
    have inst3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    let S : ℚ_[3] := (2 : ℚ_[3]) * ((9 : ℚ_[3]) / 2) ^ 1 * ∑ j ∈ Icc (1 : ℕ) 5,
      (dirichletCharFivePadicThree (j : ZMod 5) * ((4 : ℚ_[3]) / 2) ^ j *
          Padic.exp ((j : ℚ_[3]) * 9)) /
        ((4 : ℚ_[3]) ^ 5 * Padic.exp ((5 : ℚ_[3]) * 9) - (2 : ℚ_[3]) ^ 5)
    Odd 5 ∧ Nat.Coprime 3 5 ∧ ‖(4 : ℚ_[3]) / 2 + 1‖ < 1 ∧ ‖(9 : ℚ_[3])‖ < Padic.expRadius 3 ∧
      dirichletCharFivePadicThree.conductor = 5 ∧
      Tendsto (fun N : ℕ ↦
          dirichletFermionicSum 3 5 dirichletCharFivePadicThree (1 - 5 : ℤ) 2 4 0 9 1 N) atTop
        (𝓝 (2 * S)) ∧
      S ≠ 0 ∧ 2 * S ≠ S := by
  have inst3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  dsimp only
  set S : ℚ_[3] := (2 : ℚ_[3]) * ((9 : ℚ_[3]) / 2) ^ 1 * ∑ j ∈ Icc (1 : ℕ) 5,
    (dirichletCharFivePadicThree (j : ZMod 5) * ((4 : ℚ_[3]) / 2) ^ j *
        Padic.exp ((j : ℚ_[3]) * 9)) /
      ((4 : ℚ_[3]) ^ 5 * Padic.exp ((5 : ℚ_[3]) * 9) - (2 : ℚ_[3]) ^ 5)
  have hodd : Odd 5 := ⟨2, by norm_num⟩
  have hBA : ‖(4 : ℚ_[3]) / 2 + 1‖ < 1 := by
    rw [show (4 : ℚ_[3]) / 2 + 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num
  have h9_norm : ‖(9 : ℚ_[3])‖ = 1 / 9 := by
    rw [show (9 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) ^ 2 by norm_num, norm_pow, Padic.norm_p]; norm_num
  have h9_rad : ‖(9 : ℚ_[3])‖ < Padic.expRadius 3 := by
    rw [h9_norm]
    exact (by norm_num : (1 / 9 : ℝ) < (3 : ℝ)⁻¹).trans (Padic.inv_lt_expRadius (by decide))
  have htend_base := tendsto_dirichletFermionicSum_odd_Icc (p := 3) (by decide) hodd (by decide)
    dirichletCharFivePadicThree (A := (2 : ℚ_[3])) (B := (4 : ℚ_[3])) (t := (9 : ℚ_[3])) 1
    (by norm_num) hBA h9_rad
  have htend : Tendsto (fun N : ℕ ↦
      dirichletFermionicSum 3 5 dirichletCharFivePadicThree (1 - 5 : ℤ) 2 4 0 9 1 N) atTop
      (𝓝 (2 * S)) := by
    refine (htend_base.const_mul (2 : ℚ_[3])).congr fun N ↦ ?_
    simp only [dirichletFermionicSum_def]
    rw [show (2 : ℚ_[3]) ^ (1 - 5 : ℤ) = 2 * (2 : ℚ_[3]) ^ (-(5 : ℤ)) by norm_num]; ring
  have hS_ne : S ≠ 0 := by
    have hBAd : ‖(4 : ℚ_[3]) ^ 5 / (2 : ℚ_[3]) ^ 5 + 1‖ < 1 :=
      norm_pow_div_pow_add_one_lt_one hodd hBA
    have h45_rad : ‖(5 : ℚ_[3]) * 9‖ < Padic.expRadius 3 := by
      rw [show (5 : ℚ_[3]) = ((5 : ℕ) : ℚ_[3]) by norm_num, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one ℚ_[3] 5)).trans_lt h9_rad
    have hden_ne : (4 : ℚ_[3]) ^ 5 * Padic.exp ((5 : ℚ_[3]) * 9) - (2 : ℚ_[3]) ^ 5 ≠ 0 := by
      simpa only [one_mul, Nat.cast_ofNat] using torsion_mul_exp_sub_ne_zero (p := 3) (by decide)
        (IsPPowerRoot.one 3) (by norm_num : (2 : ℚ_[3]) ^ 5 ≠ 0) hBAd h45_rad
    set num : ℚ_[3] := ∑ j ∈ Icc (1 : ℕ) 5,
      dirichletCharFivePadicThree (j : ZMod 5) * ((4 : ℚ_[3]) / 2) ^ j * Padic.exp ((j : ℚ_[3]) * 9)
    have hnum0 : ∑ j ∈ Icc (1 : ℕ) 5,
        dirichletCharFivePadicThree (j : ZMod 5) * ((4 : ℚ_[3]) / 2) ^ j = 6 := by
      rw [show Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} from by decide]
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
        Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
        Finset.sum_singleton, dirichletCharFivePadicThree_nat]
      norm_num
    have hdiff_le : ‖num - 6‖ ≤ 1 / 9 := by
      have hsub : num - 6 = ∑ j ∈ Icc (1 : ℕ) 5,
          dirichletCharFivePadicThree (j : ZMod 5) * ((4 : ℚ_[3]) / 2) ^ j *
            (Padic.exp ((j : ℚ_[3]) * 9) - 1) := by
        rw [← hnum0, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ ↦ ?_
      have hj9_le : ‖(j : ℚ_[3]) * 9‖ ≤ 1 / 9 := by
        rw [norm_mul, h9_norm]
        exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one ℚ_[3] j)
      have hj9_rad : ‖(j : ℚ_[3]) * 9‖ < Padic.expRadius 3 := by
        exact hj9_le.trans_lt (h9_norm ▸ h9_rad)
      have hcoef_le : ‖dirichletCharFivePadicThree (j : ZMod 5) * ((4 : ℚ_[3]) / 2) ^ j‖ ≤ 1 := by
        have h2 : ((4 : ℚ_[3]) / 2) = ((2 : ℕ) : ℚ_[3]) := by norm_num
        have hchi_le : ‖dirichletCharFivePadicThree (j : ZMod 5)‖ ≤ 1 := by
          rw [dirichletCharFivePadicThree_nat]; split_ifs <;> simp
        rw [norm_mul, h2, norm_pow]
        exact (mul_le_of_le_one_left (by positivity) hchi_le).trans
          (pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[3] 2))
      rw [norm_mul, Padic.norm_exp_sub_one_eq hj9_rad]
      exact mul_le_of_le_one_left (norm_nonneg _) hcoef_le |>.trans hj9_le
    have h6_norm : ‖(6 : ℚ_[3])‖ = 1 / 3 := by
      rw [show (6 : ℚ_[3]) = (2 : ℚ_[3]) * ((3 : ℕ) : ℚ_[3]) by norm_num, norm_mul,
        norm_two_eq_one_of_ne_two (p := 3) (by decide), Padic.norm_p]; norm_num
    have hnum_ne : num ≠ 0 := fun h0 ↦ by
      rw [h0, zero_sub, norm_neg, h6_norm] at hdiff_le; norm_num at hdiff_le
    have hS_eq : S =
        9 * (num / ((4 : ℚ_[3]) ^ 5 * Padic.exp ((5 : ℚ_[3]) * 9) - (2 : ℚ_[3]) ^ 5)) := by
      dsimp only [S, num]; rw [← Finset.sum_div]; ring
    rw [hS_eq]
    exact mul_ne_zero (by norm_num) (div_ne_zero hnum_ne hden_ne)
  exact ⟨hodd, by decide, hBA, h9_rad, dirichletCharFivePadicThree_conductor, htend, hS_ne,
    fun heq ↦ hS_ne (by linear_combination heq)⟩

end Counterexamples

section RationalCorollariesAndWitnesses

section RationalCorollaries

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CharZero K] [CompleteSpace K]

/-- Rational/integral `(a, b, β)` form of untwisted exponential integral evaluation. -/
theorem fermionicIntegral_twistedExpCont_ratPow_eq_ultrametricEval (hp2 : p ≠ 2) (k b : ℕ)
    {a : ℚ} (ha : a ≠ 0) {β t : K} (hβ : ‖β ^ b / (a : K) ^ b + 1‖ < 1)
    (ht0 : max 1 ‖(0 : K)‖ * ‖t‖ < Padic.expRadius p) :
    (a : K) ^ (-(b : ℤ)) * (t / 2) ^ k *
        fermionicIntegral p hp2 (K := K) (twistedFermionicExpCont (IsPPowerRoot.one p) hβ ht0) =
      PowerSeries.ultrametricEval (ozdenGenSeries (0 : K) k ((a : K) ^ b) (β ^ b)) t := by
  simpa only [zpow_neg, zpow_natCast] using
    fermionicIntegral_twistedExpCont_eq_ultrametricEval_ozdenGenSeries hp2 k
      (pow_ne_zero b (Rat.cast_ne_zero.mpr ha)) hβ ht0

/-- Rational/integral `(a, b, β)` form of untwisted `HasSum` expansion. -/
theorem hasSum_fermionicIntegral_twistedExpCont_ratPow_ozdenNumber (hp2 : p ≠ 2) (k b : ℕ)
    {a : ℚ} (ha : a ≠ 0) {β t : K} (hβ : ‖β ^ b / (a : K) ^ b + 1‖ < 1)
    (ht0 : max 1 ‖(0 : K)‖ * ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ ozdenNumber n k ((a : K) ^ b) (β ^ b) * (t ^ n / (n.factorial : K)))
      ((a : K) ^ (-(b : ℤ)) * (t / 2) ^ k * fermionicIntegral p hp2 (K := K)
        (twistedFermionicExpCont (IsPPowerRoot.one p) hβ ht0)) := by
  simpa only [zpow_neg, zpow_natCast] using
    hasSum_fermionicIntegral_twistedExpCont_ozdenNumber hp2 k
      (pow_ne_zero b (Rat.cast_ne_zero.mpr ha)) hβ ht0

/-- Rational/integral `(a, b, β)` form of `fermionicIntegral_twistedPowCont_eq`. -/
theorem fermionicIntegral_twistedPowCont_ratPow_eq (hp2 : p ≠ 2) (k n b : ℕ) {a : ℚ}
    (ha : a ≠ 0) (β x : K) (hβ : ‖β ^ b / (a : K) ^ b + 1‖ < 1) :
    fermionicIntegral p hp2 (K := K)
        (twistedPowCont 1 ((a : K) ^ b) (β ^ b) x (IsPPowerRoot.one p) hβ n) =
      (2 : K) ^ k * (a : K) ^ b * ((n.factorial : K) / ((n + k).factorial : K)) *
        ozdenPolyVal (n + k) x k ((a : K) ^ b) (β ^ b) :=
  fermionicIntegral_twistedPowCont_eq hp2 k n x (pow_ne_zero b (Rat.cast_ne_zero.mpr ha)) hβ

/-- Rational/integral `(a, b, β)` form of $h$-fold iterated moment formula with $a^{-h b}$. -/
theorem iteratedFermionicIntegral_multiTwistedPowCont_ratPow_eq (hp2 : p ≠ 2) (h k n b : ℕ)
    {w : K} {a : ℚ} (ha : a ≠ 0) (β x : K) (hw : IsPPowerRoot p w)
    (hβ : ‖β ^ b / (a : K) ^ b + 1‖ < 1) :
    (a : K) ^ (-((b * h : ℕ) : ℤ)) * (2 : K)⁻¹ ^ (k * h) *
        iteratedFermionicIntegral p hp2 (K := K) h
          (multiTwistedPowCont h w ((a : K) ^ b) (β ^ b) x hw hβ n) =
      multiTwistedOzdenPolyVal (n + k * h) h w x k ((a : K) ^ b) (β ^ b) /
        (((k * h).factorial : K) * ((n + k * h).choose (k * h) : K)) := by
  rw [zpow_neg, zpow_natCast, pow_mul, ← inv_pow]
  exact iteratedFermionicIntegral_multiTwistedPowCont_eq hp2 h k n x hw
    (pow_ne_zero b (Rat.cast_ne_zero.mpr ha)) hβ

/-- Rational/integral `(a, b, β)` form of `tendsto_dirichletFermionicSum_eq_ultrametricEval`. -/
theorem tendsto_dirichletFermionicSum_ratPow_eq_ultrametricEval (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (b k : ℕ) {a : ℚ} (ha : a ≠ 0) {β x t : K}
    (hβ : ‖β ^ b / (a : K) ^ b + 1‖ < 1) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    Tendsto (fun N : ℕ ↦
        dirichletFermionicSum p d χ (-(d : ℤ)) ((a : K) ^ b) (β ^ b) x t k N) atTop
      (𝓝 (PowerSeries.ultrametricEval (dirichletOzdenGenSeries χ x k ((a : K) ^ b) (β ^ b)) t)) :=
  tendsto_dirichletFermionicSum_eq_ultrametricEval hp2 hd χ k
    (pow_ne_zero b (Rat.cast_ne_zero.mpr ha)) hβ ht

/-- Rational/integral `(a, b, β)` form of `tendsto_dirichletFermionicSum_hasSum`. -/
theorem tendsto_dirichletFermionicSum_ratPow_hasSum (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (b k : ℕ) {a : ℚ} (ha : a ≠ 0) {β x t : K}
    (hβ : ‖β ^ b / (a : K) ^ b + 1‖ < 1) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦
        dirichletOzdenPolyVal χ n x k ((a : K) ^ b) (β ^ b) * (t ^ n / (n.factorial : K)))
      (PowerSeries.ultrametricEval (dirichletOzdenGenSeries χ x k ((a : K) ^ b) (β ^ b)) t) :=
  tendsto_dirichletFermionicSum_hasSum hp2 hd χ k (pow_ne_zero b (Rat.cast_ne_zero.mpr ha)) hβ ht

end RationalCorollaries

section NonVacuityWitnesses

/-- Joint $\mathbb{Q}_3$ non-vacuity witness at the Euler parameters `(A, B) = (1, -1)`. -/
theorem exists_padic_three_euler_witness :
    have inst3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ hBA : ‖(-1 : ℚ_[3]) / 1 + 1‖ < 1,
      fermionicIntegral 3 (by decide) (K := ℚ_[3])
          (twistedPowCont 1 1 (-1) 0 (IsPPowerRoot.one 3) hBA 1) = 1 / 2 ∧
      (1 / 2 : ℚ_[3]) ≠ 0 ∧
      (1 : ℚ_[3])⁻¹ ^ 2 * (2 : ℚ_[3])⁻¹ ^ (1 * 2) *
          iteratedFermionicIntegral 3 (by decide) (K := ℚ_[3]) 2
            (multiTwistedPowCont 2 1 1 (-1) 1 (IsPPowerRoot.one 3) hBA 0) = 1 / 4 ∧
      multiTwistedOzdenPolyVal (0 + 1 * 2) 2 (1 : ℚ_[3]) 1 1 1 (-1) /
          (((1 * 2).factorial : ℚ_[3]) * ((0 + 1 * 2).choose (1 * 2) : ℚ_[3])) = 1 / 4 ∧
      (1 / 4 : ℚ_[3]) ≠ 0 := by
  have inst3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hBA : ‖(-1 : ℚ_[3]) / 1 + 1‖ < 1 := by norm_num
  have hrhs10 : multiTwistedOzdenPolyVal (0 + 1 * 2) 2 (1 : ℚ_[3]) 1 1 1 (-1) /
      (((1 * 2).factorial : ℚ_[3]) * ((0 + 1 * 2).choose (1 * 2) : ℚ_[3])) = 1 / 4 := by
    rw [zero_add, multiTwistedOzdenPolyVal_mul_self 2 (1 : ℚ_[3]) 1 (by norm_num)]; norm_num
  exact ⟨hBA, by rw [fermionicIntegral_twistedPowCont_eq (p := 3) (by decide) 0 1 (0 : ℚ_[3])
      one_ne_zero hBA]; simp only [pow_zero, mul_one, add_zero, Nat.factorial_one, Nat.cast_one,
        div_one, one_mul, ozdenPolyVal_euler, Polynomial.euler_one, map_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, zero_sub]; norm_num,
    by norm_num, (iteratedFermionicIntegral_multiTwistedPowCont_eq (p := 3) (by decide) 2 1 0
      (w := (1 : ℚ_[3])) (A := 1) (B := -1) (1 : ℚ_[3]) (IsPPowerRoot.one 3)
      one_ne_zero hBA).trans hrhs10, hrhs10, by norm_num⟩

/-- Joint $\mathbb{Q}_3$ non-vacuity witness at `(A, B) = (2, 4)`. -/
theorem exists_padic_three_two_four_witness :
    have inst3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ hBA : ‖(4 : ℚ_[3]) / 2 + 1‖ < 1,
      fermionicIntegral 3 (by decide) (K := ℚ_[3])
          (twistedPowCont 1 2 4 1 (IsPPowerRoot.one 3) hBA 0) = 2 ∧
      (2 : ℚ_[3]) ≠ 0 ∧
      (2 : ℚ_[3])⁻¹ ^ 2 * (2 : ℚ_[3])⁻¹ ^ (1 * 2) *
          iteratedFermionicIntegral 3 (by decide) (K := ℚ_[3]) 2
            (multiTwistedPowCont 2 1 2 4 1 (IsPPowerRoot.one 3) hBA 0) = 1 / 4 ∧
      multiTwistedOzdenPolyVal (0 + 1 * 2) 2 (1 : ℚ_[3]) 1 1 2 4 /
          (((1 * 2).factorial : ℚ_[3]) * ((0 + 1 * 2).choose (1 * 2) : ℚ_[3])) = 1 / 4 ∧
      (1 / 4 : ℚ_[3]) ≠ 0 ∧
      Tendsto (fun N : ℕ ↦
          dirichletFermionicSum 3 5 dirichletCharFivePadicThree (-(5 : ℤ)) 2 4 0 0 0 N) atTop
        (𝓝 (PowerSeries.ultrametricEval
          (dirichletOzdenGenSeries dirichletCharFivePadicThree 0 0 2 4) 0)) ∧
      PowerSeries.ultrametricEval
        (dirichletOzdenGenSeries dirichletCharFivePadicThree 0 0 2 4) 0 = 3 / 248 ∧
      (3 / 248 : ℚ_[3]) ≠ 0 := by
  have inst3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hBA : ‖(4 : ℚ_[3]) / 2 + 1‖ < 1 := by
    rw [show (4 : ℚ_[3]) / 2 + 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num
  have hrhs10 : multiTwistedOzdenPolyVal (0 + 1 * 2) 2 (1 : ℚ_[3]) 1 1 2 4 /
      (((1 * 2).factorial : ℚ_[3]) * ((0 + 1 * 2).choose (1 * 2) : ℚ_[3])) = 1 / 4 := by
    rw [zero_add, multiTwistedOzdenPolyVal_mul_self 2 (1 : ℚ_[3]) 1 (by norm_num)]; norm_num
  have ht0 : max 1 ‖(0 : ℚ_[3])‖ * ‖(0 : ℚ_[3])‖ < Padic.expRadius 3 := by
    simpa only [norm_zero, mul_zero] using Padic.expRadius_pos (p := 3)
  exact ⟨hBA, by rw [fermionicIntegral_twistedPowCont_eq (p := 3) (by decide) 1 0 (1 : ℚ_[3])
      (by norm_num) hBA, zero_add, show ozdenPolyVal 1 (1 : ℚ_[3]) 1 2 4 =
        multiTwistedOzdenPolyVal (1 * 1) 1 1 1 1 2 4 by rfl,
      multiTwistedOzdenPolyVal_mul_self 1 (1 : ℚ_[3]) 1 (by norm_num)]; norm_num,
    by norm_num, (iteratedFermionicIntegral_multiTwistedPowCont_eq (p := 3) (by decide) 2 1 0
      (w := (1 : ℚ_[3])) (A := 2) (B := 4) (1 : ℚ_[3]) (IsPPowerRoot.one 3)
      (by norm_num) hBA).trans hrhs10, hrhs10, by norm_num,
    tendsto_dirichletFermionicSum_eq_ultrametricEval (p := 3) (by decide) (d := 5) ⟨2, by norm_num⟩
      dirichletCharFivePadicThree (A := (2 : ℚ_[3])) (B := 4) (x := 0) (t := 0) 0
      (by norm_num) hBA ht0,
    by rw [ultrametricEval_dirichletOzdenGenSeries_zero_Icc (p := 3) (by decide) (d := 5)
        ⟨2, by norm_num⟩ (by decide) dirichletCharFivePadicThree (A := (2 : ℚ_[3])) (B := 4)
        (t := 0) 0 (by norm_num) hBA (by simpa only [norm_zero] using Padic.expRadius_pos (p := 3))]
       exact @dirichletCharFivePadicThree_sum_Icc inst3,
    by norm_num⟩

/-- Joint $\mathbb{C}_3$ non-vacuity witness with a nontrivial primitive $3$-rd root of unity
`w : ℂ_[3]` (`w ≠ 1`, `IsPPowerRoot 3 w`, `‖w - 1‖ < 1`), `(h, k, w, A, B, x) = (2, 1, w, 2, 4, 1)`
for all `n` and nonzero integral at `n = 0`. -/
theorem exists_padicComplex_three_theorem_ten_witness :
    have inst3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ (w : ℂ_[3]) (hw : IsPPowerRoot 3 w) (hBA : ‖(4 : ℂ_[3]) / 2 + 1‖ < 1),
      w ≠ 1 ∧ w ^ 3 = 1 ∧ ‖w - 1‖ < 1 ∧
      (∀ n : ℕ,
        (2 : ℂ_[3])⁻¹ ^ 2 * (2 : ℂ_[3])⁻¹ ^ (1 * 2) *
            iteratedFermionicIntegral 3 (by decide) (K := ℂ_[3]) 2
              (multiTwistedPowCont 2 w 2 4 1 hw hBA n) =
          multiTwistedOzdenPolyVal (n + 1 * 2) 2 w 1 1 2 4 /
            (((1 * 2).factorial : ℂ_[3]) * ((n + 1 * 2).choose (1 * 2) : ℂ_[3]))) ∧
      iteratedFermionicIntegral 3 (by decide) (K := ℂ_[3]) 2
          (multiTwistedPowCont 2 w 2 4 1 hw hBA 0) ≠ 0 := by
  have inst3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨w, hw_root⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℂ_[3]) fun h ↦ by
      have h2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℂ_[3]).natDegree = 2 := by
        compute_degree!
      have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h.le; omega
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hw_root
  have hw_pow : w ^ 3 = 1 := by linear_combination (w - 1) * hw_root
  have hw : IsPPowerRoot 3 w := ⟨1, by simpa only [pow_one] using hw_pow⟩
  have hBA : ‖(4 : ℂ_[3]) / 2 + 1‖ < 1 := by
    rw [show (4 : ℂ_[3]) / 2 + 1 = ((3 : ℕ) : ℂ_[3]) by norm_num,
      TauCeti.norm_natCast_eq_norm_padic (p := 3), Padic.norm_p]; norm_num
  have hthm10 : ∀ n : ℕ, (2 : ℂ_[3])⁻¹ ^ 2 * (2 : ℂ_[3])⁻¹ ^ (1 * 2) *
      iteratedFermionicIntegral 3 (by decide) (K := ℂ_[3]) 2
        (multiTwistedPowCont 2 w 2 4 1 hw hBA n) =
      multiTwistedOzdenPolyVal (n + 1 * 2) 2 w 1 1 2 4 /
        (((1 * 2).factorial : ℂ_[3]) * ((n + 1 * 2).choose (1 * 2) : ℂ_[3])) := fun n ↦
    iteratedFermionicIntegral_multiTwistedPowCont_eq (p := 3) (by decide) 2 1 n (1 : ℂ_[3])
      hw (by norm_num) hBA
  exact ⟨w, hw, hBA, fun h ↦ by rw [h] at hw_root; exact (by norm_num :
      (1 : ℂ_[3]) ^ 2 + 1 + 1 ≠ 0) hw_root, hw_pow, hw.norm_sub_one_lt_one, hthm10, fun h0 ↦ by
    have hne := torsion_mul_ne_of_norm_add_one_lt_one (p := 3) (by decide) hw (by norm_num) hBA
    have heq := hthm10 0; rw [h0, mul_zero] at heq
    rw [zero_add, multiTwistedOzdenPolyVal_mul_self 2 (1 : ℂ_[3]) 1 hne, show (1 * 2 : ℕ) = 2 by
        ring, Nat.choose_self, Nat.cast_one, mul_one, Nat.factorial_two, Nat.cast_ofNat,
      mul_div_cancel_left₀ _ (by norm_num)] at heq
    exact pow_ne_zero 2 (div_ne_zero (by norm_num) (sub_ne_zero.mpr hne)) heq.symm⟩

end NonVacuityWitnesses

end RationalCorollariesAndWitnesses

end Papers.arxiv_1201_1315
