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
public import Papers.arxiv_1201_1315.OzdenSeries

import Papers.arxiv_1201_1315.OzdenIdentities
import Papers.arxiv_1201_1315.ProfiniteDirichlet

/-!
# Ultrametric Bridges, Witt-Type Moment Formulas, and $p$-Adic Integral Proofs

For an odd prime $p \ne 2$ and complete ultrametric field extension $K / \mathbb{Q}_p$
(including $\mathbb{Q}_p$ and $\mathbb{C}_p$), this module proves the ultrametric convergence,
generating-series (`ultrametricEval` / `HasSum`), and Witt-type moment bridges connecting
`FermionicCore.lean` with `OzdenSeries.lean` and `OzdenIdentities.lean`
(`main.tex`, `arXiv:1201.1315v1`).

## Main declarations

* **Non-singularity**: `norm_div_eq_one_of_norm_add_one_lt_one`, `norm_eq_of_norm_add_one_lt_one`,
  `right_ne_zero_of_norm_div_add_one_lt_one`, `norm_torsion_mul_div_sub_one_eq_one`,
  `norm_torsion_mul_sub_eq`, `torsion_mul_ne_of_norm_add_one_lt_one`.
* **Bounded series & EGF**: `isBoundedPadic_ozdenReducedSeries`,
  `isBoundedPadic_ozdenFactorSeries`, `isBoundedPadic_multiTwistedOzdenGenSeries`,
  `ultrametricEval_ozdenFactorSeries`, `ultrametricEval_multiTwistedOzdenGenSeries`,
  `iteratedFermionicIntegral_multiTwistedExpCont_eq_ultrametricEval`,
  `hasSum_iteratedFermionicIntegral_multiTwistedExpCont_ozdenPolyVal`,
  `fermionicIntegral_twistedExpCont_eq_ultrametricEval_ozdenGenSeries`,
  `hasSum_fermionicIntegral_twistedExpCont_ozdenNumber`,
  `fermionicIntegral_twistedExpCont_eq_ultrametricEval_twistedOzdenGenSeries`.
* **Witt moment formulas**: `iteratedFermionicIntegral_multiTwistedPowCont_eq`,
  `iteratedFermionicIntegral_multiTwistedPowCont_zero_eq`,
  `fermionicIntegral_twistedPowCont_twisted_eq`, `fermionicIntegral_twistedPowCont_zero_eq`,
  `fermionicIntegral_untwistedPowCont_zero_eq`, `fermionicIntegral_twistedPowCont_eq`,
  `fermionicIntegral_twistedPowCont_zero_add_eq`, `fermionicIntegral_twistedPowCont_zero_sub_eq`.
* **Integral proofs**: `ozdenPolyVal_add_div_choose_eq_sum_of_padic`,
  `ozdenPolyVal_one_sub_inv_add_of_padic`, `fermionicIntegral_neg_one_sub_literal_ne_padic_three`,
  `ozdenPolyVal_add_distribution_of_padic`, `ozdenPolyVal_distribution_of_padic`,
  `add_sum_pow_eq_sum_piAntidiag`, `multiTwistedOzdenNumber_eq_sum_piAntidiag_of_padic`,
  `multiTwistedOzdenPolyVal_eq_sum_piAntidiag_of_padic`.

## Source correspondence

- `Theorems 1–6` (`lines 463–674`):
  `fermionicIntegral_twistedExpCont_eq_ultrametricEval_ozdenGenSeries`,
  `hasSum_fermionicIntegral_twistedExpCont_ozdenNumber`,
  `fermionicIntegral_twistedPowCont_zero_add_eq`, `fermionicIntegral_twistedPowCont_zero_sub_eq`,
  `fermionicIntegral_twistedPowCont_eq`, `ozdenPolyVal_add_div_choose_eq_sum_of_padic`,
  `ozdenPolyVal_one_sub_inv_add_of_padic`, `fermionicIntegral_neg_one_sub_literal_ne_padic_three`,
  `ozdenPolyVal_add_distribution_of_padic`, `ozdenPolyVal_distribution_of_padic`.
- `Section 2` (`Eqs. (2.3)–(2.8)`, `Definition 3`, `Theorems 9–11`, `lines 905–1197`):
  `iteratedFermionicIntegral_multiTwistedExpCont_eq_ultrametricEval`,
  `iteratedFermionicIntegral_multiTwistedPowCont_eq`, `add_sum_pow_eq_sum_piAntidiag`,
  `multiTwistedOzdenNumber_eq_sum_piAntidiag_of_padic`,
  `multiTwistedOzdenPolyVal_eq_sum_piAntidiag_of_padic`.

## Formalization notes

- **Reflection (`main.tex:612`)**: substituting `y ↦ -1 - y` in `(1 - x + y)^n` yields `(x + y)^n`,
  not `(x - 1 + y)^n` with exponent `-b y` (`fermionicIntegral_neg_one_sub_literal_ne_padic_three`).
- **Multinomials (`Theorems 9 & 11`)**: single-integral factors have order `1` and shift `k`, not
  `(h)` and `k h` (`multiTwistedOzdenNumber_eq_sum_piAntidiag_of_padic`,
  `multiTwistedOzdenPolyVal_eq_sum_piAntidiag_of_padic`).
-/

public section

open Filter Finset PadicInt Topology
open PowerSeries (C X coeff constantCoeff exp mk rescale)
open scoped Nat PowerSeries

namespace Papers.arxiv_1201_1315

section NonSingularity

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]

/-- If $\lVert B / A + 1 \rVert < 1$, then $\lVert B / A \rVert = 1$. -/
theorem norm_div_eq_one_of_norm_add_one_lt_one {A B : K} (hBA : ‖B / A + 1‖ < 1) :
    ‖B / A‖ = 1 :=
  (norm_neg (B / A)).symm.trans (norm_eq_one_of_norm_sub_one_lt_one
    (by rwa [show -(B / A) - 1 = -(B / A + 1) by ring, norm_neg]))

/-- If $A \ne 0$ and $\lVert B / A + 1 \rVert < 1$, then $\lVert B \rVert = \lVert A \rVert$. -/
theorem norm_eq_of_norm_add_one_lt_one {A B : K} (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    ‖B‖ = ‖A‖ := by
  rw [show B = (B / A) * A by field_simp [hA], norm_mul,
    norm_div_eq_one_of_norm_add_one_lt_one hBA, one_mul]

/-- If $A \ne 0$ and $\lVert B / A + 1 \rVert < 1$, then $B \ne 0$. -/
theorem right_ne_zero_of_norm_div_add_one_lt_one {A B : K} (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    B ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_eq_of_norm_add_one_lt_one hA hBA, norm_ne_zero_iff]; exact hA)

/-- For odd $p \ne 2$, $w \in T_p(K)$, and $\lVert B / A + 1 \rVert < 1$,
$\lVert w B / A - 1 \rVert = 1$. -/
theorem norm_torsion_mul_div_sub_one_eq_one (hp2 : p ≠ 2) {w A B : K}
    (hw : IsPPowerRoot p w) (hBA : ‖B / A + 1‖ < 1) : ‖w * B / A - 1‖ = 1 := by
  have hneg : ‖-(B / A) - 1‖ < 1 := by
    rwa [show -(B / A) - 1 = -(B / A + 1) by ring, norm_neg]
  have h2 := norm_one_add_zpow_eq_one hp2 (norm_mul_sub_one_lt_one hw.norm_sub_one_lt_one hneg) 1
  rwa [zpow_one, show 1 + w * (-(B / A)) = -(w * B / A - 1) by ring, norm_neg] at h2

/-- For odd $p \ne 2$, $w \in T_p(K)$, $A \ne 0$, and $\lVert B / A + 1 \rVert < 1$,
$\lVert w B - A \rVert = \lVert A \rVert$. -/
theorem norm_torsion_mul_sub_eq (hp2 : p ≠ 2) {w A B : K}
    (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) : ‖w * B - A‖ = ‖A‖ := by
  rw [show w * B - A = A * (w * B / A - 1) by field_simp [hA], norm_mul,
    norm_torsion_mul_div_sub_one_eq_one hp2 hw hBA, mul_one]

/-- Non-singularity: for odd $p \ne 2$, $w \in T_p(K)$, $A \ne 0$, and $\lVert B/A + 1 \rVert < 1$,
we have $w B \ne A$. -/
theorem torsion_mul_ne_of_norm_add_one_lt_one (hp2 : p ≠ 2) {w A B : K}
    (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) : w * B ≠ A :=
  sub_ne_zero.mp (norm_ne_zero_iff.mp
    ((norm_torsion_mul_sub_eq hp2 hw hA hBA).trans_ne (norm_ne_zero_iff.mpr hA)))

end NonSingularity

section BoundedHelpers

private lemma isBoundedPadic_rescale_of_le {K : Type*} [NormedField K] {r R₀ : ℝ} (hr : 0 ≤ r)
    {c : K} (hcr : ‖c‖ * r ≤ R₀) {f : K⟦X⟧} (hf : PowerSeries.IsBoundedPadic R₀ f) :
    PowerSeries.IsBoundedPadic r (rescale c f) := by
  obtain ⟨C, hC0, hC⟩ := hf
  refine ⟨C, hC0, fun n ↦ ?_⟩
  rw [PowerSeries.coeff_rescale, show ‖c ^ n * coeff n f‖ * r ^ n = ‖coeff n f‖ * (‖c‖ * r) ^ n
    by rw [norm_mul, norm_pow, mul_pow]; ring]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (norm_nonneg c) hr) hcr n)
    (norm_nonneg _)).trans (hC n)

private lemma ultrametricEval_rescale {K : Type*} [CommRing K] [TopologicalSpace K]
    (c t : K) (f : K⟦X⟧) :
    PowerSeries.ultrametricEval (rescale c f) t = PowerSeries.ultrametricEval f (c * t) :=
  tsum_congr fun n ↦ by rw [PowerSeries.coeff_rescale, mul_pow]; ring

end BoundedHelpers

section BoundedSeriesAndEval

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CharZero K]

omit [IsUltrametricDist K] in
private lemma isBoundedPadic_rescale_exp_of_le (x c : K) (hc : ‖c‖ ≤ max 1 ‖x‖) :
    PowerSeries.IsBoundedPadic (Padic.expRadius p / max 1 ‖x‖) (rescale c (exp K)) := by
  have hM : 0 < max 1 ‖x‖ := zero_lt_one.trans_le (le_max_left 1 ‖x‖)
  exact isBoundedPadic_rescale_of_le (div_pos Padic.expRadius_pos hM).le
    ((mul_le_mul_of_nonneg_right hc (div_nonneg Padic.expRadius_pos.le hM.le)).trans_eq
      (mul_div_cancel₀ _ hM.ne')) (Padic.isBoundedPadic_exp (p := p) (K := K))

/-- Sharp boundedness of `ozdenReducedSeries` at `Padic.expRadius p`. -/
theorem isBoundedPadic_ozdenReducedSeries (hp2 : p ≠ 2) {w A B : K} (k : ℕ)
    (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    PowerSeries.IsBoundedPadic (Padic.expRadius p) (ozdenReducedSeries w k A B) := by
  have hne : w * B ≠ A := torsion_mul_ne_of_norm_add_one_lt_one hp2 hw hA hBA
  rw [ozdenReducedSeries_of_ne k hne]
  refine (PowerSeries.IsBoundedPadic.C _ _).mul Padic.expRadius_pos.le
    (PowerSeries.IsBoundedPadic.invOfUnit Padic.expRadius_pos.le
      (Units.mk0 (w * B - A) (sub_ne_zero.mpr hne)) fun n hn ↦ ?_)
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C, ite_eq_right (by omega : n ≠ 0),
    sub_zero, PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast, norm_mul, mul_assoc,
    Units.val_mk0, norm_torsion_mul_sub_eq hp2 hw hA hBA, norm_mul, hw.norm_eq_one, one_mul,
    norm_eq_of_norm_add_one_lt_one hA hBA]
  exact mul_le_of_le_one_right (norm_nonneg A)
    (Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) n)

/-- Sharp boundedness of `ozdenFactorSeries` at `Padic.expRadius p`. -/
theorem isBoundedPadic_ozdenFactorSeries (hp2 : p ≠ 2) {w A B : K} (k : ℕ)
    (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    PowerSeries.IsBoundedPadic (Padic.expRadius p) (ozdenFactorSeries w k A B) :=
  (ozdenFactorSeries_of_ne k (torsion_mul_ne_of_norm_add_one_lt_one hp2 hw hA hBA)).symm ▸
    ((PowerSeries.IsBoundedPadic.X _).pow Padic.expRadius_pos.le k).mul
      Padic.expRadius_pos.le (isBoundedPadic_ozdenReducedSeries hp2 k hw hA hBA)

/-- Sharp boundedness of `multiTwistedOzdenGenSeries` at `Padic.expRadius p / max 1 ‖x‖`. -/
theorem isBoundedPadic_multiTwistedOzdenGenSeries (hp2 : p ≠ 2) (h : ℕ) {w A B : K} (x : K)
    (k : ℕ) (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    PowerSeries.IsBoundedPadic (Padic.expRadius p / max 1 ‖x‖)
      (multiTwistedOzdenGenSeries h w x k A B) := by
  have hr0 : 0 ≤ Padic.expRadius p / max 1 ‖x‖ :=
    div_nonneg Padic.expRadius_pos.le (zero_lt_one.trans_le (le_max_left 1 ‖x‖)).le
  rw [multiTwistedOzdenGenSeries_def]
  exact (((isBoundedPadic_ozdenFactorSeries hp2 k hw hA hBA).of_le hr0
    (div_le_self Padic.expRadius_pos.le (le_max_left 1 ‖x‖))).pow hr0 h).mul hr0
    (isBoundedPadic_rescale_exp_of_le x x (le_max_right 1 ‖x‖))

/-- Sharp boundedness of `twistedOzdenGenSeries` at `Padic.expRadius p / max 1 ‖x‖`. -/
theorem isBoundedPadic_twistedOzdenGenSeries (hp2 : p ≠ 2) {w A B : K} (x : K) (k : ℕ)
    (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    PowerSeries.IsBoundedPadic (Padic.expRadius p / max 1 ‖x‖)
      (twistedOzdenGenSeries w x k A B) :=
  twistedOzdenGenSeries_eq_multiTwisted w x k A B ▸
    isBoundedPadic_multiTwistedOzdenGenSeries hp2 1 x k hw hA hBA

/-- Sharp boundedness of `ozdenGenSeries` at `Padic.expRadius p / max 1 ‖x‖`. -/
theorem isBoundedPadic_ozdenGenSeries (hp2 : p ≠ 2) {A B : K} (x : K) (k : ℕ)
    (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    PowerSeries.IsBoundedPadic (Padic.expRadius p / max 1 ‖x‖) (ozdenGenSeries x k A B) :=
  ozdenGenSeries_eq_multiTwisted x k A B ▸
    isBoundedPadic_multiTwistedOzdenGenSeries hp2 1 x k (IsPPowerRoot.one p) hA hBA

section CompleteEval

variable [CompleteSpace K]

omit [CharZero K] in
private lemma iteratedOne_multiTwistedFermionicExpCont (hp2 : p ≠ 2) {w A B x t : K}
    (hw : IsPPowerRoot p w) (hBA : ‖B / A + 1‖ < 1) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    iteratedFermionicIntegral p hp2 (K := K) 1 (multiTwistedFermionicExpCont 1 hw hBA ht) =
      fermionicIntegral p hp2 (K := K) (twistedFermionicExpCont hw hBA ht) := by
  rw [iteratedFermionicIntegral_one]; congr 1; ext y; simp

/-- Closed-form ultrametric evaluation of `ozdenFactorSeries` on `‖t‖ < Padic.expRadius p`. -/
theorem ultrametricEval_ozdenFactorSeries (hp2 : p ≠ 2) {w A B t : K} (k : ℕ)
    (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : ‖t‖ < Padic.expRadius p) :
    PowerSeries.ultrametricEval (ozdenFactorSeries w k A B) t =
      2 * (t / 2) ^ k / (w * B * Padic.exp t - A) := by
  have hne : w * B ≠ A := torsion_mul_ne_of_norm_add_one_lt_one hp2 hw hA hBA
  have hmul := congrArg (fun f : K⟦X⟧ ↦ PowerSeries.ultrametricEval f t)
    (mul_ozdenFactorSeries (Or.inl hne) (k := k))
  have hexp_bdd := Padic.isBoundedPadic_exp (p := p) (K := K)
  have hcb_bdd := (PowerSeries.IsBoundedPadic.C _ (w * B)).mul Padic.expRadius_pos.le hexp_bdd
  rw [PowerSeries.ultrametricEval_mul (hcb_bdd.sub Padic.expRadius_pos.le
        (PowerSeries.IsBoundedPadic.C _ _)) (isBoundedPadic_ozdenFactorSeries hp2 k hw hA hBA) ht,
    PowerSeries.ultrametricEval_sub hcb_bdd (PowerSeries.IsBoundedPadic.C _ _) ht,
    PowerSeries.ultrametricEval_mul (PowerSeries.IsBoundedPadic.C _ _) hexp_bdd ht,
    PowerSeries.ultrametricEval_C, PowerSeries.ultrametricEval_C, ← Padic.exp_eq_ultrametricEval,
    PowerSeries.ultrametricEval_mul (PowerSeries.IsBoundedPadic.C _ _)
      ((PowerSeries.IsBoundedPadic.X _).pow Padic.expRadius_pos.le k) ht,
    PowerSeries.ultrametricEval_C, PowerSeries.ultrametricEval_pow
      (PowerSeries.IsBoundedPadic.X _) ht k, PowerSeries.ultrametricEval_X] at hmul
  rw [eq_div_iff (torsion_mul_exp_sub_ne_zero hp2 hw hA hBA ht), mul_comm, div_eq_mul_inv,
    mul_pow, mul_comm (t ^ k)]
  simpa only [mul_assoc] using hmul

/-- Closed-form ultrametric evaluation of `multiTwistedOzdenGenSeries` on
`max 1 ‖x‖ * ‖t‖ < Padic.expRadius p`. -/
theorem ultrametricEval_multiTwistedOzdenGenSeries (hp2 : p ≠ 2) (h : ℕ) {w A B x t : K}
    (k : ℕ) (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    PowerSeries.ultrametricEval (multiTwistedOzdenGenSeries h w x k A B) t =
      (2 * (t / 2) ^ k / (w * B * Padic.exp t - A)) ^ h * Padic.exp (x * t) := by
  have hM : 0 < max 1 ‖x‖ := zero_lt_one.trans_le (le_max_left 1 ‖x‖)
  have ht_r : ‖t‖ < Padic.expRadius p / max 1 ‖x‖ := (lt_div_iff₀' hM).mpr ht
  have hr0 : 0 ≤ Padic.expRadius p / max 1 ‖x‖ := div_nonneg Padic.expRadius_pos.le hM.le
  have hF_bdd := (isBoundedPadic_ozdenFactorSeries hp2 k hw hA hBA).of_le hr0
    (div_le_self Padic.expRadius_pos.le (le_max_left 1 ‖x‖))
  rw [multiTwistedOzdenGenSeries_def,
    PowerSeries.ultrametricEval_mul (hF_bdd.pow hr0 h)
      (isBoundedPadic_rescale_exp_of_le x x (le_max_right 1 ‖x‖)) ht_r,
    PowerSeries.ultrametricEval_pow hF_bdd ht_r h,
    ultrametricEval_ozdenFactorSeries hp2 k hw hA hBA
      ((le_mul_of_one_le_left (norm_nonneg t) (le_max_left 1 ‖x‖)).trans_lt ht),
    ultrametricEval_rescale, ← Padic.exp_eq_ultrametricEval]

/-- Ultrametric generating-series bridge: the scaled $h$-fold iterated fermionic integral of
`multiTwistedFermionicExpCont` equals
`PowerSeries.ultrametricEval (multiTwistedOzdenGenSeries h w x k A B) t`
(Definition 3, Eq. (2.5) / equation 22, `main.tex:951–987`). -/
theorem iteratedFermionicIntegral_multiTwistedExpCont_eq_ultrametricEval (hp2 : p ≠ 2) (h k : ℕ)
    {w A B x t : K} (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    A⁻¹ ^ h * (t / 2) ^ (k * h) *
        iteratedFermionicIntegral p hp2 (K := K) h (multiTwistedFermionicExpCont h hw hBA ht) =
      PowerSeries.ultrametricEval (multiTwistedOzdenGenSeries h w x k A B) t :=
  (scaled_iteratedFermionicIntegral_multiTwistedFermionicExpCont hp2 h k hw hA hBA ht).trans
    (ultrametricEval_multiTwistedOzdenGenSeries hp2 h k hw hA hBA ht).symm

/-- `HasSum` expansion of the scaled $h$-fold iterated fermionic integral in terms of
`multiTwistedOzdenPolyVal`. -/
theorem hasSum_iteratedFermionicIntegral_multiTwistedExpCont_ozdenPolyVal (hp2 : p ≠ 2) (h k : ℕ)
    {w A B x t : K} (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ multiTwistedOzdenPolyVal n h w x k A B * (t ^ n / (n.factorial : K)))
      (A⁻¹ ^ h * (t / 2) ^ (k * h) *
        iteratedFermionicIntegral p hp2 (K := K) h (multiTwistedFermionicExpCont h hw hBA ht)) := by
  have hs := (isBoundedPadic_multiTwistedOzdenGenSeries hp2 h x k hw hA hBA).hasSum
    ((lt_div_iff₀' (zero_lt_one.trans_le (le_max_left 1 ‖x‖))).mpr ht)
  rw [← iteratedFermionicIntegral_multiTwistedExpCont_eq_ultrametricEval hp2 h k hw hA hBA ht] at hs
  exact hs.congr_fun fun n ↦ by
    rw [coeff_multiTwistedOzdenGenSeries, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- `tsum` expansion of the scaled $h$-fold iterated fermionic integral in terms of
`multiTwistedOzdenPolyVal`. -/
theorem iteratedFermionicIntegral_multiTwistedExpCont_eq_tsum_ozdenPolyVal (hp2 : p ≠ 2) (h k : ℕ)
    {w A B x t : K} (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    A⁻¹ ^ h * (t / 2) ^ (k * h) *
        iteratedFermionicIntegral p hp2 (K := K) h (multiTwistedFermionicExpCont h hw hBA ht) =
      ∑' n : ℕ, multiTwistedOzdenPolyVal n h w x k A B * (t ^ n / (n.factorial : K)) :=
  (hasSum_iteratedFermionicIntegral_multiTwistedExpCont_ozdenPolyVal
    hp2 h k hw hA hBA ht).tsum_eq.symm

/-- Single-variable generating-series bridge (`h = 1`, general `w, x`). -/
theorem fermionicIntegral_twistedExpCont_eq_ultrametricEval (hp2 : p ≠ 2) (k : ℕ)
    {w A B x t : K} (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    A⁻¹ * (t / 2) ^ k * fermionicIntegral p hp2 (K := K) (twistedFermionicExpCont hw hBA ht) =
      PowerSeries.ultrametricEval (twistedOzdenGenSeries w x k A B) t := by
  have h1 := iteratedFermionicIntegral_multiTwistedExpCont_eq_ultrametricEval hp2 1 k hw hA hBA ht
  rw [pow_one, mul_one, iteratedOne_multiTwistedFermionicExpCont] at h1
  simpa only [twistedOzdenGenSeries_eq_multiTwisted] using h1

/-- `HasSum` expansion of the scaled single-variable twisted fermionic integral (`h = 1`). -/
theorem hasSum_fermionicIntegral_twistedExpCont_twistedOzdenPolyVal (hp2 : p ≠ 2) (k : ℕ)
    {w A B x t : K} (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ twistedOzdenPolyVal n w x k A B * (t ^ n / (n.factorial : K)))
      (A⁻¹ * (t / 2) ^ k *
        fermionicIntegral p hp2 (K := K) (twistedFermionicExpCont hw hBA ht)) := by
  have h1 := hasSum_iteratedFermionicIntegral_multiTwistedExpCont_ozdenPolyVal hp2 1 k hw hA hBA ht
  rw [pow_one, mul_one, iteratedOne_multiTwistedFermionicExpCont] at h1
  exact h1.congr_fun fun n ↦ by rw [twistedOzdenPolyVal_def]

/-- Ultrametric generating-series evaluation for the untwisted fermionic integral at $x = 0$
(Theorem 1, Eq. (1.5) / equation 9, `main.tex:463–501`). -/
theorem fermionicIntegral_twistedExpCont_eq_ultrametricEval_ozdenGenSeries (hp2 : p ≠ 2) (k : ℕ)
    {A B t : K} (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht0 : max 1 ‖(0 : K)‖ * ‖t‖ < Padic.expRadius p) :
    A⁻¹ * (t / 2) ^ k *
        fermionicIntegral p hp2 (K := K) (twistedFermionicExpCont (IsPPowerRoot.one p) hBA ht0) =
      PowerSeries.ultrametricEval (ozdenGenSeries (0 : K) k A B) t := by
  simpa only [ozdenGenSeries_eq_multiTwisted, ← twistedOzdenGenSeries_eq_multiTwisted] using
    fermionicIntegral_twistedExpCont_eq_ultrametricEval hp2 k (IsPPowerRoot.one p) hA hBA ht0

/-- `HasSum` expansion of the untwisted fermionic integral at $x = 0$ in `ozdenNumber`
(Theorem 1, Eq. (1.5) / equation 9, `main.tex:463–501`). -/
theorem hasSum_fermionicIntegral_twistedExpCont_ozdenNumber (hp2 : p ≠ 2) (k : ℕ)
    {A B t : K} (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht0 : max 1 ‖(0 : K)‖ * ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ ozdenNumber n k A B * (t ^ n / (n.factorial : K)))
      (A⁻¹ * (t / 2) ^ k *
        fermionicIntegral p hp2 (K := K) (twistedFermionicExpCont (IsPPowerRoot.one p) hBA ht0)) :=
  (hasSum_fermionicIntegral_twistedExpCont_twistedOzdenPolyVal
    hp2 k (IsPPowerRoot.one p) hA hBA ht0).congr_fun fun n ↦ by
      rw [twistedOzdenPolyVal_def, ozdenNumber_eq_multiTwisted, multiTwistedOzdenNumber_def]

/-- `tsum` expansion of the untwisted fermionic integral at $x = 0$ in `ozdenNumber`. -/
theorem fermionicIntegral_twistedExpCont_eq_tsum_ozdenNumber (hp2 : p ≠ 2) (k : ℕ)
    {A B t : K} (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht0 : max 1 ‖(0 : K)‖ * ‖t‖ < Padic.expRadius p) :
    A⁻¹ * (t / 2) ^ k *
        fermionicIntegral p hp2 (K := K) (twistedFermionicExpCont (IsPPowerRoot.one p) hBA ht0) =
      ∑' n : ℕ, ozdenNumber n k A B * (t ^ n / (n.factorial : K)) :=
  (hasSum_fermionicIntegral_twistedExpCont_ozdenNumber hp2 k hA hBA ht0).tsum_eq.symm

/-- Ultrametric generating-series evaluation for the twisted fermionic integral at $x = 0$. -/
theorem fermionicIntegral_twistedExpCont_eq_ultrametricEval_twistedOzdenGenSeries (hp2 : p ≠ 2)
    (k : ℕ) {w A B t : K} (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht0 : max 1 ‖(0 : K)‖ * ‖t‖ < Padic.expRadius p) :
    A⁻¹ * (t / 2) ^ k * fermionicIntegral p hp2 (K := K) (twistedFermionicExpCont hw hBA ht0) =
      PowerSeries.ultrametricEval (twistedOzdenGenSeries w (0 : K) k A B) t :=
  fermionicIntegral_twistedExpCont_eq_ultrametricEval hp2 k hw hA hBA ht0

/-- `HasSum` expansion of the twisted fermionic integral at $x = 0$ in `twistedOzdenNumber`. -/
theorem hasSum_fermionicIntegral_twistedExpCont_twistedOzdenNumber (hp2 : p ≠ 2) (k : ℕ)
    {w A B t : K} (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht0 : max 1 ‖(0 : K)‖ * ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ twistedOzdenNumber n w k A B * (t ^ n / (n.factorial : K)))
      (A⁻¹ * (t / 2) ^ k *
        fermionicIntegral p hp2 (K := K) (twistedFermionicExpCont hw hBA ht0)) :=
  (hasSum_fermionicIntegral_twistedExpCont_twistedOzdenPolyVal
    hp2 k hw hA hBA ht0).congr_fun fun n ↦ by
      rw [twistedOzdenPolyVal_def, twistedOzdenNumber_def, multiTwistedOzdenNumber_def]

end CompleteEval

end BoundedSeriesAndEval

section WittMomentFormulas

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CharZero K] [CompleteSpace K]

private lemma norm_fermionicSignedPow_le (A B : K) (hBA : ‖B / A + 1‖ < 1) (y : ℤ_[p]) :
    ‖fermionicSignedPow p A B hBA y‖ ≤ 1 := by
  rw [fermionicSignedPow_def, ContinuousMap.neg_apply, norm_neg, padicQPow_apply]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun k ↦ ?_
  rw [norm_mul, norm_pow]
  have hneg : ‖-(B / A) - 1‖ ≤ 1 := by
    rw [show -(B / A) - 1 = -(B / A + 1) by ring, norm_neg]; exact hBA.le
  exact (mul_le_of_le_one_left (by positivity)
    (TauCeti.norm_padicIntAlgebraMap_le_one _)).trans (pow_le_one₀ (norm_nonneg _) hneg)

omit [IsUltrametricDist K] [CharZero K] [CompleteSpace K] in
private lemma norm_padicInt_cast_le_one (y : ℤ_[p]) :
    ‖algebraMap ℚ_[p] K (y : ℚ_[p])‖ ≤ 1 := by
  rw [norm_algebraMap']; exact y.norm_le_one

private lemma norm_multiTwistedPowCont_apply_le (h : ℕ) (w A B x : K) (hw : IsPPowerRoot p w)
    (hBA : ‖B / A + 1‖ < 1) (n : ℕ) :
    ‖multiTwistedPowCont h w A B x hw hBA n‖ ≤ (max 1 ‖x‖) ^ n := by
  refine (ContinuousMap.norm_le _ (pow_nonneg (zero_le_one.trans (le_max_left 1 ‖x‖)) n)).mpr
    fun xs ↦ ?_
  rw [multiTwistedPowCont_apply, norm_mul, norm_mul, norm_padicTorsionChar_eq_one, one_mul,
    norm_pow]
  have hprod : ‖∏ i : Fin h, fermionicSignedPow p A B hBA (xs i)‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦
      norm_fermionicSignedPow_le A B hBA (xs i)
  have hsum : ‖x + ∑ i : Fin h, algebraMap ℚ_[p] K (xs i : ℚ_[p])‖ ≤ max 1 ‖x‖ :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_right 1 ‖x‖)
      ((IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦
        norm_padicInt_cast_le_one (xs i)).trans (le_max_left 1 ‖x‖)))
  exact (mul_le_of_le_one_left (by positivity) hprod).trans
    (pow_le_pow_left₀ (norm_nonneg _) hsum n)

/-- Witt-type fermionic integral formula for all orders $h \in \mathbb{N}$
(Theorem 10, Eq. (2.7) / equation 27, `main.tex:1080–1116`):
$A^{-h} 2^{-k h} \int_{\mathbb{Z}_p^h} \phi_w(\sum x_i) (-(-(B/A))^{\sum x_i}) (-1)^h
(x + \sum x_i)^n\, d\mu_{-1}(x_1)\cdots d\mu_{-1}(x_h)$ equals
$y_{n + k h, w, \beta}^{(h)}(x : k, A, B) / ((k h)! \binom{n + k h}{k h})$. -/
theorem iteratedFermionicIntegral_multiTwistedPowCont_eq (hp2 : p ≠ 2) (h k n : ℕ)
    {w A B : K} (x : K) (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    A⁻¹ ^ h * (2 : K)⁻¹ ^ (k * h) *
        iteratedFermionicIntegral p hp2 (K := K) h (multiTwistedPowCont h w A B x hw hBA n) =
      multiTwistedOzdenPolyVal (n + k * h) h w x k A B /
        (((k * h).factorial : K) * ((n + k * h).choose (k * h) : K)) := by
  have hM : 0 < max 1 ‖x‖ := zero_lt_one.trans_le (le_max_left 1 ‖x‖)
  set r : ℝ := Padic.expRadius p / max 1 ‖x‖
  have hr_pos : 0 < r := div_pos Padic.expRadius_pos hM
  let c : ℕ → K := fun m ↦ A⁻¹ ^ h * (2 : K)⁻¹ ^ (k * h) *
    iteratedFermionicIntegral p hp2 (K := K) h (multiTwistedPowCont h w A B x hw hBA m) /
    (m.factorial : K)
  let S : K⟦X⟧ := X ^ (k * h) * mk c
  have hc_bdd : PowerSeries.IsBoundedPadic r (mk c) := by
    refine ⟨‖A⁻¹‖ ^ h, pow_nonneg (norm_nonneg _) h, fun m ↦ ?_⟩
    rw [PowerSeries.coeff_mk]; dsimp only [c]
    have hI := (norm_iteratedFermionicIntegral_le hp2 (K := K) h _).trans
      (norm_multiTwistedPowCont_apply_le h w A B x hw hBA m)
    have hfac := Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) m
    simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_inv, norm_two_eq_one_of_ne_two hp2,
      inv_one, one_pow, mul_one]
    rw [div_pow, show ‖A‖⁻¹ ^ h * ‖iteratedFermionicIntegral p hp2 (K := K) h
          (multiTwistedPowCont h w A B x hw hBA m)‖ * ‖(m.factorial : K)‖⁻¹ *
          (Padic.expRadius p ^ m / (max 1 ‖x‖) ^ m) =
        ‖A‖⁻¹ ^ h * (‖iteratedFermionicIntegral p hp2 (K := K) h
            (multiTwistedPowCont h w A B x hw hBA m)‖ / (max 1 ‖x‖) ^ m) *
          (‖((m.factorial : K)⁻¹)‖ * Padic.expRadius p ^ m) by rw [norm_inv]; ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_one (pow_pos hM m)).mpr hI)
        (by positivity)) hfac (mul_nonneg (norm_nonneg _)
        (pow_nonneg Padic.expRadius_pos.le m)) (by positivity)).trans_eq (by rw [mul_one, mul_one])
  have hS_bdd : PowerSeries.IsBoundedPadic r S :=
    ((PowerSeries.IsBoundedPadic.X r).pow hr_pos.le (k * h)).mul hr_pos.le hc_bdd
  have hcoeff := PowerSeries.coeff_eq_of_ultrametricEval_eq (p := p) hr_pos le_rfl hS_bdd
    (isBoundedPadic_multiTwistedOzdenGenSeries hp2 h x k hw hA hBA) (fun t ht ↦ by
      have hxt : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p := (lt_div_iff₀' hM).mp ht
      rw [← iteratedFermionicIntegral_multiTwistedExpCont_eq_ultrametricEval hp2 h k hw hA hBA hxt,
        iteratedFermionicIntegral_multiTwistedFermionicExpCont_eq_tsum hp2 h hw hBA hxt]
      dsimp only [S]
      rw [PowerSeries.ultrametricEval_mul ((PowerSeries.IsBoundedPadic.X r).pow hr_pos.le (k * h))
          hc_bdd ht, PowerSeries.ultrametricEval_pow (PowerSeries.IsBoundedPadic.X r) ht (k * h),
        PowerSeries.ultrametricEval_X, PowerSeries.ultrametricEval_def, ← tsum_mul_left,
        ← tsum_mul_left]
      exact tsum_congr fun m ↦ by
        rw [PowerSeries.coeff_mk]; dsimp only [c]
        simp only [div_eq_mul_inv, mul_pow, inv_pow]; ring)
    (n + k * h)
  dsimp only [S] at hcoeff
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left (k * h) n), Nat.add_sub_cancel,
    PowerSeries.coeff_mk, coeff_multiTwistedOzdenGenSeries] at hcoeff
  dsimp only [c] at hcoeff
  have hmul := congrArg ((n.factorial : K) * ·) hcoeff
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    ← fact_div_fact_mul_choose (K := K) n (k * h)] at hmul
  rw [hmul]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k * h)),
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left (k * h) n)).ne',
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k * h))]

/-- $x = 0$ specialization of `iteratedFermionicIntegral_multiTwistedPowCont_eq` for
`multiTwistedOzdenNumber` (Definition 3, Eq. (2.5) / equation 22, `main.tex:951–987`). -/
theorem iteratedFermionicIntegral_multiTwistedPowCont_zero_eq (hp2 : p ≠ 2) (h k n : ℕ)
    {w A B : K} (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    A⁻¹ ^ h * (2 : K)⁻¹ ^ (k * h) *
        iteratedFermionicIntegral p hp2 (K := K) h (multiTwistedPowCont h w A B 0 hw hBA n) =
      multiTwistedOzdenNumber (n + k * h) h w k A B /
        (((k * h).factorial : K) * ((n + k * h).choose (k * h) : K)) := by
  simpa only [multiTwistedOzdenPolyVal_zero_x] using
    iteratedFermionicIntegral_multiTwistedPowCont_eq hp2 h k n (0 : K) hw hA hBA

/-- Order $h = 1$ Witt-type fermionic moment formula for `twistedOzdenPolyVal`. -/
theorem fermionicIntegral_twistedPowCont_twisted_eq (hp2 : p ≠ 2) (k n : ℕ) {w A B : K} (x : K)
    (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    A⁻¹ * (2 : K)⁻¹ ^ k * fermionicIntegral p hp2 (K := K) (twistedPowCont w A B x hw hBA n) =
      twistedOzdenPolyVal (n + k) w x k A B / ((k.factorial : K) * ((n + k).choose k : K)) := by
  have h1 := iteratedFermionicIntegral_multiTwistedPowCont_eq hp2 1 k n x hw hA hBA
  rw [pow_one, mul_one, show iteratedFermionicIntegral p hp2 (K := K) 1
      (multiTwistedPowCont 1 w A B x hw hBA n) =
    fermionicIntegral p hp2 (K := K) (twistedPowCont w A B x hw hBA n) by
      rw [iteratedFermionicIntegral_one]; congr 1; ext y; simp] at h1
  simpa only [twistedOzdenPolyVal_def] using h1

/-- Order $h = 1$, $x = 0$ Witt-type fermionic moment formula for `twistedOzdenNumber`. -/
theorem fermionicIntegral_twistedPowCont_zero_eq (hp2 : p ≠ 2) (k n : ℕ) {w A B : K}
    (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    A⁻¹ * (2 : K)⁻¹ ^ k * fermionicIntegral p hp2 (K := K) (twistedPowCont w A B 0 hw hBA n) =
      twistedOzdenNumber (n + k) w k A B / ((k.factorial : K) * ((n + k).choose k : K)) := by
  simpa only [twistedOzdenPolyVal_def, twistedOzdenNumber_def, multiTwistedOzdenPolyVal_zero_x]
    using fermionicIntegral_twistedPowCont_twisted_eq hp2 k n (0 : K) hw hA hBA

/-- Order $h = 1$, $w = 1$, $x = 0$ Witt-type fermionic moment formula for `ozdenNumber`. -/
theorem fermionicIntegral_untwistedPowCont_zero_eq (hp2 : p ≠ 2) (k n : ℕ) {A B : K}
    (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    A⁻¹ * (2 : K)⁻¹ ^ k *
        fermionicIntegral p hp2 (K := K) (twistedPowCont 1 A B 0 (IsPPowerRoot.one p) hBA n) =
      ozdenNumber (n + k) k A B / ((k.factorial : K) * ((n + k).choose k : K)) := by
  simpa only [twistedOzdenNumber_def, ozdenNumber_eq_multiTwisted] using
    fermionicIntegral_twistedPowCont_zero_eq hp2 k n (IsPPowerRoot.one p) hA hBA

/-- Untwisted fermionic moment formula (Theorem 3, Eq. (1.6) / equation 16,
`main.tex:538–550`):
$\int_{\mathbb{Z}_p} (-(-(B/A))^y) (x + y)^n\, d\mu_{-1}(y) =
2^k A \frac{n!}{(n + k)!} y_{n + k, \beta}(x : k, A, B)$. -/
theorem fermionicIntegral_twistedPowCont_eq (hp2 : p ≠ 2) (k n : ℕ) {A B : K} (x : K)
    (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    fermionicIntegral p hp2 (K := K) (twistedPowCont 1 A B x (IsPPowerRoot.one p) hBA n) =
      (2 : K) ^ k * A * ((n.factorial : K) / ((n + k).factorial : K)) *
        ozdenPolyVal (n + k) x k A B := by
  have h1 := fermionicIntegral_twistedPowCont_twisted_eq hp2 k n x (IsPPowerRoot.one p) hA hBA
  rw [twistedOzdenPolyVal_def, ← ozdenPolyVal_eq_multiTwisted] at h1
  have h2 : (2 : K) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  have hmul := congrArg ((2 : K) ^ k * A * ·) h1
  rw [show (2 : K) ^ k * A * (A⁻¹ * (2 : K)⁻¹ ^ k * fermionicIntegral p hp2 (K := K)
        (twistedPowCont 1 A B x (IsPPowerRoot.one p) hBA n)) =
      fermionicIntegral p hp2 (K := K) (twistedPowCont 1 A B x (IsPPowerRoot.one p) hBA n) by
      rw [inv_pow]; field_simp [hA, pow_ne_zero k h2]] at hmul
  rw [hmul, ← fact_div_fact_mul_choose (K := K) n k]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left k n)).ne',
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))]

/-- Untwisted fermionic moment formula at $x = 0$ (Theorem 2, shifted index $n + k$,
`main.tex:503–533`). -/
theorem fermionicIntegral_twistedPowCont_zero_add_eq (hp2 : p ≠ 2) (k n : ℕ) {A B : K}
    (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    fermionicIntegral p hp2 (K := K) (twistedPowCont 1 A B 0 (IsPPowerRoot.one p) hBA n) =
      (2 : K) ^ k * A * ((n.factorial : K) / ((n + k).factorial : K)) *
        ozdenNumber (n + k) k A B := by
  simpa only [ozdenPolyVal_zero_x] using fermionicIntegral_twistedPowCont_eq hp2 k n (0 : K) hA hBA

/-- Untwisted fermionic moment formula at $x = 0$ for $k \le n$ (Theorem 2, `main.tex:503–533`). -/
theorem fermionicIntegral_twistedPowCont_zero_sub_eq (hp2 : p ≠ 2) {k n : ℕ} (hnk : k ≤ n)
    {A B : K} (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    fermionicIntegral p hp2 (K := K) (twistedPowCont 1 A B 0 (IsPPowerRoot.one p) hBA (n - k)) =
      (2 : K) ^ k * A * (((n - k).factorial : K) / (n.factorial : K)) * ozdenNumber n k A B := by
  simpa only [Nat.sub_add_cancel hnk] using
    fermionicIntegral_twistedPowCont_zero_add_eq hp2 k (n - k) hA hBA

end WittMomentFormulas

section IntegralProofsOfIdentities

/-- Multivariate multinomial expansion isolating the last coordinate `Fin.last m` (carrying `x`)
from `Fin.castSucc` coordinates over any commutative semiring `R`. -/
theorem add_sum_pow_eq_sum_piAntidiag {R : Type*} [CommSemiring R] (m n : ℕ) (x : R)
    (xs : Fin (m + 1) → R) :
    (x + ∑ i : Fin (m + 1), xs i) ^ n =
      ∑ l ∈ piAntidiag (univ : Finset (Fin (m + 1))) n,
        (Nat.multinomial univ l : R) * (x + xs (Fin.last m)) ^ (l (Fin.last m)) *
          ∏ j : Fin m, xs j.castSucc ^ (l j.castSucc) := by
  classical
  let g : Fin (m + 1) → R := Fin.snoc (fun j : Fin m ↦ xs j.castSucc) (x + xs (Fin.last m))
  rw [show x + ∑ i : Fin (m + 1), xs i = ∑ i : Fin (m + 1), g i by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [g, Fin.snoc_castSucc, Fin.snoc_last]; ring,
    Finset.sum_pow_eq_sum_piAntidiag]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Fin.prod_univ_castSucc]; simp only [g, Fin.snoc_castSucc, Fin.snoc_last]; ring

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CharZero K] [CompleteSpace K]

omit [IsUltrametricDist K] [CharZero K] in
private lemma padicQPow_congr_base {u v : K} (h : u = v) (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1)
    (y : ℤ_[p]) : padicQPow p u hu y = padicQPow p v hv y := by subst h; rfl

/-- Shifted binomial expansion for single Ozden polynomials via $p$-adic fermionic integration. -/
theorem ozdenPolyVal_add_div_choose_eq_sum_of_padic (hp2 : p ≠ 2) (n : ℕ) (x : K) (k : ℕ)
    {A B : K} (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    ozdenPolyVal (n + k) x k A B / ((n + k).choose k : K) =
      ∑ m ∈ range (n + 1),
        ((n.choose m : K) / ((m + k).choose k : K)) * ozdenNumber (m + k) k A B * x ^ (n - m) := by
  have h2 : (2 : K) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  have hint := congrArg (fermionicIntegral p hp2 (K := K))
    (show twistedPowCont 1 A B x (IsPPowerRoot.one p) hBA n =
        ∑ m ∈ range (n + 1), ((n.choose m : K) * x ^ (n - m)) •
          twistedPowCont 1 A B 0 (IsPPowerRoot.one p) hBA m by
      ext y
      simp only [twistedPowCont_apply, padicTorsionChar_one_left, one_mul, zero_add,
        ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [add_comm x _, add_pow, Finset.mul_sum]; exact sum_congr rfl fun m _ ↦ by ring)
  rw [map_sum, fermionicIntegral_twistedPowCont_eq hp2 k n x hA hBA] at hint
  have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnk_ne : ((n + k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  have hch_nk : ((n + k).choose k : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left k n)).ne'
  rw [div_eq_iff hch_nk]
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero k h2) hA)
    (div_ne_zero hn_ne hnk_ne)) ?_
  rw [← mul_assoc, hint, mul_right_comm, Finset.mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, smul_eq_mul, fermionicIntegral_twistedPowCont_zero_add_eq hp2 k m hA hBA]
  have hm_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hch_mk : ((m + k).choose k : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left k m)).ne'
  rw [show ((n + k).factorial : K) = (k.factorial : K) * ((n + k).choose k : K) * (n.factorial : K)
        by rw [← fact_div_fact_mul_choose (K := K) n k]; field_simp [hn_ne, hch_nk, hk_ne],
    show ((m + k).factorial : K) = (k.factorial : K) * ((m + k).choose k : K) * (m.factorial : K)
        by rw [← fact_div_fact_mul_choose (K := K) m k]; field_simp [hm_ne, hch_mk, hk_ne]]
  field_simp [pow_ne_zero k h2, hA, hn_ne, hm_ne, hk_ne, hch_mk, hch_nk]

omit [CharZero K] [CompleteSpace K] in
/-- Inversion invariance of the fermionic disc: if $A \ne 0$ and $\lVert B / A + 1 \rVert < 1$,
then $\lVert B^{-1} / A^{-1} + 1 \rVert < 1$. -/
theorem norm_inv_div_inv_add_one_lt_one {A B : K} (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    ‖B⁻¹ / A⁻¹ + 1‖ < 1 := by
  have hB : B ≠ 0 := right_ne_zero_of_norm_div_add_one_lt_one hA hBA
  rw [show B⁻¹ / A⁻¹ + 1 = (B / A)⁻¹ * (B / A + 1) by field_simp [hA, hB]; ring, norm_mul,
    norm_inv, norm_div_eq_one_of_norm_add_one_lt_one hBA, inv_one, one_mul]
  exact hBA

/-- Exact reflection identity for the continuous signed fermionic weight. -/
theorem fermionicSignedPow_inv_neg_one_sub {A B : K} (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (hBA_inv : ‖B⁻¹ / A⁻¹ + 1‖ < 1) (y : ℤ_[p]) :
    fermionicSignedPow p A⁻¹ B⁻¹ hBA_inv (-1 - y) =
      -(B / A) * fermionicSignedPow p A B hBA y := by
  have hB : B ≠ 0 := right_ne_zero_of_norm_div_add_one_lt_one hA hBA
  have hu : ‖-(B / A) - 1‖ < 1 := by
    rwa [show -(B / A) - 1 = -(B / A + 1) by ring, norm_neg]
  have hbase : -(B⁻¹ / A⁻¹) = (-(B / A))⁻¹ := by field_simp [hA, hB]
  rw [fermionicSignedPow_def, ContinuousMap.neg_apply,
    padicQPow_congr_base hbase _ (norm_inv_sub_one_lt_one hu),
    padicQPow_inv hu, show (-1 - y : ℤ_[p]) = -(1 + y) by ring, padicQPow_neg, inv_inv,
    padicQPow_add, padicQPow_one_right, fermionicSignedPow_def, ContinuousMap.neg_apply]
  ring

/-- Symmetric reflection identity at $n + k$ via `fermionicIntegral_neg_one_sub`. -/
theorem ozdenPolyVal_one_sub_inv_add_of_padic (hp2 : p ≠ 2) (n : ℕ) (x : K) (k : ℕ)
    {A B : K} (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    ozdenPolyVal (n + k) (1 - x) k A⁻¹ B⁻¹ =
      (-1 : K) ^ (k + (n + k) + 1) * B * A * ozdenPolyVal (n + k) x k A B := by
  have hBA_inv := norm_inv_div_inv_add_one_lt_one hA hBA
  have hB := right_ne_zero_of_norm_div_add_one_lt_one hA hBA
  have h2 : (2 : K) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  have hneg := fermionicIntegral_neg_one_sub hp2 (K := K)
    (twistedPowCont 1 A⁻¹ B⁻¹ (1 - x) (IsPPowerRoot.one p) hBA_inv n)
  rw [show (twistedPowCont 1 A⁻¹ B⁻¹ (1 - x) (IsPPowerRoot.one p) hBA_inv n).comp
        ⟨fun y ↦ -1 - y, by fun_prop⟩ =
      ((-1 : K) ^ (n + 1) * (B / A)) • twistedPowCont 1 A B x (IsPPowerRoot.one p) hBA n by
      ext y
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
        twistedPowCont_apply, padicTorsionChar_one_left, one_mul, smul_eq_mul,
        fermionicSignedPow_inv_neg_one_sub hA hBA hBA_inv, PadicInt.coe_sub, PadicInt.coe_neg,
        PadicInt.coe_one, map_sub, map_neg, map_one]
      rw [show 1 - x + (-1 - algebraMap ℚ_[p] K (y : ℚ_[p])) =
          -(x + algebraMap ℚ_[p] K (y : ℚ_[p])) by ring,
        neg_eq_neg_one_mul (x + _), mul_pow, pow_succ (-1 : K) n]; ring,
    map_smul, smul_eq_mul, fermionicIntegral_twistedPowCont_eq hp2 k n x hA hBA] at hneg
  have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnk_ne : ((n + k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero k h2) (inv_ne_zero hA))
    (div_ne_zero hn_ne hnk_ne)) ?_
  rw [← fermionicIntegral_twistedPowCont_eq hp2 k n (1 - x) (inv_ne_zero hA) hBA_inv, ← hneg,
    show (-1 : K) ^ (k + (n + k) + 1) = (-1 : K) ^ (n + 1) by
      rw [show k + (n + k) + 1 = 2 * k + (n + 1) by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, one_mul]]
  field_simp [hA, hB, h2, hn_ne, hnk_ne]

private lemma coeff_one_ozdenReducedSeries_one_zero_one_half (hp_prime : Fact (Nat.Prime 3)) :
    coeff 1 (ozdenReducedSeries (1 : ℚ_[3]) 0 1 (2⁻¹ : ℚ_[3])) = -4 := by
  have hne : (1 : ℚ_[3]) * 2⁻¹ ≠ 1 := by norm_num
  have hmul := congrArg (coeff 1) (mul_ozdenFactorSeries (K := ℚ_[3]) (Or.inl hne) (k := 0))
  have hcc : coeff 0 (ozdenReducedSeries (1 : ℚ_[3]) 0 1 (2⁻¹ : ℚ_[3])) = -4 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_ozdenReducedSeries_of_ne 0 hne]
    norm_num
  rw [ozdenFactorSeries_of_ne 0 hne, pow_zero, one_mul, one_mul, pow_zero, mul_one,
    PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_one] at hmul
  dsimp only at hmul
  simp only [Nat.sub_zero, Nat.sub_self, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp,
    PowerSeries.coeff_C, ite_true, ite_eq_right one_ne_zero, one_div, map_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, mul_one, hcc, PowerSeries.coeff_one] at hmul
  linear_combination -2 * hmul

/-- Concrete $\mathbb{Q}_3$ witness at $(k, n, x, A, B) = (0, 1, 0, 1, 2)$ showing that the
unshifted integrand $(x - 1 + y)$ evaluates to $0$, whereas the reflected integral at $(1 - x + y)$
evaluates to $-8 \ne 0$. -/
theorem fermionicIntegral_neg_one_sub_literal_ne_padic_three :
    have inst3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ (hBA : ‖(2 : ℚ_[3]) / 1 + 1‖ < 1)
      (hBA_inv : ‖(2 : ℚ_[3])⁻¹ / (1 : ℚ_[3])⁻¹ + 1‖ < 1),
      fermionicIntegral 3 (by decide) (K := ℚ_[3])
          (twistedPowCont 1 (1 : ℚ_[3])⁻¹ (2 : ℚ_[3])⁻¹ (1 - 0) (IsPPowerRoot.one 3) hBA_inv 1) =
        -8 ∧
      (-1 : ℚ_[3]) ^ 1 * fermionicIntegral 3 (by decide) (K := ℚ_[3])
          (twistedPowCont 1 (1 : ℚ_[3])⁻¹ (2 : ℚ_[3])⁻¹ (0 - 1) (IsPPowerRoot.one 3) hBA_inv 1) =
        0 ∧
      (-8 : ℚ_[3]) ≠ 0 := by
  have inst3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hBA : ‖(2 : ℚ_[3]) / 1 + 1‖ < 1 := by
    rw [div_one, show (2 : ℚ_[3]) + 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num
  have hBA_inv := norm_inv_div_inv_add_one_lt_one one_ne_zero hBA
  have heval : ∀ x : ℚ_[3], ozdenPolyVal 1 x 0 1 (2⁻¹ : ℚ_[3]) = -4 * x - 4 := fun x ↦ by
    have h0 : ozdenNumber 0 0 (1 : ℚ_[3]) 2⁻¹ = -4 := by
      rw [ozdenNumber_eq_multiTwisted, multiTwistedOzdenNumber_def]
      simpa only [zero_mul] using (multiTwistedOzdenPolyVal_mul_self (K := ℚ_[3]) 1 0 0
        (by norm_num : (1 : ℚ_[3]) * 2⁻¹ ≠ 1)).trans (by norm_num)
    have h1 : ozdenNumber 1 0 (1 : ℚ_[3]) 2⁻¹ = -4 := by
      rw [ozdenNumber_def, ozdenPolyVal_def, ozdenGenSeries_def,
        ozdenFactorSeries_of_ne 0 (by norm_num : (1 : ℚ_[3]) * 2⁻¹ ≠ 1), pow_zero, one_mul,
        PowerSeries.rescale_zero, RingHom.comp_apply, PowerSeries.constantCoeff_exp, map_one,
        mul_one, Nat.factorial_one, Nat.cast_one, one_mul,
        coeff_one_ozdenReducedSeries_one_zero_one_half]
    rw [ozdenPolyVal_eq_multiTwisted, multiTwistedOzdenPolyVal_eq_sum, sum_range_succ,
      sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.sub_self, pow_one, pow_zero, mul_one, ← ozdenNumber_eq_multiTwisted, h0, h1]; ring
  exact ⟨hBA, hBA_inv,
    by rw [fermionicIntegral_twistedPowCont_eq (p := 3) (by decide) 0 1
        (A := (1 : ℚ_[3])⁻¹) (B := (2 : ℚ_[3])⁻¹) (1 - 0) (by norm_num) hBA_inv, inv_one]
       simp only [pow_zero, mul_one, add_zero, Nat.factorial_one, Nat.cast_one,
         div_self one_ne_zero, sub_zero, heval]; norm_num,
    by rw [fermionicIntegral_twistedPowCont_eq (p := 3) (by decide) 0 1
        (A := (1 : ℚ_[3])⁻¹) (B := (2 : ℚ_[3])⁻¹) (0 - 1) (by norm_num) hBA_inv, inv_one]
       simp only [pow_zero, mul_one, add_zero, Nat.factorial_one, Nat.cast_one,
         div_self one_ne_zero, zero_sub, heval]; norm_num,
    by norm_num⟩

/-- Signed fermionic weight decomposition under odd-modulus residue splitting $y \mapsto j + d y$.
-/
theorem fermionicSignedPow_natCast_add_odd_mul {d : ℕ} (hd : Odd d) {A B : K}
    (hBA : ‖B / A + 1‖ < 1) (hBAd : ‖B ^ d / A ^ d + 1‖ < 1) (j : ℕ) (y : ℤ_[p]) :
    (-1 : K) ^ j * fermionicSignedPow p A B hBA ((j : ℤ_[p]) + (d : ℤ_[p]) * y) =
      (B / A) ^ j * fermionicSignedPow p (A ^ d) (B ^ d) hBAd y := by
  have hu : ‖-(B / A) - 1‖ < 1 := by
    rwa [show -(B / A) - 1 = -(B / A + 1) by ring, norm_neg]
  have hud : ‖(-(B / A)) ^ (d : ℤ) - 1‖ < 1 := by
    simpa only [zpow_natCast] using norm_zpow_sub_one_lt_one hu d
  have hud' : ‖-(B ^ d / A ^ d) - 1‖ < 1 := by
    rwa [show -(B ^ d / A ^ d) - 1 = -(B ^ d / A ^ d + 1) by ring, norm_neg]
  rw [fermionicSignedPow_def, ContinuousMap.neg_apply, padicQPow_add, padicQPow_natCast,
    show (d : ℤ_[p]) * y = (((d : ℤ) : ℤ_[p]) * y) by push_cast; rfl,
    ← padicQPow_zpow_left hu (d : ℤ) (hm := hud),
    padicQPow_congr_base (by rw [zpow_natCast, hd.neg_pow, div_pow]) hud hud',
    fermionicSignedPow_def, ContinuousMap.neg_apply, neg_eq_neg_one_mul (B / A), mul_pow]
  have hpar : (-1 : K) ^ j * (-1 : K) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (-(B / A) ^ j * padicQPow p (-(B ^ d / A ^ d)) hud' y) * hpar

/-- Odd-modulus distribution identity for `ozdenPolyVal` at $n + k$ via
`fermionicIntegral_distribution_odd`. -/
theorem ozdenPolyVal_add_distribution_of_padic (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d) (n : ℕ)
    (x : K) (k : ℕ) {A B : K} (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    ozdenPolyVal (n + k) x k A B =
      A ^ (d - 1) * (d : K) ^ n *
        ∑ j ∈ range d,
          (B / A) ^ j * ozdenPolyVal (n + k) ((x + (j : K)) / (d : K)) k (A ^ d) (B ^ d) := by
  have hd_pos : 1 ≤ d := hd.pos
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (2 : K) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  have hBAd := norm_pow_div_pow_add_one_lt_one hd hBA
  have hdist := fermionicIntegral_distribution_odd hp2 hd (K := K)
    (twistedPowCont 1 A B x (IsPPowerRoot.one p) hBA n)
  have hterm : ∀ j : ℕ, (-1 : K) ^ j • fermionicIntegral p hp2 (K := K)
        ((twistedPowCont 1 A B x (IsPPowerRoot.one p) hBA n).comp
          ⟨fun y ↦ (j : ℤ_[p]) + (d : ℤ_[p]) * y, by fun_prop⟩) =
      ((d : K) ^ n * (B / A) ^ j) * fermionicIntegral p hp2 (K := K)
        (twistedPowCont 1 (A ^ d) (B ^ d) ((x + (j : K)) / (d : K))
          (IsPPowerRoot.one p) hBAd n) := fun j ↦ by
    have hsq : (-1 : K) ^ j * (-1 : K) ^ j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [show (twistedPowCont 1 A B x (IsPPowerRoot.one p) hBA n).comp
          ⟨fun y ↦ (j : ℤ_[p]) + (d : ℤ_[p]) * y, by fun_prop⟩ =
        (((-1 : K) ^ j * (d : K) ^ n * (B / A) ^ j)) •
          twistedPowCont 1 (A ^ d) (B ^ d) ((x + (j : K)) / (d : K))
            (IsPPowerRoot.one p) hBAd n by
        ext y
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
          twistedPowCont_apply, padicTorsionChar_one_left, one_mul, smul_eq_mul,
          PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_natCast, map_add, map_mul, map_natCast]
        rw [show x + ((j : K) + (d : K) * algebraMap ℚ_[p] K (y : ℚ_[p])) =
            (d : K) * ((x + (j : K)) / (d : K) + algebraMap ℚ_[p] K (y : ℚ_[p])) by
          field_simp [hd_ne]; ring, mul_pow]
        have hmul := congrArg ((-1 : K) ^ j * ·)
          (fermionicSignedPow_natCast_add_odd_mul hd hBA hBAd j y)
        rw [← mul_assoc, hsq, one_mul] at hmul; rw [hmul]; ring,
      map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination ((d : K) ^ n * (B / A) ^ j * fermionicIntegral p hp2 (K := K)
      (twistedPowCont 1 (A ^ d) (B ^ d) ((x + (j : K)) / (d : K)) (IsPPowerRoot.one p) hBAd n)) *
      hsq
  rw [fermionicIntegral_twistedPowCont_eq hp2 k n x hA hBA,
    show ∑ j ∈ range d, (-1 : K) ^ j • fermionicIntegral p hp2 (K := K)
          ((twistedPowCont 1 A B x (IsPPowerRoot.one p) hBA n).comp
            ⟨fun y ↦ (j : ℤ_[p]) + (d : ℤ_[p]) * y, by fun_prop⟩) =
        (2 : K) ^ k * A * ((n.factorial : K) / ((n + k).factorial : K)) *
          (A ^ (d - 1) * (d : K) ^ n * ∑ j ∈ range d,
            (B / A) ^ j * ozdenPolyVal (n + k) ((x + (j : K)) / (d : K)) k (A ^ d) (B ^ d)) by
      rw [← mul_assoc, Finset.mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [hterm j, fermionicIntegral_twistedPowCont_eq hp2 k n ((x + (j : K)) / (d : K))
        (pow_ne_zero d hA) hBAd, show A ^ d = A * A ^ (d - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hd_pos]]; ring] at hdist
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero k h2) hA)
    (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))))) hdist

/-- Odd-modulus distribution identity for `ozdenPolyVal` at $k \le m$ via
`fermionicIntegral_distribution_odd`. -/
theorem ozdenPolyVal_distribution_of_padic (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d) {k m : ℕ}
    (hkm : k ≤ m) (x : K) {A B : K} (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    ozdenPolyVal m x k A B =
      A ^ (d - 1) * (d : K) ^ ((m : ℤ) - (k : ℤ)) *
        ∑ j ∈ range d,
          (B / A) ^ j * ozdenPolyVal m ((x + (j : K)) / (d : K)) k (A ^ d) (B ^ d) := by
  rw [show (d : K) ^ ((m : ℤ) - (k : ℤ)) = (d : K) ^ (m - k) by
    rw [← zpow_natCast, Int.ofNat_sub hkm]]
  simpa only [Nat.sub_add_cancel hkm] using
    ozdenPolyVal_add_distribution_of_padic hp2 hd (m - k) x k hA hBA

/-- Multinomial convolution identity for `multiTwistedOzdenNumber` (order-`1`, shift-`k` factors)
via `iteratedFermionicIntegral_prod`. -/
theorem multiTwistedOzdenNumber_eq_sum_piAntidiag_of_padic (hp2 : p ≠ 2) (n h : ℕ) {w : K}
    (k : ℕ) {A B : K} (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    multiTwistedOzdenNumber (n + k * h) h w k A B /
        (((k * h).factorial : K) * ((n + k * h).choose (k * h) : K)) =
      ∑ l ∈ piAntidiag (univ : Finset (Fin h)) n,
        (Nat.multinomial univ l : K) *
          ∏ i : Fin h,
            multiTwistedOzdenNumber (l i + k) 1 w k A B /
              ((k.factorial : K) * ((l i + k).choose k : K)) := by
  rw [← iteratedFermionicIntegral_multiTwistedPowCont_zero_eq hp2 h k n hw hA hBA,
    show multiTwistedPowCont h w A B 0 hw hBA n =
        ∑ l ∈ piAntidiag (univ : Finset (Fin h)) n, (Nat.multinomial univ l : K) •
          ⟨fun xs : Fin h → ℤ_[p] ↦ ∏ i : Fin h, twistedPowCont w A B 0 hw hBA (l i) (xs i),
            continuous_finsetProd Finset.univ fun i _ ↦
              (twistedPowCont w A B 0 hw hBA (l i)).continuous.comp (continuous_apply i)⟩ by
      ext xs
      simp only [multiTwistedPowCont_apply, zero_add, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul, twistedPowCont_apply]
      rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
      exact sum_congr rfl fun l _ ↦ by
        rw [padicTorsionChar_sum, Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring,
    map_sum, Finset.mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, iteratedFermionicIntegral_prod hp2 h
      (fun i ↦ twistedPowCont w A B 0 hw hBA (l i)), mul_left_comm]
  congr 1
  rw [show A⁻¹ ^ h * (2 : K)⁻¹ ^ (k * h) = ∏ _i : Fin h, (A⁻¹ * (2 : K)⁻¹ ^ k) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, pow_mul],
    ← Finset.prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by
    simpa only [twistedOzdenNumber_def] using
      fermionicIntegral_twistedPowCont_zero_eq hp2 k (l i) hw hA hBA

/-- Multinomial convolution identity for `multiTwistedOzdenPolyVal` isolating the `Fin.last m`
factor carrying `x` and `m` order-`1`, shift-`k` number factors. -/
theorem multiTwistedOzdenPolyVal_eq_sum_piAntidiag_of_padic (hp2 : p ≠ 2) (n m : ℕ) {w : K}
    (x : K) (k : ℕ) {A B : K} (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) :
    multiTwistedOzdenPolyVal (n + k * (m + 1)) (m + 1) w x k A B /
        (((k * (m + 1)).factorial : K) *
          ((n + k * (m + 1)).choose (k * (m + 1)) : K)) =
      ∑ l ∈ piAntidiag (univ : Finset (Fin (m + 1))) n,
        (Nat.multinomial univ l : K) *
          (multiTwistedOzdenPolyVal (l (Fin.last m) + k) 1 w x k A B /
            ((k.factorial : K) * ((l (Fin.last m) + k).choose k : K))) *
          ∏ j : Fin m,
            multiTwistedOzdenNumber (l j.castSucc + k) 1 w k A B /
              ((k.factorial : K) * ((l j.castSucc + k).choose k : K)) := by
  rw [← iteratedFermionicIntegral_multiTwistedPowCont_eq hp2 (m + 1) k n x hw hA hBA]
  let fac (l : Fin (m + 1) → ℕ) : Fin (m + 1) → C(ℤ_[p], K) :=
    Fin.snoc (fun j : Fin m ↦ twistedPowCont w A B 0 hw hBA (l j.castSucc))
      (twistedPowCont w A B x hw hBA (l (Fin.last m)))
  rw [show multiTwistedPowCont (m + 1) w A B x hw hBA n =
        ∑ l ∈ piAntidiag (univ : Finset (Fin (m + 1))) n, (Nat.multinomial univ l : K) •
          ⟨fun xs : Fin (m + 1) → ℤ_[p] ↦ ∏ i : Fin (m + 1), fac l i (xs i),
            continuous_finsetProd Finset.univ fun i _ ↦
              (fac l i).continuous.comp (continuous_apply i)⟩ by
      ext xs
      simp only [multiTwistedPowCont_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
      rw [add_sum_pow_eq_sum_piAntidiag m n x fun i ↦ algebraMap ℚ_[p] K (xs i : ℚ_[p]),
        Finset.mul_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [padicTorsionChar_sum, Fin.prod_univ_castSucc (n := m),
        Fin.prod_univ_castSucc (n := m) (fun i ↦ fermionicSignedPow p A B hBA (xs i)),
        Fin.prod_univ_castSucc (n := m) (fun i ↦ fac l i (xs i))]
      simp only [fac, Fin.snoc_last, Fin.snoc_castSucc, twistedPowCont_apply, zero_add,
        Finset.prod_mul_distrib]; ring,
    map_sum, Finset.mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, iteratedFermionicIntegral_prod hp2 (m + 1) (fac l),
    Fin.prod_univ_castSucc]
  simp only [fac, Fin.snoc_last, Fin.snoc_castSucc]
  have hlast := fermionicIntegral_twistedPowCont_twisted_eq hp2 k (l (Fin.last m)) x hw hA hBA
  rw [twistedOzdenPolyVal_def] at hlast
  rw [show A⁻¹ ^ (m + 1) * (2 : K)⁻¹ ^ (k * (m + 1)) * ((Nat.multinomial univ l : K) *
        ((∏ j : Fin m, fermionicIntegral p hp2 (K := K)
            (twistedPowCont w A B 0 hw hBA (l j.castSucc))) *
          fermionicIntegral p hp2 (K := K) (twistedPowCont w A B x hw hBA (l (Fin.last m))))) =
      (Nat.multinomial univ l : K) * ((A⁻¹ * (2 : K)⁻¹ ^ k) * fermionicIntegral p hp2 (K := K)
          (twistedPowCont w A B x hw hBA (l (Fin.last m)))) *
        ((∏ _j : Fin m, (A⁻¹ * (2 : K)⁻¹ ^ k)) * ∏ j : Fin m, fermionicIntegral p hp2 (K := K)
          (twistedPowCont w A B 0 hw hBA (l j.castSucc))) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring,
    hlast, ← Finset.prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun j _ ↦ by
    simpa only [twistedOzdenNumber_def] using
      fermionicIntegral_twistedPowCont_zero_eq hp2 k (l j.castSucc) hw hA hBA

end IntegralProofsOfIdentities

end Papers.arxiv_1201_1315
