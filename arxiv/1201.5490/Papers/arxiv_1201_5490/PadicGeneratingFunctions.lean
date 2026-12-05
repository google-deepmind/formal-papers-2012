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

public import Papers.arxiv_1201_5490.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# $p$-adic Generating Functions, Functional Equation, and Torsion Witnesses (`arxiv-1201.5490`)

This module formalizes the $p$-adic exponential generating functions, coefficient-uniqueness
principle, functional equation, rational $q$-bracket closed form, and $p$-power root-of-unity
witnesses for Sections 1–2 of Araci, Acikgoz, and Jolany (*On $p$-adic interpolating Function
Associated with Modified Dirichlet's type of twisted $q$-Euler Numbers and Polynomials with
weight $\alpha$*, `arXiv:1201.5490v1`):

1. **$p$-adic Park generating function and $q$-Euler numbers**: defines `parkEulerNumberPadic`
   and `parkGenFunPadic` via `fermionicQIntegralXd` on `‖t‖ < Padic.expRadius p`, establishing
   both the closed rational-exponential evaluation (`parkGenFunPadic_eq`) and the exponential
   Taylor series expansion (`hasSum_parkGenFunPadic`).
2. **$p$-adic exponential generating functions and Taylor uniqueness**: defines
   `modifiedDirichletGenFunPadic` and `modifiedEulerGenFunPadic` on `‖t‖ < Padic.expRadius p`,
   proves their exponential generating-series expansions (`hasSum_modifiedDirichletGenFunPadic`,
   `hasSum_modifiedEulerGenFunPadic`), and proves uniqueness of bounded coefficient sequences
   from generating-series equality (`modifiedDirichletEulerPoly_unique_of_hasSum`).
3. **Repaired $p$-adic functional equation and counterexample**: proves the weighted functional
   equation with `q_α^x * t` (`modifiedDirichletGenFunPadic_functional_eq`) and refutes the
   unweighted `q^x * t` exponent on `ℂ_[3]` (`counterexample_padic_functional_eq_missing_alpha`).
4. **Factored $q$-bracket closed form and nontrivial $T_p$ witness**: proves the factored
   denominator formula with `[α]_q^n * (1 - q)^n`
   (`modifiedDirichletEulerPoly_eq_closed_form_qBracket`) and constructs a nontrivial $p$-power
   root of unity `w ∈ T_p`, `w ≠ 1` in `ℂ_[p]` (`exists_isPRootOfUnity_ne_one_padicComplex`).

## Main declarations

* `Papers.arxiv_1201_5490.parkEulerNumberPadic`
* `Papers.arxiv_1201_5490.parkGenFunPadic`
* `Papers.arxiv_1201_5490.parkGenFunPadic_eq`
* `Papers.arxiv_1201_5490.hasSum_parkGenFunPadic`
* `Papers.arxiv_1201_5490.modifiedDirichletGenFunPadic`
* `Papers.arxiv_1201_5490.modifiedEulerGenFunPadic`
* `Papers.arxiv_1201_5490.hasSum_modifiedDirichletGenFunPadic`
* `Papers.arxiv_1201_5490.hasSum_modifiedEulerGenFunPadic`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerPoly_unique_of_hasSum`
* `Papers.arxiv_1201_5490.modifiedDirichletGenFunPadic_functional_eq`
* `Papers.arxiv_1201_5490.counterexample_padic_functional_eq_missing_alpha`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerPoly_eq_closed_form_qBracket`
* `Papers.arxiv_1201_5490.exists_isPRootOfUnity_ne_one_padicComplex`

## Source correspondence

* Section 1, Eq. (1.4) and Eq. (1.5) (lines 503–519): `parkEulerNumberPadic`,
  `parkGenFunPadic`, `parkGenFunPadic_eq`, `hasSum_parkGenFunPadic`
* Section 1, Eq. (1.8) (lines 552–560): `modifiedEulerGenFunPadic`,
  `hasSum_modifiedEulerGenFunPadic`
* Section 2, Definition 1 / Eqs. (2.1)–(2.2) and lines 645–653, 820–828:
  `modifiedDirichletGenFunPadic`, `hasSum_modifiedDirichletGenFunPadic`,
  `modifiedDirichletEulerPoly_unique_of_hasSum`
* Section 2, Corollary 1 (lines 700–722):
  `modifiedDirichletEulerPoly_eq_closed_form_qBracket`
* Section 2, functional equation (lines 802–807):
  `modifiedDirichletGenFunPadic_functional_eq`
* Section 1, lines 488–495 ($T_p$ in $\mathbb{C}_p$):
  `exists_isPRootOfUnity_ne_one_padicComplex`

## Formalization notes

* Section 2, unnumbered functional equation at lines 804–806 (`arXiv:1201.5490v1`): the second
  factor on the right-hand side writes $q^x t$ instead of $q^{\alpha x} t$, whereas lines
  813–815 immediately expand the factor with $q^{n \alpha x}$. Repaired with $q_\alpha^x t$ in
  `modifiedDirichletGenFunPadic_functional_eq` and refuted for $\alpha = 2$ on $\mathbb{C}_3$ in
  `counterexample_padic_functional_eq_missing_alpha`.
-/

public section

open Filter Topology

namespace Papers.arxiv_1201_5490

/-! ### 1. Exponential series integration and uniqueness helpers on $X_d$ -/

section ExpXdHelpers

private lemma norm_pow_div_factorial_le_expRadius {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] (z : K) (k : ℕ) :
    ‖z ^ k / (k.factorial : K)‖ ≤ (‖z‖ / Padic.expRadius p) ^ k := by
  rw [norm_div, norm_pow, div_eq_mul_inv, div_pow, ← norm_inv,
    show ‖z‖ ^ k * ‖((k.factorial : K)⁻¹)‖ = (‖z‖ ^ k / Padic.expRadius p ^ k) *
      (‖((k.factorial : K)⁻¹)‖ * Padic.expRadius p ^ k) by
      field_simp [(Padic.expRadius_pos (p := p)).ne']]
  exact mul_le_of_le_one_right
    (div_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg Padic.expRadius_pos.le _))
    (Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) k)

private lemma norm_dirichletChar_le_one {d : ℕ} [NeZero d] {K : Type*} [NormedField K]
    (χ : DirichletCharacter K d) (a : ZMod d) : ‖χ a‖ ≤ 1 := by
  by_cases hu : IsUnit a
  · have hpow : (χ a) ^ Fintype.card (ZMod d)ˣ = 1 := by
      rw [DirichletCharacter.toUnitHom_eq_char' χ hu, ← Units.val_pow_eq_pow_val, ← map_pow,
        pow_card_eq_one, map_one, Units.val_one]
    have hnp : ‖χ a‖ ^ Fintype.card (ZMod d)ˣ = 1 ^ Fintype.card (ZMod d)ˣ := by
      rw [← norm_pow, hpow, norm_one, one_pow]
    exact ((pow_left_inj₀ (norm_nonneg _) zero_le_one Fintype.card_ne_zero).mp hnp).le
  · rw [χ.map_nonunit hu, norm_zero]; exact zero_le_one

private lemma continuous_exp_mul_of_norm_le_one {p d : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {t : K}
    (ht : ‖t‖ < Padic.expRadius p) (ψ : C(Xd p d, K)) (hψ : ∀ ξ, ‖ψ ξ‖ ≤ 1) :
    Continuous fun ξ : Xd p d ↦ Padic.exp (t * ψ ξ) := by
  have hsum_unif : Summable fun k : ℕ ↦ (‖t‖ / Padic.expRadius p) ^ k :=
    summable_geometric_of_lt_one (div_nonneg (norm_nonneg t) (Padic.expRadius_pos (p := p)).le)
      ((div_lt_one (Padic.expRadius_pos (p := p))).mpr ht)
  have hcont : Continuous fun ξ : Xd p d ↦
      ∑' k : ℕ, (k.factorial : K)⁻¹ * (t * ψ ξ) ^ k := by
    refine continuous_tsum
      (fun k ↦ continuous_const.mul ((continuous_const.mul ψ.continuous).pow k))
      hsum_unif fun k ξ ↦ ?_
    have harg_le : ‖t * ψ ξ‖ ≤ ‖t‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg t) (hψ ξ)
    rw [norm_mul, norm_pow, mul_comm ‖(k.factorial : K)⁻¹‖, norm_inv, ← div_eq_mul_inv,
      ← norm_pow, ← norm_div]
    refine (norm_pow_div_factorial_le_expRadius (p := p) (K := K) (t * ψ ξ) k).trans ?_
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) harg_le k)
      (pow_nonneg (Padic.expRadius_pos (p := p)).le k)
  simpa only [Padic.exp_def] using hcont

private lemma hasSum_fermionicQIntegralXd_exp {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hd : Odd d) {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [CompleteSpace K] {q : K} (hq : ‖q - 1‖ < 1) {t : K} (ht : ‖t‖ < Padic.expRadius p)
    (φ ψ : C(Xd p d, K)) (hφ : ∀ ξ, ‖φ ξ‖ ≤ 1) (hψ : ∀ ξ, ‖ψ ξ‖ ≤ 1) :
    HasSum (fun n : ℕ ↦
        fermionicQIntegralXd p d hp2 hd q hq
          ⟨fun ξ ↦ φ ξ * ψ ξ ^ n, Continuous.mul φ.continuous (ψ.continuous.pow n)⟩ *
          (t ^ n / (n.factorial : K)))
      (fermionicQIntegralXd p d hp2 hd q hq
        ⟨fun ξ ↦ φ ξ * Padic.exp (t * ψ ξ),
          φ.continuous.mul (continuous_exp_mul_of_norm_le_one ht ψ hψ)⟩) := by
  have : NeZero d := ⟨hd.pos.ne'⟩
  let g : ℕ → C(Xd p d, K) := fun n ↦
    ((n.factorial : K)⁻¹ * t ^ n) •
      (⟨fun ξ ↦ φ ξ * ψ ξ ^ n, Continuous.mul φ.continuous (ψ.continuous.pow n)⟩ : C(Xd p d, K))
  let gexp : C(Xd p d, K) :=
    ⟨fun ξ ↦ φ ξ * Padic.exp (t * ψ ξ),
      φ.continuous.mul (continuous_exp_mul_of_norm_le_one ht ψ hψ)⟩
  have hr_pos : 0 < Padic.expRadius p := Padic.expRadius_pos (p := p)
  have hnorm_g : ∀ n : ℕ, ‖g n‖ ≤ (‖t‖ / Padic.expRadius p) ^ n := fun n ↦ by
    rw [ContinuousMap.norm_le _ (pow_nonneg (div_nonneg (norm_nonneg t) hr_pos.le) n)]
    intro ξ
    simp only [g, ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
    have hfac : ‖(n.factorial : K)⁻¹ * t ^ n‖ ≤ (‖t‖ / Padic.expRadius p) ^ n := by
      rw [mul_comm, ← div_eq_mul_inv]; exact norm_pow_div_factorial_le_expRadius (p := p) t n
    have hψn : ‖ψ ξ‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) (hψ ξ)
    rw [norm_mul, norm_mul (φ ξ), norm_pow (ψ ξ) n]
    calc ‖(n.factorial : K)⁻¹ * t ^ n‖ * (‖φ ξ‖ * ‖ψ ξ‖ ^ n)
        ≤ (‖t‖ / Padic.expRadius p) ^ n * (1 * 1) := by gcongr; exact hφ ξ
      _ = (‖t‖ / Padic.expRadius p) ^ n := by ring
  have hg0 : Summable fun n : ℕ ↦ (‖t‖ / Padic.expRadius p) ^ n :=
    summable_geometric_of_lt_one (div_nonneg (norm_nonneg t) hr_pos.le)
      ((div_lt_one hr_pos).mpr ht)
  have hg_sum : Summable g := Summable.of_norm_bounded hg0 hnorm_g
  have hhas : HasSum g gexp := by
    refine hg_sum.hasSum_iff_tendsto_nat.mpr (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
    have hgeom : Tendsto (fun N : ℕ ↦ (‖t‖ / Padic.expRadius p) ^ N /
        (1 - ‖t‖ / Padic.expRadius p)) atTop (𝓝 0) := by
      simpa only [zero_div] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg t) hr_pos.le)
          ((div_lt_one hr_pos).mpr ht)).div_const _
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hgeom
    have h1_pos : 0 < 1 - ‖t‖ / Padic.expRadius p := sub_pos.mpr ((div_lt_one hr_pos).mpr ht)
    rw [ContinuousMap.norm_le _
      (div_nonneg (pow_nonneg (div_nonneg (norm_nonneg t) hr_pos.le) N) h1_pos.le)]
    intro ξ
    have hsub : (∑ n ∈ Finset.range N, g n) ξ - gexp ξ = -(∑' n : ℕ, (g (n + N)) ξ) := by
      have hξ_sum : Summable fun n : ℕ ↦ (g n) ξ :=
        Summable.of_norm_bounded hg0 fun n ↦
          (ContinuousMap.norm_coe_le_norm (g n) ξ).trans (hnorm_g n)
      have hexp_ξ : gexp ξ = ∑' n : ℕ, (g n) ξ := by
        have hexp_summable : Summable fun n : ℕ ↦ (n.factorial : K)⁻¹ * (t * ψ ξ) ^ n := by
          refine Summable.of_norm_bounded hg0 fun n ↦ ?_
          rw [mul_comm (n.factorial : K)⁻¹, ← div_eq_mul_inv]
          refine (norm_pow_div_factorial_le_expRadius (p := p) (t * ψ ξ) n).trans ?_
          rw [div_pow, div_pow]
          refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ n)
            (pow_nonneg hr_pos.le n)
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg t) (hψ ξ)
        change φ ξ * Padic.exp (t * ψ ξ) = ∑' n : ℕ, (g n) ξ
        rw [Padic.exp_def, ← hexp_summable.tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        simp only [g, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
        rw [mul_pow]; ring
      have htail := hξ_sum.sum_add_tsum_nat_add N
      rw [ContinuousMap.coe_sum, Finset.sum_apply, hexp_ξ, ← htail]; ring
    rw [ContinuousMap.coe_sub, Pi.sub_apply, hsub, norm_neg]
    have hle : ∀ n : ℕ, ‖(g (n + N)) ξ‖ ≤
        (‖t‖ / Padic.expRadius p) ^ N * (‖t‖ / Padic.expRadius p) ^ n := fun n ↦
      (ContinuousMap.norm_coe_le_norm _ ξ).trans
        ((hnorm_g (n + N)).trans_eq (by rw [pow_add, mul_comm]))
    have hsumm_n : Summable fun n : ℕ ↦ ‖(g (n + N)) ξ‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (hg0.mul_left _)
    refine (norm_tsum_le_tsum_norm hsumm_n).trans ?_
    calc ∑' n : ℕ, ‖(g (n + N)) ξ‖
        ≤ ∑' n : ℕ, (‖t‖ / Padic.expRadius p) ^ N * (‖t‖ / Padic.expRadius p) ^ n :=
          hsumm_n.tsum_le_tsum hle (hg0.mul_left _)
      _ = (‖t‖ / Padic.expRadius p) ^ N * ∑' n : ℕ, (‖t‖ / Padic.expRadius p) ^ n := tsum_mul_left
      _ = (‖t‖ / Padic.expRadius p) ^ N / (1 - ‖t‖ / Padic.expRadius p) := by
          rw [tsum_geometric_of_lt_one (div_nonneg (norm_nonneg t) hr_pos.le)
            ((div_lt_one hr_pos).mpr ht), ← div_eq_mul_inv]
  refine (hhas.map (fermionicQIntegralXd p d hp2 hd q hq)
    (fermionicQIntegralXd p d hp2 hd q hq).continuous).congr_fun fun n ↦ ?_
  dsimp only [g, Function.comp_apply]
  rw [map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm (t ^ n), mul_comm]

private lemma coeff_eq_of_exp_hasSum {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {u v : ℕ → K}
    (hu : ∃ C ≥ 0, ∀ n, ‖u n‖ ≤ C) (hv : ∃ C ≥ 0, ∀ n, ‖v n‖ ≤ C)
    (heq : ∀ t : K, ‖t‖ < Padic.expRadius p → ∃ z : K,
      HasSum (fun n ↦ u n * (t ^ n / (n.factorial : K))) z ∧
        HasSum (fun n ↦ v n * (t ^ n / (n.factorial : K))) z) :
    ∀ n : ℕ, u n = v n := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨Cu, hCu0, hCu⟩ := hu
  obtain ⟨Cv, hCv0, hCv⟩ := hv
  let a : ℕ → K := fun n ↦ u n / (n.factorial : K)
  let b : ℕ → K := fun n ↦ v n / (n.factorial : K)
  have ha : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖a n‖ * Padic.expRadius p ^ n ≤ C := ⟨Cu, hCu0, fun n ↦ by
    rw [show ‖a n‖ * Padic.expRadius p ^ n =
        ‖u n‖ * (‖((n.factorial : K)⁻¹)‖ * Padic.expRadius p ^ n) by
      simp only [a, div_eq_mul_inv, norm_mul, mul_assoc]]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) n)).trans
      (hCu n)⟩
  have hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖b n‖ * Padic.expRadius p ^ n ≤ C := ⟨Cv, hCv0, fun n ↦ by
    rw [show ‖b n‖ * Padic.expRadius p ^ n =
        ‖v n‖ * (‖((n.factorial : K)⁻¹)‖ * Padic.expRadius p ^ n) by
      simp only [b, div_eq_mul_inv, norm_mul, mul_assoc]]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) n)).trans
      (hCv n)⟩
  let s : ℕ → K := fun m ↦ algebraMap ℚ_[p] K (((p : ℕ) : ℚ_[p]) ^ m)
  have hsn : ∀ m, ‖s m‖ = (p : ℝ)⁻¹ ^ m := fun m ↦ by
    simp only [s, norm_algebraMap', norm_pow, Padic.norm_p]
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simp_rw [hsn]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)))
  have hs_ne : ∀ m, s m ≠ 0 := fun m ↦ norm_ne_zero_iff.mp
    (by rw [hsn]; exact pow_ne_zero m (inv_ne_zero (by exact_mod_cast hp.out.ne_zero)))
  have hab : ∀ n : ℕ, a n = b n :=
    PowerSeries.coeff_eq_of_tsum_eq_eventually (Padic.expRadius_pos (p := p)) ha hb hs0 hs_ne (by
      filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hs0).eventually
        (Iio_mem_nhds (Padic.expRadius_pos (p := p)))] with m hm
      obtain ⟨z, hu_s, hv_s⟩ := heq (s m) hm
      have h1 : HasSum (fun n ↦ a n * s m ^ n) z :=
        hu_s.congr_fun fun n ↦ by simp only [a]; ring
      have h2 : HasSum (fun n ↦ b n * s m ^ n) z :=
        hv_s.congr_fun fun n ↦ by simp only [b]; ring
      rw [h1.tsum_eq, h2.tsum_eq])
  exact fun n ↦ (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp (hab n)

end ExpXdHelpers

/-! ### 2. $p$-adic Park generating function and $q$-Euler numbers -/

section ParkGenFunPadic

/-- For `‖t‖ < Padic.expRadius p` and `x ∈ ℤ_[p]`, `Padic.exp (t * x)` agrees with the Mahler
$q$-power `PadicInt.padicQPow p (Padic.exp t) _ x`. -/
theorem exp_mul_padicInt_eq_padicQPow {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {t : K}
    (ht : ‖t‖ < Padic.expRadius p) (x : ℤ_[p]) :
    Padic.exp (t * algebraMap ℚ_[p] K (x : ℚ_[p])) =
      PadicInt.padicQPow p (Padic.exp t)
        (by rw [Padic.norm_exp_sub_one_eq ht]; exact ht.trans Padic.expRadius_lt_one) x := by
  have he_rad : ‖1 - Padic.exp t‖ < Padic.expRadius p := by
    rwa [norm_sub_rev, Padic.norm_exp_sub_one_eq ht]
  have hlog : Padic.qLog (Padic.exp t) = t :=
    Padic.exp_injOn (by rwa [Padic.norm_qLog_eq he_rad]) ht (Padic.exp_qLog he_rad)
  rw [← Padic.qPow_eq_padicQPow he_rad x, Padic.qPow_def, hlog, mul_comm]

/-- Continuity of `ξ ↦ Padic.exp (t * ξ)` on the profinite space `Xd p d` for
`‖t‖ < Padic.expRadius p`. -/
lemma continuous_exp_mul_padicInt {p d : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {t : K}
    (ht : ‖t‖ < Padic.expRadius p) :
    Continuous fun ξ : Xd p d ↦ Padic.exp (t * algebraMap ℚ_[p] K (ξ.toPadicInt : ℚ_[p])) := by
  have he : ‖Padic.exp t - 1‖ < 1 := by
    rw [Padic.norm_exp_sub_one_eq ht]; exact ht.trans Padic.expRadius_lt_one
  exact ((PadicInt.padicQPow p (Padic.exp t) he).continuous.comp Xd.continuous_toPadicInt).congr
    fun ξ ↦ (exp_mul_padicInt_eq_padicQPow ht ξ.toPadicInt).symm

/-- Twisted $q$-Euler number $E_{n,\chi,w}^q = \int_{X_d} \chi(\xi) w^\xi \xi^n \, d\mu_{-q}(\xi)$
over a complete ultrametric `ℚ_[p]`-Banach field `K`. -/
noncomputable def parkEulerNumberPadic (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {d : ℕ} (hd : Odd d) (χ : DirichletCharacter K d) (q w : K) (hq : ‖q - 1‖ < 1)
    (hw : ‖w - 1‖ < 1) (n : ℕ) : K :=
  fermionicQIntegralXd p d hp2 hd q hq
    ⟨fun ξ ↦ χ ξ.toZMod * PadicInt.padicQPow p w hw ξ.toPadicInt *
        algebraMap ℚ_[p] K (ξ.toPadicInt : ℚ_[p]) ^ n,
      Continuous.mul (by fun_prop)
        (((TauCeti.continuous_padicIntAlgebraMap (p := p) (K := K)).comp
          Xd.continuous_toPadicInt).congr
          (fun ξ ↦ TauCeti.padicIntAlgebraMap_apply ξ.toPadicInt) |>.pow n)⟩

/-- Exponential generating function $F_{w,\chi}^q(t) =
\int_{X_d} \chi(\xi) w^\xi \exp(t \xi) \, d\mu_{-q}(\xi)$ on `‖t‖ < Padic.expRadius p`. -/
noncomputable def parkGenFunPadic (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {d : ℕ} (hd : Odd d) (χ : DirichletCharacter K d) (q w : K) (hq : ‖q - 1‖ < 1)
    (hw : ‖w - 1‖ < 1) {t : K} (ht : ‖t‖ < Padic.expRadius p) : K :=
  fermionicQIntegralXd p d hp2 hd q hq
    ⟨fun ξ ↦ χ ξ.toZMod * PadicInt.padicQPow p w hw ξ.toPadicInt *
        Padic.exp (t * algebraMap ℚ_[p] K (ξ.toPadicInt : ℚ_[p])),
      Continuous.mul (by fun_prop) (continuous_exp_mul_padicInt ht)⟩

section ParkGenFunProps

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Definitional unfolding of `parkEulerNumberPadic`. -/
theorem parkEulerNumberPadic_def (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (q w : K) (hq : ‖q - 1‖ < 1) (hw : ‖w - 1‖ < 1) (n : ℕ) :
    parkEulerNumberPadic p hp2 hd χ q w hq hw n =
      fermionicQIntegralXd p d hp2 hd q hq
        ⟨fun ξ ↦ χ ξ.toZMod * PadicInt.padicQPow p w hw ξ.toPadicInt *
            algebraMap ℚ_[p] K (ξ.toPadicInt : ℚ_[p]) ^ n,
          Continuous.mul (by fun_prop)
            (((TauCeti.continuous_padicIntAlgebraMap (p := p) (K := K)).comp
              Xd.continuous_toPadicInt).congr
              (fun ξ ↦ TauCeti.padicIntAlgebraMap_apply ξ.toPadicInt) |>.pow n)⟩ := by rfl

/-- Definitional unfolding of `parkGenFunPadic`. -/
theorem parkGenFunPadic_def (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (q w : K) (hq : ‖q - 1‖ < 1) (hw : ‖w - 1‖ < 1)
    {t : K} (ht : ‖t‖ < Padic.expRadius p) :
    parkGenFunPadic p hp2 hd χ q w hq hw ht =
      fermionicQIntegralXd p d hp2 hd q hq
        ⟨fun ξ ↦ χ ξ.toZMod * PadicInt.padicQPow p w hw ξ.toPadicInt *
            Padic.exp (t * algebraMap ℚ_[p] K (ξ.toPadicInt : ℚ_[p])),
          Continuous.mul (by fun_prop) (continuous_exp_mul_padicInt ht)⟩ := by rfl

/-- Closed-form evaluation of `parkGenFunPadic` over $X_d$:
$F_{w,\chi}^q(t) = \frac{[2]_q \sum_{i=0}^{d-1} (-1)^{d-1-i} q^i \chi(i) w^i \exp(t i)}{q^d w^d
\exp(t d) + 1}$. -/
theorem parkGenFunPadic_eq (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (q w : K) (hq : ‖q - 1‖ < 1) (hw : ‖w - 1‖ < 1)
    {t : K} (ht : ‖t‖ < Padic.expRadius p) :
    parkGenFunPadic p hp2 hd χ q w hq hw ht =
      (QAnalogue.qInt q 2 * ∑ i ∈ Finset.range d,
          (-1 : K) ^ (d - 1 - i) * q ^ i * χ i * w ^ i * Padic.exp (t * (i : K))) /
        (q ^ d * w ^ d * Padic.exp (t * (d : K)) + 1) := by
  let f : C(Xd p d, K) :=
    ⟨fun ξ ↦ χ ξ.toZMod * PadicInt.padicQPow p w hw ξ.toPadicInt *
        Padic.exp (t * algebraMap ℚ_[p] K (ξ.toPadicInt : ℚ_[p])),
      Continuous.mul (by fun_prop) (continuous_exp_mul_padicInt ht)⟩
  have hshift := fermionicQIntegralXd_alternating_shift_eq hp2 hd hq f hd.pos
  have heven : Even (d - 1) := Odd.tsub_odd hd odd_one
  have htd : ‖t * (d : K)‖ < Padic.expRadius p := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg t)
      (IsUltrametricDist.norm_natCast_le_one K d)).trans_lt ht
  have hf_shift : f.comp (Xd.shiftMap p d hd.pos.ne' d) =
      (w ^ d * Padic.exp (t * (d : K))) • f := by
    ext ξ
    simp only [f, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      smul_eq_mul, Xd.toZMod_shiftMap, Xd.toPadicInt_shiftMap, ZMod.natCast_self, add_zero]
    have htξ : ‖t * algebraMap ℚ_[p] K (ξ.toPadicInt : ℚ_[p])‖ < Padic.expRadius p := by
      rw [norm_mul, norm_algebraMap', PadicInt.norm_coe]
      exact (mul_le_of_le_one_right (norm_nonneg t) (PadicInt.norm_le_one _)).trans_lt ht
    rw [PadicInt.padicQPow_add, PadicInt.padicQPow_natCast, PadicInt.coe_add,
      PadicInt.coe_natCast, map_add, map_natCast, mul_add, Padic.exp_add htξ htd]
    ring
  have hden_ne : q ^ d * w ^ d * Padic.exp (t * (d : K)) + 1 ≠ 0 := by
    have hqd : ‖q ^ d - 1‖ < 1 := by
      simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d
    have hwd : ‖w ^ d - 1‖ < 1 := by
      simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw d
    have hed : ‖Padic.exp (t * (d : K)) - 1‖ < 1 := by
      rw [Padic.norm_exp_sub_one_eq htd]; exact htd.trans Padic.expRadius_lt_one
    have hprod : ‖q ^ d * w ^ d * Padic.exp (t * (d : K)) - 1‖ < 1 :=
      PadicInt.norm_mul_sub_one_lt_one (PadicInt.norm_mul_sub_one_lt_one hqd hwd) hed
    rw [add_comm]
    simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hprod 1
  rw [hf_shift, map_smul, heven.neg_one_pow, one_smul] at hshift
  simp only [smul_eq_mul] at hshift
  rw [parkGenFunPadic_def, eq_div_iff hden_ne]
  calc fermionicQIntegralXd p d hp2 hd q hq f *
        (q ^ d * w ^ d * Padic.exp (t * (d : K)) + 1)
      = fermionicQIntegralXd p d hp2 hd q hq f +
          q ^ d * (w ^ d * Padic.exp (t * (d : K)) *
            fermionicQIntegralXd p d hp2 hd q hq f) := by ring
    _ = QAnalogue.qInt q 2 * ∑ l ∈ Finset.range d,
          (-1 : K) ^ (d - 1 - l) * (q ^ l * f (Xd.ofNat p d hd.pos.ne' l)) := hshift
    _ = QAnalogue.qInt q 2 * ∑ i ∈ Finset.range d,
          (-1 : K) ^ (d - 1 - i) * q ^ i * χ i * w ^ i * Padic.exp (t * (i : K)) := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [f, ContinuousMap.coe_mk, Xd.toZMod_ofNat, Xd.toPadicInt_ofNat,
          PadicInt.padicQPow_natCast, PadicInt.coe_natCast, map_natCast]
        ring

/-- Exponential Taylor series expansion of `parkGenFunPadic` in terms of `parkEulerNumberPadic`
on `‖t‖ < Padic.expRadius p`:
$\sum_{n=0}^\infty E_{n,\chi,w}^q \frac{t^n}{n!} = F_{w,\chi}^q(t)$. -/
theorem hasSum_parkGenFunPadic (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (q w : K) (hq : ‖q - 1‖ < 1) (hw : ‖w - 1‖ < 1)
    {t : K} (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ parkEulerNumberPadic p hp2 hd χ q w hq hw n * (t ^ n / (n.factorial : K)))
      (parkGenFunPadic p hp2 hd χ q w hq hw ht) := by
  have : NeZero d := ⟨hd.pos.ne'⟩
  let φ : C(Xd p d, K) :=
    ⟨fun ξ ↦ χ ξ.toZMod * PadicInt.padicQPow p w hw ξ.toPadicInt, by fun_prop⟩
  let ψ : C(Xd p d, K) :=
    ⟨fun ξ ↦ algebraMap ℚ_[p] K (ξ.toPadicInt : ℚ_[p]),
      ((TauCeti.continuous_padicIntAlgebraMap (p := p) (K := K)).comp
        Xd.continuous_toPadicInt).congr fun ξ ↦ TauCeti.padicIntAlgebraMap_apply ξ.toPadicInt⟩
  have hφ : ∀ ξ, ‖φ ξ‖ ≤ 1 := fun ξ ↦ by
    simp only [φ, ContinuousMap.coe_mk, norm_mul, norm_padicQPow_eq_one hw, mul_one]
    exact norm_dirichletChar_le_one χ ξ.toZMod
  have hψ : ∀ ξ, ‖ψ ξ‖ ≤ 1 := fun ξ ↦ by
    simp only [ψ, ContinuousMap.coe_mk, norm_algebraMap', PadicInt.norm_coe]
    exact PadicInt.norm_le_one _
  rw [parkGenFunPadic_def]; simp_rw [parkEulerNumberPadic_def]
  exact hasSum_fermionicQIntegralXd_exp hp2 hd hq ht φ ψ hφ hψ

end ParkGenFunProps

end ParkGenFunPadic

/-! ### 3. $p$-adic exponential generating functions and Taylor uniqueness -/

section PadicGenFun

/-- Continuity of `ξ ↦ Padic.exp (t * [x + ξ]_{q_α})` on the profinite domain `Xd p d` for
`‖q_α - 1‖ < 1` and `‖t‖ < Padic.expRadius p`. -/
lemma continuous_exp_padicQBracket {p d : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q_α : K}
    (hq_α : ‖q_α - 1‖ < 1) {t : K} (ht : ‖t‖ < Padic.expRadius p) (x : ℤ_[p]) :
    Continuous fun ξ : Xd p d ↦
      Padic.exp (t * PadicInt.padicQBracket p q_α hq_α (x + ξ.toPadicInt)) :=
  continuous_exp_mul_of_norm_le_one ht
    ⟨fun ξ ↦ PadicInt.padicQBracket p q_α hq_α (x + ξ.toPadicInt), by fun_prop⟩
    (fun ξ ↦ norm_padicQBracket_le_one hq_α (x + ξ.toPadicInt))

/-- $p$-adic exponential generating function $\mathcal{F}_p^{(\alpha)}(t, x, q, w \mid \chi)$
on `‖t‖ < Padic.expRadius p`. -/
noncomputable def modifiedDirichletGenFunPadic (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {d : ℕ} (hd : Odd d) (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1) {t : K} (ht : ‖t‖ < Padic.expRadius p)
    (x : ℤ_[p]) : K :=
  fermionicQIntegralXd p d hp2 hd q hq
    ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ ξ.toZMod *
        PadicInt.padicQPow p w hw ξ.toPadicInt *
        Padic.exp (t * PadicInt.padicQBracket p q_α hq_α (x + ξ.toPadicInt)),
      Continuous.mul (by fun_prop) (continuous_exp_padicQBracket hq_α ht x)⟩

/-- Unweighted $p$-adic exponential generating function (`d = 1`, `χ = 1`) on
`‖t‖ < Padic.expRadius p`. -/
noncomputable def modifiedEulerGenFunPadic (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q q_α w : K) (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1)
    {t : K} (ht : ‖t‖ < Padic.expRadius p) (x : ℤ_[p]) : K :=
  modifiedDirichletGenFunPadic p hp2 odd_one (1 : DirichletCharacter K 1) q q_α w hq hq_α hw ht x

section PadicGenFunProps

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Definitional unfolding of `modifiedDirichletGenFunPadic`. -/
theorem modifiedDirichletGenFunPadic_def (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1)
    (hw : ‖w - 1‖ < 1) {t : K} (ht : ‖t‖ < Padic.expRadius p) (x : ℤ_[p]) :
    modifiedDirichletGenFunPadic p hp2 hd χ q q_α w hq hq_α hw ht x =
      fermionicQIntegralXd p d hp2 hd q hq
        ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ ξ.toZMod *
            PadicInt.padicQPow p w hw ξ.toPadicInt *
            Padic.exp (t * PadicInt.padicQBracket p q_α hq_α (x + ξ.toPadicInt)),
          Continuous.mul (by fun_prop) (continuous_exp_padicQBracket hq_α ht x)⟩ := by rfl

/-- Definitional unfolding of `modifiedEulerGenFunPadic`. -/
theorem modifiedEulerGenFunPadic_def (hp2 : p ≠ 2) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1) {t : K} (ht : ‖t‖ < Padic.expRadius p)
    (x : ℤ_[p]) :
    modifiedEulerGenFunPadic p hp2 q q_α w hq hq_α hw ht x =
      modifiedDirichletGenFunPadic p hp2 odd_one (1 : DirichletCharacter K 1)
        q q_α w hq hq_α hw ht x := by rfl

/-- Exponential Taylor series expansion of `modifiedDirichletGenFunPadic`: for
`‖t‖ < Padic.expRadius p`,
$\sum_{n=0}^\infty \widetilde{E}_{n,q}^{(\alpha,w)}(x \mid \chi) \frac{t^n}{n!} =
\mathcal{F}_p^{(\alpha)}(t, x, q, w \mid \chi)$. -/
theorem hasSum_modifiedDirichletGenFunPadic (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1)
    (hw : ‖w - 1‖ < 1) {t : K} (ht : ‖t‖ < Padic.expRadius p) (x : ℤ_[p]) :
    HasSum (fun n : ℕ ↦
        modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq hq_α hw n x *
          (t ^ n / (n.factorial : K)))
      (modifiedDirichletGenFunPadic p hp2 hd χ q q_α w hq hq_α hw ht x) := by
  have : NeZero d := ⟨hd.pos.ne'⟩
  let φ : C(Xd p d, K) :=
    ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ ξ.toZMod *
        PadicInt.padicQPow p w hw ξ.toPadicInt, by fun_prop⟩
  let ψ : C(Xd p d, K) :=
    ⟨fun ξ ↦ PadicInt.padicQBracket p q_α hq_α (x + ξ.toPadicInt), by fun_prop⟩
  have hφ : ∀ ξ, ‖φ ξ‖ ≤ 1 := fun ξ ↦ by
    simp only [φ, ContinuousMap.coe_mk, norm_mul, norm_padicQPow_eq_one hq,
      norm_padicQPow_eq_one hw, one_mul, mul_one]
    exact norm_dirichletChar_le_one χ ξ.toZMod
  have hψ : ∀ ξ, ‖ψ ξ‖ ≤ 1 := fun ξ ↦ norm_padicQBracket_le_one hq_α (x + ξ.toPadicInt)
  rw [modifiedDirichletGenFunPadic_def]; simp_rw [modifiedDirichletEulerPoly_def]
  exact hasSum_fermionicQIntegralXd_exp hp2 hd hq ht φ ψ hφ hψ

/-- Unweighted exponential generating-series expansion for `modifiedEulerPoly` on
`‖t‖ < Padic.expRadius p`. -/
theorem hasSum_modifiedEulerGenFunPadic (hp2 : p ≠ 2) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1) {t : K} (ht : ‖t‖ < Padic.expRadius p)
    (x : ℤ_[p]) :
    HasSum (fun n : ℕ ↦
        modifiedEulerPoly p hp2 q q_α w hq hq_α hw n x * (t ^ n / (n.factorial : K)))
      (modifiedEulerGenFunPadic p hp2 q q_α w hq hq_α hw ht x) := by
  simpa only [modifiedDirichletEulerPoly_one_eq, modifiedEulerGenFunPadic_def] using
    hasSum_modifiedDirichletGenFunPadic hp2 odd_one (1 : DirichletCharacter K 1)
      q q_α w hq hq_α hw ht x

/-- Uniqueness of bounded exponential generating-series coefficients on `‖t‖ < Padic.expRadius p`:
if a bounded sequence `c : ℕ → K` has exponential generating function
`modifiedDirichletGenFunPadic` on the open convergence disc, then `c n` equals
`modifiedDirichletEulerPoly` for every `n`. -/
theorem modifiedDirichletEulerPoly_unique_of_hasSum (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1)
    (hw : ‖w - 1‖ < 1) (x : ℤ_[p]) {c : ℕ → K} (hc_bdd : ∃ C ≥ 0, ∀ n, ‖c n‖ ≤ C)
    (hc_sum : ∀ (t : K) (ht : ‖t‖ < Padic.expRadius p),
      HasSum (fun n : ℕ ↦ c n * (t ^ n / (n.factorial : K)))
        (modifiedDirichletGenFunPadic p hp2 hd χ q q_α w hq hq_α hw ht x)) :
    ∀ n : ℕ, c n = modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq hq_α hw n x := by
  have : NeZero d := ⟨hd.pos.ne'⟩
  have hqd : ‖q ^ d - 1‖ < 1 := by
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d
  have hb_bdd : ∃ C ≥ 0, ∀ n,
      ‖modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq hq_α hw n x‖ ≤ C := by
    refine ⟨‖(1 + q) / (1 + q ^ d)‖ * (d : ℝ), by positivity, fun n ↦ ?_⟩
    rw [modifiedDirichletEulerPoly_def, fermionicQIntegralXd_eq_sum_fermionicQIntegral,
      smul_eq_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le (Finset.range d) _).trans ?_) (norm_nonneg _)
    have hterm : ∀ i ∈ Finset.range d,
        ‖(-q) ^ i • PadicInt.fermionicQIntegral p hp2 (q ^ d) hqd
          ((⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ ξ.toZMod *
              PadicInt.padicQPow p w hw ξ.toPadicInt *
              PadicInt.padicQBracket p q_α hq_α (x + ξ.toPadicInt) ^ n,
            by fun_prop⟩ : C(Xd p d, K)).comp (Xd.cosetMap p d hd.pos.ne' i))‖ ≤ 1 := by
      intro i _
      rw [smul_eq_mul, norm_mul, norm_pow, norm_neg,
        show ‖q‖ = 1 by
          simpa only [PadicInt.padicQPow_one_right] using norm_padicQPow_eq_one (p := p) hq 1,
        one_pow, one_mul]
      refine (PadicInt.norm_fermionicQIntegral_le hp2 hqd _).trans ?_
      rw [ContinuousMap.norm_le _ zero_le_one]; intro η
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, norm_mul, norm_pow,
        norm_padicQPow_eq_one hq, norm_padicQPow_eq_one hw, one_mul, mul_one]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) n)
        (norm_dirichletChar_le_one χ _)).trans
        (pow_le_one₀ (norm_nonneg _) (norm_padicQBracket_le_one hq_α _))
    simpa using Finset.sum_le_sum hterm
  exact coeff_eq_of_exp_hasSum hc_bdd hb_bdd fun t ht ↦
    ⟨modifiedDirichletGenFunPadic p hp2 hd χ q q_α w hq hq_α hw ht x, hc_sum t ht,
      hasSum_modifiedDirichletGenFunPadic hp2 hd χ q q_α w hq hq_α hw ht x⟩

/-! ### 4. Repaired $p$-adic functional equation and counterexample -/

/-- Weighted $p$-adic functional equation for `modifiedDirichletGenFunPadic`:
$\mathcal{F}_p^{(\alpha)}(t, x, q, w \mid \chi) =
\exp(t [x]_{q_\alpha})\, \mathcal{F}_p^{(\alpha)}(q_\alpha^x t, 0, q, w \mid \chi)$. -/
theorem modifiedDirichletGenFunPadic_functional_eq (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1)
    (hw : ‖w - 1‖ < 1) {t : K} (ht : ‖t‖ < Padic.expRadius p) (x : ℤ_[p]) :
    modifiedDirichletGenFunPadic p hp2 hd χ q q_α w hq hq_α hw ht x =
      Padic.exp (t * PadicInt.padicQBracket p q_α hq_α x) *
        modifiedDirichletGenFunPadic p hp2 hd χ q q_α w hq hq_α hw
          (t := PadicInt.padicQPow p q_α hq_α x * t)
          (by rw [norm_mul, norm_padicQPow_eq_one hq_α, one_mul]; exact ht) 0 := by
  have ht1 : ‖t * PadicInt.padicQBracket p q_α hq_α x‖ < Padic.expRadius p := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg t) (norm_padicQBracket_le_one hq_α x)).trans_lt ht
  have hpow : ∀ ξ : Xd p d,
      ‖(PadicInt.padicQPow p q_α hq_α x * t) *
          PadicInt.padicQBracket p q_α hq_α (0 + ξ.toPadicInt)‖ < Padic.expRadius p := fun ξ ↦ by
    rw [norm_mul, norm_mul, norm_padicQPow_eq_one hq_α, one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg t) (norm_padicQBracket_le_one hq_α _)).trans_lt ht
  rw [modifiedDirichletGenFunPadic_def, modifiedDirichletGenFunPadic_def, ← smul_eq_mul,
    ← map_smul]
  congr 1; ext ξ
  simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, zero_add]
  have harg : t * PadicInt.padicQBracket p q_α hq_α (x + ξ.toPadicInt) =
      t * PadicInt.padicQBracket p q_α hq_α x +
        (PadicInt.padicQPow p q_α hq_α x * t) *
          PadicInt.padicQBracket p q_α hq_α ξ.toPadicInt := by
    rw [PadicInt.padicQBracket_add]; ring
  rw [harg, Padic.exp_add ht1 (by simpa only [zero_add] using hpow ξ)]; ring

end PadicGenFunProps

/-- Counterexample over `ℂ_[3]` (`p = 3`, `d = 1`, `χ = 1`, `q = 4`, `α = 2` so `q_α = 16`,
`w = 1 ∈ T_3`, `x = 1`) refuting the unweighted `q^x * t` exponent in place of `q_α^x * t` in the
$p$-adic functional equation under all standing assumptions. -/
theorem counterexample_padic_functional_eq_missing_alpha :
    ∃ (hq : ‖(4 : ℂ_[3]) - 1‖ < 1) (hq_α : ‖(4 : ℂ_[3]) ^ 2 - 1‖ < 1)
      (hw : ‖(1 : ℂ_[3]) - 1‖ < 1) (t : ℂ_[3]) (ht : ‖t‖ < Padic.expRadius 3),
      ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3 ∧
      Padic.qPow (4 : ℂ_[3]) (2 : ℂ_[3]) = (4 : ℂ_[3]) ^ 2 ∧
      IsPRootOfUnity 3 (1 : ℂ_[3]) ∧
      modifiedDirichletGenFunPadic 3 (by decide) odd_one (1 : DirichletCharacter ℂ_[3] 1)
          (4 : ℂ_[3]) ((4 : ℂ_[3]) ^ 2) (1 : ℂ_[3]) hq hq_α hw ht (1 : ℤ_[3]) ≠
        Padic.exp (t * PadicInt.padicQBracket 3 ((4 : ℂ_[3]) ^ 2) hq_α (1 : ℤ_[3])) *
          modifiedDirichletGenFunPadic 3 (by decide) odd_one (1 : DirichletCharacter ℂ_[3] 1)
            (4 : ℂ_[3]) ((4 : ℂ_[3]) ^ 2) (1 : ℂ_[3]) hq hq_α hw
            (t := PadicInt.padicQPow 3 (4 : ℂ_[3]) hq (1 : ℤ_[3]) * t)
            (by rw [norm_mul, norm_padicQPow_eq_one hq, one_mul]; exact ht) (0 : ℤ_[3]) := by
  set q : ℂ_[3] := 4
  set q_α : ℂ_[3] := q ^ 2
  set w : ℂ_[3] := 1
  have hq_rad : ‖(1 : ℂ_[3]) - q‖ < Padic.expRadius 3 := by
    rw [show (1 : ℂ_[3]) - q = -((3 : ℕ) : ℂ_[3]) by norm_num [q], norm_neg,
      TauCeti.norm_natCast_eq_norm_padic (p := 3), Padic.norm_p]
    exact Padic.inv_lt_expRadius (p := 3) (by decide)
  have hq : ‖q - 1‖ < 1 := by
    rw [norm_sub_rev]; exact hq_rad.trans Padic.expRadius_lt_one
  have hq_α : ‖q_α - 1‖ < 1 := by
    rw [show q_α - 1 = ((3 : ℕ) : ℂ_[3]) * ((5 : ℕ) : ℂ_[3]) by norm_num [q_α, q],
      norm_mul, TauCeti.norm_natCast_eq_norm_padic (p := 3), Padic.norm_p]
    exact (mul_le_of_le_one_right (by positivity)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[3] 5)).trans_lt (by norm_num)
  have hw : ‖w - 1‖ < 1 := by simp [w]
  have hex_t : ∃ (t : ℂ_[3]) (ht : ‖t‖ < Padic.expRadius 3),
      modifiedDirichletGenFunPadic 3 (by decide) odd_one (1 : DirichletCharacter ℂ_[3] 1)
          q q_α w hq hq_α hw ht (1 : ℤ_[3]) ≠
        Padic.exp (t * PadicInt.padicQBracket 3 q_α hq_α (1 : ℤ_[3])) *
          modifiedDirichletGenFunPadic 3 (by decide) odd_one (1 : DirichletCharacter ℂ_[3] 1)
            q q_α w hq hq_α hw (t := PadicInt.padicQPow 3 q hq (1 : ℤ_[3]) * t)
            (by rw [norm_mul, norm_padicQPow_eq_one hq, one_mul]; exact ht) (0 : ℤ_[3]) := by
    by_contra h_all
    push Not at h_all
    let E : ℕ → ℂ_[3] := fun n ↦
      modifiedDirichletEulerPoly 3 (by decide) odd_one (1 : DirichletCharacter ℂ_[3] 1)
        q q_α w hq hq_α hw n 0
    have hE_le : ∀ n : ℕ, ‖E n‖ ≤ 1 := fun n ↦ by
      dsimp only [E]; rw [modifiedDirichletEulerPoly_one_eq]
      exact norm_modifiedEulerPoly_le_one (by decide) q q_α w hq hq_α hw n 0
    have hq_norm : ‖q‖ = 1 := by
      simpa only [PadicInt.padicQPow_one_right] using norm_padicQPow_eq_one (p := 3) hq 1
    have hq_α_norm : ‖q_α‖ = 1 := by
      simpa only [PadicInt.padicQPow_one_right] using norm_padicQPow_eq_one (p := 3) hq_α 1
    have hu : ∃ C ≥ 0, ∀ n, ‖E n * q ^ n‖ ≤ C := ⟨1, zero_le_one, fun n ↦ by
      rw [norm_mul, norm_pow, hq_norm, one_pow, mul_one]; exact hE_le n⟩
    have hv : ∃ C ≥ 0, ∀ n, ‖E n * q_α ^ n‖ ≤ C := ⟨1, zero_le_one, fun n ↦ by
      rw [norm_mul, norm_pow, hq_α_norm, one_pow, mul_one]; exact hE_le n⟩
    have hab1 : E 1 * q ^ 1 = E 1 * q_α ^ 1 :=
      coeff_eq_of_exp_hasSum (p := 3) hu hv (fun t ht ↦ by
        have hexp_lt : ‖t * PadicInt.padicQBracket 3 q_α hq_α (1 : ℤ_[3])‖ <
            Padic.expRadius 3 := by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg t)
            (norm_padicQBracket_le_one hq_α 1)).trans_lt ht
        have hfunc := modifiedDirichletGenFunPadic_functional_eq (p := 3) (by decide) odd_one
          (1 : DirichletCharacter ℂ_[3] 1) q q_α w hq hq_α hw ht (1 : ℤ_[3])
        have hbad := h_all t ht
        rw [hfunc] at hbad
        have heq0 := mul_left_cancel₀ (Padic.exp_ne_zero hexp_lt) hbad.symm
        have hsq : ‖PadicInt.padicQPow 3 q hq (1 : ℤ_[3]) * t‖ < Padic.expRadius 3 := by
          rw [norm_mul, norm_padicQPow_eq_one hq, one_mul]; exact ht
        have hsq_α : ‖PadicInt.padicQPow 3 q_α hq_α (1 : ℤ_[3]) * t‖ < Padic.expRadius 3 := by
          rw [norm_mul, norm_padicQPow_eq_one hq_α, one_mul]; exact ht
        refine ⟨modifiedDirichletGenFunPadic 3 (by decide) odd_one
          (1 : DirichletCharacter ℂ_[3] 1) q q_α w hq hq_α hw hsq 0, ?_, ?_⟩
        · exact (hasSum_modifiedDirichletGenFunPadic (p := 3) (by decide) odd_one
            (1 : DirichletCharacter ℂ_[3] 1) q q_α w hq hq_α hw hsq 0).congr_fun fun n ↦ by
            simp only [E, PadicInt.padicQPow_one_right, mul_pow]; ring
        · rw [heq0]
          exact (hasSum_modifiedDirichletGenFunPadic (p := 3) (by decide) odd_one
            (1 : DirichletCharacter ℂ_[3] 1) q q_α w hq hq_α hw hsq_α 0).congr_fun fun n ↦ by
            simp only [E, PadicInt.padicQPow_one_right, mul_pow]; ring) 1
    have hE1 : E 1 = -5 / 34 := by
      dsimp only [E]
      rw [modifiedDirichletEulerPoly_one_eq,
        modifiedEulerPoly_eq_closed_form (p := 3) (by decide) hq hq_α
          (show q_α ≠ 1 by norm_num [q_α, q]) hw 1 0]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one, mul_zero,
        PadicInt.padicQPow_zero]
      norm_num [q_α, q, w]
    rw [hE1, pow_one, pow_one] at hab1
    norm_num [q_α, q] at hab1
  obtain ⟨t, ht, hne⟩ := hex_t
  exact ⟨hq, hq_α, hw, t, ht, hq_rad,
    by simpa only [Nat.cast_ofNat] using Padic.qPow_natCast (p := 3) hq_rad 2,
    isPRootOfUnity_one 3, hne⟩

end PadicGenFun

/-! ### 5. Factored $q$-bracket closed form and $T_p$ witness in $\mathbb{C}_p$ -/

section ClosedFormAndWitness

/-- Factored $q$-bracket closed form for `modifiedDirichletEulerPoly` when
$q_\alpha = \mathrm{Padic.qPow}\, q\, \alpha$ inside `Padic.expRadius p` (`q ≠ 1`, `[α]_q ≠ 0`):
$\widetilde{E}_{n,q}^{(\alpha,w)}(x \mid \chi) =
\frac{1 + q}{[\alpha]_q^n (1 - q)^n} \sum_{l=0}^{d-1} (-1)^l w^l \chi(l)
\sum_{k=0}^n \binom{n}{k} (-1)^k \frac{q_\alpha^{k(x+l)}}{q_\alpha^{kd} w^d + 1}$. -/
theorem modifiedDirichletEulerPoly_eq_closed_form_qBracket {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {d : ℕ} (hd : Odd d) (χ : DirichletCharacter K d) {q w : K}
    (hq_rad : ‖1 - q‖ < Padic.expRadius p) (hq1 : q ≠ 1) (α : ℚ)
    (hα : ‖(α : K)‖ * ‖1 - q‖ < Padic.expRadius p) (hbr : Padic.qBracket q (α : K) ≠ 0)
    (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedDirichletEulerPoly p hp2 hd χ q (Padic.qPow q (α : K)) w
        (by rw [norm_sub_rev]; exact hq_rad.trans Padic.expRadius_lt_one)
        (by
          have hz : ‖(α : K) * Padic.qLog q‖ < Padic.expRadius p := by
            rwa [norm_mul, Padic.norm_qLog_eq hq_rad]
          rw [Padic.qPow_def, Padic.norm_exp_sub_one_eq hz]
          exact hz.trans Padic.expRadius_lt_one)
        hw n x =
      ((1 + q) / (Padic.qBracket q (α : K) ^ n * (1 - q) ^ n)) *
        ∑ l ∈ Finset.range d, (-1 : K) ^ l * w ^ l * χ l *
          ∑ k ∈ Finset.range (n + 1),
            ((n.choose k : K) * (-1 : K) ^ k *
                PadicInt.padicQPow p (Padic.qPow q (α : K))
                  (by
                    have hz : ‖(α : K) * Padic.qLog q‖ < Padic.expRadius p := by
                      rwa [norm_mul, Padic.norm_qLog_eq hq_rad]
                    rw [Padic.qPow_def, Padic.norm_exp_sub_one_eq hz]
                    exact hz.trans Padic.expRadius_lt_one)
                  (k * x) *
                Padic.qPow q (α : K) ^ (k * l)) /
              (Padic.qPow q (α : K) ^ (k * d) * w ^ d + 1) := by
  have hq_α_ne1 : Padic.qPow q (α : K) ≠ 1 := by
    intro heq
    have hmul := Padic.one_sub_mul_qBracket q (α : K)
    rw [heq, sub_self] at hmul
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hq1)) hbr hmul
  have h1q : 1 - Padic.qPow q (α : K) = Padic.qBracket q (α : K) * (1 - q) := by
    rw [mul_comm, Padic.one_sub_mul_qBracket]
  rw [modifiedDirichletEulerPoly_eq_closed_form hp2 hd χ _ _ hq_α_ne1 hw n x, h1q, mul_pow]

/-- For every prime `p`, $\mathbb{C}_p$ contains a nontrivial $p$-th root of unity `w ∈ T_p`
with `w ≠ 1` (hence `‖w - 1‖ < 1` and `w ^ d ≠ -1` for odd `p`). -/
theorem exists_isPRootOfUnity_ne_one_padicComplex (p : ℕ) [hp : Fact p.Prime] :
    ∃ w : ℂ_[p], IsPRootOfUnity p w ∧ w ≠ 1 := by
  have : NeZero (p : ℂ_[p]) := ⟨Nat.cast_ne_zero.mpr hp.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] p
  refine ⟨ζ, (isPRootOfUnity_def p ζ).mpr ⟨1, by simpa only [pow_one] using hζ.pow_eq_one⟩, ?_⟩
  exact hζ.ne_one hp.out.one_lt

end ClosedFormAndWitness

end Papers.arxiv_1201_5490
