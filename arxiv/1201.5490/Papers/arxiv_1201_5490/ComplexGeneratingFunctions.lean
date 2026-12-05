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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_1201_5490.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.DirichletCharacter.Quadratic

/-!
# Complex Generating Functions, Rational Continuation, and Counterexamples (`arxiv-1201.5490`)

Complex analytic generating functions, rational/meromorphic continuations to $T_p$, binomial
translation identities, and genuine-carrier counterexamples for Sections 1–2 of Araci, Acikgoz,
and Jolany (`arXiv:1201.5490v1`).

## Main declarations

* `Papers.arxiv_1201_5490.complexQBracket`, `Papers.arxiv_1201_5490.complexQBracket_pos`,
  `Papers.arxiv_1201_5490.tendsto_complexQBracket_one`
* `Papers.arxiv_1201_5490.parkGenFunC`,
  `Papers.arxiv_1201_5490.tsum_parkSeriesC_eq_parkGenFunC`,
  `Papers.arxiv_1201_5490.parkGenFunC_denom_ne_zero_of_norm_add_log_lt`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerSeriesC`,
  `Papers.arxiv_1201_5490.modifiedDirichletGenFunC`,
  `Papers.arxiv_1201_5490.modifiedDirichletEulerPolyC`
* `Papers.arxiv_1201_5490.hasSum_modifiedDirichletGenFunC`,
  `Papers.arxiv_1201_5490.modifiedDirichletEulerSeriesC_eq_polyC`,
  `Papers.arxiv_1201_5490.modifiedDirichletEulerPolyC_binomial_expansion`
* `Papers.arxiv_1201_5490.modifiedDirichletGenFunC_functional_eq`,
  `Papers.arxiv_1201_5490.not_summable_modifiedDirichletEulerSeriesC_at_isPRootOfUnity`,
  `Papers.arxiv_1201_5490.not_summable_modifiedDirichletEulerSeriesC_conductor_three`,
  `Papers.arxiv_1201_5490.counterexample_functional_eq_missing_alpha_complex`

## Source correspondence

* Section 1, lines 436–441 ($\lim_{q \to 1} [x]_q = x$): `complexQBracket`,
  `tendsto_complexQBracket_one`
* Section 1, Eqs. (1.4)–(1.5) (lines 506–519): `parkGenFunC`,
  `tsum_parkSeriesC_eq_parkGenFunC`, `parkGenFunC_denom_ne_zero_of_isPRootOfUnity`,
  `parkGenFunC_denom_ne_zero_of_norm_add_log_lt`
* Section 1, Eq. (1.7) (lines 540–546): `modifiedEulerPolyC_binomial_expansion`,
  `modifiedEulerPolyC_binomial_expansion_sub`
* Section 1, Eq. (1.8) (lines 555–560): `modifiedEulerGenFunC`, `hasSum_modifiedEulerGenFunC`
* Section 2, Definition 1 / Eqs. (2.1)–(2.2) (lines 617–643), Theorem 1 /
  Eq. (2.3) (lines 655–674), Corollary 1 (lines 700–722), Eq. (2.6) (lines 676–696,
  770): `modifiedDirichletGenFunC`, `hasSum_modifiedDirichletGenFunC`,
  `modifiedDirichletEulerSeriesC`, `modifiedDirichletEulerPolyC`,
  `modifiedDirichletEulerSeriesC_eq_polyC`, `modifiedDirichletEulerPolyC_eq_qBracket_alpha`,
  `continuousAt_modifiedDirichletEulerPolyC_of_isPRootOfUnity`
* Section 2, lines 804–807 and Theorem 3 / Eq. (2.8) (lines 830–849):
  `modifiedDirichletGenFunC_functional_eq`, `modifiedDirichletEulerPolyC_binomial_expansion`

## Formalization notes

* Section 2, Theorem 1 / Eq. (2.3) (lines 655–674) and Corollary 1 (lines 714–716): for
  $w \in T_p$, $\lVert w \rVert = 1$, so the raw complex series diverges when
  $\lVert q^\alpha \rVert < 1$ (`not_summable_modifiedDirichletEulerSeriesC_at_isPRootOfUnity`,
  `not_summable_modifiedDirichletEulerSeriesC_conductor_three`); convergence holds on
  $\lVert w \rVert < 1$, with `modifiedDirichletEulerPolyC` giving the continuation to $T_p$.
* Section 2, line 806: the displayed functional equation writes $q^x t$ instead of
  $q^{\alpha x} t$ (and omits $0$), refuted in
  `counterexample_functional_eq_missing_alpha_complex` and repaired with $q_\alpha^x t$ in
  `modifiedDirichletGenFunC_functional_eq`.
-/

public section

open Filter Topology

namespace Papers.arxiv_1201_5490

/-! ### 1. Complex $q$-bracket and real-positivity bridge -/

section ComplexQBracket

/-- Complex $q$-bracket $[z]_u = (1 - u^z) / (1 - u)$ for $u \ne 1$, and $z$ for $u = 1$. -/
noncomputable def complexQBracket (u z : ℂ) : ℂ :=
  @ite ℂ (u = 1) (Classical.propDecidable (u = 1)) z ((1 - u ^ z) / (1 - u))

/-- Definitional unfolding of `complexQBracket`. -/
theorem complexQBracket_def (u z : ℂ) : complexQBracket u z =
    @ite ℂ (u = 1) (Classical.propDecidable (u = 1)) z ((1 - u ^ z) / (1 - u)) := by rfl

/-- Base-one specialization $[z]_1 = z$. -/
@[simp] theorem complexQBracket_one_left (z : ℂ) : complexQBracket 1 z = z := by
  classical simp [complexQBracket_def]

/-- For $u \ne 1$, `complexQBracket u z = (1 - u ^ z) / (1 - u)`. -/
theorem complexQBracket_of_ne_one {u : ℂ} (hu : u ≠ 1) (z : ℂ) :
    complexQBracket u z = (1 - u ^ z) / (1 - u) := by
  classical rw [complexQBracket_def, ite_eq_right_iff.mpr fun h ↦ (hu h).elim]

/-- Zero-argument specialization $[0]_u = 0$. -/
@[simp] theorem complexQBracket_zero_right (u : ℂ) : complexQBracket u 0 = 0 := by
  classical rw [complexQBracket_def]; split_ifs <;> simp

/-- Telescoping identity $(1 - u) [z]_u = 1 - u^z$. -/
theorem one_sub_mul_complexQBracket (u z : ℂ) : (1 - u) * complexQBracket u z = 1 - u ^ z := by
  classical rw [complexQBracket_def]; split_ifs with hu
  · subst hu; simp
  · exact mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hu))

/-- Agreement of `complexQBracket u (n : ℂ)` with `QAnalogue.qInt u n`. -/
@[simp] theorem complexQBracket_natCast (u : ℂ) (n : ℕ) :
    complexQBracket u (n : ℂ) = QAnalogue.qInt u n := by
  rcases eq_or_ne u 1 with rfl | hu
  · simp
  · exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hu))
      (by rw [one_sub_mul_complexQBracket, QAnalogue.one_sub_mul_qInt, Complex.cpow_natCast])

/-- Addition law $[z + m]_{q_\alpha} = [z]_{q_\alpha} + q_\alpha^z [m]_{q_\alpha}$ for
$q_\alpha \ne 0$. -/
theorem complexQBracket_add_natCast {q_α : ℂ} (hq0 : q_α ≠ 0) (z : ℂ) (m : ℕ) :
    complexQBracket q_α (z + m) = complexQBracket q_α z + q_α ^ z * QAnalogue.qInt q_α m := by
  rcases eq_or_ne q_α 1 with rfl | hq1
  · simp
  · refine mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hq1)) ?_
    rw [one_sub_mul_complexQBracket, mul_add, one_sub_mul_complexQBracket, ← mul_left_comm,
      QAnalogue.one_sub_mul_qInt, Complex.cpow_add _ _ hq0, Complex.cpow_natCast]; ring

/-- Uniform norm bound on `complexQBracket q_α (x + m)` for $\lVert q_\alpha \rVert \le 1$,
$q_\alpha \ne 1$, and $q_\alpha \ne 0$. -/
theorem norm_complexQBracket_add_natCast_le {q_α : ℂ} (hq1 : q_α ≠ 1) (hq0 : q_α ≠ 0)
    (hq_le : ‖q_α‖ ≤ 1) (x : ℂ) (m : ℕ) :
    ‖complexQBracket q_α (x + m)‖ ≤ (1 + ‖q_α ^ x‖) / ‖1 - q_α‖ := by
  rw [complexQBracket_of_ne_one hq1, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  rw [Complex.cpow_add _ _ hq0, Complex.cpow_natCast]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_pow]
  exact add_le_add_right
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq_le)) 1

/-- Real-cast representation of `complexQBracket` for $0 \le q_\alpha$ and $q_\alpha \ne 1$. -/
theorem complexQBracket_ofReal {q_α : ℝ} (hq0 : 0 ≤ q_α) (hq1 : q_α ≠ 1) (x : ℝ) :
    complexQBracket (q_α : ℂ) (x : ℂ) = (((1 - q_α ^ x) / (1 - q_α) : ℝ) : ℂ) := by
  rw [complexQBracket_of_ne_one (by exact_mod_cast hq1), ← Complex.ofReal_cpow hq0 x]
  push_cast; rfl

/-- Real-cast bridge and strict positivity for `complexQBracket` on $0 < q_\alpha < 1$,
$0 < x$. -/
theorem complexQBracket_pos {q_α x : ℝ} (hq_pos : 0 < q_α) (hq_lt : q_α < 1) (hx : 0 < x) :
    complexQBracket (q_α : ℂ) (x : ℂ) = (((1 - q_α ^ x) / (1 - q_α) : ℝ) : ℂ) ∧
      0 < (1 - q_α ^ x) / (1 - q_α) :=
  ⟨complexQBracket_ofReal hq_pos.le hq_lt.ne x,
    div_pos (sub_pos.mpr (Real.rpow_lt_one hq_pos.le hq_lt hx)) (sub_pos.mpr hq_lt)⟩

/-- Strictly positive real part of `complexQBracket (q_α : ℂ) (x : ℂ)` on $0 < q_\alpha < 1$,
$0 < x$. -/
theorem re_complexQBracket_pos {q_α x : ℝ} (hq_pos : 0 < q_α) (hq_lt : q_α < 1) (hx : 0 < x) :
    0 < (complexQBracket (q_α : ℂ) (x : ℂ)).re := by
  rcases complexQBracket_pos hq_pos hq_lt hx with ⟨heq, hpos⟩
  rw [heq, Complex.ofReal_re]; exact hpos

/-- Classical base-one limit $\lim_{u \to 1} [z]_u = z$ for `complexQBracket` on $\mathbb{C}$. -/
theorem tendsto_complexQBracket_one (z : ℂ) :
    Tendsto (fun u : ℂ ↦ complexQBracket u z) (𝓝 1) (𝓝 z) := by
  have hd : HasDerivAt (fun u : ℂ ↦ u ^ z) z 1 := by
    simpa only [Complex.one_cpow, mul_one, id_eq] using
      (hasDerivAt_id (1 : ℂ)).cpow_const Complex.one_mem_slitPlane
  have hsl : Tendsto (slope (fun u : ℂ ↦ u ^ z) 1) (𝓝[≠] 1) (𝓝 z) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hcw : ContinuousWithinAt (fun u : ℂ ↦ complexQBracket u z) {1}ᶜ 1 := by
    rw [ContinuousWithinAt, complexQBracket_one_left]
    refine hsl.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun u hu ↦ ?_))
    have hu1 : u ≠ 1 := Set.mem_compl_singleton_iff.mp hu
    dsimp only
    rw [slope_def_field, Complex.one_cpow, complexQBracket_of_ne_one hu1,
      ← neg_div_neg_eq (u ^ z - 1) (u - 1), neg_sub, neg_sub]
  simpa only [complexQBracket_one_left] using (continuousWithinAt_compl_self.mp hcw).tendsto

end ComplexQBracket

/-! ### 2. Park's complex twisted $q$-Euler generating function -/

section ParkGenFun

/-- Any complex-valued Dirichlet character satisfies $\lVert \chi(m) \rVert \le 1$. -/
theorem norm_dirichletChar_le_one {d : ℕ} (χ : DirichletCharacter ℂ d) (m : ℕ) : ‖χ m‖ ≤ 1 := by
  by_cases hm : IsUnit (m : ZMod d)
  · rcases eq_or_ne d 0 with rfl | hd0
    · have heq : hm.unit ^ 2 = 1 := Int.units_sq hm.unit
      have hsq : (χ m) ^ 2 = 1 := by
        rw [DirichletCharacter.toUnitHom_eq_char' χ hm, ← Units.val_pow_eq_pow_val, ← map_pow,
          heq, map_one, Units.val_one]
      exact ((pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
        (by rw [← norm_pow, hsq, norm_one, one_pow])).le
    · have : NeZero d := ⟨hd0⟩
      have hpow : (χ m) ^ Fintype.card (ZMod d)ˣ = 1 := by
        rw [DirichletCharacter.toUnitHom_eq_char' χ hm, ← Units.val_pow_eq_pow_val, ← map_pow,
          pow_card_eq_one, map_one, Units.val_one]
      exact ((pow_left_inj₀ (norm_nonneg _) zero_le_one Fintype.card_ne_zero).mp
        (by rw [← norm_pow, hpow, norm_one, one_pow])).le
  · rw [χ.map_nonunit hm, norm_zero]; exact zero_le_one

private lemma tsum_split_mod {d : ℕ} (hd : 0 < d) {f : ℕ → ℂ} (hf : Summable f) :
    ∑' m : ℕ, f m = ∑ l ∈ Finset.range d, ∑' k : ℕ, f (l + d * k) := by
  let e : Fin d × ℕ ≃ ℕ :=
    { toFun := fun p ↦ p.1.1 + d * p.2
      invFun := fun m ↦ (⟨m % d, Nat.mod_lt m hd⟩, m / d)
      left_inv := fun ⟨l, k⟩ ↦ Prod.ext
        (Fin.ext (by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.2]))
        (by simp [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt l.2])
      right_inv := fun m ↦ by dsimp; rw [mul_comm d, Nat.mod_add_div'] }
  have hterm : ∀ l : Fin d, Summable fun k : ℕ ↦ f (l.1 + d * k) := fun l ↦
    hf.comp_injective fun a b hab ↦ mul_left_cancel₀ hd.ne' (add_left_cancel hab)
  rw [← e.tsum_eq f]; erw [(e.summable_iff.mpr hf).tsum_prod' hterm]
  rw [tsum_fintype]; exact Fin.sum_univ_eq_sum_range (fun l ↦ ∑' k : ℕ, f (l + d * k)) d

/-- Park's rational complex twisted $q$-Euler generating function $F_{w,\chi}^q(t)$. -/
noncomputable def parkGenFunC {d : ℕ} (χ : DirichletCharacter ℂ d) (q w t : ℂ) : ℂ :=
  (QAnalogue.qInt q 2 * ∑ i ∈ Finset.range d,
    (-1 : ℂ) ^ (d - 1 - i) * q ^ i * χ i * w ^ i * Complex.exp (t * i)) /
    (q ^ d * w ^ d * Complex.exp (t * d) + 1)

/-- Definitional unfolding of `parkGenFunC`. -/
theorem parkGenFunC_def {d : ℕ} (χ : DirichletCharacter ℂ d) (q w t : ℂ) :
    parkGenFunC χ q w t = (QAnalogue.qInt q 2 * ∑ i ∈ Finset.range d,
      (-1 : ℂ) ^ (d - 1 - i) * q ^ i * χ i * w ^ i * Complex.exp (t * i)) /
      (q ^ d * w ^ d * Complex.exp (t * d) + 1) := by rfl

/-- Absolute summability of Park's alternating series for $\lVert q w e^t \rVert < 1$. -/
theorem summable_parkSeriesC {d : ℕ} (χ : DirichletCharacter ℂ d) {q w t : ℂ}
    (h : ‖q * w * Complex.exp t‖ < 1) :
    Summable fun m : ℕ ↦ (-1 : ℂ) ^ m * q ^ m * χ m * w ^ m * Complex.exp (t * m) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) h) fun m ↦ ?_
  rw [show Complex.exp (t * m) = Complex.exp t ^ m by rw [mul_comm t, Complex.exp_nat_mul],
    norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_pow, norm_pow, norm_mul, norm_mul, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (norm_dirichletChar_le_one χ m))
    (pow_nonneg (norm_nonneg _) _)) (pow_nonneg (norm_nonneg _) _)

/-- For odd $d$ and $\lVert q w e^t \rVert < 1$, Park's alternating character series converges to
`parkGenFunC χ q w t`. -/
theorem tsum_parkSeriesC_eq_parkGenFunC {d : ℕ} (hd : Odd d) (χ : DirichletCharacter ℂ d)
    {q w t : ℂ} (h : ‖q * w * Complex.exp t‖ < 1) :
    QAnalogue.qInt q 2 * ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * χ m * w ^ m * Complex.exp (t * m) =
      parkGenFunC χ q w t := by
  have hnorm_lt : ‖-(q ^ d * w ^ d * Complex.exp (t * d))‖ < 1 := by
    rw [norm_neg, show q ^ d * w ^ d * Complex.exp (t * d) = (q * w * Complex.exp t) ^ d by
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, mul_comm (d : ℂ) t], norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h hd.pos.ne'
  have hcoset : ∀ i ∈ Finset.range d,
      ∑' k : ℕ, (-1 : ℂ) ^ (i + d * k) * q ^ (i + d * k) * χ ((i + d * k : ℕ)) *
          w ^ (i + d * k) * Complex.exp (t * ((i + d * k : ℕ) : ℂ)) =
        ((-1 : ℂ) ^ (d - 1 - i) * q ^ i * χ i * w ^ i * Complex.exp (t * i)) /
          (q ^ d * w ^ d * Complex.exp (t * d) + 1) := fun i hi ↦ by
    have hsign : (-1 : ℂ) ^ (d - 1 - i) = (-1 : ℂ) ^ i := by
      rcases hd with ⟨r, rfl⟩
      have h1 : (-1 : ℂ) ^ (2 * r - i) * (-1 : ℂ) ^ i = 1 := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
          pow_mul, neg_one_sq, one_pow]
      exact mul_right_cancel₀ (pow_ne_zero i (by norm_num : (-1 : ℂ) ≠ 0))
        (h1.trans (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]))
    have hrew : ∀ k : ℕ,
        (-1 : ℂ) ^ (i + d * k) * q ^ (i + d * k) * χ ((i + d * k : ℕ)) *
            w ^ (i + d * k) * Complex.exp (t * ((i + d * k : ℕ) : ℂ)) =
          ((-1 : ℂ) ^ (d - 1 - i) * q ^ i * χ i * w ^ i * Complex.exp (t * i)) *
            (-(q ^ d * w ^ d * Complex.exp (t * d))) ^ k := fun k ↦ by
      have hχ : χ ((i + d * k : ℕ)) = χ i := by congr 1; simp [Nat.cast_add, Nat.cast_mul]
      have hexp : Complex.exp (t * ((i + d * k : ℕ) : ℂ)) =
          Complex.exp (t * i) * Complex.exp (t * d) ^ k := by
        rw [Nat.cast_add, Nat.cast_mul, mul_add, Complex.exp_add, ← mul_assoc,
          mul_comm (t * d) k, Complex.exp_nat_mul]
      rw [hχ, hexp, pow_add, pow_add, pow_add, pow_mul (-1 : ℂ) d k, hd.neg_one_pow,
        pow_mul q d k, pow_mul w d k, hsign,
        neg_eq_neg_one_mul (q ^ d * w ^ d * Complex.exp (t * d)), mul_pow]; ring
    rw [tsum_congr hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm_lt, sub_neg_eq_add,
      add_comm 1, div_eq_mul_inv]
  rw [parkGenFunC_def, tsum_split_mod hd.pos (summable_parkSeriesC χ h),
    Finset.sum_congr rfl hcoset, ← Finset.sum_div, mul_div_assoc']

/-- Regularity of `parkGenFunC χ q w` around $t = 0$ for $p \ne 2$, $d > 0$, $w \in T_p$, and
$\lVert q \rVert < 1$ or $q = 1$. -/
theorem parkGenFunC_denom_ne_zero_of_isPRootOfUnity {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {d : ℕ} (hd : 0 < d) (χ : DirichletCharacter ℂ d) {q w : ℂ}
    (hq : ‖q‖ < 1 ∨ q = 1) (hw : IsPRootOfUnity p w) :
    q ^ d * w ^ d ≠ -1 ∧ (∀ᶠ t : ℂ in 𝓝 0, q ^ d * w ^ d * Complex.exp (t * d) + 1 ≠ 0) ∧
      ContinuousAt (parkGenFunC χ q w) 0 := by
  have hne : q ^ d * w ^ d ≠ -1 := by
    rcases hq with hq_lt | rfl
    · intro h0
      have hnorm : ‖q ^ d * w ^ d‖ < 1 := by
        rw [norm_mul, norm_pow, norm_pow, hw.norm_eq_one, one_pow, mul_one]
        exact pow_lt_one₀ (norm_nonneg q) hq_lt hd.ne'
      rw [h0, norm_neg, norm_one] at hnorm; exact lt_irrefl 1 hnorm
    · rw [one_pow, one_mul]; exact pow_ne_neg_one_of_isPRootOfUnity hp2 (by norm_num) hw d
  have h0 : q ^ d * w ^ d * Complex.exp ((0 : ℂ) * d) + 1 ≠ 0 := by
    rw [zero_mul, Complex.exp_zero, mul_one]; exact fun h ↦ hne (eq_neg_of_add_eq_zero_left h)
  refine ⟨hne, (show Continuous fun t : ℂ ↦ q ^ d * w ^ d * Complex.exp (t * d) + 1 by
    fun_prop).continuousAt.eventually_ne h0, ?_⟩
  rw [funext (parkGenFunC_def χ q w)]; exact ContinuousAt.div (by fun_prop) (by fun_prop) h0

/-- Nonvanishing of the denominator of `parkGenFunC` and complex differentiability on the open
disc $\lVert t + \log(q w) \rVert < \pi / d$ for $d > 0$, $q \ne 0$, and $w \ne 0$. -/
theorem parkGenFunC_denom_ne_zero_of_norm_add_log_lt {d : ℕ} (hd : 0 < d)
    (χ : DirichletCharacter ℂ d) {q w : ℂ} (hq0 : q ≠ 0) (hw0 : w ≠ 0) :
    (∀ t : ℂ, ‖t + Complex.log (q * w)‖ < Real.pi / d →
      q ^ d * w ^ d * Complex.exp (t * d) + 1 ≠ 0) ∧
    DifferentiableOn ℂ (parkGenFunC χ q w)
      {t : ℂ | ‖t + Complex.log (q * w)‖ < Real.pi / d} := by
  have hden : ∀ t : ℂ, ‖t + Complex.log (q * w)‖ < Real.pi / d →
      q ^ d * w ^ d * Complex.exp (t * d) + 1 ≠ 0 := by
    intro t ht h0
    let u : ℂ := (d : ℂ) * (t + Complex.log (q * w))
    have hexp_u : Complex.exp u = -1 := by
      have heq : Complex.exp u = q ^ d * w ^ d * Complex.exp (t * d) := by
        dsimp only [u]
        rw [mul_add, Complex.exp_add, mul_comm (d : ℂ) t, Complex.exp_nat_mul,
          Complex.exp_log (mul_ne_zero hq0 hw0), mul_pow, mul_comm (Complex.exp (t * d))]
      exact heq.trans (eq_neg_of_add_eq_zero_left h0)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (hexp_u.trans Complex.exp_pi_mul_I.symm)
    have hk' : u = (((2 * k + 1 : ℤ) : ℝ) * Real.pi : ℝ) * Complex.I := by
      rw [hk]; push_cast; ring
    have hodd_ge : (1 : ℝ) ≤ |((2 * k + 1 : ℤ) : ℝ)| := by
      rcases le_or_gt 0 k with hk0 | hk0
      · have hp1 : (1 : ℝ) ≤ ((2 * k + 1 : ℤ) : ℝ) :=
          by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
        exact hp1.trans (le_abs_self _)
      · have hn1 : ((2 * k + 1 : ℤ) : ℝ) ≤ -1 :=
          by exact_mod_cast (by omega : 2 * k + 1 ≤ -1)
        linarith [neg_le_abs ((2 * k + 1 : ℤ) : ℝ)]
    have hge : Real.pi ≤ ‖u‖ := by
      rw [hk', norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    have hlt : ‖u‖ < Real.pi := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      dsimp only [u]
      rw [norm_mul, Complex.norm_natCast]
      calc (d : ℝ) * ‖t + Complex.log (q * w)‖
          < (d : ℝ) * (Real.pi / d) := mul_lt_mul_of_pos_left ht hd_pos
        _ = Real.pi := mul_div_cancel₀ _ hd_pos.ne'
    exact not_lt_of_ge hge hlt
  refine ⟨hden, ?_⟩
  rw [funext (parkGenFunC_def χ q w)]
  exact DifferentiableOn.div (by fun_prop) (by fun_prop) fun t ht ↦ hden t ht

end ParkGenFun

/-! ### 3. Complex generating functions, rational continuation, and binomial expansion -/

section ComplexGenFun

/-- Complex series $(1 + q) \sum_{m=0}^\infty (-1)^m w^m \chi(m) [x + m]_{q_\alpha}^n$. -/
noncomputable def modifiedDirichletEulerSeriesC {d : ℕ} (χ : DirichletCharacter ℂ d)
    (q q_α w : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  (1 + q) * ∑' m : ℕ, (-1 : ℂ) ^ m * w ^ m * χ m * complexQBracket q_α (x + m) ^ n

/-- Definitional unfolding of `modifiedDirichletEulerSeriesC`. -/
theorem modifiedDirichletEulerSeriesC_def {d : ℕ} (χ : DirichletCharacter ℂ d)
    (q q_α w : ℂ) (n : ℕ) (x : ℂ) : modifiedDirichletEulerSeriesC χ q q_α w n x =
      (1 + q) * ∑' m : ℕ, (-1 : ℂ) ^ m * w ^ m * χ m * complexQBracket q_α (x + m) ^ n := by rfl

/-- Complex series for the unweighted modified twisted $q$-Euler polynomial. -/
noncomputable def modifiedEulerSeriesC (q q_α w : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  modifiedDirichletEulerSeriesC (1 : DirichletCharacter ℂ 1) q q_α w n x

/-- Definitional unfolding of `modifiedEulerSeriesC`. -/
theorem modifiedEulerSeriesC_def (q q_α w : ℂ) (n : ℕ) (x : ℂ) :
    modifiedEulerSeriesC q q_α w n x =
      modifiedDirichletEulerSeriesC (1 : DirichletCharacter ℂ 1) q q_α w n x := by rfl

/-- Complex exponential generating series $\mathcal{F}^{(\alpha)}(t, x, q, w \mid \chi)$. -/
noncomputable def modifiedDirichletGenFunC {d : ℕ} (χ : DirichletCharacter ℂ d)
    (t x q q_α w : ℂ) : ℂ :=
  (1 + q) * ∑' m : ℕ, (-1 : ℂ) ^ m * w ^ m * χ m * Complex.exp (t * complexQBracket q_α (x + m))

/-- Definitional unfolding of `modifiedDirichletGenFunC`. -/
theorem modifiedDirichletGenFunC_def {d : ℕ} (χ : DirichletCharacter ℂ d) (t x q q_α w : ℂ) :
    modifiedDirichletGenFunC χ t x q q_α w = (1 + q) * ∑' m : ℕ,
      (-1 : ℂ) ^ m * w ^ m * χ m * Complex.exp (t * complexQBracket q_α (x + m)) := by rfl

/-- Unweighted complex generating series $\mathcal{F}^{(\alpha)}(t, x, q, w)$. -/
noncomputable def modifiedEulerGenFunC (t x q q_α w : ℂ) : ℂ :=
  modifiedDirichletGenFunC (1 : DirichletCharacter ℂ 1) t x q q_α w

/-- Definitional unfolding of `modifiedEulerGenFunC`. -/
theorem modifiedEulerGenFunC_def (t x q q_α w : ℂ) : modifiedEulerGenFunC t x q q_α w =
    modifiedDirichletGenFunC (1 : DirichletCharacter ℂ 1) t x q q_α w := by rfl

/-- Rational/meromorphic closed-form continuation of
$\widetilde{E}_{n,q}^{(\alpha,w)}(x \mid \chi)$ over $\mathbb{C}$. -/
noncomputable def modifiedDirichletEulerPolyC {d : ℕ} (χ : DirichletCharacter ℂ d)
    (q q_α w : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  ((1 + q) / (1 - q_α) ^ n) * ∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * w ^ l * χ l *
    ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℂ) * (-1 : ℂ) ^ k * (q_α ^ x) ^ k * q_α ^ (k * l)) /
        (q_α ^ (k * d) * w ^ d + 1)

/-- Definitional unfolding of `modifiedDirichletEulerPolyC`. -/
theorem modifiedDirichletEulerPolyC_def {d : ℕ} (χ : DirichletCharacter ℂ d)
    (q q_α w : ℂ) (n : ℕ) (x : ℂ) : modifiedDirichletEulerPolyC χ q q_α w n x =
      ((1 + q) / (1 - q_α) ^ n) * ∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * w ^ l * χ l *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℂ) * (-1 : ℂ) ^ k * (q_α ^ x) ^ k * q_α ^ (k * l)) /
            (q_α ^ (k * d) * w ^ d + 1) := by rfl

/-- Unweighted rational/meromorphic continuation $\boldsymbol{E}_{n,q}^{(\alpha,w)}(x)$ over
$\mathbb{C}$ ($d = 1$, $\chi = 1$). -/
noncomputable def modifiedEulerPolyC (q q_α w : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  modifiedDirichletEulerPolyC (1 : DirichletCharacter ℂ 1) q q_α w n x

/-- Definitional unfolding of `modifiedEulerPolyC`. -/
theorem modifiedEulerPolyC_def (q q_α w : ℂ) (n : ℕ) (x : ℂ) : modifiedEulerPolyC q q_α w n x =
    modifiedDirichletEulerPolyC (1 : DirichletCharacter ℂ 1) q q_α w n x := by rfl

/-- Single-sum representation of `modifiedEulerPolyC`. -/
theorem modifiedEulerPolyC_eq_sum (q q_α w : ℂ) (n : ℕ) (x : ℂ) :
    modifiedEulerPolyC q q_α w n x = ((1 + q) / (1 - q_α) ^ n) * ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℂ) * (-1 : ℂ) ^ k * (q_α ^ x) ^ k) / (q_α ^ k * w + 1) := by
  have h10 : (1 : DirichletCharacter ℂ 1) (0 : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton (0 : ZMod 1))
  simp [modifiedEulerPolyC_def, modifiedDirichletEulerPolyC_def, h10]

/-- Degree-zero evaluation of `modifiedEulerPolyC`. -/
@[simp] theorem modifiedEulerPolyC_zero (q q_α w x : ℂ) :
    modifiedEulerPolyC q q_α w 0 x = (1 + q) / (w + 1) := by
  simp [modifiedEulerPolyC_eq_sum]; ring

/-- Absolute summability of `modifiedDirichletEulerSeriesC` on $\lVert w \rVert < 1$,
$\lVert q_\alpha \rVert \le 1$, $q_\alpha \ne 1$, $q_\alpha \ne 0$. -/
theorem summable_modifiedDirichletEulerSeriesC {d : ℕ} (χ : DirichletCharacter ℂ d)
    {q_α w : ℂ} (hw : ‖w‖ < 1) (hq1 : q_α ≠ 1) (hq0 : q_α ≠ 0) (hq_le : ‖q_α‖ ≤ 1)
    (n : ℕ) (x : ℂ) :
    Summable fun m : ℕ ↦ (-1 : ℂ) ^ m * w ^ m * χ m * complexQBracket q_α (x + m) ^ n := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_right
    (((1 + ‖q_α ^ x‖) / ‖1 - q_α‖) ^ n)) fun m ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_pow]
  exact mul_le_mul
    (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (norm_dirichletChar_le_one χ m))
    (pow_le_pow_left₀ (norm_nonneg _) (norm_complexQBracket_add_natCast_le hq1 hq0 hq_le x m) n)
    (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)

/-- Absolute summability of `modifiedDirichletGenFunC` on $\lVert w \rVert < 1$,
$\lVert q_\alpha \rVert \le 1$, $q_\alpha \ne 1$, $q_\alpha \ne 0$. -/
theorem summable_modifiedDirichletGenFunC {d : ℕ} (χ : DirichletCharacter ℂ d)
    (t x : ℂ) {q_α w : ℂ} (hw : ‖w‖ < 1) (hq1 : q_α ≠ 1) (hq0 : q_α ≠ 0) (hq_le : ‖q_α‖ ≤ 1) :
    Summable fun m : ℕ ↦
      (-1 : ℂ) ^ m * w ^ m * χ m * Complex.exp (t * complexQBracket q_α (x + m)) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_right
    (Real.exp (‖t‖ * ((1 + ‖q_α ^ x‖) / ‖1 - q_α‖)))) fun m ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    Complex.norm_exp]
  refine mul_le_mul
    (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (norm_dirichletChar_le_one χ m))
    (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left
        (norm_complexQBracket_add_natCast_le hq1 hq0 hq_le x m) (norm_nonneg t))))
    (by positivity) (pow_nonneg (norm_nonneg _) _)

/-- Exponential generating function expansion for `modifiedDirichletGenFunC` on
$\lVert w \rVert < 1$, $\lVert q_\alpha \rVert \le 1$, $q_\alpha \ne 1$, $q_\alpha \ne 0$. -/
theorem hasSum_modifiedDirichletGenFunC {d : ℕ} (χ : DirichletCharacter ℂ d)
    (t x q : ℂ) {q_α w : ℂ} (hw : ‖w‖ < 1) (hq1 : q_α ≠ 1) (hq0 : q_α ≠ 0) (hq_le : ‖q_α‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ modifiedDirichletEulerSeriesC χ q q_α w n x * (t ^ n / (n.factorial : ℂ)))
      (modifiedDirichletGenFunC χ t x q q_α w) := by
  set M : ℝ := (1 + ‖q_α ^ x‖) / ‖1 - q_α‖
  let f : ℕ × ℕ → ℂ := fun p ↦ (-1 : ℂ) ^ p.1 * w ^ p.1 * χ p.1 *
    (complexQBracket q_α (x + p.1) ^ p.2 * (t ^ p.2 / (p.2.factorial : ℂ)))
  have hf_sum : Summable f := by
    refine Summable.of_norm (((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_of_nonneg
      (Real.summable_pow_div_factorial (‖t‖ * M)) (fun _ ↦ pow_nonneg (norm_nonneg _) _)
      (fun _ ↦ by positivity)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m, n⟩ ↦ ?_)
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_pow, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
    have h2 : ‖complexQBracket q_α (x + m)‖ ^ n * (‖t‖ ^ n / (n.factorial : ℝ)) ≤
        (‖t‖ * M) ^ n / (n.factorial : ℝ) := by
      rw [mul_pow, mul_div_assoc', mul_comm (‖t‖ ^ n)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _)
          (norm_complexQBracket_add_natCast_le hq1 hq0 hq_le x m) n)
        (pow_nonneg (norm_nonneg t) n)) (by positivity)
    exact mul_le_mul
      (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (norm_dirichletChar_le_one χ m))
      h2 (by positivity) (pow_nonneg (norm_nonneg _) _)
  have hfn : ∀ n : ℕ, Summable fun m : ℕ ↦ f (m, n) := fun _ ↦
    hf_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1
  have hfm : ∀ m : ℕ, Summable fun n : ℕ ↦ f (m, n) := fun _ ↦
    hf_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
  have hcomm : Summable fun p : ℕ × ℕ ↦ f (p.2, p.1) :=
    hf_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective
  have htsum : ∑' n : ℕ, ∑' m : ℕ, f (m, n) = ∑' m : ℕ, ∑' n : ℕ, f (m, n) :=
    ((hcomm.tsum_prod' hfn).symm.trans ((Equiv.prodComm ℕ ℕ).tsum_eq f)).trans
      (hf_sum.tsum_prod' hfm)
  have hcol : ∀ n : ℕ, modifiedDirichletEulerSeriesC χ q q_α w n x * (t ^ n / (n.factorial : ℂ)) =
      (1 + q) * ∑' m : ℕ, f (m, n) := fun n ↦ by
    rw [modifiedDirichletEulerSeriesC_def, mul_assoc, ← tsum_mul_right]
    exact congrArg ((1 + q) * ·) (tsum_congr fun m ↦ mul_assoc _ _ _)
  have hrow : (1 + q) * ∑' m : ℕ, ∑' n : ℕ, f (m, n) =
      modifiedDirichletGenFunC χ t x q q_α w := by
    rw [modifiedDirichletGenFunC_def]; congr 1; refine tsum_congr fun m ↦ ?_
    have hsm : HasSum (fun n : ℕ ↦ complexQBracket q_α (x + m) ^ n * (t ^ n / (n.factorial : ℂ)))
        (Complex.exp (t * complexQBracket q_α (x + m))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (t * complexQBracket q_α (x + m))).congr_fun
        fun n ↦ by rw [mul_comm t _, mul_pow, mul_div_assoc']
    dsimp only [f]; rw [hsm.summable.tsum_mul_left, hsm.tsum_eq]
  exact (hrow ▸ ((htsum ▸ hcomm.prod.hasSum).mul_left (1 + q))).congr_fun hcol

/-- Unweighted exponential generating function expansion for `modifiedEulerGenFunC`. -/
theorem hasSum_modifiedEulerGenFunC (t x q : ℂ) {q_α w : ℂ} (hw : ‖w‖ < 1) (hq1 : q_α ≠ 1)
    (hq0 : q_α ≠ 0) (hq_le : ‖q_α‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ modifiedEulerSeriesC q q_α w n x * (t ^ n / (n.factorial : ℂ)))
      (modifiedEulerGenFunC t x q q_α w) :=
  hasSum_modifiedDirichletGenFunC (1 : DirichletCharacter ℂ 1) t x q hw hq1 hq0 hq_le

/-- On $\lVert w \rVert < 1$ ($\lVert q_\alpha \rVert \le 1$, $q_\alpha \ne 1$, $q_\alpha \ne 0$,
$d$ odd), `modifiedDirichletEulerSeriesC` equals `modifiedDirichletEulerPolyC`. -/
theorem modifiedDirichletEulerSeriesC_eq_polyC {d : ℕ} (hd : Odd d) (χ : DirichletCharacter ℂ d)
    (q : ℂ) {q_α w : ℂ} (hw : ‖w‖ < 1) (hq1 : q_α ≠ 1) (hq0 : q_α ≠ 0) (hq_le : ‖q_α‖ ≤ 1)
    (n : ℕ) (x : ℂ) :
    modifiedDirichletEulerSeriesC χ q q_α w n x = modifiedDirichletEulerPolyC χ q q_α w n x := by
  have hnorm_lt : ∀ j : ℕ, ‖-(q_α ^ (j * d) * w ^ d)‖ < 1 := fun j ↦ by
    rw [norm_neg, norm_mul, norm_pow, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) hq_le)).trans_lt (pow_lt_one₀ (norm_nonneg _) hw hd.pos.ne')
  have hcoset : ∀ l ∈ Finset.range d,
      ∑' k : ℕ, (-1 : ℂ) ^ (l + d * k) * w ^ (l + d * k) * χ ((l + d * k : ℕ)) *
          complexQBracket q_α (x + ((l + d * k : ℕ) : ℂ)) ^ n =
        ((1 - q_α) ^ n)⁻¹ * ((-1 : ℂ) ^ l * w ^ l * χ l * ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℂ) * (-1 : ℂ) ^ j * (q_α ^ x) ^ j * q_α ^ (j * l)) /
            (q_α ^ (j * d) * w ^ d + 1)) := by
    intro l _
    have hgeom_sum : ∀ j : ℕ, Summable fun k : ℕ ↦
        (-1 : ℂ) ^ l * w ^ l * χ l * ((1 - q_α) ^ n)⁻¹ *
          ((n.choose j : ℂ) * (-1 : ℂ) ^ j * (q_α ^ x) ^ j * q_α ^ (j * l)) *
          (-(q_α ^ (j * d) * w ^ d)) ^ k := fun j ↦
      Summable.mul_left _ (summable_geometric_of_norm_lt_one (hnorm_lt j))
    have hrew : ∀ k : ℕ, (-1 : ℂ) ^ (l + d * k) * w ^ (l + d * k) * χ ((l + d * k : ℕ)) *
        complexQBracket q_α (x + ((l + d * k : ℕ) : ℂ)) ^ n =
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * w ^ l * χ l * ((1 - q_α) ^ n)⁻¹ *
            ((n.choose j : ℂ) * (-1 : ℂ) ^ j * (q_α ^ x) ^ j * q_α ^ (j * l)) *
            (-(q_α ^ (j * d) * w ^ d)) ^ k := fun k ↦ by
      have hχ : χ ((l + d * k : ℕ)) = χ l := by congr 1; simp [Nat.cast_add, Nat.cast_mul]
      have hbr : complexQBracket q_α (x + ((l + d * k : ℕ) : ℂ)) ^ n = ((1 - q_α) ^ n)⁻¹ *
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (-1 : ℂ) ^ j *
            (q_α ^ x) ^ j * q_α ^ (j * l) * (q_α ^ (j * d)) ^ k := by
        rw [complexQBracket_of_ne_one hq1, div_pow, div_eq_inv_mul]; congr 1
        rw [sub_eq_add_neg, add_comm 1, add_pow, Nat.cast_add, ← add_assoc,
          Complex.cpow_add _ _ hq0, Complex.cpow_add _ _ hq0, Complex.cpow_natCast,
          Complex.cpow_natCast]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_pow, mul_one,
          show -(q_α ^ x * q_α ^ l * q_α ^ (d * k)) =
            (-1 : ℂ) * (q_α ^ x * q_α ^ l * q_α ^ (d * k)) by ring,
          mul_pow, mul_pow, mul_pow, ← pow_mul q_α l j, ← pow_mul q_α (d * k) j,
          mul_comm l j, mul_comm (d * k) j, ← mul_assoc j d k, pow_mul q_α (j * d) k]; ring
      rw [hχ, hbr, pow_add, pow_add, pow_mul w d k, pow_mul (-1 : ℂ) d k, hd.neg_one_pow,
        show (-1 : ℂ) ^ l * (-1 : ℂ) ^ k * (w ^ l * (w ^ d) ^ k) * χ l *
            (((1 - q_α) ^ n)⁻¹ * ∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℂ) * (-1 : ℂ) ^ j * (q_α ^ x) ^ j * q_α ^ (j * l) *
                (q_α ^ (j * d)) ^ k) =
          ((-1 : ℂ) ^ l * (-1 : ℂ) ^ k * (w ^ l * (w ^ d) ^ k) * χ l * ((1 - q_α) ^ n)⁻¹) *
            ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (-1 : ℂ) ^ j * (q_α ^ x) ^ j *
              q_α ^ (j * l) * (q_α ^ (j * d)) ^ k by ring,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_eq_neg_one_mul (q_α ^ (j * d) * w ^ d), mul_pow, mul_pow]; ring
    rw [tsum_congr hrew, Summable.tsum_finsetSum fun j _ ↦ hgeom_sum j, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (hnorm_lt j), sub_neg_eq_add,
      add_comm 1 (q_α ^ (j * d) * w ^ d), div_eq_mul_inv]; ring
  rw [modifiedDirichletEulerSeriesC_def, modifiedDirichletEulerPolyC_def,
    tsum_split_mod hd.pos (summable_modifiedDirichletEulerSeriesC χ hw hq1 hq0 hq_le n x),
    Finset.sum_congr rfl hcoset, ← Finset.mul_sum, div_eq_mul_inv]; ring

/-- Unweighted identity `modifiedEulerSeriesC = modifiedEulerPolyC` on $\lVert w \rVert < 1$. -/
theorem modifiedEulerSeriesC_eq_polyC (q : ℂ) {q_α w : ℂ} (hw : ‖w‖ < 1)
    (hq1 : q_α ≠ 1) (hq0 : q_α ≠ 0) (hq_le : ‖q_α‖ ≤ 1) (n : ℕ) (x : ℂ) :
    modifiedEulerSeriesC q q_α w n x = modifiedEulerPolyC q q_α w n x :=
  modifiedDirichletEulerSeriesC_eq_polyC odd_one 1 q hw hq1 hq0 hq_le n x

/-- Rational closed form with factored denominator $[\alpha]_q^n (1 - q)^n$ at
$q_\alpha = q^\alpha$. -/
theorem modifiedDirichletEulerPolyC_eq_qBracket_alpha {d : ℕ} (χ : DirichletCharacter ℂ d)
    (q α w : ℂ) (n : ℕ) (x : ℂ) : modifiedDirichletEulerPolyC χ q (q ^ α) w n x =
      ((1 + q) / (complexQBracket q α ^ n * (1 - q) ^ n)) *
        ∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * w ^ l * χ l * ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℂ) * (-1 : ℂ) ^ k * ((q ^ α) ^ x) ^ k * (q ^ α) ^ (k * l)) /
            ((q ^ α) ^ (k * d) * w ^ d + 1) := by
  rw [modifiedDirichletEulerPolyC_def,
    show 1 - q ^ α = complexQBracket q α * (1 - q) by rw [mul_comm, one_sub_mul_complexQBracket],
    mul_pow]

/-- Continuity of `modifiedDirichletEulerPolyC` at every $w \in T_p$ ($p \ne 2$, $d$ odd,
$\lVert q_\alpha \rVert < 1$). -/
theorem continuousAt_modifiedDirichletEulerPolyC_of_isPRootOfUnity {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d) (χ : DirichletCharacter ℂ d) (q : ℂ) {q_α w : ℂ}
    (hq_lt : ‖q_α‖ < 1) (hw : IsPRootOfUnity p w) (n : ℕ) (x : ℂ) :
    ContinuousAt (fun w' : ℂ ↦ modifiedDirichletEulerPolyC χ q q_α w' n x) w := by
  have hden : ∀ k : ℕ, q_α ^ (k * d) * w ^ d + 1 ≠ 0 := fun k ↦ by
    cases k with
    | zero =>
      simp only [zero_mul, pow_zero, one_mul]
      exact fun h0 ↦ pow_ne_neg_one_of_isPRootOfUnity hp2 (by norm_num) hw d
        (eq_neg_of_add_eq_zero_left h0)
    | succ k =>
      intro h0
      have hnorm : ‖q_α ^ ((k + 1) * d) * w ^ d‖ < 1 := by
        rw [norm_mul, norm_pow, norm_pow, hw.norm_eq_one, one_pow, mul_one]
        exact pow_lt_one₀ (norm_nonneg _) hq_lt (Nat.mul_ne_zero (Nat.succ_ne_zero k) hd.pos.ne')
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one] at hnorm; exact lt_irrefl 1 hnorm
  simp only [modifiedDirichletEulerPolyC_def]
  exact ContinuousAt.mul continuousAt_const (tendsto_finsetSum _ fun _ _ ↦
    ContinuousAt.mul (by fun_prop) (tendsto_finsetSum _ fun k _ ↦
      ContinuousAt.div continuousAt_const (by fun_prop) (hden k)))

private lemma sum_choose_binomial_shift (u : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) * u ^ m * (1 - u) ^ (n - m) *
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * a k =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * u ^ k * a k := by
  have hext : ∀ m ∈ Finset.range (n + 1),
      (n.choose m : ℂ) * u ^ m * (1 - u) ^ (n - m) *
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * a k =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose m : ℂ) * u ^ m * (1 - u) ^ (n - m) * ((m.choose k : ℂ) * a k) := fun m hm ↦ by
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsub_sum : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * a k =
        ∑ k ∈ Finset.range (n + 1), (m.choose k : ℂ) * a k := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkm ↦ ?_
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge fun h ↦
        hkm (Finset.mem_range.mpr (by omega))), Nat.cast_zero, zero_mul]
    rw [hsub_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 = k + (n - k + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero fun m hm ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hm), Nat.cast_zero, zero_mul, mul_zero],
    zero_add]
  have hinner : ∑ j ∈ Finset.range (n - k + 1),
        (n.choose (k + j) : ℂ) * u ^ (k + j) * (1 - u) ^ (n - (k + j)) *
          (((k + j).choose k : ℂ) * a k) =
      ((n.choose k : ℂ) * u ^ k * a k) * ∑ j ∈ Finset.range (n - k + 1),
        u ^ j * (1 - u) ^ (n - k - j) * ((n - k).choose j : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hch : (n.choose (k + j) : ℂ) * ((k + j).choose k : ℂ) =
        (n.choose k : ℂ) * ((n - k).choose j : ℂ) := by
      have h := Nat.choose_mul (n := n) (Nat.le_add_right k j)
      exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using h)
    rw [show n - (k + j) = n - k - j by omega, pow_add u k j,
      show (n.choose (k + j) : ℂ) * (u ^ k * u ^ j) * (1 - u) ^ (n - k - j) *
          (((k + j).choose k : ℂ) * a k) =
        ((n.choose (k + j) : ℂ) * ((k + j).choose k : ℂ)) * u ^ k * a k *
          (u ^ j * (1 - u) ^ (n - k - j)) by ring, hch]; ring
  rw [hinner, ← add_pow u (1 - u) (n - k), show u + (1 - u) = 1 by ring, one_pow, mul_one]

/-- Binomial translation identity for `modifiedDirichletEulerPolyC` ($q_\alpha \ne 1$). -/
theorem modifiedDirichletEulerPolyC_binomial_expansion {d : ℕ} (χ : DirichletCharacter ℂ d)
    (q : ℂ) {q_α : ℂ} (hq1 : q_α ≠ 1) (w : ℂ) (n : ℕ) (x : ℂ) :
    modifiedDirichletEulerPolyC χ q q_α w n x = ∑ m ∈ Finset.range (n + 1),
      (n.choose m : ℂ) * (q_α ^ x) ^ m * modifiedDirichletEulerPolyC χ q q_α w m 0 *
        complexQBracket q_α x ^ (n - m) := by
  have hsub : 1 - q_α ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  let a : ℕ → ℕ → ℂ := fun l k ↦ ((-1 : ℂ) ^ k * q_α ^ (k * l)) / (q_α ^ (k * d) * w ^ d + 1)
  have hterm : ∀ m ∈ Finset.range (n + 1), (n.choose m : ℂ) * (q_α ^ x) ^ m *
        modifiedDirichletEulerPolyC χ q q_α w m 0 * complexQBracket q_α x ^ (n - m) =
      ((1 + q) / (1 - q_α) ^ n) * ∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * w ^ l * χ l *
        ((n.choose m : ℂ) * (q_α ^ x) ^ m * (1 - q_α ^ x) ^ (n - m) *
          ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * a l k) := fun m hm ↦ by
    have hpow : (1 - q_α) ^ m * (1 - q_α) ^ (n - m) = (1 - q_α) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    rw [modifiedDirichletEulerPolyC_def, complexQBracket_of_ne_one hq1, div_pow,
      Complex.cpow_zero]
    have hdiv : ∀ A : ℂ, (n.choose m : ℂ) * (q_α ^ x) ^ m * (((1 + q) / (1 - q_α) ^ m) * A) *
        ((1 - q_α ^ x) ^ (n - m) / (1 - q_α) ^ (n - m)) = ((1 + q) / (1 - q_α) ^ n) *
          ((n.choose m : ℂ) * (q_α ^ x) ^ m * (1 - q_α ^ x) ^ (n - m) * A) := fun _ ↦ by
      rw [← hpow]; field_simp [pow_ne_zero m hsub, pow_ne_zero (n - m) hsub]
    rw [hdiv, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsk : ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℂ) * (-1 : ℂ) ^ k * (1 : ℂ) ^ k *
          q_α ^ (k * l)) / (q_α ^ (k * d) * w ^ d + 1) =
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * a l k := Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [a]; rw [one_pow, mul_one, mul_assoc, mul_div_assoc]
    rw [hsk]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm,
    modifiedDirichletEulerPolyC_def]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.mul_sum, sum_choose_binomial_shift (q_α ^ x) (a l) n]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    dsimp only [a]; rw [← mul_div_assoc]; ring_nf)

/-- Binomial translation identity for `modifiedEulerPolyC` ($q_\alpha \ne 1$). -/
theorem modifiedEulerPolyC_binomial_expansion (q : ℂ) {q_α : ℂ} (hq1 : q_α ≠ 1)
    (w : ℂ) (n : ℕ) (x : ℂ) : modifiedEulerPolyC q q_α w n x = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * (q_α ^ x) ^ k * modifiedEulerPolyC q q_α w k 0 *
        complexQBracket q_α x ^ (n - k) :=
  modifiedDirichletEulerPolyC_binomial_expansion 1 q hq1 w n x

/-- Reflected binomial translation identity for `modifiedEulerPolyC` ($q_\alpha \ne 1$). -/
theorem modifiedEulerPolyC_binomial_expansion_sub (q : ℂ) {q_α : ℂ} (hq1 : q_α ≠ 1)
    (w : ℂ) (n : ℕ) (x : ℂ) : modifiedEulerPolyC q q_α w n x = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * (q_α ^ x) ^ (n - k) * modifiedEulerPolyC q q_α w (n - k) 0 *
        complexQBracket q_α x ^ k := by
  rw [modifiedEulerPolyC_binomial_expansion q hq1 w n x, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hk_le, Nat.choose_symm hk_le]

end ComplexGenFun

/-! ### 4. Functional equation and genuine-carrier counterexamples -/

section FunctionalEqAndErrata

/-- Repaired complex functional equation for `modifiedDirichletGenFunC` ($q_\alpha \ne 0$). -/
theorem modifiedDirichletGenFunC_functional_eq {d : ℕ} (χ : DirichletCharacter ℂ d)
    (t x q : ℂ) {q_α w : ℂ} (hq0 : q_α ≠ 0) :
    modifiedDirichletGenFunC χ t x q q_α w =
      Complex.exp (t * complexQBracket q_α x) *
        modifiedDirichletGenFunC χ (q_α ^ x * t) 0 q q_α w := by
  rw [modifiedDirichletGenFunC_def, modifiedDirichletGenFunC_def,
    mul_left_comm (Complex.exp (t * complexQBracket q_α x)),
    ← tsum_mul_left (α := ℂ) (a := Complex.exp (t * complexQBracket q_α x))]
  congr 1; refine tsum_congr fun m ↦ ?_
  rw [zero_add, complexQBracket_add_natCast hq0 x m, complexQBracket_natCast, mul_add,
    Complex.exp_add, show t * (q_α ^ x * QAnalogue.qInt q_α m) =
      q_α ^ x * t * QAnalogue.qInt q_α m by ring]; ring

/-- For any prime $p$, $d > 0$, character $\chi$ modulo $d$, $w \in T_p$, and $n \in \mathbb{N}$,
`modifiedDirichletEulerSeriesC` at $q_\alpha = 1/2$, $x = 0$ diverges. -/
theorem not_summable_modifiedDirichletEulerSeriesC_of_isPRootOfUnity {p : ℕ} [Fact p.Prime]
    {d : ℕ} (hd : 0 < d) (χ : DirichletCharacter ℂ d) {w : ℂ} (hw : IsPRootOfUnity p w) (n : ℕ) :
    ¬ Summable fun m : ℕ ↦
      (-1 : ℂ) ^ m * w ^ m * χ m * complexQBracket (1 / 2 : ℂ) (0 + m) ^ n := fun hsum ↦ by
  have hsub : Summable fun k : ℕ ↦ (-1 : ℂ) ^ (d * k + 1) * w ^ (d * k + 1) *
      χ ((d * k + 1 : ℕ)) * complexQBracket (1 / 2 : ℂ) (0 + ((d * k + 1 : ℕ) : ℂ)) ^ n :=
    hsum.comp_injective fun _ _ h ↦ mul_left_cancel₀ hd.ne' (Nat.add_right_cancel h)
  have htend : Tendsto (fun k : ℕ ↦ ‖(-1 : ℂ) ^ (d * k + 1) * w ^ (d * k + 1) *
      χ ((d * k + 1 : ℕ)) * complexQBracket (1 / 2 : ℂ) (0 + ((d * k + 1 : ℕ) : ℂ)) ^ n‖)
      atTop (𝓝 0) := by simpa only [norm_zero] using hsub.tendsto_atTop_zero.norm
  have hge : ∀ k : ℕ, 1 ≤ ‖(-1 : ℂ) ^ (d * k + 1) * w ^ (d * k + 1) * χ ((d * k + 1 : ℕ)) *
      complexQBracket (1 / 2 : ℂ) (0 + ((d * k + 1 : ℕ) : ℂ)) ^ n‖ := fun k ↦ by
    have hχ : χ ((d * k + 1 : ℕ)) = 1 := by
      rw [show ((d * k + 1 : ℕ) : ZMod d) = 1 by simp [Nat.cast_add, Nat.cast_mul], map_one]
    have hbr_ge : 1 ≤ ‖complexQBracket (1 / 2 : ℂ) (0 + ((d * k + 1 : ℕ) : ℂ))‖ := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        show (0 : ℂ) + ((d * k + 1 : ℕ) : ℂ) = (((d * k + 1 : ℕ) : ℝ) : ℂ) by simp,
        complexQBracket_ofReal (by norm_num) (by norm_num), Complex.norm_real,
        Real.norm_eq_abs, Real.rpow_natCast]
      have hp : (1 / 2 : ℝ) ^ (d * k + 1) ≤ 1 / 2 := by
        simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (Nat.succ_pos (d * k))
      have hd2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      exact (show (1 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ (d * k + 1)) / (1 - 1 / 2) by
        rw [hd2]; linarith).trans (le_abs_self _)
    rw [hχ, mul_one, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, hw.norm_eq_one, one_pow, one_mul, norm_pow]; exact one_le_pow₀ hbr_ge
  rcases (htend.eventually (gt_mem_nhds zero_lt_one)).exists with ⟨k, hk⟩
  exact not_lt_of_ge (hge k) hk

/-- Counterexample to raw complex series convergence on $T_p$ ($p = 3$, $d = 1$, $\chi = 1$,
$w = 1 \in T_3$, $q_\alpha = 1/2$, $x = 0$, and every $n \in \mathbb{N}$). -/
theorem not_summable_modifiedDirichletEulerSeriesC_at_isPRootOfUnity (n : ℕ) :
    IsPRootOfUnity 3 (1 : ℂ) ∧ ‖(1 / 2 : ℂ)‖ < 1 ∧ (1 / 2 : ℂ) ≠ 1 ∧ (1 / 2 : ℂ) ≠ 0 ∧
      ¬ Summable fun m : ℕ ↦ (-1 : ℂ) ^ m * (1 : ℂ) ^ m * (1 : DirichletCharacter ℂ 1) m *
        complexQBracket (1 / 2 : ℂ) (0 + m) ^ n := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨isPRootOfUnity_one 3, by norm_num, by norm_num, by norm_num,
    not_summable_modifiedDirichletEulerSeriesC_of_isPRootOfUnity Nat.one_pos 1
      (isPRootOfUnity_one 3) n⟩

/-- The nontrivial quadratic Dirichlet character modulo $3$ valued in $\mathbb{C}$. -/
noncomputable def quadCharModThree : DirichletCharacter ℂ 3 :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

/-- Evaluation `quadCharModThree 2 = -1`. -/
@[simp] theorem quadCharModThree_two : quadCharModThree (2 : ZMod 3) = -1 := by
  simp only [quadCharModThree, MulChar.ringHomComp_apply, eq_intCast]
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr (by decide : ¬IsSquare (2 : ZMod 3)),
    Int.cast_neg, Int.cast_one]

/-- `quadCharModThree` is a primitive Dirichlet character of odd conductor $3$. -/
theorem isPrimitive_quadCharModThree : quadCharModThree.IsPrimitive := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [DirichletCharacter.isPrimitive_def]
  have h := DirichletCharacter.conductor_changeLevel_quadraticChar
    (p := 3) (R := ℂ) (N := 3) (by rw [ringChar.eq_zero]; decide) (by decide) (dvd_refl 3)
  rwa [DirichletCharacter.changeLevel_self] at h

/-- Counterexample to raw complex series convergence for nontrivial odd conductor $d = 3$,
primitive character `quadCharModThree`, $p = 5 \ne 2$, $w = 1 \in T_5$, $q_\alpha = 1/2$, and
$x = 0$. -/
theorem not_summable_modifiedDirichletEulerSeriesC_conductor_three (n : ℕ) :
    Odd 3 ∧ quadCharModThree.IsPrimitive ∧ IsPRootOfUnity 5 (1 : ℂ) ∧
      ¬ Summable fun m : ℕ ↦ (-1 : ℂ) ^ m * (1 : ℂ) ^ m * quadCharModThree m *
        complexQBracket (1 / 2 : ℂ) (0 + m) ^ n := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨by decide, isPrimitive_quadCharModThree, isPRootOfUnity_one 5,
    not_summable_modifiedDirichletEulerSeriesC_of_isPRootOfUnity (by decide)
      quadCharModThree (isPRootOfUnity_one 5) n⟩

/-- Genuine-carrier counterexample refuting the un-weighted $q^x t$ functional equation on
convergent complex generating series ($d = 1$, $\chi = 1$, $q = 1/3$, $\alpha = 2$, $w = 1/2$,
$x = 1$). -/
theorem counterexample_functional_eq_missing_alpha_complex :
    let q : ℂ := 1 / 3; let α : ℂ := 2; let w : ℂ := 1 / 2; let x : ℂ := 1
    ‖w‖ < 1 ∧ ‖q ^ α‖ < 1 ∧ q ^ α ≠ 1 ∧ q ^ α ≠ 0 ∧ ∃ t : ℂ,
      modifiedDirichletGenFunC (1 : DirichletCharacter ℂ 1) t x q (q ^ α) w ≠
        Complex.exp (t * complexQBracket (q ^ α) x) *
          modifiedDirichletGenFunC (1 : DirichletCharacter ℂ 1) (q ^ x * t) 0 q (q ^ α) w := by
  dsimp only; set q : ℂ := 1 / 3; set α : ℂ := 2; set w : ℂ := 1 / 2
  have hqα : q ^ α = (1 / 9 : ℂ) := by
    change (1 / 3 : ℂ) ^ (2 : ℂ) = 1 / 9
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_num
  have hw_lt : ‖w‖ < 1 := by norm_num [w]
  have hqα_ne0 : q ^ α ≠ 0 := by rw [hqα]; norm_num
  refine ⟨hw_lt, by rw [hqα]; norm_num, by rw [hqα]; norm_num, hqα_ne0, ?_⟩
  by_contra! h_eq
  let χ₁ : DirichletCharacter ℂ 1 := 1
  let G : ℂ → ℂ := fun u ↦ modifiedDirichletGenFunC χ₁ u 0 q (1 / 9 : ℂ) w
  let E : ℕ → ℂ := fun n ↦ modifiedDirichletEulerSeriesC χ₁ q (1 / 9 : ℂ) w n 0
  have hG_eq : ∀ t : ℂ, G ((1 / 9 : ℂ) * t) = G ((1 / 3 : ℂ) * t) := fun t ↦ by
    have htrue := modifiedDirichletGenFunC_functional_eq χ₁ t 1 q (w := w) hqα_ne0
    have hfalse := h_eq t
    rw [hqα, Complex.cpow_one] at htrue; rw [hqα, Complex.cpow_one q] at hfalse
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (htrue.symm.trans hfalse)
  have hE1 : E 1 = (-8 / 19 : ℂ) := by
    change modifiedDirichletEulerSeriesC χ₁ q (1 / 9 : ℂ) w 1 0 = -8 / 19
    rw [modifiedDirichletEulerSeriesC_eq_polyC odd_one χ₁ q hw_lt (by norm_num) (by norm_num)
      (by norm_num) 1 0, ← modifiedEulerPolyC_def, modifiedEulerPolyC_eq_sum]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Complex.cpow_zero]
    norm_num [q, w]
  have hEn_le : ∀ n : ℕ, ‖E n‖ ≤ (8 / 3 : ℝ) * (9 / 4 : ℝ) ^ n := fun n ↦ by
    dsimp only [E]; rw [modifiedDirichletEulerSeriesC_def, norm_mul]
    have hts : ‖∑' m : ℕ, (-1 : ℂ) ^ m * w ^ m * χ₁ m *
        complexQBracket (1 / 9 : ℂ) (0 + m) ^ n‖ ≤ (9 / 4 : ℝ) ^ n * (1 - 1 / 2)⁻¹ := by
      refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((9 / 4 : ℝ) ^ n)) fun m ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow, norm_pow, show ‖w‖ = 1 / 2 by norm_num [w]]
      have hb := norm_complexQBracket_add_natCast_le (q_α := (1 / 9 : ℂ))
        (by norm_num) (by norm_num) (by norm_num) 0 m
      rw [Complex.cpow_zero, norm_one] at hb
      calc (1 / 2 : ℝ) ^ m * ‖χ₁ m‖ * ‖complexQBracket (1 / 9 : ℂ) (0 + m)‖ ^ n
          ≤ (1 / 2 : ℝ) ^ m * 1 * (9 / 4 : ℝ) ^ n :=
            mul_le_mul (mul_le_mul_of_nonneg_left (norm_dirichletChar_le_one χ₁ m)
              (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) (hb.trans (by norm_num)) n)
              (by positivity) (by positivity)
        _ = (9 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ m := by ring
    rw [show ‖1 + q‖ = 4 / 3 by norm_num [q]]; linarith
  set C : ℝ := (8 / 3 : ℝ) * (9 / 4 : ℝ) ^ 2 * Real.exp (9 / 4)
  have hC_pos : 0 < C := by positivity
  have hquad : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖G u - E 0 - E 1 * u‖ ≤ C * ‖u‖ ^ 2 := fun u hu ↦ by
    have hshift := (hasSum_nat_add_iff' 2).mpr (hasSum_modifiedDirichletGenFunC χ₁ u 0 q hw_lt
      (q_α := (1 / 9 : ℂ)) (by norm_num) (by norm_num) (by norm_num))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one, pow_one, Nat.factorial_one] at hshift
    rw [← sub_sub] at hshift; rw [← hshift.tsum_eq]
    have h0 : HasSum (fun n : ℕ ↦ (9 / 4 : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp (9 / 4)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (9 / 4 : ℝ)
    have hexp_hs : HasSum (fun n : ℕ ↦
        ‖u‖ ^ 2 * ((8 / 3 : ℝ) * (9 / 4 : ℝ) ^ 2 * ((9 / 4 : ℝ) ^ n / (n.factorial : ℝ))))
        (C * ‖u‖ ^ 2) :=
      (((h0.mul_left ((8 / 3 : ℝ) * (9 / 4 : ℝ) ^ 2)).mul_right (‖u‖ ^ 2)).congr_fun
        fun _ ↦ by ring)
    refine tsum_of_norm_bounded hexp_hs fun n ↦ ?_
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    have hfac : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2)
    have hun : ‖u‖ ^ (n + 2) ≤ ‖u‖ ^ 2 := by
      rw [pow_add, mul_comm]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg u) hu)
    calc ‖E (n + 2)‖ * (‖u‖ ^ (n + 2) / ((n + 2).factorial : ℝ))
        ≤ ((8 / 3 : ℝ) * (9 / 4 : ℝ) ^ (n + 2)) * (‖u‖ ^ 2 / (n.factorial : ℝ)) :=
          mul_le_mul (hEn_le (n + 2)) (div_le_div₀ (sq_nonneg _) hun (by positivity) hfac)
            (by positivity) (by positivity)
      _ = ‖u‖ ^ 2 * ((8 / 3 : ℝ) * (9 / 4 : ℝ) ^ 2 * ((9 / 4 : ℝ) ^ n / (n.factorial : ℝ))) :=
        by rw [pow_add (9 / 4 : ℝ) n 2]; ring
  set ε : ℝ := min 1 ((4 / 171 : ℝ) / C)
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by norm_num) hC_pos)
  let u₁ : ℂ := (1 / 9 : ℂ) * (ε : ℂ); let u₂ : ℂ := (1 / 3 : ℂ) * (ε : ℂ)
  have hu₁ : ‖u₁‖ = ε / 9 := by
    simp only [u₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]; norm_num; ring
  have hu₂ : ‖u₂‖ = ε / 3 := by
    simp only [u₂, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]; norm_num; ring
  have htri : (16 / 171 : ℝ) * ε ≤ C * (ε / 9) ^ 2 + C * (ε / 3) ^ 2 := by
    have hdiff_norm : ‖E 1 * (u₂ - u₁)‖ = (16 / 171 : ℝ) * ε := by
      rw [hE1, show u₂ - u₁ = (2 / 9 : ℂ) * (ε : ℂ) by dsimp only [u₁, u₂]; ring,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]; norm_num; ring
    rw [← hdiff_norm, show E 1 * (u₂ - u₁) =
        (G u₁ - E 0 - E 1 * u₁) - (G u₂ - E 0 - E 1 * u₂) by rw [hG_eq (ε : ℂ)]; ring]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [← hu₁]; exact hquad u₁ (by have := min_le_left (1 : ℝ) ((4 / 171 : ℝ) / C); linarith)
    · rw [← hu₂]; exact hquad u₂ (by have := min_le_left (1 : ℝ) ((4 / 171 : ℝ) / C); linarith)
  have hstep : C * (ε / 9) ^ 2 + C * (ε / 3) ^ 2 ≤ (40 / 13851 : ℝ) * ε :=
    calc C * (ε / 9) ^ 2 + C * (ε / 3) ^ 2 = (10 / 81 : ℝ) * (C * ε) * ε := by ring
      _ ≤ (10 / 81 : ℝ) * (4 / 171 : ℝ) * ε := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((le_div_iff₀' hC_pos).mp (min_le_right _ _)) (by norm_num))
          hε_pos.le
      _ = (40 / 13851 : ℝ) * ε := by ring
  have : (16 / 171 : ℝ) ≤ 40 / 13851 := le_of_mul_le_mul_right (htri.trans hstep) hε_pos
  norm_num at this

end FunctionalEqAndErrata

end Papers.arxiv_1201_5490
