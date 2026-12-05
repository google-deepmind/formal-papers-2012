module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Deyao Gao,
   "On the Dirichlet's type of Eulerian polynomials", arXiv:1207.1834 (v1),
   https://arxiv.org/abs/1207.1834, DOI: https://doi.org/10.1007/s40096-014-0131-8. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1207_1834.DirichletEulerian
public import Papers.arxiv_1207_1834.DirichletPadic

/-!
# Distribution Formulas, Witt's Formula, and Cross-Regime Partial-Sum Limits

This module formalizes the odd-$d$ distribution identity (Theorem 2.5 / Eq. (17)), projective-limit
and $\mathbb{Z}_p$ Witt formulas for Dirichlet-type Eulerian evaluations (Theorem 2.1 / Eq. (14)),
unnormalized $p$-adic and complex partial-sum limits, and universal $p$-adic divergence plus
concrete $3$-adic and complex counterexamples refuting the printed exponent and cross-regime claims
in Section 2 of Serkan Araci, Mehmet Acikgoz, and Deyao Gao, *On the Dirichlet's type of Eulerian
polynomials* (`arXiv:1207.1834v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1207_1834.eulerianEval_distribution_odd`,
  `Papers.arxiv_1207_1834.printedEulerianEval_distribution_odd`: distribution formulas for
  $\mathcal{A}_{n,\chi}(-q)$ and $\mathcal{A}_{n,\chi}^{\mathrm{pr}}(-q)$ over any odd $d \in
  \mathbb{N}$ (without requiring $d \mid p^r$).
* `Papers.arxiv_1207_1834.tendsto_fermionicQSum_inv_dirichlet_pow_odd`,
  `Papers.arxiv_1207_1834.fermionicQIntegral_inv_dirichlet_pow`: projective-limit evaluation on
  $\varprojlim_m \mathbb{Z}/d p^m \mathbb{Z}$ for any odd $d$ and Witt's formula on $\mathbb{Z}_p$
  for $d \mid p^r$.
* `Papers.arxiv_1207_1834.printed_eq14_counterexample_padic_three`,
  `Papers.arxiv_1207_1834.printed_eq16_counterexample_padic_three`: concrete $3$-adic
  counterexamples on $\mathbb{Q}_3$ refuting the printed $q^{d - l + 1}$ normalization of
  Theorem 2.1 (Eq. (14)) and Theorem 2.5 (Eq. (17)).
* `Papers.arxiv_1207_1834.tendsto_dirichlet_eulerian_partialSum_padic`,
  `Papers.arxiv_1207_1834.tendsto_dirichlet_eulerian_partialSum_padic_printed`,
  `Papers.arxiv_1207_1834.eulerian_series_eq_printedEulerianEval`,
  `Papers.arxiv_1207_1834.tendsto_eulerian_partialSum_complex`: separated $p$-adic and complex
  unnormalized partial-sum limits for $0 < n \lor 1 < d$.
* `Papers.arxiv_1207_1834.not_summable_printed_cor25_padic`,
  `Papers.arxiv_1207_1834.printed_cor25_complex_counterexample`,
  `Papers.arxiv_1207_1834.printed_cor25_padic_counterexample`: universal $p$-adic divergence of
  the printed Corollary 2.4 series and concrete complex and $3$-adic counterexamples.

## Source correspondence

* `main.tex` (`arXiv:1207.1834v1`):
  - Section 2, Theorem 2.1 / Eq. (14) (`main.tex:531–538`):
    `tendsto_fermionicQSum_inv_dirichlet_pow_odd`, `fermionicQIntegral_inv_dirichlet_pow`,
    `printed_eq14_counterexample_padic_three` (note that using the printed $q^{d - l + 1}$
    normalization from Definition 1 / Eq. (13) inserts a spurious factor of $q^2$; see
    `printed_eq14_counterexample_padic_three`).
  - Section 2, Theorem 2.3 / Eq. (16) (`main.tex:572–584`):
    `eulerian_series_eq_printedEulerianEval`.
  - Section 2, Corollary 2.4 (`main.tex:589–601`): `tendsto_dirichlet_eulerian_partialSum_padic`,
    `tendsto_dirichlet_eulerian_partialSum_padic_printed`, `tendsto_eulerian_partialSum_complex`,
    `not_summable_printed_cor25_padic`, `printed_cor25_complex_counterexample`,
    `printed_cor25_padic_counterexample`. Equating the $p$-adic partial-sum limit
    $\lim_{m \to \infty} \sum_{x = 1}^{p^m - 1} (-1)^x \chi(x) x^n / q^x$ with
    $2 \sum_{m = 1}^\infty (-1)^m \chi(m) m^n / q^{m - 2}$ fails across regimes: for
    $\|q - 1\|_p < 1$ the right-hand infinite series always diverges
    (`not_summable_printed_cor25_padic`) while the $p$-adic partial sums converge to
    $\frac{2q}{1 + q} I_{-q^{-1}}(\chi(x) x^n)$; for complex $\|q\| > 1$, the partial sums
    converge to the $m \ge 1$ series without the $2 q^2$ factor
    (`printed_cor25_complex_counterexample`).
  - Section 2, Theorem 2.5 / Eq. (17) (`main.tex:634–647`):
    `eulerianEval_distribution_odd`, `printedEulerianEval_distribution_odd`,
    `printed_eq16_counterexample_padic_three` (likewise refuting the spurious $q^2$ factor from
    the printed Definition 1 / Eq. (13) normalization).
-/

public section

namespace Papers.arxiv_1207_1834

open Filter
open scoped Topology

private lemma one_add_pow_ne_zero_of_lt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1)
    (n : ℕ) : 1 + u ^ n ≠ 0 := by
  simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hu n

private lemma one_add_ne_zero_of_lt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1) :
    1 + u ≠ 0 := by
  simpa only [pow_one] using one_add_pow_ne_zero_of_lt hp2 hu 1

private lemma qInt_neg_odd_eq_div {A : Type*} [Field A] {u : A} (hu : 1 + u ≠ 0) {m : ℕ}
    (hm : Odd m) : QAnalogue.qInt (-u) m = (1 + u ^ m) / (1 + u) := by
  have h := QAnalogue.one_sub_mul_qInt (-u) m
  rw [sub_neg_eq_add, hm.neg_pow, sub_neg_eq_add] at h
  exact (eq_div_iff hu).mpr (by rw [mul_comm, h])

private lemma inv_qInt_neg_odd_eq_div {A : Type*} [Field A] {u : A} (hu : 1 + u ≠ 0) {m : ℕ}
    (hm : Odd m) : (QAnalogue.qInt (-u) m)⁻¹ = (1 + u) / (1 + u ^ m) := by
  rw [qInt_neg_odd_eq_div hu hm, inv_div]

private lemma sum_range_mul_split_nat {G : Type*} [AddCommMonoid G] (g : ℕ → G) (m n : ℕ) :
    ∑ x ∈ Finset.range (m * n), g x =
      ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range n, g (r + m * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (m * n) r]

private lemma odd_of_dvd_prime_pow {p d r : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hd : d ∣ p ^ r) : Odd d :=
  ((hp.out.odd_of_ne_two hp2).pow (n := r)).of_dvd_nat hd

private lemma norm_four_sub_one_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]
  norm_num

private lemma eval_quadCharModThree_four_zero {K : Type*} [Field K] [CharZero K] :
    eulerianEval (quadCharModThree K) 4 0 = -5 / 13 := by
  rw [eulerianEval_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, quadCharModThree_zero,
    quadCharModThree_one, frobeniusEulerian_zero, Polynomial.eval_one]
  rw [show quadCharModThree K (2 : ZMod 3) = -1 from quadCharModThree_two K]
  norm_num

private lemma eval_quadCharModThree_four_one {K : Type*} [Field K] [CharZero K] :
    eulerianEval (quadCharModThree K) 4 1 = 375 / 169 := by
  rw [eulerianEval_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, frobeniusEulerian_zero,
    frobeniusEulerian_one, Polynomial.eval_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    quadCharModThree_zero, quadCharModThree_one]
  rw [show quadCharModThree K (2 : ZMod 3) = -1 from quadCharModThree_two K]
  norm_num

/-! ### 1. Odd-$d$ distribution, projective limit, and Witt's formula -/

section DistributionAndWitt

open PadicInt

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Distribution formula for Dirichlet-type Eulerian evaluations**: for odd $p \neq 2$,
$\|q - 1\| < 1$, any odd modulus $d \in \mathbb{N}$ (without requiring $d \mid p^r$),
$\chi : (\mathbb{Z}/d\mathbb{Z}) \to K$, and $n \in \mathbb{N}$,
$$
  \frac{(-1)^n}{(1 + q)^n}\,\mathcal{A}_{n,\chi}(-q) =
    \frac{d^n}{[d]_{-q^{-1}}} \sum_{a = 0}^{d - 1} (-1)^a \chi(a) (q^{-1})^a
      I_{-(q^{-1})^d}\!\left(\left(\frac{a}{d} + x\right)^n\right).
$$ -/
theorem eulerianEval_distribution_odd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {d : ℕ}
    (hd : Odd d) (χ : DirichletCharacter K d) (n : ℕ) :
    (-1 : K) ^ n / (1 + q) ^ n * eulerianEval χ q n =
      (d : K) ^ n / QAnalogue.qInt (-q⁻¹) d *
        ∑ a ∈ Finset.range d, (-1 : K) ^ a * χ a * (q⁻¹) ^ a *
          fermionicQIntegral p hp2 ((q⁻¹) ^ d)
            (Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one (norm_inv_sub_one_lt_one hq) d)
            ⟨fun x : ℤ_[p] ↦ ((a : K) / (d : K) + algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n,
              by fun_prop⟩ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  have h1q : 1 + q ≠ 0 := one_add_ne_zero_of_lt hp2 hq
  have h1qi : 1 + q⁻¹ ≠ 0 := one_add_ne_zero_of_lt hp2 (norm_inv_sub_one_lt_one hq)
  let Ia : ℕ → K := fun a ↦ fermionicQIntegral p hp2 ((q⁻¹) ^ d)
    (Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one (norm_inv_sub_one_lt_one hq) d)
    ⟨fun x : ℤ_[p] ↦ ((a : K) / (d : K) + algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n, by fun_prop⟩
  have hint_shift : ∀ a : ℕ, (d : K) ^ n * Ia a = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : K) * (a : K) ^ (n - k) * ((d : K) / (1 + q ^ d)) ^ k * (-1 : K) ^ k *
        (frobeniusEulerian K k).eval (-q ^ d) := fun a ↦ by
    let mon : ℕ → C(ℤ_[p], K) :=
      fun k ↦ ⟨fun x : ℤ_[p] ↦ (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ k, by fun_prop⟩
    have hfun_eq :
        ((d : K) ^ n) • (⟨fun x : ℤ_[p] ↦
          ((a : K) / (d : K) + algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n, by fun_prop⟩ : C(ℤ_[p], K)) =
        ∑ k ∈ Finset.range (n + 1), ((n.choose k : K) * (a : K) ^ (n - k) * (d : K) ^ k) • mon k :=
      by ext x; simp only [mon, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
           ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]
         rw [← mul_pow, mul_add, mul_div_cancel₀ _ hd_ne, add_comm (a : K), add_pow]
         exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
    have hparam : fermionicQIntegral p hp2 (E := K) ((q⁻¹) ^ d)
          (Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one (norm_inv_sub_one_lt_one hq) d) =
        fermionicQIntegral p hp2 (E := K) (q ^ d)⁻¹
          (norm_inv_sub_one_lt_one (Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one hq d)) := by
      congr 1; exact inv_pow q d
    dsimp only [Ia]; rw [← smul_eq_mul, ← map_smul, hfun_eq, map_sum, hparam]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul, smul_eq_mul,
        fermionicQIntegral_inv_pow hp2 (Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one hq d) k,
        div_pow]
      ring
  have hrhs_eq : (d : K) ^ n / QAnalogue.qInt (-q⁻¹) d *
      ∑ a ∈ Finset.range d, (-1 : K) ^ a * χ a * (q⁻¹) ^ a * Ia a =
      ∑ a ∈ Finset.range d, (QAnalogue.qInt (-q⁻¹) d)⁻¹ * (q⁻¹) ^ a * ((-1 : K) ^ a * χ a) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (a : K) ^ (n - k) *
          ((d : K) / (1 + q ^ d)) ^ k * (-1 : K) ^ k *
          (frobeniusEulerian K k).eval (-q ^ d) := by
    rw [div_eq_mul_inv ((d : K) ^ n), mul_comm ((d : K) ^ n), mul_assoc, Finset.mul_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [show (QAnalogue.qInt (-q⁻¹) d)⁻¹ * ((d : K) ^ n * ((-1 : K) ^ a * χ a * (q⁻¹) ^ a * Ia a))
          = (QAnalogue.qInt (-q⁻¹) d)⁻¹ * (q⁻¹) ^ a * ((-1 : K) ^ a * χ a) * ((d : K) ^ n * Ia a) by
            ring, hint_shift a]
  have hlhs_eq : (-1 : K) ^ n / (1 + q) ^ n * eulerianEval χ q n =
      ∑ a ∈ Finset.range d, ((1 + q) / (1 + q ^ d)) * q ^ (d - 1 - a) * ((-1 : K) ^ a * χ a) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * ((-1 : K) ^ n * (-(a : K)) ^ (n - k)) *
          ((d : K) / (1 + q ^ d)) ^ k * (frobeniusEulerian K k).eval (-q ^ d) := by
    have hpow_div : (-1 : K) ^ n / (1 + q) ^ n * ((1 + q) ^ (n + 1) / (1 + q ^ d)) =
        (-1 : K) ^ n * ((1 + q) / (1 + q ^ d)) := by
      rw [pow_succ, div_mul_div_comm, ← mul_assoc ((-1 : K) ^ n), mul_comm ((-1 : K) ^ n),
        mul_assoc, mul_div_mul_left _ _ (pow_ne_zero n h1q), mul_div_assoc]
    rw [eulerianEval_def, ← mul_assoc, hpow_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    set Sa : K := ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (-(a : K)) ^ (n - k) *
      ((d : K) / (1 + q ^ d)) ^ k * (frobeniusEulerian K k).eval (-q ^ d)
    rw [show (-1 : K) ^ n * ((1 + q) / (1 + q ^ d)) * ((-1 : K) ^ a * q ^ (d - 1 - a) * χ a * Sa) =
        ((1 + q) / (1 + q ^ d)) * q ^ (d - 1 - a) * ((-1 : K) ^ a * χ a) * ((-1 : K) ^ n * Sa) by
          ring]
    refine congrArg (((1 + q) / (1 + q ^ d)) * q ^ (d - 1 - a) * ((-1 : K) ^ a * χ a) * ·) ?_
    dsimp only [Sa]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change _ = (d : K) ^ n / QAnalogue.qInt (-q⁻¹) d *
    ∑ a ∈ Finset.range d, (-1 : K) ^ a * χ a * (q⁻¹) ^ a * Ia a
  rw [hlhs_eq, hrhs_eq]; refine Finset.sum_congr rfl fun a ha ↦ ?_
  have had : a < d := Finset.mem_range.mp ha
  have hq_pref : (QAnalogue.qInt (-q⁻¹) d)⁻¹ * (q⁻¹) ^ a =
      ((1 + q) / (1 + q ^ d)) * q ^ (d - 1 - a) := by
    have hnum : (1 + q⁻¹) * q ^ d = (1 + q) * q ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by have := hd.pos; omega, pow_succ]
      rw [show (1 + q⁻¹) * (q ^ (d - 1) * q) = ((1 + q⁻¹) * q) * q ^ (d - 1) by ring,
        add_mul, one_mul, inv_mul_cancel₀ hq0, add_comm q 1]
    have hden : (1 + (q⁻¹) ^ d) * q ^ d = 1 + q ^ d := by
      rw [add_mul, one_mul, ← mul_pow, inv_mul_cancel₀ hq0, one_pow, add_comm]
    have hqa : q ^ (d - 1) * (q⁻¹) ^ a = q ^ (d - 1 - a) := by
      conv_lhs => rw [show d - 1 = (d - 1 - a) + a by omega, pow_add]
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_one]
    rw [inv_qInt_neg_odd_eq_div h1qi hd, ← mul_div_mul_right _ _ (pow_ne_zero d hq0), hnum, hden,
      div_mul_eq_mul_div, mul_assoc, hqa, ← div_mul_eq_mul_div]
  rw [hq_pref]
  refine congrArg (((1 + q) / (1 + q ^ d)) * q ^ (d - 1 - a) * ((-1 : K) ^ a * χ a) * ·)
    (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show (-1 : K) ^ n * (-(a : K)) ^ (n - k) = (a : K) ^ (n - k) * (-1 : K) ^ k by
    rw [neg_eq_neg_one_mul (a : K), mul_pow,
      show (-1 : K) ^ n = (-1 : K) ^ (n - k) * (-1 : K) ^ k by
        rw [← pow_add, Nat.sub_add_cancel hkn],
      show (-1 : K) ^ (n - k) * (-1 : K) ^ k * ((-1 : K) ^ (n - k) * (a : K) ^ (n - k)) =
        ((-1 : K) ^ (n - k) * (-1 : K) ^ (n - k)) * (a : K) ^ (n - k) * (-1 : K) ^ k by ring,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]]
  ring

/-- **Distribution formula for printed Dirichlet-type Eulerian evaluations** (accounting for the
$q^2$ factor). -/
theorem printedEulerianEval_distribution_odd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {d : ℕ}
    (hd : Odd d) (χ : DirichletCharacter K d) (n : ℕ) :
    (-1 : K) ^ n / (1 + q) ^ n * printedEulerianEval χ q n =
      q ^ 2 * ((d : K) ^ n / QAnalogue.qInt (-q⁻¹) d *
        ∑ a ∈ Finset.range d, (-1 : K) ^ a * χ a * (q⁻¹) ^ a *
          fermionicQIntegral p hp2 ((q⁻¹) ^ d)
            (Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one (norm_inv_sub_one_lt_one hq) d)
            ⟨fun x : ℤ_[p] ↦ ((a : K) / (d : K) + algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n,
              by fun_prop⟩) := by
  rw [printedEulerianEval_eq_sq_mul, ← mul_left_comm (q ^ 2),
    eulerianEval_distribution_odd hp2 hq hd χ n]

/-- **Projective-limit representation on $\varprojlim_m \mathbb{Z}/d p^m \mathbb{Z}$** for any odd
modulus $d \in \mathbb{N}$: for odd $p \neq 2$ and $\|q - 1\| < 1$,
$$
  \frac{1}{[d p^m]_{-q^{-1}}} \sum_{x = 0}^{d p^m - 1} (-1)^x \chi(x) x^n (q^{-1})^x
    \xrightarrow{m \to \infty} \frac{(-1)^n}{(1 + q)^n}\,\mathcal{A}_{n,\chi}(-q).
$$ -/
theorem tendsto_fermionicQSum_inv_dirichlet_pow_odd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {d : ℕ} (hd : Odd d) (χ : DirichletCharacter K d) (n : ℕ) :
    Tendsto (fun m : ℕ ↦ (QAnalogue.qInt (-q⁻¹) (d * p ^ m))⁻¹ *
        ∑ x ∈ Finset.range (d * p ^ m), (-1 : K) ^ x * χ x * (x : K) ^ n * (q⁻¹) ^ x)
      atTop (𝓝 ((-1 : K) ^ n / (1 + q) ^ n * eulerianEval χ q n)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  have hqi_d : ‖(q⁻¹) ^ d - 1‖ < 1 :=
    Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one (norm_inv_sub_one_lt_one hq) d
  have h1qid : 1 + (q⁻¹) ^ d ≠ 0 := one_add_ne_zero_of_lt hp2 hqi_d
  let fa : ℕ → C(ℤ_[p], K) := fun a ↦
    ⟨fun x : ℤ_[p] ↦ ((a : K) / (d : K) + algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n, by fun_prop⟩
  have hterm : ∀ m : ℕ, (QAnalogue.qInt (-q⁻¹) (d * p ^ m))⁻¹ *
        ∑ x ∈ Finset.range (d * p ^ m), (-1 : K) ^ x * χ x * (x : K) ^ n * (q⁻¹) ^ x =
      (d : K) ^ n / QAnalogue.qInt (-q⁻¹) d * ∑ a ∈ Finset.range d,
        (-1 : K) ^ a * χ a * (q⁻¹) ^ a * fermionicQSum p ((q⁻¹) ^ d) (fa a) m := fun m ↦ by
    have hqInt_mul : (QAnalogue.qInt (-q⁻¹) (d * p ^ m))⁻¹ =
        (QAnalogue.qInt (-q⁻¹) d)⁻¹ * ((1 + (q⁻¹) ^ d) / (1 + ((q⁻¹) ^ d) ^ (p ^ m))) := by
      rw [QAnalogue.qInt_mul (-q⁻¹) d (p ^ m), _root_.mul_inv, hd.neg_pow,
        inv_qInt_neg_odd_eq_div h1qid (hp.out.odd_of_ne_two hp2).pow]
    rw [hqInt_mul, sum_range_mul_split_nat _ d (p ^ m), div_eq_mul_inv ((d : K) ^ n),
      mul_comm ((d : K) ^ n), mul_assoc, mul_assoc]
    refine congrArg ((QAnalogue.qInt (-q⁻¹) d)⁻¹ * ·) ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [fermionicQSum_def, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hχ : χ (a + d * y : ℕ) = χ a := by congr 1; simp [CharP.cast_eq_zero]
    have hpow_ady : ((a + d * y : ℕ) : K) ^ n = (d : K) ^ n * fa a (y : ℤ_[p]) := by
      simp only [fa, ContinuousMap.coe_mk, PadicInt.coe_natCast, map_natCast, ← mul_pow, mul_add,
        mul_div_cancel₀ _ hd_ne]
      push_cast; ring
    have hsign_q : (-1 : K) ^ (a + d * y) * (q⁻¹) ^ (a + d * y) =
        (-1 : K) ^ a * (q⁻¹) ^ a * (-((q⁻¹) ^ d)) ^ y := by
      rw [pow_add, pow_mul, hd.neg_one_pow, pow_add, pow_mul, neg_eq_neg_one_mul ((q⁻¹) ^ d),
        mul_pow]
      ring
    rw [hχ, hpow_ady, smul_eq_mul]
    calc ((1 + (q⁻¹) ^ d) / (1 + ((q⁻¹) ^ d) ^ (p ^ m))) *
          ((-1 : K) ^ (a + d * y) * χ a * ((d : K) ^ n * fa a (y : ℤ_[p])) * (q⁻¹) ^ (a + d * y))
        = ((1 + (q⁻¹) ^ d) / (1 + ((q⁻¹) ^ d) ^ (p ^ m))) *
            ((-1 : K) ^ (a + d * y) * (q⁻¹) ^ (a + d * y)) *
            (d : K) ^ n * χ a * fa a (y : ℤ_[p]) := by ring
      _ = _ := by rw [hsign_q]; ring
  rw [eulerianEval_distribution_odd hp2 hq hd χ n]
  exact (((tendsto_finsetSum (Finset.range d) fun a _ ↦
    (tendsto_fermionicQSum hp2 hqi_d (fa a)).const_mul
      ((-1 : K) ^ a * χ a * (q⁻¹) ^ a)).const_mul
      ((d : K) ^ n / QAnalogue.qInt (-q⁻¹) d)).congr fun m ↦ (hterm m).symm)

/-- **Witt's formula on $\mathbb{Z}_p$ for Dirichlet-type Eulerian evaluations**: for odd
$p \neq 2$, $\|q - 1\| < 1$, modulus $d \mid p^r$, and $n \in \mathbb{N}$,
$$
  I_{-q^{-1}}\bigl(x \mapsto \chi(x) x^n\bigr) = \frac{(-1)^n}{(1 + q)^n}\,\mathcal{A}_{n,\chi}(-q).
$$ -/
theorem fermionicQIntegral_inv_dirichlet_pow (hp2 : p ≠ 2) {d r : ℕ}
    (χ : DirichletCharacter K d) (hd : d ∣ p ^ r) {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) :
    fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq)
      ⟨fun x : ℤ_[p] ↦ padicContinuousMap χ hd x * (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n,
        by fun_prop⟩ = (-1 : K) ^ n / (1 + q) ^ n * eulerianEval χ q n := by
  have hd_odd : Odd d := odd_of_dvd_prime_pow hp2 hd
  let f : C(ℤ_[p], K) :=
    ⟨fun x : ℤ_[p] ↦ padicContinuousMap χ hd x * (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n, by fun_prop⟩
  refine tendsto_nhds_unique (tendsto_fermionicQSum_mul_odd hp2 (norm_inv_sub_one_lt_one hq)
    hd_odd f) ((tendsto_fermionicQSum_inv_dirichlet_pow_odd hp2 hq hd_odd χ n).congr fun m ↦ ?_)
  rw [smul_eq_mul]
  refine congrArg ((QAnalogue.qInt (-q⁻¹) (d * p ^ m))⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  simp only [f, ContinuousMap.coe_mk, padicContinuousMap_natCast, PadicInt.coe_natCast,
    map_natCast, smul_eq_mul]
  rw [neg_eq_neg_one_mul q⁻¹, mul_pow]; ring

/-- Concrete $3$-adic counterexample refuting the printed $q^{d - l + 1}$ normalization of
Theorem 2.1 (Eq. (14)) on $\mathbb{Q}_3$ at $p = 3$, $d = 3$, `quadCharModThree ℚ_[3]`, and
$q = 4$: at $n = 0$, $I_{-4^{-1}}(\chi(x) x^0) = -5 / 13$ while the printed RHS equals
$-80 / 13 \neq -5 / 13$; at $n = 1$, $I_{-4^{-1}}(\chi(x) x^1) = -75 / 169$ while the printed RHS
equals $-1200 / 169 \neq -75 / 169$. -/
theorem printed_eq14_counterexample_padic_three :
    let χ := quadCharModThree ℚ_[3]
    have hd : (3 : ℕ) ∣ 3 ^ 1 := dvd_rfl
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1, χ.IsPrimitive ∧
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
        ⟨fun x : ℤ_[3] ↦ padicContinuousMap χ hd x * (x : ℚ_[3]) ^ 0, by fun_prop⟩ = -5 / 13 ∧
      (-1 : ℚ_[3]) ^ 0 / (1 + 4) ^ 0 * printedEulerianEval χ 4 0 = -80 / 13 ∧
      (-5 / 13 : ℚ_[3]) ≠ -80 / 13 ∧
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
        ⟨fun x : ℤ_[3] ↦ padicContinuousMap χ hd x * (x : ℚ_[3]) ^ 1, by fun_prop⟩ = -75 / 169 ∧
      (-1 : ℚ_[3]) ^ 1 / (1 + 4) ^ 1 * printedEulerianEval χ 4 1 = -1200 / 169 ∧
      (-75 / 169 : ℚ_[3]) ≠ -1200 / 169 := by
  intro χ hd
  have hq := norm_four_sub_one_three
  have he0 : eulerianEval χ 4 0 = -5 / 13 := eval_quadCharModThree_four_zero
  have he1 : eulerianEval χ 4 1 = 375 / 169 := eval_quadCharModThree_four_one
  have hi0 := fermionicQIntegral_inv_dirichlet_pow (p := 3) (by decide) χ hd hq 0
  have hi1 := fermionicQIntegral_inv_dirichlet_pow (p := 3) (by decide) χ hd hq 1
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hi0 hi1
  refine ⟨hq, isPrimitive_quadCharModThree (by norm_num),
    by rw [hi0, he0]; norm_num,
    by rw [printedEulerianEval_eq_sq_mul, he0]; norm_num, by norm_num,
    by rw [hi1, he1]; norm_num,
    by rw [printedEulerianEval_eq_sq_mul, he1]; norm_num, by norm_num⟩

/-- Concrete $3$-adic counterexample refuting the printed $q^{d - l + 1}$ left-hand side of
Theorem 2.5 (Eq. (17)) on $\mathbb{Q}_3$ at $p = 3$, $d = 3$, `quadCharModThree ℚ_[3]`, $q = 4$,
and $n = 0$: the printed left-hand side equals $-80 / 13$, whereas the right-hand distribution sum
evaluates to $-5 / 13 \neq -80 / 13$. -/
theorem printed_eq16_counterexample_padic_three :
    let χ := quadCharModThree ℚ_[3]
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1, χ.IsPrimitive ∧
      (-1 : ℚ_[3]) ^ 0 / (1 + 4) ^ 0 * printedEulerianEval χ 4 0 = -80 / 13 ∧
      (3 : ℚ_[3]) ^ 0 / QAnalogue.qInt (-(4 : ℚ_[3])⁻¹) 3 *
        ∑ a ∈ Finset.range 3, (-1 : ℚ_[3]) ^ a * χ a * ((4 : ℚ_[3])⁻¹) ^ a *
          fermionicQIntegral 3 (by decide) (((4 : ℚ_[3])⁻¹) ^ 3)
            (Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one (norm_inv_sub_one_lt_one hq) 3)
            ⟨fun x : ℤ_[3] ↦ ((a : ℚ_[3]) / 3 + (x : ℚ_[3])) ^ 0, by fun_prop⟩ = -5 / 13 ∧
      (-80 / 13 : ℚ_[3]) ≠ -5 / 13 := by
  intro χ
  have hq := norm_four_sub_one_three
  have he0 : eulerianEval χ 4 0 = -5 / 13 := eval_quadCharModThree_four_zero
  have hdist := eulerianEval_distribution_odd (p := 3) (by decide) hq (by decide : Odd 3) χ 0
  refine ⟨hq, isPrimitive_quadCharModThree (by norm_num),
    by rw [printedEulerianEval_eq_sq_mul, he0]; norm_num, ?_, by norm_num⟩
  have hrhs : (3 : ℚ_[3]) ^ 0 / QAnalogue.qInt (-(4 : ℚ_[3])⁻¹) 3 *
      ∑ a ∈ Finset.range 3, (-1 : ℚ_[3]) ^ a * χ a * ((4 : ℚ_[3])⁻¹) ^ a *
        fermionicQIntegral 3 (by decide) (((4 : ℚ_[3])⁻¹) ^ 3)
          (Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one (norm_inv_sub_one_lt_one hq) 3)
          ⟨fun x : ℤ_[3] ↦ ((a : ℚ_[3]) / 3 + (x : ℚ_[3])) ^ 0, by fun_prop⟩ =
      (-1 : ℚ_[3]) ^ 0 / (1 + 4) ^ 0 * eulerianEval χ 4 0 := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_ofNat] using hdist.symm
  rw [hrhs, he0]; norm_num

end DistributionAndWitt

/-! ### 2. Unnormalized partial-sum limits and Corollary 2.4 counterexamples -/

section UnnormalizedLimits

open PadicInt

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- In the $p$-adic regime ($p \neq 2$, $\|q - 1\| < 1$, $d \mid p^r$, $0 < n \lor 1 < d$),
$\sum_{x=1}^{p^m - 1} (-1)^x \chi(x) x^n / q^x \to \frac{2 q}{1 + q} I_{-q^{-1}}(\chi(x) x^n)$. -/
theorem tendsto_dirichlet_eulerian_partialSum_padic (hp2 : p ≠ 2) {d r : ℕ}
    (χ : DirichletCharacter K d) (hd : d ∣ p ^ r) {q : K} (hq : ‖q - 1‖ < 1) {n : ℕ}
    (hn : 0 < n ∨ 1 < d) :
    Tendsto (fun m : ℕ ↦ ∑ x ∈ Finset.Ico 1 (p ^ m),
        (-1 : K) ^ x * χ (x : ℕ) * (x : K) ^ n / q ^ x)
      atTop (𝓝 (2 * q / (1 + q) * fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq)
        ⟨fun x : ℤ_[p] ↦ padicContinuousMap χ hd x * (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n,
          by fun_prop⟩)) := by
  let f : C(ℤ_[p], K) :=
    ⟨fun x : ℤ_[p] ↦ padicContinuousMap χ hd x * (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n, by fun_prop⟩
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  have h1qi : 1 + q⁻¹ ≠ 0 := one_add_ne_zero_of_lt hp2 (norm_inv_sub_one_lt_one hq)
  have hterm : ∀ m : ℕ, ∑ x ∈ Finset.Ico 1 (p ^ m),
      (-1 : K) ^ x * χ (x : ℕ) * (x : K) ^ n / q ^ x =
      ((1 + (q⁻¹) ^ (p ^ m)) / (1 + q⁻¹)) * fermionicQSum p q⁻¹ f m := fun m ↦ by
    have h0 : (-1 : K) ^ 0 * χ (0 : ℕ) * ((0 : ℕ) : K) ^ n / q ^ 0 = 0 := by
      rcases hn with hn_pos | hd1
      · simp [zero_pow hn_pos.ne']
      · simp [χ.map_zero' hd1.ne']
    have hrange : ∑ x ∈ Finset.range (p ^ m), (-1 : K) ^ x * χ (x : ℕ) * (x : K) ^ n / q ^ x =
        ∑ x ∈ Finset.Ico 1 (p ^ m), (-1 : K) ^ x * χ (x : ℕ) * (x : K) ^ n / q ^ x := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.one_le_pow m p hp.out.pos),
        h0, zero_add]
    rw [← hrange, fermionicQSum_def, smul_eq_mul, ← mul_assoc, div_mul_div_cancel₀ h1qi,
      div_self (one_add_pow_ne_zero_of_lt hp2 (norm_inv_sub_one_lt_one hq) (p ^ m)), one_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [f, ContinuousMap.coe_mk, padicContinuousMap_natCast, PadicInt.coe_natCast,
      map_natCast, smul_eq_mul]
    rw [div_eq_mul_inv, ← inv_pow, neg_eq_neg_one_mul q⁻¹, mul_pow]; ring
  have hcoeff : Tendsto (fun m : ℕ ↦ (1 + (q⁻¹) ^ (p ^ m)) / (1 + q⁻¹)) atTop
      (𝓝 (2 * q / (1 + q))) := by
    rw [show 2 * q / (1 + q) = (1 + (1 : K)) / (1 + q⁻¹) by
      rw [one_add_one_eq_two, ← mul_div_mul_right (2 : K) _ hq0, add_mul, one_mul,
        inv_mul_cancel₀ hq0, add_comm q 1]]
    exact ((tendsto_const_nhds (x := (1 : K))).add
      (tendsto_pow_pow_prime (p := p) (norm_inv_sub_one_lt_one hq))).div_const (1 + q⁻¹)
  exact (hcoeff.mul (tendsto_fermionicQSum hp2 (norm_inv_sub_one_lt_one hq) f)).congr
    fun m ↦ (hterm m).symm

/-- Closed-form $p$-adic partial-sum limit in terms of `printedEulerianEval`. -/
theorem tendsto_dirichlet_eulerian_partialSum_padic_printed (hp2 : p ≠ 2) {d r : ℕ}
    (χ : DirichletCharacter K d) (hd : d ∣ p ^ r) {q : K} (hq : ‖q - 1‖ < 1) {n : ℕ}
    (hn : 0 < n ∨ 1 < d) :
    Tendsto (fun m : ℕ ↦ ∑ x ∈ Finset.Ico 1 (p ^ m),
        (-1 : K) ^ x * χ (x : ℕ) * (x : K) ^ n / q ^ x)
      atTop (𝓝 (2 * (-1 : K) ^ n / (q * (1 + q) ^ (n + 1)) * printedEulerianEval χ q n)) := by
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  have h1q : 1 + q ≠ 0 := one_add_ne_zero_of_lt hp2 hq
  have h := tendsto_dirichlet_eulerian_partialSum_padic hp2 χ hd hq hn
  rw [fermionicQIntegral_inv_dirichlet_pow hp2 χ hd hq n] at h
  have hpow : (1 + q) ^ n ≠ 0 := pow_ne_zero n h1q
  rwa [show 2 * q / (1 + q) * ((-1 : K) ^ n / (1 + q) ^ n * eulerianEval χ q n) =
      2 * (-1 : K) ^ n / (q * (1 + q) ^ (n + 1)) * printedEulerianEval χ q n by
    rw [printedEulerianEval_eq_sq_mul]; field_simp [hq0, h1q, hpow]; ring] at h

end UnnormalizedLimits

section ComplexAndCounterexamples

open PadicInt

/-- Complex infinite-series evaluation $\sum_{m=1}^\infty (-1)^m \chi(m) m^n / q^m =
\frac{(-1)^n}{q (1 + q)^{n + 1}} \mathcal{A}_{n,\chi}^{\mathrm{pr}}(-q)$ for odd $d$, $\|q\| > 1$,
and $0 < n \lor 1 < d$. -/
theorem eulerian_series_eq_printedEulerianEval {d : ℕ} (χ : DirichletCharacter ℂ d)
    (hd : Odd d) {q : ℂ} (hq : 1 < ‖q‖) {n : ℕ} (hn : 0 < n ∨ 1 < d) :
    (∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ((m + 1 : ℕ) : ℂ) ^ n / q ^ (m + 1)) =
      (-1 : ℂ) ^ n / (q * (1 + q) ^ (n + 1)) * printedEulerianEval χ q n := by
  rw [← printedEulerianCoeff_series_eq χ hd hq hn,
    iteratedDeriv_printedEulerianGenFun_zero_eq_of_one_lt_norm χ hq n]

/-- In the complex Archimedean regime ($\|q\| > 1$, odd $d$, $2 \le p$, $0 < n \lor 1 < d$),
$\sum_{x=1}^{p^m - 1} (-1)^x \chi(x) x^n / q^x$ converges to
$\sum_{m=1}^\infty (-1)^m \chi(m) m^n / q^m = \frac{(-1)^n}{q (1 + q)^{n + 1}}
\mathcal{A}_{n,\chi}^{\mathrm{pr}}(-q)$. -/
theorem tendsto_eulerian_partialSum_complex {d q_p : ℕ} (χ : DirichletCharacter ℂ d)
    (hd : Odd d) (hp : 2 ≤ q_p) {q : ℂ} (hq : 1 < ‖q‖) {n : ℕ} (hn : 0 < n ∨ 1 < d) :
    Tendsto (fun m : ℕ ↦ ∑ x ∈ Finset.Ico 1 (q_p ^ m),
        (-1 : ℂ) ^ x * χ (x : ℕ) * (x : ℂ) ^ n / q ^ x)
      atTop (𝓝 (∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ((m + 1 : ℕ) : ℂ) ^ n /
        q ^ (m + 1))) ∧
    (∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ((m + 1 : ℕ) : ℂ) ^ n / q ^ (m + 1)) =
      (-1 : ℂ) ^ n / (q * (1 + q) ^ (n + 1)) * printedEulerianEval χ q n := by
  refine ⟨?_, eulerian_series_eq_printedEulerianEval χ hd hq hn⟩
  have hg0 : (-1 : ℂ) ^ 0 * χ (0 : ℕ) * ((0 : ℕ) : ℂ) ^ n / q ^ 0 = 0 := by
    rcases hn with hn_pos | hd1
    · simp [zero_pow hn_pos.ne']
    · simp [χ.map_zero' hd1.ne']
  have hsum := summable_dirichlet_eulerian_series χ hq n
  have htend := hsum.hasSum.tendsto_sum_nat.comp
    (StrictMono.tendsto_atTop fun a b hab ↦ Nat.pow_lt_pow_right (by omega : 1 < q_p) hab)
  rw [show (∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ((m + 1 : ℕ) : ℂ) ^ n / q ^ (m + 1)) =
      ∑' x : ℕ, (-1 : ℂ) ^ x * χ (x : ℕ) * (x : ℂ) ^ n / q ^ x by
    rw [hsum.tsum_eq_zero_add, hg0, zero_add]]
  refine htend.congr fun m ↦ ?_; dsimp only [Function.comp_def]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.one_le_pow m q_p (by omega)),
    hg0, zero_add]

/-- Universal $p$-adic divergence of the infinite series in Corollary 2.4: for every prime $p$,
positive modulus $d > 0$, ultrametric $\mathbb{Q}_p$-normed field $K$, Dirichlet character
$\chi : (\mathbb{Z}/d\mathbb{Z}) \to K$, $q \in K$ with $\|q - 1\| < 1$, $n \in \mathbb{N}$, and
shift $c \in \mathbb{Z}$, the infinite series
$\sum_{m=1}^\infty (-1)^m \chi(m) m^n / q^{m - c}$ diverges because its terms along
$m = 1 + d p k$ all have norm $1$. -/
theorem not_summable_printed_cor25_padic {p d : ℕ} [hp : Fact p.Prime] (hd : 0 < d)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K d) {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) (c : ℤ) :
    ¬ Summable (fun m : ℕ ↦
      (-1 : K) ^ (m + 1) * χ (m + 1 : ℕ) * ((m + 1 : ℕ) : K) ^ n / q ^ ((m + 1 : ℤ) - c)) := by
  intro hs
  have hdp : 0 < d * p := mul_pos hd hp.out.pos
  have htend_idx : Tendsto (fun k : ℕ ↦ d * p * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ hk.trans (Nat.le_mul_of_pos_left k hdp)⟩
  have ht0 : Tendsto (fun k : ℕ ↦
      ‖(-1 : K) ^ (d * p * k + 1) * χ (d * p * k + 1 : ℕ) *
        ((d * p * k + 1 : ℕ) : K) ^ n / q ^ ((d * p * k + 1 : ℤ) - c)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
      hs.tendsto_atTop_zero.norm.comp htend_idx
  have hnorm_one : ∀ k : ℕ,
      ‖(-1 : K) ^ (d * p * k + 1) * χ (d * p * k + 1 : ℕ) *
        ((d * p * k + 1 : ℕ) : K) ^ n / q ^ ((d * p * k + 1 : ℤ) - c)‖ = 1 := fun k ↦ by
    have hχ1 : χ (d * p * k + 1 : ℕ) = 1 := by
      have hmod : ((d * p * k + 1 : ℕ) : ZMod d) = 1 := by
        simp [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero]
      rw [hmod]
      exact χ.map_one
    have hdpk : ‖((d * p * k + 1 : ℕ) : K)‖ = 1 := by
      have hp_norm : ‖((p : ℕ) : K)‖ = (p : ℝ)⁻¹ := by
        rw [← map_natCast (algebraMap ℚ_[p] K) p, norm_algebraMap', Padic.norm_p]
      have hlt : ‖((p : ℕ) : K) * ((d * k : ℕ) : K)‖ < ‖(1 : K)‖ := by
        rw [norm_mul, hp_norm, norm_one]
        exact (mul_le_of_le_one_right (by positivity)
          (IsUltrametricDist.norm_natCast_le_one K (d * k))).trans_lt
          (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
      rw [show ((d * p * k + 1 : ℕ) : K) = 1 + ((p : ℕ) : K) * ((d * k : ℕ) : K) by
          push_cast; ring,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, norm_one]
    have hq_norm : ‖q‖ = 1 := by
      have hlt : ‖q - 1‖ < ‖(1 : K)‖ := by rwa [norm_one]
      rw [show q = 1 + (q - 1) by ring,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, norm_one]
    rw [hχ1, mul_one, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, hdpk, one_pow, norm_zpow, hq_norm, one_zpow, div_one]
  simp_rw [hnorm_one] at ht0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht0)

/-- Concrete complex counterexample at $p = 3$, $d = 3$, `quadCharModThree ℂ`, $q = 2$, and
$n = 1$: the partial sums converge to $-2 / 3$, whereas
$2 \sum_{m=1}^\infty (-1)^m \chi(m) m / 2^{m - 2} = -16 / 3 \neq -2 / 3$. -/
theorem printed_cor25_complex_counterexample :
    let χ := quadCharModThree ℂ
    χ.IsPrimitive ∧
    Tendsto (fun m : ℕ ↦ ∑ x ∈ Finset.Ico 1 (3 ^ m),
        (-1 : ℂ) ^ x * χ (x : ℕ) * (x : ℂ) ^ 1 / (2 : ℂ) ^ x)
      atTop (𝓝 (-2 / 3 : ℂ)) ∧
    2 * (∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) *
        ((m + 1 : ℕ) : ℂ) ^ 1 / (2 : ℂ) ^ ((m + 1 : ℤ) - 2)) = (-16 / 3 : ℂ) ∧
    (-2 / 3 : ℂ) ≠ (-16 / 3 : ℂ) := by
  intro χ
  have hprim : χ.IsPrimitive := isPrimitive_quadCharModThree (by norm_num)
  have hq : 1 < ‖(2 : ℂ)‖ := by norm_num
  have hpeval : printedEulerianEval χ 2 1 = 12 := by
    have hL := printedEulerianL_modThree_neg_one
    rw [show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num,
      printedEulerianL_neg_nat_eq_printedEulerianEval χ ⟨1, rfl⟩ hq (Or.inl zero_lt_one)] at hL
    linear_combination -hL
  obtain ⟨htend, hser⟩ := tendsto_eulerian_partialSum_complex (q_p := 3) χ
    ⟨1, rfl⟩ (by norm_num) hq (n := 1) (Or.inl zero_lt_one)
  have hser_val : (∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) *
      ((m + 1 : ℕ) : ℂ) ^ 1 / (2 : ℂ) ^ (m + 1)) = -2 / 3 := by
    rw [hser, hpeval]; norm_num
  rw [hser_val] at htend
  have hrhs_val : 2 * (∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) *
      ((m + 1 : ℕ) : ℂ) ^ 1 / (2 : ℂ) ^ ((m + 1 : ℤ) - 2)) = -16 / 3 := by
    have hterm_eq : ∀ m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) *
          ((m + 1 : ℕ) : ℂ) ^ 1 / (2 : ℂ) ^ ((m + 1 : ℤ) - 2) =
        4 * ((-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) *
          ((m + 1 : ℕ) : ℂ) ^ 1 / (2 : ℂ) ^ (m + 1)) := fun m ↦ by
      rw [zpow_sub₀ (two_ne_zero : (2 : ℂ) ≠ 0), show ((m + 1 : ℤ)) = ((m + 1 : ℕ) : ℤ) by omega,
        zpow_natCast, show (2 : ℂ) ^ (2 : ℤ) = 4 by norm_num, div_div_eq_mul_div]; ring
    simp_rw [hterm_eq, tsum_mul_left, hser_val]; norm_num
  exact ⟨hprim, htend, hrhs_val, by norm_num⟩

/-- Concrete $3$-adic counterexample on $\mathbb{Q}_3$ at $p = 3$, $d = 3$,
`quadCharModThree ℚ_[3]`, $q = 4$, and $n = 1$: the infinite series diverges in $\mathbb{Q}_3$,
while $\sum_{x=1}^{3^m - 1} (-1)^x \chi(x) x / 4^x \to -120 / 169 \neq 0$. -/
theorem printed_cor25_padic_counterexample :
    let χ := quadCharModThree ℚ_[3]
    ‖(4 : ℚ_[3]) - 1‖ < 1 ∧ χ.IsPrimitive ∧
      ¬ Summable (fun m : ℕ ↦ (-1 : ℚ_[3]) ^ (m + 1) * χ (m + 1 : ℕ) *
          ((m + 1 : ℕ) : ℚ_[3]) ^ 1 / (4 : ℚ_[3]) ^ ((m + 1 : ℤ) - 2)) ∧
      Tendsto (fun m : ℕ ↦ ∑ x ∈ Finset.Ico 1 (3 ^ m),
          (-1 : ℚ_[3]) ^ x * χ (x : ℕ) * (x : ℚ_[3]) ^ 1 / (4 : ℚ_[3]) ^ x)
        atTop (𝓝 (-120 / 169 : ℚ_[3])) ∧
      (-120 / 169 : ℚ_[3]) ≠ 0 := by
  intro χ
  have hq := norm_four_sub_one_three
  have hnot_sum := not_summable_printed_cor25_padic (p := 3) (d := 3) (by decide) χ hq 1 2
  have htend := tendsto_dirichlet_eulerian_partialSum_padic_printed (p := 3) (by decide) χ
    (r := 1) dvd_rfl hq (n := 1) (Or.inl zero_lt_one)
  rw [show 2 * (-1 : ℚ_[3]) ^ 1 / (4 * (1 + 4) ^ (1 + 1)) * printedEulerianEval χ 4 1 =
      -120 / 169 by
    rw [printedEulerianEval_eq_sq_mul, eval_quadCharModThree_four_one]; norm_num] at htend
  exact ⟨hq, isPrimitive_quadCharModThree (by norm_num), hnot_sum, htend, by norm_num⟩

end ComplexAndCounterexamples

end Papers.arxiv_1207_1834

end
