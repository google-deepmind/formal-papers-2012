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

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import Papers.arxiv_1207_1834.DirichletLimits

/-!
# Weight-Zero $q$-Euler and $q$-Genocchi Polynomials and $3$-Adic Witnesses

This module formalizes the weight-zero $q$-Euler and $q$-Genocchi polynomials
$\widetilde{E}_{n,q}(x)$ and $\widetilde{G}_{n,q}(x)$ (Eqs. (18)–(19)),
their $q = 1$ specializations to classical Euler and Genocchi polynomials, the odd-$d$ distribution
corollaries expressing $\mathcal{A}_{n,\chi}(-q)$ in terms of weight-zero $q$-Euler and
$q$-Genocchi polynomials (Corollary 2.6), and joint non-vacuity witnesses on $\mathbb{Q}_3$ and
$\mathbb{C}_3$ from Section 2 of Serkan Araci, Mehmet Acikgoz, and Deyao Gao, *On the Dirichlet's
type of Eulerian polynomials* (`arXiv:1207.1834v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1207_1834.weightZeroQEuler`,
  `Papers.arxiv_1207_1834.weightZeroQEuler_def`,
  `Papers.arxiv_1207_1834.weightZeroQEuler_zero`: weight-zero $q$-Euler polynomial evaluations
  $\widetilde{E}_{n,q}(x) = I_{-q}((x + y)^n)$ for odd $p \neq 2$ and $\|q - 1\| < 1$.
* `Papers.arxiv_1207_1834.weightZeroQGenocchi`,
  `Papers.arxiv_1207_1834.weightZeroQGenocchi_def`,
  `Papers.arxiv_1207_1834.weightZeroQGenocchi_zero`,
  `Papers.arxiv_1207_1834.weightZeroQGenocchi_succ`,
  `Papers.arxiv_1207_1834.tendsto_weightZeroQGenocchi_div`: weight-zero $q$-Genocchi polynomial
  evaluations $\widetilde{G}_{n,q}(x)$ and their $p$-adic $q$-limit representation.
* `Papers.arxiv_1207_1834.weightZeroQEuler_one_eq_euler`,
  `Papers.arxiv_1207_1834.weightZeroQGenocchi_one_eq_genocchi`: specialization at $q = 1$ to
  `Polynomial.euler n` and `Polynomial.genocchi n`.
* `Papers.arxiv_1207_1834.eulerianEval_eq_sum_weightZeroQEuler`,
  `Papers.arxiv_1207_1834.eulerianEval_eq_sum_weightZeroQGenocchi`: expansion of
  $\frac{(-1)^n}{(1+q)^n}\mathcal{A}_{n,\chi}(-q)$ in terms of weight-zero $q$-Euler and
  $q$-Genocchi polynomials for any odd modulus $d$ (Corollary 2.6).
* `Papers.arxiv_1207_1834.dirichlet_eulerian_witness_padic_three`,
  `Papers.arxiv_1207_1834.dirichlet_eulerian_witness_padicComplex_three`: joint non-vacuity
  witnesses on $\mathbb{Q}_3$ and $\mathbb{C}_3$ at $p = d = 3$, $q = 4$, and $n \in \{0, 1\}$.

## Source correspondence

* `main.tex` (`arXiv:1207.1834v1`):
  - Section 2, Eq. (18) (`main.tex:654–658`): `weightZeroQGenocchi`,
    `tendsto_weightZeroQGenocchi_div`, `weightZeroQGenocchi_one_eq_genocchi`.
  - Section 2, Eq. (19) (`main.tex:661–668`): `weightZeroQEuler`,
    `weightZeroQEuler_one_eq_euler`.
  - Section 2, Corollary 2.6 (`main.tex:670–693`): `eulerianEval_eq_sum_weightZeroQGenocchi`,
    `eulerianEval_eq_sum_weightZeroQEuler`.
-/

public section

namespace Papers.arxiv_1207_1834

open Filter
open scoped Polynomial Topology

private lemma one_add_ne_zero_of_lt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1) :
    1 + u ≠ 0 := by
  simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hu 1

private lemma qInt_neg_odd_eq_div {A : Type*} [Field A] {u : A} (hu : 1 + u ≠ 0) {m : ℕ}
    (hm : Odd m) : QAnalogue.qInt (-u) m = (1 + u ^ m) / (1 + u) := by
  have h := QAnalogue.one_sub_mul_qInt (-u) m
  rw [sub_neg_eq_add, hm.neg_pow, sub_neg_eq_add] at h
  exact (eq_div_iff hu).mpr (by rw [mul_comm, h])

private lemma inv_qInt_neg_odd_eq_div {A : Type*} [Field A] {u : A} (hu : 1 + u ≠ 0) {m : ℕ}
    (hm : Odd m) : (QAnalogue.qInt (-u) m)⁻¹ = (1 + u) / (1 + u ^ m) := by
  rw [qInt_neg_odd_eq_div hu hm, inv_div]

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

/-! ### 1. Weight-zero $q$-Euler and $q$-Genocchi polynomials -/

section WeightZeroQEulerGenocchi

open PadicInt

private lemma genocchi_succ_eq_mul_euler (n : ℕ) :
    Polynomial.genocchi (n + 1) = (n + 1 : ℚ[X]) * Polynomial.euler n := by
  set D : ℚ[X] := Polynomial.genocchi (n + 1) - (n + 1 : ℚ[X]) * Polynomial.euler n
  have hcomp : D.comp (Polynomial.X + 1) + D = 0 := by
    dsimp only [D]
    have hg := Polynomial.genocchi_comp_X_add_one_add (n + 1)
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hg
    have he := congrArg ((n + 1 : ℚ[X]) * ·) (Polynomial.euler_comp_X_add_one_add n)
    rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.natCast_comp,
      Polynomial.one_comp]
    linear_combination hg - he
  suffices hD : D = 0 from sub_eq_zero.mp hD
  apply Polynomial.funext
  intro x
  let g : C(ℤ_[3], ℚ_[3]) :=
    ⟨fun y : ℤ_[3] ↦ Polynomial.aeval (algebraMap ℚ ℚ_[3] x + (y : ℚ_[3])) D, by fun_prop⟩
  have hshift := fermionicIntegral_shift_add (p := 3) (K := ℚ_[3]) (E := ℚ_[3]) (by decide) g
  have hsum0 : g.comp ⟨fun y ↦ y + 1, by fun_prop⟩ + g = 0 := by
    ext y
    simp only [g, ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.zero_apply, PadicInt.coe_add, PadicInt.coe_one]
    simpa only [map_add, Polynomial.aeval_comp, map_one, Polynomial.aeval_X, map_zero, add_assoc]
      using congrArg (Polynomial.aeval (algebraMap ℚ ℚ_[3] x + (y : ℚ_[3]))) hcomp
  rw [show fermionicIntegral 3 (K := ℚ_[3]) (E := ℚ_[3]) (by decide)
        (g.comp ⟨fun y ↦ y + 1, by fun_prop⟩) +
      fermionicIntegral 3 (K := ℚ_[3]) (E := ℚ_[3]) (by decide) g = 0 by
        rw [← map_add, hsum0, map_zero],
    show g 0 = algebraMap ℚ ℚ_[3] (D.eval x) by
      simp only [g, ContinuousMap.coe_mk, PadicInt.coe_zero, add_zero,
        Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval],
    smul_eq_mul] at hshift
  have hzero_padic : algebraMap ℚ ℚ_[3] (D.eval x) = 0 :=
    mul_left_cancel₀ (by norm_num : (2 : ℚ_[3]) ≠ 0)
      (by rw [mul_zero]; linear_combination -hshift)
  simpa only [Polynomial.eval_zero] using (algebraMap ℚ ℚ_[3]).injective
    (hzero_padic.trans (map_zero _).symm)

/-- Weight-zero $q$-Euler polynomial evaluation $\widetilde{E}_{n, q}(x) = I_{-q}((x + y)^n)$ for
odd $p \neq 2$ and $\|q - 1\| < 1$. -/
noncomputable def weightZeroQEuler (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (n : ℕ) (x : K) : K :=
  fermionicQIntegral p hp2 q hq
    ⟨fun y : ℤ_[p] ↦ (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n, by fun_prop⟩

/-- Weight-zero $q$-Genocchi polynomial evaluation $\widetilde{G}_{n, q}(x) \in K$, defined by
$\widetilde{G}_{0, q}(x) = 0$ and $\widetilde{G}_{n+1, q}(x) = (n + 1) \widetilde{E}_{n, q}(x)$. -/
noncomputable def weightZeroQGenocchi (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) : ℕ → K → K
  | 0, _ => 0
  | n + 1, x => ((n + 1 : ℕ) : K) * weightZeroQEuler p hp2 q hq n x

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Definitional unfolding of `weightZeroQEuler`. -/
theorem weightZeroQEuler_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) (x : K) :
    weightZeroQEuler p hp2 q hq n x = fermionicQIntegral p hp2 q hq
      ⟨fun y : ℤ_[p] ↦ (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n, by fun_prop⟩ := by
  unfold weightZeroQEuler; rfl

/-- At degree $0$, $\widetilde{E}_{0, q}(x) = 1$. -/
@[simp, grind =]
theorem weightZeroQEuler_zero (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) :
    weightZeroQEuler p hp2 q hq 0 x = 1 := by
  rw [weightZeroQEuler_def, show (⟨fun y : ℤ_[p] ↦ (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ 0,
      by fun_prop⟩ : C(ℤ_[p], K)) = ContinuousMap.const ℤ_[p] 1 by ext y; simp,
    fermionicQIntegral_const]

/-- Structural unfolding of `weightZeroQGenocchi`. -/
theorem weightZeroQGenocchi_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) (x : K) :
    weightZeroQGenocchi p hp2 q hq n x = match n with
      | 0 => 0
      | m + 1 => ((m + 1 : ℕ) : K) * weightZeroQEuler p hp2 q hq m x := by
  cases n <;> unfold weightZeroQGenocchi <;> rfl

/-- At degree $0$, $\widetilde{G}_{0, q}(x) = 0$. -/
@[simp, grind =]
theorem weightZeroQGenocchi_zero (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) :
    weightZeroQGenocchi p hp2 q hq 0 x = 0 := by
  unfold weightZeroQGenocchi; rfl

/-- Step identity $\widetilde{G}_{n + 1, q}(x) = (n + 1) \widetilde{E}_{n, q}(x)$. -/
@[grind =]
theorem weightZeroQGenocchi_succ (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) (x : K) :
    weightZeroQGenocchi p hp2 q hq (n + 1) x =
      ((n + 1 : ℕ) : K) * weightZeroQEuler p hp2 q hq n x := by
  unfold weightZeroQGenocchi; rfl

/-- Limit characterization $([p^m]_{-q})^{-1} \sum_{y=0}^{p^m - 1} (-1)^y (x + y)^n q^y \to
\widetilde{G}_{n + 1, q}(x) / (n + 1)$ as $m \to \infty$. -/
theorem tendsto_weightZeroQGenocchi_div (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) (x : K) :
    Tendsto (fun m : ℕ ↦ (QAnalogue.qInt (-q) (p ^ m))⁻¹ * ∑ y ∈ Finset.range (p ^ m),
        (-1 : K) ^ y * (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n * q ^ y)
      atTop (𝓝 (weightZeroQGenocchi p hp2 q hq (n + 1) x / ((n + 1 : ℕ) : K))) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  rw [weightZeroQGenocchi_succ,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), weightZeroQEuler_def]
  refine (tendsto_fermionicQSum hp2 hq
    ⟨fun y : ℤ_[p] ↦ (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n, by fun_prop⟩).congr fun m ↦ ?_
  rw [fermionicQSum_def, smul_eq_mul, inv_qInt_neg_odd_eq_div (one_add_ne_zero_of_lt hp2 hq)
    (hp.out.odd_of_ne_two hp2).pow]
  refine congrArg (((1 + q) / (1 + q ^ (p ^ m))) * ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
  simp only [ContinuousMap.coe_mk, PadicInt.coe_natCast, smul_eq_mul]
  rw [neg_eq_neg_one_mul q, mul_pow]; ring

/-- Specialization of `weightZeroQEuler` at $q = 1$ recovers `Polynomial.euler n`. -/
theorem weightZeroQEuler_one_eq_euler (hp2 : p ≠ 2) [Algebra ℚ K] (n : ℕ) (x : K) :
    weightZeroQEuler p hp2 (1 : K) (by simp) n x = Polynomial.aeval x (Polynomial.euler n) := by
  rw [weightZeroQEuler_def, ← fermionicIntegral_def]
  exact fermionicIntegral_add_pow hp2 x n

/-- Specialization of `weightZeroQGenocchi` at $q = 1$ recovers `Polynomial.genocchi n` for all
$n \in \mathbb{N}$ (including $n = 0$). -/
theorem weightZeroQGenocchi_one_eq_genocchi (hp2 : p ≠ 2) [Algebra ℚ K] (n : ℕ) (x : K) :
    weightZeroQGenocchi p hp2 (1 : K) (by simp) n x =
      Polynomial.aeval x (Polynomial.genocchi n) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [weightZeroQGenocchi_succ, weightZeroQEuler_one_eq_euler,
      genocchi_succ_eq_mul_euler m, map_mul, map_add, map_natCast, map_one, Nat.cast_add,
      Nat.cast_one]

/-- Expansion of Dirichlet-type Eulerian evaluations in terms of weight-zero $q$-Euler polynomials
for any odd modulus $d \in \mathbb{N}$, $p \neq 2$, and $\|q - 1\| < 1$. -/
theorem eulerianEval_eq_sum_weightZeroQEuler (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {d : ℕ}
    (hd : Odd d) (χ : DirichletCharacter K d) (n : ℕ) :
    (-1 : K) ^ n / (1 + q) ^ n * eulerianEval χ q n =
      (d : K) ^ n / QAnalogue.qInt (-q⁻¹) d * ∑ a ∈ Finset.range d, (-1 : K) ^ a * χ a * (q⁻¹) ^ a *
        weightZeroQEuler p hp2 ((q⁻¹) ^ d)
          (Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one (norm_inv_sub_one_lt_one hq) d) n
          ((a : K) / (d : K)) := by
  rw [eulerianEval_distribution_odd hp2 hq hd χ n]
  simp only [weightZeroQEuler_def]

/-- Expansion of Dirichlet-type Eulerian evaluations in terms of weight-zero $q$-Genocchi
polynomials $\widetilde{G}_{n+1, (q^{-1})^d}(a / d)$ for any odd modulus $d \in \mathbb{N}$. -/
theorem eulerianEval_eq_sum_weightZeroQGenocchi (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {d : ℕ}
    (hd : Odd d) (χ : DirichletCharacter K d) (n : ℕ) :
    (-1 : K) ^ n / (1 + q) ^ n * eulerianEval χ q n =
      (d : K) ^ n / (((n + 1 : ℕ) : K) * QAnalogue.qInt (-q⁻¹) d) *
        ∑ a ∈ Finset.range d, (-1 : K) ^ a * χ a * (q⁻¹) ^ a *
          weightZeroQGenocchi p hp2 ((q⁻¹) ^ d)
            (Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one (norm_inv_sub_one_lt_one hq) d)
            (n + 1) ((a : K) / (d : K)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [eulerianEval_eq_sum_weightZeroQEuler hp2 hq hd χ n]
  simp_rw [weightZeroQGenocchi_succ]
  set S : K := ∑ a ∈ Finset.range d, (-1 : K) ^ a * χ a * (q⁻¹) ^ a *
    weightZeroQEuler p hp2 ((q⁻¹) ^ d)
      (Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one (norm_inv_sub_one_lt_one hq) d) n
      ((a : K) / (d : K))
  rw [show ∑ a ∈ Finset.range d, (-1 : K) ^ a * χ a * (q⁻¹) ^ a *
        (((n + 1 : ℕ) : K) * weightZeroQEuler p hp2 ((q⁻¹) ^ d)
          (Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one (norm_inv_sub_one_lt_one hq) d) n
          ((a : K) / (d : K))) =
      ((n + 1 : ℕ) : K) * S by
        dsimp only [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show (d : K) ^ n / (((n + 1 : ℕ) : K) * QAnalogue.qInt (-q⁻¹) d) * (((n + 1 : ℕ) : K) * S) =
      ((d : K) ^ n / QAnalogue.qInt (-q⁻¹) d * S) *
        (((n + 1 : ℕ) : K)⁻¹ * ((n + 1 : ℕ) : K)) by
        simp only [div_eq_mul_inv, _root_.mul_inv]; ring,
    inv_mul_cancel₀ hn1, mul_one]

end WeightZeroQEulerGenocchi

/-! ### 2. Explicit $3$-adic witnesses on $\mathbb{Q}_3$ and $\mathbb{C}_3$ -/

section PadicThreeWitnesses

open PadicInt

/-- Joint non-vacuity witness on $\mathbb{Q}_3$ at $p = 3$, $d = 3$, `quadCharModThree ℚ_[3]`, and
$q = 4$ ($\|4 - 1\|_3 < 1$) at $n = 0$ and $n = 1$. -/
theorem dirichlet_eulerian_witness_padic_three :
    let χ := quadCharModThree ℚ_[3]
    have hd : (3 : ℕ) ∣ 3 ^ 1 := dvd_rfl
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      χ.IsPrimitive ∧ eulerianEval χ 4 0 = -5 / 13 ∧ printedEulerianEval χ 4 0 = -80 / 13 ∧
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
        ⟨fun x : ℤ_[3] ↦ padicContinuousMap χ hd x * (x : ℚ_[3]) ^ 0, by fun_prop⟩ = -5 / 13 ∧
      eulerianEval χ 4 1 = 375 / 169 ∧ printedEulerianEval χ 4 1 = 6000 / 169 ∧
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
        ⟨fun x : ℤ_[3] ↦ padicContinuousMap χ hd x * (x : ℚ_[3]) ^ 1, by fun_prop⟩ = -75 / 169 := by
  intro χ hd
  have hq := norm_four_sub_one_three
  have he0 : eulerianEval χ 4 0 = -5 / 13 := eval_quadCharModThree_four_zero
  have he1 : eulerianEval χ 4 1 = 375 / 169 := eval_quadCharModThree_four_one
  have hi0 := fermionicQIntegral_inv_dirichlet_pow (p := 3) (by decide) χ hd hq 0
  have hi1 := fermionicQIntegral_inv_dirichlet_pow (p := 3) (by decide) χ hd hq 1
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hi0 hi1
  refine ⟨hq, isPrimitive_quadCharModThree (by norm_num), he0,
    by rw [printedEulerianEval_eq_sq_mul, he0]; norm_num,
    by rw [hi0, he0]; norm_num,
    he1, by rw [printedEulerianEval_eq_sq_mul, he1]; norm_num,
    by rw [hi1, he1]; norm_num⟩

/-- Joint non-vacuity witness on $\mathbb{C}_3$ at $p = 3$, $d = 3$, `quadCharModThree ℂ_[3]`, and
$q = 4$ ($\|4 - 1\|_3 < 1$) at $n = 0$ and $n = 1$. -/
theorem dirichlet_eulerian_witness_padicComplex_three :
    let χ := quadCharModThree ℂ_[3]
    have hd : (3 : ℕ) ∣ 3 ^ 1 := dvd_rfl
    ∃ hq : ‖(4 : ℂ_[3]) - 1‖ < 1,
      χ.IsPrimitive ∧ eulerianEval χ 4 0 = -5 / 13 ∧ printedEulerianEval χ 4 0 = -80 / 13 ∧
      fermionicQIntegral 3 (by decide) (4 : ℂ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
        ⟨fun x : ℤ_[3] ↦ padicContinuousMap χ hd x * (algebraMap ℚ_[3] ℂ_[3] (x : ℚ_[3])) ^ 0,
          by fun_prop⟩ = -5 / 13 ∧
      eulerianEval χ 4 1 = 375 / 169 ∧ printedEulerianEval χ 4 1 = 6000 / 169 ∧
      fermionicQIntegral 3 (by decide) (4 : ℂ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
        ⟨fun x : ℤ_[3] ↦ padicContinuousMap χ hd x * (algebraMap ℚ_[3] ℂ_[3] (x : ℚ_[3])) ^ 1,
          by fun_prop⟩ = -75 / 169 := by
  intro χ hd
  have : CharZero ℂ_[3] := charZero_of_injective_algebraMap (algebraMap ℚ_[3] ℂ_[3]).injective
  have hq : ‖(4 : ℂ_[3]) - 1‖ < 1 := by
    rw [show (4 : ℂ_[3]) - 1 = ((3 : ℕ) : ℂ_[3]) by norm_num,
      TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3]) 3, Padic.norm_p]
    norm_num
  have he0 : eulerianEval χ 4 0 = -5 / 13 := eval_quadCharModThree_four_zero
  have he1 : eulerianEval χ 4 1 = 375 / 169 := eval_quadCharModThree_four_one
  refine ⟨hq, isPrimitive_quadCharModThree (by norm_num), he0,
    by rw [printedEulerianEval_eq_sq_mul, he0]; norm_num,
    by rw [fermionicQIntegral_inv_dirichlet_pow (p := 3) (by decide) χ hd hq 0, he0]; norm_num,
    he1, by rw [printedEulerianEval_eq_sq_mul, he1]; norm_num,
    by rw [fermionicQIntegral_inv_dirichlet_pow (p := 3) (by decide) χ hd hq 1, he1]; norm_num⟩

end PadicThreeWitnesses

end Papers.arxiv_1207_1834

end
