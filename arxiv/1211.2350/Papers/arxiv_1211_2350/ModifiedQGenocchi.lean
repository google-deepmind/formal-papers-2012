module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Ayhan Esi, "A
   note on the q-Dedekind-type Daehee-Changhee sums with weight alpha arising from modified
   q-Genocchi polynomials with weight alpha", arXiv:1211.2350, https://arxiv.org/abs/1211.2350.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import Papers.arxiv_1211_2350.WeightedDistribution

/-!
# Modified $q$-Genocchi Polynomials with Weight $\alpha$ and Classical Genocchi Limit

This module formalizes Section 1 (definitions and the $q \to 1$ classical limit) of Serkan Araci,
Mehmet Acikgoz, and Ayhan Esi, *"A note on the $q$-Dedekind-type Daehee-Changhee sums with weight
$\alpha$ arising from modified $q$-Genocchi polynomials with weight $\alpha$"*,
`arXiv:1211.2350v1`, under standard Lean axioms.

Over an odd prime $p \ne 2$, a complete ultrametric normed field extension $K / \mathbb{Q}_p$
(covering $\mathbb{Q}_p$ and $\mathbb{C}_p$), $q \in K$ with $\lVert q - 1 \rVert < 1$, and integer
weights $\alpha, \beta \in \mathbb{Z}$, we develop:
1. Kim's fermionic $p$-adic $q$-integral definitions and low-degree evaluations of
   $\widetilde{G}_{n, q}^{(\alpha, \beta)}(x)$, $\widetilde{G}_{n, q}^{(\alpha, \beta)}$,
   $\widetilde{G}_{n, q}^{(\alpha)}(x)$, and $\widetilde{G}_{n, q}^{(\alpha)}$.
2. The polynomial bridge $G_{n + 1}(X) = (n + 1) E_n(X)$, specialization
   $\widetilde{G}_{n, 1}^{(\alpha)}(x) = G_n(x)$, exponential generating series identity, uniform
   $1$-Lipschitz bound $\lVert \widetilde{G}_{n, q}^{(\alpha)}(x) - G_n(x) \rVert \le
   \lVert q - 1 \rVert$, and topological convergence $\lim_{q \to 1}
   \widetilde{G}_{n, q}^{(\alpha)}(x) = G_n(x)$.

## Main declarations

* `Papers.arxiv_1211_2350.genocchi_succ_eq_mul_euler`: classical identity
  $G_{n + 1}(X) = (n + 1) E_n(X)$ in $\mathbb{Q}[X]$.
* `Papers.arxiv_1211_2350.modifiedQGenocchiTwoWeightPoly`,
  `Papers.arxiv_1211_2350.modifiedQGenocchiTwoWeightNumber`,
  `Papers.arxiv_1211_2350.modifiedQGenocchiPoly`,
  `Papers.arxiv_1211_2350.modifiedQGenocchiNumber`: modified $q$-Genocchi polynomials and numbers
  with weight $(\alpha, \beta)$ and weight $\alpha$.
* `Papers.arxiv_1211_2350.modifiedQGenocchiPoly_one_q`,
  `Papers.arxiv_1211_2350.modifiedQGenocchiNumber_one_q`,
  `Papers.arxiv_1211_2350.norm_modifiedQGenocchiPoly_sub_genocchi_le`,
  `Papers.arxiv_1211_2350.tendsto_modifiedQGenocchiPoly_one`: classical Genocchi limit as
  $q \to 1$.

## Source correspondence

Coverage of `main.tex` (`arXiv:1211.2350v1`, Section 1, lines
74-220):
- Kim's $q$-Haar distribution (`lines 155-170`): `PadicInt.clopenBallIndicator` and
  `PadicInt.fermionicQIntegral_clopenBallIndicator` (from
  `PaperLib.NumberTheory.Padics.TeichmullerQBracket`).
- Eq. (1.1) (`lines 172-204`): `modifiedQGenocchiTwoWeightPoly`,
  `modifiedQGenocchiTwoWeightPoly_succ_div`, `modifiedQGenocchiTwoWeightNumber`,
  `modifiedQGenocchiTwoWeightNumber_succ_div`.
- Limit $q \to 1$ (`lines 189-200`): `genocchi_succ_eq_mul_euler`, `modifiedQGenocchiPoly_one_q`,
  `modifiedQGenocchiNumber_one_q`, `exp_add_one_mul_modifiedQGenocchiPoly_one_q_series`,
  `norm_modifiedQGenocchiPoly_sub_genocchi_le`, `tendsto_modifiedQGenocchiPoly_one`,
  `tendsto_modifiedQGenocchiNumber_one`.
- Eq. (1.2) (`lines 205-218`): `modifiedQGenocchiPoly`,
  `modifiedQGenocchiPoly_succ`, `modifiedQGenocchiPoly_succ_div`, `modifiedQGenocchiNumber`,
  `modifiedQGenocchiPoly_one`, `modifiedQGenocchiNumber_one`, `modifiedQGenocchiNumber_two`.
-/

@[expose] public section

namespace Papers.arxiv_1211_2350

open Filter Topology
open PadicInt
open scoped Polynomial

/-! ### Auxiliary Genocchi-Euler polynomial bridge -/

/-- Classical identity $G_{n + 1}(X) = (n + 1) E_n(X)$ in $\mathbb{Q}[X]$. -/
theorem genocchi_succ_eq_mul_euler (n : ℕ) :
    Polynomial.genocchi (n + 1) = ((n + 1 : ℕ) : ℚ[X]) * Polynomial.euler n := by
  have heval0 : ∀ k : ℕ, ((k + 1 : ℕ) : ℚ) * (Polynomial.euler k).eval 0 =
      genocchiNumber (k + 1) := fun k ↦ by
    have hz := Polynomial.aeval_euler_zero (R := ℚ) k
    rw [Polynomial.coe_aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply] at hz
    rw [hz, genocchiNumber_eq_mul_bernoulli]
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hk1]; ring
  apply Polynomial.funext; intro x
  rw [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_genocchi,
    Finset.sum_range_succ' _ (n + 1), genocchiNumber_zero, mul_zero, zero_mul, add_zero]
  have heuler : (Polynomial.euler n).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (Polynomial.euler k).eval 0 * x ^ (n - k) := by
    simpa only [zero_add, Polynomial.coe_aeval_eq_eval] using
      Polynomial.aeval_euler_add (R := ℚ) n 0 x
  rw [heuler, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hch : ((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ) =
      ((n + 1).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [Nat.succ_sub_succ_eq_sub, ← heval0 k]
  linear_combination ((Polynomial.euler k).eval 0 * x ^ (n - k)) * hch.symm

/-! ### 1. Modified $q$-Genocchi polynomials and numbers with weights $(\alpha, \beta)$ and
$\alpha$ -/

section Definitions

/-- **Modified $q$-Genocchi polynomial with weight $(\alpha, \beta)$**,
$\widetilde{G}_{n, q}^{(\alpha, \beta)}(x)$, over a complete ultrametric normed field extension
$K / \mathbb{Q}_p$ ($p \ne 2$, $\lVert q - 1 \rVert < 1$, $\alpha, \beta \in \mathbb{Z}$). -/
noncomputable def modifiedQGenocchiTwoWeightPoly (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α β : ℤ) : ℕ → ℤ_[p] → K
  | 0, _ => 0
  | n + 1, x =>
    ((n + 1 : ℕ) : K) *
      fermionicQIntegral p hp2 (q ^ β) (norm_zpow_sub_one_lt_one hq β)
        (padicQPow p (q ^ (-β)) (norm_zpow_sub_one_lt_one hq (-β)) *
          ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
            ⟨fun ξ ↦ x + ξ, by fun_prop⟩) ^ n)

/-- **Modified $q$-Genocchi number with weight $(\alpha, \beta)$**,
$\widetilde{G}_{n, q}^{(\alpha, \beta)} = \widetilde{G}_{n, q}^{(\alpha, \beta)}(0)$. -/
noncomputable def modifiedQGenocchiTwoWeightNumber (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α β : ℤ) (n : ℕ) : K :=
  modifiedQGenocchiTwoWeightPoly p hp2 q hq α β n 0

/-- **Modified $q$-Genocchi polynomial with weight $\alpha$**, defined by specializing $\beta = 1$:
$\widetilde{G}_{n, q}^{(\alpha)}(x) = \widetilde{G}_{n, q}^{(\alpha, 1)}(x)$. -/
noncomputable def modifiedQGenocchiPoly (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (n : ℕ) (x : ℤ_[p]) : K :=
  modifiedQGenocchiTwoWeightPoly p hp2 q hq α 1 n x

/-- **Modified $q$-Genocchi number with weight $\alpha$**,
$\widetilde{G}_{n, q}^{(\alpha)} = \widetilde{G}_{n, q}^{(\alpha)}(0)$. -/
noncomputable def modifiedQGenocchiNumber (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (n : ℕ) : K :=
  modifiedQGenocchiPoly p hp2 q hq α n 0

end Definitions

section BasicAPI
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Structural unfolding of `modifiedQGenocchiTwoWeightPoly`. -/
theorem modifiedQGenocchiTwoWeightPoly_def (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiTwoWeightPoly p hp2 q hq α β n x =
      match n with
      | 0 => 0
      | m + 1 => ((m + 1 : ℕ) : K) *
          fermionicQIntegral p hp2 (q ^ β) (norm_zpow_sub_one_lt_one hq β)
            (padicQPow p (q ^ (-β)) (norm_zpow_sub_one_lt_one hq (-β)) *
              ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
                ⟨fun ξ ↦ x + ξ, by fun_prop⟩) ^ m) := by cases n <;> rfl

@[simp, grind =] theorem modifiedQGenocchiTwoWeightPoly_zero (hp2 : p ≠ 2) (q : K)
    (hq : ‖q - 1‖ < 1) (α β : ℤ) (x : ℤ_[p]) :
    modifiedQGenocchiTwoWeightPoly p hp2 q hq α β 0 x = 0 := rfl

/-- Integral formula for `modifiedQGenocchiTwoWeightPoly` at index `n + 1`. -/
theorem modifiedQGenocchiTwoWeightPoly_succ (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiTwoWeightPoly p hp2 q hq α β (n + 1) x =
      ((n + 1 : ℕ) : K) *
        fermionicQIntegral p hp2 (q ^ β) (norm_zpow_sub_one_lt_one hq β)
          (padicQPow p (q ^ (-β)) (norm_zpow_sub_one_lt_one hq (-β)) *
            ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
              ⟨fun ξ ↦ x + ξ, by fun_prop⟩) ^ n) := rfl

/-- Rational $q$-power representation of $\widetilde{G}_{n + 1, q}^{(\alpha, \beta)}(x)$ when
$q^\alpha \ne 1$. -/
theorem modifiedQGenocchiTwoWeightPoly_succ_div (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {α : ℤ} (hqα : q ^ α ≠ 1) (β : ℤ) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiTwoWeightPoly p hp2 q hq α β (n + 1) x =
      ((n + 1 : ℕ) : K) *
        fermionicQIntegral p hp2 (q ^ β) (norm_zpow_sub_one_lt_one hq β)
          ⟨fun ξ ↦ padicQPow p (q ^ (-β)) (norm_zpow_sub_one_lt_one hq (-β)) ξ *
              ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) (x + ξ)) /
                (1 - q ^ α)) ^ n, by fun_prop⟩ := by
  rw [modifiedQGenocchiTwoWeightPoly_succ]; congr 2; ext ξ
  simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, padicQBracket_eq_div_of_ne_one (norm_zpow_sub_one_lt_one hq α) hqα]

/-- Exact evaluation $\widetilde{G}_{1, q}^{(\alpha, \beta)}(x) = \frac{1 + q^\beta}{2}$. -/
@[simp, grind =] theorem modifiedQGenocchiTwoWeightPoly_one (hp2 : p ≠ 2) (q : K)
    (hq : ‖q - 1‖ < 1) (α β : ℤ) (x : ℤ_[p]) :
    modifiedQGenocchiTwoWeightPoly p hp2 q hq α β 1 x = (1 + q ^ β) / 2 := by
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  rw [modifiedQGenocchiTwoWeightPoly_succ, Nat.zero_add, Nat.cast_one, one_mul, pow_zero, mul_one,
    fermionicQIntegral_padicQPow, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero, one_add_one_eq_two]

/-- Definitional unfolding of `modifiedQGenocchiTwoWeightNumber`. -/
theorem modifiedQGenocchiTwoWeightNumber_def (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (n : ℕ) :
    modifiedQGenocchiTwoWeightNumber p hp2 q hq α β n =
      modifiedQGenocchiTwoWeightPoly p hp2 q hq α β n 0 := rfl

@[simp, grind =] theorem modifiedQGenocchiTwoWeightNumber_zero (hp2 : p ≠ 2) (q : K)
    (hq : ‖q - 1‖ < 1) (α β : ℤ) : modifiedQGenocchiTwoWeightNumber p hp2 q hq α β 0 = 0 := rfl

/-- Integral formula for `modifiedQGenocchiTwoWeightNumber` at index `n + 1`. -/
theorem modifiedQGenocchiTwoWeightNumber_succ (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (n : ℕ) :
    modifiedQGenocchiTwoWeightNumber p hp2 q hq α β (n + 1) =
      ((n + 1 : ℕ) : K) *
        fermionicQIntegral p hp2 (q ^ β) (norm_zpow_sub_one_lt_one hq β)
          (padicQPow p (q ^ (-β)) (norm_zpow_sub_one_lt_one hq (-β)) *
            (padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)) ^ n) := by
  rw [modifiedQGenocchiTwoWeightNumber_def, modifiedQGenocchiTwoWeightPoly_succ]; congr 2; ext ξ
  simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, zero_add]

/-- Rational $q$-power representation of $\widetilde{G}_{n + 1, q}^{(\alpha, \beta)}$ when
$q^\alpha \ne 1$. -/
theorem modifiedQGenocchiTwoWeightNumber_succ_div (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {α : ℤ} (hqα : q ^ α ≠ 1) (β : ℤ) (n : ℕ) :
    modifiedQGenocchiTwoWeightNumber p hp2 q hq α β (n + 1) =
      ((n + 1 : ℕ) : K) *
        fermionicQIntegral p hp2 (q ^ β) (norm_zpow_sub_one_lt_one hq β)
          ⟨fun ξ ↦ padicQPow p (q ^ (-β)) (norm_zpow_sub_one_lt_one hq (-β)) ξ *
              ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) ξ) / (1 - q ^ α)) ^ n,
            by fun_prop⟩ := by
  rw [modifiedQGenocchiTwoWeightNumber_def, modifiedQGenocchiTwoWeightPoly_succ_div hp2 hq hqα]
  congr 2; ext ξ; simp only [ContinuousMap.coe_mk, zero_add]

@[simp, grind =] theorem modifiedQGenocchiTwoWeightNumber_one (hp2 : p ≠ 2) (q : K)
    (hq : ‖q - 1‖ < 1) (α β : ℤ) :
    modifiedQGenocchiTwoWeightNumber p hp2 q hq α β 1 = (1 + q ^ β) / 2 :=
  modifiedQGenocchiTwoWeightPoly_one hp2 q hq α β 0

/-- Definitional unfolding of `modifiedQGenocchiPoly` at $\beta = 1$. -/
theorem modifiedQGenocchiPoly_def (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α : ℤ) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α n x =
      modifiedQGenocchiTwoWeightPoly p hp2 q hq α 1 n x := rfl

/-- Relation $\widetilde{G}_{n, q}^{(\alpha)}(x) = \widetilde{G}_{n, q}^{(\alpha, 1)}(x)$. -/
theorem modifiedQGenocchiPoly_eq_twoWeight (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α : ℤ) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α n x =
      modifiedQGenocchiTwoWeightPoly p hp2 q hq α 1 n x := rfl

@[simp, grind =] theorem modifiedQGenocchiPoly_zero (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α : ℤ) (x : ℤ_[p]) : modifiedQGenocchiPoly p hp2 q hq α 0 x = 0 := rfl

/-- Direct Kim $q$-integral representation $\widetilde{G}_{n + 1, q}^{(\alpha)}(x) = (n + 1)
\int_{\mathbb{Z}_p} q^{-\xi} [x + \xi]_{q^\alpha}^n \, \mathrm{d}\mu_{-q}(\xi)$. -/
theorem modifiedQGenocchiPoly_succ (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α : ℤ) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α (n + 1) x =
      ((n + 1 : ℕ) : K) *
        fermionicQIntegral p hp2 q hq
          (padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) *
            ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
              ⟨fun ξ ↦ x + ξ, by fun_prop⟩) ^ n) := by
  rw [modifiedQGenocchiPoly_def, modifiedQGenocchiTwoWeightPoly_succ]; congr 1
  exact fermionicQIntegral_congr_base hp2 _ hq (zpow_one q)
    (congrArg (· * _) (padicQPow_congr_base _ (norm_inv_sub_one_lt_one hq) (zpow_neg_one q)))

/-- Rational $q$-power integral representation of $\widetilde{G}_{n + 1, q}^{(\alpha)}(x)$ when
$q^\alpha \ne 1$. -/
theorem modifiedQGenocchiPoly_succ_div (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {α : ℤ} (hqα : q ^ α ≠ 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α (n + 1) x =
      ((n + 1 : ℕ) : K) *
        fermionicQIntegral p hp2 q hq
          ⟨fun ξ ↦ padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) ξ *
              ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) (x + ξ)) /
                (1 - q ^ α)) ^ n, by fun_prop⟩ := by
  rw [modifiedQGenocchiPoly_succ]; congr 2; ext ξ
  simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, padicQBracket_eq_div_of_ne_one (norm_zpow_sub_one_lt_one hq α) hqα]

/-- Exact evaluation $\widetilde{G}_{1, q}^{(\alpha)}(x) = \frac{1 + q}{2}$. -/
@[simp, grind =] theorem modifiedQGenocchiPoly_one (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α : ℤ) (x : ℤ_[p]) : modifiedQGenocchiPoly p hp2 q hq α 1 x = (1 + q) / 2 := by
  rw [modifiedQGenocchiPoly_def, modifiedQGenocchiTwoWeightPoly_one, zpow_one]

/-- Definitional unfolding of `modifiedQGenocchiNumber`. -/
theorem modifiedQGenocchiNumber_def (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (n : ℕ) :
    modifiedQGenocchiNumber p hp2 q hq α n = modifiedQGenocchiPoly p hp2 q hq α n 0 := rfl

/-- Relation $\widetilde{G}_{n, q}^{(\alpha)} = \widetilde{G}_{n, q}^{(\alpha, 1)}$. -/
theorem modifiedQGenocchiNumber_eq_twoWeight (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α : ℤ) (n : ℕ) :
    modifiedQGenocchiNumber p hp2 q hq α n =
      modifiedQGenocchiTwoWeightNumber p hp2 q hq α 1 n := rfl

@[simp, grind =] theorem modifiedQGenocchiNumber_zero (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α : ℤ) : modifiedQGenocchiNumber p hp2 q hq α 0 = 0 := rfl

/-- Direct Kim $q$-integral representation $\widetilde{G}_{n + 1, q}^{(\alpha)} = (n + 1)
\int_{\mathbb{Z}_p} q^{-\xi} [\xi]_{q^\alpha}^n \, \mathrm{d}\mu_{-q}(\xi)$. -/
theorem modifiedQGenocchiNumber_succ (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (n : ℕ) :
    modifiedQGenocchiNumber p hp2 q hq α (n + 1) =
      ((n + 1 : ℕ) : K) *
        fermionicQIntegral p hp2 q hq
          (padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) *
            (padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)) ^ n) := by
  rw [modifiedQGenocchiNumber_def, modifiedQGenocchiPoly_succ]; congr 2; ext ξ
  simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, zero_add]

/-- Rational $q$-power integral representation of $\widetilde{G}_{n + 1, q}^{(\alpha)}$ when
$q^\alpha \ne 1$. -/
theorem modifiedQGenocchiNumber_succ_div (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {α : ℤ} (hqα : q ^ α ≠ 1) (n : ℕ) :
    modifiedQGenocchiNumber p hp2 q hq α (n + 1) =
      ((n + 1 : ℕ) : K) *
        fermionicQIntegral p hp2 q hq
          ⟨fun ξ ↦ padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) ξ *
              ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) ξ) / (1 - q ^ α)) ^ n,
            by fun_prop⟩ := by
  rw [modifiedQGenocchiNumber_def, modifiedQGenocchiPoly_succ_div hp2 hq hqα]
  congr 2; ext ξ; simp only [ContinuousMap.coe_mk, zero_add]

/-- Exact evaluation $\widetilde{G}_{1, q}^{(\alpha)} = \frac{1 + q}{2}$. -/
@[simp, grind =] theorem modifiedQGenocchiNumber_one (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α : ℤ) : modifiedQGenocchiNumber p hp2 q hq α 1 = (1 + q) / 2 :=
  modifiedQGenocchiPoly_one hp2 q hq α 0

/-- Exact closed form $\widetilde{G}_{2, q}^{(\alpha)} = -\frac{1 + q}{1 + q^\alpha}$ valid for
every $q$ with $\lVert q - 1 \rVert < 1$ and every $\alpha \in \mathbb{Z}$. -/
@[simp, grind =] theorem modifiedQGenocchiNumber_two (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α : ℤ) : modifiedQGenocchiNumber p hp2 q hq α 2 = -(1 + q) / (1 + q ^ α) := by
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  have hden : 1 + q ^ α ≠ 0 := one_add_zpow_ne_zero hp2 hq α
  set f : C(ℤ_[p], K) := padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) *
    padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
  have hshift := fermionicQIntegral_shift_eq hp2 hq f
  have hcomp : q • (f.comp ⟨fun ξ ↦ ξ + 1, by fun_prop⟩) =
      padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) + (q ^ α) • f := by
    ext ξ
    simp only [f, ContinuousMap.smul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.mul_apply, ContinuousMap.add_apply, smul_eq_mul,
      padicQPow_add _ _ ξ 1, padicQPow_one_right, padicQBracket_succ]
    linear_combination padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) ξ *
      (1 + q ^ α * padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α) ξ) *
      mul_inv_cancel₀ hq0
  have hf0 : f 0 = 0 := by simp [f]
  have hpow_int : fermionicQIntegral p hp2 q hq (padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq)) =
      (1 + q) / 2 := by
    rw [fermionicQIntegral_padicQPow, mul_inv_cancel₀ hq0, one_add_one_eq_two]
  rw [← map_smul, hcomp, map_add, map_smul, hpow_int, hf0, smul_zero, smul_eq_mul] at hshift
  rw [modifiedQGenocchiNumber_succ, pow_one]
  change ((2 : ℕ) : K) * fermionicQIntegral p hp2 q hq f = -(1 + q) / (1 + q ^ α)
  rw [Nat.cast_ofNat, eq_div_iff hden]
  have h20 : (2 : K) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  linear_combination (2 : K) * hshift - mul_div_cancel₀ (1 + q) h20

end BasicAPI

/-! ### 2. Classical Genocchi specialization and topological limit as $q \to 1$ -/

section NormPowHelper

private lemma norm_pow_sub_pow_le_of_norm_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {b c : K} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) : ∀ n : ℕ, ‖b ^ n - c ^ n‖ ≤ ‖b - c‖
  | 0 => by simp
  | n + 1 => by
    rw [show b ^ (n + 1) - c ^ (n + 1) = (b - c) * b ^ n + c * (b ^ n - c ^ n) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _)
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb))
    · exact (norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hc).trans
        (norm_pow_sub_pow_le_of_norm_le_one hb hc n))

end NormPowHelper

section ClassicalLimit
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Specialization of $\widetilde{G}_{n, q}^{(\alpha, \beta)}(x)$ at $q = 1$ recovers $G_n(x)$. -/
@[simp, grind =] theorem modifiedQGenocchiTwoWeightPoly_one_q (hp2 : p ≠ 2) [Algebra ℚ K]
    (α β : ℤ) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiTwoWeightPoly p hp2 (1 : K) (by simp) α β n x =
      Polynomial.aeval (TauCeti.padicIntAlgebraMap p K x) (Polynomial.genocchi n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [modifiedQGenocchiTwoWeightPoly_succ]
    have hint : fermionicQIntegral p hp2 ((1 : K) ^ β) (norm_zpow_sub_one_lt_one (by simp) β)
          (padicQPow p ((1 : K) ^ (-β)) (norm_zpow_sub_one_lt_one (by simp) (-β)) *
            ((padicQBracket p ((1 : K) ^ α) (norm_zpow_sub_one_lt_one (by simp) α)).comp
              ⟨fun ξ ↦ x + ξ, by fun_prop⟩) ^ n) =
        fermionicIntegral p hp2 (K := K)
          ⟨fun ξ : ℤ_[p] ↦ (TauCeti.padicIntAlgebraMap p K x + algebraMap ℚ_[p] K (ξ : ℚ_[p])) ^ n,
            (continuous_const.add ((continuous_algebraMap ℚ_[p] K).comp
              isEmbedding_coe_ringHom.continuous)).pow n⟩ := by
      rw [fermionicIntegral_def]
      refine fermionicQIntegral_congr_base hp2 _ (by simp) (one_zpow β) ?_
      rw [padicQPow_congr_base _ (by simp) (one_zpow (-β)),
        padicQBracket_congr_base _ (by simp) (one_zpow α)]
      refine ContinuousMap.ext fun ξ ↦ ?_
      simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, padicQPow_one_left, padicQBracket_one_left, map_add, one_mul,
        TauCeti.padicIntAlgebraMap_apply ξ]; rfl
    rw [hint, fermionicIntegral_add_pow, genocchi_succ_eq_mul_euler, map_mul,
      map_natCast]

/-- Specialization of $\widetilde{G}_{n, q}^{(\alpha)}(x)$ at $q = 1$ recovers $G_n(x)$. -/
@[simp, grind =] theorem modifiedQGenocchiPoly_one_q (hp2 : p ≠ 2) [Algebra ℚ K] (α : ℤ) (n : ℕ)
    (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 (1 : K) (by simp) α n x =
      Polynomial.aeval (TauCeti.padicIntAlgebraMap p K x) (Polynomial.genocchi n) :=
  modifiedQGenocchiTwoWeightPoly_one_q hp2 α 1 n x

/-- Specialization of $\widetilde{G}_{n, q}^{(\alpha)}$ at $q = 1$ recovers $G_n$. -/
@[simp, grind =] theorem modifiedQGenocchiNumber_one_q (hp2 : p ≠ 2) [Algebra ℚ K] (α : ℤ)
    (n : ℕ) :
    modifiedQGenocchiNumber p hp2 (1 : K) (by simp) α n = algebraMap ℚ K (genocchiNumber n) := by
  rw [modifiedQGenocchiNumber_def, modifiedQGenocchiPoly_one_q, map_zero,
    Polynomial.aeval_genocchi_zero]

/-- Exponential generating power-series identity for $\widetilde{G}_{n, 1}^{(\alpha)}(x)$:
$(\exp(X) + 1) \sum_{n=0}^\infty \widetilde{G}_{n, 1}^{(\alpha)}(x) \frac{X^n}{n!} =
2 X \exp(x X)$ in $K\llbracket X \rrbracket$. -/
theorem exp_add_one_mul_modifiedQGenocchiPoly_one_q_series (hp2 : p ≠ 2) [Algebra ℚ K] (α : ℤ)
    (x : ℤ_[p]) :
    (PowerSeries.exp K + 1) *
        PowerSeries.mk (fun n ↦
          (n.factorial : ℚ)⁻¹ • modifiedQGenocchiPoly p hp2 (1 : K) (by simp) α n x) =
      (2 • PowerSeries.X) *
        PowerSeries.rescale (TauCeti.padicIntAlgebraMap p K x) (PowerSeries.exp K) := by
  rw [show PowerSeries.mk (fun n ↦ (n.factorial : ℚ)⁻¹ • modifiedQGenocchiPoly p hp2 (1 : K)
      (by simp) α n x) = PowerSeries.genocchiPoly (TauCeti.padicIntAlgebraMap p K x) by
    rw [PowerSeries.genocchiPoly_def]; congr 1; ext n; rw [modifiedQGenocchiPoly_one_q],
    PowerSeries.exp_add_one_mul_genocchiPoly]

/-- **Quantitative ultrametric $1$-Lipschitz bound** around $q = 1$:
$\lVert \widetilde{G}_{n, q}^{(\alpha)}(x) - G_n(x) \rVert \le \lVert q - 1 \rVert$. -/
theorem norm_modifiedQGenocchiPoly_sub_genocchi_le (hp2 : p ≠ 2) [Algebra ℚ K]
    {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ) (n : ℕ) (x : ℤ_[p]) :
    ‖modifiedQGenocchiPoly p hp2 q hq α n x -
        Polynomial.aeval (TauCeti.padicIntAlgebraMap p K x) (Polynomial.genocchi n)‖ ≤
      ‖q - 1‖ := by
  rw [← modifiedQGenocchiPoly_one_q hp2 α n x]
  cases n with
  | zero => simp
  | succ n =>
    set fq : C(ℤ_[p], K) := padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) *
      ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp ⟨fun ξ ↦ x + ξ, by fun_prop⟩)
        ^ n
    set f1 : C(ℤ_[p], K) := padicQPow p (1 : K) (by simp) *
      ((padicQBracket p (1 : K) (by simp)).comp ⟨fun ξ ↦ x + ξ, by fun_prop⟩) ^ n
    have h1_eq : modifiedQGenocchiPoly p hp2 (1 : K) (by simp) α (n + 1) x =
        ((n + 1 : ℕ) : K) * fermionicIntegral p hp2 (K := K) f1 := by
      rw [modifiedQGenocchiPoly_succ, fermionicIntegral_def]; congr 1
      refine fermionicQIntegral_congr_base hp2 _ (by simp) rfl ?_
      rw [padicQPow_congr_base _ (by simp) inv_one,
        padicQBracket_congr_base _ (by simp) (one_zpow α)]
    rw [modifiedQGenocchiPoly_succ, h1_eq, ← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K (n + 1))).trans ?_
    rw [show fermionicQIntegral p hp2 q hq fq - fermionicIntegral p hp2 (K := K) f1 =
      fermionicQIntegral p hp2 q hq (fq - f1) +
        (fermionicQIntegral p hp2 q hq f1 - fermionicIntegral p hp2 (K := K) f1) by
      rw [map_sub]; abel]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (norm_fermionicQIntegral_le hp2 _ _).trans <|
        (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun ξ ↦ ?_
      simp only [fq, f1, ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, padicQPow_one_left, padicQBracket_one_left,
        one_mul]
      set a := padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) ξ
      set b := padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α) (x + ξ)
      set c := TauCeti.padicIntAlgebraMap p K (x + ξ)
      have hb1 : ‖b‖ ≤ 1 := norm_padicQBracket_le_one (norm_zpow_sub_one_lt_one hq α) (x + ξ)
      have hc1 : ‖c‖ ≤ 1 := TauCeti.norm_padicIntAlgebraMap_le_one (x + ξ)
      rw [show a * b ^ n - c ^ n = (a - 1) * b ^ n + (b ^ n - c ^ n) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _)
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb1)).trans
          ((norm_padicQPow_sub_one_le _ ξ).trans (norm_inv_sub_one_eq hq).le))
      · exact (norm_pow_sub_pow_le_of_norm_le_one hb1 hc1 n).trans
          ((norm_padicQBracket_sub_le _ (x + ξ)).trans (norm_zpow_sub_one_le hq α))
    · have hf1_le : ‖f1‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun ξ ↦ by
        simp only [f1, ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, padicQPow_one_left, padicQBracket_one_left, one_mul, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (TauCeti.norm_padicIntAlgebraMap_le_one _)
      exact (norm_fermionicQIntegral_sub_fermionicIntegral_le hp2 hq f1).trans
        (mul_le_of_le_one_right (norm_nonneg _) hf1_le)

/-- **Topological limit as $q \to 1$** for modified $q$-Genocchi polynomials with weight $\alpha$:
$\lim_{q \to 1} \widetilde{G}_{n, q}^{(\alpha)}(x) = G_n(x)$ on
$\{q \in K : \lVert q - 1 \rVert < 1\}$. -/
theorem tendsto_modifiedQGenocchiPoly_one (hp2 : p ≠ 2) [Algebra ℚ K] (α : ℤ) (n : ℕ) (x : ℤ_[p]) :
    Tendsto (fun q : {q : K // ‖q - 1‖ < 1} ↦ modifiedQGenocchiPoly p hp2 q.1 q.2 α n x)
      (𝓝 ⟨1, by simp⟩)
      (𝓝 (Polynomial.aeval (TauCeti.padicIntAlgebraMap p K x) (Polynomial.genocchi n))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcont : Continuous (fun q : {q : K // ‖q - 1‖ < 1} ↦ ‖q.1 - 1‖) :=
    (continuous_subtype_val.sub continuous_const).norm
  have h0 : Tendsto (fun q : {q : K // ‖q - 1‖ < 1} ↦ ‖q.1 - 1‖) (𝓝 ⟨1, by simp⟩) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using hcont.tendsto (⟨1, by simp⟩ : {q : K // ‖q - 1‖ < 1})
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ norm_nonneg _)
    fun q ↦ norm_modifiedQGenocchiPoly_sub_genocchi_le hp2 q.2 α n x

/-- **Topological limit as $q \to 1$** for modified $q$-Genocchi numbers with weight $\alpha$:
$\lim_{q \to 1} \widetilde{G}_{n, q}^{(\alpha)} = G_n$ on
$\{q \in K : \lVert q - 1 \rVert < 1\}$. -/
theorem tendsto_modifiedQGenocchiNumber_one (hp2 : p ≠ 2) [Algebra ℚ K] (α : ℤ) (n : ℕ) :
    Tendsto (fun q : {q : K // ‖q - 1‖ < 1} ↦ modifiedQGenocchiNumber p hp2 q.1 q.2 α n)
      (𝓝 ⟨1, by simp⟩) (𝓝 (algebraMap ℚ K (genocchiNumber n))) := by
  simpa only [modifiedQGenocchiNumber_def, map_zero, Polynomial.aeval_genocchi_zero] using
    tendsto_modifiedQGenocchiPoly_one hp2 (K := K) α n 0

end ClassicalLimit

end Papers.arxiv_1211_2350
