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

public import Papers.arxiv_1211_2350.ModifiedQGenocchi
public import Papers.arxiv_1211_2350.PadicInterpolation
public import Papers.arxiv_1211_2350.ScaledGenocchiSplit

import Mathlib.RingTheory.Binomial

/-!
# Continuous $p$-adic Genocchi Interpolation Function $\widetilde{A}_{q, \mathrm{rep}}^{(\alpha)}$

For an odd prime $p \ne 2$, a complete ultrametric normed field extension $K / \mathbb{Q}_p$,
$q \in K$ with $\lVert q - 1 \rVert < 1$, weight $\alpha \in \mathbb{Z}$, and natural numbers
$a, N$ with $p \nmid a$ and $p \mid N$, this module formalizes the continuous $p$-adic Genocchi
interpolation function from Section 2 (lines 317-347) of Serkan Araci, Mehmet Acikgoz, and Ayhan
Esi, *"A note on the $q$-Dedekind-type Daehee-Changhee sums with weight $\alpha$ arising from
modified $q$-Genocchi polynomials with weight $\alpha$"*, `arXiv:1211.2350v1`, under standard
Lean axioms:

1. **Repaired Mahler series** (`padicGenocchiInterp`):
   $$\widetilde{A}_{q, \mathrm{rep}}^{(\alpha)}(s, a, N : q^N) = \omega(a)^{-1}
     \langle a : q^\alpha \rangle^s \sum_{j = 0}^{\infty} \binom{s}{j} q^{\alpha a j}
     \left(\frac{[N]_{q^\alpha}}{[a]_{q^\alpha}}\right)^j
     \frac{\widetilde{G}_{j + 1, q^N}^{(\alpha)}}{j + 1},$$
   converging ultrametrically for all $s \in \mathbb{Z}_p$ since $p \mid N$ implies
   $\lVert [N]_{q^\alpha} / [a]_{q^\alpha} \rVert < 1$ (`padicGenocchiInterp_summable`), and
   defining a continuous map `ℤ_[p] → K` (`padicGenocchiInterp_continuous`) extending to `q = 1`.
2. **Closed-form integral, Fermat-Teichmüller interpolation, and density**: expresses
   $\widetilde{A}_{q, \mathrm{rep}}^{(\alpha)}(s, a, N : q^N)$ as an integral for all
   $s \in \mathbb{Z}_p$ (`padicGenocchiInterp_eq_integral`), evaluates it to
   `scaledGenocchiIntegral p hp2 q hq α m a N` whenever $(p - 1) \mid (m + 1)$
   (`padicGenocchiInterp_natCast_of_dvd`, plus rational and $q = 1$ Genocchi forms), and proves
   density of $\{m \in \mathbb{N} : (p - 1) \mid (m + 1)\}$ in $\mathbb{Z}_p$
   (`dense_natCast_dvd_add_one`).
3. **Literal-formula refutation and $p \nmid N$ divergence**: refutes the paper's literal formula
   (with $q^{-\alpha a}$ and $\widetilde{G}_{j, q^N}^{(\alpha)}$) at $p = 3, q = 4, \alpha = 1,
   a = 1, N = 3, m = 1$ ($1365 / 2 \ne -19 / 2$), and proves that both the repaired and literal
   series diverge (`¬ Summable`) in $\mathbb{Q}_3$ when $p \nmid N$ ($N = 2, s = -1$).

## Main declarations

* `Papers.arxiv_1211_2350.padicGenocchiInterpTerm`,
  `Papers.arxiv_1211_2350.padicGenocchiInterp_summable`,
  `Papers.arxiv_1211_2350.padicGenocchiInterp`,
  `Papers.arxiv_1211_2350.padicGenocchiInterp_continuous`: repaired $p$-adic Genocchi
  interpolation series, ultrametric convergence, and continuity on $\mathbb{Z}_p$.
* `Papers.arxiv_1211_2350.padicGenocchiInterp_eq_integral`,
  `Papers.arxiv_1211_2350.padicGenocchiInterp_natCast_of_dvd`,
  `Papers.arxiv_1211_2350.padicGenocchiInterp_one_q_natCast_of_dvd`,
  `Papers.arxiv_1211_2350.dense_natCast_dvd_add_one`: integral formula for all
  $s \in \mathbb{Z}_p$, exact evaluation at $(p - 1) \mid (m + 1)$, $q = 1$ Genocchi
  specialization, and uniqueness.
* `Papers.arxiv_1211_2350.literalPadicGenocchiInterp`,
  `Papers.arxiv_1211_2350.padicGenocchiInterp_literal_ne_three_four`,
  `Papers.arxiv_1211_2350.not_summable_padicGenocchiInterpTerm_three_two`,
  `Papers.arxiv_1211_2350.not_summable_literalPadicGenocchiInterpTerm_three_two`: literal
  $j$-index / $q^{-\alpha a}$ refutation and $p \nmid N$ divergence proofs in $\mathbb{Q}_3$.

## Source correspondence

- `main.tex` (`arXiv:1211.2350v1`, Section 2, lines 317-347):
  `padicGenocchiInterp`, `padicGenocchiInterp_eq_tsum_div`, `padicGenocchiInterp_natCast_eq_sum`,
  `padicGenocchiInterp_natCast_of_dvd`, `padicGenocchiInterp_natCast_of_dvd_div`,
  `padicGenocchiInterp_one_q_natCast_of_dvd`, `padicGenocchiInterp_literal_ne_three_four`.

## Formalization Notes

- **Section 2, $\widetilde{A}_q^{(\alpha)}(s, a, N : q^N)$ (`main.tex` lines 320-332,
  `arXiv:1211.2350v1`)**: the series and finite sum omit the $j + 1$ shift and $1 / (j + 1)$
  normalization on $\widetilde{G}_{j + 1, q^N}^{(\alpha)} / (j + 1)$ and include an extraneous
  factor $q^{-\alpha a}$; at $p = 3, q = 4, \alpha = 1, a = 1, N = 3, m = 1$ (where
  $2 \mid 1 + 1$), the literal formula evaluates to $1365 / 2$ whereas the repaired integral value
  is $-19 / 2$ (`padicGenocchiInterp_literal_ne_three_four`).
- **Section 2, $p \nmid N$ convergence remark**: the $j$-series requires $p \mid N$ for
  ultrametric contraction ($\lVert [N]_{q^\alpha} / [a]_{q^\alpha} \rVert < 1$); at $p = 3, q = 4,
  \alpha = 1, a = 1, N = 2, s = -1$, both the repaired and literal terms have $3$-adic norm $1$
  along arithmetic progressions in $j$, so neither series is summable in $\mathbb{Q}_3$
  (`not_summable_padicGenocchiInterpTerm_three_two`,
  `not_summable_literalPadicGenocchiInterpTerm_three_two`).
-/

@[expose] public section

namespace Papers.arxiv_1211_2350

open Filter Topology
open PadicInt

/-! ### 1. Series terms, ultrametric convergence, and continuous interpolation -/

section InterpDef

/-- The $j$-th summand inside the Mahler series defining
$\widetilde{A}_{q, \mathrm{rep}}^{(\alpha)}(s, a, N : q^N)$ (using division-safe $q$-integers so
the series remains valid at $q^\alpha = 1$):
$\binom{s}{j} q^{\alpha a j} ([N]_{q^\alpha} / [a]_{q^\alpha})^j
\widetilde{G}_{j + 1, q^N}^{(\alpha)} / (j + 1)$. -/
noncomputable def padicGenocchiInterpTerm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (a N : ℕ) (s : ℤ_[p]) (j : ℕ) : K :=
  TauCeti.padicIntAlgebraMap p K (mahler j s) * q ^ (α * (a : ℤ) * (j : ℤ)) *
    (QAnalogue.qInt (q ^ α) N / QAnalogue.qInt (q ^ α) a) ^ j *
    (modifiedQGenocchiNumber p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α (j + 1) /
      ((j + 1 : ℕ) : K))

/-- Definitional unfolding of `padicGenocchiInterpTerm`. -/
theorem padicGenocchiInterpTerm_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (a N : ℕ) (s : ℤ_[p]) (j : ℕ) :
    padicGenocchiInterpTerm p hp2 q hq α a N s j =
      TauCeti.padicIntAlgebraMap p K (mahler j s) * q ^ (α * (a : ℤ) * (j : ℤ)) *
        (QAnalogue.qInt (q ^ α) N / QAnalogue.qInt (q ^ α) a) ^ j *
        (modifiedQGenocchiNumber p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α (j + 1) /
          ((j + 1 : ℕ) : K)) := rfl

private lemma natCast_succ_ne_zero_of_normedAlgebra {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] (j : ℕ) : ((j + 1 : ℕ) : K) ≠ 0 := by
  rw [← map_natCast (algebraMap ℚ_[p] K)]
  exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))

section TermBounds
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Rewrites `padicGenocchiInterpTerm` in terms of the fermionic $q^N$-integral of
$(q^N)^{-\xi} [\xi]_{q^{\alpha N}}^j$, eliminating division by $j + 1$. -/
theorem padicGenocchiInterpTerm_eq_integral (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    (a N : ℕ) (s : ℤ_[p]) (j : ℕ) :
    padicGenocchiInterpTerm p hp2 q hq α a N s j =
      TauCeti.padicIntAlgebraMap p K (mahler j s) * q ^ (α * (a : ℤ) * (j : ℤ)) *
        (QAnalogue.qInt (q ^ α) N / QAnalogue.qInt (q ^ α) a) ^ j *
        fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N)
          (padicQPow p ((q ^ N)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq N)) *
            (padicQBracket p ((q ^ N) ^ α)
              (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq N) α)) ^ j) := by
  rw [padicGenocchiInterpTerm_def, modifiedQGenocchiNumber_succ,
    mul_div_cancel_left₀ _ (natCast_succ_ne_zero_of_normedAlgebra (p := p) (K := K) j)]

/-- Norm bound `‖padicGenocchiInterpTerm ... s j‖ ≤ ‖[N]_{q^α} / [a]_{q^α}‖ ^ j`. -/
theorem norm_padicGenocchiInterpTerm_le (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    (a N : ℕ) (s : ℤ_[p]) (j : ℕ) :
    ‖padicGenocchiInterpTerm p hp2 q hq α a N s j‖ ≤
      ‖QAnalogue.qInt (q ^ α) N / QAnalogue.qInt (q ^ α) a‖ ^ j := by
  rw [padicGenocchiInterpTerm_eq_integral, norm_mul, norm_mul, norm_mul, norm_pow,
    norm_eq_one_of_norm_sub_one_lt_one (norm_zpow_sub_one_lt_one hq _), mul_one]
  have hm1 : ‖TauCeti.padicIntAlgebraMap p K (mahler j s)‖ ≤ 1 :=
    TauCeti.norm_padicIntAlgebraMap_le_one _
  have hint1 : ‖fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N)
      (padicQPow p ((q ^ N)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq N)) *
        (padicQBracket p ((q ^ N) ^ α)
          (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq N) α)) ^ j)‖ ≤ 1 := by
    refine (norm_fermionicQIntegral_le hp2 _ _).trans <|
      (ContinuousMap.norm_le _ zero_le_one).mpr fun ξ ↦ ?_
    simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, norm_mul, norm_padicQPow_eq_one,
      one_mul, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_padicQBracket_le_one _ ξ)
  exact (mul_le_of_le_one_right (by positivity) hint1).trans
    (mul_le_of_le_one_left (by positivity) hm1)

/-- Ultrametric summability of `padicGenocchiInterpTerm` whenever `¬ p ∣ a` and `p ∣ N`. -/
theorem padicGenocchiInterp_summable (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    {a N : ℕ} (ha : ¬ p ∣ a) (hN : p ∣ N) (s : ℤ_[p]) :
    Summable (padicGenocchiInterpTerm p hp2 q hq α a N s) :=
  Summable.of_norm_bounded
    (summable_geometric_of_lt_one (norm_nonneg _)
      (norm_qInt_div_lt_one_of_dvd (norm_zpow_sub_one_lt_one hq α) hN ha))
    fun j ↦ norm_padicGenocchiInterpTerm_le hp2 hq α a N s j

end TermBounds

/-- **Repaired continuous $p$-adic Genocchi interpolation function**
$\widetilde{A}_{q, \mathrm{rep}}^{(\alpha)}(s, a, N : q^N)$ for $p \nmid a$ and
$s \in \mathbb{Z}_p$, defined division-free across all $q$ with $\lVert q - 1 \rVert < 1$
(including $q^\alpha = 1$). -/
noncomputable def padicGenocchiInterp (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (a N : ℕ) (ha : ¬ p ∣ a) (s : ℤ_[p]) : K :=
  TauCeti.padicIntAlgebraMap p K
      ((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ : ℤ_[p]ˣ) *
    padicQAnglePow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) (natUnitOfNotDvd p a ha) s *
    ∑' j : ℕ, padicGenocchiInterpTerm p hp2 q hq α a N s j

/-- Definitional unfolding of `padicGenocchiInterp`. -/
theorem padicGenocchiInterp_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (a N : ℕ) (ha : ¬ p ∣ a) (s : ℤ_[p]) :
    padicGenocchiInterp p hp2 q hq α a N ha s =
      TauCeti.padicIntAlgebraMap p K
          ((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ : ℤ_[p]ˣ) *
        padicQAnglePow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) (natUnitOfNotDvd p a ha) s *
        ∑' j : ℕ, padicGenocchiInterpTerm p hp2 q hq α a N s j := rfl

section InterpAPI
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Rational-quotient expansion of `padicGenocchiInterp` when `q ^ α ≠ 1`, matching
`w(a)⁻¹ * ⟨a : q^α⟩^s * ∑' j, C(s, j) q^{α a j} ((1 - q^{α N}) / (1 - q^{α a}))^j *
  G_{j+1, q^N}^{(α)} / (j + 1)`. -/
theorem padicGenocchiInterp_eq_tsum_div (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {α : ℤ}
    (hqα : q ^ α ≠ 1) {a : ℕ} (ha : ¬ p ∣ a) (N : ℕ) (s : ℤ_[p]) :
    padicGenocchiInterp p hp2 q hq α a N ha s =
      TauCeti.padicIntAlgebraMap p K
          ((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ : ℤ_[p]ˣ) *
        padicQAnglePow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) (natUnitOfNotDvd p a ha) s *
        ∑' j : ℕ, TauCeti.padicIntAlgebraMap p K (mahler j s) * q ^ (α * (a : ℤ) * (j : ℤ)) *
          ((1 - q ^ (α * (N : ℤ))) / (1 - q ^ (α * (a : ℤ)))) ^ j *
          (modifiedQGenocchiNumber p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α (j + 1) /
            ((j + 1 : ℕ) : K)) := by
  have h1α : 1 - q ^ α ≠ 0 := sub_ne_zero.mpr hqα.symm
  have hqa : QAnalogue.qInt (q ^ α) a ≠ 0 :=
    qInt_ne_zero_of_not_dvd (p := p) (norm_zpow_sub_one_lt_one hq α) ha
  have h1a : 1 - q ^ (α * (a : ℤ)) ≠ 0 := by
    rw [zpow_mul, zpow_natCast, ← QAnalogue.one_sub_mul_qInt]
    exact mul_ne_zero h1α hqa
  have hratio : QAnalogue.qInt (q ^ α) N / QAnalogue.qInt (q ^ α) a =
      (1 - q ^ (α * (N : ℤ))) / (1 - q ^ (α * (a : ℤ))) := by
    rw [div_eq_div_iff hqa h1a,
      show 1 - q ^ (α * (a : ℤ)) = (1 - q ^ α) * QAnalogue.qInt (q ^ α) a by
        rw [QAnalogue.one_sub_mul_qInt, ← zpow_natCast, ← zpow_mul],
      show 1 - q ^ (α * (N : ℤ)) = (1 - q ^ α) * QAnalogue.qInt (q ^ α) N by
        rw [QAnalogue.one_sub_mul_qInt, ← zpow_natCast, ← zpow_mul]]
    ring
  rw [padicGenocchiInterp_def]
  congr 1; congr 1; ext j
  rw [padicGenocchiInterpTerm_def, hratio]

/-- **Continuity**: `padicGenocchiInterp p hp2 q hq α a N ha : ℤ_[p] → K` is continuous whenever
`p ∣ N` (by uniform $M$-test domination of the Mahler series). -/
theorem padicGenocchiInterp_continuous (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    {a N : ℕ} (ha : ¬ p ∣ a) (hN : p ∣ N) :
    Continuous (padicGenocchiInterp p hp2 q hq α a N ha) := by
  have hterm_cont : ∀ j : ℕ, Continuous fun s : ℤ_[p] ↦
      padicGenocchiInterpTerm p hp2 q hq α a N s j := fun j ↦ by
    unfold padicGenocchiInterpTerm
    exact (((TauCeti.continuous_padicIntAlgebraMap.comp (mahler j).continuous).mul
      continuous_const).mul continuous_const).mul continuous_const
  have htsum_cont : Continuous fun s : ℤ_[p] ↦
      ∑' j : ℕ, padicGenocchiInterpTerm p hp2 q hq α a N s j :=
    continuous_tsum hterm_cont
      (summable_geometric_of_lt_one (norm_nonneg _)
        (norm_qInt_div_lt_one_of_dvd (norm_zpow_sub_one_lt_one hq α) hN ha))
      fun j s ↦ norm_padicGenocchiInterpTerm_le hp2 hq α a N s j
  have hhead : Continuous fun s : ℤ_[p] ↦
      TauCeti.padicIntAlgebraMap p K
          ((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ : ℤ_[p]ˣ) *
        padicQAnglePow p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
          (natUnitOfNotDvd p a ha) s :=
    continuous_const.mul
      (padicQAnglePow p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
        (natUnitOfNotDvd p a ha)).continuous
  change Continuous fun s ↦ _ * _
  exact hhead.mul htsum_cont

end InterpAPI

end InterpDef

/-! ### 2. Integral formula, specialization at $(p - 1) \mid (m + 1)$, and density -/

section IntegralAndSpecializations
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Contraction bound `‖w(a)⁻¹ * [a + N * ξ]_{q^α} - 1‖ < 1` whenever `¬ p ∣ a` and `p ∣ N`. -/
theorem norm_teichmullerUnit_inv_mul_qBracket_add_sub_one_lt_one {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ) {a N : ℕ} (ha : ¬ p ∣ a) (hN : p ∣ N) (ξ : ℤ_[p]) :
    ‖TauCeti.padicIntAlgebraMap p K
          ((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ : ℤ_[p]ˣ) *
        padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
          ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ) - 1‖ < 1 := by
  set ua := natUnitOfNotDvd p a ha
  set ωaInv : K := TauCeti.padicIntAlgebraMap p K ((teichmullerUnit p ua)⁻¹ : ℤ_[p]ˣ)
  have hω1 : ‖ωaInv‖ ≤ 1 := TauCeti.norm_padicIntAlgebraMap_le_one _
  have hN1 : ‖QAnalogue.qInt (q ^ α) N‖ < 1 := by
    have hlt := norm_qInt_div_lt_one_of_dvd (norm_zpow_sub_one_lt_one hq α) hN ha
    rwa [norm_div, norm_qInt_eq_one_of_not_dvd (norm_zpow_sub_one_lt_one hq α) ha, div_one] at hlt
  have hadd : padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
        ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ) =
      QAnalogue.qInt (q ^ α) a +
        q ^ (α * (a : ℤ)) * QAnalogue.qInt (q ^ α) N *
          padicQBracket p ((q ^ α) ^ N)
            (norm_pow_sub_one_lt_one (norm_zpow_sub_one_lt_one hq α) N) ξ := by
    rw [padicQBracket_add, padicQBracket_natCast, padicQPow_natCast, ← zpow_natCast, ← zpow_mul,
      padicQBracket_natCast_mul, mul_assoc]
  have hsplit : ωaInv * padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
        ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ) - 1 =
      (ωaInv * QAnalogue.qInt (q ^ α) a - 1) +
        ωaInv * q ^ (α * (a : ℤ)) * QAnalogue.qInt (q ^ α) N *
          padicQBracket p ((q ^ α) ^ N)
            (norm_pow_sub_one_lt_one (norm_zpow_sub_one_lt_one hq α) N) ξ := by
    rw [hadd]; ring
  rw [hsplit]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
    (norm_teichmuller_inv_mul_qInt_sub_one_lt_one (norm_zpow_sub_one_lt_one hq α) ha) ?_)
  set br := padicQBracket p ((q ^ α) ^ N)
    (norm_pow_sub_one_lt_one (norm_zpow_sub_one_lt_one hq α) N) ξ
  have hbr1 : ‖br‖ ≤ 1 := norm_padicQBracket_le_one _ ξ
  have hqαa : ‖q ^ (α * (a : ℤ))‖ = 1 :=
    norm_eq_one_of_norm_sub_one_lt_one (norm_zpow_sub_one_lt_one hq _)
  calc ‖ωaInv * q ^ (α * (a : ℤ)) * QAnalogue.qInt (q ^ α) N * br‖
      = ‖ωaInv‖ * ‖q ^ (α * (a : ℤ))‖ * ‖QAnalogue.qInt (q ^ α) N‖ * ‖br‖ := by
        rw [norm_mul, norm_mul, norm_mul]
    _ ≤ 1 * 1 * ‖QAnalogue.qInt (q ^ α) N‖ * 1 := by
        gcongr
        rw [hqαa]
    _ = ‖QAnalogue.qInt (q ^ α) N‖ := by ring
    _ < 1 := hN1

/-- Continuity of `ξ ↦ (w(a)⁻¹ * [a + N * ξ]_{q^α}) ^ s` on `ℤ_[p]` whenever `¬ p ∣ a` and
`p ∣ N`. -/
theorem continuous_teichmuller_bracket_pow_interp {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    {a N : ℕ} (ha : ¬ p ∣ a) (hN : p ∣ N) (s : ℤ_[p]) :
    Continuous fun ξ : ℤ_[p] ↦
      padicQPow p
        (TauCeti.padicIntAlgebraMap p K
            ((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ : ℤ_[p]ˣ) *
          padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
            ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ))
        (norm_teichmullerUnit_inv_mul_qBracket_add_sub_one_lt_one hq α ha hN ξ) s := by
  set ua := natUnitOfNotDvd p a ha
  set ωaInv : K := TauCeti.padicIntAlgebraMap p K ((teichmullerUnit p ua)⁻¹ : ℤ_[p]ˣ)
  set f : ℕ → C(ℤ_[p], K) := fun j ↦
    ⟨fun ξ ↦ TauCeti.padicIntAlgebraMap p K (mahler j s) *
        (ωaInv * padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
          ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ) - 1) ^ j,
      continuous_const.mul
        (((continuous_const.mul ((padicQBracket p (q ^ α)
          (norm_zpow_sub_one_lt_one hq α)).continuous.comp (by fun_prop))).sub
          continuous_const).pow j)⟩
  set r : ℝ := max (max ((p : ℝ)⁻¹) ‖q ^ α - 1‖)
    (max ((p : ℝ)⁻¹) (‖q ^ α - 1‖ ^ (p - 1)))
  have hr0 : 0 ≤ r := le_max_of_le_left (le_max_of_le_left (by positivity))
  have hr1 : r < 1 := max_lt
    (max_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)) (norm_zpow_sub_one_lt_one hq α))
    (max_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
      (pow_lt_one₀ (norm_nonneg _) (norm_zpow_sub_one_lt_one hq α)
        (Nat.sub_ne_zero_of_lt hp.out.one_lt)))
  have hle : ∀ j ξ, ‖f j ξ‖ ≤ r ^ j := fun j ξ ↦ by
    simp only [f, ContinuousMap.coe_mk, norm_mul, norm_pow]
    refine (mul_le_of_le_one_left (by positivity)
      (TauCeti.norm_padicIntAlgebraMap_le_one _)).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ j)
    have hadd : padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
          ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ) =
        QAnalogue.qInt (q ^ α) a + q ^ (α * (a : ℤ)) * QAnalogue.qInt (q ^ α) N *
          padicQBracket p ((q ^ α) ^ N)
            (norm_pow_sub_one_lt_one (norm_zpow_sub_one_lt_one hq α) N) ξ := by
      rw [padicQBracket_add, padicQBracket_natCast, padicQPow_natCast, ← zpow_natCast, ← zpow_mul,
        padicQBracket_natCast_mul, mul_assoc]
    rw [show ωaInv * padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
        ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ) - 1 =
      (ωaInv * QAnalogue.qInt (q ^ α) a - 1) +
        ωaInv * q ^ (α * (a : ℤ)) * QAnalogue.qInt (q ^ α) N *
          padicQBracket p ((q ^ α) ^ N)
            (norm_pow_sub_one_lt_one (norm_zpow_sub_one_lt_one hq α) N) ξ by rw [hadd]; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((norm_teichmuller_inv_mul_qInt_sub_one_le (norm_zpow_sub_one_lt_one hq α) ha).trans
        (le_max_left _ _)) ?_)
    have hNbd : ‖QAnalogue.qInt (q ^ α) N‖ ≤ max ((p : ℝ)⁻¹) (‖q ^ α - 1‖ ^ (p - 1)) := by
      have hdiv := norm_qInt_div_le_of_dvd (norm_zpow_sub_one_lt_one hq α) hN ha
      rwa [norm_div, norm_qInt_eq_one_of_not_dvd (norm_zpow_sub_one_lt_one hq α) ha,
        div_one] at hdiv
    set br := padicQBracket p ((q ^ α) ^ N)
      (norm_pow_sub_one_lt_one (norm_zpow_sub_one_lt_one hq α) N) ξ
    have hbr1 : ‖br‖ ≤ 1 := norm_padicQBracket_le_one _ ξ
    have hω1 : ‖ωaInv‖ ≤ 1 := TauCeti.norm_padicIntAlgebraMap_le_one _
    have hqαa : ‖q ^ (α * (a : ℤ))‖ = 1 :=
      norm_eq_one_of_norm_sub_one_lt_one (norm_zpow_sub_one_lt_one hq _)
    calc ‖ωaInv * q ^ (α * (a : ℤ)) * QAnalogue.qInt (q ^ α) N * br‖
        = ‖ωaInv‖ * ‖q ^ (α * (a : ℤ))‖ * ‖QAnalogue.qInt (q ^ α) N‖ * ‖br‖ := by
          rw [norm_mul, norm_mul, norm_mul]
      _ ≤ 1 * 1 * ‖QAnalogue.qInt (q ^ α) N‖ * 1 := by
          gcongr
          rw [hqαa]
      _ = ‖QAnalogue.qInt (q ^ α) N‖ := by ring
      _ ≤ r := hNbd.trans (le_max_right _ _)
  have hcont := continuous_tsum (fun j ↦ (f j).continuous) (summable_geometric_of_lt_one hr0 hr1)
    hle
  refine hcont.congr fun ξ ↦ ?_
  symm; exact padicQPow_apply _ _ s

/-- **Closed-form integral representation** of `padicGenocchiInterp` for every `s : ℤ_[p]`:
$\widetilde{A}_{q, \mathrm{rep}}^{(\alpha)}(s, a, N : q^N) = \omega(a)^{-1}
  \int_{\mathbb{Z}_p} (q^N)^{-\xi} \bigl(\omega(a)^{-1} [a + N\xi]_{q^\alpha}\bigr)^s
  \,\mathrm{d}\mu_{-q^N}(\xi)$. -/
theorem padicGenocchiInterp_eq_integral (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    {a N : ℕ} (ha : ¬ p ∣ a) (hN : p ∣ N) (s : ℤ_[p]) :
    padicGenocchiInterp p hp2 q hq α a N ha s =
      TauCeti.padicIntAlgebraMap p K
          ((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ : ℤ_[p]ˣ) *
        fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N)
          ⟨fun ξ ↦ padicQPow p ((q ^ N)⁻¹)
              (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq N)) ξ *
              padicQPow p
                (TauCeti.padicIntAlgebraMap p K
                    ((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ : ℤ_[p]ˣ) *
                  padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
                    ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ))
                (norm_teichmullerUnit_inv_mul_qBracket_add_sub_one_lt_one hq α ha hN ξ) s,
            (padicQPow p ((q ^ N)⁻¹)
              (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq N))).continuous.mul
              (continuous_teichmuller_bracket_pow_interp hq α ha hN s)⟩ := by
  set ua := natUnitOfNotDvd p a ha
  set ωaInv : K := TauCeti.padicIntAlgebraMap p K ((teichmullerUnit p ua)⁻¹ : ℤ_[p]ˣ)
  set ratio : K := QAnalogue.qInt (q ^ α) N / QAnalogue.qInt (q ^ α) a
  have hqa0 : QAnalogue.qInt (q ^ α) a ≠ 0 :=
    qInt_ne_zero_of_not_dvd (norm_zpow_sub_one_lt_one hq α) ha
  have hqN_base : (q ^ N) ^ α = (q ^ α) ^ N := by
    rw [← zpow_natCast q N, ← zpow_mul, mul_comm (N : ℤ) α, zpow_mul, zpow_natCast]
  set F : ℕ → C(ℤ_[p], K) := fun j ↦
    (TauCeti.padicIntAlgebraMap p K (mahler j s) * q ^ (α * (a : ℤ) * (j : ℤ)) * ratio ^ j) •
      (padicQPow p ((q ^ N)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq N)) *
        (padicQBracket p ((q ^ N) ^ α)
          (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq N) α)) ^ j)
  have hF_norm : ∀ j : ℕ, ‖F j‖ ≤ ‖ratio‖ ^ j := fun j ↦
    (ContinuousMap.norm_le _ (pow_nonneg (norm_nonneg _) j)).mpr fun ξ ↦ by
      simp only [F, ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
        smul_eq_mul, norm_mul, norm_pow, norm_padicQPow_eq_one,
        norm_eq_one_of_norm_sub_one_lt_one (norm_zpow_sub_one_lt_one hq _), mul_one]
      have hm1 : ‖TauCeti.padicIntAlgebraMap p K (mahler j s)‖ ≤ 1 :=
        TauCeti.norm_padicIntAlgebraMap_le_one _
      have hbr1 : ‖padicQBracket p ((q ^ N) ^ α)
          (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq N) α) ξ‖ ≤ 1 :=
        norm_padicQBracket_le_one _ ξ
      have hbrj : ‖padicQBracket p ((q ^ N) ^ α)
          (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq N) α) ξ‖ ^ j ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) hbr1
      calc ‖TauCeti.padicIntAlgebraMap p K (mahler j s)‖ * ‖ratio‖ ^ j *
            (1 * ‖padicQBracket p ((q ^ N) ^ α)
              (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq N) α) ξ‖ ^ j)
          ≤ 1 * ‖ratio‖ ^ j * (1 * 1) := by gcongr
        _ = ‖ratio‖ ^ j := by ring
  have hsumF : Summable F := Summable.of_norm_bounded
    (summable_geometric_of_lt_one (norm_nonneg _)
      (norm_qInt_div_lt_one_of_dvd (norm_zpow_sub_one_lt_one hq α) hN ha))
    hF_norm
  have htsum_eq : ∑' j : ℕ, padicGenocchiInterpTerm p hp2 q hq α a N s j =
      fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) (∑' j, F j) := by
    rw [(fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N)).map_tsum hsumF]
    refine tsum_congr fun j ↦ ?_
    rw [padicGenocchiInterpTerm_eq_integral hp2 hq α a N s j, map_smul, smul_eq_mul]
  have hpt : ∀ ξ : ℤ_[p],
      (∑' j, F j) ξ = padicQPow p ((q ^ N)⁻¹)
          (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq N)) ξ *
          padicQPow p (1 + q ^ (α * (a : ℤ)) * ratio *
            padicQBracket p ((q ^ N) ^ α)
              (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq N) α) ξ)
            (by
              rw [add_sub_cancel_left, norm_mul, norm_mul,
                norm_eq_one_of_norm_sub_one_lt_one (norm_zpow_sub_one_lt_one hq _), one_mul]
              exact (mul_le_of_le_one_right (norm_nonneg _)
                (norm_padicQBracket_le_one _ ξ)).trans_lt
                (norm_qInt_div_lt_one_of_dvd (norm_zpow_sub_one_lt_one hq α) hN ha)) s := by
    intro ξ
    have heval := (ContinuousMap.evalCLM K ξ).map_tsum hsumF
    simp only [ContinuousMap.evalCLM_apply] at heval
    rw [heval]
    set cξ : K := q ^ (α * (a : ℤ)) * ratio *
      padicQBracket p ((q ^ N) ^ α)
        (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq N) α) ξ
    have hcξ_lt : ‖cξ‖ < 1 := by
      rw [norm_mul, norm_mul,
        norm_eq_one_of_norm_sub_one_lt_one (norm_zpow_sub_one_lt_one hq _), one_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_padicQBracket_le_one _ ξ)).trans_lt
        (norm_qInt_div_lt_one_of_dvd (norm_zpow_sub_one_lt_one hq α) hN ha)
    have hsumm : Summable fun j : ℕ ↦
        TauCeti.padicIntAlgebraMap p K (mahler j s) * cξ ^ j :=
      Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hcξ_lt) fun j ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (by positivity) (TauCeti.norm_padicIntAlgebraMap_le_one _)
    have hpow_cξ :
        padicQPow p (1 + q ^ (α * (a : ℤ)) * ratio *
            padicQBracket p ((q ^ N) ^ α)
              (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq N) α) ξ)
          (by
            rw [add_sub_cancel_left, norm_mul, norm_mul,
              norm_eq_one_of_norm_sub_one_lt_one (norm_zpow_sub_one_lt_one hq _), one_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _)
              (norm_padicQBracket_le_one _ ξ)).trans_lt
              (norm_qInt_div_lt_one_of_dvd (norm_zpow_sub_one_lt_one hq α) hN ha)) s =
          ∑' j : ℕ, TauCeti.padicIntAlgebraMap p K (mahler j s) * cξ ^ j := by
      rw [padicQPow_apply]
      refine tsum_congr fun j ↦ ?_
      rw [add_sub_cancel_left]
    rw [hpow_cξ, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    simp only [F, ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      smul_eq_mul, cξ, mul_pow]
    rw [show (q ^ (α * (a : ℤ))) ^ j = q ^ (α * (a : ℤ) * (j : ℤ)) by
      rw [← zpow_natCast (q ^ (α * (a : ℤ))) j, ← zpow_mul]]
    ring
  rw [padicGenocchiInterp_def, htsum_eq, mul_assoc, ← smul_eq_mul (padicQAnglePow _ _ _ _ s),
    ← map_smul]
  congr 1; refine congrArg _ (ContinuousMap.ext fun ξ ↦ ?_)
  simp only [ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul, hpt]
  have hqb : padicQBracket p ((q ^ N) ^ α)
      (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq N) α) ξ =
      padicQBracket p ((q ^ α) ^ N)
        (norm_pow_sub_one_lt_one (norm_zpow_sub_one_lt_one hq α) N) ξ :=
    congrFun (congrArg DFunLike.coe (padicQBracket_congr_base _ _ hqN_base)) ξ
  have hbase_eq : padicQAngle p (q ^ α) (norm_zpow_sub_one_lt_one hq α) ua *
      (1 + q ^ (α * (a : ℤ)) * ratio *
        padicQBracket p ((q ^ N) ^ α)
          (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq N) α) ξ) =
      ωaInv * padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
        ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ) := by
    have hmul : padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α) ((N : ℤ_[p]) * ξ) =
        QAnalogue.qInt (q ^ α) N * padicQBracket p ((q ^ α) ^ N)
          (norm_pow_sub_one_lt_one (norm_zpow_sub_one_lt_one hq α) N) ξ :=
      padicQBracket_natCast_mul _ N ξ
    rw [hqb, padicQAngle_natUnit, padicQBracket_add, padicQBracket_natCast, padicQPow_natCast,
      hmul]
    change ωaInv * QAnalogue.qInt (q ^ α) a * (1 + q ^ (α * (a : ℤ)) *
        (QAnalogue.qInt (q ^ α) N / QAnalogue.qInt (q ^ α) a) *
        padicQBracket p ((q ^ α) ^ N)
          (norm_pow_sub_one_lt_one (norm_zpow_sub_one_lt_one hq α) N) ξ) =
      ωaInv * (QAnalogue.qInt (q ^ α) a + (q ^ α) ^ a * (QAnalogue.qInt (q ^ α) N *
        padicQBracket p ((q ^ α) ^ N)
          (norm_pow_sub_one_lt_one (norm_zpow_sub_one_lt_one hq α) N) ξ))
    rw [← zpow_natCast (q ^ α) a, ← zpow_mul]
    field_simp [hqa0]
  rw [padicQAnglePow_apply, mul_left_comm _ (padicQPow p ((q ^ N)⁻¹) _ ξ),
    padicQPow_mul_base, padicQPow_congr_base _ _ hbase_eq]

/-- Finite-sum form of `padicGenocchiInterp` at `s = (m : ℤ_[p])`, matching the repaired finite
sum in `main.tex` lines 330-332. -/
theorem padicGenocchiInterp_natCast_eq_sum (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    {a : ℕ} (ha : ¬ p ∣ a) (N m : ℕ) :
    padicGenocchiInterp p hp2 q hq α a N ha (m : ℤ_[p]) =
      TauCeti.padicIntAlgebraMap p K
          ((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ : ℤ_[p]ˣ) *
        padicQAngle p (q ^ α) (norm_zpow_sub_one_lt_one hq α) (natUnitOfNotDvd p a ha) ^ m *
        ∑ j ∈ Finset.range (m + 1), (m.choose j : K) * q ^ (α * (a : ℤ) * (j : ℤ)) *
          (QAnalogue.qInt (q ^ α) N / QAnalogue.qInt (q ^ α) a) ^ j *
          (modifiedQGenocchiNumber p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α (j + 1) /
            ((j + 1 : ℕ) : K)) := by
  rw [padicGenocchiInterp_def, padicQAnglePow_natCast]
  congr 1
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [padicGenocchiInterpTerm_def, mahler_natCast_eq, map_natCast]
  · intro j hj
    rw [padicGenocchiInterpTerm_def, mahler_natCast_eq,
      Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hj), Nat.cast_zero, map_zero,
      zero_mul, zero_mul, zero_mul]

/-- **Main Fermat-Teichmüller interpolation theorem**: whenever `¬ p ∣ a`, `p ∣ N`, and
`(p - 1) ∣ (m + 1)`, `padicGenocchiInterp p hp2 q hq α a N ha (m : ℤ_[p])` agrees with
`scaledGenocchiIntegral p hp2 q hq α m a N`. -/
theorem padicGenocchiInterp_natCast_of_dvd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    {a N m : ℕ} (ha : ¬ p ∣ a) (hN : p ∣ N) (hm : p - 1 ∣ m + 1) :
    padicGenocchiInterp p hp2 q hq α a N ha (m : ℤ_[p]) =
      scaledGenocchiIntegral p hp2 q hq α m a N := by
  rw [padicGenocchiInterp_eq_integral hp2 hq α ha hN (m : ℤ_[p]), scaledGenocchiIntegral_def,
    ← smul_eq_mul, ← map_smul]
  refine congrArg (fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N))
    (ContinuousMap.ext fun ξ ↦ ?_)
  set ua := natUnitOfNotDvd p a ha
  set ωaInv : K := TauCeti.padicIntAlgebraMap p K ((teichmullerUnit p ua)⁻¹ : ℤ_[p]ˣ)
  simp only [ContinuousMap.smul_apply, ContinuousMap.coe_mk, ContinuousMap.mul_apply,
    ContinuousMap.pow_apply, ContinuousMap.comp_apply, smul_eq_mul]
  rw [padicQPow_natCast, mul_pow]
  obtain ⟨k, hk⟩ := hm
  have hω_inv_pow : ((teichmullerUnit p ua)⁻¹ : ℤ_[p]ˣ) ^ (m + 1) = 1 := by
    rw [hk, pow_mul, inv_pow, teichmullerUnit_pow, inv_one, one_pow]
  have hωK : ωaInv * ωaInv ^ m = 1 := by
    rw [← pow_succ', ← map_pow, ← Units.val_pow_eq_pow_val, hω_inv_pow, Units.val_one, map_one]
  linear_combination (padicQPow p ((q ^ N)⁻¹)
    (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq N)) ξ *
    padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
      ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ) ^ m) * hωK

/-- Rational-quotient interpolation identity (`main.tex:333-339`) when `q ^ α ≠ 1` and
`q ^ (α * N) ≠ 1`. -/
theorem padicGenocchiInterp_natCast_of_dvd_div (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {α : ℤ}
    (hqα : q ^ α ≠ 1) {a N m : ℕ} (ha : ¬ p ∣ a) (hN : p ∣ N) (hqαN : q ^ (α * (N : ℤ)) ≠ 1)
    (hm : p - 1 ∣ m + 1) :
    padicGenocchiInterp p hp2 q hq α a N ha (m : ℤ_[p]) =
      ((1 - q ^ (α * (N : ℤ))) / (1 - q ^ α)) ^ m *
        fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N)
          (padicQPow p ((q ^ N)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq N)) *
            ⟨fun ξ ↦ ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
                ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ)) / (1 - q ^ (α * (N : ℤ)))) ^ m,
              by fun_prop⟩) :=
  (padicGenocchiInterp_natCast_of_dvd hp2 hq α ha hN hm).trans
    (scaledGenocchiIntegral_eq_mul_div hp2 hq α m a N hqα hqαN)

/-- Specialization at `q = 1` for `0 < N`, `¬ p ∣ a`, `p ∣ N`, and `(p - 1) ∣ (m + 1)`:
`padicGenocchiInterp p hp2 1 _ α a N ha m = N ^ m * G_{m + 1}(a / N) / (m + 1)` in `K`. -/
theorem padicGenocchiInterp_one_q_natCast_of_dvd (hp2 : p ≠ 2) [Algebra ℚ K] (α : ℤ)
    {a N m : ℕ} (ha : ¬ p ∣ a) (hN : p ∣ N) (hN0 : 0 < N) (hm : p - 1 ∣ m + 1) :
    padicGenocchiInterp p hp2 (1 : K) (by simp) α a N ha (m : ℤ_[p]) =
      ((N : K) ^ m * Polynomial.aeval ((a : K) / (N : K)) (Polynomial.genocchi (m + 1))) /
        ((m + 1 : ℕ) : K) := by
  have hNK : (N : K) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ_[p] K)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hN0.ne')
  have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := natCast_succ_ne_zero_of_normedAlgebra (p := p) (K := K) m
  set g : C(ℤ_[p], K) :=
    ⟨fun ξ : ℤ_[p] ↦ ((a : K) / (N : K) + TauCeti.padicIntAlgebraMap p K ξ) ^ m,
      (continuous_const.add TauCeti.continuous_padicIntAlgebraMap).pow m⟩
  have hrhs : ((N : K) ^ m * Polynomial.aeval ((a : K) / (N : K))
        (Polynomial.genocchi (m + 1))) / ((m + 1 : ℕ) : K) =
      fermionicQIntegral p hp2 (1 : K) (by simp) ((N : K) ^ m • g) := by
    have hg : fermionicIntegral p hp2 (K := K)
          ⟨fun y : ℤ_[p] ↦ ((a : K) / (N : K) + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ m,
            (continuous_const.add ((continuous_algebraMap ℚ_[p] K).comp
              isEmbedding_coe_ringHom.continuous)).pow m⟩ =
        fermionicQIntegral p hp2 (1 : K) (by simp) g := by
      rw [fermionicIntegral_def]
      refine congrArg (fermionicQIntegral p hp2 (1 : K) (by simp)) (ContinuousMap.ext fun ξ ↦ ?_)
      simp only [g, ContinuousMap.coe_mk, TauCeti.padicIntAlgebraMap_apply]; rfl
    rw [genocchi_succ_eq_mul_euler, map_mul, map_natCast,
      show ((N : K) ^ m * (((m + 1 : ℕ) : K) * Polynomial.aeval ((a : K) / (N : K))
        (Polynomial.euler m))) / ((m + 1 : ℕ) : K) =
        (N : K) ^ m * Polynomial.aeval ((a : K) / (N : K)) (Polynomial.euler m) by
        field_simp [hm1],
      ← fermionicIntegral_add_pow (p := p) hp2 ((a : K) / (N : K)) m, hg,
      ← smul_eq_mul ((N : K) ^ m), ← map_smul]
  rw [padicGenocchiInterp_natCast_of_dvd hp2 (by simp) α ha hN hm, scaledGenocchiIntegral_def,
    hrhs]
  refine fermionicQIntegral_congr_base hp2 _ (by simp) (one_pow N) (ContinuousMap.ext fun ξ ↦ ?_)
  have hpow1 : padicQPow p (((1 : K) ^ N)⁻¹)
      (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one (by simp) N)) =
      padicQPow p (1 : K) (by simp) :=
    padicQPow_congr_base _ _ (by rw [one_pow, inv_one])
  have hbr1 : padicQBracket p ((1 : K) ^ α) (norm_zpow_sub_one_lt_one (by simp) α) =
      padicQBracket p (1 : K) (by simp) :=
    padicQBracket_congr_base _ _ (one_zpow α)
  simp only [g, ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, hpow1, hbr1,
    padicQPow_one_left, one_mul, padicQBracket_one_left, map_add, map_mul, map_natCast]
  rw [← mul_pow]; congr 1; field_simp [hNK]

/-- Explicit $p$-adic approximation lemma: for any `s : ℤ_[p]` and `k : ℕ`, there exists
`m : ℕ` with `(p - 1) ∣ (m + 1)` and `‖(m : ℤ_[p]) - s‖ ≤ (p : ℝ) ^ (-(k : ℤ))`. -/
theorem exists_natCast_dvd_add_one_sub_norm_le (s : ℤ_[p]) (k : ℕ) :
    ∃ m : ℕ, p - 1 ∣ m + 1 ∧ ‖(m : ℤ_[p]) - s‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  set r : ℕ := (PadicInt.toZModPow k s).val
  have hp2le : 2 ≤ p := hp.out.two_le
  obtain ⟨q, hq⟩ := Nat.sub_one_dvd_pow_sub_one p k
  have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
  have hpk_eq : p ^ k = (p - 1) * q + 1 := by omega
  set t : ℕ := (p - 2) * (r + 1)
  set m : ℕ := r + p ^ k * t
  have hm_dvd : p - 1 ∣ m + 1 := by
    refine ⟨(r + 1) * (1 + (p - 2) * q), ?_⟩
    have hp_eq : p - 1 = 1 + (p - 2) := by omega
    calc m + 1 = r + 1 + p ^ k * ((p - 2) * (r + 1)) := by dsimp [m, t]; ring
      _ = (r + 1) * (1 + (p - 2) * ((p - 1) * q + 1)) := by rw [hpk_eq]; ring
      _ = (r + 1) * (1 + (p - 2) + (p - 2) * q * (p - 1)) := by ring
      _ = (p - 1) * ((r + 1) * (1 + (p - 2) * q)) := by rw [← hp_eq]; ring
  have hmod : PadicInt.toZModPow k s = PadicInt.toZModPow k (m : ℤ_[p]) := by
    rw [map_natCast, show (m : ZMod (p ^ k)) = (r : ZMod (p ^ k)) by
      dsimp [m]; simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]]
    exact (ZMod.natCast_zmod_val (PadicInt.toZModPow k s)).symm
  have hdvd : (p : ℤ_[p]) ^ k ∣ (m : ℤ_[p]) - s :=
    (PadicInt.toZModPow_eq_iff_dvd_sub k).mp hmod
  obtain ⟨z, hz⟩ := hdvd
  refine ⟨m, hm_dvd, ?_⟩
  rw [hz, norm_mul, PadicInt.norm_p_pow]
  exact mul_le_of_le_one_right (zpow_nonneg (by positivity) _) (PadicInt.norm_le_one z)

/-- Density of `{s : ℤ_[p] | ∃ m : ℕ, p - 1 ∣ m + 1 ∧ (m : ℤ_[p]) = s}` in `ℤ_[p]`. -/
theorem dense_natCast_dvd_add_one :
    Dense {s : ℤ_[p] | ∃ m : ℕ, p - 1 ∣ m + 1 ∧ (m : ℤ_[p]) = s} := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  obtain ⟨m, hm, hnorm⟩ := exists_natCast_dvd_add_one_sub_norm_le x k
  refine ⟨(m : ℤ_[p]), ?_, ⟨m, hm, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact hnorm.trans_lt hk

end IntegralAndSpecializations

/-- Uniqueness principle: two continuous functions `ℤ_[p] → K` agreeing on all `m : ℕ` with
`p - 1 ∣ m + 1` coincide everywhere on `ℤ_[p]`. -/
theorem eq_of_eq_natCast_dvd_add_one {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    {f g : ℤ_[p] → K} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ m : ℕ, p - 1 ∣ m + 1 → f (m : ℤ_[p]) = g (m : ℤ_[p])) (s : ℤ_[p]) : f s = g s :=
  congrFun
    (Continuous.ext_on dense_natCast_dvd_add_one hf hg fun _ ⟨m, hm, hms⟩ ↦ hms ▸ h m hm) s

/-! ### 3. Literal-formula refutation and $p \nmid N$ divergence in $\mathbb{Q}_3$ -/

section RefutationAndDivergence

/-- The paper's literal series term from `main.tex` lines 320-325 (using $\widetilde{G}_{j, q^N}$
instead of $\widetilde{G}_{j + 1, q^N} / (j + 1)$). -/
noncomputable def literalPadicGenocchiInterpTerm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (a N : ℕ) (s : ℤ_[p]) (j : ℕ) : K :=
  TauCeti.padicIntAlgebraMap p K (mahler j s) * q ^ (α * (a : ℤ) * (j : ℤ)) *
    ((1 - q ^ (α * (N : ℤ))) / (1 - q ^ (α * (a : ℤ)))) ^ j *
    modifiedQGenocchiNumber p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α j

/-- The paper's literal `main.tex` lines 320-325 formula for $\widetilde{A}_q^{(\alpha)}$,
including the extraneous prefactor $q^{-\alpha a}$ and unshifted $\widetilde{G}_{j, q^N}$. -/
noncomputable def literalPadicGenocchiInterp (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (a N : ℕ) (ha : ¬ p ∣ a) (s : ℤ_[p]) : K :=
  TauCeti.padicIntAlgebraMap p K
      ((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ : ℤ_[p]ˣ) *
    padicQAnglePow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) (natUnitOfNotDvd p a ha) s *
    q ^ (-(α * (a : ℤ))) *
    ∑' j : ℕ, literalPadicGenocchiInterpTerm p hp2 q hq α a N s j

private lemma norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num

/-- **Counterexample to the literal $\widetilde{A}_q^{(\alpha)}$ formula (`main.tex` lines
320-332)** in $\mathbb{Q}_3$: at $p = 3, q = 4, \alpha = 1, a = 1, N = 3, m = 1$ (with $p - 1 \mid
m + 1$), the literal formula gives $1365 / 2$, whereas the repaired interpolation and target
`scaledGenocchiIntegral` both equal $-19 / 2$. -/
theorem padicGenocchiInterp_literal_ne_three_four :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      let ha : ¬ 3 ∣ 1 := by decide
      literalPadicGenocchiInterp 3 (by decide) (4 : ℚ_[3]) hq 1 1 3 ha ((1 : ℕ) : ℤ_[3]) =
        1365 / 2 ∧
      padicGenocchiInterp 3 (by decide) (4 : ℚ_[3]) hq 1 1 3 ha ((1 : ℕ) : ℤ_[3]) = -19 / 2 ∧
      scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 3 = -19 / 2 ∧
      literalPadicGenocchiInterp 3 (by decide) (4 : ℚ_[3]) hq 1 1 3 ha ((1 : ℕ) : ℤ_[3]) ≠
        scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 3 := by
  have hq := norm_four_sub_one_padic_three
  have ha : ¬ 3 ∣ 1 := by decide
  have hN : 3 ∣ 3 := by decide
  have hua1 : natUnitOfNotDvd 3 1 ha = 1 :=
    Units.ext (by rw [val_natUnitOfNotDvd, Nat.cast_one, Units.val_one])
  have hrep : padicGenocchiInterp 3 (by decide) (4 : ℚ_[3]) hq 1 1 3 ha ((1 : ℕ) : ℤ_[3]) =
      -19 / 2 := by
    rw [padicGenocchiInterp_natCast_eq_sum (by decide) hq 1 ha 3 1,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, hua1, padicQAngle_one_right, map_one]
    simp only [Nat.cast_one, inv_one, Units.val_one, map_one, one_mul, pow_one,
      Nat.choose_zero_right, pow_zero, zero_add, modifiedQGenocchiNumber_one, Nat.choose_self,
      one_add_one_eq_two, modifiedQGenocchiNumber_two]
    rw [show QAnalogue.qInt ((4 : ℚ_[3]) ^ (1 : ℤ)) 3 / QAnalogue.qInt ((4 : ℚ_[3]) ^ (1 : ℤ)) 1 =
        (1 - (4 : ℚ_[3]) ^ 3) / (1 - (4 : ℚ_[3])) from by
      simp [QAnalogue.qInt_def, Finset.sum_range_succ]; norm_num]
    norm_num
  have hlit : literalPadicGenocchiInterp 3 (by decide) (4 : ℚ_[3]) hq 1 1 3 ha ((1 : ℕ) : ℤ_[3]) =
      1365 / 2 := by
    have hm1 : mahler (p := 3) 1 (1 : ℤ_[3]) = 1 := by
      rw [← Nat.cast_one (R := ℤ_[3]), mahler_natCast_eq]; norm_num
    rw [literalPadicGenocchiInterp, tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, padicQAnglePow_natCast, hua1, padicQAngle_one_right, map_one]
      simp only [literalPadicGenocchiInterpTerm, Nat.cast_one, hm1, inv_one,
        Units.val_one, map_one, one_mul, pow_one, Nat.cast_zero,
        modifiedQGenocchiNumber_zero, mul_zero, modifiedQGenocchiNumber_one]
      norm_num
    · intro j hj
      rw [literalPadicGenocchiInterpTerm, mahler_natCast_eq,
        Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hj), Nat.cast_zero, map_zero,
        zero_mul, zero_mul, zero_mul]
  have hsc : scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 3 = -19 / 2 :=
    (padicGenocchiInterp_natCast_of_dvd (by decide) hq 1 ha hN (by decide)).symm.trans hrep
  refine ⟨hq, hlit, hrep, hsc, ?_⟩
  rw [hlit, hsc]; norm_num

private lemma mahler_neg_one {p : ℕ} [Fact p.Prime] (j : ℕ) :
    mahler j (-1 : ℤ_[p]) = (-1 : ℤ_[p]) ^ j := by
  rw [mahler_apply, Ring.choose_neg (1 : ℤ_[p]) j]
  cases j with
  | zero => simp
  | succ k =>
    rw [show (1 : ℤ_[p]) + ((k + 1 : ℕ) : ℤ_[p]) - 1 = ((k + 1 : ℕ) : ℤ_[p]) by push_cast; ring,
      Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Units.smul_def, zsmul_one,
      Int.cast_negOnePow_natCast]

private lemma zmod_three_pow_two_mul_add_one (z : ZMod 3) (m : ℕ) : z ^ (2 * m + 1) = z := by
  have hz3 : ∀ x : ZMod 3, x ^ 3 = x := by decide
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, ih, ← pow_succ', hz3]

private lemma norm_fermionicQIntegral_bracket_odd_padic_three (hq : ‖(4 : ℚ_[3]) - 1‖ < 1)
    (m : ℕ) :
    ‖fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ 2) (norm_pow_sub_one_lt_one hq 2)
        (padicQPow 3 (((4 : ℚ_[3]) ^ 2)⁻¹)
            (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq 2)) *
          (padicQBracket 3 (((4 : ℚ_[3]) ^ 2) ^ (1 : ℤ))
            (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq 2) 1)) ^ (2 * m + 1))‖ = 1 := by
  set q16 : ℚ_[3] := (4 : ℚ_[3]) ^ 2
  have hq16_norm : ‖q16 - 1‖ = 1 / 3 := by
    have h15 : q16 - 1 = ((3 : ℕ) : ℚ_[3]) * (5 : ℚ_[3]) := by dsimp [q16]; norm_num
    have h5 : ‖(5 : ℚ_[3])‖ = 1 :=
      mod_cast (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 5)).mpr (by decide)
    rw [h15, norm_mul, Padic.norm_p, h5, mul_one]; norm_num
  have hq16 : ‖q16 - 1‖ < 1 := by rw [hq16_norm]; norm_num
  have hqb1 : padicQBracket 3 (((4 : ℚ_[3]) ^ 2) ^ (1 : ℤ))
      (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq 2) 1) = padicQBracket 3 q16 hq16 :=
    padicQBracket_congr_base _ _ (zpow_one q16)
  rw [hqb1]
  set fq : C(ℤ_[3], ℚ_[3]) :=
    padicQPow 3 q16⁻¹ (norm_inv_sub_one_lt_one hq16) * (padicQBracket 3 q16 hq16) ^ (2 * m + 1)
  set id3 : C(ℤ_[3], ℚ_[3]) := ⟨fun ξ ↦ (ξ : ℚ_[3]), isEmbedding_coe_ringHom.continuous⟩
  have htarget : ‖fermionicIntegral 3 (by decide) (K := ℚ_[3]) id3‖ = 1 := by
    rw [fermionicIntegral_id_padic_three.1, norm_div, norm_neg, norm_one]
    have h2 : ‖(2 : ℚ_[3])‖ = 1 := norm_two_eq_one_of_ne_two (p := 3) (by decide)
    rw [h2, div_one]
  have hdiff : ‖fermionicQIntegral 3 (by decide) q16 hq16 fq -
      fermionicIntegral 3 (by decide) (K := ℚ_[3]) id3‖ ≤ 1 / 3 := by
    rw [show fermionicQIntegral 3 (by decide) q16 hq16 fq -
        fermionicIntegral 3 (by decide) (K := ℚ_[3]) id3 =
      (fermionicQIntegral 3 (by decide) q16 hq16 fq -
        fermionicIntegral 3 (by decide) (K := ℚ_[3]) fq) +
        fermionicIntegral 3 (by decide) (K := ℚ_[3]) (fq - id3) by
      rw [map_sub]; abel]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · have hfq1 : ‖fq‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun ξ ↦ by
        simp only [fq, ContinuousMap.mul_apply, ContinuousMap.pow_apply, norm_mul,
          norm_padicQPow_eq_one, one_mul, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (norm_padicQBracket_le_one _ ξ)
      exact (norm_fermionicQIntegral_sub_fermionicIntegral_le (by decide) hq16 fq).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hfq1).trans (by rw [hq16_norm]))
    · refine (norm_fermionicIntegral_le (by decide) (fq - id3)).trans <|
        (ContinuousMap.norm_le _ (by positivity)).mpr fun ξ ↦ ?_
      simp only [fq, id3, ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply]
      change ‖padicQPow 3 q16⁻¹ (norm_inv_sub_one_lt_one hq16) ξ *
          (padicQBracket 3 q16 hq16 ξ) ^ (2 * m + 1) - (ξ : ℚ_[3])‖ ≤ 1 / 3
      set a := padicQPow 3 q16⁻¹ (norm_inv_sub_one_lt_one hq16) ξ
      set b := padicQBracket 3 q16 hq16 ξ
      have ha1 : ‖a - 1‖ ≤ 1 / 3 := by
        have h := norm_padicQPow_sub_one_le (norm_inv_sub_one_lt_one hq16) ξ
        rwa [norm_inv_sub_one_eq hq16, hq16_norm] at h
      have hbξ : ‖b - (ξ : ℚ_[3])‖ ≤ 1 / 3 := by
        have h := norm_padicQBracket_sub_le hq16 ξ
        simpa only [TauCeti.padicIntAlgebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          hq16_norm] using h
      have hb1 : ‖b‖ ≤ 1 := norm_padicQBracket_le_one hq16 ξ
      have hξpow : ‖(ξ : ℚ_[3]) ^ (2 * m + 1) - (ξ : ℚ_[3])‖ ≤ 1 / 3 := by
        have hpow_mod : toZMod (ξ ^ (2 * m + 1) - ξ) = (0 : ZMod 3) := by
          rw [map_sub, map_pow, zmod_three_pow_two_mul_add_one, sub_self]
        obtain ⟨w, hw⟩ := (PadicInt.toZMod_eq_zero_iff_dvd (ξ ^ (2 * m + 1) - ξ)).mp hpow_mod
        have hcast : ((ξ : ℚ_[3]) ^ (2 * m + 1) - (ξ : ℚ_[3])) =
            ((3 : ℕ) : ℚ_[3]) * (w : ℚ_[3]) := by
          have h' := congrArg ((↑) : ℤ_[3] → ℚ_[3]) hw
          push_cast at h'
          exact h'
        rw [hcast, norm_mul, Padic.norm_p]
        exact (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one w)).trans (by norm_num)
      have hbpow : ‖b ^ (2 * m + 1) - (ξ : ℚ_[3]) ^ (2 * m + 1)‖ ≤ 1 / 3 := by
        have hsub : ∀ k : ℕ, ‖b ^ k - (ξ : ℚ_[3]) ^ k‖ ≤ 1 / 3 := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            have hbk : ‖b ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb1
            rw [show b ^ (k + 1) - (ξ : ℚ_[3]) ^ (k + 1) =
              (b - (ξ : ℚ_[3])) * b ^ k + (ξ : ℚ_[3]) * (b ^ k - (ξ : ℚ_[3]) ^ k) by ring]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
            · calc ‖(b - (ξ : ℚ_[3])) * b ^ k‖
                  = ‖b - (ξ : ℚ_[3])‖ * ‖b ^ k‖ := norm_mul _ _
                _ ≤ ‖b - (ξ : ℚ_[3])‖ * 1 := mul_le_mul_of_nonneg_left hbk (norm_nonneg _)
                _ = ‖b - (ξ : ℚ_[3])‖ := mul_one _
                _ ≤ 1 / 3 := hbξ
            · calc ‖(ξ : ℚ_[3]) * (b ^ k - (ξ : ℚ_[3]) ^ k)‖
                  = ‖(ξ : ℚ_[3])‖ * ‖b ^ k - (ξ : ℚ_[3]) ^ k‖ := norm_mul _ _
                _ ≤ 1 * ‖b ^ k - (ξ : ℚ_[3]) ^ k‖ :=
                    mul_le_mul_of_nonneg_right (PadicInt.norm_le_one ξ) (norm_nonneg _)
                _ = ‖b ^ k - (ξ : ℚ_[3]) ^ k‖ := one_mul _
                _ ≤ 1 / 3 := ih
        exact hsub (2 * m + 1)
      have hbm : ‖b ^ (2 * m + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb1
      rw [show a * b ^ (2 * m + 1) - (ξ : ℚ_[3]) =
        (a - 1) * b ^ (2 * m + 1) + (b ^ (2 * m + 1) - (ξ : ℚ_[3]) ^ (2 * m + 1)) +
          ((ξ : ℚ_[3]) ^ (2 * m + 1) - (ξ : ℚ_[3])) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hbpow)) hξpow)
      calc ‖(a - 1) * b ^ (2 * m + 1)‖
          = ‖a - 1‖ * ‖b ^ (2 * m + 1)‖ := norm_mul _ _
        _ ≤ ‖a - 1‖ * 1 := mul_le_mul_of_nonneg_left hbm (norm_nonneg _)
        _ = ‖a - 1‖ := mul_one _
        _ ≤ 1 / 3 := ha1
  have hlt : ‖fermionicQIntegral 3 (by decide) q16 hq16 fq -
      fermionicIntegral 3 (by decide) (K := ℚ_[3]) id3‖ <
      ‖fermionicIntegral 3 (by decide) (K := ℚ_[3]) id3‖ := by
    rw [htarget]; exact hdiff.trans_lt (by norm_num)
  rw [show fermionicQIntegral 3 (by decide) q16 hq16 fq =
      fermionicIntegral 3 (by decide) (K := ℚ_[3]) id3 +
        (fermionicQIntegral 3 (by decide) q16 hq16 fq -
          fermionicIntegral 3 (by decide) (K := ℚ_[3]) id3) by ring,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, htarget]

/-- **Sharpness of $p \mid N$ (repaired series)**: when $p = 3, q = 4, \alpha = 1, a = 1, N = 2$
(so $3 \nmid N$) and $s = -1 \in \mathbb{Z}_3$, the series `padicGenocchiInterpTerm` does not
converge in $\mathbb{Q}_3$ (its odd-index terms have norm $1$). -/
theorem not_summable_padicGenocchiInterpTerm_three_two :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      ¬ Summable (padicGenocchiInterpTerm 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 (-1 : ℤ_[3])) := by
  have hq := norm_four_sub_one_padic_three
  refine ⟨hq, fun hsum ↦ ?_⟩
  have h0 := hsum.tendsto_atTop_zero
  have hnorm0 : Tendsto (fun j : ℕ ↦
      ‖padicGenocchiInterpTerm 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 (-1 : ℤ_[3]) j‖) atTop
      (𝓝 0) := by simpa only [norm_zero] using h0.norm
  rw [Metric.tendsto_atTop] at hnorm0
  obtain ⟨M, hM⟩ := hnorm0 (1 / 2) (by norm_num)
  have hodd : ‖padicGenocchiInterpTerm 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 (-1 : ℤ_[3])
      (2 * M + 1)‖ = 1 := by
    rw [padicGenocchiInterpTerm_eq_integral (by decide) hq 1 1 2 (-1 : ℤ_[3]) (2 * M + 1),
      mahler_neg_one, norm_mul, norm_mul, norm_mul, norm_pow,
      TauCeti.norm_padicIntAlgebraMap, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_eq_one_of_norm_sub_one_lt_one (norm_zpow_sub_one_lt_one hq _), one_mul,
      show QAnalogue.qInt ((4 : ℚ_[3]) ^ (1 : ℤ)) 2 / QAnalogue.qInt ((4 : ℚ_[3]) ^ (1 : ℤ)) 1 =
        (5 : ℚ_[3]) by simp [QAnalogue.qInt_def, Finset.sum_range_succ]; norm_num,
      show ‖(5 : ℚ_[3])‖ = 1 from
        mod_cast (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 5)).mpr (by decide),
      one_pow, one_mul]
    exact norm_fermionicQIntegral_bracket_odd_padic_three hq M
  have hlt := hM (2 * M + 1) (by omega)
  rw [dist_zero_right, norm_norm, hodd] at hlt
  norm_num at hlt

/-- **Sharpness of $p \mid N$ (literal series)**: when $p = 3, q = 4, \alpha = 1, a = 1, N = 2$
and $s = -1$, `literalPadicGenocchiInterpTerm` likewise fails to converge in $\mathbb{Q}_3$ (its
terms at $j = 6 M + 2$ have norm $1$). -/
theorem not_summable_literalPadicGenocchiInterpTerm_three_two :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      ¬ Summable
        (literalPadicGenocchiInterpTerm 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 (-1 : ℤ_[3])) := by
  have hq := norm_four_sub_one_padic_three
  refine ⟨hq, fun hsum ↦ ?_⟩
  have h0 := hsum.tendsto_atTop_zero
  have hnorm0 : Tendsto (fun j : ℕ ↦
      ‖literalPadicGenocchiInterpTerm 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 (-1 : ℤ_[3]) j‖) atTop
      (𝓝 0) := by simpa only [norm_zero] using h0.norm
  rw [Metric.tendsto_atTop] at hnorm0
  obtain ⟨M, hM⟩ := hnorm0 (1 / 2) (by norm_num)
  have hj : ‖literalPadicGenocchiInterpTerm 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 (-1 : ℤ_[3])
      (6 * M + 2)‖ = 1 := by
    rw [literalPadicGenocchiInterpTerm, mahler_neg_one, norm_mul, norm_mul, norm_mul, norm_pow,
      TauCeti.norm_padicIntAlgebraMap, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_eq_one_of_norm_sub_one_lt_one (norm_zpow_sub_one_lt_one hq _), one_mul,
      show (1 - (4 : ℚ_[3]) ^ ((1 : ℤ) * ((2 : ℕ) : ℤ))) /
          (1 - (4 : ℚ_[3]) ^ ((1 : ℤ) * ((1 : ℕ) : ℤ))) = (5 : ℚ_[3]) by norm_num,
      show ‖(5 : ℚ_[3])‖ = 1 from
        mod_cast (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 5)).mpr (by decide),
      one_pow, one_mul, show 6 * M + 2 = (6 * M + 1) + 1 by omega, modifiedQGenocchiNumber_succ,
      norm_mul]
    have hcoeff : ‖(((6 * M + 1) + 1 : ℕ) : ℚ_[3])‖ = 1 :=
      mod_cast (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 6 * M + 2)).mpr
        ((Fact.out : Nat.Prime 3).coprime_iff_not_dvd.mpr (by rintro ⟨t, ht⟩; omega))
    rw [hcoeff, one_mul, show 6 * M + 1 = 2 * (3 * M) + 1 by omega]
    exact norm_fermionicQIntegral_bracket_odd_padic_three hq (3 * M)
  have hlt := hM (6 * M + 2) (by omega)
  rw [dist_zero_right, norm_norm, hj] at hlt
  norm_num at hlt

end RefutationAndDivergence

end Papers.arxiv_1211_2350
