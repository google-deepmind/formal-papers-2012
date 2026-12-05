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

public import Papers.arxiv_1211_2350.WeightedDistribution

/-!
# Scaled $q$-Genocchi Integral Kernel, Prime Distribution, and $p$-Punctured Split

For an odd prime $p \ne 2$, a complete ultrametric normed field extension $K / \mathbb{Q}_p$,
$q \in K$ with $\lVert q - 1 \rVert < 1$, and integer weight $\alpha \in \mathbb{Z}$, this module
formalizes the scaled $q$-Genocchi integral kernel and its prime-$p$ and $p$-punctured split
identities from Section 2 (lines 333-340, 426-476) of Serkan Araci, Mehmet Acikgoz, and Ayhan
Esi, *"A note on the $q$-Dedekind-type Daehee-Changhee sums with weight $\alpha$ arising from
modified $q$-Genocchi polynomials with weight $\alpha$"*, `arXiv:1211.2350v1`, under standard
Lean axioms:

1. **Scaled $q$-Genocchi integral kernel** (`scaledGenocchiIntegral`): the division-free kernel
   $\int_{\mathbb{Z}_p} (q^N)^{-\xi} [a + N \xi]_{q^\alpha}^m \,\mathrm{d}\mu_{-q^N}(\xi)$
   modeling $[N]_{q^\alpha}^m \int_{\mathbb{Z}_p} q^{-N \xi} [\xi + a / N]_{q^{\alpha N}}^m \,
   \mathrm{d}\mu_{-q^N}(\xi)$, together with its rational-quotient form
   (`scaledGenocchiIntegral_eq_mul_div`) and prime-rescaling factorization
   (`scaledGenocchiIntegral_mul_prime`).
2. **Prime-$p$ distribution and $p$-punctured split** (`scaledGenocchiIntegral_distribution_prime`,
   `padicPuncturedIndex`, `invModNat`, `scaledGenocchiIntegral_punctured_sum`,
   `scaledGenocchiIntegral_punctured_sum_qInt`): when $p \nmid N$, isolating the unique residue
   $i_0 < p$ with $p \mid (a + i_0 N)$ yields the modular inverse $(p^{-1} a)_N = (a + i_0 N) / p$
   and the sharp $p$-punctured split identity, paired with a $\mathbb{Q}_3$ discrepancy witness at
   $p = 3, N = 2, a = 1, m = 1, \alpha = 1, q = 4$
   (`scaledGenocchiIntegral_punctured_three_four_discrepancy`).

## Main declarations

* `Papers.arxiv_1211_2350.scaledGenocchiIntegral`,
  `Papers.arxiv_1211_2350.scaledGenocchiIntegral_eq_mul_div`,
  `Papers.arxiv_1211_2350.scaledGenocchiIntegral_mul_prime`: scaled $q$-Genocchi integral kernel
  and its rational-quotient and $p$-rescaling identities.
* `Papers.arxiv_1211_2350.scaledGenocchiIntegral_distribution_prime`,
  `Papers.arxiv_1211_2350.padicPuncturedIndex`, `Papers.arxiv_1211_2350.invModNat`,
  `Papers.arxiv_1211_2350.invModNat_mul_mod_eq`,
  `Papers.arxiv_1211_2350.scaledGenocchiIntegral_punctured_sum`,
  `Papers.arxiv_1211_2350.scaledGenocchiIntegral_punctured_sum_qInt`,
  `Papers.arxiv_1211_2350.scaledGenocchiIntegral_punctured_three_four_discrepancy`: prime-$p$
  distribution law, modular-inverse arithmetic, sharp $p$-punctured split identity, and
  $\mathbb{Q}_3$ discrepancy witness.

## Source correspondence

- `main.tex` (`arXiv:1211.2350v1`, Section 2, lines 333-340 and
  426-476):
  - Scaled $q$-Genocchi integral kernel (`lines 333-340`): `scaledGenocchiIntegral`,
    `scaledGenocchiIntegral_def`, `scaledGenocchiIntegral_eq_mul_div`,
    `scaledGenocchiIntegral_mul_prime`.
  - Eq. (2.3) (`\label{equation 8}`, `lines 428-445`):
    `scaledGenocchiIntegral_distribution_prime`.
  - Modular inverse $(p^{-1} a)_N$ and $p$-punctured split identity (`lines 450-476`):
    `padicPuncturedIndex`, `padicPuncturedIndex_lt`, `dvd_add_mul_padicPuncturedIndex`,
    `eq_padicPuncturedIndex_of_dvd`, `invModNat`, `invModNat_def`, `mul_invModNat_eq`,
    `invModNat_lt`, `mul_invModNat_modEq`, `eq_invModNat_of_modEq`, `invModNat_mul_mod_eq`,
    `scaledGenocchiIntegral_punctured_sum`, `scaledGenocchiIntegral_punctured_sum_qInt`,
    `scaledGenocchiIntegral_punctured_three_four_discrepancy`.

## Formalization Notes

- **Section 2, $p$-punctured integral difference (`main.tex` lines 457-473, `arXiv:1211.2350v1`)**:
  isolating the unique index $i_0 < p$ with $p \mid (a + i_0 N)$ from `\label{equation 8}` produces
  the subtracted term $(-1)^{i_0} \frac{1 + q^N}{1 + q^{N p}} I(p (p^{-1} a)_N, p N, q^{p N})$
  with integrand factor $q^{-\xi p N}$ (`scaledGenocchiIntegral_punctured_sum`). The displayed
  difference in lines 458-473 omits $(-1)^{i_0}$ and $\frac{1 + q^N}{1 + q^{N p}}$ and writes
  $q^{-\xi N}$ in place of $q^{-\xi p N}$; at $p = 3, N = 2, a = 1, m = 1, \alpha = 1,
  q = 4 \in \mathbb{Q}_3$, the punctured sum equals $-1023 / 241$, whereas $I(1, 2) - I(3, 6) =
  660$ (`scaledGenocchiIntegral_punctured_three_four_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_1211_2350

open PadicInt

/-! ### 1. Scaled $q$-Genocchi integral kernel and prime distribution -/

section ScaledGenocchiIntegral

/-- **Scaled $q$-Genocchi integral kernel**
$\int_{\mathbb{Z}_p} (q^N)^{-\xi} [a + N \xi]_{q^\alpha}^m \,\mathrm{d}\mu_{-q^N}(\xi)$,
providing the division-free formulation of
$[N]_{q^\alpha}^m \int_{\mathbb{Z}_p} q^{-N \xi} [\xi + a / N]_{q^{\alpha N}}^m \,
\mathrm{d}\mu_{-q^N}(\xi)$ valid for all $a, N, m \in \mathbb{N}$ (including $p \mid N$ and
$q^\alpha = 1$). -/
noncomputable def scaledGenocchiIntegral (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖q - 1‖ < 1) (α : ℤ) (m a N : ℕ) : K :=
  fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N)
    (padicQPow p ((q ^ N)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq N)) *
      ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
        ⟨fun ξ ↦ (a : ℤ_[p]) + (N : ℤ_[p]) * ξ, by fun_prop⟩) ^ m)

/-- Definitional unfolding of `scaledGenocchiIntegral`. -/
theorem scaledGenocchiIntegral_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K) (hq : ‖q - 1‖ < 1)
    (α : ℤ) (m a N : ℕ) :
    scaledGenocchiIntegral p hp2 q hq α m a N =
      fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N)
        (padicQPow p ((q ^ N)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq N)) *
          ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
            ⟨fun ξ ↦ (a : ℤ_[p]) + (N : ℤ_[p]) * ξ, by fun_prop⟩) ^ m) := rfl

section DistributionIdentities
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Rational-quotient representation of `scaledGenocchiIntegral` when `q ^ α ≠ 1` and
`q ^ (α * N) ≠ 1`:
`scaledGenocchiIntegral p hp2 q hq α m a N = ((1 - q ^ (α * N)) / (1 - q ^ α)) ^ m *
  ∫_{ℤ_p} (q^N)^{-ξ} ((1 - (q^α)^{a + N ξ}) / (1 - q^{α N}))^m dμ_{-q^N}(ξ)`. -/
theorem scaledGenocchiIntegral_eq_mul_div (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    (m a N : ℕ) (hα : q ^ α ≠ 1) (hαN : q ^ (α * (N : ℤ)) ≠ 1) :
    scaledGenocchiIntegral p hp2 q hq α m a N =
      ((1 - q ^ (α * (N : ℤ))) / (1 - q ^ α)) ^ m *
        fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N)
          (padicQPow p ((q ^ N)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq N)) *
            ⟨fun ξ ↦ ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
                ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ)) / (1 - q ^ (α * (N : ℤ)))) ^ m,
              by fun_prop⟩) := by
  have h1 : 1 - q ^ α ≠ 0 := sub_ne_zero.mpr hα.symm
  have h2 : 1 - q ^ (α * (N : ℤ)) ≠ 0 := sub_ne_zero.mpr hαN.symm
  have hconst : ((1 - q ^ (α * (N : ℤ))) / (1 - q ^ α)) ^ m *
        fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N)
          (padicQPow p ((q ^ N)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq N)) *
            ⟨fun ξ ↦ ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
                ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ)) / (1 - q ^ (α * (N : ℤ)))) ^ m,
              by fun_prop⟩) =
      fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N)
        (((1 - q ^ (α * (N : ℤ))) / (1 - q ^ α)) ^ m •
          (padicQPow p ((q ^ N)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq N)) *
            ⟨fun ξ ↦ ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
                ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ)) / (1 - q ^ (α * (N : ℤ)))) ^ m,
              by fun_prop⟩)) := by
    rw [map_smul, smul_eq_mul]
  rw [scaledGenocchiIntegral_def, hconst]
  refine congrArg (fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N)) ?_
  ext ξ
  simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
  have hbr : padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
      ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ) =
      ((1 - q ^ (α * (N : ℤ))) / (1 - q ^ α)) *
        ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
          ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ)) / (1 - q ^ (α * (N : ℤ)))) := by
    have htel := (one_sub_mul_padicQBracket (p := p) (q ^ α) (norm_zpow_sub_one_lt_one hq α)
      ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ)).symm
    field_simp
    linear_combination -htel
  rw [hbr, mul_pow]; ring

/-- Prime-scaling factorization of `scaledGenocchiIntegral`:
`scaledGenocchiIntegral p hp2 q hq α m (p * x) (p * N) =
  [p]_{q^α} ^ m * scaledGenocchiIntegral p hp2 (q ^ p) _ α m x N`. -/
theorem scaledGenocchiIntegral_mul_prime (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    (m x N : ℕ) :
    scaledGenocchiIntegral p hp2 q hq α m (p * x) (p * N) =
      QAnalogue.qInt (q ^ α) p ^ m *
        scaledGenocchiIntegral p hp2 (q ^ p) (norm_pow_sub_one_lt_one hq p) α m x N := by
  have hqpN : (q ^ p) ^ N = q ^ (p * N) := (pow_mul q p N).symm
  have hqαp : (q ^ p) ^ α = (q ^ α) ^ p := by
    rw [← zpow_natCast q p, ← zpow_mul, mul_comm (p : ℤ) α, zpow_mul, zpow_natCast]
  rw [scaledGenocchiIntegral_def, scaledGenocchiIntegral_def]
  have hconst : QAnalogue.qInt (q ^ α) p ^ m *
        fermionicQIntegral p hp2 ((q ^ p) ^ N)
          (norm_pow_sub_one_lt_one (norm_pow_sub_one_lt_one hq p) N)
          (padicQPow p (((q ^ p) ^ N)⁻¹)
              (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one (norm_pow_sub_one_lt_one hq p) N)) *
            ((padicQBracket p ((q ^ p) ^ α)
              (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq p) α)).comp
              ⟨fun ξ ↦ (x : ℤ_[p]) + (N : ℤ_[p]) * ξ, by fun_prop⟩) ^ m) =
      fermionicQIntegral p hp2 ((q ^ p) ^ N)
          (norm_pow_sub_one_lt_one (norm_pow_sub_one_lt_one hq p) N)
          (QAnalogue.qInt (q ^ α) p ^ m •
            (padicQPow p (((q ^ p) ^ N)⁻¹)
              (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one (norm_pow_sub_one_lt_one hq p) N)) *
              ((padicQBracket p ((q ^ p) ^ α)
                (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq p) α)).comp
                ⟨fun ξ ↦ (x : ℤ_[p]) + (N : ℤ_[p]) * ξ, by fun_prop⟩) ^ m)) := by
    rw [map_smul, smul_eq_mul]
  rw [hconst]
  refine fermionicQIntegral_congr_base hp2 _ _ hqpN.symm (ContinuousMap.ext fun ξ ↦ ?_)
  simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
  have harg : ((p * x : ℕ) : ℤ_[p]) + ((p * N : ℕ) : ℤ_[p]) * ξ =
      (p : ℤ_[p]) * ((x : ℤ_[p]) + (N : ℤ_[p]) * ξ) := by
    push_cast; ring
  have hbr : padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
      (((p * x : ℕ) : ℤ_[p]) + ((p * N : ℕ) : ℤ_[p]) * ξ) =
      QAnalogue.qInt (q ^ α) p *
        padicQBracket p ((q ^ p) ^ α)
          (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq p) α)
          ((x : ℤ_[p]) + (N : ℤ_[p]) * ξ) := by
    rw [harg, padicQBracket_natCast_mul (norm_zpow_sub_one_lt_one hq α) p]
    congr 1
    exact congrFun (congrArg DFunLike.coe (padicQBracket_congr_base _ _ hqαp.symm)) _
  have hpow : padicQPow p ((q ^ (p * N))⁻¹)
        (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq (p * N))) ξ =
      padicQPow p (((q ^ p) ^ N)⁻¹)
        (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one (norm_pow_sub_one_lt_one hq p) N)) ξ :=
    congrFun (congrArg DFunLike.coe (padicQPow_congr_base _ _ (congrArg Inv.inv hqpN.symm))) ξ
  rw [hbr, hpow, mul_pow]; ring

/-- **Prime-$p$ distribution identity (Eq. (2.3)) for `scaledGenocchiIntegral`**: for every odd
prime `p`, `‖q - 1‖ < 1`, weight `α : ℤ`, and `m a N : ℕ`,
`scaledGenocchiIntegral p hp2 q hq α m a N = ((1 + q ^ N) / (1 + q ^ (N * p))) *
  ∑ i ∈ range p, (-1)^i * scaledGenocchiIntegral p hp2 q hq α m (a + i * N) (p * N)`. -/
theorem scaledGenocchiIntegral_distribution_prime (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ) (m a N : ℕ) :
    scaledGenocchiIntegral p hp2 q hq α m a N =
      ((1 + q ^ N) / (1 + q ^ (N * p))) * ∑ i ∈ Finset.range p, (-1 : K) ^ i *
        scaledGenocchiIntegral p hp2 q hq α m (a + i * N) (p * N) := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hqN : ‖q ^ N - 1‖ < 1 := norm_pow_sub_one_lt_one hq N
  have hdist := fermionicQIntegral_distribution_odd (p := p) hp2 hodd hqN
    (padicQPow p ((q ^ N)⁻¹) (norm_inv_sub_one_lt_one hqN) *
      ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
        ⟨fun ξ ↦ (a : ℤ_[p]) + (N : ℤ_[p]) * ξ, by fun_prop⟩) ^ m)
  rw [scaledGenocchiIntegral_def, hdist, smul_eq_mul]
  have hqNp : (q ^ N) ^ p = q ^ (p * N) := by rw [← pow_mul, mul_comm N p]
  have hqNp' : (q ^ N) ^ p = q ^ (N * p) := (pow_mul q N p).symm
  rw [show (1 + q ^ N) / (1 + (q ^ N) ^ p) = (1 + q ^ N) / (1 + q ^ (N * p)) by rw [hqNp']]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scaledGenocchiIntegral_def, smul_eq_mul, ← smul_eq_mul ((-(q ^ N)) ^ i), ← map_smul,
    ← smul_eq_mul ((-1 : K) ^ i), ← map_smul]
  refine fermionicQIntegral_congr_base hp2 _ _ hqNp (ContinuousMap.ext fun ξ ↦ ?_)
  simp only [ContinuousMap.smul_apply, ContinuousMap.comp_apply, ContinuousMap.mul_apply,
    ContinuousMap.pow_apply, ContinuousMap.coe_mk, smul_eq_mul]
  have hqN0 : q ^ N ≠ 0 := ne_zero_of_norm_sub_one_lt_one hqN
  have hpow : (-(q ^ N)) ^ i * padicQPow p ((q ^ N)⁻¹) (norm_inv_sub_one_lt_one hqN)
        ((i : ℤ_[p]) + (p : ℤ_[p]) * ξ) =
      (-1 : K) ^ i * padicQPow p ((q ^ (p * N))⁻¹)
        (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq (p * N))) ξ := by
    have hscale : padicQPow p ((q ^ N)⁻¹) (norm_inv_sub_one_lt_one hqN) ((p : ℤ_[p]) * ξ) =
        padicQPow p ((q ^ (p * N))⁻¹)
          (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq (p * N))) ξ := by
      have h1 := padicQPow_zpow_left (p := p) (norm_inv_sub_one_lt_one hqN) (p : ℤ)
        (hm := by
          simpa only [zpow_natCast, inv_pow, ← pow_mul, mul_comm N p] using
            norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq (p * N))) ξ
      have h2 : (((q ^ N)⁻¹) ^ (p : ℤ)) = (q ^ (p * N))⁻¹ := by
        rw [zpow_natCast, inv_pow, ← pow_mul, mul_comm N p]
      rw [Int.cast_natCast] at h1
      rw [← h1]
      exact congrFun (congrArg DFunLike.coe (padicQPow_congr_base _ _ h2)) _
    rw [padicQPow_add, padicQPow_natCast, hscale, neg_eq_neg_one_mul (q ^ N), mul_pow, inv_pow]
    calc (-1 : K) ^ i * (q ^ N) ^ i * (((q ^ N) ^ i)⁻¹ *
          padicQPow p ((q ^ (p * N))⁻¹)
            (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq (p * N))) ξ)
        = (-1 : K) ^ i * ((q ^ N) ^ i * ((q ^ N) ^ i)⁻¹) *
            padicQPow p ((q ^ (p * N))⁻¹)
              (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq (p * N))) ξ := by ring
      _ = (-1 : K) ^ i * padicQPow p ((q ^ (p * N))⁻¹)
            (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq (p * N))) ξ := by
          rw [mul_inv_cancel₀ (pow_ne_zero i hqN0), mul_one]
  have harg : (a : ℤ_[p]) + (N : ℤ_[p]) * ((i : ℤ_[p]) + (p : ℤ_[p]) * ξ) =
      ((a + i * N : ℕ) : ℤ_[p]) + ((p * N : ℕ) : ℤ_[p]) * ξ := by
    push_cast; ring
  rw [harg, ← mul_assoc, hpow, mul_assoc]

end DistributionIdentities

end ScaledGenocchiIntegral

/-! ### 2. Modular-inverse helpers and the sharp $p$-punctured split identity -/

section PadicPuncturedSplit

/-- Unique residue `i < p` such that `p ∣ a + i * N`, defined whenever `p` is prime and
`¬ p ∣ N`. -/
def padicPuncturedIndex (p a N : ℕ) [Fact p.Prime] (_hN : ¬ p ∣ N) : ℕ :=
  ((-(a : ZMod p)) * (N : ZMod p)⁻¹).val

/-- Definitional unfolding of `padicPuncturedIndex`. -/
theorem padicPuncturedIndex_def (p a N : ℕ) [Fact p.Prime] (hN : ¬ p ∣ N) :
    padicPuncturedIndex p a N hN = ((-(a : ZMod p)) * (N : ZMod p)⁻¹).val := rfl

section PuncturedArithmetic
variable {p : ℕ} [hp : Fact p.Prime]

/-- Strict upper bound `padicPuncturedIndex p a N hN < p`. -/
theorem padicPuncturedIndex_lt (a N : ℕ) (hN : ¬ p ∣ N) :
    padicPuncturedIndex p a N hN < p :=
  ZMod.val_lt _

/-- Divisibility property `p ∣ a + padicPuncturedIndex p a N hN * N`. -/
theorem dvd_add_mul_padicPuncturedIndex (a N : ℕ) (hN : ¬ p ∣ N) :
    p ∣ a + padicPuncturedIndex p a N hN * N := by
  have hN0 : (N : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, padicPuncturedIndex_def,
    ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hN0, mul_one, add_neg_cancel]

/-- Uniqueness of `padicPuncturedIndex`: any `i < p` with `p ∣ a + i * N` equals
`padicPuncturedIndex p a N hN`. -/
theorem eq_padicPuncturedIndex_of_dvd {a N i : ℕ} (hN : ¬ p ∣ N) (hi : i < p)
    (hdvd : p ∣ a + i * N) : i = padicPuncturedIndex p a N hN := by
  have hN0 : (N : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hmod : (a : ZMod p) + (i : ZMod p) * (N : ZMod p) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul] using (ZMod.natCast_eq_zero_iff (a + i * N) p).mpr hdvd
  have him : (i : ZMod p) = (-(a : ZMod p)) * (N : ZMod p)⁻¹ := by
    apply mul_right_cancel₀ hN0
    rw [mul_assoc, inv_mul_cancel₀ hN0, mul_one]
    exact eq_neg_of_add_eq_zero_right hmod
  rw [padicPuncturedIndex_def, ← him, ZMod.val_natCast_of_lt hi]

end PuncturedArithmetic

/-- The unique representative `(p⁻¹ a)_N` in `[0, N)` satisfying `p * x ≡ a [MOD N]`, computed
explicitly as `(a + padicPuncturedIndex p a N hN * N) / p`. -/
def invModNat (p a N : ℕ) [Fact p.Prime] (hN : ¬ p ∣ N) : ℕ :=
  (a + padicPuncturedIndex p a N hN * N) / p

/-- Definitional unfolding of `invModNat`. -/
theorem invModNat_def (p a N : ℕ) [Fact p.Prime] (hN : ¬ p ∣ N) :
    invModNat p a N hN = (a + padicPuncturedIndex p a N hN * N) / p := rfl

section InvModNatAPI
variable {p : ℕ} [hp : Fact p.Prime]

/-- Exact division identity `p * invModNat p a N hN = a + padicPuncturedIndex p a N hN * N`. -/
theorem mul_invModNat_eq (a N : ℕ) (hN : ¬ p ∣ N) :
    p * invModNat p a N hN = a + padicPuncturedIndex p a N hN * N :=
  Nat.mul_div_cancel' (dvd_add_mul_padicPuncturedIndex a N hN)

/-- Strict upper bound `invModNat p a N hN < N` whenever `a < N`. -/
theorem invModNat_lt {a N : ℕ} (hN : ¬ p ∣ N) (ha : a < N) :
    invModNat p a N hN < N := by
  have hi : padicPuncturedIndex p a N hN < p := padicPuncturedIndex_lt a N hN
  have hlt : p * invModNat p a N hN < p * N := by
    rw [mul_invModNat_eq]
    have hle : padicPuncturedIndex p a N hN + 1 ≤ p := hi
    calc a + padicPuncturedIndex p a N hN * N
        < N + padicPuncturedIndex p a N hN * N := by omega
      _ = (padicPuncturedIndex p a N hN + 1) * N := by ring
      _ ≤ p * N := Nat.mul_le_mul_right N hle
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Modular inverse congruence `p * invModNat p a N hN ≡ a [MOD N]`. -/
theorem mul_invModNat_modEq (a N : ℕ) (hN : ¬ p ∣ N) :
    p * invModNat p a N hN ≡ a [MOD N] := by
  rw [mul_invModNat_eq, Nat.ModEq, Nat.add_mul_mod_self_right]

/-- Uniqueness of `invModNat`: for `a < N` and `¬ p ∣ N`, any `x < N` with `p * x ≡ a [MOD N]`
equals `invModNat p a N hN`. -/
theorem eq_invModNat_of_modEq {a N x : ℕ} (hN : ¬ p ∣ N) (ha : a < N) (hx : x < N)
    (hmod : p * x ≡ a [MOD N]) : x = invModNat p a N hN := by
  have hcop : Nat.Coprime p N := hp.out.coprime_iff_not_dvd.mpr hN
  have hcongr : p * x ≡ p * invModNat p a N hN [MOD N] :=
    hmod.trans (mul_invModNat_modEq a N hN).symm
  have hxeq : x ≡ invModNat p a N hN [MOD N] :=
    Nat.ModEq.cancel_left_of_coprime hcop.symm hcongr
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (invModNat_lt hN ha)] at hxeq
  exact hxeq

/-- Multiplicative compatibility of `invModNat`: for `0 < k` and `¬ p ∣ k`,
`(p⁻¹ (h * M))_k = ((p⁻¹ h)_k * M) % k`. -/
theorem invModNat_mul_mod_eq {h M k : ℕ} (hk : ¬ p ∣ k) (hk0 : 0 < k) :
    invModNat p ((h * M) % k) k hk = (invModNat p (h % k) k hk * M) % k := by
  refine (eq_invModNat_of_modEq hk (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0) ?_).symm
  have hmul : p * ((invModNat p (h % k) k hk * M) % k) ≡
      p * (invModNat p (h % k) k hk * M) [MOD k] :=
    Nat.ModEq.mul_left p (Nat.mod_modEq _ k)
  refine hmul.trans ?_
  rw [← mul_assoc]
  have h1 : p * invModNat p (h % k) k hk * M ≡ (h % k) * M [MOD k] :=
    (mul_invModNat_modEq (h % k) k hk).mul_right M
  exact h1.trans (((Nat.mod_modEq h k).mul_right M).trans (Nat.mod_modEq (h * M) k).symm)

end InvModNatAPI

section PuncturedIntegral
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Sharp $p$-punctured split identity for `scaledGenocchiIntegral`**: for odd prime `p`,
`‖q - 1‖ < 1`, and `¬ p ∣ N`, omitting the unique `i < p` with `p ∣ (a + i * N)` from the prime
distribution sum gives
`((1 + q^N) / (1 + q^(N * p))) * ∑_{i < p, p ∤ a + i N} (-1)^i I(a + i N, p N) =
  I(a, N) - (-1)^{i₀} ((1 + q^N) / (1 + q^(N * p))) * I(p * (p⁻¹ a)_N, p N)`. -/
theorem scaledGenocchiIntegral_punctured_sum (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    (m a N : ℕ) (hN : ¬ p ∣ N) :
    ((1 + q ^ N) / (1 + q ^ (N * p))) *
        ∑ i ∈ (Finset.range p).filter (fun i ↦ ¬ p ∣ (a + i * N)),
          (-1 : K) ^ i * scaledGenocchiIntegral p hp2 q hq α m (a + i * N) (p * N) =
      scaledGenocchiIntegral p hp2 q hq α m a N -
        (-1 : K) ^ (padicPuncturedIndex p a N hN) * ((1 + q ^ N) / (1 + q ^ (N * p))) *
          scaledGenocchiIntegral p hp2 q hq α m (p * invModNat p a N hN) (p * N) := by
  set i₀ : ℕ := padicPuncturedIndex p a N hN
  have hi₀_mem : i₀ ∈ Finset.range p := Finset.mem_range.mpr (padicPuncturedIndex_lt a N hN)
  have hfilt : (Finset.range p).filter (fun i ↦ ¬ p ∣ (a + i * N)) =
      (Finset.range p).erase i₀ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    refine ⟨fun ⟨hi, hndvd⟩ ↦ ⟨fun h ↦ hndvd (h ▸ dvd_add_mul_padicPuncturedIndex a N hN), hi⟩,
      fun ⟨hne, hi⟩ ↦ ⟨hi, fun hdvd ↦ hne (eq_padicPuncturedIndex_of_dvd hN hi hdvd)⟩⟩
  have hsplit := Finset.add_sum_erase (Finset.range p)
    (fun i ↦ (-1 : K) ^ i * scaledGenocchiIntegral p hp2 q hq α m (a + i * N) (p * N)) hi₀_mem
  have hdist := scaledGenocchiIntegral_distribution_prime (p := p) hp2 hq α m a N
  rw [hfilt, mul_invModNat_eq a N hN]
  linear_combination -hdist + ((1 + q ^ N) / (1 + q ^ (N * p))) * hsplit

/-- Factored form of the $p$-punctured split identity pulling `[p]_{q^α} ^ m` out of the
subtracted integral via `scaledGenocchiIntegral_mul_prime`. -/
theorem scaledGenocchiIntegral_punctured_sum_qInt (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    (m a N : ℕ) (hN : ¬ p ∣ N) :
    ((1 + q ^ N) / (1 + q ^ (N * p))) *
        ∑ i ∈ (Finset.range p).filter (fun i ↦ ¬ p ∣ (a + i * N)),
          (-1 : K) ^ i * scaledGenocchiIntegral p hp2 q hq α m (a + i * N) (p * N) =
      scaledGenocchiIntegral p hp2 q hq α m a N -
        (-1 : K) ^ (padicPuncturedIndex p a N hN) * ((1 + q ^ N) / (1 + q ^ (N * p))) *
          QAnalogue.qInt (q ^ α) p ^ m *
          scaledGenocchiIntegral p hp2 (q ^ p) (norm_pow_sub_one_lt_one hq p) α m
            (invModNat p a N hN) N := by
  rw [scaledGenocchiIntegral_punctured_sum hp2 hq α m a N hN,
    scaledGenocchiIntegral_mul_prime hp2 hq α m (invModNat p a N hN) N]
  ring

end PuncturedIntegral

end PadicPuncturedSplit

/-! ### 3. Concrete `ℚ_[3]` discrepancy witness -/

section Witnesses

private lemma norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num

private lemma scaledGenocchiIntegral_one_one_padic_three (hq : ‖(4 : ℚ_[3]) - 1‖ < 1) (a N : ℕ) :
    scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 a N =
      (1 + (4 : ℚ_[3]) ^ N - 2 * (4 : ℚ_[3]) ^ a) / (2 * (1 - (4 : ℚ_[3]))) := by
  have h4N : ‖(4 : ℚ_[3]) ^ N - 1‖ < 1 := norm_pow_sub_one_lt_one hq N
  have h4N_inv : ‖((4 : ℚ_[3]) ^ N)⁻¹ - 1‖ < 1 := norm_inv_sub_one_lt_one h4N
  have h14 : 1 - (4 : ℚ_[3]) ≠ 0 := by norm_num
  have h4N0 : (4 : ℚ_[3]) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  rw [scaledGenocchiIntegral_def]
  have hfun : padicQPow 3 ((4 : ℚ_[3]) ^ N)⁻¹ h4N_inv *
      ((padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ)) (norm_zpow_sub_one_lt_one hq 1)).comp
        ⟨fun ξ ↦ (a : ℤ_[3]) + (N : ℤ_[3]) * ξ, by fun_prop⟩) ^ 1 =
      (1 - (4 : ℚ_[3]))⁻¹ •
        (padicQPow 3 ((4 : ℚ_[3]) ^ N)⁻¹ h4N_inv -
          (4 : ℚ_[3]) ^ a • ContinuousMap.const ℤ_[3] (1 : ℚ_[3])) := by
    ext ξ
    simp only [ContinuousMap.mul_apply, pow_one, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, smul_eq_mul]
    have hbr : padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ)) (norm_zpow_sub_one_lt_one hq 1)
        ((a : ℤ_[3]) + (N : ℤ_[3]) * ξ) =
        (1 - (4 : ℚ_[3]))⁻¹ *
          (1 - (4 : ℚ_[3]) ^ a * padicQPow 3 ((4 : ℚ_[3]) ^ N) h4N ξ) := by
      have htel := one_sub_mul_padicQBracket (p := 3) ((4 : ℚ_[3]) ^ (1 : ℤ))
        (norm_zpow_sub_one_lt_one hq 1) ((a : ℤ_[3]) + (N : ℤ_[3]) * ξ)
      rw [padicQPow_add, padicQPow_natCast] at htel
      have hscale : padicQPow 3 ((4 : ℚ_[3]) ^ (1 : ℤ)) (norm_zpow_sub_one_lt_one hq 1)
          ((N : ℤ_[3]) * ξ) = padicQPow 3 ((4 : ℚ_[3]) ^ N) h4N ξ := by
        have h := padicQPow_zpow_left (p := 3) (norm_zpow_sub_one_lt_one hq 1) (N : ℤ)
          (hm := by simpa only [zpow_one, zpow_natCast] using h4N) ξ
        rw [Int.cast_natCast] at h
        rw [← h]
        exact congrFun (congrArg DFunLike.coe
          (padicQPow_congr_base _ _ (by rw [zpow_one, zpow_natCast]))) ξ
      rw [hscale] at htel
      have h4pow1 : ((4 : ℚ_[3]) ^ (1 : ℤ)) ^ a = (4 : ℚ_[3]) ^ a := by rw [zpow_one]
      have hsub1 : (1 - (4 : ℚ_[3]) ^ (1 : ℤ)) = 1 - (4 : ℚ_[3]) := by rw [zpow_one]
      rw [h4pow1, hsub1] at htel
      exact (eq_inv_mul_iff_mul_eq₀ h14).mpr htel
    have hinv_cancel : padicQPow 3 ((4 : ℚ_[3]) ^ N)⁻¹ h4N_inv ξ *
        padicQPow 3 ((4 : ℚ_[3]) ^ N) h4N ξ = 1 := by
      rw [padicQPow_inv h4N, inv_mul_cancel₀ (padicQPow_ne_zero _ _ _)]
    rw [hbr]
    linear_combination -(1 - (4 : ℚ_[3]))⁻¹ * (4 : ℚ_[3]) ^ a * hinv_cancel
  rw [hfun, map_smul, map_sub, map_smul, fermionicQIntegral_padicQPow (by decide) h4N h4N_inv,
    fermionicQIntegral_const (by decide) h4N 1, mul_inv_cancel₀ h4N0]
  simp only [smul_eq_mul, mul_one]
  field_simp
  ring

/-- **Concrete `ℚ_[3]` witness for the $p$-punctured split identity and discrepancy refutation**:
at `p = 3`, `N = 2`, `a = 1`, `m = 1`, `α = 1`, and `q = 4 ∈ ℚ_[3]`:
* `I(1, 2) = -3 / 2` and `I(3, 6) = -1323 / 2`;
* the $3$-punctured sum `((1 + 4^2) / (1 + 4^6)) * (I(1, 6) + I(5, 6))` equals `-1023 / 241`;
* the unscaled, unsigned difference `I(1, 2) - I(3, 6)` equals `660 ≠ -1023 / 241`. -/
theorem scaledGenocchiIntegral_punctured_three_four_discrepancy :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 2 = -3 / 2 ∧
      scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 3 6 = -1323 / 2 ∧
      ((1 + (4 : ℚ_[3]) ^ 2) / (1 + (4 : ℚ_[3]) ^ (2 * 3))) *
          ∑ i ∈ (Finset.range 3).filter (fun i ↦ ¬ 3 ∣ (1 + i * 2)),
            (-1 : ℚ_[3]) ^ i * scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1
              (1 + i * 2) (3 * 2) = -1023 / 241 ∧
      scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 2 -
          scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 3 6 = 660 ∧
      ((1 + (4 : ℚ_[3]) ^ 2) / (1 + (4 : ℚ_[3]) ^ (2 * 3))) *
          ∑ i ∈ (Finset.range 3).filter (fun i ↦ ¬ 3 ∣ (1 + i * 2)),
            (-1 : ℚ_[3]) ^ i * scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1
              (1 + i * 2) (3 * 2) ≠
        scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 2 -
          scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 3 6 := by
  have hq := norm_four_sub_one_padic_three
  have h12 : scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 2 = -3 / 2 := by
    rw [scaledGenocchiIntegral_one_one_padic_three hq 1 2]; norm_num
  have h36 : scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 3 6 = -1323 / 2 := by
    rw [scaledGenocchiIntegral_one_one_padic_three hq 3 6]; norm_num
  have hi₀ : padicPuncturedIndex 3 1 2 (by decide) = 1 :=
    (eq_padicPuncturedIndex_of_dvd (p := 3) (a := 1) (N := 2) (i := 1) (by decide) (by decide)
      (by decide)).symm
  have hinv : invModNat 3 1 2 (by decide) = 1 := by
    rw [invModNat_def, hi₀]
  have hpunc : ((1 + (4 : ℚ_[3]) ^ 2) / (1 + (4 : ℚ_[3]) ^ (2 * 3))) *
      ∑ i ∈ (Finset.range 3).filter (fun i ↦ ¬ 3 ∣ (1 + i * 2)),
        (-1 : ℚ_[3]) ^ i * scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1
          (1 + i * 2) (3 * 2) = -1023 / 241 := by
    rw [scaledGenocchiIntegral_punctured_sum (p := 3) (by decide) hq 1 1 1 2 (by decide),
      hi₀, hinv, show 3 * 1 = 3 by decide, show 3 * 2 = 6 by decide, h12, h36]
    norm_num
  have hdiff : scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 2 -
      scaledGenocchiIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 3 6 = 660 := by
    rw [h12, h36]; norm_num
  refine ⟨hq, h12, h36, hpunc, hdiff, ?_⟩
  rw [hpunc, hdiff]
  norm_num

end Witnesses

end Papers.arxiv_1211_2350
