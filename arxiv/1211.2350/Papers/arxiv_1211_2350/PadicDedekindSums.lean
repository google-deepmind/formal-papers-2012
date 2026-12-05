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

public import Papers.arxiv_1211_2350.ModifiedQGenocchiIdentities
public import Papers.arxiv_1211_2350.PadicGenocchiInterp

/-!
# Higher-Order $q$-Dedekind-Type D-C Sums and Continuous $p$-adic $q$-Dedekind Sums

This module formalizes Section 2 (`main.tex` lines 349-405 and 447-520) of Serkan Araci, Mehmet
Acikgoz, and Ayhan Esi, *"A note on the $q$-Dedekind-type Daehee-Changhee sums with weight $\alpha$
arising from modified $q$-Genocchi polynomials with weight $\alpha$"*, `arXiv:1211.2350v1`, under
standard Lean axioms:

1. **Higher-order $q$-Dedekind-type Daehee-Changhee sums** (`padicFractionalShift`,
   `higherOrderQDedekindSum`, $\widetilde{Y}_{m, q}^{(\alpha)}(h, k : q^l)$ for
   $k = 0 \lor k \mid l \lor p \nmid k$): defined division-safely with $q$-integers and exact
   $p$-adic fractional shifts $l \{h M / k\} \in \mathbb{Z}_p$ across $\lVert q - 1 \rVert < 1$,
   specializing at $q = 1$ to Kim's classical sum `dedekindDCSum m h k`
   (`higherOrderQDedekindSum_one_q`, witnessed on $\mathbb{Q}_5$ and $\mathbb{Q}_3$ even when
   $k \nmid l$ via `higherOrderQDedekindSum_one_q_nondiv_witness`), and satisfying Eq. (2.1)
   linking $[k]_{q^\alpha}^{m+1} \widetilde{Y}_{m, q}^{(\alpha)}(h, k : q^k)$ to
   `scaledGenocchiIntegral` and `padicGenocchiInterp` when $p \mid k$ and $p \nmid h M$
   (`qInt_pow_mul_higherOrderQDedekindSum_eq_sum_padicGenocchiInterp`), with a $\mathbb{Q}_3$
   witness (`higherOrderQDedekindSum_eq21_padic_three_four`).
2. **Continuous prime distribution and $p$-punctured interpolation**
   (`padicGenocchiInterp_distribution_prime`, `padicGenocchiInterpPunctured`): extends the
   prime-$p$ distribution identity from $(p - 1) \mid (m + 1)$ to all $s \in \mathbb{Z}_p$ via
   density (`dense_natCast_dvd_add_one`), defines the continuous $p$-punctured extension
   $\widetilde{A}_{p, q}^{(\alpha)}(s, a, N)$ for $p \nmid N$, and establishes its sharp split
   formula at $(p - 1) \mid (m + 1)$.
3. **Continuous $p$-adic $q$-Dedekind-type sums and repaired Theorem** (`padicQDedekindSum`,
   `padicQDedekindSum_natCast_of_dvd`): proves continuity in $s \in \mathbb{Z}_p$, proves the
   repaired $(p - 1) \mid (m + 1)$ evaluation theorem using `invModNat_mul_mod_eq`, and exhibits
   two $\mathbb{Q}_3$ counterexamples refuting the literal Section 2 theorem display in lines
   508-520 (`padicQDedekindSum_literal_ne_three_four_two` and
   `padicQDedekindSum_literal_ne_three_four_five`).

## Main declarations

* `Papers.arxiv_1211_2350.padicFractionalShift`,
  `Papers.arxiv_1211_2350.higherOrderQDedekindSum`,
  `Papers.arxiv_1211_2350.higherOrderQDedekindSum_of_dvd`,
  `Papers.arxiv_1211_2350.higherOrderQDedekindSum_one_q`,
  `Papers.arxiv_1211_2350.qInt_pow_mul_higherOrderQDedekindSum_eq_sum_scaledGenocchi`,
  `Papers.arxiv_1211_2350.qInt_pow_mul_higherOrderQDedekindSum_eq_sum_padicGenocchiInterp`:
  exact $p$-adic fractional shift, higher-order $q$-Dedekind-type D-C sums, $q = 1$
  specialization, and Eq. (2.1).
* `Papers.arxiv_1211_2350.padicGenocchiInterp_distribution_prime`,
  `Papers.arxiv_1211_2350.padicGenocchiInterpPunctured`,
  `Papers.arxiv_1211_2350.padicGenocchiInterpPunctured_natCast_of_dvd`: continuous $p$-adic
  prime-$p$ distribution and $p$-punctured interpolation.
* `Papers.arxiv_1211_2350.padicQDedekindSum`,
  `Papers.arxiv_1211_2350.padicQDedekindSum_continuous`,
  `Papers.arxiv_1211_2350.padicQDedekindSum_natCast_of_dvd`,
  `Papers.arxiv_1211_2350.padicQDedekindSum_literal_ne_three_four_two`,
  `Papers.arxiv_1211_2350.padicQDedekindSum_literal_ne_three_four_five`: continuous $p$-adic
  $q$-Dedekind sums, repaired evaluation theorem, and $\mathbb{Q}_3$ refutations.

## Source correspondence

- `main.tex` (`arXiv:1211.2350v1`, Section 2, lines 349-405 and
  447-520):
  - Higher-order $q$-Dedekind-type D-C sum (`lines 349-364`): `padicFractionalShift`,
    `higherOrderQDedekindSum`, `higherOrderQDedekindSum_of_dvd`, `higherOrderQDedekindSum_eq_div`,
    `higherOrderQDedekindSum_one_q`, `higherOrderQDedekindSum_one_q_nondiv_witness`.
  - Eq. (2.1) (`\label{equation 6}`, `lines 366-405`):
    `qInt_pow_mul_higherOrderQDedekindSum_eq_sum_scaledGenocchi`,
    `qInt_pow_mul_higherOrderQDedekindSum_eq_sum_padicGenocchiInterp`,
    `one_sub_zpow_div_pow_mul_higherOrderQDedekindSum_eq_sum_padicGenocchiInterp`.
  - Continuous $p$-adic distribution (`lines 447-454`): `padicGenocchiInterp_distribution_prime`,
    `padicGenocchiInterpPunctured`, `padicGenocchiInterpPunctured_eq_padicGenocchiInterp`.
  - Definition & Theorem (`lines 490-520`): `padicQDedekindSum`, `padicQDedekindSum_continuous`,
    `padicQDedekindSum_natCast_of_dvd`, `padicQDedekindSum_natCast_of_dvd_div`,
    `padicQDedekindSum_literal_ne_three_four_two`, `padicQDedekindSum_literal_ne_three_four_five`.

## Formalization Notes

- **Section 2, Eq. (2.1) (`\label{equation 6}`, `main.tex` lines 387-405, `arXiv:1211.2350v1`)**:
  in prose, $(h M)_k$ is explained as $0 \le x < n$ and $x \equiv \alpha \pmod k$ rather than
  $0 \le x < k$ and $x \equiv h M \pmod k$, and the last argument $k$ is omitted from
  $\widetilde{A}_q^{(\alpha)}(m, (h M)_k, k : q^k)$; in $\mathbb{C}_p$ when $q$ is a primitive
  $k$-th root of unity ($[k]_{q^\alpha} = 0$), Eq. (2.1) also requires $[k]_{q^\alpha} \ne 0$.
- **Section 2, Definition & Theorem (`main.tex` lines 490-520, `arXiv:1211.2350v1`)**:
  the definition uses $\widetilde{A}_q^{(\alpha)}(m, h M, k : q^k)$ (divergent for $p \nmid k$
  and using $m$ instead of $s$) rather than the $p$-punctured continuous function
  $\widetilde{A}_{p, q}^{(\alpha)}(s, (h M)_k, k)$, and the subtracted term of the theorem omits
  the $M$-dependent sign $(-1)^{i_0((h M)_k, k)}$ and prefactor $(1 + q^k)/(1 + q^{k p})$, writes
  $(1 - q^{\alpha k p})/(1 - q^{\alpha k})$ in place of $[p]_{q^\alpha}^m$, and uses base $q$
  instead of $q^p$. In $\mathbb{Q}_3$ with $q = 4, \alpha = 1, m = 1$: at $(h, k) = (1, 2)$, the
  punctured LHS equals $-1023 / 241$ whereas the literal RHS equals $660$; at $(h, k) = (2, 5)$
  (where $i_0$ takes distinct values $2, 1, 1, 0$), the punctured LHS equals
  $-8044222180 / 1047553$ whereas the literal RHS equals $-12174246964$.
-/

@[expose] public section

namespace Papers.arxiv_1211_2350

open Filter Topology
open PadicInt

/-! ### 1. Higher-order $q$-Dedekind-type D-C sums and Eq. (2.1) -/

section HigherOrderQDedekind

/-- Exact $p$-adic fractional shift $l \{h M / k\} = l \cdot ((h M) \bmod k) / k \in \mathbb{Z}_p$,
defined whenever `k ∣ l ∨ ¬ p ∣ k` (agreeing with `((l / k * ((h * M) % k) : ℕ) : ℤ_[p])` when
`k ∣ l`, and with `(l : ℤ_[p]) * (((h * M) % k : ℕ) : ℤ_[p]) * k⁻¹` in `ℤ_[p]` when `¬ p ∣ k`).
-/
noncomputable def padicFractionalShift (p h M k l : ℕ) [Fact p.Prime]
    (hkl : k ∣ l ∨ ¬ p ∣ k) : ℤ_[p] := by
  classical
  exact if hdiv : k ∣ l then ((l / k * ((h * M) % k) : ℕ) : ℤ_[p])
  else (l : ℤ_[p]) * (((h * M) % k : ℕ) : ℤ_[p]) *
    ((natUnitOfNotDvd p k (hkl.resolve_left hdiv))⁻¹ : ℤ_[p]ˣ)

/-- Definitional unfolding of `padicFractionalShift`. -/
theorem padicFractionalShift_def (p h M k l : ℕ) [Fact p.Prime] (hkl : k ∣ l ∨ ¬ p ∣ k) :
    padicFractionalShift p h M k l hkl = by
      classical
      exact if hdiv : k ∣ l then ((l / k * ((h * M) % k) : ℕ) : ℤ_[p])
      else (l : ℤ_[p]) * (((h * M) % k : ℕ) : ℤ_[p]) *
        ((natUnitOfNotDvd p k (hkl.resolve_left hdiv))⁻¹ : ℤ_[p]ˣ) :=
  rfl

section PadicFractionalShiftAPI
variable {p : ℕ} [Fact p.Prime]

/-- Clearing `k` recovers `(l * ((h * M) % k) : ℤ_[p])` identically in both branches of
`padicFractionalShift`. -/
theorem natCast_mul_padicFractionalShift (h M k l : ℕ) (hkl : k ∣ l ∨ ¬ p ∣ k) :
    (k : ℤ_[p]) * padicFractionalShift p h M k l hkl = ((l * ((h * M) % k) : ℕ) : ℤ_[p]) := by
  classical
  rw [padicFractionalShift_def]
  split_ifs with hdiv
  · rw [← Nat.cast_mul, ← mul_assoc, Nat.mul_div_cancel' hdiv]
  · set u : ℤ_[p]ˣ := natUnitOfNotDvd p k (hkl.resolve_left hdiv)
    calc (k : ℤ_[p]) *
          ((l : ℤ_[p]) * (((h * M) % k : ℕ) : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
        = (l : ℤ_[p]) * (((h * M) % k : ℕ) : ℤ_[p]) *
            ((u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by
          rw [val_natUnitOfNotDvd]; ring
      _ = ((l * ((h * M) % k) : ℕ) : ℤ_[p]) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, Nat.cast_mul]

/-- When `k ∣ l`, `padicFractionalShift` reduces to the natural number
`((l / k * ((h * M) % k) : ℕ) : ℤ_[p])`. -/
theorem padicFractionalShift_of_dvd {h M k l : ℕ} {hkl : k ∣ l ∨ ¬ p ∣ k} (hdvd : k ∣ l) :
    padicFractionalShift p h M k l hkl = ((l / k * ((h * M) % k) : ℕ) : ℤ_[p]) := by
  classical
  rw [padicFractionalShift_def]
  split_ifs; rfl

/-- When `¬ p ∣ k`, `padicFractionalShift` equals
`(l : ℤ_[p]) * (((h * M) % k : ℕ) : ℤ_[p]) * ((natUnitOfNotDvd p k hk)⁻¹ : ℤ_[p]ˣ)`. -/
theorem padicFractionalShift_of_not_dvd {h M k l : ℕ} {hkl : k ∣ l ∨ ¬ p ∣ k}
    (hk : ¬ p ∣ k) :
    padicFractionalShift p h M k l hkl =
      (l : ℤ_[p]) * (((h * M) % k : ℕ) : ℤ_[p]) * ((natUnitOfNotDvd p k hk)⁻¹ : ℤ_[p]ˣ) := by
  set u : ℤ_[p]ˣ := natUnitOfNotDvd p k hk
  have hk_val : (k : ℤ_[p]) = (u : ℤ_[p]) := (val_natUnitOfNotDvd k hk).symm
  have hmul := natCast_mul_padicFractionalShift (p := p) h M k l hkl
  rw [hk_val] at hmul
  calc padicFractionalShift p h M k l hkl
      = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((u : ℤ_[p]) * padicFractionalShift p h M k l hkl) := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((l * ((h * M) % k) : ℕ) : ℤ_[p]) := by rw [hmul]
    _ = (l : ℤ_[p]) * (((h * M) % k : ℕ) : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
          rw [Nat.cast_mul]; ring

end PadicFractionalShiftAPI

/-- **Higher-order $q$-Dedekind-type Daehee-Changhee sum**
$\widetilde{Y}_{m, q}^{(\alpha)}(h, k : q^l)$ for `k = 0 ∨ k ∣ l ∨ ¬ p ∣ k`, formulated
division-safely with $q$-integers across $\lVert q - 1 \rVert < 1$ using the exact $p$-adic shift
`padicFractionalShift` (valid whenever $[k]_{q^\alpha} \ne 0$ and $[l]_{q^\alpha} \ne 0$,
including $q^\alpha = 1$ with $l > 0$). -/
noncomputable def higherOrderQDedekindSum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (m h k l : ℕ) (hkl : k = 0 ∨ k ∣ l ∨ ¬ p ∣ k) : K :=
  if hk0 : k = 0 then 0 else
  ∑ M ∈ Finset.Ico 1 k, (-1 : K) ^ (M - 1) *
    (QAnalogue.qInt (q ^ α) M / QAnalogue.qInt (q ^ α) k) *
    (fermionicQIntegral p hp2 (q ^ l) (norm_pow_sub_one_lt_one hq l)
      (padicQPow p ((q ^ l)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq l)) *
        ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
          ⟨fun ξ ↦ padicFractionalShift p h M k l (hkl.resolve_left hk0) + (l : ℤ_[p]) * ξ,
            by fun_prop⟩) ^ m) /
      QAnalogue.qInt (q ^ α) l ^ m)

/-- Definitional unfolding of `higherOrderQDedekindSum`. -/
theorem higherOrderQDedekindSum_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (m h k l : ℕ) (hkl : k = 0 ∨ k ∣ l ∨ ¬ p ∣ k) :
    higherOrderQDedekindSum p hp2 q hq α m h k l hkl =
      if hk0 : k = 0 then 0 else
      ∑ M ∈ Finset.Ico 1 k, (-1 : K) ^ (M - 1) *
        (QAnalogue.qInt (q ^ α) M / QAnalogue.qInt (q ^ α) k) *
        (fermionicQIntegral p hp2 (q ^ l) (norm_pow_sub_one_lt_one hq l)
          (padicQPow p ((q ^ l)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq l)) *
            ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
              ⟨fun ξ ↦ padicFractionalShift p h M k l (hkl.resolve_left hk0) +
                  (l : ℤ_[p]) * ξ, by fun_prop⟩) ^ m) /
          QAnalogue.qInt (q ^ α) l ^ m) := rfl

section HigherOrderAPI
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

@[simp, grind =] theorem higherOrderQDedekindSum_zero_right (hp2 : p ≠ 2) (q : K)
    (hq : ‖q - 1‖ < 1) (α : ℤ) (m h l : ℕ) (hkl : 0 = 0 ∨ 0 ∣ l ∨ ¬ p ∣ 0) :
    higherOrderQDedekindSum p hp2 q hq α m h 0 l hkl = 0 := by
  rw [higherOrderQDedekindSum_def]; split_ifs <;> simp

@[simp, grind =] theorem higherOrderQDedekindSum_one_right (hp2 : p ≠ 2) (q : K)
    (hq : ‖q - 1‖ < 1) (α : ℤ) (m h l : ℕ) (hkl : 1 = 0 ∨ 1 ∣ l ∨ ¬ p ∣ 1) :
    higherOrderQDedekindSum p hp2 q hq α m h 1 l hkl = 0 := by
  rw [higherOrderQDedekindSum_def]; split_ifs <;> simp

/-- When `k ∣ l`, `higherOrderQDedekindSum` reduces directly to `scaledGenocchiIntegral` terms
with natural shift `(l / k) * ((h * M) % k)`. -/
theorem higherOrderQDedekindSum_of_dvd (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ)
    (m h k l : ℕ) (hdvd : k ∣ l) :
    higherOrderQDedekindSum p hp2 q hq α m h k l (Or.inr (Or.inl hdvd)) =
      ∑ M ∈ Finset.Ico 1 k, (-1 : K) ^ (M - 1) *
        (QAnalogue.qInt (q ^ α) M / QAnalogue.qInt (q ^ α) k) *
        (scaledGenocchiIntegral p hp2 q hq α m ((l / k) * ((h * M) % k)) l /
          QAnalogue.qInt (q ^ α) l ^ m) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [higherOrderQDedekindSum_def]; split_ifs
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    simp only [padicFractionalShift_of_dvd hdvd, Nat.cast_mul, scaledGenocchiIntegral_def]

/-- Rational-quotient expansion of `higherOrderQDedekindSum` matching `main.tex:354-364` whenever
`k = 0 ∨ k ∣ l ∨ ¬ p ∣ k`, `q ^ (α * k) ≠ 1`, and `q ^ (α * l) ≠ 1`. -/
theorem higherOrderQDedekindSum_eq_div (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {α : ℤ}
    (m h k l : ℕ) (hkl : k = 0 ∨ k ∣ l ∨ ¬ p ∣ k) (hqαk : q ^ (α * (k : ℤ)) ≠ 1)
    (hqαl : q ^ (α * (l : ℤ)) ≠ 1) :
    higherOrderQDedekindSum p hp2 q hq α m h k l hkl =
      ∑ M ∈ Finset.Ico 1 k, (-1 : K) ^ (M - 1) *
        ((1 - q ^ (α * (M : ℤ))) / (1 - q ^ (α * (k : ℤ)))) *
        fermionicQIntegral p hp2 (q ^ l) (norm_pow_sub_one_lt_one hq l)
          (padicQPow p ((q ^ l)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq l)) *
            ⟨fun ξ ↦ ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
                (padicFractionalShift p h M k l (hkl.resolve_left (fun hk0 ↦ hqαk (by simp [hk0])))
                  + (l : ℤ_[p]) * ξ)) / (1 - q ^ (α * (l : ℤ)))) ^ m, by fun_prop⟩) := by
  have hk0 : k ≠ 0 := fun hk0 ↦ hqαk (by simp [hk0])
  have hqα : q ^ α ≠ 1 := fun h1 ↦ hqαk (by rw [zpow_mul, zpow_natCast, h1, one_pow])
  have h1α : 1 - q ^ α ≠ 0 := sub_ne_zero.mpr hqα.symm
  have h1k : 1 - q ^ (α * (k : ℤ)) ≠ 0 := sub_ne_zero.mpr hqαk.symm
  have h1l : 1 - q ^ (α * (l : ℤ)) ≠ 0 := sub_ne_zero.mpr hqαl.symm
  have hqk : QAnalogue.qInt (q ^ α) k ≠ 0 := fun hz ↦ h1k <| by
    rw [zpow_mul, zpow_natCast, ← QAnalogue.one_sub_mul_qInt, hz, mul_zero]
  have hql : QAnalogue.qInt (q ^ α) l ≠ 0 := fun hz ↦ h1l <| by
    rw [zpow_mul, zpow_natCast, ← QAnalogue.one_sub_mul_qInt, hz, mul_zero]
  have hqInt_l : QAnalogue.qInt (q ^ α) l = (1 - q ^ (α * (l : ℤ))) / (1 - q ^ α) :=
    (eq_div_iff h1α).mpr
      (by rw [mul_comm, QAnalogue.one_sub_mul_qInt, ← zpow_natCast, ← zpow_mul])
  rw [higherOrderQDedekindSum_def]; split_ifs with hk0_eq
  · exact absurd hk0_eq hk0
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hratio : QAnalogue.qInt (q ^ α) M / QAnalogue.qInt (q ^ α) k =
      (1 - q ^ (α * (M : ℤ))) / (1 - q ^ (α * (k : ℤ))) := by
    rw [div_eq_div_iff hqk h1k,
      show 1 - q ^ (α * (k : ℤ)) = (1 - q ^ α) * QAnalogue.qInt (q ^ α) k by
        rw [QAnalogue.one_sub_mul_qInt, ← zpow_natCast, ← zpow_mul],
      show 1 - q ^ (α * (M : ℤ)) = (1 - q ^ α) * QAnalogue.qInt (q ^ α) M by
        rw [QAnalogue.one_sub_mul_qInt, ← zpow_natCast, ← zpow_mul]]
    ring
  set sh : ℤ_[p] := padicFractionalShift p h M k l (hkl.resolve_left hk0)
  have hfun : padicQPow p ((q ^ l)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq l)) *
        ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
          ⟨fun ξ ↦ sh + (l : ℤ_[p]) * ξ, by fun_prop⟩) ^ m =
      (QAnalogue.qInt (q ^ α) l ^ m) •
        (padicQPow p ((q ^ l)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq l)) *
          ⟨fun ξ ↦ ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
              (sh + (l : ℤ_[p]) * ξ)) / (1 - q ^ (α * (l : ℤ)))) ^ m, by fun_prop⟩) := by
    ext ξ
    simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
    rw [padicQBracket_eq_div_of_ne_one _ hqα]
    have hpt : (1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) (sh + (l : ℤ_[p]) * ξ)) /
          (1 - q ^ α) =
        QAnalogue.qInt (q ^ α) l * ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
          (sh + (l : ℤ_[p]) * ξ)) / (1 - q ^ (α * (l : ℤ)))) := by
      rw [hqInt_l]; field_simp [h1α, h1l]
    rw [hpt, mul_pow]; ring
  rw [hratio, hfun, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero m hql)]

/-- **Specialization at $q = 1$**: for `0 < l` and `k = 0 ∨ k ∣ l ∨ ¬ p ∣ k` (covering all
`q = 1` evaluations with `¬ p ∣ k` including `l = 1`, as well as all `k ∣ l`),
`higherOrderQDedekindSum` at $q = 1$ equals `algebraMap ℚ K (dedekindDCSum m h k)`. -/
theorem higherOrderQDedekindSum_one_q (hp2 : p ≠ 2) [Algebra ℚ K] (α : ℤ) (m h k l : ℕ)
    (hl0 : 0 < l) (hkl : k = 0 ∨ k ∣ l ∨ ¬ p ∣ k) :
    higherOrderQDedekindSum p hp2 (1 : K) (by simp) α m h k l hkl =
      algebraMap ℚ K (dedekindDCSum m h k) := by
  by_cases hk0_eq : k = 0
  · subst hk0_eq; simp
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk0_eq
  have hkK : (k : K) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ K)]; exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hk0.ne')
  have hlK : (l : K) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ K)]; exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hl0.ne')
  have hqK : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  rw [higherOrderQDedekindSum_def]; split_ifs
  rw [dedekindDCSum_def, map_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hfract : Int.fract ((h * M : ℚ) / (k : ℚ)) = (((h * M) % k : ℕ) : ℚ) / (k : ℚ) := by
    set qm : ℕ := h * M / k
    have hm : ((h * M : ℕ) : ℚ) = ((k * qm + (h * M) % k : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod (h * M) k).symm
    push_cast at hm
    have hdiv : (h * M : ℚ) / (k : ℚ) =
        (((h * M) % k : ℕ) : ℚ) / (k : ℚ) + (qm : ℤ) := by
      push_cast; rw [hm]; field_simp [hqK]; ring
    rw [hdiv, Int.fract_add_intCast, Int.fract_eq_self]
    refine ⟨by positivity, ?_⟩
    exact (div_lt_one (by exact_mod_cast hk0)).mpr (by exact_mod_cast Nat.mod_lt (h * M) hk0)
  set sh : ℤ_[p] := padicFractionalShift p h M k l (hkl.resolve_left hk0_eq)
  have hscale : TauCeti.padicIntAlgebraMap p K sh / (l : K) =
      algebraMap ℚ K (Int.fract ((h * M : ℚ) / (k : ℚ))) := by
    have hmul := congrArg (TauCeti.padicIntAlgebraMap p K)
      (natCast_mul_padicFractionalShift (p := p) h M k l (hkl.resolve_left hk0_eq))
    simp only [map_mul, map_natCast] at hmul
    rw [hfract, map_div₀, map_natCast, map_natCast]
    apply (eq_div_iff hkK).mpr
    rw [div_mul_eq_mul_div, div_eq_iff hlK]
    rw [Nat.cast_mul] at hmul
    linear_combination hmul
  set g : C(ℤ_[p], K) :=
    ⟨fun ξ : ℤ_[p] ↦
        (TauCeti.padicIntAlgebraMap p K sh / (l : K) + TauCeti.padicIntAlgebraMap p K ξ) ^ m,
      (continuous_const.add TauCeti.continuous_padicIntAlgebraMap).pow m⟩
  have hg : fermionicIntegral p hp2 (K := K)
        ⟨fun y : ℤ_[p] ↦
            (TauCeti.padicIntAlgebraMap p K sh / (l : K) + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ m,
          (continuous_const.add ((continuous_algebraMap ℚ_[p] K).comp
            isEmbedding_coe_ringHom.continuous)).pow m⟩ =
      fermionicQIntegral p hp2 (1 : K) (by simp) g := by
    rw [fermionicIntegral_def]
    refine congrArg (fermionicQIntegral p hp2 (1 : K) (by simp)) (ContinuousMap.ext fun ξ ↦ ?_)
    simp only [g, ContinuousMap.coe_mk, TauCeti.padicIntAlgebraMap_apply]
  have hrhs : algebraMap ℚ K (periodicEuler m ((h * M : ℚ) / (k : ℚ))) =
      fermionicQIntegral p hp2 (1 : K) (by simp) g := by
    rw [periodicEuler_def, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, ← hscale,
      ← fermionicIntegral_add_pow (p := p) hp2 _ m, hg]
  have hint : fermionicQIntegral p hp2 ((1 : K) ^ l) (norm_pow_sub_one_lt_one (by simp) l)
        (padicQPow p (((1 : K) ^ l)⁻¹)
            (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one (by simp) l)) *
          ((padicQBracket p ((1 : K) ^ α) (norm_zpow_sub_one_lt_one (by simp) α)).comp
            ⟨fun ξ ↦ sh + (l : ℤ_[p]) * ξ, by fun_prop⟩) ^ m) /
        QAnalogue.qInt ((1 : K) ^ α) l ^ m =
      algebraMap ℚ K (periodicEuler m ((h * M : ℚ) / (k : ℚ))) := by
    simp only [one_zpow, QAnalogue.qInt_one_left]
    rw [hrhs, div_eq_mul_inv, mul_comm, ← smul_eq_mul ((l : K) ^ m)⁻¹, ← map_smul]
    refine fermionicQIntegral_congr_base hp2 _ (by simp) (one_pow l) (ContinuousMap.ext fun ξ ↦ ?_)
    have hpow1 : padicQPow p (((1 : K) ^ l)⁻¹)
        (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one (by simp) l)) =
        padicQPow p (1 : K) (by simp) :=
      padicQPow_congr_base _ _ (by rw [one_pow, inv_one])
    simp only [g, ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_eq_mul, hpow1,
      padicQPow_one_left, one_mul, padicQBracket_one_left, map_add, map_mul, map_natCast]
    rw [← inv_pow, ← mul_pow]; congr 1; field_simp [hlK]
  simp only [one_zpow, QAnalogue.qInt_one_left] at hint ⊢
  rw [hint, map_mul, map_mul, map_pow, map_neg, map_one, map_div₀, map_natCast, map_natCast]

/-- **Eq. (2.1) integral identity (`main.tex:390-399`)**: for `QAnalogue.qInt (q ^ α) k ≠ 0`,
$[k]_{q^\alpha}^{m + 1} \widetilde{Y}_{m, q}^{(\alpha)}(h, k : q^k) =
  \sum_{M = 1}^{k - 1} (-1)^{M - 1} [M]_{q^\alpha} I((h M) \% k, k)$. -/
theorem qInt_pow_mul_higherOrderQDedekindSum_eq_sum_scaledGenocchi (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (α : ℤ) (m h k : ℕ) (hkq : QAnalogue.qInt (q ^ α) k ≠ 0) :
    QAnalogue.qInt (q ^ α) k ^ (m + 1) *
        higherOrderQDedekindSum p hp2 q hq α m h k k (Or.inr (Or.inl dvd_rfl)) =
      ∑ M ∈ Finset.Ico 1 k, (-1 : K) ^ (M - 1) * QAnalogue.qInt (q ^ α) M *
        scaledGenocchiIntegral p hp2 q hq α m ((h * M) % k) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rw [higherOrderQDedekindSum_of_dvd hp2 q hq α m h k k dvd_rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    have hm : QAnalogue.qInt (q ^ α) k ^ m ≠ 0 := pow_ne_zero m hkq
    rw [Nat.div_self hk0, one_mul, pow_succ]; field_simp [hkq, hm]

/-- **Eq. (2.1) interpolation identity (`main.tex:400-403`)**: when `p ∣ k`,
`∀ M ∈ Ico 1 k, ¬ p ∣ h * M`, `(p - 1) ∣ (m + 1)`, and `QAnalogue.qInt (q ^ α) k ≠ 0`,
$[k]_{q^\alpha}^{m + 1} \widetilde{Y}_{m, q}^{(\alpha)}(h, k : q^k) =
  \sum_{M = 1}^{k - 1} (-1)^{M - 1} [M]_{q^\alpha}
    \widetilde{A}_{q, \mathrm{rep}}^{(\alpha)}(m, (h M)_k, k : q^k)$. -/
theorem qInt_pow_mul_higherOrderQDedekindSum_eq_sum_padicGenocchiInterp (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (α : ℤ) {m h k : ℕ} (hpk : p ∣ k) (hkq : QAnalogue.qInt (q ^ α) k ≠ 0)
    (hm : p - 1 ∣ m + 1) (hMp : ∀ M ∈ Finset.Ico 1 k, ¬ p ∣ h * M) :
    QAnalogue.qInt (q ^ α) k ^ (m + 1) *
        higherOrderQDedekindSum p hp2 q hq α m h k k (Or.inr (Or.inl dvd_rfl)) =
      ∑ M ∈ (Finset.Ico 1 k).attach, (-1 : K) ^ (M.1 - 1) * QAnalogue.qInt (q ^ α) M.1 *
        padicGenocchiInterp p hp2 q hq α ((h * M.1) % k) k
          (fun hdvd ↦ hMp M.1 M.2 ((Nat.dvd_mod_iff hpk).mp hdvd)) (m : ℤ_[p]) := by
  rw [qInt_pow_mul_higherOrderQDedekindSum_eq_sum_scaledGenocchi hp2 hq α m h k hkq,
    ← Finset.sum_attach (Finset.Ico 1 k)]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [padicGenocchiInterp_natCast_of_dvd hp2 hq α
    (fun hdvd ↦ hMp M.1 M.2 ((Nat.dvd_mod_iff hpk).mp hdvd)) hpk hm]

/-- Rational-quotient form of Eq. (2.1) when `q ^ (α * k) ≠ 1`. -/
theorem one_sub_zpow_div_pow_mul_higherOrderQDedekindSum_eq_sum_padicGenocchiInterp (hp2 : p ≠ 2)
    {q : K} (hq : ‖q - 1‖ < 1) {α : ℤ} {m h k : ℕ} (hpk : p ∣ k)
    (hqαk : q ^ (α * (k : ℤ)) ≠ 1) (hm : p - 1 ∣ m + 1)
    (hMp : ∀ M ∈ Finset.Ico 1 k, ¬ p ∣ h * M) :
    ((1 - q ^ (α * (k : ℤ))) / (1 - q ^ α)) ^ (m + 1) *
        higherOrderQDedekindSum p hp2 q hq α m h k k (Or.inr (Or.inl dvd_rfl)) =
      ∑ M ∈ (Finset.Ico 1 k).attach,
        (-1 : K) ^ (M.1 - 1) * ((1 - q ^ (α * (M.1 : ℤ))) / (1 - q ^ α)) *
        padicGenocchiInterp p hp2 q hq α ((h * M.1) % k) k
          (fun hdvd ↦ hMp M.1 M.2 ((Nat.dvd_mod_iff hpk).mp hdvd)) (m : ℤ_[p]) := by
  have hqα : q ^ α ≠ 1 := fun h1 ↦ hqαk (by rw [zpow_mul, zpow_natCast, h1, one_pow])
  have h1α : 1 - q ^ α ≠ 0 := sub_ne_zero.mpr hqα.symm
  have h1k : 1 - q ^ (α * (k : ℤ)) ≠ 0 := sub_ne_zero.mpr hqαk.symm
  have hqk : QAnalogue.qInt (q ^ α) k ≠ 0 := fun hz ↦ h1k <| by
    rw [zpow_mul, zpow_natCast, ← QAnalogue.one_sub_mul_qInt, hz, mul_zero]
  have hqInt_eq : ∀ n : ℕ, QAnalogue.qInt (q ^ α) n = (1 - q ^ (α * (n : ℤ))) / (1 - q ^ α) :=
    fun n ↦ (eq_div_iff h1α).mpr
      (by rw [mul_comm, QAnalogue.one_sub_mul_qInt, ← zpow_natCast, ← zpow_mul])
  simpa only [hqInt_eq] using
    qInt_pow_mul_higherOrderQDedekindSum_eq_sum_padicGenocchiInterp hp2 hq α hpk hqk hm hMp

end HigherOrderAPI

end HigherOrderQDedekind

/-! ### 2. Continuous prime-$p$ distribution and $p$-punctured interpolation -/

section ContinuousPrimeAndPunctured

section DistributionPrime
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Continuous prime-$p$ distribution relation (`main.tex:449-454` for `p ∣ N`)**: when
`¬ p ∣ a` and `p ∣ N`,
$\widetilde{A}_{q, \mathrm{rep}}^{(\alpha)}(s, a, N : q^N) = \frac{1 + q^N}{1 + q^{N p}}
  \sum_{i = 0}^{p - 1} (-1)^i \widetilde{A}_{q, \mathrm{rep}}^{(\alpha)}(s, a + i N, p N : q^{p N})$
for every $s \in \mathbb{Z}_p$ (proved from `scaledGenocchiIntegral_distribution_prime` by density
of $\{m \in \mathbb{N} : (p - 1) \mid (m + 1)\}$). -/
theorem padicGenocchiInterp_distribution_prime (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    {a N : ℕ} (ha : ¬ p ∣ a) (hN : p ∣ N) (s : ℤ_[p]) :
    padicGenocchiInterp p hp2 q hq α a N ha s =
      ((1 + q ^ N) / (1 + q ^ (N * p))) * ∑ i ∈ Finset.range p, (-1 : K) ^ i *
        padicGenocchiInterp p hp2 q hq α (a + i * N) (p * N)
          (fun hdvd ↦ ha ((Nat.dvd_add_left (dvd_mul_of_dvd_right hN i)).mp hdvd))
          s := by
  refine eq_of_eq_natCast_dvd_add_one (padicGenocchiInterp_continuous hp2 hq α ha hN)
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (padicGenocchiInterp_continuous hp2 hq α
        (fun hdvd ↦ ha ((Nat.dvd_add_left (dvd_mul_of_dvd_right hN i)).mp hdvd))
        (dvd_mul_right p N))))
    (fun m hm ↦ ?_) s
  rw [padicGenocchiInterp_natCast_of_dvd hp2 hq α ha hN hm,
    scaledGenocchiIntegral_distribution_prime hp2 hq α m a N]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.mul_apply, padicGenocchiInterp_natCast_of_dvd hp2 hq α _ (dvd_mul_right p N) hm]

end DistributionPrime

/-- **Continuous $p$-punctured Genocchi interpolation function**
$\widetilde{A}_{p, q}^{(\alpha)}(s, a, N)$ (`main.tex:449-454`):
$$\frac{1 + q^N}{1 + q^{N p}} \sum_{\substack{0 \le i < p \\ p \nmid (a + i N)}} (-1)^i
  \widetilde{A}_{q, \mathrm{rep}}^{(\alpha)}(s, a + i N, p N : q^{p N}),$$
well-defined and continuous across all $s \in \mathbb{Z}_p$ even when $p \nmid N$. -/
noncomputable def padicGenocchiInterpPunctured (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (a N : ℕ) (s : ℤ_[p]) : K :=
  ((1 + q ^ N) / (1 + q ^ (N * p))) * ∑ i ∈ Finset.range p,
    if hi : ¬ p ∣ (a + i * N) then
      (-1 : K) ^ i * padicGenocchiInterp p hp2 q hq α (a + i * N) (p * N) hi s
    else 0

/-- Definitional unfolding of `padicGenocchiInterpPunctured`. -/
theorem padicGenocchiInterpPunctured_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (a N : ℕ) (s : ℤ_[p]) :
    padicGenocchiInterpPunctured p hp2 q hq α a N s =
      ((1 + q ^ N) / (1 + q ^ (N * p))) * ∑ i ∈ Finset.range p,
        if hi : ¬ p ∣ (a + i * N) then
          (-1 : K) ^ i * padicGenocchiInterp p hp2 q hq α (a + i * N) (p * N) hi s
        else 0 := rfl

section PuncturedAPI
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Continuity of `padicGenocchiInterpPunctured` on all of `ℤ_[p]`. -/
theorem padicGenocchiInterpPunctured_continuous (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    (a N : ℕ) : Continuous (padicGenocchiInterpPunctured p hp2 q hq α a N) := by
  refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_)
  by_cases hi : ¬ p ∣ (a + i * N)
  · have hfn : (fun s : ℤ_[p] ↦ if hi' : ¬ p ∣ (a + i * N) then
        (-1 : K) ^ i * padicGenocchiInterp p hp2 q hq α (a + i * N) (p * N) hi' s else 0) =
        fun s ↦ (-1 : K) ^ i *
          padicGenocchiInterp p hp2 q hq α (a + i * N) (p * N) hi s := by
      ext s; split_ifs; rfl
    rw [hfn]
    exact continuous_const.mul (padicGenocchiInterp_continuous hp2 hq α hi (dvd_mul_right p N))
  · have hfn : (fun s : ℤ_[p] ↦ if hi' : ¬ p ∣ (a + i * N) then
        (-1 : K) ^ i * padicGenocchiInterp p hp2 q hq α (a + i * N) (p * N) hi' s else 0) =
        fun _ ↦ (0 : K) := by
      ext s; split_ifs with h'
      · rfl
      · exact absurd h' hi
    rw [hfn]
    exact continuous_const

/-- When `¬ p ∣ a` and `p ∣ N`, `padicGenocchiInterpPunctured` coincides with
`padicGenocchiInterp` for every `s : ℤ_[p]`. -/
theorem padicGenocchiInterpPunctured_eq_padicGenocchiInterp (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (α : ℤ) {a N : ℕ} (ha : ¬ p ∣ a) (hN : p ∣ N) (s : ℤ_[p]) :
    padicGenocchiInterpPunctured p hp2 q hq α a N s =
      padicGenocchiInterp p hp2 q hq α a N ha s := by
  rw [padicGenocchiInterp_distribution_prime hp2 hq α ha hN s, padicGenocchiInterpPunctured_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ¬ p ∣ (a + i * N) :=
    fun hdvd ↦ ha ((Nat.dvd_add_left (dvd_mul_of_dvd_right hN i)).mp hdvd)
  split_ifs; rfl

/-- **Evaluation of `padicGenocchiInterpPunctured` at `(p - 1) ∣ (m + 1)` when `¬ p ∣ N`**:
equals `I(a, N) - (-1)^{i_0} ((1 + q^N)/(1 + q^{N p})) [p]_{q^α}^m I_{q^p}((p⁻¹ a)_N, N)`. -/
theorem padicGenocchiInterpPunctured_natCast_of_dvd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ) {a N m : ℕ} (hN : ¬ p ∣ N) (hm : p - 1 ∣ m + 1) :
    padicGenocchiInterpPunctured p hp2 q hq α a N (m : ℤ_[p]) =
      scaledGenocchiIntegral p hp2 q hq α m a N -
        (-1 : K) ^ (padicPuncturedIndex p a N hN) * ((1 + q ^ N) / (1 + q ^ (N * p))) *
          QAnalogue.qInt (q ^ α) p ^ m *
          scaledGenocchiIntegral p hp2 (q ^ p) (norm_pow_sub_one_lt_one hq p) α m
            (invModNat p a N hN) N := by
  rw [padicGenocchiInterpPunctured_def, ← scaledGenocchiIntegral_punctured_sum_qInt hp2 hq α m a N
    hN, Finset.sum_filter]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · rw [padicGenocchiInterp_natCast_of_dvd hp2 hq α hi (dvd_mul_right p N) hm]

end PuncturedAPI

end ContinuousPrimeAndPunctured

/-! ### 3. Continuous $p$-adic $q$-Dedekind-type D-C sums and repaired Theorem (`ll. 508-520`) -/

section PadicQDedekindSum

/-- **Continuous $p$-adic $q$-Dedekind-type Daehee-Changhee sum with weight $\alpha$**
(`main.tex` lines 490-504, repaired using the continuous $p$-punctured interpolation
$\widetilde{A}_{p, q}^{(\alpha)}$ and division-safe $q$-integers):
$$\widetilde{Y}_{p, q}^{(\alpha)}(s : h, k) =
  \sum_{M = 1}^{k - 1} (-1)^{M - 1} [M]_{q^\alpha}
  \widetilde{A}_{p, q}^{(\alpha)}(s, (h M) \% k, k).$$ -/
noncomputable def padicQDedekindSum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (h k : ℕ) (s : ℤ_[p]) : K :=
  ∑ M ∈ Finset.Ico 1 k, (-1 : K) ^ (M - 1) * QAnalogue.qInt (q ^ α) M *
    padicGenocchiInterpPunctured p hp2 q hq α ((h * M) % k) k s

/-- Definitional unfolding of `padicQDedekindSum`. -/
theorem padicQDedekindSum_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (h k : ℕ) (s : ℤ_[p]) :
    padicQDedekindSum p hp2 q hq α h k s =
      ∑ M ∈ Finset.Ico 1 k, (-1 : K) ^ (M - 1) * QAnalogue.qInt (q ^ α) M *
        padicGenocchiInterpPunctured p hp2 q hq α ((h * M) % k) k s := rfl

section PadicQDedekindAPI
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Continuity of `padicQDedekindSum p hp2 q hq α h k` on all of `ℤ_[p]`. -/
theorem padicQDedekindSum_continuous (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    (h k : ℕ) : Continuous (padicQDedekindSum p hp2 q hq α h k) :=
  continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul (padicGenocchiInterpPunctured_continuous hp2 hq α _ k)

/-- Rational-prefactor form of `padicQDedekindSum` when `q ^ α ≠ 1`. -/
theorem padicQDedekindSum_eq_div (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {α : ℤ}
    (hqα : q ^ α ≠ 1) (h k : ℕ) (s : ℤ_[p]) :
    padicQDedekindSum p hp2 q hq α h k s =
      ∑ M ∈ Finset.Ico 1 k, (-1 : K) ^ (M - 1) * ((1 - q ^ (α * (M : ℤ))) / (1 - q ^ α)) *
        padicGenocchiInterpPunctured p hp2 q hq α ((h * M) % k) k s := by
  have h1α : 1 - q ^ α ≠ 0 := sub_ne_zero.mpr hqα.symm
  rw [padicQDedekindSum_def]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hqInt : QAnalogue.qInt (q ^ α) M = (1 - q ^ (α * (M : ℤ))) / (1 - q ^ α) :=
    (eq_div_iff h1α).mpr
      (by rw [mul_comm, QAnalogue.one_sub_mul_qInt, ← zpow_natCast, ← zpow_mul])
  rw [hqInt]

/-- **Repaired Section 2 Theorem (`main.tex` lines 508-520)**: for `¬ p ∣ k` and
`(p - 1) ∣ (m + 1)`,
$$\widetilde{Y}_{p, q}^{(\alpha)}(m : h, k) = [k]_{q^\alpha}^{m + 1}
  \widetilde{Y}_{m, q}^{(\alpha)}(h, k : q^k) - \frac{1 + q^k}{1 + q^{k p}} [p]_{q^\alpha}^m
  \sum_{M = 1}^{k - 1} (-1)^{M - 1 + i_0((h M)_k, k)} [M]_{q^\alpha}
  I_{-q^{p k}}\bigl((q^{p k})^{-\xi} [((p^{-1} h)_k M) \% k + k \xi]_{q^{\alpha p}}^m\bigr).$$
-/
theorem padicQDedekindSum_natCast_of_dvd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ)
    {h k m : ℕ} (hk : ¬ p ∣ k) (hm : p - 1 ∣ m + 1) :
    padicQDedekindSum p hp2 q hq α h k (m : ℤ_[p]) =
      QAnalogue.qInt (q ^ α) k ^ (m + 1) *
          higherOrderQDedekindSum p hp2 q hq α m h k k (Or.inr (Or.inl dvd_rfl)) -
        ((1 + q ^ k) / (1 + q ^ (k * p))) * QAnalogue.qInt (q ^ α) p ^ m *
          ∑ M ∈ Finset.Ico 1 k, (-1 : K) ^ (M - 1 + padicPuncturedIndex p ((h * M) % k) k hk) *
            QAnalogue.qInt (q ^ α) M *
            scaledGenocchiIntegral p hp2 (q ^ p) (norm_pow_sub_one_lt_one hq p) α m
              ((invModNat p (h % k) k hk * M) % k) k := by
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hk (h0 ▸ dvd_zero p)
  have hkq : QAnalogue.qInt (q ^ α) k ≠ 0 :=
    qInt_ne_zero_of_not_dvd (norm_zpow_sub_one_lt_one hq α) hk
  rw [padicQDedekindSum_def, qInt_pow_mul_higherOrderQDedekindSum_eq_sum_scaledGenocchi hp2 hq α m
    h k hkq]
  have hterm : ∑ M ∈ Finset.Ico 1 k, (-1 : K) ^ (M - 1) * QAnalogue.qInt (q ^ α) M *
        padicGenocchiInterpPunctured p hp2 q hq α ((h * M) % k) k (m : ℤ_[p]) =
      (∑ M ∈ Finset.Ico 1 k, (-1 : K) ^ (M - 1) * QAnalogue.qInt (q ^ α) M *
        scaledGenocchiIntegral p hp2 q hq α m ((h * M) % k) k) -
      ∑ M ∈ Finset.Ico 1 k, ((1 + q ^ k) / (1 + q ^ (k * p))) * QAnalogue.qInt (q ^ α) p ^ m *
        ((-1 : K) ^ (M - 1 + padicPuncturedIndex p ((h * M) % k) k hk) *
          QAnalogue.qInt (q ^ α) M *
          scaledGenocchiIntegral p hp2 (q ^ p) (norm_pow_sub_one_lt_one hq p) α m
            ((invModNat p (h % k) k hk * M) % k) k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [padicGenocchiInterpPunctured_natCast_of_dvd hp2 hq α hk hm,
      invModNat_mul_mod_eq hk hk0, pow_add]
    ring
  rw [hterm, ← Finset.mul_sum]

/-- Rational-quotient form of the repaired Section 2 Theorem when `q ^ α ≠ 1`. -/
theorem padicQDedekindSum_natCast_of_dvd_div (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {α : ℤ}
    (hqα : q ^ α ≠ 1) {h k m : ℕ} (hk : ¬ p ∣ k) (hm : p - 1 ∣ m + 1) :
    padicQDedekindSum p hp2 q hq α h k (m : ℤ_[p]) =
      ((1 - q ^ (α * (k : ℤ))) / (1 - q ^ α)) ^ (m + 1) *
          higherOrderQDedekindSum p hp2 q hq α m h k k (Or.inr (Or.inl dvd_rfl)) -
        ((1 + q ^ k) / (1 + q ^ (k * p))) *
          ((1 - q ^ (α * (p : ℤ))) / (1 - q ^ α)) ^ m *
          ∑ M ∈ Finset.Ico 1 k, (-1 : K) ^ (M - 1 + padicPuncturedIndex p ((h * M) % k) k hk) *
            ((1 - q ^ (α * (M : ℤ))) / (1 - q ^ α)) *
            scaledGenocchiIntegral p hp2 (q ^ p) (norm_pow_sub_one_lt_one hq p) α m
              ((invModNat p (h % k) k hk * M) % k) k := by
  have h1α : 1 - q ^ α ≠ 0 := sub_ne_zero.mpr hqα.symm
  have hqInt_eq : ∀ n : ℕ, QAnalogue.qInt (q ^ α) n = (1 - q ^ (α * (n : ℤ))) / (1 - q ^ α) :=
    fun n ↦ (eq_div_iff h1α).mpr
      (by rw [mul_comm, QAnalogue.one_sub_mul_qInt, ← zpow_natCast, ← zpow_mul])
  simpa only [hqInt_eq] using padicQDedekindSum_natCast_of_dvd hp2 hq α hk hm

end PadicQDedekindAPI

end PadicQDedekindSum

/-! ### 4. Concrete $\mathbb{Q}_3$ witnesses and refutations of literal lines 508-520 -/

section Witnesses

/-- Literal right-hand side of the Section 2 theorem display (`main.tex` lines 514-518). -/
noncomputable def literalPadicDedekindTheoremRHS (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (m h k : ℕ) (hk : ¬ p ∣ k) : K :=
  ((1 - q ^ (α * (k : ℤ))) / (1 - q ^ α)) ^ (m + 1) *
      higherOrderQDedekindSum p hp2 q hq α m h k k (Or.inr (Or.inl dvd_rfl)) -
    ((1 - q ^ (α * (k : ℤ))) / (1 - q ^ α)) ^ (m + 1) *
      ((1 - q ^ (α * (k : ℤ) * (p : ℤ))) / (1 - q ^ (α * (k : ℤ)))) *
      higherOrderQDedekindSum p hp2 q hq α m (invModNat p (h % k) k hk) k (p * k)
        (Or.inr (Or.inl (dvd_mul_left k p)))

private lemma norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num

private lemma scaledGenocchiIntegral_one_one_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖q - 1‖ < 1) (hq1 : q ≠ 1) (a N : ℕ) :
    scaledGenocchiIntegral p hp2 q hq 1 1 a N = (1 + q ^ N - 2 * q ^ a) / (2 * (1 - q)) := by
  have hqN : ‖q ^ N - 1‖ < 1 := norm_pow_sub_one_lt_one hq N
  have hqN_inv : ‖(q ^ N)⁻¹ - 1‖ < 1 := norm_inv_sub_one_lt_one hqN
  have hqN0 : q ^ N ≠ 0 := ne_zero_of_norm_sub_one_lt_one hqN
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have h20 : (2 : K) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  have hfun : padicQPow p (q ^ N)⁻¹ hqN_inv *
      ((padicQBracket p (q ^ (1 : ℤ)) (norm_zpow_sub_one_lt_one hq 1)).comp
        ⟨fun ξ ↦ (a : ℤ_[p]) + (N : ℤ_[p]) * ξ, by fun_prop⟩) ^ 1 =
      (1 - q)⁻¹ • (padicQPow p (q ^ N)⁻¹ hqN_inv - q ^ a • ContinuousMap.const ℤ_[p] (1 : K)) := by
    ext ξ
    simp only [ContinuousMap.mul_apply, pow_one, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply, smul_eq_mul]
    have hq1_br : padicQBracket p (q ^ (1 : ℤ)) (norm_zpow_sub_one_lt_one hq 1) =
        padicQBracket p q hq :=
      padicQBracket_congr_base _ _ (zpow_one q)
    have hbr : padicQBracket p (q ^ (1 : ℤ)) (norm_zpow_sub_one_lt_one hq 1)
        ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ) =
        (1 - q)⁻¹ * (1 - q ^ a * padicQPow p (q ^ N) hqN ξ) := by
      have htel := one_sub_mul_padicQBracket (p := p) q hq ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ)
      rw [padicQPow_add, padicQPow_natCast] at htel
      have hscale : padicQPow p q hq ((N : ℤ_[p]) * ξ) = padicQPow p (q ^ N) hqN ξ := by
        have h := padicQPow_zpow_left (p := p) hq (N : ℤ)
          (hm := by simpa only [zpow_natCast] using hqN) ξ
        rw [Int.cast_natCast] at h
        exact h.symm.trans (congrFun (congrArg DFunLike.coe
          (padicQPow_congr_base _ _ (zpow_natCast q N))) ξ)
      rw [hq1_br]
      rw [hscale] at htel
      exact (eq_inv_mul_iff_mul_eq₀ h1q).mpr htel
    have hinv_cancel : padicQPow p (q ^ N)⁻¹ hqN_inv ξ * padicQPow p (q ^ N) hqN ξ = 1 := by
      rw [padicQPow_inv hqN, inv_mul_cancel₀ (padicQPow_ne_zero _ _ _)]
    rw [hbr]
    linear_combination -(1 - q)⁻¹ * q ^ a * hinv_cancel
  rw [scaledGenocchiIntegral_def, hfun, map_smul, map_sub, map_smul,
    fermionicQIntegral_padicQPow hp2 hqN hqN_inv, fermionicQIntegral_const hp2 hqN 1,
    mul_inv_cancel₀ hqN0, one_add_one_eq_two]
  simp only [smul_eq_mul, mul_one]
  field_simp [h1q, h20]

/-- **Non-vacuity witness for Eq. (2.1)** in $\mathbb{Q}_3$: at $p = 3, q = 4, \alpha = 1, m = 1,
h = 1, k = 3$ (so $3 \mid 3$, $3 - 1 \mid 1 + 1$, and $3 \nmid 1 \cdot M$ for $M \in \{1, 2\}$),
both sides of Eq. (2.1) equal $18 \ne 0$. -/
theorem higherOrderQDedekindSum_eq21_padic_three_four :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      let hpk : 3 ∣ 3 := by decide
      let hMp : ∀ M ∈ Finset.Ico 1 3, ¬ 3 ∣ 1 * M := by decide
      3 - 1 ∣ 1 + 1 ∧
      ((1 - (4 : ℚ_[3]) ^ ((1 : ℤ) * ((3 : ℕ) : ℤ))) / (1 - (4 : ℚ_[3]) ^ (1 : ℤ))) ^ (1 + 1) *
          higherOrderQDedekindSum 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 3 3
            (Or.inr (Or.inl dvd_rfl)) = 18 ∧
      (∑ M ∈ (Finset.Ico 1 3).attach, (-1 : ℚ_[3]) ^ (M.1 - 1) *
          ((1 - (4 : ℚ_[3]) ^ ((1 : ℤ) * ((M.1 : ℕ) : ℤ))) / (1 - (4 : ℚ_[3]) ^ (1 : ℤ))) *
          padicGenocchiInterp 3 (by decide) (4 : ℚ_[3]) hq 1 ((1 * M.1) % 3) 3
            (fun hdvd ↦ hMp M.1 M.2 ((Nat.dvd_mod_iff hpk).mp hdvd)) (1 : ℤ_[3])) =
        18 := by
  have hq := norm_four_sub_one_padic_three
  have hpk : 3 ∣ 3 := by decide
  have hm : 3 - 1 ∣ 1 + 1 := by decide
  have hMp : ∀ M ∈ Finset.Ico 1 3, ¬ 3 ∣ 1 * M := by decide
  have hq1 : (4 : ℚ_[3]) ≠ 1 := by norm_num
  have hlhs : ((1 - (4 : ℚ_[3]) ^ ((1 : ℤ) * ((3 : ℕ) : ℤ))) /
        (1 - (4 : ℚ_[3]) ^ (1 : ℤ))) ^ (1 + 1) *
      higherOrderQDedekindSum 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 3 3
        (Or.inr (Or.inl dvd_rfl)) = 18 := by
    have hqInt3 : QAnalogue.qInt ((4 : ℚ_[3]) ^ (1 : ℤ)) 3 =
        (1 - (4 : ℚ_[3]) ^ ((1 : ℤ) * ((3 : ℕ) : ℤ))) / (1 - (4 : ℚ_[3]) ^ (1 : ℤ)) := by
      simp [QAnalogue.qInt_def, Finset.sum_range_succ]; norm_num
    rw [← hqInt3, qInt_pow_mul_higherOrderQDedekindSum_eq_sum_scaledGenocchi (by decide) hq 1 1 1
        3 (by simp [QAnalogue.qInt_def, Finset.sum_range_succ]; norm_num),
      show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) from by decide, Finset.sum_pair (by decide)]
    simp only [scaledGenocchiIntegral_one_one_eq (p := 3) (by decide) hq hq1, QAnalogue.qInt_def,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have heq := one_sub_zpow_div_pow_mul_higherOrderQDedekindSum_eq_sum_padicGenocchiInterp
    (p := 3) (by decide) hq (α := 1) hpk (by norm_num) hm hMp
  exact ⟨hq, hm, hlhs, heq.symm.trans hlhs⟩

/-- **First $\mathbb{Q}_3$ refutation of literal Section 2 Theorem (`main.tex` lines 508-520)**:
at $p = 3, q = 4, \alpha = 1, h = 1, k = 2, m = 1$ (with $\gcd(1, 2) = 1$, $3 \nmid 2$,
$3 - 1 \mid 1 + 1$), `padicQDedekindSum` equals $-1023 / 241$ whereas the literal RHS evaluates
to $660 \ne -1023 / 241$. -/
theorem padicQDedekindSum_literal_ne_three_four_two :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      let hk : ¬ 3 ∣ 2 := by decide
      Nat.Coprime 1 2 ∧
      padicQDedekindSum 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 (1 : ℤ_[3]) = -1023 / 241 ∧
      literalPadicDedekindTheoremRHS 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 2 hk = 660 ∧
      padicQDedekindSum 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 (1 : ℤ_[3]) ≠
        literalPadicDedekindTheoremRHS 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 2 hk := by
  have hq := norm_four_sub_one_padic_three
  have hk : ¬ 3 ∣ 2 := by decide
  have hq1 : (4 : ℚ_[3]) ≠ 1 := by norm_num
  have hqp1 : (4 : ℚ_[3]) ^ 3 ≠ 1 := by norm_num
  have hinv : invModNat 3 (1 % 2) 2 hk = 1 :=
    (eq_invModNat_of_modEq (p := 3) hk (by decide) (by decide) (by decide)).symm
  have hi0 : padicPuncturedIndex 3 ((1 * 1) % 2) 2 hk = 1 :=
    (eq_padicPuncturedIndex_of_dvd (p := 3) hk (by decide) (by decide)).symm
  have hlhs : padicQDedekindSum 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 (1 : ℤ_[3]) = -1023 / 241 := by
    rw [← Nat.cast_one (R := ℤ_[3]), padicQDedekindSum_natCast_of_dvd_div (p := 3) (by decide) hq
      (α := 1) (by norm_num) hk (by decide),
      higherOrderQDedekindSum_of_dvd (by decide) (4 : ℚ_[3]) hq 1 1 1 2 2 dvd_rfl,
      show Finset.Ico 1 2 = ({1} : Finset ℕ) from by decide]
    simp only [Finset.sum_singleton, hinv, hi0, Nat.div_self (by decide : 0 < 2),
      scaledGenocchiIntegral_one_one_eq (p := 3) (by decide) hq hq1,
      scaledGenocchiIntegral_one_one_eq (p := 3) (by decide) (norm_pow_sub_one_lt_one hq 3) hqp1,
      QAnalogue.qInt_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hlit : literalPadicDedekindTheoremRHS 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 2 hk = 660 := by
    rw [literalPadicDedekindTheoremRHS,
      higherOrderQDedekindSum_of_dvd (by decide) (4 : ℚ_[3]) hq 1 1 1 2 2 dvd_rfl,
      higherOrderQDedekindSum_of_dvd (by decide) (4 : ℚ_[3]) hq 1 1 (invModNat 3 (1 % 2) 2 hk) 2
        (3 * 2) (dvd_mul_left 2 3),
      show Finset.Ico 1 2 = ({1} : Finset ℕ) from by decide, Finset.sum_singleton, hinv]
    simp only [Nat.div_self (by decide : 0 < 2),
      show (3 * 2) / 2 = 3 from by decide,
      scaledGenocchiIntegral_one_one_eq (p := 3) (by decide) hq hq1, QAnalogue.qInt_def,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  refine ⟨hq, by decide, hlhs, hlit, ?_⟩
  rw [hlhs, hlit]; norm_num

/-- **Second $\mathbb{Q}_3$ refutation of literal Section 2 Theorem (`main.tex` lines 508-520)**:
at $p = 3, q = 4, \alpha = 1, h = 2, k = 5, m = 1$ (with $\gcd(2, 5) = 1$, $3 \nmid 5$,
$3 - 1 \mid 1 + 1$, and non-constant $i_0(M) \in \{2, 1, 1, 0\}$), `padicQDedekindSum` equals
$-8044222180 / 1047553$ whereas the literal RHS equals $-12174246964 \ne -8044222180 / 1047553$.
-/
theorem padicQDedekindSum_literal_ne_three_four_five :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      let hk : ¬ 3 ∣ 5 := by decide
      Nat.Coprime 2 5 ∧
      padicQDedekindSum 3 (by decide) (4 : ℚ_[3]) hq 1 2 5 (1 : ℤ_[3]) =
        -8044222180 / 1047553 ∧
      literalPadicDedekindTheoremRHS 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 5 hk = -12174246964 ∧
      padicQDedekindSum 3 (by decide) (4 : ℚ_[3]) hq 1 2 5 (1 : ℤ_[3]) ≠
        literalPadicDedekindTheoremRHS 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 5 hk := by
  have hq := norm_four_sub_one_padic_three
  have hk : ¬ 3 ∣ 5 := by decide
  have hq1 : (4 : ℚ_[3]) ≠ 1 := by norm_num
  have hqp1 : (4 : ℚ_[3]) ^ 3 ≠ 1 := by norm_num
  have hinv : invModNat 3 (2 % 5) 5 hk = 4 :=
    (eq_invModNat_of_modEq (p := 3) hk (by decide) (by decide) (by decide)).symm
  have hi0_1 : padicPuncturedIndex 3 ((2 * 1) % 5) 5 hk = 2 :=
    (eq_padicPuncturedIndex_of_dvd (p := 3) hk (by decide) (by decide)).symm
  have hi0_2 : padicPuncturedIndex 3 ((2 * 2) % 5) 5 hk = 1 :=
    (eq_padicPuncturedIndex_of_dvd (p := 3) hk (by decide) (by decide)).symm
  have hi0_3 : padicPuncturedIndex 3 ((2 * 3) % 5) 5 hk = 1 :=
    (eq_padicPuncturedIndex_of_dvd (p := 3) hk (by decide) (by decide)).symm
  have hi0_4 : padicPuncturedIndex 3 ((2 * 4) % 5) 5 hk = 0 :=
    (eq_padicPuncturedIndex_of_dvd (p := 3) hk (by decide) (by decide)).symm
  have hIco : Finset.Ico 1 5 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hlhs : padicQDedekindSum 3 (by decide) (4 : ℚ_[3]) hq 1 2 5 (1 : ℤ_[3]) =
      -8044222180 / 1047553 := by
    rw [← Nat.cast_one (R := ℤ_[3]), padicQDedekindSum_natCast_of_dvd_div (p := 3) (by decide) hq
      (α := 1) (by norm_num) hk (by decide),
      higherOrderQDedekindSum_of_dvd (by decide) (4 : ℚ_[3]) hq 1 1 2 5 5 dvd_rfl,
      hIco, hinv]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton,
      Nat.div_self (by decide : 0 < 5), hi0_1, hi0_2, hi0_3, hi0_4,
      scaledGenocchiIntegral_one_one_eq (p := 3) (by decide) hq hq1,
      scaledGenocchiIntegral_one_one_eq (p := 3) (by decide) (norm_pow_sub_one_lt_one hq 3) hqp1,
      QAnalogue.qInt_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hlit : literalPadicDedekindTheoremRHS 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 5 hk =
      -12174246964 := by
    rw [literalPadicDedekindTheoremRHS,
      higherOrderQDedekindSum_of_dvd (by decide) (4 : ℚ_[3]) hq 1 1 2 5 5 dvd_rfl,
      higherOrderQDedekindSum_of_dvd (by decide) (4 : ℚ_[3]) hq 1 1 (invModNat 3 (2 % 5) 5 hk) 5
        (3 * 5) (dvd_mul_left 5 3),
      hIco, hinv]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton,
      Nat.div_self (by decide : 0 < 5), show (3 * 5) / 5 = 3 from by decide,
      scaledGenocchiIntegral_one_one_eq (p := 3) (by decide) hq hq1, QAnalogue.qInt_def,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  refine ⟨hq, by decide, hlhs, hlit, ?_⟩
  rw [hlhs, hlit]; norm_num

/-- **Non-divisible `¬ k ∣ l` witness** at $q = 1$: verifies `higherOrderQDedekindSum_one_q`
on $\mathbb{Q}_5$ at $(k, l) = (2, 3)$ and on $\mathbb{Q}_3$ at $(k, l) = (2, 1)$ (giving
$-1 / 8 = S_2(1, 2) \ne 0$). -/
theorem higherOrderQDedekindSum_one_q_nondiv_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    higherOrderQDedekindSum 5 (by decide) (1 : ℚ_[5]) (by simp) 1 2 1 2 3
        (Or.inr (Or.inr (by decide))) = -1 / 8 ∧
      higherOrderQDedekindSum 3 (by decide) (1 : ℚ_[3]) (by simp) 1 2 1 2 1
        (Or.inr (Or.inr (by decide))) = -1 / 8 ∧
      dedekindDCSum 2 1 2 = -1 / 8 := by
  have hd : dedekindDCSum 2 1 2 = -1 / 8 := by
    rw [dedekindDCSum_def, show Finset.Ico 1 2 = ({1} : Finset ℕ) from by decide,
      Finset.sum_singleton, periodicEuler_of_mem_Ico 2 ⟨by norm_num, by norm_num⟩,
      Polynomial.euler_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]; norm_num
  refine ⟨?_, ?_, hd⟩
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [higherOrderQDedekindSum_one_q (by decide) 1 2 1 2 3 (by decide)
        (Or.inr (Or.inr (by decide))), hd]
    norm_num
  · rw [higherOrderQDedekindSum_one_q (by decide) 1 2 1 2 1 (by decide)
        (Or.inr (Or.inr (by decide))), hd]
    norm_num

end Witnesses

end Papers.arxiv_1211_2350
