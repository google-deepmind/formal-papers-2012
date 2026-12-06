module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, "A note on
   the values of the weighted q-Bernstein polynomials and modified q-Genocchi numbers with
   weight alpha and beta via the p-adic q-integral on Zp", arXiv:1201.3669v2,
   https://arxiv.org/abs/1201.3669, DOI: https://doi.org/10.1186/s13662-015-0369-y. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1201_3669.GenocchiIdentities

/-!
# Fermionic $p$-adic $q$-Integrals of Weighted $q$-Bernstein Polynomials and Genocchi Identities

This module formalizes Section 3 of Aracı and Acikgoz (`arXiv:1201.3669v2`; equation numbers
follow the compiled `\numberwithin{equation}{section}` numbering):
* **Equations (3.1) and (3.2)**: $p$-adic weighted $q$-Bernstein polynomials
  `padicWeightedQBernstein` on $\mathbb{Z}_p$ and their reflection symmetry
  $B_{k,n}^{(\alpha)}(x, q) = B_{n-k,n}^{(\alpha)}(1 - x, q^{-1})$ (`padicWeightedQBernstein_symm`);
* **Equations (3.3) (repaired) and (3.4), and Theorem 6 (repaired)**: fermionic $p$-adic
  $q$-integral of a single weighted $q$-Bernstein polynomial expanded in both bases and the
  resulting alternating binomial identity for modified $(\alpha, \beta)$-weighted $q$-Genocchi
  numbers (`fermionicQIntegral_padicWeightedQBernstein_eq_sum`,
  `fermionicQIntegral_padicWeightedQBernstein_repaired`,
  `sum_choose_modifiedQGenocchi_repaired`);
* **Equation (3.5), Theorem 7 (repaired), and Corollary 2 (repaired)**: fermionic $p$-adic
  $q$-integral of a product of two weighted $q$-Bernstein polynomials and the resulting identity
  (`fermionicQIntegral_padicWeightedQBernstein_mul_eq_sum`,
  `fermionicQIntegral_padicWeightedQBernstein_mul_repaired`,
  `sum_choose_modifiedQGenocchi_mul_repaired`);
* **Equation (3.6), Theorem 8 (repaired), and Corollary 3 (repaired)**: fermionic $p$-adic
  $q$-integral of an $s$-fold product of weighted $q$-Bernstein polynomials and the resulting
  general combinatorial identity (`fermionicQIntegral_prod_padicWeightedQBernstein_eq_sum`,
  `fermionicQIntegral_prod_padicWeightedQBernstein_repaired`,
  `sum_choose_modifiedQGenocchi_prod_repaired`).

## Main declarations

* `Papers.arxiv_1201_3669.padicWeightedQBernstein`,
  `Papers.arxiv_1201_3669.padicWeightedQBernsteinMap`: $p$-adic weighted $q$-Bernstein
  polynomials $B_{k,n}^{(\alpha)}(x, q)$ on $\mathbb{Z}_p$ (eq. (3.1)).
* `Papers.arxiv_1201_3669.padicWeightedQBernstein_symm`: symmetry eq. (3.2).
* `Papers.arxiv_1201_3669.fermionicQIntegral_padicWeightedQBernstein_eq_sum`: eq. (3.4).
* `Papers.arxiv_1201_3669.fermionicQIntegral_padicWeightedQBernstein_repaired`,
  `Papers.arxiv_1201_3669.sum_choose_modifiedQGenocchi_repaired`: repaired eq. (3.3) and
  Theorem 6.
* `Papers.arxiv_1201_3669.fermionicQIntegral_padicWeightedQBernstein_mul_eq_sum`,
  `Papers.arxiv_1201_3669.fermionicQIntegral_padicWeightedQBernstein_mul_repaired`,
  `Papers.arxiv_1201_3669.sum_choose_modifiedQGenocchi_mul_repaired`: eq. (3.5), repaired
  Theorem 7, and repaired Corollary 2.
* `Papers.arxiv_1201_3669.fermionicQIntegral_prod_padicWeightedQBernstein_eq_sum`,
  `Papers.arxiv_1201_3669.fermionicQIntegral_prod_padicWeightedQBernstein_repaired`,
  `Papers.arxiv_1201_3669.sum_choose_modifiedQGenocchi_prod_repaired`: eq. (3.6), repaired
  Theorem 8, and repaired Corollary 3.

## Source correspondence

- `main.tex`, Section 3 (`arXiv:1201.3669v2`):
  - Eq. (3.1): `padicWeightedQBernstein`, `padicWeightedQBernsteinMap`.
  - Eq. (3.2): `padicWeightedQBernstein_symm`.
  - Eq. (3.3) (repaired): `fermionicQIntegral_padicWeightedQBernstein_repaired`.
  - Eq. (3.4): `fermionicQIntegral_padicWeightedQBernstein_eq_sum`.
  - Theorem 6 (repaired): `sum_choose_modifiedQGenocchi_repaired`.
  - Theorem 7 (repaired): `fermionicQIntegral_padicWeightedQBernstein_mul_repaired`.
  - Eq. (3.5): `fermionicQIntegral_padicWeightedQBernstein_mul_eq_sum`.
  - Corollary 2 (repaired): `sum_choose_modifiedQGenocchi_mul_repaired`.
  - Theorem 8 (repaired): `fermionicQIntegral_prod_padicWeightedQBernstein_repaired`.
  - Eq. (3.6): `fermionicQIntegral_prod_padicWeightedQBernstein_eq_sum`.
  - Corollary 3 (repaired): `sum_choose_modifiedQGenocchi_prod_repaired`.

## Formalization notes

Equation (3.3), Theorem 6, Theorem 7, Corollary 2, Theorem 8, and Corollary 3 in
`main.tex` inherit the factor $q^{\alpha-\beta}$ instead of $q^\beta$
from Corollary 1, and Theorem 8 has a typographical `d\mu_{-q}` in place of `d\mu_{-q^\beta}`.
Counterexamples are proved in `Papers.arxiv_1201_3669.ErrataWitnesses` and documented in
`README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1201_3669

/-- $p$-adic weighted $q$-Bernstein polynomial $B_{k,n}^{(\alpha)}(x, q) =
\binom{n}{k} [x]_{q^\alpha}^k [1 - x]_{q^{-\alpha}}^{n - k}$ on $\mathbb{Z}_p$
(eq. (3.1) of `arXiv:1201.3669v2`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def padicWeightedQBernstein (p : ℕ) [Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (k n : ℕ) (x : ℤ_[p]) : K :=
  (n.choose k : K) *
    (PadicInt.padicQBracket p (q ^ α) (PadicInt.norm_zpow_sub_one_lt_one hq α) x) ^ k *
    (PadicInt.padicQBracket p (q ^ (-α)) (PadicInt.norm_zpow_sub_one_lt_one hq (-α))
      (1 - x)) ^ (n - k)

/-- Unfolding of `padicWeightedQBernstein`. -/
theorem padicWeightedQBernstein_def {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (k n : ℕ) (x : ℤ_[p]) :
    padicWeightedQBernstein p q hq α k n x =
      (n.choose k : K) *
        (PadicInt.padicQBracket p (q ^ α) (PadicInt.norm_zpow_sub_one_lt_one hq α) x) ^ k *
        (PadicInt.padicQBracket p (q ^ (-α)) (PadicInt.norm_zpow_sub_one_lt_one hq (-α))
          (1 - x)) ^ (n - k) := rfl

/-- Continuity of `padicWeightedQBernstein` on $\mathbb{Z}_p$. -/
@[fun_prop]
theorem continuous_padicWeightedQBernstein {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (k n : ℕ) :
    Continuous (padicWeightedQBernstein p q hq α k n) := by
  unfold padicWeightedQBernstein
  fun_prop

/-- $p$-adic weighted $q$-Bernstein polynomial bundled as a continuous function in `C(ℤ_[p], K)`.
-/
@[expose, nolint defsWithUnderscore]
noncomputable def padicWeightedQBernsteinMap (p : ℕ) [Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (k n : ℕ) : C(ℤ_[p], K) where
  toFun := padicWeightedQBernstein p q hq α k n
  continuous_toFun := continuous_padicWeightedQBernstein q hq α k n

section BernsteinDef

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Pointwise evaluation of `padicWeightedQBernsteinMap`. -/
@[simp, grind =]
theorem padicWeightedQBernsteinMap_apply (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ) (k n : ℕ)
    (x : ℤ_[p]) :
    padicWeightedQBernsteinMap p q hq α k n x = padicWeightedQBernstein p q hq α k n x := rfl

/-- Classical specialization at $q = 1$: `padicWeightedQBernstein p 1 _ α k n x` evaluates
Mathlib's `(bernsteinPolynomial K n k).eval` at `TauCeti.padicIntAlgebraMap p K x`. -/
theorem padicWeightedQBernstein_one_left (α : ℤ) (k n : ℕ) (x : ℤ_[p]) :
    padicWeightedQBernstein p (1 : K) (by simp) α k n x =
      (bernsteinPolynomial K n k).eval (TauCeti.padicIntAlgebraMap p K x) := by
  rw [padicWeightedQBernstein_def, bernsteinPolynomial]
  simp only [one_zpow, PadicInt.padicQBracket_one_left, map_sub, map_one, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one]

/-- **Equation (3.2)** of `arXiv:1201.3669v2`: reflection symmetry
`B_{k,n}^{(α)}(x, q) = B_{n - k, n}^{(α)}(1 - x, q⁻¹)` for `k ≤ n` and `x : ℤ_[p]`. -/
theorem padicWeightedQBernstein_symm {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ) {k n : ℕ}
    (hk : k ≤ n) (x : ℤ_[p]) :
    padicWeightedQBernstein p q hq α k n x =
      padicWeightedQBernstein p q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq) α (n - k) n (1 - x) := by
  have hinv1 : (q⁻¹) ^ α = q ^ (-α) := by rw [inv_zpow, zpow_neg]
  have hinv2 : (q⁻¹) ^ (-α) = q ^ α := by rw [inv_zpow, zpow_neg, inv_inv]
  rw [padicWeightedQBernstein_def, padicWeightedQBernstein_def, Nat.choose_symm hk,
    Nat.sub_sub_self hk, sub_sub_cancel]
  have hb1 :
      PadicInt.padicQBracket p ((q⁻¹) ^ α)
          (PadicInt.norm_zpow_sub_one_lt_one (PadicInt.norm_inv_sub_one_lt_one hq) α) (1 - x) =
        PadicInt.padicQBracket p (q ^ (-α))
          (PadicInt.norm_zpow_sub_one_lt_one hq (-α)) (1 - x) := by
    simp only [hinv1]
  have hb2 :
      PadicInt.padicQBracket p ((q⁻¹) ^ (-α))
          (PadicInt.norm_zpow_sub_one_lt_one (PadicInt.norm_inv_sub_one_lt_one hq) (-α)) x =
        PadicInt.padicQBracket p (q ^ α) (PadicInt.norm_zpow_sub_one_lt_one hq α) x := by
    simp only [hinv2]
  rw [hb1, hb2]
  ring

end BernsteinDef

section IntegralExpansions

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- First binomial expansion helper: expanding `[1 - ξ]_{q^{-α}}^b = (1 - [ξ]_{q^α})^b` under
`I_{-q^β}(q^{-β ξ} [ξ]_{q^α}^a [1 - ξ]_{q^{-α}}^b)`. -/
theorem fermionicQIntegral_padicQBracket_pow_mul_one_sub_eq_sum (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (α β : ℤ) (a b : ℕ) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β)
        ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            ((PadicInt.padicQBracket p (q ^ α)
              (PadicInt.norm_zpow_sub_one_lt_one hq α) ξ) ^ a *
            (PadicInt.padicQBracket p (q ^ (-α))
              (PadicInt.norm_zpow_sub_one_lt_one hq (-α)) (1 - ξ)) ^ b),
          by fun_prop⟩ =
      ∑ l ∈ Finset.range (b + 1), (b.choose l : K) * (-1 : K) ^ l *
        (modifiedQGenocchi p hp2 q hq α β (l + a + 1) / ((l + a + 1 : ℕ) : K)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  set u : K := q ^ α
  have hu : ‖u - 1‖ < 1 := PadicInt.norm_zpow_sub_one_lt_one hq α
  have huinv : ‖u⁻¹ - 1‖ < 1 := PadicInt.norm_inv_sub_one_lt_one hu
  have hinv_eq : u⁻¹ = q ^ (-α) := (zpow_neg q α).symm
  let g0 : C(ℤ_[p], K) :=
    ⟨fun ξ ↦ (PadicInt.padicQBracket p u hu ξ) ^ a *
        (PadicInt.padicQBracket p (q ^ (-α)) (PadicInt.norm_zpow_sub_one_lt_one hq (-α))
          (1 - ξ)) ^ b,
      by fun_prop⟩
  refine Eq.trans (fermionicQIntegral_padicQPow_neg_mul_eq hp2 hq β g0) ?_
  have hexp :
      g0 =
        ∑ l ∈ Finset.range (b + 1), ((b.choose l : K) * (-1 : K) ^ l) •
          ⟨fun ξ ↦ (PadicInt.padicQBracket p u hu ξ) ^ (l + a), by fun_prop⟩ := by
    ext ξ
    simp only [g0, ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    have hbr :
        PadicInt.padicQBracket p (q ^ (-α)) (PadicInt.norm_zpow_sub_one_lt_one hq (-α)) (1 - ξ) =
          1 - PadicInt.padicQBracket p u hu ξ := by
      have h1 := PadicInt.padicQBracket_one_sub_inv (p := p) hu (hu' := huinv) ξ
      simpa only [hinv_eq] using h1
    rw [hbr, sub_eq_add_neg (1 : K) (PadicInt.padicQBracket p u hu ξ),
      add_comm (1 : K), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, pow_add]
    ring
  rw [hexp, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, modifiedQGenocchi_def,
    modifiedQGenocchiPoly_succ_eq_fermionicIntegral hp2 hq α β (l + a) 0]
  have hzero :
      (⟨fun ξ : ℤ_[p] ↦ (PadicInt.padicQBracket p (q ^ α)
          (PadicInt.norm_zpow_sub_one_lt_one hq α) (0 + ξ)) ^ (l + a), by fun_prop⟩ :
          C(ℤ_[p], K)) =
        ⟨fun ξ : ℤ_[p] ↦ (PadicInt.padicQBracket p u hu ξ) ^ (l + a), by fun_prop⟩ := by
    ext ξ; dsimp only [ContinuousMap.coe_mk, u]; rw [zero_add]
  rw [hzero]
  have hden0 : ((l + a + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp [hden0]

/-- Second binomial expansion helper: expanding `[ξ]_{q^α}^a = (1 - [1 - ξ]_{q^{-α}})^a` for
`1 ≤ b` via repaired Corollary 1. -/
theorem fermionicQIntegral_padicQBracket_pow_mul_one_sub_eq_inv_sum (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (α β : ℤ) (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β)
        ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            ((PadicInt.padicQBracket p (q ^ α)
              (PadicInt.norm_zpow_sub_one_lt_one hq α) ξ) ^ a *
            (PadicInt.padicQBracket p (q ^ (-α))
              (PadicInt.norm_zpow_sub_one_lt_one hq (-α)) (1 - ξ)) ^ b),
          by fun_prop⟩ =
      ∑ l ∈ Finset.range (a + 1), (a.choose l : K) * (-1 : K) ^ (a + l) *
        (qBracket (q ^ β) 2 +
          q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
            α β (a + b - l + 1) / ((a + b - l + 1 : ℕ) : K)) := by
  set u : K := q ^ α
  have hu : ‖u - 1‖ < 1 := PadicInt.norm_zpow_sub_one_lt_one hq α
  have hqi : ‖q⁻¹ - 1‖ < 1 := PadicInt.norm_inv_sub_one_lt_one hq
  have huai : ‖(q⁻¹) ^ α - 1‖ < 1 := PadicInt.norm_zpow_sub_one_lt_one hqi α
  have hinv_eq : (q⁻¹) ^ α = q ^ (-α) := by rw [inv_zpow, zpow_neg]
  let g0 : C(ℤ_[p], K) :=
    ⟨fun ξ ↦ (PadicInt.padicQBracket p u hu ξ) ^ a *
        (PadicInt.padicQBracket p (q ^ (-α)) (PadicInt.norm_zpow_sub_one_lt_one hq (-α))
          (1 - ξ)) ^ b,
      by fun_prop⟩
  have hbr_eq :
      PadicInt.padicQBracket p (q ^ (-α)) (PadicInt.norm_zpow_sub_one_lt_one hq (-α)) =
        PadicInt.padicQBracket p ((q⁻¹) ^ α) huai := by
    have hqia : (q⁻¹) ^ α = q ^ (-α) := by rw [inv_zpow, zpow_neg]
    simp only [hqia]
  have hbr_u :
      PadicInt.padicQBracket p u⁻¹ (PadicInt.norm_inv_sub_one_lt_one hu) =
        PadicInt.padicQBracket p ((q⁻¹) ^ α) huai := by
    have huia : (q⁻¹) ^ α = u⁻¹ := inv_zpow q α
    simp only [huia]
  have hexp :
      g0 =
        ∑ l ∈ Finset.range (a + 1), ((a.choose l : K) * (-1 : K) ^ (a + l)) •
          ⟨fun ξ ↦ (PadicInt.padicQBracket p ((q⁻¹) ^ α) huai (1 - ξ)) ^ (a + b - l),
            by fun_prop⟩ := by
    ext ξ
    simp only [g0, ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, hbr_eq]
    have hbr :
        PadicInt.padicQBracket p u hu ξ =
          1 - PadicInt.padicQBracket p ((q⁻¹) ^ α) huai (1 - ξ) := by
      have h1 := PadicInt.padicQBracket_one_sub_inv (p := p) hu
        (hu' := PadicInt.norm_inv_sub_one_lt_one hu) ξ
      rw [hbr_u] at h1
      rw [h1]
      ring
    rw [hbr, sub_eq_add_neg (1 : K) (PadicInt.padicQBracket p ((q⁻¹) ^ α) huai (1 - ξ)),
      add_comm (1 : K), add_pow, ← Finset.sum_range_reflect, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hla : l ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsub1 : a + 1 - 1 - l = a - l := by omega
    rw [hsub1, Nat.choose_symm hla, one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, mul_assoc,
      mul_assoc,
      mul_left_comm ((PadicInt.padicQBracket p ((q⁻¹) ^ α) huai (1 - ξ)) ^ (a - l)),
      ← pow_add, show a - l + b = a + b - l by omega]
    have hsign : (-1 : K) ^ (a - l) = (-1 : K) ^ (a + l) := by
      have hev : Even (a - l + (a + l)) := ⟨a, by omega⟩
      refine mul_right_cancel₀ (pow_ne_zero (a + l) (neg_ne_zero.mpr one_ne_zero)) ?_
      rw [← pow_add, ← pow_add, hev.neg_one_pow, (Even.add_self (a + l)).neg_one_pow]
    rw [hsign]
    ring
  rw [show (⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
        ((PadicInt.padicQBracket p (q ^ α)
          (PadicInt.norm_zpow_sub_one_lt_one hq α) ξ) ^ a *
        (PadicInt.padicQBracket p (q ^ (-α))
          (PadicInt.norm_zpow_sub_one_lt_one hq (-α)) (1 - ξ)) ^ b),
      by fun_prop⟩ : C(ℤ_[p], K)) =
      ∑ l ∈ Finset.range (a + 1), ((a.choose l : K) * (-1 : K) ^ (a + l)) •
        ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            (PadicInt.padicQBracket p ((q⁻¹) ^ α) huai (1 - ξ)) ^ (a + b - l),
          by fun_prop⟩ by
    ext ξ
    have hξ := congr_arg (fun f : C(ℤ_[p], K) ↦ f ξ) hexp
    simp only [g0, ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul] at hξ ⊢
    rw [hξ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hla : l ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [map_smul, smul_eq_mul,
    fermionicQIntegral_padicQBracket_inv_one_sub_of_pos hp2 hq α β (n := a + b - l) (by omega)]

end IntegralExpansions

section SingleBernstein

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Equation (3.4)** of `arXiv:1201.3669v2`:
`I_{-q^β}(ξ ↦ q^{-β ξ} B_{k,n}^{(α)}(ξ, q)) =
\binom{n}{k} \sum_{l=0}^{n - k} \binom{n - k}{l} (-1)^l \frac{g_{l+k+1,q}^{(\alpha,\beta)}}{l+k+1}`.
-/
theorem fermionicQIntegral_padicWeightedQBernstein_eq_sum (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (α β : ℤ) (k n : ℕ) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β)
        ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            padicWeightedQBernstein p q hq α k n ξ,
          by fun_prop⟩ =
      (n.choose k : K) *
        ∑ l ∈ Finset.range (n - k + 1), ((n - k).choose l : K) * (-1 : K) ^ l *
          (modifiedQGenocchi p hp2 q hq α β (l + k + 1) / ((l + k + 1 : ℕ) : K)) := by
  have hpull :
      (⟨fun ξ : ℤ_[p] ↦
          PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            padicWeightedQBernstein p q hq α k n ξ,
        by fun_prop⟩ : C(ℤ_[p], K)) =
        (n.choose k : K) •
          ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
              ((PadicInt.padicQBracket p (q ^ α)
                (PadicInt.norm_zpow_sub_one_lt_one hq α) ξ) ^ k *
              (PadicInt.padicQBracket p (q ^ (-α))
                (PadicInt.norm_zpow_sub_one_lt_one hq (-α)) (1 - ξ)) ^ (n - k)),
            by fun_prop⟩ := by
    ext ξ
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
      padicWeightedQBernstein_def]
    ring
  rw [hpull, map_smul, smul_eq_mul,
    fermionicQIntegral_padicQBracket_pow_mul_one_sub_eq_sum hp2 hq α β k (n - k)]

/-- **Equation (3.3) (repaired)** of `arXiv:1201.3669v2`: for `k < n`, closed-form evaluation of
`I_{-q^β}(ξ ↦ q^{-β ξ} B_{k,n}^{(α)}(ξ, q))` in terms of `g_{n - l + 1, q^{-1}}^{(α,β)}`. -/
theorem fermionicQIntegral_padicWeightedQBernstein_repaired (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (α β : ℤ) {k n : ℕ} (hkn : k < n) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β)
        ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            padicWeightedQBernstein p q hq α k n ξ,
          by fun_prop⟩ =
      if k = 0 then
        qBracket (q ^ β) 2 +
          q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
            α β (n + 1) / ((n + 1 : ℕ) : K)
      else
        (n.choose k : K) *
          ∑ l ∈ Finset.range (k + 1), (k.choose l : K) * (-1 : K) ^ (k + l) *
            (qBracket (q ^ β) 2 +
              q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
                α β (n - l + 1) / ((n - l + 1 : ℕ) : K)) := by
  have hpull :
      (⟨fun ξ : ℤ_[p] ↦
          PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            padicWeightedQBernstein p q hq α k n ξ,
        by fun_prop⟩ : C(ℤ_[p], K)) =
        (n.choose k : K) •
          ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
              ((PadicInt.padicQBracket p (q ^ α)
                (PadicInt.norm_zpow_sub_one_lt_one hq α) ξ) ^ k *
              (PadicInt.padicQBracket p (q ^ (-α))
                (PadicInt.norm_zpow_sub_one_lt_one hq (-α)) (1 - ξ)) ^ (n - k)),
            by fun_prop⟩ := by
    ext ξ
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
      padicWeightedQBernstein_def]
    ring
  rw [hpull, map_smul, smul_eq_mul,
    fermionicQIntegral_padicQBracket_pow_mul_one_sub_eq_inv_sum hp2 hq α β k (b := n - k)
      (by omega)]
  have hsum_eq :
      ∑ l ∈ Finset.range (k + 1), (k.choose l : K) * (-1 : K) ^ (k + l) *
          (qBracket (q ^ β) 2 +
            q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
              α β (k + (n - k) - l + 1) / ((k + (n - k) - l + 1 : ℕ) : K)) =
        ∑ l ∈ Finset.range (k + 1), (k.choose l : K) * (-1 : K) ^ (k + l) *
          (qBracket (q ^ β) 2 +
            q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
              α β (n - l + 1) / ((n - l + 1 : ℕ) : K)) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hksub : k + (n - k) - l + 1 = n - l + 1 := by omega
    rw [hksub]
  rw [hsum_eq]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · simp [hk0]

/-- **Theorem 6 (repaired)** (`main.tex:641-652` of `arXiv:1201.3669v2`): for `k < n`, alternating
binomial identity relating `g_{l + k + 1, q}^{(α,β)}` and `g_{n - l + 1, q^{-1}}^{(α,β)}`. -/
theorem sum_choose_modifiedQGenocchi_repaired (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α β : ℤ) {k n : ℕ} (hkn : k < n) :
    ∑ l ∈ Finset.range (n - k + 1), ((n - k).choose l : K) * (-1 : K) ^ l *
        (modifiedQGenocchi p hp2 q hq α β (l + k + 1) / ((l + k + 1 : ℕ) : K)) =
      if k = 0 then
        qBracket (q ^ β) 2 +
          q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
            α β (n + 1) / ((n + 1 : ℕ) : K)
      else
        ∑ l ∈ Finset.range (k + 1), (k.choose l : K) * (-1 : K) ^ (k + l) *
          (qBracket (q ^ β) 2 +
            q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
              α β (n - l + 1) / ((n - l + 1 : ℕ) : K)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hch0 : (n.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h12 := fermionicQIntegral_padicWeightedQBernstein_eq_sum hp2 hq α β k n
  have h11 := fermionicQIntegral_padicWeightedQBernstein_repaired hp2 hq α β hkn
  rw [h12] at h11
  refine mul_left_cancel₀ hch0 ?_
  rw [h11]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · simp [hk0]

end SingleBernstein

section TwoBernstein

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Equation (3.5)** of `arXiv:1201.3669v2`: fermionic $p$-adic $q$-integral of the product
`B_{k, n₁}^{(α)}(ξ, q) * B_{k, n₂}^{(α)}(ξ, q)` for `k ≤ n₁` and `k ≤ n₂`. -/
theorem fermionicQIntegral_padicWeightedQBernstein_mul_eq_sum (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (α β : ℤ) {k n₁ n₂ : ℕ} (hk1 : k ≤ n₁) (hk2 : k ≤ n₂) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β)
        ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            (padicWeightedQBernstein p q hq α k n₁ ξ *
              padicWeightedQBernstein p q hq α k n₂ ξ),
          by fun_prop⟩ =
      (n₁.choose k : K) * (n₂.choose k : K) *
        ∑ l ∈ Finset.range (n₁ + n₂ - 2 * k + 1),
          ((n₁ + n₂ - 2 * k).choose l : K) * (-1 : K) ^ l *
            (modifiedQGenocchi p hp2 q hq α β (l + 2 * k + 1) / ((l + 2 * k + 1 : ℕ) : K)) := by
  have hpull :
      (⟨fun ξ : ℤ_[p] ↦
          PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            (padicWeightedQBernstein p q hq α k n₁ ξ *
              padicWeightedQBernstein p q hq α k n₂ ξ),
        by fun_prop⟩ : C(ℤ_[p], K)) =
        ((n₁.choose k : K) * (n₂.choose k : K)) •
          ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
              ((PadicInt.padicQBracket p (q ^ α)
                (PadicInt.norm_zpow_sub_one_lt_one hq α) ξ) ^ (2 * k) *
              (PadicInt.padicQBracket p (q ^ (-α))
                (PadicInt.norm_zpow_sub_one_lt_one hq (-α)) (1 - ξ)) ^ (n₁ + n₂ - 2 * k)),
            by fun_prop⟩ := by
    ext ξ
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
      padicWeightedQBernstein_def]
    have h1 : k + k = 2 * k := by omega
    have h2 : (n₁ - k) + (n₂ - k) = n₁ + n₂ - 2 * k := by omega
    rw [← h2, ← h1, pow_add, pow_add]
    ring
  rw [hpull, map_smul, smul_eq_mul,
    fermionicQIntegral_padicQBracket_pow_mul_one_sub_eq_sum hp2 hq α β (2 * k) (n₁ + n₂ - 2 * k)]

/-- **Theorem 7 (repaired)** (`main.tex:698-727` of `arXiv:1201.3669v2`): closed-form evaluation of
`I_{-q^β}(ξ ↦ q^{-β ξ} B_{k, n₁}^{(α)}(ξ, q) B_{k, n₂}^{(α)}(ξ, q))` for `k ≤ n₁`, `k ≤ n₂`,
and `2 * k < n₁ + n₂`. -/
theorem fermionicQIntegral_padicWeightedQBernstein_mul_repaired (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (α β : ℤ) {k n₁ n₂ : ℕ} (hk1 : k ≤ n₁) (hk2 : k ≤ n₂)
    (hsum : 2 * k < n₁ + n₂) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β)
        ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            (padicWeightedQBernstein p q hq α k n₁ ξ *
              padicWeightedQBernstein p q hq α k n₂ ξ),
          by fun_prop⟩ =
      if k = 0 then
        qBracket (q ^ β) 2 +
          q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
            α β (n₁ + n₂ + 1) / ((n₁ + n₂ + 1 : ℕ) : K)
      else
        (n₁.choose k : K) * (n₂.choose k : K) *
          ∑ l ∈ Finset.range (2 * k + 1), ((2 * k).choose l : K) * (-1 : K) ^ (2 * k + l) *
            (qBracket (q ^ β) 2 +
              q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
                α β (n₁ + n₂ - l + 1) / ((n₁ + n₂ - l + 1 : ℕ) : K)) := by
  have hpull :
      (⟨fun ξ : ℤ_[p] ↦
          PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            (padicWeightedQBernstein p q hq α k n₁ ξ *
              padicWeightedQBernstein p q hq α k n₂ ξ),
        by fun_prop⟩ : C(ℤ_[p], K)) =
        ((n₁.choose k : K) * (n₂.choose k : K)) •
          ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
              ((PadicInt.padicQBracket p (q ^ α)
                (PadicInt.norm_zpow_sub_one_lt_one hq α) ξ) ^ (2 * k) *
              (PadicInt.padicQBracket p (q ^ (-α))
                (PadicInt.norm_zpow_sub_one_lt_one hq (-α)) (1 - ξ)) ^ (n₁ + n₂ - 2 * k)),
            by fun_prop⟩ := by
    ext ξ
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
      padicWeightedQBernstein_def]
    have h1 : k + k = 2 * k := by omega
    have h2 : (n₁ - k) + (n₂ - k) = n₁ + n₂ - 2 * k := by omega
    rw [← h2, ← h1, pow_add, pow_add]
    ring
  rw [hpull, map_smul, smul_eq_mul,
    fermionicQIntegral_padicQBracket_pow_mul_one_sub_eq_inv_sum hp2 hq α β (2 * k)
      (b := n₁ + n₂ - 2 * k) (by omega)]
  have hsum_eq :
      ∑ l ∈ Finset.range (2 * k + 1), ((2 * k).choose l : K) * (-1 : K) ^ (2 * k + l) *
          (qBracket (q ^ β) 2 +
            q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
              α β (2 * k + (n₁ + n₂ - 2 * k) - l + 1) /
              ((2 * k + (n₁ + n₂ - 2 * k) - l + 1 : ℕ) : K)) =
        ∑ l ∈ Finset.range (2 * k + 1), ((2 * k).choose l : K) * (-1 : K) ^ (2 * k + l) *
          (qBracket (q ^ β) 2 +
            q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
              α β (n₁ + n₂ - l + 1) / ((n₁ + n₂ - l + 1 : ℕ) : K)) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hksub : 2 * k + (n₁ + n₂ - 2 * k) - l + 1 = n₁ + n₂ - l + 1 := by omega
    rw [hksub]
  rw [hsum_eq]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · simp [hk0]

/-- **Corollary 2 (repaired)** (`main.tex:754-777` of `arXiv:1201.3669v2`): two-degree alternating
binomial identity for modified $(\alpha, \beta)$-weighted $q$-Genocchi numbers
(`2 * k < n₁ + n₂`). -/
theorem sum_choose_modifiedQGenocchi_mul_repaired (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α β : ℤ) {k n₁ n₂ : ℕ} (hsum : 2 * k < n₁ + n₂) :
    ∑ l ∈ Finset.range (n₁ + n₂ - 2 * k + 1),
        ((n₁ + n₂ - 2 * k).choose l : K) * (-1 : K) ^ l *
          (modifiedQGenocchi p hp2 q hq α β (l + 2 * k + 1) / ((l + 2 * k + 1 : ℕ) : K)) =
      if k = 0 then
        qBracket (q ^ β) 2 +
          q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
            α β (n₁ + n₂ + 1) / ((n₁ + n₂ + 1 : ℕ) : K)
      else
        ∑ l ∈ Finset.range (2 * k + 1), ((2 * k).choose l : K) * (-1 : K) ^ (2 * k + l) *
          (qBracket (q ^ β) 2 +
            q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
              α β (n₁ + n₂ - l + 1) / ((n₁ + n₂ - l + 1 : ℕ) : K)) := by
  have h6 := sum_choose_modifiedQGenocchi_repaired hp2 hq α β (k := 2 * k) (n := n₁ + n₂) hsum
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using h6
  · have h2k : 2 * k ≠ 0 := by omega
    simpa [hk0, h2k] using h6

end TwoBernstein

section ProdBernstein

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

private lemma prod_padicWeightedQBernstein_eq (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ)
    {s : ℕ} {n : Fin s → ℕ} {k : ℕ} (hk : ∀ i : Fin s, k ≤ n i) (ξ : ℤ_[p]) :
    ∏ i : Fin s, padicWeightedQBernstein p q hq α k (n i) ξ =
      (∏ i : Fin s, ((n i).choose k : K)) *
        ((PadicInt.padicQBracket p (q ^ α)
          (PadicInt.norm_zpow_sub_one_lt_one hq α) ξ) ^ (s * k) *
        (PadicInt.padicQBracket p (q ^ (-α))
          (PadicInt.norm_zpow_sub_one_lt_one hq (-α)) (1 - ξ)) ^
          ((∑ i : Fin s, n i) - s * k)) := by
  simp only [padicWeightedQBernstein_def, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsub : ∑ i : Fin s, (n i - k) = (∑ i : Fin s, n i) - s * k := by
    have hconst : ∑ _ : Fin s, k = s * k := by simp
    have hadd : (∑ i : Fin s, (n i - k)) + s * k = ∑ i : Fin s, n i := by
      rw [← hconst, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hk i)
    omega
  rw [hsub]
  ring

/-- **Equation (3.6)** of `arXiv:1201.3669v2`: fermionic $p$-adic $q$-integral of an $s$-fold
product of weighted $q$-Bernstein polynomials `∏ i : Fin s, B_{k, n i}^{(α)}(ξ, q)` for
`∀ i, k ≤ n i`. -/
theorem fermionicQIntegral_prod_padicWeightedQBernstein_eq_sum (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (α β : ℤ) {s : ℕ} {n : Fin s → ℕ} {k : ℕ}
    (hk : ∀ i : Fin s, k ≤ n i) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β)
        ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            ∏ i : Fin s, padicWeightedQBernstein p q hq α k (n i) ξ,
          by fun_prop⟩ =
      (∏ i : Fin s, ((n i).choose k : K)) *
        ∑ l ∈ Finset.range ((∑ i : Fin s, n i) - s * k + 1),
          ((∑ i : Fin s, (n i - k)).choose l : K) * (-1 : K) ^ l *
            (modifiedQGenocchi p hp2 q hq α β (l + s * k + 1) / ((l + s * k + 1 : ℕ) : K)) := by
  have hsub : ∑ i : Fin s, (n i - k) = (∑ i : Fin s, n i) - s * k := by
    have hconst : ∑ _ : Fin s, k = s * k := by simp
    have hadd : (∑ i : Fin s, (n i - k)) + s * k = ∑ i : Fin s, n i := by
      rw [← hconst, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hk i)
    omega
  have hpull :
      (⟨fun ξ : ℤ_[p] ↦
          PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            ∏ i : Fin s, padicWeightedQBernstein p q hq α k (n i) ξ,
        by fun_prop⟩ : C(ℤ_[p], K)) =
        (∏ i : Fin s, ((n i).choose k : K)) •
          ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
              ((PadicInt.padicQBracket p (q ^ α)
                (PadicInt.norm_zpow_sub_one_lt_one hq α) ξ) ^ (s * k) *
              (PadicInt.padicQBracket p (q ^ (-α))
                (PadicInt.norm_zpow_sub_one_lt_one hq (-α)) (1 - ξ)) ^
                ((∑ i : Fin s, n i) - s * k)),
            by fun_prop⟩ := by
    ext ξ
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
      prod_padicWeightedQBernstein_eq q hq α hk]
    ring
  rw [hpull, map_smul, smul_eq_mul,
    fermionicQIntegral_padicQBracket_pow_mul_one_sub_eq_sum hp2 hq α β (s * k)
      ((∑ i : Fin s, n i) - s * k),
    hsub]

/-- **Theorem 8 (repaired)** (`main.tex:844-878` of `arXiv:1201.3669v2`): closed-form evaluation of
`I_{-q^β}(ξ ↦ q^{-β ξ} ∏ i : Fin s, B_{k, n i}^{(α)}(ξ, q))` for `∀ i, k ≤ n i` and
`s * k < ∑ i, n i`. -/
theorem fermionicQIntegral_prod_padicWeightedQBernstein_repaired (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (α β : ℤ) {s : ℕ} {n : Fin s → ℕ} {k : ℕ}
    (hk : ∀ i : Fin s, k ≤ n i) (hsum : s * k < ∑ i : Fin s, n i) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β)
        ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            ∏ i : Fin s, padicWeightedQBernstein p q hq α k (n i) ξ,
          by fun_prop⟩ =
      if k = 0 then
        qBracket (q ^ β) 2 +
          q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
            α β ((∑ i : Fin s, n i) + 1) / (((∑ i : Fin s, n i) + 1 : ℕ) : K)
      else
        (∏ i : Fin s, ((n i).choose k : K)) *
          ∑ l ∈ Finset.range (s * k + 1), ((s * k).choose l : K) * (-1 : K) ^ (s * k + l) *
            (qBracket (q ^ β) 2 +
              q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
                α β ((∑ i : Fin s, n i) - l + 1) /
                (((∑ i : Fin s, n i) - l + 1 : ℕ) : K)) := by
  have hpull :
      (⟨fun ξ : ℤ_[p] ↦
          PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            ∏ i : Fin s, padicWeightedQBernstein p q hq α k (n i) ξ,
        by fun_prop⟩ : C(ℤ_[p], K)) =
        (∏ i : Fin s, ((n i).choose k : K)) •
          ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
              ((PadicInt.padicQBracket p (q ^ α)
                (PadicInt.norm_zpow_sub_one_lt_one hq α) ξ) ^ (s * k) *
              (PadicInt.padicQBracket p (q ^ (-α))
                (PadicInt.norm_zpow_sub_one_lt_one hq (-α)) (1 - ξ)) ^
                ((∑ i : Fin s, n i) - s * k)),
            by fun_prop⟩ := by
    ext ξ
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
      prod_padicWeightedQBernstein_eq q hq α hk]
    ring
  rw [hpull, map_smul, smul_eq_mul,
    fermionicQIntegral_padicQBracket_pow_mul_one_sub_eq_inv_sum hp2 hq α β (s * k)
      (b := (∑ i : Fin s, n i) - s * k) (by omega)]
  have hsum_eq :
      ∑ l ∈ Finset.range (s * k + 1), ((s * k).choose l : K) * (-1 : K) ^ (s * k + l) *
          (qBracket (q ^ β) 2 +
            q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
              α β (s * k + ((∑ i : Fin s, n i) - s * k) - l + 1) /
              ((s * k + ((∑ i : Fin s, n i) - s * k) - l + 1 : ℕ) : K)) =
        ∑ l ∈ Finset.range (s * k + 1), ((s * k).choose l : K) * (-1 : K) ^ (s * k + l) *
          (qBracket (q ^ β) 2 +
            q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
              α β ((∑ i : Fin s, n i) - l + 1) /
              (((∑ i : Fin s, n i) - l + 1 : ℕ) : K)) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hksub : s * k + ((∑ i : Fin s, n i) - s * k) - l + 1 = (∑ i : Fin s, n i) - l + 1 := by
      omega
    rw [hksub]
  rw [hsum_eq]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · simp [hk0]

/-- **Corollary 3 (repaired)** (`main.tex:908-937` of `arXiv:1201.3669v2`): general $s$-fold
alternating binomial identity for modified $(\alpha, \beta)$-weighted $q$-Genocchi numbers
(`∀ i, k ≤ n i` and `s * k < ∑ i, n i`). -/
theorem sum_choose_modifiedQGenocchi_prod_repaired (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α β : ℤ) {s : ℕ} {n : Fin s → ℕ} {k : ℕ}
    (hk : ∀ i : Fin s, k ≤ n i) (hsum : s * k < ∑ i : Fin s, n i) :
    ∑ l ∈ Finset.range ((∑ i : Fin s, n i) - s * k + 1),
        ((∑ i : Fin s, (n i - k)).choose l : K) * (-1 : K) ^ l *
          (modifiedQGenocchi p hp2 q hq α β (l + s * k + 1) / ((l + s * k + 1 : ℕ) : K)) =
      if k = 0 then
        qBracket (q ^ β) 2 +
          q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
            α β ((∑ i : Fin s, n i) + 1) / (((∑ i : Fin s, n i) + 1 : ℕ) : K)
      else
        ∑ l ∈ Finset.range (s * k + 1), ((s * k).choose l : K) * (-1 : K) ^ (s * k + l) *
          (qBracket (q ^ β) 2 +
            q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq)
              α β ((∑ i : Fin s, n i) - l + 1) /
              (((∑ i : Fin s, n i) - l + 1 : ℕ) : K)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hprod0 : (∏ i : Fin s, ((n i).choose k : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.choose_pos (hk i)).ne'
  have h17 := fermionicQIntegral_prod_padicWeightedQBernstein_eq_sum hp2 hq α β hk
  have h8 := fermionicQIntegral_prod_padicWeightedQBernstein_repaired hp2 hq α β hk hsum
  rw [h17] at h8
  refine mul_left_cancel₀ hprod0 ?_
  rw [h8]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · simp [hk0]

end ProdBernstein

end Papers.arxiv_1201_3669
