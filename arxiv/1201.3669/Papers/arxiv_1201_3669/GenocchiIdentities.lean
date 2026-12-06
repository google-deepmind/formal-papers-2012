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

public import Papers.arxiv_1201_3669.GenocchiDefs

import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Combinatorial and Reflection Identities for Modified $(\alpha, \beta)$-Weighted $q$-Genocchi

This module formalizes Section 2 of Aracı and Acikgoz (`arXiv:1201.3669v2`; equation numbers
follow the compiled `\numberwithin{equation}{section}` numbering):
* **Theorem 1** (eqs. (2.1) and (2.2)): binomial expansion and umbral evaluation formula
  `modifiedQGenocchiPoly_eq_sum` and `modifiedQGenocchiPoly_eq_umbral`;
* **Theorem 2** (eq. (2.3)): reflection symmetry
  $g_{n+1,q^{-1}}^{(\alpha,\beta)}(1 - x) = (-1)^n q^{\alpha n - \beta}
  g_{n+1,q}^{(\alpha,\beta)}(x)$ (`modifiedQGenocchiPoly_inv_one_sub`);
* **Theorem 3**: umbral recurrence `modifiedQGenocchi_umbral_recurrence` and its polynomial-ring
  form `modifiedQGenocchi_umbral_recurrence_poly`;
* **Theorem 4** (repaired): evaluation at $x = 2$,
  `modifiedQGenocchiPoly_zero_two`, `modifiedQGenocchiPoly_one_two`, and
  $g_{n,q}^{(\alpha,\beta)}(2) = n [2]_{q^\beta} + g_{n,q}^{(\alpha,\beta)}$ for $n > 1$
  (`modifiedQGenocchiPoly_two_of_one_lt`);
* **Theorem 5** (eq. (2.4)): integral representation at $x = 2$ with inverted parameter $q^{-1}$
  (`fermionicQIntegral_padicQBracket_inv_one_sub_eq`);
* **Corollary 1** (repaired, covering eq. (2.5)): closed-form evaluation of
  $\int_{\mathbb{Z}_p} q^{-\beta\xi} [1 - \xi]_{q^{-\alpha}}^n\,\mathrm{d}\mu_{-q^\beta}(\xi)$
  at $n = 0$ and for $n \ge 1$ (`fermionicQIntegral_padicQBracket_inv_one_sub_zero` and
  `fermionicQIntegral_padicQBracket_inv_one_sub_of_pos`).

## Main declarations

* `Papers.arxiv_1201_3669.modifiedQGenocchiUmbralEval`: $K$-linear umbral functional
  $X^n \mapsto g_{n,q}^{(\alpha,\beta)}$ on $K[X]$.
* `Papers.arxiv_1201_3669.modifiedQGenocchiPoly_eq_sum`,
  `Papers.arxiv_1201_3669.modifiedQGenocchiPoly_eq_umbral`: Theorem 1 (eqs. (2.1) and (2.2)).
* `Papers.arxiv_1201_3669.modifiedQGenocchiPoly_inv_one_sub`: Theorem 2 (eq. (2.3)).
* `Papers.arxiv_1201_3669.modifiedQGenocchi_umbral_recurrence`,
  `Papers.arxiv_1201_3669.modifiedQGenocchi_umbral_recurrence_poly`: Theorem 3.
* `Papers.arxiv_1201_3669.modifiedQGenocchiPoly_two_of_one_lt`: repaired Theorem 4.
* `Papers.arxiv_1201_3669.fermionicQIntegral_padicQBracket_inv_one_sub_eq`: Theorem 5 (eq. (2.4)).
* `Papers.arxiv_1201_3669.fermionicQIntegral_padicQBracket_inv_one_sub_of_pos`: repaired
  Corollary 1 (eq. (2.5)).

## Source correspondence

- `main.tex` (`arXiv:1201.3669v2`), Section 2:
  - Theorem 1 (eqs. (2.1) and (2.2)): `modifiedQGenocchiPoly_eq_sum`,
    `modifiedQGenocchiPoly_eq_umbral`.
  - Theorem 2 (eq. (2.3)): `modifiedQGenocchiPoly_inv_one_sub`.
  - Theorem 3: `modifiedQGenocchi_umbral_recurrence`, `modifiedQGenocchi_umbral_recurrence_poly`.
  - Theorem 4 (repaired): `modifiedQGenocchiPoly_zero_two`, `modifiedQGenocchiPoly_one_two`,
    `modifiedQGenocchiPoly_two_of_one_lt`.
  - Theorem 5 (eq. (2.4)): `fermionicQIntegral_padicQBracket_inv_one_sub_eq`.
  - Corollary 1 (eq. (2.5), repaired): `fermionicQIntegral_padicQBracket_inv_one_sub_zero`,
    `fermionicQIntegral_padicQBracket_inv_one_sub_of_pos`.

## Formalization notes

Theorem 4 and Corollary 1 (with eq. (2.5)) in `main.tex` omit the
$n = 1$ / $n = 0$ boundary formulas and carry an extraneous factor of $q^{-\alpha}$ /
$q^{\alpha-\beta}$ instead of $1$ / $q^\beta$. Counterexamples are proved in
`Papers.arxiv_1201_3669.ErrataWitnesses` and documented in `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1201_3669

section Identities

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- $K$-linear umbral evaluation functional $\mathcal{L}_{g}$ on $K[X]$ mapping $X^k$ to the
modified $q$-Genocchi number `modifiedQGenocchi p hp2 q hq α β k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def modifiedQGenocchiUmbralEval (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α β : ℤ) : Polynomial K →ₗ[K] K :=
  Polynomial.lsum fun k : ℕ ↦
    LinearMap.toSpanSingleton K K (modifiedQGenocchi p hp2 q hq α β k)

@[simp, grind =]
theorem modifiedQGenocchiUmbralEval_monomial (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (k : ℕ) (c : K) :
    modifiedQGenocchiUmbralEval hp2 q hq α β (Polynomial.monomial k c) =
      c * modifiedQGenocchi p hp2 q hq α β k := by
  simp [modifiedQGenocchiUmbralEval, smul_eq_mul]

@[simp, grind =]
theorem modifiedQGenocchiUmbralEval_X_pow (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (k : ℕ) :
    modifiedQGenocchiUmbralEval hp2 q hq α β ((Polynomial.X : Polynomial K) ^ k) =
      modifiedQGenocchi p hp2 q hq α β k := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, modifiedQGenocchiUmbralEval_monomial, one_mul]

/-- **Theorem 1** (eq. (2.1), `main.tex:339-359` of `arXiv:1201.3669v2`):
`g_{n,q}^{(α,β)}(x) = (q^α)^{-x} * ∑ k ∈ Finset.range (n + 1), (n.choose k) * (q^α)^{k x} *
g_{k,q}^{(α,β)} * [x]_{q^α}^{n - k}` for all `n : ℕ` and `x : ℤ_[p]`. -/
theorem modifiedQGenocchiPoly_eq_sum (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α β : ℤ)
    (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α β n x =
      PadicInt.padicQPow p (q ^ α) (PadicInt.norm_zpow_sub_one_lt_one hq α) (-x) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : K) *
          (PadicInt.padicQPow p (q ^ α) (PadicInt.norm_zpow_sub_one_lt_one hq α) x) ^ k *
          modifiedQGenocchi p hp2 q hq α β k *
          (PadicInt.padicQBracket p (q ^ α) (PadicInt.norm_zpow_sub_one_lt_one hq α) x) ^
            (n - k) := by
  set u : K := q ^ α
  have hu : ‖u - 1‖ < 1 := PadicInt.norm_zpow_sub_one_lt_one hq α
  set ux : K := PadicInt.padicQPow p u hu x
  set bx : K := PadicInt.padicQBracket p u hu x
  have hux0 : ux ≠ 0 := PadicInt.padicQPow_ne_zero u hu x
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, one_mul,
      modifiedQGenocchi_zero, zero_mul, add_zero]
    rw [modifiedQGenocchiPoly_succ_eq_fermionicIntegral hp2 hq α β m x]
    have hexpand :
        (⟨fun ξ : ℤ_[p] ↦ (PadicInt.padicQBracket p u hu (x + ξ)) ^ m,
          ((PadicInt.padicQBracket p u hu).continuous.comp
            (continuous_const.add continuous_id)).pow m⟩ : C(ℤ_[p], K)) =
          ∑ k ∈ Finset.range (m + 1),
            ((m.choose k : K) * ux ^ k * bx ^ (m - k)) •
              ⟨fun ξ : ℤ_[p] ↦ (PadicInt.padicQBracket p u hu ξ) ^ k,
                (PadicInt.padicQBracket p u hu).continuous.pow k⟩ := by
      ext ξ
      simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      rw [PadicInt.padicQBracket_add u hu x ξ, add_comm bx, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow]
      ring
    rw [hexpand, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m + 1 := Finset.mem_range.mp hk
    rw [map_smul, smul_eq_mul, Nat.succ_sub_succ_eq_sub, modifiedQGenocchi_def,
      modifiedQGenocchiPoly_succ_eq_fermionicIntegral hp2 hq α β k 0]
    have hzero :
        (⟨fun ξ : ℤ_[p] ↦ (PadicInt.padicQBracket p u hu (0 + ξ)) ^ k,
          ((PadicInt.padicQBracket p u hu).continuous.comp
            (continuous_const.add continuous_id)).pow k⟩ : C(ℤ_[p], K)) =
          ⟨fun ξ : ℤ_[p] ↦ (PadicInt.padicQBracket p u hu ξ) ^ k,
            (PadicInt.padicQBracket p u hu).continuous.pow k⟩ := by
      ext ξ; simp
    rw [hzero]
    have hch : ((m + 1 : ℕ) : K) * (m.choose k : K) =
        ((m + 1).choose (k + 1) : K) * ((k + 1 : ℕ) : K) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_one_mul_choose_eq]
    have huxinv : PadicInt.padicQPow p u hu (-x) * ux ^ (k + 1) = ux ^ k := by
      rw [PadicInt.padicQPow_neg, pow_succ', ← mul_assoc, inv_mul_cancel₀ hux0, one_mul]
    calc
      ((m + 1 : ℕ) : K) * ((1 + q ^ β) / 2) * ((m.choose k : K) * ux ^ k * bx ^ (m - k) *
          PadicInt.fermionicIntegral p hp2 (K := K) _)
          = ((((m + 1 : ℕ) : K) * (m.choose k : K)) * ((1 + q ^ β) / 2) *
              PadicInt.fermionicIntegral p hp2 (K := K) _) * ux ^ k * bx ^ (m - k) := by ring
      _ = ((((m + 1).choose (k + 1) : K) * ((k + 1 : ℕ) : K)) * ((1 + q ^ β) / 2) *
              PadicInt.fermionicIntegral p hp2 (K := K) _) *
            (PadicInt.padicQPow p u hu (-x) * ux ^ (k + 1)) * bx ^ (m - k) := by
          rw [hch, huxinv]
      _ = PadicInt.padicQPow p u hu (-x) * (((m + 1).choose (k + 1) : K) * ux ^ (k + 1) *
            (((k + 1 : ℕ) : K) * ((1 + q ^ β) / 2) *
              PadicInt.fermionicIntegral p hp2 (K := K) _) * bx ^ (m - k)) := by ring

/-- **Theorem 1 (umbral form)** (eq. (2.2), `main.tex:339-359` of
`arXiv:1201.3669v2`):
`g_{n,q}^{(α,β)}(x) = (q^α)^{-x} * ℒ_g ((q^{α x} * X + [x]_{q^α})^n)`. -/
theorem modifiedQGenocchiPoly_eq_umbral (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α β : ℤ)
    (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α β n x =
      PadicInt.padicQPow p (q ^ α) (PadicInt.norm_zpow_sub_one_lt_one hq α) (-x) *
        modifiedQGenocchiUmbralEval hp2 q hq α β
          ((Polynomial.C (PadicInt.padicQPow p (q ^ α)
              (PadicInt.norm_zpow_sub_one_lt_one hq α) x) * Polynomial.X +
            Polynomial.C (PadicInt.padicQBracket p (q ^ α)
              (PadicInt.norm_zpow_sub_one_lt_one hq α) x)) ^ n) := by
  rw [modifiedQGenocchiPoly_eq_sum hp2 hq α β n x, add_pow, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
    mul_right_comm _ (Polynomial.X ^ k), ← Polynomial.C_mul,
    mul_right_comm _ (Polynomial.X ^ k), ← Polynomial.C_mul,
    Polynomial.C_mul_X_pow_eq_monomial, modifiedQGenocchiUmbralEval_monomial]
  ring

/-- **Theorem 2** (eq. (2.3), `main.tex:383-391` of `arXiv:1201.3669v2`):
`g_{n+1, q^{-1}}^{(α,β)}(1 - x) = (-1)^n * q^{α n - β} * g_{n+1, q}^{(α,β)}(x)`. -/
theorem modifiedQGenocchiPoly_inv_one_sub (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α β : ℤ)
    (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq) α β (n + 1) (1 - x) =
      (-1 : K) ^ n * q ^ (α * (n : ℤ) - β) *
        modifiedQGenocchiPoly p hp2 q hq α β (n + 1) x := by
  have hq0 : q ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hq
  have hqi : ‖q⁻¹ - 1‖ < 1 := PadicInt.norm_inv_sub_one_lt_one hq
  have hua : ‖q ^ α - 1‖ < 1 := PadicInt.norm_zpow_sub_one_lt_one hq α
  have huai : ‖(q⁻¹) ^ α - 1‖ < 1 := PadicInt.norm_zpow_sub_one_lt_one hqi α
  have hinv_eq : (q⁻¹) ^ α = (q ^ α)⁻¹ := inv_zpow q α
  rw [modifiedQGenocchiPoly_succ_eq_fermionicIntegral hp2 hqi α β n (1 - x),
    modifiedQGenocchiPoly_succ_eq_fermionicIntegral hp2 hq α β n x]
  let f : C(ℤ_[p], K) :=
    ⟨fun ξ ↦ (PadicInt.padicQBracket p ((q⁻¹) ^ α) huai (1 - x + ξ)) ^ n,
      ((PadicInt.padicQBracket p ((q⁻¹) ^ α) huai).continuous.comp
        (continuous_const.add continuous_id)).pow n⟩
  have hneg : PadicInt.fermionicIntegral p hp2 (K := K) f =
      PadicInt.fermionicIntegral p hp2 (K := K) (f.comp ⟨fun ξ ↦ -1 - ξ, by fun_prop⟩) :=
    (PadicInt.fermionicIntegral_neg_one_sub hp2 f).symm
  have hcomp : f.comp ⟨fun ξ ↦ -1 - ξ, by fun_prop⟩ =
      ((-1 : K) ^ n * (q ^ α) ^ n) •
        ⟨fun ξ ↦ (PadicInt.padicQBracket p (q ^ α) hua (x + ξ)) ^ n,
          ((PadicInt.padicQBracket p (q ^ α) hua).continuous.comp
            (continuous_const.add continuous_id)).pow n⟩ := by
    ext ξ
    simp only [f, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      smul_eq_mul]
    have hbr : PadicInt.padicQBracket p ((q⁻¹) ^ α) huai (1 - x + (-1 - ξ)) =
        -(q ^ α) * PadicInt.padicQBracket p (q ^ α) hua (x + ξ) := by
      have hsub : (1 : ℤ_[p]) - x + (-1 - ξ) = -(x + ξ) := by ring
      rw [hsub]
      have hinv := PadicInt.padicQBracket_inv (p := p) hua (hu' := by
        simpa only [← hinv_eq] using huai) (-(x + ξ))
      rw [neg_neg] at hinv
      simpa only [← hinv_eq] using hinv
    rw [hbr, neg_eq_neg_one_mul, mul_assoc, mul_pow, mul_pow]
    ring
  rw [hneg, hcomp, map_smul, smul_eq_mul, inv_zpow, ← zpow_neg]
  have hqb : 1 + q ^ (-β) = q ^ (-β) * (1 + q ^ β) := by
    rw [zpow_neg, mul_add, mul_one, inv_mul_cancel₀ (zpow_ne_zero β hq0), add_comm]
  have hpow : q ^ (α * (n : ℤ) - β) = (q ^ α) ^ n * q ^ (-β) := by
    rw [← zpow_natCast (q ^ α) n, ← zpow_mul, ← zpow_add₀ hq0]
    congr 1
  rw [hqb, hpow]
  ring

/-- **Theorem 3** (`main.tex:396-406` of `arXiv:1201.3669v2`):
`g_{0,q}^{(α,β)} = 0` and
`q^{-α} * ∑ k ∈ Finset.range (n + 1), (n.choose k) * q^{α k} * g_{k,q}^{(α,β)} +
g_{n,q}^{(α,β)} = if n = 1 then [2]_{q^β} else 0`. -/
theorem modifiedQGenocchi_umbral_recurrence (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (n : ℕ) :
    q ^ (-α) *
        (∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (q ^ α) ^ k *
          modifiedQGenocchi p hp2 q hq α β k) +
        modifiedQGenocchi p hp2 q hq α β n =
      if n = 1 then qBracket (q ^ β) 2 else 0 := by
  have h := modifiedQGenocchiPoly_eq_sum hp2 hq α β n (1 : ℤ_[p])
  have hua : ‖q ^ α - 1‖ < 1 := PadicInt.norm_zpow_sub_one_lt_one hq α
  have hpow_neg : PadicInt.padicQPow p (q ^ α) hua (-1 : ℤ_[p]) = q ^ (-α) := by
    simpa only [Int.cast_neg, Int.cast_one, zpow_neg_one, zpow_neg, zpow_one] using
      PadicInt.padicQPow_intCast (p := p) (q ^ α) hua (-1)
  have hpow_one : PadicInt.padicQPow p (q ^ α) hua (1 : ℤ_[p]) = q ^ α :=
    PadicInt.padicQPow_one_right _ hua
  have hbr_one : PadicInt.padicQBracket p (q ^ α) hua (1 : ℤ_[p]) = 1 :=
    PadicInt.padicQBracket_one_right _ hua
  rw [hpow_neg, hpow_one, hbr_one] at h
  simp only [one_pow, mul_one] at h
  rw [← h, modifiedQGenocchiPoly_one_add_zero hp2 hq α β n]

/-- Umbral polynomial-ring form of **Theorem 3** (`main.tex:396-406` of `arXiv:1201.3669v2`):
`q^{-α} * ℒ_g ((q^α * X + 1)^n) + g_{n,q}^{(α,β)} = if n = 1 then [2]_{q^β} else 0`. -/
theorem modifiedQGenocchi_umbral_recurrence_poly (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (n : ℕ) :
    q ^ (-α) * modifiedQGenocchiUmbralEval hp2 q hq α β
        ((Polynomial.C (q ^ α) * Polynomial.X + 1) ^ n) +
      modifiedQGenocchi p hp2 q hq α β n =
      if n = 1 then qBracket (q ^ β) 2 else 0 := by
  have h := modifiedQGenocchiPoly_eq_umbral hp2 hq α β n (1 : ℤ_[p])
  have hua : ‖q ^ α - 1‖ < 1 := PadicInt.norm_zpow_sub_one_lt_one hq α
  have hpow_neg : PadicInt.padicQPow p (q ^ α) hua (-1 : ℤ_[p]) = q ^ (-α) := by
    simpa only [Int.cast_neg, Int.cast_one, zpow_neg_one, zpow_neg, zpow_one] using
      PadicInt.padicQPow_intCast (p := p) (q ^ α) hua (-1)
  rw [hpow_neg, PadicInt.padicQPow_one_right _ hua, PadicInt.padicQBracket_one_right _ hua,
    map_one] at h
  rw [← h, modifiedQGenocchiPoly_one_add_zero hp2 hq α β n]

/-- Boundary evaluation at `n = 0` and `x = 2`: `g_{0,q}^{(α,β)}(2) = 0`. -/
theorem modifiedQGenocchiPoly_zero_two (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α β : ℤ) :
    modifiedQGenocchiPoly p hp2 q hq α β 0 2 = 0 := rfl

/-- Boundary evaluation at `n = 1` and `x = 2` (repaired `n = 1` case of **Theorem 4**,
`main.tex:433-444`): `g_{1,q}^{(α,β)}(2) = (1 + q^β) / 2 = [2]_{q^β} / 2`. -/
theorem modifiedQGenocchiPoly_one_two (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α β : ℤ) :
    modifiedQGenocchiPoly p hp2 q hq α β 1 2 = qBracket (q ^ β) 2 / 2 := by
  rw [modifiedQGenocchiPoly_one, qBracket_two]

/-- **Theorem 4 (repaired)** (`main.tex:433-444` of `arXiv:1201.3669v2`): for every `n > 1`,
`g_{n,q}^{(α,β)}(2) = n * [2]_{q^β} + g_{n,q}^{(α,β)}`. (Both the `n = 1` boundary case and the
missing `q^{-α}` factor in the paper statement are witnessed in `ErrataWitnesses`.) -/
theorem modifiedQGenocchiPoly_two_of_one_lt (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α β : ℤ)
    {n : ℕ} (hn : 1 < n) :
    modifiedQGenocchiPoly p hp2 q hq α β n 2 =
      (n : K) * qBracket (q ^ β) 2 + modifiedQGenocchi p hp2 q hq α β n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hm0 : m ≠ 0 := by omega
  set u : K := q ^ α
  have hu : ‖u - 1‖ < 1 := PadicInt.norm_zpow_sub_one_lt_one hq α
  let f : C(ℤ_[p], K) :=
    ⟨fun ξ ↦ (PadicInt.padicQBracket p u hu (1 + ξ)) ^ m,
      ((PadicInt.padicQBracket p u hu).continuous.comp
        (continuous_const.add continuous_id)).pow m⟩
  let g : C(ℤ_[p], K) :=
    ⟨fun ξ ↦ (PadicInt.padicQBracket p u hu ξ) ^ m,
      (PadicInt.padicQBracket p u hu).continuous.pow m⟩
  have hf_shift : f.comp ⟨fun ξ ↦ ξ + 1, by fun_prop⟩ =
      ⟨fun ξ ↦ (PadicInt.padicQBracket p u hu (2 + ξ)) ^ m,
        ((PadicInt.padicQBracket p u hu).continuous.comp
          (continuous_const.add continuous_id)).pow m⟩ := by
    ext ξ; simp only [f, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    congr 1; ring_nf
  have hg_shift : g.comp ⟨fun ξ ↦ ξ + 1, by fun_prop⟩ = f := by
    ext ξ; simp [f, g, add_comm]
  have h1 := PadicInt.fermionicIntegral_shift_add hp2 (K := K) f
  have h2 := PadicInt.fermionicIntegral_shift_add hp2 (K := K) g
  have hf0 : f 0 = 1 := by simp [f]
  have hg0 : g 0 = 0 := by simp [g, zero_pow hm0]
  rw [hf_shift, hf0, smul_eq_mul, mul_one] at h1
  rw [hg_shift, hg0, smul_eq_mul, mul_zero] at h2
  have hdiff :
      PadicInt.fermionicIntegral p hp2 (K := K)
          ⟨fun ξ ↦ (PadicInt.padicQBracket p u hu (2 + ξ)) ^ m,
            ((PadicInt.padicQBracket p u hu).continuous.comp
              (continuous_const.add continuous_id)).pow m⟩ -
        PadicInt.fermionicIntegral p hp2 (K := K) g = 2 := by
    linear_combination h1 - h2
  have hsub := congrArg (fun z : K ↦ ((m + 1 : ℕ) : K) * ((1 + q ^ β) / 2) * z) hdiff
  rw [mul_sub] at hsub
  have hlhs :
      ((m + 1 : ℕ) : K) * ((1 + q ^ β) / 2) * PadicInt.fermionicIntegral p hp2 (K := K)
          ⟨fun ξ ↦ (PadicInt.padicQBracket p u hu (2 + ξ)) ^ m,
            ((PadicInt.padicQBracket p u hu).continuous.comp
              (continuous_const.add continuous_id)).pow m⟩ =
        modifiedQGenocchiPoly p hp2 q hq α β (m + 1) 2 :=
    (modifiedQGenocchiPoly_succ_eq_fermionicIntegral hp2 hq α β m 2).symm
  have hrhs1 :
      ((m + 1 : ℕ) : K) * ((1 + q ^ β) / 2) * PadicInt.fermionicIntegral p hp2 (K := K) g =
        modifiedQGenocchi p hp2 q hq α β (m + 1) := by
    rw [modifiedQGenocchi_def, modifiedQGenocchiPoly_succ_eq_fermionicIntegral hp2 hq α β m 0]
    congr 2; ext ξ; dsimp only [g, ContinuousMap.coe_mk, u]; rw [zero_add]
  have h2k : (2 : K) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [PadicInt.norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  rw [hlhs, hrhs1, sub_eq_iff_eq_add] at hsub
  rw [hsub, qBracket_two]
  field_simp [h2k]

/-- **Theorem 5** (eq. (2.4), `main.tex:469-482` of `arXiv:1201.3669v2`):
`(n + 1) * q^{-β} * I_{-q^β}(ξ ↦ (q^β)^{-ξ} [1 - ξ]_{q^{-α}}^n) = g_{n+1, q^{-1}}^{(α,β)}(2)`
for all `n : ℕ`. -/
theorem fermionicQIntegral_padicQBracket_inv_one_sub_eq (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (n : ℕ) :
    ((n + 1 : ℕ) : K) * q ^ (-β) *
        PadicInt.fermionicQIntegral p hp2 (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β)
          ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
              (PadicInt.padicQBracket p ((q⁻¹) ^ α)
                (PadicInt.norm_zpow_sub_one_lt_one (PadicInt.norm_inv_sub_one_lt_one hq) α)
                (1 - ξ)) ^ n,
            ((PadicInt.padicQPow p (q ^ β) _).continuous.comp continuous_neg).mul
              (((PadicInt.padicQBracket p ((q⁻¹) ^ α) _).continuous.comp
                (continuous_const.sub continuous_id)).pow n)⟩ =
      modifiedQGenocchiPoly p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq) α β (n + 1) 2 := by
  have hua : ‖q ^ α - 1‖ < 1 := PadicInt.norm_zpow_sub_one_lt_one hq α
  have hqi : ‖q⁻¹ - 1‖ < 1 := PadicInt.norm_inv_sub_one_lt_one hq
  have huai : ‖(q⁻¹) ^ α - 1‖ < 1 := PadicInt.norm_zpow_sub_one_lt_one hqi α
  have hinv_eq : (q⁻¹) ^ α = (q ^ α)⁻¹ := inv_zpow q α
  let g0 : C(ℤ_[p], K) :=
    ⟨fun ξ ↦ (PadicInt.padicQBracket p ((q⁻¹) ^ α) huai (1 - ξ)) ^ n,
      ((PadicInt.padicQBracket p ((q⁻¹) ^ α) huai).continuous.comp
        (continuous_const.sub continuous_id)).pow n⟩
  refine Eq.trans
    (congrArg (((n + 1 : ℕ) : K) * q ^ (-β) * ·)
      (fermionicQIntegral_padicQPow_neg_mul_eq hp2 hq β g0)) ?_
  have hintegrand :
      g0 =
        ((-1 : K) ^ n * (q ^ α) ^ n) •
          ⟨fun ξ ↦ (PadicInt.padicQBracket p (q ^ α) hua (-1 + ξ)) ^ n,
            ((PadicInt.padicQBracket p (q ^ α) hua).continuous.comp
              (continuous_const.add continuous_id)).pow n⟩ := by
    ext ξ
    simp only [g0, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
    have hbr : PadicInt.padicQBracket p ((q⁻¹) ^ α) huai (1 - ξ) =
        -(q ^ α) * PadicInt.padicQBracket p (q ^ α) hua (-1 + ξ) := by
      have h1 := PadicInt.padicQBracket_inv_one_sub (p := p) hua (hu' := by
        simpa only [← hinv_eq] using huai) ξ
      have hneg : ξ - 1 = -1 + ξ := by ring
      rw [hneg] at h1
      simpa only [← hinv_eq] using h1
    rw [hbr, neg_eq_neg_one_mul, mul_assoc, mul_pow, mul_pow]
    ring
  rw [hintegrand, map_smul, smul_eq_mul]
  have hthm2 := modifiedQGenocchiPoly_inv_one_sub hp2 hq α β n (-1 : ℤ_[p])
  have hsub2 : (1 : ℤ_[p]) - (-1 : ℤ_[p]) = 2 := by ring
  rw [hsub2, modifiedQGenocchiPoly_succ_eq_fermionicIntegral hp2 hq α β n (-1)] at hthm2
  have hq0 : q ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hq
  have hpow : q ^ (α * (n : ℤ) - β) = (q ^ α) ^ n * q ^ (-β) := by
    rw [← zpow_natCast (q ^ α) n, ← zpow_mul, ← zpow_add₀ hq0]
    congr 1
  rw [hthm2, hpow]
  ring

/-- Boundary case `n = 0` of **Corollary 1** (`main.tex:504-521` of `arXiv:1201.3669v2`):
`I_{-q^β}(ξ ↦ (q^β)^{-ξ} [1 - ξ]_{q^{-α}}^0) = [2]_{q^β} / 2`. -/
theorem fermionicQIntegral_padicQBracket_inv_one_sub_zero (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (α β : ℤ) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β)
        ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            (PadicInt.padicQBracket p ((q⁻¹) ^ α)
              (PadicInt.norm_zpow_sub_one_lt_one (PadicInt.norm_inv_sub_one_lt_one hq) α)
              (1 - ξ)) ^ 0,
          ((PadicInt.padicQPow p (q ^ β) _).continuous.comp continuous_neg).mul
            (((PadicInt.padicQBracket p ((q⁻¹) ^ α) _).continuous.comp
              (continuous_const.sub continuous_id)).pow 0)⟩ =
      qBracket (q ^ β) 2 / 2 := by
  have h := fermionicQIntegral_padicQBracket_inv_one_sub_eq hp2 hq α β 0
  have hq0 : q ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hq
  have hqb0 : q ^ (-β) ≠ 0 := zpow_ne_zero (-β) hq0
  rw [modifiedQGenocchiPoly_one_two hp2 (PadicInt.norm_inv_sub_one_lt_one hq) α β,
    zero_add, Nat.cast_one, one_mul] at h
  have hbr : qBracket ((q⁻¹) ^ β) 2 = q ^ (-β) * qBracket (q ^ β) 2 := by
    rw [qBracket_two, qBracket_two, inv_zpow, zpow_neg, mul_add, mul_one,
      inv_mul_cancel₀ (zpow_ne_zero β hq0), add_comm]
  rw [hbr, mul_div_assoc] at h
  exact mul_left_cancel₀ hqb0 h

/-- **Corollary 1 (repaired, covering eq. (2.5))** (`main.tex:504-521` of `arXiv:1201.3669v2`):
for every `n ≥ 1`,
`I_{-q^β}(ξ ↦ (q^β)^{-ξ} [1 - ξ]_{q^{-α}}^n) =
[2]_{q^β} + q^β * g_{n+1, q^{-1}}^{(α,β)} / (n + 1)`. -/
theorem fermionicQIntegral_padicQBracket_inv_one_sub_of_pos (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (α β : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β)
        ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            (PadicInt.padicQBracket p ((q⁻¹) ^ α)
              (PadicInt.norm_zpow_sub_one_lt_one (PadicInt.norm_inv_sub_one_lt_one hq) α)
              (1 - ξ)) ^ n,
          ((PadicInt.padicQPow p (q ^ β) _).continuous.comp continuous_neg).mul
            (((PadicInt.padicQBracket p ((q⁻¹) ^ α) _).continuous.comp
              (continuous_const.sub continuous_id)).pow n)⟩ =
      qBracket (q ^ β) 2 +
        q ^ β * modifiedQGenocchi p hp2 q⁻¹ (PadicInt.norm_inv_sub_one_lt_one hq) α β (n + 1) /
          ((n + 1 : ℕ) : K) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hq0 : q ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hq
  have hn0 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h5 := fermionicQIntegral_padicQBracket_inv_one_sub_eq hp2 hq α β n
  have h4 := modifiedQGenocchiPoly_two_of_one_lt hp2 (PadicInt.norm_inv_sub_one_lt_one hq) α β
    (n := n + 1) (by omega)
  rw [h4] at h5
  have hbr : qBracket ((q⁻¹) ^ β) 2 = q ^ (-β) * qBracket (q ^ β) 2 := by
    rw [qBracket_two, qBracket_two, inv_zpow, zpow_neg, mul_add, mul_one,
      inv_mul_cancel₀ (zpow_ne_zero β hq0), add_comm]
  rw [hbr] at h5
  have hqb0 : q ^ (-β) ≠ 0 := zpow_ne_zero (-β) hq0
  refine mul_left_cancel₀ (mul_ne_zero hn0 hqb0) ?_
  rw [h5, zpow_neg]
  field_simp [hn0, zpow_ne_zero β hq0]

end Identities

end Papers.arxiv_1201_3669
