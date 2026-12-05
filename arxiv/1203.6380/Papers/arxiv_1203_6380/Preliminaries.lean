module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantine Zelator, "The Diophantine
   Equation arctan(1/x)+arctan(m/y)= arctan(1/k)", arXiv:1203.6380 (v1),
   https://arxiv.org/abs/1203.6380v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diophantine Arctangent Equation: Definitions and Preliminaries

Formalizes Sections 1–3 of Konstantine Zelator,
*The Diophantine Equation $\arctan(1/x)+\arctan(\ell/y)=\arctan(1/k)$* (`arXiv:1203.6380v1`):
the solution predicate for Equation (1), the parametric divisor formula, symmetry when
$\ell = 1$, the trigonometric preliminaries on $\tan(\theta_1 + \theta_2)$ and $\arctan$,
the equivalence between the arctangent equation and the integer Diophantine equation
$y(x - k) = \ell(1 + kx)$, Euclid's lemma, and the prime-factorization divisor count formulas.

## Main declarations

- `Papers.arxiv_1203_6380.IsArctanSolution`: positive integer solution predicate for
  $\arctan(1/x) + \arctan(\ell/y) = \arctan(1/k)$ with $\gcd(\ell, y) = 1$.
- `Papers.arxiv_1203_6380.divisorParam`: parametric pair
  $(k + \ell \cdot ((k^2 + 1) / d), k\ell + d)$ associated to a divisor $d \mid k^2 + 1$.
- `Papers.arxiv_1203_6380.tan_add_of_ne_half_pi`, `Papers.arxiv_1203_6380.arctan_one_eq`,
  `Papers.arxiv_1203_6380.arctan_lt_pi_div_four_iff`,
  `Papers.arxiv_1203_6380.arctan_lt_pi_div_two_iff`: trigonometric preliminaries of Section 2.
- `Papers.arxiv_1203_6380.arctan_eq_iff_diophantine`: equivalence between the arctangent
  identity and $y(x - k) = \ell(1 + kx)$ for positive integers.
- `Papers.arxiv_1203_6380.euclid_lemma`,
  `Papers.arxiv_1203_6380.card_divisors_eq_prod_factorization`,
  `Papers.arxiv_1203_6380.card_divisors_of_squarefree`: number-theoretic preliminaries of
  Section 3.

## Source correspondence

- `main.tex`, Equation `\label{E1}` (lines 38–46) and symmetry
  observation (lines 52–54).
- `main.tex`, Section 2 (lines 82–116): Trigonometric preliminaries
  (a), (b)(i), (b)(ii), and (b)(iii).
- `main.tex`, Section 3 (lines 118–154): Result 1 (Euclid's lemma)
  and Result 2 (number of divisors formula (i) and (ii)).

## Formalization Notes

None for the mathematical claims; minor typographical slips in `main.tex` (e.g. `\pi/r` for
`\pi/4` on line 100 and duplicated `\ldots (e_1+1) \ldots (e_t+1)` on line 144) are recorded
in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_1203_6380

@[expose] public section

open Real

section Definitions

/-- A pair `(x, y)` of positive integers is a solution to Equation (1) of `arXiv:1203.6380v1`
for parameters `(k, ℓ)` if `0 < x`, `0 < y`, `Nat.Coprime ℓ y`, and
`Real.arctan (1 / x) + Real.arctan (ℓ / y) = Real.arctan (1 / k)`. -/
def IsArctanSolution (k ℓ x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ Nat.Coprime ℓ y ∧
    Real.arctan (1 / (x : ℝ)) + Real.arctan ((ℓ : ℝ) / (y : ℝ)) = Real.arctan (1 / (k : ℝ))

theorem isArctanSolution_def (k ℓ x y : ℕ) :
    IsArctanSolution k ℓ x y ↔
      0 < x ∧ 0 < y ∧ Nat.Coprime ℓ y ∧
        Real.arctan (1 / (x : ℝ)) + Real.arctan ((ℓ : ℝ) / (y : ℝ)) =
          Real.arctan (1 / (k : ℝ)) :=
  Iff.rfl

@[simp]
theorem isArctanSolution_iff {k ℓ x y : ℕ} :
    IsArctanSolution k ℓ x y ↔
      0 < x ∧ 0 < y ∧ Nat.Coprime ℓ y ∧
        Real.arctan (1 / (x : ℝ)) + Real.arctan ((ℓ : ℝ) / (y : ℝ)) =
          Real.arctan (1 / (k : ℝ)) :=
  Iff.rfl

/-- Symmetry of Equation (1) when `ℓ = 1`: if `(x, y)` is a solution, then `(y, x)` is also a
solution. -/
theorem isArctanSolution_symm {k x y : ℕ} (h : IsArctanSolution k 1 x y) :
    IsArctanSolution k 1 y x := by
  rcases h with ⟨hx, hy, _, heq⟩
  refine ⟨hy, hx, Nat.coprime_one_left x, ?_⟩
  simpa [add_comm] using heq

/-- The parametric pair `(k + ℓ * ((k ^ 2 + 1) / d), k * ℓ + d)` associated to a divisor `d`
of `k ^ 2 + 1`. -/
def divisorParam (k ℓ d : ℕ) : ℕ × ℕ :=
  (k + ℓ * ((k ^ 2 + 1) / d), k * ℓ + d)

theorem divisorParam_def (k ℓ d : ℕ) :
    divisorParam k ℓ d = (k + ℓ * ((k ^ 2 + 1) / d), k * ℓ + d) :=
  rfl

@[simp]
theorem divisorParam_fst (k ℓ d : ℕ) :
    (divisorParam k ℓ d).1 = k + ℓ * ((k ^ 2 + 1) / d) :=
  rfl

@[simp]
theorem divisorParam_snd (k ℓ d : ℕ) :
    (divisorParam k ℓ d).2 = k * ℓ + d :=
  rfl

/-- Two divisors `d₁` and `d₂` produce the same parametric pair if and only if `d₁ = d₂`. -/
@[simp]
theorem divisorParam_inj {k ℓ d₁ d₂ : ℕ} :
    divisorParam k ℓ d₁ = divisorParam k ℓ d₂ ↔ d₁ = d₂ := by
  constructor
  · intro h
    have h2 : (divisorParam k ℓ d₁).2 = (divisorParam k ℓ d₂).2 := congrArg Prod.snd h
    simp only [divisorParam_snd] at h2
    exact Nat.add_left_cancel h2
  · rintro rfl
    rfl

end Definitions

section TrigonometricPreliminaries

/-- Section 2(a): tangent addition formula when neither `θ₁` nor `θ₂` is an odd multiple of
`π / 2`. -/
theorem tan_add_of_ne_half_pi {θ₁ θ₂ : ℝ}
    (h₁ : ∀ m : ℤ, θ₁ ≠ (m : ℝ) * Real.pi + Real.pi / 2)
    (h₂ : ∀ m : ℤ, θ₂ ≠ (m : ℝ) * Real.pi + Real.pi / 2) :
    Real.tan (θ₁ + θ₂) = (Real.tan θ₁ + Real.tan θ₂) / (1 - Real.tan θ₁ * Real.tan θ₂) := by
  refine Real.tan_add' ⟨?_, ?_⟩
  · intro m hm
    apply h₁ m
    linarith
  · intro m hm
    apply h₂ m
    linarith

/-- Section 2(b)(i): `arctan 1 = π / 4`. -/
theorem arctan_one_eq : Real.arctan 1 = Real.pi / 4 :=
  Real.arctan_one

/-- Section 2(b)(ii): characterization of `0 < θ < π / 4` and `θ = arctan c` via `0 < c < 1`
and `c = tan θ`. -/
theorem arctan_lt_pi_div_four_iff {θ c : ℝ} :
    (0 < θ ∧ θ < Real.pi / 4 ∧ θ = Real.arctan c) ↔
      (0 < θ ∧ θ < Real.pi / 4 ∧ 0 < c ∧ c = Real.tan θ ∧ c < 1) := by
  constructor
  · rintro ⟨hθ0, hθ4, rfl⟩
    refine ⟨hθ0, hθ4, Real.arctan_pos.mp hθ0, (Real.tan_arctan c).symm, ?_⟩
    by_contra hc1
    push Not at hc1
    have hle : Real.pi / 4 ≤ Real.arctan c := by
      rw [← Real.arctan_one]
      exact Real.arctan_mono hc1
    linarith
  · rintro ⟨hθ0, hθ4, _, rfl, _⟩
    refine ⟨hθ0, hθ4, ?_⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    exact (Real.arctan_tan (by linarith) (by linarith)).symm

/-- Section 2(b)(iii): characterization of `0 < θ < π / 2` and `θ = arctan c` via `0 < c`
and `c = tan θ`. -/
theorem arctan_lt_pi_div_two_iff {θ c : ℝ} :
    (0 < θ ∧ θ < Real.pi / 2 ∧ θ = Real.arctan c) ↔
      (0 < θ ∧ θ < Real.pi / 2 ∧ 0 < c ∧ c = Real.tan θ) := by
  constructor
  · rintro ⟨hθ0, hθ2, rfl⟩
    exact ⟨hθ0, hθ2, Real.arctan_pos.mp hθ0, (Real.tan_arctan c).symm⟩
  · rintro ⟨hθ0, hθ2, _, rfl⟩
    refine ⟨hθ0, hθ2, ?_⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    exact (Real.arctan_tan (by linarith) (by linarith)).symm

/-- For positive integers `k, ℓ, x, y`, the arctangent equation
`arctan (1 / x) + arctan (ℓ / y) = arctan (1 / k)` holds if and only if
`y * (x - k) = ℓ * (1 + k * x)` (and `k < x`). -/
theorem arctan_eq_iff_diophantine {k ℓ x y : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hx : 0 < x) (hy : 0 < y) :
    Real.arctan (1 / (x : ℝ)) + Real.arctan ((ℓ : ℝ) / (y : ℝ)) = Real.arctan (1 / (k : ℝ)) ↔
      k < x ∧ y * (x - k) = ℓ * (1 + k * x) := by
  have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hℓr : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hxr : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  have hyr : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hatk : Real.arctan (1 / (k : ℝ)) ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_mono (div_le_one_of_le₀ hk1 (le_of_lt hkr))
  constructor
  · intro heq
    have hx_gt_one : 1 < x := by
      by_contra hx1
      have hxeq1 : x = 1 := by omega
      subst hxeq1
      have hpos : 0 < Real.arctan ((ℓ : ℝ) / (y : ℝ)) :=
        Real.arctan_pos.mpr (div_pos hℓr hyr)
      simp only [Nat.cast_one, div_one, Real.arctan_one] at heq
      linarith
    have hy_gt_ℓ : ℓ < y := by
      by_contra hyℓ
      have hy_le : (y : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show y ≤ ℓ by omega)
      have h1_le : 1 ≤ (ℓ : ℝ) / (y : ℝ) := (one_le_div hyr).mpr hy_le
      have hge : Real.pi / 4 ≤ Real.arctan ((ℓ : ℝ) / (y : ℝ)) := by
        rw [← Real.arctan_one]
        exact Real.arctan_mono h1_le
      have hpos : 0 < Real.arctan (1 / (x : ℝ)) :=
        Real.arctan_pos.mpr (one_div_pos.mpr hxr)
      linarith
    have hxy_gt : (ℓ : ℝ) < (x : ℝ) * (y : ℝ) := by
      have hx_ge2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_gt_one
      have hy_gt_r : (ℓ : ℝ) < (y : ℝ) := by exact_mod_cast hy_gt_ℓ
      nlinarith
    have hprod_lt : (1 / (x : ℝ)) * ((ℓ : ℝ) / (y : ℝ)) < 1 := by
      rw [div_mul_div_comm, one_mul, div_lt_one (mul_pos hxr hyr)]
      exact hxy_gt
    rw [Real.arctan_add hprod_lt, Real.arctan_inj] at heq
    have hden_ne : (x : ℝ) * (y : ℝ) - (ℓ : ℝ) ≠ 0 := by linarith
    have halg : ((y : ℝ) + (ℓ : ℝ) * (x : ℝ)) / ((x : ℝ) * (y : ℝ) - (ℓ : ℝ)) = 1 / (k : ℝ) := by
      convert heq using 1
      field_simp [ne_of_gt hxr, ne_of_gt hyr]
    have hcross : (k : ℝ) * ((y : ℝ) + (ℓ : ℝ) * (x : ℝ)) = (x : ℝ) * (y : ℝ) - (ℓ : ℝ) := by
      rw [div_eq_div_iff hden_ne (ne_of_gt hkr)] at halg
      linarith
    have hnat_eq : y * x = k * y + ℓ * (1 + k * x) := by
      have hreal : (y : ℝ) * (x : ℝ) = (k : ℝ) * (y : ℝ) + (ℓ : ℝ) * (1 + (k : ℝ) * (x : ℝ)) := by
        linarith
      exact_mod_cast hreal
    have hkx : k < x := by
      nlinarith [show 0 < ℓ * (1 + k * x) by positivity]
    refine ⟨hkx, ?_⟩
    have hsub : y * (x - k) = y * x - y * k := Nat.mul_sub_left_distrib y x k
    rw [hsub, hnat_eq, Nat.mul_comm y k, Nat.add_sub_cancel_left]
  · rintro ⟨hkx, hdioph⟩
    have hnat_eq : y * x = y * k + ℓ * (1 + k * x) := by
      have hsub : y * (x - k) = y * x - y * k := Nat.mul_sub_left_distrib y x k
      have hle : y * k ≤ y * x := Nat.mul_le_mul_left y (le_of_lt hkx)
      rw [hsub] at hdioph
      rw [← Nat.sub_add_cancel hle, ← hdioph, Nat.add_comm]
    have hreal : (y : ℝ) * (x : ℝ) =
        (y : ℝ) * (k : ℝ) + (ℓ : ℝ) * (1 + (k : ℝ) * (x : ℝ)) := by
      exact_mod_cast hnat_eq
    have hxy_gt : (ℓ : ℝ) < (x : ℝ) * (y : ℝ) := by
      have hyk_pos : (0 : ℝ) < (y : ℝ) * (k : ℝ) := mul_pos hyr hkr
      have hℓkx_pos : (0 : ℝ) < (ℓ : ℝ) * (k : ℝ) * (x : ℝ) :=
        mul_pos (mul_pos hℓr hkr) hxr
      linarith
    have hprod_lt : (1 / (x : ℝ)) * ((ℓ : ℝ) / (y : ℝ)) < 1 := by
      rw [div_mul_div_comm, one_mul, div_lt_one (mul_pos hxr hyr)]
      exact hxy_gt
    rw [Real.arctan_add hprod_lt, Real.arctan_inj]
    have hden_ne : (x : ℝ) * (y : ℝ) - (ℓ : ℝ) ≠ 0 := by linarith
    have hrat : ((y : ℝ) + (ℓ : ℝ) * (x : ℝ)) / ((x : ℝ) * (y : ℝ) - (ℓ : ℝ)) = 1 / (k : ℝ) := by
      rw [div_eq_div_iff hden_ne (ne_of_gt hkr)]
      linarith
    convert hrat using 1
    field_simp [ne_of_gt hxr, ne_of_gt hyr]

end TrigonometricPreliminaries

section NumberTheoryPreliminaries

/-- Section 3, Result 1 (Euclid's lemma): if `a ∣ b * c` and `Nat.Coprime a b`, then `a ∣ c`
(stated for all natural numbers, generalizing positive integers). -/
theorem euclid_lemma {a b c : ℕ} (hdvd : a ∣ b * c) (hcop : Nat.Coprime a b) : a ∣ c :=
  hcop.dvd_of_dvd_mul_left hdvd

/-- Section 3, Result 2(i): for `n ≥ 2`, the number of positive divisors of `n` is the product
of `e_p + 1` over all prime factors `p` of `n`. -/
theorem card_divisors_eq_prod_factorization {n : ℕ} (hn : 2 ≤ n) :
    n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
  Nat.card_divisors (by omega)

/-- Section 3, Result 2(ii): when `n ≥ 2` is squarefree, the number of positive divisors of `n`
is `2 ^ t`, where `t = n.primeFactors.card` is the number of distinct prime divisors of `n`. -/
theorem card_divisors_of_squarefree {n : ℕ} (hn : 2 ≤ n) (hsq : Squarefree n) :
    n.divisors.card = 2 ^ n.primeFactors.card := by
  rw [card_divisors_eq_prod_factorization hn, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hfac_ge : 1 ≤ n.factorization p :=
    (hp_prime.dvd_iff_one_le_factorization (by omega)).mp hp_dvd
  have hfac_lt : n.factorization p < 2 := by
    by_contra hge2
    push Not at hge2
    have hp2_dvd : p ^ 2 ∣ n := (hp_prime.pow_dvd_iff_le_factorization (by omega)).mpr hge2
    exact hp_prime.prime.not_isUnit (hsq p (sq p ▸ hp2_dvd))
  omega

end NumberTheoryPreliminaries

end

end Papers.arxiv_1203_6380
