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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Complex Generating Functions for Dirichlet-Type Eulerian Polynomials

This module formalizes the complex generating functions, exponential series expansions, Taylor
series expansions, iterated derivatives at $0$, and complex coefficient-series identities from
Section 2 of Araci, Acikgoz, and Gao, *On the Dirichlet's type of Eulerian polynomials*
(`arXiv:1207.1834v1`), proved under standard Lean axioms.

Given a Dirichlet character $\chi : (\mathbb{Z}/d\mathbb{Z}) \to \mathbb{C}$ of odd modulus $d$
and $q \in \mathbb{C}$, we define both the Witt-consistent generating function
`eulerianGenFun χ q t` (carrying $q^{d - 1 - l}$) and the printed generating function
`printedEulerianGenFun χ q t = q ^ 2 * eulerianGenFun χ q t` (carrying $q^{d - l + 1}$). We also
provide the polymorphic quadratic Dirichlet character `quadCharModThree R` modulo $3$ used in both
complex and $p$-adic counterexamples and non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_1207_1834.quadCharModThree`,
  `Papers.arxiv_1207_1834.quadCharModThree_def`,
  `Papers.arxiv_1207_1834.isPrimitive_quadCharModThree`: polymorphic quadratic Dirichlet character
  modulo $3$ over any commutative ring $R$, primitive whenever $(2 : R) \neq 0$.
* `Papers.arxiv_1207_1834.eulerianGenFun`,
  `Papers.arxiv_1207_1834.printedEulerianGenFun`,
  `Papers.arxiv_1207_1834.printedEulerianGenFun_eq_sq_mul`: Witt-consistent and printed complex
  generating functions and their $q^2$ scaling relation.
* `Papers.arxiv_1207_1834.hasSum_eulerianGenFun`,
  `Papers.arxiv_1207_1834.hasSum_printedEulerianGenFun`,
  `Papers.arxiv_1207_1834.printed_eq12_counterexample`: exponential series expansions for
  $\|q\| > 1$ and $\|e^{-(1+q)t}\| < \|q\|$, plus a concrete modulo-$3$ counterexample showing
  the printed $q^{-m}/q^{m-1}$ denominator disagrees with
  $\mathcal{F}_q^{\mathrm{pr}}(0 \mid \chi)$.
* `Papers.arxiv_1207_1834.summable_dirichlet_eulerian_series`,
  `Papers.arxiv_1207_1834.hasSum_eulerianGenFun_taylor`,
  `Papers.arxiv_1207_1834.hasSum_printedEulerianGenFun_taylor`,
  `Papers.arxiv_1207_1834.iteratedDeriv_eulerianGenFun_zero`,
  `Papers.arxiv_1207_1834.iteratedDeriv_printedEulerianGenFun_zero`,
  `Papers.arxiv_1207_1834.eulerianCoeff_series_eq`,
  `Papers.arxiv_1207_1834.printedEulerianCoeff_series_eq`: Taylor expansions on
  $\exp\|(1+q)t\| < \|q\|$, iterated derivatives at $0$, and complex coefficient-series identities.

## Source correspondence

* `main.tex` (`arXiv:1207.1834v1`):
  - Section 2, Definition 1 / Eq. (13) (`main.tex:512–525`): `eulerianGenFun`,
    `printedEulerianGenFun`, `printedEulerianGenFun_eq_sq_mul` (formalizing both the printed
    $q^{d - l + 1}$ weight and the $p$-adic-consistent $q^{d - 1 - l}$ weight, linked by $q^2$).
  - Section 2, Theorem 2.2 / Eq. (15) (`main.tex:540–567`): `hasSum_eulerianGenFun`,
    `hasSum_printedEulerianGenFun`, `printedEulerianGenFun_modThree_two_zero`,
    `printed_eq12_counterexample` (using $q \cdot q^{-m} = q^{1 - m}$ matching `main.tex:552`,
    and refuting the printed $q^{-m}/q^{m - 1} = q^{1 - 2m}$ typo in Eq. (15)).
  - Section 2, Theorem 2.3 / Eq. (16) (`main.tex:569–584`): `summable_dirichlet_eulerian_series`,
    `hasSum_eulerianGenFun_taylor`, `hasSum_printedEulerianGenFun_taylor`,
    `iteratedDeriv_eulerianGenFun_zero`, `iteratedDeriv_printedEulerianGenFun_zero`,
    `eulerianCoeff_series_eq`, `printedEulerianCoeff_series_eq`.
-/

public section

namespace Papers.arxiv_1207_1834

open Filter
open scoped Nat Topology

/-! ### 1. Polymorphic quadratic Dirichlet character modulo 3 -/

section QuadCharModThree

private def modThreeSignInt (a : ZMod 3) : ℤ :=
  if a = 0 then 0 else if a = 1 then 1 else -1

private lemma modThreeSignInt_cast {R : Type*} [Ring R] (a : ZMod 3) :
    (if a = 0 then (0 : R) else if a = 1 then 1 else -1) = (modThreeSignInt a : R) := by
  unfold modThreeSignInt; split_ifs <;> simp

/-- Polymorphic quadratic Dirichlet character modulo $3$ over any commutative ring $R$, sending
$0 \mapsto 0$, $1 \mapsto 1$, and $2 \mapsto -1$. -/
def quadCharModThree (R : Type*) [CommRing R] : DirichletCharacter R 3 where
  toFun a := if a = 0 then 0 else if a = 1 then 1 else -1
  map_one' := by
    have h1 : modThreeSignInt 1 = 1 := by decide
    rw [modThreeSignInt_cast, h1, Int.cast_one]
  map_mul' a b := by
    have hmul : modThreeSignInt (a * b) = modThreeSignInt a * modThreeSignInt b := by
      revert a b; decide
    simp only [modThreeSignInt_cast, ← Int.cast_mul, hmul]
  map_nonunit' a ha := by
    have h01 : a = 0 ∨ a * a = 1 := by revert a; decide
    rcases h01 with rfl | hsq
    · simp
    · exact absurd ⟨⟨a, a, hsq, hsq⟩, rfl⟩ ha

/-- Definitional unfolding of `quadCharModThree`. -/
theorem quadCharModThree_def (R : Type*) [CommRing R] (a : ZMod 3) :
    quadCharModThree R a = if a = 0 then 0 else if a = 1 then 1 else -1 := by
  unfold quadCharModThree; rfl

/-- Evaluation of `quadCharModThree R` at `0 : ZMod 3`. -/
@[simp, grind =]
theorem quadCharModThree_zero (R : Type*) [CommRing R] :
    quadCharModThree R 0 = 0 := by
  rw [quadCharModThree_def]; simp

/-- Evaluation of `quadCharModThree R` at `1 : ZMod 3`. -/
@[simp, grind =]
theorem quadCharModThree_one (R : Type*) [CommRing R] :
    quadCharModThree R 1 = 1 :=
  (quadCharModThree R).map_one

/-- Evaluation of `quadCharModThree R` at `2 : ZMod 3`. -/
@[simp, grind =]
theorem quadCharModThree_two (R : Type*) [CommRing R] :
    quadCharModThree R 2 = -1 := by
  have h2 : modThreeSignInt 2 = -1 := by decide
  rw [quadCharModThree_def, modThreeSignInt_cast, h2, Int.cast_neg, Int.cast_one]

/-- Ring homomorphisms preserve `quadCharModThree`. -/
@[simp, grind =]
theorem map_quadCharModThree {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : ZMod 3) :
    f (quadCharModThree R a) = quadCharModThree S a := by
  rw [quadCharModThree_def, quadCharModThree_def]; split_ifs <;> simp

/-- Over any commutative ring $R$ with $2 \neq 0$, `quadCharModThree R` is primitive of conductor
$3$. -/
theorem isPrimitive_quadCharModThree {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    (quadCharModThree R).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  rcases Nat.prime_three.eq_one_or_self_of_dvd _
      (DirichletCharacter.conductor_dvd_level (quadCharModThree R)) with h1 | h3
  · exfalso
    have hval := congrArg (fun χ : DirichletCharacter R 3 ↦ χ 2)
      (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
    have hu : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
    rw [quadCharModThree_two, MulChar.one_apply hu] at hval
    exact h2 (by linear_combination -hval)
  · exact h3

end QuadCharModThree

/-! ### 2. Complex generating functions -/

section GeneratingFunction

variable {d : ℕ}

/-- Witt-consistent complex generating function $\mathcal{F}_q(t \mid \chi)$ for Dirichlet-type
Eulerian polynomials attached to `χ : DirichletCharacter ℂ d`, carrying `q ^ (d - 1 - l)`. -/
noncomputable def eulerianGenFun (χ : DirichletCharacter ℂ d) (q t : ℂ) : ℂ :=
  (1 + q) * ∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * q ^ (d - 1 - l) * χ l *
    (Complex.exp (-(l : ℂ) * (1 + q) * t) / (Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d))

/-- Printed complex generating function $\mathcal{F}_q^{\mathrm{pr}}(t \mid \chi)$ for
Dirichlet-type Eulerian polynomials attached to `χ : DirichletCharacter ℂ d`, carrying
`q ^ (d - l + 1)`. -/
noncomputable def printedEulerianGenFun (χ : DirichletCharacter ℂ d) (q t : ℂ) : ℂ :=
  (1 + q) * ∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * q ^ (d - l + 1) * χ l *
    (Complex.exp (-(l : ℂ) * (1 + q) * t) / (Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d))

/-- Definitional unfolding of `eulerianGenFun`. -/
theorem eulerianGenFun_def (χ : DirichletCharacter ℂ d) (q t : ℂ) :
    eulerianGenFun χ q t =
      (1 + q) * ∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * q ^ (d - 1 - l) * χ l *
        (Complex.exp (-(l : ℂ) * (1 + q) * t) /
          (Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d)) := by
  unfold eulerianGenFun; rfl

/-- Definitional unfolding of `printedEulerianGenFun`. -/
theorem printedEulerianGenFun_def (χ : DirichletCharacter ℂ d) (q t : ℂ) :
    printedEulerianGenFun χ q t =
      (1 + q) * ∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * q ^ (d - l + 1) * χ l *
        (Complex.exp (-(l : ℂ) * (1 + q) * t) /
          (Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d)) := by
  unfold printedEulerianGenFun; rfl

/-- The printed generating function equals `q ^ 2` times the Witt-consistent generating function
for every modulus `d` (including `d = 0`, where both sums are empty). -/
theorem printedEulerianGenFun_eq_sq_mul (χ : DirichletCharacter ℂ d) (q t : ℂ) :
    printedEulerianGenFun χ q t = q ^ 2 * eulerianGenFun χ q t := by
  simp_rw [printedEulerianGenFun_def, eulerianGenFun_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hexp : d - l + 1 = 2 + (d - 1 - l) := by have := Finset.mem_range.mp hl; omega
  rw [hexp, pow_add]; ring

end GeneratingFunction

/-! ### 3. Exponential series expansions -/

section ExponentialSeries

private lemma one_add_ne_zero_of_one_lt_norm {q : ℂ} (hq : 1 < ‖q‖) : 1 + q ≠ 0 := by
  intro h
  have hq_eq : q = -1 := by linear_combination h
  rw [hq_eq, norm_neg, norm_one] at hq; exact lt_irrefl 1 hq

private lemma neg_one_pow_mul_add_of_odd {d : ℕ} (hd : Odd d) (k l : ℕ) :
    (-1 : ℂ) ^ (k * d + l) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ l := by
  rw [pow_add, mul_comm k d, pow_mul, hd.neg_one_pow]

private lemma summable_exp_series_aux {d : ℕ} (χ : DirichletCharacter ℂ d) {q t : ℂ}
    (hq : 1 < ‖q‖) (ht : ‖Complex.exp (-(1 + q) * t)‖ < ‖q‖) :
    Summable (fun m : ℕ ↦
      (-1 : ℂ) ^ m * χ m * q⁻¹ ^ m * Complex.exp (-(m : ℂ) * (1 + q) * t)) := by
  have hr : ‖Complex.exp (-(1 + q) * t)‖ / ‖q‖ < 1 :=
    (div_lt_one (lt_trans zero_lt_one hq)).mpr ht
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hr) fun m ↦ ?_
  rw [show Complex.exp (-(m : ℂ) * (1 + q) * t) = Complex.exp (-(1 + q) * t) ^ m by
      rw [← Complex.exp_nat_mul]; congr 1; ring,
    norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_inv, norm_pow, div_pow, div_eq_mul_inv, ← inv_pow]
  have hχ : ‖χ m‖ ≤ 1 := χ.norm_le_one _
  calc ‖χ m‖ * ‖q‖⁻¹ ^ m * ‖Complex.exp (-(1 + q) * t)‖ ^ m
      ≤ 1 * ‖q‖⁻¹ ^ m * ‖Complex.exp (-(1 + q) * t)‖ ^ m := by gcongr
    _ = ‖Complex.exp (-(1 + q) * t)‖ ^ m * ‖q‖⁻¹ ^ m := by ring

/-- Exponential series expansion of the Witt-consistent generating function
`eulerianGenFun χ q t` for odd modulus `d`, `1 < ‖q‖`, and
`‖Complex.exp (-(1 + q) * t)‖ < ‖q‖`. -/
theorem hasSum_eulerianGenFun {d : ℕ} (χ : DirichletCharacter ℂ d) (hd : Odd d)
    {q t : ℂ} (hq : 1 < ‖q‖) (ht : ‖Complex.exp (-(1 + q) * t)‖ < ‖q‖) :
    HasSum (fun m : ℕ ↦
      q⁻¹ * (1 + q) * ((-1 : ℂ) ^ m * χ m * q⁻¹ ^ m * Complex.exp (-(m : ℂ) * (1 + q) * t)))
      (eulerianGenFun χ q t) := by
  have hd_pos : 0 < d := by obtain ⟨r, rfl⟩ := hd; omega
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hq0 : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hq)
  set r : ℂ := -Complex.exp (-(1 + q) * t) / q with hr_def
  have hr_norm : ‖r‖ < 1 := by
    rw [hr_def, norm_div, norm_neg]; exact (div_lt_one (lt_trans zero_lt_one hq)).mpr ht
  have hrd_norm : ‖r ^ d‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr_norm hd_pos.ne'
  have hrd_eq : r ^ d = -(Complex.exp (-(d : ℂ) * (1 + q) * t) / q ^ d) := by
    rw [hr_def, div_pow, neg_eq_neg_one_mul, mul_pow, hd.neg_one_pow, ← Complex.exp_nat_mul,
      show Complex.exp ((d : ℂ) * (-(1 + q) * t)) = Complex.exp (-(d : ℂ) * (1 + q) * t) by
        congr 1; ring]
    ring
  have hgeom :
      HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * q⁻¹ ^ (k * d) * Complex.exp (-(k * d : ℕ) * (1 + q) * t))
        (q ^ d / (Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d)) := by
    have h1 := hasSum_geometric_of_norm_lt_one hrd_norm
    have hterm : ∀ k : ℕ, (r ^ d) ^ k =
        (-1 : ℂ) ^ k * q⁻¹ ^ (k * d) * Complex.exp (-(k * d : ℕ) * (1 + q) * t) := fun k ↦ by
      rw [hrd_eq, neg_eq_neg_one_mul, mul_pow, div_pow, ← pow_mul, mul_comm d k,
        ← Complex.exp_nat_mul, div_eq_mul_inv, inv_pow,
        show Complex.exp ((k : ℂ) * (-(d : ℂ) * (1 + q) * t)) =
          Complex.exp (-(k * d : ℕ) * (1 + q) * t) by push_cast; congr 1; ring]
      ring
    have hval : (1 - r ^ d)⁻¹ = q ^ d / (Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d) := by
      rw [hrd_eq, sub_neg_eq_add]
      have hqd : q ^ d ≠ 0 := pow_ne_zero d hq0
      have hden : Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d ≠ 0 := fun hzero ↦ by
        have heq1 : r ^ d = 1 := by
          rw [hrd_eq, ← neg_div, div_eq_iff hqd]; linear_combination -hzero
        have hlt : ‖r ^ d‖ < 1 := hrd_norm
        rw [heq1, norm_one] at hlt; exact lt_irrefl 1 hlt
      field_simp [hqd, hden]; ring
    simpa only [hterm, hval] using h1
  let g : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m * χ m * q⁻¹ ^ m * Complex.exp (-(m : ℂ) * (1 + q) * t)
  have hsum_all : Summable (fun m : ℕ ↦ q⁻¹ * (1 + q) * g m) :=
    (summable_exp_series_aux χ hq ht).mul_left _
  have hswap := (Equiv.prodComm (Fin d) ℕ).hasSum_iff.mpr
    ((Nat.divModEquiv d).symm.hasSum_iff.mpr hsum_all.hasSum)
  have hfiber : ∀ l : Fin d,
      HasSum (fun k : ℕ ↦ q⁻¹ * (1 + q) * g (k * d + l.1))
        ((1 + q) * ((-1 : ℂ) ^ l.1 * q ^ (d - 1 - l.1) * χ l.1 *
          (Complex.exp (-(l.1 : ℂ) * (1 + q) * t) /
            (Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d)))) := fun l ↦ by
    have hcoeff := hgeom.mul_left (q⁻¹ * (1 + q) * g l.1)
    have hterm_eq : ∀ k : ℕ,
        q⁻¹ * (1 + q) * g l.1 *
          ((-1 : ℂ) ^ k * q⁻¹ ^ (k * d) * Complex.exp (-(k * d : ℕ) * (1 + q) * t)) =
        q⁻¹ * (1 + q) * g (k * d + l.1) := fun k ↦ by
      dsimp only [g]
      have hexp :
          Complex.exp (-(l.1 : ℂ) * (1 + q) * t) * Complex.exp (-(k * d : ℕ) * (1 + q) * t) =
            Complex.exp (-((k * d + l.1 : ℕ) : ℂ) * (1 + q) * t) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hχ_mod : χ (k * d + l.1 : ℕ) = χ l.1 := by congr 1; simp
      rw [neg_one_pow_mul_add_of_odd hd, hχ_mod, pow_add, ← hexp]; ring
    have hval_eq :
        q⁻¹ * (1 + q) * g l.1 * (q ^ d / (Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d)) =
        (1 + q) * ((-1 : ℂ) ^ l.1 * q ^ (d - 1 - l.1) * χ l.1 *
          (Complex.exp (-(l.1 : ℂ) * (1 + q) * t) /
            (Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d))) := by
      dsimp only [g]
      have hpow : q⁻¹ * q⁻¹ ^ l.1 * q ^ d = q ^ (d - 1 - l.1) := by
        have hadd : d = (d - 1 - l.1) + (l.1 + 1) := by omega
        have hqpow : q ^ d = q ^ (d - 1 - l.1) * q ^ l.1 * q := by
          conv_lhs => rw [hadd, pow_add, pow_succ]
          ring
        rw [hqpow, inv_pow]; field_simp [hq0, pow_ne_zero l.1 hq0]
      rw [← hpow]; ring
    simpa only [hterm_eq, hval_eq] using hcoeff
  have htsum_eq : (∑' m : ℕ, q⁻¹ * (1 + q) * g m) = eulerianGenFun χ q t := by
    rw [(hswap.prod_fiberwise hfiber).unique (hasSum_fintype _), eulerianGenFun_def, Finset.mul_sum]
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      (1 + q) * ((-1 : ℂ) ^ i * q ^ (d - 1 - i) * χ i *
        (Complex.exp (-(i : ℂ) * (1 + q) * t) /
          (Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d)))) d
  rw [← htsum_eq]; exact hsum_all.hasSum

/-- Exponential series expansion of the printed generating function
`printedEulerianGenFun χ q t` for odd modulus `d`, `1 < ‖q‖`, and
`‖Complex.exp (-(1 + q) * t)‖ < ‖q‖`. -/
theorem hasSum_printedEulerianGenFun {d : ℕ} (χ : DirichletCharacter ℂ d) (hd : Odd d)
    {q t : ℂ} (hq : 1 < ‖q‖) (ht : ‖Complex.exp (-(1 + q) * t)‖ < ‖q‖) :
    HasSum (fun m : ℕ ↦
      q * (1 + q) * ((-1 : ℂ) ^ m * χ m * q⁻¹ ^ m * Complex.exp (-(m : ℂ) * (1 + q) * t)))
      (printedEulerianGenFun χ q t) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hq)
  have h := (hasSum_eulerianGenFun χ hd hq ht).mul_left (q ^ 2)
  rw [← printedEulerianGenFun_eq_sq_mul] at h
  have hqsq : q ^ 2 * q⁻¹ = q := by field_simp [hq0]
  have hpre : ∀ a : ℂ,
      q ^ 2 * (q⁻¹ * (1 + q) * a) = (q ^ 2 * q⁻¹) * (1 + q) * a := fun _ ↦ by ring
  refine h.congr_fun fun m ↦ ?_
  symm; rw [hpre, hqsq]

end ExponentialSeries

/-! ### 4. Taylor series expansion and iterated derivatives at zero -/

section TaylorExpansion

/-- Absolute convergence of $\sum_{m = 0}^{\infty} (-1)^m \chi(m) m^n / q^m$ for `1 < ‖q‖`. -/
theorem summable_dirichlet_eulerian_series {d : ℕ} (χ : DirichletCharacter ℂ d)
    {q : ℂ} (hq : 1 < ‖q‖) (n : ℕ) :
    Summable (fun m : ℕ ↦ (-1 : ℂ) ^ m * χ m * (m : ℂ) ^ n / q ^ m) := by
  have hinv : ‖‖q‖⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (lt_trans zero_lt_one hq).le)]
    exact inv_lt_one_of_one_lt₀ hq
  refine Summable.of_norm_bounded (summable_pow_mul_geometric_of_norm_lt_one n hinv) fun m ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, Complex.norm_natCast, norm_pow, div_eq_mul_inv, ← inv_pow]
  have hχ : ‖χ m‖ ≤ 1 := χ.norm_le_one _
  calc ‖χ m‖ * (m : ℝ) ^ n * ‖q‖⁻¹ ^ m
      ≤ 1 * (m : ℝ) ^ n * ‖q‖⁻¹ ^ m := by gcongr
    _ = (m : ℝ) ^ n * ‖q‖⁻¹ ^ m := by ring

private lemma summable_double_taylor_norm {d : ℕ} (χ : DirichletCharacter ℂ d)
    {q t : ℂ} (ht : Real.exp ‖(1 + q) * t‖ < ‖q‖) :
    Summable (fun p : ℕ × ℕ ↦
      ‖(-1 : ℂ) ^ p.1 * χ p.1 * q⁻¹ ^ p.1 *
        ((-(p.1 : ℂ) * (1 + q) * t) ^ p.2 / (p.2.factorial : ℂ))‖) := by
  have hr : Real.exp ‖(1 + q) * t‖ / ‖q‖ < 1 :=
    (div_lt_one (lt_trans (Real.exp_pos _) ht)).mpr ht
  have hbound : ∀ m n : ℕ,
      ‖(-1 : ℂ) ^ m * χ m * q⁻¹ ^ m *
        ((-(m : ℂ) * (1 + q) * t) ^ n / (n.factorial : ℂ))‖ ≤
      ‖q‖⁻¹ ^ m * (((m : ℝ) * ‖(1 + q) * t‖) ^ n / (n.factorial : ℝ)) := fun m n ↦ by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, norm_inv, norm_div, norm_pow, Complex.norm_natCast,
      show -(m : ℂ) * (1 + q) * t = -((m : ℂ) * ((1 + q) * t)) by ring,
      norm_neg, norm_mul, Complex.norm_natCast]
    have hχ : ‖χ m‖ ≤ 1 := χ.norm_le_one _
    calc ‖χ m‖ * ‖q‖⁻¹ ^ m * (((m : ℝ) * ‖(1 + q) * t‖) ^ n / (n.factorial : ℝ))
        ≤ 1 * ‖q‖⁻¹ ^ m * (((m : ℝ) * ‖(1 + q) * t‖) ^ n / (n.factorial : ℝ)) := by gcongr
      _ = ‖q‖⁻¹ ^ m * (((m : ℝ) * ‖(1 + q) * t‖) ^ n / (n.factorial : ℝ)) := by ring
  refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun m ↦ ?_, ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound m)
      ((Real.summable_pow_div_factorial ((m : ℝ) * ‖(1 + q) * t‖)).mul_left (‖q‖⁻¹ ^ m))
  · refine Summable.of_nonneg_of_le (fun m ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (by positivity) hr)
    have hsum_rhs :
        HasSum (fun n : ℕ ↦ ‖q‖⁻¹ ^ m * (((m : ℝ) * ‖(1 + q) * t‖) ^ n / (n.factorial : ℝ)))
          ((Real.exp ‖(1 + q) * t‖ / ‖q‖) ^ m) := by
      have hexp0 : HasSum (fun n : ℕ ↦ ((m : ℝ) * ‖(1 + q) * t‖) ^ n / (n.factorial : ℝ))
          (Real.exp ((m : ℝ) * ‖(1 + q) * t‖)) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
      have hexp := hexp0.mul_left (‖q‖⁻¹ ^ m)
      rwa [show ‖q‖⁻¹ ^ m * Real.exp ((m : ℝ) * ‖(1 + q) * t‖) =
          (Real.exp ‖(1 + q) * t‖ / ‖q‖) ^ m by
        rw [Real.exp_nat_mul, div_pow, div_eq_mul_inv, inv_pow, mul_comm]] at hexp
    have hsum_lhs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound m) hsum_rhs.summable
    exact (hsum_lhs.tsum_le_tsum (hbound m) hsum_rhs.summable).trans_eq hsum_rhs.tsum_eq

/-- Taylor series expansion of the Witt-consistent generating function
`eulerianGenFun χ q t` around `t = 0` on the disk `Real.exp ‖(1 + q) * t‖ < ‖q‖`. -/
theorem hasSum_eulerianGenFun_taylor {d : ℕ} (χ : DirichletCharacter ℂ d) (hd : Odd d)
    {q t : ℂ} (ht : Real.exp ‖(1 + q) * t‖ < ‖q‖) :
    HasSum (fun n : ℕ ↦
      ((-1 : ℂ) ^ n * q⁻¹ * (1 + q) ^ (n + 1) *
        ∑' m : ℕ, (-1 : ℂ) ^ m * χ m * (m : ℂ) ^ n / q ^ m) * (t ^ n / (n.factorial : ℂ)))
      (eulerianGenFun χ q t) := by
  have hq : 1 < ‖q‖ := (Real.one_le_exp (norm_nonneg _)).trans_lt ht
  have ht_exp : ‖Complex.exp (-(1 + q) * t)‖ < ‖q‖ := by
    rw [Complex.norm_exp]
    have hre : (-(1 + q) * t).re ≤ ‖(1 + q) * t‖ := by
      rw [neg_mul, Complex.neg_re]; exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    exact (Real.exp_le_exp.mpr hre).trans_lt ht
  let F : ℕ → ℕ → ℂ := fun m n ↦
    (-1 : ℂ) ^ m * χ m * q⁻¹ ^ m * ((-(m : ℂ) * (1 + q) * t) ^ n / (n.factorial : ℂ))
  let S : ℕ → ℂ := fun n ↦ ∑' m : ℕ, (-1 : ℂ) ^ m * χ m * (m : ℂ) ^ n / q ^ m
  let E : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m * χ m * q⁻¹ ^ m * Complex.exp (-(m : ℂ) * (1 + q) * t)
  have hF_summable : Summable (Function.uncurry F) :=
    Summable.of_norm (summable_double_taylor_norm χ ht)
  have hrow : ∀ m : ℕ, HasSum (F m) (E m) := fun m ↦ by
    have hexp0 : HasSum (fun n : ℕ ↦ (-(m : ℂ) * (1 + q) * t) ^ n / (n.factorial : ℂ))
        (Complex.exp (-(m : ℂ) * (1 + q) * t)) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
    exact hexp0.mul_left ((-1 : ℂ) ^ m * χ m * q⁻¹ ^ m)
  have hcol : ∀ n : ℕ, HasSum (fun m : ℕ ↦ F m n)
      (((-1 : ℂ) ^ n * (1 + q) ^ n * S n) * (t ^ n / (n.factorial : ℂ))) := fun n ↦ by
    have hs := ((summable_dirichlet_eulerian_series χ hq n).hasSum).mul_left
      ((-1 : ℂ) ^ n * (1 + q) ^ n * (t ^ n / (n.factorial : ℂ)))
    rw [show (-1 : ℂ) ^ n * (1 + q) ^ n * (t ^ n / (n.factorial : ℂ)) * S n =
      ((-1 : ℂ) ^ n * (1 + q) ^ n * S n) * (t ^ n / (n.factorial : ℂ)) by ring] at hs
    refine hs.congr_fun fun m ↦ ?_
    dsimp only [F]
    rw [show -(m : ℂ) * (1 + q) * t = (-1 : ℂ) * (m : ℂ) * (1 + q) * t by ring,
      mul_pow, mul_pow, mul_pow, inv_pow]
    ring
  have hprod_sum : HasSum (Function.uncurry F) (∑' m : ℕ, E m) := by
    rw [← (hF_summable.hasSum.prod_fiberwise hrow).unique
      (summable_exp_series_aux χ hq ht_exp).hasSum]
    exact hF_summable.hasSum
  have hscaled := (((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hprod_sum).prod_fiberwise hcol).mul_left
    (q⁻¹ * (1 + q))
  have hconst : q⁻¹ * (1 + q) * (∑' m : ℕ, E m) = eulerianGenFun χ q t := by
    rw [← tsum_mul_left]; exact (hasSum_eulerianGenFun χ hd hq ht_exp).tsum_eq
  rw [hconst] at hscaled
  refine hscaled.congr_fun fun n ↦ ?_
  dsimp only [S]; rw [pow_succ]; ring

/-- Taylor series expansion of the printed generating function
`printedEulerianGenFun χ q t` around `t = 0` on `Real.exp ‖(1 + q) * t‖ < ‖q‖`. -/
theorem hasSum_printedEulerianGenFun_taylor {d : ℕ} (χ : DirichletCharacter ℂ d) (hd : Odd d)
    {q t : ℂ} (ht : Real.exp ‖(1 + q) * t‖ < ‖q‖) :
    HasSum (fun n : ℕ ↦
      ((-1 : ℂ) ^ n * q * (1 + q) ^ (n + 1) *
        ∑' m : ℕ, (-1 : ℂ) ^ m * χ m * (m : ℂ) ^ n / q ^ m) * (t ^ n / (n.factorial : ℂ)))
      (printedEulerianGenFun χ q t) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one
    ((Real.one_le_exp (norm_nonneg _)).trans_lt ht))
  have h := (hasSum_eulerianGenFun_taylor χ hd ht).mul_left (q ^ 2)
  rw [← printedEulerianGenFun_eq_sq_mul] at h
  have hqsq : q ^ 2 * q⁻¹ = q := by field_simp [hq0]
  have hpre : ∀ n : ℕ, ∀ a b : ℂ, q ^ 2 * (((-1 : ℂ) ^ n * q⁻¹ * (1 + q) ^ (n + 1) * a) * b) =
      ((-1 : ℂ) ^ n * (q ^ 2 * q⁻¹) * (1 + q) ^ (n + 1) * a) * b := fun _ _ _ ↦ by ring
  refine h.congr_fun fun n ↦ ?_
  symm; rw [hpre, hqsq]

private lemma iteratedDeriv_zero_of_hasSum_taylor {f : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ t : ℂ, ‖t‖ < R → HasSum (fun n : ℕ ↦ c n * (t ^ n / (n.factorial : ℂ))) (f t))
    (n : ℕ) : iteratedDeriv n f 0 = c n := by
  let a : ℕ → ℂ := fun k ↦ c k / (k.factorial : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  let r₀ : NNReal := ⟨R / 2, by positivity⟩
  have hr₀_pos : (0 : ENNReal) < (r₀ : ENNReal) := ENNReal.coe_pos.mpr (half_pos hR)
  have hball_sum : ∀ y : ℂ, y ∈ Metric.eball (0 : ℂ) (r₀ : ENNReal) →
      HasSum (fun k : ℕ ↦ p k fun _ : Fin k ↦ y) (f (0 + y)) := fun y hy ↦ by
    have hy_lt : ‖y‖ < R := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal] at hy
      have h1 : ‖y‖ < (r₀ : ℝ) := (ENNReal.ofReal_lt_ofReal_iff (half_pos hR)).mp hy
      linarith [show (r₀ : ℝ) = R / 2 from rfl]
    rw [zero_add]
    refine (hsum y hy_lt).congr_fun fun k ↦ ?_
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, a, smul_eq_mul]; ring
  have hr₀_le : (r₀ : ENNReal) ≤ p.radius := by
    have hhs := hsum (3 * R / 4 : ℝ) (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
    have htend : Tendsto (fun k : ℕ ↦ ‖c k * (((3 * R / 4 : ℝ) : ℂ) ^ k / (k.factorial : ℂ))‖)
        atTop (𝓝 0) := by simpa [norm_zero] using hhs.summable.tendsto_atTop_zero.norm
    obtain ⟨M, hM'⟩ := htend.bddAbove_range
    have hM : ∀ k : ℕ, ‖c k * (((3 * R / 4 : ℝ) : ℂ) ^ k / (k.factorial : ℂ))‖ ≤ M :=
      fun k ↦ hM' ⟨k, rfl⟩
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
    have hgeom : Summable (fun k : ℕ ↦ M * ((2 / 3 : ℝ) ^ k)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
    refine p.le_radius_of_summable
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom)
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hterm := hM k
    simp only [a, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * R / 4)] at hterm ⊢
    rw [show (r₀ : ℝ) = (3 * R / 4) * (2 / 3) by change R / 2 = _; ring, mul_pow]
    calc ‖c k‖ / ‖(k.factorial : ℂ)‖ * ((3 * R / 4) ^ k * (2 / 3) ^ k)
        = (‖c k‖ * ((3 * R / 4) ^ k / ‖(k.factorial : ℂ)‖)) * (2 / 3) ^ k := by ring
      _ ≤ M * (2 / 3) ^ k := by gcongr
  have hfps_at : HasFPowerSeriesAt f p 0 :=
    ⟨(r₀ : ENNReal), ⟨hr₀_le, hr₀_pos, fun {y} hy ↦ hball_sum y hy⟩⟩
  have hcoeff := congrArg (fun s : FormalMultilinearSeries ℂ ℂ ℂ ↦ s.coeff n)
    (hfps_at.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps_at)
  simp only [p, FormalMultilinearSeries.coeff_ofScalars, a] at hcoeff
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp hcoeff

/-- Exact formula for the `n`-th iterated derivative at `0` of the Witt-consistent generating
function `eulerianGenFun χ q` for odd modulus `d` and `1 < ‖q‖`. -/
theorem iteratedDeriv_eulerianGenFun_zero {d : ℕ} (χ : DirichletCharacter ℂ d) (hd : Odd d)
    {q : ℂ} (hq : 1 < ‖q‖) (n : ℕ) :
    iteratedDeriv n (eulerianGenFun χ q) 0 =
      (-1 : ℂ) ^ n * q⁻¹ * (1 + q) ^ (n + 1) *
        ∑' m : ℕ, (-1 : ℂ) ^ m * χ m * (m : ℂ) ^ n / q ^ m := by
  let R : ℝ := Real.log ‖q‖ / (‖1 + q‖ + 1)
  have hR : 0 < R := div_pos (Real.log_pos hq) (by positivity)
  refine iteratedDeriv_zero_of_hasSum_taylor (f := eulerianGenFun χ q)
    (c := fun k ↦ (-1 : ℂ) ^ k * q⁻¹ * (1 + q) ^ (k + 1) *
      ∑' m : ℕ, (-1 : ℂ) ^ m * χ m * (m : ℂ) ^ k / q ^ m) hR (fun t ht ↦ ?_) n
  have hdenom : 0 < ‖1 + q‖ + 1 := by positivity
  have hnorm_lt : ‖(1 + q) * t‖ < Real.log ‖q‖ := by
    rw [norm_mul]
    have h2 : (‖1 + q‖ + 1) * ‖t‖ < Real.log ‖q‖ := by
      have := mul_lt_mul_of_pos_left ht hdenom
      rwa [mul_div_cancel₀ _ hdenom.ne'] at this
    exact (by nlinarith [norm_nonneg t] : ‖1 + q‖ * ‖t‖ ≤ (‖1 + q‖ + 1) * ‖t‖).trans_lt h2
  exact hasSum_eulerianGenFun_taylor χ hd
    ((Real.exp_lt_exp.mpr hnorm_lt).trans_eq (Real.exp_log (lt_trans zero_lt_one hq)))

/-- Exact formula for the `n`-th iterated derivative at `0` of the printed generating function
`printedEulerianGenFun χ q` for odd modulus `d` and `1 < ‖q‖`. -/
theorem iteratedDeriv_printedEulerianGenFun_zero {d : ℕ} (χ : DirichletCharacter ℂ d)
    (hd : Odd d) {q : ℂ} (hq : 1 < ‖q‖) (n : ℕ) :
    iteratedDeriv n (printedEulerianGenFun χ q) 0 =
      (-1 : ℂ) ^ n * q * (1 + q) ^ (n + 1) *
        ∑' m : ℕ, (-1 : ℂ) ^ m * χ m * (m : ℂ) ^ n / q ^ m := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hq)
  rw [show printedEulerianGenFun χ q = fun t ↦ q ^ 2 * eulerianGenFun χ q t from
      funext (printedEulerianGenFun_eq_sq_mul χ q),
    iteratedDeriv_const_mul_field, iteratedDeriv_eulerianGenFun_zero χ hd hq n]
  have hqsq : q ^ 2 * q⁻¹ = q := by field_simp [hq0]
  have hpre : ∀ a : ℂ, q ^ 2 * ((-1 : ℂ) ^ n * q⁻¹ * (1 + q) ^ (n + 1) * a) =
      (-1 : ℂ) ^ n * (q ^ 2 * q⁻¹) * (1 + q) ^ (n + 1) * a := fun a ↦ by ring
  rw [hpre, hqsq]

/-- Complex coefficient-series identity for the Witt-consistent generating function: for odd `d`,
`1 < ‖q‖`, and `0 < n ∨ 1 < d`, `((-1)^n * q / (1 + q)^(n + 1)) * (eulerianGenFun χ q)^{(n)}(0)`
equals `∑_{m ≥ 1} (-1)^m χ(m) m^n / q^m`. -/
theorem eulerianCoeff_series_eq {d : ℕ} (χ : DirichletCharacter ℂ d) (hd : Odd d)
    {q : ℂ} (hq : 1 < ‖q‖) {n : ℕ} (hn : 0 < n ∨ 1 < d) :
    ((-1 : ℂ) ^ n * q / (1 + q) ^ (n + 1)) * iteratedDeriv n (eulerianGenFun χ q) 0 =
      ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ((m + 1 : ℕ) : ℂ) ^ n / q ^ (m + 1) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hq)
  have hpow : (1 + q) ^ (n + 1) ≠ 0 := pow_ne_zero _ (one_add_ne_zero_of_one_lt_norm hq)
  rw [iteratedDeriv_eulerianGenFun_zero χ hd hq n]
  have hpre : ((-1 : ℂ) ^ n * q / (1 + q) ^ (n + 1)) *
      ((-1 : ℂ) ^ n * q⁻¹ * (1 + q) ^ (n + 1)) = 1 := by
    field_simp [hq0, hpow]; rw [sq, ← mul_pow]; norm_num
  rw [← mul_assoc, hpre, one_mul, (summable_dirichlet_eulerian_series χ hq n).tsum_eq_zero_add]
  have h0 : (-1 : ℂ) ^ 0 * χ (0 : ℕ) * ((0 : ℕ) : ℂ) ^ n / q ^ 0 = 0 := by
    rcases hn with hn_pos | hd1
    · simp [zero_pow hn_pos.ne']
    · simp [χ.map_zero' hd1.ne']
  rw [h0, zero_add]

/-- Complex coefficient-series identity for the printed generating function: for odd `d`,
`1 < ‖q‖`, and `0 < n ∨ 1 < d`,
`((-1)^n / (q * (1 + q)^(n + 1))) * (printedEulerianGenFun χ q)^{(n)}(0)` equals
`∑_{m ≥ 1} (-1)^m χ(m) m^n / q^m`. -/
theorem printedEulerianCoeff_series_eq {d : ℕ} (χ : DirichletCharacter ℂ d) (hd : Odd d)
    {q : ℂ} (hq : 1 < ‖q‖) {n : ℕ} (hn : 0 < n ∨ 1 < d) :
    ((-1 : ℂ) ^ n / (q * (1 + q) ^ (n + 1))) *
        iteratedDeriv n (printedEulerianGenFun χ q) 0 =
      ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * ((m + 1 : ℕ) : ℂ) ^ n / q ^ (m + 1) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hq)
  have hpow : (1 + q) ^ (n + 1) ≠ 0 := pow_ne_zero _ (one_add_ne_zero_of_one_lt_norm hq)
  rw [show printedEulerianGenFun χ q = fun t ↦ q ^ 2 * eulerianGenFun χ q t from
      funext (printedEulerianGenFun_eq_sq_mul χ q),
    iteratedDeriv_const_mul_field, ← eulerianCoeff_series_eq χ hd hq hn, ← mul_assoc]
  congr 1; field_simp [hq0, hpow]

end TaylorExpansion

/-! ### 5. Concrete modulo-3 evaluation and printed series counterexample -/

section GenFunCounterexample

/-- Explicit evaluation `printedEulerianGenFun (quadCharModThree ℂ) 2 0 = -4`. -/
theorem printedEulerianGenFun_modThree_two_zero :
    printedEulerianGenFun (quadCharModThree ℂ) 2 0 = -4 := by
  rw [printedEulerianGenFun_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, quadCharModThree_zero,
    quadCharModThree_one, mul_zero, Complex.exp_zero, zero_mul]
  rw [show quadCharModThree ℂ (2 : ZMod 3) = -1 from quadCharModThree_two ℂ]
  norm_num

/-- Concrete counterexample showing that for the primitive quadratic Dirichlet character modulo
`3`, `q = 2`, and `t = 0`, the printed generating function equals `-4`, whereas the series
`(1 + q) * ∑' m, (-1)^m * χ(m) * q^(-m) * exp(-m * (1 + q) * t) / q^(m - 1)` evaluates to
`-24 / 13 ≠ -4`. -/
theorem printed_eq12_counterexample :
    let χ := quadCharModThree ℂ
    χ.IsPrimitive ∧ printedEulerianGenFun χ 2 0 = -4 ∧
      (1 + (2 : ℂ)) *
          ∑' m : ℕ, (-1 : ℂ) ^ m * χ m * (2 : ℂ) ^ (-(m : ℤ)) *
            Complex.exp (-(m : ℂ) * (1 + 2) * 0) / (2 : ℂ) ^ ((m : ℤ) - 1) = -24 / 13 ∧
      printedEulerianGenFun χ 2 0 ≠
        (1 + (2 : ℂ)) *
          ∑' m : ℕ, (-1 : ℂ) ^ m * χ m * (2 : ℂ) ^ (-(m : ℤ)) *
            Complex.exp (-(m : ℂ) * (1 + 2) * 0) / (2 : ℂ) ^ ((m : ℤ) - 1) := by
  intro χ
  let sTerm : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m * χ m * (2 : ℂ) ^ (-(m : ℤ)) *
    Complex.exp (-(m : ℂ) * (1 + 2) * 0) / (2 : ℂ) ^ ((m : ℤ) - 1)
  have hprim : χ.IsPrimitive := isPrimitive_quadCharModThree (by norm_num)
  have hgen : printedEulerianGenFun χ 2 0 = -4 := printedEulerianGenFun_modThree_two_zero
  have hseries : (1 + (2 : ℂ)) * (∑' m : ℕ, sTerm m) = -24 / 13 := by
    have hs4 := hasSum_printedEulerianGenFun χ ⟨1, rfl⟩
      (by norm_num : 1 < ‖(4 : ℂ)‖)
      (by norm_num [Complex.exp_zero] : ‖Complex.exp (-(1 + (4 : ℂ)) * 0)‖ < ‖(4 : ℂ)‖)
    have h4 : printedEulerianGenFun χ 4 0 = -80 / 13 := by
      rw [printedEulerianGenFun_def, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [χ, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, quadCharModThree_zero,
        quadCharModThree_one, mul_zero, Complex.exp_zero, zero_mul]
      rw [show quadCharModThree ℂ (2 : ZMod 3) = -1 from quadCharModThree_two ℂ]
      norm_num
    rw [h4] at hs4
    have hscaled := hs4.mul_left ((3 : ℂ) / 10)
    have hterm_eq : ∀ m : ℕ, (1 + (2 : ℂ)) * sTerm m =
        (3 : ℂ) / 10 * (4 * (1 + 4) * ((-1 : ℂ) ^ m * χ m * (4 : ℂ)⁻¹ ^ m *
          Complex.exp (-(m : ℂ) * (1 + 4) * 0))) := fun m ↦ by
      dsimp only [sTerm]; simp only [mul_zero, Complex.exp_zero, mul_one]
      have hzpow : (2 : ℂ) ^ (-(m : ℤ)) / (2 : ℂ) ^ ((m : ℤ) - 1) = 2 * (4 : ℂ)⁻¹ ^ m := by
        rw [zpow_neg, zpow_natCast, zpow_sub₀ (two_ne_zero : (2 : ℂ) ≠ 0), zpow_natCast,
          zpow_one, div_div_eq_mul_div, inv_pow, show (4 : ℂ) = 2 * 2 by norm_num, mul_pow]
        field_simp [pow_ne_zero m (two_ne_zero : (2 : ℂ) ≠ 0)]
      rw [mul_div_assoc, hzpow]; ring
    rw [← tsum_mul_left, (hscaled.congr_fun hterm_eq).tsum_eq]; norm_num
  refine ⟨hprim, hgen, hseries, ?_⟩
  rw [hgen, hseries]; norm_num

end GenFunCounterexample

end Papers.arxiv_1207_1834

end
