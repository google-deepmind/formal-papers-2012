module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Serkan Araci and Mehmet Acikgoz,
"Dirichlet's type of twisted Eulerian polynomials in connection with twisted Eulerian-L-function",
arXiv:1208.0589v1, https://arxiv.org/abs/1208.0589v1 (Maejo Int. J. Sci. Technol. 2015, 9(02),
246-254, DOI: 10.14456/mijst.2015.18). Original paper copyright (c) 2012 Serkan Araci and Mehmet
Acikgoz, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.Padics.FermionicIntegral
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.Complex

import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Definitions for Dirichlet-Type Twisted Eulerian Polynomials

Core algebraic, $p$-adic, and complex-analytic definitions for *Dirichlet's type of twisted
Eulerian polynomials in connection with twisted Eulerian-$\mathcal{L}$-function* by Serkan Araci
and Mehmet Acikgoz (`arXiv:1208.0589v1`):

* **Prime-power roots of unity** (`PadicInt.cyclicPrimePowRoots`, `PadicInt.primePowRoots`):
  $C_{p^n} = \{\zeta \mid \zeta^{p^n} = 1\}$ and $\mathcal{T}_p = \bigcup_{n \ge 0} C_{p^n}$,
  multiplicative closure, odd-prime sign exclusion, ultrametric bounds $\lVert \zeta \rVert = 1$
  and $\lVert \zeta - 1 \rVert < 1$ over $\mathbb{Q}_p$, local constancy of $x \mapsto \zeta^x$
  (`PadicInt.padicQPow`) on $\mathbb{Z}_p$, ultrametric and archimedean denominator nonvanishing,
  and nontrivial roots in $\mathbb{C}$ and $\mathbb{C}_p$.
* **Dirichlet-type twisted Eulerian generating series and polynomials**
  (`DirichletCharacter.twistedEulerianGenSeries`, `DirichletCharacter.twistedEulerian`,
  `DirichletCharacter.dirichletEulerian`, `DirichletCharacter.twistedEulerianGenFun`):
  the formal exponential generating series in $K\llbracket X \rrbracket$, polynomial values
  $\mathcal{A}_{n,\chi,\zeta}(x)$, base-change functoriality, untwisted specialization at
  $\zeta = 1$, and the complex analytic generating function $\mathcal{G}_{q,\zeta}(t \mid \chi)$
  with its convergent Taylor series and iterated derivatives at $t = 0$.
* **Twisted Euler numbers and polynomials** (`Polynomial.twistedEulerNumberSeries`,
  `Polynomial.twistedEulerNumber`, `Polynomial.twistedEulerPoly`):
  the formal generating series $\frac{2}{\zeta \exp(X) + 1}$, twisted Euler numbers $E_{n,\zeta}$,
  twisted Euler polynomials $E_{n,\zeta}(X) \in K[X]$, odd-$d$ rational-exponential factorization,
  Appell and difference recurrences, and specialization at $\zeta = 1$ to `Polynomial.euler`.

## Main declarations

* `PadicInt.cyclicPrimePowRoots`, `PadicInt.primePowRoots`,
  `PadicInt.norm_sub_one_lt_one_of_mem_primePowRoots`,
  `PadicInt.isLocallyConstant_padicQPow_of_mem_primePowRoots`,
  `PadicInt.norm_pow_add_pow_eq_one_of_mem_primePowRoots`,
  `PadicInt.exists_mem_primePowRoots_padicComplex_ne_one`
* `DirichletCharacter.twistedEulerianGenSeries`, `DirichletCharacter.twistedEulerian`,
  `DirichletCharacter.dirichletEulerian`, `DirichletCharacter.twistedEulerianGenFun`,
  `DirichletCharacter.iteratedDeriv_twistedEulerianGenFun_zero`,
  `DirichletCharacter.exists_pos_hasSum_twistedEulerianGenFun`,
  `DirichletCharacter.quadraticCharModThree`
* `Polynomial.twistedEulerNumberSeries`, `Polynomial.twistedEulerNumber`,
  `Polynomial.twistedEulerPoly`, `Polynomial.twistedEulerNumberSeries_eq_of_odd`,
  `Polynomial.twistedEulerPoly_eval_add_one`, `Polynomial.twistedEulerPoly_recurrence`,
  `Polynomial.twistedEulerPoly_one`

## Source correspondence

References to `main.tex` (`arXiv:1208.0589v1`):
* Section 1, Equation `\label{equation 27}` (Eq. 9): `DirichletCharacter.dirichletEulerian`,
  `DirichletCharacter.dirichletEulerian_def`, `DirichletCharacter.twistedEulerianGenSeries_one`,
  `DirichletCharacter.dirichletEulerian_neg_eq_factorial_mul_coeff`.
* Section 2, lines 344–352 ($C_{p^n}$ and $\mathcal{T}_p$, local constancy, and nonvanishing):
  `PadicInt.cyclicPrimePowRoots`, `PadicInt.cyclicPrimePowRoots_def`,
  `PadicInt.mem_cyclicPrimePowRoots_iff`, `PadicInt.one_mem_cyclicPrimePowRoots`,
  `PadicInt.cyclicPrimePowRoots_mono`, `PadicInt.primePowRoots`, `PadicInt.primePowRoots_def`,
  `PadicInt.mem_primePowRoots_iff`, `PadicInt.subset_primePowRoots`,
  `PadicInt.one_mem_primePowRoots`, `PadicInt.mul_mem_primePowRoots`,
  `PadicInt.pow_mem_primePowRoots`, `PadicInt.inv_mem_primePowRoots`,
  `PadicInt.zpow_mem_primePowRoots`, `PadicInt.ne_zero_of_mem_primePowRoots`,
  `PadicInt.neg_one_not_mem_primePowRoots`, `PadicInt.add_one_ne_zero_of_mem_primePowRoots`,
  `PadicInt.norm_eq_one_of_mem_primePowRoots`, `PadicInt.norm_sub_one_lt_one_of_mem_primePowRoots`,
  `PadicInt.padicQPow_eq_of_toZModPow_eq`,
  `PadicInt.isLocallyConstant_padicQPow_of_mem_primePowRoots`,
  `PadicInt.norm_pow_add_pow_eq_one_of_mem_primePowRoots`,
  `PadicInt.pow_add_pow_ne_zero_of_mem_primePowRoots`,
  `PadicInt.norm_eq_one_of_mem_primePowRoots_complex`,
  `PadicInt.exp_two_pi_I_div_pow_mem_primePowRoots`, `PadicInt.exp_two_pi_I_div_prime_ne_one`,
  `PadicInt.one_add_ne_zero_of_one_lt_norm`, `PadicInt.pow_add_pow_ne_zero_of_one_lt_norm`,
  `PadicInt.exists_mem_primePowRoots_padicComplex_ne_one`.
* Section 2, lines 353–354 (primitive odd-conductor Dirichlet character $\chi_3$ modulo $3$),
  Definition 1 (lines 388–397), and Corollary 2.1 (lines 403–416):
  `DirichletCharacter.quadraticCharModThree`, `DirichletCharacter.quadraticCharModThree_apply`,
  `DirichletCharacter.isPrimitive_quadraticCharModThree`,
  `DirichletCharacter.conductor_quadraticCharModThree`,
  `DirichletCharacter.twistedEulerianGenSeries`, `DirichletCharacter.twistedEulerianGenSeries_def`,
  `DirichletCharacter.twistedEulerian`, `DirichletCharacter.twistedEulerian_def`,
  `DirichletCharacter.twistedEulerian_neg_eq_factorial_mul_coeff`,
  `DirichletCharacter.coeff_twistedEulerianGenSeries`,
  `DirichletCharacter.twistedEulerianGenSeries_mul_denom`,
  `DirichletCharacter.map_twistedEulerianGenSeries`, `DirichletCharacter.map_twistedEulerian`,
  `DirichletCharacter.twistedEulerian_zero_neg`, `DirichletCharacter.twistedEulerianGenFun`,
  `DirichletCharacter.twistedEulerianGenFun_def`,
  `DirichletCharacter.analyticAt_twistedEulerianGenFun`,
  `DirichletCharacter.analyticAt_zero_twistedEulerianGenFun`,
  `DirichletCharacter.iteratedDeriv_twistedEulerianGenFun_zero`,
  `DirichletCharacter.exists_pos_hasSum_twistedEulerianGenFun`.
* Section 2, Equations `\label{equation 21}`–`\label{equation 22}` (lines 575–592):
  `Polynomial.twistedEulerNumberSeries`, `Polynomial.twistedEulerNumberSeries_def`,
  `Polynomial.twistedEulerNumber`, `Polynomial.twistedEulerNumber_def`,
  `Polynomial.twistedEulerPoly`, `Polynomial.twistedEulerPoly_def`,
  `Polynomial.coeff_twistedEulerNumberSeries`, `Polynomial.eval_twistedEulerPoly`,
  `Polynomial.eval_zero_twistedEulerPoly`, `Polynomial.map_twistedEulerNumberSeries`,
  `Polynomial.map_twistedEulerNumber`, `Polynomial.map_twistedEulerPoly`,
  `Polynomial.mk_eval_twistedEulerPoly_div_factorial`,
  `Polynomial.twistedEulerNumberSeries_mul_denom`, `Polynomial.twistedEulerNumberSeries_eq_of_odd`,
  `Polynomial.twistedEulerPoly_eval_add`, `Polynomial.twistedEulerPoly_eval_add_one`,
  `Polynomial.twistedEulerPoly_recurrence`, `Polynomial.twistedEulerNumber_one`,
  `Polynomial.twistedEulerPoly_one`.
-/

@[expose] public section

open scoped Topology PowerSeries Polynomial NNReal ENNReal

namespace Papers.arxiv_1208_0589

/-! ### 1. Prime-power roots of unity $C_{p^n}$ and $\mathcal{T}_p$ -/

namespace PadicInt

open _root_.PadicInt

section Algebraic

/-- The set $C_{p^n} = \{\zeta \in M \mid \zeta^{p^n} = 1\}$ of $p^n$-th roots of unity in $M$. -/
def cyclicPrimePowRoots (p : ℕ) (M : Type*) [Monoid M] (n : ℕ) : Set M :=
  {ζ : M | ζ ^ (p ^ n) = 1}

/-- Definitional unfolding of `PadicInt.cyclicPrimePowRoots`. -/
theorem cyclicPrimePowRoots_def (p : ℕ) (M : Type*) [Monoid M] (n : ℕ) :
    cyclicPrimePowRoots p M n = {ζ : M | ζ ^ (p ^ n) = 1} := rfl

/-- Membership in $C_{p^n}$ is equivalent to $\zeta^{p^n} = 1$. -/
@[simp, grind =]
theorem mem_cyclicPrimePowRoots_iff {p : ℕ} {M : Type*} [Monoid M] {n : ℕ} {ζ : M} :
    ζ ∈ cyclicPrimePowRoots p M n ↔ ζ ^ (p ^ n) = 1 := Iff.rfl

/-- The identity element belongs to `cyclicPrimePowRoots p M n` for every $n$. -/
theorem one_mem_cyclicPrimePowRoots (p : ℕ) (M : Type*) [Monoid M] (n : ℕ) :
    (1 : M) ∈ cyclicPrimePowRoots p M n := one_pow _

/-- Monotonicity of $C_{p^n}$ in $n$: if $m \le n$, then $C_{p^m} \subseteq C_{p^n}$. -/
theorem cyclicPrimePowRoots_mono {p : ℕ} {M : Type*} [Monoid M] {m n : ℕ} (h : m ≤ n) :
    cyclicPrimePowRoots p M m ⊆ cyclicPrimePowRoots p M n := fun _ hζ ↦ by
  obtain ⟨k, hk⟩ := pow_dvd_pow p h
  rw [mem_cyclicPrimePowRoots_iff, hk, pow_mul, mem_cyclicPrimePowRoots_iff.mp hζ, one_pow]

/-- The union $\mathcal{T}_p = \bigcup_{n \ge 0} C_{p^n}$ of all $p$-power roots of unity in $M$. -/
def primePowRoots (p : ℕ) (M : Type*) [Monoid M] : Set M :=
  ⋃ n : ℕ, cyclicPrimePowRoots p M n

/-- Definitional unfolding of `PadicInt.primePowRoots`. -/
theorem primePowRoots_def (p : ℕ) (M : Type*) [Monoid M] :
    primePowRoots p M = ⋃ n : ℕ, cyclicPrimePowRoots p M n := rfl

/-- Membership in $\mathcal{T}_p$ is equivalent to $\zeta^{p^n} = 1$ for some $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem mem_primePowRoots_iff {p : ℕ} {M : Type*} [Monoid M] {ζ : M} :
    ζ ∈ primePowRoots p M ↔ ∃ n : ℕ, ζ ^ (p ^ n) = 1 := by simp [primePowRoots]

/-- Every finite layer $C_{p^n}$ is contained in $\mathcal{T}_p$. -/
theorem subset_primePowRoots (p : ℕ) (M : Type*) [Monoid M] (n : ℕ) :
    cyclicPrimePowRoots p M n ⊆ primePowRoots p M := Set.subset_iUnion _ n

/-- The identity element belongs to `primePowRoots p M`. -/
theorem one_mem_primePowRoots (p : ℕ) (M : Type*) [Monoid M] :
    (1 : M) ∈ primePowRoots p M := mem_primePowRoots_iff.mpr ⟨0, one_pow _⟩

/-- In a commutative monoid, `primePowRoots p M` is closed under multiplication. -/
theorem mul_mem_primePowRoots {p : ℕ} {M : Type*} [CommMonoid M] {ζ η : M}
    (hζ : ζ ∈ primePowRoots p M) (hη : η ∈ primePowRoots p M) : ζ * η ∈ primePowRoots p M := by
  obtain ⟨m, hm⟩ := mem_primePowRoots_iff.mp hζ; obtain ⟨n, hn⟩ := mem_primePowRoots_iff.mp hη
  refine mem_primePowRoots_iff.mpr ⟨max m n, ?_⟩
  rw [mul_pow, mem_cyclicPrimePowRoots_iff.mp (cyclicPrimePowRoots_mono (le_max_left m n) hm),
    mem_cyclicPrimePowRoots_iff.mp (cyclicPrimePowRoots_mono (le_max_right m n) hn), mul_one]

/-- `primePowRoots p M` is closed under natural-number powers. -/
theorem pow_mem_primePowRoots {p : ℕ} {M : Type*} [Monoid M] {ζ : M}
    (hζ : ζ ∈ primePowRoots p M) (k : ℕ) : ζ ^ k ∈ primePowRoots p M := by
  obtain ⟨n, hn⟩ := mem_primePowRoots_iff.mp hζ
  exact mem_primePowRoots_iff.mpr ⟨n, by rw [← pow_mul, mul_comm, pow_mul, hn, one_pow]⟩

/-- In a division monoid, `primePowRoots p G` is closed under inversion. -/
theorem inv_mem_primePowRoots {p : ℕ} {G : Type*} [DivisionMonoid G] {ζ : G}
    (hζ : ζ ∈ primePowRoots p G) : ζ⁻¹ ∈ primePowRoots p G := by
  obtain ⟨n, hn⟩ := mem_primePowRoots_iff.mp hζ
  exact mem_primePowRoots_iff.mpr ⟨n, by rw [inv_pow, hn, inv_one]⟩

/-- In a division monoid, `primePowRoots p G` is closed under integer powers. -/
theorem zpow_mem_primePowRoots {p : ℕ} {G : Type*} [DivisionMonoid G] {ζ : G}
    (hζ : ζ ∈ primePowRoots p G) (k : ℤ) : ζ ^ k ∈ primePowRoots p G := by
  cases k with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using pow_mem_primePowRoots hζ m
  | negSucc m => rw [zpow_negSucc]; exact inv_mem_primePowRoots (pow_mem_primePowRoots hζ (m + 1))

/-- For nonzero $p$, every element of `primePowRoots p M` in a nontrivial monoid with zero is
nonzero. -/
theorem ne_zero_of_mem_primePowRoots {p : ℕ} [NeZero p] {M : Type*} [MonoidWithZero M]
    [Nontrivial M] {ζ : M} (hζ : ζ ∈ primePowRoots p M) : ζ ≠ 0 := by
  rintro rfl; obtain ⟨n, hn⟩ := mem_primePowRoots_iff.mp hζ
  rw [zero_pow (pow_ne_zero n (NeZero.ne p))] at hn; exact zero_ne_one hn

/-- For an odd prime $p$, $-1$ is not a $p$-power root of unity in any characteristic-zero ring. -/
theorem neg_one_not_mem_primePowRoots {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [Ring R] [CharZero R] : (-1 : R) ∉ primePowRoots p R := fun h ↦ by
  obtain ⟨n, hn⟩ := mem_primePowRoots_iff.mp h
  rw [((hp.out.odd_of_ne_two hp2).pow (n := n)).neg_one_pow] at hn
  exact two_ne_zero (by rw [← one_add_one_eq_two]; nth_rw 1 [← hn]; exact neg_add_cancel 1 :
    (2 : R) = 0)

/-- For an odd prime $p$ and $\zeta \in \mathcal{T}_p$ in a characteristic-zero ring,
$\zeta + 1 \ne 0$. -/
theorem add_one_ne_zero_of_mem_primePowRoots {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [Ring R] [CharZero R] {ζ : R} (hζ : ζ ∈ primePowRoots p R) : ζ + 1 ≠ 0 := fun h ↦
  neg_one_not_mem_primePowRoots hp2 (eq_neg_of_add_eq_zero_left h ▸ hζ)

end Algebraic

section NormedField

/-- In any normed field, every $p$-power root of unity for a prime $p$ has norm $1$. -/
theorem norm_eq_one_of_mem_primePowRoots {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K]
    {ζ : K} (hζ : ζ ∈ primePowRoots p K) : ‖ζ‖ = 1 := by
  obtain ⟨n, hn⟩ := mem_primePowRoots_iff.mp hζ
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (pow_ne_zero n hp.out.ne_zero)).mp
    (by rw [← norm_pow, hn, norm_one])

/-- If $\lVert q \rVert > 1$ in a normed field, then $1 + q \ne 0$. -/
theorem one_add_ne_zero_of_one_lt_norm {K : Type*} [NormedField K] {q : K} (hq : 1 < ‖q‖) :
    1 + q ≠ 0 := fun h ↦ by
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hq; exact lt_irrefl 1 hq

/-- If $\lVert q \rVert > 1$, $d \ge 1$, and $\zeta \in \mathcal{T}_p$ in a normed field, then
$\zeta^d + q^d \ne 0$. -/
theorem pow_add_pow_ne_zero_of_one_lt_norm {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    {q ζ : K} (hq : 1 < ‖q‖) {d : ℕ} (hd : 1 ≤ d) (hζ : ζ ∈ primePowRoots p K) :
    ζ ^ d + q ^ d ≠ 0 := fun h ↦ by
  have hnorm : ‖q‖ ^ d = 1 := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_right h, norm_neg, norm_pow,
      norm_eq_one_of_mem_primePowRoots hζ, one_pow]
  linarith [one_lt_pow₀ hq (by omega : d ≠ 0)]

end NormedField

section UltrametricPadic

variable {p : ℕ} [hp : Fact p.Prime]

private lemma norm_pow_prime_sub_one_eq_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] {v : K} (hv : ‖v - 1‖ = 1) : ‖v ^ p - 1‖ = 1 := by
  set δ : K := v - 1; have hp_eq : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.pos
  have hexp : v ^ p - 1 =
      δ ^ p + ∑ k ∈ Finset.range (p - 1), (p.choose (k + 1) : K) * δ ^ (k + 1) := by
    have hpow : v ^ p = ∑ k ∈ Finset.range ((p - 1) + 2), (p.choose k : K) * δ ^ k := by
      rw [← sub_add_cancel v 1, add_pow, show p + 1 = (p - 1) + 2 by omega]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm]
    rw [hpow, Finset.sum_range_succ, Finset.sum_range_succ', hp_eq]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero]; ring
  have hδp : ‖δ ^ p‖ = 1 := by rw [norm_pow, hv, one_pow]
  have hsum_lt : ‖∑ k ∈ Finset.range (p - 1), (p.choose (k + 1) : K) * δ ^ (k + 1)‖ < 1 := by
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (inv_nonneg.mpr (Nat.cast_nonneg p)) fun k hk ↦ ?_).trans_lt
      (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
    obtain ⟨m, hm⟩ := Nat.Prime.dvd_choose_self hp.out (Nat.succ_ne_zero k)
      (by have := Finset.mem_range.mp hk; omega)
    rw [norm_mul, norm_pow, hv, one_pow, mul_one, hm, Nat.cast_mul, norm_mul,
      TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_p]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one K m)
  rw [hexp, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hδp ▸ hsum_lt.ne'), hδp,
    max_eq_left hsum_lt.le]

/-- Every $p$-power root of unity in an ultrametric normed field extension $K / \mathbb{Q}_p$ lies
in the open unit ball $\lVert \zeta - 1 \rVert < 1$ around $1$. -/
theorem norm_sub_one_lt_one_of_mem_primePowRoots {K : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] {ζ : K} (hζ : ζ ∈ primePowRoots p K) : ‖ζ - 1‖ < 1 := by
  have hle : ‖ζ - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max ζ (-1)).trans_eq
      (by rw [norm_eq_one_of_mem_primePowRoots hζ, norm_neg, norm_one, max_self])
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · obtain ⟨n, hn⟩ := mem_primePowRoots_iff.mp hζ
    have hind : ∀ k : ℕ, ‖ζ ^ (p ^ k) - 1‖ = 1 := fun k ↦ by
      induction k with
      | zero => simpa only [pow_zero, pow_one] using heq
      | succ k ih => rw [pow_succ, pow_mul]; exact norm_pow_prime_sub_one_eq_one ih
    have h1 := hind n; rw [hn, sub_self, norm_zero] at h1; exact absurd h1 zero_ne_one

/-- If $\zeta^{p^n} = 1$, then `padicQPow p ζ hζ'` factors through truncation modulo $p^n$. -/
theorem padicQPow_eq_of_toZModPow_eq {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    [CompleteSpace K] {ζ : K} (hζ' : ‖ζ - 1‖ < 1) {n : ℕ} (hζn : ζ ^ (p ^ n) = 1)
    {x y : ℤ_[p]} (hxy : PadicInt.toZModPow n x = PadicInt.toZModPow n y) :
    padicQPow p ζ hζ' x = padicQPow p ζ hζ' y := by
  obtain ⟨z, hz⟩ := (PadicInt.toZModPow_eq_iff_dvd_sub n).mp hxy.symm
  have hx : x = y + (((p ^ n : ℕ) : ℤ) : ℤ_[p]) * z := by
    rw [Int.cast_natCast, Nat.cast_pow]; linear_combination hz
  have hm : ‖ζ ^ ((p ^ n : ℕ) : ℤ) - 1‖ < 1 := by
    rw [zpow_natCast, hζn, sub_self, norm_zero]; exact zero_lt_one
  have hunit : ∀ {u : K} (hu : ‖u - 1‖ < 1), u = 1 → padicQPow p u hu z = 1 := by
    rintro _ hu rfl; exact padicQPow_one_left z
  rw [hx, padicQPow_add, ← padicQPow_zpow_left hζ' (p ^ n : ℕ) (hm := hm) z,
    hunit hm (by rw [zpow_natCast, hζn]), mul_one]

/-- For every $\zeta \in \mathcal{T}_p$ in a complete ultrametric normed field extension
$K / \mathbb{Q}_p$, the twist character $x \mapsto \zeta^x$ on $\mathbb{Z}_p$ is locally
constant. -/
theorem isLocallyConstant_padicQPow_of_mem_primePowRoots {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {ζ : K}
    (hζ : ζ ∈ primePowRoots p K) :
    IsLocallyConstant (padicQPow p ζ (norm_sub_one_lt_one_of_mem_primePowRoots hζ)) := by
  obtain ⟨n, hζn⟩ := mem_primePowRoots_iff.mp hζ
  exact (IsLocallyConstant.iff_exists_open _).mpr fun x ↦
    ⟨PadicInt.toZModPow n ⁻¹' {PadicInt.toZModPow n x},
      (PadicInt.continuous_toZModPow n).isOpen_preimage _ (isOpen_discrete _), rfl, fun _ hy ↦
        padicQPow_eq_of_toZModPow_eq (norm_sub_one_lt_one_of_mem_primePowRoots hζ) hζn hy⟩

/-- For an odd prime $p$, $\lVert q - 1 \rVert < 1$, $\zeta \in \mathcal{T}_p$, and
$d \in \mathbb{N}$ in an ultrametric normed extension $K / \mathbb{Q}_p$,
$\lVert \zeta^d + q^d \rVert = 1$. -/
theorem norm_pow_add_pow_eq_one_of_mem_primePowRoots (hp2 : p ≠ 2) {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {q ζ : K} (hq : ‖q - 1‖ < 1)
    (hζ : ζ ∈ primePowRoots p K) (d : ℕ) : ‖ζ ^ d + q ^ d‖ = 1 := by
  have hζd : ‖ζ ^ d - 1‖ < 1 :=
    norm_sub_one_lt_one_of_mem_primePowRoots (pow_mem_primePowRoots hζ d)
  have hqd : ‖q ^ d - 1‖ < 1 := by simpa only [zpow_natCast] using norm_zpow_sub_one_lt_one hq d
  have hlt : ‖(ζ ^ d - 1) + (q ^ d - 1)‖ < ‖(2 : K)‖ :=
    ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hζd hqd)).trans_eq
      (norm_two_eq_one_of_ne_two hp2).symm
  rw [show ζ ^ d + q ^ d = (2 : K) + ((ζ ^ d - 1) + (q ^ d - 1)) by ring,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le,
    norm_two_eq_one_of_ne_two hp2]

/-- For an odd prime $p$, $\lVert q - 1 \rVert < 1$, $\zeta \in \mathcal{T}_p$, and
$d \in \mathbb{N}$ in an ultrametric normed extension $K / \mathbb{Q}_p$, $\zeta^d + q^d \ne 0$. -/
theorem pow_add_pow_ne_zero_of_mem_primePowRoots (hp2 : p ≠ 2) {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {q ζ : K} (hq : ‖q - 1‖ < 1)
    (hζ : ζ ∈ primePowRoots p K) (d : ℕ) : ζ ^ d + q ^ d ≠ 0 :=
  norm_ne_zero_iff.mp
    (by rw [norm_pow_add_pow_eq_one_of_mem_primePowRoots hp2 hq hζ d]; exact one_ne_zero)

end UltrametricPadic

section ComplexAndPadicComplex

/-- Every complex $p$-power root of unity has modulus $1$. -/
theorem norm_eq_one_of_mem_primePowRoots_complex {p : ℕ} [Fact p.Prime] {ζ : ℂ}
    (hζ : ζ ∈ primePowRoots p ℂ) : ‖ζ‖ = 1 := norm_eq_one_of_mem_primePowRoots hζ

/-- For every prime $p$ and $k \in \mathbb{N}$,
$\exp(2\pi i / p^k) \in \mathcal{T}_p(\mathbb{C})$. -/
theorem exp_two_pi_I_div_pow_mem_primePowRoots (p k : ℕ) [hp : Fact p.Prime] :
    Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) ^ k) ∈ primePowRoots p ℂ :=
  mem_primePowRoots_iff.mpr ⟨k, by
    rw [← Complex.exp_nat_mul, Nat.cast_pow,
      mul_div_cancel₀ _ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)),
      Complex.exp_two_pi_mul_I]⟩

/-- For every prime $p$, the primitive complex $p$-th root $\exp(2\pi i / p)$ differs from $1$. -/
theorem exp_two_pi_I_div_prime_ne_one (p : ℕ) [hp : Fact p.Prime] :
    Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ≠ 1 := fun h ↦ by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hmul : (2 : ℂ) * Real.pi * Complex.I * 1 =
      (2 : ℂ) * Real.pi * Complex.I * ((n : ℂ) * (p : ℂ)) := by
    linear_combination (div_eq_iff (Nat.cast_ne_zero.mpr hp.out.ne_zero)).mp hn
  have hcast : ((1 : ℤ) : ℂ) = ((n * (p : ℤ) : ℤ) : ℂ) := by
    push_cast; exact mul_left_cancel₀ h2pi hmul
  have hdvd : (p : ℤ) ∣ 1 := ⟨n, by linarith [Int.cast_injective hcast]⟩
  exact absurd (show p ≤ 1 by exact_mod_cast Int.le_of_dvd one_pos hdvd)
    (not_le_of_gt hp.out.one_lt)

/-- For every prime $p$, $\mathbb{C}_p$ contains a nontrivial $p$-th root of unity in
$\mathcal{T}_p(\mathbb{C}_p)$. -/
theorem exists_mem_primePowRoots_padicComplex_ne_one (p : ℕ) [hp : Fact p.Prime] :
    ∃ ζ ∈ primePowRoots p ℂ_[p], ζ ^ p = 1 ∧ ζ ≠ 1 := by
  let P : ℂ_[p][X] := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hcoeff1 : P.coeff 1 = 1 := by
    change Polynomial.lcoeff ℂ_[p] 1 P = 1
    simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hp.out.one_lt)]
  have hdeg : P.degree ≠ 0 := fun h0 ↦ by
    have hnat : P.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    exact one_ne_zero (hcoeff1.symm.trans (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)))
  obtain ⟨ζ, hζroot⟩ := IsAlgClosed.exists_root P hdeg
  have hqInt : QAnalogue.qInt ζ p = 0 := by
    rw [QAnalogue.qInt_def]
    simpa [P, Polynomial.IsRoot.def, Polynomial.eval_finsetSum] using hζroot
  have hζp : ζ ^ p = 1 := sub_eq_zero.mp <| by
    rw [← QAnalogue.qInt_mul_sub_one ζ p, hqInt, zero_mul]
  have hζ1 : ζ ≠ 1 := by
    rintro rfl; rw [QAnalogue.qInt_one_left] at hqInt
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero hqInt
  exact ⟨ζ, mem_primePowRoots_iff.mpr ⟨1, by simpa only [pow_one] using hζp⟩, hζp, hζ1⟩

end ComplexAndPadicComplex

end PadicInt

/-! ### 2. Dirichlet-type twisted Eulerian generating series, function, and polynomials -/

section PowerSeriesFieldHelpers

private lemma constantCoeff_map_eq {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (g : R⟦X⟧) : PowerSeries.constantCoeff (PowerSeries.map f g) =
      f (PowerSeries.constantCoeff g) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff]

private lemma constantCoeff_rescale_eq {R : Type*} [CommSemiring R] (a : R) (g : R⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.rescale a g) = PowerSeries.constantCoeff g := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

private lemma map_inv_powerSeries {K L : Type*} [Field K] [Field L] (f : K →+* L) (g : K⟦X⟧) :
    PowerSeries.map f g⁻¹ = (PowerSeries.map f g)⁻¹ := by
  by_cases h0 : PowerSeries.constantCoeff g = 0
  · have h0' : PowerSeries.constantCoeff (PowerSeries.map f g) = 0 := by
      rw [constantCoeff_map_eq, h0, map_zero]
    rw [PowerSeries.inv_eq_zero.mpr h0, PowerSeries.inv_eq_zero.mpr h0', map_zero]
  · have h0' : PowerSeries.constantCoeff (PowerSeries.map f g) ≠ 0 := by
      rw [constantCoeff_map_eq]; exact (map_ne_zero f).mpr h0
    exact (PowerSeries.eq_inv_iff_mul_eq_one h0').mpr
      (by rw [← map_mul, PowerSeries.inv_mul_cancel g h0, map_one])

private lemma map_rescale_powerSeries {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (a : R) (g : R⟦X⟧) :
    PowerSeries.map f (PowerSeries.rescale a g) =
      PowerSeries.rescale (f a) (PowerSeries.map f g) := by
  ext n; simp [PowerSeries.coeff_rescale]

end PowerSeriesFieldHelpers

namespace DirichletCharacter

open _root_.DirichletCharacter

section FormalSeries

/-- Formal exponential generating power series $\mathcal{G}_{q,\zeta}(X \mid \chi) \in
K\llbracket X \rrbracket$ of the Dirichlet-type twisted Eulerian polynomials. -/
noncomputable def twistedEulerianGenSeries {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (q ζ : K) (χ : DirichletCharacter K d) : K⟦X⟧ :=
  PowerSeries.C (QAnalogue.qInt q 2) *
    ∑ l ∈ Finset.range d,
      PowerSeries.C ((-1 : K) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l) *
        PowerSeries.rescale (-(l : K) * (1 + q)) (PowerSeries.exp K) *
        (PowerSeries.C (ζ ^ d) *
          PowerSeries.rescale (-(d : K) * (1 + q)) (PowerSeries.exp K) +
          PowerSeries.C (q ^ d))⁻¹

/-- Definitional unfolding of `DirichletCharacter.twistedEulerianGenSeries`. -/
theorem twistedEulerianGenSeries_def {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (q ζ : K) (χ : DirichletCharacter K d) :
    twistedEulerianGenSeries q ζ χ =
      PowerSeries.C (QAnalogue.qInt q 2) *
        ∑ l ∈ Finset.range d,
          PowerSeries.C ((-1 : K) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l) *
            PowerSeries.rescale (-(l : K) * (1 + q)) (PowerSeries.exp K) *
            (PowerSeries.C (ζ ^ d) *
              PowerSeries.rescale (-(d : K) * (1 + q)) (PowerSeries.exp K) +
              PowerSeries.C (q ^ d))⁻¹ := rfl

/-- The $n$-th Dirichlet-type twisted Eulerian polynomial value $\mathcal{A}_{n,\chi,\zeta}(x)$
over a characteristic-zero field $K$. -/
noncomputable def twistedEulerian {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (χ : DirichletCharacter K d) (n : ℕ) (ζ x : K) : K :=
  (n.factorial : K) * PowerSeries.coeff n (twistedEulerianGenSeries (-x) ζ χ)

/-- Definitional unfolding of `DirichletCharacter.twistedEulerian`. -/
theorem twistedEulerian_def {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (χ : DirichletCharacter K d) (n : ℕ) (ζ x : K) :
    twistedEulerian χ n ζ x =
      (n.factorial : K) * PowerSeries.coeff n (twistedEulerianGenSeries (-x) ζ χ) := rfl

/-- Coefficient extraction formula for $\mathcal{A}_{n,\chi,\zeta}(-q)$ from
`twistedEulerianGenSeries q ζ χ`. -/
theorem twistedEulerian_neg_eq_factorial_mul_coeff {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (χ : DirichletCharacter K d) (n : ℕ) (ζ q : K) :
    twistedEulerian χ n ζ (-q) =
      (n.factorial : K) * PowerSeries.coeff n (twistedEulerianGenSeries q ζ χ) := by
  rw [twistedEulerian_def, neg_neg]

/-- The $n$-th coefficient of `twistedEulerianGenSeries q ζ χ` equals
$\mathcal{A}_{n,\chi,\zeta}(-q) / n!$. -/
@[simp, grind =]
theorem coeff_twistedEulerianGenSeries {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (q ζ : K) (χ : DirichletCharacter K d) (n : ℕ) :
    PowerSeries.coeff n (twistedEulerianGenSeries q ζ χ) =
      twistedEulerian χ n ζ (-q) / (n.factorial : K) := by
  rw [twistedEulerian_neg_eq_factorial_mul_coeff,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- The untwisted Dirichlet-type Eulerian polynomial value
$\mathcal{A}_{n,\chi}(x) = \mathcal{A}_{n,\chi,1}(x)$ at $\zeta = 1$. -/
noncomputable def dirichletEulerian {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (χ : DirichletCharacter K d) (n : ℕ) (x : K) : K := twistedEulerian χ n 1 x

/-- Definitional unfolding of `DirichletCharacter.dirichletEulerian`. -/
theorem dirichletEulerian_def {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (χ : DirichletCharacter K d) (n : ℕ) (x : K) :
    dirichletEulerian χ n x = twistedEulerian χ n 1 x := rfl

/-- Untwisted specialization of `twistedEulerianGenSeries` at $\zeta = 1$. -/
theorem twistedEulerianGenSeries_one {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (q : K) (χ : DirichletCharacter K d) :
    twistedEulerianGenSeries q 1 χ =
      PowerSeries.C (QAnalogue.qInt q 2) *
        ∑ l ∈ Finset.range d,
          PowerSeries.C ((-1 : K) ^ l * q ^ (d - l + 1) * χ l) *
            PowerSeries.rescale (-(l : K) * (1 + q)) (PowerSeries.exp K) *
            (PowerSeries.rescale (-(d : K) * (1 + q)) (PowerSeries.exp K) +
              PowerSeries.C (q ^ d))⁻¹ := by
  rw [twistedEulerianGenSeries_def]; simp only [one_pow, mul_one, map_one, one_mul]

/-- Coefficient formula for the untwisted generating series at $\zeta = 1$. -/
theorem dirichletEulerian_neg_eq_factorial_mul_coeff {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (χ : DirichletCharacter K d) (n : ℕ) (q : K) :
    dirichletEulerian χ n (-q) =
      (n.factorial : K) * PowerSeries.coeff n (twistedEulerianGenSeries q 1 χ) :=
  twistedEulerian_neg_eq_factorial_mul_coeff χ n 1 q

/-- Rational-exponential clearing identity for `twistedEulerianGenSeries` in
$K\llbracket X \rrbracket$ when $\zeta^d + q^d \ne 0$. -/
theorem twistedEulerianGenSeries_mul_denom {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {q ζ : K} (χ : DirichletCharacter K d) (hden : ζ ^ d + q ^ d ≠ 0) :
    twistedEulerianGenSeries q ζ χ *
        (PowerSeries.C (ζ ^ d) *
          PowerSeries.rescale (-(d : K) * (1 + q)) (PowerSeries.exp K) +
          PowerSeries.C (q ^ d)) =
      PowerSeries.C (QAnalogue.qInt q 2) *
        ∑ l ∈ Finset.range d,
          PowerSeries.C ((-1 : K) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l) *
            PowerSeries.rescale (-(l : K) * (1 + q)) (PowerSeries.exp K) := by
  set D : K⟦X⟧ := PowerSeries.C (ζ ^ d) *
    PowerSeries.rescale (-(d : K) * (1 + q)) (PowerSeries.exp K) + PowerSeries.C (q ^ d)
  have hD : PowerSeries.constantCoeff D ≠ 0 := by
    simpa [D, constantCoeff_rescale_eq] using hden
  rw [twistedEulerianGenSeries_def, mul_assoc, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by
    rw [mul_assoc, PowerSeries.inv_mul_cancel D hD, mul_one])

/-- Base-change functoriality of `twistedEulerianGenSeries` along any ring homomorphism between
characteristic-zero fields. -/
theorem map_twistedEulerianGenSeries {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    {d : ℕ} (f : K →+* L) (q ζ : K) (χ : DirichletCharacter K d) :
    PowerSeries.map f (twistedEulerianGenSeries q ζ χ) =
      twistedEulerianGenSeries (f q) (f ζ) (χ.ringHomComp f) := by
  rw [twistedEulerianGenSeries_def, twistedEulerianGenSeries_def, map_mul, PowerSeries.map_C,
    QAnalogue.map_qInt, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)
  simp only [map_mul, map_add, PowerSeries.map_C, map_rescale_powerSeries, PowerSeries.map_exp,
    map_inv_powerSeries, map_pow, map_neg, map_one, map_natCast, MulChar.ringHomComp_apply]

/-- Base-change functoriality of `twistedEulerian` along any ring homomorphism between
characteristic-zero fields. -/
theorem map_twistedEulerian {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    {d : ℕ} (f : K →+* L) (χ : DirichletCharacter K d) (n : ℕ) (ζ x : K) :
    f (twistedEulerian χ n ζ x) = twistedEulerian (χ.ringHomComp f) n (f ζ) (f x) := by
  rw [twistedEulerian_def, twistedEulerian_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
    map_twistedEulerianGenSeries, map_neg]

/-- Explicit closed form for the zeroth twisted Eulerian value $\mathcal{A}_{0,\chi,\zeta}(-q)$
when $\zeta^d + q^d \ne 0$. -/
theorem twistedEulerian_zero_neg {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {q ζ : K} (χ : DirichletCharacter K d) (hden : ζ ^ d + q ^ d ≠ 0) :
    twistedEulerian χ 0 ζ (-q) =
      QAnalogue.qInt q 2 *
        (∑ l ∈ Finset.range d, (-1 : K) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l) /
        (ζ ^ d + q ^ d) := by
  have h := congrArg PowerSeries.constantCoeff (twistedEulerianGenSeries_mul_denom χ hden)
  simp only [map_mul, map_add, map_sum, PowerSeries.constantCoeff_C, constantCoeff_rescale_eq,
    PowerSeries.constantCoeff_exp, mul_one] at h
  rw [twistedEulerian_neg_eq_factorial_mul_coeff, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]
  exact (eq_div_iff hden).mpr h

end FormalSeries

section ComplexAnalytic

/-- Complex analytic generating function $\mathcal{G}_{q,\zeta}(t \mid \chi)$ of the Dirichlet-type
twisted Eulerian polynomials. -/
noncomputable def twistedEulerianGenFun {d : ℕ} (q ζ : ℂ)
    (χ : DirichletCharacter ℂ d) (t : ℂ) : ℂ :=
  QAnalogue.qInt q 2 *
    ∑ l ∈ Finset.range d,
      (-1 : ℂ) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l *
        (Complex.exp (-(l : ℂ) * (1 + q) * t) /
          (ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d))

/-- Definitional unfolding of `DirichletCharacter.twistedEulerianGenFun`. -/
theorem twistedEulerianGenFun_def {d : ℕ} (q ζ : ℂ)
    (χ : DirichletCharacter ℂ d) (t : ℂ) :
    twistedEulerianGenFun q ζ χ t =
      QAnalogue.qInt q 2 *
        ∑ l ∈ Finset.range d,
          (-1 : ℂ) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l *
            (Complex.exp (-(l : ℂ) * (1 + q) * t) /
              (ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d)) := rfl

/-- `twistedEulerianGenFun q ζ χ` is complex analytic at every $t \in \mathbb{C}$ where the
denominator $\zeta^d e^{-d(1 + q)t} + q^d$ is nonzero. -/
theorem analyticAt_twistedEulerianGenFun {d : ℕ} {q ζ : ℂ} (χ : DirichletCharacter ℂ d)
    {t : ℂ} (ht : ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d ≠ 0) :
    AnalyticAt ℂ (twistedEulerianGenFun q ζ χ) t := by
  let U : Set ℂ := {w : ℂ | ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * w) + q ^ d ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun (by fun_prop) continuous_const
  have hd_on : DifferentiableOn ℂ (twistedEulerianGenFun q ζ χ) U := fun w hw ↦ by
    rw [show twistedEulerianGenFun q ζ χ = fun y ↦ QAnalogue.qInt q 2 *
      ∑ l ∈ Finset.range d, (-1 : ℂ) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l *
        (Complex.exp (-(l : ℂ) * (1 + q) * y) /
          (ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * y) + q ^ d)) from rfl]
    refine (DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun l _ ↦ ?_) _
      ).differentiableWithinAt
    have hd1 : DifferentiableAt ℂ (fun y ↦ Complex.exp (-(l : ℂ) * (1 + q) * y)) w := by fun_prop
    have hd2 : DifferentiableAt ℂ
        (fun y ↦ ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * y) + q ^ d) w := by fun_prop
    exact (hd1.fun_div hd2 hw).const_mul _
  exact hd_on.analyticOnNhd hU_open t ht

/-- When $\zeta^d + q^d \ne 0$, `twistedEulerianGenFun q ζ χ` is complex analytic at $0$. -/
theorem analyticAt_zero_twistedEulerianGenFun {d : ℕ} {q ζ : ℂ} (χ : DirichletCharacter ℂ d)
    (hden : ζ ^ d + q ^ d ≠ 0) : AnalyticAt ℂ (twistedEulerianGenFun q ζ χ) 0 :=
  analyticAt_twistedEulerianGenFun χ (by simpa using hden)

private lemma iteratedDeriv_cexp_const_mul_zero (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ ↦ Complex.exp (c * t)) 0 = c ^ k := by
  suffices h : ∀ m : ℕ, iteratedDeriv m (fun t : ℂ ↦ Complex.exp (c * t)) =
      fun t : ℂ ↦ c ^ m * Complex.exp (c * t) by rw [h k]; simp
  intro m; induction m with
  | zero => ext t; simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]; ext t
    exact ((((hasDerivAt_id' t).const_mul c).cexp.const_mul (c ^ m)).congr_deriv (by ring)).deriv

private lemma factorial_mul_coeff_rescale_exp (c : ℂ) (k : ℕ) :
    (k.factorial : ℂ) * PowerSeries.coeff k (PowerSeries.rescale c (PowerSeries.exp ℂ)) =
      c ^ k := by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one,
    Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private lemma choose_mul_factorial_split (n i : ℕ) (hi : i ≤ n) (a b : ℂ) :
    (n.factorial : ℂ) * (a * b) =
      (n.choose i : ℂ) * ((i.factorial : ℂ) * a) * (((n - i).factorial : ℂ) * b) := by
  have hfac : (n.factorial : ℂ) =
      (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi).symm
  rw [hfac]; ring

/-- When $\zeta^d + q^d \ne 0$, the $n$-th complex derivative of `twistedEulerianGenFun q ζ χ` at
$0$ equals $\mathcal{A}_{n,\chi,\zeta}(-q)$. -/
theorem iteratedDeriv_twistedEulerianGenFun_zero {d : ℕ} {q ζ : ℂ} (χ : DirichletCharacter ℂ d)
    (hden : ζ ^ d + q ^ d ≠ 0) (n : ℕ) :
    iteratedDeriv n (twistedEulerianGenFun q ζ χ) 0 = twistedEulerian χ n ζ (-q) := by
  let D_fun : ℂ → ℂ := fun t ↦ ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * t) + q ^ d
  let N_fun : ℂ → ℂ := fun t ↦ QAnalogue.qInt q 2 * ∑ l ∈ Finset.range d,
    (-1 : ℂ) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l * Complex.exp (-(l : ℂ) * (1 + q) * t)
  let D_ser : ℂ⟦X⟧ := PowerSeries.C (ζ ^ d) *
    PowerSeries.rescale (-(d : ℂ) * (1 + q)) (PowerSeries.exp ℂ) + PowerSeries.C (q ^ d)
  let N_ser : ℂ⟦X⟧ := PowerSeries.C (QAnalogue.qInt q 2) * ∑ l ∈ Finset.range d,
    PowerSeries.C ((-1 : ℂ) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l) *
      PowerSeries.rescale (-(l : ℂ) * (1 + q)) (PowerSeries.exp ℂ)
  have hD_der : ∀ k : ℕ,
      iteratedDeriv k D_fun 0 = (k.factorial : ℂ) * PowerSeries.coeff k D_ser := fun k ↦ by
    let f1 : ℂ → ℂ := fun t ↦ ζ ^ d * Complex.exp (-(d : ℂ) * (1 + q) * t)
    let f2 : ℂ → ℂ := fun _ ↦ q ^ d
    have hd1 : ContDiff ℂ (k : WithTop ℕ∞) f1 := by dsimp [f1]; fun_prop
    change iteratedDeriv k (f1 + f2) 0 = _
    rw [iteratedDeriv_add hd1.contDiffAt contDiff_const.contDiffAt]
    dsimp only [f1, f2, D_ser]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul_zero, iteratedDeriv_const,
      map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C,
      mul_add (k.factorial : ℂ), mul_left_comm (k.factorial : ℂ) (ζ ^ d),
      factorial_mul_coeff_rescale_exp]
    cases k <;> simp
  have hN_der : ∀ k : ℕ,
      iteratedDeriv k N_fun 0 = (k.factorial : ℂ) * PowerSeries.coeff k N_ser := fun k ↦ by
    have hsum_der : ∀ s : Finset ℕ,
        iteratedDeriv k (fun t : ℂ ↦ ∑ l ∈ s,
          (-1 : ℂ) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l * Complex.exp (-(l : ℂ) * (1 + q) * t)) 0 =
        ∑ l ∈ s, (-1 : ℂ) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l * (-(l : ℂ) * (1 + q)) ^ k := by
      intro s; induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        let fa : ℂ → ℂ := fun t ↦
          (-1 : ℂ) ^ a * q ^ (d - a + 1) * ζ ^ a * χ a * Complex.exp (-(a : ℂ) * (1 + q) * t)
        let fs : ℂ → ℂ := fun t ↦ ∑ l ∈ s,
          (-1 : ℂ) ^ l * q ^ (d - l + 1) * ζ ^ l * χ l * Complex.exp (-(l : ℂ) * (1 + q) * t)
        have hda : ContDiff ℂ (k : WithTop ℕ∞) fa := by dsimp [fa]; fun_prop
        have hds : ContDiff ℂ (k : WithTop ℕ∞) fs := by dsimp [fs]; fun_prop
        simp only [Finset.sum_cons]; change iteratedDeriv k (fa + fs) 0 = _
        rw [iteratedDeriv_add hda.contDiffAt hds.contDiffAt]
        dsimp only [fa, fs]
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul_zero, ih]
    dsimp only [N_fun, N_ser]
    rw [iteratedDeriv_const_mul_field, hsum_der, PowerSeries.coeff_C_mul, map_sum,
      mul_left_comm (k.factorial : ℂ), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, ← mul_assoc, mul_left_comm (k.factorial : ℂ),
      factorial_mul_coeff_rescale_exp]
    ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hU : {t : ℂ | D_fun t ≠ 0} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds (by simpa [D_fun] using hden)
    have hev : (fun t ↦ twistedEulerianGenFun q ζ χ t * D_fun t) =ᶠ[𝓝 (0 : ℂ)] N_fun :=
      Filter.eventually_of_mem hU fun t ht ↦ by
        simp only [twistedEulerianGenFun_def, N_fun, D_fun] at ht ⊢
        rw [mul_assoc, Finset.sum_mul]
        exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by rw [mul_assoc, div_mul_cancel₀ _ ht])
    have hcd1 : ContDiffAt ℂ (n : WithTop ℕ∞) (twistedEulerianGenFun q ζ χ) 0 :=
      (analyticAt_zero_twistedEulerianGenFun χ hden).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ (n : WithTop ℕ∞) D_fun 0 := by dsimp [D_fun]; fun_prop
    have hleib := hev.iteratedDeriv_eq n
    rw [← Pi.mul_def, iteratedDeriv_mul hcd1 hcd2, hN_der n] at hleib
    have hser := congrArg (fun g ↦ (n.factorial : ℂ) * PowerSeries.coeff n g)
      (twistedEulerianGenSeries_mul_denom χ hden)
    change (n.factorial : ℂ) * PowerSeries.coeff n (twistedEulerianGenSeries q ζ χ * D_ser) =
      (n.factorial : ℂ) * PowerSeries.coeff n N_ser at hser
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.mul_sum] at hser
    have hser' : ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * twistedEulerian χ i ζ (-q) * iteratedDeriv (n - i) D_fun 0 =
        (n.factorial : ℂ) * PowerSeries.coeff n N_ser := by
      rw [← hser]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [choose_mul_factorial_split n i (Finset.mem_range_succ_iff.mp hi),
        ← twistedEulerian_neg_eq_factorial_mul_coeff, ← hD_der (n - i)]
    have heq := hleib.trans hser'.symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at heq
    have hprefix : (∑ i ∈ Finset.range n,
          (n.choose i : ℂ) * iteratedDeriv i (twistedEulerianGenFun q ζ χ) 0 *
            iteratedDeriv (n - i) D_fun 0) =
        ∑ i ∈ Finset.range n,
          (n.choose i : ℂ) * twistedEulerian χ i ζ (-q) * iteratedDeriv (n - i) D_fun 0 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]
    rw [hprefix] at heq; have htop := add_left_cancel heq
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero] at htop
    have hD0 : D_fun 0 = ζ ^ d + q ^ d := by simp [D_fun]
    rw [hD0] at htop; exact mul_right_cancel₀ hden htop

/-- Convergent Taylor expansion of `twistedEulerianGenFun q ζ χ` around $t = 0$ when
$\zeta^d + q^d \ne 0$: there exists $r > 0$ such that
$\sum_{n=0}^\infty \mathcal{A}_{n,\chi,\zeta}(-q) \frac{t^n}{n!}$ sums to
$\mathcal{G}_{q,\zeta}(t \mid \chi)$ for all $\lVert t \rVert < r$. -/
theorem exists_pos_hasSum_twistedEulerianGenFun {d : ℕ} {q ζ : ℂ} (χ : DirichletCharacter ℂ d)
    (hden : ζ ^ d + q ^ d ≠ 0) :
    ∃ r > (0 : ℝ), ∀ t : ℂ, ‖t‖ < r →
      HasSum (fun n : ℕ ↦ twistedEulerian χ n ζ (-q) * (t ^ n / (n.factorial : ℂ)))
        (twistedEulerianGenFun q ζ χ t) := by
  obtain ⟨p, r, hp⟩ := analyticAt_zero_twistedEulerianGenFun χ hden
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  refine ⟨r₀, by exact_mod_cast hr₀_pos, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_eball, edist_zero_right]
    exact (eNorm_lt_coe.mpr (by exact_mod_cast ht)).trans hr₀_lt
  have hsum := hp.hasSum ht_mem; rw [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hfac := hp.factorial_smul (1 : ℂ) n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    iteratedDeriv_twistedEulerianGenFun_zero χ hden n, nsmul_eq_mul] at hfac
  have hp1 : p n (fun _ ↦ (1 : ℂ)) = twistedEulerian χ n ζ (-q) / (n.factorial : ℂ) :=
    (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mpr
      (mul_comm (n.factorial : ℂ) _ ▸ hfac)
  have hpt : p n (fun _ ↦ t) = t ^ n * p n (fun _ ↦ (1 : ℂ)) := by
    have hfun : (fun _ : Fin n ↦ t) = fun _ : Fin n ↦ t • (1 : ℂ) := by ext; simp
    conv_lhs => rw [hfun]
    rw [(p n).map_smul_univ]; simp
  rw [hpt, hp1]; ring

end ComplexAnalytic

section QuadraticCharModThree

/-- The unique nontrivial primitive quadratic Dirichlet character modulo $3$, taking values
$\chi_3(0) = 0$, $\chi_3(1) = 1$, and $\chi_3(2) = -1$. -/
def quadraticCharModThree (R : Type*) [CommRing R] : DirichletCharacter R 3 where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else -1
  map_one' := by simp [show (1 : ZMod 3) ≠ 0 by decide]
  map_mul' a b := by
    have hcases : ∀ u : ZMod 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    have h22 : (2 * 2 : ZMod 3) = 1 := by decide
    rcases hcases a with rfl | rfl | rfl <;> rcases hcases b with rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp [h10]
    · simp [h10]
    · simp [h10, h20, h21]
    · simp [h20, h21]
    · simp [h10, h20, h21]
    · simp [h10, h20, h21, h22]
  map_nonunit' x hx := by
    fin_cases x
    · rfl
    · exact absurd isUnit_one hx
    · exact absurd ⟨⟨2, 2, by decide, by decide⟩, rfl⟩ hx

/-- Explicit evaluation of `quadraticCharModThree R` on residue classes modulo $3$. -/
@[simp, grind =]
theorem quadraticCharModThree_apply (R : Type*) [CommRing R] (x : ZMod 3) :
    quadraticCharModThree R x = if x = 0 then 0 else if x = 1 then 1 else -1 := rfl

/-- `quadraticCharModThree R` is primitive when $2 \ne 0$ in $R$. -/
theorem isPrimitive_quadraticCharModThree (R : Type*) [CommRing R] (h2 : (2 : R) ≠ 0) :
    (quadraticCharModThree R).IsPrimitive := by
  have hdvd : (quadraticCharModThree R).conductor ∣ 3 := conductor_dvd_level _
  have hne1 : (quadraticCharModThree R).conductor ≠ 1 := fun hc1 ↦ h2 <| by
    have hval := DFunLike.congr_fun ((eq_one_iff_conductor_eq_one).mpr hc1) (2 : ZMod 3)
    have hunit : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
    simp only [quadraticCharModThree_apply, MulChar.one_apply hunit,
      show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte] at hval
    rw [← one_add_one_eq_two]; nth_rw 1 [← hval]; exact neg_add_cancel 1
  rw [isPrimitive_def]
  exact (Nat.Prime.eq_one_or_self_of_dvd (by decide) _ hdvd).resolve_left hne1

/-- Conductor of `quadraticCharModThree R` equals $3$ when $2 \ne 0$ in $R$. -/
theorem conductor_quadraticCharModThree (R : Type*) [CommRing R] (h2 : (2 : R) ≠ 0) :
    (quadraticCharModThree R).conductor = 3 :=
  isPrimitive_quadraticCharModThree R h2

end QuadraticCharModThree

end DirichletCharacter

/-! ### 3. Twisted Euler numbers $E_{n,\zeta}$ and polynomials $E_{n,\zeta}(X)$ -/

namespace Polynomial

open _root_.Polynomial

section TwistedEuler

variable {K : Type*} [Field K] [CharZero K]

/-- Formal exponential generating series $\frac{2}{\zeta \exp(X) + 1} \in K\llbracket X \rrbracket$
of the twisted Euler numbers $E_{n,\zeta}$. -/
noncomputable def twistedEulerNumberSeries (ζ : K) : K⟦X⟧ :=
  PowerSeries.C 2 * (PowerSeries.C ζ * PowerSeries.exp K + 1)⁻¹

/-- Definitional unfolding of `Polynomial.twistedEulerNumberSeries`. -/
theorem twistedEulerNumberSeries_def (ζ : K) :
    twistedEulerNumberSeries ζ =
      PowerSeries.C 2 * (PowerSeries.C ζ * PowerSeries.exp K + 1)⁻¹ := rfl

/-- The $n$-th twisted Euler number $E_{n,\zeta} \in K$, defined as $n!$ times the $n$-th
coefficient of `Polynomial.twistedEulerNumberSeries ζ`. -/
noncomputable def twistedEulerNumber (ζ : K) (n : ℕ) : K :=
  (n.factorial : K) * PowerSeries.coeff n (twistedEulerNumberSeries ζ)

/-- Definitional unfolding of `Polynomial.twistedEulerNumber`. -/
theorem twistedEulerNumber_def (ζ : K) (n : ℕ) :
    twistedEulerNumber ζ n =
      (n.factorial : K) * PowerSeries.coeff n (twistedEulerNumberSeries ζ) := rfl

/-- The $n$-th twisted Euler polynomial
$E_{n,\zeta}(X) = \sum_{k=0}^n \binom{n}{k} E_{k,\zeta} X^{n-k} \in K[X]$. -/
noncomputable def twistedEulerPoly (ζ : K) (n : ℕ) : K[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose k : K) * twistedEulerNumber ζ k) * Polynomial.X ^ (n - k)

/-- Definitional unfolding of `Polynomial.twistedEulerPoly`. -/
theorem twistedEulerPoly_def (ζ : K) (n : ℕ) :
    twistedEulerPoly ζ n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : K) * twistedEulerNumber ζ k) * Polynomial.X ^ (n - k) := rfl

/-- The $n$-th coefficient of `twistedEulerNumberSeries ζ` equals $E_{n,\zeta} / n!$. -/
@[simp, grind =]
theorem coeff_twistedEulerNumberSeries (ζ : K) (n : ℕ) :
    PowerSeries.coeff n (twistedEulerNumberSeries ζ) =
      twistedEulerNumber ζ n / (n.factorial : K) := by
  rw [twistedEulerNumber_def,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Pointwise evaluation formula for `Polynomial.twistedEulerPoly`. -/
theorem eval_twistedEulerPoly (ζ : K) (n : ℕ) (x : K) :
    (twistedEulerPoly ζ n).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * twistedEulerNumber ζ k * x ^ (n - k) := by
  simp [twistedEulerPoly_def, Polynomial.eval_finsetSum]

/-- Evaluating `twistedEulerPoly ζ n` at $0$ recovers `twistedEulerNumber ζ n`. -/
@[simp, grind =]
theorem eval_zero_twistedEulerPoly (ζ : K) (n : ℕ) :
    (twistedEulerPoly ζ n).eval 0 = twistedEulerNumber ζ n := by
  rw [eval_twistedEulerPoly, Finset.sum_range_succ]
  have h0 : ∑ k ∈ Finset.range n, (n.choose k : K) * twistedEulerNumber ζ k * 0 ^ (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (by have := Finset.mem_range.mp hk; omega), mul_zero]
  rw [h0, zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]

/-- Base-change functoriality of `twistedEulerNumberSeries` along ring homomorphisms between
characteristic-zero fields. -/
theorem map_twistedEulerNumberSeries {L : Type*} [Field L] [CharZero L] (f : K →+* L) (ζ : K) :
    PowerSeries.map f (twistedEulerNumberSeries ζ) = twistedEulerNumberSeries (f ζ) := by
  rw [twistedEulerNumberSeries_def, twistedEulerNumberSeries_def, map_mul, PowerSeries.map_C,
    map_ofNat, map_inv_powerSeries, map_add, map_mul, PowerSeries.map_C, PowerSeries.map_exp,
    map_one]

/-- Base-change functoriality of `twistedEulerNumber` along ring homomorphisms between
characteristic-zero fields. -/
theorem map_twistedEulerNumber {L : Type*} [Field L] [CharZero L] (f : K →+* L) (ζ : K) (n : ℕ) :
    f (twistedEulerNumber ζ n) = twistedEulerNumber (f ζ) n := by
  rw [twistedEulerNumber_def, twistedEulerNumber_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
    map_twistedEulerNumberSeries]

/-- Base-change functoriality of `twistedEulerPoly` along ring homomorphisms between
characteristic-zero fields. -/
theorem map_twistedEulerPoly {L : Type*} [Field L] [CharZero L] (f : K →+* L) (ζ : K) (n : ℕ) :
    (twistedEulerPoly ζ n).map f = twistedEulerPoly (f ζ) n := by
  rw [twistedEulerPoly_def, twistedEulerPoly_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul,
    map_natCast, map_twistedEulerNumber]

/-- Formal exponential generating series of `twistedEulerPoly ζ` evaluated at $x \in K$:
$\sum_{n=0}^\infty \frac{E_{n,\zeta}(x)}{n!} X^n = \frac{2}{\zeta \exp(X) + 1} \exp(x X)$. -/
theorem mk_eval_twistedEulerPoly_div_factorial (ζ x : K) :
    PowerSeries.mk (fun n ↦ (twistedEulerPoly ζ n).eval x / (n.factorial : K)) =
      twistedEulerNumberSeries ζ * PowerSeries.rescale x (PowerSeries.exp K) := by
  ext n
  rw [PowerSeries.coeff_mk, eval_twistedEulerPoly, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hfac : (n.factorial : K) =
      (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp hk)).symm
  rw [coeff_twistedEulerNumberSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast, hfac]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)),
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Finset.mem_range_succ_iff.mp hk)).ne']

/-- Clearing the denominator of `twistedEulerNumberSeries ζ` when $\zeta + 1 \ne 0$. -/
theorem twistedEulerNumberSeries_mul_denom {ζ : K} (hζ : ζ + 1 ≠ 0) :
    twistedEulerNumberSeries ζ * (PowerSeries.C ζ * PowerSeries.exp K + 1) = PowerSeries.C 2 := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.C ζ * PowerSeries.exp K + 1) ≠ 0 := by
    simpa using hζ
  rw [twistedEulerNumberSeries_def, mul_assoc, PowerSeries.inv_mul_cancel _ hconst, mul_one]

/-- Odd-$d$ rational-exponential factorization of `twistedEulerNumberSeries ζ`: for odd $d$ with
$\zeta^d + 1 \ne 0$, `twistedEulerNumberSeries ζ` equals
$2 \bigl(\sum_{l=0}^{d-1} (-\zeta)^l \exp(l X)\bigr) (\zeta^d \exp(d X) + 1)^{-1}$. -/
theorem twistedEulerNumberSeries_eq_of_odd {ζ : K} {d : ℕ} (hd : Odd d) (hζd : ζ ^ d + 1 ≠ 0) :
    twistedEulerNumberSeries ζ =
      PowerSeries.C 2 *
        (∑ l ∈ Finset.range d,
          PowerSeries.C ((-1 : K) ^ l * ζ ^ l) * PowerSeries.rescale (l : K) (PowerSeries.exp K)) *
        (PowerSeries.C (ζ ^ d) * PowerSeries.rescale (d : K) (PowerSeries.exp K) + 1)⁻¹ := by
  have hζ1 : ζ + 1 ≠ 0 := fun h ↦
    hζd (by rw [eq_neg_of_add_eq_zero_left h, hd.neg_one_pow, neg_add_cancel])
  set u : K⟦X⟧ := PowerSeries.C ζ * PowerSeries.exp K
  have hu_pow : ∀ l : ℕ, u ^ l =
      PowerSeries.C (ζ ^ l) * PowerSeries.rescale (l : K) (PowerSeries.exp K) := fun l ↦ by
    rw [mul_pow, ← map_pow, PowerSeries.exp_pow_eq_rescale_exp]
  have hgeom : (u + 1) * (∑ l ∈ Finset.range d, (-1 : K⟦X⟧) ^ l * u ^ l) = u ^ d + 1 := by
    have htel : ∑ l ∈ Finset.range d, ((-u) ^ l - (-u) ^ (l + 1)) = 1 + u ^ d := by
      rw [Finset.sum_range_sub' (fun l ↦ (-u) ^ l) d, pow_zero, hd.neg_pow, sub_neg_eq_add]
    rw [add_comm u 1, add_comm (u ^ d) 1, ← htel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [neg_eq_neg_one_mul u, mul_pow, pow_succ']; ring
  have hconst_d : PowerSeries.constantCoeff (u ^ d + 1) ≠ 0 := by
    rw [hu_pow d]; simpa [constantCoeff_rescale_eq] using hζd
  refine (PowerSeries.eq_mul_inv_iff_mul_eq (by rw [← hu_pow d]; exact hconst_d)).mpr ?_
  have hsum_eq : (∑ l ∈ Finset.range d,
      PowerSeries.C ((-1 : K) ^ l * ζ ^ l) * PowerSeries.rescale (l : K) (PowerSeries.exp K)) =
      ∑ l ∈ Finset.range d, (-1 : K⟦X⟧) ^ l * u ^ l :=
    Finset.sum_congr rfl fun l _ ↦ by
      rw [hu_pow l, map_mul, map_pow, map_neg, map_one, mul_assoc]
  rw [← hu_pow d, hsum_eq, ← hgeom, ← mul_assoc (twistedEulerNumberSeries ζ),
    twistedEulerNumberSeries_mul_denom hζ1]

/-- Appell binomial shift identity for `twistedEulerPoly`:
$E_{n,\zeta}(x + y) = \sum_{k=0}^n \binom{n}{k} E_{k,\zeta}(x) y^{n-k}$. -/
theorem twistedEulerPoly_eval_add (ζ : K) (n : ℕ) (x y : K) :
    (twistedEulerPoly ζ n).eval (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (twistedEulerPoly ζ k).eval x * y ^ (n - k) := by
  have hmk : PowerSeries.mk (fun m ↦ (twistedEulerPoly ζ m).eval (x + y) / (m.factorial : K)) =
      PowerSeries.mk (fun m ↦ (twistedEulerPoly ζ m).eval x / (m.factorial : K)) *
        PowerSeries.rescale y (PowerSeries.exp K) := by
    rw [mk_eval_twistedEulerPoly_div_factorial, mk_eval_twistedEulerPoly_div_factorial,
      mul_assoc, PowerSeries.exp_mul_exp_eq_exp_add]
  have hc := congrArg (fun g ↦ (n.factorial : K) * PowerSeries.coeff n g) hmk
  rw [PowerSeries.coeff_mk, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum] at hc
  rw [hc]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hfac : (n.factorial : K) =
      (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp hk)).symm
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast, hfac]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]

/-- Twisted difference equation $\zeta E_{n,\zeta}(x + 1) + E_{n,\zeta}(x) = 2 x^n$ when
$\zeta + 1 \ne 0$. -/
theorem twistedEulerPoly_eval_add_one {ζ : K} (hζ : ζ + 1 ≠ 0) (n : ℕ) (x : K) :
    ζ * (twistedEulerPoly ζ n).eval (x + 1) + (twistedEulerPoly ζ n).eval x = 2 * x ^ n := by
  have hexp : PowerSeries.rescale (x + 1) (PowerSeries.exp K) =
      PowerSeries.exp K * PowerSeries.rescale x (PowerSeries.exp K) := by
    rw [add_comm x 1, ← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.rescale_one,
      RingHom.id_apply]
  have hser : PowerSeries.C ζ *
      PowerSeries.mk (fun m ↦ (twistedEulerPoly ζ m).eval (x + 1) / (m.factorial : K)) +
      PowerSeries.mk (fun m ↦ (twistedEulerPoly ζ m).eval x / (m.factorial : K)) =
      PowerSeries.C 2 * PowerSeries.rescale x (PowerSeries.exp K) := by
    rw [mk_eval_twistedEulerPoly_div_factorial, mk_eval_twistedEulerPoly_div_factorial, hexp]
    calc PowerSeries.C ζ * (twistedEulerNumberSeries ζ *
            (PowerSeries.exp K * PowerSeries.rescale x (PowerSeries.exp K))) +
          twistedEulerNumberSeries ζ * PowerSeries.rescale x (PowerSeries.exp K)
        = (twistedEulerNumberSeries ζ * (PowerSeries.C ζ * PowerSeries.exp K + 1)) *
            PowerSeries.rescale x (PowerSeries.exp K) := by ring
      _ = PowerSeries.C 2 * PowerSeries.rescale x (PowerSeries.exp K) := by
          rw [twistedEulerNumberSeries_mul_denom hζ]
  have hc := congrArg (fun g ↦ (n.factorial : K) * PowerSeries.coeff n g) hser
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div,
    Rat.cast_one, Rat.cast_natCast] at hc
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)] at hc
  linear_combination hc

/-- Expanded binomial recurrence for `twistedEulerPoly` when $\zeta + 1 \ne 0$:
$(\zeta + 1) E_{n,\zeta}(x) + \zeta \sum_{k=0}^{n-1} \binom{n}{k} E_{k,\zeta}(x) = 2 x^n$. -/
theorem twistedEulerPoly_recurrence {ζ : K} (hζ : ζ + 1 ≠ 0) (n : ℕ) (x : K) :
    (ζ + 1) * (twistedEulerPoly ζ n).eval x +
      ζ * ∑ k ∈ Finset.range n, (n.choose k : K) * (twistedEulerPoly ζ k).eval x = 2 * x ^ n := by
  have hshift := twistedEulerPoly_eval_add ζ n x 1
  simp only [one_pow, mul_one, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
    at hshift
  linear_combination twistedEulerPoly_eval_add_one hζ n x - ζ * hshift

/-- At $\zeta = 1$, `twistedEulerNumber` specializes to the constant term $E_n(0)$ of the classical
Euler polynomial `Polynomial.euler n`. -/
theorem twistedEulerNumber_one (n : ℕ) :
    twistedEulerNumber (1 : K) n = algebraMap ℚ K ((Polynomial.euler n).eval 0) := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.exp K + 1) ≠ 0 := by
    simpa only [map_add, PowerSeries.constantCoeff_exp, map_one, one_add_one_eq_two]
      using (two_ne_zero : (2 : K) ≠ 0)
  have hser : PowerSeries.eulerPoly (0 : K) = twistedEulerNumberSeries (1 : K) := by
    rw [twistedEulerNumberSeries_def, map_one, one_mul]
    exact (PowerSeries.eq_mul_inv_iff_mul_eq hconst).mpr
      (by rw [mul_comm, PowerSeries.exp_add_one_mul_eulerPoly_zero K, map_ofNat])
  have hc := congrArg (PowerSeries.coeff n) hser
  rw [PowerSeries.coeff_eulerPoly, coeff_twistedEulerNumberSeries, Algebra.smul_def,
    map_inv₀, map_natCast, ← div_eq_inv_mul,
    div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at hc
  rw [← hc, ← map_zero (algebraMap ℚ K), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]

/-- At $\zeta = 1$, `twistedEulerPoly` specializes to the base change of `Polynomial.euler n`
from $\mathbb{Q}[X]$ to $K[X]$. -/
theorem twistedEulerPoly_one (n : ℕ) :
    twistedEulerPoly (1 : K) n = (Polynomial.euler n).map (algebraMap ℚ K) := by
  have happ := Polynomial.aeval_euler_add (R := K[X]) n 0 Polynomial.X
  rw [zero_add, Polynomial.aeval_X_left_eq_map] at happ
  rw [happ, twistedEulerPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h0 : Polynomial.aeval (0 : K[X]) (Polynomial.euler k) =
      Polynomial.C (twistedEulerNumber (1 : K) k) := by
    rw [twistedEulerNumber_one, ← Polynomial.algebraMap_eq,
      ← map_zero (algebraMap ℚ (K[X])), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
      IsScalarTower.algebraMap_apply ℚ K (K[X])]
  rw [h0, ← Polynomial.C_eq_natCast, Polynomial.C_mul]

end TwistedEuler

end Polynomial

end Papers.arxiv_1208_0589
