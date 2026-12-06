module

/- Source paper attribution (adapted work):
   Adapted from: Serkan Araci, Mehmet Acikgoz, Kyoung-Ho Park, and Hassan Jolany,
   "A unification of the multiple twisted Euler and Genocchi numbers and polynomials
   associated with p-adic q-integral on Z_p at q=-1", arXiv:1201.1315 (v1),
   https://arxiv.org/abs/1201.1315 (Bull. Malays. Math. Sci. Soc. 37(2) (2014) 543-554).
   Copyright (c) 2012 the authors, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
   (Sections 5-6, Disclaimer of Warranties and Limitation on Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import PaperLib.NumberTheory.Padics.DegenerateExp
public import PaperLib.NumberTheory.Padics.FermionicDistribution

import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# $p$-Adic Fermionic Core, Torsion Characters, and Signed Weights

For an odd prime $p \ne 2$ and any complete ultrametric normed field extension $K / \mathbb{Q}_p$
(covering both $\mathbb{Q}_p$ and $\mathbb{C}_p$), this module develops the core $p$-adic
fermionic building blocks underlying `main.tex`:

1. **Exact $n$-step parity shift identity (`Eq. (2.1)`)**:
   $I_{-1}(f_n) + (-1)^{n - 1} I_{-1}(f) = 2 \sum_{x=0}^{n-1} f(x) (-1)^{n - 1 - x}$ for $n \ge 1$.
2. **$p$-power roots of unity $T_p$ and locally constant characters $\phi_w$ (`Eq. (2.2)`)**:
   elementary ultrametric proof that $w^{p^m} = 1 \implies \lVert w - 1 \rVert < 1$, yielding the
   locally constant continuous character $\phi_w : \mathbb{Z}_p \to K, x \mapsto w^x$.
3. **Signed fermionic weight $(-1)^{x+1} (B / A)^x$, discontinuity sharpness, and twisted
   exponential generating integrals (`Theorem 1` `Eq. (1.5)`, `Eq. (2.3)`, `Section 2`
   `Eq. (2.6)`–`Eq. (2.7)`)**:
   continuous extension `fermionicSignedPow` on $\mathbb{Z}_p$ when
   $\lVert B / A + 1 \rVert < 1$, impossibility of continuously extending $n \mapsto (-1)^n$ alone
   on $\mathbb{Z}_p$ for $p \ne 2$, single and $h$-fold closed-form fermionic generating integrals,
   and termwise moment power-series expansions.

## Main declarations

* `fermionicIntegral_shift_nat_add_pow`: $n$-step parity shift identity (`Eq. (2.1)`).
* `IsPPowerRoot`, `IsPPowerRoot.norm_sub_one_lt_one`,
  `pPowerRootSubgroup`, `padicTorsionChar`,
  `isLocallyConstant_padicTorsionChar`: $p$-power torsion roots $T_p(K)$ and locally
  constant characters $\phi_w \in C(\mathbb{Z}_p, K)$ (`Eq. (2.2)`).
* `fermionicSignedPow`, `not_exists_continuous_natCast_neg_one_pow`:
  continuous signed weight $y \mapsto -(-(B/A))^y$ interpolating $(-1)^{n+1}(B/A)^n$, and sharpness
  witness.
* `twistedFermionicExpCont`,
  `fermionicIntegral_twistedFermionicExpCont`,
  `scaled_fermionicIntegral_twistedFermionicExpCont`: single-variable twisted
  exponential kernel and closed-form generating integral (`Eq. (1.5)`, `Eq. (2.3)`).
* `multiTwistedFermionicExpCont`,
  `iteratedFermionicIntegral_multiTwistedFermionicExpCont`,
  `scaled_iteratedFermionicIntegral_multiTwistedFermionicExpCont`,
  `hasSum_iteratedFermionicIntegral_multiTwistedPowCont`,
  `hasSum_fermionicIntegral_twistedPowCont`: $h$-fold iterated closed-form generating
  integral and termwise moment expansions (`Eq. (2.4)`, `Eq. (2.6)`–`Eq. (2.7)`).

## Source correspondence

- `Eq. (1.1)`–`Eq. (1.3)` (`main.tex`, lines 306–351): `PadicInt.fermionicQIntegral`,
  `PadicInt.fermionicIntegral`, `PadicInt.fermionicIntegral_shift_add` (imported from
  `FermionicIntegral.lean` and `FermionicDistribution.lean`).
- `Theorem 1` `Eq. (1.5)` (`main.tex`, lines 463–501) and `Eq. (2.3)` (`lines 905–917`):
  `fermionicSignedPow`, `not_exists_continuous_natCast_neg_one_pow`,
  `fermionicIntegral_twistedFermionicExpCont`,
  `scaled_fermionicIntegral_twistedFermionicExpCont`.
- `Eq. (2.1)` (`main.tex`, lines 880–885): `fermionicIntegral_shift_nat_add_pow`.
- `Eq. (2.2)` (`main.tex`, lines 887–903): `IsPPowerRoot`,
  `IsPPowerRoot.norm_sub_one_lt_one`, `padicTorsionChar`,
  `isLocallyConstant_padicTorsionChar`.
- `Eq. (2.4)` (`lines 930–946`), `Definition 3` (`Eq. (2.5)`, `lines 951–987`), and
  `Eq. (2.6)`–`Eq. (2.7)` (`lines 1071–1116`):
  `iteratedFermionicIntegral_multiTwistedFermionicExpCont`,
  `scaled_iteratedFermionicIntegral_multiTwistedFermionicExpCont`,
  `hasSum_fermionicIntegral_twistedPowCont`,
  `hasSum_iteratedFermionicIntegral_multiTwistedPowCont`.

## Formalization notes

- **Continuity of $(-1)^{x+1} (\beta / a)^{bx}$ on $\mathbb{Z}_p$**: For an odd prime $p \ne 2$,
  $n \mapsto (-1)^n$ has no continuous extension to $\mathbb{Z}_p$
  (`not_exists_continuous_natCast_neg_one_pow`), whereas the combined weight
  $n \mapsto (-1)^{n+1} (B / A)^n = -(-(B / A))^n$ extends uniquely to a continuous function on
  $\mathbb{Z}_p$ when $\lVert B / A + 1 \rVert < 1$ (`fermionicSignedPow`).
-/

public section

open Filter Finset PadicInt Topology
open scoped Nat

namespace Papers.arxiv_1201_1315

/-! ### 1. Exact $n$-step parity shift identity -/

section ParityShift

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- Exact $n$-step parity shift identity on $\mathbb{Z}_p$: for odd prime $p \ne 2$, $n \ge 1$, and
$f \in C(\mathbb{Z}_p, E)$,
$I_{-1}(f(\cdot + n)) + (-1)^{n - 1} \cdot I_{-1}(f) =
2 \cdot \sum_{x=0}^{n-1} (-1)^{n - 1 - x} \cdot f(x)$. -/
theorem fermionicIntegral_shift_nat_add_pow (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) {n : ℕ} (hn : 1 ≤ n) :
    fermionicIntegral p hp2 (K := K) (f.comp ⟨fun x ↦ x + (n : ℤ_[p]), by fun_prop⟩) +
      ((-1 : K) ^ (n - 1)) • fermionicIntegral p hp2 (K := K) f =
      (2 : K) • ∑ x ∈ Finset.range n, ((-1 : K) ^ (n - 1 - x)) • f (x : ℤ_[p]) := by
  have hmul := congrArg (((-1 : K) ^ (n - 1)) • ·) (fermionicIntegral_add_natCast hp2 (K := K) f n)
  have hsign_n : (-1 : K) ^ (n - 1) * (-1 : K) ^ n = -1 := by
    rw [← pow_add, show n - 1 + n = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul]
  rw [smul_add, smul_smul, hsign_n, neg_one_smul, smul_comm ((-1 : K) ^ (n - 1)) (2 : K),
    Finset.smul_sum] at hmul
  have hsum : ∑ x ∈ Finset.range n, (-1 : K) ^ (n - 1) • ((-1 : K) ^ x • f (x : ℤ_[p])) =
      ∑ x ∈ Finset.range n, ((-1 : K) ^ (n - 1 - x)) • f (x : ℤ_[p]) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxlt : x < n := Finset.mem_range.mp hx
    rw [smul_smul]
    refine congrArg (· • f (x : ℤ_[p]))
      (mul_right_cancel₀ (pow_ne_zero x (neg_ne_zero.mpr (one_ne_zero (α := K)))) ?_)
    rw [mul_assoc, ← pow_add, show x + x = 2 * x by omega, pow_mul, neg_one_sq, one_pow, mul_one,
      ← pow_add, show n - 1 - x + x = n - 1 by omega]
  rw [hsum] at hmul
  exact eq_of_sub_eq_zero (by rw [← hmul]; abel)

end ParityShift

/-! ### 2. $p$-power roots of unity $T_p$ and locally constant characters $\phi_w$ -/

section PPowerRoots

/-- An element $w$ in a monoid $M$ is a $p$-power root of unity if $w^{p^m} = 1$ for some
$m \in \mathbb{N}$. -/
@[expose] def IsPPowerRoot (p : ℕ) {M : Type*} [Monoid M] (w : M) : Prop :=
  ∃ m : ℕ, w ^ (p ^ m) = 1

/-- Definitional unfolding of `IsPPowerRoot`. -/
theorem isPPowerRoot_def (p : ℕ) {M : Type*} [Monoid M] (w : M) :
    IsPPowerRoot p w ↔ ∃ m : ℕ, w ^ (p ^ m) = 1 := Iff.rfl

@[simp, grind =]
theorem isPPowerRoot_iff (p : ℕ) {M : Type*} [Monoid M] (w : M) :
    IsPPowerRoot p w ↔ ∃ m : ℕ, w ^ (p ^ m) = 1 := Iff.rfl

/-- $1$ is a $p$-power root of unity. -/
theorem IsPPowerRoot.one (p : ℕ) {M : Type*} [Monoid M] : IsPPowerRoot p (1 : M) :=
  ⟨0, by simp⟩

/-- Closure of `IsPPowerRoot` under multiplication in a commutative monoid. -/
theorem IsPPowerRoot.mul {p : ℕ} {M : Type*} [CommMonoid M] {w₁ w₂ : M}
    (hw₁ : IsPPowerRoot p w₁) (hw₂ : IsPPowerRoot p w₂) : IsPPowerRoot p (w₁ * w₂) := by
  obtain ⟨m₁, hm₁⟩ := hw₁; obtain ⟨m₂, hm₂⟩ := hw₂
  refine ⟨max m₁ m₂, ?_⟩
  rw [mul_pow, show p ^ max m₁ m₂ = p ^ m₁ * p ^ (max m₁ m₂ - m₁) by
      rw [← pow_add, Nat.add_sub_of_le (le_max_left m₁ m₂)],
    pow_mul, hm₁, one_pow, one_mul,
    show p ^ m₁ * p ^ (max m₁ m₂ - m₁) = p ^ m₂ * p ^ (max m₁ m₂ - m₂) by
      rw [← pow_add, ← pow_add, Nat.add_sub_of_le (le_max_left m₁ m₂),
        Nat.add_sub_of_le (le_max_right m₁ m₂)],
    pow_mul, hm₂, one_pow]

/-- Closure of `IsPPowerRoot` under natural-number powers. -/
theorem IsPPowerRoot.pow {p : ℕ} {M : Type*} [CommMonoid M] {w : M}
    (hw : IsPPowerRoot p w) (d : ℕ) : IsPPowerRoot p (w ^ d) :=
  let ⟨m, hm⟩ := hw; ⟨m, by rw [← pow_mul, mul_comm, pow_mul, hm, one_pow]⟩

/-- Closure of `IsPPowerRoot` under inversion in a group. -/
theorem IsPPowerRoot.inv {p : ℕ} {G : Type*} [Group G] {w : G}
    (hw : IsPPowerRoot p w) : IsPPowerRoot p w⁻¹ :=
  let ⟨m, hm⟩ := hw; ⟨m, by rw [inv_pow, hm, inv_one]⟩

/-- Closure of `IsPPowerRoot` under integer powers in a commutative group. -/
theorem IsPPowerRoot.zpow {p : ℕ} {G : Type*} [CommGroup G] {w : G}
    (hw : IsPPowerRoot p w) (z : ℤ) : IsPPowerRoot p (w ^ z) := by
  cases z with
  | ofNat d => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hw.pow d
  | negSucc d => simpa only [zpow_negSucc] using (hw.pow (d + 1)).inv

/-- Bundled subgroup of $p$-power roots of unity $T_p(G)$ in a commutative group $G$. -/
@[expose] def pPowerRootSubgroup (p : ℕ) (G : Type*) [CommGroup G] : Subgroup G where
  carrier := {w | IsPPowerRoot p w}
  one_mem' := IsPPowerRoot.one p
  mul_mem' hw₁ hw₂ := hw₁.mul hw₂
  inv_mem' hw := hw.inv

@[simp, grind =]
theorem mem_pPowerRootSubgroup_iff {p : ℕ} {G : Type*} [CommGroup G] {w : G} :
    w ∈ pPowerRootSubgroup p G ↔ IsPPowerRoot p w := Iff.rfl

section NormBound

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K]

/-- Every $p$-power root of unity in a normed field has norm $1$. -/
theorem IsPPowerRoot.norm_eq_one {w : K} (hw : IsPPowerRoot p w) : ‖w‖ = 1 := by
  obtain ⟨m, hm⟩ := hw
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) (pow_ne_zero m hp.out.ne_zero)).mp
    (by rw [← norm_pow, hm, norm_one])

variable [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

private lemma norm_sub_one_lt_one_of_norm_pow_prime_sub_one_lt_one {u : K}
    (hu_norm : ‖u‖ ≤ 1) (hup : ‖u ^ p - 1‖ < 1) : ‖u - 1‖ < 1 := by
  set δ : K := u - 1
  have hδ_le : ‖δ‖ ≤ 1 := by
    have h1 := IsUltrametricDist.norm_add_le_max u (-1 : K)
    rw [← sub_eq_add_neg, norm_neg, norm_one] at h1
    exact h1.trans (max_le hu_norm le_rfl)
  have hp_eq : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.pos
  have hexp : δ ^ p = (u ^ p - 1) -
      ∑ k ∈ Finset.range (p - 1), (p.choose (k + 1) : K) * δ ^ (k + 1) := by
    have hpow : u ^ p = ∑ k ∈ Finset.range ((p - 1) + 2), (p.choose k : K) * δ ^ k := by
      rw [← sub_add_cancel u 1, add_pow, show p + 1 = (p - 1) + 2 by omega]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm]
    rw [hpow, Finset.sum_range_succ, Finset.sum_range_succ', hp_eq]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero]; ring
  have hsum_le : ‖∑ k ∈ Finset.range (p - 1), (p.choose (k + 1) : K) * δ ^ (k + 1)‖ ≤
      (p : ℝ)⁻¹ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk ↦ ?_
    obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_self hp.out (Nat.succ_ne_zero k)
      (by have := Finset.mem_range.mp hk; omega)
    rw [norm_mul, norm_pow, hq, Nat.cast_mul, norm_mul,
      TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_p]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg δ) hδ_le)).trans
      (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one K q))
  have hsum_lt := hsum_le.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  have hδp_lt : ‖δ‖ ^ p < 1 := by
    rw [← norm_pow, hexp, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hup (by rwa [norm_neg]))
  by_contra hnot
  linarith [one_le_pow₀ (n := p) (not_lt.mp hnot)]

/-- Every $p$-power root of unity $w \in T_p(K)$ in an ultrametric normed field extension
$K / \mathbb{Q}_p$ lies in the open unit ball $\lVert w - 1 \rVert < 1$. -/
theorem IsPPowerRoot.norm_sub_one_lt_one {w : K} (hw : IsPPowerRoot p w) : ‖w - 1‖ < 1 := by
  obtain ⟨m, hm⟩ := hw
  induction m generalizing w with
  | zero => rw [pow_zero, pow_one] at hm; simp [hm]
  | succ m ih =>
    exact norm_sub_one_lt_one_of_norm_pow_prime_sub_one_lt_one
      (IsPPowerRoot.norm_eq_one (p := p) ⟨m + 1, hm⟩).le
      (ih (by rw [← pow_mul, ← pow_succ', hm]))

end NormBound

section TorsionChar

/-- The continuous $p$-adic torsion character $\phi_w : \mathbb{Z}_p \to K$, $x \mapsto w^x$,
associated to a $p$-power root of unity $w \in T_p(K)$. -/
@[expose] noncomputable def padicTorsionChar (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (w : K)
    (hw : IsPPowerRoot p w) : C(ℤ_[p], K) :=
  padicQPow p w hw.norm_sub_one_lt_one

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Definitional unfolding of `padicTorsionChar` as `PadicInt.padicQPow`. -/
theorem padicTorsionChar_def (w : K) (hw : IsPPowerRoot p w) :
    padicTorsionChar p w hw = padicQPow p w hw.norm_sub_one_lt_one := rfl

@[simp, grind =]
theorem padicTorsionChar_natCast (w : K) (hw : IsPPowerRoot p w) (n : ℕ) :
    padicTorsionChar p w hw (n : ℤ_[p]) = w ^ n :=
  padicQPow_natCast w hw.norm_sub_one_lt_one n

@[simp, grind =]
theorem padicTorsionChar_intCast (w : K) (hw : IsPPowerRoot p w) (z : ℤ) :
    padicTorsionChar p w hw (z : ℤ_[p]) = w ^ z :=
  padicQPow_intCast w hw.norm_sub_one_lt_one z

@[simp, grind =]
theorem padicTorsionChar_zero (w : K) (hw : IsPPowerRoot p w) :
    padicTorsionChar p w hw 0 = 1 :=
  padicQPow_zero w hw.norm_sub_one_lt_one

@[simp, grind =]
theorem padicTorsionChar_one_right (w : K) (hw : IsPPowerRoot p w) :
    padicTorsionChar p w hw 1 = w :=
  padicQPow_one_right w hw.norm_sub_one_lt_one

@[simp, grind =]
theorem padicTorsionChar_one_left {hw : IsPPowerRoot p (1 : K)} (x : ℤ_[p]) :
    padicTorsionChar p (1 : K) hw x = 1 :=
  padicQPow_one_left x

/-- Additive-to-multiplicative homomorphism property $\phi_w(x + y) = \phi_w(x) \phi_w(y)$. -/
theorem padicTorsionChar_add (w : K) (hw : IsPPowerRoot p w) (x y : ℤ_[p]) :
    padicTorsionChar p w hw (x + y) =
      padicTorsionChar p w hw x * padicTorsionChar p w hw y :=
  padicQPow_add w hw.norm_sub_one_lt_one x y

/-- Finite-sum multiplicativity $\phi_w(\sum_{i \in s} x_i) = \prod_{i \in s} \phi_w(x_i)$. -/
theorem padicTorsionChar_sum {ι : Type*} (w : K) (hw : IsPPowerRoot p w) (s : Finset ι)
    (xs : ι → ℤ_[p]) :
    padicTorsionChar p w hw (∑ i ∈ s, xs i) = ∏ i ∈ s, padicTorsionChar p w hw (xs i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, padicTorsionChar_add, ih, Finset.prod_insert hi]

/-- Every value $\phi_w(x)$ of `padicTorsionChar` has ultrametric norm $1$. -/
theorem norm_padicTorsionChar_eq_one (w : K) (hw : IsPPowerRoot p w) (x : ℤ_[p]) :
    ‖padicTorsionChar p w hw x‖ = 1 := by
  obtain ⟨m, hm⟩ := (isPPowerRoot_def p w).mp hw
  have hpow : (padicTorsionChar p w hw x) ^ (p ^ m) = 1 := by
    rw [padicTorsionChar_def, ← padicQPow_mul_exp hw.norm_sub_one_lt_one (p ^ m)
      (hn := by rw [hm]; simp) x]
    simp [hm]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (pow_ne_zero m (Fact.out : p.Prime).ne_zero)).mp (by rw [← norm_pow, hpow, norm_one])

omit [IsUltrametricDist K] in
private lemma padicQPow_base_one {u : K} (hu : u = 1) (h : ‖u - 1‖ < 1) (y : ℤ_[p]) :
    padicQPow p u h y = 1 := by
  subst hu; exact padicQPow_one_left y

/-- Periodicity modulo $p^m$: if $w^{p^m} = 1$, then $\phi_w(x + p^m y) = \phi_w(x)$ for all
$x, y \in \mathbb{Z}_p$. -/
theorem padicTorsionChar_add_p_pow_mul {w : K} (hw : IsPPowerRoot p w) {m : ℕ}
    (hm : w ^ (p ^ m) = 1) (x y : ℤ_[p]) :
    padicTorsionChar p w hw (x + (p : ℤ_[p]) ^ m * y) = padicTorsionChar p w hw x := by
  rw [padicTorsionChar_add]
  have hzpow : w ^ ((p ^ m : ℕ) : ℤ) = 1 := by rw [zpow_natCast, hm]
  have hcast : ((p : ℤ_[p]) ^ m : ℤ_[p]) = (((p ^ m : ℕ) : ℤ) : ℤ_[p]) := by push_cast; rfl
  have hz : padicTorsionChar p w hw ((p : ℤ_[p]) ^ m * y) = 1 := by
    rw [padicTorsionChar_def, hcast,
      ← padicQPow_zpow_left hw.norm_sub_one_lt_one ((p ^ m : ℕ) : ℤ)
        (hm := by rw [hzpow]; simp) y]
    exact padicQPow_base_one hzpow _ y
  rw [hz, mul_one]

/-- For every $p$-power root of unity $w \in T_p(K)$, $\phi_w : \mathbb{Z}_p \to K$ is locally
constant. -/
theorem isLocallyConstant_padicTorsionChar (w : K) (hw : IsPPowerRoot p w) :
    IsLocallyConstant (padicTorsionChar p w hw) := by
  obtain ⟨m, hm⟩ := (isPPowerRoot_def p w).mp hw
  rw [IsLocallyConstant.iff_eventually_eq]; intro x
  have hpos : (0 : ℝ) < ‖(p : ℤ_[p]) ^ m‖ := by
    rw [PadicInt.norm_p_pow]; exact zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  obtain ⟨z, hz⟩ := PadicInt.dvd_of_norm_le hy.le
  rw [show y = x + (p : ℤ_[p]) ^ m * z by linear_combination hz]
  exact padicTorsionChar_add_p_pow_mul hw hm x z

end TorsionChar

end PPowerRoots

/-! ### 3. Signed fermionic weight $(-1)^{x+1}(B/A)^x$, sharpness, and generating integrals -/

section SignedFermionicWeight

section DefsAndBasic

/-- Continuous signed fermionic power weight $y \mapsto -(-(B / A))^y$ on $\mathbb{Z}_p$ for
$\lVert B / A + 1 \rVert < 1$, interpolating $(-1)^{n+1} (B / A)^n$ on $\mathbb{N}$. -/
@[expose] noncomputable def fermionicSignedPow (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (A B : K) (hBA : ‖B / A + 1‖ < 1) :
    C(ℤ_[p], K) :=
  -padicQPow p (-(B / A)) (by rwa [show -(B / A) - 1 = -(B / A + 1) by ring, norm_neg])

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [CompleteSpace K]

/-- Definitional unfolding of `fermionicSignedPow`. -/
theorem fermionicSignedPow_def (A B : K) (hBA : ‖B / A + 1‖ < 1) :
    fermionicSignedPow p A B hBA =
      -padicQPow p (-(B / A)) (by rwa [show -(B / A) - 1 = -(B / A + 1) by ring, norm_neg]) := rfl

@[simp, grind =]
theorem fermionicSignedPow_natCast (A B : K) (hBA : ‖B / A + 1‖ < 1) (n : ℕ) :
    fermionicSignedPow p A B hBA (n : ℤ_[p]) = (-1 : K) ^ (n + 1) * (B / A) ^ n := by
  rw [fermionicSignedPow_def, ContinuousMap.neg_apply, padicQPow_natCast,
    neg_eq_neg_one_mul (B / A), mul_pow, pow_succ', ← neg_mul, neg_one_mul]

@[simp, grind =]
theorem fermionicSignedPow_zero (A B : K) (hBA : ‖B / A + 1‖ < 1) :
    fermionicSignedPow p A B hBA 0 = -1 := by
  simpa using fermionicSignedPow_natCast (p := p) A B hBA 0

/-- Unit-shift recurrence `fermionicSignedPow p A B hBA (y + 1) = -(B / A) * fermionicSignedPow y`.
-/
theorem fermionicSignedPow_add_one (A B : K) (hBA : ‖B / A + 1‖ < 1) (y : ℤ_[p]) :
    fermionicSignedPow p A B hBA (y + 1) = -(B / A) * fermionicSignedPow p A B hBA y := by
  rw [fermionicSignedPow_def, ContinuousMap.neg_apply, ContinuousMap.neg_apply,
    padicQPow_add, padicQPow_one_right]; ring

/-- Product of $h$ coordinates of `fermionicSignedPow` equals
$(-1)^h \cdot (-(B / A))^{\sum_i x_i}$. -/
theorem prod_fermionicSignedPow_eq {h : ℕ} (A B : K) (hBA : ‖B / A + 1‖ < 1)
    (xs : Fin h → ℤ_[p]) :
    ∏ i : Fin h, fermionicSignedPow p A B hBA (xs i) =
      (-1 : K) ^ h * padicQPow p (-(B / A))
        (by rwa [show -(B / A) - 1 = -(B / A + 1) by ring, norm_neg]) (∑ i : Fin h, xs i) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih, fermionicSignedPow_def, ContinuousMap.neg_apply,
      padicQPow_add, pow_succ']; ring

/-- On natural-number tuples $n_0, \dots, n_{h-1} \in \mathbb{N}$, the $h$-fold product of
`fermionicSignedPow` evaluates to $(-1)^{\sum_i n_i + h} (B / A)^{\sum_i n_i}$. -/
theorem prod_fermionicSignedPow_natCast {h : ℕ} (A B : K) (hBA : ‖B / A + 1‖ < 1)
    (ns : Fin h → ℕ) :
    (∏ i : Fin h, fermionicSignedPow p A B hBA (ns i : ℤ_[p])) =
      (-1 : K) ^ (∑ i : Fin h, ns i + h) * (B / A) ^ (∑ i : Fin h, ns i) := by
  rw [prod_fermionicSignedPow_eq, ← Nat.cast_sum, padicQPow_natCast, neg_eq_neg_one_mul (B / A),
    mul_pow, ← mul_assoc, ← pow_add, add_comm h]

end DefsAndBasic

section SharpnessDiscontinuity

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- Discontinuity sharpness witness: for any odd prime $p \ne 2$ and normed field extension
$K / \mathbb{Q}_p$, there is no continuous map $g \in C(\mathbb{Z}_p, K)$ satisfying
$g(n) = (-1)^n$ for every $n \in \mathbb{N}$. -/
theorem not_exists_continuous_natCast_neg_one_pow (hp2 : p ≠ 2) :
    ¬ ∃ g : C(ℤ_[p], K), ∀ n : ℕ, g (n : ℤ_[p]) = (-1 : K) ^ n := by
  rintro ⟨g, hg⟩
  have hp0 : Tendsto (fun N : ℕ ↦ ((p ^ N : ℕ) : ℤ_[p])) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Nat.cast_pow, norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (norm_nonneg _) PadicInt.norm_p_lt_one
  have hlim1 : Tendsto (fun N : ℕ ↦ g ((p ^ N : ℕ) : ℤ_[p])) atTop (𝓝 (1 : K)) := by
    have h0 : g 0 = 1 := by simpa using hg 0
    have hc := (g.continuous.tendsto 0).comp hp0
    rwa [h0] at hc
  have hlim_neg1 : Tendsto (fun N : ℕ ↦ g ((p ^ N : ℕ) : ℤ_[p])) atTop (𝓝 (-1 : K)) :=
    tendsto_const_nhds.congr fun N ↦ by
      rw [hg (p ^ N), ((hp.out.odd_of_ne_two hp2).pow (n := N)).neg_one_pow]
  have heq : (1 : K) = -1 := tendsto_nhds_unique hlim1 hlim_neg1
  exact norm_ne_zero_iff.mp (by rw [norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
    (by linear_combination heq : (2 : K) = 0)

end SharpnessDiscontinuity

end SignedFermionicWeight

/-! ### 4. Twisted exponential kernels, closed-form generating integrals, and moment series -/

section TwistedExponentialIntegrals

section RadiusHelpers

private lemma norm_lt_of_max_mul_lt_expRadius {p : ℕ} {K : Type*} [NormedField K] {x t : K}
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) : ‖t‖ < Padic.expRadius p :=
  (le_mul_of_one_le_left (norm_nonneg t) (le_max_left 1 ‖x‖)).trans_lt ht

private lemma norm_padicInt_coe_le_one {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (y : ℤ_[p]) : ‖algebraMap ℚ_[p] K (y : ℚ_[p])‖ ≤ 1 := by
  rw [norm_algebraMap']; exact y.norm_le_one

private lemma norm_sum_padicInt_coe_le_one {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {h : ℕ} (xs : Fin h → ℤ_[p]) :
    ‖∑ i : Fin h, algebraMap ℚ_[p] K (xs i : ℚ_[p])‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦
    norm_padicInt_coe_le_one (xs i)

private lemma norm_add_sum_padicInt_coe_le {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (x : K) {h : ℕ} (xs : Fin h → ℤ_[p]) :
    ‖x + ∑ i : Fin h, algebraMap ℚ_[p] K (xs i : ℚ_[p])‖ ≤ max 1 ‖x‖ :=
  (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (le_max_right 1 ‖x‖) ((norm_sum_padicInt_coe_le_one xs).trans (le_max_left 1 ‖x‖)))

private lemma norm_pow_div_factorial_le_ratio {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (t : K) (n : ℕ) :
    ‖t ^ n / (n.factorial : K)‖ ≤ (‖t‖ / Padic.expRadius p) ^ n := by
  rw [norm_div, norm_pow, div_eq_mul_inv, div_pow, ← norm_inv,
    show ‖t‖ ^ n * ‖((n.factorial : K)⁻¹)‖ = (‖t‖ ^ n / Padic.expRadius p ^ n) *
      (‖((n.factorial : K)⁻¹)‖ * Padic.expRadius p ^ n) by
      field_simp [(Padic.expRadius_pos (p := p)).ne']]
  exact mul_le_of_le_one_right (div_nonneg (by positivity) (pow_nonneg Padic.expRadius_pos.le _))
    (Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) n)

private lemma prod_exp_padicInt_coe_mul {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {t : K}
    (ht : ‖t‖ < Padic.expRadius p) :
    ∀ (m : ℕ) (xs : Fin m → ℤ_[p]),
      ∏ i : Fin m, Padic.exp (algebraMap ℚ_[p] K (xs i : ℚ_[p]) * t) =
        Padic.exp ((∑ i : Fin m, algebraMap ℚ_[p] K (xs i : ℚ_[p])) * t)
  | 0, _ => by simp
  | m + 1, xs => by
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ,
      prod_exp_padicInt_coe_mul ht m (fun j : Fin m ↦ xs j.succ)]
    have hhead : ‖algebraMap ℚ_[p] K (xs 0 : ℚ_[p]) * t‖ < Padic.expRadius p := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg t) (norm_padicInt_coe_le_one (xs 0))).trans_lt ht
    have htail : ‖(∑ j : Fin m, algebraMap ℚ_[p] K (xs j.succ : ℚ_[p])) * t‖ < Padic.expRadius p :=
      by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg t)
        (norm_sum_padicInt_coe_le_one (fun j : Fin m ↦ xs j.succ))).trans_lt ht
    rw [← Padic.exp_add hhead htail, add_mul]

end RadiusHelpers

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- For $w \in T_p(K)$, $\lVert B / A + 1 \rVert < 1$, and $\lVert t \rVert < r_p$, the effective
ratio $w (-(B / A)) \exp(t)$ lies in the open unit ball around $1$. -/
theorem norm_torsion_neg_div_mul_exp_sub_one_lt_one {w A B t : K} (hw : IsPPowerRoot p w)
    (hBA : ‖B / A + 1‖ < 1) (ht : ‖t‖ < Padic.expRadius p) :
    ‖w * (-(B / A)) * Padic.exp t - 1‖ < 1 := by
  have hexp : ‖Padic.exp t - 1‖ < 1 :=
    (Padic.norm_exp_sub_one_eq ht).trans_lt (ht.trans Padic.expRadius_lt_one)
  have hneg : ‖-(B / A) - 1‖ < 1 := by
    rwa [show -(B / A) - 1 = -(B / A + 1) by ring, norm_neg]
  exact norm_mul_sub_one_lt_one (norm_mul_sub_one_lt_one hw.norm_sub_one_lt_one hneg) hexp

/-- Nonvanishing of the twisted generating denominator $w B \exp(t) - A \ne 0$ for odd prime
$p \ne 2$, $w \in T_p(K)$, $A \ne 0$, $\lVert B / A + 1 \rVert < 1$, and $\lVert t \rVert < r_p$. -/
theorem torsion_mul_exp_sub_ne_zero (hp2 : p ≠ 2) {w A B t : K} (hw : IsPPowerRoot p w)
    (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1) (ht : ‖t‖ < Padic.expRadius p) :
    w * B * Padic.exp t - A ≠ 0 := by
  have h1u : 1 + w * (-(B / A)) * Padic.exp t ≠ 0 := by
    simpa only [zpow_one] using one_add_zpow_ne_zero hp2
      (norm_torsion_neg_div_mul_exp_sub_one_lt_one hw hBA ht) 1
  rw [show w * B * Padic.exp t - A = -A * (1 + w * (-(B / A)) * Padic.exp t) by
    field_simp [hA]; ring]
  exact mul_ne_zero (neg_ne_zero.mpr hA) h1u

/-- Continuous single-variable twisted fermionic exponential integrand
$y \mapsto \phi_w(y) \cdot (-(-(B/A))^y) \cdot \exp((x + y) t)$ on $\mathbb{Z}_p$ when
$\max(1, \lVert x \rVert) \lVert t \rVert < r_p$. -/
@[expose] noncomputable def twistedFermionicExpCont {w A B x t : K} (hw : IsPPowerRoot p w)
    (hBA : ‖B / A + 1‖ < 1) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) : C(ℤ_[p], K) :=
  padicTorsionChar p w hw * fermionicSignedPow p A B hBA *
    ⟨fun y : ℤ_[p] ↦ Padic.exp ((x + algebraMap ℚ_[p] K (y : ℚ_[p])) * t),
      (Padic.contDiffOne_exp_add (p := p) ht).continuous⟩

theorem twistedFermionicExpCont_def {w A B x t : K} (hw : IsPPowerRoot p w)
    (hBA : ‖B / A + 1‖ < 1) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    twistedFermionicExpCont hw hBA ht =
      padicTorsionChar p w hw * fermionicSignedPow p A B hBA *
        ⟨fun y : ℤ_[p] ↦ Padic.exp ((x + algebraMap ℚ_[p] K (y : ℚ_[p])) * t),
          (Padic.contDiffOne_exp_add (p := p) ht).continuous⟩ := rfl

@[simp, grind =]
theorem twistedFermionicExpCont_apply {w A B x t : K} (hw : IsPPowerRoot p w)
    (hBA : ‖B / A + 1‖ < 1) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) (y : ℤ_[p]) :
    twistedFermionicExpCont hw hBA ht y =
      padicTorsionChar p w hw y * fermionicSignedPow p A B hBA y *
        Padic.exp ((x + algebraMap ℚ_[p] K (y : ℚ_[p])) * t) := rfl

/-- Closed-form fermionic $p$-adic integral of `twistedFermionicExpCont`: for an
odd prime $p \ne 2$, $w \in T_p(K)$, $A \ne 0$, $\lVert B / A + 1 \rVert < 1$, and
$\max(1, \lVert x \rVert) \lVert t \rVert < r_p$,
$\int_{\mathbb{Z}_p} \phi_w(y) \cdot (-(-(B/A))^y) \cdot \exp((x + y) t)\, d\mu_{-1}(y) =
\frac{2 A}{w B \exp(t) - A} \exp(x t)$. -/
theorem fermionicIntegral_twistedFermionicExpCont (hp2 : p ≠ 2) {w A B x t : K}
    (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    fermionicIntegral p hp2 (K := K) (twistedFermionicExpCont hw hBA ht) =
      (2 * A / (w * B * Padic.exp t - A)) * Padic.exp (x * t) := by
  have ht_only : ‖t‖ < Padic.expRadius p := norm_lt_of_max_mul_lt_expRadius ht
  set F := twistedFermionicExpCont hw hBA ht
  have hsh := fermionicIntegral_shift_add hp2 (K := K) F
  have hcomp : F.comp ⟨fun y ↦ y + 1, by fun_prop⟩ = (w * (-(B / A)) * Padic.exp t) • F := by
    ext y
    have hy1 : ‖(x + algebraMap ℚ_[p] K (y : ℚ_[p])) * t‖ < Padic.expRadius p := by
      rw [norm_mul]
      have hxy : ‖x + algebraMap ℚ_[p] K (y : ℚ_[p])‖ ≤ max 1 ‖x‖ :=
        (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (le_max_right 1 ‖x‖) ((norm_padicInt_coe_le_one y).trans (le_max_left 1 ‖x‖)))
      exact (mul_le_mul_of_nonneg_right hxy (norm_nonneg t)).trans_lt ht
    simp only [F, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      twistedFermionicExpCont_apply, smul_eq_mul]
    rw [padicTorsionChar_add, padicTorsionChar_one_right, fermionicSignedPow_add_one,
      PadicInt.coe_add, PadicInt.coe_one, map_add, map_one,
      show (x + (algebraMap ℚ_[p] K (y : ℚ_[p]) + 1)) * t =
        (x + algebraMap ℚ_[p] K (y : ℚ_[p])) * t + t by ring,
      Padic.exp_add hy1 ht_only]; ring
  have h0 : F 0 = -Padic.exp (x * t) := by simp [F]
  rw [hcomp, map_smul, h0, smul_eq_mul, smul_eq_mul] at hsh
  rw [div_mul_eq_mul_div, eq_div_iff (torsion_mul_exp_sub_ne_zero hp2 hw hA hBA ht_only)]
  have hmulA := congrArg ((-A) * ·) (show (1 + w * (-(B / A)) * Padic.exp t) *
      fermionicIntegral p hp2 (K := K) F = -(2 * Padic.exp (x * t)) by linear_combination hsh)
  rw [show (-A) * ((1 + w * (-(B / A)) * Padic.exp t) * fermionicIntegral p hp2 (K := K) F) =
      fermionicIntegral p hp2 (K := K) F * (w * B * Padic.exp t - A) by
    field_simp [hA]; ring] at hmulA
  linear_combination hmulA

/-- Scaled single-variable closed-form generating integral:
$A^{-1} (t / 2)^k \int_{\mathbb{Z}_p} \phi_w(y) \cdot (-(-(B/A))^y) \cdot \exp((x + y) t)\,
d\mu_{-1}(y) = \frac{2 (t / 2)^k}{w B \exp(t) - A} \exp(x t)$. -/
theorem scaled_fermionicIntegral_twistedFermionicExpCont (hp2 : p ≠ 2) {w A B x t : K} (k : ℕ)
    (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    A⁻¹ * (t / 2) ^ k *
        fermionicIntegral p hp2 (K := K) (twistedFermionicExpCont hw hBA ht) =
      (2 * (t / 2) ^ k / (w * B * Padic.exp t - A)) * Padic.exp (x * t) := by
  rw [fermionicIntegral_twistedFermionicExpCont hp2 hw hA hBA ht]
  have hden := torsion_mul_exp_sub_ne_zero hp2 hw hA hBA (norm_lt_of_max_mul_lt_expRadius ht)
  field_simp [hA, hden]

/-- Continuity of $(x_0, \dots, x_{h-1}) \mapsto \exp((x + \sum_{i=0}^{h-1} x_i) t)$ on
$\mathbb{Z}_p^h$ when $\max(1, \lVert x \rVert) \lVert t \rVert < r_p$. -/
theorem continuous_exp_add_sum (h : ℕ) {x t : K} (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    Continuous (fun xs : Fin h → ℤ_[p] ↦
      Padic.exp ((x + ∑ i : Fin h, algebraMap ℚ_[p] K (xs i : ℚ_[p])) * t)) := by
  have ht_only : ‖t‖ < Padic.expRadius p := norm_lt_of_max_mul_lt_expRadius ht
  have hxt : ‖x * t‖ < Padic.expRadius p := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 ‖x‖) (norm_nonneg t)).trans_lt ht
  have h0 : max 1 ‖(0 : K)‖ * ‖t‖ < Padic.expRadius p := by simpa using ht_only
  let e1 : C(ℤ_[p], K) := ⟨fun y : ℤ_[p] ↦ Padic.exp (algebraMap ℚ_[p] K (y : ℚ_[p]) * t), by
    simpa only [zero_add] using (Padic.contDiffOne_exp_add (p := p) h0).continuous⟩
  have hprod_c : Continuous (fun xs : Fin h → ℤ_[p] ↦
      Padic.exp (x * t) * ∏ i : Fin h, e1 (xs i)) :=
    continuous_const.mul (continuous_finsetProd Finset.univ fun i _ ↦
      e1.continuous.comp (continuous_apply i))
  refine hprod_c.congr fun xs ↦ ?_
  have hsum_rad : ‖(∑ i : Fin h, algebraMap ℚ_[p] K (xs i : ℚ_[p])) * t‖ < Padic.expRadius p := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg t) (norm_sum_padicInt_coe_le_one xs)).trans_lt ht_only
  change Padic.exp (x * t) * ∏ i : Fin h, Padic.exp (algebraMap ℚ_[p] K (xs i : ℚ_[p]) * t) = _
  rw [prod_exp_padicInt_coe_mul ht_only h xs, ← Padic.exp_add hxt hsum_rad, add_mul]

/-- Continuous $h$-variable twisted fermionic exponential integrand on $\mathbb{Z}_p^h$. -/
@[expose]
noncomputable def multiTwistedFermionicExpCont (h : ℕ) {w A B x t : K} (hw : IsPPowerRoot p w)
    (hBA : ‖B / A + 1‖ < 1) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) : C(Fin h → ℤ_[p], K) :=
  ⟨fun xs : Fin h → ℤ_[p] ↦
      padicTorsionChar p w hw (∑ i : Fin h, xs i) *
        (∏ i : Fin h, fermionicSignedPow p A B hBA (xs i)) *
        Padic.exp ((x + ∑ i : Fin h, algebraMap ℚ_[p] K (xs i : ℚ_[p])) * t),
    (((padicTorsionChar p w hw).continuous.comp
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)).mul
      (continuous_finsetProd Finset.univ fun i _ ↦
        (fermionicSignedPow p A B hBA).continuous.comp (continuous_apply i))).mul
      (continuous_exp_add_sum h ht)⟩

theorem multiTwistedFermionicExpCont_def (h : ℕ) {w A B x t : K} (hw : IsPPowerRoot p w)
    (hBA : ‖B / A + 1‖ < 1) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    multiTwistedFermionicExpCont h hw hBA ht =
      ⟨fun xs : Fin h → ℤ_[p] ↦
          padicTorsionChar p w hw (∑ i : Fin h, xs i) *
            (∏ i : Fin h, fermionicSignedPow p A B hBA (xs i)) *
            Padic.exp ((x + ∑ i : Fin h, algebraMap ℚ_[p] K (xs i : ℚ_[p])) * t),
        (((padicTorsionChar p w hw).continuous.comp
          (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)).mul
          (continuous_finsetProd Finset.univ fun i _ ↦
            (fermionicSignedPow p A B hBA).continuous.comp (continuous_apply i))).mul
          (continuous_exp_add_sum h ht)⟩ := rfl

@[simp, grind =]
theorem multiTwistedFermionicExpCont_apply (h : ℕ) {w A B x t : K} (hw : IsPPowerRoot p w)
    (hBA : ‖B / A + 1‖ < 1) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) (xs : Fin h → ℤ_[p]) :
    multiTwistedFermionicExpCont h hw hBA ht xs =
      padicTorsionChar p w hw (∑ i : Fin h, xs i) *
        (∏ i : Fin h, fermionicSignedPow p A B hBA (xs i)) *
        Padic.exp ((x + ∑ i : Fin h, algebraMap ℚ_[p] K (xs i : ℚ_[p])) * t) := rfl

/-- Closed-form $h$-fold iterated fermionic integral of
`multiTwistedFermionicExpCont`:
$I_{-1}^{(h)}(\mathrm{multiTwistedFermionicExpCont}) =
\left(\frac{2 A}{w B \exp(t) - A}\right)^h \exp(x t)$. -/
theorem iteratedFermionicIntegral_multiTwistedFermionicExpCont (hp2 : p ≠ 2) (h : ℕ)
    {w A B x t : K} (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    iteratedFermionicIntegral p hp2 (K := K) h (multiTwistedFermionicExpCont h hw hBA ht) =
      (2 * A / (w * B * Padic.exp t - A)) ^ h * Padic.exp (x * t) := by
  have ht_only : ‖t‖ < Padic.expRadius p := norm_lt_of_max_mul_lt_expRadius ht
  have hxt : ‖x * t‖ < Padic.expRadius p := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 ‖x‖) (norm_nonneg t)).trans_lt ht
  have h0 : max 1 ‖(0 : K)‖ * ‖t‖ < Padic.expRadius p := by simpa using ht_only
  let g : Fin h → C(ℤ_[p], K) := fun _ ↦ twistedFermionicExpCont hw hBA h0
  have hmap_eq : multiTwistedFermionicExpCont h hw hBA ht =
      Padic.exp (x * t) • ⟨fun xs : Fin h → ℤ_[p] ↦ ∏ i : Fin h, g i (xs i),
        continuous_finsetProd Finset.univ fun i _ ↦
          (g i).continuous.comp (continuous_apply i)⟩ := by
    ext xs
    simp only [multiTwistedFermionicExpCont_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
      smul_eq_mul, g, twistedFermionicExpCont_apply, zero_add]
    have hsum_rad : ‖(∑ i : Fin h, algebraMap ℚ_[p] K (xs i : ℚ_[p])) * t‖ < Padic.expRadius p := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg t)
        (norm_sum_padicInt_coe_le_one xs)).trans_lt ht_only
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← padicTorsionChar_sum,
      prod_exp_padicInt_coe_mul ht_only h xs, add_mul, Padic.exp_add hxt hsum_rad]; ring
  rw [hmap_eq, map_smul, iteratedFermionicIntegral_prod hp2 h g, smul_eq_mul]
  simp only [g, fermionicIntegral_twistedFermionicExpCont hp2 hw hA hBA h0, zero_mul,
    Padic.exp_zero, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Scaled $h$-fold iterated closed-form generating integral:
$A^{-h} (t / 2)^{k h} I_{-1}^{(h)}(\mathrm{multiTwistedFermionicExpCont}) =
\left(\frac{2 (t / 2)^k}{w B \exp(t) - A}\right)^h \exp(x t)$. -/
theorem scaled_iteratedFermionicIntegral_multiTwistedFermionicExpCont (hp2 : p ≠ 2) (h k : ℕ)
    {w A B x t : K} (hw : IsPPowerRoot p w) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    A⁻¹ ^ h * (t / 2) ^ (k * h) *
        iteratedFermionicIntegral p hp2 (K := K) h (multiTwistedFermionicExpCont h hw hBA ht) =
      (2 * (t / 2) ^ k / (w * B * Padic.exp t - A)) ^ h * Padic.exp (x * t) := by
  rw [iteratedFermionicIntegral_multiTwistedFermionicExpCont hp2 h hw hA hBA ht, pow_mul,
    ← mul_assoc, ← mul_pow, ← mul_pow]
  have hden := torsion_mul_exp_sub_ne_zero hp2 hw hA hBA (norm_lt_of_max_mul_lt_expRadius ht)
  congr 1; congr 1; field_simp [hA, hden]

/-- Continuous $h$-variable twisted polynomial moment integrand on $\mathbb{Z}_p^h$. -/
@[expose] noncomputable def multiTwistedPowCont (h : ℕ) (w A B x : K) (hw : IsPPowerRoot p w)
    (hBA : ‖B / A + 1‖ < 1) (n : ℕ) : C(Fin h → ℤ_[p], K) :=
  ⟨fun xs : Fin h → ℤ_[p] ↦
      padicTorsionChar p w hw (∑ i : Fin h, xs i) *
        (∏ i : Fin h, fermionicSignedPow p A B hBA (xs i)) *
        (x + ∑ i : Fin h, algebraMap ℚ_[p] K (xs i : ℚ_[p])) ^ n,
    (((padicTorsionChar p w hw).continuous.comp
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)).mul
      (continuous_finsetProd Finset.univ fun i _ ↦
        (fermionicSignedPow p A B hBA).continuous.comp (continuous_apply i))).mul
      ((continuous_const.add (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_algebraMap ℚ_[p] K).comp
          (PadicInt.isEmbedding_coe_ringHom.continuous.comp (continuous_apply i)))).pow n)⟩

theorem multiTwistedPowCont_def (h : ℕ) (w A B x : K) (hw : IsPPowerRoot p w)
    (hBA : ‖B / A + 1‖ < 1) (n : ℕ) :
    multiTwistedPowCont h w A B x hw hBA n =
      ⟨fun xs : Fin h → ℤ_[p] ↦
          padicTorsionChar p w hw (∑ i : Fin h, xs i) *
            (∏ i : Fin h, fermionicSignedPow p A B hBA (xs i)) *
            (x + ∑ i : Fin h, algebraMap ℚ_[p] K (xs i : ℚ_[p])) ^ n,
        (((padicTorsionChar p w hw).continuous.comp
          (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)).mul
          (continuous_finsetProd Finset.univ fun i _ ↦
            (fermionicSignedPow p A B hBA).continuous.comp (continuous_apply i))).mul
          ((continuous_const.add (continuous_finsetSum Finset.univ fun i _ ↦
            (continuous_algebraMap ℚ_[p] K).comp
              (PadicInt.isEmbedding_coe_ringHom.continuous.comp (continuous_apply i)))).pow n)⟩ :=
  rfl

@[simp, grind =]
theorem multiTwistedPowCont_apply (h : ℕ) (w A B x : K) (hw : IsPPowerRoot p w)
    (hBA : ‖B / A + 1‖ < 1) (n : ℕ) (xs : Fin h → ℤ_[p]) :
    multiTwistedPowCont h w A B x hw hBA n xs =
      padicTorsionChar p w hw (∑ i : Fin h, xs i) *
        (∏ i : Fin h, fermionicSignedPow p A B hBA (xs i)) *
        (x + ∑ i : Fin h, algebraMap ℚ_[p] K (xs i : ℚ_[p])) ^ n := rfl

/-- Continuous single-variable twisted polynomial moment integrand on $\mathbb{Z}_p$. -/
@[expose] noncomputable def twistedPowCont (w A B x : K) (hw : IsPPowerRoot p w)
    (hBA : ‖B / A + 1‖ < 1) (n : ℕ) : C(ℤ_[p], K) :=
  padicTorsionChar p w hw * fermionicSignedPow p A B hBA *
    ⟨fun y : ℤ_[p] ↦ (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n,
      (continuous_const.add ((continuous_algebraMap ℚ_[p] K).comp
        PadicInt.isEmbedding_coe_ringHom.continuous)).pow n⟩

theorem twistedPowCont_def (w A B x : K) (hw : IsPPowerRoot p w)
    (hBA : ‖B / A + 1‖ < 1) (n : ℕ) :
    twistedPowCont w A B x hw hBA n =
      padicTorsionChar p w hw * fermionicSignedPow p A B hBA *
        ⟨fun y : ℤ_[p] ↦ (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n,
          (continuous_const.add ((continuous_algebraMap ℚ_[p] K).comp
            PadicInt.isEmbedding_coe_ringHom.continuous)).pow n⟩ := rfl

@[simp, grind =]
theorem twistedPowCont_apply (w A B x : K) (hw : IsPPowerRoot p w)
    (hBA : ‖B / A + 1‖ < 1) (n : ℕ) (y : ℤ_[p]) :
    twistedPowCont w A B x hw hBA n y =
      padicTorsionChar p w hw y * fermionicSignedPow p A B hBA y *
        (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n := rfl

private lemma norm_fermionicSignedPow_apply_le (A B : K) (hBA : ‖B / A + 1‖ < 1) (y : ℤ_[p]) :
    ‖fermionicSignedPow p A B hBA y‖ ≤ 1 := by
  rw [fermionicSignedPow_def, ContinuousMap.neg_apply, norm_neg, padicQPow_apply]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun k ↦ ?_
  rw [norm_mul, norm_pow]
  have hneg : ‖-(B / A) - 1‖ ≤ 1 := by
    rw [show -(B / A) - 1 = -(B / A + 1) by ring, norm_neg]; exact hBA.le
  exact (mul_le_of_le_one_left (by positivity)
    (TauCeti.norm_padicIntAlgebraMap_le_one _)).trans (pow_le_one₀ (norm_nonneg _) hneg)

private lemma norm_multiTwistedPowCont_le (h : ℕ) (w A B x : K) (hw : IsPPowerRoot p w)
    (hBA : ‖B / A + 1‖ < 1) (n : ℕ) :
    ‖multiTwistedPowCont h w A B x hw hBA n‖ ≤ (max 1 ‖x‖) ^ n := by
  refine (ContinuousMap.norm_le _ (pow_nonneg (zero_le_one.trans (le_max_left 1 ‖x‖)) n)).mpr
    fun xs ↦ ?_
  rw [multiTwistedPowCont_apply, norm_mul, norm_mul, norm_padicTorsionChar_eq_one, one_mul,
    norm_pow]
  have hprod : ‖∏ i : Fin h, fermionicSignedPow p A B hBA (xs i)‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦
      norm_fermionicSignedPow_apply_le A B hBA (xs i)
  exact (mul_le_of_le_one_left (by positivity) hprod).trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_sum_padicInt_coe_le x xs) n)

/-- Termwise $h$-fold moment power-series `HasSum` expansion of
`iteratedFermionicIntegral p hp2 h (multiTwistedFermionicExpCont h hw hBA ht)` inside
$\max(1, \lVert x \rVert) \lVert t \rVert < r_p$. -/
theorem hasSum_iteratedFermionicIntegral_multiTwistedPowCont (hp2 : p ≠ 2) (h : ℕ)
    {w A B x t : K} (hw : IsPPowerRoot p w) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦
        iteratedFermionicIntegral p hp2 (K := K) h (multiTwistedPowCont h w A B x hw hBA n) *
          (t ^ n / (n.factorial : K)))
      (iteratedFermionicIntegral p hp2 (K := K) h (multiTwistedFermionicExpCont h hw hBA ht)) := by
  let term : ℕ → C(Fin h → ℤ_[p], K) :=
    fun n ↦ (t ^ n / (n.factorial : K)) • multiTwistedPowCont h w A B x hw hBA n
  have hrad_pos : 0 < Padic.expRadius p := Padic.expRadius_pos (p := p)
  set q : ℝ := max 1 ‖x‖ * ‖t‖ / Padic.expRadius p
  have hq0 : 0 ≤ q :=
    div_nonneg (mul_nonneg (zero_le_one.trans (le_max_left 1 ‖x‖)) (norm_nonneg t)) hrad_pos.le
  have hnorm_le : ∀ n : ℕ, ‖term n‖ ≤ q ^ n := fun n ↦ by
    rw [norm_smul]
    calc ‖t ^ n / (n.factorial : K)‖ * ‖multiTwistedPowCont h w A B x hw hBA n‖
        ≤ (‖t‖ / Padic.expRadius p) ^ n * (max 1 ‖x‖) ^ n :=
          mul_le_mul (norm_pow_div_factorial_le_ratio t n)
            (norm_multiTwistedPowCont_le h w A B x hw hBA n) (norm_nonneg _) (by positivity)
      _ = q ^ n := by rw [← mul_pow]; congr 1; ring
  have hsum : Summable term :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one hq0 ((div_lt_one hrad_pos).mpr ht))
      hnorm_le
  have htsum_eq : ∑' n : ℕ, term n = multiTwistedFermionicExpCont h hw hBA ht := by
    ext xs
    have hpt : (∑' n : ℕ, term n) xs = ∑' n : ℕ, term n xs :=
      (ContinuousMap.evalCLM K xs).map_tsum hsum
    rw [hpt, multiTwistedFermionicExpCont_apply, Padic.exp_def, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by
      simp only [term, ContinuousMap.smul_apply, multiTwistedPowCont_apply, smul_eq_mul,
        div_eq_mul_inv, mul_pow]; ring
  have hhas := (iteratedFermionicIntegral p hp2 (K := K) h).hasSum hsum.hasSum
  rw [htsum_eq] at hhas
  exact hhas.congr_fun fun n ↦ by simp only [term, map_smul, smul_eq_mul, mul_comm]

/-- Termwise $h$-fold moment `tsum` identity for `multiTwistedFermionicExpCont`. -/
theorem iteratedFermionicIntegral_multiTwistedFermionicExpCont_eq_tsum (hp2 : p ≠ 2) (h : ℕ)
    {w A B x t : K} (hw : IsPPowerRoot p w) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    iteratedFermionicIntegral p hp2 (K := K) h (multiTwistedFermionicExpCont h hw hBA ht) =
      ∑' n : ℕ,
        iteratedFermionicIntegral p hp2 (K := K) h (multiTwistedPowCont h w A B x hw hBA n) *
          (t ^ n / (n.factorial : K)) :=
  (hasSum_iteratedFermionicIntegral_multiTwistedPowCont hp2 h hw hBA ht).tsum_eq.symm

/-- Single-variable moment `HasSum` expansion of
`fermionicIntegral p hp2 (twistedFermionicExpCont hw hBA ht)` inside
$\max(1, \lVert x \rVert) \lVert t \rVert < r_p$. -/
theorem hasSum_fermionicIntegral_twistedPowCont (hp2 : p ≠ 2) {w A B x t : K}
    (hw : IsPPowerRoot p w) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦
        fermionicIntegral p hp2 (K := K) (twistedPowCont w A B x hw hBA n) *
          (t ^ n / (n.factorial : K)))
      (fermionicIntegral p hp2 (K := K) (twistedFermionicExpCont hw hBA ht)) := by
  have h1 := hasSum_iteratedFermionicIntegral_multiTwistedPowCont hp2 1 hw hBA ht
  have hexp1 : iteratedFermionicIntegral p hp2 (K := K) 1 (multiTwistedFermionicExpCont 1 hw hBA ht)
      = fermionicIntegral p hp2 (K := K) (twistedFermionicExpCont hw hBA ht) := by
    rw [iteratedFermionicIntegral_one]; congr 1; ext y; simp
  have hpow1 : ∀ n : ℕ,
      iteratedFermionicIntegral p hp2 (K := K) 1 (multiTwistedPowCont 1 w A B x hw hBA n) =
        fermionicIntegral p hp2 (K := K) (twistedPowCont w A B x hw hBA n) := fun n ↦ by
    rw [iteratedFermionicIntegral_one]; congr 1; ext y; simp
  rw [hexp1] at h1
  exact h1.congr_fun fun n ↦ by rw [hpow1 n]

/-- Single-variable moment `tsum` expansion of
`fermionicIntegral p hp2 (twistedFermionicExpCont hw hBA ht)`. -/
theorem fermionicIntegral_twistedFermionicExpCont_eq_tsum (hp2 : p ≠ 2) {w A B x t : K}
    (hw : IsPPowerRoot p w) (hBA : ‖B / A + 1‖ < 1)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    fermionicIntegral p hp2 (K := K) (twistedFermionicExpCont hw hBA ht) =
      ∑' n : ℕ,
        fermionicIntegral p hp2 (K := K) (twistedPowCont w A B x hw hBA n) *
          (t ^ n / (n.factorial : K)) :=
  (hasSum_fermionicIntegral_twistedPowCont hp2 hw hBA ht).tsum_eq.symm

end TwistedExponentialIntegrals

end Papers.arxiv_1201_1315
