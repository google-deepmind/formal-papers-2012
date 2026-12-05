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

public import PaperLib.NumberTheory.Padics.FermionicDistribution
public import Papers.arxiv_1207_1834.EulerianGenFun
public import Papers.arxiv_1207_1834.FermionicShift
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Odd-Modulus Distribution Laws and Dirichlet-Character $p$-adic Exponential Integrals

This module formalizes the odd-modulus projective limits, odd-$d$ distribution relations for
Kim's fermionic $p$-adic $q$-integral, continuous $p$-adic lifts of Dirichlet characters, and the
Dirichlet-character $p$-adic exponential integral formula from Section 2 of Serkan Araci,
Mehmet Acikgoz, and Deyao Gao, *On the Dirichlet's type of Eulerian polynomials*
(`arXiv:1207.1834v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one`,
  `Papers.arxiv_1207_1834.tendsto_fermionicQSum_mul_odd_div`,
  `Papers.arxiv_1207_1834.tendsto_fermionicQSum_mul_odd`,
  `Papers.arxiv_1207_1834.fermionicQIntegral_distribution_odd`,
  `Papers.arxiv_1207_1834.fermionicQIntegral_inv_distribution_odd`: odd-$d$ projective limits
  and distribution relations for $I_{-q}$ and $I_{-q^{-1}}$ (for every odd $d \in \mathbb{N}$,
  including $p \mid d$).
* `Papers.arxiv_1207_1834.padicContinuousMap`,
  `Papers.arxiv_1207_1834.padicContinuousMap_def`,
  `Papers.arxiv_1207_1834.padicContinuousMap_apply`,
  `Papers.arxiv_1207_1834.padicContinuousMap_natCast`,
  `Papers.arxiv_1207_1834.padicContinuousMap_irrel`,
  `Papers.arxiv_1207_1834.padicContinuousMap_add_modulus`,
  `Papers.arxiv_1207_1834.padicContinuousMap_add_mul_modulus`: continuous $p$-adic lift of a
  Dirichlet character of modulus $d \mid p^r$ to $C(\mathbb{Z}_p, K)$.
* `Papers.arxiv_1207_1834.tendsto_fermionicQSum_inv_dirichlet_exp_odd`,
  `Papers.arxiv_1207_1834.fermionicQIntegral_inv_dirichlet_exp`,
  `Papers.arxiv_1207_1834.printed_eq10_counterexample_padic_three`: odd-$d$ projective limit of
  Dirichlet-weighted $p$-adic exponential $q$-sums (without requiring $d \mid p^r$), closed-form
  Dirichlet-character $p$-adic exponential integral for $d \mid p^r$, and a concrete $3$-adic
  counterexample to the printed $q^{d - l + 1}$ exponent.

## Source correspondence

- `main.tex` (`arXiv:1207.1834v1`):
  - Section 2, odd-$d$ distribution identities (`main.tex:472–495`):
    `tendsto_fermionicQSum_mul_odd_div`, `tendsto_fermionicQSum_mul_odd`,
    `fermionicQIntegral_distribution_odd`, `fermionicQIntegral_inv_distribution_odd`.
  - Section 2, Eq. (12) (`main.tex:496–505`): `padicContinuousMap`,
    `tendsto_fermionicQSum_inv_dirichlet_exp_odd`, `fermionicQIntegral_inv_dirichlet_exp`,
    `printed_eq10_counterexample_padic_three`. Note that the printed Eq. (12) writes
    $q^{d - l + 1}$ in place of $q^{d - 1 - l}$; at $p = d = 3$, $q = 4$, and $t = 0$ with the
    primitive quadratic character modulo $3$, the integral equals $-5 / 13$ while the printed
    sum equals $-80 / 13$ (`Papers.arxiv_1207_1834.printed_eq10_counterexample_padic_three`).
-/

public section

namespace Papers.arxiv_1207_1834

/-! ### 1. Odd-$d$ distribution relation for Kim's fermionic $p$-adic $q$-integral -/

private lemma qInt_two_eq {R : Type*} [Semiring R] (q : R) : QAnalogue.qInt q 2 = 1 + q := by
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]

private lemma sum_range_neg_pow_odd_eq {A : Type*} [CommRing A] (a : A) {M : ℕ} (hM : Odd M) :
    (1 + a) * ∑ ξ ∈ Finset.range M, (-a) ^ ξ = 1 + a ^ M := by
  have h := QAnalogue.one_sub_mul_qInt (-a) M
  rwa [sub_neg_eq_add, hM.neg_pow, sub_neg_eq_add, QAnalogue.qInt_def] at h

private lemma qInt_neg_odd_eq_div {A : Type*} [Field A] {u : A} (hu : 1 + u ≠ 0) {m : ℕ}
    (hm : Odd m) : QAnalogue.qInt (-u) m = (1 + u ^ m) / (1 + u) := by
  have h := QAnalogue.one_sub_mul_qInt (-u) m
  rw [sub_neg_eq_add, hm.neg_pow, sub_neg_eq_add] at h
  exact (eq_div_iff hu).mpr (by rw [mul_comm, h])

private lemma inv_qInt_neg_odd_eq_div {A : Type*} [Field A] {u : A} (hu : 1 + u ≠ 0) {m : ℕ}
    (hm : Odd m) : (QAnalogue.qInt (-u) m)⁻¹ = (1 + u) / (1 + u ^ m) := by
  rw [qInt_neg_odd_eq_div hu hm, inv_div]

private lemma sum_range_mul_split_nat {G : Type*} [AddCommMonoid G] (g : ℕ → G) (m n : ℕ) :
    ∑ x ∈ Finset.range (m * n), g x =
      ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range n, g (r + m * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (m * n) r]

/-- The open unit ball around $1$ in an ultrametric normed field is closed under natural
powers. -/
theorem norm_pow_sub_one_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K] {u : K}
    (hu : ‖u - 1‖ < 1) (n : ℕ) : ‖u ^ n - 1‖ < 1 := by
  simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hu n

private lemma one_add_pow_ne_zero_of_lt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1)
    (n : ℕ) : 1 + u ^ n ≠ 0 := by
  simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hu n

private lemma one_add_ne_zero_of_lt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1) :
    1 + u ≠ 0 := by
  simpa only [pow_one] using one_add_pow_ne_zero_of_lt hp2 hu 1

private lemma norm_div_one_add_pow_eq {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1)
    (n : ℕ) : ‖(1 + u) / (1 + u ^ n)‖ = 1 := by
  rw [norm_div,
    show ‖1 + u‖ = 1 by simpa only [zpow_one] using PadicInt.norm_one_add_zpow_eq_one hp2 hu 1,
    show ‖1 + u ^ n‖ = 1 by
      simpa only [zpow_natCast] using PadicInt.norm_one_add_zpow_eq_one hp2 hu n,
    div_one]

section OddQDistribution

open Filter Topology PadicInt

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- For odd $p \neq 2$, $\|q - 1\| < 1$, any odd $d \in \mathbb{N}$ (including $p \mid d$), and
$f \in C(\mathbb{Z}_p, E)$, $\frac{1 + q}{1 + q^{d p^N}} \sum_{x=0}^{d p^N - 1} (-q)^x f(x)
\to I_{-q}(f)$ as $N \to \infty$. -/
theorem tendsto_fermionicQSum_mul_odd_div (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {d : ℕ}
    (hd : Odd d) (f : C(ℤ_[p], E)) :
    Tendsto (fun N : ℕ ↦ ((1 + q) / (1 + q ^ (d * p ^ N))) •
        ∑ x ∈ Finset.range (d * p ^ N), (-q) ^ x • f (x : ℤ_[p]))
      atTop (𝓝 (fermionicQIntegral p hp2 q hq f)) := by
  have hdiff : Tendsto (fun N : ℕ ↦
      (((1 + q) / (1 + q ^ (d * p ^ N))) •
        ∑ x ∈ Finset.range (d * p ^ N), (-q) ^ x • f (x : ℤ_[p])) -
        fermionicQSum p q f N) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδpos, hδf⟩ := f.uniform_continuity (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := PadicInt.exists_pow_neg_lt p hδpos
    refine ⟨N₀, fun N hN ↦ ?_⟩
    set M := p ^ N
    have hoddM : Odd M := (hp.out.odd_of_ne_two hp2).pow
    have hsplit : ∑ x ∈ Finset.range (d * M), (-q) ^ x • f (x : ℤ_[p]) =
        ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range d,
          (-q) ^ (r + M * j) • f ((r + M * j : ℕ) : ℤ_[p]) := by
      rw [mul_comm d M, sum_range_mul_split_nat _ M d]
    have hinner :
        ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range d, (-q) ^ (r + M * j) • f (r : ℤ_[p]) =
          (∑ j ∈ Finset.range d, (-(q ^ M)) ^ j) •
            ∑ r ∈ Finset.range M, (-q) ^ r • f (r : ℤ_[p]) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [pow_add, pow_mul, hoddM.neg_pow, mul_comm ((-q) ^ r), smul_smul]
    have hcoeff :
        ((1 + q) / (1 + q ^ (d * M))) * ∑ j ∈ Finset.range d, (-(q ^ M)) ^ j =
          (1 + q) / (1 + q ^ M) := by
      have hgeom :
          ∑ j ∈ Finset.range d, (-(q ^ M)) ^ j = (1 + q ^ (d * M)) / (1 + q ^ M) :=
        (eq_div_iff (one_add_pow_ne_zero_of_lt hp2 hq M)).mpr <| by
          rw [mul_comm, sum_range_neg_pow_odd_eq (q ^ M) hd, ← pow_mul, mul_comm M d]
      rw [hgeom, div_mul_div_cancel₀ (one_add_pow_ne_zero_of_lt hp2 hq (d * M))]
    rw [dist_zero_right, fermionicQSum_def, ← hcoeff, ← smul_smul, ← hinner, hsplit,
      ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_div_one_add_pow_eq hp2 hq (d * M),
      one_mul]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le
      fun r _ ↦ ?_).trans_lt (half_lt_self hε)
    rw [← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun j _ ↦ ?_
    rw [← smul_sub, norm_smul, norm_pow, norm_neg, norm_eq_one_of_norm_sub_one_lt_one hq,
      one_pow, one_mul, ← dist_eq_norm]
    refine (hδf ?_).le
    rw [dist_eq_norm, show ((r + M * j : ℕ) : ℤ_[p]) - (r : ℤ_[p]) =
        (p : ℤ_[p]) ^ N * (j : ℤ_[p]) by push_cast [M]; ring, norm_mul, PadicInt.norm_p_pow]
    have hle : (p : ℝ) ^ (-(N : ℤ)) ≤ (p : ℝ) ^ (-(N₀ : ℤ)) :=
      zpow_le_zpow_right₀ ((mod_cast hp.out.one_lt : (1 : ℝ) < p).le) (by omega)
    exact ((mul_le_of_le_one_right (zpow_nonneg (by positivity) _)
      (PadicInt.norm_le_one _)).trans hle).trans_lt hN₀
  simpa only [zero_add, sub_add_cancel] using hdiff.add (tendsto_fermionicQSum hp2 hq f)

/-- For odd $p \neq 2$, $\|q - 1\| < 1$, any odd $d \in \mathbb{N}$ (including $p \mid d$), and
$f \in C(\mathbb{Z}_p, E)$, $([d p^N]_{-q})^{-1} \sum_{x=0}^{d p^N - 1} (-q)^x f(x) \to I_{-q}(f)$
as $N \to \infty$. -/
theorem tendsto_fermionicQSum_mul_odd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {d : ℕ}
    (hd : Odd d) (f : C(ℤ_[p], E)) :
    Tendsto (fun N : ℕ ↦ (QAnalogue.qInt (-q) (d * p ^ N))⁻¹ •
        ∑ x ∈ Finset.range (d * p ^ N), (-q) ^ x • f (x : ℤ_[p]))
      atTop (𝓝 (fermionicQIntegral p hp2 q hq f)) :=
  (tendsto_fermionicQSum_mul_odd_div hp2 hq hd f).congr fun N ↦ by
    rw [inv_qInt_neg_odd_eq_div (one_add_ne_zero_of_lt hp2 hq)
      (hd.mul (hp.out.odd_of_ne_two hp2).pow)]

/-- **Odd distribution relation for $I_{-q}$**: for odd $p \neq 2$, $\|q - 1\| < 1$, any odd
$d \in \mathbb{N}$ (including $p \mid d$), and $f \in C(\mathbb{Z}_p, E)$,
$I_{-q}(f) = ([d]_{-q})^{-1} \sum_{a=0}^{d-1} (-q)^a I_{-q^d}(x \mapsto f(a + d x))$. -/
theorem fermionicQIntegral_distribution_odd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {d : ℕ}
    (hd : Odd d) (f : C(ℤ_[p], E)) :
    fermionicQIntegral p hp2 q hq f =
      (QAnalogue.qInt (-q) d)⁻¹ •
        ∑ a ∈ Finset.range d, (-q) ^ a •
          fermionicQIntegral p hp2 (q ^ d)
            (Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one hq d)
            (f.comp ⟨fun x ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩) := by
  let fa : ℕ → C(ℤ_[p], E) :=
    fun a ↦ f.comp ⟨fun x ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩
  have hterm : ∀ N : ℕ,
      ((1 + q) / (1 + q ^ (d * p ^ N))) •
          ∑ x ∈ Finset.range (d * p ^ N), (-q) ^ x • f (x : ℤ_[p]) =
        (QAnalogue.qInt (-q) d)⁻¹ •
          ∑ a ∈ Finset.range d, (-q) ^ a • fermionicQSum p (q ^ d) (fa a) N := fun N ↦ by
    have hpref : (1 + q) / (1 + q ^ (d * p ^ N)) =
        (QAnalogue.qInt (-q) d)⁻¹ * ((1 + q ^ d) / (1 + (q ^ d) ^ (p ^ N))) := by
      rw [inv_qInt_neg_odd_eq_div (one_add_ne_zero_of_lt hp2 hq) hd, ← pow_mul,
        div_mul_div_cancel₀ (one_add_pow_ne_zero_of_lt hp2 hq d)]
    rw [sum_range_mul_split_nat _ d (p ^ N), hpref, mul_smul, Finset.smul_sum]
    refine congrArg ((QAnalogue.qInt (-q) d)⁻¹ • ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [fermionicQSum_def,
      smul_comm ((-q) ^ a) ((1 + q ^ d) / (1 + (q ^ d) ^ (p ^ N)))]
    refine congrArg (((1 + q ^ d) / (1 + (q ^ d) ^ (p ^ N))) • ·) ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [fa, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Nat.cast_add, Nat.cast_mul]
    rw [pow_add, pow_mul, hd.neg_pow, mul_smul, smul_comm]
  exact tendsto_nhds_unique (tendsto_fermionicQSum_mul_odd_div hp2 hq hd f)
    (((tendsto_finsetSum (Finset.range d) fun a _ ↦
      (tendsto_fermionicQSum hp2 (Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one hq d)
        (fa a)).const_smul ((-q) ^ a)).const_smul
      (QAnalogue.qInt (-q) d)⁻¹).congr fun N ↦ (hterm N).symm)

/-- **Inverse-parameter odd distribution relation**: for odd $p \neq 2$, $\|q - 1\| < 1$, any odd
$d \in \mathbb{N}$, and $f \in C(\mathbb{Z}_p, E)$, $I_{-q^{-1}}(f) = ([d]_{-q^{-1}})^{-1}
\sum_{a=0}^{d-1} (-1)^a (q^{-1})^a I_{-(q^{-1})^d}(x \mapsto f(a + d x))$. -/
theorem fermionicQIntegral_inv_distribution_odd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {d : ℕ}
    (hd : Odd d) (f : C(ℤ_[p], E)) :
    fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq) f =
      (QAnalogue.qInt (-q⁻¹) d)⁻¹ •
        ∑ a ∈ Finset.range d, (-1 : K) ^ a • ((q⁻¹) ^ a •
          fermionicQIntegral p hp2 ((q⁻¹) ^ d)
            (Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one
              (norm_inv_sub_one_lt_one hq) d)
            (f.comp ⟨fun x ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩)) := by
  rw [fermionicQIntegral_distribution_odd hp2 (norm_inv_sub_one_lt_one hq) hd f]
  refine congrArg ((QAnalogue.qInt (-q⁻¹) d)⁻¹ • ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [neg_eq_neg_one_mul q⁻¹, mul_pow, mul_smul]

end OddQDistribution

/-! ### 2. Continuous $p$-adic lift of a Dirichlet character -/

section PadicLift

variable {p : ℕ} [Fact p.Prime] {K : Type*} [CommMonoidWithZero K] [TopologicalSpace K]

/-- Continuous $p$-adic lift of a Dirichlet character $\chi$ of modulus $d \mid p^r$ to
`C(ℤ_[p], K)`, reducing modulo $p^r$ via `PadicInt.toZModPow r` and casting to `ZMod d`. -/
noncomputable def padicContinuousMap {d r : ℕ} (χ : DirichletCharacter K d) (hd : d ∣ p ^ r) :
    C(ℤ_[p], K) :=
  ⟨fun x : ℤ_[p] ↦ χ (ZMod.castHom hd (ZMod d) (PadicInt.toZModPow r x)),
    (continuous_of_discreteTopology (f := fun z : ZMod (p ^ r) ↦
      χ (ZMod.castHom hd (ZMod d) z))).comp (PadicInt.continuous_toZModPow r)⟩

/-- Definitional unfolding of `padicContinuousMap`. -/
theorem padicContinuousMap_def {d r : ℕ} (χ : DirichletCharacter K d) (hd : d ∣ p ^ r) :
    padicContinuousMap χ hd =
      ⟨fun x : ℤ_[p] ↦ χ (ZMod.castHom hd (ZMod d) (PadicInt.toZModPow r x)),
        (continuous_of_discreteTopology (f := fun z : ZMod (p ^ r) ↦
          χ (ZMod.castHom hd (ZMod d) z))).comp (PadicInt.continuous_toZModPow r)⟩ := by
  unfold padicContinuousMap; rfl

/-- Pointwise evaluation of `padicContinuousMap`. -/
@[grind =]
theorem padicContinuousMap_apply {d r : ℕ} (χ : DirichletCharacter K d) (hd : d ∣ p ^ r)
    (x : ℤ_[p]) :
    padicContinuousMap χ hd x = χ (ZMod.castHom hd (ZMod d) (PadicInt.toZModPow r x)) := by
  unfold padicContinuousMap; rfl

/-- Evaluation of `padicContinuousMap` on natural numbers. -/
@[simp, grind =]
theorem padicContinuousMap_natCast {d r : ℕ} (χ : DirichletCharacter K d) (hd : d ∣ p ^ r)
    (n : ℕ) : padicContinuousMap χ hd (n : ℤ_[p]) = χ (n : ZMod d) := by
  simp [padicContinuousMap_apply]

/-- Level-independence of `padicContinuousMap` across $d \mid p^{r_i}$. -/
theorem padicContinuousMap_irrel {d r₁ r₂ : ℕ} (χ : DirichletCharacter K d) (hd₁ : d ∣ p ^ r₁)
    (hd₂ : d ∣ p ^ r₂) : padicContinuousMap χ hd₁ = padicContinuousMap χ hd₂ := by
  ext x
  simp only [padicContinuousMap_apply]
  congr 1
  exact congrFun (PadicInt.denseRange_natCast.equalizer
    ((continuous_of_discreteTopology (f := ZMod.castHom hd₁ (ZMod d))).comp
      (PadicInt.continuous_toZModPow r₁))
    ((continuous_of_discreteTopology (f := ZMod.castHom hd₂ (ZMod d))).comp
      (PadicInt.continuous_toZModPow r₂))
    (funext fun n ↦ by simp)) x

/-- Modulus periodicity of `padicContinuousMap` under shift by $d$. -/
@[simp, grind =]
theorem padicContinuousMap_add_modulus {d r : ℕ} (χ : DirichletCharacter K d) (hd : d ∣ p ^ r)
    (x : ℤ_[p]) :
    padicContinuousMap χ hd (x + (d : ℤ_[p])) = padicContinuousMap χ hd x := by
  simp [padicContinuousMap_apply, map_add, CharP.cast_eq_zero]

/-- Modulus periodicity of `padicContinuousMap` under shift by $d y$. -/
@[simp, grind =]
theorem padicContinuousMap_add_mul_modulus {d r : ℕ} (χ : DirichletCharacter K d)
    (hd : d ∣ p ^ r) (x y : ℤ_[p]) :
    padicContinuousMap χ hd (x + (d : ℤ_[p]) * y) = padicContinuousMap χ hd x := by
  simp [padicContinuousMap_apply, map_add, map_mul, CharP.cast_eq_zero]

end PadicLift

/-! ### 3. Dirichlet-character $p$-adic exponential sums, integral, and counterexample -/

section DirichletExpIntegral

open Filter Topology PadicInt

private lemma odd_of_dvd_prime_pow {p d r : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hd : d ∣ p ^ r) : Odd d :=
  ((hp.out.odd_of_ne_two hp2).pow (n := r)).of_dvd_nat hd

private lemma norm_four_sub_one_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]
  norm_num

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Odd-$d$ projective limit of Dirichlet-weighted fermionic $p$-adic exponential $q$-sums (for
every odd $d \in \mathbb{N}$, without requiring $d \mid p^r$):
$$
  \frac{1}{[d p^m]_{-q^{-1}}} \sum_{x = 0}^{d p^m - 1} (-1)^x \chi(x) q^{-x} \exp(-x(1 + q)t)
  \to [2]_q \sum_{l = 0}^{d - 1} (-1)^l q^{d - 1 - l} \chi(l)
    \frac{\exp(-l(1 + q)t)}{\exp(-d(1 + q)t) + q^d}
$$
as $m \to \infty$, for odd $p \neq 2$, $\|q - 1\| < 1$, and $\|(1 + q) t\| < r_p$. -/
theorem tendsto_fermionicQSum_inv_dirichlet_exp_odd (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) {q t : K} (hq : ‖q - 1‖ < 1)
    (ht : ‖(1 + q) * t‖ < Padic.expRadius p) :
    Tendsto
      (fun m : ℕ ↦
        (QAnalogue.qInt (-q⁻¹) (d * p ^ m))⁻¹ *
          ∑ x ∈ Finset.range (d * p ^ m),
            (-1 : K) ^ x * χ x * (q⁻¹) ^ x * Padic.exp (-(x : K) * (1 + q) * t))
      atTop
      (𝓝 (QAnalogue.qInt q 2 *
        ∑ l ∈ Finset.range d, (-1 : K) ^ l * q ^ (d - 1 - l) * χ l *
          (Padic.exp (-(l : K) * (1 + q) * t) /
            (Padic.exp (-(d : K) * (1 + q) * t) + q ^ d)))) := by
  have hq_inv : ‖q⁻¹ - 1‖ < 1 := norm_inv_sub_one_lt_one hq
  have hqd : ‖q ^ d - 1‖ < 1 := Papers.arxiv_1207_1834.norm_pow_sub_one_lt_one hq d
  have h1qd : 1 + q ^ d ≠ 0 := one_add_pow_ne_zero_of_lt hp2 hq d
  let t' : K := (d : K) * (1 + q) / (1 + q ^ d) * t
  have ht'_eq : (1 + q ^ d) * t' = (d : K) * ((1 + q) * t) := by
    dsimp only [t']
    field_simp [h1qd]
  have ht' : ‖(1 + q ^ d) * t'‖ < Padic.expRadius p := by
    rw [ht'_eq, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K d)).trans_lt ht
  have hw' : max 1 ‖(0 : K)‖ * ‖-(1 + q ^ d) * t'‖ < Padic.expRadius p := by
    simpa only [norm_zero, max_eq_left zero_le_one, one_mul, neg_mul, norm_neg] using ht'
  let expFun : C(ℤ_[p], K) :=
    ⟨fun x : ℤ_[p] ↦ Padic.exp (-(algebraMap ℚ_[p] K (x : ℚ_[p])) * (1 + q ^ d) * t'),
      (Padic.contDiffOne_exp_add hw').continuous.congr fun x ↦ by congr 1; ring⟩
  have hexpFun_nat :
      ∀ y : ℕ, expFun (y : ℤ_[p]) = Padic.exp (-(y : K) * (d : K) * (1 + q) * t) := by
    intro y
    simp only [expFun, ContinuousMap.coe_mk, PadicInt.coe_natCast, map_natCast]
    congr 1
    calc
      -(y : K) * (1 + q ^ d) * t' = -(y : K) * ((1 + q ^ d) * t') := by ring
      _ = -(y : K) * ((d : K) * ((1 + q) * t)) := by rw [ht'_eq]
      _ = -(y : K) * (d : K) * (1 + q) * t := by ring
  have hint :
      fermionicQIntegral p hp2 ((q ^ d)⁻¹) (norm_inv_sub_one_lt_one hqd) expFun =
        QAnalogue.qInt (q ^ d) 2 / (Padic.exp (-(d : K) * (1 + q) * t) + q ^ d) := by
    have h := fermionicQIntegral_inv_exp hp2 hqd ht'
    have hexp_d : Padic.exp (-(1 + q ^ d) * t') = Padic.exp (-(d : K) * (1 + q) * t) := by
      congr 1
      calc
        -(1 + q ^ d) * t' = -((1 + q ^ d) * t') := by ring
        _ = -((d : K) * ((1 + q) * t)) := by rw [ht'_eq]
        _ = -(d : K) * (1 + q) * t := by ring
    simpa only [expFun, hexp_d] using h
  have hterm : ∀ m : ℕ,
      (QAnalogue.qInt (-q⁻¹) (d * p ^ m))⁻¹ *
          ∑ x ∈ Finset.range (d * p ^ m),
            (-1 : K) ^ x * χ x * (q⁻¹) ^ x * Padic.exp (-(x : K) * (1 + q) * t) =
        ∑ l ∈ Finset.range d,
          ((QAnalogue.qInt (-q⁻¹) d)⁻¹ *
            ((-1 : K) ^ l * χ l * (q⁻¹) ^ l * Padic.exp (-(l : K) * (1 + q) * t))) *
            fermionicQSum p ((q ^ d)⁻¹) expFun m := by
    intro m
    have hoddM : Odd (p ^ m) := (hp.out.odd_of_ne_two hp2).pow
    have hpref :
        (QAnalogue.qInt (-q⁻¹) (d * p ^ m))⁻¹ =
          (QAnalogue.qInt (-q⁻¹) d)⁻¹ *
            ((1 + (q⁻¹) ^ d) / (1 + ((q⁻¹) ^ d) ^ (p ^ m))) := by
      rw [inv_qInt_neg_odd_eq_div (one_add_ne_zero_of_lt hp2 hq_inv) (hd.mul hoddM),
        inv_qInt_neg_odd_eq_div (one_add_ne_zero_of_lt hp2 hq_inv) hd, ← pow_mul,
        div_mul_div_cancel₀ (one_add_pow_ne_zero_of_lt hp2 hq_inv d)]
    rw [sum_range_mul_split_nat _ d (p ^ m), hpref, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [fermionicQSum_def, ← inv_pow]
    simp_rw [smul_eq_mul]
    have hinner :
        ∑ y ∈ Finset.range (p ^ m),
            (-1 : K) ^ (l + d * y) * χ ((l + d * y : ℕ) : ZMod d) * (q⁻¹) ^ (l + d * y) *
              Padic.exp (-((l + d * y : ℕ) : K) * (1 + q) * t) =
          ((-1 : K) ^ l * χ l * (q⁻¹) ^ l * Padic.exp (-(l : K) * (1 + q) * t)) *
            ∑ y ∈ Finset.range (p ^ m), (-((q⁻¹) ^ d)) ^ y * expFun (y : ℤ_[p]) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hchi : χ ((l + d * y : ℕ) : ZMod d) = χ l := by
        rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod d) d, zero_mul, add_zero]
      have hl_lt : ‖-(l : K) * (1 + q) * t‖ < Padic.expRadius p := by
        rw [neg_mul, neg_mul, norm_neg, mul_assoc, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (IsUltrametricDist.norm_natCast_le_one K l)).trans_lt ht
      have hdy_lt : ‖-(y : K) * (d : K) * (1 + q) * t‖ < Padic.expRadius p := by
        rw [show -(y : K) * (d : K) * (1 + q) * t = -(((d * y : ℕ) : K) * ((1 + q) * t)) by
          push_cast; ring, norm_neg, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (IsUltrametricDist.norm_natCast_le_one K (d * y))).trans_lt ht
      have hexp :
          Padic.exp (-((l + d * y : ℕ) : K) * (1 + q) * t) =
            Padic.exp (-(l : K) * (1 + q) * t) * expFun (y : ℤ_[p]) := by
        rw [hexpFun_nat y, ← Padic.exp_add hl_lt hdy_lt]
        congr 1
        push_cast
        ring
      rw [hchi, hexp, pow_add, pow_mul, hd.neg_pow, pow_add, pow_mul,
        neg_eq_neg_one_mul ((q⁻¹) ^ d), mul_pow]
      ring
    rw [hinner]
    ring
  have hcoeff : ∀ l ∈ Finset.range d,
      ((QAnalogue.qInt (-q⁻¹) d)⁻¹ *
        ((-1 : K) ^ l * χ l * (q⁻¹) ^ l * Padic.exp (-(l : K) * (1 + q) * t))) *
          (QAnalogue.qInt (q ^ d) 2 / (Padic.exp (-(d : K) * (1 + q) * t) + q ^ d)) =
        QAnalogue.qInt q 2 * ((-1 : K) ^ l * q ^ (d - 1 - l) * χ l *
          (Padic.exp (-(l : K) * (1 + q) * t) /
            (Padic.exp (-(d : K) * (1 + q) * t) + q ^ d))) := by
    intro l hl
    have hld : l < d := Finset.mem_range.mp hl
    have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
    have hinv_d : (1 + (q⁻¹) ^ d)⁻¹ * (1 + q ^ d) = q ^ d := by
      have hne : 1 + (q⁻¹) ^ d ≠ 0 := one_add_pow_ne_zero_of_lt hp2 hq_inv d
      refine (inv_mul_eq_iff_eq_mul₀ hne).mpr ?_
      rw [add_mul, one_mul, ← mul_pow, inv_mul_cancel₀ hq0, one_pow, add_comm]
    have hpow : q ^ d * (1 + q⁻¹) * (q⁻¹) ^ l = (1 + q) * q ^ (d - 1 - l) := by
      have hd_split : d = (d - 1 - l) + l + 1 := by omega
      conv_lhs => rw [hd_split, pow_add, pow_add, pow_one]
      have hql : q ^ l * (q⁻¹) ^ l = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
      have hq1 : q * (1 + q⁻¹) = 1 + q := by
        rw [mul_add, mul_one, mul_inv_cancel₀ hq0, add_comm]
      calc
        q ^ (d - 1 - l) * q ^ l * q * (1 + q⁻¹) * (q⁻¹) ^ l
          = (q * (1 + q⁻¹)) * q ^ (d - 1 - l) * (q ^ l * (q⁻¹) ^ l) := by ring
        _ = (1 + q) * q ^ (d - 1 - l) := by rw [hq1, hql, mul_one]
    rw [inv_qInt_neg_odd_eq_div (one_add_ne_zero_of_lt hp2 hq_inv) hd, qInt_two_eq (q ^ d),
      qInt_two_eq q, div_eq_mul_inv (1 + q⁻¹), div_eq_mul_inv (1 + q ^ d),
      div_eq_mul_inv (Padic.exp (-(l : K) * (1 + q) * t))]
    calc
      ((1 + q⁻¹) * (1 + (q⁻¹) ^ d)⁻¹ *
          ((-1 : K) ^ l * χ l * (q⁻¹) ^ l * Padic.exp (-(l : K) * (1 + q) * t))) *
          ((1 + q ^ d) * (Padic.exp (-(d : K) * (1 + q) * t) + q ^ d)⁻¹)
        = ((1 + (q⁻¹) ^ d)⁻¹ * (1 + q ^ d)) * (1 + q⁻¹) * (q⁻¹) ^ l *
            (-1 : K) ^ l * χ l *
            (Padic.exp (-(l : K) * (1 + q) * t) *
              (Padic.exp (-(d : K) * (1 + q) * t) + q ^ d)⁻¹) := by ring
      _ = (q ^ d * (1 + q⁻¹) * (q⁻¹) ^ l) * (-1 : K) ^ l * χ l *
            (Padic.exp (-(l : K) * (1 + q) * t) *
              (Padic.exp (-(d : K) * (1 + q) * t) + q ^ d)⁻¹) := by rw [hinv_d]
      _ = (1 + q) * ((-1 : K) ^ l * q ^ (d - 1 - l) * χ l *
            (Padic.exp (-(l : K) * (1 + q) * t) *
              (Padic.exp (-(d : K) * (1 + q) * t) + q ^ d)⁻¹)) := by rw [hpow]; ring
  have hlim :
      Tendsto
        (fun m : ℕ ↦
          ∑ l ∈ Finset.range d,
            ((QAnalogue.qInt (-q⁻¹) d)⁻¹ *
              ((-1 : K) ^ l * χ l * (q⁻¹) ^ l * Padic.exp (-(l : K) * (1 + q) * t))) *
              fermionicQSum p ((q ^ d)⁻¹) expFun m)
        atTop
        (𝓝 (∑ l ∈ Finset.range d,
          QAnalogue.qInt q 2 * ((-1 : K) ^ l * q ^ (d - 1 - l) * χ l *
            (Padic.exp (-(l : K) * (1 + q) * t) /
              (Padic.exp (-(d : K) * (1 + q) * t) + q ^ d))))) := by
    refine tendsto_finsetSum (Finset.range d) fun l hl ↦ ?_
    rw [← hcoeff l hl, ← hint]
    exact (tendsto_fermionicQSum hp2 (norm_inv_sub_one_lt_one hqd) expFun).const_mul _
  rw [← Finset.mul_sum] at hlim
  exact hlim.congr fun m ↦ (hterm m).symm

/-- Closed-form inverse-parameter fermionic $p$-adic $q$-integral of
$x \mapsto \chi(x) \exp(-x (1 + q) t)$ for odd $p \neq 2$, modulus $d \mid p^r$, $\|q - 1\| < 1$,
and $\|(1 + q) t\| < r_p$: $I_{-q^{-1}}(\chi(x)\exp(-x(1 + q)t)) = [2]_q \sum_{l=0}^{d-1}
(-1)^l q^{d - 1 - l} \chi(l) \exp(-l(1 + q)t) / (\exp(-d(1 + q)t) + q^d)$. -/
theorem fermionicQIntegral_inv_dirichlet_exp (hp2 : p ≠ 2) {d r : ℕ}
    (χ : DirichletCharacter K d) (hd : d ∣ p ^ r) {q t : K} (hq : ‖q - 1‖ < 1)
    (ht : ‖(1 + q) * t‖ < Padic.expRadius p) :
    fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq)
      ⟨fun x : ℤ_[p] ↦ padicContinuousMap χ hd x *
        Padic.exp (-(algebraMap ℚ_[p] K (x : ℚ_[p])) * (1 + q) * t), by
        have hw : max 1 ‖(0 : K)‖ * ‖-(1 + q) * t‖ < Padic.expRadius p := by
          simpa only [norm_zero, max_eq_left zero_le_one, one_mul, neg_mul, norm_neg] using ht
        exact (padicContinuousMap χ hd).continuous.mul
          ((Padic.contDiffOne_exp_add hw).continuous.congr fun x ↦ by congr 1; ring)⟩ =
      QAnalogue.qInt q 2 *
        ∑ l ∈ Finset.range d, (-1 : K) ^ l * q ^ (d - 1 - l) * χ l *
          (Padic.exp (-(l : K) * (1 + q) * t) /
            (Padic.exp (-(d : K) * (1 + q) * t) + q ^ d)) := by
  have hd_odd : Odd d := odd_of_dvd_prime_pow hp2 hd
  have hw : max 1 ‖(0 : K)‖ * ‖-(1 + q) * t‖ < Padic.expRadius p := by
    simpa only [norm_zero, max_eq_left zero_le_one, one_mul, neg_mul, norm_neg] using ht
  let g : C(ℤ_[p], K) := ⟨fun x : ℤ_[p] ↦ padicContinuousMap χ hd x *
      Padic.exp (-(algebraMap ℚ_[p] K (x : ℚ_[p])) * (1 + q) * t),
    (padicContinuousMap χ hd).continuous.mul
      ((Padic.contDiffOne_exp_add hw).continuous.congr fun x ↦ by congr 1; ring)⟩
  have ht_int := tendsto_fermionicQSum_mul_odd hp2 (norm_inv_sub_one_lt_one hq) hd_odd g
  have ht_exp := tendsto_fermionicQSum_inv_dirichlet_exp_odd hp2 hd_odd χ hq ht
  have heq_sum : ∀ m : ℕ,
      (QAnalogue.qInt (-q⁻¹) (d * p ^ m))⁻¹ •
          ∑ x ∈ Finset.range (d * p ^ m), (-q⁻¹) ^ x • g (x : ℤ_[p]) =
        (QAnalogue.qInt (-q⁻¹) (d * p ^ m))⁻¹ *
          ∑ x ∈ Finset.range (d * p ^ m),
            (-1 : K) ^ x * χ x * (q⁻¹) ^ x * Padic.exp (-(x : K) * (1 + q) * t) := by
    intro m
    rw [smul_eq_mul]
    refine congrArg ((QAnalogue.qInt (-q⁻¹) (d * p ^ m))⁻¹ * ·)
      (Finset.sum_congr rfl fun x _ ↦ ?_)
    simp only [g, ContinuousMap.coe_mk, padicContinuousMap_natCast, PadicInt.coe_natCast,
      map_natCast, smul_eq_mul, neg_eq_neg_one_mul q⁻¹, mul_pow]
    ring
  exact tendsto_nhds_unique (ht_int.congr heq_sum) ht_exp

/-- Concrete $3$-adic counterexample at $p = 3$, $d = 3$, the primitive quadratic character modulo
$3$, $q = 4$ ($\|4 - 1\|_3 < 1$), and $t = 0$: $I_{-4^{-1}}(x \mapsto \chi(x) \exp(0)) = -5 / 13$,
whereas the sum with printed exponent $q^{d - l + 1}$ evaluates to $-80 / 13 \neq -5 / 13$. -/
theorem printed_eq10_counterexample_padic_three :
    let χ := quadCharModThree ℚ_[3]
    have hd : (3 : ℕ) ∣ 3 ^ 1 := dvd_rfl
    ∃ (hq : ‖(4 : ℚ_[3]) - 1‖ < 1) (ht : ‖(1 + (4 : ℚ_[3])) * 0‖ < Padic.expRadius 3),
      χ.IsPrimitive ∧ fermionicQIntegral 3 (by decide) (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq)
        ⟨fun x : ℤ_[3] ↦ padicContinuousMap χ hd x *
          Padic.exp (-(algebraMap ℚ_[3] ℚ_[3] (x : ℚ_[3])) * (1 + 4) * 0), by
          simp only [mul_zero]; exact (padicContinuousMap χ hd).continuous.mul continuous_const⟩ =
        -5 / 13 ∧
      QAnalogue.qInt (4 : ℚ_[3]) 2 * ∑ l ∈ Finset.range 3, (-1 : ℚ_[3]) ^ l *
        (4 : ℚ_[3]) ^ (3 - l + 1) * χ l * (Padic.exp (-(l : ℚ_[3]) * (1 + 4) * 0) /
          (Padic.exp (-(3 : ℚ_[3]) * (1 + 4) * 0) + (4 : ℚ_[3]) ^ 3)) = -80 / 13 ∧
      (-5 / 13 : ℚ_[3]) ≠ -80 / 13 := by
  intro χ hd
  have hq := norm_four_sub_one_three
  have ht : ‖(1 + (4 : ℚ_[3])) * 0‖ < Padic.expRadius 3 := by
    rw [mul_zero, norm_zero]
    exact Padic.expRadius_pos
  refine ⟨hq, ht, isPrimitive_quadCharModThree (by norm_num : (2 : ℚ_[3]) ≠ 0), ?_, ?_, by
    norm_num⟩
  · rw [fermionicQIntegral_inv_dirichlet_exp (p := 3) (by decide) χ hd hq ht, qInt_two_eq,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [χ, mul_zero, Padic.exp_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      quadCharModThree_zero, quadCharModThree_one]
    rw [show quadCharModThree ℚ_[3] (2 : ZMod 3) = -1 from quadCharModThree_two ℚ_[3]]
    norm_num
  · rw [qInt_two_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [χ, mul_zero, Padic.exp_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      quadCharModThree_zero, quadCharModThree_one]
    rw [show quadCharModThree ℚ_[3] (2 : ZMod 3) = -1 from quadCharModThree_two ℚ_[3]]
    norm_num

end DirichletExpIntegral

end Papers.arxiv_1207_1834

end
