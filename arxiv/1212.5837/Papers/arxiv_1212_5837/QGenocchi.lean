module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Erdoğan Şen, Mehmet Acikgoz,
   "A note on the modified q-Dedekind sums", arXiv:1212.5837 (v1),
   https://arxiv.org/abs/1212.5837. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.FermionicIntegral
public import PaperLib.NumberTheory.Padics.MoritaProduct

import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Weighted $q$-Genocchi Polynomials and Odd-Step Fermionic $p$-adic Distribution Laws

For an odd prime $p \ne 2$, a complete ultrametric normed field extension $K / \mathbb{Q}_p$,
$q \in K$ with $\lVert q - 1 \rVert < 1$, and weight $\alpha \in \mathbb{Z}_p$, this module
formalizes Section 1 and the distribution identities of Section 2 of Araci, Şen, and Acikgoz
(`arXiv:1212.5837v1`):

1. **Odd-step fermionic $q$-distribution law** (`fermionicQIntegral_distribution_odd`):
   for every odd $d \in \mathbb{N}$ and $f \in C(\mathbb{Z}_p, E)$,
   $$\int_{\mathbb{Z}_p} f(\xi)\,\mathrm{d}\mu_q(\xi) = \frac{1 + q}{1 + q^d} \sum_{a=0}^{d-1}
   (-q)^a \int_{\mathbb{Z}_p} f(a + d\xi)\,\mathrm{d}\mu_{q^d}(\xi).$$
2. **Weighted $q$-Genocchi polynomials and numbers** (`weightedQGenocchiPoly`,
   `weightedQGenocchiNum`, Eq. (1)):
   $$\widetilde{G}_{n,q}^{(\alpha)}(x) = n \int_{\mathbb{Z}_p}
   \bigl([x + \xi]_{q^\alpha}\bigr)^{n-1}\,\mathrm{d}\mu_q(\xi), \qquad
   \widetilde{G}_{n,q}^{(\alpha)} = \widetilde{G}_{n,q}^{(\alpha)}(0).$$
3. **Closed-form alternating binomial expansions** (`weightedQGenocchiPoly_succ_eq`,
   `weightedQGenocchiNum_succ_eq`, Eqs. (2)–(3)), the **corrected binomial addition formula**
   (`weightedQGenocchiPoly_eq_sum`, Eq. (4) with exponent $\alpha(l - 1)x$), the **corrected
   odd-step multiplication theorem** (`weightedQGenocchiPoly_mul_odd`, Eq. (5) with base $q^d$),
   and the **corrected $q$-bracket power distribution identities**
   (`fermionicQIntegral_padicQBracket_pow_distribution_odd`,
   `fermionicQIntegral_padicQBracket_pow_prime_step`, Eqs. (7)–(8) with weights $(-q)^i$ and
   $(-q^N)^i$).

## Main declarations

* `Papers.arxiv_1212_5837.norm_pow_sub_one_lt_one`,
  `Papers.arxiv_1212_5837.norm_padicQPow_sub_one_lt_one`: ultrametric unit-ball closure for
  powers and $p$-adic continuous powers.
* `Papers.arxiv_1212_5837.fermionicQIntegral_distribution_odd`: odd-step distribution identity
  for Kim's fermionic $p$-adic $q$-integral.
* `Papers.arxiv_1212_5837.weightedQGenocchiPoly`,
  `Papers.arxiv_1212_5837.weightedQGenocchiNum`: weighted $q$-Genocchi polynomials and numbers.
* `Papers.arxiv_1212_5837.weightedQGenocchiPoly_succ_eq`,
  `Papers.arxiv_1212_5837.weightedQGenocchiNum_succ_eq`: explicit alternating binomial formulas
  for $\widetilde{G}_{n+1,q}^{(\alpha)}(x)$ and $\widetilde{G}_{n+1,q}^{(\alpha)}$.
* `Papers.arxiv_1212_5837.weightedQGenocchiPoly_eq_sum`: binomial expansion of
  $\widetilde{G}_{n,q}^{(\alpha)}(x)$ in terms of $\widetilde{G}_{l,q}^{(\alpha)}$
  ($1 \le l \le n$).
* `Papers.arxiv_1212_5837.weightedQGenocchiPoly_mul_odd`: odd-step multiplication identity for
  $\widetilde{G}_{n,q}^{(\alpha)}(dx)$.
* `Papers.arxiv_1212_5837.fermionicQIntegral_padicQBracket_pow_distribution_odd`,
  `Papers.arxiv_1212_5837.fermionicQIntegral_padicQBracket_pow_prime_step`: odd-step and
  $p$-step distribution laws for $q$-bracket powers.

## Source correspondence

- `main.tex` (`arXiv:1212.5837v1`):
  - `\label{equation 1}` (lines 167–174, 192–194): `weightedQGenocchiPoly`,
    `weightedQGenocchiPoly_def`, `weightedQGenocchiPoly_eq_div`, `weightedQGenocchiNum`,
    `weightedQGenocchiNum_def`.
  - `\label{equation 2}` (lines 198–200): `weightedQGenocchiNum_succ_eq`.
  - `\label{equation 3}` (lines 201–204): `weightedQGenocchiPoly_succ_eq`.
  - `\label{equation 4}` (lines 205–208): `weightedQGenocchiPoly_eq_sum` (amended exponent; see
    `README.md#formalization-notes`).
  - `\label{equation 5}` (lines 213–217): `weightedQGenocchiPoly_mul_odd` (amended parameter
    $q^d$; see `README.md#formalization-notes`).
  - `\label{equation 7}` (lines 382–398): `fermionicQIntegral_padicQBracket_pow_distribution_odd`
    (amended weight $(-q)^i$ and odd $m$; see `README.md#formalization-notes`).
  - `\label{equation 8}` (lines 401–417): `fermionicQIntegral_padicQBracket_pow_prime_step`
    (amended weight $(-q^N)^i$; see `README.md#formalization-notes`).
-/

public section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_1212_5837

/-! ### 1. Ultrametric unit-ball helpers and odd-step fermionic $q$-distribution -/

section UnitBallHelpers

private lemma eq_of_eq_natCast (p : ℕ) [Fact p.Prime] (K : Type*) [TopologicalSpace K] [T2Space K]
    (f g : ℤ_[p] → K) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n : ℕ, f n = g n) (x : ℤ_[p]) : f x = g x :=
  congrFun (PadicInt.denseRange_natCast.equalizer hf hg (funext h)) x

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]

/-- For `‖u - 1‖ < 1` and `n : ℕ`, `‖u ^ n - 1‖ < 1`. -/
theorem norm_pow_sub_one_lt_one {u : K} (hu : ‖u - 1‖ < 1) (n : ℕ) : ‖u ^ n - 1‖ < 1 := by
  simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hu n

/-- For `‖q - 1‖ < 1` and any `α : ℤ_[p]`, `‖padicQPow p q hq α - 1‖ < 1`. -/
theorem norm_padicQPow_sub_one_lt_one [CompleteSpace K] {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ_[p]) :
    ‖PadicInt.padicQPow p q hq α - 1‖ < 1 := by
  let f : ℕ → K := fun k ↦
    TauCeti.padicIntAlgebraMap p K (mahler k α) * (q - 1) ^ k
  have hf_le : ∀ k : ℕ, ‖f k‖ ≤ ‖q - 1‖ ^ k := fun k ↦ by
    dsimp only [f]
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (TauCeti.norm_padicIntAlgebraMap_le_one _)
  have hf_sum : Summable f :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hq) hf_le
  have hser : PadicInt.padicQPow p q hq α - 1 = ∑' k : ℕ, f (k + 1) := by
    rw [PadicInt.padicQPow_apply, hf_sum.tsum_eq_zero_add]
    simp [f, mahler_apply]
  have hsup : (⨆ k : ℕ, ‖f (k + 1)‖) < 1 :=
    (ciSup_le fun k ↦ (hf_le (k + 1)).trans (by
      rw [pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg (q - 1))
        (pow_le_one₀ (norm_nonneg (q - 1)) hq.le))).trans_lt hq
  rw [hser]
  exact (IsUltrametricDist.norm_tsum_le (fun k ↦ f (k + 1))).trans_lt hsup

omit [IsUltrametricDist K] in
private lemma padicQPow_mul_natCast [CompleteSpace K] {u : K} (hu : ‖u - 1‖ < 1)
    (z : ℤ_[p]) (l : ℕ) :
    PadicInt.padicQPow p u hu (z * l) = (PadicInt.padicQPow p u hu z) ^ l := by
  induction l with
  | zero => simp [PadicInt.padicQPow_zero]
  | succ l ih =>
    rw [Nat.cast_succ, mul_add, mul_one, PadicInt.padicQPow_add, ih, pow_succ]

/-- Composition law `(q ^ α) ^ y = q ^ (α * y)` for `PadicInt.padicQPow` on `ℤ_[p]`. -/
theorem padicQPow_padicQPow [CompleteSpace K] {q : K} (hq : ‖q - 1‖ < 1) (α y : ℤ_[p]) :
    PadicInt.padicQPow p (PadicInt.padicQPow p q hq α)
      (norm_padicQPow_sub_one_lt_one hq α) y = PadicInt.padicQPow p q hq (α * y) :=
  eq_of_eq_natCast p K (fun y ↦ PadicInt.padicQPow p (PadicInt.padicQPow p q hq α)
      (norm_padicQPow_sub_one_lt_one hq α) y)
    (fun y ↦ PadicInt.padicQPow p q hq (α * y)) (by fun_prop) (by fun_prop) (fun n ↦ by
      rw [PadicInt.padicQPow_natCast, ← padicQPow_mul_natCast]) y

/-- Scaling law for `PadicInt.padicQBracket`: `[d * z]_u = [d]_u * [z]_{u^d}` for `d : ℕ`. -/
theorem padicQBracket_natCast_mul [CompleteSpace K] {u : K} (hu : ‖u - 1‖ < 1) (d : ℕ)
    (z : ℤ_[p]) :
    PadicInt.padicQBracket p u hu ((d : ℤ_[p]) * z) =
      QAnalogue.qInt u d *
        PadicInt.padicQBracket p (u ^ d) (norm_pow_sub_one_lt_one hu d) z :=
  eq_of_eq_natCast p K (fun z ↦ PadicInt.padicQBracket p u hu ((d : ℤ_[p]) * z))
    (fun z ↦ QAnalogue.qInt u d *
      PadicInt.padicQBracket p (u ^ d) (norm_pow_sub_one_lt_one hu d) z)
    (by fun_prop) (by fun_prop) (fun n ↦ by
      rw [← Nat.cast_mul, PadicInt.padicQBracket_natCast, PadicInt.padicQBracket_natCast,
        QAnalogue.qInt_mul]) z

end UnitBallHelpers

section Distribution

private lemma sum_range_neg_pow_odd {A : Type*} [CommRing A] (a : A) {M : ℕ} (hM : Odd M) :
    (1 + a) * ∑ ξ ∈ Finset.range M, (-a) ^ ξ = 1 + a ^ M := by
  rw [← show ∑ ξ ∈ Finset.range M, ((-a) ^ ξ - (-a) ^ (ξ + 1)) = 1 + a ^ M by
      rw [Finset.sum_range_sub' (fun ξ ↦ (-a) ^ ξ) M, pow_zero, hM.neg_pow, sub_neg_eq_add],
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [pow_succ']; ring

private lemma sum_range_mul_split_left {G : Type*} [AddCommMonoid G] (g : ℕ → G) (d M : ℕ) :
    ∑ ξ ∈ Finset.range (d * M), g ξ =
      ∑ a ∈ Finset.range d, ∑ b ∈ Finset.range M, g (a + d * b) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_range_succ, add_comm (d * M) a]

private lemma sum_range_mul_split_right {G : Type*} [AddCommMonoid G] (g : ℕ → G) (M d : ℕ) :
    ∑ ξ ∈ Finset.range (M * d), g ξ =
      ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range d, g (r + M * j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (M * d) r]

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- For odd `d`, the normalized fermionic sums along `d * p ^ N` converge to
`PadicInt.fermionicQIntegral p hp2 q hq f`. -/
theorem tendsto_fermionicQSum_mul_odd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {d : ℕ} (hd : Odd d) (f : C(ℤ_[p], E)) :
    Tendsto (fun N : ℕ ↦ ((1 + q) / (1 + q ^ (d * p ^ N))) •
      ∑ ξ ∈ Finset.range (d * p ^ N), (-q) ^ ξ • f (ξ : ℤ_[p]))
      atTop (𝓝 (PadicInt.fermionicQIntegral p hp2 q hq f)) := by
  have hdiff : Tendsto (fun N : ℕ ↦ (((1 + q) / (1 + q ^ (d * p ^ N))) •
      ∑ ξ ∈ Finset.range (d * p ^ N), (-q) ^ ξ • f (ξ : ℤ_[p])) -
      PadicInt.fermionicQSum p q f N) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδpos, hδf⟩ := f.uniform_continuity (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := PadicInt.exists_pow_neg_lt p hδpos
    refine ⟨N₀, fun N hN ↦ ?_⟩
    set M := p ^ N; have hoddM : Odd M := (hp.out.odd_of_ne_two hp2).pow
    have hqM : 1 + q ^ M ≠ 0 := by
      simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hq M
    have hqdM : 1 + q ^ (d * M) ≠ 0 := by
      simpa only [zpow_natCast] using
        PadicInt.one_add_zpow_ne_zero hp2 hq ((d * M : ℕ) : ℤ)
    have hinner : ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range d,
        (-q) ^ (r + M * j) • f (r : ℤ_[p]) =
        (∑ j ∈ Finset.range d, (-(q ^ M)) ^ j) •
          ∑ r ∈ Finset.range M, (-q) ^ r • f (r : ℤ_[p]) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [pow_add, pow_mul, hoddM.neg_pow, mul_comm ((-q) ^ r), smul_smul]
    have hcoeff : ((1 + q) / (1 + q ^ (d * M))) * ∑ j ∈ Finset.range d, (-(q ^ M)) ^ j =
        (1 + q) / (1 + q ^ M) := by
      rw [show ∑ j ∈ Finset.range d, (-(q ^ M)) ^ j = (1 + q ^ (d * M)) / (1 + q ^ M) from
          (eq_div_iff hqM).mpr (by
            rw [mul_comm, sum_range_neg_pow_odd (q ^ M) hd, ← pow_mul, mul_comm M d]),
        div_mul_div_cancel₀ hqdM]
    have hsub : (((1 + q) / (1 + q ^ (d * M))) •
        ∑ ξ ∈ Finset.range (d * M), (-q) ^ ξ • f (ξ : ℤ_[p])) -
        PadicInt.fermionicQSum p q f N =
        ((1 + q) / (1 + q ^ (d * M))) • ∑ r ∈ Finset.range M,
          ∑ j ∈ Finset.range d, (-q) ^ (r + M * j) •
            (f ((r + M * j : ℕ) : ℤ_[p]) - f r) := by
      have hsplit : ∑ ξ ∈ Finset.range (d * M), (-q) ^ ξ • f (ξ : ℤ_[p]) =
          ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range d, (-q) ^ (r + M * j) •
            f ((r + M * j : ℕ) : ℤ_[p]) := by
        rw [mul_comm d M]; exact sum_range_mul_split_right _ M d
      rw [PadicInt.fermionicQSum_def, ← hcoeff, ← smul_smul, ← hinner, hsplit,
        ← smul_sub, ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_); rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
    have h1q : ‖1 + q‖ = 1 := by
      simpa only [zpow_one] using PadicInt.norm_one_add_zpow_eq_one hp2 hq 1
    have h1qdM : ‖1 + q ^ (d * M)‖ = 1 := by
      simpa only [zpow_natCast] using
        PadicInt.norm_one_add_zpow_eq_one hp2 hq ((d * M : ℕ) : ℤ)
    have hnorm_pref : ‖(1 + q) / (1 + q ^ (d * M))‖ = 1 := by
      rw [norm_div, h1q, h1qdM, div_one]
    rw [dist_zero_right, hsub, norm_smul, hnorm_pref, one_mul]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun r _ ↦
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun j _ ↦ ?_
      ).trans_lt (half_lt_self hε)
    rw [norm_smul, norm_pow, norm_neg, PadicInt.norm_eq_one_of_norm_sub_one_lt_one hq,
      one_pow, one_mul, ← dist_eq_norm]
    refine (hδf ?_).le
    have hcast : ((r + M * j : ℕ) : ℤ_[p]) - (r : ℤ_[p]) = (p : ℤ_[p]) ^ N * (j : ℤ_[p]) := by
      push_cast; simp only [M, Nat.cast_pow]; ring
    rw [dist_eq_norm, hcast, norm_mul, PadicInt.norm_p_pow]
    exact ((mul_le_of_le_one_right (zpow_nonneg (by positivity) _) (PadicInt.norm_le_one _)).trans
      (zpow_le_zpow_right₀ ((mod_cast hp.out.one_lt : (1 : ℝ) < p).le) (by omega))).trans_lt hN₀
  simpa only [sub_add_cancel, zero_add] using hdiff.add (PadicInt.tendsto_fermionicQSum hp2 hq f)

private lemma tendsto_finset_range_sum {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (m : ℕ) (g : ℕ → ℕ → α) (L : ℕ → α)
    (hg : ∀ a ∈ Finset.range m, Tendsto (g a) atTop (𝓝 (L a))) :
    Tendsto (fun N ↦ ∑ a ∈ Finset.range m, g a N) atTop (𝓝 (∑ a ∈ Finset.range m, L a)) := by
  induction m with
  | zero => simpa using tendsto_const_nhds
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun a ha ↦ hg a (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp ha)))
      ).add (hg m (Finset.self_mem_range_succ m))

/-- **Odd-step fermionic $q$-distribution theorem**: for any odd `d : ℕ` and `‖q - 1‖ < 1`,
`I_{-q}(f) = ((1 + q) / (1 + q ^ d)) • ∑ a ∈ Finset.range d, (-q) ^ a • I_{-q^d}(f(a + d ·))`. -/
theorem fermionicQIntegral_distribution_odd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {d : ℕ} (hd : Odd d) (f : C(ℤ_[p], E)) :
    PadicInt.fermionicQIntegral p hp2 q hq f =
      ((1 + q) / (1 + q ^ d)) •
        ∑ a ∈ Finset.range d, (-q) ^ a •
          PadicInt.fermionicQIntegral p hp2 (q ^ d) (norm_pow_sub_one_lt_one hq d)
            (f.comp ⟨fun ξ ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * ξ, by fun_prop⟩) := by
  have hqd : 1 + q ^ d ≠ 0 := by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hq d
  have hlim_rhs : Tendsto (fun N : ℕ ↦ ((1 + q) / (1 + q ^ d)) •
      ∑ a ∈ Finset.range d, (-q) ^ a •
        PadicInt.fermionicQSum p (q ^ d)
          (f.comp ⟨fun ξ ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * ξ, by fun_prop⟩) N) atTop
      (𝓝 (((1 + q) / (1 + q ^ d)) • ∑ a ∈ Finset.range d, (-q) ^ a •
        PadicInt.fermionicQIntegral p hp2 (q ^ d) (norm_pow_sub_one_lt_one hq d)
          (f.comp ⟨fun ξ ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * ξ, by fun_prop⟩))) :=
    tendsto_const_nhds.smul (tendsto_finset_range_sum d _ _ fun a _ ↦
      tendsto_const_nhds.smul (PadicInt.tendsto_fermionicQSum hp2 (norm_pow_sub_one_lt_one hq d) _))
  refine tendsto_nhds_unique (tendsto_fermionicQSum_mul_odd hp2 hq hd f) (hlim_rhs.congr fun N ↦ ?_)
  rw [sum_range_mul_split_left _ d (p ^ N), Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [PadicInt.fermionicQSum_def]
  simp_rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Nat.cast_add, Nat.cast_mul,
    ← mul_smul]
  congr 1
  rw [pow_add]
  nth_rw 2 [pow_mul]
  rw [hd.neg_pow]
  calc ((1 + q) / (1 + q ^ d)) *
        ((-q) ^ a * (((1 + q ^ d) / (1 + (q ^ d) ^ (p ^ N))) * (-(q ^ d)) ^ b))
    _ = (((1 + q) / (1 + q ^ d)) * ((1 + q ^ d) / (1 + (q ^ d) ^ (p ^ N)))) *
        ((-q) ^ a * (-(q ^ d)) ^ b) := by ring
    _ = ((1 + q) / (1 + q ^ (d * p ^ N))) * ((-q) ^ a * (-(q ^ d)) ^ b) := by
        rw [div_mul_div_cancel₀ hqd, ← pow_mul]

end Distribution

/-! ### 2. Weighted $q$-Genocchi polynomials and numbers (Equations (1)–(5)) -/

section WeightedQGenocchi

/-- **Weighted $q$-Genocchi polynomial** $\widetilde{G}_{n,q}^{(\alpha)}(x)$ (`arXiv:1212.5837v1`,
Eq. (1)): `n * ∫_{ℤ_p} ([x + ξ]_{q^α})^(n - 1) dμ_q(ξ)`. -/
@[expose] noncomputable def weightedQGenocchiPoly (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α x : ℤ_[p]) (n : ℕ) : K :=
  (n : K) * PadicInt.fermionicQIntegral p hp2 q hq
    ((PadicInt.padicQBracket p (PadicInt.padicQPow p q hq α)
      (norm_padicQPow_sub_one_lt_one hq α)).comp ⟨fun ξ ↦ x + ξ, by fun_prop⟩ ^ (n - 1))

/-- **Weighted $q$-Genocchi number** $\widetilde{G}_{n,q}^{(\alpha)} =
\widetilde{G}_{n,q}^{(\alpha)}(0)$ (`arXiv:1212.5837v1`, p. 2). -/
@[expose] noncomputable def weightedQGenocchiNum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ_[p]) (n : ℕ) : K :=
  weightedQGenocchiPoly p hp2 q hq α 0 n

/-- Auxiliary shifted-bracket integral `∫_{ℤ_p} ([a + N * ξ]_{q^α})^m dμ_{q^N}(ξ)`, which
avoids rational denominators when `p ∣ N` and equals `([N]_{q^α})^m * ∫ ([ξ + a/N]_{q^{αN}})^m`
whenever `¬ p ∣ N`. -/
@[expose] noncomputable def shiftedBracketIntegral (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ_[p]) (m a N : ℕ) : K :=
  PadicInt.fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N)
    ((PadicInt.padicQBracket p (PadicInt.padicQPow p q hq α)
      (norm_padicQPow_sub_one_lt_one hq α)).comp
      ⟨fun ξ ↦ (a : ℤ_[p]) + (N : ℤ_[p]) * ξ, by fun_prop⟩ ^ m)

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Definitional unfolding of `weightedQGenocchiPoly`. -/
theorem weightedQGenocchiPoly_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α x : ℤ_[p]) (n : ℕ) :
    weightedQGenocchiPoly p hp2 q hq α x n =
      (n : K) * PadicInt.fermionicQIntegral p hp2 q hq
        ((PadicInt.padicQBracket p (PadicInt.padicQPow p q hq α)
          (norm_padicQPow_sub_one_lt_one hq α)).comp ⟨fun ξ ↦ x + ξ, by fun_prop⟩ ^ (n - 1)) :=
  rfl

/-- Definitional unfolding of `weightedQGenocchiNum`. -/
theorem weightedQGenocchiNum_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ_[p]) (n : ℕ) :
    weightedQGenocchiNum p hp2 q hq α n = weightedQGenocchiPoly p hp2 q hq α 0 n :=
  rfl

/-- At `n = 0`, `weightedQGenocchiPoly p hp2 q hq α x 0 = 0`. -/
@[simp, grind =]
theorem weightedQGenocchiPoly_zero (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α x : ℤ_[p]) :
    weightedQGenocchiPoly p hp2 q hq α x 0 = 0 := by
  simp [weightedQGenocchiPoly_def]

/-- At `n = 0`, `weightedQGenocchiNum p hp2 q hq α 0 = 0`. -/
@[simp, grind =]
theorem weightedQGenocchiNum_zero (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ_[p]) :
    weightedQGenocchiNum p hp2 q hq α 0 = 0 := by
  simp [weightedQGenocchiNum_def]

/-- At `n = 1`, `weightedQGenocchiPoly p hp2 q hq α x 1 = 1`. -/
@[simp, grind =]
theorem weightedQGenocchiPoly_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α x : ℤ_[p]) :
    weightedQGenocchiPoly p hp2 q hq α x 1 = 1 := by
  rw [weightedQGenocchiPoly_def]
  simp only [Nat.cast_one, one_mul, tsub_self, pow_zero]
  exact PadicInt.fermionicQIntegral_const hp2 hq (1 : K)

/-- At `n = 1`, `weightedQGenocchiNum p hp2 q hq α 1 = 1`. -/
@[simp, grind =]
theorem weightedQGenocchiNum_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ_[p]) :
    weightedQGenocchiNum p hp2 q hq α 1 = 1 :=
  weightedQGenocchiPoly_one hp2 hq α 0

private lemma not_dvd_natDiv_den {p : ℕ} {d : ℕ} (hd : ¬ p ∣ d) (a : ℕ) :
    ¬ p ∣ ((a : ℚ) / d).den := by
  intro hdvd
  rw [show (a : ℚ) / (d : ℚ) = Rat.divInt (a : ℤ) d by
    rw [Rat.divInt_eq_div]; push_cast; rfl] at hdvd
  exact hd (hdvd.trans (Int.ofNat_dvd.mp (Rat.den_dvd (a : ℤ) d)))

private lemma pow_padicQPow_natCast {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ_[p]) (d : ℕ) :
    (PadicInt.padicQPow p q hq α) ^ d =
      PadicInt.padicQPow p (q ^ d) (norm_pow_sub_one_lt_one hq d) α :=
  (PadicInt.padicQPow_mul_exp (p := p) hq d (hn := norm_pow_sub_one_lt_one hq d) α).symm

private lemma fermionicQIntegral_congr_q (hp2 : p ≠ 2) {q₁ q₂ : K}
    (hq₁ : ‖q₁ - 1‖ < 1) (hq₂ : ‖q₂ - 1‖ < 1) (hqq : q₁ = q₂) (g : C(ℤ_[p], K)) :
    PadicInt.fermionicQIntegral p hp2 q₁ hq₁ g = PadicInt.fermionicQIntegral p hp2 q₂ hq₂ g := by
  subst hqq; rfl

/-- Quotient form of Equation (1) when `padicQPow p q hq α ≠ 1`:
`widetilde{G}_{n,q}^{(α)}(x) = n * ∫_{ℤ_p} ((1 - q^{α(x+ξ)}) / (1 - q^α))^{n-1} dμ_q(ξ)`. -/
theorem weightedQGenocchiPoly_eq_div (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {α : ℤ_[p]} (hα : PadicInt.padicQPow p q hq α ≠ 1) (x : ℤ_[p]) (n : ℕ) :
    weightedQGenocchiPoly p hp2 q hq α x n =
      (n : K) * PadicInt.fermionicQIntegral p hp2 q hq
        (⟨fun ξ ↦ (1 - PadicInt.padicQPow p q hq (α * (x + ξ))) /
          (1 - PadicInt.padicQPow p q hq α), by fun_prop⟩ ^ (n - 1)) := by
  rw [weightedQGenocchiPoly_def]; congr 2; ext ξ
  simp only [ContinuousMap.pow_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  congr 1
  have h1 : 1 - PadicInt.padicQPow p q hq α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  refine mul_left_cancel₀ h1 ?_
  rw [mul_div_cancel₀ _ h1, PadicInt.one_sub_mul_padicQBracket, padicQPow_padicQPow]

/-- Clearing denominators in Equation (3):
`(1 - q^α)^n * \widetilde{G}_{n+1,q}^{(α)}(x) =
(n+1)(1+q) \sum_{l=0}^n \binom{n}{l} (-1)^l q^{\alpha l x} / (1 + q^{\alpha l + 1})`. -/
theorem weightedQGenocchiPoly_mul_sub_one_pow (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α x : ℤ_[p]) (n : ℕ) :
    (1 - PadicInt.padicQPow p q hq α) ^ n * weightedQGenocchiPoly p hp2 q hq α x (n + 1) =
      ((n + 1 : ℕ) : K) * (1 + q) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (-1 : K) ^ l *
          (PadicInt.padicQPow p q hq (α * ((l : ℤ_[p]) * x)) /
            (1 + q * PadicInt.padicQPow p q hq (α * (l : ℤ_[p])))) := by
  set u := PadicInt.padicQPow p q hq α
  have hu : ‖u - 1‖ < 1 := norm_padicQPow_sub_one_lt_one hq α
  rw [weightedQGenocchiPoly_def]
  simp only [Nat.add_sub_cancel]
  rw [← mul_assoc, mul_comm ((1 - u) ^ n), mul_assoc, ← smul_eq_mul ((1 - u) ^ n),
    ← map_smul]
  have hbin : (1 - u) ^ n •
      ((PadicInt.padicQBracket p u hu).comp ⟨fun ξ ↦ x + ξ, by fun_prop⟩ ^ n) =
      ∑ l ∈ Finset.range (n + 1), ((n.choose l : K) * (-1 : K) ^ l *
        PadicInt.padicQPow p q hq (α * ((l : ℤ_[p]) * x))) •
        PadicInt.padicQPow p (PadicInt.padicQPow p q hq (α * (l : ℤ_[p])))
          (norm_padicQPow_sub_one_lt_one hq _) := by
    ext ξ
    simp only [ContinuousMap.smul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ContinuousMap.sum_apply, smul_eq_mul]
    rw [← mul_pow, PadicInt.one_sub_mul_padicQBracket, sub_eq_add_neg, add_comm (1 : K), add_pow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpow_l : PadicInt.padicQPow p u hu (x + ξ) ^ l =
        PadicInt.padicQPow p q hq (α * ((l : ℤ_[p]) * x)) *
          PadicInt.padicQPow p (PadicInt.padicQPow p q hq (α * (l : ℤ_[p])))
            (norm_padicQPow_sub_one_lt_one hq _) ξ := by
      rw [← padicQPow_mul_natCast, padicQPow_padicQPow, padicQPow_padicQPow,
        ← PadicInt.padicQPow_add]
      congr 1; ring
    rw [one_pow, mul_one, neg_pow, hpow_l]; ring
  rw [hbin, map_sum, Finset.mul_sum, mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, PadicInt.fermionicQIntegral_padicQPow hp2 hq _, smul_eq_mul]
  ring

/-- **Equation (3)** (`arXiv:1212.5837v1`, line 201): explicit alternating binomial sum for
$\widetilde{G}_{n+1,q}^{(\alpha)}(x)$ when `padicQPow p q hq α ≠ 1`. -/
theorem weightedQGenocchiPoly_succ_eq (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {α : ℤ_[p]} (hα : PadicInt.padicQPow p q hq α ≠ 1) (x : ℤ_[p]) (n : ℕ) :
    weightedQGenocchiPoly p hp2 q hq α x (n + 1) =
      ((n + 1 : ℕ) : K) * ((1 + q) / (1 - PadicInt.padicQPow p q hq α) ^ n) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (-1 : K) ^ l *
          (PadicInt.padicQPow p q hq (α * ((l : ℤ_[p]) * x)) /
            (1 + q * PadicInt.padicQPow p q hq (α * (l : ℤ_[p])))) := by
  have h1 : (1 - PadicInt.padicQPow p q hq α) ^ n ≠ 0 :=
    pow_ne_zero n (sub_ne_zero.mpr (Ne.symm hα))
  refine mul_left_cancel₀ h1 ?_
  rw [weightedQGenocchiPoly_mul_sub_one_pow hp2 hq α x n]
  calc ((n + 1 : ℕ) : K) * (1 + q) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (-1 : K) ^ l *
          (PadicInt.padicQPow p q hq (α * ((l : ℤ_[p]) * x)) /
            (1 + q * PadicInt.padicQPow p q hq (α * (l : ℤ_[p]))))
    _ = ((1 - PadicInt.padicQPow p q hq α) ^ n / (1 - PadicInt.padicQPow p q hq α) ^ n) *
        (((n + 1 : ℕ) : K) * (1 + q) *
          ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (-1 : K) ^ l *
            (PadicInt.padicQPow p q hq (α * ((l : ℤ_[p]) * x)) /
              (1 + q * PadicInt.padicQPow p q hq (α * (l : ℤ_[p]))))) := by
        rw [div_self h1, one_mul]
    _ = (1 - PadicInt.padicQPow p q hq α) ^ n *
        (((n + 1 : ℕ) : K) * ((1 + q) / (1 - PadicInt.padicQPow p q hq α) ^ n) *
          ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (-1 : K) ^ l *
            (PadicInt.padicQPow p q hq (α * ((l : ℤ_[p]) * x)) /
              (1 + q * PadicInt.padicQPow p q hq (α * (l : ℤ_[p]))))) := by ring

/-- **Equation (2)** (`arXiv:1212.5837v1`, line 198): explicit alternating binomial sum for
$\widetilde{G}_{n+1,q}^{(\alpha)}$ when `padicQPow p q hq α ≠ 1`. -/
theorem weightedQGenocchiNum_succ_eq (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {α : ℤ_[p]} (hα : PadicInt.padicQPow p q hq α ≠ 1) (n : ℕ) :
    weightedQGenocchiNum p hp2 q hq α (n + 1) =
      ((n + 1 : ℕ) : K) * ((1 + q) / (1 - PadicInt.padicQPow p q hq α) ^ n) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (-1 : K) ^ l *
          ((1 : K) / (1 + q * PadicInt.padicQPow p q hq (α * (l : ℤ_[p])))) := by
  rw [weightedQGenocchiNum_def, weightedQGenocchiPoly_succ_eq hp2 hq hα 0 n]
  simp only [mul_zero, PadicInt.padicQPow_zero]

/-- **Equation (4)** (repaired exponent $\alpha(l - 1)x$, `arXiv:1212.5837v1`, line 205):
binomial expansion of $\widetilde{G}_{n,q}^{(\alpha)}(x)$ in terms of weighted $q$-Genocchi
numbers. -/
theorem weightedQGenocchiPoly_eq_sum (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α x : ℤ_[p]) (n : ℕ) :
    weightedQGenocchiPoly p hp2 q hq α x n =
      ∑ l ∈ Finset.Icc 1 n, (n.choose l : K) *
        PadicInt.padicQPow p q hq (α * (((l - 1 : ℕ) : ℤ_[p]) * x)) *
        weightedQGenocchiNum p hp2 q hq α l *
        (PadicInt.padicQBracket p (PadicInt.padicQPow p q hq α)
          (norm_padicQPow_sub_one_lt_one hq α) x) ^ (n - l) := by
  cases n with
  | zero => simp
  | succ m =>
    set u := PadicInt.padicQPow p q hq α
    have hu : ‖u - 1‖ < 1 := norm_padicQPow_sub_one_lt_one hq α
    have hbin : ((PadicInt.padicQBracket p u hu).comp ⟨fun ξ ↦ x + ξ, by fun_prop⟩) ^ m =
        ∑ k ∈ Finset.range (m + 1),
          ((m.choose k : K) * PadicInt.padicQPow p q hq (α * ((k : ℤ_[p]) * x)) *
            (PadicInt.padicQBracket p u hu x) ^ (m - k)) •
          ((PadicInt.padicQBracket p u hu).comp ⟨fun ξ ↦ (0 : ℤ_[p]) + ξ, by fun_prop⟩ ^ k) := by
      ext ξ
      simp only [ContinuousMap.pow_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, zero_add]
      rw [PadicInt.padicQBracket_add, add_comm (PadicInt.padicQBracket p u hu x), add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpow_k : PadicInt.padicQPow p u hu x ^ k =
          PadicInt.padicQPow p q hq (α * ((k : ℤ_[p]) * x)) := by
        rw [← padicQPow_mul_natCast, padicQPow_padicQPow]; congr 1; ring
      rw [mul_pow, hpow_k]; ring
    rw [weightedQGenocchiPoly_def]
    simp only [Nat.add_sub_cancel]
    have hIcc : Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 2) := rfl
    rw [hbin, map_sum, Finset.mul_sum, hIcc,
      ← Finset.sum_Ico_add' (fun l ↦ ((m + 1).choose l : K) *
        PadicInt.padicQPow p q hq (α * (((l - 1 : ℕ) : ℤ_[p]) * x)) *
        weightedQGenocchiNum p hp2 q hq α l *
        (PadicInt.padicQBracket p u hu x) ^ (m + 1 - l)) 0 (m + 1) 1,
      ← Finset.range_eq_Ico]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    simp only [Nat.add_sub_cancel, weightedQGenocchiNum_def, weightedQGenocchiPoly_def]
    have hch : ((m + 1 : ℕ) : K) * (m.choose k : K) =
        ((m + 1).choose (k + 1) : K) * ((k + 1 : ℕ) : K) := by
      simpa only [Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → K) (Nat.add_one_mul_choose_eq m k)
    calc ((m + 1 : ℕ) : K) * ((m.choose k : K) *
          PadicInt.padicQPow p q hq (α * ((k : ℤ_[p]) * x)) *
          (PadicInt.padicQBracket p u hu x) ^ (m - k) *
          PadicInt.fermionicQIntegral p hp2 q hq
            ((PadicInt.padicQBracket p u hu).comp ⟨fun ξ ↦ (0 : ℤ_[p]) + ξ, by fun_prop⟩ ^ k))
      _ = (((m + 1 : ℕ) : K) * (m.choose k : K)) *
          PadicInt.padicQPow p q hq (α * ((k : ℤ_[p]) * x)) *
          PadicInt.fermionicQIntegral p hp2 q hq
            ((PadicInt.padicQBracket p u hu).comp ⟨fun ξ ↦ (0 : ℤ_[p]) + ξ, by fun_prop⟩ ^ k) *
          (PadicInt.padicQBracket p u hu x) ^ (m - k) := by ring
      _ = ((m + 1).choose (k + 1) : K) *
          PadicInt.padicQPow p q hq (α * ((k : ℤ_[p]) * x)) *
          (((k + 1 : ℕ) : K) * PadicInt.fermionicQIntegral p hp2 q hq
            ((PadicInt.padicQBracket p u hu).comp ⟨fun ξ ↦ (0 : ℤ_[p]) + ξ, by fun_prop⟩ ^ k)) *
          (PadicInt.padicQBracket p u hu x) ^ (m - k) := by rw [hch]; ring
      _ = ((m + 1).choose (k + 1) : K) *
          PadicInt.padicQPow p q hq (α * ((k : ℤ_[p]) * x)) *
          (((k + 1 : ℕ) : K) * PadicInt.fermionicQIntegral p hp2 q hq
            ((PadicInt.padicQBracket p (PadicInt.padicQPow p q hq α)
              (norm_padicQPow_sub_one_lt_one hq α)).comp
              ⟨fun ξ ↦ (0 : ℤ_[p]) + ξ, by fun_prop⟩ ^ k)) *
          (PadicInt.padicQBracket p u hu x) ^ (m + 1 - (k + 1)) := by
        simp only [u, Nat.add_sub_add_right]

/-- **Equation (5)** (repaired base $q^d$, `arXiv:1212.5837v1`, line 213): odd-step multiplication
theorem for $\widetilde{G}_{n,q}^{(\alpha)}(dx)$ when `Odd d` and `¬ p ∣ d`. -/
theorem weightedQGenocchiPoly_mul_odd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {d : ℕ} (hd : Odd d) (hd_coprime : ¬ p ∣ d) (α x : ℤ_[p]) (n : ℕ) :
    weightedQGenocchiPoly p hp2 q hq α ((d : ℤ_[p]) * x) n =
      ((1 + q) / (1 + q ^ d)) *
        (QAnalogue.qInt (PadicInt.padicQPow p q hq α) d) ^ (n - 1) *
        ∑ a ∈ Finset.range d, (-q) ^ a *
          weightedQGenocchiPoly p hp2 (q ^ d) (norm_pow_sub_one_lt_one hq d) α
            (x + PadicInt.ofRat p ((a : ℚ) / d)) n := by
  set u := PadicInt.padicQPow p q hq α
  have hu : ‖u - 1‖ < 1 := norm_padicQPow_sub_one_lt_one hq α
  have hud : u ^ d = PadicInt.padicQPow p (q ^ d) (norm_pow_sub_one_lt_one hq d) α :=
    pow_padicQPow_natCast hq α d
  have hbr : PadicInt.padicQBracket p (u ^ d) (norm_pow_sub_one_lt_one hu d) =
      PadicInt.padicQBracket p (PadicInt.padicQPow p (q ^ d) (norm_pow_sub_one_lt_one hq d) α)
        (norm_padicQPow_sub_one_lt_one _ α) := by
    simp only [hud]
  have hd_mul_rat : ∀ a : ℕ, (d : ℤ_[p]) * PadicInt.ofRat p ((a : ℚ) / d) = (a : ℤ_[p]) := by
    intro a
    have hden := PadicInt.coe_ofRat (p := p) (not_dvd_natDiv_den hd_coprime a)
    apply PadicInt.ext
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, hden, PadicInt.coe_natCast,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.pos.ne')
  rw [weightedQGenocchiPoly_def, fermionicQIntegral_distribution_odd hp2 hq hd, smul_eq_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [weightedQGenocchiPoly_def]
  have hint : PadicInt.fermionicQIntegral p hp2 (q ^ d) (norm_pow_sub_one_lt_one hq d)
      (((PadicInt.padicQBracket p u hu).comp
        ⟨fun ξ ↦ (d : ℤ_[p]) * x + ξ, by fun_prop⟩ ^ (n - 1)).comp
        ⟨fun ξ ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * ξ, by fun_prop⟩) =
      (QAnalogue.qInt u d) ^ (n - 1) *
        PadicInt.fermionicQIntegral p hp2 (q ^ d) (norm_pow_sub_one_lt_one hq d)
          ((PadicInt.padicQBracket p (PadicInt.padicQPow p (q ^ d) (norm_pow_sub_one_lt_one hq d) α)
            (norm_padicQPow_sub_one_lt_one _ α)).comp
            ⟨fun ξ ↦ (x + PadicInt.ofRat p ((a : ℚ) / d)) + ξ, by fun_prop⟩ ^ (n - 1)) := by
    rw [← smul_eq_mul (QAnalogue.qInt u d ^ (n - 1)), ← map_smul]
    congr 1; ext ξ
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.pow_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    have harg : (d : ℤ_[p]) * x + ((a : ℤ_[p]) + (d : ℤ_[p]) * ξ) =
        (d : ℤ_[p]) * ((x + PadicInt.ofRat p ((a : ℚ) / d)) + ξ) := by
      rw [mul_add, mul_add, hd_mul_rat]; ring
    rw [harg, padicQBracket_natCast_mul hu d, mul_pow, hbr]
  rw [hint]; ring

/-! ### 3. Bracket-power distribution identities (Equations (7) and (8)) -/

/-- **Equation (7)** (repaired weight $(-q)^i$ and odd $m$, `arXiv:1212.5837v1`, line 382):
`∫_{ℤ_p} ([x + ξ]_{q^α})^k dμ_q(ξ)` expanded over residue classes modulo odd `m` coprime to `p`. -/
theorem fermionicQIntegral_padicQBracket_pow_distribution_odd (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) {m : ℕ} (hm : Odd m) (hm_coprime : ¬ p ∣ m) (α x : ℤ_[p]) (k : ℕ) :
    PadicInt.fermionicQIntegral p hp2 q hq
      ((PadicInt.padicQBracket p (PadicInt.padicQPow p q hq α)
        (norm_padicQPow_sub_one_lt_one hq α)).comp ⟨fun ξ ↦ x + ξ, by fun_prop⟩ ^ k) =
      (QAnalogue.qInt (PadicInt.padicQPow p q hq α) m) ^ k * ((1 + q) / (1 + q ^ m)) *
        ∑ i ∈ Finset.range m, (-q) ^ i *
          PadicInt.fermionicQIntegral p hp2 (q ^ m) (norm_pow_sub_one_lt_one hq m)
            ((PadicInt.padicQBracket p
              (PadicInt.padicQPow p (q ^ m) (norm_pow_sub_one_lt_one hq m) α)
              (norm_padicQPow_sub_one_lt_one _ α)).comp
              ⟨fun ξ ↦ ξ + (x + (i : ℤ_[p])) * PadicInt.ofRat p ((1 : ℚ) / m),
                by fun_prop⟩ ^ k) := by
  have hchar : CharZero K := ⟨fun a b h ↦ Nat.cast_injective (R := ℚ_[p])
    ((algebraMap ℚ_[p] K).injective (by simpa using h))⟩
  have h := weightedQGenocchiPoly_mul_odd hp2 hq hm hm_coprime α
    (x * PadicInt.ofRat p ((1 : ℚ) / m)) (k + 1)
  have h1_coe : ((PadicInt.ofRat p ((1 : ℚ) / m) : ℤ_[p]) : ℚ_[p]) = 1 / (m : ℚ_[p]) := by
    simpa using PadicInt.coe_ofRat (p := p) (not_dvd_natDiv_den hm_coprime 1)
  have hm_rat : (m : ℤ_[p]) * PadicInt.ofRat p ((1 : ℚ) / m) = 1 := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, h1_coe, PadicInt.coe_one]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.pos.ne')
  have hmx : (m : ℤ_[p]) * (x * PadicInt.ofRat p ((1 : ℚ) / m)) = x := by
    rw [← mul_assoc, mul_comm (m : ℤ_[p]) x, mul_assoc, hm_rat, mul_one]
  rw [hmx, weightedQGenocchiPoly_def] at h
  simp only [Nat.add_sub_cancel] at h
  have hk1 : ((k + 1 : ℕ) : K) ≠ 0 :=
    (@Nat.cast_ne_zero K _ hchar (k + 1)).mpr (Nat.succ_ne_zero k)
  refine mul_left_cancel₀ hk1 ?_
  rw [h]
  simp only [weightedQGenocchiPoly_def, Nat.add_sub_cancel]
  rw [mul_comm ((1 + q) / (1 + q ^ m))]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_coe :
      ((PadicInt.ofRat p ((i : ℚ) / m) : ℤ_[p]) : ℚ_[p]) = (i : ℚ_[p]) / (m : ℚ_[p]) := by
    simpa using PadicInt.coe_ofRat (p := p) (not_dvd_natDiv_den hm_coprime i)
  have harg : x * PadicInt.ofRat p ((1 : ℚ) / m) + PadicInt.ofRat p ((i : ℚ) / m) =
      (x + (i : ℤ_[p])) * PadicInt.ofRat p ((1 : ℚ) / m) := by
    have hi_eq : PadicInt.ofRat p ((i : ℚ) / m) =
        (i : ℤ_[p]) * PadicInt.ofRat p ((1 : ℚ) / m) := by
      apply PadicInt.ext
      rw [hi_coe, PadicInt.coe_mul, PadicInt.coe_natCast, h1_coe]
      ring
    rw [hi_eq, add_mul]
  rw [harg]; ring

/-- Definitional unfolding of `shiftedBracketIntegral`. -/
theorem shiftedBracketIntegral_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ_[p]) (m a N : ℕ) :
    shiftedBracketIntegral p hp2 q hq α m a N =
      PadicInt.fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N)
        ((PadicInt.padicQBracket p (PadicInt.padicQPow p q hq α)
          (norm_padicQPow_sub_one_lt_one hq α)).comp
          ⟨fun ξ ↦ (a : ℤ_[p]) + (N : ℤ_[p]) * ξ, by fun_prop⟩ ^ m) :=
  rfl

/-- Factorization of `shiftedBracketIntegral` when `0 < N` and `¬ p ∣ N`. -/
theorem shiftedBracketIntegral_eq_qInt_mul (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {N : ℕ} (hN_pos : 0 < N) (hN_coprime : ¬ p ∣ N) (α : ℤ_[p]) (m a : ℕ) :
    shiftedBracketIntegral p hp2 q hq α m a N =
      (QAnalogue.qInt (PadicInt.padicQPow p q hq α) N) ^ m *
        PadicInt.fermionicQIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N)
          ((PadicInt.padicQBracket p
            (PadicInt.padicQPow p (q ^ N) (norm_pow_sub_one_lt_one hq N) α)
            (norm_padicQPow_sub_one_lt_one _ α)).comp
            ⟨fun ξ ↦ ξ + PadicInt.ofRat p ((a : ℚ) / N), by fun_prop⟩ ^ m) := by
  set u := PadicInt.padicQPow p q hq α
  have hu : ‖u - 1‖ < 1 := norm_padicQPow_sub_one_lt_one hq α
  have huN : u ^ N = PadicInt.padicQPow p (q ^ N) (norm_pow_sub_one_lt_one hq N) α :=
    pow_padicQPow_natCast hq α N
  have hbr : PadicInt.padicQBracket p (u ^ N) (norm_pow_sub_one_lt_one hu N) =
      PadicInt.padicQBracket p (PadicInt.padicQPow p (q ^ N) (norm_pow_sub_one_lt_one hq N) α)
        (norm_padicQPow_sub_one_lt_one _ α) := by
    simp only [huN]
  have hN_mul_rat : (N : ℤ_[p]) * PadicInt.ofRat p ((a : ℚ) / N) = (a : ℤ_[p]) := by
    have hden := PadicInt.coe_ofRat (p := p) (not_dvd_natDiv_den hN_coprime a)
    apply PadicInt.ext
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, hden, PadicInt.coe_natCast,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')
  rw [shiftedBracketIntegral_def, ← smul_eq_mul, ← map_smul]; congr 1; ext ξ
  simp only [ContinuousMap.pow_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.smul_apply, smul_eq_mul]
  have harg : (a : ℤ_[p]) + (N : ℤ_[p]) * ξ =
      (N : ℤ_[p]) * (ξ + PadicInt.ofRat p ((a : ℚ) / N)) := by
    rw [mul_add, hN_mul_rat, add_comm]
  rw [harg, padicQBracket_natCast_mul hu N, mul_pow, hbr]

/-- **Equation (8)** (repaired weight $(-q^N)^i$, `arXiv:1212.5837v1`, line 401):
$p$-step distribution identity for `shiftedBracketIntegral`. -/
theorem fermionicQIntegral_padicQBracket_pow_prime_step (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ_[p]) (m a N : ℕ) :
    shiftedBracketIntegral p hp2 q hq α m a N =
      ((1 + q ^ N) / (1 + q ^ (N * p))) *
        ∑ i ∈ Finset.range p, (-q ^ N) ^ i *
          shiftedBracketIntegral p hp2 q hq α m (a + i * N) (N * p) := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  nth_rw 1 [shiftedBracketIntegral_def]
  rw [fermionicQIntegral_distribution_odd hp2 (norm_pow_sub_one_lt_one hq N) hp_odd,
    smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  nth_rw 1 [← pow_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shiftedBracketIntegral_def, smul_eq_mul]
  congr 2
  refine (fermionicQIntegral_congr_q hp2
    (norm_pow_sub_one_lt_one (norm_pow_sub_one_lt_one hq N) p)
    (norm_pow_sub_one_lt_one hq (N * p)) (pow_mul q N p).symm _).trans ?_
  congr 1; ext ξ
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.pow_apply,
    Nat.cast_add, Nat.cast_mul]
  congr 2; ring

/-- Scaling of `shiftedBracketIntegral` when the shift is divisible by `p`:
`shiftedBracketIntegral p hp2 q hq α m (p * b) (N * p) =
([p]_{q^α})^m * shiftedBracketIntegral p hp2 (q ^ p) (norm_pow_sub_one_lt_one hq p) α m b N`. -/
theorem shiftedBracketIntegral_mul_prime (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ_[p]) (m b N : ℕ) :
    shiftedBracketIntegral p hp2 q hq α m (p * b) (N * p) =
      (QAnalogue.qInt (PadicInt.padicQPow p q hq α) p) ^ m *
        shiftedBracketIntegral p hp2 (q ^ p) (norm_pow_sub_one_lt_one hq p) α m b N := by
  set u := PadicInt.padicQPow p q hq α
  have hu : ‖u - 1‖ < 1 := norm_padicQPow_sub_one_lt_one hq α
  have hup : u ^ p = PadicInt.padicQPow p (q ^ p) (norm_pow_sub_one_lt_one hq p) α :=
    pow_padicQPow_natCast hq α p
  have hbr : PadicInt.padicQBracket p (u ^ p) (norm_pow_sub_one_lt_one hu p) =
      PadicInt.padicQBracket p (PadicInt.padicQPow p (q ^ p) (norm_pow_sub_one_lt_one hq p) α)
        (norm_padicQPow_sub_one_lt_one _ α) := by
    simp only [hup]
  rw [shiftedBracketIntegral_def, shiftedBracketIntegral_def]
  have hq_pow : q ^ (N * p) = (q ^ p) ^ N := by rw [← pow_mul, mul_comm N p]
  rw [fermionicQIntegral_congr_q hp2
    (norm_pow_sub_one_lt_one hq (N * p))
    (norm_pow_sub_one_lt_one (norm_pow_sub_one_lt_one hq p) N) hq_pow,
    ← smul_eq_mul (QAnalogue.qInt u p ^ m), ← map_smul]
  congr 1; ext ξ
  simp only [ContinuousMap.pow_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.smul_apply, smul_eq_mul, Nat.cast_mul]
  have harg : (p : ℤ_[p]) * (b : ℤ_[p]) + (N : ℤ_[p]) * (p : ℤ_[p]) * ξ =
      (p : ℤ_[p]) * ((b : ℤ_[p]) + (N : ℤ_[p]) * ξ) := by ring
  rw [harg, padicQBracket_natCast_mul hu p, mul_pow, hbr]

end WeightedQGenocchi

end Papers.arxiv_1212_5837
