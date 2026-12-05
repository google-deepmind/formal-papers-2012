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

public import PaperLib.NumberTheory.Padics.TeichmullerQBracket

/-!
# Weighted Fermionic Odd-Modulus Distribution and $p$-adic $q$-Bracket Scaling

For an odd prime $p \ne 2$, an ultrametric normed field extension $K / \mathbb{Q}_p$, a complete
ultrametric normed $K$-vector space $E$, and $q \in K$ with $\lVert q - 1 \rVert < 1$, this module
establishes the weighted fermionic $p$-adic $q$-distribution law and its specialization to
modified $q$-Genocchi integrands (Section 1 Eq. (1.6) and Section 2 Eq. (2.2) of
`arXiv:1211.2350v1`), building directly on `PaperLib.NumberTheory.Padics.TeichmullerQBracket`:

1. **Weighted odd distribution relation** (`tendsto_fermionicQSum_mul_odd`,
   `fermionicQIntegral_distribution_odd`): for every odd $d \in \mathbb{N}$ (including $p \mid d$),
   $$I_{-q}(f) = \frac{1 + q}{1 + q^d} \sum_{a = 0}^{d - 1} (-q)^a
     I_{-q^d}\bigl(x \mapsto f(a + d x)\bigr),$$
   paired with even-modulus sharpness counterexamples
   (`not_fermionicQIntegral_distribution_even`,
   `not_fermionicQIntegral_distribution_two_three_four`).
2. **$p$-adic $q$-power and $q$-bracket algebra** (`padicQPow_mul_base`,
   `padicQBracket_natCast_mul`, `padicQBracket_eq_div_of_ne_one`): base-multiplication and
   natural-scaling laws `[d x]_u = [d]_u [x]_{u^d}` on $\mathbb{Z}_p$.
3. **Weighted integrand distribution (Eq. (2.2))**
   (`fermionicQIntegral_pow_bracket_distribution_odd`,
   `fermionicQIntegral_pow_bracket_distribution_odd_eq_div`): for every odd $d \in \mathbb{N}$,
   $$\int_{\mathbb{Z}_p} q^{-\xi} [x + \xi]_{q^\alpha}^k \,\mathrm{d}\mu_{-q}(\xi) =
     \frac{1 + q}{1 + q^d} \sum_{i = 0}^{d - 1} (-1)^i \int_{\mathbb{Z}_p}
     (q^d)^{-\xi} [x + i + d\xi]_{q^\alpha}^k \,\mathrm{d}\mu_{-q^d}(\xi),$$
   together with its $\mathbb{Q}_3$ even-modulus counterexample at $d = 2$
   (`not_fermionicQIntegral_pow_bracket_distribution_two_three_four`).

## Main declarations

* `Papers.arxiv_1211_2350.tendsto_fermionicQSum_mul_odd`,
  `Papers.arxiv_1211_2350.fermionicQIntegral_distribution_odd`,
  `Papers.arxiv_1211_2350.not_fermionicQIntegral_distribution_even`,
  `Papers.arxiv_1211_2350.not_fermionicQIntegral_distribution_two_three_four`: weighted odd
  distribution identity and even-modulus counterexamples.
* `Papers.arxiv_1211_2350.padicQPow_mul_base`,
  `Papers.arxiv_1211_2350.padicQBracket_natCast_mul`,
  `Papers.arxiv_1211_2350.padicQBracket_eq_div_of_ne_one`: base-compatibility and scaling laws
  for continuous $p$-adic $q$-powers and $q$-brackets.
* `Papers.arxiv_1211_2350.fermionicQIntegral_pow_bracket_distribution_odd`,
  `Papers.arxiv_1211_2350.fermionicQIntegral_pow_bracket_distribution_odd_eq_div`,
  `Papers.arxiv_1211_2350.not_fermionicQIntegral_pow_bracket_distribution_two_three_four`:
  Eq. (2.2) odd-modulus distribution identity and $d = 2$ sharpness witness.

## Source correspondence

- `main.tex` (`arXiv:1211.2350v1`):
  - Section 1 (`line 236`) and Section 2 Eq. (2.2) (`\label{equation 7}`, `lines 408-424`):
    `fermionicQIntegral_distribution_odd`, `fermionicQIntegral_pow_bracket_distribution_odd`,
    `fermionicQIntegral_pow_bracket_distribution_odd_eq_div`.

## Formalization Notes

- **Section 2, Eq. (2.2) (`\label{equation 7}`, `main.tex` lines 408-424, `arXiv:1211.2350v1`)**:
  the modulus $m$ must be odd (as in Section 1 Eq. (1.6)); at even $m = 2$, $k = 0$, $p = 3$, and
  $q = 4 \in \mathbb{Q}_3$, the left-hand side equals $5 / 2$ while the right-hand side vanishes
  (`not_fermionicQIntegral_pow_bracket_distribution_two_three_four`).
-/

@[expose] public section

namespace Papers.arxiv_1211_2350

open Filter Topology
open PadicInt

/-! ### 1. Weighted fermionic odd distribution relation -/

section WeightedOddDistribution

private lemma sum_range_mul_split {G : Type*} [AddCommMonoid G] (g : ℕ → G) (m n : ℕ) :
    ∑ ξ ∈ Finset.range (m * n), g ξ =
      ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range n, g (r + m * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (m * n) r]

private lemma sum_range_neg_pow_odd {A : Type*} [CommRing A] (a : A) {M : ℕ} (hM : Odd M) :
    (1 + a) * ∑ ξ ∈ Finset.range M, (-a) ^ ξ = 1 + a ^ M := by
  rw [← show ∑ ξ ∈ Finset.range M, ((-a) ^ ξ - (-a) ^ (ξ + 1)) = 1 + a ^ M by
      rw [Finset.sum_range_sub' (fun ξ ↦ (-a) ^ ξ) M, pow_zero, hM.neg_pow, sub_neg_eq_add],
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [pow_succ']; ring

private lemma one_add_pow_ne_zero {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1)
    (m : ℕ) : 1 + u ^ m ≠ 0 := by
  simpa only [zpow_natCast] using one_add_zpow_ne_zero hp2 hu m

private lemma norm_div_one_add_pow_eq_one {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1)
    (m : ℕ) : ‖(1 + u) / (1 + u ^ m)‖ = 1 := by
  rw [norm_div, show ‖1 + u‖ = 1 by simpa only [zpow_one] using norm_one_add_zpow_eq_one hp2 hu 1,
    show ‖1 + u ^ m‖ = 1 by simpa only [zpow_natCast] using norm_one_add_zpow_eq_one hp2 hu m,
    div_one]

section DistributionGeneral
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- For every odd natural number `d` (including `p ∣ d`) and `‖q - 1‖ < 1`, the `d`-rescaled
normalized fermionic $q$-sums over `Finset.range (d * p ^ N)` converge to
`PadicInt.fermionicQIntegral p hp2 q hq f`. -/
theorem tendsto_fermionicQSum_mul_odd (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d) {q : K}
    (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], E)) :
    Tendsto (fun N ↦ ((1 + q) / (1 + q ^ (d * p ^ N))) •
        ∑ x ∈ Finset.range (d * p ^ N), (-q) ^ x • f (x : ℤ_[p]))
      atTop (𝓝 (fermionicQIntegral p hp2 q hq f)) := by
  have hdiff : Tendsto (fun N ↦
      (((1 + q) / (1 + q ^ (d * p ^ N))) •
        ∑ x ∈ Finset.range (d * p ^ N), (-q) ^ x • f (x : ℤ_[p])) -
      fermionicQSum p q f N) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδpos, hδf⟩ := f.uniform_continuity (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := PadicInt.exists_pow_neg_lt p hδpos
    refine ⟨N₀, fun N hN ↦ ?_⟩; set M := p ^ N
    have hoddM : Odd M := (hp.out.odd_of_ne_two hp2).pow
    have hsplit : ∑ x ∈ Finset.range (d * M), (-q) ^ x • f (x : ℤ_[p]) =
        ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range d,
          (-q) ^ (r + M * j) • f ((r + M * j : ℕ) : ℤ_[p]) := by
      rw [mul_comm d M, sum_range_mul_split _ M d]
    have hinner : ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range d, (-q) ^ (r + M * j) • f (r : ℤ_[p]) =
        (∑ j ∈ Finset.range d, (-(q ^ M)) ^ j) • ∑ r ∈ Finset.range M, (-q) ^ r • f (r : ℤ_[p]) :=
      by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [pow_add, pow_mul, hoddM.neg_pow, mul_comm ((-q) ^ r), smul_smul]
    have hcoeff : ((1 + q) / (1 + q ^ (d * M))) * ∑ j ∈ Finset.range d, (-(q ^ M)) ^ j =
        (1 + q) / (1 + q ^ M) := by
      rw [show ∑ j ∈ Finset.range d, (-(q ^ M)) ^ j = (1 + q ^ (d * M)) / (1 + q ^ M) from
          (eq_div_iff (one_add_pow_ne_zero hp2 hq M)).mpr (by
            rw [mul_comm, sum_range_neg_pow_odd (q ^ M) hd, ← pow_mul, mul_comm M d]),
        div_mul_div_cancel₀ (one_add_pow_ne_zero hp2 hq (d * M))]
    have hident : (((1 + q) / (1 + q ^ (d * M))) •
          ∑ x ∈ Finset.range (d * M), (-q) ^ x • f (x : ℤ_[p])) - fermionicQSum p q f N =
        ((1 + q) / (1 + q ^ (d * M))) • ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range d,
          (-q) ^ (r + M * j) • (f ((r + M * j : ℕ) : ℤ_[p]) - f (r : ℤ_[p])) := by
      rw [fermionicQSum_def, ← hcoeff, ← smul_smul, ← hinner, hsplit, ← smul_sub,
        ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_); rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
    rw [dist_zero_right, hident, norm_smul, norm_div_one_add_pow_eq_one hp2 hq (d * M), one_mul]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun r _ ↦
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun j _ ↦ ?_
      ).trans_lt (half_lt_self hε)
    rw [norm_smul, norm_pow, norm_neg, norm_eq_one_of_norm_sub_one_lt_one hq, one_pow, one_mul,
      ← dist_eq_norm]
    refine (hδf ?_).le
    rw [dist_eq_norm, show ((r + M * j : ℕ) : ℤ_[p]) - (r : ℤ_[p]) =
        (p : ℤ_[p]) ^ N * (j : ℤ_[p]) by push_cast [M]; ring, norm_mul, PadicInt.norm_p_pow]
    exact ((mul_le_of_le_one_right (zpow_nonneg (by positivity) _) (PadicInt.norm_le_one _)).trans
      (zpow_le_zpow_right₀ ((mod_cast hp.out.one_lt : (1 : ℝ) < p).le) (by omega))).trans_lt hN₀
  simpa only [zero_add, sub_add_cancel] using hdiff.add (tendsto_fermionicQSum hp2 hq f)

/-- **Weighted odd distribution relation**: for odd `p`, odd `d : ℕ` (including `p ∣ d`),
`‖q - 1‖ < 1`, and `f : C(ℤ_[p], E)`,
`I_{-q}(f) = ((1 + q) / (1 + q ^ d)) • ∑ a ∈ range d, (-q) ^ a • I_{-q^d}(x ↦ f(a + d * x))`. -/
theorem fermionicQIntegral_distribution_odd (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d) {q : K}
    (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], E)) :
    fermionicQIntegral p hp2 q hq f =
      ((1 + q) / (1 + q ^ d)) • ∑ a ∈ Finset.range d, (-q) ^ a •
        fermionicQIntegral p hp2 (q ^ d) (norm_pow_sub_one_lt_one hq d)
          (f.comp ⟨fun x ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩) := by
  let fa : ℕ → C(ℤ_[p], E) := fun a ↦ f.comp ⟨fun x ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩
  have hterm : ∀ N : ℕ, ((1 + q) / (1 + q ^ (d * p ^ N))) •
        ∑ x ∈ Finset.range (d * p ^ N), (-q) ^ x • f (x : ℤ_[p]) =
      ((1 + q) / (1 + q ^ d)) • ∑ a ∈ Finset.range d, (-q) ^ a •
        fermionicQSum p (q ^ d) (fa a) N := fun N ↦ by
    have hcoeff : (1 + q) / (1 + q ^ (d * p ^ N)) =
        ((1 + q) / (1 + q ^ d)) * ((1 + q ^ d) / (1 + (q ^ d) ^ (p ^ N))) := by
      rw [← pow_mul, div_mul_div_cancel₀ (one_add_pow_ne_zero hp2 hq d)]
    rw [sum_range_mul_split _ d (p ^ N), hcoeff, mul_smul, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [fermionicQSum_def, smul_comm ((-q) ^ a)]
    refine congrArg (((1 + q ^ d) / (1 + (q ^ d) ^ (p ^ N))) • ·) ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [fa, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Nat.cast_add, Nat.cast_mul]
    rw [pow_add, pow_mul, hd.neg_pow, mul_smul]
  exact tendsto_nhds_unique (tendsto_fermionicQSum_mul_odd hp2 hd hq f)
    (((tendsto_finsetSum (Finset.range d) fun a _ ↦
      (tendsto_fermionicQSum hp2 (norm_pow_sub_one_lt_one hq d) (fa a)).const_smul
        ((-q) ^ a)).const_smul ((1 + q) / (1 + q ^ d))).congr fun N ↦ (hterm N).symm)

variable [CompleteSpace K] in
/-- Even-modulus sharpness: for every even `d` and every `‖q - 1‖ < 1`, the weighted distribution
relation fails on `ContinuousMap.const ℤ_[p] (1 : K)`. -/
theorem not_fermionicQIntegral_distribution_even (hp2 : p ≠ 2) {d : ℕ}
    (hd : Even d) {q : K} (hq : ‖q - 1‖ < 1) :
    fermionicQIntegral p hp2 q hq (ContinuousMap.const ℤ_[p] (1 : K)) ≠
      ((1 + q) / (1 + q ^ d)) • ∑ a ∈ Finset.range d, (-q) ^ a •
        fermionicQIntegral p hp2 (q ^ d) (norm_pow_sub_one_lt_one hq d)
          ((ContinuousMap.const ℤ_[p] (1 : K)).comp
            ⟨fun x ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩) := by
  have hcomp : ∀ a : ℕ, (ContinuousMap.const ℤ_[p] (1 : K)).comp
      ⟨fun x ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩ = ContinuousMap.const ℤ_[p] (1 : K) :=
    fun _ ↦ by ext; rfl
  have heven_sum : (1 + q) * ∑ a ∈ Finset.range d, (-q) ^ a = 1 - q ^ d := by
    rw [← show ∑ a ∈ Finset.range d, ((-q) ^ a - (-q) ^ (a + 1)) = 1 - q ^ d by
        rw [Finset.sum_range_sub' (fun a ↦ (-q) ^ a) d, pow_zero, hd.neg_pow],
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [pow_succ']; ring
  simp only [hcomp, fermionicQIntegral_const, smul_eq_mul, mul_one, div_mul_eq_mul_div, heven_sum]
  intro heq
  have hmul := (eq_div_iff (one_add_pow_ne_zero hp2 hq d)).mp heq
  have h2qd : (2 : K) * q ^ d = 0 := by linear_combination hmul
  rcases mul_eq_zero.mp h2qd with h2 | hqd0
  · exact norm_ne_zero_iff.mp (by rw [norm_two_eq_one_of_ne_two (p := p) hp2]; exact one_ne_zero) h2
  · exact pow_ne_zero d (ne_zero_of_norm_sub_one_lt_one hq) hqd0

end DistributionGeneral

private lemma norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num

/-- Sharpness counterexample in `ℚ_[3]` at `d = 2`, `q = 4` on
`ContinuousMap.const ℤ_[3] (1 : ℚ_[3])`: the LHS equals `1` whereas the RHS equals `-15 / 17 ≠ 1`.
-/
theorem not_fermionicQIntegral_distribution_two_three_four :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      let c1 : C(ℤ_[3], ℚ_[3]) := ContinuousMap.const ℤ_[3] (1 : ℚ_[3])
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq c1 = 1 ∧
      (((1 + (4 : ℚ_[3])) / (1 + (4 : ℚ_[3]) ^ 2)) •
        ∑ a ∈ Finset.range 2, (-(4 : ℚ_[3])) ^ a •
          fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ 2) (norm_pow_sub_one_lt_one hq 2)
            (c1.comp ⟨fun x ↦ (a : ℤ_[3]) + (2 : ℤ_[3]) * x, by fun_prop⟩)) = -15 / 17 ∧
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq c1 ≠
        ((1 + (4 : ℚ_[3])) / (1 + (4 : ℚ_[3]) ^ 2)) •
          ∑ a ∈ Finset.range 2, (-(4 : ℚ_[3])) ^ a •
            fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ 2) (norm_pow_sub_one_lt_one hq 2)
              (c1.comp ⟨fun x ↦ (a : ℤ_[3]) + (2 : ℤ_[3]) * x, by fun_prop⟩) := by
  refine ⟨norm_four_sub_one_padic_three, fermionicQIntegral_const (by decide) _ 1, ?_,
    not_fermionicQIntegral_distribution_even (p := 3) (by decide) ⟨1, rfl⟩ _⟩
  have hcomp : ∀ a : ℕ, (ContinuousMap.const ℤ_[3] (1 : ℚ_[3])).comp
      ⟨fun x ↦ (a : ℤ_[3]) + (2 : ℤ_[3]) * x, by fun_prop⟩ =
      ContinuousMap.const ℤ_[3] (1 : ℚ_[3]) := fun _ ↦ by ext; rfl
  simp only [hcomp, fermionicQIntegral_const, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, smul_eq_mul, mul_one]
  norm_num

end WeightedOddDistribution

/-! ### 2. Continuous $p$-adic $q$-power and $q$-bracket helpers -/

section PadicQHelpers
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [CompleteSpace K]

/-- Base-congruence lemma for `PadicInt.padicQPow`. -/
theorem padicQPow_congr_base {u₁ u₂ : K} (hu₁ : ‖u₁ - 1‖ < 1) (hu₂ : ‖u₂ - 1‖ < 1)
    (hu : u₁ = u₂) : padicQPow p u₁ hu₁ = padicQPow p u₂ hu₂ := by subst hu; rfl

/-- Base-congruence lemma for `PadicInt.padicQBracket`. -/
theorem padicQBracket_congr_base {u₁ u₂ : K} (hu₁ : ‖u₁ - 1‖ < 1) (hu₂ : ‖u₂ - 1‖ < 1)
    (hu : u₁ = u₂) : padicQBracket p u₁ hu₁ = padicQBracket p u₂ hu₂ := by subst hu; rfl

/-- Base-and-integrand congruence lemma for `PadicInt.fermionicQIntegral`. -/
theorem fermionicQIntegral_congr_base [IsUltrametricDist K] (hp2 : p ≠ 2) {q₁ q₂ : K}
    (hq₁ : ‖q₁ - 1‖ < 1) (hq₂ : ‖q₂ - 1‖ < 1) (hq : q₁ = q₂) {f₁ f₂ : C(ℤ_[p], K)}
    (hf : f₁ = f₂) : fermionicQIntegral p hp2 q₁ hq₁ f₁ = fermionicQIntegral p hp2 q₂ hq₂ f₂ := by
  subst hq; subst hf; rfl

/-- Rational-quotient formula `padicQBracket p u hu z = (1 - padicQPow p u hu z) / (1 - u)` when
`u ≠ 1`. -/
theorem padicQBracket_eq_div_of_ne_one {u : K} (hu : ‖u - 1‖ < 1) (hu1 : u ≠ 1) (z : ℤ_[p]) :
    padicQBracket p u hu z = (1 - padicQPow p u hu z) / (1 - u) :=
  (eq_div_iff (sub_ne_zero.mpr hu1.symm)).mpr (by rw [mul_comm, one_sub_mul_padicQBracket])

/-- Base-multiplication law `u^x * v^x = (u * v)^x` for `PadicInt.padicQPow`. -/
theorem padicQPow_mul_base [IsUltrametricDist K] {u v : K} (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1)
    (x : ℤ_[p]) :
    padicQPow p u hu x * padicQPow p v hv x =
      padicQPow p (u * v) (norm_mul_sub_one_lt_one hu hv) x :=
  congrFun (PadicInt.denseRange_natCast.equalizer
    ((padicQPow p u hu).continuous.mul (padicQPow p v hv).continuous)
    (padicQPow p (u * v) (norm_mul_sub_one_lt_one hu hv)).continuous
    (funext fun m ↦ by
      change padicQPow p u hu (m : ℤ_[p]) * padicQPow p v hv (m : ℤ_[p]) =
        padicQPow p (u * v) (norm_mul_sub_one_lt_one hu hv) (m : ℤ_[p])
      rw [padicQPow_natCast, padicQPow_natCast, padicQPow_natCast, mul_pow])) x

/-- Continuous multiplicative scaling law `[d * x]_u = [d]_u * [x]_{u^d}` for
`PadicInt.padicQBracket` on `ℤ_[p]`. -/
theorem padicQBracket_natCast_mul [IsUltrametricDist K] {u : K} (hu : ‖u - 1‖ < 1) (d : ℕ)
    (x : ℤ_[p]) :
    padicQBracket p u hu ((d : ℤ_[p]) * x) =
      QAnalogue.qInt u d * padicQBracket p (u ^ d) (norm_pow_sub_one_lt_one hu d) x :=
  congrFun (PadicInt.denseRange_natCast.equalizer
    ((padicQBracket p u hu).continuous.comp (continuous_const.mul continuous_id))
    (continuous_const.mul (padicQBracket p (u ^ d) (norm_pow_sub_one_lt_one hu d)).continuous)
    (funext fun m ↦ by
      change padicQBracket p u hu ((d : ℤ_[p]) * (m : ℤ_[p])) =
        QAnalogue.qInt u d * padicQBracket p (u ^ d) (norm_pow_sub_one_lt_one hu d) (m : ℤ_[p])
      rw [← Nat.cast_mul, padicQBracket_natCast, padicQBracket_natCast, QAnalogue.qInt_mul])) x

end PadicQHelpers

/-! ### 3. Weighted odd-modulus distribution for `q^{-ξ} [x + ξ]_{q^α}^k` (Eq. (2.2)) -/

section PowBracketDistribution
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Weighted odd-modulus distribution identity (Eq. (2.2))**: for every odd `d : ℕ` (including
`p ∣ d`), `‖q - 1‖ < 1`, `α : ℤ`, `x : ℤ_[p]`, and `k : ℕ`,
`∫_{ℤ_p} q^{-ξ} [x + ξ]_{q^α}^k dμ_{-q}(ξ) = ((1 + q) / (1 + q^d)) *
  ∑ i < d, (-1)^i * ∫_{ℤ_p} (q^d)^{-ξ} [x + i + d ξ]_{q^α}^k dμ_{-q^d}(ξ)`. -/
theorem fermionicQIntegral_pow_bracket_distribution_odd (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d) {q : K}
    (hq : ‖q - 1‖ < 1) (α : ℤ) (x : ℤ_[p]) (k : ℕ) :
    fermionicQIntegral p hp2 q hq
        (padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) *
          ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
            ⟨fun ξ ↦ x + ξ, by fun_prop⟩) ^ k) =
      ((1 + q) / (1 + q ^ d)) * ∑ i ∈ Finset.range d, (-1 : K) ^ i *
        fermionicQIntegral p hp2 (q ^ d) (norm_pow_sub_one_lt_one hq d)
          (padicQPow p ((q ^ d)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq d)) *
            ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
              ⟨fun ξ ↦ x + (i : ℤ_[p]) + (d : ℤ_[p]) * ξ, by fun_prop⟩) ^ k) := by
  have hdist := fermionicQIntegral_distribution_odd (p := p) hp2 hd hq
    (padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) *
      ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
        ⟨fun ξ ↦ x + ξ, by fun_prop⟩) ^ k)
  rw [hdist, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, ← smul_eq_mul ((-q) ^ i), ← map_smul, ← smul_eq_mul ((-1 : K) ^ i), ← map_smul]
  refine congrArg (fermionicQIntegral p hp2 (q ^ d) (norm_pow_sub_one_lt_one hq d)) ?_
  ext ξ
  simp only [ContinuousMap.smul_apply, ContinuousMap.comp_apply, ContinuousMap.mul_apply,
    ContinuousMap.pow_apply, ContinuousMap.coe_mk, smul_eq_mul]
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  have hpow : (-q) ^ i * padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq)
        ((i : ℤ_[p]) + (d : ℤ_[p]) * ξ) =
      (-1 : K) ^ i *
        padicQPow p ((q ^ d)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq d)) ξ := by
    rw [padicQPow_add, padicQPow_natCast,
      show padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) ((d : ℤ_[p]) * ξ) =
        padicQPow p ((q ^ d)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq d)) ξ by
        have h1 := padicQPow_zpow_left (p := p) (norm_inv_sub_one_lt_one hq) (d : ℤ)
          (hm := by simpa only [zpow_natCast, inv_pow] using
            norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq d)) ξ
        simpa only [Int.cast_natCast, zpow_natCast, inv_pow] using h1.symm,
      neg_eq_neg_one_mul q, mul_pow, inv_pow]
    calc (-1 : K) ^ i * q ^ i * ((q ^ i)⁻¹ *
          padicQPow p ((q ^ d)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq d)) ξ)
        = (-1 : K) ^ i * (q ^ i * (q ^ i)⁻¹) *
            padicQPow p ((q ^ d)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq d)) ξ := by
          ring
      _ = (-1 : K) ^ i *
            padicQPow p ((q ^ d)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq d)) ξ := by
          rw [mul_inv_cancel₀ (pow_ne_zero i hq0), mul_one]
  rw [← mul_assoc, hpow, mul_assoc, add_assoc]

/-- Rational-quotient form of the odd-modulus distribution identity when `q ^ α ≠ 1` and
`q ^ (α * d) ≠ 1`, pulling out `((1 - q ^ (α * d)) / (1 - q ^ α)) ^ k`. -/
theorem fermionicQIntegral_pow_bracket_distribution_odd_eq_div (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ) (x : ℤ_[p]) (k : ℕ) (hα : q ^ α ≠ 1)
    (hαd : q ^ (α * (d : ℤ)) ≠ 1) :
    fermionicQIntegral p hp2 q hq
        (padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) *
          ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
            ⟨fun ξ ↦ x + ξ, by fun_prop⟩) ^ k) =
      ((1 - q ^ (α * (d : ℤ))) / (1 - q ^ α)) ^ k * ((1 + q) / (1 + q ^ d)) *
        ∑ i ∈ Finset.range d, (-1 : K) ^ i *
          fermionicQIntegral p hp2 (q ^ d) (norm_pow_sub_one_lt_one hq d)
            (padicQPow p ((q ^ d)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq d)) *
              ⟨fun ξ ↦ ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
                  (x + (i : ℤ_[p]) + (d : ℤ_[p]) * ξ)) / (1 - q ^ (α * (d : ℤ)))) ^ k,
                by fun_prop⟩) := by
  have h1 : 1 - q ^ α ≠ 0 := sub_ne_zero.mpr hα.symm
  have h2 : 1 - q ^ (α * (d : ℤ)) ≠ 0 := sub_ne_zero.mpr hαd.symm
  rw [fermionicQIntegral_pow_bracket_distribution_odd hp2 hd hq α x k,
    mul_assoc, mul_comm (((1 - q ^ (α * (d : ℤ))) / (1 - q ^ α)) ^ k), mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc]
  congr 1
  rw [mul_comm _ (((1 - q ^ (α * (d : ℤ))) / (1 - q ^ α)) ^ k)]
  have hconst : ((1 - q ^ (α * (d : ℤ))) / (1 - q ^ α)) ^ k *
        fermionicQIntegral p hp2 (q ^ d) (norm_pow_sub_one_lt_one hq d)
          (padicQPow p ((q ^ d)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq d)) *
            ⟨fun ξ ↦ ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
                (x + (i : ℤ_[p]) + (d : ℤ_[p]) * ξ)) / (1 - q ^ (α * (d : ℤ)))) ^ k,
              by fun_prop⟩) =
      fermionicQIntegral p hp2 (q ^ d) (norm_pow_sub_one_lt_one hq d)
        (((1 - q ^ (α * (d : ℤ))) / (1 - q ^ α)) ^ k •
          (padicQPow p ((q ^ d)⁻¹) (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq d)) *
            ⟨fun ξ ↦ ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
                (x + (i : ℤ_[p]) + (d : ℤ_[p]) * ξ)) / (1 - q ^ (α * (d : ℤ)))) ^ k,
              by fun_prop⟩)) := by
    rw [map_smul, smul_eq_mul]
  rw [hconst]
  refine congrArg (fermionicQIntegral p hp2 (q ^ d) (norm_pow_sub_one_lt_one hq d)) ?_
  ext ξ
  simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
  have hbr : padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
      (x + (i : ℤ_[p]) + (d : ℤ_[p]) * ξ) =
      ((1 - q ^ (α * (d : ℤ))) / (1 - q ^ α)) *
        ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
          (x + (i : ℤ_[p]) + (d : ℤ_[p]) * ξ)) / (1 - q ^ (α * (d : ℤ)))) := by
    have htel := (one_sub_mul_padicQBracket (p := p) (q ^ α) (norm_zpow_sub_one_lt_one hq α)
      (x + (i : ℤ_[p]) + (d : ℤ_[p]) * ξ)).symm
    field_simp
    linear_combination -htel
  rw [hbr, mul_pow]; ring

/-- **Sharpness counterexample for even modulus in Eq. (2.2)**: over `ℚ_[3]` with `p = 3`, `q = 4`,
`α = 1`, `x = 0`, `k = 0`, and even modulus `d = 2`, the left-hand side evaluates to `5 / 2`,
whereas the alternating two-term right-hand side vanishes. -/
theorem not_fermionicQIntegral_pow_bracket_distribution_two_three_four :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq
          (padicQPow 3 (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq) *
            ((padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ)) (norm_zpow_sub_one_lt_one hq 1)).comp
              ⟨fun ξ ↦ (0 : ℤ_[3]) + ξ, by fun_prop⟩) ^ 0) = 5 / 2 ∧
      ((1 + (4 : ℚ_[3])) / (1 + (4 : ℚ_[3]) ^ 2)) * ∑ i ∈ Finset.range 2, (-1 : ℚ_[3]) ^ i *
          fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ 2) (norm_pow_sub_one_lt_one hq 2)
            (padicQPow 3 (((4 : ℚ_[3]) ^ 2)⁻¹)
                (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq 2)) *
              ((padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ)) (norm_zpow_sub_one_lt_one hq 1)).comp
                ⟨fun ξ ↦ (0 : ℤ_[3]) + (i : ℤ_[3]) + ((2 : ℕ) : ℤ_[3]) * ξ, by fun_prop⟩) ^ 0) =
        0 ∧
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq
          (padicQPow 3 (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq) *
            ((padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ)) (norm_zpow_sub_one_lt_one hq 1)).comp
              ⟨fun ξ ↦ (0 : ℤ_[3]) + ξ, by fun_prop⟩) ^ 0) ≠
        ((1 + (4 : ℚ_[3])) / (1 + (4 : ℚ_[3]) ^ 2)) * ∑ i ∈ Finset.range 2, (-1 : ℚ_[3]) ^ i *
          fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ 2) (norm_pow_sub_one_lt_one hq 2)
            (padicQPow 3 (((4 : ℚ_[3]) ^ 2)⁻¹)
                (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq 2)) *
              ((padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ)) (norm_zpow_sub_one_lt_one hq 1)).comp
                ⟨fun ξ ↦ (0 : ℤ_[3]) + (i : ℤ_[3]) + ((2 : ℕ) : ℤ_[3]) * ξ,
                  by fun_prop⟩) ^ 0) := by
  have hq := norm_four_sub_one_padic_three
  have hlhs : fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq
      (padicQPow 3 (4 : ℚ_[3])⁻¹ (norm_inv_sub_one_lt_one hq) *
        ((padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ)) (norm_zpow_sub_one_lt_one hq 1)).comp
          ⟨fun ξ ↦ (0 : ℤ_[3]) + ξ, by fun_prop⟩) ^ 0) = 5 / 2 := by
    rw [pow_zero, mul_one, fermionicQIntegral_padicQPow (by decide) hq (norm_inv_sub_one_lt_one hq)]
    norm_num
  have hrhs : ((1 + (4 : ℚ_[3])) / (1 + (4 : ℚ_[3]) ^ 2)) * ∑ i ∈ Finset.range 2, (-1 : ℚ_[3]) ^ i *
      fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ 2) (norm_pow_sub_one_lt_one hq 2)
        (padicQPow 3 (((4 : ℚ_[3]) ^ 2)⁻¹)
            (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq 2)) *
          ((padicQBracket 3 ((4 : ℚ_[3]) ^ (1 : ℤ)) (norm_zpow_sub_one_lt_one hq 1)).comp
            ⟨fun ξ ↦ (0 : ℤ_[3]) + (i : ℤ_[3]) + ((2 : ℕ) : ℤ_[3]) * ξ, by fun_prop⟩) ^ 0) =
      0 := by
    simp only [pow_zero, mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  refine ⟨hq, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end PowBracketDistribution

end Papers.arxiv_1211_2350
