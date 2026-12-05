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

public import Papers.arxiv_1212_5837.QGenocchi

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# $p$-adic Interpolation and Modified Higher-Order $q$-Dedekind-type DC Sums

For an odd prime $p \ne 2$, a complete ultrametric normed field extension $K / \mathbb{Q}_p$,
$q \in K$ with $\lVert q - 1 \rVert < 1$, and weight $\alpha \in \mathbb{Z}_p$, this module
formalizes Section 2 of Araci, Şen, and Acikgoz (`arXiv:1212.5837v1`):

1. **Teichmüller character and $p$-adic $q$-bracket** (`teichmullerWeight`,
   `padicTeichmullerBracket`):
   $$\langle a : u \rangle = w(a)^{-1} [a]_u = w(a)^{-1} \frac{1 - u^a}{1 - u},$$
   together with $\lVert \langle a : u \rangle - 1 \rVert < 1$ for $p \nmid a$ and the identity
   $w(a)^{-1} \langle a : u \rangle^m = ([a]_u)^m$ whenever $(p - 1) \mid (m + 1)$.
2. **$p$-adic continuous interpolation functions** (`padicModifiedEulerInterp`,
   `padicModifiedEulerInterpCorr`, `padicModifiedEulerInterpStep`):
   for $p \mid N$ and $p \nmid a$,
   $$\widetilde{E}_q^{(\alpha)}(s, a, N : q^N) = w^{-1}(a) \langle a : q^\alpha \rangle^s
   \sum_{j=0}^{\infty} \binom{s}{j} q^{\alpha a j}
   \left(\frac{[N]_{q^\alpha}}{[a]_{q^\alpha}}\right)^j \widetilde{G}_{j,q^N}^{(\alpha)},$$
   its index-shifted companion $\widetilde{E}_{q,\mathrm{corr}}^{(\alpha)}(s, a, N : q^N)$
   (replacing $\widetilde{G}_{j,q^N}^{(\alpha)}$ by $\widetilde{G}_{j+1,q^N}^{(\alpha)} / (j + 1)$),
   ultrametric convergence and continuity on $\mathbb{Z}_p$, interpolation at
   $m + 1 \equiv 0 \pmod{p - 1}$, the $p$-step distribution identity (`main.tex:422`), and the
   one-step $p$-depleted extension $\widetilde{E}_{q,\mathrm{step}}^{(\alpha)}(s, a, k : q^k)$
   for $p \nmid k$.
3. **Higher-order modified $q$-Dedekind-type DC sums and $p$-adic $q$-Dedekind sums**
   (`higherOrderQDedekindSum`, Equation (6) `higherOrderQDedekindSum_eq_sum_interp`,
   Definition 2.1 `padicQDedekindSum`, and Theorem 2.2 `padicQDedekindSum_eval_congr`),
   together with concrete $p = 3$ non-vacuity and nontriviality witnesses
   (`padicQDedekindSum_three_witness_eval`, `padicQDedekindSum_three_witness_ne_zero`).

## Main declarations

* `Papers.arxiv_1212_5837.teichmullerWeight`,
  `Papers.arxiv_1212_5837.padicTeichmullerBracket`: Teichmüller character lift and $p$-adic
  $q$-bracket $\langle a : u \rangle$.
* `Papers.arxiv_1212_5837.padicModifiedEulerInterp`,
  `Papers.arxiv_1212_5837.padicModifiedEulerInterpCorr`,
  `Papers.arxiv_1212_5837.padicModifiedEulerInterpStep`: $p$-adic continuous interpolation
  functions for $p \mid N$ and $p \nmid k$.
* `Papers.arxiv_1212_5837.padicModifiedEulerInterpCorr_natCast_eq_shiftedBracketIntegral`,
  `Papers.arxiv_1212_5837.padicModifiedEulerInterpCorr_natCast_eq_genocchi`: evaluation at
  $s = m \in \mathbb{N}$ with $m + 1 \equiv 0 \pmod{p - 1}$.
* `Papers.arxiv_1212_5837.padicModifiedEulerInterpCorr_prime_step`: $p$-step distribution
  relation for $\widetilde{E}_{q,\mathrm{corr}}^{(\alpha)}(s, a, N : q^N)$ on $\mathbb{Z}_p$.
* `Papers.arxiv_1212_5837.higherOrderQDedekindSum`,
  `Papers.arxiv_1212_5837.higherOrderQDedekindSum_eq_sum_interp`: modified higher-order
  $q$-Dedekind-type DC sums $\widetilde{S}_{m,q}^{(\alpha)}(h, k : q^l)$ and Equation (6).
* `Papers.arxiv_1212_5837.padicQDedekindSum`,
  `Papers.arxiv_1212_5837.padicQDedekindSum_eval_congr`: Definition 2.1 and Theorem 2.2.
* `Papers.arxiv_1212_5837.padicQDedekindSum_three_witness_eval`,
  `Papers.arxiv_1212_5837.padicQDedekindSum_three_witness_ne_zero`: explicit $p = 3$
  non-vacuity and nontriviality witnesses.

## Source correspondence

- `main.tex` (`arXiv:1212.5837v1`; see `README.md#formalization-notes` for details on all
  formalization adjustments and counterexamples):
  - Lines 257–289: `teichmullerWeight`, `padicTeichmullerBracket`.
  - Lines 294–321: `padicModifiedEulerInterp`, `padicModifiedEulerInterpCorr`,
    `padicModifiedEulerInterpCorr_natCast_eq_shiftedBracketIntegral`,
    `padicModifiedEulerInterpCorr_natCast_eq_genocchi`.
  - Lines 328–377 (`\label{equation 6}`): `higherOrderQDedekindSum`,
    `higherOrderQDedekindSum_eq_sum_interp`.
  - Lines 422–448: `padicModifiedEulerInterpCorr_prime_step`, `padicModifiedEulerInterpStep`.
  - Lines 463–477 (Definition 2.1): `padicQDedekindSum`, `padicQDedekindSumRaw`.
  - Lines 481–493 (Theorem 2.2): `padicQDedekindSum_eval_congr`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_1212_5837

/-! ### 1. Teichmüller character and $p$-adic $q$-bracket -/

section TeichmullerBracket

/-- Image of the Teichmüller character $w(x) \in \mathbb{Z}_p$ inside $K$. -/
@[expose] noncomputable def teichmullerWeight (p : ℕ) [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] (x : ℤ_[p]) : K :=
  TauCeti.padicIntAlgebraMap p K (ZMod.teichmullerChar p (PadicInt.toZMod x))

/-- The $p$-adic $q$-bracket $\langle a : u \rangle = w(a)^{-1} [a]_u$ for $a \in \mathbb{N}$
(`arXiv:1212.5837v1`, line 287). -/
@[expose] noncomputable def padicTeichmullerBracket (p : ℕ) [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] (u : K) (a : ℕ) : K :=
  (teichmullerWeight p (K := K) (a : ℤ_[p]))⁻¹ * QAnalogue.qInt u a

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]

private lemma toZMod_natCast_ne_zero {a : ℕ} (ha : ¬ p ∣ a) :
    PadicInt.toZMod (a : ℤ_[p]) ≠ 0 := by
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff]
  exact ha

omit [IsUltrametricDist K] in
/-- For `¬ p ∣ a`, `teichmullerWeight p (a : ℤ_[p]) ≠ 0`. -/
theorem teichmullerWeight_natCast_ne_zero {a : ℕ} (ha : ¬ p ∣ a) :
    teichmullerWeight p (K := K) (a : ℤ_[p]) ≠ 0 := by
  have hu := ZMod.isUnit_teichmullerChar (toZMod_natCast_ne_zero (p := p) ha)
  exact ((TauCeti.padicIntAlgebraMap p K).isUnit_map hu).ne_zero

omit [IsUltrametricDist K] in
/-- For `¬ p ∣ a`, `‖teichmullerWeight p (a : ℤ_[p])‖ = 1`. -/
theorem norm_teichmullerWeight_natCast {a : ℕ} (ha : ¬ p ∣ a) :
    ‖teichmullerWeight p (K := K) (a : ℤ_[p])‖ = 1 := by
  have hu := ZMod.isUnit_teichmullerChar (toZMod_natCast_ne_zero (p := p) ha)
  refine le_antisymm (TauCeti.norm_padicIntAlgebraMap_le_one _) ?_
  obtain ⟨v, hv⟩ := hu
  have h1 : (1 : K) = TauCeti.padicIntAlgebraMap p K (↑(v⁻¹) : ℤ_[p]) *
      teichmullerWeight p (K := K) (a : ℤ_[p]) := by
    rw [teichmullerWeight, ← hv, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      map_one]
  have hle : (1 : ℝ) ≤ ‖TauCeti.padicIntAlgebraMap p K (↑(v⁻¹) : ℤ_[p])‖ *
      ‖teichmullerWeight p (K := K) (a : ℤ_[p])‖ := by
    calc (1 : ℝ) = ‖(1 : K)‖ := norm_one.symm
      _ = ‖TauCeti.padicIntAlgebraMap p K (↑(v⁻¹) : ℤ_[p]) *
            teichmullerWeight p (K := K) (a : ℤ_[p])‖ := by rw [← h1]
      _ ≤ ‖TauCeti.padicIntAlgebraMap p K (↑(v⁻¹) : ℤ_[p])‖ *
            ‖teichmullerWeight p (K := K) (a : ℤ_[p])‖ := (norm_mul _ _).le
  nlinarith [TauCeti.norm_padicIntAlgebraMap_le_one (p := p) (K := K) (↑(v⁻¹) : ℤ_[p]),
    norm_nonneg (teichmullerWeight p (K := K) (a : ℤ_[p]))]

omit [IsUltrametricDist K] in
/-- For `¬ p ∣ a`, `(teichmullerWeight p (a : ℤ_[p])) ^ (p - 1) = 1`. -/
theorem teichmullerWeight_natCast_pow_sub_one {a : ℕ} (ha : ¬ p ∣ a) :
    (teichmullerWeight p (K := K) (a : ℤ_[p])) ^ (p - 1) = 1 := by
  rw [teichmullerWeight, ← map_pow,
    ZMod.teichmullerChar_pow_sub_one (toZMod_natCast_ne_zero (p := p) ha), map_one]

omit [IsUltrametricDist K] in
/-- When `(p - 1) ∣ (m + 1)` and `¬ p ∣ a`, `w(a)⁻¹ * (w(a)⁻¹)^m = 1`. -/
theorem teichmullerWeight_natCast_inv_pow_succ_eq_one {a m : ℕ} (ha : ¬ p ∣ a)
    (hm : (p - 1) ∣ (m + 1)) :
    (teichmullerWeight p (K := K) (a : ℤ_[p]))⁻¹ *
      ((teichmullerWeight p (K := K) (a : ℤ_[p]))⁻¹) ^ m = 1 := by
  obtain ⟨c, hc⟩ := hm
  rw [← pow_succ', hc, pow_mul, inv_pow, teichmullerWeight_natCast_pow_sub_one ha,
    inv_one, one_pow]

/-- For `‖u - 1‖ < 1` and `¬ p ∣ a`, `‖padicTeichmullerBracket p u a - 1‖ < 1`. -/
theorem norm_padicTeichmullerBracket_sub_one_lt_one {u : K} (hu : ‖u - 1‖ < 1)
    {a : ℕ} (ha : ¬ p ∣ a) :
    ‖padicTeichmullerBracket p u a - 1‖ < 1 := by
  have h1 : ‖QAnalogue.qInt u a - (a : K)‖ < 1 := by
    clear ha
    induction a with
    | zero => simp
    | succ a ih =>
      rw [QAnalogue.qInt_succ, Nat.cast_succ]
      have hsplit : QAnalogue.qInt u a + u ^ a - ((a : K) + 1) =
          (QAnalogue.qInt u a - (a : K)) + (u ^ a - 1) := by ring
      rw [hsplit]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt ih (norm_pow_sub_one_lt_one hu a))
  set w := teichmullerWeight p (K := K) (a : ℤ_[p])
  have hw0 : w ≠ 0 := teichmullerWeight_natCast_ne_zero ha
  have hwnorm : ‖w‖ = 1 := norm_teichmullerWeight_natCast ha
  have h2 : ‖(a : K) - w‖ < 1 := by
    have hker : (a : ℤ_[p]) - ZMod.teichmullerChar p (PadicInt.toZMod (a : ℤ_[p])) ∈
        RingHom.ker (@PadicInt.toZMod p hp) := by
      rw [RingHom.mem_ker, map_sub, ZMod.toZMod_teichmullerChar, sub_self]
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      PadicInt.isUnit_iff] at hker
    have hlt1 : ‖(a : ℤ_[p]) - ZMod.teichmullerChar p (PadicInt.toZMod (a : ℤ_[p]))‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one _) hker
    have hmap : (a : K) - w = TauCeti.padicIntAlgebraMap p K
        ((a : ℤ_[p]) - ZMod.teichmullerChar p (PadicInt.toZMod (a : ℤ_[p]))) := by
      rw [map_sub, map_natCast]; rfl
    rw [hmap, TauCeti.norm_padicIntAlgebraMap]
    exact hlt1
  have h3 : ‖QAnalogue.qInt u a - w‖ < 1 := by
    rw [show QAnalogue.qInt u a - w = (QAnalogue.qInt u a - (a : K)) + ((a : K) - w) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
  have hrew : padicTeichmullerBracket p u a - 1 = (QAnalogue.qInt u a - w) / w := by
    rw [padicTeichmullerBracket, sub_div, div_self hw0, inv_mul_eq_div]
  rw [hrew, norm_div, hwnorm, div_one]
  exact h3

omit [IsUltrametricDist K] in
/-- For `(p - 1) ∣ (m + 1)` and `¬ p ∣ a`, `w(a)⁻¹ * ⟨a : u⟩ ^ m = ([a]_u) ^ m`. -/
theorem teichmullerWeight_inv_mul_padicTeichmullerBracket_pow {a m : ℕ} (ha : ¬ p ∣ a)
    (hm : (p - 1) ∣ (m + 1)) (u : K) :
    (teichmullerWeight p (K := K) (a : ℤ_[p]))⁻¹ *
      (padicTeichmullerBracket p u a) ^ m = (QAnalogue.qInt u a) ^ m := by
  rw [padicTeichmullerBracket, mul_pow, ← mul_assoc,
    teichmullerWeight_natCast_inv_pow_succ_eq_one ha hm, one_mul]

end TeichmullerBracket

/-! ### 2. $p$-adic continuous interpolation $\widetilde{E}_q^{(\alpha)}(s, a, N : q^N)$ -/

section PadicModifiedEulerInterp

/-- **Literal $p$-adic interpolation function** $\widetilde{E}_q^{(\alpha)}(s, a, N : q^N)$
(`arXiv:1212.5837v1`, line 294, with $\langle a : q^\alpha \rangle$):
$$w^{-1}(a) \langle a : q^\alpha \rangle^s \sum_{j=0}^\infty \binom{s}{j} q^{\alpha a j}
\left(\frac{[N]_{q^\alpha}}{[a]_{q^\alpha}}\right)^j \widetilde{G}_{j, q^N}^{(\alpha)}.$$ -/
@[expose] noncomputable def padicModifiedEulerInterp (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ_[p]) (a N : ℕ) (ha : ¬ p ∣ a) (s : ℤ_[p]) : K :=
  (teichmullerWeight p (K := K) (a : ℤ_[p]))⁻¹ *
    PadicInt.padicQPow p (padicTeichmullerBracket p (PadicInt.padicQPow p q hq α) a)
      (norm_padicTeichmullerBracket_sub_one_lt_one (norm_padicQPow_sub_one_lt_one hq α) ha) s *
    ∑' j : ℕ, TauCeti.padicIntAlgebraMap p K (mahler j s) *
      (PadicInt.padicQPow p q hq (α * (a : ℤ_[p]))) ^ j *
      (QAnalogue.qInt (PadicInt.padicQPow p q hq α) N /
        QAnalogue.qInt (PadicInt.padicQPow p q hq α) a) ^ j *
      weightedQGenocchiNum p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α j

/-- **Index-shifted $p$-adic interpolation function**
$\widetilde{E}_{q,\mathrm{corr}}^{(\alpha)}(s, a, N : q^N)$, replacing
$\widetilde{G}_{j, q^N}^{(\alpha)}$ in `padicModifiedEulerInterp` by
$\int_{\mathbb{Z}_p} ([\xi]_{q^{\alpha N}})^j\,d\mu_{q^N}(\xi) =
\widetilde{G}_{j+1, q^N}^{(\alpha)} / (j + 1)$ so that at $s = m \in \mathbb{N}$ with
$(p - 1) \mid (m + 1)$ it interpolates
$\int_{\mathbb{Z}_p} ([a + N\xi]_{q^\alpha})^m\,d\mu_{q^N}(\xi)$. -/
@[expose] noncomputable def padicModifiedEulerInterpCorr (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ_[p]) (a N : ℕ) (ha : ¬ p ∣ a) (s : ℤ_[p]) : K :=
  (teichmullerWeight p (K := K) (a : ℤ_[p]))⁻¹ *
    PadicInt.padicQPow p (padicTeichmullerBracket p (PadicInt.padicQPow p q hq α) a)
      (norm_padicTeichmullerBracket_sub_one_lt_one (norm_padicQPow_sub_one_lt_one hq α) ha) s *
    ∑' j : ℕ, TauCeti.padicIntAlgebraMap p K (mahler j s) *
      (PadicInt.padicQPow p q hq (α * (a : ℤ_[p]))) ^ j *
      (QAnalogue.qInt (PadicInt.padicQPow p q hq α) N /
        QAnalogue.qInt (PadicInt.padicQPow p q hq α) a) ^ j *
      shiftedBracketIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α j 0 1

/-- **One-step $p$-depleted interpolation function**
$\widetilde{E}_{q,\mathrm{step}}^{(\alpha)}(s, a, k : q^k)$ (`arXiv:1212.5837v1`, line 422),
stepping from modulus $k$ to $pk$ and omitting the unique residue $0 \le i < p$ with
$p \mid (a + ik)$. -/
@[expose] noncomputable def padicModifiedEulerInterpStep (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ_[p]) (a k : ℕ) (s : ℤ_[p]) : K :=
  ((1 + q ^ k) / (1 + q ^ (k * p))) *
    ∑ i ∈ Finset.range p,
      if h : ¬ p ∣ (a + i * k) then
        (-q ^ k) ^ i * padicModifiedEulerInterpCorr p hp2 q hq α (a + i * k) (k * p) h s
      else 0

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- When `‖u - 1‖ < 1` and `p ∣ N`, `‖[N]_u‖ ≤ max (p : ℝ)⁻¹ ‖u - 1‖ < 1`. -/
theorem norm_padicQBracket_natCast_lt_one_of_dvd {u : K} (hu : ‖u - 1‖ < 1)
    {N : ℕ} (hN : p ∣ N) :
    ‖QAnalogue.qInt u N‖ < 1 := by
  rw [← PadicInt.padicQBracket_natCast (p := p) u hu N, PadicInt.padicQBracket_apply]
  set r : ℝ := max (p : ℝ)⁻¹ ‖u - 1‖
  have hr_lt : r < 1 := max_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)) hu
  have hterm : ∀ k : ℕ,
      ‖TauCeti.padicIntAlgebraMap p K (mahler (k + 1) (N : ℤ_[p])) * (u - 1) ^ k‖ ≤ r := by
    intro k
    cases k with
    | zero =>
      simp only [zero_add, mahler_apply, Ring.choose_one_right, map_natCast, pow_zero, mul_one]
      have hdvd : (p : ℤ_[p]) ^ (1 : ℕ) ∣ (N : ℤ_[p]) := by
        obtain ⟨c, rfl⟩ := hN
        exact ⟨c, by push_cast; ring⟩
      have hN_le : ‖(N : ℤ_[p])‖ ≤ (p : ℝ)⁻¹ := by
        obtain ⟨y, hy⟩ := hdvd
        rw [hy, norm_mul, PadicInt.norm_p_pow]
        exact (mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _)
          (PadicInt.norm_le_one y)).trans_eq (by simp)
      have hmap : (N : K) = TauCeti.padicIntAlgebraMap p K (N : ℤ_[p]) := by simp
      rw [hmap, TauCeti.norm_padicIntAlgebraMap]
      exact hN_le.trans (le_max_left _ _)
    | succ k =>
      rw [norm_mul, norm_pow, pow_succ]
      refine (mul_le_of_le_one_left (by positivity)
        (TauCeti.norm_padicIntAlgebraMap_le_one _)).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg (u - 1))
        (pow_le_one₀ (norm_nonneg (u - 1)) hu.le)).trans ?_
      exact le_max_right _ _
  have hsup : (⨆ k : ℕ,
      ‖TauCeti.padicIntAlgebraMap p K (mahler (k + 1) (N : ℤ_[p])) * (u - 1) ^ k‖) ≤ r :=
    ciSup_le hterm
  exact (IsUltrametricDist.norm_tsum_le _).trans_lt (hsup.trans_lt hr_lt)

/-- For every `j : ℕ`, `‖weightedQGenocchiNum p hp2 q hq α j‖ ≤ 1`. -/
theorem norm_weightedQGenocchiNum_le_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ_[p]) (j : ℕ) :
    ‖weightedQGenocchiNum p hp2 q hq α j‖ ≤ 1 := by
  rw [weightedQGenocchiNum_def, weightedQGenocchiPoly_def, norm_mul]
  have hj : ‖(j : K)‖ ≤ 1 := by
    have hmap : (j : K) = TauCeti.padicIntAlgebraMap p K (j : ℤ_[p]) := by simp
    rw [hmap]
    exact TauCeti.norm_padicIntAlgebraMap_le_one _
  have hint : ‖PadicInt.fermionicQIntegral p hp2 q hq
      ((PadicInt.padicQBracket p (PadicInt.padicQPow p q hq α)
        (norm_padicQPow_sub_one_lt_one hq α)).comp
        ⟨fun ξ ↦ 0 + ξ, by fun_prop⟩ ^ (j - 1))‖ ≤ 1 := by
    refine (PadicInt.norm_fermionicQIntegral_le hp2 hq _).trans ?_
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro ξ
    simp only [ContinuousMap.pow_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, zero_add,
      norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    set u := PadicInt.padicQPow p q hq α
    have hu : ‖u - 1‖ < 1 := norm_padicQPow_sub_one_lt_one hq α
    rw [PadicInt.padicQBracket_apply]
    refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun k ↦ ?_)
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k)
      (TauCeti.norm_padicIntAlgebraMap_le_one _)).trans
      (pow_le_one₀ (norm_nonneg _) hu.le)
  exact (mul_le_of_le_one_left (norm_nonneg _) hj).trans hint

private lemma norm_shiftedBracketIntegral_le_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ_[p]) (m a N : ℕ) :
    ‖shiftedBracketIntegral p hp2 q hq α m a N‖ ≤ 1 := by
  rw [shiftedBracketIntegral_def]
  refine (PadicInt.norm_fermionicQIntegral_le hp2 (norm_pow_sub_one_lt_one hq N) _).trans ?_
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro ξ
  simp only [ContinuousMap.pow_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, norm_pow]
  refine pow_le_one₀ (norm_nonneg _) ?_
  set u := PadicInt.padicQPow p q hq α
  have hu : ‖u - 1‖ < 1 := norm_padicQPow_sub_one_lt_one hq α
  rw [PadicInt.padicQBracket_apply]
  refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun k ↦ ?_)
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k)
    (TauCeti.norm_padicIntAlgebraMap_le_one _)).trans (pow_le_one₀ (norm_nonneg _) hu.le)

omit [CompleteSpace K] in
private lemma norm_qInt_eq_one_of_not_dvd {u : K} (hu : ‖u - 1‖ < 1)
    {a : ℕ} (ha : ¬ p ∣ a) :
    ‖QAnalogue.qInt u a‖ = 1 := by
  have ha_eq : QAnalogue.qInt u a =
      teichmullerWeight p (K := K) (a : ℤ_[p]) * padicTeichmullerBracket p u a := by
    rw [padicTeichmullerBracket, mul_inv_cancel_left₀ (teichmullerWeight_natCast_ne_zero ha)]
  have hb_norm : ‖padicTeichmullerBracket p u a‖ = 1 :=
    PadicInt.norm_eq_one_of_norm_sub_one_lt_one (norm_padicTeichmullerBracket_sub_one_lt_one hu ha)
  rw [ha_eq, norm_mul, norm_teichmullerWeight_natCast ha, hb_norm, mul_one]

private lemma norm_qInt_div_lt_one_of_dvd {u : K} (hu : ‖u - 1‖ < 1)
    {a N : ℕ} (ha : ¬ p ∣ a) (hN : p ∣ N) :
    ‖QAnalogue.qInt u N / QAnalogue.qInt u a‖ < 1 := by
  rw [norm_div, norm_qInt_eq_one_of_not_dvd hu ha, div_one]
  exact norm_padicQBracket_natCast_lt_one_of_dvd hu hN

/-- Continuity of `padicModifiedEulerInterp` in `s : ℤ_[p]` when `p ∣ N` and `¬ p ∣ a`. -/
theorem continuous_padicModifiedEulerInterp (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ_[p]) {a N : ℕ} (ha : ¬ p ∣ a) (hN : p ∣ N) :
    Continuous (padicModifiedEulerInterp p hp2 q hq α a N ha) := by
  set u := PadicInt.padicQPow p q hq α
  have hu : ‖u - 1‖ < 1 := norm_padicQPow_sub_one_lt_one hq α
  set r := ‖QAnalogue.qInt u N / QAnalogue.qInt u a‖
  have hr : r < 1 := norm_qInt_div_lt_one_of_dvd hu ha hN
  have hmap_cont : Continuous (TauCeti.padicIntAlgebraMap p K) :=
    AddMonoidHomClass.continuous_of_bound (TauCeti.padicIntAlgebraMap p K) (1 : ℝ) fun a ↦ by
      rw [one_mul, TauCeti.norm_padicIntAlgebraMap]
  refine Continuous.mul (by fun_prop) ?_
  refine (tendstoUniformly_tsum (summable_geometric_of_lt_one (norm_nonneg _) hr)
    fun j s ↦ ?_).continuous (Filter.Eventually.of_forall fun t ↦ by fun_prop).frequently
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    PadicInt.norm_eq_one_of_norm_sub_one_lt_one (norm_padicQPow_sub_one_lt_one hq _),
    one_pow, mul_one, mul_assoc]
  refine (mul_le_of_le_one_left (by positivity)
    (TauCeti.norm_padicIntAlgebraMap_le_one (mahler j s))).trans ?_
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) j)
    (norm_weightedQGenocchiNum_le_one hp2 (norm_pow_sub_one_lt_one hq N) α j)

/-- Continuity of `padicModifiedEulerInterpCorr` in `s : ℤ_[p]` when `p ∣ N` and `¬ p ∣ a`. -/
theorem continuous_padicModifiedEulerInterpCorr (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ_[p]) {a N : ℕ} (ha : ¬ p ∣ a) (hN : p ∣ N) :
    Continuous (padicModifiedEulerInterpCorr p hp2 q hq α a N ha) := by
  set u := PadicInt.padicQPow p q hq α
  have hu : ‖u - 1‖ < 1 := norm_padicQPow_sub_one_lt_one hq α
  set r := ‖QAnalogue.qInt u N / QAnalogue.qInt u a‖
  have hr : r < 1 := norm_qInt_div_lt_one_of_dvd hu ha hN
  have hmap_cont : Continuous (TauCeti.padicIntAlgebraMap p K) :=
    AddMonoidHomClass.continuous_of_bound (TauCeti.padicIntAlgebraMap p K) (1 : ℝ) fun a ↦ by
      rw [one_mul, TauCeti.norm_padicIntAlgebraMap]
  refine Continuous.mul (by fun_prop) ?_
  refine (tendstoUniformly_tsum (summable_geometric_of_lt_one (norm_nonneg _) hr)
    fun j s ↦ ?_).continuous (Filter.Eventually.of_forall fun t ↦ by fun_prop).frequently
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    PadicInt.norm_eq_one_of_norm_sub_one_lt_one (norm_padicQPow_sub_one_lt_one hq _),
    one_pow, mul_one, mul_assoc]
  refine (mul_le_of_le_one_left (by positivity)
    (TauCeti.norm_padicIntAlgebraMap_le_one (mahler j s))).trans ?_
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) j)
    (norm_shiftedBracketIntegral_le_one hp2 (norm_pow_sub_one_lt_one hq N) α j 0 1)

/-- Closed finite binomial sum for `padicModifiedEulerInterp` at `s = m : ℕ` when
`(p - 1) ∣ (m + 1)`. -/
theorem padicModifiedEulerInterp_natCast_eq_sum (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ_[p]) {a N m : ℕ} (ha : ¬ p ∣ a) (hm : (p - 1) ∣ (m + 1)) :
    padicModifiedEulerInterp p hp2 q hq α a N ha (m : ℤ_[p]) =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : K) *
        (PadicInt.padicQPow p q hq (α * (a : ℤ_[p]))) ^ j *
        (QAnalogue.qInt (PadicInt.padicQPow p q hq α) a) ^ (m - j) *
        (QAnalogue.qInt (PadicInt.padicQPow p q hq α) N) ^ j *
        weightedQGenocchiNum p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α j := by
  set u := PadicInt.padicQPow p q hq α
  have hu : ‖u - 1‖ < 1 := norm_padicQPow_sub_one_lt_one hq α
  have ha_ne : QAnalogue.qInt u a ≠ 0 := by
    intro h0
    have h1 := norm_qInt_eq_one_of_not_dvd hu ha
    rw [h0, norm_zero] at h1
    norm_num at h1
  rw [padicModifiedEulerInterp, PadicInt.padicQPow_natCast,
    teichmullerWeight_inv_mul_padicTeichmullerBracket_pow ha hm u,
    tsum_eq_sum (s := Finset.range (m + 1)) fun j hj ↦ ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : TauCeti.padicIntAlgebraMap p K (mahler j (m : ℤ_[p])) = (m.choose j : K) := by
      simp [mahler_apply, Ring.choose_natCast]
    rw [hch, div_pow, ← pow_sub_mul_pow (QAnalogue.qInt u a) hj_le]
    calc (QAnalogue.qInt u a ^ (m - j) * QAnalogue.qInt u a ^ j) *
          ((m.choose j : K) * (PadicInt.padicQPow p q hq (α * (a : ℤ_[p]))) ^ j *
            (QAnalogue.qInt u N ^ j / QAnalogue.qInt u a ^ j) *
            weightedQGenocchiNum p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α j)
      _ = (m.choose j : K) * (PadicInt.padicQPow p q hq (α * (a : ℤ_[p]))) ^ j *
          QAnalogue.qInt u a ^ (m - j) *
          (QAnalogue.qInt u a ^ j * (QAnalogue.qInt u N ^ j / QAnalogue.qInt u a ^ j)) *
          weightedQGenocchiNum p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α j := by ring
      _ = (m.choose j : K) * (PadicInt.padicQPow p q hq (α * (a : ℤ_[p]))) ^ j *
          QAnalogue.qInt u a ^ (m - j) * QAnalogue.qInt u N ^ j *
          weightedQGenocchiNum p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α j := by
          rw [mul_div_cancel₀ _ (pow_ne_zero j ha_ne)]
  · have hgt : m < j := by
      have hnot : ¬ j < m + 1 := Finset.mem_range.not.mp hj
      omega
    simp [mahler_apply, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hgt]

/-- **Integral interpolation theorem** (`arXiv:1212.5837v1`, line 313): at `s = m : ℕ` with
`(p - 1) ∣ (m + 1)`, `padicModifiedEulerInterpCorr p hp2 q hq α a N ha m` equals
`∫_{ℤ_p} ([a + N * ξ]_{q^α})^m dμ_{q^N}(ξ) = shiftedBracketIntegral p hp2 q hq α m a N`. -/
theorem padicModifiedEulerInterpCorr_natCast_eq_shiftedBracketIntegral (hp2 : p ≠ 2)
    {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ_[p]) {a N m : ℕ} (ha : ¬ p ∣ a)
    (hm : (p - 1) ∣ (m + 1)) :
    padicModifiedEulerInterpCorr p hp2 q hq α a N ha (m : ℤ_[p]) =
      shiftedBracketIntegral p hp2 q hq α m a N := by
  set u := PadicInt.padicQPow p q hq α
  have hu : ‖u - 1‖ < 1 := norm_padicQPow_sub_one_lt_one hq α
  have ha_ne : QAnalogue.qInt u a ≠ 0 := by
    intro h0
    have h1 := norm_qInt_eq_one_of_not_dvd hu ha
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hsum : padicModifiedEulerInterpCorr p hp2 q hq α a N ha (m : ℤ_[p]) =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : K) *
        (PadicInt.padicQPow p q hq (α * (a : ℤ_[p]))) ^ j *
        (QAnalogue.qInt u a) ^ (m - j) * (QAnalogue.qInt u N) ^ j *
        shiftedBracketIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α j 0 1 := by
    rw [padicModifiedEulerInterpCorr, PadicInt.padicQPow_natCast,
      teichmullerWeight_inv_mul_padicTeichmullerBracket_pow ha hm u,
      tsum_eq_sum (s := Finset.range (m + 1)) fun j hj ↦ ?_, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hch : TauCeti.padicIntAlgebraMap p K (mahler j (m : ℤ_[p])) = (m.choose j : K) := by
        simp [mahler_apply, Ring.choose_natCast]
      rw [hch, div_pow, ← pow_sub_mul_pow (QAnalogue.qInt u a) hj_le]
      calc (QAnalogue.qInt u a ^ (m - j) * QAnalogue.qInt u a ^ j) *
            ((m.choose j : K) * (PadicInt.padicQPow p q hq (α * (a : ℤ_[p]))) ^ j *
              (QAnalogue.qInt u N ^ j / QAnalogue.qInt u a ^ j) *
              shiftedBracketIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α j 0 1)
        _ = (m.choose j : K) * (PadicInt.padicQPow p q hq (α * (a : ℤ_[p]))) ^ j *
            QAnalogue.qInt u a ^ (m - j) *
            (QAnalogue.qInt u a ^ j * (QAnalogue.qInt u N ^ j / QAnalogue.qInt u a ^ j)) *
            shiftedBracketIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α j 0 1 := by ring
        _ = (m.choose j : K) * (PadicInt.padicQPow p q hq (α * (a : ℤ_[p]))) ^ j *
            QAnalogue.qInt u a ^ (m - j) * QAnalogue.qInt u N ^ j *
            shiftedBracketIntegral p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α j 0 1 := by
            rw [mul_div_cancel₀ _ (pow_ne_zero j ha_ne)]
    · have hgt : m < j := by
        have hnot : ¬ j < m + 1 := Finset.mem_range.not.mp hj
        omega
      simp [mahler_apply, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hgt]
  rw [hsum, shiftedBracketIntegral_def]
  have huN : u ^ N = PadicInt.padicQPow p (q ^ N) (norm_pow_sub_one_lt_one hq N) α := by
    calc u ^ N = PadicInt.padicQPow p u hu (N : ℤ_[p]) :=
          (PadicInt.padicQPow_natCast u hu N).symm
      _ = PadicInt.padicQPow p q hq (α * (N : ℤ_[p])) :=
          padicQPow_padicQPow hq α (N : ℤ_[p])
      _ = PadicInt.padicQPow p q hq ((N : ℤ_[p]) * α) := by rw [mul_comm]
      _ = PadicInt.padicQPow p (PadicInt.padicQPow p q hq (N : ℤ_[p]))
            (norm_padicQPow_sub_one_lt_one hq (N : ℤ_[p])) α :=
          (padicQPow_padicQPow hq (N : ℤ_[p]) α).symm
      _ = PadicInt.padicQPow p (q ^ N) (norm_pow_sub_one_lt_one hq N) α := by
          simp only [PadicInt.padicQPow_natCast]
  have hbin : ((PadicInt.padicQBracket p u hu).comp
      ⟨fun ξ ↦ (a : ℤ_[p]) + (N : ℤ_[p]) * ξ, by fun_prop⟩) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : K) * (PadicInt.padicQPow p q hq (α * (a : ℤ_[p]))) ^ j *
          (QAnalogue.qInt u a) ^ (m - j) * (QAnalogue.qInt u N) ^ j) •
        ((PadicInt.padicQBracket p (PadicInt.padicQPow p (q ^ N) (norm_pow_sub_one_lt_one hq N) α)
          (norm_padicQPow_sub_one_lt_one (norm_pow_sub_one_lt_one hq N) α)).comp
          ⟨fun ξ ↦ (0 : ℤ_[p]) + ((1 : ℕ) : ℤ_[p]) * ξ, by fun_prop⟩ ^ j) := by
    ext ξ
    simp only [ContinuousMap.pow_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, zero_add, Nat.cast_one,
      one_mul]
    rw [PadicInt.padicQBracket_add, PadicInt.padicQBracket_natCast, padicQPow_padicQPow,
      padicQBracket_natCast_mul, add_comm (QAnalogue.qInt u a), add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbr_eq : PadicInt.padicQBracket p (u ^ N) (norm_pow_sub_one_lt_one hu N) ξ =
        PadicInt.padicQBracket p (PadicInt.padicQPow p (q ^ N) (norm_pow_sub_one_lt_one hq N) α)
          (norm_padicQPow_sub_one_lt_one (norm_pow_sub_one_lt_one hq N) α) ξ := by
      simp only [huN]
    rw [hbr_eq]
    simp only [mul_pow]
    ring
  dsimp only [u] at hbin ⊢
  rw [hbin, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul, shiftedBracketIntegral_def, smul_eq_mul, pow_one, Nat.cast_zero]

/-- **Genocchi-polynomial interpolation formula** (`arXiv:1212.5837v1`, line 320): when
`0 < N`, `¬ p ∣ N`, `¬ p ∣ a`, and `(p - 1) ∣ (m + 1)`,
`padicModifiedEulerInterpCorr p hp2 q hq α a N ha m =
([N]_{q^α})^m * weightedQGenocchiPoly p hp2 (q^N) _ α (a / N) (m + 1) / (m + 1)`. -/
theorem padicModifiedEulerInterpCorr_natCast_eq_genocchi (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ_[p]) {a N m : ℕ} (hN_pos : 0 < N) (hN_coprime : ¬ p ∣ N) (ha : ¬ p ∣ a)
    (hm : (p - 1) ∣ (m + 1)) :
    padicModifiedEulerInterpCorr p hp2 q hq α a N ha (m : ℤ_[p]) =
      (QAnalogue.qInt (PadicInt.padicQPow p q hq α) N) ^ m *
        (weightedQGenocchiPoly p hp2 (q ^ N) (norm_pow_sub_one_lt_one hq N) α
          (PadicInt.ofRat p ((a : ℚ) / N)) (m + 1) / ((m + 1 : ℕ) : K)) := by
  have hchar : CharZero K := ⟨fun x y h ↦ Nat.cast_injective (R := ℚ_[p])
    ((algebraMap ℚ_[p] K).injective (by simpa using h))⟩
  have hm1 : ((m + 1 : ℕ) : K) ≠ 0 :=
    (@Nat.cast_ne_zero K _ hchar (m + 1)).mpr (Nat.succ_ne_zero m)
  rw [padicModifiedEulerInterpCorr_natCast_eq_shiftedBracketIntegral hp2 hq α ha hm,
    shiftedBracketIntegral_eq_qInt_mul hp2 hq hN_pos hN_coprime α m a,
    weightedQGenocchiPoly_def]
  simp only [Nat.add_sub_cancel, add_comm (PadicInt.ofRat p ((a : ℚ) / N))]
  rw [mul_div_cancel_left₀ _ hm1]

omit [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] in
/-- Density of `{m : ℕ | (p - 1) ∣ (m + 1)}` in `ℤ_[p]`. -/
theorem denseRange_natCast_dvd_succ :
    DenseRange (fun k : {m : ℕ // (p - 1) ∣ (m + 1)} ↦ (k.1 : ℤ_[p])) := by
  rw [Metric.denseRange_iff]; intro x ε hε
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p (half_pos hε)
  obtain ⟨r, hr⟩ := Metric.denseRange_iff.mp (PadicInt.denseRange_natCast (p := p)) x
    (ε / 2) (half_pos hε)
  have hp_pos : 0 < p := hp.out.pos
  have hcop : Nat.Coprime (p ^ N) (p - 1) :=
    Nat.Coprime.pow_left N ((Nat.coprime_self_sub_right hp_pos).mpr (Nat.coprime_one_right p))
  let c : ℤ := (p ^ N).gcdA (p - 1)
  let d : ℤ := (p ^ N).gcdB (p - 1)
  have hbez : (1 : ℤ) = (p ^ N : ℕ) * c + ((p - 1 : ℕ) : ℤ) * d := by
    have h0 := Nat.gcd_eq_gcd_ab (p ^ N) (p - 1)
    rw [hcop.gcd_eq_one, Nat.cast_one] at h0
    exact h0
  let modM := p ^ N * (p - 1)
  have hmodM_pos : 0 < modM := Nat.mul_pos (pow_pos hp_pos N) (Nat.sub_pos_of_lt hp.out.one_lt)
  let t : ℤ := -(1 + (r : ℤ)) * c
  let m0 : ℤ := ((r : ℤ) + (p ^ N : ℕ) * t) % (modM : ℤ)
  have hm0_nonneg : 0 ≤ m0 := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hmodM_pos.ne')
  let m : ℕ := m0.toNat
  have hm_cast : (m : ℤ) = m0 := Int.toNat_of_nonneg hm0_nonneg
  have hm_dvd_pN : ((p ^ N : ℕ) : ℤ) ∣ ((m : ℤ) - (r : ℤ)) := by
    rw [hm_cast]
    have h1 : m0 ≡ (r : ℤ) + (p ^ N : ℕ) * t [ZMOD (modM : ℤ)] := Int.mod_modEq _ _
    have h2 : ((p ^ N : ℕ) : ℤ) ∣ (modM : ℤ) := ⟨(p - 1 : ℕ), by simp [modM]⟩
    obtain ⟨q1, hq1⟩ := Int.modEq_iff_dvd.mp (h1.of_dvd h2)
    exact ⟨t - q1, by linarith⟩
  have hm_dvd_pm1 : (p - 1) ∣ (m + 1) := by
    rw [← Int.ofNat_dvd, Nat.cast_add, Nat.cast_one, hm_cast]
    have h1 : m0 ≡ (r : ℤ) + (p ^ N : ℕ) * t [ZMOD (modM : ℤ)] := Int.mod_modEq _ _
    have h2 : ((p - 1 : ℕ) : ℤ) ∣ (modM : ℤ) := ⟨(p ^ N : ℕ), by simp [modM, mul_comm]⟩
    obtain ⟨q2, hq2⟩ := Int.modEq_iff_dvd.mp (h1.of_dvd h2)
    have hid : ((r : ℤ) + (p ^ N : ℕ) * t) + 1 =
        ((p - 1 : ℕ) : ℤ) * ((1 + (r : ℤ)) * d) := by
      dsimp only [t]
      calc (r : ℤ) + (p ^ N : ℕ) * (-(1 + (r : ℤ)) * c) + 1
        _ = (1 + (r : ℤ)) * (1 - (p ^ N : ℕ) * c) := by ring
        _ = (1 + (r : ℤ)) * (((p - 1 : ℕ) : ℤ) * d) := by congr 1; linarith
        _ = ((p - 1 : ℕ) : ℤ) * ((1 + (r : ℤ)) * d) := by ring
    exact ⟨(1 + (r : ℤ)) * d - q2, by linarith⟩
  refine ⟨⟨m, hm_dvd_pm1⟩, ?_⟩
  have hmr_dvd : ((p : ℤ_[p]) ^ N) ∣ ((m : ℤ_[p]) - (r : ℤ_[p])) := by
    obtain ⟨q1, hq1⟩ := hm_dvd_pN
    refine ⟨(q1 : ℤ_[p]), ?_⟩
    have hq1' : ((m : ℤ_[p]) - (r : ℤ_[p])) = (((p ^ N : ℕ) : ℤ_[p]) * (q1 : ℤ_[p])) := by
      exact_mod_cast hq1
    simpa using hq1'
  have hmr_dist : dist (r : ℤ_[p]) (m : ℤ_[p]) < ε / 2 := by
    rw [dist_comm, dist_eq_norm]
    obtain ⟨y, hy⟩ := hmr_dvd
    rw [hy, norm_mul, PadicInt.norm_p_pow]
    exact (mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _)
      (PadicInt.norm_le_one y)).trans_lt hN
  calc dist x (m : ℤ_[p]) ≤ dist x (r : ℤ_[p]) + dist (r : ℤ_[p]) (m : ℤ_[p]) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hr hmr_dist
    _ = ε := add_halves ε

/-- **$p$-step distribution relation for $\widetilde{E}_{q,\mathrm{corr}}^{(\alpha)}$**
(repaired weight $(-q^N)^i$ and modulus $Np$, `arXiv:1212.5837v1`, line 422):
for `p ∣ N`, `¬ p ∣ a`, and all `s : ℤ_[p]`,
`padicModifiedEulerInterpCorr p hp2 q hq α a N ha s =
((1 + q^N) / (1 + q^(N*p))) * ∑ i ∈ range p, (-q^N)^i *
padicModifiedEulerInterpCorr p hp2 q hq α (a + i*N) (N*p) _ s`. -/
theorem padicModifiedEulerInterpCorr_prime_step (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ_[p]) {a N : ℕ} (ha : ¬ p ∣ a) (hN : p ∣ N) (s : ℤ_[p]) :
    padicModifiedEulerInterpCorr p hp2 q hq α a N ha s =
      ((1 + q ^ N) / (1 + q ^ (N * p))) *
        ∑ i ∈ Finset.range p, (-q ^ N) ^ i *
          padicModifiedEulerInterpCorr p hp2 q hq α (a + i * N) (N * p)
            (fun hdvd ↦ ha (Nat.dvd_add_left (dvd_mul_of_dvd_right hN i) |>.mp hdvd)) s := by
  have hcont_lhs : Continuous (padicModifiedEulerInterpCorr p hp2 q hq α a N ha) :=
    continuous_padicModifiedEulerInterpCorr hp2 hq α ha hN
  have hcont_rhs : Continuous (fun z : ℤ_[p] ↦ ((1 + q ^ N) / (1 + q ^ (N * p))) *
      ∑ i ∈ Finset.range p, (-q ^ N) ^ i *
        padicModifiedEulerInterpCorr p hp2 q hq α (a + i * N) (N * p)
          (fun hdvd ↦ ha (Nat.dvd_add_left (dvd_mul_of_dvd_right hN i) |>.mp hdvd)) z) := by
    have hterm : ∀ i ∈ Finset.range p, Continuous (fun z : ℤ_[p] ↦ (-q ^ N) ^ i *
        padicModifiedEulerInterpCorr p hp2 q hq α (a + i * N) (N * p)
          (fun hdvd ↦ ha (Nat.dvd_add_left (dvd_mul_of_dvd_right hN i) |>.mp hdvd)) z) :=
      fun i _ ↦ continuous_const.mul
        (continuous_padicModifiedEulerInterpCorr hp2 hq α _ (dvd_mul_of_dvd_left hN p))
    fun_prop
  refine congrFun
    ((denseRange_natCast_dvd_succ (p := p)).equalizer hcont_lhs hcont_rhs (funext fun k ↦ ?_)) s
  dsimp only [Function.comp_apply]
  rw [padicModifiedEulerInterpCorr_natCast_eq_shiftedBracketIntegral hp2 hq α ha k.2,
    fermionicQIntegral_padicQBracket_pow_prime_step hp2 hq α k.1 a N]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [padicModifiedEulerInterpCorr_natCast_eq_shiftedBracketIntegral hp2 hq α _ k.2]

end PadicModifiedEulerInterp

/-! ### 3. Higher-order modified $q$-Dedekind sums and Theorem 2.2 -/

section HigherOrderQDedekindSums

/-- **Higher-order modified $q$-Dedekind-type DC sum** $\widetilde{S}_{m,q}^{(\alpha)}(h, k : q^l)$
(`arXiv:1212.5837v1`, line 328), written for $l = k$ where $k \{hM/k\} = (hM) \bmod k$:
$$\widetilde{S}_{m,q}^{(\alpha)}(h, k : q^k) = \sum_{M=1}^{k-1} (-1)^{M-1}
\frac{[M]_{q^\alpha}}{[k]_{q^\alpha}}
\int_{\mathbb{Z}_p} \bigl([(hM) \bmod k + k\xi]_{q^\alpha}\bigr)^m\,d\mu_{q^k}(\xi).$$ -/
@[expose] noncomputable def higherOrderQDedekindSum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ_[p]) (m h k : ℕ) : K :=
  ∑ M ∈ Finset.Icc 1 (k - 1),
    (-1 : K) ^ (M - 1) *
      (QAnalogue.qInt (PadicInt.padicQPow p q hq α) M /
        QAnalogue.qInt (PadicInt.padicQPow p q hq α) k) *
      shiftedBracketIntegral p hp2 q hq α m ((h * M) % k) k

/-- Definitional expansion of `higherOrderQDedekindSum`. -/
theorem higherOrderQDedekindSum_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ_[p]) (m h k : ℕ) :
    higherOrderQDedekindSum p hp2 q hq α m h k =
      ∑ M ∈ Finset.Icc 1 (k - 1),
        (-1 : K) ^ (M - 1) *
          (QAnalogue.qInt (PadicInt.padicQPow p q hq α) M /
            QAnalogue.qInt (PadicInt.padicQPow p q hq α) k) *
          shiftedBracketIntegral p hp2 q hq α m ((h * M) % k) k :=
  rfl

/-- **Definition 2.1**: $p$-adic $q$-Dedekind-type DC sum
$\widetilde{S}_{p,q}^{(\alpha)}(s : h, k : q^k)$ (`arXiv:1212.5837v1`, line 472) for
$h, k \ge 1$ with $\gcd(h, k) = 1$, $p \nmid k$, and $s \in \mathbb{Z}_p$. -/
@[expose] noncomputable def padicQDedekindSum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ_[p]) (s : ℤ_[p]) (h k : ℕ) : K :=
  ∑ M ∈ Finset.Icc 1 (k - 1),
    if ¬ p ∣ ((h * M) % k) then
      (-1 : K) ^ (M - 1) * QAnalogue.qInt (PadicInt.padicQPow p q hq α) M *
        padicModifiedEulerInterpStep p hp2 q hq α ((h * M) % k) k s
    else 0

/-- Literal-series variant of Definition 2.1 using `padicModifiedEulerInterp` directly when
$p \mid k$ (`arXiv:1212.5837v1`, line 472). -/
@[expose] noncomputable def padicQDedekindSumRaw (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α : ℤ_[p]) (s : ℤ_[p]) (h k : ℕ) : K :=
  ∑ M ∈ Finset.Icc 1 (k - 1),
    if hM : ¬ p ∣ ((h * M) % k) then
      (-1 : K) ^ (M - 1) * QAnalogue.qInt (PadicInt.padicQPow p q hq α) M *
        padicModifiedEulerInterp p hp2 q hq α ((h * M) % k) k hM s
    else 0

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Equation (6)** (`arXiv:1212.5837v1`, line 364): when `[k]_{q^α} ≠ 0`, `(p - 1) ∣ (m + 1)`,
and `¬ p ∣ (h * M) % k` for all `1 ≤ M ≤ k - 1`,
`[k]_{q^α} * higherOrderQDedekindSum p hp2 q hq α m h k =
∑ M ∈ Icc 1 (k - 1), if hM : ¬ p ∣ (h * M) % k then (-1)^(M - 1) * [M]_{q^α} *
padicModifiedEulerInterpCorr p hp2 q hq α ((h * M) % k) k hM m else 0`.
(Since `shiftedBracketIntegral` already carries the factor `([k]_{q^α})^m`, multiplying
`higherOrderQDedekindSum` by `[k]_{q^α}` corresponds to multiplying the unscaled sum of
`main.tex:364` by `([k]_{q^α})^(m + 1)`.) -/
theorem higherOrderQDedekindSum_eq_sum_interp (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ_[p]) {m h k : ℕ} (hk_ne : QAnalogue.qInt (PadicInt.padicQPow p q hq α) k ≠ 0)
    (hm : (p - 1) ∣ (m + 1)) (hcop : ∀ M ∈ Finset.Icc 1 (k - 1), ¬ p ∣ ((h * M) % k)) :
    QAnalogue.qInt (PadicInt.padicQPow p q hq α) k *
      higherOrderQDedekindSum p hp2 q hq α m h k =
      ∑ M ∈ Finset.Icc 1 (k - 1),
        if hM : ¬ p ∣ ((h * M) % k) then
          (-1 : K) ^ (M - 1) * QAnalogue.qInt (PadicInt.padicQPow p q hq α) M *
            padicModifiedEulerInterpCorr p hp2 q hq α ((h * M) % k) k hM (m : ℤ_[p])
        else 0 := by
  set u := PadicInt.padicQPow p q hq α
  rw [higherOrderQDedekindSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hndvd := hcop M hM
  split_ifs
  rw [padicModifiedEulerInterpCorr_natCast_eq_shiftedBracketIntegral hp2 hq α hndvd hm]
  calc QAnalogue.qInt u k *
        ((-1 : K) ^ (M - 1) * (QAnalogue.qInt u M / QAnalogue.qInt u k) *
          shiftedBracketIntegral p hp2 q hq α m ((h * M) % k) k)
    _ = (-1 : K) ^ (M - 1) * (QAnalogue.qInt u k * (QAnalogue.qInt u M / QAnalogue.qInt u k)) *
        shiftedBracketIntegral p hp2 q hq α m ((h * M) % k) k := by ring
    _ = (-1 : K) ^ (M - 1) * QAnalogue.qInt u M *
        shiftedBracketIntegral p hp2 q hq α m ((h * M) % k) k := by
        rw [mul_div_cancel₀ _ hk_ne]

/-- Evaluation of the one-step $p$-depleted interpolation function `padicModifiedEulerInterpStep`
at `s = m : ℕ` with `(p - 1) ∣ (m + 1)` (`arXiv:1212.5837v1`, line 430): for `0 < k`, `¬ p ∣ k`,
`a < k`, `¬ p ∣ a`, and `b < k` with `p * b ≡ a [MOD k]`, the unique omitted index in `0..p-1` is
`i₀ = (p * b - a) / k`, and `padicModifiedEulerInterpStep` splits as the difference of the
level-`k` integral and the scaled level-`(k, q^p)` integral at `b`. -/
theorem padicModifiedEulerInterpStep_natCast_eq (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ_[p]) {a b k m : ℕ} (hk_pos : 0 < k) (hk_cop : ¬ p ∣ k) (ha_lt : a < k)
    (hb_lt : b < k) (hb_mod : p * b ≡ a [MOD k]) (hm : (p - 1) ∣ (m + 1)) :
    padicModifiedEulerInterpStep p hp2 q hq α a k (m : ℤ_[p]) =
      shiftedBracketIntegral p hp2 q hq α m a k -
        ((1 + q ^ k) / (1 + q ^ (k * p))) * (-q ^ k) ^ ((p * b - a) / k) *
          (QAnalogue.qInt (PadicInt.padicQPow p q hq α) p) ^ m *
          shiftedBracketIntegral p hp2 (q ^ p) (norm_pow_sub_one_lt_one hq p) α m b k := by
  have hmod_eq : (p * b) % k = a := by
    have h0 : (p * b) % k = a % k := hb_mod
    exact h0.trans (Nat.mod_eq_of_lt ha_lt)
  have ha_le : a ≤ p * b := hmod_eq ▸ Nat.mod_le (p * b) k
  have hk_dvd : k ∣ (p * b - a) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    exact Nat.sub_mod_eq_zero_of_mod_eq (show (p * b) % k = a % k from hb_mod)
  set i₀ : ℕ := (p * b - a) / k
  have hi₀_mul : i₀ * k = p * b - a := Nat.div_mul_cancel hk_dvd
  have ha_add_i₀ : a + i₀ * k = p * b := by omega
  have hi₀_lt : i₀ < p := by
    rw [Nat.div_lt_iff_lt_mul hk_pos]
    have hpb_lt : p * b < p * k := Nat.mul_lt_mul_of_pos_left hb_lt hp.out.pos
    omega
  have hi₀_mem : i₀ ∈ Finset.range p := Finset.mem_range.mpr hi₀_lt
  have hdvd_iff : ∀ i ∈ Finset.range p, p ∣ (a + i * k) ↔ i = i₀ := by
    intro i hi
    have hi_lt : i < p := Finset.mem_range.mp hi
    constructor
    · intro hdvd
      have hdvd_diff : (p : ℤ) ∣ (((a + i * k : ℕ) : ℤ) - ((a + i₀ * k : ℕ) : ℤ)) := by
        refine dvd_sub (Int.ofNat_dvd.mpr hdvd) ?_
        rw [ha_add_i₀]
        exact ⟨(b : ℤ), by push_cast; ring⟩
      have hdiff_eq : ((a + i * k : ℕ) : ℤ) - ((a + i₀ * k : ℕ) : ℤ) =
          ((i : ℤ) - (i₀ : ℤ)) * (k : ℤ) := by push_cast; ring
      rw [hdiff_eq] at hdvd_diff
      have hcop_int : IsCoprime (p : ℤ) (k : ℤ) :=
        (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr (Int.ofNat_dvd.not.mpr hk_cop)
      have hdvd_i : (p : ℤ) ∣ ((i : ℤ) - (i₀ : ℤ)) := hcop_int.dvd_of_dvd_mul_right hdvd_diff
      obtain ⟨c, hc⟩ := hdvd_i
      have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.out.pos
      have hlt_p : (p : ℤ) * c < (p : ℤ) * 1 := by linarith
      have hgt_neg_p : (p : ℤ) * (-1) < (p : ℤ) * c := by linarith
      have hc_lt_1 : c < 1 := lt_of_mul_lt_mul_left hlt_p hp_pos.le
      have hc_gt_neg1 : -1 < c := lt_of_mul_lt_mul_left hgt_neg_p hp_pos.le
      have hc0 : c = 0 := by omega
      rw [hc0, mul_zero] at hc
      omega
    · rintro rfl
      rw [ha_add_i₀]
      exact dvd_mul_right p b
  rw [padicModifiedEulerInterpStep]
  have hsum_eq :
      (∑ i ∈ Finset.range p,
        if h : ¬ p ∣ (a + i * k) then
          (-q ^ k) ^ i * padicModifiedEulerInterpCorr p hp2 q hq α (a + i * k) (k * p) h (m : ℤ_[p])
        else 0) =
      (∑ i ∈ Finset.range p,
        (-q ^ k) ^ i * shiftedBracketIntegral p hp2 q hq α m (a + i * k) (k * p)) -
      (-q ^ k) ^ i₀ * shiftedBracketIntegral p hp2 q hq α m (a + i₀ * k) (k * p) := by
    rw [← Finset.add_sum_erase (Finset.range p) _ hi₀_mem, ← Finset.sum_erase_eq_sub hi₀_mem]
    have hi₀_zero : (if h : ¬ p ∣ (a + i₀ * k) then
          (-q ^ k) ^ i₀ *
            padicModifiedEulerInterpCorr p hp2 q hq α (a + i₀ * k) (k * p) h (m : ℤ_[p])
        else 0) = 0 := by
      split_ifs with h_if
      · rfl
      · exact absurd ((hdvd_iff i₀ hi₀_mem).mpr rfl) h_if
    rw [hi₀_zero, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hi_mem : i ∈ Finset.range p := (Finset.mem_erase.mp hi).2
    have hndvd : ¬ p ∣ (a + i * k) := fun hd ↦ hi_ne ((hdvd_iff i hi_mem).mp hd)
    split_ifs
    rw [padicModifiedEulerInterpCorr_natCast_eq_shiftedBracketIntegral hp2 hq α hndvd hm]
  rw [hsum_eq, mul_sub,
    ← fermionicQIntegral_padicQBracket_pow_prime_step hp2 hq α m a k,
    ha_add_i₀, shiftedBracketIntegral_mul_prime hp2 hq α m b k]
  ring

/-- **Theorem 2.2** (`arXiv:1212.5837v1`, line 481): for `0 < k`, `¬ p ∣ k`, `(p - 1) ∣ (m + 1)`,
and any modular inverse representative `h' : ℕ` with `p * h' ≡ h [MOD k]`, the $p$-adic
$q$-Dedekind-type DC sum `padicQDedekindSum` at `s = m` equals the difference of the level-`k`
sum over `1 ≤ M ≤ k - 1` with `p ∤ (h * M) % k` and the `p`-scaled sum at `(h', k : q^p)`
weighted by `((1 + q^k) / (1 + q^(k * p))) * (-q^k)^(i₀(M)) * ([p]_{q^α})^m`, where
`i₀(M) = (p * ((h' * M) % k) - ((h * M) % k)) / k`. -/
theorem padicQDedekindSum_eval_congr (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ_[p]) {h h' k m : ℕ} (hk_pos : 0 < k) (hk_cop : ¬ p ∣ k)
    (hh' : p * h' ≡ h [MOD k]) (hm : (p - 1) ∣ (m + 1)) :
    padicQDedekindSum p hp2 q hq α (m : ℤ_[p]) h k =
      (∑ M ∈ Finset.Icc 1 (k - 1),
        if ¬ p ∣ ((h * M) % k) then
          (-1 : K) ^ (M - 1) * QAnalogue.qInt (PadicInt.padicQPow p q hq α) M *
            shiftedBracketIntegral p hp2 q hq α m ((h * M) % k) k
        else 0) -
      ((1 + q ^ k) / (1 + q ^ (k * p))) *
        (QAnalogue.qInt (PadicInt.padicQPow p q hq α) p) ^ m *
        ∑ M ∈ Finset.Icc 1 (k - 1),
          if ¬ p ∣ ((h * M) % k) then
            (-1 : K) ^ (M - 1) *
              (-q ^ k) ^ ((p * ((h' * M) % k) - ((h * M) % k)) / k) *
              QAnalogue.qInt (PadicInt.padicQPow p q hq α) M *
              shiftedBracketIntegral p hp2 (q ^ p) (norm_pow_sub_one_lt_one hq p)
                α m ((h' * M) % k) k
          else 0 := by
  rw [padicQDedekindSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hM : p ∣ ((h * M) % k)
  · simp only [hM, not_true_eq_false, ↓reduceIte, mul_zero, sub_zero]
  · simp only [hM, not_false_eq_true, ↓reduceIte]
    have hb_mod : p * ((h' * M) % k) ≡ (h * M) % k [MOD k] := by
      calc p * ((h' * M) % k) ≡ p * (h' * M) [MOD k] :=
            (Nat.mod_modEq (h' * M) k).mul_left p
        _ = (p * h') * M := by ring
        _ ≡ h * M [MOD k] := hh'.mul_right M
        _ ≡ (h * M) % k [MOD k] := (Nat.mod_modEq (h * M) k).symm
    rw [padicModifiedEulerInterpStep_natCast_eq hp2 hq α hk_pos hk_cop
      (Nat.mod_lt _ hk_pos) (Nat.mod_lt _ hk_pos) hb_mod hm]
    ring

/-- Corollary of Theorem 2.2 when `¬ p ∣ (h * M) % k` for all `1 ≤ M ≤ k - 1` and
`[k]_{q^α} ≠ 0`: the first term in `padicQDedekindSum_eval_congr` collapses directly to
`[k]_{q^α} * higherOrderQDedekindSum p hp2 q hq α m h k`. -/
theorem padicQDedekindSum_eval_congr_of_forall_not_dvd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α : ℤ_[p]) {h h' k m : ℕ} (hk_pos : 0 < k) (hk_cop : ¬ p ∣ k)
    (hk_ne : QAnalogue.qInt (PadicInt.padicQPow p q hq α) k ≠ 0)
    (hh' : p * h' ≡ h [MOD k]) (hm : (p - 1) ∣ (m + 1))
    (hcop : ∀ M ∈ Finset.Icc 1 (k - 1), ¬ p ∣ ((h * M) % k)) :
    padicQDedekindSum p hp2 q hq α (m : ℤ_[p]) h k =
      QAnalogue.qInt (PadicInt.padicQPow p q hq α) k *
        higherOrderQDedekindSum p hp2 q hq α m h k -
      ((1 + q ^ k) / (1 + q ^ (k * p))) *
        (QAnalogue.qInt (PadicInt.padicQPow p q hq α) p) ^ m *
        ∑ M ∈ Finset.Icc 1 (k - 1),
          (-1 : K) ^ (M - 1) *
            (-q ^ k) ^ ((p * ((h' * M) % k) - ((h * M) % k)) / k) *
            QAnalogue.qInt (PadicInt.padicQPow p q hq α) M *
            shiftedBracketIntegral p hp2 (q ^ p) (norm_pow_sub_one_lt_one hq p)
              α m ((h' * M) % k) k := by
  rw [padicQDedekindSum_eval_congr hp2 hq α hk_pos hk_cop hh' hm]
  congr 1
  · rw [higherOrderQDedekindSum_eq_sum_interp hp2 hq α hk_ne hm hcop]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hndvd := hcop M hM
    split_ifs
    rw [padicModifiedEulerInterpCorr_natCast_eq_shiftedBracketIntegral hp2 hq α hndvd hm]
  · congr 1
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    simp only [hcop M hM, not_false_eq_true, ↓reduceIte]

/-! ### 4. Concrete $p = 3$ non-vacuity and nontriviality witnesses -/

/-- Closed form for `shiftedBracketIntegral` at `α = 1, m = 1` when `q ≠ 1`. -/
theorem shiftedBracketIntegral_one_eq (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (hq1 : q ≠ 1) (a N : ℕ) :
    shiftedBracketIntegral p hp2 q hq 1 1 a N =
      (1 - q ^ a * ((1 + q ^ N) / (1 + q ^ (2 * N)))) / (1 - q) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have h1qN : 1 + q ^ N ≠ 0 := by
    have h := PadicInt.one_add_zpow_ne_zero (p := p) hp2 hq (N : ℤ)
    simpa only [zpow_natCast] using h
  have hmul : (1 - q) * shiftedBracketIntegral p hp2 q hq 1 1 a N =
      1 - q ^ a * ((1 + q ^ N) / (1 + q ^ (2 * N))) := by
    rw [shiftedBracketIntegral_def, ← smul_eq_mul, ← map_smul]
    have hfn : (1 - q) •
        ((PadicInt.padicQBracket p (PadicInt.padicQPow p q hq 1)
          (norm_padicQPow_sub_one_lt_one hq 1)).comp
          ⟨fun ξ ↦ (a : ℤ_[p]) + (N : ℤ_[p]) * ξ, by fun_prop⟩ ^ 1) =
        (1 : C(ℤ_[p], K)) -
          (q ^ a) • (PadicInt.padicQPow p (q ^ N) (norm_pow_sub_one_lt_one hq N)) := by
      ext ξ
      simp only [ContinuousMap.smul_apply, pow_one,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.sub_apply,
        ContinuousMap.one_apply, smul_eq_mul]
      have hq1_pow : PadicInt.padicQPow p q hq 1 = q := by simp
      have hbr := PadicInt.one_sub_mul_padicQBracket (p := p) q hq
        ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ)
      have hbr' : PadicInt.padicQBracket p (PadicInt.padicQPow p q hq 1)
          (norm_padicQPow_sub_one_lt_one hq 1) ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ) =
          PadicInt.padicQBracket p q hq ((a : ℤ_[p]) + (N : ℤ_[p]) * ξ) := by
        simp only [hq1_pow]
      rw [hbr', hbr, PadicInt.padicQPow_add, PadicInt.padicQPow_natCast,
        ← padicQPow_padicQPow hq (N : ℤ_[p]) ξ]
      simp only [PadicInt.padicQPow_natCast]
    have hc1 : ‖(1 : K) - 1‖ < 1 := by simp
    have h1_eq : (1 : C(ℤ_[p], K)) = PadicInt.padicQPow p (1 : K) hc1 := by
      ext ξ; simp [PadicInt.padicQPow_one_left]
    rw [hfn, h1_eq, map_sub, map_smul, smul_eq_mul,
      PadicInt.fermionicQIntegral_padicQPow hp2 (norm_pow_sub_one_lt_one hq N) hc1,
      PadicInt.fermionicQIntegral_padicQPow hp2 (norm_pow_sub_one_lt_one hq N)
        (norm_pow_sub_one_lt_one hq N)]
    simp only [mul_one, div_self h1qN]
    rw [← pow_add, ← two_mul]
  exact (eq_div_iff h1q).mpr (by rw [mul_comm]; exact hmul)

/-- Explicit evaluation of `padicQDedekindSum` in `ℚ_[3]` at `p = 3, q = 4, α = 1, s = 1,
h = 1, k = 2`, demonstrating non-vacuity and nontriviality on a genuine `p`-adic carrier. -/
theorem padicQDedekindSum_three_witness_eval :
    have hq : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
      have h41 : (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) := by norm_num
      rw [h41, Padic.norm_p]
      norm_num
    @padicQDedekindSum 3 ⟨by decide⟩ (by decide) ℚ_[3] _ _ _ _ (4 : ℚ_[3]) hq 1 (1 : ℤ_[3]) 1 2 =
      ((-63 / 257 : ℚ) - (1 / 241 : ℚ) * (-16 : ℚ) * (21 : ℚ) * (-262143 / 16777217 : ℚ) : ℚ) := by
  intro hq
  have heval := @padicQDedekindSum_eval_congr 3 ⟨by decide⟩ ℚ_[3] _ _ _ _ (by decide)
    (4 : ℚ_[3]) hq 1 1 1 2 1 (by decide) (by decide) (by decide : 3 * 1 ≡ 1 [MOD 2])
    (by decide : (3 - 1) ∣ (1 + 1))
  rw [Nat.cast_one] at heval
  rw [heval]
  have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
  rw [hIcc, Finset.sum_singleton, Finset.sum_singleton]
  have hndvd : ¬ 3 ∣ ((1 * 1) % 2) := by decide
  simp only [hndvd, not_false_eq_true, ↓reduceIte]
  have hq1_pow : PadicInt.padicQPow 3 (4 : ℚ_[3]) hq 1 = 4 := by simp
  have hq1_3 : QAnalogue.qInt (PadicInt.padicQPow 3 (4 : ℚ_[3]) hq 1) 3 = (21 : ℚ_[3]) := by
    rw [hq1_pow]
    simp only [QAnalogue.qInt_succ, QAnalogue.qInt_zero]
    norm_num
  have hq1_1 : QAnalogue.qInt (PadicInt.padicQPow 3 (4 : ℚ_[3]) hq 1) 1 = (1 : ℚ_[3]) := by
    rw [hq1_pow]
    simp only [QAnalogue.qInt_succ, QAnalogue.qInt_zero]
    norm_num
  rw [hq1_3, hq1_1,
    shiftedBracketIntegral_one_eq (by decide) hq (by norm_num) 1 2,
    shiftedBracketIntegral_one_eq (by decide) (norm_pow_sub_one_lt_one hq 3) (by norm_num) 1 2]
  norm_num

/-- Non-triviality (`≠ 0`) of `padicQDedekindSum` in `ℚ_[3]` at `p = 3, q = 4, α = 1, s = 1,
h = 1, k = 2`. -/
theorem padicQDedekindSum_three_witness_ne_zero :
    have hq : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
      have h41 : (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) := by norm_num
      rw [h41, Padic.norm_p]
      norm_num
    @padicQDedekindSum 3 ⟨by decide⟩ (by decide) ℚ_[3] _ _ _ _
      (4 : ℚ_[3]) hq 1 (1 : ℤ_[3]) 1 2 ≠ 0 := by
  intro hq
  rw [padicQDedekindSum_three_witness_eval]
  norm_num

end HigherOrderQDedekindSums

end Papers.arxiv_1212_5837
