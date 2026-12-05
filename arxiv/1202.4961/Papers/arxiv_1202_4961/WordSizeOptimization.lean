module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lemire, Owen Kaser, "Strongly
   universal string hashing is fast", arXiv:1202.4961, https://arxiv.org/abs/1202.4961, DOI:
   https://doi.org/10.1093/comjnl/bxt070. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-Size Optimization and Asymptotic Stinson Optimality

This module formalizes Section 3.2 of Daniel Lemire and Owen Kaser,
"Strongly universal string hashing is fast" (`arXiv:1202.4961`): Equation (2), asymptotic
convergence of the Stinson ratio of
**Multilinear** to `1` as the input bit-length `M → ∞`, and Equation (3).

## Main definitions

* `Papers.arxiv_1202_4961.randBitsCount`: `(z + L - 1) * (⌈M / L⌉₊ + 1)`, random bits used by
  **Multilinear** for `z`-bit hashes of `M`-bit inputs with `L`-bit characters.
* `Papers.arxiv_1202_4961.randBitsUpper`: the smooth upper bound `(z + L - 1) * (M / L + 2)`.
* `Papers.arxiv_1202_4961.stinsonBits`: Stinson's random-bit lower bound
  `log₂(1 + 2 ^ M * (2 ^ z - 1))`.
* `Papers.arxiv_1202_4961.optCharBits`: `⌈√((z - 1) * M / 2)⌉₊`.
* `Papers.arxiv_1202_4961.costModel`: `M * (z + L - 1) ^ a / L`, the superlinear multiplication
  cost model for `a > 1`.

## Main results

* `Papers.arxiv_1202_4961.randBitsCount_le_randBitsUpper`:
  `randBitsCount z M L ≤ randBitsUpper z M L`.
* `Papers.arxiv_1202_4961.randBitsUpper_min_le`,
  `randBitsUpper_eq_min_iff`: **Equation (2)**: unique global minimization of `randBitsUpper z M
  L` on
  `(0, ∞)` at `L = √((z - 1) * M / 2)`.
* `Papers.arxiv_1202_4961.stinsonRatio_tendsto_one`: for any fixed `z > 1`, the Stinson ratio
  `randBitsCount z M (optCharBits z M) / stinsonBits z M` converges to `1` as `M → ∞`.
* `Papers.arxiv_1202_4961.costModel_strictAntiOn`,
  `Papers.arxiv_1202_4961.costModel_strictMonoOn`,
  `Papers.arxiv_1202_4961.costModel_min_le`,
  `Papers.arxiv_1202_4961.costModel_eq_min_iff`,
  `costModel_example_z32_a3div2`: **Equation (3)**: monotonicity and unique global minimization of
  `M * (z + L - 1) ^ a / L` on `(0, ∞)` at `L = (z - 1) / (a - 1)`.
-/

public section

namespace Papers.arxiv_1202_4961

open Filter Topology

/-! ### Equation (2): Minimizing Random Bits -/

/-- Number of random bits `(z + L - 1) * (⌈M / L⌉₊ + 1)` required by **Multilinear** for `z`-bit
hash outputs on `M`-bit inputs split into `L`-bit characters. -/
noncomputable def randBitsCount (z M L : ℝ) : ℝ :=
  (z + L - 1) * ((⌈M / L⌉₊ : ℝ) + 1)

/-- The smooth upper bound `(z + L - 1) * (M / L + 2)` on `randBitsCount z M L`. -/
noncomputable def randBitsUpper (z M L : ℝ) : ℝ :=
  (z + L - 1) * (M / L + 2)

/-- Section 3.2: `(z + L - 1) * (⌈M / L⌉₊ + 1) ≤ (z + L - 1) * (M / L + 2)` whenever
`0 ≤ z + L - 1`, `0 ≤ M`, and `0 < L`. -/
theorem randBitsCount_le_randBitsUpper {z M L : ℝ} (hzL : 0 ≤ z + L - 1) (hM : 0 ≤ M)
    (hL : 0 < L) :
    randBitsCount z M L ≤ randBitsUpper z M L := by
  unfold randBitsCount randBitsUpper
  have hceil : (⌈M / L⌉₊ : ℝ) ≤ M / L + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hM hL.le)).le
  exact mul_le_mul_of_nonneg_left (by linarith) hzL

/-- Exact excess of `randBitsUpper z M L` over its value at `L₀ = √((z - 1) * M / 2)`. -/
private theorem randBitsUpper_sub_min {z M L : ℝ} (hz : 1 < z) (hM : 0 < M) (hL : 0 < L) :
    let L₀ := Real.sqrt ((z - 1) * M / 2)
    randBitsUpper z M L - randBitsUpper z M L₀ = 2 * (L - L₀) ^ 2 / L := by
  intro L₀
  have hrad : 0 < (z - 1) * M / 2 := by positivity
  have hL₀_pos : 0 < L₀ := Real.sqrt_pos.2 hrad
  have hL₀_sq : L₀ ^ 2 = (z - 1) * M / 2 := Real.sq_sqrt hrad.le
  unfold randBitsUpper
  field_simp [hL.ne', hL₀_pos.ne']
  nlinarith [hL₀_sq]

/-- **Equation (2)**: for `z > 1` and `M > 0`,
`(z + L - 1) * (M / L + 2)` attains its global minimum on `(0, ∞)` at
`L = √((z - 1) * M / 2)`. -/
theorem randBitsUpper_min_le {z M L : ℝ} (hz : 1 < z) (hM : 0 < M) (hL : 0 < L) :
    randBitsUpper z M (Real.sqrt ((z - 1) * M / 2)) ≤ randBitsUpper z M L := by
  have hsub := randBitsUpper_sub_min hz hM hL
  have hnn : 0 ≤ 2 * (L - Real.sqrt ((z - 1) * M / 2)) ^ 2 / L := by positivity
  linarith

/-- **Equation (2) uniqueness**: `randBitsUpper z M L` attains its global minimum on `(0, ∞)` if
and only if `L = √((z - 1) * M / 2)`. -/
theorem randBitsUpper_eq_min_iff {z M L : ℝ} (hz : 1 < z) (hM : 0 < M) (hL : 0 < L) :
    randBitsUpper z M L = randBitsUpper z M (Real.sqrt ((z - 1) * M / 2)) ↔
      L = Real.sqrt ((z - 1) * M / 2) := by
  have hsub := randBitsUpper_sub_min hz hM hL
  constructor
  · intro heq
    have h0 : 2 * (L - Real.sqrt ((z - 1) * M / 2)) ^ 2 / L = 0 := by linarith
    have hsq : (L - Real.sqrt ((z - 1) * M / 2)) ^ 2 = 0 := by
      have hnum : 2 * (L - Real.sqrt ((z - 1) * M / 2)) ^ 2 = 0 :=
        (div_eq_zero_iff.1 h0).resolve_right hL.ne'
      linarith
    linarith [sq_eq_zero_iff.1 hsq]
  · intro heq
    rw [heq]

/-! ### Asymptotic Stinson Ratio Optimality -/

/-- Stinson's lower bound on the number of random bits: `log₂(1 + 2 ^ M * (2 ^ z - 1))`. -/
noncomputable def stinsonBits (z M : ℝ) : ℝ :=
  Real.logb 2 (1 + (2 : ℝ) ^ M * ((2 : ℝ) ^ z - 1))

/-- The rounded optimal character bit-width `⌈√((z - 1) * M / 2)⌉₊`. -/
noncomputable def optCharBits (z M : ℝ) : ℝ :=
  (⌈Real.sqrt ((z - 1) * M / 2)⌉₊ : ℝ)

/-- **Section 3.2 (asymptotic Stinson optimality)**: for any fixed hash bit-width `z > 1`, as
the input bit-length `M → ∞`, the ratio of random bits used by **Multilinear** at character width
`L = ⌈√((z - 1) * M / 2)⌉₊` to the Stinson lower bound converges to `1`. -/
theorem stinsonRatio_tendsto_one {z : ℝ} (hz : 1 < z) :
    Tendsto (fun M : ℝ => randBitsCount z M (optCharBits z M) / stinsonBits z M)
      atTop (nhds 1) := by
  have h2z_gt : (2 : ℝ) < (2 : ℝ) ^ z := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hz
  -- Lower bound `M / (M + z) → 1`
  have hlower : Tendsto (fun M : ℝ => M / (M + z)) atTop (nhds 1) := by
    have hrew : (fun M : ℝ => M / (M + z)) =ᶠ[atTop] fun M => 1 / (1 + z / M) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      field_simp [hM.ne']
    rw [tendsto_congr' hrew]
    have hinv : Tendsto (fun M : ℝ => z / M) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hden : Tendsto (fun M : ℝ => 1 + z / M) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
    simp only [add_zero, div_one] at hdiv
    exact hdiv
  -- Upper bound `1 + (2 * z + 2) / M + (3 * √(2 * (z - 1)) + √(2 / (z - 1))) / √M → 1`
  set C₁ : ℝ := 2 * z + 2
  set C₂ : ℝ := 2 * Real.sqrt (2 * (z - 1)) + Real.sqrt (2 / (z - 1))
  have hupper : Tendsto (fun M : ℝ => 1 + C₁ / M + C₂ / Real.sqrt M) atTop (nhds 1) := by
    have h1 : Tendsto (fun M : ℝ => C₁ / M) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsqrt : Tendsto Real.sqrt atTop atTop :=
      Filter.tendsto_atTop_atTop.2 fun b => ⟨max b 0 ^ 2, fun M hM => by
        calc b ≤ max b 0 := le_max_left _ _
          _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
          _ ≤ Real.sqrt M := Real.sqrt_le_sqrt hM⟩
    have h2 : Tendsto (fun M : ℝ => C₂ / Real.sqrt M) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h1 |>.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · -- Eventually `M / (M + z) ≤ randBitsCount z M (optCharBits z M) / stinsonBits z M`
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
    have hM0 : 0 < M := by linarith
    have hL₀_pos : 0 < Real.sqrt ((z - 1) * M / 2) := Real.sqrt_pos.2 (by positivity)
    have hL_ge : Real.sqrt ((z - 1) * M / 2) ≤ optCharBits z M := Nat.le_ceil _
    have hL_pos : 0 < optCharBits z M := hL₀_pos.trans_le hL_ge
    have hnum_ge : M ≤ randBitsCount z M (optCharBits z M) := by
      unfold randBitsCount
      have hceil_ge : M / optCharBits z M ≤ (⌈M / optCharBits z M⌉₊ : ℝ) := Nat.le_ceil _
      have h1 : optCharBits z M ≤ z + optCharBits z M - 1 := by linarith
      calc M = optCharBits z M * (M / optCharBits z M) := (mul_div_cancel₀ M hL_pos.ne').symm
        _ ≤ (z + optCharBits z M - 1) * ((⌈M / optCharBits z M⌉₊ : ℝ) + 1) := by
          exact mul_le_mul h1 (by linarith) (div_nonneg hM0.le hL_pos.le) (by linarith)
    have hst_pos : 0 < stinsonBits z M := by
      unfold stinsonBits
      apply Real.logb_pos (by norm_num)
      have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ M := Real.one_le_rpow (by norm_num) hM0.le
      nlinarith
    have hst_le : stinsonBits z M ≤ M + z := by
      unfold stinsonBits
      have harg_le : 1 + (2 : ℝ) ^ M * ((2 : ℝ) ^ z - 1) ≤ (2 : ℝ) ^ (M + z) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ M := Real.one_le_rpow (by norm_num) hM0.le
        linarith
      have harg_pos : 0 < 1 + (2 : ℝ) ^ M * ((2 : ℝ) ^ z - 1) := by
        have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
        nlinarith
      calc Real.logb 2 (1 + (2 : ℝ) ^ M * ((2 : ℝ) ^ z - 1))
          ≤ Real.logb 2 ((2 : ℝ) ^ (M + z)) :=
            Real.logb_le_logb_of_le (by norm_num) harg_pos harg_le
        _ = M + z := Real.logb_rpow (by norm_num) (by norm_num)
    exact div_le_div₀ (by linarith) hnum_ge hst_pos hst_le
  · -- Eventually `randBitsCount z M (optCharBits z M) / stinsonBits z M ≤ 1 + C₁ / M + C₂ / √M`
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
    have hM0 : 0 < M := by linarith
    set L₀ := Real.sqrt ((z - 1) * M / 2)
    have hL₀_pos : 0 < L₀ := Real.sqrt_pos.2 (by positivity)
    have hL_ge : L₀ ≤ optCharBits z M := Nat.le_ceil _
    have hL_le : optCharBits z M ≤ L₀ + 1 := (Nat.ceil_lt_add_one hL₀_pos.le).le
    have hL_pos : 0 < optCharBits z M := hL₀_pos.trans_le hL_ge
    have hst_ge : M ≤ stinsonBits z M := by
      unfold stinsonBits
      have harg_ge : (2 : ℝ) ^ M ≤ 1 + (2 : ℝ) ^ M * ((2 : ℝ) ^ z - 1) := by
        have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
        nlinarith
      calc M = Real.logb 2 ((2 : ℝ) ^ M) := (Real.logb_rpow (by norm_num) (by norm_num)).symm
        _ ≤ Real.logb 2 (1 + (2 : ℝ) ^ M * ((2 : ℝ) ^ z - 1)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) harg_ge
    have hnum_le : randBitsCount z M (optCharBits z M) ≤
        M + C₁ + C₂ * Real.sqrt M := by
      have h1 : randBitsCount z M (optCharBits z M) ≤ randBitsUpper z M (optCharBits z M) :=
        randBitsCount_le_randBitsUpper (by linarith) hM0.le hL_pos
      have h2 : randBitsUpper z M (optCharBits z M) ≤ (z + L₀) * (M / L₀ + 2) := by
        unfold randBitsUpper
        have hdiv_le : M / optCharBits z M ≤ M / L₀ :=
          div_le_div_of_nonneg_left hM0.le hL₀_pos hL_ge
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      have hL₀_sq : L₀ ^ 2 = (z - 1) * M / 2 := Real.sq_sqrt (by positivity)
      have hL₀_eq : L₀ = Real.sqrt ((z - 1) / 2) * Real.sqrt M := by
        dsimp only [L₀]
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring
      have h4L₀ : 2 * L₀ = Real.sqrt (2 * (z - 1)) * Real.sqrt M := by
        rw [hL₀_eq, ← mul_assoc]
        congr 1
        have h2eq : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc 2 * Real.sqrt ((z - 1) / 2) = Real.sqrt 4 * Real.sqrt ((z - 1) / 2) := by rw [← h2eq]
          _ = Real.sqrt (4 * ((z - 1) / 2)) := (Real.sqrt_mul (by norm_num) _).symm
          _ = Real.sqrt (2 * (z - 1)) := by congr 1; ring
      have hML₀ : M / L₀ = Real.sqrt (2 / (z - 1)) * Real.sqrt M := by
        have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.2 hM0
        have hsqrtM_sq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0.le
        have h2z_pos : 0 < z - 1 := by linarith
        have hprod : Real.sqrt ((z - 1) / 2) * Real.sqrt (2 / (z - 1)) = 1 := by
          rw [← Real.sqrt_mul (by positivity), show ((z - 1) / 2) * (2 / (z - 1)) = 1 by
            field_simp [h2z_pos.ne'], Real.sqrt_one]
        rw [div_eq_iff hL₀_pos.ne', hL₀_eq]
        calc M = Real.sqrt M * Real.sqrt M := by rw [← sq, hsqrtM_sq]
          _ = 1 * (Real.sqrt M * Real.sqrt M) := by ring
          _ = (Real.sqrt ((z - 1) / 2) * Real.sqrt (2 / (z - 1))) *
              (Real.sqrt M * Real.sqrt M) := by rw [hprod]
          _ = Real.sqrt (2 / (z - 1)) * Real.sqrt M *
              (Real.sqrt ((z - 1) / 2) * Real.sqrt M) := by ring
      have hexp : (z + L₀) * (M / L₀ + 2) =
          M + (2 * z) + (2 * L₀ + (z - 1) * M / L₀ + M / L₀) := by
        field_simp [hL₀_pos.ne']
        ring
      have hterm2 : (z - 1) * M / L₀ = 2 * L₀ := by
        rw [div_eq_iff hL₀_pos.ne']
        nlinarith [hL₀_sq]
      calc randBitsCount z M (optCharBits z M)
          ≤ (z + L₀) * (M / L₀ + 2) := h1.trans h2
        _ = M + 2 * z + (2 * L₀ + 2 * L₀ + M / L₀) := by rw [hexp, hterm2]
        _ = M + 2 * z + (2 * (Real.sqrt (2 * (z - 1)) * Real.sqrt M) +
            Real.sqrt (2 / (z - 1)) * Real.sqrt M) := by
              rw [show 2 * L₀ + 2 * L₀ = 2 * (2 * L₀) by ring, h4L₀, hML₀]
        _ ≤ M + C₁ + C₂ * Real.sqrt M := by
              simp only [C₁, C₂]
              linarith
    have hdiv1 : randBitsCount z M (optCharBits z M) / stinsonBits z M ≤
        (M + C₁ + C₂ * Real.sqrt M) / M := by
      exact div_le_div₀ (by positivity) hnum_le hM0 hst_ge
    refine hdiv1.trans_eq ?_
    have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.2 hM0
    have hsqrtM_sq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0.le
    have hmul : C₂ * Real.sqrt M * Real.sqrt M = M * C₂ := by
      rw [mul_assoc, ← sq, hsqrtM_sq, mul_comm]
    field_simp [hM0.ne', hsqrtM_pos.ne']
    linarith

/-! ### Equation (3): Minimizing Multiplication Cost -/

/-- Section 3.2 superlinear multiplication cost model `M * (z + L - 1) ^ a / L`. -/
noncomputable def costModel (M z a L : ℝ) : ℝ :=
  M * (z + L - 1) ^ a / L

/-- Derivative of `costModel M z a` at `L > 0` (for `z > 1`). -/
theorem hasDerivAt_costModel {M z a L : ℝ} (hz : 1 < z) (hL : 0 < L) :
    HasDerivAt (costModel M z a)
      (M * (z + L - 1) ^ (a - 1) * ((a - 1) * L - (z - 1)) / L ^ 2) L := by
  have hpos : 0 < z + L - 1 := by linarith
  have hlin : HasDerivAt (fun x : ℝ => z + x - 1) (0 + 1 - 0) L :=
    ((hasDerivAt_const L z).add (hasDerivAt_id L)).sub (hasDerivAt_const L (1 : ℝ))
  have hpow : HasDerivAt (fun x : ℝ => (z + x - 1) ^ a)
      ((0 + 1 - 0) * a * (z + L - 1) ^ (a - 1)) L :=
    hlin.rpow_const (Or.inl hpos.ne')
  have hnum : HasDerivAt (fun x : ℝ => M * (z + x - 1) ^ a)
      (M * ((0 + 1 - 0) * a * (z + L - 1) ^ (a - 1))) L := hpow.const_mul M
  have hq := hnum.div (hasDerivAt_id L) hL.ne'
  refine hq.congr_deriv ?_
  have hrpow : (z + L - 1) ^ a = (z + L - 1) ^ (a - 1) * (z + L - 1) := by
    rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  simp only [id_eq]
  rw [hrpow]
  field_simp [hL.ne']
  ring

/-- **Equation (3) (decreasing region)**: for `M > 0`, `z > 1`, `a > 1`, `costModel M z a` is
strictly decreasing on `(0, (z - 1) / (a - 1)]`. -/
theorem costModel_strictAntiOn {M z a : ℝ} (hM : 0 < M) (hz : 1 < z) (ha : 1 < a) :
    StrictAntiOn (costModel M z a) (Set.Ioc 0 ((z - 1) / (a - 1))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) ?_ ?_
  · intro L hL
    exact (hasDerivAt_costModel hz hL.1).continuousAt.continuousWithinAt
  · intro L hL
    rw [interior_Ioc] at hL
    rw [(hasDerivAt_costModel hz hL.1).deriv]
    have hpos : 0 < z + L - 1 := by linarith [hL.1]
    have hpow_pos : 0 < (z + L - 1) ^ (a - 1) := Real.rpow_pos_of_pos hpos _
    have hneg : (a - 1) * L - (z - 1) < 0 := by
      have hlt : L * (a - 1) < z - 1 := (lt_div_iff₀ (by linarith)).1 hL.2
      linarith
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hM hpow_pos) hneg) (sq_pos_of_pos hL.1)

/-- **Equation (3) (increasing region)**: for `M > 0`, `z > 1`, `a > 1`, `costModel M z a` is
strictly increasing on `[(z - 1) / (a - 1), ∞)`. -/
theorem costModel_strictMonoOn {M z a : ℝ} (hM : 0 < M) (hz : 1 < z) (ha : 1 < a) :
    StrictMonoOn (costModel M z a) (Set.Ici ((z - 1) / (a - 1))) := by
  have hopt_pos : 0 < (z - 1) / (a - 1) := div_pos (by linarith) (by linarith)
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · intro L hL
    exact (hasDerivAt_costModel hz (hopt_pos.trans_le hL)).continuousAt.continuousWithinAt
  · intro L hL
    rw [interior_Ici] at hL
    have hL_pos : 0 < L := hopt_pos.trans hL
    rw [(hasDerivAt_costModel hz hL_pos).deriv]
    have hpos : 0 < z + L - 1 := by linarith
    have hpow_pos : 0 < (z + L - 1) ^ (a - 1) := Real.rpow_pos_of_pos hpos _
    have hgt : 0 < (a - 1) * L - (z - 1) := by
      have hlt : z - 1 < L * (a - 1) := (div_lt_iff₀ (by linarith)).1 hL
      linarith
    exact div_pos (mul_pos (mul_pos hM hpow_pos) hgt) (sq_pos_of_pos hL_pos)

/-- **Equation (3)**: for `M > 0`, `z > 1`, `a > 1`, the
processing cost `M * (z + L - 1) ^ a / L` attains its global minimum on `(0, ∞)` at
`L = (z - 1) / (a - 1)`. -/
theorem costModel_min_le {M z a L : ℝ} (hM : 0 < M) (hz : 1 < z) (ha : 1 < a) (hL : 0 < L) :
    costModel M z a ((z - 1) / (a - 1)) ≤ costModel M z a L := by
  set L₀ := (z - 1) / (a - 1)
  have hL₀_pos : 0 < L₀ := div_pos (by linarith) (by linarith)
  rcases le_or_gt L L₀ with hle | hgt
  · exact (costModel_strictAntiOn hM hz ha).antitoneOn ⟨hL, hle⟩ ⟨hL₀_pos, le_rfl⟩ hle
  · exact (costModel_strictMonoOn hM hz ha).monotoneOn le_rfl hgt.le hgt.le

/-- **Equation (3) uniqueness**: `costModel M z a L` attains its global minimum on `(0, ∞)` if
and only if `L = (z - 1) / (a - 1)`. -/
theorem costModel_eq_min_iff {M z a L : ℝ} (hM : 0 < M) (hz : 1 < z) (ha : 1 < a) (hL : 0 < L) :
    costModel M z a L = costModel M z a ((z - 1) / (a - 1)) ↔ L = (z - 1) / (a - 1) := by
  set L₀ := (z - 1) / (a - 1)
  have hL₀_pos : 0 < L₀ := div_pos (by linarith) (by linarith)
  constructor
  · intro heq
    rcases lt_trichotomy L L₀ with hlt | rfl | hgt
    · exact absurd heq (costModel_strictAntiOn hM hz ha ⟨hL, hlt.le⟩ ⟨hL₀_pos, le_rfl⟩ hlt).ne'
    · rfl
    · exact absurd heq (costModel_strictMonoOn hM hz ha le_rfl hgt.le hgt).ne'
  · intro heq
    rw [heq]

/-- Section 3.2 numerical illustration (`main.tex:621`): when `a = 1.5` and `z = 32`,
`(z - 1) / (a - 1) = 62`. -/
theorem costModel_example_z32_a3div2 : ((32 : ℝ) - 1) / ((3 / 2 : ℝ) - 1) = 62 := by
  norm_num

end Papers.arxiv_1202_4961
