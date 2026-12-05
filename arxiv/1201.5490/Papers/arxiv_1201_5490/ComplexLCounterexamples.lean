/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Hassan
   Jolany, "p-adic interpolating function associated with modified Dirichlet's type of twisted
   q-euler numbers and polynomials with weight alpha", arXiv:1201.5490 (v1),
   https://arxiv.org/abs/1201.5490, DOI: https://doi.org/10.7153/jca-02-04. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1201_5490.ComplexLValues

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Genuine-Carrier Counterexamples for Complex $q$-Euler $L$-Functions (`arxiv-1201.5490`, §3)

This module formalizes concrete counterexamples on canonical `DirichletCharacter ℂ d`,
`IsPRootOfUnity p w`, and `Complex` carriers documenting the exact side conditions required in
Section 3 of Araci, Acikgoz, and Jolany (`arXiv:1201.5490v1`):

1. Raw complex Dirichlet series divergence on $w \in T_p$ at $q_\alpha = 1/2$ (Def. 2 / Eq.
   (3.1)): `not_summable_modifiedDirichletLSeriesC_of_isPRootOfUnity` and
   `not_summable_modifiedDirichletLSeriesC_witnesses`.
2. Distinction between $\widetilde{\boldsymbol{L}}_q^{(\alpha,w)}(1, s \mid \chi)$ and the
   $m \ge 1$ series $\widetilde{\boldsymbol{L}}_q^{(\alpha,w)}(s \mid \chi)$ (line 1023):
   `counterexample_twoVar_one_ne_oneVar_LFunctionSeriesC`.
3. Necessity of $d \mid F$ in Corollary 2 / Eq. (3.8) and Theorem 9:
   `counterexample_not_dvd_F_corollary2_and_theorem9`.
4. Necessity of $\chi(0) = 0$ in the $0 \le a < F$ form of Theorem 9 and the jump at $s = 0$
   of the 2-variable series at $x = 0$: `counterexample_theorem9_d_one_and_jump_at_zero`.
5. Divergence of the binomial Euler expansion (Eq. (3.9)) when $q_\alpha = 2/3$:
   `not_summable_modifiedPartialZetaC_qAlpha_two_thirds`.

## Main declarations

* `Papers.arxiv_1201_5490.not_summable_modifiedDirichletLSeriesC_of_isPRootOfUnity`
* `Papers.arxiv_1201_5490.not_summable_modifiedDirichletLSeriesC_witnesses`
* `Papers.arxiv_1201_5490.counterexample_twoVar_one_ne_oneVar_LFunctionSeriesC`
* `Papers.arxiv_1201_5490.counterexample_not_dvd_F_corollary2_and_theorem9`
* `Papers.arxiv_1201_5490.counterexample_theorem9_d_one_and_jump_at_zero`
* `Papers.arxiv_1201_5490.not_summable_modifiedPartialZetaC_qAlpha_two_thirds`

## Formalization notes

* Section 3, Definition 2 / Eq. (3.1) (lines 970–992): raw Dirichlet series diverges for
  all $s \in \mathbb{C}$ when $w \in T_p$, $q_\alpha = 1/2$.
* Section 3, line 1023: $\widetilde{\boldsymbol{L}}_q^{(\alpha,w)}(1, s \mid \chi)$ differs from
  the $m \ge 1$ series $\widetilde{\boldsymbol{L}}_q^{(\alpha,w)}(s \mid \chi)$.
* Section 3, Corollary 2 / Eq. (3.8) and Theorem 9: require $d \mid F$ and (for $0 \le a < F$
  in Theorem 9) $\chi(0) = 0$.
* Section 3, Eq. (3.9): binomial expansion can diverge for $1/2 \le \lVert q_\alpha \rVert < 1$.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_1201_5490

section ComplexErrataAndCounterexamples

/-- For any prime $p$, $d > 0$, character $\chi$ modulo $d$, $w \in T_p$, and $s \in \mathbb{C}$,
the raw Dirichlet series in `modifiedDirichletLSeriesC` at $q_\alpha = 1/2$, $x = 1$ diverges. -/
theorem not_summable_modifiedDirichletLSeriesC_of_isPRootOfUnity {p : ℕ} [Fact p.Prime]
    {d : ℕ} (hd : 0 < d) (χ : DirichletCharacter ℂ d) {w : ℂ} (hw : IsPRootOfUnity p w) (s : ℂ) :
    ¬ Summable fun m : ℕ ↦
      (-1 : ℂ) ^ m * w ^ m * χ m * complexQBracket (1 / 2 : ℂ) (1 + m) ^ (-s) := fun hsum ↦ by
  have hsub : Summable fun k : ℕ ↦ (-1 : ℂ) ^ (d * k + 1) * w ^ (d * k + 1) *
      χ ((d * k + 1 : ℕ)) * complexQBracket (1 / 2 : ℂ) (1 + ((d * k + 1 : ℕ) : ℂ)) ^ (-s) :=
    hsum.comp_injective fun _ _ h ↦ mul_left_cancel₀ hd.ne' (Nat.add_right_cancel h)
  have htend : Tendsto (fun k : ℕ ↦ ‖(-1 : ℂ) ^ (d * k + 1) * w ^ (d * k + 1) *
      χ ((d * k + 1 : ℕ)) * complexQBracket (1 / 2 : ℂ) (1 + ((d * k + 1 : ℕ) : ℂ)) ^ (-s)‖)
      atTop (𝓝 0) := by simpa only [norm_zero] using hsub.tendsto_atTop_zero.norm
  have hge : ∀ k : ℕ, min (1 : ℝ) (2 ^ (-s.re)) ≤ ‖(-1 : ℂ) ^ (d * k + 1) * w ^ (d * k + 1) *
      χ ((d * k + 1 : ℕ)) * complexQBracket (1 / 2 : ℂ) (1 + ((d * k + 1 : ℕ) : ℂ)) ^ (-s)‖ :=
    fun k ↦ by
      have hχ : χ ((d * k + 1 : ℕ)) = 1 := by
        rw [show ((d * k + 1 : ℕ) : ZMod d) = 1 by simp [Nat.cast_add, Nat.cast_mul], map_one]
      let r : ℝ := (1 - (1 / 2 : ℝ) ^ (d * k + 2)) / (1 - 1 / 2)
      have hr_eq : r = 2 * (1 - (1 / 2 : ℝ) ^ (d * k + 2)) := by dsimp only [r]; ring
      have hp1 : (1 / 2 : ℝ) ^ (d * k + 2) ≤ 1 / 2 := by
        simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (by omega : 1 ≤ d * k + 2)
      have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d * k + 2) := by positivity
      have hr1 : 1 ≤ r := by linarith
      have hr2 : r ≤ 2 := by linarith
      have hbr : complexQBracket (1 / 2 : ℂ) (1 + ((d * k + 1 : ℕ) : ℂ)) = (r : ℂ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
          show (1 : ℂ) + ((d * k + 1 : ℕ) : ℂ) = (((d * k + 2 : ℕ) : ℝ) : ℂ) by push_cast; ring,
          complexQBracket_ofReal (by norm_num) (by norm_num), Real.rpow_natCast]
      rw [hχ, mul_one, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow, hw.norm_eq_one, one_pow, one_mul, hbr,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
      rcases le_or_gt s.re 0 with hs0 | hs0
      · exact (min_le_left _ _).trans (Real.one_le_rpow hr1 (by linarith))
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (by linarith) hr2 (by linarith))
  have hpos : 0 < min (1 : ℝ) (2 ^ (-s.re)) :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  rcases (htend.eventually (gt_mem_nhds hpos)).exists with ⟨k, hk⟩
  exact not_lt_of_ge (hge k) hk

/-- Concrete witnesses to raw complex series divergence on $T_p$ ($p = 3, d = 1$ and
$p = 5, d = 3$). -/
theorem not_summable_modifiedDirichletLSeriesC_witnesses (s : ℂ) :
    (IsPRootOfUnity 3 (1 : ℂ) ∧ ¬ Summable fun m : ℕ ↦ (-1 : ℂ) ^ m * (1 : ℂ) ^ m *
      (1 : DirichletCharacter ℂ 1) m * complexQBracket (1 / 2 : ℂ) (1 + m) ^ (-s)) ∧
    (IsPRootOfUnity 5 (1 : ℂ) ∧ quadCharModThree.IsPrimitive ∧ ¬ Summable fun m : ℕ ↦
      (-1 : ℂ) ^ m * (1 : ℂ) ^ m * quadCharModThree m *
      complexQBracket (1 / 2 : ℂ) (1 + m) ^ (-s)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨⟨isPRootOfUnity_one 3,
      not_summable_modifiedDirichletLSeriesC_of_isPRootOfUnity Nat.one_pos 1
        (isPRootOfUnity_one 3) s⟩,
    ⟨isPRootOfUnity_one 5, isPrimitive_quadCharModThree,
      not_summable_modifiedDirichletLSeriesC_of_isPRootOfUnity (by decide) quadCharModThree
        (isPRootOfUnity_one 5) s⟩⟩

/-- Counterexample showing `modifiedDirichletLSeriesC χ q q_α w 1 s` and the $m \ge 1$ series
`modifiedDirichletLFunctionSeriesC χ q q_α w s` are unequal ($d = 3$, `quadCharModThree`). -/
theorem counterexample_twoVar_one_ne_oneVar_LFunctionSeriesC :
    modifiedDirichletLSeriesC quadCharModThree 1 (1 / 2) (1 / 2) 1 (-1) ≠
      modifiedDirichletLFunctionSeriesC quadCharModThree 1 (1 / 2) (1 / 2) (-1) := by
  have h1 : modifiedDirichletLSeriesC quadCharModThree 1 (1 / 2) (1 / 2) 1 (-1) =
      modifiedDirichletEulerPolyC quadCharModThree 1 (1 / 2) (1 / 2) 1 1 := by
    simpa only [Nat.cast_one] using modifiedDirichletLSeriesC_neg_natCast_eq_polyC (by decide)
      quadCharModThree 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 1
  have h2 : modifiedDirichletLFunctionSeriesC quadCharModThree 1 (1 / 2) (1 / 2) (-1) =
      modifiedDirichletEulerPolyC quadCharModThree 1 (1 / 2) (1 / 2) 1 0 := by
    rw [modifiedDirichletLFunctionSeriesC_eq_twoVar_zero quadCharModThree 1 (by norm_num)
      (by norm_num) (-1) (Or.inr (by norm_num))]
    simpa only [Nat.cast_one] using modifiedDirichletLSeriesC_neg_natCast_eq_polyC (by decide)
      quadCharModThree 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 0
  have hχ0 : quadCharModThree (0 : ZMod 3) = 0 := MulChar.map_zero quadCharModThree
  have hχ1 : quadCharModThree (1 : ZMod 3) = 1 := quadCharModThree.map_one
  rw [h1, h2, modifiedDirichletEulerPolyC_def, modifiedDirichletEulerPolyC_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Complex.cpow_one, Complex.cpow_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    hχ0, hχ1, quadCharModThree_two]
  norm_num

/-- Failure of the partial-zeta decomposition and $s = 0$ evaluation when $d \nmid F$ ($d = 3$,
`quadCharModThree`, $F = 5$, on both $\lVert w \rVert < 1$ and $w = 1 \in T_3$). -/
theorem counterexample_not_dvd_F_corollary2_and_theorem9 :
    Odd 3 ∧ Odd 5 ∧ ¬ (3 ∣ 5) ∧
    modifiedDirichletLFunctionSeriesC quadCharModThree (1 / 2) (1 / 4) (1 / 3) 0 ≠
      ∑ a ∈ Finset.range 5,
        quadCharModThree a * modifiedPartialZetaSeriesC 5 (1 / 2) (1 / 4) (1 / 3) 0 a ∧
    IsPRootOfUnity 3 (1 : ℂ) ∧
    modifiedDirichletLFunctionC quadCharModThree 3 (1 / 2) (1 / 4) 1 0 ≠
      modifiedDirichletLFunctionC quadCharModThree 5 (1 / 2) (1 / 4) 1 0 ∧
    modifiedDirichletLFunctionC quadCharModThree 3 (1 / 2) (1 / 4) 1 0 ≠
      ((1 + (1 / 2 : ℂ)) / (1 + (1 : ℂ) ^ 5)) *
        ∑ a ∈ Finset.range 5, (-1 : ℂ) ^ a * quadCharModThree a * (1 : ℂ) ^ a := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hχ0 : quadCharModThree (0 : ZMod 3) = 0 := MulChar.map_zero quadCharModThree
  have hχ1 : quadCharModThree (1 : ZMod 3) = 1 := quadCharModThree.map_one
  have hχ3 : quadCharModThree ((3 : ℕ) : ZMod 3) = 0 := by
    rw [(ZMod.natCast_eq_zero_iff 3 3).mpr dvd_rfl, hχ0]
  have hχ4 : quadCharModThree ((4 : ℕ) : ZMod 3) = 1 := by
    rw [show ((4 : ℕ) : ZMod 3) = ((3 : ℕ) : ZMod 3) + 1 by norm_num,
      (ZMod.natCast_eq_zero_iff 3 3).mpr dvd_rfl, zero_add, hχ1]
  have hχ5 : quadCharModThree ((5 : ℕ) : ZMod 3) = -1 := by
    rw [show ((5 : ℕ) : ZMod 3) = ((3 : ℕ) : ZMod 3) + 2 by norm_num,
      (ZMod.natCast_eq_zero_iff 3 3).mpr dvd_rfl, zero_add, quadCharModThree_two]
  have hL_val : modifiedDirichletLFunctionSeriesC quadCharModThree (1 / 2) (1 / 4) (1 / 3) 0 =
      (-9 / 14 : ℂ) := by
    rw [modifiedDirichletLFunctionSeriesC_eq_twoVar_zero _ _ (by norm_num) (by norm_num) 0
        (Or.inl (by simp [hχ0])),
      show (0 : ℂ) = -((0 : ℕ) : ℂ) by simp,
      modifiedDirichletLSeriesC_neg_natCast_eq_polyC (by decide) _ _ (by norm_num)
        (by norm_num) (by norm_num) (by norm_num),
      modifiedDirichletEulerPolyC_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hχ0, hχ1, quadCharModThree_two]
    norm_num
  have hP_val : ∑ a ∈ Finset.range 5,
      quadCharModThree a * modifiedPartialZetaSeriesC 5 (1 / 2) (1 / 4) (1 / 3) 0 a =
      (-315 / 488 : ℂ) := by
    have hpz : ∀ a ∈ Finset.Ico 1 5, modifiedPartialZetaSeriesC 5 (1 / 2) (1 / 4) (1 / 3) 0 a =
        ((1 + (1 / 2 : ℂ)) / (1 + (1 / 3 : ℂ) ^ 5)) * ((-1 : ℂ) ^ a * (1 / 3 : ℂ) ^ a) :=
      fun a ha ↦ by
        rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
          ← modifiedPartialZetaC_eq_series_ofReal_lt_half (by decide) (Finset.mem_Ico.mp ha).1
            (by have := (Finset.mem_Ico.mp ha).2; omega) (by norm_num) (by norm_num)
            (q_α := (1 / 4 : ℝ)) (by norm_num) (by norm_num) 0,
          modifiedPartialZetaC_zero _ _ _ (by norm_num) (by norm_num)]
    rw [show Finset.range 5 = insert 0 (Finset.Ico 1 5) by decide, Finset.sum_insert (by decide),
      Finset.sum_congr rfl fun a ha ↦ by rw [hpz a ha]]
    have hIco : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
    rw [hIco]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    have h0' : quadCharModThree (0 : ℕ) = 0 := by simp [hχ0]
    have h1' : quadCharModThree (1 : ℕ) = 1 := by simp [hχ1]
    have h2' : quadCharModThree (2 : ℕ) = -1 := by simp [quadCharModThree_two]
    rw [h0', h1', h2', hχ3, hχ4]; norm_num
  have hT3 : modifiedDirichletLFunctionC quadCharModThree 3 (1 / 2) (1 / 4) 1 0 = (-3 / 2 : ℂ) := by
    rw [modifiedDirichletLFunctionC_zero_eq _ _ _ _ (by norm_num) (by norm_num),
      show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    have h1' : quadCharModThree (1 : ℕ) = 1 := by simp [hχ1]
    have h2' : quadCharModThree (2 : ℕ) = -1 := by simp [quadCharModThree_two]
    rw [h1', h2', hχ3]; norm_num
  have hT5 : modifiedDirichletLFunctionC quadCharModThree 5 (1 / 2) (1 / 4) 1 0 = (0 : ℂ) := by
    rw [modifiedDirichletLFunctionC_zero_eq _ _ _ _ (by norm_num) (by norm_num),
      show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    have h1' : quadCharModThree (1 : ℕ) = 1 := by simp [hχ1]
    have h2' : quadCharModThree (2 : ℕ) = -1 := by simp [quadCharModThree_two]
    rw [h1', h2', hχ3, hχ4, hχ5]; norm_num
  have hR5 : ((1 + (1 / 2 : ℂ)) / (1 + (1 : ℂ) ^ 5)) *
      ∑ a ∈ Finset.range 5, (-1 : ℂ) ^ a * quadCharModThree a * (1 : ℂ) ^ a = (-3 / 4 : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h0' : quadCharModThree (0 : ℕ) = 0 := by simp [hχ0]
    have h1' : quadCharModThree (1 : ℕ) = 1 := by simp [hχ1]
    have h2' : quadCharModThree (2 : ℕ) = -1 := by simp [quadCharModThree_two]
    rw [h0', h1', h2', hχ3, hχ4]; norm_num
  refine ⟨by decide, by decide, by decide, ?_, isPRootOfUnity_one 3, ?_, ?_⟩
  · rw [hL_val, hP_val]; norm_num
  · rw [hT3, hT5]; norm_num
  · rw [hT3, hR5]; norm_num

/-- Failure of the $0 \le a < F$ evaluation at $s = 0$ for $d = 1$ ($\chi = 1$, $\chi(0) = 1$)
together with the jump discontinuity of `modifiedDirichletLSeriesC 1 ... 0 s` at $s = 0$. -/
theorem counterexample_theorem9_d_one_and_jump_at_zero :
    let χ₁ : DirichletCharacter ℂ 1 := 1
    modifiedDirichletLFunctionC χ₁ 3 (1 / 2) (1 / 4) (1 / 3) 0 ≠
      ((1 + (1 / 2 : ℂ)) / (1 + (1 / 3 : ℂ) ^ 3)) *
        ∑ a ∈ Finset.range 3, (-1 : ℂ) ^ a * χ₁ a * (1 / 3 : ℂ) ^ a ∧
    modifiedDirichletLSeriesC χ₁ (1 / 2) (1 / 4) (1 / 3) 0 0 = (9 / 8 : ℂ) ∧
    Tendsto (modifiedDirichletLSeriesC χ₁ (1 / 2) (1 / 4) (1 / 3) 0) (𝓝[≠] 0) (𝓝 (-3 / 8 : ℂ)) := by
  dsimp only
  have h1 : ∀ a : ℕ, (1 : DirichletCharacter ℂ 1) a = 1 := fun _ ↦
    MulChar.one_apply (isUnit_of_subsingleton _)
  have hL0 : modifiedDirichletLFunctionC (1 : DirichletCharacter ℂ 1) 3 (1 / 2) (1 / 4) (1 / 3) 0 =
      (-3 / 8 : ℂ) := by
    rw [modifiedDirichletLFunctionC_zero_eq _ _ _ _ (by norm_num) (by norm_num),
      show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, h1]; norm_num
  have hR0 : ((1 + (1 / 2 : ℂ)) / (1 + (1 / 3 : ℂ) ^ 3)) *
      ∑ a ∈ Finset.range 3, (-1 : ℂ) ^ a * (1 : DirichletCharacter ℂ 1) a * (1 / 3 : ℂ) ^ a =
      (9 / 8 : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h1]; norm_num
  have hS0 : modifiedDirichletLSeriesC (1 : DirichletCharacter ℂ 1) (1 / 2) (1 / 4) (1 / 3) 0 0 =
      (9 / 8 : ℂ) := by
    rw [show (0 : ℂ) = -((0 : ℕ) : ℂ) by simp,
      modifiedDirichletLSeriesC_neg_natCast_eq_polyC odd_one _ _ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num), modifiedDirichletEulerPolyC_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h1]; norm_num
  have hL_ser :
      modifiedDirichletLFunctionSeriesC (1 : DirichletCharacter ℂ 1) (1 / 2) (1 / 4) (1 / 3) 0 =
        (-3 / 8 : ℂ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      ← modifiedDirichletLFunctionC_eq_series_ofReal_lt_half (by decide) (one_dvd 3) _
        (by norm_num) (by norm_num) (q_α := (1 / 4 : ℝ)) (by norm_num) (by norm_num) 0,
      show ((1 / 4 : ℝ) : ℂ) = 1 / 4 by norm_num, hL0]
  have hEv : modifiedDirichletLSeriesC (1 : DirichletCharacter ℂ 1) (1 / 2) (1 / 4) (1 / 3) 0 =ᶠ[
      𝓝[≠] 0]
      modifiedDirichletLFunctionSeriesC (1 : DirichletCharacter ℂ 1) (1 / 2) (1 / 4) (1 / 3) := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    exact Eventually.of_forall fun s (hs : s ≠ 0) ↦
      (modifiedDirichletLFunctionSeriesC_eq_twoVar_zero _ _ (by norm_num) (by norm_num) s
        (Or.inr hs)).symm
  have hw13 : ‖(1 / 3 : ℂ)‖ < 1 := by norm_num
  have hq14 : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have htend := ((differentiable_modifiedDirichletLFunctionSeriesC
    (1 : DirichletCharacter ℂ 1) (1 / 2) hw13
    hq14).continuous.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [hL_ser] at htend
  exact ⟨by rw [hL0, hR0]; norm_num, hS0, htend.congr' hEv.symm⟩

private lemma analyticOnNhd_counterex_H (c : ℂ) {ρ M r₀ : ℝ} (hρ : 0 < ρ) (hr₀ : 0 < r₀)
    (hc1 : ‖c‖ ≤ M - ρ) (hc2 : r₀ + ρ ≤ ‖1 - c‖) (hq : (8 / 27 : ℝ) ^ 2 * M / r₀ < 1) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 - (19 / 27 : ℂ) * z) * (1 + (1 - z)⁻¹ *
      ∑' k : ℕ, (-((8 / 27 : ℂ) ^ 2 * z / (1 - z))) ^ k / ((8 / 27 : ℂ) ^ k + 1)) - 1)
      (Metric.ball c ρ) := by
  let r : ℂ := 8 / 27
  let q : ℝ := (8 / 27 : ℝ) ^ 2 * M / r₀
  have hb : ∀ z ∈ Metric.ball c ρ, ‖z‖ ≤ M ∧ r₀ ≤ ‖1 - z‖ := fun z hz ↦ by
    have hzc : ‖z - c‖ < ρ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have h1 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa using norm_add_le (z - c) c
    have h2 : ‖1 - c‖ ≤ ‖1 - z‖ + ‖z - c‖ := by simpa using norm_add_le (1 - z) (z - c)
    exact ⟨by linarith, by linarith⟩
  have hM_nn : 0 ≤ M := by linarith [norm_nonneg c]
  have hq_nn : 0 ≤ q := div_nonneg (mul_nonneg (sq_nonneg _) hM_nn) hr₀.le
  let g : ℕ → ℂ → ℂ := fun k z ↦ (-(r ^ 2 * z / (1 - z))) ^ k / (r ^ k + 1)
  have hden : ∀ k : ℕ, 1 / 2 ≤ ‖r ^ k + 1‖ := fun k ↦ by
    cases k with
    | zero => norm_num [r]
    | succ k =>
      have hk : ‖r ^ (k + 1)‖ ≤ 8 / 27 := by
        rw [norm_pow, show ‖r‖ = 8 / 27 by norm_num [r]]
        exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      have htri := norm_sub_norm_le (1 : ℂ) (-(r ^ (k + 1)))
      rw [norm_one, sub_neg_eq_add, norm_neg, add_comm 1 (r ^ (k + 1))] at htri; linarith
  have h1z0 : ∀ z ∈ Metric.ball c ρ, 1 - z ≠ 0 := fun z hz ↦
    norm_ne_zero_iff.mp (hr₀.trans_le (hb z hz).2).ne'
  have hderiv : ∀ (k : ℕ) z, z ∈ Metric.ball c ρ → HasDerivAt (g k)
      ((k : ℂ) * (-(r ^ 2 * z / (1 - z))) ^ (k - 1) * (-(r ^ 2 / (1 - z) ^ 2)) / (r ^ k + 1)) z :=
    fun k z hz ↦ by
      have hu : HasDerivAt (fun y : ℂ ↦ -(r ^ 2 * y / (1 - y))) (-(r ^ 2 / (1 - z) ^ 2)) z := by
        have hd := (((hasDerivAt_id z).const_mul (r ^ 2)).fun_div
          ((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)) (h1z0 z hz)).neg
        exact hd.congr_deriv (by simp only [id_eq]; field_simp [h1z0 z hz]; ring)
      exact (hu.fun_pow k).div_const (r ^ k + 1)
  have hbound : ∀ (k : ℕ) z, z ∈ Metric.ball c ρ →
      ‖(k : ℂ) * (-(r ^ 2 * z / (1 - z))) ^ (k - 1) * (-(r ^ 2 / (1 - z) ^ 2)) / (r ^ k + 1)‖ ≤
        (2 * (8 / 27 : ℝ) ^ 2 / r₀ ^ 2) * (k : ℝ) * q ^ (k - 1) := fun k z hz ↦ by
    have hzu : ‖-(r ^ 2 * z / (1 - z))‖ ≤ q := by
      rw [norm_neg, norm_div, norm_mul, norm_pow, show ‖r‖ = 8 / 27 by norm_num [r]]
      exact div_le_div₀ (mul_nonneg (sq_nonneg _) hM_nn)
        (mul_le_mul_of_nonneg_left (hb z hz).1 (sq_nonneg _)) hr₀ (hb z hz).2
    have hd2 : ‖-(r ^ 2 / (1 - z) ^ 2)‖ ≤ (8 / 27 : ℝ) ^ 2 / r₀ ^ 2 := by
      rw [norm_neg, norm_div, norm_pow, norm_pow, show ‖r‖ = 8 / 27 by norm_num [r]]
      exact div_le_div₀ (by positivity) le_rfl (sq_pos_of_pos hr₀)
        (pow_le_pow_left₀ hr₀.le (hb z hz).2 2)
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    calc _ ≤ (k : ℝ) * q ^ (k - 1) * ((8 / 27 : ℝ) ^ 2 / r₀ ^ 2) / (1 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hzu _) (Nat.cast_nonneg _)) hd2 (norm_nonneg _)
            (by positivity)) (by norm_num) (hden k)
      _ = _ := by ring
  have hsum_bd : Summable fun k : ℕ ↦ (2 * (8 / 27 : ℝ) ^ 2 / r₀ ^ 2) * (k : ℝ) * q ^ (k - 1) :=
    (summable_nat_add_iff 1).mp (((summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_of_nonneg hq_nn]; exact hq)).add
      (summable_geometric_of_lt_one hq_nn hq)).mul_left (2 * (8 / 27 : ℝ) ^ 2 / r₀ ^ 2) |>.congr
      fun k ↦ by simp only [Nat.add_sub_cancel, pow_one, Nat.cast_add, Nat.cast_one]; ring)
  have hsum_c : Summable fun k : ℕ ↦ g k c :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq_nn hq).mul_left 2) fun k ↦ by
      have hc := hb c (Metric.mem_ball_self hρ)
      have hcu : ‖-(r ^ 2 * c / (1 - c))‖ ≤ q := by
        rw [norm_neg, norm_div, norm_mul, norm_pow, show ‖r‖ = 8 / 27 by norm_num [r]]
        exact div_le_div₀ (mul_nonneg (sq_nonneg _) hM_nn)
          (mul_le_mul_of_nonneg_left hc.1 (sq_nonneg _)) hr₀ hc.2
      dsimp only [g]; rw [norm_div, norm_pow]
      calc _ ≤ q ^ k / (1 / 2) := div_le_div₀ (by positivity)
            (pow_le_pow_left₀ (norm_nonneg _) hcu k) (by norm_num) (hden k)
        _ = 2 * q ^ k := by ring
  have hdiff_tsum : DifferentiableOn ℂ (fun z ↦ ∑' k : ℕ, g k z) (Metric.ball c ρ) :=
    fun z hz ↦ (hasDerivAt_tsum_of_isPreconnected hsum_bd Metric.isOpen_ball
      (convex_ball c ρ).isPreconnected hderiv hbound (Metric.mem_ball_self hρ) hsum_c
      hz).differentiableAt.differentiableWithinAt
  exact ((((differentiableOn_const 1).sub ((differentiableOn_const _).mul
    differentiableOn_id)).mul ((differentiableOn_const 1).add ((((differentiableOn_const 1).sub
    differentiableOn_id).inv h1z0).mul hdiff_tsum))).sub
    (differentiableOn_const 1)).analyticOnNhd Metric.isOpen_ball

private lemma ball_mem_of_normSq {z c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : Complex.normSq (z - c) < ρ ^ 2) : z ∈ Metric.ball c ρ := by
  rw [Metric.mem_ball, dist_eq_norm, Complex.norm_def]; exact (Real.sqrt_lt' hρ).mpr h

private lemma norm_le_of_normSq {c : ℂ} {M : ℝ} (hM : 0 ≤ M) (h : Complex.normSq c ≤ M ^ 2) :
    ‖c‖ ≤ M :=
  Complex.norm_def c ▸ Real.sqrt_le_iff.mpr ⟨hM, h⟩

private lemma le_norm_of_normSq {c : ℂ} {r₀ : ℝ} (h : r₀ ^ 2 ≤ Complex.normSq c) : r₀ ≤ ‖c‖ :=
  (Real.le_sqrt_of_sq_le h).trans_eq (Complex.norm_def c).symm

/-- Divergence of the binomial Euler series for `modifiedPartialZetaC` when $q_\alpha = 2/3$
($a = 1, s = 1, w = 1, F = 3, q = 1/2$). -/
theorem not_summable_modifiedPartialZetaC_qAlpha_two_thirds :
    ¬ Summable fun l : ℕ ↦ Ring.choose (-1 : ℂ) l * (2 / 3 : ℂ) ^ l *
      (QAnalogue.qInt (2 / 3 : ℂ) 3 / complexQBracket (2 / 3 : ℂ) 1) ^ l *
      modifiedEulerPolyC ((1 / 2 : ℂ) ^ 3) ((2 / 3 : ℂ) ^ 3) (1 ^ 3) l 0 := by
  intro hsum
  let r : ℂ := 8 / 27
  let a : ℕ → ℂ := fun l ↦ ∑ k ∈ Finset.range (l + 1),
    ((l.choose k : ℂ) * (-1 : ℂ) ^ k) / (r ^ k + 1)
  have hterm : ∀ l : ℕ, Ring.choose (-1 : ℂ) l * (2 / 3 : ℂ) ^ l *
      (QAnalogue.qInt (2 / 3 : ℂ) 3 / complexQBracket (2 / 3 : ℂ) 1) ^ l *
      modifiedEulerPolyC ((1 / 2 : ℂ) ^ 3) ((2 / 3 : ℂ) ^ 3) (1 ^ 3) l 0 =
      (9 / 8 : ℂ) * ((-2 : ℂ) ^ l * a l) := fun l ↦ by
    have hpt := modifiedPartialZetaC_term_eq (a := 1) (F := 3) (by omega) (by omega)
      (q_α := (2 / 3 : ℂ)) (by norm_num) (1 / 2) 1 1 l
    have hch : Ring.choose (-1 : ℂ) l = (-1 : ℂ) ^ l := by
      simp [Ring.choose_neg, show (1 : ℂ) + l - 1 = (l : ℂ) by ring, Ring.choose_natCast,
        Units.smul_def]
    rw [one_mul, Nat.cast_one] at hpt; rw [hpt, hch]
    have hpow : ((2 / 3 : ℂ) ^ 1 / (1 - (2 / 3 : ℂ) ^ 1)) ^ l = (2 : ℂ) ^ l := by norm_num
    have hpow2 : (-1 : ℂ) ^ l * (2 : ℂ) ^ l = (-2 : ℂ) ^ l := by rw [← mul_pow]; norm_num
    have hr3 : ∀ k : ℕ, (2 / 3 : ℂ) ^ (k * 3) + 1 = r ^ k + 1 := fun k ↦ by
      rw [mul_comm k 3, pow_mul]; norm_num [r]
    simp only [one_pow, mul_one]; simp_rw [hr3]
    rw [show 1 + (1 / 2 : ℂ) ^ 3 = 9 / 8 by norm_num, hpow]
    calc _ = (9 / 8 : ℂ) * ((-1 : ℂ) ^ l * (2 : ℂ) ^ l * a l) := by ring
      _ = _ := by rw [hpow2]
  have hsum2 : Summable fun l : ℕ ↦ (-2 : ℂ) ^ l * a l :=
    ((hsum.congr hterm).mul_left (8 / 9 : ℂ)).congr fun l ↦ by ring
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum2.tendsto_atTop_zero) 1 zero_lt_one
  let C : ℝ := 1 + ∑ l ∈ Finset.range N, ‖(-2 : ℂ) ^ l * a l‖
  have ha_le : ∀ l : ℕ, ‖a l‖ ≤ C / 2 ^ l := fun l ↦ by
    have hl : ‖(-2 : ℂ) ^ l * a l‖ ≤ C := by
      by_cases hln : N ≤ l
      · exact le_add_of_le_of_nonneg
          ((dist_zero_right ((-2 : ℂ) ^ l * a l) ▸ hN l hln).le)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      · exact le_add_of_nonneg_of_le zero_le_one
          (Finset.single_le_sum (f := fun j ↦ ‖(-2 : ℂ) ^ j * a j‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (not_le.mp hln)))
    rw [norm_mul, norm_pow, show ‖(-2 : ℂ)‖ = 2 by norm_num] at hl
    exact (le_div_iff₀' (by positivity)).mpr hl
  let U : Set ℂ := Metric.ball 0 (19 / 10)
  let G : ℂ → ℂ := fun z ↦ ∑' l : ℕ, a l * z ^ l
  let F₀ : ℂ → ℂ := fun z ↦ (1 - (19 / 27 : ℂ) * z) * G z
  have hF₀_ana : AnalyticOnNhd ℂ F₀ U := by
    have hbd : Summable fun l : ℕ ↦ (C * (20 / 19)) * (l : ℝ) * (19 / 20 : ℝ) ^ (l - 1) :=
      (summable_nat_add_iff 1).mp (((summable_pow_mul_geometric_of_norm_lt_one 1
        (r := (19 / 20 : ℝ)) (by norm_num)).add
        (summable_geometric_of_lt_one (r := (19 / 20 : ℝ)) (by norm_num) (by norm_num))).mul_left
        (C * (20 / 19)) |>.congr fun l ↦ by
        simp only [Nat.add_sub_cancel, pow_one, Nat.cast_add, Nat.cast_one]; ring)
    have hG_diff : DifferentiableOn ℂ G U := fun z hz ↦
      (hasDerivAt_tsum_of_isPreconnected (g' := fun l z ↦ a l * (l : ℂ) * z ^ (l - 1))
        hbd Metric.isOpen_ball (convex_ball 0 (19 / 10)).isPreconnected
        (fun l z _ ↦ ((hasDerivAt_pow l z).const_mul (a l)).congr_deriv (by ring))
        (fun l z hz ↦ by
          rcases l with _ | l
          · simp
          · have hzu : ‖z‖ ≤ 19 / 10 := by
              simpa [dist_zero_right] using (Metric.mem_ball.mp hz).le
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Nat.cast_succ,
              Nat.add_sub_cancel]
            calc ‖a (l + 1)‖ * (l + 1 : ℝ) * ‖z‖ ^ l
                ≤ (C / 2 ^ (l + 1)) * (l + 1 : ℝ) * (19 / 10 : ℝ) ^ l :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (ha_le (l + 1)) (by positivity))
                    (pow_le_pow_left₀ (norm_nonneg _) hzu l) (by positivity) (by positivity)
              _ = C * (1 / 2) * (l + 1 : ℝ) * (19 / 20 : ℝ) ^ l := by
                  have hpow : (19 / 10 : ℝ) ^ l / 2 ^ l = (19 / 20 : ℝ) ^ l := by
                    rw [← div_pow]; norm_num
                  rw [← hpow, pow_succ]; ring
              _ ≤ C * (20 / 19) * (l + 1 : ℝ) * (19 / 20 : ℝ) ^ l :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
                    (by positivity)) (by positivity))
        (Metric.mem_ball_self (by norm_num))
        (Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C) fun l ↦ by
          cases l with
          | zero => simpa using ha_le 0
          | succ l => simp only [zero_pow (Nat.succ_ne_zero l), mul_zero, norm_zero]
                      positivity) hz).differentiableAt.differentiableWithinAt
    exact (((differentiableOn_const 1).sub ((differentiableOn_const _).mul
      differentiableOn_id)).mul hG_diff).analyticOnNhd Metric.isOpen_ball
  let R : ℂ → ℂ := fun z ↦ (1 - z)⁻¹ * ∑' k : ℕ, (-(r ^ 2 * z / (1 - z))) ^ k / (r ^ k + 1)
  let H : ℂ → ℂ := fun z ↦ (1 - (19 / 27 : ℂ) * z) * (1 + R z) - 1
  have hFH_nhd : F₀ =ᶠ[𝓝 0] H := by
    refine Filter.EventuallyEq.filter_mono ?_
      (le_principal_iff.mpr (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)))
    rw [Filter.EventuallyEq, eventually_principal]
    intro z (hz : z ∈ Metric.ball (0 : ℂ) (1 / 4))
    have hzn : ‖z‖ < 1 / 4 := by simpa [dist_zero_right] using hz
    have hz1 : z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
      simpa only [Metric.mem_ball, dist_zero_right] using hzn.trans (by norm_num : (1 / 4 : ℝ) < 1)
    have h1z : 3 / 4 < ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z; rw [norm_one] at this; linarith
    have h1z0 : 1 - z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hden : ∀ k : ℕ, 1 / 2 ≤ ‖r ^ k + 1‖ := fun k ↦ by
      cases k with
      | zero => norm_num [r]
      | succ k =>
        have hk : ‖r ^ (k + 1)‖ ≤ 8 / 27 := by
          rw [norm_pow, show ‖r‖ = 8 / 27 by norm_num [r]]
          exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
        have htri := norm_sub_norm_le (1 : ℂ) (-(r ^ (k + 1)))
        rw [norm_one, sub_neg_eq_add, norm_neg, add_comm 1 (r ^ (k + 1))] at htri; linarith
    let D' : ℕ × ℕ → ℂ := fun p ↦
      ((p.1 + p.2).choose p.1 : ℂ) * ((-1 : ℂ) ^ p.1 / (r ^ p.1 + 1)) * z ^ (p.1 + p.2)
    let e : (Σ l : ℕ, Fin (l + 1)) ≃ ℕ × ℕ :=
      { toFun := fun p ↦ (p.2.1, p.1 - p.2.1)
        invFun := fun q ↦ ⟨q.1 + q.2, ⟨q.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
        left_inv := fun ⟨l, k⟩ ↦ by
          have h : k.1 + (l - k.1) = l := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp k.2)
          exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (· + 1) h)).mpr rfl)
        right_inv := fun ⟨k, j⟩ ↦ Prod.ext rfl (Nat.add_sub_cancel_left k j) }
    have hD_sig : Summable fun p : Σ l : ℕ, Fin (l + 1) ↦ D' (e p) := by
      refine Summable.of_norm ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
        ⟨fun _ ↦ Summable.of_finite, Summable.of_nonneg_of_le
          (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
          ((summable_geometric_of_lt_one (by norm_num)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 2)⟩)
      dsimp only [e]
      rw [tsum_fintype]
      change (∑ k : Fin (l + 1), ‖D' (k.1, l - k.1)‖) ≤ _
      rw [Fin.sum_univ_eq_sum_range (f := fun k ↦ ‖D' (k, l - k)‖) (l + 1)]
      calc _ ≤ ∑ k ∈ Finset.range (l + 1), (l.choose k : ℝ) * 2 * (1 / 4 : ℝ) ^ l := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            dsimp only [D']
            rw [Nat.add_sub_cancel' hkl, norm_mul, norm_mul, Complex.norm_natCast, norm_div,
              norm_pow, norm_neg, norm_one, one_pow, norm_pow]
            refine mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith [hden k])).mpr
              (by linarith [hden k, (Nat.cast_nonneg (α := ℝ) (l.choose k))]))
              (Nat.cast_nonneg _)) (pow_le_pow_left₀ (norm_nonneg _) hzn.le l) (by positivity)
              (by positivity)
        _ = 2 * (1 / 2 : ℝ) ^ l := by
            have hmul : (2 : ℝ) ^ l * (1 / 4 : ℝ) ^ l = (1 / 2 : ℝ) ^ l := by
              rw [← mul_pow]; norm_num
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
              Nat.cast_pow, Nat.cast_ofNat]
            calc ((2 : ℝ) ^ l * 2) * (1 / 4 : ℝ) ^ l = 2 * ((2 : ℝ) ^ l * (1 / 4 : ℝ) ^ l) := by
                  ring
              _ = 2 * (1 / 2 : ℝ) ^ l := by rw [hmul]
    have hD_sum : Summable D' := e.summable_iff.mp hD_sig
    have hG_sig : G z = ∑' k : ℕ, ∑' j : ℕ, D' (k, j) := by
      have h1 : G z = ∑' p : Σ l : ℕ, Fin (l + 1), D' (e p) := by
        rw [hD_sig.tsum_sigma' fun _ ↦ Summable.of_finite]
        refine tsum_congr fun l ↦ ?_
        dsimp only [e]
        rw [tsum_fintype]
        change a l * z ^ l = ∑ k : Fin (l + 1), D' (k.1, l - k.1)
        rw [Fin.sum_univ_eq_sum_range (f := fun k ↦ D' (k, l - k)) (l + 1)]
        dsimp only [a]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        dsimp only [D']
        rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
      rw [h1, e.tsum_eq D', hD_sum.tsum_prod' fun _ ↦
        hD_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2]
    have hD_k : ∀ k : ℕ, ∑' j : ℕ, D' (k, j) =
        (1 - z)⁻¹ * (-(z / (1 - z))) ^ k / (r ^ k + 1) := fun k ↦ by
      have hhs := (Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero k).hasSum hz1
      rw [zero_add] at hhs
      have hj : ∑' j : ℕ, D' (k, j) =
          ((-1 : ℂ) ^ k / (r ^ k + 1) * z ^ k) * (1 / (1 - z) ^ (k + 1)) := by
        rw [← hhs.tsum_eq, ← hhs.summable.tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        dsimp only [D']; simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
          pow_add]; ring
      have hrk0 : r ^ k + 1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [hden k])
      have hcancel : (1 - z)⁻¹ ^ k * (1 - z) ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ h1z0, one_pow]
      rw [hj, pow_succ', neg_eq_neg_one_mul (z / (1 - z)), mul_pow, div_pow]
      field_simp [h1z0, hrk0]; ring_nf
      rw [mul_assoc _ ((1 - z)⁻¹ ^ k), hcancel, mul_one]
    have hu : ‖-(z / (1 - z))‖ < 1 / 3 := by
      rw [norm_neg, norm_div, div_lt_iff₀ (by linarith)]; linarith
    have hru : ‖-(r * z / (1 - z))‖ < 1 / 3 := by
      rw [norm_neg, norm_div, norm_mul, show ‖r‖ = 8 / 27 by norm_num [r],
        div_lt_iff₀ (by linarith)]; linarith
    have hr2u : ‖-(r ^ 2 * z / (1 - z))‖ < 1 / 3 := by
      rw [norm_neg, norm_div, norm_mul, norm_pow, show ‖r‖ = 8 / 27 by norm_num [r],
        div_lt_iff₀ (by linarith)]; linarith
    have hs1 : Summable fun k : ℕ ↦ (-(z / (1 - z))) ^ k :=
      summable_geometric_of_norm_lt_one (hu.trans (by norm_num))
    have hs2 : Summable fun k : ℕ ↦ -((-(r * z / (1 - z))) ^ k) :=
      (summable_geometric_of_norm_lt_one (hru.trans (by norm_num))).neg
    have hs3 : Summable fun k : ℕ ↦ (-(r ^ 2 * z / (1 - z))) ^ k / (r ^ k + 1) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _)
        (hr2u.trans (by norm_num))).mul_left 2) fun k ↦ by
        rw [norm_div, norm_pow, mul_comm 2]
        exact (div_le_iff₀ (by linarith [hden k])).mpr (by
          have hnn := pow_nonneg (norm_nonneg (-(r ^ 2 * z / (1 - z)))) k
          nlinarith [hden k])
    have hsplit_k : ∀ k : ℕ, (-(z / (1 - z))) ^ k / (r ^ k + 1) =
        (-(z / (1 - z))) ^ k + (-((-(r * z / (1 - z))) ^ k)) +
          (-(r ^ 2 * z / (1 - z))) ^ k / (r ^ k + 1) := fun k ↦ by
      have h0 : r ^ k + 1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [hden k])
      rw [show -(r * z / (1 - z)) = r * (-(z / (1 - z))) by ring,
        show -(r ^ 2 * z / (1 - z)) = r ^ 2 * (-(z / (1 - z))) by ring, mul_pow, mul_pow,
        ← pow_mul, pow_mul r 2 k]
      field_simp [h0]; ring
    have hsum1 : ∑' k : ℕ, (-(z / (1 - z))) ^ k = 1 - z := by
      rw [tsum_geometric_of_norm_lt_one (hu.trans (by norm_num))]; field_simp [h1z0]; ring
    have h19 : 1 - (19 / 27 : ℂ) * z ≠ 0 := by
      have htri := norm_sub_norm_le (1 : ℂ) ((19 / 27 : ℂ) * z)
      rw [norm_one, norm_mul, show ‖(19 / 27 : ℂ)‖ = 19 / 27 by norm_num] at htri
      exact norm_ne_zero_iff.mp (by linarith)
    have hsum2 :
        ∑' k : ℕ, -((-(r * z / (1 - z))) ^ k) = -((1 - z) / (1 - (19 / 27 : ℂ) * z)) := by
      rw [tsum_neg, tsum_geometric_of_norm_lt_one (hru.trans (by norm_num)),
        show (1 : ℂ) - -(r * z / (1 - z)) = (1 - (19 / 27 : ℂ) * z) / (1 - z) by
          dsimp only [r]; field_simp [h1z0]; ring,
        inv_div]
    have hG_sum : G z = (1 - z)⁻¹ * ((1 - z) - (1 - z) / (1 - (19 / 27 : ℂ) * z) +
        ∑' k : ℕ, (-(r ^ 2 * z / (1 - z))) ^ k / (r ^ k + 1)) := by
      rw [hG_sig]
      simp_rw [hD_k, mul_div_assoc, tsum_mul_left, hsplit_k]
      rw [(hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, hsum1, hsum2]
      ring
    rw [show F₀ z = (1 - (19 / 27 : ℂ) * z) * G z from rfl, hG_sum]
    dsimp only [H, R]
    set v : ℂ := 1 - (19 / 27 : ℂ) * z
    set u : ℂ := 1 - z
    set S : ℂ := ∑' k : ℕ, (-(r ^ 2 * z / (1 - z))) ^ k / (r ^ k + 1)
    change v * (u⁻¹ * (u - u / v + S)) = v * (1 + u⁻¹ * S) - 1
    field_simp [h1z0, h19]; ring
  let B₁ := Metric.ball (0 : ℂ) (4 / 5)
  let c₂ : ℂ := 1 + 3 / 4 * Complex.I
  let B₂ := Metric.ball c₂ (1 / 2)
  let c₃ : ℂ := 3 / 2 + 1 / 3 * Complex.I
  let B₃ := Metric.ball c₃ (3 / 10)
  let c₄ : ℂ := 27 / 19
  let B₄ := Metric.ball c₄ (1 / 6)
  have hH₁ : AnalyticOnNhd ℂ H B₁ := analyticOnNhd_counterex_H 0 (M := 4 / 5) (r₀ := 1 / 5)
    (by norm_num) (by norm_num) (by simp) (by simp; norm_num) (by norm_num)
  have hH₂ : AnalyticOnNhd ℂ H B₂ := analyticOnNhd_counterex_H c₂ (M := 7 / 4) (r₀ := 1 / 4)
    (by norm_num) (by norm_num)
    (norm_le_of_normSq (by norm_num) (by simp [c₂, Complex.normSq_apply]; norm_num))
    (le_norm_of_normSq (by simp [c₂, Complex.normSq_apply]; norm_num)) (by norm_num)
  have hH₃ : AnalyticOnNhd ℂ H B₃ := analyticOnNhd_counterex_H c₃ (M := 2) (r₀ := 1 / 5)
    (by norm_num) (by norm_num)
    (norm_le_of_normSq (by norm_num) (by simp [c₃, Complex.normSq_apply]; norm_num))
    (le_norm_of_normSq (by simp [c₃, Complex.normSq_apply]; norm_num)) (by norm_num)
  have hH₄ : AnalyticOnNhd ℂ H B₄ := analyticOnNhd_counterex_H c₄ (M := 2) (r₀ := 1 / 4)
    (by norm_num) (by norm_num)
    (by rw [show c₄ = ((27 / 19 : ℝ) : ℂ) by dsimp only [c₄]; norm_num, Complex.norm_real]
        norm_num)
    (by rw [show 1 - c₄ = ((-8 / 19 : ℝ) : ℂ) by dsimp only [c₄]; norm_num, Complex.norm_real]
        norm_num)
    (by norm_num)
  let z₁ : ℂ := 13 / 20 + 2 / 5 * Complex.I
  let z₂ : ℂ := 13 / 10 + 1 / 2 * Complex.I
  let z₃ : ℂ := 7 / 5 + 1 / 10 * Complex.I
  have hz₁₁ : z₁ ∈ B₁ := ball_mem_of_normSq (by norm_num)
    (by simp [z₁, Complex.normSq_apply]; norm_num)
  have hz₁₂ : z₁ ∈ B₂ := ball_mem_of_normSq (by norm_num)
    (by simp [z₁, c₂, Complex.normSq_apply]; norm_num)
  have hz₂₂ : z₂ ∈ B₂ := ball_mem_of_normSq (by norm_num)
    (by simp [z₂, c₂, Complex.normSq_apply]; norm_num)
  have hz₂₃ : z₂ ∈ B₃ := ball_mem_of_normSq (by norm_num)
    (by simp [z₂, c₃, Complex.normSq_apply]; norm_num)
  have hz₃₃ : z₃ ∈ B₃ := ball_mem_of_normSq (by norm_num)
    (by simp [z₃, c₃, Complex.normSq_apply]; norm_num)
  have hz₃₄ : z₃ ∈ B₄ := ball_mem_of_normSq (by norm_num)
    (by simp [z₃, c₄, Complex.normSq_apply]; norm_num)
  have hB₁_sub : B₁ ⊆ U := Metric.ball_subset_ball (by norm_num)
  have hB₂_sub : B₂ ⊆ U := fun z hz ↦ Metric.mem_ball.mpr (by
    have hlt := (norm_add_le (z - c₂) c₂).trans_lt (add_lt_add_of_lt_of_le
      (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
      (norm_le_of_normSq (M := 5 / 4) (by norm_num)
        (by simp [c₂, Complex.normSq_apply]; norm_num)))
    rw [sub_add_cancel] at hlt
    simpa only [dist_zero_right] using hlt.trans (by norm_num))
  have hB₃_sub : B₃ ⊆ U := fun z hz ↦ Metric.mem_ball.mpr (by
    have hlt := (norm_add_le (z - c₃) c₃).trans_lt (add_lt_add_of_lt_of_le
      (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
      (norm_le_of_normSq (M := 31 / 20) (by norm_num)
        (by simp [c₃, Complex.normSq_apply]; norm_num)))
    rw [sub_add_cancel] at hlt
    simpa only [dist_zero_right] using hlt.trans (by norm_num))
  have hB₄_sub : B₄ ⊆ U := fun z hz ↦ Metric.mem_ball.mpr (by
    have hlt := (norm_add_le (z - c₄) c₄).trans_lt (add_lt_add_of_lt_of_le
      (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
      (show ‖c₄‖ ≤ (27 / 19 : ℝ) by
        rw [show c₄ = ((27 / 19 : ℝ) : ℂ) by dsimp only [c₄]; norm_num, Complex.norm_real]
        norm_num))
    rw [sub_add_cancel] at hlt
    simpa only [dist_zero_right] using hlt.trans (by norm_num))
  have heq₁ : EqOn F₀ H B₁ := (hF₀_ana.mono hB₁_sub).eqOn_of_preconnected_of_eventuallyEq hH₁
    (convex_ball _ _).isPreconnected (Metric.mem_ball_self (by norm_num)) hFH_nhd
  have heq₂ : EqOn F₀ H B₂ := (hF₀_ana.mono hB₂_sub).eqOn_of_preconnected_of_eventuallyEq hH₂
    (convex_ball _ _).isPreconnected hz₁₂
    (heq₁.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz₁₁))
  have heq₃ : EqOn F₀ H B₃ := (hF₀_ana.mono hB₃_sub).eqOn_of_preconnected_of_eventuallyEq hH₃
    (convex_ball _ _).isPreconnected hz₂₃
    (heq₂.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz₂₂))
  have heq₄ : EqOn F₀ H B₄ := (hF₀_ana.mono hB₄_sub).eqOn_of_preconnected_of_eventuallyEq hH₄
    (convex_ball _ _).isPreconnected hz₃₄
    (heq₃.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz₃₃))
  have hval := heq₄ (Metric.mem_ball_self (by norm_num))
  have hF0 : F₀ c₄ = 0 := by dsimp only [F₀, c₄]; ring
  have hH0 : H c₄ = -1 := by dsimp only [H, c₄]; ring
  rw [hF0, hH0] at hval; norm_num at hval

end ComplexErrataAndCounterexamples

end Papers.arxiv_1201_5490
