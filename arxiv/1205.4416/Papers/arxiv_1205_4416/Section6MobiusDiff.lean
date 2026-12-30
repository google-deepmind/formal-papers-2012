/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.Section6MajorArcs
public import Papers.arxiv_1205_4416.Section6NoncopTwoAdic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 Möbius Difference (`thm:cMNtoMNU`) and Major-Arc Negative-Tail Bound

Completes Section 6 for the Gaussian-windowed product ensemble `spinProdEnsemble R₁ R₂`:
- `hatFuncFT_int_sum_le`: uniform `K₀`-independent discrete Fejér sum bound
  `∑ n ∈ S, h * hatFuncFT (h * (k - n)) ≤ 10` for all `0 < h ≤ 1`, `k : ℤ`, and `S : Finset ℕ`.
- `section6_majorArc_cop_neg_L1_le`: `K₀`-independent `ℓ¹` bound on the negative-tail part of the
  three parity-class truncated singular series weighted by `gaussProdArchWeight`.
- `section6_majorArc_cop_sub_main_L1_le` (Theorem `thm:cMNtoMNU`): `ℓ¹` bound on
  `∑ n ∈ S, ‖M_N^U(n) - M_N^{cop}(n)‖` combining `section6_per_xy_equidist`,
  `noncoprime_localDensity_sum_norm_le`, `hatFuncFT_int_sum_le`, and the 2D Gaussian Möbius tail
  bound `X² / U + U`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory Real ArithmeticFunction

/-! ### 1. Uniform Discrete Fejér Sum Bound (`K₀`-Independent) -/

private lemma hatFuncFT_le_inv_sq {t : ℝ} (ht : t ≠ 0) :
    hatFuncFT t ≤ 1 / t ^ 2 := by
  unfold hatFuncFT
  simp only [ht, ↓reduceIte]
  have hpi_gt : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hsin : |Real.sin (Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
  have hsq : Real.sin (Real.pi * t) ^ 2 ≤ 1 := by
    have := mul_le_mul hsin hsin (abs_nonneg _) zero_le_one
    simpa [sq, abs_mul_abs_self] using this
  have hden : t ^ 2 ≤ (Real.pi * t) ^ 2 := by
    rw [mul_pow]
    have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    nlinarith [sq_nonneg t]
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  calc (Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2
      = Real.sin (Real.pi * t) ^ 2 / (Real.pi * t) ^ 2 := div_pow _ _ 2
    _ ≤ 1 / (Real.pi * t) ^ 2 := div_le_div_of_nonneg_right hsq (by positivity)
    _ ≤ 1 / t ^ 2 := div_le_div_of_nonneg_left zero_le_one ht2_pos hden

private lemma inv_sq_tail_sum_le (M R : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc M (M + R), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / (M : ℝ) := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + 1 by omega)
    have hdiff : (1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
        1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
      have hm1_eq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hm1_eq]; field_simp; ring
    rw [hdiff, mul_one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      have : m + 1 ≤ 2 * m := by omega
      exact_mod_cast this
    nlinarith
  have htele : ∀ r : ℕ,
      ∑ m ∈ Finset.Icc M (M + r), ((1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
        1 / (M : ℝ) - 1 / ((M + r + 1 : ℕ) : ℝ) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hIcc : Finset.Icc M (M + (r + 1)) = insert (M + r + 1) (Finset.Icc M (M + r)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + r + 1 ∉ Finset.Icc M (M + r) := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      have heq : M + (r + 1) + 1 = M + r + 1 + 1 := by omega
      rw [heq]; ring
  calc ∑ m ∈ Finset.Icc M (M + R), (1 : ℝ) / (m : ℝ) ^ 2
      ≤ ∑ m ∈ Finset.Icc M (M + R), 2 * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun m hm ↦ hstep m (le_trans hM (Finset.mem_Icc.mp hm).1)
    _ = 2 * ∑ m ∈ Finset.Icc M (M + R), (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * (1 / (M : ℝ) - 1 / ((M + R + 1 : ℕ) : ℝ)) := by rw [htele R]
    _ ≤ 2 * (1 / (M : ℝ)) := by
        have : (0 : ℝ) ≤ 1 / ((M + R + 1 : ℕ) : ℝ) := by positivity
        linarith
    _ = 2 / (M : ℝ) := by ring

/-- **Uniform `K₀`-Independent Discrete Fejér Sum Bound**: for any `0 < h ≤ 1`, any center `k : ℤ`,
and any finite set `S : Finset ℕ`,
`∑ n ∈ S, h * hatFuncFT (h * ((k - n : ℤ) : ℝ)) ≤ 10`. -/
theorem hatFuncFT_int_sum_le {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 1)
    (k : ℤ) (S : Finset ℕ) :
    ∑ n ∈ S, h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ)) ≤ 10 := by
  let M : ℕ := Nat.floor (1 / h) + 1
  have hM_pos : 1 ≤ M := by omega
  have hM_gt : 1 / h < (M : ℝ) := by
    dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (1 / h)
  have hM_le : (M : ℝ) ≤ 1 / h + 1 := by
    dsimp only [M]; push_cast
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / h)
    linarith
  let S_near : Finset ℕ := S.filter (fun n : ℕ ↦ Int.natAbs (k - (n : ℤ)) < M)
  let S_far : Finset ℕ := S.filter (fun n : ℕ ↦ M ≤ Int.natAbs (k - (n : ℤ)))
  have hsplit : ∑ n ∈ S, h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ)) =
      (∑ n ∈ S_near, h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ))) +
      (∑ n ∈ S_far, h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ))) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n : ℕ ↦ Int.natAbs (k - (n : ℤ)) < M)]
    congr 1
    refine Finset.sum_congr (by ext n; simp [S_far, not_lt]) fun _ _ ↦ rfl
  rw [hsplit]
  -- Near part: |S_near| ≤ 2 * M, each term ≤ h, so ≤ 2 * h * M ≤ 2 + 2 * h ≤ 4
  have hnear_card : S_near.card ≤ 2 * M := by
    let f : ℕ → ℤ := fun n ↦ (n : ℤ) - k
    have hinj : Set.InjOn f (S_near : Set ℕ) := by
      intro a _ b _ hab; dsimp only [f] at hab; omega
    have hsub : S_near.image f ⊆ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨n, hn, rfl⟩ := hz
      have hlt : Int.natAbs (k - (n : ℤ)) < M := (Finset.mem_filter.mp hn).2
      rw [Finset.mem_Icc]
      dsimp only [f]
      omega
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Int.card_Icc] at hc1
    omega
  have hnear : ∑ n ∈ S_near, h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ)) ≤ 4 := by
    calc ∑ n ∈ S_near, h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ))
        ≤ ∑ _n ∈ S_near, h :=
          Finset.sum_le_sum fun n _ ↦ by
            have h1 := hatFuncFT_le_one (h * ((k - (n : ℤ) : ℤ) : ℝ))
            nlinarith
      _ = (S_near.card : ℝ) * h := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (M : ℝ)) * h := by
          have : (S_near.card : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hnear_card
          exact mul_le_mul_of_nonneg_right this hh_pos.le
      _ ≤ (2 * (1 / h + 1)) * h := by nlinarith
      _ = 2 + 2 * h := by field_simp
      _ ≤ 4 := by linarith
  -- Far part: split into S_pos (n ≥ k) and S_neg (n < k), each injecting into Icc M (M + R)
  let R : ℕ := S_far.sup (fun n ↦ Int.natAbs (k - (n : ℤ)))
  let S_pos : Finset ℕ := S_far.filter (fun n : ℕ ↦ k ≤ (n : ℤ))
  let S_neg : Finset ℕ := S_far.filter (fun n : ℕ ↦ (n : ℤ) < k)
  have hfar_split : ∑ n ∈ S_far, h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ)) =
      (∑ n ∈ S_pos, h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ))) +
      (∑ n ∈ S_neg, h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ))) := by
    rw [← Finset.sum_filter_add_sum_filter_not S_far (fun n ↦ k ≤ (n : ℤ))]
    congr 1
    refine Finset.sum_congr (by ext n; simp [S_neg]) fun _ _ ↦ rfl
  have hterm_far : ∀ n ∈ S_far,
      h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ)) ≤
        (1 / h) * (1 / (Int.natAbs (k - (n : ℤ)) : ℝ) ^ 2) := by
    intro n hn
    have hm_ge : M ≤ Int.natAbs (k - (n : ℤ)) := (Finset.mem_filter.mp hn).2
    have hm_pos : (0 : ℝ) < (Int.natAbs (k - (n : ℤ)) : ℝ) := by
      exact_mod_cast (show 0 < Int.natAbs (k - (n : ℤ)) by omega)
    have hkn_ne : h * ((k - (n : ℤ) : ℤ) : ℝ) ≠ 0 := by
      apply mul_ne_zero hh_pos.ne'
      have : k - (n : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    have habs_sq : ((k - (n : ℤ) : ℤ) : ℝ) ^ 2 = (Int.natAbs (k - (n : ℤ)) : ℝ) ^ 2 := by
      have h1 := congrArg (fun z : ℤ ↦ (z : ℝ)) (Int.natAbs_sq (k - (n : ℤ))).symm
      simpa only [Int.cast_pow, Int.cast_natCast] using h1
    calc h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ))
        ≤ h * (1 / (h * ((k - (n : ℤ) : ℤ) : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (hatFuncFT_le_inv_sq hkn_ne) hh_pos.le
      _ = (1 / h) * (1 / (Int.natAbs (k - (n : ℤ)) : ℝ) ^ 2) := by
          rw [mul_pow, habs_sq]; field_simp
  have hbranch : ∀ (T : Finset ℕ), T ⊆ S_far →
      Set.InjOn (fun n : ℕ ↦ Int.natAbs (k - (n : ℤ))) (T : Set ℕ) →
      ∑ n ∈ T, h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ)) ≤ 2 := by
    intro T hTsub hTinj
    have h1 : ∑ n ∈ T, h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ)) ≤
        (1 / h) * ∑ n ∈ T, (1 : ℝ) / (Int.natAbs (k - (n : ℤ)) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n hn ↦ hterm_far n (hTsub hn)
    have h2 : ∑ n ∈ T, (1 : ℝ) / (Int.natAbs (k - (n : ℤ)) : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Icc M (M + R), (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [← Finset.sum_image (f := fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2) hTinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨n, hn, rfl⟩ := hm
      rw [Finset.mem_Icc]
      have hnF := hTsub hn
      exact ⟨(Finset.mem_filter.mp hnF).2,
        le_trans (Finset.le_sup (f := fun n : ℕ ↦ Int.natAbs (k - (n : ℤ))) hnF)
          (Nat.le_add_left R M)⟩
    have h3 := inv_sq_tail_sum_le M R hM_pos
    have hM_inv : 1 / (M : ℝ) ≤ h := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
      have h1' : 1 < h * (M : ℝ) := by
        have := mul_lt_mul_of_pos_left hM_gt hh_pos
        rwa [mul_one_div_cancel hh_pos.ne'] at this
      linarith
    calc ∑ n ∈ T, h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ))
        ≤ (1 / h) * (2 / (M : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
      _ = 2 * (1 / h) * (1 / (M : ℝ)) := by ring
      _ ≤ 2 * (1 / h) * h := mul_le_mul_of_nonneg_left hM_inv (by positivity)
      _ = 2 := by field_simp
  have hpos_le : ∑ n ∈ S_pos, h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ)) ≤ 2 := by
    refine hbranch S_pos (Finset.filter_subset _ _) fun a ha b hb hab ↦ ?_
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    dsimp only at hab
    omega
  have hneg_le : ∑ n ∈ S_neg, h * hatFuncFT (h * ((k - (n : ℤ) : ℤ) : ℝ)) ≤ 2 := by
    refine hbranch S_neg (Finset.filter_subset _ _) fun a ha b hb hab ↦ ?_
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    dsimp only at hab
    omega
  linarith

/-! ### 2. `K₀`-Independent `ℓ¹` Bound on the Negative Tail of `gaussProdArchWeight` -/

private lemma summable_gauss2D_real {c : ℝ} (hc : 0 < c) :
    Summable (fun xy : ℤ × ℤ ↦ Real.exp (-c * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) := by
  have h1 : Summable (fun m : ℤ ↦ Real.exp (-c * (m : ℝ) ^ 2)) := summable_exp_neg_sq hc
  have hmul : (fun xy : ℤ × ℤ ↦ Real.exp (-c * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) =
      fun xy ↦ Real.exp (-c * (xy.1 : ℝ) ^ 2) * Real.exp (-c * (xy.2 : ℝ) ^ 2) := by
    ext xy; rw [← Real.exp_add]; congr 1; ring
  rw [hmul]
  exact h1.mul_of_nonneg h1 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)

private lemma gauss2D_tsum_le {X : ℝ} (hX : 1 ≤ X) :
    ∑' xy : ℤ × ℤ, Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) ≤
      16 * X ^ 2 := by
  have hX_pos : 0 < X := by linarith
  set c : ℝ := Real.pi / X ^ 2
  have hc : 0 < c := by positivity
  have h1 : Summable (fun m : ℤ ↦ Real.exp (-c * (m : ℝ) ^ 2)) := summable_exp_neg_sq hc
  have h1d : ∑' m : ℤ, Real.exp (-c * (m : ℝ) ^ 2) ≤ 2 * X := by
    have hb := tsum_exp_neg_sq_le hc
    have hsq : Real.sqrt (Real.pi / c) = X := by
      have hval : Real.pi / c = X ^ 2 := by dsimp only [c]; field_simp
      rw [hval, Real.sqrt_sq hX_pos.le]
    rw [hsq] at hb
    linarith
  have hmul : (fun xy : ℤ × ℤ ↦ Real.exp (-c * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) =
      fun xy ↦ Real.exp (-c * (xy.1 : ℝ) ^ 2) * Real.exp (-c * (xy.2 : ℝ) ^ 2) := by
    ext xy; rw [← Real.exp_add]; congr 1; ring
  rw [show (fun xy : ℤ × ℤ ↦ Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) =
      (fun xy : ℤ × ℤ ↦ Real.exp (-c * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) from rfl,
    hmul, ← tsum_mul_tsum_of_summable_norm h1.norm h1.norm]
  have hnn : 0 ≤ ∑' m : ℤ, Real.exp (-c * (m : ℝ) ^ 2) := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  nlinarith

/-- `K₀`-independent `ℓ¹` bound on `∑ n ∈ S, gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i n`:
for `1 ≤ X`, `0 < K₀ ≤ N`, `∑ n ∈ S, gaussProdArchWeight ... ≤ 160 * X^2 * |B(R₁)| * |B(R₂)|`. -/
theorem gaussProdArchWeight_L1_le (v₀ : Fin 4 → ℤ) {cCurv R₁ R₂ X N K₀ : ℝ}
    (hX : 1 ≤ X) (hN : 0 < N) (hK₀ : 0 < K₀) (hK₀_le : K₀ ≤ N)
    (i : Fin 4) (S : Finset ℕ) :
    ∑ n ∈ S, gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i (n : ℤ) ≤
      160 * X ^ 2 * ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) := by
  have hX_pos : 0 < X := by linarith
  have hc0_pos : 0 < Real.pi / X ^ 2 := by positivity
  have hh_pos : 0 < K₀ / N := div_pos hK₀ hN
  have hh_le : K₀ / N ≤ 1 := (div_le_one hN).mpr hK₀_le
  -- Swap ∑ n ∈ S with ∑ p ∈ spinProdEnsemble R₁ R₂ and ∑' xy : ℤ × ℤ
  have hswap : ∑ n ∈ S, gaussProdArchWeight v₀ cCurv R₁ R₂ X N K₀ i (n : ℤ) =
      ∑ p ∈ spinProdEnsemble R₁ R₂,
        gaussProdWeight v₀ cCurv R₁ R₂ p *
          ∑' xy : ℤ × ℤ,
            if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
              Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
                ∑ n ∈ S, (K₀ / N) * hatFuncFT (K₀ / N *
                  ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ))
            else 0 := by
    unfold gaussProdArchWeight
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    have hsum_xy : ∀ n ∈ S, Summable (fun xy : ℤ × ℤ ↦
        if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
          Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
            (K₀ / N) * hatFuncFT (K₀ / N *
              ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ))
        else 0) := by
      intro n _
      refine Summable.of_nonneg_of_le (fun xy ↦ ?_) (fun xy ↦ ?_)
        ((summable_gauss2D_real hc0_pos).mul_right (K₀ / N))
      · split_ifs
        · exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) hh_pos.le) (hatFuncFT_nonneg _)
        · exact le_rfl
      · split_ifs
        · have h1 := hatFuncFT_le_one (K₀ / N *
            ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
              (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ))
          have h2 : 0 ≤ Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
              (K₀ / N) := by positivity
          nlinarith
        · positivity
    rw [← Summable.tsum_finsetSum hsum_xy]
    refine tsum_congr fun xy ↦ ?_
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    · simp
  rw [hswap]
  have hgauss_le : ∑' xy : ℤ × ℤ,
      Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) ≤ 16 * X ^ 2 :=
    gauss2D_tsum_le hX
  calc ∑ p ∈ spinProdEnsemble R₁ R₂,
        gaussProdWeight v₀ cCurv R₁ R₂ p *
          ∑' xy : ℤ × ℤ,
            (if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
              Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
                ∑ n ∈ S, (K₀ / N) * hatFuncFT (K₀ / N *
                  ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ))
            else 0)
      ≤ ∑ _p ∈ spinProdEnsemble R₁ R₂, 1 * (10 * (16 * X ^ 2)) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hw_le : gaussProdWeight v₀ cCurv R₁ R₂ p ≤ 1 := sectorRamp_le_one _ _ _
        have hw_nn : 0 ≤ gaussProdWeight v₀ cCurv R₁ R₂ p := sectorRamp_nonneg _ _ _
        have htsum_le : (∑' xy : ℤ × ℤ,
            if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
              Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
                ∑ n ∈ S, (K₀ / N) * hatFuncFT (K₀ / N *
                  ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ))
            else 0) ≤ 10 * (16 * X ^ 2) := by
          have h1 : (∑' xy : ℤ × ℤ,
              if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
                Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
                  ∑ n ∈ S, (K₀ / N) * hatFuncFT (K₀ / N *
                    ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                      (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ))
              else 0) ≤
              ∑' xy : ℤ × ℤ,
                Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) * 10 := by
            refine Summable.tsum_le_tsum (fun xy ↦ ?_) ?_
              ((summable_gauss2D_real hc0_pos).mul_right 10)
            · split_ifs
              · exact mul_le_mul_of_nonneg_left
                  (hatFuncFT_int_sum_le hh_pos hh_le _ S) (Real.exp_nonneg _)
              · positivity
            · refine Summable.of_nonneg_of_le (fun xy ↦ ?_) (fun xy ↦ ?_)
                ((summable_gauss2D_real hc0_pos).mul_right 10)
              · split_ifs
                · exact mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦
                    mul_nonneg hh_pos.le (hatFuncFT_nonneg _))
                · exact le_rfl
              · split_ifs
                · exact mul_le_mul_of_nonneg_left
                    (hatFuncFT_int_sum_le hh_pos hh_le _ S) (Real.exp_nonneg _)
                · positivity
          rw [tsum_mul_right] at h1
          linarith
        have htsum_nn : 0 ≤ ∑' xy : ℤ × ℤ,
            if Int.gcd xy.1 xy.2 = 1 ∧ parityCoord xy.1 xy.2 = i then
              Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
                ∑ n ∈ S, (K₀ / N) * hatFuncFT (K₀ / N *
                  ((parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) xy.1 xy.2 -
                    (spinProdMat R₁ R₂ p *ᵥ v₀) 0 - (n : ℤ) : ℤ) : ℝ))
            else 0 := tsum_nonneg fun xy ↦ by
          split_ifs
          · exact mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦
              mul_nonneg hh_pos.le (hatFuncFT_nonneg _))
          · exact le_rfl
        exact mul_le_mul hw_le htsum_le htsum_nn zero_le_one
    _ = 160 * X ^ 2 * ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        unfold spinProdEnsemble
        rw [Finset.card_product, Finset.card_attach, Finset.card_attach]
        push_cast; ring

/-! ### 3. 2D Gaussian Möbius Tail Bound (`X² / U + U`) -/

/-- Möbius truncation discrepancy coefficient at level `U` for `xy : ℤ × ℤ`:
`∑_{1 ≤ d ≤ U, d ∣ xy} μ(d) - 1_{gcd(x, y) = 1}`. -/
@[expose] def mobiusTailCoeff (U : ℕ) (xy : ℤ × ℤ) : ℤ :=
  (∑ d ∈ (Finset.Icc (1 : ℕ) U).filter (fun d : ℕ ↦ (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2),
      ArithmeticFunction.moebius d) -
    if Int.gcd xy.1 xy.2 = 1 then 1 else 0

private lemma mobiusTailCoeff_zero (U : ℕ) :
    |(mobiusTailCoeff U (0, 0) : ℝ)| ≤ (U : ℝ) := by
  have h1 : mobiusTailCoeff U (0, 0) =
      ∑ d ∈ Finset.Icc (1 : ℕ) U, ArithmeticFunction.moebius d := by
    unfold mobiusTailCoeff
    have hfilt : (Finset.Icc (1 : ℕ) U).filter
          (fun d : ℕ ↦ (d : ℤ) ∣ (0 : ℤ) ∧ (d : ℤ) ∣ (0 : ℤ)) =
        Finset.Icc (1 : ℕ) U := Finset.filter_true_of_mem fun _ _ ↦ ⟨dvd_zero _, dvd_zero _⟩
    rw [hfilt]
    simp
  rw [h1]
  push_cast
  calc |∑ d ∈ Finset.Icc (1 : ℕ) U, (ArithmeticFunction.moebius d : ℝ)|
      ≤ ∑ d ∈ Finset.Icc (1 : ℕ) U, |(ArithmeticFunction.moebius d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc (1 : ℕ) U, (1 : ℝ) := Finset.sum_le_sum fun d _ ↦ by
        have hm' : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := by
          by_cases hs : Squarefree d
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
        exact_mod_cast hm'
    _ = (U : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; push_cast; ring

private lemma mobiusTailCoeff_ne_zero_abs_le (U : ℕ) {xy : ℤ × ℤ} (hxy : xy ≠ (0, 0)) :
    |(mobiusTailCoeff U xy : ℝ)| ≤
      ∑ _d ∈ (Nat.divisors (Int.gcd xy.1 xy.2)).filter (fun d ↦ U < d), (1 : ℝ) := by
  let g : ℕ := Int.gcd xy.1 xy.2
  have hg_pos : 1 ≤ g := by
    have hne : g ≠ 0 := by
      intro h0
      have hx0 : xy.1 = 0 := Int.gcd_eq_zero_iff.mp h0 |>.1
      have hy0 : xy.2 = 0 := Int.gcd_eq_zero_iff.mp h0 |>.2
      exact hxy (Prod.ext hx0 hy0)
    omega
  have hfilt_eq : (Finset.Icc (1 : ℕ) U).filter (fun d : ℕ ↦ (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2) =
      (Nat.divisors g).filter (fun d ↦ d ≤ U) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, hdU⟩, hdx, hdy⟩
      exact ⟨⟨Int.dvd_gcd hdx hdy, by omega⟩, hdU⟩
    · rintro ⟨⟨hdg, _⟩, hdU⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdg (by omega)
      have hdgZ : (d : ℤ) ∣ (g : ℤ) := Int.natCast_dvd_natCast.mpr hdg
      exact ⟨⟨hd1, hdU⟩, hdgZ.trans (Int.gcd_dvd_left xy.1 xy.2),
        hdgZ.trans (Int.gcd_dvd_right xy.1 xy.2)⟩
  have hmob_full : ∑ d ∈ Nat.divisors g, ArithmeticFunction.moebius d =
      if g = 1 then 1 else 0 := by
    have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) g =
        (1 : ArithmeticFunction ℤ) g := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
    exact h1
  have hsplit : ∑ d ∈ Nat.divisors g, ArithmeticFunction.moebius d =
      (∑ d ∈ (Nat.divisors g).filter (fun d ↦ d ≤ U), ArithmeticFunction.moebius d) +
      (∑ d ∈ (Nat.divisors g).filter (fun d ↦ U < d), ArithmeticFunction.moebius d) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Nat.divisors g) (fun d ↦ d ≤ U)]
    congr 1
    refine Finset.sum_congr (by ext d; simp [not_le]) fun _ _ ↦ rfl
  have hcoeff : mobiusTailCoeff U xy =
      - ∑ d ∈ (Nat.divisors g).filter (fun d ↦ U < d), ArithmeticFunction.moebius d := by
    unfold mobiusTailCoeff
    rw [hfilt_eq]
    change (∑ d ∈ (Nat.divisors g).filter (fun d ↦ d ≤ U), ArithmeticFunction.moebius d) -
      (if g = 1 then 1 else 0) = _
    linarith
  rw [hcoeff, Int.cast_neg, abs_neg]
  push_cast
  calc |∑ d ∈ (Nat.divisors g).filter (fun d ↦ U < d), (ArithmeticFunction.moebius d : ℝ)|
      ≤ ∑ d ∈ (Nat.divisors g).filter (fun d ↦ U < d), |(ArithmeticFunction.moebius d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ (Nat.divisors g).filter (fun d ↦ U < d), (1 : ℝ) :=
        Finset.sum_le_sum fun d _ ↦ by
          have hm' : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := by
            by_cases hs : Squarefree d
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
          exact_mod_cast hm'

/-- 2D Gaussian weighted sum over `(a, b) ≠ (0, 0)` with scale `c > 0`:
for every `c > 0` and `B ≥ 0`,
`∑' ab : ℤ × ℤ, (if ab ≠ (0, 0) then exp(-c * (a² + b²)) * (1 + B * c * (a² + b²)) else 0) ≤
  (512 / c) * (1 + 2 * B)`. -/
private lemma gauss2D_nonzero_weighted_tsum_le {c : ℝ} (hc : 0 < c) {B : ℝ} (hB : 0 ≤ B) :
    ∑' ab : ℤ × ℤ,
        (if ab ≠ (0, 0) then
          Real.exp (-c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) *
            (1 + B * c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2))
        else 0) ≤
      (512 / c) * (1 + 2 * B) := by
  have hpoint : ∀ ab : ℤ × ℤ,
      (if ab ≠ (0, 0) then
        Real.exp (-c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) *
          (1 + B * c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2))
      else 0) ≤
      (1 + 2 * B) * (if ab ≠ (0, 0) then
        Real.exp (-(c / 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) else 0) := by
    intro ab
    split_ifs
    · set u : ℝ := c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)
      have hu : 0 ≤ u := by positivity
      have hexp : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
      have h1 : 1 + B * u ≤ (1 + 2 * B) * Real.exp (u / 2) := by
        have h2 : 1 + B * u ≤ (1 + 2 * B) * (1 + u / 2) := by nlinarith
        exact h2.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      have h3 : Real.exp (-u) * Real.exp (u / 2) = Real.exp (-(u / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) *
            (1 + B * c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2))
          = Real.exp (-u) * (1 + B * u) := by dsimp only [u]; ring_nf
        _ ≤ Real.exp (-u) * ((1 + 2 * B) * Real.exp (u / 2)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
        _ = (1 + 2 * B) * (Real.exp (-u) * Real.exp (u / 2)) := by ring
        _ = (1 + 2 * B) * Real.exp (-(c / 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) := by
            rw [h3]; dsimp only [u]; ring_nf
    · simp
  have hsum_half : Summable (fun ab : ℤ × ℤ ↦
      if ab ≠ (0, 0) then Real.exp (-(c / 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) else 0) := by
    refine Summable.of_nonneg_of_le (fun ab ↦ by split_ifs <;> positivity) (fun ab ↦ ?_)
      (summable_gauss2D_real (by positivity : 0 < c / 2))
    split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _]
  have hnz_le : ∑' ab : ℤ × ℤ,
      (if ab ≠ (0, 0) then Real.exp (-(c / 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) else 0) ≤
      512 / c := by
    by_cases hc1 : c / 2 ≤ Real.pi
    · let X' : ℝ := Real.sqrt (Real.pi / (c / 2))
      have hX'_ge : 1 ≤ X' := by
        dsimp only [X']; rw [Real.one_le_sqrt]; exact (one_le_div (by positivity)).mpr hc1
      have hX'_sq : X' ^ 2 = Real.pi / (c / 2) := Real.sq_sqrt (by positivity)
      have hc_eq : Real.pi / X' ^ 2 = c / 2 := by rw [hX'_sq]; field_simp
      have hfull := gauss2D_tsum_le hX'_ge
      rw [hc_eq] at hfull
      have hle_full : ∑' ab : ℤ × ℤ,
          (if ab ≠ (0, 0) then Real.exp (-(c / 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) else 0) ≤
          ∑' ab : ℤ × ℤ, Real.exp (-(c / 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) :=
        Summable.tsum_le_tsum (fun ab ↦ by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
          hsum_half (summable_gauss2D_real (by positivity : 0 < c / 2))
      have h16 : 16 * X' ^ 2 ≤ 512 / c := by
        rw [hX'_sq]
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hlhs : 16 * (Real.pi / (c / 2)) = 32 * Real.pi / c := by ring
        rw [hlhs]
        exact div_le_div_of_nonneg_right (by linarith) hc.le
      exact hle_full.trans (hfull.trans h16)
    · push Not at hc1
      -- c / 2 > π > 1: for ab ≠ (0, 0), a² + b² ≥ 1, so exp(-(c/2)(a²+b²)) ≤ exp(-(c/2-1)) exp(-…)
      have hc2_gt : (1 : ℝ) < c / 2 := by linarith [Real.pi_gt_three]
      have hfac : ∀ ab : ℤ × ℤ,
          (if ab ≠ (0, 0) then Real.exp (-(c / 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) else 0) ≤
            Real.exp (-(c / 2 - 1)) *
              Real.exp (-1 * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) := by
        intro ab
        split_ifs with hne
        · have hab_ge : (1 : ℝ) ≤ (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2 := by
            have h1 : 1 ≤ ab.1 ^ 2 + ab.2 ^ 2 := by
              by_contra h0; push Not at h0
              have hx : ab.1 = 0 := by nlinarith
              have hy : ab.2 = 0 := by nlinarith
              exact hne (Prod.ext hx hy)
            exact_mod_cast h1
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
        · positivity
      have hsum1 : ∑' ab : ℤ × ℤ,
          Real.exp (-1 * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) ≤ 64 := by
        let X₁ : ℝ := Real.sqrt Real.pi
        have hX₁_ge : 1 ≤ X₁ := by
          dsimp only [X₁]; rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
        have hX₁_sq : X₁ ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
        have h1eq : Real.pi / X₁ ^ 2 = 1 := by rw [hX₁_sq]; field_simp
        have hfull := gauss2D_tsum_le hX₁_ge
        rw [h1eq] at hfull
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        calc ∑' ab : ℤ × ℤ, Real.exp (-1 * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2))
            ≤ 16 * X₁ ^ 2 := hfull
          _ = 16 * Real.pi := by rw [hX₁_sq]
          _ ≤ 64 := by linarith
      have hexp_le : Real.exp (-(c / 2 - 1)) ≤ 8 / c := by
        have h1 : Real.exp (c / 2) ≥ c / 2 := by linarith [Real.add_one_le_exp (c / 2)]
        have h2 : Real.exp (-(c / 2)) ≤ 2 / c := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hc]
          linarith
        have he3 : Real.exp 1 ≤ 4 := by
          have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
            linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
          have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
            have : Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) = Real.exp (-1) := by
              rw [← Real.exp_add]; congr 1; ring
            nlinarith
          rw [Real.exp_neg] at hsq
          have hpos := Real.exp_pos (1 : ℝ)
          have : (1 / 4 : ℝ) * Real.exp 1 ≤ 1 := by
            calc (1 / 4 : ℝ) * Real.exp 1 ≤ (Real.exp 1)⁻¹ * Real.exp 1 :=
                  mul_le_mul_of_nonneg_right hsq hpos.le
              _ = 1 := inv_mul_cancel₀ hpos.ne'
          linarith
        calc Real.exp (-(c / 2 - 1))
            = Real.exp 1 * Real.exp (-(c / 2)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ 4 * (2 / c) := mul_le_mul he3 h2 (Real.exp_nonneg _) (by norm_num)
          _ = 8 / c := by ring
      have htsum_le := Summable.tsum_le_tsum hfac hsum_half
        ((summable_gauss2D_real (by norm_num : (0 : ℝ) < 1)).mul_left _)
      rw [tsum_mul_left] at htsum_le
      calc ∑' ab : ℤ × ℤ,
            (if ab ≠ (0, 0) then Real.exp (-(c / 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) else 0)
          ≤ Real.exp (-(c / 2 - 1)) *
              ∑' ab : ℤ × ℤ, Real.exp (-1 * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) := htsum_le
        _ ≤ (8 / c) * 64 := mul_le_mul hexp_le hsum1
            (tsum_nonneg fun _ ↦ Real.exp_nonneg _) (by positivity)
        _ = 512 / c := by ring
  have htsum_main : Summable (fun ab : ℤ × ℤ ↦
      if ab ≠ (0, 0) then
        Real.exp (-c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) *
          (1 + B * c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2))
      else 0) :=
    Summable.of_nonneg_of_le (fun ab ↦ by split_ifs <;> positivity) hpoint
      (hsum_half.mul_left (1 + 2 * B))
  calc ∑' ab : ℤ × ℤ,
        (if ab ≠ (0, 0) then
          Real.exp (-c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) *
            (1 + B * c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2))
        else 0)
      ≤ ∑' ab : ℤ × ℤ, (1 + 2 * B) *
          (if ab ≠ (0, 0) then Real.exp (-(c / 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) else 0) :=
        Summable.tsum_le_tsum hpoint htsum_main (hsum_half.mul_left _)
    _ = (1 + 2 * B) * ∑' ab : ℤ × ℤ,
          (if ab ≠ (0, 0) then Real.exp (-(c / 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) else 0) :=
        tsum_mul_left
    _ ≤ (1 + 2 * B) * (512 / c) := mul_le_mul_of_nonneg_left hnz_le (by positivity)
    _ = (512 / c) * (1 + 2 * B) := by ring

/-- **2D Gaussian Möbius Tail Bound (`X² / U + U`)**: for `1 ≤ X`, `1 ≤ U`, and `0 ≤ B`:
$$\sum_{(x, y) \in \mathbb{Z}^2} |\mathrm{mobiusTailCoeff}\ U\ (x, y)|
    e^{-\frac{\pi}{X^2}(x^2 + y^2)} \left(1 + B \frac{x^2 + y^2}{X^2}\right)
  \le \left(512 \frac{X^2}{U} + U\right) (1 + 2 B).$$ -/
theorem gauss2D_mobius_tail_weighted_tsum_le {X : ℝ} (hX : 1 ≤ X) {U : ℕ} (hU : 1 ≤ U)
    {B : ℝ} (hB : 0 ≤ B) :
    let w : ℤ × ℤ → ℝ := fun xy ↦
      |(mobiusTailCoeff U xy : ℝ)| *
        Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
          (1 + B * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2)
    Summable w ∧ ∑' xy : ℤ × ℤ, w xy ≤ (512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) * (1 + 2 * B) := by
  intro w
  have hX_pos : 0 < X := by linarith
  have hc0_pos : 0 < Real.pi / X ^ 2 := by positivity
  -- Nonnegative function f(xy) = exp(-π/X² (x²+y²)) * (1 + B (x²+y²)/X²)
  let f : ℤ × ℤ → ℝ := fun xy ↦
    Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
      (1 + B * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) / X ^ 2)
  have hf_nn : ∀ xy : ℤ × ℤ, 0 ≤ f xy := fun xy ↦ by dsimp only [f]; positivity
  -- Bound the tail over d > U of ∑_{ab ≠ (0, 0)} f(d * a, d * b)
  let G : ℕ × (ℤ × ℤ) → ℝ := fun p ↦
    if U < p.1 ∧ p.2 ≠ (0, 0) then f ((p.1 : ℤ) * p.2.1, (p.1 : ℤ) * p.2.2) else 0
  have hG_nn : ∀ p, 0 ≤ G p := fun p ↦ by
    dsimp only [G]; split_ifs <;> [exact hf_nn _; exact le_rfl]
  -- For each d > U, ∑' ab, G (d, ab) ≤ 256 * X^2 * (1 + 2B) / d^2
  have hinner_le : ∀ d : ℕ, U < d →
      Summable (fun ab : ℤ × ℤ ↦ G (d, ab)) ∧
        ∑' ab : ℤ × ℤ, G (d, ab) ≤ 256 * X ^ 2 * (1 + 2 * B) * ((1 : ℝ) / (d : ℝ) ^ 2) := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    let c : ℝ := Real.pi * (d : ℝ) ^ 2 / X ^ 2
    have hc_pos : 0 < c := by positivity
    have hpt : ∀ ab : ℤ × ℤ, G (d, ab) ≤
        if ab ≠ (0, 0) then
          Real.exp (-c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) *
            (1 + B * c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2))
        else 0 := by
      intro ab
      dsimp only [G, f, c]
      split_ifs with h1 h2 h2
      · have heq : -(Real.pi / X ^ 2) * ((((d : ℤ) * ab.1 : ℤ) : ℝ) ^ 2 +
            (((d : ℤ) * ab.2 : ℤ) : ℝ) ^ 2) =
            -(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) := by
          push_cast; ring
        rw [heq]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        have hsq_eq : ((((d : ℤ) * ab.1 : ℤ) : ℝ) ^ 2 + (((d : ℤ) * ab.2 : ℤ) : ℝ) ^ 2) / X ^ 2 =
            ((d : ℝ) ^ 2 / X ^ 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) := by
          push_cast; ring
        rw [mul_div_assoc, hsq_eq]
        have hnonneg : 0 ≤ B * ((d : ℝ) ^ 2 / X ^ 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) := by
          positivity
        have hle : B * (((d : ℝ) ^ 2 / X ^ 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) ≤
            B * (Real.pi * (d : ℝ) ^ 2 / X ^ 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) := by
          have : B * (Real.pi * (d : ℝ) ^ 2 / X ^ 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) =
              Real.pi * (B * (((d : ℝ) ^ 2 / X ^ 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2))) := by
            ring
          rw [this]
          nlinarith
        linarith
      · exact absurd h1.2 h2
      · exact absurd ⟨hd, h2⟩ h1
      · exact le_rfl
    have hdom_sum : Summable (fun ab : ℤ × ℤ ↦
        if ab ≠ (0, 0) then
          Real.exp (-c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) *
            (1 + B * c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2))
        else 0) := by
      have h1 : ∀ ab : ℤ × ℤ,
          (if ab ≠ (0, 0) then
            Real.exp (-c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) *
              (1 + B * c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2))
          else 0) ≤
          (1 + 2 * B) * Real.exp (-(c / 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) := by
        intro ab
        split_ifs
        · set u : ℝ := c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)
          have hu : 0 ≤ u := by positivity
          have hexp : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
          have h2 : 1 + B * u ≤ (1 + 2 * B) * Real.exp (u / 2) :=
            (show 1 + B * u ≤ (1 + 2 * B) * (1 + u / 2) by nlinarith).trans
              (mul_le_mul_of_nonneg_left hexp (by positivity))
          have h3 : Real.exp (-u) * Real.exp (u / 2) = Real.exp (-(u / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (-c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) *
                (1 + B * c * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2))
              = Real.exp (-u) * (1 + B * u) := by dsimp only [u]; ring_nf
            _ ≤ Real.exp (-u) * ((1 + 2 * B) * Real.exp (u / 2)) :=
                mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
            _ = (1 + 2 * B) * Real.exp (-(c / 2) * ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)) := by
                rw [← mul_assoc, mul_comm (Real.exp (-u)), mul_assoc, h3]; dsimp only [u]; ring_nf
        · positivity
      exact Summable.of_nonneg_of_le (fun ab ↦ by split_ifs <;> positivity) h1
        ((summable_gauss2D_real (by positivity : 0 < c / 2)).mul_left _)
    have hG_sum : Summable (fun ab : ℤ × ℤ ↦ G (d, ab)) :=
      Summable.of_nonneg_of_le (fun ab ↦ hG_nn (d, ab)) hpt hdom_sum
    refine ⟨hG_sum, ?_⟩
    have hle1 := (Summable.tsum_le_tsum hpt hG_sum hdom_sum).trans
      (gauss2D_nonzero_weighted_tsum_le hc_pos hB)
    have h512 : 512 / c ≤ 256 * X ^ 2 * ((1 : ℝ) / (d : ℝ) ^ 2) := by
      dsimp only [c]
      have hpi2 : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      rw [div_div_eq_mul_div]
      calc 512 * X ^ 2 / (Real.pi * (d : ℝ) ^ 2)
          ≤ 512 * X ^ 2 / (2 * (d : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by nlinarith [sq_nonneg (d : ℝ)])
        _ = 256 * X ^ 2 * ((1 : ℝ) / (d : ℝ) ^ 2) := by ring
    exact hle1.trans (by nlinarith)
  -- Now bound any finite partial sum ∑ xy ∈ s, w xy ≤ (512 * X^2 / U + U) * (1 + 2 * B)
  have hfin_bound : ∀ s : Finset (ℤ × ℤ),
      ∑ xy ∈ s, w xy ≤ (512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) * (1 + 2 * B) := by
    intro s
    -- Split s into (0, 0) and s.erase (0, 0)
    have hsplit_s : ∑ xy ∈ s, w xy ≤ w (0, 0) + ∑ xy ∈ s.erase (0, 0), w xy := by
      by_cases h0 : (0, 0) ∈ s
      · rw [Finset.add_sum_erase s w h0]
      · rw [Finset.erase_eq_of_notMem h0]
        have : 0 ≤ w (0, 0) := by dsimp only [w]; positivity
        linarith
    have hw0 : w (0, 0) ≤ (U : ℝ) := by
      dsimp only [w]
      have h0e : Real.exp (-(Real.pi / X ^ 2) * ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2)) = 1 := by simp
      have h0b : 1 + B * ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) / X ^ 2 = 1 := by ring
      simp only [Int.cast_zero, h0e, h0b, mul_one]
      exact mobiusTailCoeff_zero U
    -- For xy ∈ s.erase (0, 0), |mobiusTailCoeff U xy| ≤ ∑_{d ∣ gcd, d > U} 1
    let D : ℕ := (s.erase (0, 0)).sup (fun xy ↦ Int.gcd xy.1 xy.2)
    have hnz_sum : ∑ xy ∈ s.erase (0, 0), w xy ≤
        ∑ d ∈ (Finset.Icc (U + 1) (U + 1 + D)),
          ∑' ab : ℤ × ℤ, G (d, ab) := by
      have h1 : ∑ xy ∈ s.erase (0, 0), w xy ≤
          ∑ xy ∈ s.erase (0, 0),
            ∑ d ∈ (Nat.divisors (Int.gcd xy.1 xy.2)).filter (fun d ↦ U < d), f xy := by
        refine Finset.sum_le_sum fun xy hxy ↦ ?_
        have hne : xy ≠ (0, 0) := (Finset.mem_erase.mp hxy).1
        have hle := mobiusTailCoeff_ne_zero_abs_le U hne
        calc w xy = |(mobiusTailCoeff U xy : ℝ)| * f xy := by dsimp only [w, f]; ring
          _ ≤ (∑ d ∈ (Nat.divisors (Int.gcd xy.1 xy.2)).filter (fun d ↦ U < d), (1 : ℝ)) *
                f xy := mul_le_mul_of_nonneg_right hle (hf_nn xy)
          _ = ∑ d ∈ (Nat.divisors (Int.gcd xy.1 xy.2)).filter (fun d ↦ U < d), f xy := by
              rw [Finset.sum_mul]; simp
      -- Swap order of summation: xy ∈ s.erase (0, 0), d ∈ Icc (U+1) (U+1+D) with d ∣ xy
      have h2 : ∑ xy ∈ s.erase (0, 0),
            ∑ d ∈ (Nat.divisors (Int.gcd xy.1 xy.2)).filter (fun d ↦ U < d), f xy ≤
          ∑ d ∈ Finset.Icc (U + 1) (U + 1 + D),
            ∑ xy ∈ (s.erase (0, 0)).filter (fun xy ↦ (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2), f xy := by
        have hrew : ∀ xy ∈ s.erase (0, 0),
            ∑ d ∈ (Nat.divisors (Int.gcd xy.1 xy.2)).filter (fun d ↦ U < d), f xy =
              ∑ d ∈ Finset.Icc (U + 1) (U + 1 + D),
                if (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2 then f xy else 0 := by
          intro xy hxy
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
          have hne : xy ≠ (0, 0) := (Finset.mem_erase.mp hxy).1
          have hg0 : Int.gcd xy.1 xy.2 ≠ 0 := by
            intro h0; exact hne (Prod.ext (Int.gcd_eq_zero_iff.mp h0).1
              (Int.gcd_eq_zero_iff.mp h0).2)
          have hleD : Int.gcd xy.1 xy.2 ≤ D := Finset.le_sup (f := fun xy ↦ Int.gcd xy.1 xy.2) hxy
          constructor
          · rintro ⟨⟨hdg, _⟩, hdU⟩
            have hd_le : d ≤ Int.gcd xy.1 xy.2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hdg
            have hdgZ : (d : ℤ) ∣ (Int.gcd xy.1 xy.2 : ℤ) := Int.natCast_dvd_natCast.mpr hdg
            exact ⟨⟨by omega, by omega⟩, hdgZ.trans (Int.gcd_dvd_left xy.1 xy.2),
              hdgZ.trans (Int.gcd_dvd_right xy.1 xy.2)⟩
          · rintro ⟨⟨hdU, _⟩, hdx, hdy⟩
            exact ⟨⟨Int.dvd_gcd hdx hdy, hg0⟩, by omega⟩
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [Finset.sum_filter]
      refine (h1.trans h2).trans (Finset.sum_le_sum fun d hd ↦ ?_)
      have hdU : U < d := by have := (Finset.mem_Icc.mp hd).1; omega
      have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      -- Inject filtered xy into ℤ × ℤ via xy ↦ (xy.1 / d, xy.2 / d)
      let T := (s.erase (0, 0)).filter (fun xy ↦ (d : ℤ) ∣ xy.1 ∧ (d : ℤ) ∣ xy.2)
      let phi : ℤ × ℤ → ℤ × ℤ := fun xy ↦ (xy.1 / (d : ℤ), xy.2 / (d : ℤ))
      have hinj : Set.InjOn phi (T : Set (ℤ × ℤ)) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have h1 : a.1 / (d : ℤ) = b.1 / (d : ℤ) := congrArg Prod.fst hab
        have h2 : a.2 / (d : ℤ) = b.2 / (d : ℤ) := congrArg Prod.snd hab
        apply Prod.ext
        · rw [← Int.mul_ediv_cancel' ha'.1, ← Int.mul_ediv_cancel' hb'.1, h1]
        · rw [← Int.mul_ediv_cancel' ha'.2, ← Int.mul_ediv_cancel' hb'.2, h2]
      have hterm : ∀ xy ∈ T, f xy = G (d, phi xy) := by
        intro xy hxy
        have hmem := Finset.mem_filter.mp hxy
        have hne : xy ≠ (0, 0) := (Finset.mem_erase.mp hmem.1).1
        have hphi_ne : phi xy ≠ (0, 0) := by
          intro h0
          have h0x : xy.1 / (d : ℤ) = 0 := congrArg Prod.fst h0
          have h0y : xy.2 / (d : ℤ) = 0 := congrArg Prod.snd h0
          have hx0 : xy.1 = 0 := by rw [← Int.mul_ediv_cancel' hmem.2.1, h0x, mul_zero]
          have hy0 : xy.2 = 0 := by rw [← Int.mul_ediv_cancel' hmem.2.2, h0y, mul_zero]
          exact hne (Prod.ext hx0 hy0)
        dsimp only [G]
        split_ifs with h
        · simp only [phi, Int.mul_ediv_cancel' hmem.2.1, Int.mul_ediv_cancel' hmem.2.2]
        · exact absurd ⟨hdU, hphi_ne⟩ h
      calc ∑ xy ∈ T, f xy
          = ∑ xy ∈ T, G (d, phi xy) := Finset.sum_congr rfl hterm
        _ = ∑ ab ∈ T.image phi, G (d, ab) :=
            (Finset.sum_image (f := fun ab ↦ G (d, ab)) hinj).symm
        _ ≤ ∑' ab : ℤ × ℤ, G (d, ab) :=
            (hinner_le d hdU).1.sum_le_tsum (T.image phi) (fun ab _ ↦ hG_nn (d, ab))
    have hnz_le : ∑ xy ∈ s.erase (0, 0), w xy ≤ 512 * (X ^ 2 / (U : ℝ)) * (1 + 2 * B) := by
      calc ∑ xy ∈ s.erase (0, 0), w xy
          ≤ ∑ d ∈ Finset.Icc (U + 1) (U + 1 + D), ∑' ab : ℤ × ℤ, G (d, ab) := hnz_sum
        _ ≤ ∑ d ∈ Finset.Icc (U + 1) (U + 1 + D),
              256 * X ^ 2 * (1 + 2 * B) * ((1 : ℝ) / (d : ℝ) ^ 2) :=
            Finset.sum_le_sum fun d hd ↦
              (hinner_le d (by have := (Finset.mem_Icc.mp hd).1; omega)).2
        _ = 256 * X ^ 2 * (1 + 2 * B) *
              ∑ d ∈ Finset.Icc (U + 1) (U + 1 + D), (1 : ℝ) / (d : ℝ) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 256 * X ^ 2 * (1 + 2 * B) * (2 / ((U + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (inv_sq_tail_sum_le (U + 1) D (by omega)) (by positivity)
        _ ≤ 256 * X ^ 2 * (1 + 2 * B) * (2 / (U : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by norm_num)
              (by exact_mod_cast (show 0 < U by omega))
              (by exact_mod_cast (show U ≤ U + 1 by omega))
        _ = 512 * (X ^ 2 / (U : ℝ)) * (1 + 2 * B) := by ring
    have hU_le : (U : ℝ) ≤ (U : ℝ) * (1 + 2 * B) := by nlinarith
    linarith
  have hw_sum : Summable w := summable_of_sum_le (fun xy ↦ by dsimp only [w]; positivity) hfin_bound
  exact ⟨hw_sum, hw_sum.tsum_le_of_sum_le hfin_bound⟩

end Papers.arxiv_1205_4416
