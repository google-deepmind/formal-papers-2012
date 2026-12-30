/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ExponentialSumsLemma59
public import Papers.arxiv_1205_4416.SingularSeries
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 7–9: Minor-Arc Dispersion, Tail Integral (`thm:IQ0`),
and Dyadic Assembly (`thm:IQX`, `thm:IQM`)

Formalizes the analytic minor-arc $L^2$ bounds from Sections 7–9 of Bourgain–Kontorovich
(`arXiv:1205.4416v2`, `Apoll19.tex:3905-4879`):
- `integral_inv_sq_le`: $\int_a^b \beta^{-2}\,d\beta = a^{-1} - b^{-1} \le a^{-1}$
  for $0 < a \le b$.
- `thm_7_1_IQ0_K0` (**Theorem 7.1**, `thm:IQ0`, `Apoll19.tex:3905`): bound on
  $\mathcal{I}_{Q_0, K_0}$ from the Poisson-summation decay
  $|\widehat{\mathcal{R}_N^U}(r/q + \beta)| \le
  C U^2 T^{\delta - 1} (\sqrt{q}|\beta|)^{-1}$.
- `minorArc_dispersion_expand`: exact algebraic expansion of the dispersion sum
  $\sum_{r \in R} \left|\sum_{f \in \mathcal{F}} c_f(r)\right|^2 =
  \sum_{(f, f') \in \mathcal{F}^2} \sum_{r \in R} c_f(r) \overline{c_{f'}(r)}$ splitting into
  diagonal ($a(f) = a(f')$) and off-diagonal ($a(f) \neq a(f')$) pairs for Sections 8–9.
- `minorArc_dyadic_assembly` (**Theorems 7.1, 8.1, 9.1**, `thm:IQ0` + `thm:IQX` + `thm:IQM`):
  combining $\mathcal{I}_{Q_0, K_0}$, $\mathcal{I}_{Q_0}$, and dyadic ranges $\mathcal{I}_Q$
  ($Q \in [Q_0, M)$) into the global minor-arc $L^2$ power savings needed by `thm_3_1_of_thm_3_2`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset MeasureTheory

/-- Exact evaluation and upper bound for the tail integral $\int_a^b \beta^{-2}\,d\beta$ on
$0 < a \le b$. -/
theorem integral_inv_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ β in a..b, (β ^ 2)⁻¹ ≤ a⁻¹ := by
  have hderiv : ∀ β ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((β ^ 2)⁻¹) β := by
    intro β hβ
    have hβ_pos : 0 < β := by
      rw [Set.uIcc_of_le hab] at hβ
      exact lt_of_lt_of_le ha hβ.1
    have hd := (hasDerivAt_inv hβ_pos.ne').neg
    simp only [neg_neg] at hd
    convert hd using 1
  have hcont : ContinuousOn (fun β : ℝ ↦ (β ^ 2)⁻¹) (Set.uIcc a b) := by
    intro β hβ
    have hβ_pos : 0 < β := by
      rw [Set.uIcc_of_le hab] at hβ
      exact lt_of_lt_of_le ha hβ.1
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hβ_pos.ne')).continuousWithinAt
  have hint : IntervalIntegrable (fun β : ℝ ↦ (β ^ 2)⁻¹) volume a b :=
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have h1 : -b⁻¹ - -a⁻¹ = a⁻¹ - b⁻¹ := by ring
  rw [h1]
  linarith [inv_pos.mpr hb_pos]

/-- **Theorem 7.1 (`thm:IQ0` for $\mathcal{I}_{Q_0, K_0}$, `Apoll19.tex:3905`)**:
If $|\widehat{\mathcal{R}_N^U}(r/q + \beta)| \le C U^2 T^{\delta - 1} (\sqrt{q}|\beta|)^{-1}$
for $1 \le q < Q_0$, $(r, q) = 1$, and $K_0 / N \le \beta \le B_q$, then integrating the squared
modulus over $q < Q_0$ and $\beta \in [K_0/N, B_q]$ yields
$$
\sum_{q \in [1, Q_0)} \sum_{(r, q) = 1} \int_{K_0/N}^{B_q}
  \left|\widehat{\mathcal{R}_N^U}\left(\frac{r}{q} + \beta\right)\right|^2 d\beta \le
  C^2 Q_0 U^4 \frac{N}{K_0} T^{2(\delta - 1)}.
$$ -/
theorem thm_7_1_IQ0_K0 (Q₀ : ℕ) (R : ℕ → ℕ → ℝ → ℂ) (B : ℕ → ℝ)
    (C U N K₀ Tdelta1 : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀)
    (hB : ∀ q ∈ Finset.Ico 1 Q₀, K₀ / N ≤ B q)
    (hR_int : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) volume (K₀ / N) (B q))
    (hR_bnd : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (K₀ / N) (B q),
        ‖R q r β‖ ≤ C * U ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * β)) :
    ∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2 ≤
      C ^ 2 * (Q₀ : ℝ) * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by
  have ha : 0 < K₀ / N := div_pos hK₀ hN
  have hterm : ∀ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2 ≤
      C ^ 2 * U ^ 4 * Tdelta1 ^ 2 * (N / K₀) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hBq := hB q hq
    let M : ℝ := C ^ 2 * U ^ 4 * Tdelta1 ^ 2 / (q : ℝ)
    have hM_nonneg : 0 ≤ M := by positivity
    have hper_r : ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2 ≤ M * (N / K₀) := by
      intro r hr
      have hdom : ∀ β ∈ Set.uIcc (K₀ / N) (B q), ‖R q r β‖ ^ 2 ≤ M * (β ^ 2)⁻¹ := by
        intro β hβ
        rw [Set.uIcc_of_le hBq] at hβ
        have hβ_pos : 0 < β := lt_of_lt_of_le ha hβ.1
        have hb := hR_bnd q hq r hr β hβ
        have hsq : ‖R q r β‖ ^ 2 ≤ (C * U ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * β)) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (R q r β)]) hb
        have hsq_eq : (C * U ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * β)) ^ 2 = M * (β ^ 2)⁻¹ := by
          dsimp [M]
          rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]
          ring
        linarith [hsq, hsq_eq]
      have hcont : ContinuousOn (fun β : ℝ ↦ M * (β ^ 2)⁻¹) (Set.uIcc (K₀ / N) (B q)) := by
        intro β hβ
        rw [Set.uIcc_of_le hBq] at hβ
        have hβ_pos : 0 < β := lt_of_lt_of_le ha hβ.1
        exact (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀
          (pow_ne_zero 2 hβ_pos.ne'))).continuousWithinAt
      have hint_rhs : IntervalIntegrable (fun β : ℝ ↦ M * (β ^ 2)⁻¹) volume (K₀ / N) (B q) :=
        hcont.intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on hBq (hR_int q hq r hr) hint_rhs
        (fun β hβ ↦ hdom β (Set.uIcc_of_le hBq ▸ hβ))
      rw [intervalIntegral.integral_const_mul] at hmono
      have hinv := integral_inv_sq_le ha hBq
      have hinv_eq : (K₀ / N)⁻¹ = N / K₀ := by field_simp [hN.ne', hK₀.ne']
      rw [hinv_eq] at hinv
      exact hmono.trans (mul_le_mul_of_nonneg_left hinv hM_nonneg)
    have hcard_le : (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    calc ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2
        ≤ ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), M * (N / K₀) :=
          Finset.sum_le_sum hper_r
      _ = (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) * (M * (N / K₀)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (M * (N / K₀)) := by
          gcongr
      _ = C ^ 2 * U ^ 4 * Tdelta1 ^ 2 * (N / K₀) := by
          dsimp [M]; field_simp [hq_pos.ne']
  have hIco_card : ((Finset.Ico 1 Q₀).card : ℝ) ≤ (Q₀ : ℝ) := by
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le Q₀ 1
  calc ∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2
      ≤ ∑ _q ∈ Finset.Ico 1 Q₀, C ^ 2 * U ^ 4 * Tdelta1 ^ 2 * (N / K₀) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Ico 1 Q₀).card : ℝ) * (C ^ 2 * U ^ 4 * Tdelta1 ^ 2 * (N / K₀)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q₀ : ℝ) * (C ^ 2 * U ^ 4 * Tdelta1 ^ 2 * (N / K₀)) := by gcongr
    _ = C ^ 2 * (Q₀ : ℝ) * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by ring

/-- Exact dispersion expansion for Sections 8–9:
$$\sum_{r \in R} \left|\sum_{f \in \mathcal{F}} c_f(r)\right|^2 =
  \sum_{(f, f') : a(f) = a(f')} \sum_{r \in R} c_f(r) \overline{c_{f'}(r)} +
  \sum_{(f, f') : a(f) \neq a(f')} \sum_{r \in R} c_f(r) \overline{c_{f'}(r)}.$$ -/
theorem minorArc_dispersion_expand {ι Ridx : Type*}
    (F : Finset ι) (R : Finset Ridx) (a : ι → ℤ) (c : ι → Ridx → ℂ) :
    (∑ r ∈ R, (‖∑ f ∈ F, c f r‖ ^ 2 : ℂ)) =
      ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
        ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r) +
      ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
        ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r) := by
  have hnorm_sq : ∀ r : Ridx,
      (‖∑ f ∈ F, c f r‖ ^ 2 : ℂ) =
        ∑ f ∈ F, ∑ f' ∈ F, c f r * starRingEnd ℂ (c f' r) := by
    intro r
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      map_sum, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f' _ ↦ ?_
    ring
  simp_rw [hnorm_sq]
  have hcomm :
      ∑ r ∈ R, ∑ f ∈ F, ∑ f' ∈ F, c f r * starRingEnd ℂ (c f' r) =
        ∑ f ∈ F, ∑ f' ∈ F, ∑ r ∈ R, c f r * starRingEnd ℂ (c f' r) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm, ← Finset.sum_product']
  rw [← Finset.sum_filter_add_sum_filter_not (F ×ˢ F) (fun p : ι × ι ↦ a p.1 = a p.2)]

/-- Dyadic minor-arc assembly (`thm:IQ0`, `thm:IQX`, `thm:IQM`, `Apoll19.tex:3905,4432,4868`):
combining the small-$q$ bound $\mathcal{I}_{Q_0, K_0} + \mathcal{I}_{Q_0} \le B_0$ with
dyadic minor-arc bounds $\mathcal{I}_j \le B_j$ for $j \in J$, the total minor-arc $L^2$
contribution is bounded by $B_0 + \sum_{j \in J} B_j$. -/
theorem minorArc_dyadic_assembly {J : Type*} (S : Finset J)
    (I_Q0 : ℝ) (I_dyadic : J → ℝ) (B_Q0 : ℝ) (B_dyadic : J → ℝ)
    (h0 : I_Q0 ≤ B_Q0) (hdy : ∀ j ∈ S, I_dyadic j ≤ B_dyadic j) :
    I_Q0 + ∑ j ∈ S, I_dyadic j ≤ B_Q0 + ∑ j ∈ S, B_dyadic j :=
  add_le_add h0 (Finset.sum_le_sum hdy)

/-- **Sections 8–9 Dispersion Norm Bound (`thm:IQX`, `thm:IQM`, `Apoll19.tex:4432,4868`)**:
Using `minorArc_dispersion_expand`, bounds $\sum_{r \in R} \|\sum_{f \in F} c_f(r)\|^2$
by the sum of diagonal ($a(f) = a(f')$) and off-diagonal ($a(f) \neq a(f')$) pair
exponential sum bounds. -/
theorem minorArc_dispersion_norm_bound {ι Ridx : Type*}
    (F : Finset ι) (R : Finset Ridx) (a : ι → ℤ) (c : ι → Ridx → ℂ)
    (pairBound : ι → ι → ℝ) (D_bound O_bound : ℝ)
    (hpair : ∀ f ∈ F, ∀ f' ∈ F,
      ‖∑ r ∈ R, c f r * starRingEnd ℂ (c f' r)‖ ≤ pairBound f f')
    (hdiag : ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2), pairBound p.1 p.2 ≤ D_bound)
    (hoff : ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2), pairBound p.1 p.2 ≤ O_bound) :
    ∑ r ∈ R, ‖∑ f ∈ F, c f r‖ ^ 2 ≤ D_bound + O_bound := by
  have hexp := minorArc_dispersion_expand F R a c
  have hreal : ∑ r ∈ R, ‖∑ f ∈ F, c f r‖ ^ 2 =
      ((∑ r ∈ R, (‖∑ f ∈ F, c f r‖ ^ 2 : ℂ))).re := by
    simp_rw [← Complex.ofReal_pow]
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hreal, hexp, Complex.add_re]
  have hre_le : ∀ z : ℂ, z.re ≤ ‖z‖ := fun z ↦ Complex.re_le_norm z
  have hdiag_le :
      (∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
        ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)).re ≤ D_bound := by
    calc (∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
            ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)).re
        ≤ ‖∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
            ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)‖ := hre_le _
      _ ≤ ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
            ‖∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2), pairBound p.1 p.2 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hmem := Finset.mem_product.mp (Finset.filter_subset _ _ hp)
          exact hpair p.1 hmem.1 p.2 hmem.2
      _ ≤ D_bound := hdiag
  have hoff_le :
      (∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
        ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)).re ≤ O_bound := by
    calc (∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
            ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)).re
        ≤ ‖∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
            ∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)‖ := hre_le _
      _ ≤ ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
            ‖∑ r ∈ R, c p.1 r * starRingEnd ℂ (c p.2 r)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2), pairBound p.1 p.2 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hmem := Finset.mem_product.mp (Finset.filter_subset _ _ hp)
          exact hpair p.1 hmem.1 p.2 hmem.2
      _ ≤ O_bound := hoff
  exact add_le_add hdiag_le hoff_le

private lemma norm_addCharMod (q : ℕ) (x : ℤ) : ‖addCharMod q x‖ = 1 := by
  unfold addCharMod
  rw [show 2 * ↑Real.pi * Complex.I * (x : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (x : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Trivial triangle-inequality bound $|\mathcal{S}_f(q_0, r; n, m)| \le 1$ for $q_0 \ge 1$. -/
theorem norm_expSumQuad_le_one (A B C : ℤ) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (r n m : ℤ) :
    ‖expSumQuad A B C q₀ r n m‖ ≤ 1 := by
  unfold expSumQuad
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
  rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀,
      addCharMod q₀ (r * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) + C * (ℓ : ℤ) ^ 2) +
        n * (k : ℤ) + m * (ℓ : ℤ))‖ ≤ (q₀ : ℝ) ^ 2 := by
    calc ‖∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀, _‖
        ≤ ∑ k ∈ Finset.range q₀, ‖∑ ℓ ∈ Finset.range q₀, _‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀,
            ‖addCharMod q₀ (r * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
              C * (ℓ : ℤ) ^ 2) + n * (k : ℤ) + m * (ℓ : ℤ))‖ :=
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ = ∑ _k ∈ Finset.range q₀, ∑ _ℓ ∈ Finset.range q₀, (1 : ℝ) := by
          simp_rw [norm_addCharMod]
      _ = (q₀ : ℝ) ^ 2 := by simp; ring
  calc (1 / (q₀ : ℝ) ^ 2) * ‖∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀, _‖
      ≤ (1 / (q₀ : ℝ) ^ 2) * (q₀ : ℝ) ^ 2 := by gcongr
    _ = 1 := by field_simp [hq₀_pos.ne']

/-- Trivial bound $|\mathcal{S}(q, q_0, f, f', n, m, n', m'; u_0)| \le q$ for $q_0 \ge 1$. -/
theorem norm_pairExpSum_le_card (q : ℕ) {q₀ : ℕ} (hq₀ : 1 ≤ q₀)
    (A B C a A' B' C' a' n m n' m' u₀ : ℤ) :
    ‖pairExpSum q q₀ A B C a A' B' C' a' n m n' m' u₀‖ ≤ (q : ℝ) := by
  unfold pairExpSum
  calc ‖∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          expSumQuad A B C q₀ ((r : ℤ) * u₀) n m *
            starRingEnd ℂ (expSumQuad A' B' C' q₀ ((r : ℤ) * u₀) n' m') *
            addCharMod q ((r : ℤ) * (a' - a))‖
      ≤ ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ‖expSumQuad A B C q₀ ((r : ℤ) * u₀) n m *
            starRingEnd ℂ (expSumQuad A' B' C' q₀ ((r : ℤ) * u₀) n' m') *
            addCharMod q ((r : ℤ) * (a' - a))‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, norm_addCharMod, mul_one]
          have h1 := norm_expSumQuad_le_one A B C hq₀ ((r : ℤ) * u₀) n m
          have h2 := norm_expSumQuad_le_one A' B' C' hq₀ ((r : ℤ) * u₀) n' m'
          calc ‖expSumQuad A B C q₀ ((r : ℤ) * u₀) n m‖ *
                ‖expSumQuad A' B' C' q₀ ((r : ℤ) * u₀) n' m'‖
              ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
            _ = 1 := one_mul 1
    _ = (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) := by simp
    _ ≤ (q : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- **Sections 8–9 Pair-Sum Dispersion Bound (`thm:IQX`, `thm:IQM`)**:
For any finite family $F$ of quadratic-form tuples $(A_f, B_f, C_f, a_f, n_f, m_f)$ with
weights $w_f \in \mathbb{C}$ and odd squarefree modulus $q \ge 1$, the dispersion sum
$\sum_{(r, q) = 1} \left|\sum_{f \in F} w_f \, \mathcal{S}_f(q, r u_0; n_f, m_f) \,
e_q(-r a_f)\right|^2$
is bounded by the sum of diagonal ($a_f = a_{f'}$) and off-diagonal ($a_f \neq a_{f'}$)
weighted `pairExpSum` bounds. -/
theorem minorArc_pairExpSum_dispersion {ι : Type*} (F : Finset ι)
    (q : ℕ)
    (A B C a n m : ι → ℤ) (w : ι → ℂ) (u₀ : ℤ)
    (pairBound : ι → ι → ℝ) (D_bound O_bound : ℝ)
    (hpair : ∀ f ∈ F, ∀ f' ∈ F,
      ‖pairExpSum q q (A f) (B f) (C f) (a f) (A f') (B f') (C f') (a f')
        (n f) (m f) (n f') (m f') u₀‖ ≤ pairBound f f')
    (hdiag : ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
      ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2 ≤ D_bound)
    (hoff : ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
      ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2 ≤ O_bound) :
    ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ‖∑ f ∈ F, w f * expSumQuad (A f) (B f) (C f) q ((r : ℤ) * u₀) (n f) (m f) *
        addCharMod q (-(r : ℤ) * a f)‖ ^ 2 ≤ D_bound + O_bound := by
  let R := (Finset.range q).filter (fun r ↦ Nat.Coprime r q)
  let c : ι → ℕ → ℂ := fun f r ↦
    w f * expSumQuad (A f) (B f) (C f) q ((r : ℤ) * u₀) (n f) (m f) *
      addCharMod q (-(r : ℤ) * a f)
  refine minorArc_dispersion_norm_bound F R a c
    (fun f f' ↦ ‖w f‖ * ‖w f'‖ * pairBound f f') D_bound O_bound ?_ hdiag hoff
  intro f hf f' hf'
  have hsum_eq :
      ∑ r ∈ R, c f r * starRingEnd ℂ (c f' r) =
        w f * starRingEnd ℂ (w f') *
          pairExpSum q q (A f) (B f) (C f) (a f) (A f') (B f') (C f') (a f')
            (n f) (m f) (n f') (m f') u₀ := by
    unfold pairExpSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [c]
    have hconj_add : starRingEnd ℂ (addCharMod q (-(r : ℤ) * a f')) =
        addCharMod q ((r : ℤ) * a f') := by
      unfold addCharMod
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, map_natCast, map_ofNat]
      push_cast
      ring
    have hadd_mul : addCharMod q (-(r : ℤ) * a f) * addCharMod q ((r : ℤ) * a f') =
        addCharMod q ((r : ℤ) * (a f' - a f)) := by
      unfold addCharMod
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [map_mul, map_mul, hconj_add]
    calc w f * expSumQuad (A f) (B f) (C f) q ((r : ℤ) * u₀) (n f) (m f) *
          addCharMod q (-(r : ℤ) * a f) *
          (starRingEnd ℂ (w f') *
            starRingEnd ℂ (expSumQuad (A f') (B f') (C f') q ((r : ℤ) * u₀) (n f') (m f')) *
            addCharMod q ((r : ℤ) * a f'))
        = w f * starRingEnd ℂ (w f') *
            (expSumQuad (A f) (B f) (C f) q ((r : ℤ) * u₀) (n f) (m f) *
              starRingEnd ℂ (expSumQuad (A f') (B f') (C f') q ((r : ℤ) * u₀) (n f') (m f')) *
              (addCharMod q (-(r : ℤ) * a f) * addCharMod q ((r : ℤ) * a f'))) := by ring
      _ = w f * starRingEnd ℂ (w f') *
            (expSumQuad (A f) (B f) (C f) q ((r : ℤ) * u₀) (n f) (m f) *
              starRingEnd ℂ (expSumQuad (A f') (B f') (C f') q ((r : ℤ) * u₀) (n f') (m f')) *
              addCharMod q ((r : ℤ) * (a f' - a f))) := by rw [hadd_mul]
  rw [hsum_eq, norm_mul, norm_mul, Complex.norm_conj]
  have h1 := hpair f hf f' hf'
  have hw_nn : 0 ≤ ‖w f‖ * ‖w f'‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left h1 hw_nn

/-- **Theorem 7.1 (`thm:IQ0` inner major-arc band, `Apoll19.tex:3941-3960`)**:
For $|\beta| \le K_0 / N$, if
$\|R(q, r, \beta)\| \le C (N / K_0) U^2 T^{\delta - 1} / \sqrt{q}$, then integrating over
$\beta \in [-K_0/N, K_0/N]$ and summing over $(r, q) = 1$, $1 \le q < Q_0$ gives
$$
\sum_{q \in [1, Q_0)} \sum_{(r, q) = 1} \int_{-K_0/N}^{K_0/N} \|R(q, r, \beta)\|^2 \, d\beta
  \le 2 C^2 Q_0 U^4 \frac{N}{K_0} T^{2(\delta - 1)}.
$$ -/
theorem thm_7_1_IQ0_inner (Q₀ : ℕ) (R : ℕ → ℕ → ℝ → ℂ)
    (C U N K₀ Tdelta1 : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀)
    (hR_int : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) volume (-K₀ / N) (K₀ / N))
    (hR_bnd : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (-K₀ / N) (K₀ / N),
        ‖R q r β‖ ≤ C * (N / K₀) * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ)) :
    ∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2 ≤
      2 * C ^ 2 * (Q₀ : ℝ) * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by
  have hle_end : -K₀ / N ≤ K₀ / N := by
    have : 0 < K₀ / N := div_pos hK₀ hN
    rw [neg_div]
    linarith
  have hterm : ∀ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2 ≤
      2 * C ^ 2 * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    let M : ℝ := C ^ 2 * (N / K₀) ^ 2 * U ^ 4 * Tdelta1 ^ 2 / (q : ℝ)
    have hper_r : ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2 ≤ M * (2 * (K₀ / N)) := by
      intro r hr
      have hdom : ∀ β ∈ Set.Icc (-K₀ / N) (K₀ / N), ‖R q r β‖ ^ 2 ≤ M := by
        intro β hβ
        have hb := hR_bnd q hq r hr β hβ
        have hsq : ‖R q r β‖ ^ 2 ≤
            (C * (N / K₀) * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (R q r β)]) hb
        have hsq_eq : (C * (N / K₀) * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ)) ^ 2 = M := by
          dsimp [M]
          rw [div_pow, Real.sq_sqrt hq_pos.le]
          ring
        linarith
      have hmono := intervalIntegral.integral_mono_on hle_end (hR_int q hq r hr)
        intervalIntegrable_const hdom
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : K₀ / N - -K₀ / N = 2 * (K₀ / N) := by ring
      rw [hlen] at hmono
      linarith
    have hcard_le : (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hM_nn : 0 ≤ M * (2 * (K₀ / N)) := by
      dsimp [M]; positivity
    calc ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2
        ≤ ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), M * (2 * (K₀ / N)) :=
          Finset.sum_le_sum hper_r
      _ = (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) *
            (M * (2 * (K₀ / N))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (M * (2 * (K₀ / N))) := by gcongr
      _ = 2 * C ^ 2 * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by
          dsimp [M]; field_simp [hq_pos.ne', hN.ne', hK₀.ne']
  have hIco_card : ((Finset.Ico 1 Q₀).card : ℝ) ≤ (Q₀ : ℝ) := by
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le Q₀ 1
  have hterm_nn : 0 ≤ 2 * C ^ 2 * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by positivity
  calc ∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2
      ≤ ∑ _q ∈ Finset.Ico 1 Q₀, 2 * C ^ 2 * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Ico 1 Q₀).card : ℝ) * (2 * C ^ 2 * U ^ 4 * (N / K₀) * Tdelta1 ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q₀ : ℝ) * (2 * C ^ 2 * U ^ 4 * (N / K₀) * Tdelta1 ^ 2) := by gcongr
    _ = 2 * C ^ 2 * (Q₀ : ℝ) * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by ring

/-- **Theorem 7.1 (`thm:IQ0` full symmetric bound, `Apoll19.tex:3905-3995`)**:
Combining the inner band `[-K₀/N, K₀/N]` (`thm_7_1_IQ0_inner`) with the positive tail
`[K₀/N, B q]` (`thm_7_1_IQ0_K0`) and symmetric negative tail `[-B q, -K₀/N]` (via `β ↦ -β`)
yields the complete small-$q$ minor-arc $L^2$ bound
$$
\mathcal{I}_{Q_0, K_0} + \mathcal{I}_{Q_0} \le
  4 C^2 Q_0 U^4 \frac{N}{K_0} T^{2(\delta - 1)}.
$$ -/
theorem thm_7_1_IQ0_full (Q₀ : ℕ) (R : ℕ → ℕ → ℝ → ℂ) (B : ℕ → ℝ)
    (C U N K₀ Tdelta1 : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀)
    (hB : ∀ q ∈ Finset.Ico 1 Q₀, K₀ / N ≤ B q)
    (hR_int_in : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) volume (-K₀ / N) (K₀ / N))
    (hR_int_pos : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) volume (K₀ / N) (B q))
    (hR_int_neg : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) volume (-B q) (-K₀ / N))
    (hR_bnd_in : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (-K₀ / N) (K₀ / N),
        ‖R q r β‖ ≤ C * (N / K₀) * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ))
    (hR_bnd_pos : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (K₀ / N) (B q),
        ‖R q r β‖ ≤ C * U ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * β))
    (hR_bnd_neg : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (-B q) (-K₀ / N),
        ‖R q r β‖ ≤ C * U ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * (-β))) :
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-B q)..(-K₀ / N), ‖R q r β‖ ^ 2) ≤
      4 * C ^ 2 * (Q₀ : ℝ) * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by
  have hin := thm_7_1_IQ0_inner Q₀ R C U N K₀ Tdelta1 hN hK₀ hR_int_in hR_bnd_in
  have hpos := thm_7_1_IQ0_K0 Q₀ R B C U N K₀ Tdelta1 hN hK₀ hB hR_int_pos hR_bnd_pos
  let Rneg : ℕ → ℕ → ℝ → ℂ := fun q r β ↦ R q r (-β)
  have hneg_int : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖Rneg q r β‖ ^ 2) volume (K₀ / N) (B q) := by
    intro q hq r hr
    have h1 := IntervalIntegrable.comp_sub_left (hR_int_neg q hq r hr) 0
    simpa [Rneg, zero_sub, neg_div, neg_neg] using h1.symm
  have hneg_bnd : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (K₀ / N) (B q),
        ‖Rneg q r β‖ ≤ C * U ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * β) := by
    intro q hq r hr β hβ
    have hβ' : -β ∈ Set.Icc (-B q) (-K₀ / N) := by
      rw [Set.mem_Icc] at hβ ⊢
      rw [neg_div]
      exact ⟨by linarith, by linarith⟩
    simpa [Rneg, neg_neg] using hR_bnd_neg q hq r hr (-β) hβ'
  have hneg := thm_7_1_IQ0_K0 Q₀ Rneg B C U N K₀ Tdelta1 hN hK₀ hB hneg_int hneg_bnd
  have hneg_eq :
      (∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-B q)..(-K₀ / N), ‖R q r β‖ ^ 2) =
      (∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (K₀ / N)..(B q), ‖Rneg q r β‖ ^ 2) := by
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hc := intervalIntegral.integral_comp_neg (fun β ↦ ‖R q r (-β)‖ ^ 2)
      (a := -B q) (b := -K₀ / N)
    simp only [neg_neg, neg_div] at hc
    rw [neg_div]
    exact hc
  rw [hneg_eq]
  have hnonneg : 0 ≤ C ^ 2 * (Q₀ : ℝ) * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by positivity
  linarith [hin, hpos, hneg]

/-- **Sections 8–9 Integrated Pair-Sum Dispersion Bound (`thm:IQX`, `thm:IQM`)**:
Integrating `minorArc_pairExpSum_dispersion` over $\beta \in [-B(q), B(q)]$ and summing
over $q \in [Q_1, Q_2)$ bounds the dyadic minor-arc $L^2$ integral by
$\sum_{q \in [Q_1, Q_2)} 2 B(q) (D(q) + O(q))$. -/
theorem minorArc_pairExpSum_integral_bound {ι : Type*} (Q₁ Q₂ : ℕ) (F : Finset ι)
    (B : ℕ → ℝ) (A B_f C_f a n m : ι → ℤ) (w : ℕ → ι → ℝ → ℂ) (u₀ : ℤ)
    (pairBound : ℕ → ι → ι → ℝ) (D_bound O_bound : ℕ → ℝ)
    (hB : ∀ q ∈ Finset.Ico Q₁ Q₂, 0 ≤ B q)
    (hint : ∀ q ∈ Finset.Ico Q₁ Q₂,
      IntervalIntegrable
        (fun β ↦ ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ‖∑ f ∈ F, w q f β * expSumQuad (A f) (B_f f) (C_f f) q ((r : ℤ) * u₀)
            (n f) (m f) * addCharMod q (-(r : ℤ) * a f)‖ ^ 2)
        volume (-B q) (B q))
    (hpair : ∀ q ∈ Finset.Ico Q₁ Q₂, ∀ f ∈ F, ∀ f' ∈ F,
      ‖pairExpSum q q (A f) (B_f f) (C_f f) (a f)
        (A f') (B_f f') (C_f f') (a f') (n f) (m f) (n f') (m f') u₀‖ ≤ pairBound q f f')
    (hdiag : ∀ q ∈ Finset.Ico Q₁ Q₂, ∀ β ∈ Set.Icc (-B q) (B q),
      ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
        ‖w q p.1 β‖ * ‖w q p.2 β‖ * pairBound q p.1 p.2 ≤ D_bound q)
    (hoff : ∀ q ∈ Finset.Ico Q₁ Q₂, ∀ β ∈ Set.Icc (-B q) (B q),
      ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
        ‖w q p.1 β‖ * ‖w q p.2 β‖ * pairBound q p.1 p.2 ≤ O_bound q) :
    ∑ q ∈ Finset.Ico Q₁ Q₂,
      ∫ β in (-B q)..(B q),
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ‖∑ f ∈ F, w q f β * expSumQuad (A f) (B_f f) (C_f f) q ((r : ℤ) * u₀)
            (n f) (m f) * addCharMod q (-(r : ℤ) * a f)‖ ^ 2 ≤
      ∑ q ∈ Finset.Ico Q₁ Q₂, 2 * B q * (D_bound q + O_bound q) := by
  refine Finset.sum_le_sum fun q hq ↦ ?_
  have hBq : 0 ≤ B q := hB q hq
  have hle_on : ∀ β ∈ Set.Icc (-B q) (B q),
      (∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ‖∑ f ∈ F, w q f β * expSumQuad (A f) (B_f f) (C_f f) q ((r : ℤ) * u₀)
          (n f) (m f) * addCharMod q (-(r : ℤ) * a f)‖ ^ 2) ≤
      D_bound q + O_bound q := by
    intro β hβ
    exact minorArc_pairExpSum_dispersion F q A B_f C_f a n m (fun f ↦ w q f β) u₀
      (pairBound q) (D_bound q) (O_bound q) (hpair q hq) (hdiag q hq β hβ) (hoff q hq β hβ)
  calc ∫ β in (-B q)..(B q),
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            ‖∑ f ∈ F, w q f β * expSumQuad (A f) (B_f f) (C_f f) q ((r : ℤ) * u₀)
              (n f) (m f) * addCharMod q (-(r : ℤ) * a f)‖ ^ 2
      ≤ ∫ _β in (-B q)..(B q), (D_bound q + O_bound q) :=
          intervalIntegral.integral_mono_on (by linarith) (hint q hq)
            intervalIntegrable_const hle_on
    _ = (B q - (-B q)) * (D_bound q + O_bound q) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = 2 * B q * (D_bound q + O_bound q) := by ring

private lemma addCharMod_add (q : ℕ) (x y : ℤ) :
    addCharMod q (x + y) = addCharMod q x * addCharMod q y := by
  unfold addCharMod
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma addCharMod_eq_of_dvd {q : ℕ} (hq : 1 ≤ q) {x y : ℤ} (h : (q : ℤ) ∣ x - y) :
    addCharMod q x = addCharMod q y := by
  rcases h with ⟨t, ht⟩
  have hx : x = y + (q : ℤ) * t := by linarith
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hx, addCharMod_add]
  have h1 : addCharMod q ((q : ℤ) * t) = 1 := by
    unfold addCharMod
    trans Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I))
    · congr 1; push_cast; field_simp [hqC]
    · exact Complex.exp_int_mul_two_pi_mul_I t
  rw [h1, mul_one]

private lemma geomSum_addCharMod {q : ℕ} (hq : 1 ≤ q) (d : ℤ) :
    (∑ n ∈ Finset.range q, addCharMod q (n * d)) = if (q : ℤ) ∣ d then (q : ℂ) else 0 := by
  let ζ : ℂ := addCharMod q d
  have hterm : ∀ n : ℕ, addCharMod q ((n : ℤ) * d) = ζ ^ n := by
    intro n
    unfold ζ addCharMod
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  by_cases hd : (q : ℤ) ∣ d
  · simp only [hd, ↓reduceIte]
    have hζ : ζ = 1 := by
      have h1 := addCharMod_eq_of_dvd hq (x := d) (y := 0) (by simpa using hd)
      simpa [ζ, addCharMod] using h1
    simp [hζ]
  · simp only [hd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      unfold ζ addCharMod at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hC : (d : ℂ) = (k : ℂ) * (q : ℂ) := by
        have hmul : 2 * ↑Real.pi * Complex.I * (d : ℂ) =
            (k : ℂ) * (2 * ↑Real.pi * Complex.I) * (q : ℂ) := by
          have hk' : 2 * ↑Real.pi * Complex.I * (d : ℂ) / (q : ℂ) =
              (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
            simpa using hk
          calc 2 * ↑Real.pi * Complex.I * (d : ℂ)
              = (2 * ↑Real.pi * Complex.I * (d : ℂ) / (q : ℂ)) * (q : ℂ) := by
                  field_simp [hqC]
            _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) * (q : ℂ) := by
                  rw [hk']
        exact mul_left_cancel₀ h2pi (by linear_combination hmul)
      have hZ : d = k * (q : ℤ) := by
        have hre := congr_arg Complex.re hC
        simp only [Complex.intCast_re, Complex.mul_re, Complex.natCast_re, Complex.intCast_im,
          Complex.natCast_im, mul_zero, sub_zero] at hre
        exact_mod_cast hre
      exact hd ⟨k, by linarith⟩
    rw [geom_sum_eq hζ_ne]
    have hζq : ζ ^ q = 1 := by
      unfold ζ addCharMod
      rw [← Complex.exp_natCast_mul]
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      trans Complex.exp ((d : ℂ) * (2 * Real.pi * Complex.I))
      · congr 1; field_simp [hqC]
      · exact Complex.exp_int_mul_two_pi_mul_I d
    rw [hζq, sub_self, zero_div]

/-- **Section 9 Incomplete-Sum Completion Identity (`eq:RfuNew`, `Apoll19.tex:4459-4486`)**:
For any $q_0 \ge 1$, quadratic form $f(x, y) = A x^2 + 2 B x y + C y^2$, and finitely
supported weight $W : \mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$ on $S$, the incomplete
exponential sum $\sum_{(x, y) \in S} W(x, y) \, e_{q_0}(r u_0 f(x, y))$ expands exactly
in terms of the discrete Fourier coefficients
$\lambda(n, m) = \sum_{(x, y) \in S} W(x, y) \, e_{q_0}(-n x - m y)$ and the complete
quadratic sums $\mathcal{S}_f(q_0, r u_0; n, m)$. -/
theorem incomplete_sum_completion (q₀ : ℕ) (hq₀ : 1 ≤ q₀)
    (A B C r u₀ : ℤ) (S : Finset (ℤ × ℤ)) (W : ℤ × ℤ → ℂ) :
    ∑ p ∈ S, W p *
        addCharMod q₀ (r * u₀ * (A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2)) =
      ∑ n ∈ Finset.range q₀, ∑ m ∈ Finset.range q₀,
        (∑ p ∈ S, W p * addCharMod q₀ (-((n : ℤ) * p.1) - (m : ℤ) * p.2)) *
          expSumQuad A B C q₀ (r * u₀) n m := by
  have hq₀_ne : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ n m : ℕ,
      (∑ p ∈ S, W p * addCharMod q₀ (-((n : ℤ) * p.1) - (m : ℤ) * p.2)) *
        expSumQuad A B C q₀ (r * u₀) n m =
      ∑ p ∈ S, W p * (1 / (q₀ : ℂ) ^ 2) *
        ∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀,
          addCharMod q₀ (r * u₀ * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
            C * (ℓ : ℤ) ^ 2)) *
          addCharMod q₀ ((n : ℤ) * ((k : ℤ) - p.1)) *
          addCharMod q₀ ((m : ℤ) * ((ℓ : ℤ) - p.2)) := by
    intro n m
    unfold expSumQuad
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    calc W p * addCharMod q₀ (-((n : ℤ) * p.1) - (m : ℤ) * p.2) * ((1 / (q₀ : ℂ) ^ 2) *
          addCharMod q₀ (r * u₀ * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
            C * (ℓ : ℤ) ^ 2) + (n : ℤ) * (k : ℤ) + (m : ℤ) * (ℓ : ℤ)))
        = W p * (1 / (q₀ : ℂ) ^ 2) *
            (addCharMod q₀ (r * u₀ * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
              C * (ℓ : ℤ) ^ 2)) *
              (addCharMod q₀ ((n : ℤ) * (k : ℤ) + (m : ℤ) * (ℓ : ℤ)) *
               addCharMod q₀ (-((n : ℤ) * p.1) - (m : ℤ) * p.2))) := by
          rw [show r * u₀ * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
              C * (ℓ : ℤ) ^ 2) + (n : ℤ) * (k : ℤ) + (m : ℤ) * (ℓ : ℤ) =
              r * u₀ * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
                C * (ℓ : ℤ) ^ 2) + ((n : ℤ) * (k : ℤ) + (m : ℤ) * (ℓ : ℤ)) by ring,
            addCharMod_add]
          ring
      _ = W p * (1 / (q₀ : ℂ) ^ 2) *
            (addCharMod q₀ (r * u₀ * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
              C * (ℓ : ℤ) ^ 2)) *
            addCharMod q₀ ((n : ℤ) * ((k : ℤ) - p.1)) *
            addCharMod q₀ ((m : ℤ) * ((ℓ : ℤ) - p.2))) := by
          rw [← addCharMod_add, show ((n : ℤ) * (k : ℤ) + (m : ℤ) * (ℓ : ℤ)) +
              (-((n : ℤ) * p.1) - (m : ℤ) * p.2) =
              (n : ℤ) * ((k : ℤ) - p.1) + (m : ℤ) * ((ℓ : ℤ) - p.2) by ring,
            addCharMod_add]
          ring
  simp_rw [hterm]
  let F : (ℤ × ℤ) → ℕ → ℕ → ℕ → ℕ → ℂ := fun p n m k ℓ ↦
    W p * (1 / (q₀ : ℂ) ^ 2) *
      (addCharMod q₀ (r * u₀ * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
        C * (ℓ : ℤ) ^ 2)) *
        addCharMod q₀ ((n : ℤ) * ((k : ℤ) - p.1)) *
        addCharMod q₀ ((m : ℤ) * ((ℓ : ℤ) - p.2)))
  have hswap_inner :
      (∑ n ∈ Finset.range q₀, ∑ m ∈ Finset.range q₀, ∑ p ∈ S,
        W p * (1 / (q₀ : ℂ) ^ 2) *
          ∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀,
            addCharMod q₀ (r * u₀ * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
              C * (ℓ : ℤ) ^ 2)) *
            addCharMod q₀ ((n : ℤ) * ((k : ℤ) - p.1)) *
            addCharMod q₀ ((m : ℤ) * ((ℓ : ℤ) - p.2))) =
      ∑ p ∈ S, W p * (1 / (q₀ : ℂ) ^ 2) *
        ∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀,
          addCharMod q₀ (r * u₀ * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
            C * (ℓ : ℤ) ^ 2)) *
          ((∑ n ∈ Finset.range q₀, addCharMod q₀ ((n : ℤ) * ((k : ℤ) - p.1))) *
           (∑ m ∈ Finset.range q₀, addCharMod q₀ ((m : ℤ) * ((ℓ : ℤ) - p.2)))) := by
    calc (∑ n ∈ Finset.range q₀, ∑ m ∈ Finset.range q₀, ∑ p ∈ S,
            W p * (1 / (q₀ : ℂ) ^ 2) *
              ∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀,
                addCharMod q₀ (r * u₀ * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
                  C * (ℓ : ℤ) ^ 2)) *
                addCharMod q₀ ((n : ℤ) * ((k : ℤ) - p.1)) *
                addCharMod q₀ ((m : ℤ) * ((ℓ : ℤ) - p.2)))
        = ∑ n ∈ Finset.range q₀, ∑ m ∈ Finset.range q₀, ∑ p ∈ S,
            ∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀, F p n m k ℓ := by
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦
            Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ n ∈ Finset.range q₀, ∑ p ∈ S, ∑ m ∈ Finset.range q₀,
            ∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀, F p n m k ℓ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p ∈ S, ∑ n ∈ Finset.range q₀, ∑ m ∈ Finset.range q₀,
            ∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀, F p n m k ℓ :=
          Finset.sum_comm
      _ = ∑ p ∈ S, ∑ n ∈ Finset.range q₀, ∑ k ∈ Finset.range q₀,
            ∑ m ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀, F p n m k ℓ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p ∈ S, ∑ n ∈ Finset.range q₀, ∑ k ∈ Finset.range q₀,
            ∑ ℓ ∈ Finset.range q₀, ∑ m ∈ Finset.range q₀, F p n m k ℓ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p ∈ S, ∑ k ∈ Finset.range q₀, ∑ n ∈ Finset.range q₀,
            ∑ ℓ ∈ Finset.range q₀, ∑ m ∈ Finset.range q₀, F p n m k ℓ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p ∈ S, ∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀,
            ∑ n ∈ Finset.range q₀, ∑ m ∈ Finset.range q₀, F p n m k ℓ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p ∈ S, W p * (1 / (q₀ : ℂ) ^ 2) *
            ∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀,
              addCharMod q₀ (r * u₀ * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
                C * (ℓ : ℤ) ^ 2)) *
              ((∑ n ∈ Finset.range q₀, addCharMod q₀ ((n : ℤ) * ((k : ℤ) - p.1))) *
               (∑ m ∈ Finset.range q₀, addCharMod q₀ ((m : ℤ) * ((ℓ : ℤ) - p.2)))) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp only [F]; ring
  rw [hswap_inner]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp_rw [geomSum_addCharMod hq₀]
  let k₀ : ℕ := (p.1 % (q₀ : ℤ)).toNat
  let ℓ₀ : ℕ := (p.2 % (q₀ : ℤ)).toNat
  have hq₀Z : (0 : ℤ) < (q₀ : ℤ) := by exact_mod_cast hq₀
  have hk₀_lt : k₀ < q₀ := by
    have hm := Int.emod_lt_of_pos p.1 hq₀Z
    have hnn : 0 ≤ p.1 % (q₀ : ℤ) := Int.emod_nonneg p.1 hq₀Z.ne'
    omega
  have hℓ₀_lt : ℓ₀ < q₀ := by
    have hm := Int.emod_lt_of_pos p.2 hq₀Z
    have hnn : 0 ≤ p.2 % (q₀ : ℤ) := Int.emod_nonneg p.2 hq₀Z.ne'
    omega
  have hk₀_dvd : (q₀ : ℤ) ∣ (k₀ : ℤ) - p.1 := by
    have hnn : 0 ≤ p.1 % (q₀ : ℤ) := Int.emod_nonneg p.1 hq₀Z.ne'
    have hkZ : (k₀ : ℤ) = p.1 % (q₀ : ℤ) := Int.toNat_of_nonneg hnn
    rw [hkZ]
    exact ⟨-(p.1 / (q₀ : ℤ)), by linarith [Int.mul_ediv_add_emod p.1 (q₀ : ℤ)]⟩
  have hℓ₀_dvd : (q₀ : ℤ) ∣ (ℓ₀ : ℤ) - p.2 := by
    have hnn : 0 ≤ p.2 % (q₀ : ℤ) := Int.emod_nonneg p.2 hq₀Z.ne'
    have hℓZ : (ℓ₀ : ℤ) = p.2 % (q₀ : ℤ) := Int.toNat_of_nonneg hnn
    rw [hℓZ]
    exact ⟨-(p.2 / (q₀ : ℤ)), by linarith [Int.mul_ediv_add_emod p.2 (q₀ : ℤ)]⟩
  have hk_uniq : ∀ k ∈ Finset.range q₀, (q₀ : ℤ) ∣ (k : ℤ) - p.1 → k = k₀ := by
    intro k hk hd
    have hk_lt : k < q₀ := Finset.mem_range.mp hk
    have hdiff : (q₀ : ℤ) ∣ (k : ℤ) - (k₀ : ℤ) := by
      have : (k : ℤ) - (k₀ : ℤ) = ((k : ℤ) - p.1) - ((k₀ : ℤ) - p.1) := by ring
      rw [this]; exact dvd_sub hd hk₀_dvd
    rcases hdiff with ⟨t, ht⟩
    have h1 : -((q₀ : ℤ)) < (k : ℤ) - (k₀ : ℤ) ∧ (k : ℤ) - (k₀ : ℤ) < (q₀ : ℤ) := by omega
    have ht0 : t = 0 := by nlinarith
    subst ht0
    omega
  have hℓ_uniq : ∀ ℓ ∈ Finset.range q₀, (q₀ : ℤ) ∣ (ℓ : ℤ) - p.2 → ℓ = ℓ₀ := by
    intro ℓ hℓ hd
    have hℓ_lt : ℓ < q₀ := Finset.mem_range.mp hℓ
    have hdiff : (q₀ : ℤ) ∣ (ℓ : ℤ) - (ℓ₀ : ℤ) := by
      have : (ℓ : ℤ) - (ℓ₀ : ℤ) = ((ℓ : ℤ) - p.2) - ((ℓ₀ : ℤ) - p.2) := by ring
      rw [this]; exact dvd_sub hd hℓ₀_dvd
    rcases hdiff with ⟨t, ht⟩
    have h1 : -((q₀ : ℤ)) < (ℓ : ℤ) - (ℓ₀ : ℤ) ∧ (ℓ : ℤ) - (ℓ₀ : ℤ) < (q₀ : ℤ) := by omega
    have ht0 : t = 0 := by nlinarith
    subst ht0
    omega
  have hsum_k :
      (∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀,
        addCharMod q₀ (r * u₀ * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) +
          C * (ℓ : ℤ) ^ 2)) *
        ((if (q₀ : ℤ) ∣ (k : ℤ) - p.1 then (q₀ : ℂ) else 0) *
         (if (q₀ : ℤ) ∣ (ℓ : ℤ) - p.2 then (q₀ : ℂ) else 0))) =
      addCharMod q₀ (r * u₀ * (A * (k₀ : ℤ) ^ 2 + 2 * B * (k₀ : ℤ) * (ℓ₀ : ℤ) +
        C * (ℓ₀ : ℤ) ^ 2)) * (q₀ : ℂ) ^ 2 := by
    rw [Finset.sum_eq_single k₀]
    · rw [Finset.sum_eq_single ℓ₀]
      · simp only [hk₀_dvd, hℓ₀_dvd, ↓reduceIte]
        ring
      · intro ℓ hℓ hne
        have hnd : ¬ (q₀ : ℤ) ∣ (ℓ : ℤ) - p.2 := fun h ↦ hne (hℓ_uniq ℓ hℓ h)
        simp [hnd]
      · intro habs; exact False.elim (habs (Finset.mem_range.mpr hℓ₀_lt))
    · intro k hk hne
      have hnd : ¬ (q₀ : ℤ) ∣ (k : ℤ) - p.1 := fun h ↦ hne (hk_uniq k hk h)
      simp [hnd]
    · intro habs; exact False.elim (habs (Finset.mem_range.mpr hk₀_lt))
  rw [hsum_k]
  have hquad_mod :
      addCharMod q₀ (r * u₀ * (A * (k₀ : ℤ) ^ 2 + 2 * B * (k₀ : ℤ) * (ℓ₀ : ℤ) +
        C * (ℓ₀ : ℤ) ^ 2)) =
      addCharMod q₀ (r * u₀ * (A * p.1 ^ 2 + 2 * B * p.1 * p.2 + C * p.2 ^ 2)) := by
    refine addCharMod_eq_of_dvd hq₀ ?_
    rcases hk₀_dvd with ⟨tk, htk⟩
    rcases hℓ₀_dvd with ⟨tℓ, htℓ⟩
    have hk_eq : (k₀ : ℤ) = p.1 + (q₀ : ℤ) * tk := by linarith
    have hℓ_eq : (ℓ₀ : ℤ) = p.2 + (q₀ : ℤ) * tℓ := by linarith
    rw [hk_eq, hℓ_eq]
    refine ⟨r * u₀ * (A * (2 * p.1 * tk + (q₀ : ℤ) * tk ^ 2) +
      2 * B * (p.1 * tℓ + p.2 * tk + (q₀ : ℤ) * tk * tℓ) +
      C * (2 * p.2 * tℓ + (q₀ : ℤ) * tℓ ^ 2)), ?_⟩
    ring
  rw [hquad_mod]
  field_simp [hq₀_ne]

/-- Cauchy–Schwarz bound for complex finite sums:
$\|\sum_{u \in S} g(u)\|^2 \le |S| \sum_{u \in S} \|g(u)\|^2$. -/
theorem norm_sum_sq_le_card_mul_sum_sq {α : Type*} (S : Finset α) (g : α → ℂ) :
    ‖∑ u ∈ S, g u‖ ^ 2 ≤ (S.card : ℝ) * ∑ u ∈ S, ‖g u‖ ^ 2 := by
  have htri : ‖∑ u ∈ S, g u‖ ≤ ∑ u ∈ S, ‖g u‖ := norm_sum_le S g
  have hsq : ‖∑ u ∈ S, g u‖ ^ 2 ≤ (∑ u ∈ S, ‖g u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun u ↦ ‖g u‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hsq.trans hcs

/-- **Sections 8–9 General-Modulus Pair-Sum Dispersion Bound (`eq:IQbnd2`)**:
Generalizes `minorArc_pairExpSum_dispersion` to separate modulus $q$ (for the additive
character $e_q(-r a_f)$) and $q_0 \mid q$ (for the quadratic sum $\mathcal{S}_f(q_0, r u_0)$). -/
theorem minorArc_pairExpSum_dispersion_mod {ι : Type*} (F : Finset ι)
    (q q₀ : ℕ) (A B C a n m : ι → ℤ) (w : ι → ℂ) (u₀ : ℤ)
    (pairBound : ι → ι → ℝ) (D_bound O_bound : ℝ)
    (hpair : ∀ f ∈ F, ∀ f' ∈ F,
      ‖pairExpSum q q₀ (A f) (B f) (C f) (a f) (A f') (B f') (C f') (a f')
        (n f) (m f) (n f') (m f') u₀‖ ≤ pairBound f f')
    (hdiag : ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
      ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2 ≤ D_bound)
    (hoff : ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
      ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2 ≤ O_bound) :
    ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ‖∑ f ∈ F, w f * expSumQuad (A f) (B f) (C f) q₀ ((r : ℤ) * u₀) (n f) (m f) *
        addCharMod q (-(r : ℤ) * a f)‖ ^ 2 ≤ D_bound + O_bound := by
  let R := (Finset.range q).filter (fun r ↦ Nat.Coprime r q)
  let c : ι → ℕ → ℂ := fun f r ↦
    w f * expSumQuad (A f) (B f) (C f) q₀ ((r : ℤ) * u₀) (n f) (m f) *
      addCharMod q (-(r : ℤ) * a f)
  refine minorArc_dispersion_norm_bound F R a c
    (fun f f' ↦ ‖w f‖ * ‖w f'‖ * pairBound f f') D_bound O_bound ?_ hdiag hoff
  intro f hf f' hf'
  have hsum_eq :
      ∑ r ∈ R, c f r * starRingEnd ℂ (c f' r) =
        w f * starRingEnd ℂ (w f') *
          pairExpSum q q₀ (A f) (B f) (C f) (a f) (A f') (B f') (C f') (a f')
            (n f) (m f) (n f') (m f') u₀ := by
    unfold pairExpSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [c]
    have hconj_add : starRingEnd ℂ (addCharMod q (-(r : ℤ) * a f')) =
        addCharMod q ((r : ℤ) * a f') := by
      unfold addCharMod
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, map_natCast, map_ofNat]
      push_cast
      ring
    have hadd_mul : addCharMod q (-(r : ℤ) * a f) * addCharMod q ((r : ℤ) * a f') =
        addCharMod q ((r : ℤ) * (a f' - a f)) := by
      unfold addCharMod
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [map_mul, map_mul, hconj_add]
    calc w f * expSumQuad (A f) (B f) (C f) q₀ (↑r * u₀) (n f) (m f) *
          addCharMod q (-(r : ℤ) * a f) *
          (starRingEnd ℂ (w f') *
            starRingEnd ℂ (expSumQuad (A f') (B f') (C f') q₀ (↑r * u₀) (n f') (m f')) *
            addCharMod q ((r : ℤ) * a f'))
        = w f * starRingEnd ℂ (w f') *
            (expSumQuad (A f) (B f) (C f) q₀ (↑r * u₀) (n f) (m f) *
              starRingEnd ℂ (expSumQuad (A f') (B f') (C f') q₀ (↑r * u₀) (n f') (m f')) *
              (addCharMod q (-(r : ℤ) * a f) * addCharMod q ((r : ℤ) * a f'))) := by ring
      _ = w f * starRingEnd ℂ (w f') *
            (expSumQuad (A f) (B f) (C f) q₀ (↑r * u₀) (n f) (m f) *
              starRingEnd ℂ (expSumQuad (A f') (B f') (C f') q₀ (↑r * u₀) (n f') (m f')) *
              addCharMod q ((r : ℤ) * (a f' - a f))) := by rw [hadd_mul]
  rw [hsum_eq, norm_mul, norm_mul, Complex.norm_conj]
  have h1 := hpair f hf f' hf'
  have hw : 0 ≤ ‖w f‖ * ‖w f'‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left h1 hw

/-- **Section 9 Incomplete-Sum Cauchy–Schwarz + Dispersion Bound (`eq:cRsq2`–`eq:IQbnd2`)**:
Combines `norm_sum_sq_le_card_mul_sum_sq` in the auxiliary variable $u \in U_{\mathrm{set}}$,
`incomplete_sum_completion` (`eq:RfuNew`), and `minorArc_pairExpSum_dispersion_mod` over
$(f, n, m) \in F \times [0, q_0)^2$. -/
theorem incomplete_sum_dispersion {ι ν : Type*} (U_set : Finset ν) (F : Finset ι)
    (q q₀ : ℕ) (hq₀ : 1 ≤ q₀) (A B C a : ι → ℤ)
    (S : ι → ν → Finset (ℤ × ℤ)) (W : ι → ν → ℤ × ℤ → ℂ) (w_f : ι → ν → ℂ) (u₀ : ℤ)
    (D_bound O_bound : ν → ℝ)
    (pairBound : ν → (ι × ℕ × ℕ) → (ι × ℕ × ℕ) → ℝ)
    (hpair : ∀ u ∈ U_set, ∀ x ∈ F ×ˢ (Finset.range q₀ ×ˢ Finset.range q₀),
      ∀ y ∈ F ×ˢ (Finset.range q₀ ×ˢ Finset.range q₀),
      ‖pairExpSum q q₀ (A x.1) (B x.1) (C x.1) (a x.1)
        (A y.1) (B y.1) (C y.1) (a y.1) (x.2.1 : ℤ) (x.2.2 : ℤ) (y.2.1 : ℤ) (y.2.2 : ℤ) u₀‖ ≤
        pairBound u x y)
    (hdiag : ∀ u ∈ U_set,
      ∑ p ∈ ((F ×ˢ (Finset.range q₀ ×ˢ Finset.range q₀)) ×ˢ
          (F ×ˢ (Finset.range q₀ ×ˢ Finset.range q₀))).filter (fun p ↦ a p.1.1 = a p.2.1),
        ‖w_f p.1.1 u * ∑ xy ∈ S p.1.1 u, W p.1.1 u xy *
            addCharMod q₀ (-((p.1.2.1 : ℤ) * xy.1) - (p.1.2.2 : ℤ) * xy.2)‖ *
          ‖w_f p.2.1 u * ∑ xy ∈ S p.2.1 u, W p.2.1 u xy *
            addCharMod q₀ (-((p.2.2.1 : ℤ) * xy.1) - (p.2.2.2 : ℤ) * xy.2)‖ *
          pairBound u p.1 p.2 ≤ D_bound u)
    (hoff : ∀ u ∈ U_set,
      ∑ p ∈ ((F ×ˢ (Finset.range q₀ ×ˢ Finset.range q₀)) ×ˢ
          (F ×ˢ (Finset.range q₀ ×ˢ Finset.range q₀))).filter (fun p ↦ a p.1.1 ≠ a p.2.1),
        ‖w_f p.1.1 u * ∑ xy ∈ S p.1.1 u, W p.1.1 u xy *
            addCharMod q₀ (-((p.1.2.1 : ℤ) * xy.1) - (p.1.2.2 : ℤ) * xy.2)‖ *
          ‖w_f p.2.1 u * ∑ xy ∈ S p.2.1 u, W p.2.1 u xy *
            addCharMod q₀ (-((p.2.2.1 : ℤ) * xy.1) - (p.2.2.2 : ℤ) * xy.2)‖ *
          pairBound u p.1 p.2 ≤ O_bound u) :
    ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ‖∑ u ∈ U_set, ∑ f ∈ F, w_f f u * addCharMod q (-(r : ℤ) * a f) *
        ∑ xy ∈ S f u, W f u xy *
          addCharMod q₀ ((r : ℤ) * u₀ *
            (A f * xy.1 ^ 2 + 2 * B f * xy.1 * xy.2 + C f * xy.2 ^ 2))‖ ^ 2 ≤
      (U_set.card : ℝ) * ∑ u ∈ U_set, (D_bound u + O_bound u) := by
  let R := (Finset.range q).filter (fun r ↦ Nat.Coprime r q)
  have hcs : ∀ r ∈ R,
      ‖∑ u ∈ U_set, ∑ f ∈ F, w_f f u * addCharMod q (-(r : ℤ) * a f) *
        ∑ xy ∈ S f u, W f u xy *
          addCharMod q₀ ((r : ℤ) * u₀ *
            (A f * xy.1 ^ 2 + 2 * B f * xy.1 * xy.2 + C f * xy.2 ^ 2))‖ ^ 2 ≤
      (U_set.card : ℝ) * ∑ u ∈ U_set,
        ‖∑ f ∈ F, w_f f u * addCharMod q (-(r : ℤ) * a f) *
          ∑ xy ∈ S f u, W f u xy *
            addCharMod q₀ ((r : ℤ) * u₀ *
              (A f * xy.1 ^ 2 + 2 * B f * xy.1 * xy.2 + C f * xy.2 ^ 2))‖ ^ 2 := by
    intro r _
    exact norm_sum_sq_le_card_mul_sum_sq U_set _
  calc ∑ r ∈ R,
          ‖∑ u ∈ U_set, ∑ f ∈ F, w_f f u * addCharMod q (-(r : ℤ) * a f) *
            ∑ xy ∈ S f u, W f u xy *
              addCharMod q₀ ((r : ℤ) * u₀ *
                (A f * xy.1 ^ 2 + 2 * B f * xy.1 * xy.2 + C f * xy.2 ^ 2))‖ ^ 2
      ≤ ∑ r ∈ R, (U_set.card : ℝ) * ∑ u ∈ U_set,
          ‖∑ f ∈ F, w_f f u * addCharMod q (-(r : ℤ) * a f) *
            ∑ xy ∈ S f u, W f u xy *
              addCharMod q₀ ((r : ℤ) * u₀ *
                (A f * xy.1 ^ 2 + 2 * B f * xy.1 * xy.2 + C f * xy.2 ^ 2))‖ ^ 2 :=
          Finset.sum_le_sum hcs
    _ = (U_set.card : ℝ) * ∑ u ∈ U_set, ∑ r ∈ R,
          ‖∑ f ∈ F, w_f f u * addCharMod q (-(r : ℤ) * a f) *
            ∑ xy ∈ S f u, W f u xy *
              addCharMod q₀ ((r : ℤ) * u₀ *
                (A f * xy.1 ^ 2 + 2 * B f * xy.1 * xy.2 + C f * xy.2 ^ 2))‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (U_set.card : ℝ) * ∑ u ∈ U_set, (D_bound u + O_bound u) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu ↦ ?_)
            (Nat.cast_nonneg _)
          let F' := F ×ˢ (Finset.range q₀ ×ˢ Finset.range q₀)
          have hrew : ∀ r ∈ R,
              (∑ f ∈ F, w_f f u * addCharMod q (-(r : ℤ) * a f) *
                ∑ xy ∈ S f u, W f u xy *
                  addCharMod q₀ ((r : ℤ) * u₀ *
                    (A f * xy.1 ^ 2 + 2 * B f * xy.1 * xy.2 + C f * xy.2 ^ 2))) =
              ∑ x ∈ F',
                (w_f x.1 u * ∑ xy ∈ S x.1 u, W x.1 u xy *
                  addCharMod q₀ (-((x.2.1 : ℤ) * xy.1) - (x.2.2 : ℤ) * xy.2)) *
                expSumQuad (A x.1) (B x.1) (C x.1) q₀ ((r : ℤ) * u₀)
                  (x.2.1 : ℤ) (x.2.2 : ℤ) *
                addCharMod q (-(r : ℤ) * a x.1) := by
            intro r _
            have hcomp : ∀ f ∈ F,
                w_f f u * addCharMod q (-(r : ℤ) * a f) *
                  ∑ xy ∈ S f u, W f u xy *
                    addCharMod q₀ ((r : ℤ) * u₀ *
                      (A f * xy.1 ^ 2 + 2 * B f * xy.1 * xy.2 + C f * xy.2 ^ 2)) =
                ∑ n ∈ Finset.range q₀, ∑ m ∈ Finset.range q₀,
                  (w_f f u * ∑ xy ∈ S f u, W f u xy *
                    addCharMod q₀ (-((n : ℤ) * xy.1) - (m : ℤ) * xy.2)) *
                  expSumQuad (A f) (B f) (C f) q₀ ((r : ℤ) * u₀) n m *
                  addCharMod q (-(r : ℤ) * a f) := by
              intro f _
              rw [incomplete_sum_completion q₀ hq₀ (A f) (B f) (C f) (r : ℤ) u₀ (S f u) (W f u)]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              ring
            rw [Finset.sum_congr rfl hcomp]
            dsimp only [F']
            symm
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [Finset.sum_product]
          have hsum_eq :
              (∑ r ∈ R,
                ‖∑ f ∈ F, w_f f u * addCharMod q (-(r : ℤ) * a f) *
                  ∑ xy ∈ S f u, W f u xy *
                    addCharMod q₀ ((r : ℤ) * u₀ *
                      (A f * xy.1 ^ 2 + 2 * B f * xy.1 * xy.2 + C f * xy.2 ^ 2))‖ ^ 2) =
              ∑ r ∈ R,
                ‖∑ x ∈ F',
                  (w_f x.1 u * ∑ xy ∈ S x.1 u, W x.1 u xy *
                    addCharMod q₀ (-((x.2.1 : ℤ) * xy.1) - (x.2.2 : ℤ) * xy.2)) *
                  expSumQuad (A x.1) (B x.1) (C x.1) q₀ ((r : ℤ) * u₀)
                    (x.2.1 : ℤ) (x.2.2 : ℤ) *
                  addCharMod q (-(r : ℤ) * a x.1)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [hrew r hr]
          rw [hsum_eq]
          exact minorArc_pairExpSum_dispersion_mod F' q q₀
            (fun x ↦ A x.1) (fun x ↦ B x.1) (fun x ↦ C x.1) (fun x ↦ a x.1)
            (fun x ↦ (x.2.1 : ℤ)) (fun x ↦ (x.2.2 : ℤ))
            (fun x ↦ w_f x.1 u * ∑ xy ∈ S x.1 u, W x.1 u xy *
              addCharMod q₀ (-((x.2.1 : ℤ) * xy.1) - (x.2.2 : ℤ) * xy.2))
            u₀ (pairBound u) (D_bound u) (O_bound u)
            (hpair u hu) (hdiag u hu) (hoff u hu)

/-- At $q_0 = 1$, the complete quadratic exponential sum $\mathcal{S}_f(1, r; n, m)$ equals $1$. -/
theorem expSumQuad_one (A B C r n m : ℤ) :
    expSumQuad A B C 1 r n m = 1 := by
  unfold expSumQuad
  simp only [Nat.cast_one, div_one, Finset.range_one, Finset.sum_singleton,
    CharP.cast_eq_zero, sq, mul_zero, add_zero, one_mul]
  have h1 : addCharMod 1 0 = 1 := by
    unfold addCharMod
    simp
  exact h1

/-- When $q_0 = 1$, the pair exponential sum $\mathcal{S}(q, 1, f, f'; u_0)$ reduces exactly
to the Ramanujan sum $c_q(a' - a)$. -/
theorem pairExpSum_q0_one_eq_ramanujanSum (q : ℕ)
    (A B C a A' B' C' a' n m n' m' u₀ : ℤ) :
    pairExpSum q 1 A B C a A' B' C' a' n m n' m' u₀ = ramanujanSum q (a' - a) := by
  unfold pairExpSum ramanujanSum addCharMod
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hq1 : expSumQuad A B C 1 ((r : ℤ) * u₀) n m = 1 := expSumQuad_one _ _ _ _ _ _
  have hq2 : expSumQuad A' B' C' 1 ((r : ℤ) * u₀) n' m' = 1 := expSumQuad_one _ _ _ _ _ _
  change expSumQuad A B C 1 ((r : ℤ) * u₀) n m *
      starRingEnd ℂ (expSumQuad A' B' C' 1 ((r : ℤ) * u₀) n' m') *
      Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * (a' - a) : ℤ) : ℝ) / (q : ℝ)) =
    Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * (a' - a) : ℤ) : ℝ) / (q : ℝ))
  rw [hq1, hq2, map_one, one_mul, one_mul]

/-- Off-diagonal Ramanujan-sum GCD bound at $q_0 = 1$:
$|\mathcal{S}(q, 1, f, f'; u_0)| \le \gcd(q, |a' - a|)$ for all $q \ge 1$. -/
theorem norm_pairExpSum_q0_one_le_gcd {q : ℕ} (hq : 1 ≤ q)
    (A B C a A' B' C' a' n m n' m' u₀ : ℤ) :
    ‖pairExpSum q 1 A B C a A' B' C' a' n m n' m' u₀‖ ≤
      (Nat.gcd q (a' - a).natAbs : ℝ) := by
  rw [pairExpSum_q0_one_eq_ramanujanSum]
  exact ramanujanSum_norm_le_gcd q hq (a' - a)

private lemma expSumQuad_mod_eq {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (A B C : ℤ)
    {r₁ r₂ : ℤ} (h : (q₀ : ℤ) ∣ r₁ - r₂) (n m : ℤ) :
    expSumQuad A B C q₀ r₁ n m = expSumQuad A B C q₀ r₂ n m := by
  unfold expSumQuad
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  refine addCharMod_eq_of_dvd hq₀ ?_
  rcases h with ⟨t, ht⟩
  refine ⟨t * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) + C * (ℓ : ℤ) ^ 2), ?_⟩
  linear_combination (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) + C * (ℓ : ℤ) ^ 2) * ht

/-- **CRT Factorization of Pair Exponential Sums (`Apoll19.tex`, Sections 8–9)**:
When $q = q_0 u_0$ with $\gcd(q_0, u_0) = 1$, $\mathcal{S}(q_0 u_0, q_0, f, f'; u_0)$ factors
into a $q_0$-part (with argument $r_0 u_0^2$) times the Ramanujan sum $c_{u_0}(a' - a)$. -/
theorem pairExpSum_mul_coprime_ramanujan {q₀ u₀ : ℕ} (hq₀ : 1 ≤ q₀) (hu₀ : 1 ≤ u₀)
    (hcop : Nat.Coprime q₀ u₀) (A B C a A' B' C' a' n m n' m' : ℤ) :
    pairExpSum (q₀ * u₀) q₀ A B C a A' B' C' a' n m n' m' (u₀ : ℤ) =
      pairExpSum q₀ q₀ A B C a A' B' C' a' n m n' m' ((u₀ : ℤ) ^ 2) *
        ramanujanSum u₀ (a' - a) := by
  let S₁ := (Finset.range q₀).filter (fun r ↦ Nat.Coprime r q₀)
  let S₂ := (Finset.range u₀).filter (fun r ↦ Nat.Coprime r u₀)
  let S₁₂ := (Finset.range (q₀ * u₀)).filter (fun r ↦ Nat.Coprime r (q₀ * u₀))
  let f : ℕ × ℕ → ℕ := fun p ↦ (p.1 * u₀ + p.2 * q₀) % (q₀ * u₀)
  have hq₁₂_pos : 0 < q₀ * u₀ := Nat.mul_pos hq₀ hu₀
  have hsub : (S₁ ×ˢ S₂).image f ⊆ S₁₂ := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨r₁, r₂⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨hr₁, hr₂⟩
    have hc₁ : Nat.Coprime r₁ q₀ := (Finset.mem_filter.mp hr₁).2
    have hc₂ : Nat.Coprime r₂ u₀ := (Finset.mem_filter.mp hr₂).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq₁₂_pos), ?_⟩
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_
    have hp_sum : p ∣ r₁ * u₀ + r₂ * q₀ := by
      rw [← Nat.mod_add_div (r₁ * u₀ + r₂ * q₀) (q₀ * u₀)]
      exact dvd_add hp1 (dvd_mul_of_dvd_left hp2 _)
    rcases hp.dvd_mul.mp hp2 with hpq₀ | hpu₀
    · have hp_dvd : p ∣ r₁ * u₀ := by
        have hsub_dvd : p ∣ (r₁ * u₀ + r₂ * q₀) - r₂ * q₀ :=
          Nat.dvd_sub hp_sum (dvd_mul_of_dvd_right hpq₀ r₂)
        simpa using hsub_dvd
      rcases hp.dvd_mul.mp hp_dvd with hpr₁ | hpu₀'
      · exact hp.not_dvd_one (hc₁.gcd_eq_one ▸ Nat.dvd_gcd hpr₁ hpq₀)
      · exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpq₀ hpu₀')
    · have hp_dvd : p ∣ r₂ * q₀ := by
        have hsub_dvd : p ∣ (r₁ * u₀ + r₂ * q₀) - r₁ * u₀ :=
          Nat.dvd_sub hp_sum (dvd_mul_of_dvd_right hpu₀ r₁)
        simpa using hsub_dvd
      rcases hp.dvd_mul.mp hp_dvd with hpr₂ | hpq₀'
      · exact hp.not_dvd_one (hc₂.gcd_eq_one ▸ Nat.dvd_gcd hpr₂ hpu₀)
      · exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpq₀' hpu₀)
  have hinj : Set.InjOn f (S₁ ×ˢ S₂ : Finset (ℕ × ℕ)) := by
    rintro ⟨r₁, r₂⟩ h1 ⟨s₁, s₂⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨hr₁, hr₂⟩
    rcases Finset.mem_product.mp h2 with ⟨hs₁, hs₂⟩
    have hr₁_lt : r₁ < q₀ := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have hr₂_lt : r₂ < u₀ := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have hs₁_lt : s₁ < q₀ := Finset.mem_range.mp (Finset.mem_filter.mp hs₁).1
    have hs₂_lt : s₂ < u₀ := Finset.mem_range.mp (Finset.mem_filter.mp hs₂).1
    have hdvd : (q₀ : ℤ) * (u₀ : ℤ) ∣ (r₁ * u₀ + r₂ * q₀ : ℤ) - (s₁ * u₀ + s₂ * q₀ : ℤ) := by
      have hdiv_r : (f (r₁, r₂) : ℤ) + (q₀ : ℤ) * (u₀ : ℤ) *
          (((r₁ * u₀ + r₂ * q₀) / (q₀ * u₀) : ℕ) : ℤ) = (r₁ * u₀ + r₂ * q₀ : ℤ) := by
        exact_mod_cast Nat.mod_add_div (r₁ * u₀ + r₂ * q₀) (q₀ * u₀)
      have hdiv_s : (f (s₁, s₂) : ℤ) + (q₀ : ℤ) * (u₀ : ℤ) *
          (((s₁ * u₀ + s₂ * q₀) / (q₀ * u₀) : ℕ) : ℤ) = (s₁ * u₀ + s₂ * q₀ : ℤ) := by
        exact_mod_cast Nat.mod_add_div (s₁ * u₀ + s₂ * q₀) (q₀ * u₀)
      have hfeqZ : (f (r₁, r₂) : ℤ) = (f (s₁, s₂) : ℤ) := by exact_mod_cast heq
      refine ⟨(((r₁ * u₀ + r₂ * q₀) / (q₀ * u₀) : ℕ) : ℤ) -
          (((s₁ * u₀ + s₂ * q₀) / (q₀ * u₀) : ℕ) : ℤ), ?_⟩
      linarith
    have hdvd1 : (q₀ : ℤ) ∣ ((r₁ : ℤ) - (s₁ : ℤ)) * (u₀ : ℤ) := by
      have h1 : (q₀ : ℤ) ∣ (r₁ * u₀ + r₂ * q₀ : ℤ) - (s₁ * u₀ + s₂ * q₀ : ℤ) :=
        (dvd_mul_right (q₀ : ℤ) (u₀ : ℤ)).trans (by simpa using hdvd)
      have heq1 : (r₁ * u₀ + r₂ * q₀ : ℤ) - (s₁ * u₀ + s₂ * q₀ : ℤ) =
          ((r₁ : ℤ) - (s₁ : ℤ)) * (u₀ : ℤ) + ((r₂ : ℤ) - (s₂ : ℤ)) * (q₀ : ℤ) := by ring
      rw [heq1] at h1
      exact (dvd_add_left (dvd_mul_left (q₀ : ℤ) _)).mp h1
    have hcopZ : IsCoprime (q₀ : ℤ) (u₀ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have h1_eq : r₁ = s₁ := by
      have hd : (q₀ : ℤ) ∣ (r₁ : ℤ) - (s₁ : ℤ) := hcopZ.dvd_of_dvd_mul_right hdvd1
      rcases hd with ⟨t, ht⟩
      have hlt : |(r₁ : ℤ) - (s₁ : ℤ)| < q₀ := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
      have ht0 : t = 0 := by
        by_contra hne
        have h1t : 1 ≤ |t| := Int.one_le_abs hne
        have : (q₀ : ℤ) ≤ |(r₁ : ℤ) - (s₁ : ℤ)| := by
          rw [ht, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ q₀)]
          nlinarith
        omega
      subst ht0
      omega
    have hdvd2 : (u₀ : ℤ) ∣ ((r₂ : ℤ) - (s₂ : ℤ)) * (q₀ : ℤ) := by
      have h1 : (u₀ : ℤ) ∣ (r₁ * u₀ + r₂ * q₀ : ℤ) - (s₁ * u₀ + s₂ * q₀ : ℤ) :=
        (dvd_mul_left (u₀ : ℤ) (q₀ : ℤ)).trans (by simpa using hdvd)
      have heq1 : (r₁ * u₀ + r₂ * q₀ : ℤ) - (s₁ * u₀ + s₂ * q₀ : ℤ) =
          ((r₁ : ℤ) - (s₁ : ℤ)) * (u₀ : ℤ) + ((r₂ : ℤ) - (s₂ : ℤ)) * (q₀ : ℤ) := by ring
      rw [heq1] at h1
      exact (dvd_add_right (dvd_mul_left (u₀ : ℤ) _)).mp h1
    have h2_eq : r₂ = s₂ := by
      have hd : (u₀ : ℤ) ∣ (r₂ : ℤ) - (s₂ : ℤ) := hcopZ.symm.dvd_of_dvd_mul_right hdvd2
      rcases hd with ⟨t, ht⟩
      have hlt : |(r₂ : ℤ) - (s₂ : ℤ)| < u₀ := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
      have ht0 : t = 0 := by
        by_contra hne
        have h1t : 1 ≤ |t| := Int.one_le_abs hne
        have : (u₀ : ℤ) ≤ |(r₂ : ℤ) - (s₂ : ℤ)| := by
          rw [ht, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ u₀)]
          nlinarith
        omega
      subst ht0
      omega
    exact Prod.ext h1_eq h2_eq
  have hcard : ((S₁ ×ˢ S₂).image f).card = S₁₂.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product]
    have hS₁ : S₁.card = Nat.totient q₀ := by
      simp [S₁, Nat.totient_eq_card_coprime, Nat.coprime_comm]
    have hS₂ : S₂.card = Nat.totient u₀ := by
      simp [S₂, Nat.totient_eq_card_coprime, Nat.coprime_comm]
    have hS₁₂ : S₁₂.card = Nat.totient (q₀ * u₀) := by
      simp [S₁₂, Nat.totient_eq_card_coprime, Nat.coprime_comm]
    rw [hS₁, hS₂, hS₁₂, Nat.totient_mul hcop]
  have himg : (S₁ ×ˢ S₂).image f = S₁₂ := Finset.eq_of_subset_of_card_le hsub (by omega)
  unfold pairExpSum ramanujanSum
  change (∑ r ∈ S₁₂, expSumQuad A B C q₀ ((r : ℤ) * (u₀ : ℤ)) n m *
      starRingEnd ℂ (expSumQuad A' B' C' q₀ ((r : ℤ) * (u₀ : ℤ)) n' m') *
      addCharMod (q₀ * u₀) ((r : ℤ) * (a' - a))) =
    (∑ r₁ ∈ S₁, expSumQuad A B C q₀ ((r₁ : ℤ) * ((u₀ : ℤ) ^ 2)) n m *
      starRingEnd ℂ (expSumQuad A' B' C' q₀ ((r₁ : ℤ) * ((u₀ : ℤ) ^ 2)) n' m') *
      addCharMod q₀ ((r₁ : ℤ) * (a' - a))) *
    (∑ r₂ ∈ S₂,
      Complex.exp (2 * Real.pi * Complex.I * (((r₂ : ℤ) * (a' - a) : ℤ) : ℝ) / (u₀ : ℝ)))
  rw [← himg, Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  let k : ℤ := (((r₁ * u₀ + r₂ * q₀) / (q₀ * u₀) : ℕ) : ℤ)
  have hdiv : (r₁ : ℤ) * (u₀ : ℤ) + (r₂ : ℤ) * (q₀ : ℤ) =
      (f (r₁, r₂) : ℤ) + ((q₀ : ℤ) * (u₀ : ℤ)) * k := by
    dsimp only [f, k]
    exact_mod_cast (Nat.mod_add_div (r₁ * u₀ + r₂ * q₀) (q₀ * u₀)).symm
  have hq_dvd : (q₀ : ℤ) ∣ (f (r₁, r₂) : ℤ) * (u₀ : ℤ) - (r₁ : ℤ) * (u₀ : ℤ) ^ 2 := by
    refine ⟨(r₂ : ℤ) * (u₀ : ℤ) - (u₀ : ℤ) ^ 2 * k, ?_⟩
    linear_combination -(u₀ : ℤ) * hdiv
  have hS1 : expSumQuad A B C q₀ ((f (r₁, r₂) : ℤ) * (u₀ : ℤ)) n m =
      expSumQuad A B C q₀ ((r₁ : ℤ) * (u₀ : ℤ) ^ 2) n m :=
    expSumQuad_mod_eq hq₀ A B C hq_dvd n m
  have hS2 : expSumQuad A' B' C' q₀ ((f (r₁, r₂) : ℤ) * (u₀ : ℤ)) n' m' =
      expSumQuad A' B' C' q₀ ((r₁ : ℤ) * (u₀ : ℤ) ^ 2) n' m' :=
    expSumQuad_mod_eq hq₀ A' B' C' hq_dvd n' m'
  have hmod_exp : addCharMod (q₀ * u₀) ((f (r₁, r₂) : ℤ) * (a' - a)) =
      addCharMod q₀ ((r₁ : ℤ) * (a' - a)) *
        Complex.exp (2 * Real.pi * Complex.I * (((r₂ : ℤ) * (a' - a) : ℤ) : ℝ) / (u₀ : ℝ)) := by
    unfold addCharMod
    have hq₀C : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hu₀C : (u₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hf_eq : ((f (r₁, r₂) : ℕ) : ℂ) =
        (r₁ : ℂ) * (u₀ : ℂ) + (r₂ : ℂ) * (q₀ : ℂ) - (q₀ : ℂ) * (u₀ : ℂ) * (k : ℂ) := by
      have hZ : (f (r₁, r₂) : ℤ) = (r₁ : ℤ) * (u₀ : ℤ) + (r₂ : ℤ) * (q₀ : ℤ) -
          (q₀ : ℤ) * (u₀ : ℤ) * k := by linear_combination -hdiv
      exact_mod_cast hZ
    trans Complex.exp
        (2 * ↑Real.pi * Complex.I * (((r₁ : ℤ) * (a' - a) : ℤ) : ℝ) / (q₀ : ℝ) +
         2 * ↑Real.pi * Complex.I * (((r₂ : ℤ) * (a' - a) : ℤ) : ℝ) / (u₀ : ℝ) -
         ((k * (a' - a) : ℤ) : ℂ) * (2 * Real.pi * Complex.I))
    · congr 1
      push_cast
      rw [hf_eq]
      field_simp [hq₀C, hu₀C]
    · rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, Complex.exp_add]
      push_cast
      rfl
  rw [hS1, hS2, hmod_exp]
  ring

/-- **Sections 8–9 Off-Diagonal Pair-Sum Bound (`Apoll19.tex`)**:
When $q = q_0 u_0$ with $\gcd(q_0, u_0) = 1$,
$$|\mathcal{S}(q_0 u_0, q_0, f, f'; u_0)| \le q_0 \cdot \gcd(u_0, |a' - a|).$$ -/
theorem norm_pairExpSum_mul_coprime_le {q₀ u₀ : ℕ} (hq₀ : 1 ≤ q₀) (hu₀ : 1 ≤ u₀)
    (hcop : Nat.Coprime q₀ u₀) (A B C a A' B' C' a' n m n' m' : ℤ) :
    ‖pairExpSum (q₀ * u₀) q₀ A B C a A' B' C' a' n m n' m' (u₀ : ℤ)‖ ≤
      (q₀ : ℝ) * (Nat.gcd u₀ (a' - a).natAbs : ℝ) := by
  rw [pairExpSum_mul_coprime_ramanujan hq₀ hu₀ hcop, norm_mul]
  have h1 := norm_pairExpSum_le_card q₀ hq₀ A B C a A' B' C' a' n m n' m' ((u₀ : ℤ) ^ 2)
  have h2 := ramanujanSum_norm_le_gcd u₀ hu₀ (a' - a)
  exact mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)

/-- **Divisor-Weighted GCD Average Bound (`Apoll19.tex`, Sections 8–9)**:
For any $u_0 \ge 1$ and $L \in \mathbb{N}$,
$$\sum_{k = 1}^{L} \gcd(u_0, k) \le d(u_0) \cdot L,$$
giving the $u_0 / d(u_0)$ off-diagonal Ramanujan-sum saving over the trivial bound $u_0 L$. -/
theorem sum_gcd_Icc_le_divisors_mul {u₀ : ℕ} (hu₀ : 1 ≤ u₀) (L : ℕ) :
    ∑ k ∈ Finset.Icc 1 L, Nat.gcd u₀ k ≤ u₀.divisors.card * L := by
  have hpart :
      ∑ k ∈ Finset.Icc 1 L, Nat.gcd u₀ k =
        ∑ d ∈ u₀.divisors, d * ((Finset.Icc 1 L).filter (fun k ↦ Nat.gcd u₀ k = d)).card := by
    have hbij : Finset.Icc 1 L = u₀.divisors.biUnion (fun d ↦
        (Finset.Icc 1 L).filter (fun k ↦ Nat.gcd u₀ k = d)) := by
      ext k
      simp only [Finset.mem_biUnion, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hk
        exact ⟨Nat.gcd u₀ k, ⟨Nat.gcd_dvd_left u₀ k, by omega⟩, hk, rfl⟩
      · rintro ⟨_, _, hk, _⟩
        exact hk
    have hdisj : Set.PairwiseDisjoint (u₀.divisors : Set ℕ)
        (fun d ↦ (Finset.Icc 1 L).filter (fun k ↦ Nat.gcd u₀ k = d)) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_filter] at hk1 hk2
      exact hne (hk1.2.symm.trans hk2.2)
    calc ∑ k ∈ Finset.Icc 1 L, Nat.gcd u₀ k
        = ∑ k ∈ u₀.divisors.biUnion (fun d ↦
            (Finset.Icc 1 L).filter (fun k ↦ Nat.gcd u₀ k = d)), Nat.gcd u₀ k := by
          conv_lhs => rw [hbij]
      _ = ∑ d ∈ u₀.divisors,
            ∑ k ∈ (Finset.Icc 1 L).filter (fun k ↦ Nat.gcd u₀ k = d), Nat.gcd u₀ k :=
          Finset.sum_biUnion hdisj
      _ = ∑ d ∈ u₀.divisors,
            ∑ _k ∈ (Finset.Icc 1 L).filter (fun k ↦ Nat.gcd u₀ k = d), d := by
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          exact (Finset.mem_filter.mp hk).2
      _ = ∑ d ∈ u₀.divisors, d * ((Finset.Icc 1 L).filter (fun k ↦ Nat.gcd u₀ k = d)).card := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hpart]
  have hterm : ∀ d ∈ u₀.divisors,
      d * ((Finset.Icc 1 L).filter (fun k ↦ Nat.gcd u₀ k = d)).card ≤ L := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    let S_d := (Finset.Icc 1 L).filter (fun k ↦ Nat.gcd u₀ k = d)
    have hsub : S_d ⊆ (Finset.Icc 1 (L / d)).image (fun m ↦ d * m) := by
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      have hk_range := Finset.mem_Icc.mp hk'.1
      have hd_dvd_k : d ∣ k := hk'.2 ▸ Nat.gcd_dvd_right u₀ k
      rcases hd_dvd_k with ⟨m, rfl⟩
      refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hm0
        have : m = 0 := by omega
        subst this
        omega
      · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hk_range.2)
    have hcard : S_d.card ≤ L / d := by
      calc S_d.card ≤ ((Finset.Icc 1 (L / d)).image (fun m ↦ d * m)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (L / d)).card := Finset.card_image_le
        _ = L / d := by simp
    calc d * S_d.card ≤ d * (L / d) := Nat.mul_le_mul_left d hcard
      _ ≤ L := Nat.mul_div_le L d
  calc ∑ d ∈ u₀.divisors, d * ((Finset.Icc 1 L).filter (fun k ↦ Nat.gcd u₀ k = d)).card
      ≤ ∑ _d ∈ u₀.divisors, L := Finset.sum_le_sum hterm
    _ = u₀.divisors.card * L := by rw [Finset.sum_const, smul_eq_mul]

/-- **Sections 8–9 Off-Diagonal GCD Sum Bound (`Apoll19.tex`)**:
For $q_0, u_0 \ge 1$, if $a : \iota \to \mathbb{Z}$ takes values with $|a(f') - a(f)| \le L$ and
multiplicity $\le M_a$ on $F$, then
$$\sum_{\substack{f, f' \in F \\ a(f) \neq a(f')}} q_0 \gcd(u_0, |a(f') - a(f)|) \le
  2 |F| M_a q_0 d(u_0) L.$$ -/
theorem offdiag_gcd_sum_le {ι : Type*} (F : Finset ι)
    (q₀ : ℕ) {u₀ : ℕ} (hu₀ : 1 ≤ u₀) (a : ι → ℤ) (L M_a : ℕ)
    (hdiff : ∀ f ∈ F, ∀ f' ∈ F, (a f' - a f).natAbs ≤ L)
    (hmult : ∀ a₀ : ℤ, (F.filter (fun f ↦ a f = a₀)).card ≤ M_a) :
    ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
      (q₀ : ℝ) * (Nat.gcd u₀ (a p.2 - a p.1).natAbs : ℝ) ≤
      2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) * (u₀.divisors.card : ℝ) * (L : ℝ) := by
  classical
  have hrew :
      (∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
        (q₀ : ℝ) * (Nat.gcd u₀ (a p.2 - a p.1).natAbs : ℝ)) =
      (q₀ : ℝ) * ∑ f ∈ F, ∑ f' ∈ F.filter (fun f' ↦ a f ≠ a f'),
        (Nat.gcd u₀ (a f' - a f).natAbs : ℝ) := by
    rw [Finset.mul_sum]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  have hper_f : ∀ f ∈ F,
      ∑ f' ∈ F.filter (fun f' ↦ a f ≠ a f'), (Nat.gcd u₀ (a f' - a f).natAbs : ℝ) ≤
        2 * (M_a : ℝ) * (u₀.divisors.card : ℝ) * (L : ℝ) := by
    intro f hf
    let S_f := F.filter (fun f' ↦ a f ≠ a f')
    have hpart : S_f = (Finset.Icc 1 L).biUnion (fun k ↦
        S_f.filter (fun f' ↦ (a f' - a f).natAbs = k)) := by
      ext f'
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, S_f]
      constructor
      · rintro ⟨hf', hne⟩
        have hpos : 1 ≤ (a f' - a f).natAbs := by
          have : a f' - a f ≠ 0 := sub_ne_zero.mpr hne.symm
          exact Int.natAbs_pos.mpr this
        exact ⟨(a f' - a f).natAbs, ⟨hpos, hdiff f hf f' hf'⟩, ⟨hf', hne⟩, rfl⟩
      · rintro ⟨_, _, ⟨hf', hne⟩, _⟩
        exact ⟨hf', hne⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 L : Set ℕ)
        (fun k ↦ S_f.filter (fun f' ↦ (a f' - a f).natAbs = k)) := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro f' h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hfiber : ∀ k ∈ Finset.Icc 1 L,
        (S_f.filter (fun f' ↦ (a f' - a f).natAbs = k)).card ≤ 2 * M_a := by
      intro k _
      have hsub : S_f.filter (fun f' ↦ (a f' - a f).natAbs = k) ⊆
          F.filter (fun f' ↦ a f' = a f + (k : ℤ)) ∪
          F.filter (fun f' ↦ a f' = a f - (k : ℤ)) := by
        intro f' hf'
        rw [Finset.mem_filter] at hf'
        have hf'_F : f' ∈ F := (Finset.mem_filter.mp hf'.1).1
        have hnat : (a f' - a f).natAbs = k := hf'.2
        rcases Int.natAbs_eq (a f' - a f) with hpos | hneg
        · rw [hnat] at hpos
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf'_F, by linarith⟩)
        · rw [hnat] at hneg
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf'_F, by linarith⟩)
      calc (S_f.filter (fun f' ↦ (a f' - a f).natAbs = k)).card
          ≤ (F.filter (fun f' ↦ a f' = a f + (k : ℤ)) ∪
              F.filter (fun f' ↦ a f' = a f - (k : ℤ))).card := Finset.card_le_card hsub
        _ ≤ (F.filter (fun f' ↦ a f' = a f + (k : ℤ))).card +
              (F.filter (fun f' ↦ a f' = a f - (k : ℤ))).card := Finset.card_union_le _ _
        _ ≤ M_a + M_a := add_le_add (hmult _) (hmult _)
        _ = 2 * M_a := by ring
    calc ∑ f' ∈ S_f, (Nat.gcd u₀ (a f' - a f).natAbs : ℝ)
        = ∑ k ∈ Finset.Icc 1 L,
            ∑ f' ∈ S_f.filter (fun f' ↦ (a f' - a f).natAbs = k),
              (Nat.gcd u₀ (a f' - a f).natAbs : ℝ) := by
          conv_lhs => rw [hpart]
          exact Finset.sum_biUnion hdisj
      _ = ∑ k ∈ Finset.Icc 1 L,
            ((S_f.filter (fun f' ↦ (a f' - a f).natAbs = k)).card : ℝ) *
              (Nat.gcd u₀ k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcon : ∑ f' ∈ S_f.filter (fun f' ↦ (a f' - a f).natAbs = k),
              (Nat.gcd u₀ (a f' - a f).natAbs : ℝ) =
              ∑ _f' ∈ S_f.filter (fun f' ↦ (a f' - a f).natAbs = k),
                (Nat.gcd u₀ k : ℝ) := by
            refine Finset.sum_congr rfl fun f' hf' ↦ ?_
            rw [(Finset.mem_filter.mp hf').2]
          rw [hcon, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 L, (2 * (M_a : ℝ)) * (Nat.gcd u₀ k : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          gcongr
          exact_mod_cast hfiber k hk
      _ = 2 * (M_a : ℝ) * ((∑ k ∈ Finset.Icc 1 L, Nat.gcd u₀ k : ℕ) : ℝ) := by
          rw [← Finset.mul_sum, Nat.cast_sum]
      _ ≤ 2 * (M_a : ℝ) * ((u₀.divisors.card * L : ℕ) : ℝ) := by
          gcongr
          exact_mod_cast sum_gcd_Icc_le_divisors_mul hu₀ L
      _ = 2 * (M_a : ℝ) * (u₀.divisors.card : ℝ) * (L : ℝ) := by
          push_cast; ring
  calc ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
        (q₀ : ℝ) * (Nat.gcd u₀ (a p.2 - a p.1).natAbs : ℝ)
      = (q₀ : ℝ) * ∑ f ∈ F, ∑ f' ∈ F.filter (fun f' ↦ a f ≠ a f'),
          (Nat.gcd u₀ (a f' - a f).natAbs : ℝ) := hrew
    _ ≤ (q₀ : ℝ) * ∑ _f ∈ F, (2 * (M_a : ℝ) * (u₀.divisors.card : ℝ) * (L : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_f) (Nat.cast_nonneg _)
    _ = 2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) * (u₀.divisors.card : ℝ) * (L : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Sections 8–9 Off-Diagonal Pair-Sum Sum Bound (`Apoll19.tex`)**:
For $q = q_0 u_0$ with $\gcd(q_0, u_0) = 1$, if $a : \iota \to \mathbb{Z}$ takes values with
$|a(f') - a(f)| \le L$ and multiplicity $\le M_a$ on $F$, then
$$\sum_{\substack{f, f' \in F \\ a(f) \neq a(f')}} |\mathcal{S}(q_0 u_0, q_0, f, f'; u_0)| \le
  2 |F| M_a q_0 d(u_0) L.$$ -/
theorem offdiag_pairExpSum_sum_le {ι : Type*} (F : Finset ι)
    {q₀ u₀ : ℕ} (hq₀ : 1 ≤ q₀) (hu₀ : 1 ≤ u₀) (hcop : Nat.Coprime q₀ u₀)
    (A B C a n m : ι → ℤ) (L M_a : ℕ)
    (hdiff : ∀ f ∈ F, ∀ f' ∈ F, (a f' - a f).natAbs ≤ L)
    (hmult : ∀ a₀ : ℤ, (F.filter (fun f ↦ a f = a₀)).card ≤ M_a) :
    ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
      ‖pairExpSum (q₀ * u₀) q₀ (A p.1) (B p.1) (C p.1) (a p.1)
        (A p.2) (B p.2) (C p.2) (a p.2) (n p.1) (m p.1) (n p.2) (m p.2) (u₀ : ℤ)‖ ≤
      2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) * (u₀.divisors.card : ℝ) * (L : ℝ) := by
  calc ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
        ‖pairExpSum (q₀ * u₀) q₀ (A p.1) (B p.1) (C p.1) (a p.1)
          (A p.2) (B p.2) (C p.2) (a p.2) (n p.1) (m p.1) (n p.2) (m p.2) (u₀ : ℤ)‖
      ≤ ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
          (q₀ : ℝ) * (Nat.gcd u₀ (a p.2 - a p.1).natAbs : ℝ) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        exact norm_pairExpSum_mul_coprime_le hq₀ hu₀ hcop _ _ _ _ _ _ _ _ _ _ _ _
    _ ≤ 2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) * (u₀.divisors.card : ℝ) * (L : ℝ) :=
        offdiag_gcd_sum_le F q₀ hu₀ a L M_a hdiff hmult

end Papers.arxiv_1205_4416
