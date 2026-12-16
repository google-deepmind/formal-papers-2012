/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ConcreteCircleMethod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Bourgain–Kontorovich Bilinear Scaling Pipeline to `MainTheoremStatement`

Implements the exact Section 3.2 bilinear parameter scaling of Bourgain–Kontorovich:
$$T = N^{1 - 2\alpha}, \qquad R = \log T, \qquad X = \lfloor N^\alpha \rfloor,
  \qquad U = \lfloor N^{\alpha_0} \rfloor \qquad (0 < \alpha_0 < \alpha < 1/2),$$
so that $T X^2 \asymp N$ and the per-curvature main-term scale is
$T^{\delta - 1} = T^\delta X^2 / N$:
- `bilinear_exceptional_set_bound`: combines `circleMethod_decomp`, `minorArc_L2_le`,
  `bilinearRepCount_sub_main_L1_le`, and Markov's inequality on the concrete bilinear
  ensemble `Ω = apollonianOrbitFinset R` and `bilinearExpSumMain v₀ Ω X U`, proving
  explicitly that the number of admissible $n \in (N/2, N]$ missed by `gasketCurvatures v₀`
  is $O(N^{1 - \eta})$ with $\eta = \min(\alpha_0 - \varepsilon,\;
  \gamma_{\mathrm{maj}} - \varepsilon,\; \eta_{\mathrm{min}} - 2\varepsilon) > 0$,
- `mainTheorem_of_bilinear_scaling`: feeds `bilinear_exceptional_set_bound` into
  `mainTheorem_of_dyadic_circle_method` to deduce `MainTheoremStatement v₀` directly from
  the orbit upper bound $|\Omega| \le C_\Omega T^\delta$, the concrete major-arc lower bound
  and $L^1$ approximation error, and the concrete minor-arc $L^2$ saving.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset MeasureTheory

/-- **Dyadic Exceptional-Set Bound under Exact Bourgain–Kontorovich Bilinear Scaling**:
for $T = N^{1 - 2\alpha}$, $R = \log T$, $X = \lfloor N^\alpha \rfloor$,
$U = \lfloor N^{\alpha_0} \rfloor$ ($1 \le U \le X$, $\frac{1}{2} N^{\alpha_0} \le U$),
and $\Omega = \mathrm{apollonianOrbitFinset}\ R$:
if $|\Omega| \le C_\Omega T^\delta$, the major-arc main term satisfies
$M_N(n) \ge c_{\mathrm{maj}} N^{-\varepsilon} T^{\delta - 1}$ with $L^1$ error
$\le C_{\mathrm{maj}} N T^{\delta - 1} N^{-\gamma_{\mathrm{maj}}}$, and the minor-arc
$L^2$ integral is $\le C_{\mathrm{min}} N (T^{\delta - 1})^2 N^{-\eta_{\mathrm{min}}}$, then
$$\#\{n \in (N/2, N] \cap \mathrm{adm}(v_0) : n \notin \mathrm{gasketCurvatures}(v_0)\}
  \le \left(\frac{72 C_\Omega}{c_{\mathrm{maj}}} + \frac{4 C_{\mathrm{maj}}}{c_{\mathrm{maj}}}
    + \frac{16 C_{\mathrm{min}}}{c_{\mathrm{maj}}^2}\right) N^{1 - \eta}$$
for $\eta = \min(\alpha_0 - \varepsilon,\; \min(\gamma_{\mathrm{maj}} - \varepsilon,\;
  \eta_{\mathrm{min}} - 2\varepsilon))$. -/
theorem bilinear_exceptional_set_bound (v₀ : Fin 4 → ℤ) (hdesc : descartesForm v₀ = 0)
    (N : ℕ) (hN : 1 ≤ N)
    (δ α α₀ ε γ_maj η_min C_Ω c_maj C_maj C_min : ℝ)
    (hC_Ω : 0 ≤ C_Ω) (hc_maj : 0 < c_maj) (hC_maj : 0 ≤ C_maj) (hC_min : 0 ≤ C_min)
    (T_arc : ℝ → ℂ) (M_N : ℕ → ℝ) (hT_cont : Continuous T_arc)
    (hU_ge1 : 1 ≤ Nat.floor ((N : ℝ) ^ α₀))
    (hUX : Nat.floor ((N : ℝ) ^ α₀) ≤ Nat.floor ((N : ℝ) ^ α))
    (hU_half : (1 / 2 : ℝ) * (N : ℝ) ^ α₀ ≤ (Nat.floor ((N : ℝ) ^ α₀) : ℝ))
    (hΩ_card : ((apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * α)))).card : ℝ) ≤
      C_Ω * ((N : ℝ) ^ (1 - 2 * α)) ^ δ)
    (hM_lb : ∀ n : ℕ, n ∈ Finset.Ioc (N / 2) N → (n : ℤ) ∈ admissibleCurvatures v₀ →
      c_maj * (N : ℝ) ^ (-ε) * ((N : ℝ) ^ (1 - 2 * α)) ^ (δ - 1) ≤ M_N n)
    (hM_l1 : open scoped Classical in
      ∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦ (n : ℤ) ∈ admissibleCurvatures v₀),
        |M_N n - (majorArcTerm T_arc (bilinearExpSumMain v₀
          (apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * α))))
          (Nat.floor ((N : ℝ) ^ α)) (Nat.floor ((N : ℝ) ^ α₀))) n).re| ≤
      C_maj * (N : ℝ) * ((N : ℝ) ^ (1 - 2 * α)) ^ (δ - 1) * (N : ℝ) ^ (-γ_maj))
    (hminor_l2 :
      ∫ θ in (0 : ℝ)..1,
        ‖1 - T_arc θ‖ ^ 2 * ‖bilinearExpSumMain v₀
          (apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * α))))
          (Nat.floor ((N : ℝ) ^ α)) (Nat.floor ((N : ℝ) ^ α₀)) θ‖ ^ 2 ≤
      C_min * (N : ℝ) * (((N : ℝ) ^ (1 - 2 * α)) ^ (δ - 1)) ^ 2 * (N : ℝ) ^ (-η_min)) :
    open scoped Classical in
    let η : ℝ := min (α₀ - ε) (min (γ_maj - ε) (η_min - 2 * ε))
    (((Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦
      (n : ℤ) ∈ admissibleCurvatures v₀ ∧ (n : ℤ) ∉ gasketCurvatures v₀)).card : ℝ) ≤
      (72 * C_Ω / c_maj + 4 * C_maj / c_maj + 16 * C_min / c_maj ^ 2) * (N : ℝ) ^ (1 - η) := by
  open scoped Classical in
  intro η
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set T : ℝ := (N : ℝ) ^ (1 - 2 * α)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hN_pos _
  set R : ℝ := Real.log T
  set X : ℕ := Nat.floor ((N : ℝ) ^ α)
  set U : ℕ := Nat.floor ((N : ℝ) ^ α₀)
  set Ω := apollonianOrbitFinset R
  set Rhat := bilinearExpSumMain v₀ Ω X U
  set thresh : ℝ := (1 / 4 : ℝ) * c_maj * (N : ℝ) ^ (-ε) * T ^ (δ - 1)
  have hthresh_pos : 0 < thresh := by
    dsimp only [thresh]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hc_maj) (Real.rpow_pos_of_pos hN_pos _))
      (Real.rpow_pos_of_pos hT_pos _)
  set E := (Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦
    (n : ℤ) ∈ admissibleCurvatures v₀ ∧ (n : ℤ) ∉ gasketCurvatures v₀)
  set adm := (Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦ (n : ℤ) ∈ admissibleCurvatures v₀)
  have hE_sub_adm : E ⊆ adm := by
    intro n hn
    simp only [E, adm, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.1⟩
  have hE_sub_range : E ⊆ Finset.range (N + 1) := by
    intro n hn
    simp only [E, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hn ⊢
    omega
  -- For every n ∈ E, bilinearRepCount v₀ Ω X n = 0, so the circle-method decomposition forces
  -- at least one of |R_N - Re(Rhat_n)|, |M_N - Re(major)|, |Re(minor)| to be ≥ thresh
  have hRhat_cont : Continuous Rhat := continuous_bilinearExpSumMain v₀ Ω X U
  have hzero_on_E : ∀ n ∈ E, bilinearRepCount v₀ Ω X (n : ℤ) = 0 := by
    intro n hn
    by_contra hne
    have hpos : 0 < bilinearRepCount v₀ Ω X (n : ℤ) := Nat.pos_of_ne_zero hne
    have hmem : (n : ℤ) ∈ gasketCurvatures v₀ :=
      apollonianOrbitFinset_repCount_mem_gasket hdesc hpos
    exact (Finset.mem_filter.mp hn).2.2 hmem
  have hdecomp_E : ∀ n ∈ E,
      4 * thresh ≤
        |(bilinearRepCount v₀ Ω X (n : ℤ) : ℝ) - (fourierCoeffUnit Rhat (n : ℤ)).re| +
        |M_N n - (majorArcTerm T_arc Rhat (n : ℤ)).re| +
        |(minorArcTerm T_arc Rhat (n : ℤ)).re| := by
    intro n hn
    have hmem_Ioc : n ∈ Finset.Ioc (N / 2) N := (Finset.mem_filter.mp hn).1
    have hadm : (n : ℤ) ∈ admissibleCurvatures v₀ := (Finset.mem_filter.mp hn).2.1
    have hM : 4 * thresh ≤ M_N n := by
      have h1 := hM_lb n hmem_Ioc hadm
      dsimp only [thresh]; linarith
    have hR0 : (bilinearRepCount v₀ Ω X (n : ℤ) : ℝ) = 0 := by
      rw [hzero_on_E n hn]; simp
    have hcm := circleMethod_decomp T_arc Rhat (n : ℤ)
      (((hT_cont.mul hRhat_cont).mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1)
      ((((continuous_const.sub hT_cont).mul hRhat_cont).mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1)
    have hre : (fourierCoeffUnit Rhat (n : ℤ)).re =
        (majorArcTerm T_arc Rhat (n : ℤ)).re + (minorArcTerm T_arc Rhat (n : ℤ)).re := by
      rw [hcm, Complex.add_re]
    have htri : M_N n ≤
        |(bilinearRepCount v₀ Ω X (n : ℤ) : ℝ) - (fourierCoeffUnit Rhat (n : ℤ)).re| +
        |M_N n - (majorArcTerm T_arc Rhat (n : ℤ)).re| +
        |(minorArcTerm T_arc Rhat (n : ℤ)).re| := by
      rw [hR0, zero_sub, abs_neg, hre]
      have h1 : M_N n = (M_N n - (majorArcTerm T_arc Rhat (n : ℤ)).re) +
          ((majorArcTerm T_arc Rhat (n : ℤ)).re + (minorArcTerm T_arc Rhat (n : ℤ)).re) -
          (minorArcTerm T_arc Rhat (n : ℤ)).re := by ring
      have ha1 := le_abs_self (M_N n - (majorArcTerm T_arc Rhat (n : ℤ)).re)
      have ha2 := le_abs_self ((majorArcTerm T_arc Rhat (n : ℤ)).re +
        (minorArcTerm T_arc Rhat (n : ℤ)).re)
      have ha3 := neg_le_abs ((minorArcTerm T_arc Rhat (n : ℤ)).re)
      linarith
    exact hM.trans htri
  -- Partition E into E₁ (tail), E₂ (major error), E₃ (minor error)
  set E₁ := E.filter (fun n : ℕ ↦
    thresh ≤ |(bilinearRepCount v₀ Ω X (n : ℤ) : ℝ) - (fourierCoeffUnit Rhat (n : ℤ)).re|)
  set E₂ := E.filter (fun n : ℕ ↦ thresh ≤ |M_N n - (majorArcTerm T_arc Rhat (n : ℤ)).re|)
  set E₃ := E.filter (fun n : ℕ ↦ thresh ≤ |(minorArcTerm T_arc Rhat (n : ℤ)).re|)
  have hcover : E ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro n hn
    simp only [E₁, E₂, E₃, Finset.mem_union, Finset.mem_filter]
    have h4 := hdecomp_E n hn
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨h1, h2⟩, h3⟩
    have h1' : |(bilinearRepCount v₀ Ω X (n : ℤ) : ℝ) - (fourierCoeffUnit Rhat (n : ℤ)).re| <
        thresh := h1 hn
    have h2' : |M_N n - (majorArcTerm T_arc Rhat (n : ℤ)).re| < thresh := h2 hn
    have h3' : |(minorArcTerm T_arc Rhat (n : ℤ)).re| < thresh := h3 hn
    linarith
  have hcard_union : (E.card : ℝ) ≤ (E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) := by
    have hnat : E.card ≤ E₁.card + E₂.card + E₃.card :=
      (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast hnat
  -- Bound |E₁| via bilinearRepCount_sub_main_L1_le
  have hT_scale : T ^ δ * (N : ℝ) ^ (2 * α) = (N : ℝ) * T ^ (δ - 1) := by
    dsimp only [T]
    rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
    conv_rhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos]
    congr 1; ring
  have hX_le : (X : ℝ) ≤ (N : ℝ) ^ α := Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hU_ge1
  have htail_bound : 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ) ≤
      18 * C_Ω * (N : ℝ) * T ^ (δ - 1) * (N : ℝ) ^ (-α₀) := by
    have hX2 : (X : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 * α) := by
      have h1 : (X : ℝ) ^ 2 ≤ ((N : ℝ) ^ α) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hX_le 2
      have h2 : ((N : ℝ) ^ α) ^ 2 = (N : ℝ) ^ (2 * α) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ α) 2, ← Real.rpow_mul hN_pos.le]
        congr 1; push_cast; ring
      exact h1.trans_eq h2
    have hnum : 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 ≤ 9 * (C_Ω * T ^ δ) * (N : ℝ) ^ (2 * α) := by
      have h1 : 9 * (Ω.card : ℝ) ≤ 9 * (C_Ω * T ^ δ) :=
        mul_le_mul_of_nonneg_left hΩ_card (by norm_num)
      exact mul_le_mul h1 hX2 (sq_nonneg _) (by positivity)
    have hden_pos : (0 : ℝ) < (1 / 2 : ℝ) * (N : ℝ) ^ α₀ :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos hN_pos _)
    have hdiv := div_le_div₀ (by positivity) hnum hden_pos hU_half
    refine hdiv.trans_eq ?_
    rw [Real.rpow_neg hN_pos.le]
    have hna : (N : ℝ) ^ α₀ ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    field_simp [hna]
    linear_combination 18 * C_Ω * hT_scale
  have hE1_card : (E₁.card : ℝ) ≤ (72 * C_Ω / c_maj) * (N : ℝ) ^ (1 - (α₀ - ε)) := by
    have hmarkov : (E₁.card : ℝ) * thresh ≤
        ∑ n ∈ Finset.range (N + 1),
          |(bilinearRepCount v₀ Ω X (n : ℤ) : ℝ) - (fourierCoeffUnit Rhat (n : ℤ)).re| := by
      calc (E₁.card : ℝ) * thresh
          = ∑ _n ∈ E₁, thresh := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ E₁,
              |(bilinearRepCount v₀ Ω X (n : ℤ) : ℝ) - (fourierCoeffUnit Rhat (n : ℤ)).re| :=
            Finset.sum_le_sum fun n hn ↦ (Finset.mem_filter.mp hn).2
        _ ≤ ∑ n ∈ Finset.range (N + 1),
              |(bilinearRepCount v₀ Ω X (n : ℤ) : ℝ) - (fourierCoeffUnit Rhat (n : ℤ)).re| :=
            Finset.sum_le_sum_of_subset_of_nonneg
              ((Finset.filter_subset _ _).trans hE_sub_range) (fun _ _ _ ↦ abs_nonneg _)
    have h1 := hmarkov.trans ((bilinearRepCount_sub_main_L1_le v₀ Ω hU_ge1 hUX N).trans htail_bound)
    rw [← le_div_iff₀ hthresh_pos] at h1
    refine h1.trans_eq ?_
    dsimp only [thresh]
    have hT_ne : T ^ (δ - 1) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
    have hNe_ne : (N : ℝ) ^ (-ε) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    have hexp : (N : ℝ) * (N : ℝ) ^ (-α₀) / (N : ℝ) ^ (-ε) = (N : ℝ) ^ (1 - (α₀ - ε)) := by
      rw [mul_div_assoc, ← Real.rpow_sub hN_pos]
      conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]
      congr 1; ring
    calc 18 * C_Ω * (N : ℝ) * T ^ (δ - 1) * (N : ℝ) ^ (-α₀) /
          (1 / 4 * c_maj * (N : ℝ) ^ (-ε) * T ^ (δ - 1))
        = (72 * C_Ω / c_maj) * ((N : ℝ) * (N : ℝ) ^ (-α₀) / (N : ℝ) ^ (-ε)) := by
          field_simp [hc_maj.ne', hT_ne, hNe_ne]; ring
      _ = (72 * C_Ω / c_maj) * (N : ℝ) ^ (1 - (α₀ - ε)) := by rw [hexp]
  -- Bound |E₂| via hM_l1
  have hE2_card : (E₂.card : ℝ) ≤ (4 * C_maj / c_maj) * (N : ℝ) ^ (1 - (γ_maj - ε)) := by
    have hmarkov : (E₂.card : ℝ) * thresh ≤
        ∑ n ∈ adm, |M_N n - (majorArcTerm T_arc Rhat (n : ℤ)).re| := by
      calc (E₂.card : ℝ) * thresh
          = ∑ _n ∈ E₂, thresh := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ E₂, |M_N n - (majorArcTerm T_arc Rhat (n : ℤ)).re| :=
            Finset.sum_le_sum fun n hn ↦ (Finset.mem_filter.mp hn).2
        _ ≤ ∑ n ∈ adm, |M_N n - (majorArcTerm T_arc Rhat (n : ℤ)).re| :=
            Finset.sum_le_sum_of_subset_of_nonneg
              ((Finset.filter_subset _ _).trans hE_sub_adm) (fun _ _ _ ↦ abs_nonneg _)
    have h1 := hmarkov.trans hM_l1
    rw [← le_div_iff₀ hthresh_pos] at h1
    refine h1.trans_eq ?_
    dsimp only [thresh]
    have hT_ne : T ^ (δ - 1) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
    have hNe_ne : (N : ℝ) ^ (-ε) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    have hexp : (N : ℝ) * (N : ℝ) ^ (-γ_maj) / (N : ℝ) ^ (-ε) = (N : ℝ) ^ (1 - (γ_maj - ε)) := by
      rw [mul_div_assoc, ← Real.rpow_sub hN_pos]
      conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]
      congr 1; ring
    calc C_maj * (N : ℝ) * T ^ (δ - 1) * (N : ℝ) ^ (-γ_maj) /
          (1 / 4 * c_maj * (N : ℝ) ^ (-ε) * T ^ (δ - 1))
        = (4 * C_maj / c_maj) * ((N : ℝ) * (N : ℝ) ^ (-γ_maj) / (N : ℝ) ^ (-ε)) := by
          field_simp [hc_maj.ne', hT_ne, hNe_ne]
      _ = (4 * C_maj / c_maj) * (N : ℝ) ^ (1 - (γ_maj - ε)) := by rw [hexp]
  -- Bound |E₃| via minorArc_L2_le
  have hE3_card : (E₃.card : ℝ) ≤ (16 * C_min / c_maj ^ 2) * (N : ℝ) ^ (1 - (η_min - 2 * ε)) := by
    have hmarkov : (E₃.card : ℝ) * thresh ^ 2 ≤
        ∑ k ∈ E₃.image (fun n : ℕ ↦ (n : ℤ)), ‖minorArcTerm T_arc Rhat k‖ ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
      calc (E₃.card : ℝ) * thresh ^ 2
          = ∑ _n ∈ E₃, thresh ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ E₃, ‖minorArcTerm T_arc Rhat (n : ℤ)‖ ^ 2 := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hge : thresh ≤ |(minorArcTerm T_arc Rhat (n : ℤ)).re| :=
              (Finset.mem_filter.mp hn).2
            have hle : |(minorArcTerm T_arc Rhat (n : ℤ)).re| ≤
                ‖minorArcTerm T_arc Rhat (n : ℤ)‖ := Complex.abs_re_le_norm _
            exact pow_le_pow_left₀ hthresh_pos.le (hge.trans hle) 2
    have hl2_int := minorArc_L2_le T_arc Rhat (E₃.image (fun n : ℕ ↦ (n : ℤ)))
      (((((continuous_const.sub hT_cont).mul hRhat_cont).norm).pow 2).intervalIntegrable 0 1)
      (fun k _ ↦ (((continuous_const.sub hT_cont).mul hRhat_cont).mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1)
    have h1 := hmarkov.trans (hl2_int.trans hminor_l2)
    rw [← le_div_iff₀ (sq_pos_of_pos hthresh_pos)] at h1
    refine h1.trans_eq ?_
    dsimp only [thresh]
    have hT_ne : T ^ (δ - 1) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
    have hNe_ne : (N : ℝ) ^ (-ε) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    have hexp : (N : ℝ) * (N : ℝ) ^ (-η_min) / ((N : ℝ) ^ (-ε)) ^ 2 =
        (N : ℝ) ^ (1 - (η_min - 2 * ε)) := by
      have hsq : ((N : ℝ) ^ (-ε)) ^ 2 = (N : ℝ) ^ (-2 * ε) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (-ε)) 2, ← Real.rpow_mul hN_pos.le]
        congr 1; push_cast; ring
      rw [hsq, mul_div_assoc, ← Real.rpow_sub hN_pos]
      conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]
      congr 1; ring
    calc C_min * (N : ℝ) * (T ^ (δ - 1)) ^ 2 * (N : ℝ) ^ (-η_min) /
          (1 / 4 * c_maj * (N : ℝ) ^ (-ε) * T ^ (δ - 1)) ^ 2
        = (16 * C_min / c_maj ^ 2) *
            ((N : ℝ) * (N : ℝ) ^ (-η_min) / ((N : ℝ) ^ (-ε)) ^ 2) := by
          field_simp [hc_maj.ne', hT_ne, hNe_ne]; ring
      _ = (16 * C_min / c_maj ^ 2) * (N : ℝ) ^ (1 - (η_min - 2 * ε)) := by rw [hexp]
  -- Combine via N^(1 - η_i) ≤ N^(1 - η)
  have hp1 : (N : ℝ) ^ (1 - (α₀ - ε)) ≤ (N : ℝ) ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by
      dsimp only [η]; linarith [min_le_left (α₀ - ε) (min (γ_maj - ε) (η_min - 2 * ε))])
  have hp2 : (N : ℝ) ^ (1 - (γ_maj - ε)) ≤ (N : ℝ) ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by
      dsimp only [η]
      linarith [(min_le_right (α₀ - ε) (min (γ_maj - ε) (η_min - 2 * ε))).trans (min_le_left _ _)])
  have hp3 : (N : ℝ) ^ (1 - (η_min - 2 * ε)) ≤ (N : ℝ) ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by
      dsimp only [η]
      linarith [(min_le_right (α₀ - ε) (min (γ_maj - ε) (η_min - 2 * ε))).trans (min_le_right _ _)])
  calc (E.card : ℝ)
      ≤ (E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) := hcard_union
    _ ≤ (72 * C_Ω / c_maj) * (N : ℝ) ^ (1 - η) +
        (4 * C_maj / c_maj) * (N : ℝ) ^ (1 - η) +
        (16 * C_min / c_maj ^ 2) * (N : ℝ) ^ (1 - η) := by
          have h1 := hE1_card.trans (mul_le_mul_of_nonneg_left hp1 (by positivity))
          have h2 := hE2_card.trans (mul_le_mul_of_nonneg_left hp2 (by positivity))
          have h3 := hE3_card.trans (mul_le_mul_of_nonneg_left hp3 (by positivity))
          linarith
    _ = (72 * C_Ω / c_maj + 4 * C_maj / c_maj + 16 * C_min / c_maj ^ 2) * (N : ℝ) ^ (1 - η) := by
          ring

/-- **Exact Bourgain–Kontorovich Bilinear Scaling Pipeline to `MainTheoremStatement v₀`**:
reduces `MainTheoremStatement v₀` cleanly to the concrete bilinear orbit upper bound,
major-arc lower bound & $L^1$ approximation, and minor-arc $L^2$ power saving at
$T = N^{1 - 2\alpha}$, $X = \lfloor N^\alpha \rfloor$, $U = \lfloor N^{\alpha_0} \rfloor$
($0 < \alpha_0 < \alpha < 1/2$). -/
theorem mainTheorem_of_bilinear_scaling (v₀ : Fin 4 → ℤ)
    (hMain : descartesForm v₀ = 0 →
      Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1 →
      ∃ (N₀ : ℕ) (δ α α₀ ε γ_maj η_min C_Ω c_maj C_maj C_min : ℝ),
        1 ≤ N₀ ∧ 0 < α₀ ∧ α₀ < α ∧ α < 1 / 2 ∧
        0 < ε ∧ ε < α₀ ∧ ε < γ_maj ∧ 2 * ε < η_min ∧
        min (α₀ - ε) (min (γ_maj - ε) (η_min - 2 * ε)) < 1 ∧
        0 ≤ C_Ω ∧ 0 < c_maj ∧ 0 ≤ C_maj ∧ 0 ≤ C_min ∧
        ∀ N : ℕ, N₀ ≤ N →
          2 ≤ (N : ℝ) ^ α₀ ∧
          ∃ (T_arc : ℝ → ℂ) (M_N : ℕ → ℝ),
            Continuous T_arc ∧
            ((apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * α)))).card : ℝ) ≤
              C_Ω * ((N : ℝ) ^ (1 - 2 * α)) ^ δ ∧
            (∀ n : ℕ, n ∈ Finset.Ioc (N / 2) N → (n : ℤ) ∈ admissibleCurvatures v₀ →
              c_maj * (N : ℝ) ^ (-ε) * ((N : ℝ) ^ (1 - 2 * α)) ^ (δ - 1) ≤ M_N n) ∧
            (open scoped Classical in
            ∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦ (n : ℤ) ∈ admissibleCurvatures v₀),
              |M_N n - (majorArcTerm T_arc (bilinearExpSumMain v₀
                (apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * α))))
                (Nat.floor ((N : ℝ) ^ α)) (Nat.floor ((N : ℝ) ^ α₀))) n).re| ≤
              C_maj * (N : ℝ) * ((N : ℝ) ^ (1 - 2 * α)) ^ (δ - 1) * (N : ℝ) ^ (-γ_maj)) ∧
            (∫ θ in (0 : ℝ)..1,
              ‖1 - T_arc θ‖ ^ 2 * ‖bilinearExpSumMain v₀
                (apollonianOrbitFinset (Real.log ((N : ℝ) ^ (1 - 2 * α))))
                (Nat.floor ((N : ℝ) ^ α)) (Nat.floor ((N : ℝ) ^ α₀)) θ‖ ^ 2 ≤
              C_min * (N : ℝ) * (((N : ℝ) ^ (1 - 2 * α)) ^ (δ - 1)) ^ 2 * (N : ℝ) ^ (-η_min))) :
    MainTheoremStatement v₀ := by
  refine mainTheorem_of_dyadic_circle_method v₀ fun hdesc hprim ↦ ?_
  obtain ⟨N₀, δ, α, α₀, ε, γ_maj, η_min, C_Ω, c_maj, C_maj, C_min,
    hN₀, hα₀, hα₀α, hαhalf, hε0, hεα₀, hεγ, hεη, hηlt1,
    hC_Ω, hc_maj, hC_maj, hC_min, hstep⟩ := hMain hdesc hprim
  let η : ℝ := min (α₀ - ε) (min (γ_maj - ε) (η_min - 2 * ε))
  let C_bd : ℝ := 72 * C_Ω / c_maj + 4 * C_maj / c_maj + 16 * C_min / c_maj ^ 2
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hC_pos : 0 < max C_bd (N₀ : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN₀) (le_max_right _ _)
  refine ⟨η, max C_bd (N₀ : ℝ), hη_pos, hηlt1, hC_pos, fun N hN ↦ ?_⟩
  open scoped Classical in
  by_cases hN_ge : N₀ ≤ N
  · obtain ⟨h2le, T_arc, M_N, hT_cont, hΩ_card, hM_lb, hM_l1, hminor_l2⟩ := hstep N hN_ge
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hU_ge1 : 1 ≤ Nat.floor ((N : ℝ) ^ α₀) := by
      exact Nat.one_le_iff_ne_zero.mpr (by
        have h2 : 2 ≤ Nat.floor ((N : ℝ) ^ α₀) := Nat.le_floor h2le
        omega)
    have hUX : Nat.floor ((N : ℝ) ^ α₀) ≤ Nat.floor ((N : ℝ) ^ α) :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN_ge1 hα₀α.le)
    have hU_half : (1 / 2 : ℝ) * (N : ℝ) ^ α₀ ≤ (Nat.floor ((N : ℝ) ^ α₀) : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ α₀)
      linarith
    have hbd := bilinear_exceptional_set_bound v₀ hdesc N hN
      δ α α₀ ε γ_maj η_min C_Ω c_maj C_maj C_min
      hC_Ω hc_maj hC_maj hC_min T_arc M_N hT_cont
      hU_ge1 hUX hU_half hΩ_card hM_lb hM_l1 hminor_l2
    exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hN_lt : N < N₀ := Nat.lt_of_not_le hN_ge
    have hcard_le : ((Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦
        (n : ℤ) ∈ admissibleCurvatures v₀ ∧ (n : ℤ) ∉ gasketCurvatures v₀)).card ≤ N₀ := by
      calc ((Finset.Ioc (N / 2) N).filter _).card
          ≤ (Finset.Ioc (N / 2) N).card := Finset.card_filter_le _ _
        _ ≤ (Finset.Ioc 0 N).card :=
          Finset.card_le_card (Finset.Ioc_subset_Ioc_left (Nat.zero_le _))
        _ = N := by simp
        _ ≤ N₀ := hN_lt.le
    have hcast : (((Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦
        (n : ℤ) ∈ admissibleCurvatures v₀ ∧ (n : ℤ) ∉ gasketCurvatures v₀)).card : ℝ) ≤
        (N₀ : ℝ) := by exact_mod_cast hcard_le
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hrpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - η) :=
      Real.one_le_rpow hN_ge1 (sub_nonneg.mpr hηlt1.le)
    calc (((Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦
          (n : ℤ) ∈ admissibleCurvatures v₀ ∧ (n : ℤ) ∉ gasketCurvatures v₀)).card : ℝ)
        ≤ (N₀ : ℝ) := hcast
      _ = (N₀ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N₀ : ℝ) * (N : ℝ) ^ (1 - η) := by gcongr
      _ ≤ max C_bd (N₀ : ℝ) * (N : ℝ) ^ (1 - η) := by gcongr; exact le_max_right _ _

end Papers.arxiv_1205_4416
