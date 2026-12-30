/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1205_4416.HyperbolicSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Spectral Smoothing, Optimization & Equidistribution (`lem:spec0`, `lem:spec1`)

Formalizes the Section 4 smoothing and parameter-optimization arguments from
Bourgain–Kontorovich (`arXiv:1205.4416v2`, `Apoll19.tex:1635-2165`):
- `threeRange_smoothing_error`: 3-range partition bound for $|\mathcal{N}_q - \mathcal{H}_q|$
  $\le C (\eta Y^\delta + Y^{\delta - \varepsilon})$.
- `lemma_4_1_spec0_opt` (**Lemma 4.1**, `lem:spec0`, `eq:NqErr`, `Apoll19.tex:1803`):
  optimizing $\eta = Y^{-\varepsilon/11}$ to transfer the base-representation projection
  to obtain $|\mathcal{N}_q - I_q^{-1}\mathcal{N}_1| \le C Y^{\delta - \varepsilon/11}$.
- `lemma_4_4_spec1_opt` (**Lemma 4.4**, `lem:spec1`, `eq:spec1`, `Apoll19.tex:2159`):
  optimizing $\eta = (T_2^{-\varepsilon} / K)^{1/11}$ and summing over $\gamma_1 \in F_1$
  to obtain the oscillatory congruence equidistribution bound
  $C K^{10/11} T_1^\delta T_2^{\delta - \varepsilon/11}$.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset

/-- **Section 4 Three-Range Smoothing Bound (`Apoll19.tex:1740-1782`)**:
If $\mathcal{N}_q = \sum_{\gamma \in S} f(\gamma)$ and
$\mathcal{H}_q = \sum_{\gamma \in S} h(\gamma)$,
where $S$ decomposes into an outer range ($f(\gamma) = h(\gamma) = 0$),
an inner range (both $f(\gamma) = h(\gamma)$), and a boundary annulus
$S_{\mathrm{bdry}} \subseteq S$ on which $|f(\gamma) - h(\gamma)| \le M_{\mathrm{bdry}}$, then
$$
|\mathcal{N}_q - \mathcal{H}_q| \le |S_{\mathrm{bdry}}| \cdot M_{\mathrm{bdry}}.
$$ -/
theorem threeRange_smoothing_error {Γ : Type*} [DecidableEq Γ] (S S_out S_in S_bdry : Finset Γ)
    (f h : Γ → ℂ) (M_bdry : ℝ)
    (hcover : S ⊆ S_out ∪ S_in ∪ S_bdry)
    (hout : ∀ g ∈ S_out, f g = 0 ∧ h g = 0)
    (hin : ∀ g ∈ S_in, f g = h g)
    (hbdry : ∀ g ∈ S_bdry, ‖f g - h g‖ ≤ M_bdry) :
    ‖∑ g ∈ S, f g - ∑ g ∈ S, h g‖ ≤ (S_bdry.card : ℝ) * M_bdry := by
  rw [← Finset.sum_sub_distrib]
  have hnorm : ‖∑ g ∈ S, (f g - h g)‖ ≤ ∑ g ∈ S, ‖f g - h g‖ := norm_sum_le S _
  have hsplit : ∑ g ∈ S, ‖f g - h g‖ ≤ ∑ g ∈ S_bdry, ‖f g - h g‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ S_bdry)]
    have hzero_rest : ∀ g ∈ S.filter (fun x ↦ x ∉ S_bdry), ‖f g - h g‖ = 0 := by
      intro g hg
      rw [Finset.mem_filter] at hg
      have hmem := hcover hg.1
      simp only [Finset.mem_union] at hmem
      rcases hmem with (h1 | h1) | h1
      · obtain ⟨hf0, hh0⟩ := hout g h1
        rw [hf0, hh0, sub_zero, norm_zero]
      · rw [hin g h1, sub_self, norm_zero]
      · exact absurd h1 hg.2
    rw [Finset.sum_eq_zero hzero_rest, add_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun g hg ↦ (Finset.mem_filter.mp hg).2) (fun _ _ _ ↦ norm_nonneg _)
  have hbdry_sum : ∑ g ∈ S_bdry, ‖f g - h g‖ ≤ (S_bdry.card : ℝ) * M_bdry := by
    calc ∑ g ∈ S_bdry, ‖f g - h g‖
        ≤ ∑ _g ∈ S_bdry, M_bdry := Finset.sum_le_sum hbdry
      _ = (S_bdry.card : ℝ) * M_bdry := by rw [Finset.sum_const, nsmul_eq_mul]
  exact hnorm.trans (hsplit.trans hbdry_sum)

/-- **Lemma 4.1 (`lem:spec0`, `eq:NqErr`, `Apoll19.tex:1803`)**:
For $Y \ge 1$ and $\varepsilon > 0$, given the smoothing bound
$|\mathcal{N}_q - \mathcal{H}_q| \le C_1 (\eta Y^\delta + Y^{\delta - \varepsilon})$ (and likewise
at level $1$) together with the spectral-gap matrix-coefficient bound
$\left|\mathcal{H}_q - \frac{1}{I_q} \mathcal{H}_1\right| \le
C_2 Y^{\delta - \varepsilon} \eta^{-10}$
for all $\eta \in (0, 1]$ (with $I_q \ge 1$), choosing $\eta = Y^{-\varepsilon/11}$ yields
$$
\left|\mathcal{N}_q - \frac{1}{I_q} \mathcal{N}_1\right| \le
  (4 C_1 + C_2) Y^{\delta - \varepsilon/11}.
$$ -/
theorem lemma_4_1_spec0_opt (N_q H_q N_1 H_1 : ℂ) (I_q Y δ ε C₁ C₂ : ℝ)
    (hIq : 1 ≤ I_q) (hY : 1 ≤ Y) (hε : 0 < ε) (hC₁ : 0 ≤ C₁)
    (hsmooth_q : ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖N_q - H_q‖ ≤ C₁ * (η * Y ^ δ + Y ^ (δ - ε)))
    (hsmooth_1 : ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖N_1 - H_1‖ ≤ C₁ * (η * Y ^ δ + Y ^ (δ - ε)))
    (hmix : ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖H_q - (1 / (I_q : ℂ)) * H_1‖ ≤ C₂ * Y ^ (δ - ε) * η ^ (-(10 : ℝ))) :
    ‖N_q - (1 / (I_q : ℂ)) * N_1‖ ≤ (4 * C₁ + C₂) * Y ^ (δ - ε / 11) := by
  have hY_pos : 0 < Y := lt_of_lt_of_le (by norm_num) hY
  let η : ℝ := Y ^ (-(ε / 11))
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hY_pos _
  have hη_le : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by linarith)
  have hsq := hsmooth_q η hη_pos hη_le
  have hs1 := hsmooth_1 η hη_pos hη_le
  have hm := hmix η hη_pos hη_le
  have hIq_inv_le : ‖(1 / (I_q : ℂ))‖ ≤ 1 := by
    rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact inv_le_one_of_one_le₀ hIq
  have htri : ‖N_q - (1 / (I_q : ℂ)) * N_1‖ ≤
      ‖N_q - H_q‖ + ‖H_q - (1 / (I_q : ℂ)) * H_1‖ + ‖N_1 - H_1‖ := by
    have hsplit : N_q - (1 / (I_q : ℂ)) * N_1 =
        (N_q - H_q) + (H_q - (1 / (I_q : ℂ)) * H_1) + (1 / (I_q : ℂ)) * (H_1 - N_1) := by ring
    rw [hsplit]
    calc ‖(N_q - H_q) + (H_q - (1 / (I_q : ℂ)) * H_1) + (1 / (I_q : ℂ)) * (H_1 - N_1)‖
        ≤ ‖(N_q - H_q) + (H_q - (1 / (I_q : ℂ)) * H_1)‖ + ‖(1 / (I_q : ℂ)) * (H_1 - N_1)‖ :=
          norm_add_le _ _
      _ ≤ (‖N_q - H_q‖ + ‖H_q - (1 / (I_q : ℂ)) * H_1‖) +
            ‖(1 / (I_q : ℂ))‖ * ‖H_1 - N_1‖ := by
          gcongr
          · exact norm_add_le _ _
          · rw [norm_mul]
      _ ≤ (‖N_q - H_q‖ + ‖H_q - (1 / (I_q : ℂ)) * H_1‖) + 1 * ‖N_1 - H_1‖ := by
          rw [norm_sub_rev H_1 N_1]
          gcongr
      _ = ‖N_q - H_q‖ + ‖H_q - (1 / (I_q : ℂ)) * H_1‖ + ‖N_1 - H_1‖ := by ring
  have h1 : η * Y ^ δ = Y ^ (δ - ε / 11) := by
    dsimp [η]
    rw [← Real.rpow_add hY_pos]
    congr 1; ring
  have h2 : Y ^ (δ - ε) ≤ Y ^ (δ - ε / 11) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have h3 : Y ^ (δ - ε) * η ^ (-(10 : ℝ)) = Y ^ (δ - ε / 11) := by
    dsimp [η]
    rw [← Real.rpow_mul hY_pos.le, ← Real.rpow_add hY_pos]
    congr 1; ring
  calc ‖N_q - (1 / (I_q : ℂ)) * N_1‖
      ≤ ‖N_q - H_q‖ + ‖H_q - (1 / (I_q : ℂ)) * H_1‖ + ‖N_1 - H_1‖ := htri
    _ ≤ C₁ * (η * Y ^ δ + Y ^ (δ - ε)) + C₂ * Y ^ (δ - ε) * η ^ (-(10 : ℝ)) +
          C₁ * (η * Y ^ δ + Y ^ (δ - ε)) := by linarith
    _ ≤ C₁ * (Y ^ (δ - ε / 11) + Y ^ (δ - ε / 11)) + C₂ * Y ^ (δ - ε / 11) +
          C₁ * (Y ^ (δ - ε / 11) + Y ^ (δ - ε / 11)) := by
        rw [h1, mul_assoc C₂, h3]
        gcongr
    _ = (4 * C₁ + C₂) * Y ^ (δ - ε / 11) := by ring

/-- **Lemma 4.4 (`lem:spec1`, `eq:spec1`, `Apoll19.tex:2075,2159-2164`)**:
For $T_1 \ge 1$, $T_2 \ge 1$, $K \ge 1$, $\varepsilon > 0$ with $T_2^{-\varepsilon} \le K$,
and a bilinear factor set $F_1$ of size $|F_1| \le C_0 T_1^\delta$, if for each $g_1 \in F_1$
the inner oscillatory sum $\mathcal{N}_q(g_1)$ satisfies the smoothing and mixing bounds
$|\mathcal{N}_q(g_1) - \mathcal{H}_q(g_1)| \le C_1 (\eta K T_2^\delta + T_2^{\delta - \varepsilon})$
(and likewise at level $1$) and
$\left|\mathcal{H}_q(g_1) - \frac{1}{I_q} \mathcal{H}_1(g_1)\right| \le
C_2 T_2^{\delta - \varepsilon} \eta^{-10}$ for all $\eta \in (0, 1]$, then choosing
$\eta = (T_2^{-\varepsilon} / K)^{1/11}$ and summing over $g_1 \in F_1$ gives
$$
\left|\sum_{g_1 \in F_1} \mathcal{N}_q(g_1) -
  \frac{1}{I_q} \sum_{g_1 \in F_1} \mathcal{N}_1(g_1)\right| \le
  C_0 (4 C_1 + C_2) K^{10/11} T_1^\delta T_2^{\delta - \varepsilon/11}.
$$ -/
theorem lemma_4_4_spec1_opt {Γ₁ : Type*} (F₁ : Finset Γ₁)
    (N_q H_q N_1 H_1 : Γ₁ → ℂ) (I_q T₁ T₂ K δ ε C₀ C₁ C₂ : ℝ)
    (hIq : 1 ≤ I_q) (hT₂ : 1 ≤ T₂) (hK : 1 ≤ K) (hε : 0 < ε)
    (hK_ge : T₂ ^ (-ε) ≤ K)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hF₁ : (F₁.card : ℝ) ≤ C₀ * T₁ ^ δ)
    (hsmooth_q : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖N_q g₁ - H_q g₁‖ ≤ C₁ * (η * K * T₂ ^ δ + T₂ ^ (δ - ε)))
    (hsmooth_1 : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖N_1 g₁ - H_1 g₁‖ ≤ C₁ * (η * K * T₂ ^ δ + T₂ ^ (δ - ε)))
    (hmix : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖H_q g₁ - (1 / (I_q : ℂ)) * H_1 g₁‖ ≤ C₂ * T₂ ^ (δ - ε) * η ^ (-(10 : ℝ))) :
    ‖∑ g₁ ∈ F₁, N_q g₁ - (1 / (I_q : ℂ)) * ∑ g₁ ∈ F₁, N_1 g₁‖ ≤
      C₀ * (4 * C₁ + C₂) * K ^ (10 / 11 : ℝ) * T₁ ^ δ * T₂ ^ (δ - ε / 11) := by
  have hT₂_pos : 0 < T₂ := lt_of_lt_of_le (by norm_num) hT₂
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) hK
  let η : ℝ := (T₂ ^ (-ε) / K) ^ (1 / 11 : ℝ)
  have hratio_pos : 0 < T₂ ^ (-ε) / K := by positivity
  have hratio_le : T₂ ^ (-ε) / K ≤ 1 := (div_le_one hK_pos).mpr hK_ge
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hratio_pos _
  have hη_le : η ≤ 1 := Real.rpow_le_one hratio_pos.le hratio_le (by norm_num)
  have hηK : η * K * T₂ ^ δ = K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11) := by
    dsimp [η]
    rw [Real.div_rpow (by positivity) hK_pos.le, ← Real.rpow_mul hT₂_pos.le]
    have hK_pow : K ^ (-(1 / 11 : ℝ)) * K = K ^ (10 / 11 : ℝ) := by
      calc K ^ (-(1 / 11 : ℝ)) * K
          = K ^ (-(1 / 11 : ℝ)) * K ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = K ^ (-(1 / 11 : ℝ) + 1) := (Real.rpow_add hK_pos _ _).symm
        _ = K ^ (10 / 11 : ℝ) := by congr 1; norm_num
    have hT_pow : T₂ ^ (-ε * (1 / 11 : ℝ)) * T₂ ^ δ = T₂ ^ (δ - ε / 11) := by
      rw [← Real.rpow_add hT₂_pos]
      congr 1; ring
    calc T₂ ^ (-ε * (1 / 11 : ℝ)) / K ^ (1 / 11 : ℝ) * K * T₂ ^ δ
        = (T₂ ^ (-ε * (1 / 11 : ℝ)) * T₂ ^ δ) * ((K ^ (1 / 11 : ℝ))⁻¹ * K) := by ring
      _ = T₂ ^ (δ - ε / 11) * (K ^ (-(1 / 11 : ℝ)) * K) := by
          rw [hT_pow, Real.rpow_neg hK_pos.le]
      _ = K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11) := by rw [hK_pow]; ring
  have hηmix : T₂ ^ (δ - ε) * η ^ (-(10 : ℝ)) = K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11) := by
    dsimp [η]
    rw [← Real.rpow_mul hratio_pos.le, Real.div_rpow (by positivity) hK_pos.le,
      ← Real.rpow_mul hT₂_pos.le]
    have hK_inv : (K ^ (1 / 11 * (-10 : ℝ)))⁻¹ = K ^ (10 / 11 : ℝ) := by
      rw [← Real.rpow_neg hK_pos.le]
      congr 1; norm_num
    have hT_pow : T₂ ^ (δ - ε) * T₂ ^ (-ε * (1 / 11 * (-10 : ℝ))) = T₂ ^ (δ - ε / 11) := by
      rw [← Real.rpow_add hT₂_pos]
      congr 1; ring
    calc T₂ ^ (δ - ε) * (T₂ ^ (-ε * (1 / 11 * (-10 : ℝ))) / K ^ (1 / 11 * (-10 : ℝ)))
        = (T₂ ^ (δ - ε) * T₂ ^ (-ε * (1 / 11 * (-10 : ℝ)))) *
            (K ^ (1 / 11 * (-10 : ℝ)))⁻¹ := by ring
      _ = K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11) := by rw [hT_pow, hK_inv]; ring
  have hT_le : T₂ ^ (δ - ε) ≤ K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11) := by
    have h1 : T₂ ^ (δ - ε) ≤ T₂ ^ (δ - ε / 11) :=
      Real.rpow_le_rpow_of_exponent_le hT₂ (by linarith)
    have hK1 : 1 ≤ K ^ (10 / 11 : ℝ) := Real.one_le_rpow hK (by norm_num)
    calc T₂ ^ (δ - ε)
        ≤ 1 * T₂ ^ (δ - ε / 11) := by linarith
      _ ≤ K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11) := by
          gcongr
  have hIq_inv_le : ‖(1 / (I_q : ℂ))‖ ≤ 1 := by
    rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact inv_le_one_of_one_le₀ hIq
  have hper : ∀ g₁ ∈ F₁,
      ‖N_q g₁ - (1 / (I_q : ℂ)) * N_1 g₁‖ ≤
        (4 * C₁ + C₂) * K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11) := by
    intro g₁ hg₁
    have hsq := hsmooth_q g₁ hg₁ η hη_pos hη_le
    have hs1 := hsmooth_1 g₁ hg₁ η hη_pos hη_le
    have hm := hmix g₁ hg₁ η hη_pos hη_le
    have htri : ‖N_q g₁ - (1 / (I_q : ℂ)) * N_1 g₁‖ ≤
        ‖N_q g₁ - H_q g₁‖ + ‖H_q g₁ - (1 / (I_q : ℂ)) * H_1 g₁‖ + ‖N_1 g₁ - H_1 g₁‖ := by
      have hsplit : N_q g₁ - (1 / (I_q : ℂ)) * N_1 g₁ =
          (N_q g₁ - H_q g₁) + (H_q g₁ - (1 / (I_q : ℂ)) * H_1 g₁) +
            (1 / (I_q : ℂ)) * (H_1 g₁ - N_1 g₁) := by ring
      rw [hsplit]
      calc ‖(N_q g₁ - H_q g₁) + (H_q g₁ - (1 / (I_q : ℂ)) * H_1 g₁) +
              (1 / (I_q : ℂ)) * (H_1 g₁ - N_1 g₁)‖
          ≤ ‖(N_q g₁ - H_q g₁) + (H_q g₁ - (1 / (I_q : ℂ)) * H_1 g₁)‖ +
              ‖(1 / (I_q : ℂ)) * (H_1 g₁ - N_1 g₁)‖ := norm_add_le _ _
        _ ≤ (‖N_q g₁ - H_q g₁‖ + ‖H_q g₁ - (1 / (I_q : ℂ)) * H_1 g₁‖) +
              ‖(1 / (I_q : ℂ))‖ * ‖H_1 g₁ - N_1 g₁‖ := by
            gcongr
            · exact norm_add_le _ _
            · rw [norm_mul]
        _ ≤ (‖N_q g₁ - H_q g₁‖ + ‖H_q g₁ - (1 / (I_q : ℂ)) * H_1 g₁‖) +
              1 * ‖N_1 g₁ - H_1 g₁‖ := by
            rw [norm_sub_rev (H_1 g₁) (N_1 g₁)]
            gcongr
        _ = ‖N_q g₁ - H_q g₁‖ + ‖H_q g₁ - (1 / (I_q : ℂ)) * H_1 g₁‖ +
              ‖N_1 g₁ - H_1 g₁‖ := by ring
    calc ‖N_q g₁ - (1 / (I_q : ℂ)) * N_1 g₁‖
        ≤ C₁ * (η * K * T₂ ^ δ + T₂ ^ (δ - ε)) + C₂ * T₂ ^ (δ - ε) * η ^ (-(10 : ℝ)) +
            C₁ * (η * K * T₂ ^ δ + T₂ ^ (δ - ε)) := by linarith
      _ ≤ C₁ * (K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11) + K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11)) +
            C₂ * (K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11)) +
            C₁ * (K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11) +
              K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11)) := by
          rw [hηK, mul_assoc C₂, hηmix]
          gcongr
      _ = (4 * C₁ + C₂) * K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11) := by ring
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ g₁ ∈ F₁, (N_q g₁ - (1 / (I_q : ℂ)) * N_1 g₁)‖
      ≤ ∑ g₁ ∈ F₁, ‖N_q g₁ - (1 / (I_q : ℂ)) * N_1 g₁‖ := norm_sum_le F₁ _
    _ ≤ ∑ _g₁ ∈ F₁, (4 * C₁ + C₂) * K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11) :=
        Finset.sum_le_sum hper
    _ = (F₁.card : ℝ) * ((4 * C₁ + C₂) * K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C₀ * T₁ ^ δ) * ((4 * C₁ + C₂) * K ^ (10 / 11 : ℝ) * T₂ ^ (δ - ε / 11)) := by
        gcongr
    _ = C₀ * (4 * C₁ + C₂) * K ^ (10 / 11 : ℝ) * T₁ ^ δ * T₂ ^ (δ - ε / 11) := by ring

/-- **Combined Lemma 4.1 (`lem:spec0` from Three-Range Partition + Spectral Mixing)**:
Combines `threeRange_smoothing_error` (with $|f(\gamma) - h(\gamma)| \le 2$ on the boundary
annulus $S_{\mathrm{bdry}}(\eta)$ of size
$\le C_{\mathrm{bdry}} (\eta Y^\delta + Y^{\delta - \varepsilon})$)
with `lemma_4_1_spec0_opt` to obtain
$$
\left|\mathcal{N}_q - \frac{1}{I_q} \mathcal{N}_1\right| \le
  (8 C_{\mathrm{bdry}} + C_{\mathrm{mix}}) Y^{\delta - \varepsilon/11}.
$$ -/
theorem lemma_4_1_spec0_from_threeRange {Γ : Type*} [DecidableEq Γ]
    (S_q S_1 : Finset Γ) (f_q f_1 : Γ → ℂ)
    (h_q h_1 : ℝ → Γ → ℂ)
    (S_out_q S_in_q S_bdry_q S_out_1 S_in_1 S_bdry_1 : ℝ → Finset Γ)
    (I_q Y δ ε C_bdry C_mix : ℝ)
    (hIq : 1 ≤ I_q) (hY : 1 ≤ Y) (hε : 0 < ε)
    (hC_bdry : 0 ≤ C_bdry)
    (hcover_q : ∀ η : ℝ, 0 < η → η ≤ 1 → S_q ⊆ S_out_q η ∪ S_in_q η ∪ S_bdry_q η)
    (hout_q : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ g ∈ S_out_q η, f_q g = 0 ∧ h_q η g = 0)
    (hin_q : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ g ∈ S_in_q η, f_q g = h_q η g)
    (hbdry_q : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ g ∈ S_bdry_q η, ‖f_q g - h_q η g‖ ≤ 2)
    (hcard_q : ∀ η : ℝ, 0 < η → η ≤ 1 →
      ((S_bdry_q η).card : ℝ) ≤ C_bdry * (η * Y ^ δ + Y ^ (δ - ε)))
    (hcover_1 : ∀ η : ℝ, 0 < η → η ≤ 1 → S_1 ⊆ S_out_1 η ∪ S_in_1 η ∪ S_bdry_1 η)
    (hout_1 : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ g ∈ S_out_1 η, f_1 g = 0 ∧ h_1 η g = 0)
    (hin_1 : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ g ∈ S_in_1 η, f_1 g = h_1 η g)
    (hbdry_1 : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ g ∈ S_bdry_1 η, ‖f_1 g - h_1 η g‖ ≤ 2)
    (hcard_1 : ∀ η : ℝ, 0 < η → η ≤ 1 →
      ((S_bdry_1 η).card : ℝ) ≤ C_bdry * (η * Y ^ δ + Y ^ (δ - ε)))
    (H_q_const H_1_const : ℂ)
    (hH_q : ∀ η : ℝ, 0 < η → η ≤ 1 → H_q_const = ∑ g ∈ S_q, h_q η g)
    (hH_1 : ∀ η : ℝ, 0 < η → η ≤ 1 → H_1_const = ∑ g ∈ S_1, h_1 η g)
    (hmix : ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖H_q_const - (1 / (I_q : ℂ)) * H_1_const‖ ≤ C_mix * Y ^ (δ - ε) * η ^ (-(10 : ℝ))) :
    ‖∑ g ∈ S_q, f_q g - (1 / (I_q : ℂ)) * ∑ g ∈ S_1, f_1 g‖ ≤
      (4 * (2 * C_bdry) + C_mix) * Y ^ (δ - ε / 11) := by
  refine lemma_4_1_spec0_opt (∑ g ∈ S_q, f_q g) H_q_const (∑ g ∈ S_1, f_1 g) H_1_const
    I_q Y δ ε (2 * C_bdry) C_mix hIq hY hε (by positivity) ?_ ?_ hmix
  · intro η hη0 hη1
    rw [hH_q η hη0 hη1]
    have herr := threeRange_smoothing_error S_q (S_out_q η) (S_in_q η) (S_bdry_q η)
      f_q (h_q η) 2 (hcover_q η hη0 hη1) (hout_q η hη0 hη1) (hin_q η hη0 hη1)
      (hbdry_q η hη0 hη1)
    have hc := hcard_q η hη0 hη1
    linarith
  · intro η hη0 hη1
    rw [hH_1 η hη0 hη1]
    have herr := threeRange_smoothing_error S_1 (S_out_1 η) (S_in_1 η) (S_bdry_1 η)
      f_1 (h_1 η) 2 (hcover_1 η hη0 hη1) (hout_1 η hη0 hη1) (hin_1 η hη0 hη1)
      (hbdry_1 η hη0 hη1)
    have hc := hcard_1 η hη0 hη1
    linarith

/-- **Combined Lemma 4.4 (`lem:spec1` from Three-Range Partition + Bilinear Mixing)**:
Combines `threeRange_smoothing_error` for each $g_1 \in F_1$ (with $|f(g_1, g_2) - h(g_1, g_2)|
\le 2$ on the boundary annulus $S_{\mathrm{bdry}}(g_1, \eta)$ of size
$\le C_{\mathrm{bdry}} (\eta K T_2^\delta + T_2^{\delta - \varepsilon})$) with
`lemma_4_4_spec1_opt` to obtain
$$
\left|\sum_{g_1 \in F_1} \mathcal{N}_q(g_1) -
  \frac{1}{I_q} \sum_{g_1 \in F_1} \mathcal{N}_1(g_1)\right| \le
  C_0 (8 C_{\mathrm{bdry}} + C_{\mathrm{mix}}) K^{10/11} T_1^\delta T_2^{\delta - \varepsilon/11}.
$$ -/
theorem lemma_4_4_spec1_from_threeRange {Γ₁ Γ₂ : Type*} [DecidableEq Γ₂]
    (F₁ : Finset Γ₁) (S_q S_1 : Γ₁ → Finset Γ₂)
    (f_q f_1 : Γ₁ → Γ₂ → ℂ) (h_q h_1 : Γ₁ → ℝ → Γ₂ → ℂ)
    (S_out_q S_in_q S_bdry_q S_out_1 S_in_1 S_bdry_1 : Γ₁ → ℝ → Finset Γ₂)
    (I_q T₁ T₂ K δ ε C₀ C_bdry C_mix : ℝ)
    (hIq : 1 ≤ I_q) (hT₂ : 1 ≤ T₂) (hK : 1 ≤ K) (hε : 0 < ε)
    (hK_ge : T₂ ^ (-ε) ≤ K)
    (hC_bdry : 0 ≤ C_bdry) (hC_mix : 0 ≤ C_mix)
    (hF₁ : (F₁.card : ℝ) ≤ C₀ * T₁ ^ δ)
    (hcover_q : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      S_q g₁ ⊆ S_out_q g₁ η ∪ S_in_q g₁ η ∪ S_bdry_q g₁ η)
    (hout_q : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ g₂ ∈ S_out_q g₁ η, f_q g₁ g₂ = 0 ∧ h_q g₁ η g₂ = 0)
    (hin_q : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ g₂ ∈ S_in_q g₁ η, f_q g₁ g₂ = h_q g₁ η g₂)
    (hbdry_q : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ g₂ ∈ S_bdry_q g₁ η, ‖f_q g₁ g₂ - h_q g₁ η g₂‖ ≤ 2)
    (hcard_q : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ((S_bdry_q g₁ η).card : ℝ) ≤ C_bdry * (η * K * T₂ ^ δ + T₂ ^ (δ - ε)))
    (hcover_1 : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      S_1 g₁ ⊆ S_out_1 g₁ η ∪ S_in_1 g₁ η ∪ S_bdry_1 g₁ η)
    (hout_1 : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ g₂ ∈ S_out_1 g₁ η, f_1 g₁ g₂ = 0 ∧ h_1 g₁ η g₂ = 0)
    (hin_1 : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ g₂ ∈ S_in_1 g₁ η, f_1 g₁ g₂ = h_1 g₁ η g₂)
    (hbdry_1 : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ g₂ ∈ S_bdry_1 g₁ η, ‖f_1 g₁ g₂ - h_1 g₁ η g₂‖ ≤ 2)
    (hcard_1 : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ((S_bdry_1 g₁ η).card : ℝ) ≤ C_bdry * (η * K * T₂ ^ δ + T₂ ^ (δ - ε)))
    (H_q_const H_1_const : Γ₁ → ℂ)
    (hH_q : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 → H_q_const g₁ = ∑ g₂ ∈ S_q g₁, h_q g₁ η g₂)
    (hH_1 : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 → H_1_const g₁ = ∑ g₂ ∈ S_1 g₁, h_1 g₁ η g₂)
    (hmix : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖H_q_const g₁ - (1 / (I_q : ℂ)) * H_1_const g₁‖ ≤
        C_mix * T₂ ^ (δ - ε) * η ^ (-(10 : ℝ))) :
    ‖∑ g₁ ∈ F₁, ∑ g₂ ∈ S_q g₁, f_q g₁ g₂ -
        (1 / (I_q : ℂ)) * ∑ g₁ ∈ F₁, ∑ g₂ ∈ S_1 g₁, f_1 g₁ g₂‖ ≤
      C₀ * (4 * (2 * C_bdry) + C_mix) * K ^ (10 / 11 : ℝ) * T₁ ^ δ * T₂ ^ (δ - ε / 11) := by
  refine lemma_4_4_spec1_opt F₁ (fun g₁ ↦ ∑ g₂ ∈ S_q g₁, f_q g₁ g₂) H_q_const
    (fun g₁ ↦ ∑ g₂ ∈ S_1 g₁, f_1 g₁ g₂) H_1_const I_q T₁ T₂ K δ ε C₀ (2 * C_bdry) C_mix
    hIq hT₂ hK hε hK_ge (by positivity) hC_mix hF₁ ?_ ?_ hmix
  · intro g₁ hg₁ η hη0 hη1
    rw [hH_q g₁ hg₁ η hη0 hη1]
    have herr := threeRange_smoothing_error (S_q g₁) (S_out_q g₁ η) (S_in_q g₁ η)
      (S_bdry_q g₁ η) (f_q g₁) (h_q g₁ η) 2 (hcover_q g₁ hg₁ η hη0 hη1)
      (hout_q g₁ hg₁ η hη0 hη1) (hin_q g₁ hg₁ η hη0 hη1) (hbdry_q g₁ hg₁ η hη0 hη1)
    have hc := hcard_q g₁ hg₁ η hη0 hη1
    linarith
  · intro g₁ hg₁ η hη0 hη1
    rw [hH_1 g₁ hg₁ η hη0 hη1]
    have herr := threeRange_smoothing_error (S_1 g₁) (S_out_1 g₁ η) (S_in_1 g₁ η)
      (S_bdry_1 g₁ η) (f_1 g₁) (h_1 g₁ η) 2 (hcover_1 g₁ hg₁ η hη0 hη1)
      (hout_1 g₁ hg₁ η hη0 hη1) (hin_1 g₁ hg₁ η hη0 hη1) (hbdry_1 g₁ hg₁ η hη0 hη1)
    have hc := hcard_1 g₁ hg₁ η hη0 hη1
    linarith

/-- **Hyperbolic Ball Three-Range Smoothing Bound (`Apoll19.tex:1740-1782`)**:
If $g_1 \in \mathrm{SL}_2(\mathbb{C})$ has orbital displacement $d(g_1 \cdot j, j) \le \eta$,
and $w : \mathrm{SL}_2(\mathbb{C}) \to \mathbb{C}$ satisfies $|w(g)| \le W_{\max}$, then the
difference between the $R$-ball sum of $w(g)$ and its $g_1$-shifted $R$-ball sum is bounded by
$W_{\max}$ times the cardinality of the hyperbolic annulus
$R - \eta < d(g \cdot j, j) \le R + \eta$. -/
theorem h3Ball_shift_threeRange_error (S : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (g₁ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (R η W_max : ℝ)
    (hη_g1 : h3Dist (h3Act g₁ h3Basepoint) h3Basepoint ≤ η)
    (w : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℂ)
    (hw : ∀ g ∈ S, ‖w g‖ ≤ W_max) (hW : 0 ≤ W_max) :
    let d : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ :=
      fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint
    let f : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℂ :=
      fun g ↦ if d (g₁ * g) ≤ R then w g else 0
    let h : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℂ :=
      fun g ↦ if d g ≤ R then w g else 0
    ‖∑ g ∈ S, f g - ∑ g ∈ S, h g‖ ≤
      ((S.filter (fun g ↦ R - η < d g ∧ d g ≤ R + η)).card : ℝ) * W_max := by
  intro d f h
  let S_out := S.filter (fun g ↦ R + η < d g)
  let S_in := S.filter (fun g ↦ d g ≤ R - η)
  let S_bdry := S.filter (fun g ↦ R - η < d g ∧ d g ≤ R + η)
  refine threeRange_smoothing_error S S_out S_in S_bdry f h W_max ?_ ?_ ?_ ?_
  · intro g hg
    by_cases h1 : R + η < d g
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg, h1⟩))
    · by_cases h2 : d g ≤ R - η
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg, h2⟩))
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg, ?_, ?_⟩)
        · linarith
        · linarith
  · intro g hg
    have hg_gt : R + η < d g := (Finset.mem_filter.mp hg).2
    have hη_nn : 0 ≤ η := (h3Dist_nonneg _ _).trans hη_g1
    have hdiff : |d (g₁ * g) - d g| ≤ η :=
      (abs_h3Dist_basepoint_mul_sub_le g₁ g).trans hη_g1
    have hdg1 : R < d (g₁ * g) := by
      have := (abs_sub_le_iff.mp hdiff).2
      linarith
    have hdg : R < d g := by linarith
    simp [f, h, not_le.mpr hdg1, not_le.mpr hdg]
  · intro g hg
    have hg_le : d g ≤ R - η := (Finset.mem_filter.mp hg).2
    have hη_nn : 0 ≤ η := (h3Dist_nonneg _ _).trans hη_g1
    have hdiff : |d (g₁ * g) - d g| ≤ η :=
      (abs_h3Dist_basepoint_mul_sub_le g₁ g).trans hη_g1
    have hdg1 : d (g₁ * g) ≤ R := by
      have := (abs_sub_le_iff.mp hdiff).1
      linarith
    have hdg : d g ≤ R := by linarith
    simp [f, h, hdg1, hdg]
  · intro g hg
    have hgS : g ∈ S := (Finset.mem_filter.mp hg).1
    have hwg : ‖w g‖ ≤ W_max := hw g hgS
    dsimp only [f, h]
    split_ifs with h1 h2
    · simp [hW]
    · simpa using hwg
    · simpa using hwg
    · simp [hW]

/-- **Hyperbolic Annulus Cardinality Bound from Effective Ball Counting (`Apoll19.tex:1740-1782`)**:
If $\Gamma_0 \subset \mathrm{SL}_2(\mathbb{C})$ satisfies effective hyperbolic ball counting
$\left|\#\{g \in \Gamma_0 : d(g \cdot j, j) \le r\} - C_{\mathrm{main}} e^{\delta r}\right|
\le C_{\mathrm{err}} e^{\Theta_0 r}$ for all $r \ge 0$ (with $0 \le \Theta_0 \le \delta \le 2$),
then for $R \ge 1$ and $0 < \eta \le 1$, the annulus
$R - \eta < d(g \cdot j, j) \le R + \eta$ has cardinality bounded by
$C_{\mathrm{bdry}} (\eta Y^\delta + Y^{\Theta_0})$ with $Y = e^R$. -/
theorem h3Annulus_card_le_of_ballCounting
    (Γ₀ : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (R η δ Θ₀ C_main C_err : ℝ)
    (hR : 1 ≤ R) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ ≤ δ)
    (hC_main : 0 ≤ C_main) (hC_err : 0 ≤ C_err)
    (hcount : ∀ r : ℝ, 0 ≤ r →
      |((Γ₀.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r)) :
    let d : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ :=
      fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint
    let Y : ℝ := Real.exp R
    ((Γ₀.filter (fun g ↦ R - η < d g ∧ d g ≤ R + η)).card : ℝ) ≤
      C_main * (Real.exp 2 + 1) * δ * (η * Y ^ δ) +
        2 * C_err * Real.exp 2 * Y ^ Θ₀ := by
  intro d Y
  let S_hi := Γ₀.filter (fun g ↦ d g ≤ R + η)
  let S_lo := Γ₀.filter (fun g ↦ d g ≤ R - η)
  let S_ann := Γ₀.filter (fun g ↦ R - η < d g ∧ d g ≤ R + η)
  have hsub : S_lo ⊆ S_hi := by
    intro g hg
    simp only [S_lo, S_hi, Finset.mem_filter] at hg ⊢
    exact ⟨hg.1, by linarith⟩
  have hdisj : Disjoint S_lo S_ann := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    simp only [S_lo, S_ann, Finset.mem_filter] at hg1 hg2
    linarith
  have hunion : S_lo ∪ S_ann = S_hi := by
    ext g
    simp only [Finset.mem_union, S_lo, S_ann, S_hi, Finset.mem_filter]
    constructor
    · rintro (⟨hg, h⟩ | ⟨hg, _, h⟩)
      · exact ⟨hg, by linarith⟩
      · exact ⟨hg, h⟩
    · rintro ⟨hg, h⟩
      by_cases hle : d g ≤ R - η
      · exact Or.inl ⟨hg, hle⟩
      · exact Or.inr ⟨hg, lt_of_not_ge hle, h⟩
  have hcard_eq : (S_ann.card : ℝ) = (S_hi.card : ℝ) - (S_lo.card : ℝ) := by
    have hc : S_lo.card + S_ann.card = S_hi.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcr : (S_lo.card : ℝ) + (S_ann.card : ℝ) = (S_hi.card : ℝ) := by exact_mod_cast hc
    linarith
  have hc_hi := (abs_sub_le_iff.mp (hcount (R + η) (by linarith))).1
  have hc_lo := (abs_sub_le_iff.mp (hcount (R - η) (by linarith))).2
  have hexp_diff :
      Real.exp (δ * (R + η)) - Real.exp (δ * (R - η)) ≤
        (Real.exp 2 + 1) * δ * (η * Y ^ δ) := by
    let x := δ * η
    have hx0 : 0 ≤ x := mul_nonneg hδ0 hη0.le
    have hx2 : x ≤ 2 := by
      calc δ * η ≤ 2 * 1 := mul_le_mul hδ2 hη1 hη0.le (by norm_num)
        _ = 2 := mul_one 2
    have h_exp_neg : 1 - x ≤ Real.exp (-x) := by
      linarith [Real.add_one_le_exp (-x)]
    have h_exp_pos : Real.exp x - 1 ≤ x * Real.exp x := by
      have h1 : (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_right h_exp_neg (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
      linarith
    have h_sinh : Real.exp x - Real.exp (-x) ≤ (Real.exp 2 + 1) * x := by
      have hexp_le : Real.exp x ≤ Real.exp 2 := Real.exp_le_exp.mpr hx2
      calc Real.exp x - Real.exp (-x)
          = (Real.exp x - 1) + (1 - Real.exp (-x)) := by ring
        _ ≤ x * Real.exp x + x := by linarith
        _ ≤ x * Real.exp 2 + x := by gcongr
        _ = (Real.exp 2 + 1) * x := by ring
    have hYδ : Y ^ δ = Real.exp (δ * R) := by
      dsimp only [Y]
      rw [← Real.exp_mul, mul_comm R δ]
    have hexp_hi : Real.exp (δ * (R + η)) = Real.exp (δ * R) * Real.exp x := by
      rw [mul_add, Real.exp_add]
    have hexp_lo : Real.exp (δ * (R - η)) = Real.exp (δ * R) * Real.exp (-x) := by
      rw [mul_sub, sub_eq_add_neg, Real.exp_add, show -(δ * η) = -x from rfl]
    rw [hexp_hi, hexp_lo, ← mul_sub, hYδ]
    calc Real.exp (δ * R) * (Real.exp x - Real.exp (-x))
        ≤ Real.exp (δ * R) * ((Real.exp 2 + 1) * x) :=
          mul_le_mul_of_nonneg_left h_sinh (Real.exp_pos _).le
      _ = (Real.exp 2 + 1) * δ * (η * Real.exp (δ * R)) := by
          dsimp only [x]; ring
  have hΘ_hi : Real.exp (Θ₀ * (R + η)) ≤ Real.exp 2 * Y ^ Θ₀ := by
    have hYΘ : Y ^ Θ₀ = Real.exp (Θ₀ * R) := by
      dsimp only [Y]
      rw [← Real.exp_mul, mul_comm R Θ₀]
    have hΘ2 : Θ₀ * η ≤ 2 := by
      calc Θ₀ * η ≤ δ * 1 := mul_le_mul hΘδ hη1 hη0.le hδ0
        _ ≤ 2 * 1 := by linarith
        _ = 2 := mul_one 2
    rw [hYΘ, mul_add, Real.exp_add, mul_comm (Real.exp 2)]
    gcongr
  have hΘ_lo : Real.exp (Θ₀ * (R - η)) ≤ Real.exp 2 * Y ^ Θ₀ := by
    have hYΘ : Y ^ Θ₀ = Real.exp (Θ₀ * R) := by
      dsimp only [Y]
      rw [← Real.exp_mul, mul_comm R Θ₀]
    have hle : Θ₀ * (R - η) ≤ Θ₀ * R + 2 := by
      have h1 : 0 ≤ Θ₀ * η := mul_nonneg hΘ0 hη0.le
      linarith
    rw [hYΘ, mul_comm (Real.exp 2), ← Real.exp_add]
    exact Real.exp_le_exp.mpr hle
  calc (S_ann.card : ℝ)
      = (S_hi.card : ℝ) - (S_lo.card : ℝ) := hcard_eq
    _ ≤ (C_main * Real.exp (δ * (R + η)) + C_err * Real.exp (Θ₀ * (R + η))) -
          (C_main * Real.exp (δ * (R - η)) - C_err * Real.exp (Θ₀ * (R - η))) := by
        linarith
    _ = C_main * (Real.exp (δ * (R + η)) - Real.exp (δ * (R - η))) +
          C_err * (Real.exp (Θ₀ * (R + η)) + Real.exp (Θ₀ * (R - η))) := by ring
    _ ≤ C_main * ((Real.exp 2 + 1) * δ * (η * Y ^ δ)) +
          C_err * (Real.exp 2 * Y ^ Θ₀ + Real.exp 2 * Y ^ Θ₀) := by
        gcongr
    _ = C_main * (Real.exp 2 + 1) * δ * (η * Y ^ δ) + 2 * C_err * Real.exp 2 * Y ^ Θ₀ := by
        ring

/-- **Section 4 `lem:spec0` from Effective Hyperbolic Ball Counting**:
Combines `h3Ball_shift_threeRange_error`, `h3Annulus_card_le_of_ballCounting`, and
`lemma_4_1_spec0_opt` to bound the shifted congruence-vs-unrestricted hyperbolic ball discrepancy
by $(4 C_{\mathrm{bdry}} + C_{\mathrm{mix}}) Y^{\delta - \varepsilon / 11}$ where $Y = e^R$,
$\varepsilon = \delta - \Theta_0$, and
$C_{\mathrm{bdry}} = C_{\mathrm{main}} (e^2 + 1) \delta + 2 C_{\mathrm{err}} e^2$. -/
theorem lemma_4_1_spec0_from_h3Ball
    (Γ_q Γ_1 : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (g_q g_1 : ℝ → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (w_q w_1 : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℂ)
    (I_q R δ Θ₀ C_main C_err C_mix : ℝ)
    (hIq : 1 ≤ I_q) (hR : 1 ≤ R)
    (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ < δ)
    (hC_main : 0 ≤ C_main) (hC_err : 0 ≤ C_err)
    (hw_q : ∀ g ∈ Γ_q, ‖w_q g‖ ≤ 1)
    (hw_1 : ∀ g ∈ Γ_1, ‖w_1 g‖ ≤ 1)
    (hg_q : ∀ η : ℝ, 0 < η → η ≤ 1 →
      h3Dist (h3Act (g_q η) h3Basepoint) h3Basepoint ≤ η)
    (hg_1 : ∀ η : ℝ, 0 < η → η ≤ 1 →
      h3Dist (h3Act (g_1 η) h3Basepoint) h3Basepoint ≤ η)
    (hcount_q : ∀ r : ℝ, 0 ≤ r →
      |((Γ_q.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (hcount_1 : ∀ r : ℝ, 0 ≤ r →
      |((Γ_1.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (N_q N_1 H_q H_1 : ℂ)
    (hH_q : H_q = ∑ g ∈ Γ_q,
      if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R then w_q g else 0)
    (hH_1 : H_1 = ∑ g ∈ Γ_1,
      if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R then w_1 g else 0)
    (hN_q : ∀ η : ℝ, 0 < η → η ≤ 1 → N_q = ∑ g ∈ Γ_q,
      if h3Dist (h3Act (g_q η * g) h3Basepoint) h3Basepoint ≤ R then w_q g else 0)
    (hN_1 : ∀ η : ℝ, 0 < η → η ≤ 1 → N_1 = ∑ g ∈ Γ_1,
      if h3Dist (h3Act (g_1 η * g) h3Basepoint) h3Basepoint ≤ R then w_1 g else 0)
    (hmix : ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖H_q - (1 / (I_q : ℂ)) * H_1‖ ≤
        C_mix * (Real.exp R) ^ (δ - (δ - Θ₀)) * η ^ (-(10 : ℝ))) :
    let Y : ℝ := Real.exp R
    let ε : ℝ := δ - Θ₀
    let C_bdry : ℝ := C_main * (Real.exp 2 + 1) * δ + 2 * C_err * Real.exp 2
    ‖N_q - (1 / (I_q : ℂ)) * N_1‖ ≤ (4 * C_bdry + C_mix) * Y ^ (δ - ε / 11) := by
  intro Y ε C_bdry
  have hY : 1 ≤ Y := Real.one_le_exp (by linarith)
  have hε : 0 < ε := sub_pos.mpr hΘδ
  have hC_bdry : 0 ≤ C_bdry := by positivity
  have hΘ_eq : Θ₀ = δ - ε := by dsimp only [ε]; ring
  refine lemma_4_1_spec0_opt N_q H_q N_1 H_1 I_q Y δ ε C_bdry C_mix hIq hY hε hC_bdry ?_ ?_ hmix
  · intro η hη0 hη1
    rw [hN_q η hη0 hη1, hH_q]
    have hshift := h3Ball_shift_threeRange_error Γ_q (g_q η) R η 1 (hg_q η hη0 hη1)
      w_q hw_q zero_le_one
    have hann := h3Annulus_card_le_of_ballCounting Γ_q R η δ Θ₀ C_main C_err
      hR hη0 hη1 hδ0 hδ2 hΘ0 hΘδ.le hC_main hC_err hcount_q
    dsimp only at hshift hann
    rw [mul_one] at hshift
    have hbd : C_main * (Real.exp 2 + 1) * δ * (η * Y ^ δ) + 2 * C_err * Real.exp 2 * Y ^ Θ₀ ≤
        C_bdry * (η * Y ^ δ + Y ^ (δ - ε)) := by
      have h1 : 0 ≤ C_main * (Real.exp 2 + 1) * δ := by positivity
      have h2 : 0 ≤ 2 * C_err * Real.exp 2 := by positivity
      have h3 : 0 ≤ η * Y ^ δ := by positivity
      rw [← hΘ_eq]
      have h4 : 0 ≤ Y ^ Θ₀ := by positivity
      dsimp only [C_bdry]
      nlinarith
    exact hshift.trans (hann.trans hbd)
  · intro η hη0 hη1
    rw [hN_1 η hη0 hη1, hH_1]
    have hshift := h3Ball_shift_threeRange_error Γ_1 (g_1 η) R η 1 (hg_1 η hη0 hη1)
      w_1 hw_1 zero_le_one
    have hann := h3Annulus_card_le_of_ballCounting Γ_1 R η δ Θ₀ C_main C_err
      hR hη0 hη1 hδ0 hδ2 hΘ0 hΘδ.le hC_main hC_err hcount_1
    dsimp only at hshift hann
    rw [mul_one] at hshift
    have hbd : C_main * (Real.exp 2 + 1) * δ * (η * Y ^ δ) + 2 * C_err * Real.exp 2 * Y ^ Θ₀ ≤
        C_bdry * (η * Y ^ δ + Y ^ (δ - ε)) := by
      have h1 : 0 ≤ C_main * (Real.exp 2 + 1) * δ := by positivity
      have h2 : 0 ≤ 2 * C_err * Real.exp 2 := by positivity
      have h3 : 0 ≤ η * Y ^ δ := by positivity
      rw [← hΘ_eq]
      have h4 : 0 ≤ Y ^ Θ₀ := by positivity
      dsimp only [C_bdry]
      nlinarith
    exact hshift.trans (hann.trans hbd)

/-- **Spec 1 (`lemma_4_4_spec1`) from `h3Dist` Ball Counting**:
Instantiates `lemma_4_4_spec1_opt` directly from hyperbolic-ball counting errors
(`h3Ball_shift_threeRange_error`, `h3Annulus_card_le_of_ballCounting`) on each fiber
`Γ_q g₁, Γ_1 g₁ ⊆ SL₂(ℂ)` over `g₁ ∈ F₁`. -/
theorem lemma_4_4_spec1_from_h3Ball {Γ₁ : Type*} (F₁ : Finset Γ₁)
    (Γ_q Γ_1 : Γ₁ → Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (g_q g_1 : Γ₁ → ℝ → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (w_q w_1 : Γ₁ → Matrix.SpecialLinearGroup (Fin 2) ℂ → ℂ)
    (I_q T₁ R₂ K δ Θ₀ C₀ C_main C_err C₂ : ℝ)
    (hIq : 1 ≤ I_q) (hR₂ : 1 ≤ R₂) (hK : 1 ≤ K)
    (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ < δ)
    (hK_ge : (Real.exp R₂) ^ (-(δ - Θ₀)) ≤ K)
    (hC_main : 0 ≤ C_main) (hC_err : 0 ≤ C_err) (hC₂ : 0 ≤ C₂)
    (hF₁ : (F₁.card : ℝ) ≤ C₀ * T₁ ^ δ)
    (hw_q : ∀ g₁ ∈ F₁, ∀ g₂ ∈ Γ_q g₁, ‖w_q g₁ g₂‖ ≤ 1)
    (hw_1 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ Γ_1 g₁, ‖w_1 g₁ g₂‖ ≤ 1)
    (hg_q : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      h3Dist (h3Act (g_q g₁ η) h3Basepoint) h3Basepoint ≤ η)
    (hg_1 : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      h3Dist (h3Act (g_1 g₁ η) h3Basepoint) h3Basepoint ≤ η)
    (hcount_q : ∀ g₁ ∈ F₁, ∀ r : ℝ, 0 ≤ r →
      |(((Γ_q g₁).filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (hcount_1 : ∀ g₁ ∈ F₁, ∀ r : ℝ, 0 ≤ r →
      |(((Γ_1 g₁).filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (N_q N_1 H_q H_1 : Γ₁ → ℂ)
    (hH_q : ∀ g₁ ∈ F₁, H_q g₁ = ∑ g₂ ∈ Γ_q g₁,
      if h3Dist (h3Act g₂ h3Basepoint) h3Basepoint ≤ R₂ then w_q g₁ g₂ else 0)
    (hH_1 : ∀ g₁ ∈ F₁, H_1 g₁ = ∑ g₂ ∈ Γ_1 g₁,
      if h3Dist (h3Act g₂ h3Basepoint) h3Basepoint ≤ R₂ then w_1 g₁ g₂ else 0)
    (hN_q : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 → N_q g₁ = ∑ g₂ ∈ Γ_q g₁,
      if h3Dist (h3Act (g_q g₁ η * g₂) h3Basepoint) h3Basepoint ≤ R₂ then w_q g₁ g₂ else 0)
    (hN_1 : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 → N_1 g₁ = ∑ g₂ ∈ Γ_1 g₁,
      if h3Dist (h3Act (g_1 g₁ η * g₂) h3Basepoint) h3Basepoint ≤ R₂ then w_1 g₁ g₂ else 0)
    (hmix : ∀ g₁ ∈ F₁, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖H_q g₁ - (1 / (I_q : ℂ)) * H_1 g₁‖ ≤
        C₂ * (Real.exp R₂) ^ (δ - (δ - Θ₀)) * η ^ (-(10 : ℝ))) :
    let T₂ : ℝ := Real.exp R₂
    let ε : ℝ := δ - Θ₀
    let C_bdry : ℝ := C_main * (Real.exp 2 + 1) * δ + 2 * C_err * Real.exp 2
    ‖∑ g₁ ∈ F₁, N_q g₁ - (1 / (I_q : ℂ)) * ∑ g₁ ∈ F₁, N_1 g₁‖ ≤
      C₀ * (4 * C_bdry + C₂) * K ^ (10 / 11 : ℝ) * T₁ ^ δ * T₂ ^ (δ - ε / 11) := by
  intro T₂ ε C_bdry
  have hT₂ : 1 ≤ T₂ := Real.one_le_exp (by linarith)
  have hε : 0 < ε := sub_pos.mpr hΘδ
  have hC_bdry : 0 ≤ C_bdry := by positivity
  have hΘ_eq : Θ₀ = δ - ε := by dsimp only [ε]; ring
  refine lemma_4_4_spec1_opt F₁ N_q H_q N_1 H_1 I_q T₁ T₂ K δ ε C₀ C_bdry C₂
    hIq hT₂ hK hε hK_ge hC_bdry hC₂ hF₁ ?_ ?_ hmix
  · intro g₁ hg₁ η hη0 hη1
    rw [hN_q g₁ hg₁ η hη0 hη1, hH_q g₁ hg₁]
    have hshift := h3Ball_shift_threeRange_error (Γ_q g₁) (g_q g₁ η) R₂ η 1
      (hg_q g₁ hg₁ η hη0 hη1) (w_q g₁) (hw_q g₁ hg₁) zero_le_one
    have hann := h3Annulus_card_le_of_ballCounting (Γ_q g₁) R₂ η δ Θ₀ C_main C_err
      hR₂ hη0 hη1 hδ0 hδ2 hΘ0 hΘδ.le hC_main hC_err (hcount_q g₁ hg₁)
    dsimp only at hshift hann
    rw [mul_one] at hshift
    have hbd : C_main * (Real.exp 2 + 1) * δ * (η * T₂ ^ δ) + 2 * C_err * Real.exp 2 * T₂ ^ Θ₀ ≤
        C_bdry * (η * K * T₂ ^ δ + T₂ ^ (δ - ε)) := by
      have h1 : 0 ≤ C_main * (Real.exp 2 + 1) * δ := by positivity
      have h2 : 0 ≤ 2 * C_err * Real.exp 2 := by positivity
      have h3 : 0 ≤ η * T₂ ^ δ := by positivity
      have h4 : η * T₂ ^ δ ≤ η * K * T₂ ^ δ := by nlinarith
      rw [← hΘ_eq]
      have h5 : 0 ≤ T₂ ^ Θ₀ := by positivity
      dsimp only [C_bdry]
      nlinarith
    exact hshift.trans (hann.trans hbd)
  · intro g₁ hg₁ η hη0 hη1
    rw [hN_1 g₁ hg₁ η hη0 hη1, hH_1 g₁ hg₁]
    have hshift := h3Ball_shift_threeRange_error (Γ_1 g₁) (g_1 g₁ η) R₂ η 1
      (hg_1 g₁ hg₁ η hη0 hη1) (w_1 g₁) (hw_1 g₁ hg₁) zero_le_one
    have hann := h3Annulus_card_le_of_ballCounting (Γ_1 g₁) R₂ η δ Θ₀ C_main C_err
      hR₂ hη0 hη1 hδ0 hδ2 hΘ0 hΘδ.le hC_main hC_err (hcount_1 g₁ hg₁)
    dsimp only at hshift hann
    rw [mul_one] at hshift
    have hbd : C_main * (Real.exp 2 + 1) * δ * (η * T₂ ^ δ) + 2 * C_err * Real.exp 2 * T₂ ^ Θ₀ ≤
        C_bdry * (η * K * T₂ ^ δ + T₂ ^ (δ - ε)) := by
      have h1 : 0 ≤ C_main * (Real.exp 2 + 1) * δ := by positivity
      have h2 : 0 ≤ 2 * C_err * Real.exp 2 := by positivity
      have h3 : 0 ≤ η * T₂ ^ δ := by positivity
      have h4 : η * T₂ ^ δ ≤ η * K * T₂ ^ δ := by nlinarith
      rw [← hΘ_eq]
      have h5 : 0 ≤ T₂ ^ Θ₀ := by positivity
      dsimp only [C_bdry]
      nlinarith
    exact hshift.trans (hann.trans hbd)

/-- **Coset Hyperbolic-Ball Counting from Total Ball Counting & Coset Equidistribution**:
combines the total ball count `|#(Γ_1 ∩ B_r) - C_main * e^{δ r}| ≤ C_err * e^{Θ₀ r}`
with the coset equidistribution bound
`|#(Γ_q ∩ B_r) - (1 / I_q) * #(Γ_1 ∩ B_r)| ≤ C_mix * e^{Θ₁ r}`
to deduce the coset ball count with main term `(C_main / I_q) * e^{δ r}`
and exponent `max Θ₀ Θ₁`. -/
theorem coset_h3BallCount_of_equidist
    (Γ_q Γ_1 : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (I_q δ Θ₀ Θ₁ C_main C_err C_mix : ℝ)
    (hIq : 0 < I_q) (hC_err : 0 ≤ C_err) (hC_mix : 0 ≤ C_mix)
    (hcount_1 : ∀ r : ℝ, 0 ≤ r →
      |((Γ_1.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (hequidist : ∀ r : ℝ, 0 ≤ r →
      |((Γ_q.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        (1 / I_q) * ((Γ_1.filter (fun g ↦
          h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ)| ≤
        C_mix * Real.exp (Θ₁ * r)) :
    ∀ r : ℝ, 0 ≤ r →
      |((Γ_q.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        (C_main / I_q) * Real.exp (δ * r)| ≤
        (C_err / I_q + C_mix) * Real.exp (max Θ₀ Θ₁ * r) := by
  intro r hr
  let n_q : ℝ := ((Γ_q.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ)
  let n_1 : ℝ := ((Γ_1.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ)
  have h1 := hcount_1 r hr
  have h2 := hequidist r hr
  have hexp0 : Real.exp (Θ₀ * r) ≤ Real.exp (max Θ₀ Θ₁ * r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
  have hexp1 : Real.exp (Θ₁ * r) ≤ Real.exp (max Θ₀ Θ₁ * r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)
  have hdiv : |(1 / I_q) * (n_1 - C_main * Real.exp (δ * r))| ≤
      (C_err / I_q) * Real.exp (Θ₀ * r) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hIq)]
    calc (1 / I_q) * |n_1 - C_main * Real.exp (δ * r)|
        ≤ (1 / I_q) * (C_err * Real.exp (Θ₀ * r)) :=
          mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hIq.le)
      _ = (C_err / I_q) * Real.exp (Θ₀ * r) := by ring
  have htri : |n_q - (C_main / I_q) * Real.exp (δ * r)| ≤
      |n_q - (1 / I_q) * n_1| + |(1 / I_q) * (n_1 - C_main * Real.exp (δ * r))| := by
    have heq : n_q - (C_main / I_q) * Real.exp (δ * r) =
        (n_q - (1 / I_q) * n_1) + (1 / I_q) * (n_1 - C_main * Real.exp (δ * r)) := by
      ring
    rw [heq]
    exact abs_add_le _ _
  calc |n_q - (C_main / I_q) * Real.exp (δ * r)|
      ≤ C_mix * Real.exp (Θ₁ * r) + (C_err / I_q) * Real.exp (Θ₀ * r) := by linarith
    _ ≤ C_mix * Real.exp (max Θ₀ Θ₁ * r) + (C_err / I_q) * Real.exp (max Θ₀ Θ₁ * r) := by
        gcongr
    _ = (C_err / I_q + C_mix) * Real.exp (max Θ₀ Θ₁ * r) := by ring

/-- **Coset Weighted-Sum Mixing from Shell-Wise Ball Equidistribution**:
if a weight `w : SL₂(ℂ) → ℂ` is approximated within `ε_w` on each of $M$ radius shells
`[r k, r (k+1))` partitioning `[0, R]` (with `r 0 = 0`, `r M = R`), and the unweighted
ball count in `Γ_q` matches `(1 / I_q)` times `Γ_1` up to `C_mix * (e^R)^Θ₁`, then
the weighted sum `H_q` matches `(1 / I_q) * H_1` up to
`2 * ε_w * |Γ_1 ∩ B_R| + 2 * M * C_mix * (e^R)^Θ₁`. -/
theorem coset_weighted_sum_mix_of_shell_equidist
    (Γ_q Γ_1 : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hsub : Γ_q ⊆ Γ_1)
    (w : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℂ)
    (I_q R Θ₁ C_mix ε_w : ℝ) (M : ℕ) (r : ℕ → ℝ) (w_shell : ℕ → ℂ)
    (hIq : 1 ≤ I_q) (hC_mix : 0 ≤ C_mix) (hε_w : 0 ≤ ε_w) (hM : 1 ≤ M)
    (hr0 : r 0 = 0) (hrM : r M = R) (hrmono : ∀ k < M, r k ≤ r (k + 1))
    (hw_shell : ∀ k < M, ∀ g ∈ Γ_1,
      r k ≤ h3Dist (h3Act g h3Basepoint) h3Basepoint →
      h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r (k + 1) →
      ‖w g - w_shell k‖ ≤ ε_w)
    (hw_bd : ∀ k < M, ‖w_shell k‖ ≤ 1)
    (hequidist : ∀ t : ℝ, 0 ≤ t → t ≤ R →
      |((Γ_q.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ) -
        (1 / I_q) * ((Γ_1.filter (fun g ↦
          h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ)| ≤
        C_mix * (Real.exp R) ^ Θ₁) :
    let H_q : ℂ := ∑ g ∈ Γ_q,
      if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R then w g else 0
    let H_1 : ℂ := ∑ g ∈ Γ_1,
      if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R then w g else 0
    ‖H_q - (1 / (I_q : ℂ)) * H_1‖ ≤
      2 * ε_w * ((Γ_1.filter (fun g ↦
        h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R)).card : ℝ) +
      2 * (M : ℝ) * C_mix * (Real.exp R) ^ Θ₁ := by
  intro H_q H_1
  let B := fun (Γ : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)) (t : ℝ) ↦
    Γ.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)
  have hr_nonneg : ∀ k ≤ M, 0 ≤ r k := by
    intro k hk
    induction k with
    | zero => rw [hr0]
    | succ k ih => exact (ih (by omega)).trans (hrmono k (by omega))
  have hr_le_R : ∀ k ≤ M, r k ≤ R := by
    intro k hk
    have hdiff : M = k + (M - k) := by omega
    have hmono_chain : ∀ m : ℕ, k + m ≤ M → r k ≤ r (k + m) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih => exact (ih (by omega)).trans (hrmono (k + m) (by omega))
    calc r k ≤ r (k + (M - k)) := hmono_chain (M - k) (by omega)
      _ = r M := by congr 1; omega
      _ = R := hrM
  let shell := fun (Γ : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)) (k : ℕ) ↦
    match k with
    | 0 => B Γ (r 1)
    | j + 1 => B Γ (r (j + 2)) \ B Γ (r (j + 1))
  have hB_mono : ∀ (Γ : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)) (k : ℕ),
      k < M → B Γ (r k) ⊆ B Γ (r (k + 1)) := by
    intro Γ k hk g hg
    simp only [B, Finset.mem_filter] at hg ⊢
    exact ⟨hg.1, hg.2.trans (hrmono k hk)⟩
  have hshell_sum : ∀ {α : Type} [AddCommMonoid α]
      (Γ : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)) (f : _ → α) (m : ℕ),
      1 ≤ m → m ≤ M →
      ∑ g ∈ B Γ (r m), f g = ∑ k ∈ Finset.range m, ∑ g ∈ shell Γ k, f g := by
    intro α _ Γ f m hm1 hmM
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm1 with h1 | hm_gt
      · have hm0 : m = 0 := by omega
        subst hm0
        simp [shell]
      · have hm1' : 1 ≤ m := by omega
        have hsub_m : B Γ (r m) ⊆ B Γ (r (m + 1)) := hB_mono Γ m (by omega)
        have hsplit : B Γ (r (m + 1)) = B Γ (r m) ∪ (B Γ (r (m + 1)) \ B Γ (r m)) :=
          (Finset.union_sdiff_of_subset hsub_m).symm
        have hdisj : Disjoint (B Γ (r m)) (B Γ (r (m + 1)) \ B Γ (r m)) :=
          disjoint_sdiff_self_right
        rw [Finset.sum_range_succ, ← ih hm1' (by omega)]
        conv_lhs => rw [hsplit, Finset.sum_union hdisj]
        cases m with
        | zero => omega
        | succ j => rfl
  have hshell_card_sum : ∀ (Γ : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)),
      ((B Γ R).card : ℝ) = ∑ k ∈ Finset.range M, ((shell Γ k).card : ℝ) := by
    intro Γ
    have hs := hshell_sum (α := ℝ) Γ (fun _ ↦ (1 : ℝ)) M hM le_rfl
    rw [← hrM]
    simpa using hs
  have hH_q_eq : H_q = ∑ k ∈ Finset.range M, ∑ g ∈ shell Γ_q k, w g := by
    have h1 : H_q = ∑ g ∈ B Γ_q (r M), w g := by
      dsimp only [H_q, B]
      rw [hrM, ← Finset.sum_filter]
    rw [h1, hshell_sum Γ_q w M hM le_rfl]
  have hH_1_eq : H_1 = ∑ k ∈ Finset.range M, ∑ g ∈ shell Γ_1 k, w g := by
    have h1 : H_1 = ∑ g ∈ B Γ_1 (r M), w g := by
      dsimp only [H_1, B]
      rw [hrM, ← Finset.sum_filter]
    rw [h1, hshell_sum Γ_1 w M hM le_rfl]
  have hshell_diff_err : ∀ k ∈ Finset.range M,
      ‖∑ g ∈ shell Γ_q k, (w g - w_shell k)‖ ≤ ε_w * ((shell Γ_q k).card : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    refine (norm_sum_le _ _).trans ?_
    calc ∑ g ∈ shell Γ_q k, ‖w g - w_shell k‖
        ≤ ∑ _g ∈ shell Γ_q k, ε_w := by
          refine Finset.sum_le_sum fun g hg ↦ ?_
          cases k with
          | zero =>
            simp only [shell, B, Finset.mem_filter] at hg
            exact hw_shell 0 hk g (hsub hg.1)
              (hr0 ▸ h3Dist_nonneg _ _) hg.2
          | succ j =>
            simp only [shell, B, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hg
            exact hw_shell (j + 1) hk g (hsub hg.1.1)
              (hg.2 hg.1.1).le hg.1.2
      _ = ε_w * ((shell Γ_q k).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hshell_diff_err1 : ∀ k ∈ Finset.range M,
      ‖∑ g ∈ shell Γ_1 k, (w g - w_shell k)‖ ≤ ε_w * ((shell Γ_1 k).card : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    refine (norm_sum_le _ _).trans ?_
    calc ∑ g ∈ shell Γ_1 k, ‖w g - w_shell k‖
        ≤ ∑ _g ∈ shell Γ_1 k, ε_w := by
          refine Finset.sum_le_sum fun g hg ↦ ?_
          cases k with
          | zero =>
            simp only [shell, B, Finset.mem_filter] at hg
            exact hw_shell 0 hk g hg.1 (hr0 ▸ h3Dist_nonneg _ _) hg.2
          | succ j =>
            simp only [shell, B, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hg
            exact hw_shell (j + 1) hk g hg.1.1 (hg.2 hg.1.1).le hg.1.2
      _ = ε_w * ((shell Γ_1 k).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hshell_count_mix : ∀ k ∈ Finset.range M,
      |((shell Γ_q k).card : ℝ) - (1 / I_q) * ((shell Γ_1 k).card : ℝ)| ≤
        2 * C_mix * (Real.exp R) ^ Θ₁ := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hnn : 0 ≤ C_mix * (Real.exp R) ^ Θ₁ :=
      mul_nonneg hC_mix (Real.rpow_nonneg (Real.exp_pos _).le _)
    cases k with
    | zero =>
      dsimp only [shell]
      have he1 := hequidist (r 1) (hr_nonneg 1 hM) (hr_le_R 1 hM)
      linarith
    | succ j =>
      have hj_le : j + 2 ≤ M := by omega
      have hj1_le : j + 1 ≤ M := by omega
      have hcard_eq : ∀ (Γ : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)),
          ((shell Γ (j + 1)).card : ℝ) =
            ((B Γ (r (j + 2))).card : ℝ) - ((B Γ (r (j + 1))).card : ℝ) := by
        intro Γ
        dsimp only [shell]
        have hsub_j := hB_mono Γ (j + 1) hk
        rw [Finset.card_sdiff_of_subset hsub_j, Nat.cast_sub (Finset.card_le_card hsub_j)]
      rw [hcard_eq Γ_q, hcard_eq Γ_1]
      have he2 := hequidist (r (j + 2)) (hr_nonneg (j + 2) hj_le) (hr_le_R (j + 2) hj_le)
      have he1 := hequidist (r (j + 1)) (hr_nonneg (j + 1) hj1_le) (hr_le_R (j + 1) hj1_le)
      have htri : |((B Γ_q (r (j + 2))).card : ℝ) - ((B Γ_q (r (j + 1))).card : ℝ) -
          (1 / I_q) * (((B Γ_1 (r (j + 2))).card : ℝ) - ((B Γ_1 (r (j + 1))).card : ℝ))| ≤
          |((B Γ_q (r (j + 2))).card : ℝ) - (1 / I_q) * ((B Γ_1 (r (j + 2))).card : ℝ)| +
          |((B Γ_q (r (j + 1))).card : ℝ) - (1 / I_q) * ((B Γ_1 (r (j + 1))).card : ℝ)| := by
        have heq : ((B Γ_q (r (j + 2))).card : ℝ) - ((B Γ_q (r (j + 1))).card : ℝ) -
            (1 / I_q) * (((B Γ_1 (r (j + 2))).card : ℝ) - ((B Γ_1 (r (j + 1))).card : ℝ)) =
            (((B Γ_q (r (j + 2))).card : ℝ) - (1 / I_q) * ((B Γ_1 (r (j + 2))).card : ℝ)) -
            (((B Γ_q (r (j + 1))).card : ℝ) - (1 / I_q) * ((B Γ_1 (r (j + 1))).card : ℝ)) := by
          ring
        rw [heq]
        exact abs_sub _ _
      linarith
  have hdecomp : H_q - (1 / (I_q : ℂ)) * H_1 =
      ∑ k ∈ Finset.range M,
        ((∑ g ∈ shell Γ_q k, (w g - w_shell k)) -
          (1 / (I_q : ℂ)) * (∑ g ∈ shell Γ_1 k, (w g - w_shell k)) +
          w_shell k *
            ((((shell Γ_q k).card : ℝ) - (1 / I_q) * ((shell Γ_1 k).card : ℝ) : ℝ) : ℂ)) := by
    rw [hH_q_eq, hH_1_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  have hterm_le : ∀ k ∈ Finset.range M,
      ‖(∑ g ∈ shell Γ_q k, (w g - w_shell k)) -
        (1 / (I_q : ℂ)) * (∑ g ∈ shell Γ_1 k, (w g - w_shell k)) +
        w_shell k * ((((shell Γ_q k).card : ℝ) - (1 / I_q) * ((shell Γ_1 k).card : ℝ) : ℝ) : ℂ)‖ ≤
      ε_w * ((shell Γ_q k).card : ℝ) + ε_w * ((shell Γ_1 k).card : ℝ) +
        2 * C_mix * (Real.exp R) ^ Θ₁ := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hIq_pos : (0 : ℝ) < I_q := by linarith
    have hinv_le : ‖(1 : ℂ) / (I_q : ℂ)‖ ≤ 1 := by
      rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hIq_pos.le]
      exact inv_le_one_of_one_le₀ hIq
    have h1 := hshell_diff_err k (Finset.mem_range.mpr hk)
    have h2 : ‖(1 / (I_q : ℂ)) * (∑ g ∈ shell Γ_1 k, (w g - w_shell k))‖ ≤
        ε_w * ((shell Γ_1 k).card : ℝ) := by
      rw [norm_mul]
      calc ‖(1 : ℂ) / (I_q : ℂ)‖ * ‖∑ g ∈ shell Γ_1 k, (w g - w_shell k)‖
          ≤ 1 * (ε_w * ((shell Γ_1 k).card : ℝ)) :=
            mul_le_mul hinv_le (hshell_diff_err1 k (Finset.mem_range.mpr hk))
              (norm_nonneg _) zero_le_one
        _ = ε_w * ((shell Γ_1 k).card : ℝ) := one_mul _
    have h3 : ‖w_shell k * ((((shell Γ_q k).card : ℝ) -
          (1 / I_q) * ((shell Γ_1 k).card : ℝ) : ℝ) : ℂ)‖ ≤
        2 * C_mix * (Real.exp R) ^ Θ₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖w_shell k‖ * |((shell Γ_q k).card : ℝ) - (1 / I_q) * ((shell Γ_1 k).card : ℝ)|
          ≤ 1 * (2 * C_mix * (Real.exp R) ^ Θ₁) :=
            mul_le_mul (hw_bd k hk) (hshell_count_mix k (Finset.mem_range.mpr hk))
              (abs_nonneg _) zero_le_one
        _ = 2 * C_mix * (Real.exp R) ^ Θ₁ := one_mul _
    calc ‖(∑ g ∈ shell Γ_q k, (w g - w_shell k)) -
          (1 / (I_q : ℂ)) * (∑ g ∈ shell Γ_1 k, (w g - w_shell k)) +
          w_shell k * ((((shell Γ_q k).card : ℝ) - (1 / I_q) * ((shell Γ_1 k).card : ℝ) : ℝ) : ℂ)‖
        ≤ ‖(∑ g ∈ shell Γ_q k, (w g - w_shell k)) -
            (1 / (I_q : ℂ)) * (∑ g ∈ shell Γ_1 k, (w g - w_shell k))‖ +
          ‖w_shell k * ((((shell Γ_q k).card : ℝ) -
            (1 / I_q) * ((shell Γ_1 k).card : ℝ) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖∑ g ∈ shell Γ_q k, (w g - w_shell k)‖ +
            ‖(1 / (I_q : ℂ)) * (∑ g ∈ shell Γ_1 k, (w g - w_shell k))‖) +
          ‖w_shell k * ((((shell Γ_q k).card : ℝ) -
            (1 / I_q) * ((shell Γ_1 k).card : ℝ) : ℝ) : ℂ)‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ε_w * ((shell Γ_q k).card : ℝ) + ε_w * ((shell Γ_1 k).card : ℝ) +
            2 * C_mix * (Real.exp R) ^ Θ₁ := by linarith
  have hB_q_le : ((B Γ_q R).card : ℝ) ≤ ((B Γ_1 R).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  calc ‖H_q - (1 / (I_q : ℂ)) * H_1‖
      ≤ ∑ k ∈ Finset.range M,
          ‖(∑ g ∈ shell Γ_q k, (w g - w_shell k)) -
            (1 / (I_q : ℂ)) * (∑ g ∈ shell Γ_1 k, (w g - w_shell k)) +
            w_shell k *
              ((((shell Γ_q k).card : ℝ) -
                (1 / I_q) * ((shell Γ_1 k).card : ℝ) : ℝ) : ℂ)‖ := by
        rw [hdecomp]; exact norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range M,
          (ε_w * ((shell Γ_q k).card : ℝ) + ε_w * ((shell Γ_1 k).card : ℝ) +
            2 * C_mix * (Real.exp R) ^ Θ₁) := Finset.sum_le_sum hterm_le
    _ = ε_w * ((B Γ_q R).card : ℝ) + ε_w * ((B Γ_1 R).card : ℝ) +
          2 * (M : ℝ) * C_mix * (Real.exp R) ^ Θ₁ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hshell_card_sum]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ ≤ 2 * ε_w * ((B Γ_1 R).card : ℝ) + 2 * (M : ℝ) * C_mix * (Real.exp R) ^ Θ₁ := by
        nlinarith

end Papers.arxiv_1205_4416
