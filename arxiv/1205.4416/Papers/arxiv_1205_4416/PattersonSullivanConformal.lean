/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.PattersonSullivanLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Möbius Action on $\partial \mathbb{H}^3$, Normalized Poisson Cocycle, and Conformal Invariance

Extends `HyperbolicLaplacian.lean` and `PattersonSullivanLimit.lean` to the full geometric
conformal-density framework on $\partial \mathbb{H}^3 = \mathrm{OnePoint}\ \mathbb{C}$:
- `mobiusSphereAct` & `mobiusSphereMap`: continuous Möbius action of $\mathrm{SL}_2(\mathbb{C})$
  on $\partial \mathbb{H}^3 = \mathrm{OnePoint}\ \mathbb{C}$ satisfying group action axioms,
- `h3NormPoissonSphere_cocycle`: universal normalized Poisson kernel cocycle identity on all of
  $\mathrm{OnePoint}\ \mathbb{C}$:
  $$P_{\mathrm{norm}}(g \cdot p,\; g \cdot x)
    = \frac{P_{\mathrm{norm}}(p, x)}{P_{\mathrm{norm}}(g^{-1} \cdot j, x)},$$
- `IsConformalDensity`: $\delta$-conformal transformation law for a Radon functional
  $\mu \in \mathrm{WeakDual}\ \mathbb{R}\ C(\mathrm{OnePoint}\ \mathbb{C}, \mathbb{R})$ under
  a subgroup $\Gamma \le \mathrm{SL}_2(\mathbb{C})$,
- `pattersonEigenfunction_invariant`: every $\Gamma$-conformal density of dimension $\delta$
  produces a $\Gamma$-invariant positive base function
  $\varphi_{\mu, \delta}(g \cdot p) = \varphi_{\mu, \delta}(p)$ on $\mathbb{H}^3$, and
- `hasDerivAt_weakDual_of_unif_taylor`: differentiation under any continuous linear functional
  $\mu \in \mathrm{WeakDual}\ \mathbb{R}\ C(X, \mathbb{R})$ on a compact space $X$ from a uniform
  quadratic Taylor remainder bound.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Filter Topology Matrix

/-! ### 1. Continuous Möbius Action of $\mathrm{SL}_2(\mathbb{C})$ on $\partial \mathbb{H}^3$ -/

/-- Möbius action of $g \in \mathrm{SL}_2(\mathbb{C})$ on the Riemann sphere
$\partial \mathbb{H}^3 = \mathrm{OnePoint}\ \mathbb{C}$. -/
@[expose] noncomputable def mobiusSphereAct (g : SpecialLinearGroup (Fin 2) ℂ) :
    OnePoint ℂ → OnePoint ℂ
  | OnePoint.infty =>
      if g.val 1 0 = 0 then OnePoint.infty else OnePoint.some (g.val 0 0 / g.val 1 0)
  | OnePoint.some ξ =>
      if g.val 1 0 * ξ + g.val 1 1 = 0 then OnePoint.infty
      else OnePoint.some (mobiusAct g ξ)

theorem mobiusSphereAct_one (x : OnePoint ℂ) : mobiusSphereAct 1 x = x := by
  cases x with
  | infty => simp [mobiusSphereAct]
  | coe ξ => simp [mobiusSphereAct, mobiusAct]

private lemma sl2_det_eq (g : SpecialLinearGroup (Fin 2) ℂ) :
    g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
  have h := g.prop
  rw [Matrix.det_fin_two] at h
  exact h

private lemma sl2_entry_not_both_zero_col0 (g : SpecialLinearGroup (Fin 2) ℂ)
    (hc : g.val 1 0 = 0) : g.val 0 0 ≠ 0 ∧ g.val 1 1 ≠ 0 := by
  have hdet := sl2_det_eq g
  rw [hc, mul_zero, sub_zero] at hdet
  exact ⟨left_ne_zero_of_mul_eq_one hdet, right_ne_zero_of_mul_eq_one hdet⟩

private lemma sl2_num_ne_zero_of_denom_eq_zero (g : SpecialLinearGroup (Fin 2) ℂ)
    {ξ : ℂ} (hden : g.val 1 0 * ξ + g.val 1 1 = 0) :
    g.val 0 0 * ξ + g.val 0 1 ≠ 0 := by
  intro hnum
  have hdet := sl2_det_eq g
  have h1 : g.val 1 0 * (g.val 0 0 * ξ + g.val 0 1) -
      g.val 0 0 * (g.val 1 0 * ξ + g.val 1 1) = 0 := by
    rw [hnum, hden]; ring
  have h2 : g.val 1 0 * (g.val 0 0 * ξ + g.val 0 1) -
      g.val 0 0 * (g.val 1 0 * ξ + g.val 1 1) = -1 := by
    linear_combination -hdet
  have : (-1 : ℂ) = 0 := by rw [← h2, h1]
  norm_num at this

theorem mobiusSphereAct_mul (g₁ g₂ : SpecialLinearGroup (Fin 2) ℂ) (x : OnePoint ℂ) :
    mobiusSphereAct (g₁ * g₂) x = mobiusSphereAct g₁ (mobiusSphereAct g₂ x) := by
  set a₁ := g₁.val 0 0; set b₁ := g₁.val 0 1; set c₁ := g₁.val 1 0; set d₁ := g₁.val 1 1
  set a₂ := g₂.val 0 0; set b₂ := g₂.val 0 1; set c₂ := g₂.val 1 0; set d₂ := g₂.val 1 1
  have h00 : (g₁ * g₂).val 0 0 = a₁ * a₂ + b₁ * c₂ := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, a₁, b₁, a₂, c₂]
  have h01 : (g₁ * g₂).val 0 1 = a₁ * b₂ + b₁ * d₂ := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, a₁, b₁, b₂, d₂]
  have h10 : (g₁ * g₂).val 1 0 = c₁ * a₂ + d₁ * c₂ := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, c₁, d₁, a₂, c₂]
  have h11 : (g₁ * g₂).val 1 1 = c₁ * b₂ + d₁ * d₂ := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, c₁, d₁, b₂, d₂]
  cases x with
  | infty =>
    dsimp only [mobiusSphereAct]
    rw [h10, h00]
    by_cases hc₂ : c₂ = 0
    · obtain ⟨ha₂, _⟩ := sl2_entry_not_both_zero_col0 g₂ hc₂
      simp only [a₁, b₁, c₁, d₁, a₂, c₂] at hc₂ ha₂ ⊢
      simp only [hc₂, ↓reduceIte, mul_zero, add_zero]
      by_cases hc₁ : g₁.val 1 0 = 0
      · simp [hc₁]
      · have hca : g₁.val 1 0 * g₂.val 0 0 ≠ 0 := mul_ne_zero hc₁ ha₂
        simp only [hca, hc₁, ↓reduceIte]
        congr 1
        field_simp [ha₂, hc₁]
    · simp only [a₁, b₁, c₁, d₁, a₂, c₂] at hc₂ ⊢
      simp only [hc₂, ↓reduceIte]
      have hden_eq : g₁.val 1 0 * (g₂.val 0 0 / g₂.val 1 0) + g₁.val 1 1 =
          (g₁.val 1 0 * g₂.val 0 0 + g₁.val 1 1 * g₂.val 1 0) / g₂.val 1 0 := by
        field_simp [hc₂]
      by_cases h10_0 : g₁.val 1 0 * g₂.val 0 0 + g₁.val 1 1 * g₂.val 1 0 = 0
      · have hd0 : g₁.val 1 0 * (g₂.val 0 0 / g₂.val 1 0) + g₁.val 1 1 = 0 := by
          rw [hden_eq, h10_0, zero_div]
        simp only [h10_0, hd0, ↓reduceIte]
      · have hd_ne : g₁.val 1 0 * (g₂.val 0 0 / g₂.val 1 0) + g₁.val 1 1 ≠ 0 := by
          rw [hden_eq]; exact div_ne_zero h10_0 hc₂
        simp only [h10_0, hd_ne, ↓reduceIte, mobiusAct]
        congr 1
        field_simp [hc₂, h10_0]
  | coe ξ =>
    dsimp only [mobiusSphereAct]
    have hnum_mul : (g₁ * g₂).val 0 0 * ξ + (g₁ * g₂).val 0 1 =
        a₁ * (a₂ * ξ + b₂) + b₁ * (c₂ * ξ + d₂) := by rw [h00, h01]; ring
    have hden_mul : (g₁ * g₂).val 1 0 * ξ + (g₁ * g₂).val 1 1 =
        c₁ * (a₂ * ξ + b₂) + d₁ * (c₂ * ξ + d₂) := by rw [h10, h11]; ring
    by_cases hd₂ : g₂.val 1 0 * ξ + g₂.val 1 1 = 0
    · have hnum₂ : g₂.val 0 0 * ξ + g₂.val 0 1 ≠ 0 := sl2_num_ne_zero_of_denom_eq_zero g₂ hd₂
      simp only [hd₂, ↓reduceIte]
      rw [hden_mul]
      simp only [a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂] at hnum_mul hden_mul ⊢
      rw [hd₂, mul_zero, add_zero]
      by_cases hc₁ : g₁.val 1 0 = 0
      · simp only [hc₁, zero_mul, ↓reduceIte]
      · have hca : g₁.val 1 0 * (g₂.val 0 0 * ξ + g₂.val 0 1) ≠ 0 := mul_ne_zero hc₁ hnum₂
        simp only [hca, hc₁, ↓reduceIte, mobiusAct]
        congr 1
        rw [hnum_mul, hden_mul, hd₂, mul_zero, add_zero, mul_zero, add_zero]
        field_simp [hnum₂, hc₁]
    · simp only [hd₂, ↓reduceIte]
      rw [hden_mul]
      simp only [a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂] at hnum_mul hden_mul ⊢
      have hden_eq : g₁.val 1 0 * mobiusAct g₂ ξ + g₁.val 1 1 =
          (g₁.val 1 0 * (g₂.val 0 0 * ξ + g₂.val 0 1) +
            g₁.val 1 1 * (g₂.val 1 0 * ξ + g₂.val 1 1)) /
            (g₂.val 1 0 * ξ + g₂.val 1 1) := by
        dsimp only [mobiusAct]
        rw [eq_div_iff hd₂, add_mul, mul_div_assoc', div_mul_cancel₀ _ hd₂]
      by_cases h10_0 : g₁.val 1 0 * (g₂.val 0 0 * ξ + g₂.val 0 1) +
          g₁.val 1 1 * (g₂.val 1 0 * ξ + g₂.val 1 1) = 0
      · have hd1 : g₁.val 1 0 * mobiusAct g₂ ξ + g₁.val 1 1 = 0 := by rw [hden_eq, h10_0, zero_div]
        simp only [h10_0, hd1, ↓reduceIte]
      · have hd1 : g₁.val 1 0 * mobiusAct g₂ ξ + g₁.val 1 1 ≠ 0 := by
          rw [hden_eq]; exact div_ne_zero h10_0 hd₂
        simp only [h10_0, ↓reduceIte]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hd1)]
        congr 1
        dsimp only [mobiusAct]
        rw [hnum_mul, hden_mul]
        have hnum_eq :
            g₁.val 0 0 * ((g₂.val 0 0 * ξ + g₂.val 0 1) / (g₂.val 1 0 * ξ + g₂.val 1 1)) +
              g₁.val 0 1 =
            (g₁.val 0 0 * (g₂.val 0 0 * ξ + g₂.val 0 1) +
              g₁.val 0 1 * (g₂.val 1 0 * ξ + g₂.val 1 1)) /
              (g₂.val 1 0 * ξ + g₂.val 1 1) := by
          rw [eq_div_iff hd₂, add_mul, mul_div_assoc', div_mul_cancel₀ _ hd₂]
        rw [hnum_eq, show
            g₁.val 1 0 * ((g₂.val 0 0 * ξ + g₂.val 0 1) / (g₂.val 1 0 * ξ + g₂.val 1 1)) +
              g₁.val 1 1 =
            (g₁.val 1 0 * (g₂.val 0 0 * ξ + g₂.val 0 1) +
              g₁.val 1 1 * (g₂.val 1 0 * ξ + g₂.val 1 1)) /
              (g₂.val 1 0 * ξ + g₂.val 1 1) from hden_eq,
          div_div_div_cancel_right₀ hd₂]

theorem mobiusSphereAct_inv_left (g : SpecialLinearGroup (Fin 2) ℂ) (x : OnePoint ℂ) :
    mobiusSphereAct g⁻¹ (mobiusSphereAct g x) = x := by
  rw [← mobiusSphereAct_mul, inv_mul_cancel, mobiusSphereAct_one]

theorem mobiusSphereAct_inv_right (g : SpecialLinearGroup (Fin 2) ℂ) (x : OnePoint ℂ) :
    mobiusSphereAct g (mobiusSphereAct g⁻¹ x) = x := by
  rw [← mobiusSphereAct_mul, mul_inv_cancel, mobiusSphereAct_one]

/-- Continuity of the Möbius action `mobiusSphereAct g : OnePoint ℂ → OnePoint ℂ`. -/
theorem mobiusSphereAct_continuous (g : SpecialLinearGroup (Fin 2) ℂ) :
    Continuous (mobiusSphereAct g) := by
  set a := g.val 0 0; set b := g.val 0 1; set c := g.val 1 0; set d := g.val 1 1
  have hmem_infty : ∀ s : Set (OnePoint ℂ), s ∈ 𝓝 (OnePoint.infty : OnePoint ℂ) →
      OnePoint.infty ∈ s ∧ ∃ K : Set ℂ, IsCompact K ∧
        ∀ ξ : ℂ, ξ ∉ K → OnePoint.some ξ ∈ s := by
    intro s hs
    rw [OnePoint.nhds_infty_eq, Filter.mem_sup] at hs
    have hco : (OnePoint.some : ℂ → OnePoint ℂ) ⁻¹' s ∈ cocompact ℂ := by
      have h1 : coclosedCompact ℂ = cocompact ℂ := coclosedCompact_eq_cocompact
      rw [← h1]
      exact hs.1
    rcases Filter.mem_cocompact.mp hco with ⟨K, hK_comp, hK_sub⟩
    exact ⟨Filter.mem_pure.mp hs.2, K, hK_comp, fun ξ hξ ↦ hK_sub hξ⟩
  rw [continuous_iff_continuousAt]
  intro x
  cases x with
  | infty =>
    rw [OnePoint.continuousAt_infty]
    by_cases hc : c = 0
    · obtain ⟨ha, hd⟩ := sl2_entry_not_both_zero_col0 g hc
      have hval : mobiusSphereAct g OnePoint.infty = OnePoint.infty := by
        simp [mobiusSphereAct, show g.val 1 0 = 0 from hc]
      rw [hval]
      intro s hs
      obtain ⟨_, K, hK_comp, hK_sub⟩ := hmem_infty s hs
      obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
      let R' : ℝ := (|R| + 1) * (‖d‖ / ‖a‖) + ‖b‖ / ‖a‖ + 1
      refine ⟨Metric.closedBall (0 : ℂ) R', Metric.isClosed_closedBall,
        isCompact_closedBall (0 : ℂ) R', ?_⟩
      intro ξ hξ
      have hξ_gt : R' < ‖ξ‖ := by
        simpa [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using hξ
      have hden : c * ξ + d ≠ 0 := by simpa [hc] using hd
      have hact : mobiusSphereAct g (OnePoint.some ξ) = OnePoint.some (mobiusAct g ξ) := by
        simp [mobiusSphereAct, show g.val 1 0 * ξ + g.val 1 1 ≠ 0 from hden]
      change mobiusSphereAct g (OnePoint.some ξ) ∈ s
      rw [hact]
      apply hK_sub
      intro hmem
      have hleR : ‖mobiusAct g ξ‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
      have hmob : mobiusAct g ξ = (a * ξ + b) / d := by
        simp [mobiusAct, a, b, c, d, hc]
      have hnorm : ‖mobiusAct g ξ‖ = ‖a * ξ + b‖ / ‖d‖ := by rw [hmob, norm_div]
      have htri : ‖a‖ * ‖ξ‖ - ‖b‖ ≤ ‖a * ξ + b‖ := by
        have h1 : ‖a * ξ‖ ≤ ‖a * ξ + b‖ + ‖b‖ := by
          simpa [add_sub_cancel_right] using norm_sub_le (a * ξ + b) b
        rw [norm_mul] at h1
        linarith
      have hle_abs : R ≤ |R| := le_abs_self R
      have hmul_R' : ‖a‖ * R' = (|R| + 1) * ‖d‖ + ‖b‖ + ‖a‖ := by
        dsimp only [R']; field_simp [ha_pos.ne']
      have hgt : (|R| + 1) * ‖d‖ < ‖a * ξ + b‖ := by
        have h1 : ‖a‖ * R' < ‖a‖ * ‖ξ‖ := mul_lt_mul_of_pos_left hξ_gt ha_pos
        linarith
      have : |R| + 1 < ‖mobiusAct g ξ‖ := by
        rw [hnorm, lt_div_iff₀ hd_pos]; exact hgt
      linarith
    · have hval : mobiusSphereAct g OnePoint.infty = OnePoint.some (a / c) := by
        simp [mobiusSphereAct, show g.val 1 0 ≠ 0 from hc, a, c]
      rw [hval]
      have htend : Tendsto (fun ξ : ℂ ↦ mobiusAct g ξ) (cocompact ℂ) (𝓝 (a / c)) := by
        have hinv : Tendsto (fun ξ : ℂ ↦ ξ⁻¹) (cocompact ℂ) (𝓝 0) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          refine Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : ℂ) (1 / ε),
            isCompact_closedBall 0 (1 / ε), fun ξ hξ ↦ ?_⟩
          have hgt : 1 / ε < ‖ξ‖ := by
            simpa [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using hξ
          have hξ_pos : 0 < ‖ξ‖ := lt_trans (by positivity) hgt
          change dist ξ⁻¹ 0 < ε
          rw [dist_zero_right, norm_inv]
          rw [inv_lt_comm₀ hξ_pos hε]
          simpa [one_div] using hgt
        have hnum : Tendsto (fun ξ : ℂ ↦ a + b * ξ⁻¹) (cocompact ℂ) (𝓝 (a + b * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
        have hden : Tendsto (fun ξ : ℂ ↦ c + d * ξ⁻¹) (cocompact ℂ) (𝓝 (c + d * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
        have hdiv : Tendsto (fun ξ : ℂ ↦ (a + b * ξ⁻¹) / (c + d * ξ⁻¹))
            (cocompact ℂ) (𝓝 ((a + b * 0) / (c + d * 0))) :=
          hnum.div hden (by simpa using hc)
        simp only [mul_zero, add_zero] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : ℂ) 1,
          isCompact_closedBall 0 1, fun ξ hξ ↦ hξ⟩] with ξ hξ
        have hξ0 : ξ ≠ 0 := by
          intro h0; subst h0
          exact hξ (Metric.mem_closedBall_self (by norm_num))
        dsimp only [mobiusAct]
        change (a + b * ξ⁻¹) / (c + d * ξ⁻¹) = (a * ξ + b) / (c * ξ + d)
        have h1 : (a + b * ξ⁻¹) * ξ = a * ξ + b := by field_simp [hξ0]
        have h2 : (c + d * ξ⁻¹) * ξ = c * ξ + d := by field_simp [hξ0]
        rw [← h1, ← h2, mul_div_mul_right _ _ hξ0]
      have hpole : ∀ᶠ ξ : ℂ in cocompact ℂ, c * ξ + d ≠ 0 := by
        refine Filter.mem_cocompact.mpr ⟨{-d / c}, isCompact_singleton, fun ξ hξ h0 ↦ hξ ?_⟩
        simp only [Set.mem_singleton_iff]
        have : c * ξ = -d := eq_neg_of_add_eq_zero_left h0
        field_simp [hc]
        linear_combination this
      have htend_op : Tendsto (fun ξ : ℂ ↦ mobiusSphereAct g (OnePoint.some ξ))
          (cocompact ℂ) (𝓝 (OnePoint.some (a / c))) := by
        refine ((OnePoint.continuous_coe.continuousAt.tendsto).comp htend).congr' ?_
        filter_upwards [hpole] with ξ hξ
        simp [mobiusSphereAct, show g.val 1 0 * ξ + g.val 1 1 ≠ 0 from hξ]
      intro s hs
      have hmem := Filter.mem_cocompact.mp (htend_op hs)
      rcases hmem with ⟨K, hK_comp, hK_sub⟩
      exact ⟨K, hK_comp.isClosed, hK_comp, hK_sub⟩
  | coe ξ =>
    rw [OnePoint.continuousAt_coe]
    by_cases hden : c * ξ + d = 0
    · have hnum : a * ξ + b ≠ 0 := sl2_num_ne_zero_of_denom_eq_zero g hden
      have hval : mobiusSphereAct g (OnePoint.some ξ) = OnePoint.infty := by
        simp [mobiusSphereAct, show g.val 1 0 * ξ + g.val 1 1 = 0 from hden]
      change Tendsto (fun w : ℂ ↦ mobiusSphereAct g (OnePoint.some w)) (𝓝 ξ)
        (𝓝 (mobiusSphereAct g (OnePoint.some ξ)))
      rw [hval, Filter.tendsto_def]
      intro s hs
      obtain ⟨hinf, K, hK_comp, hK_sub⟩ := hmem_infty s hs
      obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
      let M : ℝ := |R| + 1
      have hM_pos : 0 < M := by positivity
      have hnum_cont : ContinuousAt (fun w : ℂ ↦ ‖a * w + b‖) ξ :=
        ((continuous_const.mul continuous_id).add continuous_const).norm.continuousAt
      have hden_cont : ContinuousAt (fun w : ℂ ↦ ‖c * w + d‖) ξ :=
        ((continuous_const.mul continuous_id).add continuous_const).norm.continuousAt
      have hnum_ev : ∀ᶠ w in 𝓝 ξ, ‖a * ξ + b‖ / 2 < ‖a * w + b‖ :=
        hnum_cont.eventually (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hnum)))
      have hden_ev : ∀ᶠ w in 𝓝 ξ, ‖c * w + d‖ < (‖a * ξ + b‖ / 2) / M := by
        have hpos : 0 < (‖a * ξ + b‖ / 2) / M := div_pos (half_pos (norm_pos_iff.mpr hnum)) hM_pos
        have h0 : ‖c * ξ + d‖ = 0 := by rw [hden, norm_zero]
        exact hden_cont.eventually (Iio_mem_nhds (by dsimp only; rw [h0]; exact hpos))
      filter_upwards [hnum_ev, hden_ev] with w hwn hwd
      by_cases hwd0 : c * w + d = 0
      · simp only [Set.mem_preimage, mobiusSphereAct, show g.val 1 0 * w + g.val 1 1 = 0 from hwd0,
          ↓reduceIte]
        exact hinf
      · simp only [Set.mem_preimage, mobiusSphereAct, show g.val 1 0 * w + g.val 1 1 ≠ 0 from hwd0,
          ↓reduceIte]
        apply hK_sub
        intro hmem
        have hleR : ‖mobiusAct g w‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        have hnorm : ‖mobiusAct g w‖ = ‖a * w + b‖ / ‖c * w + d‖ := by
          simp [mobiusAct, a, b, c, d]
        have hwd_pos : 0 < ‖c * w + d‖ := norm_pos_iff.mpr hwd0
        have hlt : M < ‖mobiusAct g w‖ := by
          rw [hnorm, lt_div_iff₀ hwd_pos]
          have h1 : M * ‖c * w + d‖ < M * ((‖a * ξ + b‖ / 2) / M) :=
            mul_lt_mul_of_pos_left hwd hM_pos
          rw [mul_div_cancel₀ _ hM_pos.ne'] at h1
          exact h1.trans hwn
        have : R ≤ |R| := le_abs_self R
        linarith
    · have hval : mobiusSphereAct g (OnePoint.some ξ) = OnePoint.some (mobiusAct g ξ) := by
        simp [mobiusSphereAct, show g.val 1 0 * ξ + g.val 1 1 ≠ 0 from hden]
      have hopen : ∀ᶠ w in 𝓝 ξ, c * w + d ≠ 0 :=
        (((continuous_const.mul continuous_id).add
          continuous_const).continuousAt).eventually_ne hden
      have hcont_mob : ContinuousAt (fun w : ℂ ↦ mobiusAct g w) ξ :=
        (((continuous_const.mul continuous_id).add continuous_const).continuousAt).div
          (((continuous_const.mul continuous_id).add continuous_const).continuousAt) hden
      have htend : Tendsto (fun w : ℂ ↦ mobiusSphereAct g (OnePoint.some w)) (𝓝 ξ)
          (𝓝 (OnePoint.some (mobiusAct g ξ))) := by
        refine ((OnePoint.continuous_coe.continuousAt.tendsto).comp hcont_mob.tendsto).congr' ?_
        filter_upwards [hopen] with w hw
        simp [mobiusSphereAct, show g.val 1 0 * w + g.val 1 1 ≠ 0 from hw]
      change Tendsto (fun w : ℂ ↦ mobiusSphereAct g (OnePoint.some w)) (𝓝 ξ)
        (𝓝 (mobiusSphereAct g (OnePoint.some ξ)))
      rw [hval]
      exact htend

/-- The Möbius action as a continuous self-map `C(OnePoint ℂ, OnePoint ℂ)`. -/
@[expose] noncomputable def mobiusSphereMap (g : SpecialLinearGroup (Fin 2) ℂ) :
    C(OnePoint ℂ, OnePoint ℂ) :=
  ⟨mobiusSphereAct g, mobiusSphereAct_continuous g⟩

/-! ### 2. Universal Normalized Poisson Kernel Cocycle on $\partial \mathbb{H}^3$ -/

/-- **Universal Normalized Poisson Kernel Cocycle Identity on $\partial \mathbb{H}^3$**:
for every `g : SL₂(ℂ)`, every `p : H3Point`, and every `x : OnePoint ℂ`,
$$P_{\mathrm{norm}}(g \cdot p,\; g \cdot x)
  = \frac{P_{\mathrm{norm}}(p, x)}{P_{\mathrm{norm}}(g^{-1} \cdot j, x)}.$$ -/
theorem h3NormPoissonSphere_cocycle (g : SpecialLinearGroup (Fin 2) ℂ)
    (p : H3Point) (x : OnePoint ℂ) :
    h3NormPoissonSphere (h3Act g p) (mobiusSphereAct g x) =
      h3NormPoissonSphere p x / h3NormPoissonSphere (h3Act g⁻¹ h3Basepoint) x := by
  let lhs : OnePoint ℂ → ℝ := fun y ↦ h3NormPoissonSphere (h3Act g p) (mobiusSphereAct g y)
  let rhs : OnePoint ℂ → ℝ := fun y ↦
    h3NormPoissonSphere p y / h3NormPoissonSphere (h3Act g⁻¹ h3Basepoint) y
  have hlhs_cont : Continuous lhs :=
    (h3NormPoissonSphere (h3Act g p)).continuous.comp (mobiusSphereAct_continuous g)
  have hrhs_cont : Continuous rhs :=
    (h3NormPoissonSphere p).continuous.div (h3NormPoissonSphere (h3Act g⁻¹ h3Basepoint)).continuous
      fun y ↦ (h3NormPoissonSphere_pos _ y).ne'
  -- Equality holds on the dense set of finite non-pole points `OnePoint.some ξ`
  let U : Set (OnePoint ℂ) := {y | ∃ ξ : ℂ, y = OnePoint.some ξ ∧ g.val 1 0 * ξ + g.val 1 1 ≠ 0}
  have hU_eq : Set.EqOn lhs rhs U := by
    rintro _ ⟨ξ, rfl, hξ⟩
    have hact : mobiusSphereAct g (OnePoint.some ξ) = OnePoint.some (mobiusAct g ξ) := by
      simp [mobiusSphereAct, hξ]
    dsimp only [lhs, rhs]
    rw [hact]
    change h3NormPoissonKernel (h3Act g p) (mobiusAct g ξ) =
      h3NormPoissonKernel p ξ / h3NormPoissonKernel (h3Act g⁻¹ h3Basepoint) ξ
    dsimp only [h3NormPoissonKernel]
    have hp1 := h3PoissonKernel_h3Act g p hξ
    have hpj := h3PoissonKernel_h3Act g (h3Act g⁻¹ h3Basepoint) hξ
    rw [← h3Act_mul, mul_inv_cancel, h3Act_one] at hpj
    rw [hp1, hpj]
    have hns_pos : 0 < Complex.normSq (g.val 1 0 * ξ + g.val 1 1) :=
      Complex.normSq_pos.mpr hξ
    have hpj_pos : 0 < h3PoissonKernel h3Basepoint ξ := h3PoissonKernel_pos _ _
    have hginv_pos : 0 < h3PoissonKernel (h3Act g⁻¹ h3Basepoint) ξ := h3PoissonKernel_pos _ _
    field_simp [hns_pos.ne', hpj_pos.ne', hginv_pos.ne']
  have hU_dense : Dense U := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro y
    have hcoe_dense : Dense (Set.range (OnePoint.some : ℂ → OnePoint ℂ)) :=
      OnePoint.denseRange_coe
    -- First show every `OnePoint.some ξ` is in `closure U`
    have hfin_cl : ∀ ξ : ℂ, OnePoint.some ξ ∈ closure U := by
      intro ξ
      by_cases hξ : g.val 1 0 * ξ + g.val 1 1 ≠ 0
      · exact subset_closure ⟨ξ, rfl, hξ⟩
      · push Not at hξ
        have hc_ne : g.val 1 0 ≠ 0 := by
          intro hc0
          have hd0 : g.val 1 1 = 0 := by simpa [hc0] using hξ
          exact (sl2_entry_not_both_zero_col0 g hc0).2 hd0
        -- Sequence ξ + 1/(n+1) → ξ avoids the unique pole
        have htend : Tendsto (fun n : ℕ ↦ OnePoint.some (ξ + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)))
            atTop (𝓝 (OnePoint.some ξ)) := by
          refine OnePoint.continuous_coe.continuousAt.tendsto.comp ?_
          have h0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) :=
            Complex.continuous_ofReal.continuousAt.tendsto.comp
              tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.add h0
        refine mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
        refine ⟨ξ + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ), rfl, ?_⟩
        have hstep : g.val 1 0 * (ξ + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) + g.val 1 1 =
            g.val 1 0 * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
          linear_combination hξ
        rw [hstep]
        refine mul_ne_zero hc_ne ?_
        exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hrange_sub : Set.range (OnePoint.some : ℂ → OnePoint ℂ) ⊆ closure U := by
      rintro _ ⟨ξ, rfl⟩; exact hfin_cl ξ
    have hcl_univ : closure (Set.range (OnePoint.some : ℂ → OnePoint ℂ)) ⊆ closure U :=
      closure_minimal hrange_sub isClosed_closure
    rw [hcoe_dense.closure_eq] at hcl_univ
    exact hcl_univ (Set.mem_univ y)
  exact congrFun (Continuous.ext_on hU_dense hlhs_cont hrhs_cont hU_eq) x

/-- Multiplicative cocycle identity for `h3NormPoissonSphereRpow` in `C(OnePoint ℂ, ℝ)`:
`(h3NormPoissonSphereRpow (h3Act g p) s).comp (mobiusSphereMap g) *
  h3NormPoissonSphereRpow (h3Act g⁻¹ h3Basepoint) s = h3NormPoissonSphereRpow p s`. -/
theorem h3NormPoissonSphereRpow_cocycle (g : SpecialLinearGroup (Fin 2) ℂ)
    (p : H3Point) (s : ℝ) :
    h3NormPoissonSphereRpow (h3Act g⁻¹ h3Basepoint) s *
      (h3NormPoissonSphereRpow (h3Act g p) s).comp (mobiusSphereMap g) =
      h3NormPoissonSphereRpow p s := by
  ext x
  simp only [mul_apply, ContinuousMap.comp_apply, h3NormPoissonSphereRpow,
    mobiusSphereMap, ContinuousMap.coe_mk]
  rw [h3NormPoissonSphere_cocycle g p x,
    Real.div_rpow (h3NormPoissonSphere_pos p x).le (h3NormPoissonSphere_pos _ x).le]
  have hpos : 0 < h3NormPoissonSphere (h3Act g⁻¹ h3Basepoint) x ^ s :=
    Real.rpow_pos_of_pos (h3NormPoissonSphere_pos _ x) s
  field_simp [hpos.ne']

/-! ### 3. Conformal Density Law and $\Gamma$-Invariance of `pattersonEigenfunction` -/

/-- A Radon functional `μ : WeakDual ℝ C(OnePoint ℂ, ℝ)` is a **`δ`-conformal density** for
`Γ : Subgroup (SL₂(ℂ))` if for every `g ∈ Γ` and every `f : C(OnePoint ℂ, ℝ)`,
$$\mu\!\left(P_{\mathrm{norm}}(g^{-1} \cdot j, \cdot)^\delta \cdot (f \circ g)\right) = \mu(f),$$
equivalently $g_* \mu = P_{\mathrm{norm}}(g \cdot j, \cdot)^\delta \, \mu$ on
$\partial \mathbb{H}^3$. -/
@[expose] def IsConformalDensity (Γ : Subgroup (SpecialLinearGroup (Fin 2) ℂ))
    (δ : ℝ) (μ : WeakDual ℝ C(OnePoint ℂ, ℝ)) : Prop :=
  ∀ g ∈ Γ, ∀ f : C(OnePoint ℂ, ℝ),
    μ (h3NormPoissonSphereRpow (h3Act g⁻¹ h3Basepoint) δ * f.comp (mobiusSphereMap g)) =
      μ f

/-- **$\Gamma$-Invariance of the Patterson–Sullivan Eigenfunction**:
if `μ` is a `δ`-conformal density for `Γ`, then `pattersonEigenfunction μ δ` is strictly
`Γ`-invariant on $\mathbb{H}^3$:
$$\varphi_{\mu, \delta}(g \cdot p) = \varphi_{\mu, \delta}(p)
  \qquad (\forall g \in \Gamma,\; p \in \mathbb{H}^3).$$ -/
theorem pattersonEigenfunction_invariant (Γ : Subgroup (SpecialLinearGroup (Fin 2) ℂ))
    (δ : ℝ) (μ : WeakDual ℝ C(OnePoint ℂ, ℝ)) (hconf : IsConformalDensity Γ δ μ)
    {g : SpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ Γ) (p : H3Point) :
    pattersonEigenfunction μ δ (h3Act g p) = pattersonEigenfunction μ δ p := by
  dsimp only [pattersonEigenfunction]
  rw [← hconf g hg (h3NormPoissonSphereRpow (h3Act g p) δ),
    h3NormPoissonSphereRpow_cocycle g p δ]

/-! ### 4. Differentiation Under a Continuous Linear Functional on $C(X, \mathbb{R})$ -/

/-- **Differentiation Under a Continuous Linear Functional on Compact $X$**:
if `F : ℝ → C(X, ℝ)` has derivative `F' : C(X, ℝ)` at `t₀` with a uniform quadratic Taylor
remainder bound `|F t x - F t₀ x - (t - t₀) * F' x| ≤ M * (t - t₀) ^ 2` for `|t - t₀| < δ`,
then `t ↦ μ (F t)` is differentiable at `t₀` with derivative `μ F'` for every
`μ : WeakDual ℝ C(X, ℝ)`. -/
theorem hasDerivAt_weakDual_of_unif_taylor {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (μ : WeakDual ℝ C(X, ℝ)) (F : ℝ → C(X, ℝ)) (F' : C(X, ℝ)) (t₀ : ℝ)
    (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 < δ)
    (htaylor : ∀ t : ℝ, |t - t₀| < δ → ∀ x : X,
      |F t x - F t₀ x - (t - t₀) * F' x| ≤ M * (t - t₀) ^ 2) :
    HasDerivAt (fun t ↦ μ (F t)) (μ F') t₀ := by
  have hF : HasDerivAt F F' t₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhds]
    intro ε hε
    let r : ℝ := min δ (ε / (M + 1))
    have hr_pos : 0 < r := lt_min hδ (div_pos hε (by linarith))
    have hmem : Metric.ball t₀ r ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hr_pos
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht hne
    have htdist : |t - t₀| < r := by
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    have htdelta : |t - t₀| < δ := lt_of_lt_of_le htdist (min_le_left _ _)
    have htne : t - t₀ ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hne)
    have htpos : 0 < |t - t₀| := abs_pos.mpr htne
    rw [dist_eq_norm, slope_def_module]
    have hnorm_le : ‖(t - t₀)⁻¹ • (F t - F t₀) - F'‖ ≤ M * |t - t₀| := by
      rw [ContinuousMap.norm_le _ (mul_nonneg hM (abs_nonneg _))]
      intro x
      change |(t - t₀)⁻¹ * (F t x - F t₀ x) - F' x| ≤ M * |t - t₀|
      have heq : (t - t₀)⁻¹ * (F t x - F t₀ x) - F' x =
          (F t x - F t₀ x - (t - t₀) * F' x) / (t - t₀) := by
        field_simp [htne]
      rw [heq, abs_div, div_le_iff₀ htpos]
      have hsq : M * |t - t₀| * |t - t₀| = M * (t - t₀) ^ 2 := by
        rw [mul_assoc, ← sq, sq_abs]
      rw [hsq]
      exact htaylor t htdelta x
    have hlt_eps : M * |t - t₀| < ε := by
      have h1 : |t - t₀| < ε / (M + 1) := lt_of_lt_of_le htdist (min_le_right _ _)
      have h2 : M * |t - t₀| ≤ (M + 1) * |t - t₀| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have h3 : (M + 1) * |t - t₀| < (M + 1) * (ε / (M + 1)) :=
        mul_lt_mul_of_pos_left h1 (by linarith)
      rw [mul_div_cancel₀ _ (by linarith : M + 1 ≠ 0)] at h3
      linarith
    exact lt_of_le_of_lt hnorm_le hlt_eps
  exact ((WeakDual.toStrongDual μ).hasFDerivAt).comp_hasDerivAt t₀ hF

end Papers.arxiv_1205_4416
