/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.MajorMinorAssembly
public import Papers.arxiv_1205_4416.DescartesAndApollonian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gasket Circle-Method Exceptional-Set Assembly

Connects the explicit Farey-spike major-arc lower bound from ball-level coset equidistribution
(`majorArc_lower_with_fareySpike_of_equidist`), the Archimedean curvature-cutoff lower bound
(`archimedean_card_lower_of_h3BallCount`), the three-regime minor-arc $L^2$ bound
(`fareySpike_exceptional_set_bound`), and the Apollonian gasket representation
(`gasketCurvatures`) into an end-to-end exceptional-set bound for `adm.filter (∉ gasketCurvatures)`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset

/-- **Exceptional-Set Bound from Ball-Level Equidistribution & Minor-Arc $L^2$ Energy**:
combines `majorArc_lower_with_fareySpike_of_equidist`, `archimedean_card_lower_of_h3BallCount`,
`fourierCoeffUnit_expSum_eq_card`, and `fareySpike_exceptional_set_bound` to bound the number
of `n ∈ adm` not represented as `n_γ γ = n` (`γ ∈ F`) by `B_E / L_min ^ 2`. -/
theorem fareySpike_exceptional_set_of_equidist
    (F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (n_γ : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℤ) (adm : Finset ℕ)
    (Q₀ : ℕ) (hQ₀ : 2 ≤ Q₀)
    (G₀ : ℕ → Type*) [∀ q, Fintype (G₀ q)] [∀ q, DecidableEq (G₀ q)]
    (coset : ∀ q, Matrix.SpecialLinearGroup (Fin 2) ℂ → G₀ q)
    (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
    (hphase_mod : ∀ n ∈ adm, ∀ q, 1 ≤ q → q < Q₀ → ∀ γ ∈ F,
      n_γ γ - (n : ℤ) ≡ phase q (coset q γ) [ZMOD q])
    (hG₀_card : ∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2)
    (N K₀ R δ Θ₀ Θ₁ C_main C_err C_mix Δ_val c_S C_val B_E : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (hC_main : 0 < C_main) (hC_mix : 0 ≤ C_mix) (hΔ : 0 ≤ Δ_val)
    (hc_S : 0 < c_S) (hC_val : 0 < C_val)
    (hidx : ∀ q, 1 ≤ q → q < Q₀ → 1 ≤ (idx q : ℝ))
    (hF_ball : ∀ γ ∈ F, h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R)
    (hval_le : ∀ n ∈ adm, ∀ γ ∈ F, |((n_γ γ - (n : ℤ) : ℤ) : ℝ)| ≤ C_val * sl2NormSq γ)
    (hN_large : 5 * K₀ * C_val ≤ N)
    (hcount_1 : ∀ r : ℝ, 0 ≤ r →
      |((F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (herr_dom : let R_arch := Real.log (N / (5 * K₀ * C_val))
      2 * C_err * Real.exp (Θ₀ * R_arch) ≤ C_main * Real.exp (δ * R_arch))
    (M : ℕ) (hM : 1 ≤ M) (r : ℕ → ℝ) (val_shell : ℕ → ℝ → ℝ)
    (hr0 : r 0 = 0) (hrM : r M = R) (hrmono : ∀ k < M, r k ≤ r (k + 1))
    (hval_shell : ∀ n ∈ adm, ∀ k < M, ∀ g ∈ F,
      r k ≤ h3Dist (h3Act g h3Basepoint) h3Basepoint →
      h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r (k + 1) →
      |((n_γ g - (n : ℤ) : ℤ) : ℝ) - val_shell k (n : ℝ)| ≤ Δ_val)
    (hequidist : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ t : ℝ, 0 ≤ t → t ≤ R →
      |(((F.filter (fun γ ↦ coset q γ = γ₀)).filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ) -
        (1 / (idx q : ℝ)) * ((F.filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ)| ≤
        C_mix * (Real.exp R) ^ Θ₁)
    (hS_re : c_S ≤ (singularSeriesTrunc Q₀ G₀ phase idx).re)
    (herr : ∀ n ∈ adm,
      let E_coset : ℝ :=
        2 * (2 * Real.pi * (K₀ / N) * Δ_val) * (F.card : ℝ) +
          2 * (M : ℝ) * C_mix * (Real.exp R) ^ Θ₁
      (Q₀ : ℝ) ^ 4 * (K₀ / N * E_coset) ≤
        (1 / 2 : ℝ) * c_S *
          archimedeanWeight F (fun γ ↦ ((n_γ γ - (n : ℤ) : ℤ) : ℝ)) N K₀)
    (E_lo E_mid E_hi : ℝ → ℂ)
    (hInt_lo : IntervalIntegrable (fun θ ↦ ‖E_lo θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_mid : IntervalIntegrable (fun θ ↦ ‖E_mid θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_hi : IntervalIntegrable (fun θ ↦ ‖E_hi θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hdom : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - fareySpike Q₀ N K₀ θ) *
        (∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n_γ γ : ℂ)))‖ ≤
        ‖E_lo θ‖ + ‖E_mid θ‖ + ‖E_hi θ‖)
    (hE_ub : 3 * ((∫ θ in (0 : ℝ)..1, ‖E_lo θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_mid θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_hi θ‖ ^ 2)) ≤ B_E) :
    let c_arch : ℝ := (1 / 2) * C_main * (5 * C_val) ^ (-δ) * K₀ ^ (1 - δ)
    let L_min : ℝ := (1 / 5 : ℝ) * c_S * c_arch * N ^ (δ - 1)
    ((adm.filter (fun n : ℕ ↦ ¬ ∃ γ ∈ F, n_γ γ = (n : ℤ))).card : ℝ) ≤
      B_E / L_min ^ 2 := by
  intro c_arch L_min
  let Rhat : ℝ → ℂ :=
    fun θ ↦ ∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n_γ γ : ℂ))
  have hRhat_cont : Continuous Rhat := by
    dsimp only [Rhat]
    fun_prop
  have hRhat_eq : (fun θ : ℝ ↦
      ∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * θ * (n_γ γ : ℝ))) = Rhat := by
    ext θ
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [Complex.ofReal_intCast]
  have hL_pos : 0 < L_min := by
    have hc_arch_pos : 0 < c_arch := by
      dsimp only [c_arch]
      positivity
    dsimp only [L_min]
    positivity
  have hM_lb : ∀ n ∈ adm, L_min ≤ (majorArcTerm (fareySpike Q₀ N K₀) Rhat (n : ℤ)).re := by
    intro n hn
    have harch := archimedean_card_lower_of_h3BallCount F
      (fun γ ↦ ((n_γ γ - (n : ℤ) : ℤ) : ℝ)) N K₀ C_val δ Θ₀ C_main C_err
      hN hK₀ hC_val (hval_le n hn) hN_large hcount_1 herr_dom
    have hlow := majorArc_lower_with_fareySpike_of_equidist F n_γ (n : ℤ) Q₀ hQ₀ G₀ coset
      phase idx (hphase_mod n hn) hG₀_card N K₀ R δ Θ₁ C_mix Δ_val c_S c_arch
      hN hK₀ hdisj hC_mix hΔ hc_S.le hidx hF_ball M hM r (fun k ↦ val_shell k (n : ℝ))
      hr0 hrM hrmono (hval_shell n hn) hequidist hS_re harch (herr n hn)
    simpa only [hRhat_eq] using hlow
  have hZ_bd := fareySpike_exceptional_set_bound Q₀ N K₀ L_min B_E hL_pos
    Rhat E_lo E_mid E_hi hRhat_cont adm hInt_lo hInt_mid hInt_hi hdom hM_lb hE_ub
  have hsub : adm.filter (fun n : ℕ ↦ ¬ ∃ γ ∈ F, n_γ γ = (n : ℤ)) ⊆
      adm.filter (fun n : ℕ ↦ (fourierCoeffUnit Rhat (n : ℤ)).re ≤ 0) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have hfc := fourierCoeffUnit_expSum_eq_card F n_γ (n : ℤ)
    have hcard0 : (F.filter (fun γ ↦ n_γ γ = (n : ℤ))).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun γ hγ ↦ fun heq ↦
        hn.2 ⟨γ, hγ, heq⟩)
    change (fourierCoeffUnit Rhat (n : ℤ)).re ≤ 0
    rw [hfc, hcard0]
    simp
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hZ_bd

/-- **Gasket Curvature Exceptional-Set Bound from Ball-Level Equidistribution & Minor-Arc $L^2$**:
if every `γ ∈ F` produces a curvature `n_γ γ ∈ gasketCurvatures v₀`, then the number of
`n ∈ adm` missing from `gasketCurvatures v₀` is at most `B_E / L_min ^ 2`. -/
theorem gasket_exceptional_set_of_equidist
    (v₀ : Fin 4 → ℤ)
    (F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (n_γ : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℤ) (adm : Finset ℕ)
    (hmem : ∀ γ ∈ F, n_γ γ ∈ gasketCurvatures v₀)
    (Q₀ : ℕ) (hQ₀ : 2 ≤ Q₀)
    (G₀ : ℕ → Type*) [∀ q, Fintype (G₀ q)] [∀ q, DecidableEq (G₀ q)]
    (coset : ∀ q, Matrix.SpecialLinearGroup (Fin 2) ℂ → G₀ q)
    (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
    (hphase_mod : ∀ n ∈ adm, ∀ q, 1 ≤ q → q < Q₀ → ∀ γ ∈ F,
      n_γ γ - (n : ℤ) ≡ phase q (coset q γ) [ZMOD q])
    (hG₀_card : ∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2)
    (N K₀ R δ Θ₀ Θ₁ C_main C_err C_mix Δ_val c_S C_val B_E : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (hC_main : 0 < C_main) (hC_mix : 0 ≤ C_mix) (hΔ : 0 ≤ Δ_val)
    (hc_S : 0 < c_S) (hC_val : 0 < C_val)
    (hidx : ∀ q, 1 ≤ q → q < Q₀ → 1 ≤ (idx q : ℝ))
    (hF_ball : ∀ γ ∈ F, h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R)
    (hval_le : ∀ n ∈ adm, ∀ γ ∈ F, |((n_γ γ - (n : ℤ) : ℤ) : ℝ)| ≤ C_val * sl2NormSq γ)
    (hN_large : 5 * K₀ * C_val ≤ N)
    (hcount_1 : ∀ r : ℝ, 0 ≤ r →
      |((F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (herr_dom : let R_arch := Real.log (N / (5 * K₀ * C_val))
      2 * C_err * Real.exp (Θ₀ * R_arch) ≤ C_main * Real.exp (δ * R_arch))
    (M : ℕ) (hM : 1 ≤ M) (r : ℕ → ℝ) (val_shell : ℕ → ℝ → ℝ)
    (hr0 : r 0 = 0) (hrM : r M = R) (hrmono : ∀ k < M, r k ≤ r (k + 1))
    (hval_shell : ∀ n ∈ adm, ∀ k < M, ∀ g ∈ F,
      r k ≤ h3Dist (h3Act g h3Basepoint) h3Basepoint →
      h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r (k + 1) →
      |((n_γ g - (n : ℤ) : ℤ) : ℝ) - val_shell k (n : ℝ)| ≤ Δ_val)
    (hequidist : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ t : ℝ, 0 ≤ t → t ≤ R →
      |(((F.filter (fun γ ↦ coset q γ = γ₀)).filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ) -
        (1 / (idx q : ℝ)) * ((F.filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ)| ≤
        C_mix * (Real.exp R) ^ Θ₁)
    (hS_re : c_S ≤ (singularSeriesTrunc Q₀ G₀ phase idx).re)
    (herr : ∀ n ∈ adm,
      let E_coset : ℝ :=
        2 * (2 * Real.pi * (K₀ / N) * Δ_val) * (F.card : ℝ) +
          2 * (M : ℝ) * C_mix * (Real.exp R) ^ Θ₁
      (Q₀ : ℝ) ^ 4 * (K₀ / N * E_coset) ≤
        (1 / 2 : ℝ) * c_S *
          archimedeanWeight F (fun γ ↦ ((n_γ γ - (n : ℤ) : ℤ) : ℝ)) N K₀)
    (E_lo E_mid E_hi : ℝ → ℂ)
    (hInt_lo : IntervalIntegrable (fun θ ↦ ‖E_lo θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_mid : IntervalIntegrable (fun θ ↦ ‖E_mid θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_hi : IntervalIntegrable (fun θ ↦ ‖E_hi θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hdom : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - fareySpike Q₀ N K₀ θ) *
        (∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n_γ γ : ℂ)))‖ ≤
        ‖E_lo θ‖ + ‖E_mid θ‖ + ‖E_hi θ‖)
    (hE_ub : 3 * ((∫ θ in (0 : ℝ)..1, ‖E_lo θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_mid θ‖ ^ 2) +
        (∫ θ in (0 : ℝ)..1, ‖E_hi θ‖ ^ 2)) ≤ B_E) :
    let c_arch : ℝ := (1 / 2) * C_main * (5 * C_val) ^ (-δ) * K₀ ^ (1 - δ)
    let L_min : ℝ := (1 / 5 : ℝ) * c_S * c_arch * N ^ (δ - 1)
    open scoped Classical in
    ((adm.filter (fun n : ℕ ↦ (n : ℤ) ∉ gasketCurvatures v₀)).card : ℝ) ≤
      B_E / L_min ^ 2 := by
  intro c_arch L_min
  open scoped Classical in
  have hmain := fareySpike_exceptional_set_of_equidist F n_γ adm Q₀ hQ₀ G₀ coset phase idx
    hphase_mod hG₀_card N K₀ R δ Θ₀ Θ₁ C_main C_err C_mix Δ_val c_S C_val B_E
    hN hK₀ hdisj hC_main hC_mix hΔ hc_S hC_val hidx hF_ball hval_le hN_large
    hcount_1 herr_dom M hM r val_shell hr0 hrM hrmono hval_shell hequidist hS_re herr
    E_lo E_mid E_hi hInt_lo hInt_mid hInt_hi hdom hE_ub
  open scoped Classical in
  have hsub : adm.filter (fun n : ℕ ↦ (n : ℤ) ∉ gasketCurvatures v₀) ⊆
      adm.filter (fun n : ℕ ↦ ¬ ∃ γ ∈ F, n_γ γ = (n : ℤ)) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, fun ⟨γ, hγ, heq⟩ ↦ hn.2 ?_⟩
    rw [← heq]
    exact hmem γ hγ
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hmain

/-- **End-to-End Dyadic Reduction to `MainTheoremStatement`**:
if for a primitive integral Apollonian gasket `v₀` and all sufficiently large `N ≥ N₀`,
there exist a hyperbolic-ball orbit set `F`, coset/singular-series data, and three-regime
minor-arc $L^2$ bounds satisfying the hypotheses of `gasket_exceptional_set_of_equidist`
with `B_E / L_min ^ 2 ≤ C_hi * N ^ (1 - η)` (`0 < η < 1`), then `MainTheoremStatement v₀`
holds unconditionally. -/
theorem mainTheorem_of_fareySpike_equidist (v₀ : Fin 4 → ℤ)
    (hMain : descartesForm v₀ = 0 →
      Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1 →
      ∃ (N₀ : ℕ) (η C_hi : ℝ), 1 ≤ N₀ ∧ 0 < η ∧ η < 1 ∧ 0 < C_hi ∧
        ∀ N : ℕ, N₀ ≤ N →
          open scoped Classical in
          let adm := (Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦
            (n : ℤ) ∈ admissibleCurvatures v₀)
          ∃ (F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
            (n_γ : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℤ)
            (Q₀ : ℕ) (G₀ : ℕ → Type) (_ : ∀ q, Fintype (G₀ q)) (_ : ∀ q, DecidableEq (G₀ q))
            (coset : ∀ q, Matrix.SpecialLinearGroup (Fin 2) ℂ → G₀ q)
            (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
            (K₀ R δ Θ₀ Θ₁ C_main C_err C_mix Δ_val c_S C_val B_E : ℝ)
            (M : ℕ) (r : ℕ → ℝ) (val_shell : ℕ → ℝ → ℝ)
            (E_lo E_mid E_hi : ℝ → ℂ),
            (∀ γ ∈ F, n_γ γ ∈ gasketCurvatures v₀) ∧
            2 ≤ Q₀ ∧
            (∀ n ∈ adm, ∀ q, 1 ≤ q → q < Q₀ → ∀ γ ∈ F,
              n_γ γ - (n : ℤ) ≡ phase q (coset q γ) [ZMOD q]) ∧
            (∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2) ∧
            0 < K₀ ∧ 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ (N : ℝ) ∧
            0 < C_main ∧ 0 ≤ C_err ∧ 0 ≤ C_mix ∧ 0 ≤ Δ_val ∧
            0 < c_S ∧ 0 < C_val ∧
            (∀ q, 1 ≤ q → q < Q₀ → 1 ≤ (idx q : ℝ)) ∧
            (∀ γ ∈ F, h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R) ∧
            (∀ n ∈ adm, ∀ γ ∈ F, |((n_γ γ - (n : ℤ) : ℤ) : ℝ)| ≤ C_val * sl2NormSq γ) ∧
            5 * K₀ * C_val ≤ (N : ℝ) ∧
            (∀ r' : ℝ, 0 ≤ r' →
              |((F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r')).card : ℝ) -
                C_main * Real.exp (δ * r')| ≤ C_err * Real.exp (Θ₀ * r')) ∧
            (let R_arch := Real.log ((N : ℝ) / (5 * K₀ * C_val));
              2 * C_err * Real.exp (Θ₀ * R_arch) ≤ C_main * Real.exp (δ * R_arch)) ∧
            1 ≤ M ∧ r 0 = 0 ∧ r M = R ∧ (∀ k < M, r k ≤ r (k + 1)) ∧
            (∀ n ∈ adm, ∀ k < M, ∀ g ∈ F,
              r k ≤ h3Dist (h3Act g h3Basepoint) h3Basepoint →
              h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r (k + 1) →
              |((n_γ g - (n : ℤ) : ℤ) : ℝ) - val_shell k (n : ℝ)| ≤ Δ_val) ∧
            (∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ t : ℝ, 0 ≤ t → t ≤ R →
              |(((F.filter (fun γ ↦ coset q γ = γ₀)).filter
                  (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ) -
                (1 / (idx q : ℝ)) * ((F.filter
                  (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ)| ≤
                C_mix * (Real.exp R) ^ Θ₁) ∧
            c_S ≤ (singularSeriesTrunc Q₀ G₀ phase idx).re ∧
            (∀ n ∈ adm,
              let E_coset : ℝ :=
                2 * (2 * Real.pi * (K₀ / (N : ℝ)) * Δ_val) * (F.card : ℝ) +
                  2 * (M : ℝ) * C_mix * (Real.exp R) ^ Θ₁;
              (Q₀ : ℝ) ^ 4 * (K₀ / (N : ℝ) * E_coset) ≤
                (1 / 2 : ℝ) * c_S *
                  archimedeanWeight F (fun γ ↦ ((n_γ γ - (n : ℤ) : ℤ) : ℝ)) (N : ℝ) K₀) ∧
            IntervalIntegrable (fun θ ↦ ‖E_lo θ‖ ^ 2) MeasureTheory.volume 0 1 ∧
            IntervalIntegrable (fun θ ↦ ‖E_mid θ‖ ^ 2) MeasureTheory.volume 0 1 ∧
            IntervalIntegrable (fun θ ↦ ‖E_hi θ‖ ^ 2) MeasureTheory.volume 0 1 ∧
            (∀ θ ∈ Set.Icc (0 : ℝ) 1,
              ‖(1 - fareySpike Q₀ (N : ℝ) K₀ θ) *
                (∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n_γ γ : ℂ)))‖ ≤
                ‖E_lo θ‖ + ‖E_mid θ‖ + ‖E_hi θ‖) ∧
            3 * ((∫ θ in (0 : ℝ)..1, ‖E_lo θ‖ ^ 2) +
                (∫ θ in (0 : ℝ)..1, ‖E_mid θ‖ ^ 2) +
                (∫ θ in (0 : ℝ)..1, ‖E_hi θ‖ ^ 2)) ≤ B_E ∧
            (let c_arch : ℝ := (1 / 2) * C_main * (5 * C_val) ^ (-δ) * K₀ ^ (1 - δ);
              let L_min : ℝ := (1 / 5 : ℝ) * c_S * c_arch * (N : ℝ) ^ (δ - 1);
              B_E / L_min ^ 2 ≤ C_hi * (N : ℝ) ^ (1 - η))) :
    MainTheoremStatement v₀ := by
  refine mainTheorem_of_dyadic_circle_method v₀ fun hdes hprim ↦ ?_
  obtain ⟨N₀, η, C_hi, hN₀, hη0, hη1, hC_hi, hstep⟩ := hMain hdes hprim
  refine ⟨η, max C_hi (N₀ : ℝ), hη0, hη1, lt_of_lt_of_le hC_hi (le_max_left _ _), ?_⟩
  intro N hN
  open scoped Classical in
  by_cases hN_ge : N₀ ≤ N
  · obtain ⟨F, n_γ, Q₀, G₀, hFin, hDec, coset, phase, idx,
        K₀, R, δ, Θ₀, Θ₁, C_main, C_err, C_mix, Δ_val, c_S, C_val, B_E,
        M, r, val_shell, E_lo, E_mid, E_hi,
        hmem, hQ₀, hphase_mod, hG₀_card, hK₀, hdisj,
        hC_main, _, hC_mix, hΔ, hc_S, hC_val, hidx, hF_ball, hval_le, hN_large,
        hcount_1, herr_dom, hM, hr0, hrM, hrmono, hval_shell, hequidist, hS_re, herr,
        hInt_lo, hInt_mid, hInt_hi, hdom, hE_ub, hrate⟩ := hstep N hN_ge
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
    have hbd := gasket_exceptional_set_of_equidist v₀ F n_γ
      ((Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦ (n : ℤ) ∈ admissibleCurvatures v₀))
      hmem Q₀ hQ₀ G₀ coset phase idx hphase_mod hG₀_card
      (N : ℝ) K₀ R δ Θ₀ Θ₁ C_main C_err C_mix Δ_val c_S C_val B_E
      hN_pos hK₀ hdisj hC_main hC_mix hΔ hc_S hC_val hidx hF_ball hval_le hN_large
      hcount_1 herr_dom M hM r val_shell hr0 hrM hrmono hval_shell hequidist hS_re herr
      E_lo E_mid E_hi hInt_lo hInt_mid hInt_hi hdom hE_ub
    have hfilt : (Finset.Ioc (N / 2) N).filter
          (fun n : ℕ ↦ (n : ℤ) ∈ admissibleCurvatures v₀ ∧ (n : ℤ) ∉ gasketCurvatures v₀) =
        ((Finset.Ioc (N / 2) N).filter
          (fun n : ℕ ↦ (n : ℤ) ∈ admissibleCurvatures v₀)).filter
          (fun n : ℕ ↦ (n : ℤ) ∉ gasketCurvatures v₀) := by
      ext n
      simp only [Finset.mem_filter, and_assoc]
    rw [hfilt]
    exact hbd.trans (hrate.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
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
      Real.one_le_rpow hN_ge1 (sub_nonneg.mpr hη1.le)
    calc (((Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦
          (n : ℤ) ∈ admissibleCurvatures v₀ ∧ (n : ℤ) ∉ gasketCurvatures v₀)).card : ℝ)
        ≤ (N₀ : ℝ) := hcast
      _ = (N₀ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N₀ : ℝ) * (N : ℝ) ^ (1 - η) := by gcongr
      _ ≤ max C_hi (N₀ : ℝ) * (N : ℝ) ^ (1 - η) := by gcongr; exact le_max_right _ _

/-- **Three-Regime Minor-Arc Power-Saving Exponent Budget**:
given major-arc lower bound `c_maj * N ^ (δ - 1 - ε_maj) ≤ L_min` and three-regime
minor-arc $L^2$ bounds `I_lo ≤ C_lo * N ^ (2 * δ - 1 - η_lo)`,
`I_mid ≤ C_mid * N ^ (2 * δ - 1 - η_mid)`, `I_hi ≤ C_hi' * N ^ (2 * δ - 1 - η_hi)`
with `2 * ε_maj < min η_lo (min η_mid η_hi)`, the ratio `3 * (I_lo + I_mid + I_hi) / L_min ^ 2`
satisfies the power-saving bound
`(3 * (C_lo + C_mid + C_hi') / c_maj ^ 2) * N ^ (1 - η)` with
`η := min η_lo (min η_mid η_hi) - 2 * ε_maj > 0`. -/
theorem minorArc_three_regime_power_saving
    (N δ C_lo C_mid C_hi' c_maj η_lo η_mid η_hi ε_maj L_min I_lo I_mid I_hi : ℝ)
    (hN : 1 ≤ N) (hC_lo : 0 ≤ C_lo) (hC_mid : 0 ≤ C_mid) (hC_hi' : 0 ≤ C_hi')
    (hc_maj : 0 < c_maj)
    (hI_lo : I_lo ≤ C_lo * N ^ (2 * δ - 1 - η_lo))
    (hI_mid : I_mid ≤ C_mid * N ^ (2 * δ - 1 - η_mid))
    (hI_hi : I_hi ≤ C_hi' * N ^ (2 * δ - 1 - η_hi))
    (hL_min : c_maj * N ^ (δ - 1 - ε_maj) ≤ L_min) :
    let η : ℝ := min η_lo (min η_mid η_hi) - 2 * ε_maj
    3 * (I_lo + I_mid + I_hi) / L_min ^ 2 ≤
      (3 * (C_lo + C_mid + C_hi') / c_maj ^ 2) * N ^ (1 - η) := by
  intro η
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  let η_min : ℝ := min η_lo (min η_mid η_hi)
  have hη_min_lo : η_min ≤ η_lo := min_le_left _ _
  have hη_min_mid : η_min ≤ η_mid := (min_le_right _ _).trans (min_le_left _ _)
  have hη_min_hi : η_min ≤ η_hi := (min_le_right _ _).trans (min_le_right _ _)
  have hpow_lo : N ^ (2 * δ - 1 - η_lo) ≤ N ^ (2 * δ - 1 - η_min) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hpow_mid : N ^ (2 * δ - 1 - η_mid) ≤ N ^ (2 * δ - 1 - η_min) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hpow_hi : N ^ (2 * δ - 1 - η_hi) ≤ N ^ (2 * δ - 1 - η_min) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hnum : 3 * (I_lo + I_mid + I_hi) ≤
      3 * (C_lo + C_mid + C_hi') * N ^ (2 * δ - 1 - η_min) := by
    have h1 : I_lo ≤ C_lo * N ^ (2 * δ - 1 - η_min) :=
      hI_lo.trans (mul_le_mul_of_nonneg_left hpow_lo hC_lo)
    have h2 : I_mid ≤ C_mid * N ^ (2 * δ - 1 - η_min) :=
      hI_mid.trans (mul_le_mul_of_nonneg_left hpow_mid hC_mid)
    have h3 : I_hi ≤ C_hi' * N ^ (2 * δ - 1 - η_min) :=
      hI_hi.trans (mul_le_mul_of_nonneg_left hpow_hi hC_hi')
    linarith
  have hL_lb_pos : 0 < c_maj * N ^ (δ - 1 - ε_maj) :=
    mul_pos hc_maj (Real.rpow_pos_of_pos hN_pos _)
  have hden : c_maj ^ 2 * N ^ (2 * (δ - 1 - ε_maj)) ≤ L_min ^ 2 := by
    calc c_maj ^ 2 * N ^ (2 * (δ - 1 - ε_maj))
        = c_maj ^ 2 * (N ^ (δ - 1 - ε_maj)) ^ 2 := by
          rw [← Real.rpow_natCast (N ^ (δ - 1 - ε_maj)) 2, ← Real.rpow_mul hN_pos.le]
          ring_nf
      _ = (c_maj * N ^ (δ - 1 - ε_maj)) ^ 2 := by ring
      _ ≤ L_min ^ 2 := sq_le_sq' (by linarith) hL_min
  have hden_pos : 0 < c_maj ^ 2 * N ^ (2 * (δ - 1 - ε_maj)) :=
    mul_pos (sq_pos_of_pos hc_maj) (Real.rpow_pos_of_pos hN_pos _)
  have hdiv : 3 * (I_lo + I_mid + I_hi) / L_min ^ 2 ≤
      (3 * (C_lo + C_mid + C_hi') * N ^ (2 * δ - 1 - η_min)) /
        (c_maj ^ 2 * N ^ (2 * (δ - 1 - ε_maj))) :=
    div_le_div₀ (by positivity) hnum hden_pos hden
  refine hdiv.trans_eq ?_
  have hexp : N ^ (2 * δ - 1 - η_min) / N ^ (2 * (δ - 1 - ε_maj)) = N ^ (1 - η) := by
    rw [← Real.rpow_sub hN_pos]
    congr 1
    dsimp only [η, η_min]
    ring
  calc (3 * (C_lo + C_mid + C_hi') * N ^ (2 * δ - 1 - η_min)) /
        (c_maj ^ 2 * N ^ (2 * (δ - 1 - ε_maj)))
      = (3 * (C_lo + C_mid + C_hi') / c_maj ^ 2) *
          (N ^ (2 * δ - 1 - η_min) / N ^ (2 * (δ - 1 - ε_maj))) := by ring
    _ = (3 * (C_lo + C_mid + C_hi') / c_maj ^ 2) * N ^ (1 - η) := by rw [hexp]

/-- **Gasket Exceptional-Set Power-Saving Bound**:
combines `gasket_exceptional_set_of_equidist` and `minorArc_three_regime_power_saving`
using `c₂ * N ^ (-ε_S) ≤ c_S`, `K₀ ≤ C_K * N ^ κ` (`1 ≤ δ`), and the three-regime
minor-arc $L^2$ energy bounds `C_lo * N ^ (2*δ - 1 - η_lo)`, `C_mid * N ^ (2*δ - 1 - η_mid)`,
`C_hi' * N ^ (2*δ - 1 - η_hi)` to yield an explicit `O(N ^ (1 - η))` exceptional-set bound. -/
theorem gasket_exceptional_set_power_saving
    (v₀ : Fin 4 → ℤ)
    (F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (n_γ : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℤ) (adm : Finset ℕ)
    (hmem : ∀ γ ∈ F, n_γ γ ∈ gasketCurvatures v₀)
    (Q₀ : ℕ) (hQ₀ : 2 ≤ Q₀)
    (G₀ : ℕ → Type*) [∀ q, Fintype (G₀ q)] [∀ q, DecidableEq (G₀ q)]
    (coset : ∀ q, Matrix.SpecialLinearGroup (Fin 2) ℂ → G₀ q)
    (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
    (hphase_mod : ∀ n ∈ adm, ∀ q, 1 ≤ q → q < Q₀ → ∀ γ ∈ F,
      n_γ γ - (n : ℤ) ≡ phase q (coset q γ) [ZMOD q])
    (hG₀_card : ∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2)
    (N K₀ R δ Θ₀ Θ₁ C_main C_err C_mix Δ_val c_S C_val : ℝ)
    (C_K κ c₂ ε_S C_lo C_mid C_hi' η_lo η_mid η_hi : ℝ)
    (hN : 1 ≤ N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (hδ1 : 1 ≤ δ) (hC_main : 0 < C_main) (hC_mix : 0 ≤ C_mix) (hΔ : 0 ≤ Δ_val)
    (hc_S : 0 < c_S) (hC_val : 0 < C_val)
    (hC_K : 0 < C_K) (hK₀_le : K₀ ≤ C_K * N ^ κ)
    (hc₂ : 0 < c₂) (hc_S_lb : c₂ * N ^ (-ε_S) ≤ c_S)
    (hC_lo : 0 ≤ C_lo) (hC_mid : 0 ≤ C_mid) (hC_hi' : 0 ≤ C_hi')
    (hidx : ∀ q, 1 ≤ q → q < Q₀ → 1 ≤ (idx q : ℝ))
    (hF_ball : ∀ γ ∈ F, h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ R)
    (hval_le : ∀ n ∈ adm, ∀ γ ∈ F, |((n_γ γ - (n : ℤ) : ℤ) : ℝ)| ≤ C_val * sl2NormSq γ)
    (hN_large : 5 * K₀ * C_val ≤ N)
    (hcount_1 : ∀ r : ℝ, 0 ≤ r →
      |((F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (herr_dom : let R_arch := Real.log (N / (5 * K₀ * C_val))
      2 * C_err * Real.exp (Θ₀ * R_arch) ≤ C_main * Real.exp (δ * R_arch))
    (M : ℕ) (hM : 1 ≤ M) (r : ℕ → ℝ) (val_shell : ℕ → ℝ → ℝ)
    (hr0 : r 0 = 0) (hrM : r M = R) (hrmono : ∀ k < M, r k ≤ r (k + 1))
    (hval_shell : ∀ n ∈ adm, ∀ k < M, ∀ g ∈ F,
      r k ≤ h3Dist (h3Act g h3Basepoint) h3Basepoint →
      h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r (k + 1) →
      |((n_γ g - (n : ℤ) : ℤ) : ℝ) - val_shell k (n : ℝ)| ≤ Δ_val)
    (hequidist : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ t : ℝ, 0 ≤ t → t ≤ R →
      |(((F.filter (fun γ ↦ coset q γ = γ₀)).filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ) -
        (1 / (idx q : ℝ)) * ((F.filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ t)).card : ℝ)| ≤
        C_mix * (Real.exp R) ^ Θ₁)
    (hS_re : c_S ≤ (singularSeriesTrunc Q₀ G₀ phase idx).re)
    (herr : ∀ n ∈ adm,
      let E_coset : ℝ :=
        2 * (2 * Real.pi * (K₀ / N) * Δ_val) * (F.card : ℝ) +
          2 * (M : ℝ) * C_mix * (Real.exp R) ^ Θ₁
      (Q₀ : ℝ) ^ 4 * (K₀ / N * E_coset) ≤
        (1 / 2 : ℝ) * c_S *
          archimedeanWeight F (fun γ ↦ ((n_γ γ - (n : ℤ) : ℤ) : ℝ)) N K₀)
    (E_lo E_mid E_hi : ℝ → ℂ)
    (hInt_lo : IntervalIntegrable (fun θ ↦ ‖E_lo θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_mid : IntervalIntegrable (fun θ ↦ ‖E_mid θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hInt_hi : IntervalIntegrable (fun θ ↦ ‖E_hi θ‖ ^ 2) MeasureTheory.volume 0 1)
    (hdom : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - fareySpike Q₀ N K₀ θ) *
        (∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n_γ γ : ℂ)))‖ ≤
        ‖E_lo θ‖ + ‖E_mid θ‖ + ‖E_hi θ‖)
    (hI_lo : ∫ θ in (0 : ℝ)..1, ‖E_lo θ‖ ^ 2 ≤ C_lo * N ^ (2 * δ - 1 - η_lo))
    (hI_mid : ∫ θ in (0 : ℝ)..1, ‖E_mid θ‖ ^ 2 ≤ C_mid * N ^ (2 * δ - 1 - η_mid))
    (hI_hi : ∫ θ in (0 : ℝ)..1, ‖E_hi θ‖ ^ 2 ≤ C_hi' * N ^ (2 * δ - 1 - η_hi)) :
    let c_maj : ℝ := (1 / 10 : ℝ) * c₂ * C_main * (5 * C_val) ^ (-δ) * C_K ^ (1 - δ)
    let ε_maj : ℝ := ε_S + (δ - 1) * κ
    let η : ℝ := min η_lo (min η_mid η_hi) - 2 * ε_maj
    open scoped Classical in
    ((adm.filter (fun n : ℕ ↦ (n : ℤ) ∉ gasketCurvatures v₀)).card : ℝ) ≤
      (3 * (C_lo + C_mid + C_hi') / c_maj ^ 2) * N ^ (1 - η) := by
  intro c_maj ε_maj η
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  let I_lo := ∫ θ in (0 : ℝ)..1, ‖E_lo θ‖ ^ 2
  let I_mid := ∫ θ in (0 : ℝ)..1, ‖E_mid θ‖ ^ 2
  let I_hi := ∫ θ in (0 : ℝ)..1, ‖E_hi θ‖ ^ 2
  let B_E := 3 * (I_lo + I_mid + I_hi)
  have hgasket := gasket_exceptional_set_of_equidist v₀ F n_γ adm hmem Q₀ hQ₀ G₀ coset phase idx
    hphase_mod hG₀_card N K₀ R δ Θ₀ Θ₁ C_main C_err C_mix Δ_val c_S C_val B_E
    hN_pos hK₀ hdisj hC_main hC_mix hΔ hc_S hC_val hidx hF_ball hval_le hN_large
    hcount_1 herr_dom M hM r val_shell hr0 hrM hrmono hval_shell hequidist hS_re herr
    E_lo E_mid E_hi hInt_lo hInt_mid hInt_hi hdom le_rfl
  let c_arch : ℝ := (1 / 2) * C_main * (5 * C_val) ^ (-δ) * K₀ ^ (1 - δ)
  let L_min : ℝ := (1 / 5 : ℝ) * c_S * c_arch * N ^ (δ - 1)
  have hK₀_rpow : (C_K * N ^ κ) ^ (1 - δ) ≤ K₀ ^ (1 - δ) :=
    Real.rpow_le_rpow_of_nonpos hK₀ hK₀_le (sub_nonpos.mpr hδ1)
  have hK₀_expand : (C_K * N ^ κ) ^ (1 - δ) = C_K ^ (1 - δ) * N ^ (-((δ - 1) * κ)) := by
    rw [Real.mul_rpow hC_K.le (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le]
    congr 2
    ring
  have hc_maj_pos : 0 < c_maj := by
    dsimp only [c_maj]
    positivity
  have hL_min_lb : c_maj * N ^ (δ - 1 - ε_maj) ≤ L_min := by
    have hK₀_lb : C_K ^ (1 - δ) * N ^ (-((δ - 1) * κ)) ≤ K₀ ^ (1 - δ) :=
      hK₀_expand ▸ hK₀_rpow
    have hcoeff_nn : 0 ≤ (1 / 10 : ℝ) * C_main * (5 * C_val) ^ (-δ) * N ^ (δ - 1) := by positivity
    calc c_maj * N ^ (δ - 1 - ε_maj)
        = ((1 / 10 : ℝ) * C_main * (5 * C_val) ^ (-δ) * N ^ (δ - 1)) *
            (c₂ * N ^ (-ε_S)) * (C_K ^ (1 - δ) * N ^ (-((δ - 1) * κ))) := by
          dsimp only [c_maj, ε_maj]
          have hpow : N ^ (δ - 1 - (ε_S + (δ - 1) * κ)) =
              N ^ (δ - 1) * N ^ (-ε_S) * N ^ (-((δ - 1) * κ)) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            congr 1
            ring
          rw [hpow]
          ring
      _ ≤ ((1 / 10 : ℝ) * C_main * (5 * C_val) ^ (-δ) * N ^ (δ - 1)) *
            c_S * K₀ ^ (1 - δ) := by
          gcongr
      _ = L_min := by
          dsimp only [L_min, c_arch]
          ring
  have hps := minorArc_three_regime_power_saving N δ C_lo C_mid C_hi' c_maj
    η_lo η_mid η_hi ε_maj L_min I_lo I_mid I_hi hN hC_lo hC_mid hC_hi' hc_maj_pos
    hI_lo hI_mid hI_hi hL_min_lb
  exact hgasket.trans hps

end Papers.arxiv_1205_4416
