module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, "Averaging operators over
   nondegenerate quadratic surfaces in finite fields", arXiv:1209.1220v2,
   https://arxiv.org/abs/1209.1220v2. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_1220.GaussDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bochner–Riesz Kernel Estimates for Subset Indicators

This module proves the `L^∞`, `L^2`, and interpolated `L^{(d-1)/2}` (`d ≥ 6`) and `L^6`
(`d = 4`) Bochner–Riesz kernel estimates for indicator functions of subsets `E ⊆ Fin d → F`,
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1209_1220.lpNorm_indicator_bochnerRiesz_top_le`: `L^∞` Bochner–Riesz estimate
  `‖E * K̂‖_{L^∞(dx)} ≤ 4 |F|^{-(d-1)} |E|`.
* `Papers.arxiv_1209_1220.lpNorm_indicator_bochnerRiesz_two_le`,
  `Papers.arxiv_1209_1220.lpNorm_indicator_bochnerRiesz_two_piecewise_le`: `L^2` Bochner–Riesz
  estimates (`min` form and 3-regime piecewise form).
* `Papers.arxiv_1209_1220.lpNorm_indicator_bochnerRiesz_half_sub_one_le`: `L^{(d-1)/2}`
  Bochner–Riesz estimate for even `d ≥ 6`.
* `Papers.arxiv_1209_1220.lpNorm_indicator_bochnerRiesz_six_dim4_le`: `L^6` Bochner–Riesz
  estimate for `d = 4`.

## Source correspondence

* Section 2.2 (lines 240–297, Lemma 2.4 `\label{mainlem}`): all declarations in this module.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_1209_1220

private theorem conj_addChar_apply {F : Type*} [Field F] [Finite F] (χ : AddChar F ℂ) (a : F) :
    starRingEnd ℂ (χ a) = χ (-a) := by
  have hchar : 0 < ringChar F := (CharP.char_is_prime F (ringChar F)).pos
  have hn : ‖χ a‖ = 1 :=
    Complex.norm_eq_one_of_mem_rootsOfUnity (χ.val_mem_rootsOfUnity a hchar)
  have h1 : χ a * χ (-a) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h2 : starRingEnd ℂ (χ a) * χ a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one]
  calc starRingEnd ℂ (χ a) = starRingEnd ℂ (χ a) * (χ a * χ (-a)) := by rw [h1, mul_one]
    _ = (starRingEnd ℂ (χ a) * χ a) * χ (-a) := by ring
    _ = χ (-a) := by rw [h2, one_mul]

private theorem three_le_card {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    (3 : ℝ) ≤ Fintype.card F := by
  have hp := FiniteField.odd_card_of_char_ne_two hF
  have hgt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have : 3 ≤ Fintype.card F := by omega
  exact_mod_cast this

private theorem sum_indicator_const_one {α : Type*} [Fintype α] (V : Set α) :
    (∑ y : α, V.indicator (fun _ ↦ (1 : ℝ)) y) = (V.ncard : ℝ) := by
  classical
  have h : (∑ y : α, V.indicator (fun _ ↦ (1 : ℝ)) y) =
      ∑ y : α, if y ∈ V then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ V <;> simp [hy]
  rw [h, ← Finset.sum_filter, Finset.sum_const, nsmul_one,
    ← Set.ncard_coe_finset (Finset.univ.filter (· ∈ V))]
  congr 1
  simp [Finset.coe_filter]

/-- `L^∞` Bochner–Riesz estimate for indicators:
`‖E * K̂‖_{L^∞(dx)} ≤ 4 |F| ^ (-(d - 1)) |E|` for even `4 ≤ d`. -/
theorem lpNorm_indicator_bochnerRiesz_top_le {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {χ : AddChar F ℂ} (hχ : χ ≠ 1) {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d)
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0) (E : Set (Fin d → F)) :
    MeasureTheory.lpNorm
        (normConv (E.indicator (1 : (Fin d → F) → ℂ))
          (freqFourier χ (bochnerRieszKernel χ (diagQuadric a))))
        ⊤ (normCountMeasure F d) ≤
      4 * (Fintype.card F : ℝ) ^ (-(d - 1 : ℝ)) * (E.ncard : ℝ) := by
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have hq3 : (3 : ℝ) ≤ Fintype.card F := three_le_card hF
  have hcard_lb := (card_diagQuadric_bounds hF hd hd4 ha).1
  have hcard_pos : (0 : ℝ) < ((diagQuadric a).ncard : ℝ) := by
    exact_mod_cast ncard_diagQuadric_pos a
  have hKhat_top : MeasureTheory.lpNorm (freqFourier χ (bochnerRieszKernel χ (diagQuadric a))) ⊤
      (normCountMeasure F d) ≤ 4 * (Fintype.card F : ℝ) := by
    rw [lpNorm_normCountMeasure_top_le_iff _ (by positivity)]
    intro x
    have hdens := surfaceDensity_eq_freqFourier_bochnerRieszKernel_add_one hχ (diagQuadric a) x
    have hKhat : freqFourier χ (bochnerRieszKernel χ (diagQuadric a)) x =
        surfaceDensity (diagQuadric a) x - 1 := eq_sub_of_add_eq hdens.symm
    rw [hKhat]
    have hdens_le : ‖surfaceDensity (diagQuadric a) x‖ ≤ 2 * (Fintype.card F : ℝ) := by
      rw [surfaceDensity_def]
      by_cases hx : x ∈ diagQuadric a
      · rw [Set.indicator_of_mem hx, norm_div, norm_pow, Complex.norm_natCast,
          Complex.norm_natCast]
        have hpow_eq : (Fintype.card F : ℝ) ^ d =
            (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (d - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
        rw [hpow_eq, div_le_iff₀ hcard_pos]
        nlinarith
      · rw [Set.indicator_of_notMem hx, norm_zero]
        positivity
    calc ‖surfaceDensity (diagQuadric a) x - 1‖
        ≤ ‖surfaceDensity (diagQuadric a) x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * (Fintype.card F : ℝ) + 1 := by
          rw [norm_one]
          linarith
      _ ≤ 4 * (Fintype.card F : ℝ) := by linarith
  have hE_one : MeasureTheory.lpNorm (E.indicator (1 : (Fin d → F) → ℂ)) 1
      (normCountMeasure F d) = (Fintype.card F : ℝ) ^ (-(d : ℝ)) * (E.ncard : ℝ) := by
    rw [lpNorm_normCountMeasure_indicator_one_one, Real.rpow_neg hq_pos.le, Real.rpow_natCast]
  calc MeasureTheory.lpNorm
        (normConv (E.indicator (1 : (Fin d → F) → ℂ))
          (freqFourier χ (bochnerRieszKernel χ (diagQuadric a))))
        ⊤ (normCountMeasure F d)
      ≤ MeasureTheory.lpNorm (E.indicator (1 : (Fin d → F) → ℂ)) 1 (normCountMeasure F d) *
          MeasureTheory.lpNorm (freqFourier χ (bochnerRieszKernel χ (diagQuadric a))) ⊤
            (normCountMeasure F d) :=
        lpNorm_normConv_le_mul_top _ _
    _ ≤ ((Fintype.card F : ℝ) ^ (-(d : ℝ)) * (E.ncard : ℝ)) * (4 * (Fintype.card F : ℝ)) := by
        rw [hE_one]
        exact mul_le_mul_of_nonneg_left hKhat_top (by positivity)
    _ = 4 * ((Fintype.card F : ℝ) ^ (-(d : ℝ)) * (Fintype.card F : ℝ) ^ (1 : ℝ)) *
          (E.ncard : ℝ) := by
        rw [Real.rpow_one]
        ring
    _ = 4 * (Fintype.card F : ℝ) ^ (-(d - 1 : ℝ)) * (E.ncard : ℝ) := by
        rw [← Real.rpow_add hq_pos]
        congr 3
        ring

/-- `L^2` Bochner–Riesz estimate for indicators. -/
theorem lpNorm_indicator_bochnerRiesz_two_le {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {χ : AddChar F ℂ} (hχ : χ ≠ 1) {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d)
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0) (E : Set (Fin d → F)) :
    MeasureTheory.lpNorm
        (normConv (E.indicator (1 : (Fin d → F) → ℂ))
          (freqFourier χ (bochnerRieszKernel χ (diagQuadric a))))
        2 (normCountMeasure F d) ≤
      4 * (min ((Fintype.card F : ℝ) ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ))
        ((Fintype.card F : ℝ) ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
          (Fintype.card F : ℝ) ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) +
        (Fintype.card F : ℝ) ^ (-(d : ℝ)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)) := by
  classical
  let q : ℝ := Fintype.card F
  have hq_pos : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have ha_inv : ∀ i, (a i)⁻¹ ≠ 0 := fun i ↦ inv_ne_zero (ha i)
  have hdual_eq : dualDiagQuadric a = diagQuadric (fun i ↦ (a i)⁻¹) :=
    dualDiagQuadric_eq_diagQuadric_inv a
  let e1 : (Fin d → F) → ℂ := E.indicator (1 : (Fin d → F) → ℂ)
  have hE_l2 : MeasureTheory.lpNorm e1 2 (normCountMeasure F d) ^ 2 =
      q ^ (-(d : ℝ)) * (E.ncard : ℝ) := by
    rw [lpNorm_normCountMeasure_indicator_one E two_ne_zero ENNReal.ofNat_ne_top]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num
    simp [q]
  have hplanch : ∑ m : Fin d → F, ‖physFourier χ e1 m‖ ^ 2 = q ^ (-(d : ℝ)) * (E.ncard : ℝ) := by
    rw [plancherel_physFourier_eq_lpNorm_sq hχ, hE_l2]
  have hl2_sq :
      MeasureTheory.lpNorm (normConv e1 (freqFourier χ (bochnerRieszKernel χ (diagQuadric a))))
        2 (normCountMeasure F d) ^ 2 =
      ∑ m : Fin d → F, ‖physFourier χ e1 m‖ ^ 2 * ‖bochnerRieszKernel χ (diagQuadric a) m‖ ^ 2 :=
    lpNorm_normConv_bochnerRiesz_sq hχ (diagQuadric a) e1
  let I : ℝ := ∑ m ∈ Finset.univ.filter (fun m : Fin d → F ↦ m ∈ dualDiagQuadric a ∧ m ≠ 0),
    4 * q ^ (-((d : ℝ) - 2)) * ‖physFourier χ e1 m‖ ^ 2
  let II : ℝ := ∑ m ∈ Finset.univ.filter (fun m : Fin d → F ↦ m ∉ dualDiagQuadric a ∧ m ≠ 0),
    4 * q ^ (-(d : ℝ)) * ‖physFourier χ e1 m‖ ^ 2
  have hl2_split :
      MeasureTheory.lpNorm (normConv e1 (freqFourier χ (bochnerRieszKernel χ (diagQuadric a))))
        2 (normCountMeasure F d) ^ 2 ≤ I + II := by
    rw [hl2_sq]
    have hterm : ∀ m : Fin d → F,
        ‖physFourier χ e1 m‖ ^ 2 * ‖bochnerRieszKernel χ (diagQuadric a) m‖ ^ 2 ≤
          (if m ∈ dualDiagQuadric a ∧ m ≠ 0 then
            4 * q ^ (-((d : ℝ) - 2)) * ‖physFourier χ e1 m‖ ^ 2 else 0) +
          (if m ∉ dualDiagQuadric a ∧ m ≠ 0 then
            4 * q ^ (-(d : ℝ)) * ‖physFourier χ e1 m‖ ^ 2 else 0) := by
      intro m
      have hK := norm_bochnerRieszKernel_le hF hχ hd hd4 ha m
      by_cases hm0 : m = 0
      · subst hm0
        rw [bochnerRieszKernel_zero χ (diagQuadric_nonempty a)]
        simp
      · by_cases hm_dual : m ∈ dualDiagQuadric a
        · simp only [hm0, hm_dual, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            not_true_eq_false, false_and, add_zero]
          simp only [hm0, ↓reduceIte, hm_dual] at hK
          have hK_sq : ‖bochnerRieszKernel χ (diagQuadric a) m‖ ^ 2 ≤
              4 * q ^ (-((d : ℝ) - 2)) := by
            calc ‖bochnerRieszKernel χ (diagQuadric a) m‖ ^ 2
                ≤ (2 * q ^ (-(((d : ℝ) - 2) / 2))) ^ 2 := by gcongr
              _ = 4 * (q ^ (-(((d : ℝ) - 2) / 2))) ^ 2 := by ring
              _ = 4 * q ^ (-((d : ℝ) - 2)) := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]
                  congr 2
                  ring
          calc ‖physFourier χ e1 m‖ ^ 2 * ‖bochnerRieszKernel χ (diagQuadric a) m‖ ^ 2
              ≤ ‖physFourier χ e1 m‖ ^ 2 * (4 * q ^ (-((d : ℝ) - 2))) := by gcongr
            _ = 4 * q ^ (-((d : ℝ) - 2)) * ‖physFourier χ e1 m‖ ^ 2 := by ring
        · simp only [hm0, hm_dual, ne_eq, not_false_eq_true, and_true, ↓reduceIte, zero_add]
          simp only [hm0, ↓reduceIte, hm_dual] at hK
          have hK_sq : ‖bochnerRieszKernel χ (diagQuadric a) m‖ ^ 2 ≤ 4 * q ^ (-(d : ℝ)) := by
            calc ‖bochnerRieszKernel χ (diagQuadric a) m‖ ^ 2
                ≤ (2 * q ^ (-((d : ℝ) / 2))) ^ 2 := by gcongr
              _ = 4 * (q ^ (-((d : ℝ) / 2))) ^ 2 := by ring
              _ = 4 * q ^ (-(d : ℝ)) := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]
                  congr 2
                  ring
          calc ‖physFourier χ e1 m‖ ^ 2 * ‖bochnerRieszKernel χ (diagQuadric a) m‖ ^ 2
              ≤ ‖physFourier χ e1 m‖ ^ 2 * (4 * q ^ (-(d : ℝ))) := by gcongr
            _ = 4 * q ^ (-(d : ℝ)) * ‖physFourier χ e1 m‖ ^ 2 := by ring
    calc ∑ m : Fin d → F,
          ‖physFourier χ e1 m‖ ^ 2 * ‖bochnerRieszKernel χ (diagQuadric a) m‖ ^ 2
        ≤ ∑ m : Fin d → F,
            ((if m ∈ dualDiagQuadric a ∧ m ≠ 0 then
              4 * q ^ (-((d : ℝ) - 2)) * ‖physFourier χ e1 m‖ ^ 2 else 0) +
            (if m ∉ dualDiagQuadric a ∧ m ≠ 0 then
              4 * q ^ (-(d : ℝ)) * ‖physFourier χ e1 m‖ ^ 2 else 0)) :=
          Finset.sum_le_sum fun m _ ↦ hterm m
      _ = I + II := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hII_bound : II ≤ 4 * q ^ (-(2 * (d : ℝ))) * (E.ncard : ℝ) := by
    calc II
        ≤ ∑ m : Fin d → F, 4 * q ^ (-(d : ℝ)) * ‖physFourier χ e1 m‖ ^ 2 := by
          dsimp [II]
          exact Finset.sum_le_univ_sum_of_nonneg fun m ↦ by positivity
      _ = 4 * q ^ (-(d : ℝ)) * ∑ m : Fin d → F, ‖physFourier χ e1 m‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ = 4 * q ^ (-(d : ℝ)) * (q ^ (-(d : ℝ)) * (E.ncard : ℝ)) := by rw [hplanch]
      _ = 4 * (q ^ (-(d : ℝ)) * q ^ (-(d : ℝ))) * (E.ncard : ℝ) := by ring
      _ = 4 * q ^ (-(2 * (d : ℝ))) * (E.ncard : ℝ) := by
          rw [← Real.rpow_add hq_pos]
          have hexp : -(d : ℝ) + -(d : ℝ) = -(2 * (d : ℝ)) := by ring
          rw [hexp]
  have hI_bound1 : I ≤ 4 * q ^ (-(2 * (d : ℝ) - 2)) * (E.ncard : ℝ) := by
    calc I
        ≤ ∑ m : Fin d → F, 4 * q ^ (-((d : ℝ) - 2)) * ‖physFourier χ e1 m‖ ^ 2 := by
          dsimp [I]
          exact Finset.sum_le_univ_sum_of_nonneg fun m ↦ by positivity
      _ = 4 * q ^ (-((d : ℝ) - 2)) * ∑ m : Fin d → F, ‖physFourier χ e1 m‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ = 4 * q ^ (-((d : ℝ) - 2)) * (q ^ (-(d : ℝ)) * (E.ncard : ℝ)) := by rw [hplanch]
      _ = 4 * (q ^ (-((d : ℝ) - 2)) * q ^ (-(d : ℝ))) * (E.ncard : ℝ) := by ring
      _ = 4 * q ^ (-(2 * (d : ℝ) - 2)) * (E.ncard : ℝ) := by
          rw [← Real.rpow_add hq_pos]
          have hexp : -((d : ℝ) - 2) + -(d : ℝ) = -(2 * (d : ℝ) - 2) := by ring
          rw [hexp]
  have hI_bound2 : I ≤ 16 * (q ^ (-(2 * (d : ℝ) - 1)) * (E.ncard : ℝ) +
      q ^ (-((5 * (d : ℝ) - 4) / 2)) * (E.ncard : ℝ) ^ 2) := by
    have hI_le_dual : I ≤ 4 * q ^ (-((d : ℝ) - 2)) *
        ∑ m : Fin d → F,
          (dualDiagQuadric a).indicator (fun m ↦ ‖physFourier χ e1 m‖ ^ 2) m := by
      dsimp [I]
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ m ∈ Finset.univ.filter (fun m : Fin d → F ↦ m ∈ dualDiagQuadric a ∧ m ≠ 0),
              ‖physFourier χ e1 m‖ ^ 2
          ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin d → F ↦ m ∈ dualDiagQuadric a),
              ‖physFourier χ e1 m‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun m hm ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
                exact hm.1)
              (fun m _ _ ↦ by positivity)
        _ = ∑ m : Fin d → F,
              (dualDiagQuadric a).indicator (fun m ↦ ‖physFourier χ e1 m‖ ^ 2) m := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            by_cases hm : m ∈ dualDiagQuadric a <;> simp [hm]
    have hdual_expand :
        (∑ m : Fin d → F,
          (dualDiagQuadric a).indicator (fun m ↦ ‖physFourier χ e1 m‖ ^ 2) m) =
        q ^ (-(2 * (d : ℝ))) *
          (∑ x : Fin d → F, ∑ y : Fin d → F,
            (E.indicator (fun _ ↦ (1 : ℝ)) x) * (E.indicator (fun _ ↦ (1 : ℝ)) y) *
              (∑ m : Fin d → F,
                (dualDiagQuadric a).indicator (fun m ↦ χ (-(m ⬝ᵥ (x - y)))) m)).re := by
      have hre_pt : ∀ m : Fin d → F, ‖physFourier χ e1 m‖ ^ 2 =
          q ^ (-(2 * (d : ℝ))) *
            (∑ x : Fin d → F, ∑ y : Fin d → F,
              ((E.indicator (fun _ ↦ (1 : ℝ)) x : ℂ) * (E.indicator (fun _ ↦ (1 : ℝ)) y : ℂ) *
                χ (-(m ⬝ᵥ (x - y))))).re := by
        intro m
        have hcomplex : ((‖physFourier χ e1 m‖ ^ 2 : ℝ) : ℂ) =
            ((q ^ (-(2 * (d : ℝ))) : ℝ) : ℂ) *
              ∑ x : Fin d → F, ∑ y : Fin d → F,
                ((E.indicator (fun _ ↦ (1 : ℝ)) x : ℂ) * (E.indicator (fun _ ↦ (1 : ℝ)) y : ℂ) *
                  χ (-(m ⬝ᵥ (x - y)))) := by
          have hnorm_sq : ((‖physFourier χ e1 m‖ ^ 2 : ℝ) : ℂ) =
              physFourier χ e1 m * starRingEnd ℂ (physFourier χ e1 m) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hqpow : ((q ^ (-(2 * (d : ℝ))) : ℝ) : ℂ) =
              ((Fintype.card F : ℂ) ^ d)⁻¹ * ((Fintype.card F : ℂ) ^ d)⁻¹ := by
            have hq2 : q ^ (-(2 * (d : ℝ))) =
                ((Fintype.card F : ℝ) ^ d)⁻¹ * ((Fintype.card F : ℝ) ^ d)⁻¹ := by
              rw [← Real.rpow_natCast (Fintype.card F : ℝ) d, ← Real.rpow_neg hq_pos.le,
                ← Real.rpow_add hq_pos]
              congr 1
              ring
            rw [hq2]
            push_cast
            rfl
          have hconj_sum : starRingEnd ℂ (physFourier χ e1 m) =
              ((Fintype.card F : ℂ) ^ d)⁻¹ *
                ∑ y : Fin d → F, starRingEnd ℂ (e1 y) * χ (y ⬝ᵥ m) := by
            rw [physFourier_apply, map_mul, map_inv₀, map_pow, map_natCast, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [map_mul, conj_addChar_apply, neg_neg]
          rw [hnorm_sq, hconj_sum, physFourier_apply, hqpow]
          calc (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, e1 x * χ (-(x ⬝ᵥ m))) *
                (((Fintype.card F : ℂ) ^ d)⁻¹ *
                  ∑ y : Fin d → F, starRingEnd ℂ (e1 y) * χ (y ⬝ᵥ m))
              = (((Fintype.card F : ℂ) ^ d)⁻¹ * ((Fintype.card F : ℂ) ^ d)⁻¹) *
                  ((∑ x : Fin d → F, e1 x * χ (-(x ⬝ᵥ m))) *
                    ∑ y : Fin d → F, starRingEnd ℂ (e1 y) * χ (y ⬝ᵥ m)) := by ring
            _ = (((Fintype.card F : ℂ) ^ d)⁻¹ * ((Fintype.card F : ℂ) ^ d)⁻¹) *
                  ∑ x : Fin d → F, ∑ y : Fin d → F,
                    (e1 x * χ (-(x ⬝ᵥ m))) * (starRingEnd ℂ (e1 y) * χ (y ⬝ᵥ m)) := by
                  rw [Finset.sum_mul_sum]
            _ = _ := by
                  congr 1
                  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
                  have he1_x : e1 x = (E.indicator (fun _ ↦ (1 : ℝ)) x : ℂ) := by
                    by_cases hx : x ∈ E <;> simp [e1, hx]
                  have he1_y : starRingEnd ℂ (e1 y) = (E.indicator (fun _ ↦ (1 : ℝ)) y : ℂ) := by
                    by_cases hy : y ∈ E <;> simp [e1, hy]
                  have hdot : -(m ⬝ᵥ (x - y)) = -(x ⬝ᵥ m) + y ⬝ᵥ m := by
                    rw [dotProduct_comm m (x - y), sub_dotProduct, neg_sub, sub_eq_add_neg,
                      add_comm]
                  rw [he1_x, he1_y, hdot, AddChar.map_add_eq_mul]
                  ring
        have hre := congr_arg Complex.re hcomplex
        rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hre
        exact hre
      have hcomm :
          (∑ m : Fin d → F,
            (dualDiagQuadric a).indicator (fun m ↦ ‖physFourier χ e1 m‖ ^ 2) m) =
          (((q ^ (-(2 * (d : ℝ))) : ℝ) : ℂ) *
            (∑ x : Fin d → F, ∑ y : Fin d → F,
              ((E.indicator (fun _ ↦ (1 : ℝ)) x : ℂ) * (E.indicator (fun _ ↦ (1 : ℝ)) y : ℂ) *
                ∑ m : Fin d → F,
                  (dualDiagQuadric a).indicator (fun m ↦ χ (-(m ⬝ᵥ (x - y)))) m))).re := by
        calc (∑ m : Fin d → F,
              (dualDiagQuadric a).indicator (fun m ↦ ‖physFourier χ e1 m‖ ^ 2) m)
            = ∑ m : Fin d → F, (dualDiagQuadric a).indicator (fun m ↦
                (((q ^ (-(2 * (d : ℝ))) : ℝ) : ℂ) *
                  ∑ x : Fin d → F, ∑ y : Fin d → F,
                    ((E.indicator (fun _ ↦ (1 : ℝ)) x : ℂ) * (E.indicator (fun _ ↦ (1 : ℝ)) y : ℂ) *
                      χ (-(m ⬝ᵥ (x - y))))).re) m := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              by_cases hm : m ∈ dualDiagQuadric a
              · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, hre_pt m,
                  Complex.re_ofReal_mul]
              · simp [hm]
          _ = (∑ m : Fin d → F,
                (dualDiagQuadric a).indicator (fun m ↦ ((q ^ (-(2 * (d : ℝ))) : ℝ) : ℂ) *
                  ∑ x : Fin d → F, ∑ y : Fin d → F,
                    ((E.indicator (fun _ ↦ (1 : ℝ)) x : ℂ) * (E.indicator (fun _ ↦ (1 : ℝ)) y : ℂ) *
                      χ (-(m ⬝ᵥ (x - y))))) m).re := by
              rw [Complex.re_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              by_cases hm : m ∈ dualDiagQuadric a <;> simp [hm]
          _ = _ := by
              congr 1
              have hswap : (∑ m : Fin d → F,
                  (dualDiagQuadric a).indicator (fun m ↦ ((q ^ (-(2 * (d : ℝ))) : ℝ) : ℂ) *
                    ∑ x : Fin d → F, ∑ y : Fin d → F,
                      ((E.indicator (fun _ ↦ (1 : ℝ)) x : ℂ) *
                        (E.indicator (fun _ ↦ (1 : ℝ)) y : ℂ) *
                        χ (-(m ⬝ᵥ (x - y))))) m) =
                  ((q ^ (-(2 * (d : ℝ))) : ℝ) : ℂ) *
                    ∑ m : Fin d → F, ∑ x : Fin d → F, ∑ y : Fin d → F,
                      ((E.indicator (fun _ ↦ (1 : ℝ)) x : ℂ) *
                        (E.indicator (fun _ ↦ (1 : ℝ)) y : ℂ) *
                        (dualDiagQuadric a).indicator (fun m ↦ χ (-(m ⬝ᵥ (x - y)))) m) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                by_cases hm : m ∈ dualDiagQuadric a
                · simp [hm, Finset.mul_sum]
                · simp [hm]
              rw [hswap]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.mul_sum]
      rw [hcomm, Complex.re_ofReal_mul]
      congr 1
      have hre_rhs :
          (∑ x : Fin d → F, ∑ y : Fin d → F,
            E.indicator (fun _ ↦ (1 : ℂ)) x * E.indicator (fun _ ↦ (1 : ℂ)) y *
              ∑ m : Fin d → F, (dualDiagQuadric a).indicator (fun m ↦ χ (-(m ⬝ᵥ (x - y)))) m).re =
          (∑ x : Fin d → F, ∑ y : Fin d → F,
            ↑(E.indicator (fun _ ↦ (1 : ℝ)) x) * ↑(E.indicator (fun _ ↦ (1 : ℝ)) y) *
              ∑ m : Fin d → F,
                (dualDiagQuadric a).indicator (fun m ↦ χ (-(m ⬝ᵥ (x - y)))) m).re := by
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp [hx, hy]
      exact hre_rhs
    rw [hdual_expand] at hI_le_dual
    have hdiag_pair :
        (∑ x : Fin d → F, ∑ y : Fin d → F,
          (E.indicator (fun _ ↦ (1 : ℝ)) x) * (E.indicator (fun _ ↦ (1 : ℝ)) y) *
            (∑ m : Fin d → F,
              (dualDiagQuadric a).indicator (fun m ↦ χ (-(m ⬝ᵥ (x - y)))) m)).re ≤
        2 * q ^ ((d : ℝ) - 1) * (E.ncard : ℝ) +
          4 * q ^ ((d : ℝ) / 2) * (E.ncard : ℝ) ^ 2 := by
      have hcard_dual : ((dualDiagQuadric a).ncard : ℝ) ≤ 2 * q ^ (d - 1) := by
        rw [hdual_eq]
        exact (card_diagQuadric_bounds hF hd hd4 ha_inv).2
      have hpow_d1 : q ^ (d - 1) = q ^ ((d : ℝ) - 1) := by
        rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hpow_d1] at hcard_dual
      have hbound_xy : ∀ x y : Fin d → F,
          (E.indicator (fun _ ↦ (1 : ℝ)) x) * (E.indicator (fun _ ↦ (1 : ℝ)) y) *
            (∑ m : Fin d → F,
              (dualDiagQuadric a).indicator (fun m ↦ χ (-(m ⬝ᵥ (x - y)))) m).re ≤
          (if x = y then (E.indicator (fun _ ↦ (1 : ℝ)) x) * (2 * q ^ ((d : ℝ) - 1)) else 0) +
          (E.indicator (fun _ ↦ (1 : ℝ)) x) * (E.indicator (fun _ ↦ (1 : ℝ)) y) *
            (4 * q ^ ((d : ℝ) / 2)) := by
        intro x y
        have hind_x : 0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) x :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
        have hind_y : 0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) y :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
        have hind_nonneg :
            0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) x * E.indicator (fun _ ↦ (1 : ℝ)) y :=
          mul_nonneg hind_x hind_y
        by_cases hxy : x = y
        · subst hxy
          have hsum_one :
              (∑ m : Fin d → F,
                (dualDiagQuadric a).indicator (fun m ↦ χ (-(m ⬝ᵥ (x - x)))) m).re =
              ((dualDiagQuadric a).ncard : ℝ) := by
            have h1 : (∑ m : Fin d → F,
                (dualDiagQuadric a).indicator (fun m ↦ χ (-(m ⬝ᵥ (x - x)))) m) =
                (((dualDiagQuadric a).ncard : ℝ) : ℂ) := by
              have h0 : ∀ m : Fin d → F, χ (-(m ⬝ᵥ (x - x))) = 1 := fun m ↦ by simp
              simp_rw [h0]
              have hreal := sum_indicator_const_one (dualDiagQuadric a)
              have hcast : (∑ m : Fin d → F, (dualDiagQuadric a).indicator (fun _ ↦ (1 : ℂ)) m) =
                  ((∑ m : Fin d → F,
                    (dualDiagQuadric a).indicator (fun _ ↦ (1 : ℝ)) m : ℝ) : ℂ) := by
                push_cast
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                by_cases hm : m ∈ dualDiagQuadric a <;> simp [hm]
              rw [hcast, hreal]
            rw [h1, Complex.ofReal_re]
          rw [hsum_one, ite_eq_left_iff.2 fun h ↦ absurd rfl h]
          have hind_sq : E.indicator (fun _ ↦ (1 : ℝ)) x * E.indicator (fun _ ↦ (1 : ℝ)) x =
              E.indicator (fun _ ↦ (1 : ℝ)) x := by
            by_cases hx : x ∈ E <;> simp [hx]
          have hnonneg2 : 0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) x * E.indicator (fun _ ↦ (1 : ℝ)) x *
              (4 * q ^ ((d : ℝ) / 2)) := mul_nonneg hind_nonneg (by positivity)
          calc E.indicator (fun _ ↦ (1 : ℝ)) x * E.indicator (fun _ ↦ (1 : ℝ)) x *
                ((dualDiagQuadric a).ncard : ℝ)
              = E.indicator (fun _ ↦ (1 : ℝ)) x * ((dualDiagQuadric a).ncard : ℝ) := by
                rw [hind_sq]
            _ ≤ E.indicator (fun _ ↦ (1 : ℝ)) x * (2 * q ^ ((d : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_left hcard_dual hind_x
            _ ≤ E.indicator (fun _ ↦ (1 : ℝ)) x * (2 * q ^ ((d : ℝ) - 1)) +
                E.indicator (fun _ ↦ (1 : ℝ)) x * E.indicator (fun _ ↦ (1 : ℝ)) x *
                  (4 * q ^ ((d : ℝ) / 2)) := le_add_of_nonneg_right hnonneg2
        · simp only [hxy, ↓reduceIte, zero_add]
          have hne0 : -(x - y) ≠ 0 := neg_ne_zero.2 (sub_ne_zero.2 hxy)
          have hko : (∑ m : Fin d → F,
              (dualDiagQuadric a).indicator (fun m ↦ χ (-(m ⬝ᵥ (x - y)))) m).re ≤
              4 * q ^ ((d : ℝ) / 2) := by
            refine (Complex.re_le_norm _).trans ?_
            have hconv : (∑ m : Fin d → F,
                (dualDiagQuadric a).indicator (fun m ↦ χ (-(m ⬝ᵥ (x - y)))) m) =
                ∑ m : Fin d → F,
                  (diagQuadric (fun i ↦ (a i)⁻¹)).indicator (fun m ↦ χ ((-(x - y)) ⬝ᵥ m)) m := by
              rw [hdual_eq]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              by_cases hm : m ∈ diagQuadric (fun i ↦ (a i)⁻¹)
              · simp only [Set.indicator_of_mem hm]
                congr 1
                rw [dotProduct_comm m (x - y), neg_dotProduct]
              · simp [hm]
            rw [hconv]
            exact norm_sum_diagQuadric_addChar_le hF hχ hd hd4 ha_inv hne0
          exact mul_le_mul_of_nonneg_left hko hind_nonneg
      calc (∑ x : Fin d → F, ∑ y : Fin d → F,
            (E.indicator (fun _ ↦ (1 : ℝ)) x) * (E.indicator (fun _ ↦ (1 : ℝ)) y) *
              (∑ m : Fin d → F,
                (dualDiagQuadric a).indicator (fun m ↦ χ (-(m ⬝ᵥ (x - y)))) m)).re
          = ∑ x : Fin d → F, ∑ y : Fin d → F,
              (E.indicator (fun _ ↦ (1 : ℝ)) x) * (E.indicator (fun _ ↦ (1 : ℝ)) y) *
                (∑ m : Fin d → F,
                  (dualDiagQuadric a).indicator (fun m ↦ χ (-(m ⬝ᵥ (x - y)))) m).re := by
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp [hx, hy]
        _ ≤ ∑ x : Fin d → F, ∑ y : Fin d → F,
              ((if x = y then (E.indicator (fun _ ↦ (1 : ℝ)) x) * (2 * q ^ ((d : ℝ) - 1)) else 0) +
              (E.indicator (fun _ ↦ (1 : ℝ)) x) * (E.indicator (fun _ ↦ (1 : ℝ)) y) *
                (4 * q ^ ((d : ℝ) / 2))) :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hbound_xy x y
        _ = (∑ x : Fin d → F, E.indicator (fun _ ↦ (1 : ℝ)) x * (2 * q ^ ((d : ℝ) - 1))) +
              (∑ x : Fin d → F, E.indicator (fun _ ↦ (1 : ℝ)) x) *
                (∑ y : Fin d → F, E.indicator (fun _ ↦ (1 : ℝ)) y) * (4 * q ^ ((d : ℝ) / 2)) := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp
            · rw [Finset.sum_mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_mul]
        _ = 2 * q ^ ((d : ℝ) - 1) * (E.ncard : ℝ) + 4 * q ^ ((d : ℝ) / 2) * (E.ncard : ℝ) ^ 2 := by
            rw [← Finset.sum_mul, sum_indicator_const_one]
            ring
    have hexp_q1 : -((d : ℝ) - 2) + -(2 * (d : ℝ)) + ((d : ℝ) - 1) = -(2 * (d : ℝ) - 1) := by ring
    have hexp_q2 : -((d : ℝ) - 2) + -(2 * (d : ℝ)) + (d : ℝ) / 2 = -((5 * (d : ℝ) - 4) / 2) := by
      ring
    calc I
        ≤ 4 * q ^ (-((d : ℝ) - 2)) * (q ^ (-(2 * (d : ℝ))) *
            (2 * q ^ ((d : ℝ) - 1) * (E.ncard : ℝ) +
              4 * q ^ ((d : ℝ) / 2) * (E.ncard : ℝ) ^ 2)) :=
          hI_le_dual.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdiag_pair (by positivity)) (by positivity))
      _ = 8 * ((q ^ (-((d : ℝ) - 2)) * q ^ (-(2 * (d : ℝ)))) * q ^ ((d : ℝ) - 1)) *
            (E.ncard : ℝ) +
          16 * ((q ^ (-((d : ℝ) - 2)) * q ^ (-(2 * (d : ℝ)))) * q ^ ((d : ℝ) / 2)) *
            (E.ncard : ℝ) ^ 2 := by ring
      _ = 8 * q ^ (-(2 * (d : ℝ) - 1)) * (E.ncard : ℝ) +
            16 * q ^ (-((5 * (d : ℝ) - 4) / 2)) * (E.ncard : ℝ) ^ 2 := by
          have hqA : (q ^ (-((d : ℝ) - 2)) * q ^ (-(2 * (d : ℝ)))) * q ^ ((d : ℝ) - 1) =
              q ^ (-(2 * (d : ℝ) - 1)) := by
            rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, hexp_q1]
          have hqB : (q ^ (-((d : ℝ) - 2)) * q ^ (-(2 * (d : ℝ)))) * q ^ ((d : ℝ) / 2) =
              q ^ (-((5 * (d : ℝ) - 4) / 2)) := by
            rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, hexp_q2]
          rw [hqA, hqB]
      _ ≤ 16 * (q ^ (-(2 * (d : ℝ) - 1)) * (E.ncard : ℝ) +
            q ^ (-((5 * (d : ℝ) - 4) / 2)) * (E.ncard : ℝ) ^ 2) := by
          have h8 : (0 : ℝ) ≤ 8 * q ^ (-(2 * (d : ℝ) - 1)) * (E.ncard : ℝ) := by positivity
          linarith
  have hsq_le :
      MeasureTheory.lpNorm (normConv e1 (freqFourier χ (bochnerRieszKernel χ (diagQuadric a))))
        2 (normCountMeasure F d) ^ 2 ≤
      (4 * (min (q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ))
        (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
          q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) +
        q ^ (-(d : ℝ)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ))) ^ 2 := by
    have hE_half : ((E.ncard : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (E.ncard : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have hI_min_sq : I ≤ 16 * (min (q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ))
        (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
          q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ))) ^ 2 := by
      have h1 : I ≤ 16 * (q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        have hpow1 : (q ^ (-((d : ℝ) - 1))) ^ 2 = q ^ (-(2 * (d : ℝ) - 2)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]
          congr 1; ring
        rw [mul_pow, hpow1, hE_half]
        calc I ≤ 4 * q ^ (-(2 * (d : ℝ) - 2)) * (E.ncard : ℝ) := hI_bound1
          _ ≤ 16 * (q ^ (-(2 * (d : ℝ) - 2)) * (E.ncard : ℝ)) := by
              have : (0 : ℝ) ≤ q ^ (-(2 * (d : ℝ) - 2)) * (E.ncard : ℝ) := by positivity
              linarith
      have h2 : I ≤ 16 * (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
          q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) ^ 2 := by
        have hpow1 : (q ^ (-((2 * (d : ℝ) - 1) / 2))) ^ 2 = q ^ (-(2 * (d : ℝ) - 1)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]
          congr 1; ring
        have hpow2 : (q ^ (-((5 * (d : ℝ) - 4) / 4))) ^ 2 = q ^ (-((5 * (d : ℝ) - 4) / 2)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]
          congr 1; ring
        have hcross : (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
            q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) ^ 2 ≥
            q ^ (-(2 * (d : ℝ) - 1)) * (E.ncard : ℝ) +
              q ^ (-((5 * (d : ℝ) - 4) / 2)) * (E.ncard : ℝ) ^ 2 := by
          rw [add_sq, mul_pow, mul_pow, hpow1, hpow2, hE_half]
          have h0 : 0 ≤ 2 * (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)) *
              (q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) := by positivity
          linarith
        calc I ≤ 16 * (q ^ (-(2 * (d : ℝ) - 1)) * (E.ncard : ℝ) +
              q ^ (-((5 * (d : ℝ) - 4) / 2)) * (E.ncard : ℝ) ^ 2) := hI_bound2
          _ ≤ 16 * (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
              q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) ^ 2 := by gcongr
      by_cases hle : q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) ≤
          q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
            q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)
      · rw [min_eq_left hle]
        exact h1
      · rw [min_eq_right (le_of_not_ge hle)]
        exact h2
    have hII_sq : II ≤ 16 * (q ^ (-(d : ℝ)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      have hpow_d : (q ^ (-(d : ℝ))) ^ 2 = q ^ (-(2 * (d : ℝ))) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]
        congr 1; ring
      rw [mul_pow, hpow_d, hE_half]
      have : 0 ≤ q ^ (-(2 * (d : ℝ))) * (E.ncard : ℝ) := by positivity
      linarith [hII_bound]
    have hmin_nonneg : 0 ≤ min (q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ))
        (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
          q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) :=
      le_min (by positivity) (by positivity)
    have hcross_nonneg : 0 ≤ 32 * min (q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ))
        (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
          q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) *
        (q ^ (-(d : ℝ)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)) := by positivity
    calc MeasureTheory.lpNorm (normConv e1 (freqFourier χ (bochnerRieszKernel χ (diagQuadric a))))
          2 (normCountMeasure F d) ^ 2
        ≤ I + II := hl2_split
      _ ≤ 16 * (min (q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ))
            (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
              q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ))) ^ 2 +
            16 * (q ^ (-(d : ℝ)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := add_le_add hI_min_sq hII_sq
      _ ≤ (4 * (min (q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ))
            (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
              q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) +
            q ^ (-(d : ℝ)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ))) ^ 2 := by
          linarith
  have hrhs_nonneg : 0 ≤ 4 * (min (q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ))
      (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
        q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) +
      q ^ (-(d : ℝ)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)) := by
    have : 0 ≤ min (q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ))
        (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
          q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) :=
      le_min (by positivity) (by positivity)
    positivity
  exact (sq_le_sq₀ MeasureTheory.lpNorm_nonneg hrhs_nonneg).1 hsq_le

/-- Piecewise `L^2` Bochner–Riesz estimate. -/
theorem lpNorm_indicator_bochnerRiesz_two_piecewise_le {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {χ : AddChar F ℂ} (hχ : χ ≠ 1) {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d)
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0) (E : Set (Fin d → F)) :
    MeasureTheory.lpNorm
        (normConv (E.indicator (1 : (Fin d → F) → ℂ))
          (freqFourier χ (bochnerRieszKernel χ (diagQuadric a))))
        2 (normCountMeasure F d) ≤
      if (E.ncard : ℝ) ≤ (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) then
        12 * (Fintype.card F : ℝ) ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)
      else if (E.ncard : ℝ) ≤ (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) then
        12 * (Fintype.card F : ℝ) ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)
      else
        8 * (Fintype.card F : ℝ) ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) := by
  let q : ℝ := Fintype.card F
  have hq_pos : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have hq1 : 1 ≤ q := Nat.one_le_cast.2 Fintype.card_pos
  have htwo := lpNorm_indicator_bochnerRiesz_two_le hF hχ hd hd4 ha E
  rcases eq_or_ne E.ncard 0 with hE0 | hE_ne0
  · split_ifs <;> simp only [hE0, Nat.cast_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      mul_zero, min_self, zero_add] at htwo ⊢
    · exact htwo
    · exact htwo
    · exact htwo
  have hE1 : (1 : ℝ) ≤ E.ncard := by
    have : 1 ≤ E.ncard := Nat.pos_of_ne_zero hE_ne0
    exact_mod_cast this
  have hE_pos : (0 : ℝ) < E.ncard := by linarith
  have hq_tail_le_A : q ^ (-(d : ℝ)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) ≤
      q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) := by
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
      (by positivity)
  have hq_tail_le_C : q ^ (-(d : ℝ)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) ≤
      q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) := by
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
      (by positivity)
  split_ifs with h1 h2
  · have hB_le_A : q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ) ≤
        q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) := by
      have hE_half :
          (E.ncard : ℝ) = (E.ncard : ℝ) ^ (1 / 2 : ℝ) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hE_pos]
        norm_num
      have hE_half_le : (E.ncard : ℝ) ^ (1 / 2 : ℝ) ≤ q ^ (((d : ℝ) - 2) / 4) := by
        calc (E.ncard : ℝ) ^ (1 / 2 : ℝ)
            ≤ (q ^ (((d : ℝ) - 2) / 2)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          _ = q ^ (((d : ℝ) - 2) / 4) := by
              rw [← Real.rpow_mul hq_pos.le]
              congr 1; ring
      conv_lhs => rw [hE_half]
      calc q ^ (-((5 * (d : ℝ) - 4) / 4)) *
              ((E.ncard : ℝ) ^ (1 / 2 : ℝ) * (E.ncard : ℝ) ^ (1 / 2 : ℝ))
          ≤ q ^ (-((5 * (d : ℝ) - 4) / 4)) *
              (q ^ (((d : ℝ) - 2) / 4) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)) := by
            gcongr
        _ = (q ^ (-((5 * (d : ℝ) - 4) / 4)) * q ^ (((d : ℝ) - 2) / 4)) *
              (E.ncard : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ = q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hq_pos]
            congr 2
            ring
    refine htwo.trans ?_
    have hmin : min (q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ))
        (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
          q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) ≤
        2 * (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)) := by
      refine (min_le_right _ _).trans ?_
      linarith
    linarith
  · have hA_le_B : q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) ≤
        q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ) := by
      have hE_gt : q ^ (((d : ℝ) - 2) / 2) ≤ (E.ncard : ℝ) := le_of_not_ge h1
      have hE_half_ge : q ^ (((d : ℝ) - 2) / 4) ≤ (E.ncard : ℝ) ^ (1 / 2 : ℝ) := by
        calc q ^ (((d : ℝ) - 2) / 4)
            = (q ^ (((d : ℝ) - 2) / 2)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul hq_pos.le]
              congr 1; ring
          _ ≤ (E.ncard : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hE_gt (by norm_num)
      have hE_half :
          (E.ncard : ℝ) = (E.ncard : ℝ) ^ (1 / 2 : ℝ) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hE_pos]
        norm_num
      conv_rhs => rw [hE_half]
      calc q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)
          = (q ^ (-((5 * (d : ℝ) - 4) / 4)) * q ^ (((d : ℝ) - 2) / 4)) *
              (E.ncard : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hq_pos]
            congr 2
            ring
        _ ≤ q ^ (-((5 * (d : ℝ) - 4) / 4)) *
              ((E.ncard : ℝ) ^ (1 / 2 : ℝ) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [mul_assoc]
            gcongr
    have htail_le_B : q ^ (-(d : ℝ)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) ≤
        q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ) :=
      hq_tail_le_A.trans hA_le_B
    refine htwo.trans ?_
    have hmin : min (q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ))
        (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
          q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) ≤
        2 * (q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) := by
      refine (min_le_right _ _).trans ?_
      linarith
    linarith
  · refine htwo.trans ?_
    have hmin : min (q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ))
        (q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) +
          q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) ≤
        q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) := min_le_left _ _
    linarith

private theorem rpow_mul_rpow_eq_zero_or_add {x : ℝ} (hx : 0 ≤ x) {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a + b ≠ 0) : x ^ a * x ^ b = x ^ (a + b) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow ha, Real.zero_rpow hb, Real.zero_rpow hab]
  · exact (Real.rpow_add hx_pos a b).symm

/-- Interpolated `L^{(d-1)/2}` Bochner–Riesz estimate for indicators in even dimension `d ≥ 6`
(Lemma 2.4 `\label{six}`). -/
theorem lpNorm_indicator_bochnerRiesz_half_sub_one_le {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {χ : AddChar F ℂ} (hχ : χ ≠ 1) {d : ℕ} (hd : Even d) (hd6 : 6 ≤ d)
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0) (E : Set (Fin d → F)) :
    MeasureTheory.lpNorm
        (normConv (E.indicator (1 : (Fin d → F) → ℂ))
          (freqFourier χ (bochnerRieszKernel χ (diagQuadric a))))
        (ENNReal.ofReal (((d : ℝ) - 1) / 2)) (normCountMeasure F d) ≤
      if (E.ncard : ℝ) ≤ (Fintype.card F : ℝ) ^ (((d : ℝ) - 2) / 2) then
        12 * (Fintype.card F : ℝ) ^ ((-(d : ℝ) ^ 2 + 2 * d - 3) / (d - 1)) *
          (E.ncard : ℝ) ^ (((d : ℝ) - 3) / (d - 1))
      else if (E.ncard : ℝ) ≤ (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) then
        12 * (Fintype.card F : ℝ) ^ ((-(d : ℝ) ^ 2 + d - 1) / (d - 1)) * (E.ncard : ℝ)
      else
        8 * (Fintype.card F : ℝ) ^ (-(d : ℝ) + 1) *
          (E.ncard : ℝ) ^ (((d : ℝ) - 3) / (d - 1)) := by
  let q : ℝ := Fintype.card F
  have hq_pos : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have hd4 : 4 ≤ d := le_trans (by decide : 4 ≤ 6) hd6
  have hd_real : (6 : ℝ) ≤ d := by exact_mod_cast hd6
  have hd1 : 0 < (d : ℝ) - 1 := by linarith
  have hs : (2 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by linarith
  let g := normConv (E.indicator (1 : (Fin d → F) → ℂ))
    (freqFourier χ (bochnerRieszKernel χ (diagQuadric a)))
  have hlog := lpNorm_normCountMeasure_le_l2_rpow_mul_top_rpow g hs
  have h2s : 2 / (((d : ℝ) - 1) / 2) = 4 / ((d : ℝ) - 1) := by
    field_simp
    ring
  have h12s : 1 - 4 / ((d : ℝ) - 1) = ((d : ℝ) - 5) / ((d : ℝ) - 1) := by
    field_simp
    ring
  rw [h2s, h12s] at hlog
  have htop := lpNorm_indicator_bochnerRiesz_top_le hF hχ hd hd4 ha E
  have htwo := lpNorm_indicator_bochnerRiesz_two_piecewise_le hF hχ hd hd4 ha E
  have h04 : 0 ≤ 4 / ((d : ℝ) - 1) := by positivity
  have h0d5 : 0 ≤ ((d : ℝ) - 5) / ((d : ℝ) - 1) := by
    have : 0 ≤ (d : ℝ) - 5 := by linarith
    positivity
  have h4_pos : 0 < 4 / ((d : ℝ) - 1) := by positivity
  have hd5_pos : 0 < ((d : ℝ) - 5) / ((d : ℝ) - 1) := by
    have : 0 < (d : ℝ) - 5 := by linarith
    positivity
  have hc12 : (12 : ℝ) ^ (4 / ((d : ℝ) - 1)) * (4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) ≤ 12 := by
    calc (12 : ℝ) ^ (4 / ((d : ℝ) - 1)) * (4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1))
        ≤ (12 : ℝ) ^ (4 / ((d : ℝ) - 1)) * (12 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) := by
          gcongr; norm_num
      _ = (12 : ℝ) ^ (4 / ((d : ℝ) - 1) + ((d : ℝ) - 5) / ((d : ℝ) - 1)) := by
          rw [← Real.rpow_add (by norm_num)]
      _ = 12 := by
          have hexp : 4 / ((d : ℝ) - 1) + ((d : ℝ) - 5) / ((d : ℝ) - 1) = 1 := by
            field_simp
            ring
          rw [hexp, Real.rpow_one]
  have hc8 : (8 : ℝ) ^ (4 / ((d : ℝ) - 1)) * (4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) ≤ 8 := by
    calc (8 : ℝ) ^ (4 / ((d : ℝ) - 1)) * (4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1))
        ≤ (8 : ℝ) ^ (4 / ((d : ℝ) - 1)) * (8 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) := by
          gcongr; norm_num
      _ = (8 : ℝ) ^ (4 / ((d : ℝ) - 1) + ((d : ℝ) - 5) / ((d : ℝ) - 1)) := by
          rw [← Real.rpow_add (by norm_num)]
      _ = 8 := by
          have hexp : 4 / ((d : ℝ) - 1) + ((d : ℝ) - 5) / ((d : ℝ) - 1) = 1 := by
            field_simp
            ring
          rw [hexp, Real.rpow_one]
  have hq_top_eq : (q ^ (-(d - 1 : ℝ))) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) =
      q ^ ((-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1))) := by
    rw [← Real.rpow_mul hq_pos.le]
    congr 1
    ring
  have hE_nonneg : (0 : ℝ) ≤ E.ncard := Nat.cast_nonneg _
  split_ifs with h1 h2
  · simp only [h1, ↓reduceIte] at htwo
    have hlog2 :
        MeasureTheory.lpNorm g (ENNReal.ofReal (((d : ℝ) - 1) / 2)) (normCountMeasure F d) ≤
        (12 * q ^ (-((2 * (d : ℝ) - 1) / 2)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)) ^
            (4 / ((d : ℝ) - 1)) *
          (4 * q ^ (-(d - 1 : ℝ)) * (E.ncard : ℝ)) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) :=
      hlog.trans (mul_le_mul (Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg htwo h04)
        (Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg htop h0d5)
        (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _))
          (Real.rpow_nonneg hE_nonneg _)) _))
    refine hlog2.trans ?_
    rw [Real.mul_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _))
        (Real.rpow_nonneg hE_nonneg _),
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _),
      Real.mul_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _)) hE_nonneg,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hE_nonneg, hq_top_eq]
    have hE_comb :
        (E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (4 / ((d : ℝ) - 1))) *
          (E.ncard : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) =
        (E.ncard : ℝ) ^ (((d : ℝ) - 3) / (d - 1)) := by
      have hexp : (1 / 2 : ℝ) * (4 / ((d : ℝ) - 1)) + ((d : ℝ) - 5) / ((d : ℝ) - 1) =
          ((d : ℝ) - 3) / (d - 1) := by field_simp; ring
      rw [← hexp]
      exact rpow_mul_rpow_eq_zero_or_add hE_nonneg (by positivity) hd5_pos.ne' (by positivity)
    have hq_exp : -((2 * (d : ℝ) - 1) / 2) * (4 / ((d : ℝ) - 1)) +
        (-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1)) =
        (-(d : ℝ) ^ 2 + 2 * d - 3) / (d - 1) := by field_simp; ring
    have hq_comb :
        q ^ (-((2 * (d : ℝ) - 1) / 2) * (4 / ((d : ℝ) - 1))) *
          q ^ ((-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1))) =
        q ^ ((-(d : ℝ) ^ 2 + 2 * d - 3) / (d - 1)) := by
      rw [← Real.rpow_add hq_pos, hq_exp]
    have hcomb :
        ((12 : ℝ) ^ (4 / ((d : ℝ) - 1)) * q ^ (-((2 * (d : ℝ) - 1) / 2) * (4 / ((d : ℝ) - 1))) *
            (E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (4 / ((d : ℝ) - 1)))) *
          ((4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) *
            q ^ ((-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1))) *
            (E.ncard : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1))) =
        ((12 : ℝ) ^ (4 / ((d : ℝ) - 1)) * (4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1))) *
          q ^ ((-(d : ℝ) ^ 2 + 2 * d - 3) / (d - 1)) *
          (E.ncard : ℝ) ^ (((d : ℝ) - 3) / (d - 1)) := by
      calc ((12 : ℝ) ^ (4 / ((d : ℝ) - 1)) *
              q ^ (-((2 * (d : ℝ) - 1) / 2) * (4 / ((d : ℝ) - 1))) *
              (E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (4 / ((d : ℝ) - 1)))) *
            ((4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) *
              q ^ ((-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1))) *
              (E.ncard : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)))
          = ((12 : ℝ) ^ (4 / ((d : ℝ) - 1)) * (4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1))) *
              (q ^ (-((2 * (d : ℝ) - 1) / 2) * (4 / ((d : ℝ) - 1))) *
                q ^ ((-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1)))) *
              ((E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (4 / ((d : ℝ) - 1))) *
                (E.ncard : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1))) := by ring
        _ = _ := by rw [hq_comb, hE_comb]
    rw [hcomb]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc12 (Real.rpow_nonneg hq_pos.le _))
      (Real.rpow_nonneg hE_nonneg _)
  · simp only [h1, h2, ↓reduceIte] at htwo
    have hlog2 :
        MeasureTheory.lpNorm g (ENNReal.ofReal (((d : ℝ) - 1) / 2)) (normCountMeasure F d) ≤
        (12 * q ^ (-((5 * (d : ℝ) - 4) / 4)) * (E.ncard : ℝ)) ^ (4 / ((d : ℝ) - 1)) *
          (4 * q ^ (-(d - 1 : ℝ)) * (E.ncard : ℝ)) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) :=
      hlog.trans (mul_le_mul (Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg htwo h04)
        (Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg htop h0d5)
        (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _))
          hE_nonneg) _))
    refine hlog2.trans ?_
    rw [Real.mul_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _)) hE_nonneg,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _),
      Real.mul_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _)) hE_nonneg,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hq_pos.le, hq_top_eq]
    have hE_comb : (E.ncard : ℝ) ^ (4 / ((d : ℝ) - 1)) *
        (E.ncard : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) = (E.ncard : ℝ) := by
      have hexp : 4 / ((d : ℝ) - 1) + ((d : ℝ) - 5) / ((d : ℝ) - 1) = 1 := by field_simp; ring
      rw [rpow_mul_rpow_eq_zero_or_add hE_nonneg h4_pos.ne' hd5_pos.ne' (by linarith), hexp,
        Real.rpow_one]
    have hq_exp : -((5 * (d : ℝ) - 4) / 4) * (4 / ((d : ℝ) - 1)) +
        (-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1)) =
        (-(d : ℝ) ^ 2 + d - 1) / (d - 1) := by field_simp; ring
    have hq_comb :
        q ^ (-((5 * (d : ℝ) - 4) / 4) * (4 / ((d : ℝ) - 1))) *
          q ^ ((-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1))) =
        q ^ ((-(d : ℝ) ^ 2 + d - 1) / (d - 1)) := by
      rw [← Real.rpow_add hq_pos, hq_exp]
    have hcomb :
        ((12 : ℝ) ^ (4 / ((d : ℝ) - 1)) * q ^ (-((5 * (d : ℝ) - 4) / 4) * (4 / ((d : ℝ) - 1))) *
            (E.ncard : ℝ) ^ (4 / ((d : ℝ) - 1))) *
          ((4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) *
            q ^ ((-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1))) *
            (E.ncard : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1))) =
        ((12 : ℝ) ^ (4 / ((d : ℝ) - 1)) * (4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1))) *
          q ^ ((-(d : ℝ) ^ 2 + d - 1) / (d - 1)) * (E.ncard : ℝ) := by
      calc ((12 : ℝ) ^ (4 / ((d : ℝ) - 1)) *
              q ^ (-((5 * (d : ℝ) - 4) / 4) * (4 / ((d : ℝ) - 1))) *
              (E.ncard : ℝ) ^ (4 / ((d : ℝ) - 1))) *
            ((4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) *
              q ^ ((-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1))) *
              (E.ncard : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)))
          = ((12 : ℝ) ^ (4 / ((d : ℝ) - 1)) * (4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1))) *
              (q ^ (-((5 * (d : ℝ) - 4) / 4) * (4 / ((d : ℝ) - 1))) *
                q ^ ((-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1)))) *
              ((E.ncard : ℝ) ^ (4 / ((d : ℝ) - 1)) *
                (E.ncard : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1))) := by ring
        _ = _ := by rw [hq_comb, hE_comb]
    rw [hcomb]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc12 (Real.rpow_nonneg hq_pos.le _)) hE_nonneg
  · simp only [h1, h2, ↓reduceIte] at htwo
    have hlog2 :
        MeasureTheory.lpNorm g (ENNReal.ofReal (((d : ℝ) - 1) / 2)) (normCountMeasure F d) ≤
        (8 * q ^ (-((d : ℝ) - 1)) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)) ^ (4 / ((d : ℝ) - 1)) *
          (4 * q ^ (-(d - 1 : ℝ)) * (E.ncard : ℝ)) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) :=
      hlog.trans (mul_le_mul (Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg htwo h04)
        (Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg htop h0d5)
        (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _))
          (Real.rpow_nonneg hE_nonneg _)) _))
    refine hlog2.trans ?_
    rw [Real.mul_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _))
        (Real.rpow_nonneg hE_nonneg _),
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _),
      Real.mul_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _)) hE_nonneg,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hE_nonneg, hq_top_eq]
    have hE_comb :
        (E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (4 / ((d : ℝ) - 1))) *
          (E.ncard : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) =
        (E.ncard : ℝ) ^ (((d : ℝ) - 3) / (d - 1)) := by
      have hexp : (1 / 2 : ℝ) * (4 / ((d : ℝ) - 1)) + ((d : ℝ) - 5) / ((d : ℝ) - 1) =
          ((d : ℝ) - 3) / (d - 1) := by field_simp; ring
      rw [← hexp]
      exact rpow_mul_rpow_eq_zero_or_add hE_nonneg (by positivity) hd5_pos.ne' (by positivity)
    have hq_exp : -((d : ℝ) - 1) * (4 / ((d : ℝ) - 1)) +
        (-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1)) = -(d : ℝ) + 1 := by field_simp; ring
    have hq_comb :
        q ^ (-((d : ℝ) - 1) * (4 / ((d : ℝ) - 1))) *
          q ^ ((-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1))) =
        q ^ (-(d : ℝ) + 1) := by
      rw [← Real.rpow_add hq_pos, hq_exp]
    have hcomb :
        ((8 : ℝ) ^ (4 / ((d : ℝ) - 1)) * q ^ (-((d : ℝ) - 1) * (4 / ((d : ℝ) - 1))) *
            (E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (4 / ((d : ℝ) - 1)))) *
          ((4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) *
            q ^ ((-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1))) *
            (E.ncard : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1))) =
        ((8 : ℝ) ^ (4 / ((d : ℝ) - 1)) * (4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1))) *
          q ^ (-(d : ℝ) + 1) * (E.ncard : ℝ) ^ (((d : ℝ) - 3) / (d - 1)) := by
      calc ((8 : ℝ) ^ (4 / ((d : ℝ) - 1)) *
              q ^ (-((d : ℝ) - 1) * (4 / ((d : ℝ) - 1))) *
              (E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (4 / ((d : ℝ) - 1)))) *
            ((4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)) *
              q ^ ((-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1))) *
              (E.ncard : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1)))
          = ((8 : ℝ) ^ (4 / ((d : ℝ) - 1)) * (4 : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1))) *
              (q ^ (-((d : ℝ) - 1) * (4 / ((d : ℝ) - 1))) *
                q ^ ((-(d : ℝ) + 1) * (((d : ℝ) - 5) / ((d : ℝ) - 1)))) *
              ((E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (4 / ((d : ℝ) - 1))) *
                (E.ncard : ℝ) ^ (((d : ℝ) - 5) / ((d : ℝ) - 1))) := by ring
        _ = _ := by rw [hq_comb, hE_comb]
    rw [hcomb]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc8 (Real.rpow_nonneg hq_pos.le _))
      (Real.rpow_nonneg hE_nonneg _)

/-- Interpolated `L^6` Bochner–Riesz estimate for indicators in dimension `d = 4`
(Lemma 2.4 `\label{four}` / `\label{6sam}`). -/
theorem lpNorm_indicator_bochnerRiesz_six_dim4_le {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {χ : AddChar F ℂ} (hχ : χ ≠ 1) {a : Fin 4 → F}
    (ha : ∀ i, a i ≠ 0) (E : Set (Fin 4 → F)) :
    MeasureTheory.lpNorm
        (normConv (E.indicator (1 : (Fin 4 → F) → ℂ))
          (freqFourier χ (bochnerRieszKernel χ (diagQuadric a))))
        6 (normCountMeasure F 4) ≤
      if (E.ncard : ℝ) ≤ (Fintype.card F : ℝ) then
        12 * (Fintype.card F : ℝ) ^ (-19 / 6 : ℝ) * (E.ncard : ℝ) ^ (5 / 6 : ℝ)
      else if (E.ncard : ℝ) ≤ (Fintype.card F : ℝ) ^ (2 : ℝ) then
        12 * (Fintype.card F : ℝ) ^ (-10 / 3 : ℝ) * (E.ncard : ℝ)
      else
        8 * (Fintype.card F : ℝ) ^ (-3 : ℝ) * (E.ncard : ℝ) ^ (5 / 6 : ℝ) := by
  let q : ℝ := Fintype.card F
  have hq_pos : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  let g := normConv (E.indicator (1 : (Fin 4 → F) → ℂ))
    (freqFourier χ (bochnerRieszKernel χ (diagQuadric a)))
  have hlog : MeasureTheory.lpNorm g 6 (normCountMeasure F 4) ≤
      MeasureTheory.lpNorm g 2 (normCountMeasure F 4) ^ (1 / 3 : ℝ) *
        MeasureTheory.lpNorm g ⊤ (normCountMeasure F 4) ^ (2 / 3 : ℝ) := by
    have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
    have h := lpNorm_normCountMeasure_le_l2_rpow_mul_top_rpow g (s := 6) (by norm_num)
    rw [← h6] at h
    norm_num at h
    exact h
  have hd4 : Even (4 : ℕ) := by decide
  have htop_raw := lpNorm_indicator_bochnerRiesz_top_le hF hχ hd4 le_rfl ha E
  have htop : MeasureTheory.lpNorm g ⊤ (normCountMeasure F 4) ≤
      4 * q ^ (-3 : ℝ) * (E.ncard : ℝ) := by
    refine htop_raw.trans_eq ?_
    have hexp : -(((4 : ℕ) : ℝ) - 1) = -3 := by norm_num
    rw [hexp]
  have htwo := lpNorm_indicator_bochnerRiesz_two_piecewise_le hF hχ hd4 le_rfl ha E
  have hthr1_exp : (Fintype.card F : ℝ) ^ ((((4 : ℕ) : ℝ) - 2) / 2) = q := by
    have hexp : (((4 : ℕ) : ℝ) - 2) / 2 = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  have hthr2_exp : (Fintype.card F : ℝ) ^ (((4 : ℕ) : ℝ) / 2) = q ^ (2 : ℝ) := by
    have hexp : (((4 : ℕ) : ℝ) / 2) = 2 := by norm_num
    rw [hexp]
  have hc12 : (12 : ℝ) ^ (1 / 3 : ℝ) * (4 : ℝ) ^ (2 / 3 : ℝ) ≤ 12 := by
    calc (12 : ℝ) ^ (1 / 3 : ℝ) * (4 : ℝ) ^ (2 / 3 : ℝ)
        ≤ (12 : ℝ) ^ (1 / 3 : ℝ) * (12 : ℝ) ^ (2 / 3 : ℝ) := by gcongr; norm_num
      _ = (12 : ℝ) ^ ((1 / 3 : ℝ) + 2 / 3) := by rw [← Real.rpow_add (by norm_num)]
      _ = 12 := by norm_num
  have hc8 : (8 : ℝ) ^ (1 / 3 : ℝ) * (4 : ℝ) ^ (2 / 3 : ℝ) ≤ 8 := by
    calc (8 : ℝ) ^ (1 / 3 : ℝ) * (4 : ℝ) ^ (2 / 3 : ℝ)
        ≤ (8 : ℝ) ^ (1 / 3 : ℝ) * (8 : ℝ) ^ (2 / 3 : ℝ) := by gcongr; norm_num
      _ = (8 : ℝ) ^ ((1 / 3 : ℝ) + 2 / 3) := by rw [← Real.rpow_add (by norm_num)]
      _ = 8 := by norm_num
  have hE_nonneg : (0 : ℝ) ≤ E.ncard := Nat.cast_nonneg _
  split_ifs with h1 h2
  · have htwo1 : MeasureTheory.lpNorm g 2 (normCountMeasure F 4) ≤
        12 * q ^ (-7 / 2 : ℝ) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) := by
      have h1' : (E.ncard : ℝ) ≤ (Fintype.card F : ℝ) ^ ((((4 : ℕ) : ℝ) - 2) / 2) := by
        rw [hthr1_exp]; exact h1
      rw [ite_eq_left_iff.2 fun h ↦ absurd h1' h] at htwo
      refine htwo.trans_eq ?_
      have hexp : -((2 * ((4 : ℕ) : ℝ) - 1) / 2) = -7 / 2 := by norm_num
      rw [hexp]
    have hlog2 : MeasureTheory.lpNorm g 6 (normCountMeasure F 4) ≤
        (12 * q ^ (-7 / 2 : ℝ) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 3 : ℝ) *
          (4 * q ^ (-3 : ℝ) * (E.ncard : ℝ)) ^ (2 / 3 : ℝ) :=
      hlog.trans (mul_le_mul (Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg htwo1 (by norm_num))
        (Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg htop (by norm_num))
        (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _))
          (Real.rpow_nonneg hE_nonneg _)) _))
    refine hlog2.trans ?_
    rw [Real.mul_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _))
        (Real.rpow_nonneg hE_nonneg _),
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _),
      Real.mul_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _)) hE_nonneg,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hE_nonneg]
    have hE_comb :
        (E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (1 / 3)) * (E.ncard : ℝ) ^ (2 / 3 : ℝ) =
        (E.ncard : ℝ) ^ (5 / 6 : ℝ) := by
      have hexp : (1 / 2 : ℝ) * (1 / 3) + 2 / 3 = 5 / 6 := by norm_num
      rw [← hexp]
      exact rpow_mul_rpow_eq_zero_or_add hE_nonneg (by norm_num) (by norm_num) (by norm_num)
    have hq_exp : (-7 / 2 : ℝ) * (1 / 3) + (-3 : ℝ) * (2 / 3) = -19 / 6 := by norm_num
    have hq_comb : q ^ ((-7 / 2 : ℝ) * (1 / 3)) * q ^ ((-3 : ℝ) * (2 / 3)) = q ^ (-19 / 6 : ℝ) := by
      rw [← Real.rpow_add hq_pos, hq_exp]
    have hcomb :
        ((12 : ℝ) ^ (1 / 3 : ℝ) * q ^ ((-7 / 2 : ℝ) * (1 / 3)) *
            (E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (1 / 3))) *
          ((4 : ℝ) ^ (2 / 3 : ℝ) * q ^ ((-3 : ℝ) * (2 / 3)) * (E.ncard : ℝ) ^ (2 / 3 : ℝ)) =
        ((12 : ℝ) ^ (1 / 3 : ℝ) * (4 : ℝ) ^ (2 / 3 : ℝ)) *
          q ^ (-19 / 6 : ℝ) * (E.ncard : ℝ) ^ (5 / 6 : ℝ) := by
      calc ((12 : ℝ) ^ (1 / 3 : ℝ) * q ^ ((-7 / 2 : ℝ) * (1 / 3)) *
              (E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (1 / 3))) *
            ((4 : ℝ) ^ (2 / 3 : ℝ) * q ^ ((-3 : ℝ) * (2 / 3)) * (E.ncard : ℝ) ^ (2 / 3 : ℝ))
          = ((12 : ℝ) ^ (1 / 3 : ℝ) * (4 : ℝ) ^ (2 / 3 : ℝ)) *
              (q ^ ((-7 / 2 : ℝ) * (1 / 3)) * q ^ ((-3 : ℝ) * (2 / 3))) *
              ((E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (1 / 3)) * (E.ncard : ℝ) ^ (2 / 3 : ℝ)) := by ring
        _ = _ := by rw [hq_comb, hE_comb]
    rw [hcomb]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc12 (Real.rpow_nonneg hq_pos.le _))
      (Real.rpow_nonneg hE_nonneg _)
  · have htwo2 : MeasureTheory.lpNorm g 2 (normCountMeasure F 4) ≤
        12 * q ^ (-4 : ℝ) * (E.ncard : ℝ) := by
      have h1' : ¬(E.ncard : ℝ) ≤ (Fintype.card F : ℝ) ^ ((((4 : ℕ) : ℝ) - 2) / 2) := by
        rw [hthr1_exp]; exact h1
      have h2' : (E.ncard : ℝ) ≤ (Fintype.card F : ℝ) ^ (((4 : ℕ) : ℝ) / 2) := by
        rw [hthr2_exp]; exact h2
      rw [ite_eq_right_iff.2 fun h ↦ absurd h h1',
        ite_eq_left_iff.2 fun h ↦ absurd h2' h] at htwo
      refine htwo.trans_eq ?_
      have hexp : -((5 * ((4 : ℕ) : ℝ) - 4) / 4) = -4 := by norm_num
      rw [hexp]
    have hlog2 : MeasureTheory.lpNorm g 6 (normCountMeasure F 4) ≤
        (12 * q ^ (-4 : ℝ) * (E.ncard : ℝ)) ^ (1 / 3 : ℝ) *
          (4 * q ^ (-3 : ℝ) * (E.ncard : ℝ)) ^ (2 / 3 : ℝ) :=
      hlog.trans (mul_le_mul (Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg htwo2 (by norm_num))
        (Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg htop (by norm_num))
        (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _))
          hE_nonneg) _))
    refine hlog2.trans ?_
    rw [Real.mul_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _)) hE_nonneg,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _),
      Real.mul_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _)) hE_nonneg,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le]
    have hE_comb : (E.ncard : ℝ) ^ (1 / 3 : ℝ) * (E.ncard : ℝ) ^ (2 / 3 : ℝ) = (E.ncard : ℝ) := by
      have hexp : (1 / 3 : ℝ) + 2 / 3 = 1 := by norm_num
      rw [rpow_mul_rpow_eq_zero_or_add hE_nonneg (by norm_num) (by norm_num) (by norm_num), hexp,
        Real.rpow_one]
    have hq_exp : (-4 : ℝ) * (1 / 3) + (-3 : ℝ) * (2 / 3) = -10 / 3 := by norm_num
    have hq_comb : q ^ ((-4 : ℝ) * (1 / 3)) * q ^ ((-3 : ℝ) * (2 / 3)) = q ^ (-10 / 3 : ℝ) := by
      rw [← Real.rpow_add hq_pos, hq_exp]
    have hcomb :
        ((12 : ℝ) ^ (1 / 3 : ℝ) * q ^ ((-4 : ℝ) * (1 / 3)) * (E.ncard : ℝ) ^ (1 / 3 : ℝ)) *
          ((4 : ℝ) ^ (2 / 3 : ℝ) * q ^ ((-3 : ℝ) * (2 / 3)) * (E.ncard : ℝ) ^ (2 / 3 : ℝ)) =
        ((12 : ℝ) ^ (1 / 3 : ℝ) * (4 : ℝ) ^ (2 / 3 : ℝ)) *
          q ^ (-10 / 3 : ℝ) * (E.ncard : ℝ) := by
      calc ((12 : ℝ) ^ (1 / 3 : ℝ) * q ^ ((-4 : ℝ) * (1 / 3)) * (E.ncard : ℝ) ^ (1 / 3 : ℝ)) *
            ((4 : ℝ) ^ (2 / 3 : ℝ) * q ^ ((-3 : ℝ) * (2 / 3)) * (E.ncard : ℝ) ^ (2 / 3 : ℝ))
          = ((12 : ℝ) ^ (1 / 3 : ℝ) * (4 : ℝ) ^ (2 / 3 : ℝ)) *
              (q ^ ((-4 : ℝ) * (1 / 3)) * q ^ ((-3 : ℝ) * (2 / 3))) *
              ((E.ncard : ℝ) ^ (1 / 3 : ℝ) * (E.ncard : ℝ) ^ (2 / 3 : ℝ)) := by ring
        _ = _ := by rw [hq_comb, hE_comb]
    rw [hcomb]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc12 (Real.rpow_nonneg hq_pos.le _)) hE_nonneg
  · have htwo3 : MeasureTheory.lpNorm g 2 (normCountMeasure F 4) ≤
        8 * q ^ (-3 : ℝ) * (E.ncard : ℝ) ^ (1 / 2 : ℝ) := by
      have h1' : ¬(E.ncard : ℝ) ≤ (Fintype.card F : ℝ) ^ ((((4 : ℕ) : ℝ) - 2) / 2) := by
        rw [hthr1_exp]; exact h1
      have h2' : ¬(E.ncard : ℝ) ≤ (Fintype.card F : ℝ) ^ (((4 : ℕ) : ℝ) / 2) := by
        rw [hthr2_exp]; exact h2
      rw [ite_eq_right_iff.2 fun h ↦ absurd h h1',
        ite_eq_right_iff.2 fun h ↦ absurd h h2'] at htwo
      refine htwo.trans_eq ?_
      have hexp : -(((4 : ℕ) : ℝ) - 1) = -3 := by norm_num
      rw [hexp]
    have hlog2 : MeasureTheory.lpNorm g 6 (normCountMeasure F 4) ≤
        (8 * q ^ (-3 : ℝ) * (E.ncard : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 3 : ℝ) *
          (4 * q ^ (-3 : ℝ) * (E.ncard : ℝ)) ^ (2 / 3 : ℝ) :=
      hlog.trans (mul_le_mul (Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg htwo3 (by norm_num))
        (Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg htop (by norm_num))
        (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _))
          (Real.rpow_nonneg hE_nonneg _)) _))
    refine hlog2.trans ?_
    rw [Real.mul_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _))
        (Real.rpow_nonneg hE_nonneg _),
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _),
      Real.mul_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _)) hE_nonneg,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hE_nonneg]
    have hE_comb :
        (E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (1 / 3)) * (E.ncard : ℝ) ^ (2 / 3 : ℝ) =
        (E.ncard : ℝ) ^ (5 / 6 : ℝ) := by
      have hexp : (1 / 2 : ℝ) * (1 / 3) + 2 / 3 = 5 / 6 := by norm_num
      rw [← hexp]
      exact rpow_mul_rpow_eq_zero_or_add hE_nonneg (by norm_num) (by norm_num) (by norm_num)
    have hq_exp : (-3 : ℝ) * (1 / 3) + (-3 : ℝ) * (2 / 3) = -3 := by norm_num
    have hq_comb : q ^ ((-3 : ℝ) * (1 / 3)) * q ^ ((-3 : ℝ) * (2 / 3)) = q ^ (-3 : ℝ) := by
      rw [← Real.rpow_add hq_pos, hq_exp]
    have hcomb :
        ((8 : ℝ) ^ (1 / 3 : ℝ) * q ^ ((-3 : ℝ) * (1 / 3)) *
            (E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (1 / 3))) *
          ((4 : ℝ) ^ (2 / 3 : ℝ) * q ^ ((-3 : ℝ) * (2 / 3)) * (E.ncard : ℝ) ^ (2 / 3 : ℝ)) =
        ((8 : ℝ) ^ (1 / 3 : ℝ) * (4 : ℝ) ^ (2 / 3 : ℝ)) *
          q ^ (-3 : ℝ) * (E.ncard : ℝ) ^ (5 / 6 : ℝ) := by
      calc ((8 : ℝ) ^ (1 / 3 : ℝ) * q ^ ((-3 : ℝ) * (1 / 3)) *
              (E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (1 / 3))) *
            ((4 : ℝ) ^ (2 / 3 : ℝ) * q ^ ((-3 : ℝ) * (2 / 3)) * (E.ncard : ℝ) ^ (2 / 3 : ℝ))
          = ((8 : ℝ) ^ (1 / 3 : ℝ) * (4 : ℝ) ^ (2 / 3 : ℝ)) *
              (q ^ ((-3 : ℝ) * (1 / 3)) * q ^ ((-3 : ℝ) * (2 / 3))) *
              ((E.ncard : ℝ) ^ ((1 / 2 : ℝ) * (1 / 3)) * (E.ncard : ℝ) ^ (2 / 3 : ℝ)) := by ring
        _ = _ := by rw [hq_comb, hE_comb]
    rw [hcomb]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc8 (Real.rpow_nonneg hq_pos.le _))
      (Real.rpow_nonneg hE_nonneg _)

end Papers.arxiv_1209_1220
