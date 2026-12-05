module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, Artur Sahakian, "On the
   convergence of multiple Fourier series of functions of bounded partial generalized
   variation", arXiv:1210.4440v1, https://arxiv.org/abs/1210.4440v1. Original paper copyright (c)
   2012 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1210_4440.CounterexampleKernel
public import Papers.arxiv_1210_4440.CounterexampleSequence
public import Papers.arxiv_1210_4440.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_1210_4440.MuVariationMajorants
import Papers.arxiv_1210_4440.MuVariationRearrangement

/-!
# Inclusion $PBV_\Lambda(T^2) \subseteq BV_\Gamma(T^2)$ for the Counterexample Weight Sequence

This module proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that
every function of bounded partial `counterexampleLambda`-variation on $T^2$ has bounded full
`gammaLog20`-variation (`pbvLambda_counterexampleLambda_subset_bvLambda_gammaLog20`), where
$\gamma_n = n / \log^2(n + 20)$, for the counterexample analysis of Theorem 3(b) in U. Goginava
and A. Sahakian, *"On the convergence of multiple Fourier series of functions of bounded partial
generalized variation"* (`arXiv:1210.4440v1`).
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset LambdaVariation
open scoped ENNReal

/-! ## Elementary Bounds on `gammaLog20` and Majorant Series -/

private theorem log_add_twenty_le_of_le_two_mul {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 2 * a) :
    Real.log ((b : ℝ) + 20) ≤ 21 * (1 + Real.log (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have ha_ge : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hlog_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg ha_ge
  have hb_le : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb
  have harg : (b : ℝ) + 20 ≤ 22 * (a : ℝ) := by linarith
  have h1 : Real.log ((b : ℝ) + 20) ≤ Real.log (22 * (a : ℝ)) :=
    Real.log_le_log (by positivity) harg
  rw [Real.log_mul (by norm_num) ha_pos.ne'] at h1
  have h2 : Real.log 22 ≤ 21 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 22)]
  linarith

private theorem inv_gammaLog20_le_of_le_two_mul {a b : ℕ} (ha : 1 ≤ a) (hb1 : 1 ≤ b)
    (hb : b ≤ 2 * a) :
    1 / gammaLog20 b ≤ (21 : ℝ) ^ 2 * (1 + Real.log (a : ℝ)) ^ 2 / (b : ℝ) := by
  rw [gammaLog20_def, one_div_div]
  have hlog_b : 0 ≤ Real.log ((b : ℝ) + 20) := by linarith [two_lt_log_add_twenty b]
  have hsq : (Real.log ((b : ℝ) + 20)) ^ 2 ≤ (21 : ℝ) ^ 2 * (1 + Real.log (a : ℝ)) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ hlog_b (log_add_twenty_le_of_le_two_mul ha hb) 2
  exact div_le_div_of_nonneg_right hsq (by positivity)

private theorem summable_ce_singleton_weight :
    Summable (fun r : ℕ ↦
      (meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) *
        (1 / gammaLog20 (r + 1))) := by
  refine Summable.of_nonneg_of_le (fun r ↦ ?_) (fun r ↦ ?_)
    (summable_meanHarmonicWeight_counterexampleLambda_log5.mul_left ((21 : ℝ) ^ 2))
  · have hμ := (meanHarmonicWeight_pos isProperLambdaSeq_counterexampleLambda (Nat.succ_pos r)).le
    have hγ := (gammaLog20_pos (Nat.succ_pos r)).le
    positivity
  · have hμ_div : 0 ≤ meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ) :=
      div_nonneg (meanHarmonicWeight_pos isProperLambdaSeq_counterexampleLambda (Nat.succ_pos r)).le
        (by positivity)
    have hinv := inv_gammaLog20_le_of_le_two_mul (a := r + 1) (b := r + 1)
      (Nat.succ_pos r) (Nat.succ_pos r) (by omega)
    have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.log ((r + 1 : ℕ) : ℝ) := by
      linarith [Real.log_natCast_nonneg (r + 1)]
    have hpow : (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ 2 ≤
        (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ 5 :=
      pow_le_pow_right₀ hlog_ge1 (by norm_num)
    calc
      (meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) *
          (1 / gammaLog20 (r + 1))
        ≤ (meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) *
            ((21 : ℝ) ^ 2 * (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ 2 / ((r + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv hμ_div
      _ ≤ (meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) *
            ((21 : ℝ) ^ 2 * (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ 5 / ((r + 1 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hμ_div
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
            (by positivity)
      _ = (21 : ℝ) ^ 2 *
            (meanHarmonicWeight counterexampleLambda (r + 1) *
              (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ 5 / ((r + 1 : ℕ) : ℝ) ^ 2) := by ring

private def ceDoubleWeight (p : ℕ × ℕ) : ℝ :=
  (meanHarmonicWeight counterexampleLambda (p.1 + 1) / ((p.1 + 1 : ℕ) : ℝ)) *
    (1 / (gammaLog20 (p.2 + 1) * gammaLog20 (p.2 + p.1 + 1)))

private theorem ceDoubleWeight_nonneg (p : ℕ × ℕ) : 0 ≤ ceDoubleWeight p := by
  dsimp only [ceDoubleWeight]
  have hμ := (meanHarmonicWeight_pos isProperLambdaSeq_counterexampleLambda (Nat.succ_pos p.1)).le
  have hγ1 := (gammaLog20_pos (Nat.succ_pos p.2)).le
  have hγ2 := (gammaLog20_pos (by omega : 1 ≤ p.2 + p.1 + 1)).le
  positivity

private theorem summable_ce_mu_log5 :
    Summable (fun m : ℕ ↦
      meanHarmonicWeight counterexampleLambda (m + 1) *
        Real.log ((m + 1 : ℕ) : ℝ) ^ (6 - 1) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    summable_meanHarmonicWeight_counterexampleLambda_log5
  · have hμ := (meanHarmonicWeight_pos isProperLambdaSeq_counterexampleLambda (Nat.succ_pos m)).le
    have hlog := Real.log_natCast_nonneg (m + 1)
    positivity
  · have hμ := (meanHarmonicWeight_pos isProperLambdaSeq_counterexampleLambda (Nat.succ_pos m)).le
    have hlog := Real.log_natCast_nonneg (m + 1)
    have hpow : Real.log ((m + 1 : ℕ) : ℝ) ^ (6 - 1) ≤ (1 + Real.log ((m + 1 : ℕ) : ℝ)) ^ 5 :=
      pow_le_pow_left₀ hlog (by linarith) 5
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hμ) (by positivity)

private theorem summable_ceDoubleWeight_lt :
    Summable (fun p : ℕ × ℕ ↦ if p.2 < p.1 then ceDoubleWeight p else 0) := by
  let f : ℕ × ℕ → ℝ := fun p ↦ if p.2 < p.1 then ceDoubleWeight p else 0
  have hf_nn : 0 ≤ f := fun p ↦ by
    dsimp only [f]; split_ifs
    · exact ceDoubleWeight_nonneg p
    · exact le_rfl
  have hinner : ∀ r : ℕ, Summable (fun s : ℕ ↦ f (r, s)) := fun r ↦
    summable_of_ne_finset_zero (s := Finset.range r) fun s hs ↦ by
      have hnot : ¬ s < r := by simpa [Finset.mem_range] using hs
      simp [f, hnot]
  have houter : Summable (fun r : ℕ ↦ ∑' s : ℕ, f (r, s)) := by
    refine Summable.of_nonneg_of_le (fun r ↦ tsum_nonneg fun s ↦ hf_nn (r, s)) (fun r ↦ ?_)
      (summable_meanHarmonicWeight_counterexampleLambda_log5.mul_left ((21 : ℝ) ^ 4))
    have htsum_eq : ∑' s : ℕ, f (r, s) = ∑ s ∈ Finset.range r, ceDoubleWeight (r, s) := by
      rw [tsum_eq_sum (s := Finset.range r) fun s hs ↦ by
        have hnot : ¬ s < r := by simpa [Finset.mem_range] using hs
        simp [f, hnot]]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp [f, Finset.mem_range.mp hs]
    rw [htsum_eq]
    have hμ_div : 0 ≤ meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ) :=
      div_nonneg (meanHarmonicWeight_pos isProperLambdaSeq_counterexampleLambda (Nat.succ_pos r)).le
        (by positivity)
    have hlog_nn : 0 ≤ Real.log ((r + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg (r + 1)
    have hpt : ∀ s ∈ Finset.range r,
        ceDoubleWeight (r, s) ≤
          ((21 : ℝ) ^ 4 *
            ((meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) *
              ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ 4 / ((r + 1 : ℕ) : ℝ)))) *
            (1 / ((s + 1 : ℕ) : ℝ)) := by
      intro s hs
      have hsr : s < r := Finset.mem_range.mp hs
      have h1 := inv_gammaLog20_le_of_le_two_mul (a := r + 1) (b := s + 1)
        (Nat.succ_pos r) (Nat.succ_pos s) (by omega)
      have h2 := inv_gammaLog20_le_of_le_two_mul (a := r + 1) (b := s + r + 1)
        (Nat.succ_pos r) (by omega) (by omega)
      have hden : ((r + 1 : ℕ) : ℝ) ≤ ((s + r + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : r + 1 ≤ s + r + 1)
      have h2' : 1 / gammaLog20 (s + r + 1) ≤
          (21 : ℝ) ^ 2 * (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ 2 / ((r + 1 : ℕ) : ℝ) :=
        h2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      have hprod : 1 / (gammaLog20 (s + 1) * gammaLog20 (s + r + 1)) ≤
          ((21 : ℝ) ^ 4 * ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ 4 / ((r + 1 : ℕ) : ℝ))) *
            (1 / ((s + 1 : ℕ) : ℝ)) := by
        calc
          1 / (gammaLog20 (s + 1) * gammaLog20 (s + r + 1))
            = (1 / gammaLog20 (s + 1)) * (1 / gammaLog20 (s + r + 1)) := by ring
          _ ≤ ((21 : ℝ) ^ 2 * (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ 2 / ((s + 1 : ℕ) : ℝ)) *
                ((21 : ℝ) ^ 2 * (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ 2 / ((r + 1 : ℕ) : ℝ)) :=
              mul_le_mul h1 h2' (one_div_nonneg.mpr (gammaLog20_pos (by omega)).le) (by positivity)
          _ = ((21 : ℝ) ^ 4 * ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ 4 / ((r + 1 : ℕ) : ℝ))) *
                (1 / ((s + 1 : ℕ) : ℝ)) := by ring
      dsimp only [ceDoubleWeight]
      exact (mul_le_mul_of_nonneg_left hprod hμ_div).trans_eq (by ring)
    have hharm : ∑ s ∈ Finset.range r, (1 / ((s + 1 : ℕ) : ℝ)) ≤
        1 + Real.log ((r + 1 : ℕ) : ℝ) := by
      have hsub : Finset.range r ⊆ Finset.Icc 0 r := fun s hs ↦
        Finset.mem_Icc.mpr ⟨Nat.zero_le s, (Finset.mem_range.mp hs).le⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (harmonic_Icc_le_one_add_log r)
    calc
      ∑ s ∈ Finset.range r, ceDoubleWeight (r, s)
        ≤ ∑ s ∈ Finset.range r,
            ((21 : ℝ) ^ 4 *
              ((meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) *
                ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ 4 / ((r + 1 : ℕ) : ℝ)))) *
              (1 / ((s + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hpt
      _ = ((21 : ℝ) ^ 4 *
            ((meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) *
              ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ 4 / ((r + 1 : ℕ) : ℝ)))) *
            ∑ s ∈ Finset.range r, (1 / ((s + 1 : ℕ) : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((21 : ℝ) ^ 4 *
            ((meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) *
              ((1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ 4 / ((r + 1 : ℕ) : ℝ)))) *
            (1 + Real.log ((r + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = (21 : ℝ) ^ 4 *
            (meanHarmonicWeight counterexampleLambda (r + 1) *
              (1 + Real.log ((r + 1 : ℕ) : ℝ)) ^ 5 / ((r + 1 : ℕ) : ℝ) ^ 2) := by ring
  exact (summable_prod_of_nonneg hf_nn).mpr ⟨hinner, houter⟩

private theorem summable_ceDoubleWeight_ge :
    Summable (fun p : ℕ × ℕ ↦ if p.1 ≤ p.2 then ceDoubleWeight p else 0) := by
  have hmaj : Summable (fun p : ℕ × ℕ ↦ majorantTerm counterexampleLambda 4 p.1 p.2 1) :=
    majorant_double_summable (d := 6) (q := 4) (by decide) (by decide)
      isProperLambdaSeq_counterexampleLambda summable_ce_mu_log5
  refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) (hmaj.mul_left ((21 : ℝ) ^ 4))
  · split_ifs
    · exact ceDoubleWeight_nonneg p
    · exact le_rfl
  · split_ifs with hle
    · have hμ_div : 0 ≤ meanHarmonicWeight counterexampleLambda (p.1 + 1) / ((p.1 + 1 : ℕ) : ℝ) :=
        div_nonneg
          (meanHarmonicWeight_pos isProperLambdaSeq_counterexampleLambda (Nat.succ_pos p.1)).le
          (by positivity)
      have h1 := inv_gammaLog20_le_of_le_two_mul (a := p.2 + 1) (b := p.2 + 1)
        (Nat.succ_pos p.2) (Nat.succ_pos p.2) (by omega)
      have h2 := inv_gammaLog20_le_of_le_two_mul (a := p.2 + 1) (b := p.2 + p.1 + 1)
        (Nat.succ_pos p.2) (by omega) (by omega)
      have hlog_nn : 0 ≤ Real.log ((p.2 + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg (p.2 + 1)
      have hden_eq : ((p.2 + p.1 + 1 : ℕ) : ℝ) = ((1 + p.2 + p.1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : p.2 + p.1 + 1 = 1 + p.2 + p.1)
      have hprod : 1 / (gammaLog20 (p.2 + 1) * gammaLog20 (p.2 + p.1 + 1)) ≤
          (21 : ℝ) ^ 4 * ((1 + Real.log ((p.2 + 1 : ℕ) : ℝ)) ^ 4 /
            (((p.2 + 1 : ℕ) : ℝ) * ((1 + p.2 + p.1 : ℕ) : ℝ))) := by
        calc
          1 / (gammaLog20 (p.2 + 1) * gammaLog20 (p.2 + p.1 + 1))
            = (1 / gammaLog20 (p.2 + 1)) * (1 / gammaLog20 (p.2 + p.1 + 1)) := by ring
          _ ≤ ((21 : ℝ) ^ 2 * (1 + Real.log ((p.2 + 1 : ℕ) : ℝ)) ^ 2 / ((p.2 + 1 : ℕ) : ℝ)) *
                ((21 : ℝ) ^ 2 * (1 + Real.log ((p.2 + 1 : ℕ) : ℝ)) ^ 2 /
                  ((p.2 + p.1 + 1 : ℕ) : ℝ)) :=
              mul_le_mul h1 h2 (one_div_nonneg.mpr (gammaLog20_pos (by omega)).le) (by positivity)
          _ = (21 : ℝ) ^ 4 * ((1 + Real.log ((p.2 + 1 : ℕ) : ℝ)) ^ 4 /
                (((p.2 + 1 : ℕ) : ℝ) * ((1 + p.2 + p.1 : ℕ) : ℝ))) := by rw [hden_eq]; ring
      dsimp only [ceDoubleWeight]
      rw [majorantTerm_def]
      exact (mul_le_mul_of_nonneg_left hprod hμ_div).trans_eq (by ring)
    · exact mul_nonneg (by positivity)
        (majorantTerm_nonneg isProperLambdaSeq_counterexampleLambda 4 p.1 p.2 1)

private theorem summable_ceDoubleWeight : Summable ceDoubleWeight := by
  have hsum := summable_ceDoubleWeight_lt.add summable_ceDoubleWeight_ge
  refine hsum.congr fun p ↦ ?_
  by_cases h : p.2 < p.1
  · have hnot : ¬ p.1 ≤ p.2 := by omega
    simp [h, hnot]
  · have hle : p.1 ≤ p.2 := by omega
    simp [h, hle]

/-! ## Singleton and Full-Box Variation Bounds in Dimension Two -/

private theorem indexSetVariation_singleton_gammaLog20_le
    {f : (Fin 2 → ℝ) → ℝ} (k : Fin 2) {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : indexSetVariation (fun _ ↦ counterexampleLambda) {k} f ≤ ENNReal.ofReal M) :
    indexSetVariation (fun _ ↦ gammaLog20) {k} f ≤
      ENNReal.ofReal (M * ∑' r : ℕ,
        (meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) *
          (1 / gammaLog20 (r + 1))) := by
  change LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) {k} f ≤ _
  rw [LambdaVariation.indexSetVariation_def]
  refine iSup₂_le fun x hx ↦ ?_
  rw [LambdaVariation.sliceVariation_def]
  refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
  rw [LambdaVariation.variationFiniteSum_def]
  let emb : ℕ → (Fin 2 → ℕ) := fun s j ↦ if j = k then s else 0
  have hemb_inj : Function.Injective emb := fun s₁ s₂ h ↦ by simpa [emb] using congrFun h k
  have hbox : LambdaVariation.boxIndexFinset ({k} : Finset (Fin 2)) m =
      (Finset.range (m k)).image emb := by
    ext g
    simp only [mem_boxIndexFinset_iff, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨g k, h1 k rfl, ?_⟩
      ext j; by_cases hj : j = k <;> simp [emb, hj, h2]
    · rintro ⟨s, hs, rfl⟩
      exact ⟨fun j hj ↦ by subst hj; simp [emb, hs], fun j hj ↦ by simp [emb, hj]⟩
  have hsum_real :
      ∑ s ∈ Finset.range (m k),
        |mixedDiff f {k} (selectEndpoint a (emb s)) (selectEndpoint b (emb s)) x| /
          ∏ j ∈ ({k} : Finset (Fin 2)), |gammaLog20 (emb s j + 1)| ≤
      M * ∑' r : ℕ,
        (meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) *
          (1 / gammaLog20 (r + 1)) := by
    let w : ℕ → ℝ := fun r ↦ 1 / gammaLog20 (r + 1)
    have hw_anti : ∀ r s, r ≤ s → s < m k → w s ≤ w r := fun r s hrs _ ↦
      one_div_le_one_div_of_le (gammaLog20_pos (Nat.succ_pos r))
        (gammaLog20_mono (Nat.succ_le_succ hrs))
    have hw_nn : ∀ r < m k, 0 ≤ w r := fun r _ ↦
      one_div_nonneg.mpr (gammaLog20_pos (Nat.succ_pos r)).le
    have hrew :
        ∑ s ∈ Finset.range (m k),
          |mixedDiff f {k} (selectEndpoint a (emb s)) (selectEndpoint b (emb s)) x| /
            ∏ j ∈ ({k} : Finset (Fin 2)), |gammaLog20 (emb s j + 1)| =
        ∑ r : Fin (m k),
          |mixedDiff f {k} (fun _ ↦ a k r) (fun _ ↦ b k r) x| * w r.val := by
      refine Finset.sum_bij (fun s hs ↦ ⟨s, Finset.mem_range.mp hs⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.mk.inj h)
        (fun r _ ↦ ⟨r.val, Finset.mem_range.mpr r.isLt, Fin.ext rfl⟩)
        (fun s hs ↦ ?_)
      have hs_lt : s < m k := Finset.mem_range.mp hs
      have hlt : emb s k < m k := by simp [emb, hs_lt]
      have ha_eq : selectEndpoint a (emb s) k = a k ⟨s, hs_lt⟩ := by
        change LambdaVariation.selectEndpoint a (emb s) k = _
        rw [LambdaVariation.selectEndpoint_apply_of_lt a (emb s) hlt]; simp [emb]
      have hb_eq : selectEndpoint b (emb s) k = b k ⟨s, hs_lt⟩ := by
        change LambdaVariation.selectEndpoint b (emb s) k = _
        rw [LambdaVariation.selectEndpoint_apply_of_lt b (emb s) hlt]; simp [emb]
      rw [Finset.prod_singleton]
      simp only [LambdaVariation.mixedDiff_singleton, ha_eq, hb_eq, emb, ↓reduceIte,
        abs_of_pos (gammaLog20_pos (Nat.succ_pos s)), w, div_eq_mul_inv, one_mul]
    calc
      ∑ s ∈ Finset.range (m k),
          |mixedDiff f {k} (selectEndpoint a (emb s)) (selectEndpoint b (emb s)) x| /
            ∏ j ∈ ({k} : Finset (Fin 2)), |gammaLog20 (emb s j + 1)|
        = ∑ r : Fin (m k),
            |mixedDiff f {k} (fun _ ↦ a k r) (fun _ ↦ b k r) x| * w r.val := hrew
      _ ≤ M * ∑ r ∈ Finset.range (m k),
            (meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) * w r :=
          slice_weighted_sum_le isProperLambdaSeq_counterexampleLambda f k hx hM_nn hM (hab k)
            w hw_anti hw_nn
      _ ≤ M * ∑' r : ℕ,
            (meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) * w r := by
          refine mul_le_mul_of_nonneg_left ?_ hM_nn
          exact summable_ce_singleton_weight.sum_le_tsum (Finset.range (m k)) fun r _ ↦
            mul_nonneg
              (div_nonneg
                (meanHarmonicWeight_pos isProperLambdaSeq_counterexampleLambda (Nat.succ_pos r)).le
                (by positivity))
              (one_div_nonneg.mpr (gammaLog20_pos (Nat.succ_pos r)).le)
  rw [hbox, Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal hsum_real

private theorem isTorusIntervalFamily_shift {m : ℕ} {a b : Fin m → ℝ}
    (hab : IsTorusIntervalFamily m a b) (s : ℕ) :
    IsTorusIntervalFamily (m - s)
      (fun r' : Fin (m - s) ↦ a ⟨s + r'.val, by omega⟩)
      (fun r' : Fin (m - s) ↦ b ⟨s + r'.val, by omega⟩) := by
  change LambdaVariation.IsTorusIntervalFamily (m - s) _ _
  change LambdaVariation.IsTorusIntervalFamily m a b at hab
  rw [LambdaVariation.isTorusIntervalFamily_iff] at hab ⊢
  refine ⟨fun r' ↦ hab.1 ⟨s + r'.val, by omega⟩, fun i j hij ↦ hab.2 (fun heq ↦ hij (Fin.ext ?_))⟩
  have hval := congrArg Fin.val heq
  change s + i.val = s + j.val at hval
  omega

private theorem variation_half_box_le {f : (Fin 2 → ℝ) → ℝ}
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ j : Fin 2, indexSetVariation (fun _ ↦ counterexampleLambda) {j} f ≤ ENNReal.ofReal M)
    (m : Fin 2 → ℕ) (a b : ∀ j : Fin 2, Fin (m j) → ℝ)
    (hab : ∀ j : Fin 2, IsTorusIntervalFamily (m j) (a j) (b j))
    {x : Fin 2 → ℝ} (hx : x ∈ torusCube 2)
    (i k : Fin 2) (hik : i ≠ k) :
    ∑ g ∈ (LambdaVariation.boxIndexFinset ({0, 1} : Finset (Fin 2)) m).filter (fun g ↦ g i ≤ g k),
        ENNReal.ofReal
          (|mixedDiff f ({0, 1} : Finset (Fin 2)) (selectEndpoint a g) (selectEndpoint b g) x| /
            ∏ j ∈ ({0, 1} : Finset (Fin 2)), |gammaLog20 (g j + 1)|) ≤
      ENNReal.ofReal (2 * M * ∑' p : ℕ × ℕ, ceDoubleWeight p) := by
  have hpair : ({i, k} : Finset (Fin 2)) = {0, 1} := by
    ext j; fin_cases i <;> fin_cases k <;> fin_cases j <;> simp_all
  have hk_mem : k ∈ ({0, 1} : Finset (Fin 2)) := by fin_cases k <;> simp
  have herase : ({0, 1} : Finset (Fin 2)).erase k = {i} := by
    ext j; fin_cases i <;> fin_cases k <;> fin_cases j <;> simp_all
  have hcover : ∀ j : Fin 2, j = i ∨ j = k := fun j ↦ by
    fin_cases i <;> fin_cases k <;> fin_cases j <;> simp_all
  let mkIdx : ℕ → ℕ → (Fin 2 → ℕ) := fun s r j ↦ if j = i then s else s + r
  have hmk_i : ∀ s r, mkIdx s r i = s := fun s r ↦ by simp [mkIdx]
  have hmk_k : ∀ s r, mkIdx s r k = s + r := fun s r ↦ by simp [mkIdx, hik.symm]
  have hsum_bij :
      ∑ g ∈ (LambdaVariation.boxIndexFinset ({0, 1} : Finset (Fin 2)) m).filter (fun g ↦ g i ≤ g k),
          ENNReal.ofReal
            (|mixedDiff f ({0, 1} : Finset (Fin 2)) (selectEndpoint a g) (selectEndpoint b g) x| /
              ∏ j ∈ ({0, 1} : Finset (Fin 2)), |gammaLog20 (g j + 1)|) =
      ∑ s ∈ Finset.range (m i), ∑ r ∈ Finset.range (m k - s),
          ENNReal.ofReal
            (|mixedDiff f ({0, 1} : Finset (Fin 2)) (selectEndpoint a (mkIdx s r))
                (selectEndpoint b (mkIdx s r)) x| /
              ∏ j ∈ ({0, 1} : Finset (Fin 2)), |gammaLog20 (mkIdx s r j + 1)|) := by
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun p _ ↦ mkIdx p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hs, hr⟩
      have hs' : p.1 < m i := Finset.mem_range.mp hs
      have hr' : p.2 < m k - p.1 := Finset.mem_range.mp hr
      refine Finset.mem_filter.mpr ⟨(mem_boxIndexFinset_iff).mpr ⟨fun j _ ↦ ?_, fun j hj ↦ ?_⟩,
        by rw [hmk_i, hmk_k]; omega⟩
      · rcases hcover j with rfl | rfl
        · rw [hmk_i]; exact hs'
        · rw [hmk_k]; omega
      · exfalso; exact hj (by fin_cases j <;> simp)
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1 = p₂.1 := by simpa [hmk_i] using congrFun heq i
      have h2 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := by simpa [hmk_k] using congrFun heq k
      exact Sigma.ext h1 (heq_of_eq (by omega))
    · intro g hg
      rcases Finset.mem_filter.mp hg with ⟨hgbox, hgle⟩
      have hgi : g i < m i := ((mem_boxIndexFinset_iff).mp hgbox).1 i (by fin_cases i <;> simp)
      have hgk : g k < m k := ((mem_boxIndexFinset_iff).mp hgbox).1 k hk_mem
      refine ⟨⟨g i, g k - g i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hgi,
        Finset.mem_range.mpr (by dsimp only; omega)⟩, ?_⟩
      ext j
      rcases hcover j with rfl | rfl
      · exact hmk_i _ _
      · rw [hmk_k]; dsimp only; omega
  rw [hsum_bij]
  have hinner_le : ∀ s ∈ Finset.range (m i),
      ∑ r ∈ Finset.range (m k - s),
          ENNReal.ofReal
            (|mixedDiff f ({0, 1} : Finset (Fin 2)) (selectEndpoint a (mkIdx s r))
                (selectEndpoint b (mkIdx s r)) x| /
              ∏ j ∈ ({0, 1} : Finset (Fin 2)), |gammaLog20 (mkIdx s r j + 1)|) ≤
        ENNReal.ofReal (2 * M * ∑ r ∈ Finset.range (m k), ceDoubleWeight (r, s)) := by
    intro s hs
    have hs_lt : s < m i := Finset.mem_range.mp hs
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    let baseA : Fin 2 → ℝ := fun _ ↦ a i ⟨s, hs_lt⟩
    let baseB : Fin 2 → ℝ := fun _ ↦ b i ⟨s, hs_lt⟩
    let y : Finset (Fin 2) → Fin 2 → ℝ := fun β ↦ cornerPoint {i} β baseA baseB x
    have hy_mem : ∀ β : Finset (Fin 2), y β ∈ torusCube 2 := fun β ↦ by
      have hi_mem := ((LambdaVariation.isTorusIntervalFamily_iff).mp (hab i)).1 ⟨s, hs_lt⟩
      refine cornerPoint_mem_torusCube {i} β (fun j _ ↦ ?_) (fun j _ ↦ ?_) hx
      · rw [mem_torusInterval_iff]; exact ⟨hi_mem.1, hi_mem.2.1.le.trans hi_mem.2.2⟩
      · rw [mem_torusInterval_iff]; exact ⟨hi_mem.1.trans hi_mem.2.1.le, hi_mem.2.2⟩
    let a' : Fin (m k - s) → ℝ := fun r' ↦ a k ⟨s + r'.val, by omega⟩
    let b' : Fin (m k - s) → ℝ := fun r' ↦ b k ⟨s + r'.val, by omega⟩
    let a0 : ℕ → ℝ := fun r ↦ if h : r < m k - s then a' ⟨r, h⟩ else 0
    let b0 : ℕ → ℝ := fun r ↦ if h : r < m k - s then b' ⟨r, h⟩ else 0
    have hab' : IsTorusIntervalFamily (m k - s) a' b' := isTorusIntervalFamily_shift (hab k) s
    let w : ℕ → ℝ := fun r ↦ 1 / gammaLog20 (s + r + 1)
    have hw_anti : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < m k - s → w r₂ ≤ w r₁ := fun r₁ r₂ hr _ ↦
      one_div_le_one_div_of_le (gammaLog20_pos (by omega : 1 ≤ s + r₁ + 1))
        (gammaLog20_mono (by omega : s + r₁ + 1 ≤ s + r₂ + 1))
    have hw_nn : ∀ r < m k - s, 0 ≤ w r := fun r _ ↦
      one_div_nonneg.mpr (gammaLog20_pos (by omega : 1 ≤ s + r + 1)).le
    have hγs_pos : 0 < gammaLog20 (s + 1) := gammaLog20_pos (Nat.succ_pos s)
    have hpt : ∀ r ∈ Finset.range (m k - s),
        |mixedDiff f ({0, 1} : Finset (Fin 2)) (selectEndpoint a (mkIdx s r))
            (selectEndpoint b (mkIdx s r)) x| /
          ∏ j ∈ ({0, 1} : Finset (Fin 2)), |gammaLog20 (mkIdx s r j + 1)| ≤
        (1 / gammaLog20 (s + 1)) * ∑ β ∈ ({i} : Finset (Fin 2)).powerset,
          |mixedDiff f {k} (fun _ ↦ a0 r) (fun _ ↦ b0 r) (y β)| * w r := by
      intro r hr
      have hr_lt : r < m k - s := Finset.mem_range.mp hr
      have hsr_lt : s + r < m k := by omega
      have hprod : ∏ j ∈ ({0, 1} : Finset (Fin 2)), |gammaLog20 (mkIdx s r j + 1)| =
          gammaLog20 (s + 1) * gammaLog20 (s + r + 1) := by
        rw [← hpair, Finset.prod_pair hik, hmk_i, hmk_k,
          abs_of_pos hγs_pos, abs_of_pos (gammaLog20_pos (by omega : 1 ≤ s + r + 1))]
      have ha_i : selectEndpoint a (mkIdx s r) i = a i ⟨s, hs_lt⟩ := by
        change LambdaVariation.selectEndpoint a (mkIdx s r) i = _
        rw [LambdaVariation.selectEndpoint_apply_of_lt a (mkIdx s r) (by rw [hmk_i]; exact hs_lt)]
        congr 1; exact Fin.ext (hmk_i s r)
      have hb_i : selectEndpoint b (mkIdx s r) i = b i ⟨s, hs_lt⟩ := by
        change LambdaVariation.selectEndpoint b (mkIdx s r) i = _
        rw [LambdaVariation.selectEndpoint_apply_of_lt b (mkIdx s r) (by rw [hmk_i]; exact hs_lt)]
        congr 1; exact Fin.ext (hmk_i s r)
      have ha_k : selectEndpoint a (mkIdx s r) k = a0 r := by
        change LambdaVariation.selectEndpoint a (mkIdx s r) k = _
        rw [LambdaVariation.selectEndpoint_apply_of_lt a (mkIdx s r) (by rw [hmk_k]; exact hsr_lt)]
        simp only [a0, hr_lt, ↓reduceDIte, a']
        congr 1; exact Fin.ext (hmk_k s r)
      have hb_k : selectEndpoint b (mkIdx s r) k = b0 r := by
        change LambdaVariation.selectEndpoint b (mkIdx s r) k = _
        rw [LambdaVariation.selectEndpoint_apply_of_lt b (mkIdx s r) (by rw [hmk_k]; exact hsr_lt)]
        simp only [b0, hr_lt, ↓reduceDIte, b']
        congr 1; exact Fin.ext (hmk_k s r)
      have hmixed :
          |mixedDiff f ({0, 1} : Finset (Fin 2)) (selectEndpoint a (mkIdx s r))
              (selectEndpoint b (mkIdx s r)) x| ≤
          ∑ β ∈ ({i} : Finset (Fin 2)).powerset,
            |mixedDiff f {k} (fun _ ↦ a0 r) (fun _ ↦ b0 r) (y β)| := by
        have h1 := abs_mixedDiff_le_sum_abs_singleton_erase f hk_mem
          (selectEndpoint a (mkIdx s r)) (selectEndpoint b (mkIdx s r)) x
        rw [herase] at h1
        refine h1.trans_eq (Finset.sum_congr rfl fun β _ ↦ ?_)
        have hc : cornerPoint {i} β (selectEndpoint a (mkIdx s r))
            (selectEndpoint b (mkIdx s r)) x = y β :=
          cornerPoint_congr_on {i} β (fun j hj ↦ by
            rw [Finset.mem_singleton.mp hj]; exact ⟨ha_i, hb_i⟩) x
        change |LambdaVariation.mixedDiff f {k} (selectEndpoint a (mkIdx s r))
          (selectEndpoint b (mkIdx s r))
          (cornerPoint {i} β (selectEndpoint a (mkIdx s r))
            (selectEndpoint b (mkIdx s r)) x)| = _
        rw [hc]
        simp only [LambdaVariation.mixedDiff_singleton, ha_k, hb_k]
      rw [hprod]
      have hγsr_pos : 0 < gammaLog20 (s + r + 1) := gammaLog20_pos (by omega : 1 ≤ s + r + 1)
      calc
        |mixedDiff f ({0, 1} : Finset (Fin 2)) (selectEndpoint a (mkIdx s r))
            (selectEndpoint b (mkIdx s r)) x| /
            (gammaLog20 (s + 1) * gammaLog20 (s + r + 1))
          ≤ (∑ β ∈ ({i} : Finset (Fin 2)).powerset,
              |mixedDiff f {k} (fun _ ↦ a0 r) (fun _ ↦ b0 r) (y β)|) /
              (gammaLog20 (s + 1) * gammaLog20 (s + r + 1)) :=
            div_le_div_of_nonneg_right hmixed (by positivity)
        _ = (1 / gammaLog20 (s + 1)) * ∑ β ∈ ({i} : Finset (Fin 2)).powerset,
              |mixedDiff f {k} (fun _ ↦ a0 r) (fun _ ↦ b0 r) (y β)| * w r := by
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            dsimp only [w]; ring
    have hstep1 :
        ∑ r ∈ Finset.range (m k - s),
          |mixedDiff f ({0, 1} : Finset (Fin 2)) (selectEndpoint a (mkIdx s r))
              (selectEndpoint b (mkIdx s r)) x| /
            ∏ j ∈ ({0, 1} : Finset (Fin 2)), |gammaLog20 (mkIdx s r j + 1)| ≤
        (1 / gammaLog20 (s + 1)) * ∑ β ∈ ({i} : Finset (Fin 2)).powerset,
          ∑ r' : Fin (m k - s),
            |mixedDiff f {k} (fun _ ↦ a' r') (fun _ ↦ b' r') (y β)| * w r'.val := by
      have hconv :
          ∑ r ∈ Finset.range (m k - s),
            (1 / gammaLog20 (s + 1)) * ∑ β ∈ ({i} : Finset (Fin 2)).powerset,
              |mixedDiff f {k} (fun _ ↦ a0 r) (fun _ ↦ b0 r) (y β)| * w r =
          (1 / gammaLog20 (s + 1)) * ∑ β ∈ ({i} : Finset (Fin 2)).powerset,
            ∑ r' : Fin (m k - s),
              |mixedDiff f {k} (fun _ ↦ a' r') (fun _ ↦ b' r') (y β)| * w r'.val := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        refine Finset.sum_bij (fun r hr ↦ ⟨r, Finset.mem_range.mp hr⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.mk.inj h)
          (fun r' _ ↦ ⟨r'.val, Finset.mem_range.mpr r'.isLt, Fin.ext rfl⟩)
          (fun r hr ↦ ?_)
        have hr_lt : r < m k - s := Finset.mem_range.mp hr
        simp only [a0, b0, hr_lt, ↓reduceDIte]
      exact (Finset.sum_le_sum hpt).trans_eq hconv
    have hstep2 :
        ∑ β ∈ ({i} : Finset (Fin 2)).powerset,
          ∑ r' : Fin (m k - s),
            |mixedDiff f {k} (fun _ ↦ a' r') (fun _ ↦ b' r') (y β)| * w r'.val ≤
        2 * M * ∑ r ∈ Finset.range (m k - s),
          (meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) * w r := by
      have hβ : ∀ β ∈ ({i} : Finset (Fin 2)).powerset,
          ∑ r' : Fin (m k - s),
            |mixedDiff f {k} (fun _ ↦ a' r') (fun _ ↦ b' r') (y β)| * w r'.val ≤
          M * ∑ r ∈ Finset.range (m k - s),
            (meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) * w r :=
        fun β _ ↦ slice_weighted_sum_le isProperLambdaSeq_counterexampleLambda f k (hy_mem β)
          hM_nn (hM k) hab' w hw_anti hw_nn
      calc
        ∑ β ∈ ({i} : Finset (Fin 2)).powerset,
            ∑ r' : Fin (m k - s),
              |mixedDiff f {k} (fun _ ↦ a' r') (fun _ ↦ b' r') (y β)| * w r'.val
          ≤ ∑ _β ∈ ({i} : Finset (Fin 2)).powerset,
              M * ∑ r ∈ Finset.range (m k - s),
                (meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) * w r :=
            Finset.sum_le_sum hβ
        _ = 2 * M * ∑ r ∈ Finset.range (m k - s),
              (meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) * w r := by
            rw [Finset.sum_const, Finset.card_powerset, Finset.card_singleton, nsmul_eq_mul]
            norm_num; ring
    calc
      ∑ r ∈ Finset.range (m k - s),
          |mixedDiff f ({0, 1} : Finset (Fin 2)) (selectEndpoint a (mkIdx s r))
              (selectEndpoint b (mkIdx s r)) x| /
            ∏ j ∈ ({0, 1} : Finset (Fin 2)), |gammaLog20 (mkIdx s r j + 1)|
        ≤ (1 / gammaLog20 (s + 1)) * (2 * M * ∑ r ∈ Finset.range (m k - s),
            (meanHarmonicWeight counterexampleLambda (r + 1) / ((r + 1 : ℕ) : ℝ)) * w r) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
      _ = 2 * M * ∑ r ∈ Finset.range (m k - s), ceDoubleWeight (r, s) := by
          rw [← mul_assoc, mul_comm (1 / gammaLog20 (s + 1)), mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [ceDoubleWeight, w]; ring
      _ ≤ 2 * M * ∑ r ∈ Finset.range (m k), ceDoubleWeight (r, s) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le (m k) s))
            fun r _ _ ↦ ceDoubleWeight_nonneg (r, s)
  calc
    ∑ s ∈ Finset.range (m i), ∑ r ∈ Finset.range (m k - s),
        ENNReal.ofReal
          (|mixedDiff f ({0, 1} : Finset (Fin 2)) (selectEndpoint a (mkIdx s r))
              (selectEndpoint b (mkIdx s r)) x| /
            ∏ j ∈ ({0, 1} : Finset (Fin 2)), |gammaLog20 (mkIdx s r j + 1)|)
      ≤ ∑ s ∈ Finset.range (m i),
          ENNReal.ofReal (2 * M * ∑ r ∈ Finset.range (m k), ceDoubleWeight (r, s)) :=
        Finset.sum_le_sum hinner_le
    _ = ENNReal.ofReal (2 * M * ∑ s ∈ Finset.range (m i),
          ∑ r ∈ Finset.range (m k), ceDoubleWeight (r, s)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦
          mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ ceDoubleWeight_nonneg (r, s)),
          Finset.mul_sum]
    _ ≤ ENNReal.ofReal (2 * M * ∑' p : ℕ × ℕ, ceDoubleWeight p) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [Finset.sum_comm, ← Finset.sum_product']
        exact summable_ceDoubleWeight.sum_le_tsum (Finset.range (m k) ×ˢ Finset.range (m i))
          fun p _ ↦ ceDoubleWeight_nonneg p

private theorem indexSetVariation_pair_gammaLog20_le
    {f : (Fin 2 → ℝ) → ℝ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ j : Fin 2, indexSetVariation (fun _ ↦ counterexampleLambda) {j} f ≤ ENNReal.ofReal M) :
    indexSetVariation (fun _ ↦ gammaLog20) ({0, 1} : Finset (Fin 2)) f ≤
      ENNReal.ofReal (4 * M * ∑' p : ℕ × ℕ, ceDoubleWeight p) := by
  change LambdaVariation.indexSetVariation (fun _ ↦ gammaLog20) ({0, 1} : Finset (Fin 2)) f ≤ _
  rw [LambdaVariation.indexSetVariation_def]
  refine iSup₂_le fun x hx ↦ ?_
  rw [LambdaVariation.sliceVariation_def]
  refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
  rw [LambdaVariation.variationFiniteSum_def]
  let F : (Fin 2 → ℕ) → ℝ≥0∞ := fun g ↦
    ENNReal.ofReal
      (|mixedDiff f ({0, 1} : Finset (Fin 2)) (selectEndpoint a g) (selectEndpoint b g) x| /
        ∏ j ∈ ({0, 1} : Finset (Fin 2)), |gammaLog20 (g j + 1)|)
  let B : Finset (Fin 2 → ℕ) := LambdaVariation.boxIndexFinset ({0, 1} : Finset (Fin 2)) m
  have hsub : B ⊆ B.filter (fun g ↦ g 0 ≤ g 1) ∪ B.filter (fun g ↦ g 1 ≤ g 0) := by
    intro g hg
    rcases le_total (g 0) (g 1) with hle | hle
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg, hle⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg, hle⟩)
  have hsplit : ∑ g ∈ B, F g ≤
      (∑ g ∈ B.filter (fun g ↦ g 0 ≤ g 1), F g) + (∑ g ∈ B.filter (fun g ↦ g 1 ≤ g 0), F g) := by
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [← Finset.sum_union_inter]
    exact le_add_of_le_of_nonneg le_rfl bot_le
  have h01 := variation_half_box_le hM_nn hM m a b hab hx 0 1 (by decide)
  have h10 := variation_half_box_le hM_nn hM m a b hab hx 1 0 (by decide)
  have htsum_nn : 0 ≤ ∑' p : ℕ × ℕ, ceDoubleWeight p := tsum_nonneg ceDoubleWeight_nonneg
  calc
    ∑ g ∈ B, F g
      ≤ (∑ g ∈ B.filter (fun g ↦ g 0 ≤ g 1), F g) + (∑ g ∈ B.filter (fun g ↦ g 1 ≤ g 0), F g) :=
        hsplit
    _ ≤ ENNReal.ofReal (2 * M * ∑' p : ℕ × ℕ, ceDoubleWeight p) +
          ENNReal.ofReal (2 * M * ∑' p : ℕ × ℕ, ceDoubleWeight p) := add_le_add h01 h10
    _ = ENNReal.ofReal (4 * M * ∑' p : ℕ × ℕ, ceDoubleWeight p) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ## Main Inclusion Theorem -/

/-- Every function of bounded partial `counterexampleLambda`-variation on $T^2$ belongs to
$BV_\Gamma(T^2)$ for the weight sequence $\gamma_n = n / \log^2(n + 20)$. -/
theorem pbvLambda_counterexampleLambda_subset_bvLambda_gammaLog20 :
    PBVLambda 2 counterexampleLambda ⊆ BVLambda 2 gammaLog20 := by
  intro f hf
  rw [LambdaVariation.mem_pbvLambda_iff_forall] at hf
  rw [LambdaVariation.mem_bvLambda_iff_forall_nonempty]
  let M : ℝ :=
    (indexSetVariation (fun _ ↦ counterexampleLambda) {0} f).toReal +
      (indexSetVariation (fun _ ↦ counterexampleLambda) {1} f).toReal
  have hM_nn : 0 ≤ M := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hM : ∀ j : Fin 2, indexSetVariation (fun _ ↦ counterexampleLambda) {j} f ≤
      ENNReal.ofReal M := by
    intro j
    have hlt : indexSetVariation (fun _ ↦ counterexampleLambda) {j} f < ⊤ := hf j
    rw [← ENNReal.ofReal_toReal hlt.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    fin_cases j
    · exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    · exact le_add_of_nonneg_left ENNReal.toReal_nonneg
  intro α hα
  have hcases : α = {0} ∨ α = {1} ∨ α = ({0, 1} : Finset (Fin 2)) := by
    by_cases h0 : (0 : Fin 2) ∈ α <;> by_cases h1 : (1 : Fin 2) ∈ α
    · right; right; ext j; fin_cases j <;> simp [h0, h1]
    · left; ext j; fin_cases j <;> simp [h0, h1]
    · right; left; ext j; fin_cases j <;> simp [h0, h1]
    · exfalso; rcases hα with ⟨j, hj⟩; fin_cases j <;> contradiction
  rcases hcases with rfl | rfl | rfl
  · exact (indexSetVariation_singleton_gammaLog20_le 0 hM_nn (hM 0)).trans_lt ENNReal.ofReal_lt_top
  · exact (indexSetVariation_singleton_gammaLog20_le 1 hM_nn (hM 1)).trans_lt ENNReal.ofReal_lt_top
  · exact (indexSetVariation_pair_gammaLog20_le hM_nn hM).trans_lt ENNReal.ofReal_lt_top

end Papers.arxiv_1210_4440

end
end
