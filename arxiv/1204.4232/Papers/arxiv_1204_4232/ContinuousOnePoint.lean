module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Cao, Geng Tian, Bingzhe Hou, "Schauder
   Bases and Operator Theory III: Schauder Spectrums", arXiv:1204.4232v1,
   https://arxiv.org/abs/1204.4232. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_1204_4232.Basic

import Papers.arxiv_1204_4232.BilateralBlocks
import Papers.arxiv_1204_4232.OrthogonalBlockSpreads
import Papers.arxiv_1204_4232.SpectralBands
import Papers.arxiv_1204_4232.SpectralHelpers
import Papers.arxiv_1204_4232.UnitarySpreads

/-!
# Continuous-Spectrum Case with a Single Simple Eigenvalue

This module formalizes Lemma 3.26 (`continuousCase_onePointSpectrum`) from Section 3.4 of Cao,
Tian, and Hou (*Schauder Bases and Operator Theory III: Schauder Spectrums*, `arXiv:1204.4232v1`),
together with a generalized block-level statement allowing any nonzero eigenvalue `t₀ ≠ 0`
alongside a spectral band `(-b, -a) ∪ (a, b)`:

- Exponentially convergent bilateral PVM spectral-band partition (`exists_bilateral_pvm_partition`)
  for a self-adjoint operator with empty point spectrum and spectrum inside `(-b, -a) ∪ (a, b)`.
- Generalized single-eigenvalue block theorem (`continuousCase_onePointSpectrum_block`) producing
  a basis permutation unitary `permOp e σ` with `σ_p(permOp e σ ∘ T) = σ_p(T ∘ (permOp e σ)†) = ∅`.
- Positive-interval (`continuousCase_onePointSpectrum`) and negative-interval
  (`continuousCase_onePointSpectrum_neg`) specializations yielding unitary spreads.

## Main declarations

- `Papers.arxiv_1204_4232.continuousCase_onePointSpectrum_block`: generalized block permutation
  unitary construction for a single simple nonzero eigenvalue `t₀ ≠ 0` and spectral band
  `(-b, -a) ∪ (a, b)`.
- `Papers.arxiv_1204_4232.continuousCase_onePointSpectrum`: Lemma 3.26 on `(m, M)`.
- `Papers.arxiv_1204_4232.continuousCase_onePointSpectrum_neg`: negative-interval variant on
  `(-M, -m)`.

## Source correspondence

- `main.tex` (Section 3.4, Lemma 3.26, lines 869--1037).

-/

namespace Papers.arxiv_1204_4232

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProduct InnerProductSpace

public section

section OnePointSpectrumLemma

private lemma exists_bilateral_pvm_partition
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (hH₁_inf : ¬ FiniteDimensional ℂ H₁)
    {A₁ : H₁ →L[ℂ] H₁} (hA₁ : IsSelfAdjoint A₁) (hp₁ : A₁.pointSpectrum ℂ = ∅)
    {a b : ℝ} (ha : 0 < a)
    (hspec₁ : spectrum ℂ A₁ ⊆ Complex.ofReal '' (Set.Ioo (-b) (-a) ∪ Set.Ioo a b)) :
    ∃ (α : ℝ) (B : ℤ → Set ℝ) (hB_meas : ∀ n : ℤ, MeasurableSet (B n)),
      a < α ∧ α < b ∧ Pairwise (Disjoint on B) ∧ (⋃ n : ℤ, B n) = Set.univ ∧
      (∀ n : ℤ, ¬ FiniteDimensional ℂ (specSub A₁ hA₁ (B n) (hB_meas n))) ∧
      (∀ (n : ℤ), n ≠ 0 → ∀ r ∈ B n,
        α * (1 - 1 / 2 ^ (n.natAbs + 1)) ≤ |r| ∧ |r| ≤ α * (1 + 1 / 2 ^ (n.natAbs + 1))) := by
  have hH₁_nt : Nontrivial H₁ := by
    by_contra hnt; have : Subsingleton H₁ := not_nontrivial_iff_subsingleton.mp hnt
    exact hH₁_inf inferInstance
  obtain ⟨z₀, hz₀⟩ := spectrum.nonempty A₁
  obtain ⟨α₀, hα₀_mem, hα₀_eq⟩ := hspec₁ hz₀
  let α : ℝ := |α₀|
  have hα_bounds : a < α ∧ α < b := by
    rcases hα₀_mem with hneg | hpos
    · have : α = -α₀ := abs_of_neg (by linarith [hneg.2])
      exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩
    · have : α = α₀ := abs_of_pos (lt_trans ha hpos.1)
      exact ⟨by linarith [hpos.1], by linarith [hpos.2]⟩
  have hα : 0 < α := lt_trans ha hα_bounds.1
  let δ : ℕ → ℝ := fun k ↦ min (min (α - a) (b - α)) (α / 2 ^ (k + 2))
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦
    lt_min (lt_min (sub_pos.mpr hα_bounds.1) (sub_pos.mpr hα_bounds.2)) (by positivity)
  have hboth : ∀ d > 0,
      ¬ FiniteDimensional ℂ
        (specSub A₁ hA₁ (Set.Ioo (α₀ - d) (α₀ + d)) measurableSet_Ioo) := fun d hd ↦ by
    rw [specSub_def]
    exact infiniteDimensional_range_realSpectralPVM_Ioo_of_not_mem_pointSpectrum hA₁
      (hα₀_eq ▸ hz₀) (by rw [hp₁]; simp) hd
  have hex_dir : ∃ dir : ℝ, (dir = -1 ∨ dir = 1) ∧ ∀ d > 0,
      ¬ FiniteDimensional ℂ (specSub A₁ hA₁
        (Set.Ioo (min α₀ (α₀ + dir * d)) (max α₀ (α₀ + dir * d))) measurableSet_Ioo) := by
    by_cases hL : ∀ d > 0,
        ¬ FiniteDimensional ℂ (specSub A₁ hA₁ (Set.Ioo (α₀ - d) α₀) measurableSet_Ioo)
    · refine ⟨-1, Or.inl rfl, fun d hd ↦ ?_⟩
      rw [min_eq_right (by linarith), max_eq_left (by linarith), show α₀ + -1 * d = α₀ - d by ring]
      exact hL d hd
    · push Not at hL; obtain ⟨d₀, hd₀, hfin_L⟩ := hL
      refine ⟨1, Or.inr rfl, fun d hd hfin_R ↦ ?_⟩
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hfin_R
      have hfin_R' : FiniteDimensional ℂ
          (specSub A₁ hA₁ (Set.Ioo α₀ (α₀ + d)) measurableSet_Ioo) := by rwa [one_mul] at hfin_R
      let d' := min d d₀; have hd' : 0 < d' := lt_min hd hd₀
      have hmin_d₀ : α₀ - d₀ ≤ α₀ - d' := by dsimp only [d']; linarith [min_le_right d d₀]
      have hmin_d : α₀ + d' ≤ α₀ + d := by dsimp only [d']; linarith [min_le_left d d₀]
      have hfin_L' : FiniteDimensional ℂ
          (specSub A₁ hA₁ (Set.Ioo (α₀ - d') α₀) measurableSet_Ioo) := by
        rw [specSub_def] at hfin_L ⊢
        exact @Submodule.finiteDimensional_of_le ℂ H₁ _ _ _ _ _ hfin_L
          ((A₁.realSpectralPVM hA₁).range_proj_mono (Set.Ioo_subset_Ioo_left hmin_d₀)
            measurableSet_Ioo measurableSet_Ioo)
      have hproj_L :=
        realSpectralPVM_proj_eq_zero_of_finiteDimensional hA₁ hp₁ measurableSet_Ioo hfin_L'
      have hfin_R'' : FiniteDimensional ℂ
          (specSub A₁ hA₁ (Set.Ioo α₀ (α₀ + d')) measurableSet_Ioo) := by
        rw [specSub_def] at hfin_R' ⊢
        exact @Submodule.finiteDimensional_of_le ℂ H₁ _ _ _ _ _ hfin_R'
          ((A₁.realSpectralPVM hA₁).range_proj_mono (Set.Ioo_subset_Ioo_right hmin_d)
            measurableSet_Ioo measurableSet_Ioo)
      have hproj_R :=
        realSpectralPVM_proj_eq_zero_of_finiteDimensional hA₁ hp₁ measurableSet_Ioo hfin_R''
      have hunion : Set.Ioo (α₀ - d') α₀ ∪ ({α₀} ∪ Set.Ioo α₀ (α₀ + d')) =
          Set.Ioo (α₀ - d') (α₀ + d') := by
        ext t; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
        refine ⟨by rintro (⟨h1, h2⟩ | rfl | ⟨h1, h2⟩) <;> refine ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ?_⟩
        rcases lt_trichotomy t α₀ with hlt | rfl | hgt
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hgt, h2⟩)
      have hdisj1 : Disjoint (Set.Ioo (α₀ - d') α₀) ({α₀} ∪ Set.Ioo α₀ (α₀ + d')) :=
        Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
          simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff] at ht1 ht2
          rcases ht2 with rfl | ⟨h1, _⟩ <;> linarith [ht1.2]
      have hproj0 : (A₁.realSpectralPVM hA₁).proj (Set.Ioo (α₀ - d') (α₀ + d'))
          measurableSet_Ioo = 0 := by
        rw [← (A₁.realSpectralPVM hA₁).proj_congr hunion
          (measurableSet_Ioo.union ((measurableSet_singleton α₀).union measurableSet_Ioo))
          measurableSet_Ioo,
          (A₁.realSpectralPVM hA₁).proj_union measurableSet_Ioo
            ((measurableSet_singleton α₀).union measurableSet_Ioo) hdisj1,
          (A₁.realSpectralPVM hA₁).proj_union (measurableSet_singleton α₀)
            measurableSet_Ioo (by simp),
          hproj_L, realSpectralPVM_proj_singleton_eq_zero hA₁ hp₁ α₀, hproj_R, add_zero, add_zero]
      apply hboth d' hd'; rw [specSub_eq_bot_of_proj_eq_zero hA₁ hproj0]; infer_instance
  obtain ⟨dir, hdir_sign, hdir_inf⟩ := hex_dir
  have hdir_sq : dir * dir = 1 := by rcases hdir_sign with rfl | rfl <;> norm_num
  have hdir_abs : |dir| = 1 := by rcases hdir_sign with rfl | rfl <;> norm_num
  let P : ℕ → Type := fun k ↦ {x : ℝ // 0 < dir * (x - α₀) ∧ dir * (x - α₀) < δ k}
  have hex_step : ∀ (k : ℕ) (pk : P k),
      ∃ xk : P (k + 1), dir * (xk.1 - pk.1) < 0 ∧
        ¬ FiniteDimensional ℂ (specSub A₁ hA₁
          (Set.Ioo (min pk.1 xk.1) (max pk.1 xk.1)) measurableSet_Ioo) := by
    intro k pk
    let d := min (dir * (pk.1 - α₀)) (δ (k + 1))
    have hd : 0 < d := lt_min pk.2.1 (hδ_pos (k + 1))
    rcases hdir_sign with rfl | rfl
    · have hinf_d := hdir_inf d hd
      rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hinf_d
      obtain ⟨c, hc, hinf_c⟩ := exists_subinterval_infDim_left hA₁ hp₁ (by linarith) hinf_d
      dsimp only [d] at hc
      have hmin_l := min_le_left ((-1) * (pk.1 - α₀)) (δ (k + 1))
      have hmin_r := min_le_right ((-1) * (pk.1 - α₀)) (δ (k + 1))
      refine ⟨⟨c, ⟨by linarith [hc.2], by linarith [hc.1]⟩⟩, by linarith [hc.1], fun hfin ↦ ?_⟩
      have hpk_lt : pk.1 < c := by linarith [hc.1]
      rw [min_eq_left hpk_lt.le, max_eq_right hpk_lt.le, specSub_def] at hfin
      apply hinf_c; rw [specSub_def]
      exact @Submodule.finiteDimensional_of_le ℂ H₁ _ _ _ _ _ hfin
        ((A₁.realSpectralPVM hA₁).range_proj_mono (Set.Ioo_subset_Ioo_left (by linarith))
          measurableSet_Ioo measurableSet_Ioo)
    · have hinf_d := hdir_inf d hd
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hinf_d
      obtain ⟨c, hc, hinf_c⟩ := exists_subinterval_infDim_right hA₁ hp₁ (by linarith) hinf_d
      dsimp only [d] at hc
      have hmin_l := min_le_left (1 * (pk.1 - α₀)) (δ (k + 1))
      have hmin_r := min_le_right (1 * (pk.1 - α₀)) (δ (k + 1))
      refine ⟨⟨c, ⟨by linarith [hc.1], by linarith [hc.2]⟩⟩, by linarith [hc.2], fun hfin ↦ ?_⟩
      have hc_lt : c < pk.1 := by linarith [hc.2]
      rw [min_eq_right hc_lt.le, max_eq_left hc_lt.le, specSub_def] at hfin
      apply hinf_c; rw [specSub_def]
      exact @Submodule.finiteDimensional_of_le ℂ H₁ _ _ _ _ _ hfin
        ((A₁.realSpectralPVM hA₁).range_proj_mono (Set.Ioo_subset_Ioo_right (by linarith))
          measurableSet_Ioo measurableSet_Ioo)
  let p : ∀ k : ℕ, P k := Nat.rec
    ⟨α₀ + dir * (δ 0 / 2), ⟨by
      have : dir * (α₀ + dir * (δ 0 / 2) - α₀) = (dir * dir) * (δ 0 / 2) := by ring
      rw [this, hdir_sq, one_mul]; exact half_pos (hδ_pos 0), by
      have : dir * (α₀ + dir * (δ 0 / 2) - α₀) = (dir * dir) * (δ 0 / 2) := by ring
      rw [this, hdir_sq, one_mul]; linarith [hδ_pos 0]⟩⟩ (fun k pk ↦ (hex_step k pk).choose)
  let s : ℕ → ℝ := fun k ↦ (p k).1
  let J : ℕ → Set ℝ := fun k ↦ Set.Ioo (min (s k) (s (k + 1))) (max (s k) (s (k + 1)))
  have hs_anti : StrictAnti (fun k ↦ dir * (s k - α₀)) := strictAnti_nat_of_succ_lt fun k ↦ by
    have hstep := (hex_step k (p k)).choose_spec.1; change dir * (s (k + 1) - s k) < 0 at hstep
    linarith [show dir * (s (k + 1) - α₀) - dir * (s k - α₀) = dir * (s (k + 1) - s k) by ring]
  have hmem_map : ∀ (k : ℕ) (r : ℝ), r ∈ J k →
      dir * (s (k + 1) - α₀) < dir * (r - α₀) ∧ dir * (r - α₀) < dir * (s k - α₀) := by
    intro k r hr; dsimp only [J] at hr
    rcases hdir_sign with rfl | rfl
    · have hlt : s k < s (k + 1) := by have := hs_anti (Nat.lt_succ_self k); linarith
      rw [min_eq_left hlt.le, max_eq_right hlt.le] at hr
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    · have hlt : s (k + 1) < s k := by have := hs_anti (Nat.lt_succ_self k); linarith
      rw [min_eq_right hlt.le, max_eq_left hlt.le] at hr
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hJ_disj : Pairwise (Disjoint on J) := fun i j hij ↦
    Set.disjoint_left.mpr fun r hri hrj ↦ by
      rcases lt_or_gt_of_ne hij with h | h
      · linarith [(hmem_map i r hri).1, (hmem_map j r hrj).2,
          hs_anti.antitone (Nat.succ_le_of_lt h)]
      · linarith [(hmem_map j r hrj).1, (hmem_map i r hri).2,
          hs_anti.antitone (Nat.succ_le_of_lt h)]
  have hJ_bounds : ∀ (k : ℕ) (r : ℝ), r ∈ J k →
      α * (1 - 1 / 2 ^ (k + 1)) ≤ |r| ∧ |r| ≤ α * (1 + 1 / 2 ^ (k + 1)) := by
    intro k r hr
    have hpos : 0 < dir * (r - α₀) := lt_trans (p (k + 1)).2.1 (hmem_map k r hr).1
    have h1 : |r - α₀| = dir * (r - α₀) := by
      calc |r - α₀| = |dir| * |r - α₀| := by rw [hdir_abs, one_mul]
        _ = |dir * (r - α₀)| := (abs_mul dir (r - α₀)).symm
        _ = dir * (r - α₀) := abs_of_pos hpos
    have hdist : |r - α₀| ≤ δ k := by linarith [(hmem_map k r hr).2, (p k).2.2]
    have hlo1 : α - δ k ≤ |r| := by
      have htri := abs_sub_abs_le_abs_sub α₀ r; rw [abs_sub_comm] at htri
      dsimp only [α]; linarith
    have hhi1 : |r| ≤ α + δ k := by
      calc |r| = |(r - α₀) + α₀| := by ring_nf
        _ ≤ |r - α₀| + |α₀| := abs_add_le _ _
        _ ≤ δ k + α := by dsimp only [α]; linarith
        _ = α + δ k := add_comm _ _
    have hpow : δ k ≤ α * (1 / 2 ^ (k + 1)) := by
      have hp2 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
      have : 0 < (2 : ℝ) ^ (k + 1) := by positivity
      calc δ k ≤ α / 2 ^ (k + 2) := min_le_right _ _
        _ ≤ α * (1 / 2 ^ (k + 1)) := by rw [hp2]; ring_nf; gcongr; norm_num
    refine ⟨?_, ?_⟩
    · have : α * (1 - 1 / 2 ^ (k + 1)) = α - α * (1 / 2 ^ (k + 1)) := by ring
      linarith
    · have : α * (1 + 1 / 2 ^ (k + 1)) = α + α * (1 / 2 ^ (k + 1)) := by ring
      linarith
  let B : ℤ → Set ℝ
    | 0 => (⋃ k : ℕ, J k)ᶜ ∪ J 0
    | Int.ofNat (k + 1) => J (2 * k + 1)
    | Int.negSucc k => J (2 * k + 2)
  have hB0 : B 0 = (⋃ k : ℕ, J k)ᶜ ∪ J 0 := rfl
  have hBpos : ∀ k : ℕ, B (Int.ofNat (k + 1)) = J (2 * k + 1) := fun _ ↦ rfl
  have hBneg : ∀ k : ℕ, B (Int.negSucc k) = J (2 * k + 2) := fun _ ↦ rfl
  have hB_meas : ∀ n : ℤ, MeasurableSet (B n) := by
    rintro (n | k)
    · rcases n with _ | k
      · change MeasurableSet (B 0); rw [hB0]
        exact (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo).compl.union measurableSet_Ioo
      · rw [hBpos]; exact measurableSet_Ioo
    · rw [hBneg]; exact measurableSet_Ioo
  refine ⟨α, B, hB_meas, hα_bounds.1, hα_bounds.2, ?_, ?_, ?_, ?_⟩
  · have h0_disj : ∀ (n : ℤ), n ≠ 0 → Disjoint (B 0) (B n) := by
      intro n hn
      obtain ⟨m, hm_pos, hBn⟩ : ∃ m : ℕ, 0 < m ∧ B n = J m := by
        cases n with
        | ofNat ni => cases ni with
          | zero => exact absurd rfl hn
          | succ k => exact ⟨2 * k + 1, by omega, rfl⟩
        | negSucc k => exact ⟨2 * k + 2, by omega, rfl⟩
      rw [hB0, hBn, Set.disjoint_left]; rintro r (hnot | hr0) hrm
      · exact hnot (Set.mem_iUnion.mpr ⟨m, hrm⟩)
      · exact Set.disjoint_left.mp (hJ_disj (i := 0) (j := m) hm_pos.ne'.symm) hr0 hrm
    intro i j hij; change Disjoint (B i) (B j)
    by_cases hi0 : i = 0
    · subst hi0; exact h0_disj j hij.symm
    · by_cases hj0 : j = 0
      · subst hj0; exact (h0_disj i hi0).symm
      · cases i with
        | ofNat ni => cases ni with
          | zero => exact absurd rfl hi0
          | succ ki => cases j with
            | ofNat nj => cases nj with
              | zero => exact absurd rfl hj0
              | succ kj =>
                rw [hBpos, hBpos]; exact hJ_disj (i := 2 * ki + 1) (j := 2 * kj + 1)
                  (by intro h; apply hij; congr 2; omega)
            | negSucc kj =>
              rw [hBpos, hBneg]; exact hJ_disj (i := 2 * ki + 1) (j := 2 * kj + 2) (by omega)
        | negSucc ki => cases j with
          | ofNat nj => cases nj with
            | zero => exact absurd rfl hj0
            | succ kj =>
              rw [hBneg, hBpos]; exact hJ_disj (i := 2 * ki + 2) (j := 2 * kj + 1) (by omega)
          | negSucc kj =>
            rw [hBneg, hBneg]; exact hJ_disj (i := 2 * ki + 2) (j := 2 * kj + 2)
              (by intro h; apply hij; congr 1; omega)
  · ext r; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hmem : ∃ k : ℕ, r ∈ J k
    · obtain ⟨k, hk⟩ := hmem
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · cases m with
        | zero => exact ⟨0, Or.inr hk⟩
        | succ m' =>
          refine ⟨Int.negSucc m', ?_⟩; have : m' + 1 + (m' + 1) = 2 * m' + 2 := by ring
          rw [hBneg]; rwa [this] at hk
      · exact ⟨Int.ofNat (m + 1), by rw [hBpos]; exact hk⟩
    · push Not at hmem; exact ⟨0, Or.inl (by simp [hmem])⟩
  · intro n
    have hsub : ∃ m : ℕ, J m ⊆ B n := by
      cases n with
      | ofNat ni => cases ni with
        | zero => exact ⟨0, Set.subset_union_right⟩
        | succ ki => exact ⟨2 * ki + 1, Set.Subset.rfl⟩
      | negSucc ki => exact ⟨2 * ki + 2, Set.Subset.rfl⟩
    obtain ⟨m, hsub⟩ := hsub
    intro hfin; rw [specSub_def] at hfin
    apply (hex_step m (p m)).choose_spec.2; rw [specSub_def]
    exact @Submodule.finiteDimensional_of_le ℂ H₁ _ _ _ _ _ hfin
      ((A₁.realSpectralPVM hA₁).range_proj_mono hsub measurableSet_Ioo (hB_meas n))
  · intro n hn r hr
    have hsub_J : ∃ m : ℕ, n.natAbs ≤ m ∧ B n = J m := by
      cases n with
      | ofNat ni => cases ni with
        | zero => exact absurd rfl hn
        | succ ki => exact ⟨2 * ki + 1, by simp; omega, rfl⟩
      | negSucc ki => exact ⟨2 * ki + 2, by simp; omega, rfl⟩
    obtain ⟨m, hjm, hBn⟩ := hsub_J
    have hpow_le : 1 / (2 : ℝ) ^ (m + 1) ≤ 1 / (2 : ℝ) ^ (n.natAbs + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have hb := hJ_bounds m r (hBn ▸ hr)
    refine ⟨?_, ?_⟩
    · have : α * (1 - 1 / 2 ^ (n.natAbs + 1)) ≤ α * (1 - 1 / 2 ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hα.le
      linarith [hb.1]
    · have : α * (1 + 1 / 2 ^ (m + 1)) ≤ α * (1 + 1 / 2 ^ (n.natAbs + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hα.le
      linarith [hb.2]

/-- Generalized single-eigenvalue continuous-spectrum block construction: if `T` is a
self-adjoint operator on a separable infinite-dimensional Hilbert space `E` with
`σ(T) ⊆ (-b, -a) ∪ (a, b)` (`0 < a`), `σ_p(T) = {t₀}` for some `t₀ ≠ 0`, and
`dim ker(T - t₀ I) = 1`, then there exist an orthonormal basis `e : HilbertBasis ℕ ℂ E` and
bijection `σ : ℕ ≃ ℕ` such that `σ_p(permOp e σ ∘ T) = σ_p(T ∘ (permOp e σ)†) = ∅`. -/
theorem continuousCase_onePointSpectrum_block
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (hinf : ¬ FiniteDimensional ℂ E)
    {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) {a b t₀ : ℝ}
    (ha : 0 < a) (ht₀ : t₀ ≠ 0)
    (hspec : spectrum ℂ T ⊆ Complex.ofReal '' (Set.Ioo (-b) (-a) ∪ Set.Ioo a b))
    (hp : T.pointSpectrum ℂ = {(t₀ : ℂ)})
    (hdim : Module.finrank ℂ
      (LinearMap.ker ((T - (t₀ : ℂ) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E)) = 1) :
    ∃ (e : HilbertBasis ℕ ℂ E) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L T).pointSpectrum ℂ = ∅ ∧
      (T ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  let K₀ : Submodule ℂ E :=
    LinearMap.ker ((T - (t₀ : ℂ) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E)
  have hK₀_fin : FiniteDimensional ℂ K₀ :=
    Module.finite_of_finrank_pos (by rw [hdim]; exact Nat.one_pos)
  have hK₀_closed : IsClosed (K₀ : Set E) := K₀.isClosed_of_finiteDimensional
  have : CompleteSpace K₀ := hK₀_closed.completeSpace_coe
  have hK₀_eig : ∀ v ∈ K₀, T v = (t₀ : ℂ) • v :=
    fun _ hv ↦ sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
  let H₁ : Submodule ℂ E := K₀ᗮ
  have hH₁_closed : IsClosed (H₁ : Set E) := K₀.isClosed_orthogonal
  have : CompleteSpace H₁ := hH₁_closed.completeSpace_coe
  have hH₁_inv : ∀ y ∈ H₁, T y ∈ H₁ := by
    intro y hy v hv; rw [Submodule.mem_orthogonal] at hy
    calc ⟪v, T y⟫_ℂ = ⟪(T†) v, y⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left T y v).symm
      _ = ⟪T v, y⟫_ℂ := by rw [hT.adjoint_eq]
      _ = ⟪(t₀ : ℂ) • v, y⟫_ℂ := by rw [hK₀_eig v hv]
      _ = star (t₀ : ℂ) * ⟪v, y⟫_ℂ := inner_smul_left _ _ _
      _ = 0 := by rw [hy v hv, mul_zero]
  let A₁ : H₁ →L[ℂ] H₁ := restrictSA T H₁ hH₁_inv
  have hA₁ : IsSelfAdjoint A₁ := isSelfAdjoint_restrictSA hT H₁ hH₁_closed hH₁_inv
  have hK₀_sup_H₁ : K₀ ⊔ H₁ = ⊤ := by
    ext x; simp only [Submodule.mem_top, iff_true]
    obtain ⟨u, hu, w, hw, hxw⟩ := K₀.exists_add_mem_mem_orthogonal x
    rw [hxw]; exact Submodule.add_mem_sup hu hw
  have hH₁_inf : ¬ FiniteDimensional ℂ H₁ := fun hfin1 ↦ by
    have : FiniteDimensional ℂ (↥(K₀ ⊔ H₁)) := Submodule.finiteDimensional_sup K₀ H₁
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ E) := hK₀_sup_H₁ ▸ this
    exact hinf (Submodule.topEquiv (R := ℂ) (M := E)).finiteDimensional
  have hp₁ : A₁.pointSpectrum ℂ = ∅ := by
    ext μ; simp only [mem_pointSpectrum_iff_exists_ne_zero, Set.mem_empty_iff_false, iff_false,
      not_exists, not_and]
    intro y hy0 hμy
    have hTy : T y.1 = μ • y.1 := by
      have h1 := congrArg Subtype.val hμy
      simpa [A₁, restrictSA_apply] using h1
    have hμp : μ ∈ T.pointSpectrum ℂ :=
      mem_pointSpectrum_iff_exists_ne_zero.mpr ⟨y.1, Subtype.coe_ne_coe.mpr hy0, hTy⟩
    rw [hp, Set.mem_singleton_iff] at hμp
    have hyK₀ : y.1 ∈ K₀ := by
      rw [LinearMap.mem_ker]; change T y.1 - (t₀ : ℂ) • y.1 = 0; rw [hTy, hμp, sub_self]
    exact hy0 (Subtype.ext
      (inner_self_eq_zero.mp ((Submodule.mem_orthogonal K₀ y.1).mp y.2 y.1 hyK₀)))
  have hspec₁ : spectrum ℂ A₁ ⊆ Complex.ofReal '' (Set.Ioo (-b) (-a) ∪ Set.Ioo a b) := by
    intro z hz; refine hspec ?_
    by_contra hnotT; rw [spectrum.notMem_iff] at hnotT; obtain ⟨u, hu⟩ := hnotT
    have hu_eq : (↑u : E →L[ℂ] E) = z • (1 : E →L[ℂ] E) - T := by
      simpa [Algebra.algebraMap_eq_smul_one] using hu
    have hinv_H₁ : ∀ y : H₁, (↑u⁻¹ : E →L[ℂ] E) y.1 ∈ H₁ := by
      intro y
      obtain ⟨v, hv, w, hw, hvw⟩ := K₀.exists_add_mem_mem_orthogonal ((↑u⁻¹ : E →L[ℂ] E) y.1)
      have hy_eq : y.1 = (z • (1 : E →L[ℂ] E) - T) v + (z • (1 : E →L[ℂ] E) - T) w := by
        have h1 : (↑u : E →L[ℂ] E) ((↑u⁻¹ : E →L[ℂ] E) y.1) = y.1 := by
          change ((u * u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) y.1 = y.1; simp
        rw [← h1, hu_eq, hvw, map_add]
      have hTv : (z • (1 : E →L[ℂ] E) - T) v ∈ K₀ := by
        change z • v - T v ∈ K₀; rw [hK₀_eig v hv, ← sub_smul]; exact K₀.smul_mem _ hv
      have hTw : (z • (1 : E →L[ℂ] E) - T) w ∈ H₁ := by
        change z • w - T w ∈ H₁; exact H₁.sub_mem (H₁.smul_mem _ hw) (hH₁_inv w hw)
      have hTv_H₁ : (z • (1 : E →L[ℂ] E) - T) v ∈ H₁ := by
        rw [show (z • (1 : E →L[ℂ] E) - T) v = y.1 - (z • (1 : E →L[ℂ] E) - T) w from
          eq_sub_of_add_eq hy_eq.symm]; exact H₁.sub_mem y.2 hTw
      have hTv0 : (z • (1 : E →L[ℂ] E) - T) v = 0 :=
        inner_self_eq_zero.mp ((Submodule.mem_orthogonal K₀ _).mp hTv_H₁ _ hTv)
      have hv0 : v = 0 := by
        have h1 : (↑u⁻¹ : E →L[ℂ] E) ((↑u : E →L[ℂ] E) v) = v := by
          change ((u⁻¹ * u : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) v = v; simp
        rw [← h1, hu_eq, hTv0, map_zero]
      rw [hvw, hv0, zero_add]; exact hw
    apply hz; rw [resolventSet]
    let u₁ : H₁ →L[ℂ] H₁ :=
      { toFun := fun y ↦ ⟨(↑u⁻¹ : E →L[ℂ] E) y.1, hinv_H₁ y⟩
        map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1)
        cont := ((↑u⁻¹ : E →L[ℂ] E).continuous.comp continuous_subtype_val).subtype_mk _ }
    refine ⟨⟨algebraMap ℂ (H₁ →L[ℂ] H₁) z - A₁, u₁, ?_, ?_⟩, rfl⟩
    · ext y
      have h1 : (↑u : E →L[ℂ] E) ((↑u⁻¹ : E →L[ℂ] E) y.1) = y.1 := by
        change ((u * u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) y.1 = y.1; simp
      rw [hu_eq] at h1
      change ((z • (1 : H₁ →L[ℂ] H₁) - A₁) (u₁ y) : E) = y.1
      simpa [A₁, u₁, restrictSA_apply] using h1
    · ext y
      have h1 : (↑u⁻¹ : E →L[ℂ] E) ((↑u : E →L[ℂ] E) y.1) = y.1 := by
        change ((u⁻¹ * u : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) y.1 = y.1; simp
      rw [hu_eq] at h1
      change (u₁ ((z • (1 : H₁ →L[ℂ] H₁) - A₁) y) : E) = y.1
      simpa [A₁, u₁, restrictSA_apply] using h1
  obtain ⟨α, B, hB_meas, hα_lo, _hα_hi, hB_disj, hB_union, hB_inf, hB_bounds⟩ :=
    exists_bilateral_pvm_partition hH₁_inf hA₁ hp₁ ha hspec₁
  have hα : 0 < α := lt_trans ha hα_lo
  let M₁ : ℤ → Submodule ℂ H₁ := fun n ↦ specSub A₁ hA₁ (B n) (hB_meas n)
  let W : ℤ → Submodule ℂ E := fun n ↦
    if n = 0 then K₀ ⊔ (M₁ 0).map H₁.subtype else (M₁ n).map H₁.subtype
  have hW0 : W 0 = K₀ ⊔ (M₁ 0).map H₁.subtype := rfl
  have hW_ne0 : ∀ {n : ℤ}, n ≠ 0 → W n = (M₁ n).map H₁.subtype := fun hn ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h hn
  have hM₁_map_closed : ∀ n : ℤ, IsClosed (((M₁ n).map H₁.subtype : Submodule ℂ E) : Set E) :=
    fun n ↦ isClosed_map_subtype (isClosed_specSub A₁ hA₁ (B n) (hB_meas n))
  have hW_closed : ∀ n : ℤ, IsClosed (W n : Set E) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; rw [hW0]
      refine isClosed_sup_of_orthogonal hK₀_closed (hM₁_map_closed 0) fun u hu v hv ↦ ?_
      obtain ⟨w, _, rfl⟩ := Submodule.mem_map.mp hv
      exact (Submodule.mem_orthogonal K₀ w.1).mp w.2 u hu
    · rw [hW_ne0 hn]; exact hM₁_map_closed n
  have hM₁_orth :
      ∀ i j : ℤ, i ≠ j → ∀ u : H₁, u ∈ M₁ i → ∀ v : H₁, v ∈ M₁ j → ⟪u, v⟫_ℂ = 0 := by
    intro i j hij u hu v hv
    dsimp only [M₁] at hu hv; rw [specSub_def] at hu hv
    rw [← ((A₁.realSpectralPVM hA₁).mem_range_proj_iff (hB_meas i) u).mp hu,
      ← ((A₁.realSpectralPVM hA₁).mem_range_proj_iff (hB_meas j) v).mp hv]
    calc ⟪(A₁.realSpectralPVM hA₁).proj (B i) (hB_meas i) u,
          (A₁.realSpectralPVM hA₁).proj (B j) (hB_meas j) v⟫_ℂ
        = ⟪u, (A₁.realSpectralPVM hA₁).proj (B i) (hB_meas i)
            ((A₁.realSpectralPVM hA₁).proj (B j) (hB_meas j) v)⟫_ℂ :=
          ((A₁.realSpectralPVM hA₁).isSelfAdjoint_proj (B i) (hB_meas i)).isSymmetric u _
      _ = 0 := by
          rw [← mul_apply_eq_comp,
            (A₁.realSpectralPVM hA₁).proj_mul_eq_zero_of_disjoint (hB_meas i) (hB_meas j)
              (hB_disj hij), zero_apply, inner_zero_right]
  have hW_orth : ∀ i j : ℤ, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℂ = 0 := by
    intro i j hij u hu v hv
    have h0 : ∀ (m : ℤ), m ≠ 0 → ∀ u₀ ∈ W 0, ∀ vₘ ∈ W m, ⟪u₀, vₘ⟫_ℂ = 0 := by
      intro m hm u₀ hu₀ vₘ hvₘ; rw [hW0] at hu₀; rw [hW_ne0 hm] at hvₘ
      obtain ⟨wₘ, hwₘ, rfl⟩ := Submodule.mem_map.mp hvₘ
      obtain ⟨a₀, ha₀, b₀, hb₀, rfl⟩ := Submodule.mem_sup.mp hu₀
      obtain ⟨w₀, hw₀, rfl⟩ := Submodule.mem_map.mp hb₀
      simp only [Submodule.subtype_apply]
      rw [inner_add_left, (Submodule.mem_orthogonal K₀ wₘ.1).mp wₘ.2 a₀ ha₀, zero_add]
      exact hM₁_orth 0 m hm.symm w₀ hw₀ wₘ hwₘ
    by_cases hi0 : i = 0
    · subst hi0; exact h0 j hij.symm u hu v hv
    · by_cases hj0 : j = 0
      · subst hj0; rw [← inner_conj_symm, h0 i hi0 v hv u hu, map_zero]
      · rw [hW_ne0 hi0] at hu; rw [hW_ne0 hj0] at hv
        obtain ⟨wu, hwu, rfl⟩ := Submodule.mem_map.mp hu
        obtain ⟨wv, hwv, rfl⟩ := Submodule.mem_map.mp hv
        exact hM₁_orth i j hij wu hwu wv hwv
  have hW_dense : (⨆ n : ℤ, W n).topologicalClosure = ⊤ := by
    rw [Submodule.eq_top_iff']; intro x
    obtain ⟨u, hu, w, hw, hxw⟩ := K₀.exists_add_mem_mem_orthogonal x
    let w' : H₁ := ⟨w, hw⟩; let eZ : ℕ ≃ ℤ := Equiv.intEquivNat.symm
    have hw_sum : HasSum
        (fun n : ℤ ↦ ((A₁.realSpectralPVM hA₁).proj (B n) (hB_meas n) w' : E)) w := by
      have h1 := (A₁.realSpectralPVM hA₁).hasSum_proj_of_pairwise_disjoint
        (fun k ↦ hB_meas (eZ k)) (fun k l hkl ↦ hB_disj (eZ.injective.ne hkl)) w'
      have huniv_eq : (⋃ k, B (eZ k)) = Set.univ := by
        ext r; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hB_union.symm ▸ trivial : r ∈ ⋃ n, B n)
        exact ⟨eZ.symm n, by simpa using hn⟩
      have huniv : (A₁.realSpectralPVM hA₁).proj (⋃ k, B (eZ k))
          (MeasurableSet.iUnion fun k ↦ hB_meas (eZ k)) w' = w' := by
        rw [(A₁.realSpectralPVM hA₁).proj_congr huniv_eq
          (MeasurableSet.iUnion fun k ↦ hB_meas (eZ k)) MeasurableSet.univ,
          (A₁.realSpectralPVM hA₁).proj_univ]; rfl
      rw [huniv] at h1
      exact (eZ.hasSum_iff (f := fun n : ℤ ↦
        ((A₁.realSpectralPVM hA₁).proj (B n) (hB_meas n) w' : E))).mp (H₁.subtypeL.hasSum h1)
    have hmem_clo : w ∈ (⨆ n : ℤ, W n).topologicalClosure := by
      refine (⨆ n : ℤ, W n).isClosed_topologicalClosure.mem_of_tendsto hw_sum
        (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun n _ ↦
          subset_closure (Submodule.mem_iSup_of_mem n ?_))
      have hmem_M₁ : ((A₁.realSpectralPVM hA₁).proj (B n) (hB_meas n) w' : E) ∈
          (M₁ n).map H₁.subtype := by
        refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
        dsimp only [M₁]; rw [specSub_def]; exact LinearMap.mem_range_self _ w'
      by_cases hn : n = 0
      · subst hn; rw [hW0]; exact Submodule.mem_sup_right hmem_M₁
      · rw [hW_ne0 hn]; exact hmem_M₁
    rw [hxw]; refine (⨆ n : ℤ, W n).topologicalClosure.add_mem
      (subset_closure (Submodule.mem_iSup_of_mem 0 ?_)) hmem_clo
    rw [hW0]; exact Submodule.mem_sup_left hu
  have hW_inv : ∀ n : ℤ, ∀ x ∈ W n, T x ∈ W n := by
    intro n x hx
    by_cases hn : n = 0
    · subst hn; rw [hW0] at hx ⊢
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hb; rw [map_add, hK₀_eig a ha]
      refine Submodule.add_mem_sup (K₀.smul_mem _ ha) (Submodule.mem_map.mpr ⟨A₁ w, ?_, ?_⟩)
      · dsimp only [M₁] at hw ⊢; rw [specSub_def] at hw ⊢
        exact apply_mem_range_realSpectralPVM_proj hA₁ (hB_meas 0) hw
      · exact restrictSA_apply T H₁ hH₁_inv w
    · rw [hW_ne0 hn] at hx ⊢; obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
      refine Submodule.mem_map.mpr ⟨A₁ w, ?_, restrictSA_apply T H₁ hH₁_inv w⟩
      dsimp only [M₁] at hw ⊢; rw [specSub_def] at hw ⊢
      exact apply_mem_range_realSpectralPVM_proj hA₁ (hB_meas n) hw
  have hW_inf : ∀ n : ℤ, ¬ FiniteDimensional ℂ (W n) := by
    have hmap_inf : ∀ (n : ℤ), ¬ FiniteDimensional ℂ ((M₁ n).map H₁.subtype) := fun n hfin ↦
      hB_inf n (Submodule.equivMapOfInjective H₁.subtype
        (LinearMap.ker_eq_bot.mp (Submodule.ker_subtype H₁)) (M₁ n)).symm.finiteDimensional
    intro n; by_cases hn : n = 0
    · subst hn; rw [hW0]
      exact fun hfin ↦
        hmap_inf 0 (@Submodule.finiteDimensional_of_le ℂ E _ _ _ _ _ hfin le_sup_right)
    · rw [hW_ne0 hn]; exact hmap_inf n
  let lo : ℕ → ℝ := fun j ↦ α * (1 - 1 / 2 ^ (j + 2))
  let hi : ℕ → ℝ := fun j ↦ α * (1 + 1 / 2 ^ (j + 2))
  have hlo_pos : ∀ j : ℕ, 0 < lo j := fun j ↦ by
    have : 1 / (2 : ℝ) ^ (j + 2) ≤ 1 / 4 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
        (by omega))
    dsimp only [lo]; nlinarith
  have hlo_le_hi : ∀ j : ℕ, lo j ≤ hi j := fun j ↦ by
    have : 0 < 1 / (2 : ℝ) ^ (j + 2) := by positivity
    dsimp only [lo, hi]; nlinarith
  let m₀ : ℝ := min a |t₀|
  have hm₀ : 0 < m₀ := lt_min ha (abs_pos.mpr ht₀)
  have hW0_bounds : ∀ x ∈ W 0, m₀ * ‖x‖ ≤ ‖T x‖ := by
    intro x hx; rw [hW0] at hx
    obtain ⟨u, hu, w_sub, hw_sub, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hw_sub; simp only [Submodule.subtype_apply]
    have hw_inter : w ∈ specSub A₁ hA₁ (B 0 ∩ (Set.Ioo (-b) (-a) ∪ Set.Ioo a b))
        ((hB_meas 0).inter (measurableSet_Ioo.union measurableSet_Ioo)) := by
      have hid := realSpectralPVM_proj_eq_id_of_spectrum_subset hA₁
        (measurableSet_Ioo.union measurableSet_Ioo) hspec₁
      dsimp only [M₁] at hw; rw [specSub_def] at hw ⊢
      rw [(A₁.realSpectralPVM hA₁).mem_range_proj_iff
        ((hB_meas 0).inter (measurableSet_Ioo.union measurableSet_Ioo)),
        ← (A₁.realSpectralPVM hA₁).proj_inter (B 0) (Set.Ioo (-b) (-a) ∪ Set.Ioo a b)
          (hB_meas 0) (measurableSet_Ioo.union measurableSet_Ioo),
        mul_apply_eq_comp, hid, ContinuousLinearMap.id_apply,
        ((A₁.realSpectralPVM hA₁).mem_range_proj_iff (hB_meas 0) w).mp hw]
    have hsub_ab : ∀ r ∈ B 0 ∩ (Set.Ioo (-b) (-a) ∪ Set.Ioo a b), a ≤ |r| := by
      rintro r ⟨_, hneg | hpos⟩
      · have : |r| = -r := abs_of_neg (by linarith [hneg.2])
        linarith [hneg.2]
      · have : |r| = r := abs_of_pos (lt_trans ha hpos.1)
        linarith [hpos.1]
    rw [specSub_def] at hw_inter
    have hw_lo := le_norm_apply_of_mem_range_realSpectralPVM_subset hA₁ _ ha.le
      hsub_ab hw_inter
    have hu_norm : ‖T u‖ = |t₀| * ‖u‖ := by
      rw [hK₀_eig u hu, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hsq_x : ‖u + w.1‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
      have horth : ⟪u, w.1⟫_ℂ = 0 := (Submodule.mem_orthogonal K₀ w.1).mp w.2 u hu
      simp only [sq]; exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u w.1 horth
    have hsq_Tx : ‖T (u + w.1)‖ ^ 2 = ‖T u‖ ^ 2 + ‖A₁ w‖ ^ 2 := by
      have horth2 : ⟪T u, T w.1⟫_ℂ = 0 := by
        have hTu : T u ∈ K₀ := by rw [hK₀_eig u hu]; exact K₀.smul_mem _ hu
        exact (Submodule.mem_orthogonal K₀ (T w.1)).mp (hH₁_inv w.1 w.2) (T u) hTu
      have hA₁w : ‖T w.1‖ = ‖A₁ w‖ := by
        change ‖T w.1‖ = ‖(A₁ w : E)‖
        rw [restrictSA_apply]
      rw [map_add, ← hA₁w]; simp only [sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (T u) (T w.1) horth2
    have hu_sq : (m₀ * ‖u‖) ^ 2 ≤ (|t₀| * ‖u‖) ^ 2 := by
      simp only [sq]; exact mul_self_le_mul_self (by positivity)
        (mul_le_mul_of_nonneg_right (min_le_right a |t₀|) (norm_nonneg u))
    have hw_sq : (m₀ * ‖w‖) ^ 2 ≤ ‖A₁ w‖ ^ 2 := by
      simp only [sq]; exact mul_self_le_mul_self (by positivity)
        (le_trans (mul_le_mul_of_nonneg_right (min_le_left a |t₀|) (norm_nonneg w)) hw_lo)
    have hsq : (m₀ * ‖u + w.1‖) ^ 2 ≤ ‖T (u + w.1)‖ ^ 2 := by
      rw [mul_pow, hsq_x, hsq_Tx, hu_norm]; linarith
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  have hWn_bounds : ∀ (n : ℤ), n ≠ 0 → ∀ x ∈ W n,
      lo (n.natAbs - 1) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ hi (n.natAbs - 1) * ‖x‖ := by
    intro n hn x hx; rw [hW_ne0 hn] at hx; obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
    dsimp only [M₁] at hw; rw [specSub_def] at hw
    have hnat : n.natAbs - 1 + 2 = n.natAbs + 1 := by
      have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn; omega
    have hTw : ‖T w.1‖ = ‖A₁ w‖ := by
      change ‖T w.1‖ = ‖(A₁ w : E)‖
      rw [restrictSA_apply]
    simp only [Submodule.subtype_apply, hTw, Submodule.norm_coe]
    refine ⟨le_norm_apply_of_mem_range_realSpectralPVM_subset hA₁ (hB_meas n)
        (hlo_pos (n.natAbs - 1)).le (fun r hr ↦ by
          have := (hB_bounds n hn r hr).1; dsimp only [lo]; rwa [hnat]) hw,
      norm_apply_le_of_mem_range_realSpectralPVM_subset hA₁ (hB_meas n)
        (le_trans (hlo_pos (n.natAbs - 1)).le (hlo_le_hi (n.natAbs - 1))) (fun r hr ↦ by
          have := (hB_bounds n hn r hr).2; dsimp only [hi]; rwa [hnat]) hw⟩
  have : ∀ n : ℤ, CompleteSpace (W n) := fun n ↦ (hW_closed n).completeSpace_coe
  let b_blk : ∀ n : ℤ, HilbertBasis ℕ ℂ (W n) := fun n ↦
    Classical.choice (nonempty_hilbertBasis_nat_of_separable_infiniteDimensional (hW_inf n))
  have hpow_step : ∀ j : ℕ, 1 / (2 : ℝ) ^ (j + 2) ≤ 1 / (2 : ℝ) ^ (j + 1) := fun j ↦
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  exact exists_permOp_of_bilateral_blocks_empty_pointSpectrum
    hT W hW_closed hW_orth hW_dense hW_inv b_blk hα hm₀ lo hi hlo_pos hlo_le_hi
    (fun ε hε ↦ claim1_prod_bounds hα (fun j ↦
      ⟨mul_le_mul_of_nonneg_left (by linarith [hpow_step j]) hα.le,
       mul_le_of_le_one_right hα.le (sub_le_self 1 (by positivity))⟩) hε)
    (fun ε hε ↦ claim1_prod_bounds_of_ge hα (fun j ↦
      ⟨le_mul_of_one_le_right hα.le (le_add_of_nonneg_right (by positivity)),
       mul_le_mul_of_nonneg_left (by linarith [hpow_step j]) hα.le⟩) hε)
    hW0_bounds
    (fun k x hx ↦ hWn_bounds (Int.ofNat (k + 1)) (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k)) x hx)
    (fun k x hx ↦ hWn_bounds (Int.negSucc k) (Int.negSucc_ne_zero k) x hx)

/-- Continuous case with a single simple eigenvalue on a positive spectral band: if `A` is a
self-adjoint operator on a separable infinite-dimensional Hilbert space with `σ(A) ⊆ (m, M)`
(`0 < m < M`) and `σ_p(A) = {t₀}` (`t₀ ∈ (m, M)`, `dim ker(t₀ I - A) = 1`), then there exists a
unitary spread `U` such that `σ_p(U A) = σ_p(A U^*) = ∅`. -/
theorem continuousCase_onePointSpectrum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {m M t₀ : ℝ}
    (hm : 0 < m) (ht₀ : t₀ ∈ Set.Ioo m M)
    (hspec : spectrum ℂ A ⊆ Complex.ofReal '' Set.Ioo m M)
    (hp : A.pointSpectrum ℂ = {(t₀ : ℂ)})
    (hdim : Module.finrank ℂ
      (LinearMap.ker ((A - (t₀ : ℂ) • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)) = 1) :
    ∃ U : H →L[ℂ] H,
      IsUnitarySpread U ∧
      (U ∘L A).pointSpectrum ℂ = ∅ ∧
      (A ∘L U†).pointSpectrum ℂ = ∅ := by
  obtain ⟨e, σ, hp_left, hp_right⟩ := continuousCase_onePointSpectrum_block hinf hA hm
    (lt_trans hm ht₀.1).ne'
    (fun z hz ↦ by obtain ⟨r, hr, rfl⟩ := hspec hz; exact ⟨r, Or.inr hr, rfl⟩) hp hdim
  exact ⟨permOp e σ, isUnitarySpread_permOp e σ, hp_left, hp_right⟩

/-- Negative-interval variant of `continuousCase_onePointSpectrum`: if `A` is self-adjoint
with `σ(A) ⊆ (-M, -m)` (`0 < m < M`) and `σ_p(A) = {-t₀}` (`t₀ ∈ (m, M)`,
`dim ker(-t₀ I - A) = 1`), then there exists a unitary spread `U` such that
`σ_p(U A) = σ_p(A U^*) = ∅`. -/
theorem continuousCase_onePointSpectrum_neg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {m M t₀ : ℝ}
    (hm : 0 < m) (ht₀ : t₀ ∈ Set.Ioo m M)
    (hspec : spectrum ℂ A ⊆ Complex.ofReal '' Set.Ioo (-M) (-m))
    (hp : A.pointSpectrum ℂ = {((-t₀ : ℝ) : ℂ)})
    (hdim : Module.finrank ℂ
      (LinearMap.ker ((A - ((-t₀ : ℝ) : ℂ) • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)) = 1) :
    ∃ U : H →L[ℂ] H,
      IsUnitarySpread U ∧
      (U ∘L A).pointSpectrum ℂ = ∅ ∧
      (A ∘L U†).pointSpectrum ℂ = ∅ := by
  obtain ⟨e, σ, hp_left, hp_right⟩ := continuousCase_onePointSpectrum_block hinf hA hm
    (neg_ne_zero.mpr (lt_trans hm ht₀.1).ne')
    (fun z hz ↦ by obtain ⟨r, hr, rfl⟩ := hspec hz; exact ⟨r, Or.inl hr, rfl⟩) hp hdim
  exact ⟨permOp e σ, isUnitarySpread_permOp e σ, hp_left, hp_right⟩

end OnePointSpectrumLemma

end

end Papers.arxiv_1204_4232
