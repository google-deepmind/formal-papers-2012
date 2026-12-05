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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_1210_4440.Defs

/-!
# Inclusion Theorems Between Generalized, Partial, and Harmonic Variation Classes

This module formalizes the inclusion theorems from Section 1 and Section 2 of
U. Goginava and A. Sahakian, *"On the convergence of multiple Fourier series of functions of
bounded partial generalized variation"* (`arXiv:1210.4440v1`):

* Sequence comparison inequalities (`indexSetVariation_le_of_inv_le`, `bvLambda_subset_of_le`,
  `pbvLambda_subset_of_le`) and equivalence with Hardy's $BV$ and $PBV$ classes for bounded
  positive sequences (`bvLambda_eq_bvHardy_of_bounds`, `pbvLambda_eq_pbvHardy_of_bounds`,
  `main.tex`, lines 184–186).
* **Theorem A(2)** ($\supseteq$ direction: `IsLittleOHarmonic`,
  `iUnion_bvLambda_isLittleOHarmonic_subset_cvH`, `main.tex`, lines 218–220):
  Bakhvalov's inclusion $\bigcup_{\gamma_n = o(n)} BV_\Gamma \subseteq CV_H$.
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset LambdaVariation
open scoped ENNReal

/-! ## Sequence Comparison and Equivalence with Hardy Variation -/

private theorem inv_le_mul_inv_of_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    b⁻¹ ≤ c * a⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ ha, ← div_eq_inv_mul, div_le_iff₀ hb]
  linarith

private theorem nonneg_and_pos_of_pos_le_mul {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : a ≤ c * b) : 0 ≤ c ∧ 0 < b := by
  have hb_pos : 0 < b := by
    rcases hb.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, mul_zero] at h; linarith
    · exact hpos
  exact ⟨nonneg_of_mul_nonneg_left (ha.le.trans h) hb_pos, hb_pos⟩

private theorem variationFiniteSum_le_of_inv_le {d : ℕ} {Λ Γ : Fin d → ℕ → ℝ}
    {α : Finset (Fin d)} {c : Fin d → ℝ}
    (hc : ∀ j ∈ α, 0 ≤ c j)
    (hinv : ∀ j ∈ α, ∀ s ≥ 1, |Λ j s|⁻¹ ≤ c j * |Γ j s|⁻¹)
    (f : (Fin d → ℝ) → ℝ) (m : Fin d → ℕ)
    (a b : ∀ j : Fin d, Fin (m j) → ℝ) (x : Fin d → ℝ) :
    variationFiniteSum Λ α f m a b x ≤
      (∏ j ∈ α, ENNReal.ofReal (c j)) * variationFiniteSum Γ α f m a b x := by
  change LambdaVariation.variationFiniteSum Λ α f m a b x ≤
      (∏ j ∈ α, ENNReal.ofReal (c j)) * LambdaVariation.variationFiniteSum Γ α f m a b x
  rw [LambdaVariation.variationFiniteSum_def, LambdaVariation.variationFiniteSum_def,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  have h_step : ∀ j ∈ α, |Λ j (g j + 1)|⁻¹ ≤ c j * |Γ j (g j + 1)|⁻¹ :=
    fun j hj ↦ hinv j hj (g j + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have hprod_le :
      (∏ j ∈ α, |Λ j (g j + 1)|)⁻¹ ≤
        (∏ j ∈ α, c j) * (∏ j ∈ α, |Γ j (g j + 1)|)⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    gcongr with j hj
    exact h_step j hj
  have hmul :
      |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| /
          (∏ j ∈ α, |Λ j (g j + 1)|) ≤
        (∏ j ∈ α, c j) *
          (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| /
            (∏ j ∈ α, |Γ j (g j + 1)|)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
  have hc_prod_nonneg : 0 ≤ ∏ j ∈ α, c j := Finset.prod_nonneg hc
  calc
    ENNReal.ofReal
        (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| /
          ∏ j ∈ α, |Λ j (g j + 1)|) ≤
      ENNReal.ofReal
        ((∏ j ∈ α, c j) *
          (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| /
            ∏ j ∈ α, |Γ j (g j + 1)|)) :=
      ENNReal.ofReal_le_ofReal hmul
    _ = ENNReal.ofReal (∏ j ∈ α, c j) *
        ENNReal.ofReal
          (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| /
            ∏ j ∈ α, |Γ j (g j + 1)|) :=
      ENNReal.ofReal_mul hc_prod_nonneg
    _ = (∏ j ∈ α, ENNReal.ofReal (c j)) *
        ENNReal.ofReal
          (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| /
            ∏ j ∈ α, |Γ j (g j + 1)|) := by
      rw [ENNReal.ofReal_prod_of_nonneg hc]

/-- Pointwise comparison of inverse weights $|{\Lambda_j(s)}|^{-1} \le c_j |{\Gamma_j(s)}|^{-1}$
for $s \ge 1$ scales the index-set variation $V^\alpha_\Lambda(f)$ by at most
$\prod_{j \in \alpha} c_j$. -/
theorem indexSetVariation_le_of_inv_le {d : ℕ} {Λ Γ : Fin d → ℕ → ℝ}
    {α : Finset (Fin d)} {c : Fin d → ℝ}
    (hc : ∀ j ∈ α, 0 ≤ c j)
    (hinv : ∀ j ∈ α, ∀ s ≥ 1, |Λ j s|⁻¹ ≤ c j * |Γ j s|⁻¹)
    (f : (Fin d → ℝ) → ℝ) :
    indexSetVariation Λ α f ≤
      (∏ j ∈ α, ENNReal.ofReal (c j)) * indexSetVariation Γ α f := by
  change LambdaVariation.indexSetVariation Λ α f ≤
      (∏ j ∈ α, ENNReal.ofReal (c j)) * LambdaVariation.indexSetVariation Γ α f
  rw [LambdaVariation.indexSetVariation_def, LambdaVariation.indexSetVariation_def,
    ENNReal.mul_iSup]
  refine iSup_mono fun x ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun _ ↦ ?_
  rw [sliceVariation_def, sliceVariation_def, ENNReal.mul_iSup]
  refine iSup_mono fun m ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun a ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun b ↦ ?_
  rw [ENNReal.mul_iSup]
  exact iSup_mono fun _ ↦ variationFiniteSum_le_of_inv_le hc hinv f m a b x

/-- If $0 < |\Gamma(s)| \le C |\Lambda(s)|$ for all $s \ge 1$, then $BV_\Gamma \subseteq BV_\Lambda$
(`main.tex`, lines 184–186). -/
theorem bvLambda_subset_of_le {d : ℕ} {Γ Λ : ℕ → ℝ} {C : ℝ}
    (hΓ : ∀ s ≥ 1, 0 < |Γ s|) (hle : ∀ s ≥ 1, |Γ s| ≤ C * |Λ s|) :
    BVLambda d Γ ⊆ BVLambda d Λ := by
  intro f hf
  rw [mem_bvLambda_iff_forall_nonempty] at hf ⊢
  have hC : 0 ≤ C :=
    (nonneg_and_pos_of_pos_le_mul (hΓ 1 le_rfl) (abs_nonneg _) (hle 1 le_rfl)).1
  have hinv : ∀ s ≥ 1, |Λ s|⁻¹ ≤ C * |Γ s|⁻¹ := fun s hs ↦
    inv_le_mul_inv_of_le (hΓ s hs)
      (nonneg_and_pos_of_pos_le_mul (hΓ s hs) (abs_nonneg _) (hle s hs)).2 (hle s hs)
  intro α hα
  refine lt_of_le_of_lt
    (indexSetVariation_le_of_inv_le (Γ := fun _ ↦ Γ) (c := fun _ ↦ C)
      (fun _ _ ↦ hC) (fun _ _ ↦ hinv) f) ?_
  refine ENNReal.mul_lt_top ?_ (hf α hα)
  rw [Finset.prod_const]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

/-- If $0 < |\Gamma(s)| \le C |\Lambda(s)|$ for all $s \ge 1$, then
$PBV_\Gamma \subseteq PBV_\Lambda$ (`main.tex`, lines 184–186). -/
theorem pbvLambda_subset_of_le {d : ℕ} {Γ Λ : ℕ → ℝ} {C : ℝ}
    (hΓ : ∀ s ≥ 1, 0 < |Γ s|) (hle : ∀ s ≥ 1, |Γ s| ≤ C * |Λ s|) :
    PBVLambda d Γ ⊆ PBVLambda d Λ := by
  intro f hf
  rw [mem_pbvLambda_iff_forall] at hf ⊢
  have hC : 0 ≤ C :=
    (nonneg_and_pos_of_pos_le_mul (hΓ 1 le_rfl) (abs_nonneg _) (hle 1 le_rfl)).1
  have hinv : ∀ s ≥ 1, |Λ s|⁻¹ ≤ C * |Γ s|⁻¹ := fun s hs ↦
    inv_le_mul_inv_of_le (hΓ s hs)
      (nonneg_and_pos_of_pos_le_mul (hΓ s hs) (abs_nonneg _) (hle s hs)).2 (hle s hs)
  intro i
  refine lt_of_le_of_lt
    (indexSetVariation_le_of_inv_le (Γ := fun _ ↦ Γ) (c := fun _ ↦ C)
      (fun _ _ ↦ hC) (fun _ _ ↦ hinv) f) ?_
  refine ENNReal.mul_lt_top ?_ (hf i)
  rw [Finset.prod_const]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

/-- If $0 < c \le |\Lambda(s)| \le C$ for all $s \ge 1$, then $BV_\Lambda$ coincides with Hardy's
class $BV$ (`main.tex`, lines 184–186). -/
theorem bvLambda_eq_bvHardy_of_bounds {d : ℕ} {Λ : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hlower : ∀ s ≥ 1, c ≤ |Λ s|) (hupper : ∀ s ≥ 1, |Λ s| ≤ C) :
    BVLambda d Λ = BVHardy d := by
  change BVLambda d Λ = LambdaVariation.BVHardy d
  rw [bvHardy_def]
  refine Set.Subset.antisymm ?_ ?_
  · refine bvLambda_subset_of_le (C := C) (fun s hs ↦ hc.trans_le (hlower s hs)) (fun s hs ↦ ?_)
    simpa [hardySeq_apply] using hupper s hs
  · refine bvLambda_subset_of_le (C := c⁻¹) (fun s _ ↦ by simp [hardySeq_apply]) (fun s hs ↦ ?_)
    simp only [hardySeq_apply, abs_one]
    exact (inv_mul_cancel₀ hc.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (hlower s hs) (by positivity))

/-- If $0 < c \le |\Lambda(s)| \le C$ for all $s \ge 1$, then $PBV_\Lambda$ coincides with
Goginava's class $PBV$ (`main.tex`, lines 184–186). -/
theorem pbvLambda_eq_pbvHardy_of_bounds {d : ℕ} {Λ : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hlower : ∀ s ≥ 1, c ≤ |Λ s|) (hupper : ∀ s ≥ 1, |Λ s| ≤ C) :
    PBVLambda d Λ = PBVHardy d := by
  change PBVLambda d Λ = LambdaVariation.PBVHardy d
  rw [pbvHardy_def]
  refine Set.Subset.antisymm ?_ ?_
  · refine pbvLambda_subset_of_le (C := C) (fun s hs ↦ hc.trans_le (hlower s hs)) (fun s hs ↦ ?_)
    simpa [hardySeq_apply] using hupper s hs
  · refine pbvLambda_subset_of_le (C := c⁻¹) (fun s _ ↦ by simp [hardySeq_apply]) (fun s hs ↦ ?_)
    simp only [hardySeq_apply, abs_one]
    exact (inv_mul_cancel₀ hc.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (hlower s hs) (by positivity))

/-! ## Theorem A(2): Bakhvalov's Inclusion $\bigcup_{\gamma_n = o(n)} BV_\Gamma \subseteq CV_H$ -/

/-- A positive weight sequence $\Gamma = \{\gamma_n\}_{n=1}^\infty$ satisfies $\gamma_n = o(n)$ as
$n \to \infty$ (`main.tex`, lines 219–220 and 243–244). -/
def IsLittleOHarmonic (Γ : ℕ → ℝ) : Prop :=
  (∀ n ≥ 1, 0 < Γ n) ∧ Tendsto (fun n : ℕ ↦ Γ n / (n : ℝ)) atTop (𝓝 0)

theorem isLittleOHarmonic_def (Γ : ℕ → ℝ) :
    IsLittleOHarmonic Γ ↔
      (∀ n ≥ 1, 0 < Γ n) ∧ Tendsto (fun n : ℕ ↦ Γ n / (n : ℝ)) atTop (𝓝 0) := by
  rfl

private theorem exists_upper_bound_of_isLittleOHarmonic {Γ : ℕ → ℝ}
    (hΓ : IsLittleOHarmonic Γ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s ≥ 1, Γ s ≤ M * (s : ℝ) := by
  have h_ev : ∀ᶠ s : ℕ in atTop, Γ s / (s : ℝ) < 1 :=
    (Tendsto.eventually_lt_const zero_lt_one hΓ.2)
  rw [Filter.eventually_atTop] at h_ev
  rcases h_ev with ⟨S, hS⟩
  let M : ℝ := 1 + ∑ r ∈ Finset.range (S + 1), |Γ r|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ r ∈ Finset.range (S + 1), |Γ r| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  refine ⟨M, hM_pos, fun s hs ↦ ?_⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hM_ge_one : 1 ≤ M := by
    have : 0 ≤ ∑ r ∈ Finset.range (S + 1), |Γ r| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  by_cases hsS : S ≤ s
  · have hlt : Γ s < 1 * (s : ℝ) := (div_lt_iff₀ hs_pos).mp (hS s hsS)
    exact hlt.le.trans (mul_le_mul_of_nonneg_right hM_ge_one hs_pos.le)
  · have hmem : s ∈ Finset.range (S + 1) := Finset.mem_range.mpr (by omega)
    have hle_sum : Γ s ≤ ∑ r ∈ Finset.range (S + 1), |Γ r| :=
      (le_abs_self _).trans
        (Finset.single_le_sum (f := fun r ↦ |Γ r|) (fun _ _ ↦ abs_nonneg _) hmem)
    have hle_M : Γ s ≤ M * 1 := by linarith
    have hs_one : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    exact hle_M.trans (mul_le_mul_of_nonneg_left hs_one hM_pos.le)

private theorem eventually_shift_inv_le_of_isLittleOHarmonic {Γ : ℕ → ℝ}
    (hΓ : IsLittleOHarmonic Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N ≥ 1, ∀ n ≥ N, ∀ s ≥ 1,
      |shiftSeq harmonicSeq n s|⁻¹ ≤ ε * |Γ s|⁻¹ := by
  have h_ev : ∀ᶠ s : ℕ in atTop, Γ s / (s : ℝ) < ε :=
    Tendsto.eventually_lt_const hε hΓ.2
  rw [Filter.eventually_atTop] at h_ev
  rcases h_ev with ⟨S, hS⟩
  let B : ℝ := 1 + ∑ r ∈ Finset.range (S + 1), |Γ r|
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ r ∈ Finset.range (S + 1), |Γ r| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  rcases exists_nat_ge (B / ε) with ⟨N₀, hN₀⟩
  let N : ℕ := max 1 N₀
  refine ⟨N, le_max_left 1 N₀, fun n hn s hs ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
  have hnN₀ : (B / ε) ≤ (n : ℝ) := hN₀.trans (by exact_mod_cast (le_max_right 1 N₀).trans hn)
  have hΓs_pos : 0 < Γ s := hΓ.1 s hs
  have hns_pos : (0 : ℝ) < (n + s - 1 : ℕ) := by
    have : 1 ≤ n + s - 1 := by omega
    positivity
  have hΓs_le : Γ s ≤ ε * ((n + s - 1 : ℕ) : ℝ) := by
    by_cases hsS : S ≤ s
    · have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      have h1 : Γ s ≤ ε * (s : ℝ) := ((div_lt_iff₀ hs_pos).mp (hS s hsS)).le
      have h2 : (s : ℝ) ≤ ((n + s - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : s ≤ n + s - 1)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hε.le)
    · have hmem : s ∈ Finset.range (S + 1) := Finset.mem_range.mpr (by omega)
      have hle_B : Γ s ≤ B := by
        have : Γ s ≤ ∑ r ∈ Finset.range (S + 1), |Γ r| :=
          (le_abs_self _).trans
            (Finset.single_le_sum (f := fun r ↦ |Γ r|) (fun _ _ ↦ abs_nonneg _) hmem)
        linarith
      have hB_le : B ≤ ε * (n : ℝ) := by
        rw [div_le_iff₀ hε] at hnN₀
        linarith
      have hn_le : (n : ℝ) ≤ ((n + s - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ n + s - 1)
      exact hle_B.trans (hB_le.trans (mul_le_mul_of_nonneg_left hn_le hε.le))
  simp only [shiftSeq_apply, harmonicSeq_apply, abs_of_pos hns_pos, abs_of_pos hΓs_pos]
  exact inv_le_mul_inv_of_le hΓs_pos hns_pos hΓs_le

/-- **Theorem A(2)** (Bakhvalov, `main.tex`, lines 218–220):
For any dimension $d$, every function in $BV_\Gamma$ with $\gamma_n = o(n)$ belongs to $CV_H$:
$\bigcup_{\gamma_n = o(n)} BV_\Gamma \subseteq CV_H$. -/
theorem iUnion_bvLambda_isLittleOHarmonic_subset_cvH (d : ℕ) :
    (⋃ (Γ : ℕ → ℝ) (_ : IsLittleOHarmonic Γ), BVLambda d Γ) ⊆ CVH d := by
  intro f hf
  simp only [Set.mem_iUnion] at hf
  rcases hf with ⟨Γ, hΓ, hfΓ⟩
  rcases exists_upper_bound_of_isLittleOHarmonic hΓ with ⟨M, hM_pos, hM⟩
  have hf_bvh : f ∈ BVH d := by
    rw [mem_bvH_iff]
    refine bvLambda_subset_of_le (C := M) (fun s hs ↦ (abs_pos.mpr (hΓ.1 s hs).ne'))
      (fun s hs ↦ ?_) hfΓ
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    rw [abs_of_pos (hΓ.1 s hs), harmonicSeq_apply, abs_of_pos hs_pos]
    exact hM s hs
  rw [mem_cvH_iff, mem_cvLambda_iff]
  refine ⟨mem_bvH_iff.mp hf_bvh, fun α hα k hk ↦ ?_⟩
  rw [mem_bvLambda_iff_forall_nonempty] at hfΓ
  have hV_lt : indexSetVariation (fun _ ↦ Γ) α f < ⊤ := hfΓ α hα
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  let V : ℝ := (indexSetVariation (fun _ ↦ Γ) α f).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have hV_eq : ENNReal.ofReal V = indexSetVariation (fun _ ↦ Γ) α f :=
    ENNReal.ofReal_toReal hV_lt.ne
  let δ₀ : ℝ := (min 1 δ).toReal
  have hδ₀_pos : 0 < δ₀ :=
    ENNReal.toReal_pos (lt_min zero_lt_one hδ).ne' (min_lt_iff.mpr (Or.inl ENNReal.one_lt_top)).ne
  let ε : ℝ := δ₀ / (M ^ (α.card - 1) * V + 1)
  have hdenom_pos : 0 < M ^ (α.card - 1) * V + 1 := by positivity
  have hε_pos : 0 < ε := div_pos hδ₀_pos hdenom_pos
  rcases eventually_shift_inv_le_of_isLittleOHarmonic hΓ hε_pos with ⟨N, _, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle := indexSetVariation_le_of_inv_le
    (Λ := Function.update (fun _ : Fin d ↦ harmonicSeq) k (shiftSeq harmonicSeq n))
    (Γ := fun _ ↦ Γ)
    (α := α)
    (c := fun j ↦ if j = k then ε else M)
    (fun j _ ↦ by
      by_cases hjk : j = k
      · simp [hjk, hε_pos.le]
      · simp [hjk, hM_pos.le])
    (fun j _ s hs ↦ by
      by_cases hjk : j = k
      · subst hjk
        simpa using hN n hn s hs
      · simp only [Function.update_of_ne hjk, hjk, ↓reduceIte]
        have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
        have hΓs_pos : 0 < Γ s := hΓ.1 s hs
        simp only [harmonicSeq_apply, abs_of_pos hs_pos, abs_of_pos hΓs_pos]
        exact inv_le_mul_inv_of_le hΓs_pos hs_pos (hM s hs)) f
  have hprod :
      ∏ j ∈ α, ENNReal.ofReal (if j = k then ε else M) =
        ENNReal.ofReal (ε * M ^ (α.card - 1)) := by
    rw [← Finset.mul_prod_erase α _ hk]
    have herase :
        ∏ j ∈ α.erase k, ENNReal.ofReal (if j = k then ε else M) =
          ∏ _j ∈ α.erase k, ENNReal.ofReal M := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ k := Finset.ne_of_mem_erase hj
      simp [hne]
    simp only [↓reduceIte, herase, Finset.prod_const, Finset.card_erase_of_mem hk,
      ENNReal.ofReal_mul hε_pos.le, ENNReal.ofReal_pow hM_pos.le]
  rw [shiftedIndexSetVariation_def]
  refine hle.trans ?_
  rw [hprod, ← hV_eq, ← ENNReal.ofReal_mul (by positivity)]
  have hval_le : ε * M ^ (α.card - 1) * V ≤ δ₀ := by
    have h1 : M ^ (α.card - 1) * V ≤ M ^ (α.card - 1) * V + 1 := by linarith
    calc
      ε * M ^ (α.card - 1) * V = δ₀ * ((M ^ (α.card - 1) * V) / (M ^ (α.card - 1) * V + 1)) := by
        dsimp [ε]; ring
      _ ≤ δ₀ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hδ₀_pos.le
        rw [div_le_one hdenom_pos]
        exact h1
      _ = δ₀ := mul_one δ₀
  calc
    ENNReal.ofReal (ε * M ^ (α.card - 1) * V) ≤ ENNReal.ofReal δ₀ :=
      ENNReal.ofReal_le_ofReal hval_le
    _ = min 1 δ := ENNReal.ofReal_toReal (min_lt_iff.mpr (Or.inl ENNReal.one_lt_top)).ne
    _ ≤ δ := min_le_right 1 δ

end Papers.arxiv_1210_4440

end
end
