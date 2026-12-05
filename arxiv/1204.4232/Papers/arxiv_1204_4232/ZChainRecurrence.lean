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
public import Papers.arxiv_1204_4232.Basic
public import Papers.arxiv_1204_4232.SchauderSpectrum

import Papers.arxiv_1204_4232.SpectralHelpers

/-!
# Bilateral `ℤ`-Chain Recurrence Criteria for Weighted Permutation Operators

This module provides unified `ℤ`-chain eigenvector recurrence criteria proving empty point
spectrum for left and right compositions of a basis permutation unitary `permOp e σ` (along a
bijective `ℤ`-chain `σ (f z) = f (z + 1)`) with a nonzero bounded diagonal operator
`diagOp e w hbdd` on a complex Hilbert space `H`.

## Main declarations

- `pointSpectrum_permOp_comp_diagOp_eq_empty_of_tendsto_negSucc`,
  `pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_tendsto_ofNat`:
  vanishing-weight criteria (`w (f (Int.negSucc k)) → 0` and `w (f (Int.ofNat k)) → 0`).
- `pointSpectrum_permOp_comp_diagOp_eq_empty_of_eventually_const`,
  `pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_eventually_const`:
  eventually-constant nonzero weight criteria.
- `pointSpectrum_permOp_comp_diagOp_eq_empty_of_bounded_partial_prod`,
  `pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_bounded_partial_prod`:
  uniformly bounded partial-product criteria.

## Source correspondence

- `main.tex` (Section 3.3, bilateral shift recurrence arguments
  in `BasicLemma`, `Lemma: ONLYACC`, and the general discrete-spectrum lemmas).

-/

namespace Papers.arxiv_1204_4232

open Filter Function Set Topology
open scoped ENNReal InnerProduct InnerProductSpace

public section

section ZChainRecurrence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma repr_permOp_comp_diagOp (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ) (w : ℕ → ℂ)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖w n‖ ≤ C) (x : H) (n : ℕ) :
    e.repr ((permOp e σ ∘L diagOp e w hbdd) x) (σ n) = w n * e.repr x n := by
  let T := permOp e σ ∘L diagOp e w hbdd
  have hT_basis : ∀ k : ℕ, T (e k) = w k • e (σ k) := fun k ↦ by
    simp [T, ContinuousLinearMap.comp_apply, diagOp_apply_basis, map_smul, permOp_apply_basis]
  have hsum1 : HasSum (fun k : ℕ ↦ e.repr x k * ⟪e (σ n), T (e k)⟫_ℂ) ⟪e (σ n), T x⟫_ℂ := by
    simpa [innerSL_apply_apply, map_smul, inner_smul_right] using
      (innerSL ℂ (e (σ n))).hasSum (T.hasSum (e.hasSum_repr x))
  have hsingle :
      HasSum (fun k : ℕ ↦ e.repr x k * ⟪e (σ n), T (e k)⟫_ℂ) (w n * e.repr x n) := by
    have h1 : HasSum (fun k : ℕ ↦ e.repr x k * ⟪e (σ n), T (e k)⟫_ℂ)
        (e.repr x n * ⟪e (σ n), T (e n)⟫_ℂ) := by
      refine hasSum_single n fun k hkn ↦ ?_
      rw [hT_basis k, inner_smul_right, e.orthonormal.2 (σ.injective.ne (Ne.symm hkn)),
        mul_zero, mul_zero]
    have horth1 : ⟪e (σ n), e (σ n)⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 (σ n)]; norm_num
    rw [hT_basis n, inner_smul_right, horth1, mul_one, mul_comm] at h1
    exact h1
  rw [HilbertBasis.repr_apply_apply]
  exact hsum1.unique hsingle

private lemma zchain_eigenvector_recurrence (e : HilbertBasis ℕ ℂ H) {σ : ℕ ≃ ℕ} (f : ℤ ≃ ℕ)
    (hf : ∀ z : ℤ, σ (f z) = f (z + 1)) {w : ℕ → ℂ} (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖w n‖ ≤ C)
    (hw0 : ∀ n : ℕ, w n ≠ 0) {μ : ℂ} {x : H} (hx0 : x ≠ 0)
    (hμx : (permOp e σ ∘L diagOp e w hbdd) x = μ • x) :
    μ ≠ 0 ∧ e.repr x (f 0) ≠ 0 ∧
      (∀ z : ℤ, μ * e.repr x (f (z + 1)) = w (f z) * e.repr x (f z)) ∧
      (∀ m : ℕ, e.repr x (f (Int.ofNat m)) =
        (∏ j ∈ Finset.range m, (w (f (Int.ofNat j)) / μ)) * e.repr x (f 0)) ∧
      (∀ k : ℕ, e.repr x (f (Int.negSucc k)) =
        (∏ j ∈ Finset.range (k + 1), (μ / w (f (Int.negSucc j)))) * e.repr x (f 0)) := by
  have hstep : ∀ z : ℤ, μ * e.repr x (f (z + 1)) = w (f z) * e.repr x (f z) := by
    intro z
    have h1 := repr_permOp_comp_diagOp e σ w hbdd x (f z)
    rwa [hf z, hμx, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℤ, e.repr x (f z₀) ≠ 0 := by
    by_contra hall; push Not at hall; apply hx0; apply e.repr.injective; ext n
    simpa [f.apply_symm_apply] using hall (f.symm n)
  have hμ_ne : μ ≠ 0 := by
    rintro rfl; apply hz₀
    have h := hstep z₀; simp only [zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (hw0 (f z₀))
  have hf0 : e.repr x (f 0) ≠ 0 := by
    intro h0
    have hpos : ∀ m : ℕ, e.repr x (f (Int.ofNat m)) = 0 := by
      intro m; induction m with
      | zero => exact h0
      | succ m ih =>
        have h := hstep (Int.ofNat m)
        change μ * e.repr x (f (Int.ofNat (m + 1))) = _ at h
        rw [ih, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hμ_ne
    have hneg : ∀ k : ℕ, e.repr x (f (Int.negSucc k)) = 0 := by
      intro k; induction k with
      | zero =>
        have h := hstep (Int.negSucc 0)
        change μ * e.repr x (f 0) = _ at h
        rw [h0, mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (hw0 _)
      | succ k ih =>
        have h := hstep (Int.negSucc (k + 1))
        change μ * e.repr x (f (Int.negSucc k)) = _ at h
        rw [ih, mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (hw0 _)
    cases z₀ with
    | ofNat m => exact hz₀ (hpos m)
    | negSucc k => exact hz₀ (hneg k)
  have hfwd : ∀ m : ℕ, e.repr x (f (Int.ofNat m)) =
      (∏ j ∈ Finset.range m, (w (f (Int.ofNat j)) / μ)) * e.repr x (f 0) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have h := hstep (Int.ofNat m)
      change μ * e.repr x (f (Int.ofNat (m + 1))) = _ at h
      have hdiv : e.repr x (f (Int.ofNat (m + 1))) =
          (w (f (Int.ofNat m)) / μ) * e.repr x (f (Int.ofNat m)) := by
        rw [div_mul_eq_mul_div, eq_div_iff hμ_ne, mul_comm]; exact h
      rw [hdiv, ih, Finset.prod_range_succ]; ring
  have hbwd : ∀ k : ℕ, e.repr x (f (Int.negSucc k)) =
      (∏ j ∈ Finset.range (k + 1), (μ / w (f (Int.negSucc j)))) * e.repr x (f 0) := by
    intro k; induction k with
    | zero =>
      have h := hstep (Int.negSucc 0)
      change μ * e.repr x (f 0) = _ at h
      have hdiv : e.repr x (f (Int.negSucc 0)) =
          (μ / w (f (Int.negSucc 0))) * e.repr x (f 0) := by
        rw [div_mul_eq_mul_div, eq_div_iff (hw0 _), mul_comm]; exact h.symm
      simpa using hdiv
    | succ k ih =>
      have h := hstep (Int.negSucc (k + 1))
      change μ * e.repr x (f (Int.negSucc k)) = _ at h
      have hdiv : e.repr x (f (Int.negSucc (k + 1))) =
          (μ / w (f (Int.negSucc (k + 1)))) * e.repr x (f (Int.negSucc k)) := by
        rw [div_mul_eq_mul_div, eq_div_iff (hw0 _), mul_comm]; exact h.symm
      rw [hdiv, ih, Finset.prod_range_succ (n := k + 1)]; ring
  exact ⟨hμ_ne, hf0, hstep, hfwd, hbwd⟩

omit [CompleteSpace H] in
private lemma tendsto_atTop_of_injective_nat {g : ℕ → ℕ} (hg : Function.Injective g) :
    Tendsto g atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro N
  have hfin : {k : ℕ | g k < N}.Finite := (Set.finite_lt_nat N).preimage hg.injOn
  classical
  refine Filter.eventually_atTop.mpr ⟨hfin.toFinset.sup id + 1, fun k hk ↦ ?_⟩
  by_contra hlt
  have hle : k ≤ hfin.toFinset.sup id :=
    Finset.le_sup (f := id) (hfin.mem_toFinset.mpr (not_le.mp hlt))
  omega

omit [CompleteSpace H] in
private lemma false_of_eventually_le_norm_repr_comp (e : HilbertBasis ℕ ℂ H) {g : ℕ → ℕ}
    (hg : Function.Injective g) (x : H) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hev : ∀ᶠ k : ℕ in atTop, c₀ ≤ ‖e.repr x (g k)‖) : False := by
  have hp := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (e.repr x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hp
  have hcomp : Tendsto (fun k : ℕ ↦ ‖e.repr x (g k)‖ ^ 2) atTop (𝓝 0) :=
    hp.summable.tendsto_atTop_zero.comp (tendsto_atTop_of_injective_nat hg)
  have hsqrt : Tendsto (fun k : ℕ ↦ ‖e.repr x (g k)‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hcomp
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hsqrt hev]

private lemma one_le_div_of_le {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) : 1 ≤ a / b := by
  rw [← div_self hb.ne']; exact div_le_div_of_nonneg_right hab hb.le

private lemma one_le_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma le_mul_of_one_le_left {a b : ℝ} (hb : 0 ≤ b) (ha : 1 ≤ a) : b ≤ a * b := by
  nlinarith

private lemma pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_rev
    (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ) {w : ℕ → ℂ} (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖w n‖ ≤ C)
    (hrev : ∀ hbdd' : ∃ C : ℝ, ∀ n : ℕ, ‖w (σ.symm n)‖ ≤ C,
      (permOp e σ.symm ∘L diagOp e (fun n ↦ w (σ.symm n)) hbdd').pointSpectrum ℂ = ∅) :
    ((diagOp e w hbdd) ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  obtain ⟨C, hC⟩ := hbdd
  have hbdd' : ∃ C : ℝ, ∀ n : ℕ, ‖w (σ.symm n)‖ ≤ C := ⟨C, fun n ↦ hC (σ.symm n)⟩
  have heq : (diagOp e w ⟨C, hC⟩) ∘L (permOp e σ)† =
      permOp e σ.symm ∘L diagOp e (fun n ↦ w (σ.symm n)) hbdd' := by
    refine clm_ext_hilbertBasis e fun n ↦ ?_
    simp [ContinuousLinearMap.comp_apply, diagOp_apply_basis, map_smul, permOp_apply_basis]
  rw [heq]; exact hrev hbdd'

private lemma neg_zchain_step {σ : ℕ ≃ ℕ} (f : ℤ ≃ ℕ) (hf : ∀ z : ℤ, σ (f z) = f (z + 1)) :
    (∀ z : ℤ, σ.symm (((Equiv.neg ℤ).trans f) z) = ((Equiv.neg ℤ).trans f) (z + 1)) ∧
    (∀ z : ℤ, σ.symm (((Equiv.neg ℤ).trans f) z) = f (-z - 1)) := by
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · apply σ.injective; rw [σ.apply_symm_apply]; change f (-z) = σ (f (-(z + 1)))
    rw [hf]; congr 1; omega
  · apply σ.injective; rw [σ.apply_symm_apply, hf]; change f (-z) = f (-z - 1 + 1)
    congr 1; omega

private lemma pointSpectrum_permOp_comp_diagOp_eq_empty_of_branch
    (e : HilbertBasis ℕ ℂ H) {σ : ℕ ≃ ℕ} (f : ℤ ≃ ℕ)
    (hf : ∀ z : ℤ, σ (f z) = f (z + 1)) {w : ℕ → ℂ} (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖w n‖ ≤ C)
    (hw0 : ∀ n : ℕ, w n ≠ 0)
    (hbranch : ∀ μ : ℂ, μ ≠ 0 →
      (∃ c₀ > 0, ∀ᶠ m : ℕ in atTop,
        c₀ ≤ ‖∏ j ∈ Finset.range m, (w (f (Int.ofNat j)) / μ)‖) ∨
      (∃ c₀ > 0, ∀ᶠ k : ℕ in atTop,
        c₀ ≤ ‖∏ j ∈ Finset.range (k + 1), (μ / w (f (Int.negSucc j)))‖)) :
    (permOp e σ ∘L diagOp e w hbdd).pointSpectrum ℂ = ∅ := by
  ext μ
  simp only [mem_pointSpectrum_iff_exists_ne_zero, mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro x hx0 hμx
  obtain ⟨hμ_ne, hf0, _, hfwd, hbwd⟩ := zchain_eigenvector_recurrence e f hf hbdd hw0 hx0 hμx
  rcases hbranch μ hμ_ne with ⟨c₀, hc₀, hev⟩ | ⟨c₀, hc₀, hev⟩
  · refine false_of_eventually_le_norm_repr_comp e
      (fun a b hab ↦ Int.ofNat.inj (f.injective hab)) x (mul_pos hc₀ (norm_pos_iff.mpr hf0))
      (hev.mono fun m hm ↦ ?_)
    rw [hfwd m, norm_mul]; exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
  · refine false_of_eventually_le_norm_repr_comp e
      (fun a b hab ↦ Int.negSucc.inj (f.injective hab)) x (mul_pos hc₀ (norm_pos_iff.mpr hf0))
      (hev.mono fun k hm ↦ ?_)
    rw [hbwd k, norm_mul]; exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)

/-- **Vanishing-weight criterion (left composition)**: if `w (f (Int.negSucc k)) → 0` along a
bijective `ℤ`-chain `σ (f z) = f (z + 1)` with `w n ≠ 0`, then `permOp e σ ∘L diagOp e w hbdd`
has empty point spectrum. -/
theorem pointSpectrum_permOp_comp_diagOp_eq_empty_of_tendsto_negSucc
    (e : HilbertBasis ℕ ℂ H) {σ : ℕ ≃ ℕ} (f : ℤ ≃ ℕ)
    (hf : ∀ z : ℤ, σ (f z) = f (z + 1)) {w : ℕ → ℂ} (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖w n‖ ≤ C)
    (hw0 : ∀ n : ℕ, w n ≠ 0)
    (hlim : Tendsto (fun k : ℕ ↦ w (f (Int.negSucc k))) atTop (𝓝 0)) :
    (permOp e σ ∘L diagOp e w hbdd).pointSpectrum ℂ = ∅ := by
  refine pointSpectrum_permOp_comp_diagOp_eq_empty_of_branch e f hf hbdd hw0 fun μ hμ ↦ Or.inr ?_
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hlim (‖μ‖) (norm_pos_iff.mpr hμ)
  let c₀ : ℝ := ∏ j ∈ Finset.range K₀, ‖μ / w (f (Int.negSucc j))‖
  refine ⟨c₀, Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (div_ne_zero hμ (hw0 _)),
    Filter.eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩⟩
  rw [norm_prod, ← Finset.prod_sdiff (Finset.range_mono (by omega : K₀ ≤ k + 1))]
  refine le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (one_le_finset_prod _ _ fun j hj ↦ ?_)
  have hjge : K₀ ≤ j := by
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
    omega
  rw [norm_div]
  exact one_le_div_of_le (norm_pos_iff.mpr (hw0 _))
    (by simpa [dist_zero_right] using (hK₀ j hjge).le)

/-- **Vanishing-weight criterion (right adjoint composition)**: if `w (f (Int.ofNat k)) → 0`
along a bijective `ℤ`-chain `σ (f z) = f (z + 1)` with `w n ≠ 0`, then
`(diagOp e w hbdd) ∘L (permOp e σ)†` has empty point spectrum. -/
theorem pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_tendsto_ofNat
    (e : HilbertBasis ℕ ℂ H) {σ : ℕ ≃ ℕ} (f : ℤ ≃ ℕ)
    (hf : ∀ z : ℤ, σ (f z) = f (z + 1)) {w : ℕ → ℂ} (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖w n‖ ≤ C)
    (hw0 : ∀ n : ℕ, w n ≠ 0)
    (hlim : Tendsto (fun k : ℕ ↦ w (f (Int.ofNat k))) atTop (𝓝 0)) :
    ((diagOp e w hbdd) ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  refine pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_rev e σ hbdd fun hbdd' ↦ ?_
  obtain ⟨hf'_step, hf'_val⟩ := neg_zchain_step f hf
  refine pointSpectrum_permOp_comp_diagOp_eq_empty_of_tendsto_negSucc e ((Equiv.neg ℤ).trans f)
    hf'_step hbdd' (fun n ↦ hw0 (σ.symm n)) ?_
  have hcongr : (fun k : ℕ ↦ w (σ.symm (((Equiv.neg ℤ).trans f) (Int.negSucc k)))) =
      fun k : ℕ ↦ w (f (Int.ofNat k)) := by
    ext k; rw [hf'_val]; congr 2; simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
  rw [hcongr]; exact hlim

/-- **Eventually-constant nonzero weight criterion (left composition)**: if `w (f z) = t₁ ≠ 0`
for all `z : ℤ` with `N ≤ z.natAbs`, then `permOp e σ ∘L diagOp e w hbdd` has empty point
spectrum. -/
theorem pointSpectrum_permOp_comp_diagOp_eq_empty_of_eventually_const
    (e : HilbertBasis ℕ ℂ H) {σ : ℕ ≃ ℕ} (f : ℤ ≃ ℕ)
    (hf : ∀ z : ℤ, σ (f z) = f (z + 1)) {w : ℕ → ℂ} (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖w n‖ ≤ C)
    (hw0 : ∀ n : ℕ, w n ≠ 0) {N : ℕ} {t₁ : ℂ} (ht₁ : t₁ ≠ 0)
    (hconst : ∀ z : ℤ, N ≤ z.natAbs → w (f z) = t₁) :
    (permOp e σ ∘L diagOp e w hbdd).pointSpectrum ℂ = ∅ := by
  refine pointSpectrum_permOp_comp_diagOp_eq_empty_of_branch e f hf hbdd hw0 fun μ hμ ↦ ?_
  by_cases hle : ‖μ‖ ≤ ‖t₁‖
  · refine Or.inl ⟨∏ j ∈ Finset.range N, ‖w (f (Int.ofNat j)) / μ‖,
      Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (div_ne_zero (hw0 _) hμ),
      Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩⟩
    rw [norm_prod, ← Finset.prod_sdiff (Finset.range_mono hm)]
    refine le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (one_le_finset_prod _ _ fun j hj ↦ ?_)
    have hjge : N ≤ j := by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
      omega
    rw [hconst (Int.ofNat j) (by simpa using hjge), norm_div]
    exact one_le_div_of_le (norm_pos_iff.mpr hμ) hle
  · push Not at hle
    refine Or.inr ⟨∏ j ∈ Finset.range N, ‖μ / w (f (Int.negSucc j))‖,
      Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (div_ne_zero hμ (hw0 _)),
      Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩⟩
    rw [norm_prod, ← Finset.prod_sdiff (Finset.range_mono (by omega : N ≤ k + 1))]
    refine le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (one_le_finset_prod _ _ fun j hj ↦ ?_)
    have hjge : N ≤ j := by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
      omega
    rw [hconst (Int.negSucc j) (by rw [Int.natAbs_negSucc]; omega), norm_div]
    exact one_le_div_of_le (norm_pos_iff.mpr ht₁) hle.le

/-- **Eventually-constant nonzero weight criterion (right adjoint composition)**:
if `w (f z) = t₁ ≠ 0` for all `z : ℤ` with `N ≤ z.natAbs`, then
`(diagOp e w hbdd) ∘L (permOp e σ)†` has empty point spectrum. -/
theorem pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_eventually_const
    (e : HilbertBasis ℕ ℂ H) {σ : ℕ ≃ ℕ} (f : ℤ ≃ ℕ)
    (hf : ∀ z : ℤ, σ (f z) = f (z + 1)) {w : ℕ → ℂ} (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖w n‖ ≤ C)
    (hw0 : ∀ n : ℕ, w n ≠ 0) {N : ℕ} {t₁ : ℂ} (ht₁ : t₁ ≠ 0)
    (hconst : ∀ z : ℤ, N ≤ z.natAbs → w (f z) = t₁) :
    ((diagOp e w hbdd) ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  refine pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_rev e σ hbdd fun hbdd' ↦ ?_
  obtain ⟨hf'_step, hf'_val⟩ := neg_zchain_step f hf
  refine pointSpectrum_permOp_comp_diagOp_eq_empty_of_eventually_const e ((Equiv.neg ℤ).trans f)
    hf'_step hbdd' (fun n ↦ hw0 (σ.symm n)) (N := N + 1) ht₁ fun z hz ↦ ?_
  rw [hf'_val]; exact hconst (-z - 1) (by omega)

/-- **Bounded partial-product weight criterion (left composition)**: if the partial products of
`w (f (Int.ofNat j)) / t₀` and `w (f (Int.negSucc j)) / t₀` on every interval `Finset.Icc k l`
have norms uniformly bounded between `0 < c ≤ C`, then `permOp e σ ∘L diagOp e w hbdd` has
empty point spectrum. -/
theorem pointSpectrum_permOp_comp_diagOp_eq_empty_of_bounded_partial_prod
    (e : HilbertBasis ℕ ℂ H) {σ : ℕ ≃ ℕ} (f : ℤ ≃ ℕ)
    (hf : ∀ z : ℤ, σ (f z) = f (z + 1)) {w : ℕ → ℂ} (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖w n‖ ≤ C)
    (hw0 : ∀ n : ℕ, w n ≠ 0) {t₀ : ℂ} (ht₀ : t₀ ≠ 0) {c C : ℝ} (hc : 0 < c)
    (hpos_prod : ∀ k l : ℕ, k ≤ l →
      c ≤ ‖∏ j ∈ Finset.Icc k l, (w (f (Int.ofNat j)) / t₀)‖ ∧
        ‖∏ j ∈ Finset.Icc k l, (w (f (Int.ofNat j)) / t₀)‖ ≤ C)
    (hneg_prod : ∀ k l : ℕ, k ≤ l →
      c ≤ ‖∏ j ∈ Finset.Icc k l, (w (f (Int.negSucc j)) / t₀)‖ ∧
        ‖∏ j ∈ Finset.Icc k l, (w (f (Int.negSucc j)) / t₀)‖ ≤ C) :
    (permOp e σ ∘L diagOp e w hbdd).pointSpectrum ℂ = ∅ := by
  refine pointSpectrum_permOp_comp_diagOp_eq_empty_of_branch e f hf hbdd hw0 fun μ hμ ↦ ?_
  by_cases hle : ‖μ‖ ≤ ‖t₀‖
  · refine Or.inl ⟨c, hc, Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩⟩
    have hsplit : (∏ j ∈ Finset.range m, (w (f (Int.ofNat j)) / μ)) =
        (∏ j ∈ Finset.range m, (w (f (Int.ofNat j)) / t₀)) * (t₀ / μ) ^ m := by
      rw [(by rw [Finset.prod_const, Finset.card_range] :
        (t₀ / μ) ^ m = ∏ _j ∈ Finset.range m, (t₀ / μ)), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by field_simp [ht₀, hμ]
    have hrange : Finset.range m = Finset.Icc 0 (m - 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsplit, norm_mul, norm_pow, norm_div, hrange]
    exact le_mul_of_one_le_right (norm_nonneg _)
      (one_le_pow₀ (one_le_div_of_le (norm_pos_iff.mpr hμ) hle))
      |> fun h ↦ (hpos_prod 0 (m - 1) (Nat.zero_le _)).1.trans h
  · push Not at hle
    have hC_pos : 0 < C :=
      lt_of_lt_of_le hc ((hneg_prod 0 0 le_rfl).1.trans (hneg_prod 0 0 le_rfl).2)
    refine Or.inr ⟨C⁻¹, inv_pos.mpr hC_pos, Filter.Eventually.of_forall fun k ↦ ?_⟩
    have hsplit : (∏ j ∈ Finset.range (k + 1), (μ / w (f (Int.negSucc j)))) =
        (∏ j ∈ Finset.range (k + 1), (w (f (Int.negSucc j)) / t₀))⁻¹ *
          (μ / t₀) ^ (k + 1) := by
      rw [(by rw [Finset.prod_const, Finset.card_range] :
        (μ / t₀) ^ (k + 1) = ∏ _j ∈ Finset.range (k + 1), (μ / t₀)),
        ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by field_simp [ht₀, hμ, hw0 (f (Int.negSucc j))]
    have hrange : Finset.range (k + 1) = Finset.Icc 0 k := by
      ext j; simp only [Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsplit, norm_mul, norm_inv, norm_pow, norm_div, hrange]
    have hprod_pos : 0 < ‖∏ j ∈ Finset.Icc 0 k, (w (f (Int.negSucc j)) / t₀)‖ :=
      lt_of_lt_of_le hc (hneg_prod 0 k (Nat.zero_le k)).1
    exact (inv_anti₀ hprod_pos (hneg_prod 0 k (Nat.zero_le k)).2).trans
      (le_mul_of_one_le_right (inv_nonneg.mpr hprod_pos.le)
        (one_le_pow₀ (one_le_div_of_le (norm_pos_iff.mpr ht₀) hle.le)))

/-- **Bounded partial-product weight criterion (right adjoint composition)**: under the same
uniform partial-product bounds along `f`, `(diagOp e w hbdd) ∘L (permOp e σ)†` has empty point
spectrum. -/
theorem pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_bounded_partial_prod
    (e : HilbertBasis ℕ ℂ H) {σ : ℕ ≃ ℕ} (f : ℤ ≃ ℕ)
    (hf : ∀ z : ℤ, σ (f z) = f (z + 1)) {w : ℕ → ℂ} (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖w n‖ ≤ C)
    (hw0 : ∀ n : ℕ, w n ≠ 0) {t₀ : ℂ} (ht₀ : t₀ ≠ 0) {c C : ℝ} (hc : 0 < c)
    (hpos_prod : ∀ k l : ℕ, k ≤ l →
      c ≤ ‖∏ j ∈ Finset.Icc k l, (w (f (Int.ofNat j)) / t₀)‖ ∧
        ‖∏ j ∈ Finset.Icc k l, (w (f (Int.ofNat j)) / t₀)‖ ≤ C)
    (hneg_prod : ∀ k l : ℕ, k ≤ l →
      c ≤ ‖∏ j ∈ Finset.Icc k l, (w (f (Int.negSucc j)) / t₀)‖ ∧
        ‖∏ j ∈ Finset.Icc k l, (w (f (Int.negSucc j)) / t₀)‖ ≤ C) :
    ((diagOp e w hbdd) ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  refine pointSpectrum_diagOp_comp_adjoint_permOp_eq_empty_of_rev e σ hbdd fun hbdd' ↦ ?_
  obtain ⟨hf'_step, hf'_val⟩ := neg_zchain_step f hf
  refine pointSpectrum_permOp_comp_diagOp_eq_empty_of_bounded_partial_prod (C := C)
    e ((Equiv.neg ℤ).trans f) hf'_step hbdd' (fun n ↦ hw0 (σ.symm n)) ht₀ hc
    (fun k l hkl ↦ ?_) (fun k l hkl ↦ ?_)
  · have hcongr : ∀ j : ℕ, w (σ.symm (((Equiv.neg ℤ).trans f) (Int.ofNat j))) =
        w (f (Int.negSucc j)) := fun j ↦ by
      rw [hf'_val]; congr 2; simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
    simp_rw [hcongr]; exact hneg_prod k l hkl
  · have hcongr : ∀ j : ℕ, w (σ.symm (((Equiv.neg ℤ).trans f) (Int.negSucc j))) =
        w (f (Int.ofNat j)) := fun j ↦ by
      rw [hf'_val]; congr 2; simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
    simp_rw [hcongr]; exact hpos_prod k l hkl

end ZChainRecurrence

end

end Papers.arxiv_1204_4232
