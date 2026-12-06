module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyan Yang, "A New Fixed Point Theorem
   for Non-expansive Mappings and Its Application", arXiv:1208.0979,
   https://arxiv.org/abs/1208.0979v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1208_0979.ContractionAndContinuousFredholm
public import Papers.arxiv_1208_0979.KKMAndMonotone
public import Papers.arxiv_1208_0979.L2IntegralEquation

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Formal Counterexamples to Omitted Hypotheses and Formula Typos in `arXiv:1208.0979`

Machine-checked counterexamples on canonical carriers demonstrating why each repair documented in
`README.md#formalization-notes` is mathematically necessary for Chunyan Yang's
*A New Fixed Point Theorem for Non-expansive Mappings and Its Application* (`arXiv:1208.0979`):

1. **Theorem 1.1 (`erratum_thm1_1_empty_space`)**: A complete metric space `(X, d)` without
   `[Nonempty X]` can be empty, where the empty self-map is a contraction with no fixed point.
2. **Lemma 3.3 and Theorem 1.3 (`erratum_lem3_3_empty_subset`, `erratum_thm1_3_empty_subset`)**:
   A bounded closed convex subset `M` of a real Hilbert space `H` without `M.Nonempty` can be
   empty, where no fixed point or variational solution in `M` exists.
3. **Theorem 1.4(3) (`erratum_thm1_4_missing_sqrt_nonzero_f`,
   `erratum_thm1_4_missing_sqrt_zero_f`)**: Omitting the square root on
   `∫_a^b ∫_a^b |K(x, y)|² dy dx` in Theorem 1.4(3) (`main.tex:113–114`) invalidates both
   solvability for `f ≠ 0` (`[a, b] = [0, 1]`, `K ≡ 1/2`, `λ = 2`, `f ≡ 1`) and
   non-expansiveness for `f ≡ 0` (`K ≡ 1/2`, `λ = 4`).
4. **Definition 2.1 (`erratum_def2_1_index_start_one`)**: Starting the union in Definition 2.1 at
   `i = 1` instead of `i = 0` (`main.tex:122`) makes the union empty when `n = 0`.
5. **Theorem 2.2 (`erratum_thm2_2_non_separating_dual`)**: In a Hausdorff real topological vector
   space without a separating continuous dual (`Subsingleton (StrongDual ℝ E)`), every set is
   weakly compact, so a KKM mapping with weakly compact values can have empty intersection.

## Axioms

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1208_0979

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

/-! ### 1. Omitted Nonemptiness in Theorem 1.1 -/

section ErratumThm1_1

/-- Counterexample to Theorem 1.1 (`main.tex:71–75`) as literally stated without `[Nonempty X]`:
the empty subtype `(∅ : Set ℝ)` is a complete metric space on which `id` is a `1/2`-contraction
with no fixed point. -/
theorem erratum_thm1_1_empty_space :
    let X := (∅ : Set ℝ)
    CompleteSpace X ∧
      (∀ x y : X, dist (id x) (id y) ≤ (1 / 2 : ℝ) * dist x y) ∧
      ¬ ∃! x : X, id x = x := by
  intro X
  refine ⟨isClosed_empty.completeSpace_coe, fun x ↦ False.elim x.2, ?_⟩
  rintro ⟨x, _⟩
  exact x.2

end ErratumThm1_1

/-! ### 2. Omitted Nonemptiness in Lemma 3.3 and Theorem 1.3 -/

section ErratumThm1_3

/-- Counterexample to Lemma 3.3 (`main.tex:173`) without `M.Nonempty`: `M = ∅` in `ℝ` is bounded,
closed, and convex, yet contains no variational inequality solution. -/
theorem erratum_lem3_3_empty_subset :
    let M : Set ℝ := ∅
    Bornology.IsBounded M ∧ IsClosed M ∧ Convex ℝ M ∧
      ¬ ∃ (x₀ : ℝ) (hx₀ : x₀ ∈ M), ∀ y : M, ⟪(0 : M → ℝ) ⟨x₀, hx₀⟩, x₀ - (y : ℝ)⟫_ℝ ≤ 0 := by
  intro M
  refine ⟨Bornology.isBounded_empty, isClosed_empty, convex_empty, ?_⟩
  rintro ⟨_, hx₀, _⟩
  exact hx₀

/-- Counterexample to Theorem 1.3 (`main.tex:94–96`) without `M.Nonempty`: `M = ∅` in any real
Hilbert space `H` is bounded, closed, and convex, and `id : M → M` is non-expansive, yet `M`
contains no fixed point. -/
theorem erratum_thm1_3_empty_subset (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    let M : Set H := ∅
    Bornology.IsBounded M ∧ IsClosed M ∧ Convex ℝ M ∧
      (∀ x y : M, ‖(id x : H) - id y‖ ≤ ‖(x : H) - y‖) ∧
      ¬ ∃ x₀ : M, id x₀ = x₀ := by
  intro M
  refine ⟨Bornology.isBounded_empty, isClosed_empty, convex_empty,
    fun x ↦ False.elim x.2, ?_⟩
  rintro ⟨x₀, _⟩
  exact x₀.2

end ErratumThm1_3

/-! ### 3. Missing Square Root in Theorem 1.4(3) -/

section ErratumThm1_4

/-- Counterexample to the literal un-rooted condition in Theorem 1.4(3) (`main.tex:114`) for
`f ≠ 0`: on `[0, 1]` with `K(x, y) ≡ 1 / 2`, `λ = 2`, and `f(x) ≡ 1`, we have
`|λ| ∫_0^1 ∫_0^1 |K(x, y)|² dy dx = 2 * (1 / 4) = 1 / 2 < 1`, yet the integral equation
`u(x) = 2 ∫_0^1 (1 / 2) u(y) dy + 1` admits no $L^2([0, 1])$ solution. -/
theorem erratum_thm1_4_missing_sqrt_nonzero_f :
    let f₀ : ℝ → ℝ := fun _ ↦ 1
    let K₀ : ℝ × ℝ → ℝ := fun _ ↦ 1 / 2
    let lam : ℝ := 2
    MemLp f₀ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      MemLp K₀ 2 ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
      ¬ (∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), f₀ x = 0) ∧
      |lam| * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, |K₀ (x, y)| ^ 2) < 1 ∧
      ¬ ∃ u : ℝ → ℝ, MemLp u 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
        (∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1),
          u x = lam * (∫ y in (0 : ℝ)..1, K₀ (x, y) * u y) + f₀ x) := by
  intro f₀ K₀ lam
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  refine ⟨memLp_const 1, memLp_const (1 / 2), ?_, ?_, ?_⟩
  · intro hae
    have hvol : volume.restrict (Set.Icc (0 : ℝ) 1) ≠ 0 := by
      simp [Real.volume_Icc]
    have : NeBot (ae (volume.restrict (Set.Icc (0 : ℝ) 1))) := ae_neBot.mpr hvol
    obtain ⟨x, hx⟩ := hae.exists
    norm_num [f₀] at hx
  · dsimp [K₀, lam]
    norm_num
  · rintro ⟨u, _, hu_ae⟩
    let c : ℝ := lam * (∫ y in (0 : ℝ)..1, K₀ (0, y) * u y) + 1
    have hu_const : u =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun _ ↦ c := by
      filter_upwards [hu_ae] with x hx
      simpa [K₀, f₀, c] using hx
    have hu_ioc : u =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun _ ↦ c :=
      ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hu_const
    have hint_u : (∫ y in (0 : ℝ)..1, K₀ (0, y) * u y) = (1 / 2 : ℝ) * c := by
      rw [intervalIntegral.integral_of_le h01]
      have hcongr :
          (fun y : ℝ ↦ K₀ (0, y) * u y) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
            fun _ : ℝ ↦ (1 / 2 : ℝ) * c := by
        filter_upwards [hu_ioc] with y hy
        simp [K₀, hy]
      rw [integral_congr_ae hcongr, integral_const, Measure.real,
        Measure.restrict_apply_univ, Real.volume_Ioc]
      norm_num
    have hc_eq : c = c + 1 := by
      calc
        c = lam * (∫ y in (0 : ℝ)..1, K₀ (0, y) * u y) + 1 := rfl
        _ = 2 * ((1 / 2 : ℝ) * c) + 1 := by rw [hint_u]
        _ = c + 1 := by ring
    linarith

/-- Counterexample to the literal un-rooted condition in Theorem 1.4(3) (`main.tex:113`) for
`f ≡ 0`: on `[0, 1]` with `K(x, y) ≡ 1 / 2` and `λ = 4`, we have
`|λ| ∫_0^1 ∫_0^1 |K(x, y)|² dy dx = 4 * (1 / 4) = 1 ≤ 1`, yet the integral operator
`u ↦ 4 • T_K u` has $L^2$ operator norm `2 > 1` and fails to be non-expansive. -/
theorem erratum_thm1_4_missing_sqrt_zero_f :
    let K₀ : ℝ × ℝ → ℝ := fun _ ↦ 1 / 2
    let lam : ℝ := 4
    let K : Lp ℝ 2 (iccProdMeasure 0 1) :=
      (memLp_const (1 / 2 : ℝ)).toLp (fun _ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ 1 / 2)
    let u₁ : Lp ℝ 2 (iccSubMeasure 0 1) :=
      (memLp_const (1 : ℝ)).toLp (fun _ : Set.Icc (0 : ℝ) 1 ↦ 1)
    |lam| * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, |K₀ (x, y)| ^ 2) ≤ 1 ∧
      ¬ (‖fredholmAffineL2 lam K 0 u₁ - fredholmAffineL2 lam K 0 0‖ ≤ ‖u₁ - 0‖) := by
  intro K₀ lam K u₁
  refine ⟨by dsimp [K₀, lam]; norm_num, ?_⟩
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hu₁_ae : u₁ =ᵐ[iccSubMeasure 0 1] fun _ ↦ (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hK_ae : K =ᵐ[iccProdMeasure 0 1] fun _ ↦ (1 / 2 : ℝ) :=
    (memLp_const (1 / 2 : ℝ)).coeFn_toLp
  have hu₁_norm : ‖u₁‖ = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 := by
      rw [norm_sq_lp_two_iccSubMeasure]
      have hcongr :
          (fun x : Set.Icc (0 : ℝ) 1 ↦ |u₁ x| ^ 2) =ᵐ[iccSubMeasure 0 1] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hu₁_ae] with x hx
        rw [hx]
        norm_num
      rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, iccSubMeasure_real_univ h01]
      norm_num
    nlinarith [norm_nonneg u₁]
  have hAu₁_norm : ‖fredholmAffineL2 lam K 0 u₁‖ = 2 := by
    have hsq : ‖fredholmAffineL2 lam K 0 u₁‖ ^ 2 = 4 := by
      rw [norm_sq_lp_two_iccSubMeasure]
      have haeK : ∀ᵐ x ∂iccSubMeasure 0 1, ∀ᵐ y ∂iccSubMeasure 0 1, K (x, y) = 1 / 2 :=
        Measure.ae_ae_of_ae_prod hK_ae
      have hcongr :
          (fun x : Set.Icc (0 : ℝ) 1 ↦ |fredholmAffineL2 lam K 0 u₁ x| ^ 2) =ᵐ[iccSubMeasure 0 1]
            fun _ ↦ (4 : ℝ) := by
        filter_upwards [fredholmAffineL2_ae_eq lam K 0 u₁, haeK,
          Lp.coeFn_zero ℝ 2 (iccSubMeasure 0 1)] with x hAx hKx hx0
        have hint : (∫ y : Set.Icc (0 : ℝ) 1, K (x, y) * u₁ y ∂iccSubMeasure 0 1) = 1 / 2 := by
          have hy_eq :
              (fun y : Set.Icc (0 : ℝ) 1 ↦ K (x, y) * u₁ y) =ᵐ[iccSubMeasure 0 1]
                fun _ ↦ (1 / 2 : ℝ) := by
            filter_upwards [hKx, hu₁_ae] with y hyK hyu
            rw [hyK, hyu]
            norm_num
          rw [integral_congr_ae hy_eq, integral_const, smul_eq_mul, iccSubMeasure_real_univ h01]
          norm_num
        rw [hAx, hint, hx0]
        dsimp [lam]
        norm_num
      rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, iccSubMeasure_real_univ h01]
      norm_num
    nlinarith [norm_nonneg (fredholmAffineL2 lam K 0 u₁)]
  have hA0 : fredholmAffineL2 lam K 0 0 = 0 := by
    simp [fredholmAffineL2_def]
  rw [hA0, sub_zero, sub_zero, hAu₁_norm, hu₁_norm]
  norm_num

end ErratumThm1_4

/-! ### 4. Lower-Index Typo `i = 1` in Definition 2.1 -/

section ErratumDef2_1

/-- Counterexample to the literal lower index `i = 1` in Definition 2.1 (`main.tex:122`): for
`n = 0` and any single point `x₀ ∈ ℝ`, `convexHull ℝ {x₀}` is nonempty whereas the union over
`1 ≤ i ≤ 0` is empty. -/
theorem erratum_def2_1_index_start_one (x₀ : ℝ) (G : ℝ → Set ℝ) :
    (convexHull ℝ ({x₀} : Set ℝ)).Nonempty ∧
      ¬ (convexHull ℝ ({x₀} : Set ℝ) ⊆
        ⋃ i ∈ Finset.Icc (1 : ℕ) 0, G (if i = 0 then x₀ else x₀)) := by
  refine ⟨(Set.singleton_nonempty x₀).convexHull, fun hsub ↦ ?_⟩
  have hx₀ : x₀ ∈ convexHull ℝ ({x₀} : Set ℝ) := subset_convexHull ℝ _ (Set.mem_singleton x₀)
  have hmem := hsub hx₀
  simp at hmem

end ErratumDef2_1

/-! ### 5. Omitted Dual-Separation / Local-Convexity Hypothesis in Theorem 2.2 -/

section ErratumThm2_2

/-- In any real topological vector space `E` with trivial continuous dual
(`Subsingleton (StrongDual ℝ E)`), the weak topology `WeakSpace ℝ E` is indiscrete, so every
subset is weakly compact. Consequently, in a nontrivial Hausdorff real topological vector space
with trivial continuous dual, Theorem 2.2 (`main.tex:131`) fails: there exist a nonempty convex
compact subset `X ⊆ E` and a KKM mapping `G : E → Set E` whose values are all weakly compact,
yet `⋂ x ∈ X, G x = ∅`. -/
theorem erratum_thm2_2_non_separating_dual (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [Nontrivial E] [Subsingleton (StrongDual ℝ E)] :
    ∃ (X : Set E) (G : E → Set E),
      X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧ IsKKMMap X G ∧
        (∀ x ∈ X, IsCompact (toWeakSpace ℝ E '' G x)) ∧
        (⋂ x ∈ X, G x) = ∅ := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let X : Set E := {x : E | ∃ t ∈ Set.Icc (0 : ℝ) 1, x = t • v}
  let G : E → Set E := fun x ↦
    if x = v then {v} else {y : E | ∃ t ∈ Set.Ico (0 : ℝ) 1, y = t • v}
  have hX_ne : X.Nonempty := ⟨0, 0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩
  have hX_comp : IsCompact X := by
    have hX_eq : X = (fun t : ℝ ↦ t • v) '' Set.Icc 0 1 := by
      ext x
      simp [X, eq_comm]
    rw [hX_eq]
    exact isCompact_Icc.image (continuous_id.smul continuous_const)
  have hX_conv : Convex ℝ X := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, ⟨?_, ?_⟩, by module⟩
    · exact add_nonneg (mul_nonneg ha ht₁.1) (mul_nonneg hb ht₂.1)
    · calc
        a * t₁ + b * t₂ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left ht₁.2 ha) (mul_le_mul_of_nonneg_left ht₂.2 hb)
        _ = 1 := by linarith
  have hweak_compact : ∀ S : Set (WeakSpace ℝ E), IsCompact S := by
    intro S
    rw [isCompact_iff_finite_subcover]
    intro ι U hU_open hS_cov
    rcases S.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀S⟩
    · exact ⟨∅, by simp⟩
    · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hS_cov hw₀S)
      refine ⟨{i₀}, fun w _ ↦ Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_singleton_self i₀, ?_⟩⟩
      have htendsto :
          Tendsto (fun _ : ℕ ↦ toWeakSpace ℝ E ((toWeakSpace ℝ E).symm w)) atTop
            (𝓝 (toWeakSpace ℝ E ((toWeakSpace ℝ E).symm w₀))) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
        intro φ
        rw [Subsingleton.elim φ 0]
        simp
      have htendsto' : Tendsto (fun _ : ℕ ↦ w) atTop (𝓝 w₀) := by
        simpa using htendsto
      have hmem : ∀ᶠ _ : ℕ in atTop, w ∈ U i₀ := htendsto' ((hU_open i₀).mem_nhds hi₀)
      exact hmem.exists.choose_spec
  have hG_kkm_on : IsKKMMapOn X G := by
    intro A hAX _ hAne y hy_hull
    have hyX : y ∈ X := convexHull_min hAX hX_conv hy_hull
    rcases hyX with ⟨s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · by_cases hvA : v ∈ A
      · rw [one_smul]
        refine Set.mem_iUnion₂.mpr ⟨v, hvA, ?_⟩
        simp [G]
      · exfalso
        let H₀ : Set E := {z : E | ∃ t ∈ Set.Ico (0 : ℝ) 1, z = t • v}
        have hH₀_conv : Convex ℝ H₀ := by
          rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
          refine ⟨a * t₁ + b * t₂, ⟨?_, ?_⟩, by module⟩
          · exact add_nonneg (mul_nonneg ha ht₁.1) (mul_nonneg hb ht₂.1)
          · rcases eq_or_lt_of_le hb with rfl | hb_pos
            · rw [add_zero] at hab
              subst hab
              simpa using ht₁.2
            · calc
                a * t₁ + b * t₂ < a * 1 + b * 1 :=
                  add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ht₁.2.le ha)
                    (mul_lt_mul_of_pos_left ht₂.2 hb_pos)
                _ = 1 := by linarith
        have hAH₀ : A ⊆ H₀ := by
          intro a haA
          rcases hAX haA with ⟨t, ht, rfl⟩
          refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 fun ht1 ↦ hvA ?_⟩, rfl⟩
          rwa [ht1, one_smul] at haA
        have hv_H₀ : v ∈ H₀ := by
          rw [one_smul] at hy_hull
          exact convexHull_min hAH₀ hH₀_conv hy_hull
        rcases hv_H₀ with ⟨t, ht, htv⟩
        have ht1 : t = 1 := smul_left_injective ℝ hv (htv.symm.trans (one_smul ℝ v).symm)
        linarith [ht.2]
    · by_cases hA_eq : A = {v}
      · rw [hA_eq, convexHull_singleton, Set.mem_singleton_iff] at hy_hull
        have hs1 : s = 1 := smul_left_injective ℝ hv (hy_hull.trans (one_smul ℝ v).symm)
        linarith
      · obtain ⟨x₁, hx₁A, hx₁_ne⟩ : ∃ x₁ ∈ A, x₁ ≠ v := by
          by_contra hall
          push Not at hall
          apply hA_eq
          ext z
          exact ⟨fun hz ↦ Set.mem_singleton_iff.mpr (hall z hz),
            fun hz ↦ by
              obtain ⟨a, ha⟩ := hAne
              rw [Set.mem_singleton_iff.mp hz, ← hall a ha]
              exact ha⟩
        refine Set.mem_iUnion₂.mpr ⟨x₁, hx₁A, ?_⟩
        dsimp only [G]
        split_ifs with hxv
        · exact False.elim (hx₁_ne hxv)
        · exact ⟨s, ⟨hs.1, hs_lt⟩, rfl⟩
  refine ⟨X, G, hX_ne, hX_comp, hX_conv, isKKMMap_def_eq.mpr hG_kkm_on,
    fun x _ ↦ hweak_compact _, ?_⟩
  ext z
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hz
  have h0X : (0 : E) ∈ X := ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩
  have hvX : v ∈ X := ⟨1, Set.right_mem_Icc.mpr zero_le_one, by simp⟩
  have hz0 := hz 0 h0X
  have hzv := hz v hvX
  have h0v : (0 : E) ≠ v := hv.symm
  dsimp only [G] at hz0 hzv
  split_ifs at hz0 with h0v'
  · exact False.elim (h0v h0v')
  · split_ifs at hzv with hvv'
    · rcases hz0 with ⟨t, ht, hzt⟩
      rw [Set.mem_singleton_iff.mp hzv] at hzt
      have ht1 : t = 1 := smul_left_injective ℝ hv (hzt.symm.trans (one_smul ℝ v).symm)
      linarith [ht.2]
    · exact False.elim (hvv' rfl)

end ErratumThm2_2

end Papers.arxiv_1208_0979
