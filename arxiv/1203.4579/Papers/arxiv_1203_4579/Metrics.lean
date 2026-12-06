module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leoni Dalla and George K. Papageorgiou,
   "Metrics and norms used for obtaining sparse solutions to underdetermined Systems of Linear
   Equations", arXiv:1203.4579v2, https://arxiv.org/abs/1203.4579 (2012). Original paper
   copyright (c) 2012 the authors, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.InformationTheory.Hamming

/-!
# Metric Spaces, Discrete Metric, and Cartesian Product $p$-Metrics (`arXiv:1203.4579v2`, §§1–3.1)

Formalizes Sections 1, 2, 3, and 3.1 of Leoni Dalla and George K. Papageorgiou, *Metrics and norms
used for obtaining sparse solutions to underdetermined Systems of Linear Equations*
(`arXiv:1203.4579v2`), using canonical `Mathlib` metric, normed, Hamming, and `PiLp` carriers:

1. **Support-cardinality failure of norm homogeneity (Section 1)**: `hammingNorm` on
   $\mathbb{R}^n$ ($n \ge 1$) violates positive homogeneity and cannot be the norm of any
   `NormedSpace ℝ (Fin n → ℝ)`.
2. **Hausdorff distance formula (`Section 2`, `lines 94–96`)**: attainment of
   $\min_{\alpha \in A} d(\kappa, \alpha)$ and $\max_{\kappa \in K} \min_{\alpha \in A}
   d(\kappa, \alpha)$ for nonempty compact subsets $K, A$ of a metric space (and $K, A \subseteq
   \mathbb{R}$ with $|\kappa - \alpha|$), matching `Metric.hausdorffDist K A`.
3. **Metric spaces, balls, topologies, and examples (Section 3)**: `IsMetricFun`, canonical
   open-ball topology and induced `MetricSpace` (`metricTopologyOfIsMetricFun`,
   `metricSpaceOfIsMetricFun`), exact bridges to `Metric.ball`, `Metric.closedBall`, `IsOpen`,
   `IsClosed`, and `Bornology.IsBounded`, the $\ell^1$ and $\ell^2$ metrics on $\mathbb{R}^n$, and
   the discrete metric `DiscreteMetric` with its closed balls.
4. **Cartesian product $p$-metrics (Section 3.1)**: `PiLp p X` for $1 \le p \le \infty$,
   coordinate-slice compatibility (`dist_piLp_update_eq`), failure of the triangle inequality for
   $0 < p < 1$ whenever at least two factors are nontrivial (`not_triangle_piLp_of_lt_one`,
   `not_triangle_piLp_real_of_lt_one`), and the $n = 1$ sharpness witness
   (`triangle_piLp_fin_one_of_pos`).

## Main declarations

- `Papers.arxiv_1203_4579.hammingNorm_not_homog`,
  `Papers.arxiv_1203_4579.not_exists_normedSpace_hammingNorm`
- `Papers.arxiv_1203_4579.exists_infDist_eq_dist`,
  `Papers.arxiv_1203_4579.exists_mem_sSup_infDist_eq_dist`,
  `Papers.arxiv_1203_4579.hausdorffDist_eq_max_sSup_infDist`,
  `Papers.arxiv_1203_4579.exists_infDist_eq_abs_sub_real`,
  `Papers.arxiv_1203_4579.exists_mem_sSup_infDist_eq_abs_sub`,
  `Papers.arxiv_1203_4579.hausdorffDist_real_eq_max_sSup_infDist`
- `Papers.arxiv_1203_4579.IsMetricFun`, `Papers.arxiv_1203_4579.isMetricFun_def`,
  `Papers.arxiv_1203_4579.isMetricFun_iff`, `Papers.arxiv_1203_4579.isMetricFun_dist`,
  `Papers.arxiv_1203_4579.metricTopologyOfIsMetricFun`,
  `Papers.arxiv_1203_4579.metricSpaceOfIsMetricFun`,
  `Papers.arxiv_1203_4579.dist_metricSpaceOfIsMetricFun`
- `Papers.arxiv_1203_4579.setOf_dist_lt_eq_ball`,
  `Papers.arxiv_1203_4579.setOf_dist_le_eq_closedBall`,
  `Papers.arxiv_1203_4579.isOpen_iff_subset_ball`,
  `Papers.arxiv_1203_4579.isClosed_iff_compl_isOpen`,
  `Papers.arxiv_1203_4579.isBounded_iff_exists_subset_ball`
- `Papers.arxiv_1203_4579.piLp_one_real_dist_eq`,
  `Papers.arxiv_1203_4579.piLp_two_real_dist_eq`,
  `Papers.arxiv_1203_4579.mem_closedBall_zero_piLp_one_fin_two`,
  `Papers.arxiv_1203_4579.mem_closedBall_zero_piLp_two_fin_two`
- `Papers.arxiv_1203_4579.DiscreteMetric`,
  `Papers.arxiv_1203_4579.DiscreteMetric.toDiscreteMetric`,
  `Papers.arxiv_1203_4579.DiscreteMetric.ofDiscreteMetric`,
  `Papers.arxiv_1203_4579.dist_discreteMetric`,
  `Papers.arxiv_1203_4579.isMetricFun_discreteMetric`,
  `Papers.arxiv_1203_4579.closedBall_discreteMetric`,
  `Papers.arxiv_1203_4579.closedBall_discreteMetric_Ioo`
- `Papers.arxiv_1203_4579.piLp_dist_eq_rpow`, `Papers.arxiv_1203_4579.piLp_dist_top_eq_sup'`,
  `Papers.arxiv_1203_4579.dist_piLp_update_eq`,
  `Papers.arxiv_1203_4579.not_triangle_piLp_of_lt_one`,
  `Papers.arxiv_1203_4579.not_triangle_piLp_real_of_lt_one`,
  `Papers.arxiv_1203_4579.triangle_piLp_fin_one_of_pos`

## Source correspondence

- Section 1 (`lines 55–59`): `hammingNorm_not_homog`, `not_exists_normedSpace_hammingNorm`.
- Section 2 (`lines 94–96`): `exists_infDist_eq_dist`, `exists_mem_sSup_infDist_eq_dist`,
  `hausdorffDist_eq_max_sSup_infDist`, `exists_infDist_eq_abs_sub_real`,
  `exists_mem_sSup_infDist_eq_abs_sub`, `hausdorffDist_real_eq_max_sSup_infDist`.
- Section 3, Definition 1 (`lines 108–117`, metric): `IsMetricFun`, `isMetricFun_dist`,
  `metricTopologyOfIsMetricFun`, `metricSpaceOfIsMetricFun`, `dist_metricSpaceOfIsMetricFun`.
- Section 3, Definition 2 (`lines 119–123`, open ball): `setOf_dist_lt_eq_ball`.
- Section 3, Definition 3 (`lines 124–128`, closed ball): `setOf_dist_le_eq_closedBall`.
- Section 3, Definition 4 (`lines 129–132`, open set): `isOpen_iff_subset_ball`,
  `metricTopologyOfIsMetricFun`.
- Section 3, Definition 5 (`lines 133–136`, closed set): `isClosed_iff_compl_isOpen`.
- Section 3, Definition 6 (`lines 137–140`, bounded set): `isBounded_iff_exists_subset_ball`.
- Section 3 examples (`lines 142–167`, Equation (1), Figure 5): `piLp_one_real_dist_eq`,
  `piLp_two_real_dist_eq`, `mem_closedBall_zero_piLp_one_fin_two`,
  `mem_closedBall_zero_piLp_two_fin_two`, `DiscreteMetric`, `dist_discreteMetric`,
  `closedBall_discreteMetric`, `closedBall_discreteMetric_Ioo`.
- Section 3.1 (Equation (2), Footnote 4, `lines 171–183`): `piLp_dist_eq_rpow`,
  `piLp_dist_top_eq_sup'`, `dist_piLp_update_eq`, `not_triangle_piLp_of_lt_one`,
  `not_triangle_piLp_real_of_lt_one`, `triangle_piLp_fin_one_of_pos`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for notes on the `r = 0` boundary in the Section 3
closed-ball display for `σ₀` and the `n ≥ 2` nontrivial-factors hypothesis in Section 3.1
Footnote 4.
-/

public section

open Filter Set Bornology Metric
open scoped ENNReal NNReal

namespace Papers.arxiv_1203_4579

/-! ### Section 1: Non-homogeneity of the $\ell_0$ support count -/

section SupportNormObstruction

private lemma hammingNorm_smul_single_eq_one {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ≠ 0) :
    hammingNorm (c • (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ)) = 1 := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hcard :
      ({i : Fin n | (c • (Pi.single i₀ (1 : ℝ) : Fin n → ℝ)) i ≠ 0} : Finset (Fin n)) =
        {i₀} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Pi.smul_apply,
      smul_eq_mul]
    by_cases hi : i = i₀
    · subst hi; simp [hc]
    · simp [hi]
  rw [hammingNorm, hcard, Finset.card_singleton]

/-- For `1 ≤ n`, the support-cardinality functional `x ↦ (hammingNorm x : ℝ)` on `Fin n → ℝ`
fails scalar homogeneity (`‖c • x‖ = |c| * ‖x‖`). -/
theorem hammingNorm_not_homog {n : ℕ} (hn : 1 ≤ n) :
    ∃ (c : ℝ) (x : Fin n → ℝ), (hammingNorm (c • x) : ℝ) ≠ |c| * (hammingNorm x : ℝ) := by
  let x : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have hx1 : hammingNorm x = 1 := by
    simpa [x] using hammingNorm_smul_single_eq_one hn (c := 1) one_ne_zero
  have h2x1 : hammingNorm ((2 : ℝ) • x) = 1 :=
    hammingNorm_smul_single_eq_one hn (c := 2) two_ne_zero
  refine ⟨2, x, ?_⟩
  rw [hx1, h2x1]
  norm_num

/-- For `1 ≤ n`, `x ↦ (hammingNorm x : ℝ)` cannot arise as the norm of any `NormedSpace ℝ`
structure on `Fin n → ℝ`. -/
theorem not_exists_normedSpace_hammingNorm {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ (instG : NormedAddCommGroup (Fin n → ℝ))
        (_ : @NormedSpace ℝ (Fin n → ℝ) _ instG.toSeminormedAddCommGroup),
        ∀ x : Fin n → ℝ, @norm _ instG.toNorm x = (hammingNorm x : ℝ) := by
  rintro ⟨instG, instS, hnorm⟩
  let x : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have hx1 : hammingNorm x = 1 := by
    simpa [x] using hammingNorm_smul_single_eq_one hn (c := 1) one_ne_zero
  let c : ℝ := (n + 1 : ℝ)
  have hc_pos : 0 < c := by positivity
  let y : Fin n → ℝ := @HSMul.hSMul ℝ (Fin n → ℝ) (Fin n → ℝ)
    (@instHSMul _ _ instS.toModule.toSMul) c x
  have hle := @NormedSpace.norm_smul_le ℝ (Fin n → ℝ) _ instG.toSeminormedAddCommGroup instS
    c⁻¹ y
  have hinv : @HSMul.hSMul ℝ (Fin n → ℝ) (Fin n → ℝ) (@instHSMul _ _ instS.toModule.toSMul) c⁻¹
      y = x := by
    have hmul : @HSMul.hSMul ℝ (Fin n → ℝ) (Fin n → ℝ) (@instHSMul _ _ instS.toModule.toSMul)
        c⁻¹ y =
        @HSMul.hSMul ℝ (Fin n → ℝ) (Fin n → ℝ) (@instHSMul _ _ instS.toModule.toSMul)
          (c⁻¹ * c) x := (instS.toModule.mul_smul c⁻¹ c x).symm
    have hone : @HSMul.hSMul ℝ (Fin n → ℝ) (Fin n → ℝ) (@instHSMul _ _ instS.toModule.toSMul)
        1 x = x := instS.toModule.one_smul x
    rw [hmul, inv_mul_cancel₀ hc_pos.ne', hone]
  have hy_bound : (hammingNorm y : ℝ) ≤ n := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (hammingNorm_le_card_fintype (x := y))
  have hle' : @norm _ instG.toNorm x ≤ ‖c⁻¹‖ * @norm _ instG.toNorm y := by
    rw [← hinv]
    exact hle
  have h1 : (1 : ℝ) ≤ ‖c⁻¹‖ * (hammingNorm y : ℝ) := by
    simpa [hnorm x, hnorm y, hx1] using hle'
  have h2 : ‖c⁻¹‖ * (hammingNorm y : ℝ) ≤ c⁻¹ * n := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)]
    exact mul_le_mul_of_nonneg_left hy_bound (inv_pos.mpr hc_pos).le
  have h3 : (1 : ℝ) ≤ (n : ℝ) / c := by
    simpa [div_eq_inv_mul, mul_comm] using h1.trans h2
  rw [le_div_iff₀ hc_pos, one_mul] at h3
  dsimp only [c] at h3
  linarith

end SupportNormObstruction

/-! ### Section 2: Hausdorff distance formula (`lines 94–96`) -/

section HausdorffReal

/-- For any nonempty compact set `A` in a metric space `X` and `κ : X`, `Metric.infDist κ A` is
attained at some `α ∈ A` as `dist κ α = min_{α' ∈ A} dist κ α'`. -/
theorem exists_infDist_eq_dist {X : Type*} [MetricSpace X] {A : Set X} (hA : IsCompact A)
    (hAne : A.Nonempty) (κ : X) :
    ∃ α ∈ A, dist κ α = infDist κ A ∧ ∀ α' ∈ A, dist κ α ≤ dist κ α' := by
  obtain ⟨α, hαA, hαeq⟩ := hA.exists_infDist_eq_dist hAne κ
  refine ⟨α, hαA, hαeq.symm, fun α' hα'A ↦ ?_⟩
  rw [← hαeq]
  exact infDist_le_dist_of_mem hα'A (x := κ)

/-- For nonempty compact sets `K, A` in a metric space `X`,
`sSup ((fun x ↦ Metric.infDist x A) '' K)` is attained at some pair `(κ, α) ∈ K × A` as
`dist κ α`. -/
theorem exists_mem_sSup_infDist_eq_dist {X : Type*} [MetricSpace X] {K A : Set X}
    (hK : IsCompact K) (hKne : K.Nonempty) (hA : IsCompact A) (hAne : A.Nonempty) :
    ∃ κ ∈ K, ∃ α ∈ A, dist κ α = sSup ((fun x ↦ infDist x A) '' K) := by
  obtain ⟨κ, hκK, hmax⟩ := hK.exists_isMaxOn hKne (continuous_infDist_pt A).continuousOn
  obtain ⟨α, hαA, hαeq, _⟩ := exists_infDist_eq_dist hA hAne κ
  have hsSup : infDist κ A = sSup ((fun x ↦ infDist x A) '' K) := by
    refine le_antisymm ?_ ?_
    · exact le_csSup (hK.image (continuous_infDist_pt A)).bddAbove ⟨κ, hκK, rfl⟩
    · refine csSup_le (hKne.image _) ?_
      rintro _ ⟨x, hxK, rfl⟩
      exact hmax hxK
  exact ⟨κ, hκK, α, hαA, hαeq.trans hsSup⟩

/-- On nonempty compact sets `K, A` in a metric space `X`, Mathlib's `Metric.hausdorffDist K A`
equals `max (sSup ((fun κ ↦ infDist κ A) '' K)) (sSup ((fun α ↦ infDist α K) '' A))`. -/
theorem hausdorffDist_eq_max_sSup_infDist {X : Type*} [MetricSpace X] {K A : Set X}
    (hK : IsCompact K) (hKne : K.Nonempty) (hA : IsCompact A) (hAne : A.Nonempty) :
    hausdorffDist K A =
      max (sSup ((fun κ ↦ infDist κ A) '' K)) (sSup ((fun α ↦ infDist α K) '' A)) := by
  have hfin : hausdorffEDist K A ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hKne hAne hK.isBounded hA.isBounded
  have hfin' : hausdorffEDist A K ≠ ⊤ := by rwa [hausdorffEDist_comm]
  have hsSup_le : ∀ {C D : Set X}, IsCompact C → C.Nonempty → hausdorffEDist C D ≠ ⊤ →
      sSup ((fun x ↦ infDist x D) '' C) ≤ hausdorffDist C D := by
    intro C D _ hCne hCDfin
    refine csSup_le (hCne.image _) ?_
    rintro _ ⟨x, hxC, rfl⟩
    exact infDist_le_hausdorffDist_of_mem hxC hCDfin
  refine le_antisymm ?_ ?_
  · refine hausdorffDist_le_of_infDist (le_max_of_le_left (Real.sSup_nonneg ?_)) ?_ ?_
    · rintro _ ⟨_, _, rfl⟩; exact infDist_nonneg
    · intro x hxK
      exact (le_csSup (hK.image (continuous_infDist_pt A)).bddAbove ⟨x, hxK, rfl⟩).trans
        (le_max_left _ _)
    · intro x hxA
      exact (le_csSup (hA.image (continuous_infDist_pt K)).bddAbove ⟨x, hxA, rfl⟩).trans
        (le_max_right _ _)
  · refine max_le (hsSup_le hK hKne hfin) ?_
    rw [hausdorffDist_comm]
    exact hsSup_le hA hAne hfin'

/-- For any nonempty compact set `A ⊆ ℝ` and `κ : ℝ`, the distance `Metric.infDist κ A` is
attained at some `α ∈ A` as `|κ - α| = min_{α' ∈ A} |κ - α'|` (matching literal `|κ - α|` at
`line 95`). -/
theorem exists_infDist_eq_abs_sub_real {A : Set ℝ} (hA : IsCompact A) (hAne : A.Nonempty)
    (κ : ℝ) : ∃ α ∈ A, |κ - α| = infDist κ A ∧ ∀ α' ∈ A, |κ - α| ≤ |κ - α'| := by
  simpa [Real.dist_eq] using exists_infDist_eq_dist hA hAne κ

/-- For nonempty compact sets `K, A ⊆ ℝ`, `sSup ((fun x ↦ Metric.infDist x A) '' K)` is attained
at some pair `(κ, α) ∈ K × A` as `|κ - α|` (`line 95`). -/
theorem exists_mem_sSup_infDist_eq_abs_sub {K A : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hA : IsCompact A) (hAne : A.Nonempty) :
    ∃ κ ∈ K, ∃ α ∈ A, |κ - α| = sSup ((fun x ↦ infDist x A) '' K) := by
  simpa [Real.dist_eq] using exists_mem_sSup_infDist_eq_dist hK hKne hA hAne

/-- On nonempty compact sets `K, A ⊆ ℝ`, Mathlib's `Metric.hausdorffDist K A` equals
`max (sSup ((fun κ ↦ infDist κ A) '' K)) (sSup ((fun α ↦ infDist α K) '' A))` (`line 95`). -/
theorem hausdorffDist_real_eq_max_sSup_infDist {K A : Set ℝ} (hK : IsCompact K)
    (hKne : K.Nonempty) (hA : IsCompact A) (hAne : A.Nonempty) :
    hausdorffDist K A =
      max (sSup ((fun κ ↦ infDist κ A) '' K)) (sSup ((fun α ↦ infDist α K) '' A)) :=
  hausdorffDist_eq_max_sSup_infDist hK hKne hA hAne

end HausdorffReal

/-! ### Section 3: Metric spaces, balls, open/closed/bounded sets, and examples -/

section MetricDefs

/-- Definition 1 (`lines 108–117`): predicate stating that `ρ : X → X → ℝ` satisfies the metric
axioms: nonnegativity, separation (`ρ x y = 0 ↔ x = y`), symmetry, and triangle inequality. -/
@[expose]
def IsMetricFun {X : Type*} (ρ : X → X → ℝ) : Prop :=
  (∀ x y : X, 0 ≤ ρ x y) ∧ (∀ x y : X, ρ x y = 0 ↔ x = y) ∧
    (∀ x y : X, ρ x y = ρ y x) ∧ (∀ x y z : X, ρ x z ≤ ρ x y + ρ y z)

/-- Definitional expansion of `IsMetricFun`. -/
theorem isMetricFun_def {X : Type*} (ρ : X → X → ℝ) :
    IsMetricFun ρ = ((∀ x y : X, 0 ≤ ρ x y) ∧ (∀ x y : X, ρ x y = 0 ↔ x = y) ∧
      (∀ x y : X, ρ x y = ρ y x) ∧ (∀ x y z : X, ρ x z ≤ ρ x y + ρ y z)) := rfl

/-- Characterization of `IsMetricFun`. -/
@[grind =]
theorem isMetricFun_iff {X : Type*} {ρ : X → X → ℝ} :
    IsMetricFun ρ ↔ (∀ x y : X, 0 ≤ ρ x y) ∧ (∀ x y : X, ρ x y = 0 ↔ x = y) ∧
      (∀ x y : X, ρ x y = ρ y x) ∧ (∀ x y z : X, ρ x z ≤ ρ x y + ρ y z) := Iff.rfl

theorem IsMetricFun.nonneg {X : Type*} {ρ : X → X → ℝ} (hρ : IsMetricFun ρ) (x y : X) :
    0 ≤ ρ x y := hρ.1 x y

theorem IsMetricFun.eq_zero_iff {X : Type*} {ρ : X → X → ℝ} (hρ : IsMetricFun ρ) (x y : X) :
    ρ x y = 0 ↔ x = y := hρ.2.1 x y

theorem IsMetricFun.self {X : Type*} {ρ : X → X → ℝ} (hρ : IsMetricFun ρ) (x : X) :
    ρ x x = 0 := (hρ.eq_zero_iff x x).mpr rfl

theorem IsMetricFun.comm {X : Type*} {ρ : X → X → ℝ} (hρ : IsMetricFun ρ) (x y : X) :
    ρ x y = ρ y x := hρ.2.2.1 x y

theorem IsMetricFun.triangle {X : Type*} {ρ : X → X → ℝ} (hρ : IsMetricFun ρ) (x y z : X) :
    ρ x z ≤ ρ x y + ρ y z := hρ.2.2.2 x y z

/-- Every Mathlib `MetricSpace` distance satisfies `IsMetricFun`. -/
theorem isMetricFun_dist (X : Type*) [MetricSpace X] : IsMetricFun (dist : X → X → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, fun _ _ ↦ dist_comm _ _,
    fun _ _ _ ↦ dist_triangle _ _ _⟩

/-- The topological space structure induced by a metric function `ρ : X → X → ℝ` via open balls
(Definition 4). -/
@[expose, instance_reducible]
def metricTopologyOfIsMetricFun {X : Type*} (ρ : X → X → ℝ) : TopologicalSpace X where
  IsOpen A := ∀ α ∈ A, ∃ r > 0, {x : X | ρ x α < r} ⊆ A
  isOpen_univ := fun _ _ ↦ ⟨1, one_pos, fun _ _ ↦ trivial⟩
  isOpen_inter A B hA hB α hα := by
    obtain ⟨r₁, hr₁, hsub₁⟩ := hA α hα.1
    obtain ⟨r₂, hr₂, hsub₂⟩ := hB α hα.2
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx ↦ ?_⟩
    have hx' : ρ x α < min r₁ r₂ := hx
    exact ⟨hsub₁ (lt_of_lt_of_le hx' (min_le_left _ _)),
      hsub₂ (lt_of_lt_of_le hx' (min_le_right _ _))⟩
  isOpen_sUnion S hS α hα := by
    obtain ⟨A, hAS, hαA⟩ := Set.mem_sUnion.mp hα
    obtain ⟨r, hr, hsub⟩ := hS A hAS α hαA
    exact ⟨r, hr, fun x hx ↦ Set.mem_sUnion.mpr ⟨A, hAS, hsub hx⟩⟩

/-- Canonical `MetricSpace` structure induced by a metric function `hρ : IsMetricFun ρ` on the
open-ball topology `metricTopologyOfIsMetricFun ρ`. -/
@[expose, instance_reducible]
noncomputable def metricSpaceOfIsMetricFun {X : Type*} {ρ : X → X → ℝ} (hρ : IsMetricFun ρ) :
    MetricSpace X :=
  @MetricSpace.ofDistTopology X (metricTopologyOfIsMetricFun ρ) ρ hρ.self hρ.comm hρ.triangle
    (fun s ↦ by
      change (∀ α ∈ s, ∃ r > 0, {x : X | ρ x α < r} ⊆ s) ↔
        ∀ x ∈ s, ∃ ε > 0, ∀ y, ρ x y < ε → y ∈ s
      constructor
      · intro hs x hx
        obtain ⟨r, hr, hsub⟩ := hs x hx
        exact ⟨r, hr, fun y hy ↦ hsub (by change ρ y x < r; rw [hρ.comm]; exact hy)⟩
      · intro hs x hx
        obtain ⟨ε, hε, hsub⟩ := hs x hx
        exact ⟨ε, hε, fun y hy ↦ hsub y (by rw [hρ.comm]; exact hy)⟩)
    (fun x y h ↦ (hρ.eq_zero_iff x y).mp h)

/-- The distance of `metricSpaceOfIsMetricFun hρ` coincides pointwise with `ρ`. -/
theorem dist_metricSpaceOfIsMetricFun {X : Type*} {ρ : X → X → ℝ} (hρ : IsMetricFun ρ)
    (x y : X) : @dist X (metricSpaceOfIsMetricFun hρ).toDist x y = ρ x y := rfl

section BallAndSetBridges

variable {X : Type*} [MetricSpace X]

/-- Definition 2 (`lines 119–123`): open ball `S_d(x₀, r) = {x : X | dist x x₀ < r}`. -/
theorem setOf_dist_lt_eq_ball (x₀ : X) (r : ℝ) : {x : X | dist x x₀ < r} = ball x₀ r := rfl

/-- Definition 3 (`lines 124–128`): closed ball `S̃_d(x₀, r) = {x : X | dist x x₀ ≤ r}`. -/
theorem setOf_dist_le_eq_closedBall (x₀ : X) (r : ℝ) :
    {x : X | dist x x₀ ≤ r} = closedBall x₀ r := rfl

/-- Definition 4 (`lines 129–132`): open-set characterization via open balls. -/
theorem isOpen_iff_subset_ball {A : Set X} :
    IsOpen A ↔ ∀ α ∈ A, ∃ r > 0, ball α r ⊆ A :=
  Metric.isOpen_iff

/-- Definition 5 (`lines 133–136`): a set is closed iff its complement is open. -/
theorem isClosed_iff_compl_isOpen {B : Set X} : IsClosed B ↔ IsOpen Bᶜ :=
  isOpen_compl_iff.symm

/-- Definition 6 (`lines 137–140`): boundedness in a nonempty metric space via open balls. -/
theorem isBounded_iff_exists_subset_ball [Nonempty X] {Γ : Set X} :
    IsBounded Γ ↔ ∃ x₀ : X, ∃ r > 0, Γ ⊆ ball x₀ r := by
  constructor
  · intro hΓ
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball x₀).mp hΓ
    exact ⟨x₀, max r 1, by positivity, hr.trans (ball_subset_ball (le_max_left _ _))⟩
  · rintro ⟨x₀, r, _, hsub⟩
    exact (Metric.isBounded_iff_subset_ball x₀).mpr ⟨r, hsub⟩

end BallAndSetBridges

section StandardExamples

/-- Manhattan (`d₁`) metric on `ℝ^n` represented by `PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
theorem piLp_one_real_dist_eq {n : ℕ} (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    dist x y = ∑ i : Fin n, |x i - y i| := by
  simpa [Real.dist_eq] using PiLp.dist_eq_of_L1 x y

/-- Euclidean (`d₂`) metric on `ℝ^n` represented by `PiLp 2 (fun _ : Fin n ↦ ℝ)`. -/
theorem piLp_two_real_dist_eq {n : ℕ} (x y : PiLp 2 (fun _ : Fin n ↦ ℝ)) :
    dist x y = √(∑ i : Fin n, (x i - y i) ^ 2) := by
  simpa [Real.dist_eq, sq_abs] using PiLp.dist_eq_of_L2 x y

/-- Closed ball centered at `0` in `(ℝ², d₁)` (Figure 5 (i)). -/
theorem mem_closedBall_zero_piLp_one_fin_two {x : PiLp 1 (fun _ : Fin 2 ↦ ℝ)} {r : ℝ} :
    x ∈ closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) r ↔ |x 0| + |x 1| ≤ r := by
  rw [mem_closedBall_zero_iff, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

/-- Closed ball centered at `0` in `(ℝ², d₂)` (Figure 5 (ii)). -/
theorem mem_closedBall_zero_piLp_two_fin_two {x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)} {r : ℝ} :
    x ∈ closedBall (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) r ↔ √(x 0 ^ 2 + x 1 ^ 2) ≤ r := by
  rw [mem_closedBall_zero_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

end StandardExamples

/-! ### Discrete metric $\sigma_0$ (Equation (1)) -/

/-- Type copy of `X` equipped with the $0$–$1$ discrete metric $\sigma_0(x, y)$ (Equation (1)). -/
@[ext]
structure DiscreteMetric (X : Type*) where
  /-- The underlying point of `X`. -/
  val : X

namespace DiscreteMetric

/-- Equivalence from `DiscreteMetric X` to `X`. -/
@[expose]
def ofDiscreteMetric {X : Type*} : DiscreteMetric X ≃ X where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence from `X` to `DiscreteMetric X`. -/
@[expose]
def toDiscreteMetric {X : Type*} : X ≃ DiscreteMetric X := ofDiscreteMetric.symm

theorem mk_eq_toDiscreteMetric {X : Type*} :
    (mk : X → DiscreteMetric X) = toDiscreteMetric := rfl

theorem val_eq_ofDiscreteMetric {X : Type*} :
    (val : DiscreteMetric X → X) = ofDiscreteMetric := rfl

@[simp]
theorem ofDiscreteMetric_toDiscreteMetric {X : Type*} (x : X) :
    (toDiscreteMetric x).ofDiscreteMetric = x := rfl

@[simp]
theorem toDiscreteMetric_ofDiscreteMetric {X : Type*} (x : DiscreteMetric X) :
    toDiscreteMetric x.ofDiscreteMetric = x := rfl

theorem toDiscreteMetric_inj {X : Type*} {x y : X} :
    toDiscreteMetric x = toDiscreteMetric y ↔ x = y :=
  toDiscreteMetric.injective.eq_iff

instance {X : Type*} [Inhabited X] : Inhabited (DiscreteMetric X) :=
  ⟨toDiscreteMetric default⟩

instance {X : Type*} [Nonempty X] : Nonempty (DiscreteMetric X) :=
  ⟨toDiscreteMetric (Classical.arbitrary X)⟩

instance {X : Type*} [Nontrivial X] : Nontrivial (DiscreteMetric X) :=
  ofDiscreteMetric.symm.injective.nontrivial

instance {X : Type*} : TopologicalSpace (DiscreteMetric X) := ⊥

instance {X : Type*} : DiscreteTopology (DiscreteMetric X) := ⟨rfl⟩

/-- The $0$–$1$ discrete distance function on `DiscreteMetric X`. -/
noncomputable instance instDistDiscreteMetric {X : Type*} : Dist (DiscreteMetric X) :=
  ⟨fun x y ↦ @ite ℝ (x = y) (Classical.propDecidable (x = y)) 0 1⟩

/-- Explicit formula for the discrete metric $\sigma_0$ (Equation (1)). -/
theorem dist_eq {X : Type*} (x y : DiscreteMetric X) [Decidable (x = y)] :
    dist x y = if x = y then (0 : ℝ) else 1 := by
  change (@ite ℝ (x = y) (Classical.propDecidable (x = y)) 0 1) = if x = y then 0 else 1
  by_cases h : x = y <;> simp [h]

/-- The discrete distance function satisfies `IsMetricFun`. -/
theorem isMetricFun_dist (X : Type*) :
    IsMetricFun (dist : DiscreteMetric X → DiscreteMetric X → ℝ) := by
  classical
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · by_cases h : x = y <;> simp [dist_eq, h]
  · by_cases h : x = y <;> simp [dist_eq, h]
  · by_cases h : x = y <;> simp [dist_eq, h, eq_comm]
  · by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;>
      simp_all [dist_eq]

/-- Canonical `MetricSpace` instance on `DiscreteMetric X` with the discrete topology. -/
noncomputable instance {X : Type*} : MetricSpace (DiscreteMetric X) :=
  MetricSpace.ofDistTopology dist
    (fun x ↦ (isMetricFun_dist X).self x)
    (fun x y ↦ (isMetricFun_dist X).comm x y)
    (fun x y z ↦ (isMetricFun_dist X).triangle x y z)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, one_pos, fun y hy ↦ by
        classical
        have hxy : x = y := by
          by_contra hne
          rw [dist_eq] at hy
          simp [hne] at hy
        rwa [← hxy]⟩,
      fun _ ↦ isOpen_discrete s⟩)
    (fun x y h ↦ ((isMetricFun_dist X).eq_zero_iff x y).mp h)

theorem dist_of_ne {X : Type*} {x y : DiscreteMetric X} (h : x ≠ y) : dist x y = 1 := by
  classical
  simp [dist_eq, h]

theorem dist_toDiscreteMetric {X : Type*} (x y : X) [Decidable (x = y)] :
    dist (toDiscreteMetric x) (toDiscreteMetric y) = if x = y then (0 : ℝ) else 1 := by
  classical
  rw [dist_eq]
  by_cases h : x = y <;> simp [h]

end DiscreteMetric

/-- Exact evaluation of `dist` on `DiscreteMetric X` (Equation (1)). -/
theorem dist_discreteMetric {X : Type*} (x y : DiscreteMetric X) [Decidable (x = y)] :
    dist x y = if x = y then (0 : ℝ) else 1 :=
  DiscreteMetric.dist_eq x y

/-- `DiscreteMetric` distance satisfies `IsMetricFun`. -/
theorem isMetricFun_discreteMetric (X : Type*) :
    IsMetricFun (dist : DiscreteMetric X → DiscreteMetric X → ℝ) :=
  DiscreteMetric.isMetricFun_dist X

/-- Closed balls in `(X, σ₀)`: `{x₀}` for `0 ≤ r < 1` (covering both `0 < r < 1` and `r = 0`),
and `Set.univ` for `1 ≤ r` (`lines 150–159`). -/
theorem closedBall_discreteMetric {X : Type*} (x₀ : DiscreteMetric X) {r : ℝ} (hr : 0 ≤ r) :
    closedBall x₀ r = if r < 1 then ({x₀} : Set (DiscreteMetric X)) else Set.univ := by
  classical
  split_ifs with hr1
  · ext x
    simp only [mem_closedBall, mem_singleton_iff, dist_discreteMetric]
    by_cases h : x = x₀ <;> simp [h, hr, hr1.not_ge]
  · ext x
    simp only [mem_closedBall, mem_univ, iff_true, dist_discreteMetric]
    by_cases h : x = x₀
    · simp [h, hr]
    · simp [h, not_lt.mp hr1]

/-- Subspace closed balls in `(a, b) ⊆ ℝ` under `σ₀` (Figure 5 (iii)). -/
theorem closedBall_discreteMetric_Ioo {a b : ℝ} (x₀ : DiscreteMetric (Set.Ioo a b)) {r : ℝ}
    (hr : 0 ≤ r) :
    closedBall x₀ r = if r < 1 then ({x₀} : Set (DiscreteMetric (Set.Ioo a b))) else Set.univ :=
  closedBall_discreteMetric x₀ hr

end MetricDefs

/-! ### Section 3.1: Cartesian product $p$-metrics (Equation (2)) -/

section ProductMetrics

/-- Product $p$-metric formula (Equation (2)) for `1 ≤ p < ∞` on `PiLp p X`. -/
theorem piLp_dist_eq_rpow {n : ℕ} {X : Fin n → Type*} [∀ i, MetricSpace (X i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (x y : PiLp p X) :
    dist x y = (∑ i : Fin n, dist (x i) (y i) ^ p.toReal) ^ (1 / p.toReal) :=
  PiLp.dist_eq_sum (p.toReal_pos_iff_ne_top.mpr hp) x y

/-- Product `∞`-metric formula (Equation (2)) for `p = ∞` and `1 ≤ n` on `PiLp ⊤ X`. -/
theorem piLp_dist_top_eq_sup' {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Type*}
    [∀ i, MetricSpace (X i)] (x y : PiLp ⊤ X) :
    dist x y =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ dist (x i) (y i)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [PiLp.dist_eq_iSup]
  exact le_antisymm
    (ciSup_le fun i ↦ Finset.le_sup' (fun j ↦ dist (x j) (y j)) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦
      le_ciSup (Finite.bddAbove_range (fun k ↦ dist (x k) (y k))) i)

/-- Coordinate-slice compatibility (`line 183`): fixing all coordinates except `i` on `PiLp p X`
recovers the coordinate metric `dist a b` for every `1 ≤ p ≤ ∞`. -/
theorem dist_piLp_update_eq {n : ℕ} {X : Fin n → Type*} [∀ i, MetricSpace (X i)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (y : PiLp p X) (i : Fin n) (a b : X i) :
    dist (WithLp.toLp p (Function.update (WithLp.ofLp y) i a))
      (WithLp.toLp p (Function.update (WithLp.ofLp y) i b)) = dist a b := by
  classical
  have : Nonempty (Fin n) := ⟨i⟩
  rcases p.dichotomy with rfl | hp1
  · rw [PiLp.dist_eq_iSup]
    refine le_antisymm (ciSup_le fun j ↦ ?_) ?_
    · by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    · simpa using
        le_ciSup (Finite.bddAbove_range
          (fun j ↦ dist (WithLp.toLp ⊤ (Function.update (WithLp.ofLp y) i a) j)
            (WithLp.toLp ⊤ (Function.update (WithLp.ofLp y) i b) j))) i
  · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp1
    rw [PiLp.dist_eq_sum hp0]
    have hsum : ∑ j : Fin n,
        dist (WithLp.toLp p (Function.update (WithLp.ofLp y) i a) j)
          (WithLp.toLp p (Function.update (WithLp.ofLp y) i b) j) ^ p.toReal =
        dist a b ^ p.toReal := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Function.update_of_ne hji, Real.zero_rpow hp0.ne']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, one_div, Real.rpow_rpow_inv dist_nonneg hp0.ne']

/-- Footnote 4 (`line 171`): for `0 < p < 1`, the triangle inequality for `d_p` on `PiLp` fails
whenever at least two distinct coordinate spaces are nontrivial (assuming each factor is nonempty).
-/
theorem not_triangle_piLp_of_lt_one {n : ℕ} {X : Fin n → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, Nonempty (X i)] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (htwo : ∃ i j : Fin n, i ≠ j ∧ Nontrivial (X i) ∧ Nontrivial (X j)) :
    ∃ x y z : PiLp (ENNReal.ofReal p) X, dist x y + dist y z < dist x z := by
  classical
  rcases htwo with ⟨i, j, hij, ⟨a₀, a₁, ha⟩, ⟨b₀, b₁, hb⟩⟩
  let q := ENNReal.ofReal p
  have hq : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hq0 : 0 < q.toReal := hq.symm ▸ hp0
  let base₀ : ∀ k, X k := fun k ↦ Classical.arbitrary (X k)
  let base : ∀ k, X k := Function.update (Function.update base₀ j b₀) i a₀
  let x : PiLp q X := WithLp.toLp q base
  let y : PiLp q X := WithLp.toLp q (Function.update base i a₁)
  let z : PiLp q X := WithLp.toLp q (Function.update (Function.update base i a₁) j b₁)
  have hbase_i : base i = a₀ := Function.update_self i a₀ _
  have hbase_j : base j = b₀ := by
    dsimp only [base]
    rw [Function.update_of_ne hij.symm, Function.update_self j b₀ _]
  have hd_xy : dist x y = dist a₀ a₁ := by
    rw [PiLp.dist_eq_sum hq0, hq]
    have hsum : ∑ k : Fin n, dist (x k) (y k) ^ p = dist a₀ a₁ ^ p := by
      rw [Finset.sum_eq_single i]
      · simp [x, y, hbase_i]
      · intro k _ hki
        simp [x, y, Function.update_of_ne hki, Real.zero_rpow hp0.ne']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, one_div, Real.rpow_rpow_inv dist_nonneg hp0.ne']
  have hd_yz : dist y z = dist b₀ b₁ := by
    rw [PiLp.dist_eq_sum hq0, hq]
    have hsum : ∑ k : Fin n, dist (y k) (z k) ^ p = dist b₀ b₁ ^ p := by
      rw [Finset.sum_eq_single j]
      · simp [y, z, Function.update_of_ne hij.symm, hbase_j]
      · intro k _ hkj
        simp [y, z, Function.update_of_ne hkj, Real.zero_rpow hp0.ne']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum, one_div, Real.rpow_rpow_inv dist_nonneg hp0.ne']
  have hd_xz : dist x z = (dist a₀ a₁ ^ p + dist b₀ b₁ ^ p) ^ (1 / p) := by
    rw [PiLp.dist_eq_sum hq0, hq]
    have hsum : ∑ k : Fin n, dist (x k) (z k) ^ p = dist a₀ a₁ ^ p + dist b₀ b₁ ^ p := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n))), Finset.sum_pair hij]
      · simp [x, z, Function.update_of_ne hij, hbase_i, hbase_j]
      · intro k _ hk
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [x, z, Function.update_of_ne hk.1, Function.update_of_ne hk.2, Real.zero_rpow hp0.ne']
    rw [hsum]
  have ha_pos : 0 < dist a₀ a₁ := dist_pos.mpr ha
  have hb_pos : 0 < dist b₀ b₁ := dist_pos.mpr hb
  have hap_pos : 0 < dist a₀ a₁ ^ p := Real.rpow_pos_of_pos ha_pos p
  have hbp_pos : 0 < dist b₀ b₁ ^ p := Real.rpow_pos_of_pos hb_pos p
  have hinv_gt : 1 < 1 / p := (one_lt_div hp0).mpr hp1
  have hpow_lt : (dist a₀ a₁ ^ p + dist b₀ b₁ ^ p) ^ (1 / p) >
      ((dist a₀ a₁ ^ p) ^ (1 / p) + (dist b₀ b₁ ^ p) ^ (1 / p)) := by
    have h1 : (dist a₀ a₁ ^ p + dist b₀ b₁ ^ p) ^ (1 / p) =
        (dist a₀ a₁ ^ p + dist b₀ b₁ ^ p) *
          (dist a₀ a₁ ^ p + dist b₀ b₁ ^ p) ^ (1 / p - 1) := by
      rw [← Real.rpow_one_add' (by positivity) (by linarith)]
      ring_nf
    have hlt1 : (dist a₀ a₁ ^ p) ^ (1 / p - 1) <
        (dist a₀ a₁ ^ p + dist b₀ b₁ ^ p) ^ (1 / p - 1) :=
      Real.rpow_lt_rpow hap_pos.le (lt_add_of_pos_right _ hbp_pos) (sub_pos.mpr hinv_gt)
    have hlt2 : (dist b₀ b₁ ^ p) ^ (1 / p - 1) <
        (dist a₀ a₁ ^ p + dist b₀ b₁ ^ p) ^ (1 / p - 1) :=
      Real.rpow_lt_rpow hbp_pos.le (lt_add_of_pos_left _ hap_pos) (sub_pos.mpr hinv_gt)
    have hpowA : (dist a₀ a₁ ^ p) ^ (1 / p) =
        dist a₀ a₁ ^ p * (dist a₀ a₁ ^ p) ^ (1 / p - 1) := by
      rw [← Real.rpow_one_add' hap_pos.le (by linarith)]
      ring_nf
    have hpowB : (dist b₀ b₁ ^ p) ^ (1 / p) =
        dist b₀ b₁ ^ p * (dist b₀ b₁ ^ p) ^ (1 / p - 1) := by
      rw [← Real.rpow_one_add' hbp_pos.le (by linarith)]
      ring_nf
    calc (dist a₀ a₁ ^ p) ^ (1 / p) + (dist b₀ b₁ ^ p) ^ (1 / p)
        = dist a₀ a₁ ^ p * (dist a₀ a₁ ^ p) ^ (1 / p - 1) +
            dist b₀ b₁ ^ p * (dist b₀ b₁ ^ p) ^ (1 / p - 1) := by rw [hpowA, hpowB]
      _ < dist a₀ a₁ ^ p * (dist a₀ a₁ ^ p + dist b₀ b₁ ^ p) ^ (1 / p - 1) +
            dist b₀ b₁ ^ p * (dist a₀ a₁ ^ p + dist b₀ b₁ ^ p) ^ (1 / p - 1) :=
          add_lt_add (mul_lt_mul_of_pos_left hlt1 hap_pos) (mul_lt_mul_of_pos_left hlt2 hbp_pos)
      _ = (dist a₀ a₁ ^ p + dist b₀ b₁ ^ p) ^ (1 / p) := by rw [← add_mul, ← h1]
  have hA : (dist a₀ a₁ ^ p) ^ (1 / p) = dist a₀ a₁ := by
    rw [one_div, Real.rpow_rpow_inv dist_nonneg hp0.ne']
  have hB : (dist b₀ b₁ ^ p) ^ (1 / p) = dist b₀ b₁ := by
    rw [one_div, Real.rpow_rpow_inv dist_nonneg hp0.ne']
  refine ⟨x, y, z, ?_⟩
  rw [hd_xy, hd_yz, hd_xz]
  linarith [hA, hB]

/-- Specialization of Footnote 4 (`line 171`) to `ℝ^n` (`2 ≤ n`, `0 < p < 1`). -/
theorem not_triangle_piLp_real_of_lt_one {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∃ x y z : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ), dist x y + dist y z < dist x z :=
  not_triangle_piLp_of_lt_one hp0 hp1 ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp,
    inferInstance, inferInstance⟩

/-- Sharpness of Footnote 4 at `n = 1`: on `PiLp (ENNReal.ofReal p) (fun _ : Fin 1 ↦ ℝ)`, the
triangle inequality holds for every `0 < p`, including `0 < p < 1`. -/
theorem triangle_piLp_fin_one_of_pos {p : ℝ} (hp0 : 0 < p)
    (x y z : PiLp (ENNReal.ofReal p) (fun _ : Fin 1 ↦ ℝ)) :
    dist x z ≤ dist x y + dist y z := by
  have hq : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hq0 : 0 < (ENNReal.ofReal p).toReal := hq.symm ▸ hp0
  have hd : ∀ u v : PiLp (ENNReal.ofReal p) (fun _ : Fin 1 ↦ ℝ),
      dist u v = dist (u 0) (v 0) := fun u v ↦ by
    rw [PiLp.dist_eq_sum hq0, hq, Fin.sum_univ_one, one_div, Real.rpow_rpow_inv dist_nonneg hp0.ne']
  rw [hd x z, hd x y, hd y z]
  exact dist_triangle _ _ _

end ProductMetrics

end Papers.arxiv_1203_4579
