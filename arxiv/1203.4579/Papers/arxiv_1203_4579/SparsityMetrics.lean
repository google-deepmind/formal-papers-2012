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

public import Mathlib.Topology.MetricSpace.Snowflaking
public import Papers.arxiv_1203_4579.Metrics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.MeanInequalities

/-!
# Sparsity Metrics, Power-Law Limits, and Mixed Product Metrics (`arXiv:1203.4579v2`, §3.2)

Formalizes Section 3.2 of Leoni Dalla and George K. Papageorgiou, *Metrics and norms used for
obtaining sparse solutions to underdetermined Systems of Linear Equations* (`arXiv:1203.4579v2`),
using canonical `Mathlib` and `TauCeti` carriers (`Metric.Snowflaking`, `PiLp`, `WithLp`,
`Hamming`, `DiscreteMetric`, and `Real.Lq_le_Lp_of_nonneg`):

1. **Snowflake metric $\sigma_s$ on $\mathbb{R}$ (`lines 186–190`, Equation (3))**:
   $\sigma_s(x, y) = |x - y|^s$ for $0 < s \le 1$ via `Metric.Snowflaking ℝ s hs₀ hs₁`, the
   isometry $\sigma_1 = \sigma_{|\cdot|}$, failure of the triangle inequality for $s > 1$, and the
   limit $\lim_{s \to 0^+} \sigma_s(x, y) = \sigma_0(x, y)$.
2. **Usual $p$-metrics in $\mathbb{R}^n$ (Equation (4), Figure 6)**: explicit formulas on
   `PiLp p (fun _ : Fin n ↦ ℝ)` for $1 \le p \le \infty$, antitonicity in $p$ and closed-ball
   inclusions, pointwise convergence as $p \to \infty$ and $p \to 1^+$, and unit-ball limit
   descriptions ($\bigcap_{p > 1} \widetilde{S}_p = \widetilde{S}_1$ and
   $\overline{\bigcup_{p \ge 1} \widetilde{S}_p} = \widetilde{S}_\infty$).
3. **Snowflake and discrete product $p$-metrics (Equations (5)–(10))**: $d_{(\sigma_s; p)}$ on
   `PiLp p (fun _ : Fin n ↦ Metric.Snowflaking ℝ s hs₀ hs₁)`, $d_{(\sigma_0; p)}$ on
   `PiLp p (fun _ : Fin n ↦ DiscreteMetric ℝ)`, the isometry between $d_0$ and `Hamming`, and the
   sparsity limit $\lim_{s \to 0^+} d_s(\mathbf{x}, \mathbf{y}) = d_0(\mathbf{x}, \mathbf{y})$.
4. **Closed-ball behavior in $\mathbb{R}^2$ (`line 256`, Figure 7)**: exact shape of
   $\widetilde{S}_0(\mathbf{0}, r)$, strict nestedness and intersection limit for $0 < r < 1$,
   counterexamples to `line 256` at $r = 1$ and $r = 2$, and sharp repaired statements on
   $(1, 2)$, $[2, \infty)$, and $(2, \infty)$.
5. **Mixed product metrics (Equations (11)–(12), Figure 8)**: `WithLp p (DiscreteMetric ℝ × ℝ)`
   and exact closed-ball piecewise descriptions.

## Main declarations

- `Papers.arxiv_1203_4579.snowflaking_real_dist_eq`,
  `Papers.arxiv_1203_4579.isMetricFun_rpow_abs_sub`,
  `Papers.arxiv_1203_4579.isometry_toSnowflaking_one`,
  `Papers.arxiv_1203_4579.not_triangle_rpow_abs_sub_of_one_lt`,
  `Papers.arxiv_1203_4579.tendsto_rpow_abs_sub_zero`
- `Papers.arxiv_1203_4579.piLp_real_dist_eq_rpow`,
  `Papers.arxiv_1203_4579.piLp_real_dist_top_eq_sup'`,
  `Papers.arxiv_1203_4579.piLp_real_norm_antitone`,
  `Papers.arxiv_1203_4579.closedBall_piLp_real_mono`,
  `Papers.arxiv_1203_4579.tendsto_lpNorm_atTop`,
  `Papers.arxiv_1203_4579.tendsto_lpNorm_nhdsGT_one`,
  `Papers.arxiv_1203_4579.iInter_closedBall_piLp_real_eq_one`,
  `Papers.arxiv_1203_4579.closure_iUnion_closedBall_piLp_real_eq_top`
- `Papers.arxiv_1203_4579.sparsityMetricDist`,
  `Papers.arxiv_1203_4579.sparsityMetricDist_def`,
  `Papers.arxiv_1203_4579.piLp_snowflaking_real_dist_eq_rpow`,
  `Papers.arxiv_1203_4579.piLp_snowflaking_real_dist_top_eq_sup'`,
  `Papers.arxiv_1203_4579.piLp_snowflaking_one_real_dist_eq`,
  `Papers.arxiv_1203_4579.sparsityMetricDist_eq_dist_piLp`
- `Papers.arxiv_1203_4579.piLp_discreteMetric_dist_eq_rpow`,
  `Papers.arxiv_1203_4579.piLp_discreteMetric_dist_top_eq_sup'`,
  `Papers.arxiv_1203_4579.piLp_discreteMetric_one_dist_eq_hammingDist`,
  `Papers.arxiv_1203_4579.isometry_piLp_discreteMetric_hamming`,
  `Papers.arxiv_1203_4579.hammingNorm_eq_piLp_discreteMetric_dist_zero`,
  `Papers.arxiv_1203_4579.tendsto_sparsityMetricDist_zero`
- `Papers.arxiv_1203_4579.sparsityClosedBallTwo`,
  `Papers.arxiv_1203_4579.discreteClosedBallTwo`,
  `Papers.arxiv_1203_4579.discreteClosedBallTwo_of_lt_one`,
  `Papers.arxiv_1203_4579.discreteClosedBallTwo_of_Ico_one_two`,
  `Papers.arxiv_1203_4579.discreteClosedBallTwo_of_two_le`,
  `Papers.arxiv_1203_4579.sparsityClosedBallTwo_ssubset_of_lt_one`,
  `Papers.arxiv_1203_4579.iInter_sparsityClosedBallTwo_of_lt_one`,
  `Papers.arxiv_1203_4579.sparsityClosedBallTwo_ssubset_at_one`,
  `Papers.arxiv_1203_4579.not_mem_iUnion_sparsityClosedBallTwo_at_one`,
  `Papers.arxiv_1203_4579.not_eventually_mem_sparsityClosedBallTwo_at_one`,
  `Papers.arxiv_1203_4579.sparsityClosedBallTwo_incomparable_of_Ioo_one_two`,
  `Papers.arxiv_1203_4579.eventually_mem_sparsityClosedBallTwo_iff_of_Ioo_one_two`,
  `Papers.arxiv_1203_4579.sparsityClosedBallTwo_ssubset_rev_of_two_le`,
  `Papers.arxiv_1203_4579.not_iUnion_sparsityClosedBallTwo_eq_at_two`,
  `Papers.arxiv_1203_4579.iUnion_sparsityClosedBallTwo_eq_of_two_lt`
- `Papers.arxiv_1203_4579.withLp_discrete_real_dist_eq`,
  `Papers.arxiv_1203_4579.withLp_one_discrete_real_dist_eq`,
  `Papers.arxiv_1203_4579.mem_closedBall_zero_withLp_one_discrete_real`

## Source correspondence

- Section 3.2 (`lines 186–190`, Equation (3)): `snowflaking_real_dist_eq`,
  `isMetricFun_rpow_abs_sub`, `isometry_toSnowflaking_one`,
  `not_triangle_rpow_abs_sub_of_one_lt`, `tendsto_rpow_abs_sub_zero`.
- Section 3.2 (`lines 194–212`, Equation (4), Figure 6): `piLp_real_dist_eq_rpow`,
  `piLp_real_dist_top_eq_sup'`, `piLp_real_norm_antitone`, `closedBall_piLp_real_mono`,
  `tendsto_lpNorm_atTop`, `tendsto_lpNorm_nhdsGT_one`, `iInter_closedBall_piLp_real_eq_one`,
  `closure_iUnion_closedBall_piLp_real_eq_top`.
- Section 3.2 (`lines 214–254`, Equations (5)–(10)): `piLp_snowflaking_real_dist_eq_rpow`,
  `piLp_snowflaking_one_real_dist_eq`, `piLp_discreteMetric_dist_eq_rpow`,
  `piLp_discreteMetric_one_dist_eq_hammingDist`, `isometry_piLp_discreteMetric_hamming`,
  `tendsto_sparsityMetricDist_zero`.
- Section 3.2 (`line 256`, Figure 7, `lines 264–272`): `discreteClosedBallTwo_*`,
  `sparsityClosedBallTwo_*`, `iInter_sparsityClosedBallTwo_of_lt_one`,
  `eventually_mem_sparsityClosedBallTwo_iff_of_Ioo_one_two`,
  `iUnion_sparsityClosedBallTwo_eq_of_two_lt`.
- Section 3.2 (`lines 274–295`, Equations (11)–(12), Figure 8): `withLp_discrete_real_dist_eq`,
  `withLp_one_discrete_real_dist_eq`, `mem_closedBall_zero_withLp_one_discrete_real`,
  `closedBall_withLp_one_discrete_real_half`, `closedBall_withLp_one_discrete_real_one`,
  `closedBall_withLp_one_discrete_real_three_halves`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for two boundary-value notes at `line 256`:
at $r = 1$, $\widetilde{S}_{s'}(\mathbf{0}, 1) \subset \widetilde{S}_s(\mathbf{0}, 1)$ holds
for $0 < s' < s \le 1$ (`sparsityClosedBallTwo_ssubset_at_one`) and $(2, 0) \in
\widetilde{S}_0(\mathbf{0}, 1) \setminus \bigcup_{0 < s \le 1} \widetilde{S}_s(\mathbf{0}, 1)$
(`not_mem_iUnion_sparsityClosedBallTwo_at_one`, `not_eventually_mem_sparsityClosedBallTwo_at_one`);
at $r = 2$, $(2, 2) \in \widetilde{S}_0(\mathbf{0}, 2)$ lies outside
$\bigcup_{0 < s \le 1} \widetilde{S}_s(\mathbf{0}, 2)$
(`not_iUnion_sparsityClosedBallTwo_eq_at_two`).
-/

public section

open Filter Set Bornology Metric
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1203_4579

private lemma tendsto_finset_sum {α ι : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Snowflake metrics $\sigma_s$ on $\mathbb{R}$ (`lines 186–190`, Equation (3)) -/

section SnowflakeReal

/-- Distance on `Metric.Snowflaking ℝ s hs₀ hs₁` equals `|x - y| ^ s`. -/
theorem snowflaking_real_dist_eq {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (x y : ℝ) :
    dist (Snowflaking.toSnowflaking x : Snowflaking ℝ s hs₀ hs₁)
      (Snowflaking.toSnowflaking y) = |x - y| ^ s := by
  simp [Snowflaking.dist_toSnowflaking_toSnowflaking, Real.dist_eq]

/-- For `0 < s ≤ 1`, `(x, y) ↦ |x - y| ^ s` satisfies `IsMetricFun` on `ℝ`. -/
theorem isMetricFun_rpow_abs_sub {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    IsMetricFun (fun x y : ℝ ↦ |x - y| ^ s) := by
  have hm := isMetricFun_dist (Snowflaking ℝ s hs₀ hs₁)
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simpa [snowflaking_real_dist_eq hs₀ hs₁] using
      hm.nonneg (Snowflaking.toSnowflaking x) (Snowflaking.toSnowflaking y)
  · simpa [snowflaking_real_dist_eq hs₀ hs₁, Snowflaking.toSnowflaking.injective.eq_iff] using
      hm.eq_zero_iff (Snowflaking.toSnowflaking x) (Snowflaking.toSnowflaking y)
  · simpa [snowflaking_real_dist_eq hs₀ hs₁] using
      hm.comm (Snowflaking.toSnowflaking x) (Snowflaking.toSnowflaking y)
  · simpa [snowflaking_real_dist_eq hs₀ hs₁] using
      hm.triangle (Snowflaking.toSnowflaking x) (Snowflaking.toSnowflaking y)
        (Snowflaking.toSnowflaking z)

/-- At `s = 1`, `Snowflaking.toSnowflaking : ℝ → Snowflaking ℝ 1 zero_lt_one le_rfl` is an
isometry (`σ₁ = σ_{|·|}`). -/
theorem isometry_toSnowflaking_one :
    Isometry (Snowflaking.toSnowflaking : ℝ → Snowflaking ℝ 1 zero_lt_one le_rfl) :=
  Isometry.of_dist_eq fun x y ↦ by simp [Real.dist_eq]

/-- Sharpness of `s ≤ 1`: for `1 < s`, `(x, y) ↦ |x - y| ^ s` violates the triangle inequality
on `ℝ`. -/
theorem not_triangle_rpow_abs_sub_of_one_lt {s : ℝ} (hs : 1 < s) :
    ∃ x y z : ℝ, |x - y| ^ s + |y - z| ^ s < |x - z| ^ s := by
  refine ⟨0, 1, 2, ?_⟩
  have h1 : (2 : ℝ) < (2 : ℝ) ^ s := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs
  calc |(0 : ℝ) - 1| ^ s + |(1 : ℝ) - 2| ^ s = (1 : ℝ) ^ s + (1 : ℝ) ^ s := by norm_num
    _ = 2 := by norm_num
    _ < (2 : ℝ) ^ s := h1
    _ = |(0 : ℝ) - 2| ^ s := by norm_num

/-- Equation (3): as `s → 0⁺`, `|x - y| ^ s → σ₀(x, y)` for every `x, y : ℝ`. -/
theorem tendsto_rpow_abs_sub_zero (x y : ℝ) :
    Tendsto (fun s : ℝ ↦ |x - y| ^ s) (𝓝[>] 0)
      (𝓝 (dist (DiscreteMetric.toDiscreteMetric x) (DiscreteMetric.toDiscreteMetric y))) := by
  classical
  rw [DiscreteMetric.dist_toDiscreteMetric]
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, abs_zero, ↓reduceIte]
    exact tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦ (Real.zero_rpow (Set.mem_Ioi.mp hs).ne').symm)
  · simp only [hxy, ↓reduceIte]
    have hpos : |x - y| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hxy)
    have hcont : ContinuousAt (fun s : ℝ ↦ |x - y| ^ s) 0 := Real.continuousAt_const_rpow hpos
    have htend : Tendsto (fun s : ℝ ↦ |x - y| ^ s) (𝓝[>] 0) (𝓝 (|x - y| ^ (0 : ℝ))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.rpow_zero] using htend

end SnowflakeReal

/-! ### Usual $p$-metrics in $\mathbb{R}^n$ (Equation (4), Figure 6) -/

section UsualPiLpReal

/-- Usual $p$-metric (Equation (4)) on `ℝ^n` for `1 ≤ p < ∞`. -/
theorem piLp_real_dist_eq_rpow {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (x y : PiLp p (fun _ : Fin n ↦ ℝ)) :
    dist x y = (∑ i : Fin n, |x i - y i| ^ p.toReal) ^ (1 / p.toReal) := by
  simpa [Real.dist_eq] using piLp_dist_eq_rpow hp x y

/-- Usual `∞`-metric (Equation (4)) on `ℝ^n` for `1 ≤ n`. -/
theorem piLp_real_dist_top_eq_sup' {n : ℕ} (hn : 1 ≤ n)
    (x y : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :
    dist x y =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |x i - y i|) := by
  simpa [Real.dist_eq] using piLp_dist_top_eq_sup' hn x y

/-- Antitonicity of the `ℓᵖ` norm on `ℝ^n` for `1 ≤ p ≤ q ≤ ∞`. -/
theorem piLp_real_norm_antitone {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (x : Fin n → ℝ) :
    ‖WithLp.toLp q x‖ ≤ ‖WithLp.toLp p x‖ := by
  by_cases hn : n = 0
  · subst hn
    simp [Subsingleton.elim (WithLp.toLp q x) 0, Subsingleton.elim (WithLp.toLp p x) 0]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    rcases p.dichotomy with rfl | hp1
    · have hq : q = ⊤ := top_unique hpq
      subst hq; exact le_rfl
    · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp1
      rcases q.dichotomy with rfl | hq1
      · rw [PiLp.norm_eq_ciSup]
        refine ciSup_le fun i ↦ ?_
        simpa using PiLp.norm_apply_le (WithLp.toLp p x) i
      · have hq0 : 0 < q.toReal := zero_lt_one.trans_le hq1
        have hq_ne : q ≠ ⊤ := q.toReal_pos_iff_ne_top.mp hq0
        have hle_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_ne hpq
        rw [PiLp.norm_eq_sum hq0, PiLp.norm_eq_sum hp0]
        simpa [Real.norm_eq_abs] using
          Real.Lq_le_Lp_of_nonneg (Finset.univ : Finset (Fin n)) (fun i _ ↦ abs_nonneg (x i))
            hp0 hle_real

/-- Closed-ball monotonicity for `p ≤ q` on `ℝ^n` (Figure 6). -/
theorem closedBall_piLp_real_mono {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (c : Fin n → ℝ) (r : ℝ) :
    {x : Fin n → ℝ | WithLp.toLp p x ∈ closedBall (WithLp.toLp p c) r} ⊆
      {x : Fin n → ℝ | WithLp.toLp q x ∈ closedBall (WithLp.toLp q c) r} := by
  intro x hx
  rw [Set.mem_ofPred_eq, mem_closedBall, dist_eq_norm] at hx ⊢
  exact (piLp_real_norm_antitone hpq (x - c)).trans hx

/-- Pointwise convergence of the finite `ℓᵖ` norm to the `ℓ^∞` norm as `p → ∞`
(Figure 6). -/
theorem tendsto_lpNorm_atTop {n : ℕ} (x : Fin n → ℝ) :
    Tendsto (fun p : ℝ ↦ (∑ i : Fin n, |x i| ^ p) ^ (1 / p)) atTop (𝓝 ‖WithLp.toLp ⊤ x‖) := by
  by_cases hx : x = 0
  · subst hx
    simp only [Pi.zero_apply, abs_zero, WithLp.toLp_zero, norm_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    rw [Finset.sum_eq_zero (fun _ _ ↦ Real.zero_rpow hp.ne'),
      Real.zero_rpow (one_div_ne_zero hp.ne')]
  · have hn0 : n ≠ 0 := by
      rintro rfl
      exact hx (Subsingleton.elim x 0)
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hM_pos : 0 < ‖WithLp.toLp ⊤ x‖ := norm_pos_iff.mpr (by simpa using hx)
    have hlow : ∀ᶠ p : ℝ in atTop,
        ‖WithLp.toLp ⊤ x‖ ≤ (∑ i : Fin n, |x i| ^ p) ^ (1 / p) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp1
      have hp0 : 0 < p := zero_lt_one.trans_le hp1
      have hcoord : ∀ i : Fin n, |x i| ≤ (∑ j : Fin n, |x j| ^ p) ^ (1 / p) := fun i ↦ by
        have hle : |x i| ^ p ≤ ∑ j : Fin n, |x j| ^ p :=
          Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p)
            (Finset.mem_univ i)
        have hpow : |x i| = (|x i| ^ p) ^ (1 / p) := by
          rw [one_div, Real.rpow_rpow_inv (abs_nonneg _) hp0.ne']
        rw [hpow]
        exact Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle (by positivity)
      rw [PiLp.norm_eq_ciSup]
      exact ciSup_le fun i ↦ by simpa [Real.norm_eq_abs] using hcoord i
    have hhigh : ∀ᶠ p : ℝ in atTop,
        (∑ i : Fin n, |x i| ^ p) ^ (1 / p) ≤ (n : ℝ) ^ (1 / p) * ‖WithLp.toLp ⊤ x‖ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp1
      have hp0 : 0 < p := zero_lt_one.trans_le hp1
      have hsum : ∑ i : Fin n, |x i| ^ p ≤ (n : ℝ) * ‖WithLp.toLp ⊤ x‖ ^ p := by
        calc ∑ i : Fin n, |x i| ^ p
            ≤ ∑ _i : Fin n, ‖WithLp.toLp ⊤ x‖ ^ p :=
              Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _)
                (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ x) i) hp0.le
          _ = (n : ℝ) * ‖WithLp.toLp ⊤ x‖ ^ p := by
              simp [Finset.sum_const, nsmul_eq_mul]
      calc (∑ i : Fin n, |x i| ^ p) ^ (1 / p)
          ≤ ((n : ℝ) * ‖WithLp.toLp ⊤ x‖ ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              hsum (by positivity)
        _ = (n : ℝ) ^ (1 / p) * ‖WithLp.toLp ⊤ x‖ := by
            rw [Real.mul_rpow hn_pos.le (Real.rpow_nonneg hM_pos.le _), one_div,
              Real.rpow_rpow_inv hM_pos.le hp0.ne']
    have hlim_up : Tendsto (fun p : ℝ ↦ (n : ℝ) ^ (1 / p) * ‖WithLp.toLp ⊤ x‖) atTop
        (𝓝 ‖WithLp.toLp ⊤ x‖) := by
      have hdiv : Tendsto (fun p : ℝ ↦ 1 / p) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hrpow : Tendsto (fun p : ℝ ↦ (n : ℝ) ^ (1 / p)) atTop (𝓝 ((n : ℝ) ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hn_pos.ne').tendsto.comp hdiv
      simpa [Real.rpow_zero] using hrpow.mul_const ‖WithLp.toLp ⊤ x‖
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_up hlow hhigh

/-- Pointwise convergence of the `ℓᵖ` norm to the `ℓ¹` norm as `p → 1⁺`
(Figure 6). -/
theorem tendsto_lpNorm_nhdsGT_one {n : ℕ} (x : Fin n → ℝ) :
    Tendsto (fun p : ℝ ↦ (∑ i : Fin n, |x i| ^ p) ^ (1 / p)) (𝓝[>] 1) (𝓝 ‖WithLp.toLp 1 x‖) := by
  have hsum : Tendsto (fun p : ℝ ↦ ∑ i : Fin n, |x i| ^ p) (𝓝[>] 1)
      (𝓝 (∑ i : Fin n, |x i|)) := by
    refine tendsto_finset_sum fun i _ ↦ ?_
    by_cases hxi : |x i| = 0
    · simp only [hxi]
      exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun p hp ↦
        (Real.zero_rpow (zero_lt_one.trans (Set.mem_Ioi.mp hp)).ne').symm)
    · have hc : ContinuousAt (fun p : ℝ ↦ |x i| ^ p) 1 := Real.continuousAt_const_rpow hxi
      simpa [Real.rpow_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hexp : Tendsto (fun p : ℝ ↦ (1 : ℝ) / p) (𝓝[>] 1) (𝓝 1) := by
    have hdiv : Tendsto (fun p : ℝ ↦ (1 : ℝ) / p) (𝓝[>] 1) (𝓝 ((1 : ℝ) / 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_id.mono_left nhdsWithin_le_nhds) one_ne_zero
    simpa using hdiv
  have hrpow := hsum.rpow hexp (Or.inr zero_lt_one)
  simpa [Real.rpow_one, PiLp.norm_eq_of_L1, Real.norm_eq_abs] using hrpow

/-- Intersection description of the `ℓ¹` closed ball (Figure 6):
`⋂_{p > 1} S̃_p(0, r) = S̃₁(0, r)`. -/
theorem iInter_closedBall_piLp_real_eq_one {n : ℕ} (r : ℝ) :
    (⋂ p ∈ Set.Ioi (1 : ℝ),
        {x : Fin n → ℝ | (∑ i : Fin n, |x i| ^ p) ^ (1 / p) ≤ r}) =
      {x : Fin n → ℝ | WithLp.toLp 1 x ∈ closedBall (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) r} := by
  ext x
  simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_ofPred_eq, mem_closedBall_zero_iff]
  constructor
  · intro hx
    exact le_of_tendsto (tendsto_lpNorm_nhdsGT_one x)
      (eventually_nhdsWithin_of_forall fun p hp ↦ hx p hp)
  · intro hx1 p hp
    have hfact1 : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
    have hfactp : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
    have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using hp.le
    have hant := @piLp_real_norm_antitone n 1 (ENNReal.ofReal p) hfact1 hfactp hle x
    have hp0 : 0 < (ENNReal.ofReal p).toReal := by
      rw [ENNReal.toReal_ofReal (zero_lt_one.trans hp).le]
      exact zero_lt_one.trans hp
    have heq : ‖WithLp.toLp (ENNReal.ofReal p) x‖ = (∑ i : Fin n, |x i| ^ p) ^ (1 / p) := by
      rw [PiLp.norm_eq_sum hp0, ENNReal.toReal_ofReal (zero_lt_one.trans hp).le]
      simp [Real.norm_eq_abs]
    rw [← heq]
    exact hant.trans hx1

/-- Closure-of-union description of the `ℓ^∞` closed ball (Figure 6):
for `r ≥ 0`, `closure (⋃_{p ≥ 1} S̃_p(0, r)) = S̃_∞(0, r)`. -/
theorem closure_iUnion_closedBall_piLp_real_eq_top {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    closure (⋃ p ∈ Set.Ici (1 : ℝ),
        {x : Fin n → ℝ | (∑ i : Fin n, |x i| ^ p) ^ (1 / p) ≤ r}) =
      {x : Fin n → ℝ | WithLp.toLp ⊤ x ∈ closedBall (0 : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) r} := by
  let U : Set (Fin n → ℝ) :=
    ⋃ p ∈ Set.Ici (1 : ℝ), {x : Fin n → ℝ | (∑ i : Fin n, |x i| ^ p) ^ (1 / p) ≤ r}
  let B : Set (Fin n → ℝ) :=
    {x : Fin n → ℝ | WithLp.toLp ⊤ x ∈ closedBall (0 : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) r}
  have hU_sub : U ⊆ B := by
    intro x hx
    simp only [U, Set.mem_iUnion, Set.mem_Ici, Set.mem_ofPred_eq, exists_prop] at hx
    rcases hx with ⟨p, hp1, hxp⟩
    have hfactp : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp1⟩
    have hp0 : 0 < p := zero_lt_one.trans_le hp1
    have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
    have hnorm : ‖WithLp.toLp (ENNReal.ofReal p) x‖ = (∑ i : Fin n, |x i| ^ p) ^ (1 / p) := by
      rw [PiLp.norm_eq_sum (hto.symm ▸ hp0), hto]
      simp [Real.norm_eq_abs]
    have hant := @piLp_real_norm_antitone n (ENNReal.ofReal p) ⊤ hfactp inferInstance le_top x
    simp only [B, Set.mem_ofPred_eq, mem_closedBall_zero_iff]
    exact hant.trans (hnorm.symm ▸ hxp)
  have hB_closed : IsClosed B := by
    have heq : B = (WithLp.toLp ⊤) ⁻¹'
        closedBall (0 : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) r := rfl
    rw [heq]
    exact isClosed_closedBall.preimage (PiLp.continuous_toLp ⊤ (fun _ : Fin n ↦ ℝ))
  refine le_antisymm (closure_minimal hU_sub hB_closed) fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_closedBall_zero_iff] at hx
  rcases hr.eq_or_lt with rfl | hr0
  · have hx0 : x = 0 := by
      ext i
      have hi := PiLp.norm_apply_le (WithLp.toLp ⊤ x) i
      have hxi : |x i| ≤ 0 := by simpa [Real.norm_eq_abs] using hi.trans hx
      exact abs_nonpos_iff.mp hxi
    subst hx0
    refine subset_closure ?_
    simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_ofPred_eq, exists_prop]
    exact ⟨1, le_rfl, by simp⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let θ : ℝ := max 0 (1 - ε / (2 * (r + 1)))
    have hθ0 : 0 ≤ θ := le_max_left _ _
    have hθ1 : θ < 1 := by
      refine max_lt zero_lt_one ?_
      have : 0 < ε / (2 * (r + 1)) := by positivity
      linarith
    let y : Fin n → ℝ := θ • x
    have hy_top : ‖WithLp.toLp ⊤ y‖ < r := by
      have hsmul : WithLp.toLp ⊤ y = θ • WithLp.toLp ⊤ x := rfl
      rw [hsmul, norm_smul, Real.norm_of_nonneg hθ0]
      exact (mul_le_mul_of_nonneg_left hx hθ0).trans_lt (mul_lt_of_lt_one_left hr0 hθ1)
    have htend := tendsto_lpNorm_atTop y
    obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hy_top))
    let p : ℝ := max 1 p₀
    have hyU : y ∈ U := by
      dsimp only [U]
      simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_ofPred_eq, exists_prop]
      exact ⟨p, le_max_left _ _, (hp₀ p (le_max_right _ _)).le⟩
    refine ⟨y, hyU, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    have hxi : |x i| ≤ r := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (WithLp.toLp ⊤ x) i).trans hx
    have hdiff : x i - y i = (1 - θ) * x i := by
      dsimp only [y]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have h1θ_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1.le
    have h1θ_le : 1 - θ ≤ ε / (2 * (r + 1)) := by
      have : 1 - ε / (2 * (r + 1)) ≤ θ := le_max_right _ _
      linarith
    calc |x i - y i| = (1 - θ) * |x i| := by rw [hdiff, abs_mul, abs_of_nonneg h1θ_nonneg]
      _ ≤ (ε / (2 * (r + 1))) * r := mul_le_mul h1θ_le hxi (abs_nonneg _) (by positivity)
      _ = ε * (r / (2 * (r + 1))) := by ring
      _ < ε * 1 := by
          refine mul_lt_mul_of_pos_left ?_ hε
          rw [div_lt_one (by positivity)]
          linarith
      _ = ε := mul_one ε

end UsualPiLpReal

/-! ### Snowflake and discrete product $p$-metrics (Equations (5)–(10)) -/

section SparsityProductMetrics

/-- The $d_s$ sparsity distance `∑ i : Fin n, |x i - y i| ^ s` on `Fin n → ℝ`. -/
@[expose]
noncomputable def sparsityMetricDist (n : ℕ) (s : ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |x i - y i| ^ s

/-- Definitional expansion of `sparsityMetricDist`. -/
theorem sparsityMetricDist_def (n : ℕ) (s : ℝ) (x y : Fin n → ℝ) :
    sparsityMetricDist n s x y = ∑ i : Fin n, |x i - y i| ^ s := rfl

/-- Product $p$-metric `d_{(σ_s; p)}` (Equation (5)) for `0 < s ≤ 1` and `1 ≤ p < ∞`. -/
theorem piLp_snowflaking_real_dist_eq_rpow {n : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (x y : PiLp p (fun _ : Fin n ↦ Snowflaking ℝ s hs₀ hs₁)) :
    dist x y =
      (∑ i : Fin n, (|(x i).ofSnowflaking - (y i).ofSnowflaking| ^ s) ^ p.toReal) ^
        (1 / p.toReal) := by
  rw [piLp_dist_eq_rpow hp]
  refine congrArg (· ^ (1 / p.toReal)) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hdx : x i = Snowflaking.toSnowflaking (x i).ofSnowflaking := rfl
  have hdy : y i = Snowflaking.toSnowflaking (y i).ofSnowflaking := rfl
  rw [hdx, hdy, snowflaking_real_dist_eq]
  rfl

/-- Clean formula for `d_{(σ_s; p)}` (Equation (5)) at embedded `x, y : Fin n → ℝ`. -/
theorem piLp_snowflaking_real_dist_toLp {n : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (x y : Fin n → ℝ) :
    dist (WithLp.toLp p (fun i ↦ (Snowflaking.toSnowflaking (x i) : Snowflaking ℝ s hs₀ hs₁)))
        (WithLp.toLp p (fun i ↦ (Snowflaking.toSnowflaking (y i) : Snowflaking ℝ s hs₀ hs₁))) =
      (∑ i : Fin n, (|x i - y i| ^ s) ^ p.toReal) ^ (1 / p.toReal) := by
  rw [piLp_dist_eq_rpow hp]
  refine congrArg (· ^ (1 / p.toReal)) (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [Real.dist_eq]

/-- Product `∞`-metric `d_{(σ_s; ∞)}` (Equation (5)) for `0 < s ≤ 1` and `1 ≤ n`. -/
theorem piLp_snowflaking_real_dist_top_eq_sup' {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s ≤ 1) (x y : Fin n → ℝ) :
    dist (WithLp.toLp ⊤ (fun i ↦ (Snowflaking.toSnowflaking (x i) : Snowflaking ℝ s hs₀ hs₁)))
        (WithLp.toLp ⊤ (fun i ↦ (Snowflaking.toSnowflaking (y i) : Snowflaking ℝ s hs₀ hs₁))) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |x i - y i| ^ s) := by
  rw [piLp_dist_top_eq_sup' hn]
  refine Finset.sup'_congr ⟨⟨0, hn⟩, Finset.mem_univ _⟩ rfl fun i _ ↦ ?_
  simp [Real.dist_eq]

/-- Equation (6): `d_s(x, y) = ∑ i, |x i - y i| ^ s` as the `PiLp 1` distance on
`Metric.Snowflaking ℝ s hs₀ hs₁`. -/
theorem piLp_snowflaking_one_real_dist_eq {n : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (x y : Fin n → ℝ) :
    dist (WithLp.toLp 1 (fun i ↦ (Snowflaking.toSnowflaking (x i) : Snowflaking ℝ s hs₀ hs₁)))
        (WithLp.toLp 1 (fun i ↦ (Snowflaking.toSnowflaking (y i) : Snowflaking ℝ s hs₀ hs₁))) =
      sparsityMetricDist n s x y := by
  simpa [sparsityMetricDist_def] using
    piLp_snowflaking_real_dist_toLp hs₀ hs₁ (p := 1) ENNReal.one_ne_top x y

/-- Bridge from `sparsityMetricDist` to `PiLp 1 (fun _ : Fin n ↦ Snowflaking ℝ s ...)`. -/
theorem sparsityMetricDist_eq_dist_piLp {n : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (x y : Fin n → ℝ) :
    sparsityMetricDist n s x y =
      dist (WithLp.toLp 1 (fun i ↦ (Snowflaking.toSnowflaking (x i) : Snowflaking ℝ s hs₀ hs₁)))
        (WithLp.toLp 1 (fun i ↦ (Snowflaking.toSnowflaking (y i) : Snowflaking ℝ s hs₀ hs₁))) :=
  (piLp_snowflaking_one_real_dist_eq hs₀ hs₁ x y).symm

/-- For `0 < s ≤ 1`, `sparsityMetricDist n s` satisfies `IsMetricFun`. -/
theorem isMetricFun_sparsityMetricDist (n : ℕ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    IsMetricFun (sparsityMetricDist n s) := by
  have hm := isMetricFun_dist (PiLp 1 (fun _ : Fin n ↦ Snowflaking ℝ s hs₀ hs₁))
  let f : (Fin n → ℝ) → PiLp 1 (fun _ : Fin n ↦ Snowflaking ℝ s hs₀ hs₁) :=
    fun x ↦ WithLp.toLp 1 fun i ↦ Snowflaking.toSnowflaking (x i)
  have hfinj : Function.Injective f := fun x y h ↦ funext fun i ↦
    Snowflaking.toSnowflaking.injective (congrFun (congrArg WithLp.ofLp h) i)
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp [sparsityMetricDist_eq_dist_piLp hs₀ hs₁]
  · have hiff := hm.eq_zero_iff (f x) (f y)
    simp only [← sparsityMetricDist_eq_dist_piLp hs₀ hs₁, f, hfinj.eq_iff] at hiff
    exact hiff
  · simp only [sparsityMetricDist_eq_dist_piLp hs₀ hs₁]
    exact hm.comm (f x) (f y)
  · simp only [sparsityMetricDist_eq_dist_piLp hs₀ hs₁]
    exact hm.triangle (f x) (f y) (f z)

/-- Discrete product $p$-metric `d_{(σ₀; p)}` (Equation (7)) for `1 ≤ p < ∞`. -/
theorem piLp_discreteMetric_dist_eq_rpow {n : ℕ} {X : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (x y : PiLp p (fun _ : Fin n ↦ DiscreteMetric X)) :
    dist x y = (∑ i : Fin n, dist (x i) (y i) ^ p.toReal) ^ (1 / p.toReal) :=
  piLp_dist_eq_rpow hp x y

/-- Discrete product `∞`-metric `d_{(σ₀; ∞)}` (Equation (7)) for `1 ≤ n`. -/
theorem piLp_discreteMetric_dist_top_eq_sup' {n : ℕ} (hn : 1 ≤ n) {X : Type*}
    (x y : PiLp ⊤ (fun _ : Fin n ↦ DiscreteMetric X)) :
    dist x y =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ dist (x i) (y i)) :=
  piLp_dist_top_eq_sup' hn x y

/-- Equation (8): `d_{(σ₀; 1)}(x, y) = #{i : x i ≠ y i} = hammingDist x y`. -/
theorem piLp_discreteMetric_one_dist_eq_hammingDist {n : ℕ} {X : Type*} [DecidableEq X]
    (x y : Fin n → X) :
    dist (WithLp.toLp 1 (fun i ↦ DiscreteMetric.toDiscreteMetric (x i)))
        (WithLp.toLp 1 (fun i ↦ DiscreteMetric.toDiscreteMetric (y i))) =
      (hammingDist x y : ℝ) := by
  classical
  rw [piLp_dist_eq_rpow ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one, DiscreteMetric.dist_toDiscreteMetric]
  rw [hammingDist, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i = y i <;> simp [h]

/-- Canonical isometry between `PiLp 1 (fun _ : Fin n ↦ DiscreteMetric X)` and `Hamming`. -/
theorem isometry_piLp_discreteMetric_hamming (n : ℕ) (X : Type*) [DecidableEq X] :
    Isometry (fun x : PiLp 1 (fun _ : Fin n ↦ DiscreteMetric X) ↦
      (Hamming.toHamming (fun i ↦ (x i).ofDiscreteMetric) : Hamming (fun _ : Fin n ↦ X))) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [Hamming.dist_eq_hammingDist]
  have hpi : dist x y = dist
      (WithLp.toLp 1 (fun i ↦ DiscreteMetric.toDiscreteMetric (x i).ofDiscreteMetric))
      (WithLp.toLp 1 (fun i ↦ DiscreteMetric.toDiscreteMetric (y i).ofDiscreteMetric)) := rfl
  rw [hpi, piLp_discreteMetric_one_dist_eq_hammingDist]
  rfl

/-- Equation (10): `d₀(x, 0) = #{i : x i ≠ 0} = (hammingNorm x : ℝ)`. -/
theorem hammingNorm_eq_piLp_discreteMetric_dist_zero {n : ℕ} (x : Fin n → ℝ) :
    (hammingNorm x : ℝ) =
      dist (WithLp.toLp 1 (fun i ↦ DiscreteMetric.toDiscreteMetric (x i)))
        (WithLp.toLp 1 (fun _ ↦ DiscreteMetric.toDiscreteMetric (0 : ℝ))) := by
  classical
  rw [piLp_discreteMetric_one_dist_eq_hammingDist,
    show (fun _ : Fin n ↦ (0 : ℝ)) = 0 from rfl, hammingDist_zero_right]

/-- Equation (9): `lim_{s → 0⁺} d_s(x, y) = d₀(x, y)` for all `x, y : Fin n → ℝ`. -/
theorem tendsto_sparsityMetricDist_zero {n : ℕ} (x y : Fin n → ℝ) :
    Tendsto (fun s : ℝ ↦ sparsityMetricDist n s x y) (𝓝[>] 0)
      (𝓝 (dist (WithLp.toLp 1 (fun i ↦ DiscreteMetric.toDiscreteMetric (x i)))
        (WithLp.toLp 1 (fun i ↦ DiscreteMetric.toDiscreteMetric (y i))))) := by
  classical
  have hsum : Tendsto (fun s : ℝ ↦ ∑ i : Fin n, |x i - y i| ^ s) (𝓝[>] 0)
      (𝓝 (∑ i : Fin n,
        dist (DiscreteMetric.toDiscreteMetric (x i))
          (DiscreteMetric.toDiscreteMetric (y i)))) :=
    tendsto_finset_sum fun i _ ↦ tendsto_rpow_abs_sub_zero (x i) (y i)
  have heq : (∑ i : Fin n,
        dist (DiscreteMetric.toDiscreteMetric (x i))
          (DiscreteMetric.toDiscreteMetric (y i))) =
      dist (WithLp.toLp 1 (fun i ↦ DiscreteMetric.toDiscreteMetric (x i)))
        (WithLp.toLp 1 (fun i ↦ DiscreteMetric.toDiscreteMetric (y i))) := by
    rw [piLp_dist_eq_rpow ENNReal.one_ne_top]
    simp
  simpa only [sparsityMetricDist_def, heq] using hsum

end SparsityProductMetrics

/-! ### Closed-ball behavior in $\mathbb{R}^2$ (`line 256` and Figure 7) -/

section ClosedBallsR2

/-- Closed ball `S̃_s(0, r)` in `ℝ²` (`Fin 2 → ℝ`) under `sparsityMetricDist 2 s`. -/
@[expose]
def sparsityClosedBallTwo (s r : ℝ) : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | sparsityMetricDist 2 s x 0 ≤ r}

theorem sparsityClosedBallTwo_def (s r : ℝ) :
    sparsityClosedBallTwo s r = {x : Fin 2 → ℝ | sparsityMetricDist 2 s x 0 ≤ r} := rfl

/-- Closed ball `S̃₀(0, r)` in `ℝ²` (`Fin 2 → ℝ`) under the sparsity count `d₀(x, 0)`. -/
@[expose]
def discreteClosedBallTwo (r : ℝ) : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | (hammingNorm x : ℝ) ≤ r}

theorem discreteClosedBallTwo_def (r : ℝ) :
    discreteClosedBallTwo r = {x : Fin 2 → ℝ | (hammingNorm x : ℝ) ≤ r} := rfl

theorem mem_sparsityClosedBallTwo_iff {s r : ℝ} {x : Fin 2 → ℝ} :
    x ∈ sparsityClosedBallTwo s r ↔ |x 0| ^ s + |x 1| ^ s ≤ r := by
  simp [sparsityClosedBallTwo, sparsityMetricDist_def, Fin.sum_univ_two]

theorem mem_discreteClosedBallTwo_iff {r : ℝ} {x : Fin 2 → ℝ} :
    x ∈ discreteClosedBallTwo r ↔ (hammingNorm x : ℝ) ≤ r := Iff.rfl

/-- Bridge from `sparsityClosedBallTwo` to `Metric.closedBall` in `PiLp 1 Snowflaking`. -/
theorem mem_sparsityClosedBallTwo_iff_mem_closedBall_piLp {s r : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    {x : Fin 2 → ℝ} :
    x ∈ sparsityClosedBallTwo s r ↔
      WithLp.toLp 1 (fun i ↦ (Snowflaking.toSnowflaking (x i) : Snowflaking ℝ s hs₀ hs₁)) ∈
        closedBall (WithLp.toLp 1 (fun _ ↦ Snowflaking.toSnowflaking (0 : ℝ))) r := by
  rw [mem_closedBall, ← sparsityMetricDist_eq_dist_piLp hs₀ hs₁]
  rfl

/-- Bridge from `discreteClosedBallTwo` to `Metric.closedBall` in `PiLp 1 DiscreteMetric`. -/
theorem mem_discreteClosedBallTwo_iff_mem_closedBall_piLp {r : ℝ} {x : Fin 2 → ℝ} :
    x ∈ discreteClosedBallTwo r ↔
      WithLp.toLp 1 (fun i ↦ DiscreteMetric.toDiscreteMetric (x i)) ∈
        closedBall (WithLp.toLp 1 (fun _ ↦ DiscreteMetric.toDiscreteMetric (0 : ℝ))) r := by
  rw [mem_closedBall, ← hammingNorm_eq_piLp_discreteMetric_dist_zero]
  rfl

/-- Figure 7 (i): for `0 ≤ r < 1`, `S̃₀(0, r) = {(0, 0)}`. -/
theorem discreteClosedBallTwo_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    discreteClosedBallTwo r = {(0 : Fin 2 → ℝ)} := by
  ext x
  simp only [mem_discreteClosedBallTwo_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hcard : hammingNorm x < 1 := by exact_mod_cast hx.trans_lt hr1
    exact hammingNorm_lt_one.mp hcard
  · rintro rfl
    simpa using hr0

/-- Figure 7 (ii): for `1 ≤ r < 2`, `S̃₀(0, r) = {x | x 0 = 0 ∨ x 1 = 0}`. -/
theorem discreteClosedBallTwo_of_Ico_one_two {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r < 2) :
    discreteClosedBallTwo r = {x : Fin 2 → ℝ | x 0 = 0 ∨ x 1 = 0} := by
  classical
  ext x
  simp only [mem_discreteClosedBallTwo_iff, Set.mem_ofPred_eq]
  have hle2 : hammingNorm x ≤ 2 := by simpa using hammingNorm_le_card_fintype (x := x)
  constructor
  · intro hx
    have hlt2 : hammingNorm x < 2 := by exact_mod_cast hx.trans_lt hr2
    by_contra hne
    push Not at hne
    have hfull : ({i : Fin 2 | x i ≠ 0} : Finset (Fin 2)) = Finset.univ := by
      ext i
      fin_cases i <;> simp [hne.1, hne.2]
    have hcard2 : hammingNorm x = 2 := by rw [hammingNorm, hfull]; simp
    omega
  · intro hx
    have hlt2 : hammingNorm x < 2 := by
      rcases hx with h0 | h1
      · have hsub : ({i : Fin 2 | x i ≠ 0} : Finset (Fin 2)) ⊆ {1} := by
          intro i hi
          fin_cases i
          · exact absurd h0 (Finset.mem_filter.mp hi).2
          · simp
        exact lt_of_le_of_lt (Finset.card_le_card hsub) (by norm_num)
      · have hsub : ({i : Fin 2 | x i ≠ 0} : Finset (Fin 2)) ⊆ {0} := by
          intro i hi
          fin_cases i
          · simp
          · exact absurd h1 (Finset.mem_filter.mp hi).2
        exact lt_of_le_of_lt (Finset.card_le_card hsub) (by norm_num)
    have hle1 : (hammingNorm x : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hlt2
    exact hle1.trans hr1

/-- Figure 7 (iii): for `2 ≤ r`, `S̃₀(0, r) = ℝ²`. -/
theorem discreteClosedBallTwo_of_two_le {r : ℝ} (hr2 : 2 ≤ r) :
    discreteClosedBallTwo r = Set.univ := by
  ext x
  simp only [mem_discreteClosedBallTwo_iff, Set.mem_univ, iff_true]
  have hle : (hammingNorm x : ℝ) ≤ 2 := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (hammingNorm_le_card_fintype (x := x))
  exact hle.trans hr2

private lemma rpow_le_rpow_of_le_one {a s' s : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hs'0 : 0 < s') (hss : s' ≤ s) : a ^ s ≤ a ^ s' := by
  rcases ha0.eq_or_lt with rfl | ha_pos
  · simp [Real.zero_rpow (hs'0.trans_le hss).ne', Real.zero_rpow hs'0.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge ha_pos ha1 hss

private lemma sparsityClosedBallTwo_subset_of_le_one {r s' s : ℝ} (hr1 : r ≤ 1)
    (hs'0 : 0 < s') (hss : s' ≤ s) :
    sparsityClosedBallTwo s' r ⊆ sparsityClosedBallTwo s r := by
  intro x hx
  rw [mem_sparsityClosedBallTwo_iff] at hx ⊢
  have hx0_pow : |x 0| ^ s' ≤ 1 :=
    (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)).trans (hx.trans hr1)
  have hx1_pow : |x 1| ^ s' ≤ 1 :=
    (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)).trans (hx.trans hr1)
  have hx0_le : |x 0| ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have := Real.one_lt_rpow hlt hs'0
    linarith
  have hx1_le : |x 1| ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have := Real.one_lt_rpow hlt hs'0
    linarith
  calc |x 0| ^ s + |x 1| ^ s ≤ |x 0| ^ s' + |x 1| ^ s' :=
        add_le_add (rpow_le_rpow_of_le_one (abs_nonneg _) hx0_le hs'0 hss)
          (rpow_le_rpow_of_le_one (abs_nonneg _) hx1_le hs'0 hss)
    _ ≤ r := hx

/-- `line 256` (case $0 < r < 1$): for $0 < s' < s \le 1$, $\widetilde{S}_{s'}(\mathbf{0}, r)
\subsetneq \widetilde{S}_s(\mathbf{0}, r)$. -/
theorem sparsityClosedBallTwo_ssubset_of_lt_one {r s' s : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hs'0 : 0 < s') (hs's : s' < s) :
    sparsityClosedBallTwo s' r ⊂ sparsityClosedBallTwo s r := by
  have hs0 : 0 < s := hs'0.trans hs's
  refine ⟨sparsityClosedBallTwo_subset_of_le_one hr1.le hs'0 hs's.le, fun hsub ↦ ?_⟩
  let t : ℝ := r ^ (1 / s)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hr0 _
  let x : Fin 2 → ℝ := ![t, 0]
  have hx_in : x ∈ sparsityClosedBallTwo s r := by
    rw [mem_sparsityClosedBallTwo_iff]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos ht_pos, abs_zero,
      Real.zero_rpow hs0.ne', add_zero, t]
    rw [← Real.rpow_mul hr0.le, one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hx_not : x ∉ sparsityClosedBallTwo s' r := by
    rw [mem_sparsityClosedBallTwo_iff]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos ht_pos, abs_zero,
      Real.zero_rpow hs'0.ne', add_zero, not_le]
    have hexp : s' / s < 1 := (div_lt_one hs0).mpr hs's
    have hpow : t ^ s' = r ^ (s' / s) := by
      dsimp only [t]
      rw [← Real.rpow_mul hr0.le, one_div_mul_eq_div]
    rw [hpow]
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 hexp
  exact hx_not (hsub hx_in)

/-- `line 256` (case $0 < r < 1$): $\bigcap_{0 < s \le 1} \widetilde{S}_s(\mathbf{0}, r) =
\widetilde{S}_0(\mathbf{0}, r)$. -/
theorem iInter_sparsityClosedBallTwo_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (⋂ s ∈ Set.Ioc (0 : ℝ) 1, sparsityClosedBallTwo s r) = discreteClosedBallTwo r := by
  rw [discreteClosedBallTwo_of_lt_one hr0.le hr1]
  ext x
  simp only [Set.mem_iInter, Set.mem_Ioc, mem_sparsityClosedBallTwo_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    have htend := tendsto_sparsityMetricDist_zero x 0
    have hge1 : 1 ≤ dist (WithLp.toLp 1 (fun i ↦ DiscreteMetric.toDiscreteMetric (x i)))
        (WithLp.toLp 1 (fun i ↦ DiscreteMetric.toDiscreteMetric ((0 : Fin 2 → ℝ) i))) := by
      rw [piLp_discreteMetric_one_dist_eq_hammingDist, hammingDist_zero_right]
      exact_mod_cast Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hne)
    have hgt_r : r < dist (WithLp.toLp 1 (fun i ↦ DiscreteMetric.toDiscreteMetric (x i)))
        (WithLp.toLp 1 (fun i ↦ DiscreteMetric.toDiscreteMetric ((0 : Fin 2 → ℝ) i))) :=
      hr1.trans_le hge1
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), r < sparsityMetricDist 2 s x 0 :=
      htend.eventually (lt_mem_nhds hgt_r)
    have hev_ioc : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        s ∈ Set.Ioc (0 : ℝ) 1 ∧ r < sparsityMetricDist 2 s x 0 := by
      filter_upwards [eventually_nhdsWithin_of_forall fun s hs ↦ Set.mem_Ioi.mp hs,
        nhdsWithin_le_nhds (Iic_mem_nhds one_pos), hev] with s hs0 hs1 hgt
      exact ⟨⟨hs0, hs1⟩, hgt⟩
    obtain ⟨s, ⟨hs0, hs1⟩, hgt⟩ := hev_ioc.exists
    have hle := hx s ⟨hs0, hs1⟩
    simp only [sparsityMetricDist_def, Fin.sum_univ_two, Pi.zero_apply, sub_zero] at hgt
    linarith
  · rintro rfl s ⟨hs0, _⟩
    simp [Real.zero_rpow hs0.ne', hr0.le]

/-- Counterexample to `line 256` at $r = 1$: strict ball monotonicity
$\widetilde{S}_{s'}(\mathbf{0}, 1) \subsetneq \widetilde{S}_s(\mathbf{0}, 1)$ holds for all
$0 < s' < s \le 1$, refuting the paper's claim of no subset relation on $[1, 2)$ at $r = 1$. -/
theorem sparsityClosedBallTwo_ssubset_at_one {s' s : ℝ} (hs'0 : 0 < s') (hs's : s' < s) :
    sparsityClosedBallTwo s' 1 ⊂ sparsityClosedBallTwo s 1 := by
  have hs0 : 0 < s := hs'0.trans hs's
  refine ⟨sparsityClosedBallTwo_subset_of_le_one le_rfl hs'0 hs's.le, fun hsub ↦ ?_⟩
  let t : ℝ := (1 / 2 : ℝ) ^ (1 / s)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  let x : Fin 2 → ℝ := ![t, t]
  have hx_in : x ∈ sparsityClosedBallTwo s 1 := by
    rw [mem_sparsityClosedBallTwo_iff]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos ht_pos, t]
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hs0.ne', Real.rpow_one]
    norm_num
  have hx_not : x ∉ sparsityClosedBallTwo s' 1 := by
    rw [mem_sparsityClosedBallTwo_iff]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos ht_pos, not_le]
    have hpow : t ^ s' = (1 / 2 : ℝ) ^ (s' / s) := by
      dsimp only [t]
      rw [← Real.rpow_mul (by norm_num), one_div_mul_eq_div]
    have hgt : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (s' / s) := by
      have hexp : s' / s < 1 := (div_lt_one hs0).mpr hs's
      simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) hexp
    linarith [hpow]
  exact hx_not (hsub hx_in)

/-- Counterexample to `line 256` at $r = 1$: $(2, 0) \in \widetilde{S}_0(\mathbf{0}, 1)$, yet
$(2, 0) \notin \bigcup_{0 < s \le 1} \widetilde{S}_s(\mathbf{0}, 1)$. -/
theorem not_mem_iUnion_sparsityClosedBallTwo_at_one :
    ∃ x ∈ discreteClosedBallTwo 1, x ∉ ⋃ s ∈ Set.Ioc (0 : ℝ) 1, sparsityClosedBallTwo s 1 := by
  let x : Fin 2 → ℝ := ![2, 0]
  refine ⟨x, ?_, ?_⟩
  · rw [discreteClosedBallTwo_of_Ico_one_two le_rfl one_lt_two]
    simp [x]
  · simp only [Set.mem_iUnion, Set.mem_Ioc, mem_sparsityClosedBallTwo_iff, not_exists]
    intro s ⟨hs0, _⟩
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
      abs_zero, Real.zero_rpow hs0.ne', add_zero, not_le]
    exact Real.one_lt_rpow one_lt_two hs0

/-- Counterexample to `line 256` at $r = 1$: $(2, 0) \in \widetilde{S}_0(\mathbf{0}, 1)$, yet
$(2, 0)$ does not lie eventually in $\widetilde{S}_s(\mathbf{0}, 1)$ as $s \to 0^+$. -/
theorem not_eventually_mem_sparsityClosedBallTwo_at_one :
    ∃ x ∈ discreteClosedBallTwo 1, ¬ ∀ᶠ s in 𝓝[>] (0 : ℝ), x ∈ sparsityClosedBallTwo s 1 := by
  obtain ⟨x, hx0, hxU⟩ := not_mem_iUnion_sparsityClosedBallTwo_at_one
  refine ⟨x, hx0, fun hev ↦ ?_⟩
  have hev_ioc : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioc (0 : ℝ) 1 ∧ x ∈ sparsityClosedBallTwo s 1 := by
    filter_upwards [eventually_nhdsWithin_of_forall fun s hs ↦ Set.mem_Ioi.mp hs,
      nhdsWithin_le_nhds (Iic_mem_nhds one_pos), hev] with s hs0 hs1 hmem
    exact ⟨⟨hs0, hs1⟩, hmem⟩
  obtain ⟨s, hs, hmem⟩ := hev_ioc.exists
  exact hxU (Set.mem_iUnion₂.mpr ⟨s, hs, hmem⟩)

/-- Repaired `line 256` on $1 < r < 2$: for any $0 < s' < s$, $\widetilde{S}_{s'}(\mathbf{0}, r)$
and $\widetilde{S}_s(\mathbf{0}, r)$ are incomparable under set inclusion. -/
theorem sparsityClosedBallTwo_incomparable_of_Ioo_one_two {r s' s : ℝ} (hr1 : 1 < r) (hr2 : r < 2)
    (hs'0 : 0 < s') (hs's : s' < s) :
    ¬ sparsityClosedBallTwo s' r ⊆ sparsityClosedBallTwo s r ∧
      ¬ sparsityClosedBallTwo s r ⊆ sparsityClosedBallTwo s' r := by
  have hs0 : 0 < s := hs'0.trans hs's
  constructor
  · intro hsub
    let x : Fin 2 → ℝ := ![r ^ (1 / s'), 0]
    have hx_pos : 0 < r ^ (1 / s') := Real.rpow_pos_of_pos (zero_lt_one.trans hr1) _
    have hx_in : x ∈ sparsityClosedBallTwo s' r := by
      rw [mem_sparsityClosedBallTwo_iff]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos hx_pos, abs_zero,
        Real.zero_rpow hs'0.ne', add_zero]
      rw [← Real.rpow_mul (zero_lt_one.trans hr1).le, one_div_mul_cancel hs'0.ne', Real.rpow_one]
    have hx_not : x ∉ sparsityClosedBallTwo s r := by
      rw [mem_sparsityClosedBallTwo_iff]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos hx_pos, abs_zero,
        Real.zero_rpow hs0.ne', add_zero, not_le]
      rw [← Real.rpow_mul (zero_lt_one.trans hr1).le, one_div_mul_eq_div]
      have hexp : 1 < s / s' := (one_lt_div hs'0).mpr hs's
      simpa using Real.rpow_lt_rpow_of_exponent_lt hr1 hexp
    exact hx_not (hsub hx_in)
  · intro hsub
    have hr2_pos : 0 < r / 2 := by positivity
    have hr2_lt : r / 2 < 1 := by linarith
    let y : Fin 2 → ℝ := ![(r / 2) ^ (1 / s), (r / 2) ^ (1 / s)]
    have hy_pos : 0 < (r / 2) ^ (1 / s) := Real.rpow_pos_of_pos hr2_pos _
    have hy_in : y ∈ sparsityClosedBallTwo s r := by
      rw [mem_sparsityClosedBallTwo_iff]
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos hy_pos]
      rw [← Real.rpow_mul hr2_pos.le, one_div_mul_cancel hs0.ne', Real.rpow_one]
      linarith
    have hy_not : y ∉ sparsityClosedBallTwo s' r := by
      rw [mem_sparsityClosedBallTwo_iff]
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos hy_pos, not_le]
      rw [← Real.rpow_mul hr2_pos.le, one_div_mul_eq_div]
      have hexp : s' / s < 1 := (div_lt_one hs0).mpr hs's
      have hgt := Real.rpow_lt_rpow_of_exponent_gt hr2_pos hr2_lt hexp
      rw [Real.rpow_one] at hgt
      linarith
    exact hy_not (hsub hy_in)

/-- Repaired `line 256` on $1 < r < 2$: a point lies in $\widetilde{S}_s(\mathbf{0}, r)$
eventually as $s \to 0^+$ if and only if it lies in $\widetilde{S}_0(\mathbf{0}, r)$. -/
theorem eventually_mem_sparsityClosedBallTwo_iff_of_Ioo_one_two {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2)
    (x : Fin 2 → ℝ) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), x ∈ sparsityClosedBallTwo s r) ↔ x ∈ discreteClosedBallTwo r := by
  have htend := tendsto_sparsityMetricDist_zero x 0
  have h0 : (fun i : Fin 2 ↦ DiscreteMetric.toDiscreteMetric ((0 : Fin 2 → ℝ) i)) =
      fun _ ↦ DiscreteMetric.toDiscreteMetric (0 : ℝ) := rfl
  rw [h0, ← hammingNorm_eq_piLp_discreteMetric_dist_zero x] at htend
  have hdist : ∀ s, sparsityMetricDist 2 s x 0 = |x 0| ^ s + |x 1| ^ s := fun s ↦ by
    simp [sparsityMetricDist_def, Fin.sum_univ_two]
  constructor
  · intro hev
    rw [mem_discreteClosedBallTwo_iff]
    exact le_of_tendsto htend (hev.mono fun s hs ↦ by
      rw [hdist, ← mem_sparsityClosedBallTwo_iff]
      exact hs)
  · intro hx
    rw [discreteClosedBallTwo_of_Ico_one_two hr1.le hr2] at hx
    have hnorm_le : (hammingNorm x : ℝ) ≤ 1 := by
      have hx' : x ∈ discreteClosedBallTwo 1 := by
        rw [discreteClosedBallTwo_of_Ico_one_two le_rfl one_lt_two]
        exact hx
      exact hx'
    have hlt_r : (hammingNorm x : ℝ) < r := hnorm_le.trans_lt hr1
    exact (htend.eventually (gt_mem_nhds hlt_r)).mono fun s hs ↦ by
      rw [mem_sparsityClosedBallTwo_iff, ← hdist]
      exact hs.le

/-- `line 256` (case $r \ge 2$): for all $r \ge 2$ and $0 < s' < s$, $\widetilde{S}_s(\mathbf{0}, r)
\subsetneq \widetilde{S}_{s'}(\mathbf{0}, r)$. -/
theorem sparsityClosedBallTwo_ssubset_rev_of_two_le {r s' s : ℝ} (hr2 : 2 ≤ r) (hs'0 : 0 < s')
    (hs's : s' < s) :
    sparsityClosedBallTwo s r ⊂ sparsityClosedBallTwo s' r := by
  have hs0 : 0 < s := hs'0.trans hs's
  constructor
  · intro x hx
    rw [mem_sparsityClosedBallTwo_iff] at hx ⊢
    let p : ℝ := s / s'
    have hp1 : 1 ≤ p := (one_le_div hs'0).mpr hs's.le
    let a : ℝ := |x 0| ^ s'
    let b : ℝ := |x 1| ^ s'
    have ha0 : 0 ≤ a := Real.rpow_nonneg (abs_nonneg _) _
    have hb0 : 0 ≤ b := Real.rpow_nonneg (abs_nonneg _) _
    have hap : a ^ p = |x 0| ^ s := by
      dsimp only [a, p]
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hs'0.ne']
    have hbp : b ^ p = |x 1| ^ s := by
      dsimp only [b, p]
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hs'0.ne']
    have hconv := convexOn_rpow hp1
    have hmid := hconv.2 ha0 hb0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hpow_le : ((a + b) / 2) ^ p ≤ r / 2 := by
      calc ((a + b) / 2) ^ p = (1 / 2 * a + 1 / 2 * b) ^ p := by ring_nf
        _ ≤ 1 / 2 * a ^ p + 1 / 2 * b ^ p := hmid
        _ = (|x 0| ^ s + |x 1| ^ s) / 2 := by rw [hap, hbp]; ring
        _ ≤ r / 2 := div_le_div_of_nonneg_right hx (by norm_num)
    have hhalf_ge : 1 ≤ r / 2 := by linarith
    have hinv_le : 1 / p ≤ 1 := (div_le_one (zero_lt_one.trans_le hp1)).mpr hp1
    have hrpow_le : (r / 2) ^ (1 / p) ≤ r / 2 := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hhalf_ge hinv_le
    have hp_pos : 0 < p := zero_lt_one.trans_le hp1
    have hdiv_le : (a + b) / 2 ≤ r / 2 := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hpow_le
        (by positivity : 0 ≤ 1 / p)
      rw [one_div, Real.rpow_rpow_inv (by positivity) hp_pos.ne'] at h1
      exact h1.trans (by simpa [one_div] using hrpow_le)
    linarith
  · intro hsub
    let t : ℝ := r ^ (1 / s')
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (by linarith) _
    let x : Fin 2 → ℝ := ![t, 0]
    have hx_in : x ∈ sparsityClosedBallTwo s' r := by
      rw [mem_sparsityClosedBallTwo_iff]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos ht_pos, abs_zero,
        Real.zero_rpow hs'0.ne', add_zero, t]
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hs'0.ne', Real.rpow_one]
    have hx_not : x ∉ sparsityClosedBallTwo s r := by
      rw [mem_sparsityClosedBallTwo_iff]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos ht_pos, abs_zero,
        Real.zero_rpow hs0.ne', add_zero, t, not_le]
      rw [← Real.rpow_mul (by linarith), one_div_mul_eq_div]
      simpa [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < r) ((one_lt_div hs'0).mpr hs's)
    exact hx_not (hsub hx_in)

/-- Counterexample to `line 256` at $r = 2$: `(2, 2) ∈ S̃₀(0, 2)`, yet `(2, 2) ∉ ⋃_{0 < s ≤ 1}
S̃_s(0, 2)`. -/
theorem not_iUnion_sparsityClosedBallTwo_eq_at_two :
    (⋃ s ∈ Set.Ioc (0 : ℝ) 1, sparsityClosedBallTwo s 2) ≠ discreteClosedBallTwo 2 := by
  intro heq
  let x : Fin 2 → ℝ := ![2, 2]
  have hx_mem : x ∈ discreteClosedBallTwo 2 := by
    rw [discreteClosedBallTwo_of_two_le le_rfl]
    trivial
  rw [← heq] at hx_mem
  simp only [Set.mem_iUnion, Set.mem_Ioc, mem_sparsityClosedBallTwo_iff, exists_prop] at hx_mem
  rcases hx_mem with ⟨s, ⟨hs0, _⟩, hle⟩
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hle
  have hgt : (1 : ℝ) < (2 : ℝ) ^ s := Real.one_lt_rpow one_lt_two hs0
  linarith

/-- Repaired `line 256` on $r > 2$: $\bigcup_{0 < s \le 1} \widetilde{S}_s(\mathbf{0}, r) =
\widetilde{S}_0(\mathbf{0}, r) = \mathbb{R}^2$. -/
theorem iUnion_sparsityClosedBallTwo_eq_of_two_lt {r : ℝ} (hr2 : 2 < r) :
    (⋃ s ∈ Set.Ioc (0 : ℝ) 1, sparsityClosedBallTwo s r) = discreteClosedBallTwo r := by
  rw [discreteClosedBallTwo_of_two_le hr2.le]
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc, mem_sparsityClosedBallTwo_iff, Set.mem_univ, iff_true,
    exists_prop]
  have htend := tendsto_sparsityMetricDist_zero x 0
  have h0 : (fun i : Fin 2 ↦ DiscreteMetric.toDiscreteMetric ((0 : Fin 2 → ℝ) i)) =
      fun _ ↦ DiscreteMetric.toDiscreteMetric (0 : ℝ) := rfl
  rw [h0, ← hammingNorm_eq_piLp_discreteMetric_dist_zero x] at htend
  have hnorm_le : (hammingNorm x : ℝ) ≤ 2 := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (hammingNorm_le_card_fintype (x := x))
  have hlt : (hammingNorm x : ℝ) < r := hnorm_le.trans_lt hr2
  have hev := htend.eventually (gt_mem_nhds hlt)
  have hev_ioc : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioc (0 : ℝ) 1 ∧ |x 0| ^ s + |x 1| ^ s < r := by
    filter_upwards [eventually_nhdsWithin_of_forall fun s hs ↦ Set.mem_Ioi.mp hs,
      nhdsWithin_le_nhds (Iic_mem_nhds one_pos), hev] with s hs0 hs1 hlt_s
    refine ⟨⟨hs0, hs1⟩, ?_⟩
    simpa [sparsityMetricDist_def, Fin.sum_univ_two] using hlt_s
  obtain ⟨s, hs, hlt_s⟩ := hev_ioc.exists
  exact ⟨s, hs, hlt_s.le⟩

end ClosedBallsR2

/-! ### Alternative mixed product metrics (Equations (11)–(12)) -/

section AlternativeMixedMetrics

/-- Mixed product $p$-metric on `(ℝ, σ₀) × (ℝ, σ_{|·|})` (`line 276`) for `1 ≤ p < ∞`. -/
theorem withLp_discrete_real_dist_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (x y : WithLp p (DiscreteMetric ℝ × ℝ)) :
    dist x y = (dist x.fst y.fst ^ p.toReal + |x.snd - y.snd| ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
  simpa [Real.dist_eq] using WithLp.prod_dist_eq_add hp0 x y

/-- Equation (11): for `p = 1`, `dist x y = σ₀(x.fst, y.fst) + |x.snd - y.snd|`. -/
theorem withLp_one_discrete_real_dist_eq (x y : WithLp 1 (DiscreteMetric ℝ × ℝ)) :
    dist x y = dist x.fst y.fst + |x.snd - y.snd| := by
  simpa using withLp_discrete_real_dist_eq ENNReal.one_ne_top x y

/-- Equation (12): closed ball centered at `0` in `WithLp 1 (DiscreteMetric ℝ × ℝ)`. -/
theorem mem_closedBall_zero_withLp_one_discrete_real (x₁ x₂ r : ℝ) :
    WithLp.toLp 1 (DiscreteMetric.toDiscreteMetric x₁, x₂) ∈
        closedBall (WithLp.toLp 1 (DiscreteMetric.toDiscreteMetric (0 : ℝ), (0 : ℝ))) r ↔
      (x₁ = 0 ∧ |x₂| ≤ r) ∨ (x₁ ≠ 0 ∧ 1 - r ≤ x₂ ∧ x₂ ≤ r - 1) := by
  classical
  rw [mem_closedBall, withLp_one_discrete_real_dist_eq]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, sub_zero, DiscreteMetric.dist_toDiscreteMetric]
  by_cases hx : x₁ = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte, false_and, false_or]
    rw [and_iff_right hx]
    constructor <;> intro h
    · have habs : |x₂| ≤ r - 1 := by linarith
      rw [abs_le] at habs
      constructor <;> linarith
    · have habs : |x₂| ≤ r - 1 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      linarith

/-- Figure 8 (i): for `r = 1 / 2`, the closed ball collapses to the `x₁ = 0` vertical segment
`[-1/2, 1/2]`. -/
theorem closedBall_withLp_one_discrete_real_half (x₁ x₂ : ℝ) :
    WithLp.toLp 1 (DiscreteMetric.toDiscreteMetric x₁, x₂) ∈
        closedBall (WithLp.toLp 1 (DiscreteMetric.toDiscreteMetric (0 : ℝ), (0 : ℝ))) (1 / 2) ↔
      x₁ = 0 ∧ -(1 / 2 : ℝ) ≤ x₂ ∧ x₂ ≤ 1 / 2 := by
  rw [mem_closedBall_zero_withLp_one_discrete_real, abs_le]
  constructor
  · rintro (h | ⟨_, h1, h2⟩)
    · exact h
    · linarith
  · exact Or.inl

/-- Figure 8 (ii): for `r = 1`, the closed ball is `({0} × [-1, 1]) ∪ (ℝ \ {0}) × {0}`. -/
theorem closedBall_withLp_one_discrete_real_one (x₁ x₂ : ℝ) :
    WithLp.toLp 1 (DiscreteMetric.toDiscreteMetric x₁, x₂) ∈
        closedBall (WithLp.toLp 1 (DiscreteMetric.toDiscreteMetric (0 : ℝ), (0 : ℝ))) 1 ↔
      (x₁ = 0 ∧ -(1 : ℝ) ≤ x₂ ∧ x₂ ≤ 1) ∨ (x₁ ≠ 0 ∧ x₂ = 0) := by
  rw [mem_closedBall_zero_withLp_one_discrete_real, abs_le]
  constructor
  · rintro (h | ⟨hx, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx, by linarith⟩
  · rintro (h | ⟨hx, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx, by norm_num, by norm_num⟩

/-- Figure 8 (iii): for `r = 3 / 2`, the closed ball has segments `[-3/2, 3/2]` at `x₁ = 0` and
`[-1/2, 1/2]` for `x₁ ≠ 0`. -/
theorem closedBall_withLp_one_discrete_real_three_halves (x₁ x₂ : ℝ) :
    WithLp.toLp 1 (DiscreteMetric.toDiscreteMetric x₁, x₂) ∈
        closedBall (WithLp.toLp 1 (DiscreteMetric.toDiscreteMetric (0 : ℝ), (0 : ℝ))) (3 / 2) ↔
      (x₁ = 0 ∧ -(3 / 2 : ℝ) ≤ x₂ ∧ x₂ ≤ 3 / 2) ∨
        (x₁ ≠ 0 ∧ -(1 / 2 : ℝ) ≤ x₂ ∧ x₂ ≤ 1 / 2) := by
  rw [mem_closedBall_zero_withLp_one_discrete_real, abs_le]
  constructor
  · rintro (h | ⟨hx, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx, by linarith, by linarith⟩
  · rintro (h | ⟨hx, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx, by linarith, by linarith⟩

end AlternativeMixedMetrics

end Papers.arxiv_1203_4579
