module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John E. Gray, Andrew Vogt, "The Mean:
   Axiomatics, Generalizations, Applications", arXiv:1210.3908 (v2),
   https://arxiv.org/abs/1210.3908. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1210_3908.TruncatedMean

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Pentachotomy Examples 1–3 for the Symmetric Truncated Mean

Formalization of Examples 1, 2, and 3 in Section 3 (`main.tex`,
lines 714–777) of John E. Gray and Andrew Vogt, *The Mean: Axiomatics, Generalizations,
Applications* (`arXiv:1210.3908v2`), realizing Cases (i), (ii), and (iii) of Theorem 3.3
(informally referred to as Theorem 3.1 in the paper's prose) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Examples 4–5 and the reflection $X \mapsto -X$ to Case (v) are
formalized in `Papers/arxiv-1210.3908/TruncatedMeanBoundary.lean`.

## Main declarations

- `twoSidedDirac`, `isProbabilityMeasure_twoSidedDirac`, `symTruncIntegral_twoSidedDirac_eq_sum`,
  `not_hasExtSymTruncMean_of_two_seqs`, `strictMono_threshold_bounds`: shared discrete-atom and
  asymptotic threshold helpers for two-sided atomic probability measures.
- `exampleOneMeasure`, `symTruncMeanNone_exampleOneMeasure`: atomic probability measure supported
  on $\{2^{2n}, -2^{2n-1} : n \ge 1\}$ realizing Theorem 3.3(i) ($L(c)$ fails to exist for every
  $c \in \mathbb{R}$).
- `exampleTwoMeasure`, `hasSymTruncMean_exampleTwoMeasure_zero`,
  `not_hasExtSymTruncMean_exampleTwoMeasure_of_ne_zero`,
  `symTruncMeanUniqueFinite_exampleTwoMeasure`:
  symmetric atomic probability measure supported on $\{\pm 2^n : n \ge 1\}$ realizing
  Theorem 3.3(ii) ($L(0) = 0$ is the unique finite symmetric truncated mean).
- `exampleThreeUnnormDensity`, `exampleThreeNormConst`, `exampleThreeDensity`,
  `exampleThreeMeasure`, `exampleThreeNormConst_pos`, `isProbabilityMeasure_exampleThreeMeasure`,
  `hasExtSymTruncMean_exampleThreeMeasure_top`, `symTruncMeanAllConst_exampleThreeMeasure`,
  `hasExtSymTruncMean_cauchyMeasure_std`, `symTruncMeanAllConst_cauchyMeasure_std`: heavy-tailed
  density realizing Theorem 3.3(iii) with $L(c) \equiv \infty$ for $1 < a < b < 2$ (`main.tex`
  displays $1 / (1 + C x^a)$ for $x \ge 0$ and $1 / (1 + D |x|^b)$ for $x < 0$, whereas
  `exampleThreeDensity` scales `exampleThreeUnnormDensity` by a single global normalization factor
  $Z^{-1} = (\mathrm{exampleThreeNormConst}\; a\; b)^{-1}$, i.e., $Z^{-1} / (1 + x^a)$ for
  $x \ge 0$ and $Z^{-1} / (1 + |x|^b)$ for $x < 0$), and the standard Cauchy law realizing
  $L(c) \equiv 0$.

## Source correspondence

From `main.tex` (`arXiv:1210.3908v2`, Section 3, lines 714–777):

- Example 1 (lines 717–741): `exampleOneMeasure`, `isProbabilityMeasure_exampleOneMeasure`,
  `not_hasExtSymTruncMean_exampleOneMeasure`, `symTruncMeanNone_exampleOneMeasure`.
- Example 2 (lines 743–758): `exampleTwoMeasure`, `isProbabilityMeasure_exampleTwoMeasure`,
  `hasSymTruncMean_exampleTwoMeasure_zero`, `not_hasExtSymTruncMean_exampleTwoMeasure_of_ne_zero`,
  `symTruncMeanUniqueFinite_exampleTwoMeasure`.
- Example 3 (lines 760–777): `exampleThreeUnnormDensity`, `exampleThreeNormConst`,
  `exampleThreeDensity`, `exampleThreeMeasure`, `exampleThreeNormConst_pos`,
  `isProbabilityMeasure_exampleThreeMeasure`, `hasExtSymTruncMean_exampleThreeMeasure_top`,
  `symTruncMeanAllConst_exampleThreeMeasure`, `hasExtSymTruncMean_cauchyMeasure_std`,
  `symTruncMeanAllConst_cauchyMeasure_std`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1210_3908

section DiscreteAtoms

/-- Countable two-sided discrete measure `∑' n, (a n • δ_{x n} + b n • δ_{y n})` on `ℝ`. -/
noncomputable def twoSidedDirac (a b : ℕ → ℝ≥0) (x y : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ ↦
    (a n : ℝ≥0∞) • Measure.dirac (x n) + (b n : ℝ≥0∞) • Measure.dirac (y n)

/-- Unfolding lemma for `twoSidedDirac`. -/
theorem twoSidedDirac_def (a b : ℕ → ℝ≥0) (x y : ℕ → ℝ) :
    twoSidedDirac a b x y =
      Measure.sum fun n : ℕ ↦
        (a n : ℝ≥0∞) • Measure.dirac (x n) + (b n : ℝ≥0∞) • Measure.dirac (y n) :=
  rfl

private lemma twoSidedDirac_univ (a b : ℕ → ℝ≥0) (x y : ℕ → ℝ)
    (hsum : Summable fun n : ℕ ↦ (a n : ℝ) + (b n : ℝ)) :
    twoSidedDirac a b x y univ = ENNReal.ofReal (∑' n : ℕ, ((a n : ℝ) + (b n : ℝ))) := by
  rw [twoSidedDirac, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ n : ℕ,
      (((a n : ℝ≥0∞) • Measure.dirac (x n) + (b n : ℝ≥0∞) • Measure.dirac (y n)) univ) =
        ENNReal.ofReal ((a n : ℝ) + (b n : ℝ)) := by
    intro n
    simp [ENNReal.ofReal_add (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
  simp_rw [hterm]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) hsum).symm

/-- `twoSidedDirac a b x y` is a probability measure whenever the weights sum to `1`. -/
lemma isProbabilityMeasure_twoSidedDirac (a b : ℕ → ℝ≥0) (x y : ℕ → ℝ)
    (hsum : Summable fun n : ℕ ↦ (a n : ℝ) + (b n : ℝ))
    (hone : (∑' n : ℕ, ((a n : ℝ) + (b n : ℝ))) = 1) :
    IsProbabilityMeasure (twoSidedDirac a b x y) := by
  refine ⟨?_⟩
  rw [twoSidedDirac_univ a b x y hsum, hone, ENNReal.ofReal_one]

private lemma integrable_finset_range_measure (μ : ℕ → Measure ℝ) (N : ℕ)
    (hint : ∀ n < N, Integrable (fun x : ℝ ↦ x) (μ n)) :
    Integrable (fun x : ℝ ↦ x) (∑ n ∈ Finset.range N, μ n) := by
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact integrable_zero_measure
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun n hn ↦ hint n (Nat.lt_succ_of_lt hn)).add_measure (hint N (Nat.lt_succ_self N))

private lemma integral_finset_range_measure (μ : ℕ → Measure ℝ) (N : ℕ)
    (hint : ∀ n < N, Integrable (fun x : ℝ ↦ x) (μ n)) :
    ∫ x, x ∂(∑ n ∈ Finset.range N, μ n) = ∑ n ∈ Finset.range N, ∫ x, x ∂(μ n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : Integrable (fun x : ℝ ↦ x) (∑ n ∈ Finset.range N, μ n) :=
      integrable_finset_range_measure μ N fun n hn ↦ hint n (Nat.lt_succ_of_lt hn)
    have h2 : Integrable (fun x : ℝ ↦ x) (μ N) := hint N (Nat.lt_succ_self N)
    rw [Finset.sum_range_succ, integral_add_measure h1 h2, Finset.sum_range_succ,
      ih fun n hn ↦ hint n (Nat.lt_succ_of_lt hn)]

private lemma sum_range_ite_lt (N k : ℕ) (hk : k ≤ N) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.range N, (if n < k then f n else 0) = ∑ n ∈ Finset.range k, f n := by
  induction N with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      exact ite_eq_left_iff.mpr fun h' ↦ (h' (Finset.mem_range.mp hn)).elim
    · rw [Finset.sum_range_succ,
        ite_eq_right_iff.mpr fun h' ↦ (not_lt_of_ge (Nat.le_of_lt_succ hlt) h').elim, add_zero]
      exact ih (Nat.le_of_lt_succ hlt)

private lemma restrict_dirac_of_mem {z : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hz : z ∈ s) :
    (Measure.dirac z).restrict s = Measure.dirac z := by
  ext E hE
  rw [Measure.restrict_apply hE, Measure.dirac_apply' _ (hE.inter hs), Measure.dirac_apply' _ hE]
  by_cases hzE : z ∈ E
  · simp [hz, hzE]
  · simp [hzE]

private lemma restrict_dirac_of_notMem {z : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hz : z ∉ s) :
    (Measure.dirac z).restrict s = 0 := by
  ext E hE
  rw [Measure.restrict_apply hE, Measure.dirac_apply' _ (hE.inter hs), FunLike.coe_zero,
    Pi.zero_apply, indicator_of_notMem fun h : z ∈ E ∩ s ↦ hz h.2]

/-- Finite-sum formula for `symTruncIntegral (twoSidedDirac a b x y) c M` when `x n > 0` and
`y n < 0` cross the truncation endpoints `c + M` and `c - M` at indices `k₁` and `k₂`. -/
lemma symTruncIntegral_twoSidedDirac_eq_sum {a b : ℕ → ℝ≥0} {x y : ℕ → ℝ}
    {c M : ℝ} (hMc : max (-c) c ≤ M)
    (hx_pos : ∀ n : ℕ, 0 < x n) (hy_neg : ∀ n : ℕ, y n < 0)
    {k₁ k₂ : ℕ}
    (hk₁ : (∀ n < k₁, x n ≤ c + M) ∧ (∀ n ≥ k₁, c + M < x n))
    (hk₂ : (∀ n < k₂, c - M ≤ y n) ∧ (∀ n ≥ k₂, y n < c - M)) :
    symTruncIntegral (twoSidedDirac a b x y) c M =
      (∑ n ∈ Finset.range k₁, (a n : ℝ) * x n) + (∑ n ∈ Finset.range k₂, (b n : ℝ) * y n) := by
  let s : Set ℝ := Icc (c - M) (c + M)
  let N : ℕ := max k₁ k₂
  let μ : ℕ → Measure ℝ := fun n ↦
    (a n : ℝ≥0∞) • Measure.dirac (x n) + (b n : ℝ≥0∞) • Measure.dirac (y n)
  obtain ⟨hm1, hm2⟩ := max_le_iff.mp hMc
  have hcm_nonpos : c - M ≤ 0 := by linarith
  have hcp_nonneg : 0 ≤ c + M := by linarith
  have hx_mem_iff : ∀ n : ℕ, x n ∈ s ↔ n < k₁ := by
    intro n
    simp only [s, mem_Icc]
    refine ⟨fun h ↦ ?_, fun hn ↦ ⟨le_trans hcm_nonpos (hx_pos n).le, hk₁.1 n hn⟩⟩
    by_contra hlt
    exact not_le_of_gt (hk₁.2 n (not_lt.mp hlt)) h.2
  have hy_mem_iff : ∀ n : ℕ, y n ∈ s ↔ n < k₂ := by
    intro n
    simp only [s, mem_Icc]
    refine ⟨fun h ↦ ?_, fun hn ↦ ⟨hk₂.1 n hn, le_trans (hy_neg n).le hcp_nonneg⟩⟩
    by_contra hlt
    exact not_le_of_gt (hk₂.2 n (not_lt.mp hlt)) h.1
  have hrestrict_eq : (twoSidedDirac a b x y).restrict s =
      ∑ n ∈ Finset.range N, (μ n).restrict s := by
    ext E hE
    rw [Measure.restrict_apply hE, twoSidedDirac, Measure.sum_apply _ (hE.inter measurableSet_Icc)]
    have hzero : ∀ n ∉ Finset.range N, μ n (E ∩ s) = 0 := by
      intro n hn
      have hnN : N ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
      have hxn : x n ∉ s := fun h ↦
        not_le_of_gt ((hx_mem_iff n).mp h) (le_trans (le_max_left _ _) hnN)
      have hyn : y n ∉ s := fun h ↦
        not_le_of_gt ((hy_mem_iff n).mp h) (le_trans (le_max_right _ _) hnN)
      have hxE : x n ∉ E ∩ s := fun h ↦ hxn h.2
      have hyE : y n ∉ E ∩ s := fun h ↦ hyn h.2
      simp [μ, hxE, hyE]
    rw [tsum_eq_sum hzero]
    have hsum_meas : (∑ n ∈ Finset.range N, (μ n).restrict s) E =
        ∑ n ∈ Finset.range N, (μ n).restrict s E := by
      induction N with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, add_apply, Finset.sum_range_succ, ihm]
    rw [hsum_meas]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Measure.restrict_apply hE]
  have hint_dirac : ∀ (w : ℝ≥0) (z : ℝ),
      Integrable (fun u : ℝ ↦ u) (((w : ℝ≥0∞) • Measure.dirac z).restrict s) := by
    intro w z
    by_cases hz : z ∈ s
    · rw [Measure.restrict_smul, restrict_dirac_of_mem measurableSet_Icc hz]
      exact (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    · rw [Measure.restrict_smul, restrict_dirac_of_notMem measurableSet_Icc hz, smul_zero]
      exact integrable_zero_measure
  have hsplit_restrict : ∀ n : ℕ, (μ n).restrict s =
      ((a n : ℝ≥0∞) • Measure.dirac (x n)).restrict s +
      ((b n : ℝ≥0∞) • Measure.dirac (y n)).restrict s := fun n ↦ by
    ext E hE; simp [μ, Measure.restrict_apply hE]
  have hint_restrict : ∀ n < N, Integrable (fun u : ℝ ↦ u) ((μ n).restrict s) := fun n _ ↦ by
    rw [hsplit_restrict]
    exact (hint_dirac (a n) (x n)).add_measure (hint_dirac (b n) (y n))
  have hdirac_val : ∀ (w : ℝ≥0) (z : ℝ) (P : Prop) [Decidable P], (z ∈ s ↔ P) →
      ∫ u, u ∂(((w : ℝ≥0∞) • Measure.dirac z).restrict s) = if P then (w : ℝ) * z else 0 := by
    intro w z P _ hzs
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.coe_toReal]
    by_cases hp : P
    · rw [ite_eq_left_iff.mpr fun h' ↦ (h' hp).elim,
        restrict_dirac_of_mem measurableSet_Icc (hzs.mpr hp), integral_dirac, smul_eq_mul]
    · rw [ite_eq_right_iff.mpr fun h' ↦ (hp h').elim,
        restrict_dirac_of_notMem measurableSet_Icc (fun h ↦ hp (hzs.mp h))]; simp
  have hint_term : ∀ n : ℕ, ∫ z, z ∂((μ n).restrict s) =
      (if n < k₁ then (a n : ℝ) * x n else 0) + (if n < k₂ then (b n : ℝ) * y n else 0) := by
    intro n
    rw [hsplit_restrict, integral_add_measure (hint_dirac (a n) (x n)) (hint_dirac (b n) (y n)),
      hdirac_val (a n) (x n) (n < k₁) (hx_mem_iff n),
      hdirac_val (b n) (y n) (n < k₂) (hy_mem_iff n)]
  rw [symTruncIntegral_def, hrestrict_eq, integral_finset_range_measure _ N hint_restrict]
  simp_rw [hint_term, Finset.sum_add_distrib]
  rw [sum_range_ite_lt N k₁ (le_max_left k₁ k₂), sum_range_ite_lt N k₂ (le_max_right k₁ k₂)]

/-- If `symTruncIntegral P c` stays `≤ A` along `M₁ → ∞` and `≥ B` along `M₂ → ∞` with `A < B`,
then `HasExtSymTruncMean P c L` fails for every `L : EReal`. -/
lemma not_hasExtSymTruncMean_of_two_seqs {P : Measure ℝ} {c A B : ℝ}
    {M₁ M₂ : ℕ → ℝ} (hM₁ : Tendsto M₁ atTop atTop) (hM₂ : Tendsto M₂ atTop atTop)
    (hA : ∀ᶠ k : ℕ in atTop, symTruncIntegral P c (M₁ k) ≤ A)
    (hB : ∀ᶠ k : ℕ in atTop, B ≤ symTruncIntegral P c (M₂ k))
    (hAB : A < B) :
    ¬ ∃ L : EReal, HasExtSymTruncMean P c L := by
  rintro ⟨L, hL⟩
  have h1 : L ≤ (A : EReal) :=
    le_of_tendsto (hL.comp hM₁) (hA.mono fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk)
  have h2 : (B : EReal) ≤ L :=
    ge_of_tendsto (hL.comp hM₂) (hB.mono fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk)
  have hle : (B : EReal) ≤ (A : EReal) := le_trans h2 h1
  exact not_lt_of_ge (EReal.coe_le_coe_iff.mp hle) hAB

/-- If `1 ≤ b` and `m < r`, then `b * b ^ m ≤ b ^ r`. -/
lemma base_mul_pow_le_of_lt {b : ℝ} (hb : 1 ≤ b) {m r : ℕ} (hmr : m < r) :
    b * b ^ m ≤ b ^ r := by
  calc
    b * b ^ m = b ^ (m + 1) := (pow_succ' b m).symm
    _ ≤ b ^ r := pow_le_pow_right₀ hb hmr

/-- Every real `y` is strictly exceeded by `b ^ k` for some `k : ℕ` when `1 < b`. -/
lemma exists_nat_pow_gt (b : ℝ) (hb : 1 < b) (y : ℝ) :
    ∃ k : ℕ, y < b ^ k :=
  pow_unbounded_of_one_lt y hb

/-- Every strictly increasing sequence tending to `∞` admits a unique threshold index `k : ℕ`
separating `x n ≤ R` (`n < k`) from `R < x n` (`n ≥ k`). -/
lemma strictMono_threshold_bounds {x : ℕ → ℝ} (hx : StrictMono x)
    (htop : Tendsto x atTop atTop) (R : ℝ) :
    ∃ k : ℕ, (∀ n < k, x n ≤ R) ∧ (∀ n ≥ k, R < x n) := by
  classical
  have hex : ∃ k : ℕ, R < x k := by
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp htop (R + 1)).exists
    exact ⟨k, by linarith⟩
  refine ⟨Nat.find hex, fun n hn ↦ not_lt.mp (Nat.find_min hex hn), fun n hn ↦ ?_⟩
  exact lt_of_lt_of_le (Nat.find_spec hex) (hx.monotone hn)

private lemma pow_succ_strictMono_tendsto {b : ℝ} (hb : 1 < b) :
    StrictMono (fun n : ℕ ↦ b ^ (n + 1)) ∧ Tendsto (fun n : ℕ ↦ b ^ (n + 1)) atTop atTop :=
  ⟨fun _ _ h ↦ pow_lt_pow_right₀ hb (by omega),
   tendsto_atTop_mono (fun n ↦ pow_le_pow_right₀ hb.le (Nat.le_succ n))
     (tendsto_pow_atTop_atTop_of_one_lt hb)⟩

/-- If `g M ≥ C * (2 ^ N - 1)` eventually as `M → ∞` with `C > 0`, then `g → ∞`. -/
lemma tendsto_of_eventually_ge_two_pow {g : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (h : ∀ N : ℕ, ∀ᶠ M : ℝ in atTop, C * ((2 : ℝ) ^ N - 1) ≤ g M) :
    Tendsto g atTop atTop := by
  rw [tendsto_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_pow_gt 2 (by norm_num) (B / C + 1)
  filter_upwards [h N] with M hM
  have h1 : B / C < (2 : ℝ) ^ N - 1 := by linarith
  have h2 : B < ((2 : ℝ) ^ N - 1) * C := (div_lt_iff₀ hC).mp h1
  linarith

/-- Coercion of a real-valued filter limit `f → ∞` to `EReal` converges to `⊤`. -/
lemma tendsto_coe_ereal_atTop {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l atTop) :
    Tendsto (fun x ↦ ((f x : ℝ) : EReal)) l (𝓝 ⊤) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ (not_lt_of_ge le_top ha).elim⟩
  rcases eq_bot_or_bot_lt a with rfl | hbot
  · exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  · have ha_coe : ((a.toReal : ℝ) : EReal) = a := EReal.coe_toReal ha.ne hbot.ne'
    filter_upwards [tendsto_atTop.mp hf (a.toReal + 1)] with x hx
    rw [← ha_coe, EReal.coe_lt_coe_iff]
    linarith

/-- Coercion of a real-valued filter limit `f → -∞` to `EReal` converges to `⊥`. -/
lemma tendsto_coe_ereal_atBot {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l atBot) :
    Tendsto (fun x ↦ ((f x : ℝ) : EReal)) l (𝓝 ⊥) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ (not_lt_of_ge bot_le ha).elim, fun a ha ↦ ?_⟩
  rcases eq_top_or_lt_top a with rfl | htop
  · exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
  · have ha_coe : ((a.toReal : ℝ) : EReal) = a := EReal.coe_toReal htop.ne ha.ne'
    filter_upwards [tendsto_atBot.mp hf (a.toReal - 1)] with x hx
    rw [← ha_coe, EReal.coe_lt_coe_iff]
    linarith

/-- Threshold characterization at index `k + 1` for `n ↦ b ^ (n + 1)` (`1 ≤ b`). -/
lemma pow_succ_threshold {b : ℝ} (hb : 1 ≤ b) {k : ℕ} {R : ℝ}
    (hlo : b ^ (k + 1) ≤ R) (hhi : R < b * b ^ (k + 1)) :
    (∀ n < k + 1, b ^ (n + 1) ≤ R) ∧ (∀ n ≥ k + 1, R < b ^ (n + 1)) :=
  ⟨fun _ hn ↦ le_trans (pow_le_pow_right₀ hb (by omega)) hlo,
   fun _ hn ↦ lt_of_lt_of_le hhi (base_mul_pow_le_of_lt hb (by omega))⟩

/-- Threshold characterization at index `k` for `n ↦ b ^ (n + 1)` (`1 ≤ b`). -/
lemma pow_threshold {b : ℝ} (hb : 1 ≤ b) {k : ℕ} {R : ℝ}
    (hlo : b ^ k ≤ R) (hhi : R < b ^ (k + 1)) :
    (∀ n < k, b ^ (n + 1) ≤ R) ∧ (∀ n ≥ k, R < b ^ (n + 1)) :=
  ⟨fun _ hn ↦ le_trans (pow_le_pow_right₀ hb (by omega)) hlo,
   fun _ hn ↦ lt_of_lt_of_le hhi (pow_le_pow_right₀ hb (by omega))⟩

/-- Threshold characterization at index `k + 1` for `n ↦ -(b ^ (n + 1))` (`1 ≤ b`). -/
lemma neg_pow_succ_threshold {b : ℝ} (hb : 1 ≤ b) {k : ℕ} {L : ℝ}
    (hlo : L ≤ -(b ^ (k + 1))) (hhi : -(b * b ^ (k + 1)) < L) :
    (∀ n < k + 1, L ≤ -(b ^ (n + 1))) ∧ (∀ n ≥ k + 1, -(b ^ (n + 1)) < L) :=
  ⟨fun _ hn ↦ le_trans hlo (neg_le_neg (pow_le_pow_right₀ hb (by omega))),
   fun _ hn ↦ lt_of_le_of_lt (neg_le_neg (base_mul_pow_le_of_lt hb (by omega))) hhi⟩

/-- Threshold characterization at index `k` for `n ↦ -(b ^ (n + 1))` (`1 ≤ b`). -/
lemma neg_pow_threshold {b : ℝ} (hb : 1 ≤ b) {k : ℕ} {L : ℝ}
    (hlo : L ≤ -(b ^ k)) (hhi : -(b ^ (k + 1)) < L) :
    (∀ n < k, L ≤ -(b ^ (n + 1))) ∧ (∀ n ≥ k, -(b ^ (n + 1)) < L) :=
  ⟨fun _ hn ↦ le_trans hlo (neg_le_neg (pow_le_pow_right₀ hb (by omega))),
   fun _ hn ↦ lt_of_le_of_lt (neg_le_neg (pow_le_pow_right₀ hb (by omega))) hhi⟩

end DiscreteAtoms

section ExampleOne

/-- Probability measure of Example 1:
`P = ∑_{n=0}^∞ (2^{-(2(n+1))} δ_{2^{2(n+1)}} + 2^{-(2n+1)} δ_{-2^{2n+1}})`. -/
noncomputable def exampleOneMeasure : Measure ℝ :=
  Measure.sum fun n : ℕ ↦
    ((1 / (2 : ℝ≥0) ^ (2 * (n + 1)) : ℝ≥0) : ℝ≥0∞) •
      Measure.dirac ((2 : ℝ) ^ (2 * (n + 1))) +
    ((1 / (2 : ℝ≥0) ^ (2 * n + 1) : ℝ≥0) : ℝ≥0∞) •
      Measure.dirac (-((2 : ℝ) ^ (2 * n + 1)))

/-- `exampleOneMeasure` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_exampleOneMeasure : IsProbabilityMeasure exampleOneMeasure := by
  let a : ℕ → ℝ≥0 := fun n ↦ 1 / (2 : ℝ≥0) ^ (2 * (n + 1))
  let b : ℕ → ℝ≥0 := fun n ↦ 1 / (2 : ℝ≥0) ^ (2 * n + 1)
  have hterm : ∀ n : ℕ, (a n : ℝ) + (b n : ℝ) = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
    intro n
    have ha : (a n : ℝ) = 1 / (2 : ℝ) ^ (2 * (n + 1)) := by simp [a]
    have hb : (b n : ℝ) = 1 / (2 : ℝ) ^ (2 * n + 1) := by simp [b]
    have hpow1 : (2 : ℝ) ^ (2 * (n + 1)) = 4 * (4 : ℝ) ^ n := by
      rw [mul_add, pow_add, pow_mul]; norm_num; ring
    have hpow2 : (2 : ℝ) ^ (2 * n + 1) = 2 * (4 : ℝ) ^ n := by
      rw [pow_add, pow_mul]; norm_num; ring
    rw [ha, hb, hpow1, hpow2]
    simp only [one_div, inv_pow]
    ring
  have hgeom : Summable fun n : ℕ ↦ (1 / 4 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable fun n : ℕ ↦ (a n : ℝ) + (b n : ℝ) := by
    simp_rw [hterm]
    exact hgeom.mul_left (3 / 4 : ℝ)
  have hone : (∑' n : ℕ, ((a n : ℝ) + (b n : ℝ))) = 1 := by
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact isProbabilityMeasure_twoSidedDirac a b
    (fun n ↦ (2 : ℝ) ^ (2 * (n + 1))) (fun n ↦ -((2 : ℝ) ^ (2 * n + 1))) hsum hone

private lemma symTruncIntegral_exampleOneMeasure_eq {c M : ℝ} (hMc : max (-c) c ≤ M)
    {k₁ k₂ : ℕ}
    (hk₁ : (∀ n < k₁, (2 : ℝ) ^ (2 * (n + 1)) ≤ c + M) ∧
      (∀ n ≥ k₁, c + M < (2 : ℝ) ^ (2 * (n + 1))))
    (hk₂ : (∀ n < k₂, c - M ≤ -((2 : ℝ) ^ (2 * n + 1))) ∧
      (∀ n ≥ k₂, -((2 : ℝ) ^ (2 * n + 1)) < c - M)) :
    symTruncIntegral exampleOneMeasure c M = (k₁ : ℝ) - (k₂ : ℝ) := by
  let a : ℕ → ℝ≥0 := fun n ↦ 1 / (2 : ℝ≥0) ^ (2 * (n + 1))
  let b : ℕ → ℝ≥0 := fun n ↦ 1 / (2 : ℝ≥0) ^ (2 * n + 1)
  have hex : exampleOneMeasure =
      twoSidedDirac a b (fun n ↦ (2 : ℝ) ^ (2 * (n + 1))) (fun n ↦ -((2 : ℝ) ^ (2 * n + 1))) :=
    rfl
  have h := symTruncIntegral_twoSidedDirac_eq_sum (a := a) (b := b)
    (x := fun n ↦ (2 : ℝ) ^ (2 * (n + 1))) (y := fun n ↦ -((2 : ℝ) ^ (2 * n + 1)))
    hMc (fun _ ↦ by positivity) (fun _ ↦ neg_lt_zero.mpr (by positivity)) hk₁ hk₂
  have ha_mul : ∀ n : ℕ, (a n : ℝ) * (2 : ℝ) ^ (2 * (n + 1)) = 1 := by
    intro n
    have ha : (a n : ℝ) = 1 / (2 : ℝ) ^ (2 * (n + 1)) := by simp [a]
    rw [ha, one_div_mul_cancel (by positivity)]
  have hb_mul : ∀ n : ℕ, (b n : ℝ) * (-((2 : ℝ) ^ (2 * n + 1))) = -1 := by
    intro n
    have hb : (b n : ℝ) = 1 / (2 : ℝ) ^ (2 * n + 1) := by simp [b]
    rw [hb]
    have hpos : ((2 : ℝ) ^ (2 * n + 1)) ≠ 0 := by positivity
    field_simp [hpos]
  rw [hex, h]
  simp [ha_mul, hb_mul, sub_eq_add_neg]

/-- For every center `c : ℝ`, the extended-real symmetric truncated mean of `exampleOneMeasure`
does not exist because the truncated integral oscillates between `-1` and `0`. -/
theorem not_hasExtSymTruncMean_exampleOneMeasure (c : ℝ) :
    ¬ ∃ L : EReal, HasExtSymTruncMean exampleOneMeasure c L := by
  obtain ⟨K, hK⟩ := exists_nat_pow_gt 2 (by norm_num) (2 * |c| + 1)
  let M₁ : ℕ → ℝ := fun k ↦ (3 / 2 : ℝ) * (2 : ℝ) ^ (2 * k + 1)
  let M₂ : ℕ → ℝ := fun k ↦ (3 / 2 : ℝ) * (2 : ℝ) ^ (2 * (k + 1))
  have hpow_ge : ∀ m : ℕ, (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * m + 1) := fun m ↦
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hM₁ : Tendsto M₁ atTop atTop :=
    (tendsto_atTop_mono hpow_ge
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))).const_mul_atTop (by norm_num)
  have hM₂ : Tendsto M₂ atTop atTop :=
    (tendsto_atTop_mono (fun k ↦ pow_le_pow_right₀ (by norm_num) (by omega))
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))).const_mul_atTop (by norm_num)
  have hA : ∀ᶠ k : ℕ in atTop, symTruncIntegral exampleOneMeasure c (M₁ k) ≤ -1 := by
    filter_upwards [eventually_ge_atTop K] with k hk
    have hpow_big : 2 * |c| + 1 < (2 : ℝ) ^ (2 * k + 1) :=
      lt_of_lt_of_le hK (pow_le_pow_right₀ (by norm_num) (by omega))
    obtain ⟨hc1, hc2⟩ := abs_lt.mp (by linarith : |c| < (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * k + 1))
    have hMc : max (-c) c ≤ M₁ k := max_le (by dsimp [M₁]; linarith) (by dsimp [M₁]; linarith)
    have hk₁ : (∀ n < k, (2 : ℝ) ^ (2 * (n + 1)) ≤ c + M₁ k) ∧
        (∀ n ≥ k, c + M₁ k < (2 : ℝ) ^ (2 * (n + 1))) := by
      refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
      · have hle : (2 : ℝ) ^ (2 * (n + 1)) ≤ (2 : ℝ) ^ (2 * k + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp [M₁]; linarith
      · have hge : 2 * (2 : ℝ) ^ (2 * k + 1) ≤ (2 : ℝ) ^ (2 * (n + 1)) :=
          base_mul_pow_le_of_lt (by norm_num) (by omega)
        dsimp [M₁]; linarith
    have hk₂ : (∀ n < k + 1, c - M₁ k ≤ -((2 : ℝ) ^ (2 * n + 1))) ∧
        (∀ n ≥ k + 1, -((2 : ℝ) ^ (2 * n + 1)) < c - M₁ k) := by
      refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
      · have hle : (2 : ℝ) ^ (2 * n + 1) ≤ (2 : ℝ) ^ (2 * k + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp [M₁]; linarith
      · have hge : 2 * (2 : ℝ) ^ (2 * k + 1) ≤ (2 : ℝ) ^ (2 * n + 1) :=
          base_mul_pow_le_of_lt (by norm_num) (by omega)
        dsimp [M₁]; linarith
    rw [symTruncIntegral_exampleOneMeasure_eq hMc hk₁ hk₂]
    push_cast; linarith
  have hB : ∀ᶠ k : ℕ in atTop, (0 : ℝ) ≤ symTruncIntegral exampleOneMeasure c (M₂ k) := by
    filter_upwards [eventually_ge_atTop K] with k hk
    have hpow_big : 2 * |c| + 1 < (2 : ℝ) ^ (2 * (k + 1)) :=
      lt_of_lt_of_le hK (pow_le_pow_right₀ (by norm_num) (by omega))
    obtain ⟨hc1, hc2⟩ := abs_lt.mp (by linarith : |c| < (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * (k + 1)))
    have hMc : max (-c) c ≤ M₂ k := max_le (by dsimp [M₂]; linarith) (by dsimp [M₂]; linarith)
    have hk₁ : (∀ n < k + 1, (2 : ℝ) ^ (2 * (n + 1)) ≤ c + M₂ k) ∧
        (∀ n ≥ k + 1, c + M₂ k < (2 : ℝ) ^ (2 * (n + 1))) := by
      refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
      · have hle : (2 : ℝ) ^ (2 * (n + 1)) ≤ (2 : ℝ) ^ (2 * (k + 1)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp [M₂]; linarith
      · have hge : 2 * (2 : ℝ) ^ (2 * (k + 1)) ≤ (2 : ℝ) ^ (2 * (n + 1)) :=
          base_mul_pow_le_of_lt (by norm_num) (by omega)
        dsimp [M₂]; linarith
    have hk₂ : (∀ n < k + 1, c - M₂ k ≤ -((2 : ℝ) ^ (2 * n + 1))) ∧
        (∀ n ≥ k + 1, -((2 : ℝ) ^ (2 * n + 1)) < c - M₂ k) := by
      refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
      · have hle : (2 : ℝ) ^ (2 * n + 1) ≤ (2 : ℝ) ^ (2 * (k + 1)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp [M₂]; linarith
      · have hge : 2 * (2 : ℝ) ^ (2 * (k + 1)) ≤ (2 : ℝ) ^ (2 * n + 1) :=
          base_mul_pow_le_of_lt (by norm_num) (by omega)
        dsimp [M₂]; linarith
    rw [symTruncIntegral_exampleOneMeasure_eq hMc hk₁ hk₂]
    push_cast; linarith
  exact not_hasExtSymTruncMean_of_two_seqs hM₁ hM₂ hA hB (by norm_num)

/-- **Example 1 (Theorem 3.3(i))**: `exampleOneMeasure` belongs to Case (i) of the
pentachotomy. -/
theorem symTruncMeanNone_exampleOneMeasure : SymTruncMeanNone exampleOneMeasure :=
  not_hasExtSymTruncMean_exampleOneMeasure

end ExampleOne

section ExampleTwo

/-- Probability measure of Example 2:
`P = ∑_{n=0}^∞ 2^{-(n+2)} (δ_{2^{n+1}} + δ_{-2^{n+1}})`. -/
noncomputable def exampleTwoMeasure : Measure ℝ :=
  Measure.sum fun n : ℕ ↦
    ((1 / (2 : ℝ≥0) ^ (n + 2) : ℝ≥0) : ℝ≥0∞) •
      (Measure.dirac ((2 : ℝ) ^ (n + 1)) + Measure.dirac (-((2 : ℝ) ^ (n + 1))))

private lemma exampleTwoMeasure_eq_twoSidedDirac :
    exampleTwoMeasure =
      twoSidedDirac (fun n ↦ 1 / (2 : ℝ≥0) ^ (n + 2)) (fun n ↦ 1 / (2 : ℝ≥0) ^ (n + 2))
        (fun n ↦ (2 : ℝ) ^ (n + 1)) (fun n ↦ -((2 : ℝ) ^ (n + 1))) := by
  simp [exampleTwoMeasure, twoSidedDirac, smul_add]

/-- `exampleTwoMeasure` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_exampleTwoMeasure : IsProbabilityMeasure exampleTwoMeasure := by
  rw [exampleTwoMeasure_eq_twoSidedDirac]
  let a : ℕ → ℝ≥0 := fun n ↦ 1 / (2 : ℝ≥0) ^ (n + 2)
  have hterm : ∀ n : ℕ, (a n : ℝ) + (a n : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    intro n
    have ha : (a n : ℝ) = 1 / (2 : ℝ) ^ (n + 2) := by simp [a]
    rw [ha, pow_add]
    simp only [one_div, inv_pow]
    ring
  have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable fun n : ℕ ↦ (a n : ℝ) + (a n : ℝ) := by
    simp_rw [hterm]
    exact hgeom.mul_left (1 / 2 : ℝ)
  have hone : (∑' n : ℕ, ((a n : ℝ) + (a n : ℝ))) = 1 := by
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact isProbabilityMeasure_twoSidedDirac a a
    (fun n ↦ (2 : ℝ) ^ (n + 1)) (fun n ↦ -((2 : ℝ) ^ (n + 1))) hsum hone

private lemma symTruncIntegral_exampleTwoMeasure_eq {c M : ℝ} (hMc : max (-c) c ≤ M)
    {k₁ k₂ : ℕ}
    (hk₁ : (∀ n < k₁, (2 : ℝ) ^ (n + 1) ≤ c + M) ∧ (∀ n ≥ k₁, c + M < (2 : ℝ) ^ (n + 1)))
    (hk₂ : (∀ n < k₂, c - M ≤ -((2 : ℝ) ^ (n + 1))) ∧ (∀ n ≥ k₂, -((2 : ℝ) ^ (n + 1)) < c - M)) :
    symTruncIntegral exampleTwoMeasure c M = ((k₁ : ℝ) - (k₂ : ℝ)) / 2 := by
  rw [exampleTwoMeasure_eq_twoSidedDirac]
  let a : ℕ → ℝ≥0 := fun n ↦ 1 / (2 : ℝ≥0) ^ (n + 2)
  have h := symTruncIntegral_twoSidedDirac_eq_sum (a := a) (b := a)
    (x := fun n ↦ (2 : ℝ) ^ (n + 1)) (y := fun n ↦ -((2 : ℝ) ^ (n + 1)))
    hMc (fun _ ↦ by positivity) (fun _ ↦ neg_lt_zero.mpr (by positivity)) hk₁ hk₂
  have ha_mul : ∀ n : ℕ, (a n : ℝ) * (2 : ℝ) ^ (n + 1) = 1 / 2 := by
    intro n
    have ha : (a n : ℝ) = 1 / (2 : ℝ) ^ (n + 2) := by simp [a]
    rw [ha, pow_succ]
    have hpos : ((2 : ℝ) ^ (n + 1)) ≠ 0 := by positivity
    field_simp [hpos]
  have hb_mul : ∀ n : ℕ, (a n : ℝ) * (-((2 : ℝ) ^ (n + 1))) = -(1 / 2) := by
    intro n
    have ha : (a n : ℝ) = 1 / (2 : ℝ) ^ (n + 2) := by simp [a]
    rw [ha, pow_succ]
    have hpos : ((2 : ℝ) ^ (n + 1)) ≠ 0 := by positivity
    field_simp [hpos]
  rw [h]; simp [ha_mul, hb_mul]; ring

/-- At center `c = 0`, `exampleTwoMeasure` has finite symmetric truncated mean `L(0) = 0`. -/
theorem hasSymTruncMean_exampleTwoMeasure_zero :
    HasSymTruncMean exampleTwoMeasure 0 0 := by
  rw [hasSymTruncMean_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  obtain ⟨hmono, htop⟩ := pow_succ_strictMono_tendsto (by norm_num : (1 : ℝ) < 2)
  obtain ⟨k, hk_le, hk_gt⟩ := strictMono_threshold_bounds hmono htop M
  have hk₁ : (∀ n < k, (2 : ℝ) ^ (n + 1) ≤ 0 + M) ∧ (∀ n ≥ k, 0 + M < (2 : ℝ) ^ (n + 1)) :=
    ⟨fun n hn ↦ by simpa using hk_le n hn, fun n hn ↦ by simpa using hk_gt n hn⟩
  have hk₂ : (∀ n < k, 0 - M ≤ -((2 : ℝ) ^ (n + 1))) ∧ (∀ n ≥ k, -((2 : ℝ) ^ (n + 1)) < 0 - M) :=
    ⟨fun n hn ↦ by have := hk_le n hn; linarith, fun n hn ↦ by have := hk_gt n hn; linarith⟩
  rw [symTruncIntegral_exampleTwoMeasure_eq (by simp [hM]) hk₁ hk₂]
  simp

/-- For every nonzero center `c ≠ 0`, `L(c)` fails to exist for `exampleTwoMeasure`. -/
theorem not_hasExtSymTruncMean_exampleTwoMeasure_of_ne_zero {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ L : EReal, HasExtSymTruncMean exampleTwoMeasure c L := by
  obtain ⟨K, hK⟩ := exists_nat_pow_gt 2 (by norm_num) (2 * |c| + 1)
  let M₁ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (k + 1)
  let M₂ : ℕ → ℝ := fun k ↦ (3 / 2 : ℝ) * (2 : ℝ) ^ (k + 1)
  have hM₁ : Tendsto M₁ atTop atTop := (pow_succ_strictMono_tendsto (by norm_num)).2
  have hM₂ : Tendsto M₂ atTop atTop := hM₁.const_mul_atTop (by norm_num)
  have hzero : ∀ᶠ k : ℕ in atTop, symTruncIntegral exampleTwoMeasure c (M₂ k) = 0 := by
    filter_upwards [eventually_ge_atTop K] with k hk
    have hpow_big : 2 * |c| + 1 < (2 : ℝ) ^ (k + 1) :=
      lt_of_lt_of_le hK (pow_le_pow_right₀ (by norm_num) (by omega))
    obtain ⟨hc1, hc2⟩ := abs_lt.mp (by linarith : |c| < (1 / 2 : ℝ) * (2 : ℝ) ^ (k + 1))
    have hMc : max (-c) c ≤ M₂ k := max_le (by dsimp [M₂]; linarith) (by dsimp [M₂]; linarith)
    have h1 : (2 : ℝ) ^ (k + 1) ≤ c + M₂ k := by dsimp [M₂]; linarith
    have h2 : c + M₂ k < 2 * (2 : ℝ) ^ (k + 1) := by dsimp [M₂]; linarith
    have h3 : c - M₂ k ≤ -((2 : ℝ) ^ (k + 1)) := by dsimp [M₂]; linarith
    have h4 : -(2 * (2 : ℝ) ^ (k + 1)) < c - M₂ k := by dsimp [M₂]; linarith
    rw [symTruncIntegral_exampleTwoMeasure_eq hMc
      (pow_succ_threshold (by norm_num) h1 h2) (neg_pow_succ_threshold (by norm_num) h3 h4)]
    simp
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hA : ∀ᶠ k : ℕ in atTop, symTruncIntegral exampleTwoMeasure c (M₁ k) ≤ -(1 / 2) := by
      filter_upwards [eventually_ge_atTop (K + 1)] with k hk
      have hpow_big : 2 * |c| + 1 < (2 : ℝ) ^ k :=
        lt_of_lt_of_le hK (pow_le_pow_right₀ (by norm_num) (by omega))
      have habs : |c| = -c := abs_of_neg hc_neg
      have h2k : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' 2 k
      have hMc : max (-c) c ≤ M₁ k := max_le (by dsimp [M₁]; linarith) (by dsimp [M₁]; linarith)
      have h1 : (2 : ℝ) ^ k ≤ c + M₁ k := by dsimp [M₁]; linarith
      have h2 : c + M₁ k < (2 : ℝ) ^ (k + 1) := by dsimp [M₁]; linarith
      have h3 : c - M₁ k ≤ -((2 : ℝ) ^ (k + 1)) := by dsimp [M₁]; linarith
      have h4 : -(2 * (2 : ℝ) ^ (k + 1)) < c - M₁ k := by dsimp [M₁]; linarith
      rw [symTruncIntegral_exampleTwoMeasure_eq hMc
        (pow_threshold (by norm_num) h1 h2) (neg_pow_succ_threshold (by norm_num) h3 h4)]
      push_cast; linarith
    exact not_hasExtSymTruncMean_of_two_seqs hM₁ hM₂ hA (hzero.mono fun _ h ↦ h.ge) (by norm_num)
  · have hB : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ≤ symTruncIntegral exampleTwoMeasure c (M₁ k) := by
      filter_upwards [eventually_ge_atTop (K + 1)] with k hk
      have hpow_big : 2 * |c| + 1 < (2 : ℝ) ^ k :=
        lt_of_lt_of_le hK (pow_le_pow_right₀ (by norm_num) (by omega))
      have habs : |c| = c := abs_of_pos hc_pos
      have h2k : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' 2 k
      have hMc : max (-c) c ≤ M₁ k := max_le (by dsimp [M₁]; linarith) (by dsimp [M₁]; linarith)
      have h1 : (2 : ℝ) ^ (k + 1) ≤ c + M₁ k := by dsimp [M₁]; linarith
      have h2 : c + M₁ k < 2 * (2 : ℝ) ^ (k + 1) := by dsimp [M₁]; linarith
      have h3 : c - M₁ k ≤ -((2 : ℝ) ^ k) := by dsimp [M₁]; linarith
      have h4 : -((2 : ℝ) ^ (k + 1)) < c - M₁ k := by dsimp [M₁]; linarith
      rw [symTruncIntegral_exampleTwoMeasure_eq hMc
        (pow_succ_threshold (by norm_num) h1 h2) (neg_pow_threshold (by norm_num) h3 h4)]
      push_cast; linarith
    exact not_hasExtSymTruncMean_of_two_seqs hM₂ hM₁ (hzero.mono fun _ h ↦ h.le) hB (by norm_num)

/-- **Example 2 (Theorem 3.3(ii))**: `exampleTwoMeasure` belongs to Case (ii) of the
pentachotomy with unique center `c = 0` and `L(0) = 0`. -/
theorem symTruncMeanUniqueFinite_exampleTwoMeasure :
    SymTruncMeanUniqueFinite exampleTwoMeasure := by
  refine ⟨0, ⟨0, hasSymTruncMean_exampleTwoMeasure_zero⟩, ?_⟩
  rintro c ⟨m, hm⟩
  by_contra hc
  exact not_hasExtSymTruncMean_exampleTwoMeasure_of_ne_zero hc ⟨(m : EReal), hm.hasExtSymTruncMean⟩

end ExampleTwo

section ExampleThree

/-- Unnormalized two-sided heavy-tailed density of Example 3:
`(1 + x ^ a)⁻¹` on `x ≥ 0` and `(1 + |x| ^ b)⁻¹` on `x < 0`. -/
noncomputable def exampleThreeUnnormDensity (a b x : ℝ) : ℝ :=
  if 0 ≤ x then 1 / (1 + x ^ a) else 1 / (1 + |x| ^ b)

/-- Normalization constant `∫ x, exampleThreeUnnormDensity a b x` for Example 3. -/
noncomputable def exampleThreeNormConst (a b : ℝ) : ℝ :=
  ∫ x : ℝ, exampleThreeUnnormDensity a b x

/-- Normalized probability density of Example 3, scaling `exampleThreeUnnormDensity a b` by the
single global normalization factor `Z⁻¹ = (exampleThreeNormConst a b)⁻¹`. -/
noncomputable def exampleThreeDensity (a b x : ℝ) : ℝ :=
  exampleThreeUnnormDensity a b x / exampleThreeNormConst a b

/-- Probability measure of Example 3 with density `exampleThreeDensity a b`. -/
noncomputable def exampleThreeMeasure (a b : ℝ) : Measure ℝ :=
  volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (exampleThreeDensity a b x)

private lemma measurable_exampleThreeUnnormDensity (a b : ℝ) :
    Measurable (exampleThreeUnnormDensity a b) :=
  Measurable.ite measurableSet_Ici
    (measurable_const.div (measurable_const.add (measurable_id.pow_const a)))
    (measurable_const.div (measurable_const.add (measurable_norm.pow_const b)))

private lemma exampleThreeUnnormDensity_nonneg (a b x : ℝ) :
    0 ≤ exampleThreeUnnormDensity a b x := by
  dsimp [exampleThreeUnnormDensity]
  split_ifs with hx
  · have : 0 ≤ x ^ a := Real.rpow_nonneg hx a
    positivity
  · have : 0 ≤ |x| ^ b := Real.rpow_nonneg (abs_nonneg x) b
    positivity

private lemma integrable_exampleThreeUnnormDensity {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    Integrable (exampleThreeUnnormDensity a b) := by
  have hmeas : AEStronglyMeasurable (exampleThreeUnnormDensity a b) volume :=
    (measurable_exampleThreeUnnormDensity a b).aestronglyMeasurable
  have hpos1 : IntegrableOn (exampleThreeUnnormDensity a b) (Icc 0 1) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top hmeas.restrict 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (exampleThreeUnnormDensity_nonneg a b x)]
    dsimp [exampleThreeUnnormDensity]
    rw [ite_eq_left_iff.mpr fun h' ↦ (h' hx.1).elim]
    have : 0 ≤ x ^ a := Real.rpow_nonneg hx.1 a
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hpos2 : IntegrableOn (exampleThreeUnnormDensity a b) (Ioi 1) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (-a)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs, abs_of_nonneg (exampleThreeUnnormDensity_nonneg a b x)]
    dsimp [exampleThreeUnnormDensity]
    rw [ite_eq_left_iff.mpr fun h' ↦ (h' hx0.le).elim, Real.rpow_neg hx0.le, ← one_div]
    have hxa_pos : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
    exact one_div_le_one_div_of_le hxa_pos (by linarith)
  have hneg1 : IntegrableOn (exampleThreeUnnormDensity a b) (Ico (-1) 0) := by
    refine IntegrableOn.of_bound measure_Ico_lt_top hmeas.restrict 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (exampleThreeUnnormDensity_nonneg a b x)]
    dsimp [exampleThreeUnnormDensity]
    rw [ite_eq_right_iff.mpr fun h' ↦ (not_le_of_gt hx.2 h').elim]
    have : 0 ≤ |x| ^ b := Real.rpow_nonneg (abs_nonneg x) b
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hneg2 : IntegrableOn (exampleThreeUnnormDensity a b) (Iio (-1)) := by
    have hdom_pos : IntegrableOn (fun t : ℝ ↦ t ^ (-b)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hdom : IntegrableOn (fun x : ℝ ↦ (-x) ^ (-b)) (Iio (-1)) := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ))
      have hpre : Neg.neg ⁻¹' (Ioi (1 : ℝ)) = Iio (-1) := by
        ext x; simp [lt_neg]
      rw [IntegrableOn, ← hpre]
      exact (hmp.integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hdom_pos
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    have hx_neg : x < 0 := lt_trans hx (by norm_num)
    have hnx_pos : 0 < -x := neg_pos.mpr hx_neg
    rw [Real.norm_eq_abs, abs_of_nonneg (exampleThreeUnnormDensity_nonneg a b x)]
    dsimp [exampleThreeUnnormDensity]
    rw [ite_eq_right_iff.mpr fun h' ↦ (not_le_of_gt hx_neg h').elim, abs_of_neg hx_neg,
      Real.rpow_neg hnx_pos.le, ← one_div]
    have hnxb_pos : 0 < (-x) ^ b := Real.rpow_pos_of_pos hnx_pos b
    exact one_div_le_one_div_of_le hnxb_pos (by linarith)
  have huniv : (univ : Set ℝ) = (Iio (-1) ∪ Ico (-1) 0) ∪ (Icc 0 1 ∪ Ioi 1) := by
    ext x
    simp only [mem_univ, mem_union, mem_Iio, mem_Ico, mem_Icc, mem_Ioi, true_iff]
    by_cases h1 : x < -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x < 0
      · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
      · by_cases h3 : x ≤ 1
        · exact Or.inr (Or.inl ⟨not_lt.mp h2, h3⟩)
        · exact Or.inr (Or.inr (not_le.mp h3))
  rw [← integrableOn_univ, huniv]
  exact (hneg2.union hneg1).union (hpos1.union hpos2)

/-- For `1 < a` and `1 < b`, the normalization constant `exampleThreeNormConst a b` is positive. -/
theorem exampleThreeNormConst_pos {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    0 < exampleThreeNormConst a b := by
  let g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun _ ↦ (1 / 2 : ℝ)
  have hg_int : Integrable g :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hg_le : g ≤ exampleThreeUnnormDensity a b := by
    intro x
    dsimp [g, exampleThreeUnnormDensity]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx, ite_eq_left_iff.mpr fun h' ↦ (h' hx.1).elim]
      have hxa : x ^ a ≤ 1 := Real.rpow_le_one hx.1 hx.2 (by linarith)
      have : 0 ≤ x ^ a := Real.rpow_nonneg hx.1 a
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · rw [indicator_of_notMem hx]
      exact exampleThreeUnnormDensity_nonneg a b x
  have hval : ∫ x : ℝ, g x = 1 / 2 := by
    dsimp [g]
    rw [integral_indicator measurableSet_Icc, setIntegral_const]
    simp
  have hle : 1 / 2 ≤ exampleThreeNormConst a b := by
    rw [← hval]
    exact integral_mono hg_int (integrable_exampleThreeUnnormDensity ha hb) hg_le
  linarith

/-- For `1 < a` and `1 < b`, `exampleThreeMeasure a b` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_exampleThreeMeasure {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IsProbabilityMeasure (exampleThreeMeasure a b) := by
  have hZ : 0 < exampleThreeNormConst a b := exampleThreeNormConst_pos ha hb
  have hint : Integrable (exampleThreeDensity a b) :=
    (integrable_exampleThreeUnnormDensity ha hb).div_const _
  have hnonneg : 0 ≤ᵐ[volume] exampleThreeDensity a b := ae_of_all _ fun x ↦
    div_nonneg (exampleThreeUnnormDensity_nonneg a b x) hZ.le
  have hint_one : ∫ x : ℝ, exampleThreeDensity a b x = 1 := by
    dsimp [exampleThreeDensity]
    rw [integral_div]
    exact div_self hZ.ne'
  refine ⟨?_⟩
  rw [exampleThreeMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg, hint_one, ENNReal.ofReal_one]

private lemma integrableOn_exampleThreeDensity_mul_id {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (s : Set ℝ) (hs : IsCompact s) :
    IntegrableOn (fun x : ℝ ↦ exampleThreeDensity a b x * x) s := by
  have hZ : 0 < exampleThreeNormConst a b := exampleThreeNormConst_pos ha hb
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ exampleThreeDensity a b x * x)
      (volume.restrict s) :=
    (((measurable_exampleThreeUnnormDensity a b).div_const _).mul
      measurable_id).aestronglyMeasurable
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
  refine IntegrableOn.of_bound hs.measure_lt_top hmeas ((1 / exampleThreeNormConst a b) * R) ?_
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hR0 : 0 ≤ R := le_trans (norm_nonneg x) hxR
  have hd_nonneg : 0 ≤ exampleThreeDensity a b x :=
    div_nonneg (exampleThreeUnnormDensity_nonneg a b x) hZ.le
  have hd_le : exampleThreeDensity a b x ≤ 1 / exampleThreeNormConst a b := by
    dsimp [exampleThreeDensity, exampleThreeUnnormDensity]
    refine div_le_div_of_nonneg_right ?_ hZ.le
    split_ifs with hx0
    · have : 0 ≤ x ^ a := Real.rpow_nonneg hx0 a
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    · have : 0 ≤ |x| ^ b := Real.rpow_nonneg (abs_nonneg x) b
      exact div_le_one_of_le₀ (by linarith) (by positivity)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hd_nonneg]
  exact mul_le_mul hd_le hxR (norm_nonneg x) (by positivity)

/-- For `1 < a < b < 2`, `exampleThreeMeasure a b` satisfies `L(c) = ∞` for every center `c : ℝ`. -/
theorem hasExtSymTruncMean_exampleThreeMeasure_top {a b : ℝ} (ha : 1 < a) (hab : a < b)
    (hb : b < 2) (c : ℝ) :
    HasExtSymTruncMean (exampleThreeMeasure a b) c ⊤ := by
  have hb1 : 1 < b := lt_trans ha hab
  have hZ : 0 < exampleThreeNormConst a b := exampleThreeNormConst_pos ha hb1
  have h2a_pos : 0 < 2 - a := by linarith
  let Z := exampleThreeNormConst a b
  let lower : ℝ → ℝ := fun M ↦
    M ^ (2 - a) * ((1 / (2 * Z * (2 - a))) * ((1 + c / M) ^ (2 - a) - M ^ (-(2 - a))) -
      (1 / (Z * (2 - b))) * (M ^ (a - b) * (1 - c / M) ^ (2 - b)))
  have h_ev_le : ∀ᶠ M : ℝ in atTop, lower M ≤ symTruncIntegral (exampleThreeMeasure a b) c M := by
    filter_upwards [eventually_ge_atTop (|c| + 2)] with M hM
    obtain ⟨hc_neg, hc_pos⟩ := abs_le.mp (by linarith : |c| ≤ M - 2)
    have hM_pos : 0 < M := by linarith [abs_nonneg c]
    have hcp_ge : 2 ≤ c + M := by linarith
    have hmc_ge : 2 ≤ M - c := by linarith
    have hdens_meas : Measurable fun x : ℝ ↦ ENNReal.ofReal (exampleThreeDensity a b x) :=
      ENNReal.measurable_ofReal.comp ((measurable_exampleThreeUnnormDensity a b).div_const _)
    have hdens_lt : ∀ᵐ x ∂volume.restrict (Icc (c - M) (c + M)),
        ENNReal.ofReal (exampleThreeDensity a b x) < ⊤ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    have hint_Icc :=
      integrableOn_exampleThreeDensity_mul_id ha hb1 (Icc (c - M) (c + M)) isCompact_Icc
    have hdens_nonneg : ∀ x : ℝ, 0 ≤ exampleThreeDensity a b x := fun x ↦
      div_nonneg (exampleThreeUnnormDensity_nonneg a b x) hZ.le
    rw [symTruncIntegral_def, exampleThreeMeasure,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hdens_meas hdens_lt (fun x ↦ x)
        measurableSet_Icc]
    simp_rw [ENNReal.toReal_ofReal (hdens_nonneg _), smul_eq_mul]
    have hsplit_set : Icc (c - M) (c + M) = Ico (c - M) 0 ∪ Icc 0 (c + M) :=
      (Ico_union_Icc_eq_Icc (by linarith) (by linarith)).symm
    have hdisj : Disjoint (Ico (c - M) 0) (Icc 0 (c + M)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    have hint_neg : IntegrableOn (fun x : ℝ ↦ exampleThreeDensity a b x * x) (Ico (c - M) 0) :=
      hint_Icc.mono_set fun _ h ↦ ⟨h.1, by linarith [h.2]⟩
    have hint_pos : IntegrableOn (fun x : ℝ ↦ exampleThreeDensity a b x * x) (Icc 0 (c + M)) :=
      hint_Icc.mono_set fun _ h ↦ ⟨by linarith [h.1], h.2⟩
    rw [hsplit_set, setIntegral_union hdisj measurableSet_Icc hint_neg hint_pos]
    have hpos_bound : (1 / (2 * Z * (2 - a))) * ((c + M) ^ (2 - a) - 1) ≤
        ∫ x in Icc 0 (c + M), exampleThreeDensity a b x * x := by
      have hsub : Icc (0 : ℝ) (c + M) = Icc 0 1 ∪ Ioc 1 (c + M) :=
        (Icc_union_Ioc_eq_Icc zero_le_one (by linarith)).symm
      have hdisj2 : Disjoint (Icc (0 : ℝ) 1) (Ioc 1 (c + M)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
      rw [hsub, setIntegral_union hdisj2 measurableSet_Ioc
        (hint_pos.mono_set fun _ h ↦ ⟨h.1, by linarith [h.2]⟩)
        (hint_pos.mono_set fun _ h ↦ ⟨by linarith [h.1], h.2⟩)]
      have h01_nonneg : 0 ≤ ∫ x in Icc (0 : ℝ) 1, exampleThreeDensity a b x * x := by
        refine setIntegral_nonneg measurableSet_Icc fun x hx ↦ ?_
        exact mul_nonneg (div_nonneg (exampleThreeUnnormDensity_nonneg a b x) hZ.le) hx.1
      have h1M_int : IntegrableOn (fun x : ℝ ↦ (1 / (2 * Z)) * x ^ (1 - a)) (Ioc 1 (c + M)) := by
        have hcont : ContinuousOn (fun x : ℝ ↦ (1 / (2 * Z)) * x ^ (1 - a)) (Icc 1 (c + M)) :=
          continuousOn_const.mul
            (continuousOn_id.rpow_const fun x hx ↦ Or.inl (by dsimp; linarith [hx.1]))
        exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have h1M_le : ∫ x in Ioc 1 (c + M), (1 / (2 * Z)) * x ^ (1 - a) ≤
          ∫ x in Ioc 1 (c + M), exampleThreeDensity a b x * x := by
        refine setIntegral_mono_on h1M_int (hint_pos.mono_set fun _ h ↦ ⟨by linarith [h.1], h.2⟩)
          measurableSet_Ioc fun x hx ↦ ?_
        have hx1 : 1 < x := hx.1
        have hx0 : 0 < x := lt_trans zero_lt_one hx1
        have hxa1 : 1 ≤ x ^ a := Real.one_le_rpow hx1.le (by linarith)
        have hxa_pos : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
        have hden : 1 + x ^ a ≤ 2 * x ^ a := by linarith
        dsimp [exampleThreeDensity, exampleThreeUnnormDensity]
        rw [ite_eq_left_iff.mpr fun h' ↦ (h' hx0.le).elim, Real.rpow_sub hx0, Real.rpow_one]
        have hcalc : (1 / (2 * Z)) * (x / x ^ a) = (1 / (2 * x ^ a) / Z) * x := by
          field_simp [hZ.ne', hxa_pos.ne']
        rw [hcalc]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hden) hZ.le) hx0.le
      have h1M_val : ∫ x in Ioc 1 (c + M), (1 / (2 * Z)) * x ^ (1 - a) =
          (1 / (2 * Z * (2 - a))) * ((c + M) ^ (2 - a) - 1) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ c + M),
          integral_rpow (Or.inl (by linarith : -1 < 1 - a))]
        have h2a : 1 - a + 1 = 2 - a := by ring
        have h2a_ne : (2 - a : ℝ) ≠ 0 := by linarith
        rw [h2a, Real.one_rpow]
        field_simp [hZ.ne', h2a_ne]
      linarith
    have hneg_bound : -((1 / (Z * (2 - b))) * (M - c) ^ (2 - b)) ≤
        ∫ x in Ico (c - M) 0, exampleThreeDensity a b x * x := by
      have hneg_eq : -(∫ x in Ico (c - M) 0, exampleThreeDensity a b x * x) =
          ∫ x in Ico (c - M) 0, -(exampleThreeDensity a b x * x) := (integral_neg _).symm
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' (Ioc (0 : ℝ) (M - c)) = Ico (c - M) 0 := by
        ext x; simp
      have hdom_int : IntegrableOn (fun x : ℝ ↦ (1 / Z) * (-x) ^ (1 - b)) (Ico (c - M) 0) := by
        have hpos_int : IntegrableOn (fun t : ℝ ↦ (1 / Z) * t ^ (1 - b)) (Ioc 0 (M - c)) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (0 : ℝ) ≤ M - c)]
          exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - b)).const_mul _
        rw [IntegrableOn, ← hpre]
        exact (hmp.integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos_int
      have hle_dom : ∫ x in Ico (c - M) 0, -(exampleThreeDensity a b x * x) ≤
          ∫ x in Ico (c - M) 0, (1 / Z) * (-x) ^ (1 - b) := by
        refine setIntegral_mono_on hint_neg.neg hdom_int measurableSet_Ico fun x hx ↦ ?_
        have hx0 : x < 0 := hx.2
        have hnx : 0 < -x := neg_pos.mpr hx0
        have hnxb : 0 < (-x) ^ b := Real.rpow_pos_of_pos hnx b
        dsimp [exampleThreeDensity, exampleThreeUnnormDensity]
        rw [ite_eq_right_iff.mpr fun h' ↦ (not_le_of_gt hx0 h').elim, abs_of_neg hx0,
          Real.rpow_sub hnx, Real.rpow_one]
        have hcalc : (1 / Z) * ((-x) / (-x) ^ b) = (1 / (-x) ^ b / Z) * (-x) := by
          field_simp [hZ.ne', hnxb.ne']
        have hrew : -((1 / (1 + (-x) ^ b) / Z) * x) = (1 / (1 + (-x) ^ b) / Z) * (-x) := by ring
        rw [hcalc, hrew]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (one_div_le_one_div_of_le hnxb (by linarith)) hZ.le) hnx.le
      have hdom_val : ∫ x in Ico (c - M) 0, (1 / Z) * (-x) ^ (1 - b) =
          (1 / (Z * (2 - b))) * (M - c) ^ (2 - b) := by
        rw [← hpre]
        change ∫ x in Neg.neg ⁻¹' Ioc 0 (M - c),
            (fun t : ℝ ↦ (1 / Z) * t ^ (1 - b)) (-x) = _
        rw [hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun t : ℝ ↦ (1 / Z) * t ^ (1 - b)) (Ioc 0 (M - c)), integral_const_mul,
          ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ M - c),
          integral_rpow (Or.inl (by linarith : -1 < 1 - b))]
        have h2b : 1 - b + 1 = 2 - b := by ring
        have h2b_ne : (2 - b : ℝ) ≠ 0 := by linarith
        rw [h2b, Real.zero_rpow h2b_ne, sub_zero]
        field_simp [hZ.ne', h2b_ne]
      linarith
    have hlower_eq : lower M =
        (1 / (2 * Z * (2 - a))) * ((c + M) ^ (2 - a) - 1) -
        (1 / (Z * (2 - b))) * (M - c) ^ (2 - b) := by
      dsimp [lower]
      have h1 : M ^ (2 - a) * (1 + c / M) ^ (2 - a) = (c + M) ^ (2 - a) := by
        rw [← Real.mul_rpow hM_pos.le
          (by rw [one_add_div hM_pos.ne']; exact div_nonneg (by linarith) hM_pos.le)]
        congr 1; field_simp [hM_pos.ne']; ring
      have h2 : M ^ (2 - a) * M ^ (-(2 - a)) = 1 := by
        rw [← Real.rpow_add hM_pos, add_neg_cancel, Real.rpow_zero]
      have h3 : M ^ (2 - a) * (M ^ (a - b) * (1 - c / M) ^ (2 - b)) = (M - c) ^ (2 - b) := by
        rw [← mul_assoc, ← Real.rpow_add hM_pos, show 2 - a + (a - b) = 2 - b by ring,
          ← Real.mul_rpow hM_pos.le
            (by rw [one_sub_div hM_pos.ne']; exact div_nonneg (by linarith) hM_pos.le)]
        congr 1; field_simp [hM_pos.ne']
      have hlin : M ^ (2 - a) *
            ((1 / (2 * Z * (2 - a))) * ((1 + c / M) ^ (2 - a) - M ^ (-(2 - a))) -
              (1 / (Z * (2 - b))) * (M ^ (a - b) * (1 - c / M) ^ (2 - b))) =
          (1 / (2 * Z * (2 - a))) * (M ^ (2 - a) * (1 + c / M) ^ (2 - a) -
            M ^ (2 - a) * M ^ (-(2 - a))) -
          (1 / (Z * (2 - b))) * (M ^ (2 - a) * (M ^ (a - b) * (1 - c / M) ^ (2 - b))) := by ring
      rw [hlin, h1, h2, h3]
    linarith
  have hlim_pow : Tendsto (fun M : ℝ ↦ M ^ (2 - a)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  have hlim_bracket : Tendsto (fun M : ℝ ↦
      (1 / (2 * Z * (2 - a))) * ((1 + c / M) ^ (2 - a) - M ^ (-(2 - a))) -
      (1 / (Z * (2 - b))) * (M ^ (a - b) * (1 - c / M) ^ (2 - b))) atTop
      (𝓝 (1 / (2 * Z * (2 - a)))) := by
    have hdiv : Tendsto (fun M : ℝ ↦ c / M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1p : Tendsto (fun M : ℝ ↦ (1 + c / M) ^ (2 - a)) atTop (𝓝 1) := by
      have hbase : Tendsto (fun M : ℝ ↦ 1 + c / M) atTop (𝓝 1) := by simpa using hdiv.const_add 1
      have hcont := (Real.continuousAt_rpow_const 1 (2 - a) (Or.inl one_ne_zero)).tendsto.comp hbase
      simpa [Function.comp_def] using hcont
    have h1m : Tendsto (fun M : ℝ ↦ (1 - c / M) ^ (2 - b)) atTop (𝓝 1) := by
      have hbase : Tendsto (fun M : ℝ ↦ 1 - c / M) atTop (𝓝 1) := by simpa using hdiv.const_sub 1
      have hcont := (Real.continuousAt_rpow_const 1 (2 - b) (Or.inl one_ne_zero)).tendsto.comp hbase
      simpa [Function.comp_def] using hcont
    have hneg1 : Tendsto (fun M : ℝ ↦ M ^ (-(2 - a))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have hneg2 : Tendsto (fun M : ℝ ↦ M ^ (a - b)) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using tendsto_rpow_neg_atTop (by linarith : 0 < b - a)
    have hpart1 : Tendsto (fun M : ℝ ↦
        (1 / (2 * Z * (2 - a))) * ((1 + c / M) ^ (2 - a) - M ^ (-(2 - a)))) atTop
        (𝓝 (1 / (2 * Z * (2 - a)))) := by
      simpa using (h1p.sub hneg1).const_mul (1 / (2 * Z * (2 - a)))
    have hpart2 : Tendsto (fun M : ℝ ↦
        (1 / (Z * (2 - b))) * (M ^ (a - b) * (1 - c / M) ^ (2 - b))) atTop (𝓝 0) := by
      simpa using (hneg2.mul h1m).const_mul (1 / (Z * (2 - b)))
    simpa using hpart1.sub hpart2
  have hlower_top : Tendsto lower atTop atTop :=
    hlim_pow.atTop_mul_pos (by positivity) hlim_bracket
  have hsym_top : Tendsto (symTruncIntegral (exampleThreeMeasure a b) c) atTop atTop :=
    tendsto_atTop_mono' atTop h_ev_le hlower_top
  rw [hasExtSymTruncMean_iff]
  exact tendsto_coe_ereal_atTop hsym_top

/-- **Example 3 (Theorem 3.3(iii))**: for `1 < a < b < 2`, `exampleThreeMeasure a b`
belongs to Case (iii) of the pentachotomy with `L(c) ≡ ∞`. -/
theorem symTruncMeanAllConst_exampleThreeMeasure {a b : ℝ} (ha : 1 < a) (hab : a < b)
    (hb : b < 2) :
    SymTruncMeanAllConst (exampleThreeMeasure a b) :=
  ⟨⊤, hasExtSymTruncMean_exampleThreeMeasure_top ha hab hb⟩

/-- **Standard Cauchy distribution (Theorem 3.3(iii))**: `cauchyMeasure 0 1` belongs
to Case (iii) of the pentachotomy with `L(c) ≡ 0`. -/
theorem hasExtSymTruncMean_cauchyMeasure_std (c : ℝ) :
    HasExtSymTruncMean (ProbabilityTheory.cauchyMeasure 0 1) c (0 : EReal) := by
  simpa using (hasSymTruncMean_cauchyMeasure 0 one_ne_zero c).hasExtSymTruncMean

/-- **Standard Cauchy distribution (Theorem 3.3(iii))**: `SymTruncMeanAllConst` holds
for `cauchyMeasure 0 1`. -/
theorem symTruncMeanAllConst_cauchyMeasure_std :
    SymTruncMeanAllConst (ProbabilityTheory.cauchyMeasure 0 1) :=
  ⟨(0 : EReal), hasExtSymTruncMean_cauchyMeasure_std⟩

end ExampleThree

end Papers.arxiv_1210_3908
