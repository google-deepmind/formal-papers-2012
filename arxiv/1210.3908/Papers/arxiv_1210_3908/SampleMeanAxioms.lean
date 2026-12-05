module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John E. Gray, Andrew Vogt, "The Mean:
   Axiomatics, Generalizations, Applications", arXiv:1210.3908 (v2),
   https://arxiv.org/abs/1210.3908. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Probability.StrongLaw

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Independence.InfinitePi

/-!
# Axiomatics for the Sample Mean and the Strong Law of Large Numbers

Formalization of Section 2 of John E. Gray and Andrew Vogt,
*The Mean: Axiomatics, Generalizations, Applications* (`arXiv:1210.3908v2`).

## Main declarations

- Axioms and properties for finite-sample summaries `f : (Fin n → ℝ) → ℝ`:
  `SatisfiesHomogeneity`, `SatisfiesSymmetry`, `SatisfiesTranslationInvariance`,
  `SatisfiesPositiveHomogeneity`, `SatisfiesNonnegativity`, `SatisfiesPositivity`,
  `SatisfiesStrictPositivity`, `SatisfiesAdditivity`, `SatisfiesCondensationAt`, and
  `SatisfiesCondensation`.
- Examples and counterexamples:
  - `ProbabilityTheory.sampleMean` satisfies M-1 through M-4, order properties, and additivity.
  - `ProbabilityTheory.centralSampleMedian` satisfies M-1, M-2, M-3, and nonnegativity
    (monotonicity), while failing additivity and positivity for `n ≥ 3`.
  - Convex combinations `meanMedianCombo t` for `t ∈ [0, 1)` satisfy M-1, M-2, M-3,
    nonnegativity, positivity, and strict positivity.
  - Sample extremes `Finset.univ.sup'` and `Finset.univ.inf'` satisfy positive homogeneity,
    symmetry, translation invariance, and nonnegativity, while failing full homogeneity for `n ≥ 2`.
- `prop_2_1`: uniqueness of `x ↦ x 0` (`n = 1`) and `(x 0 + x 1) / 2` (`n = 2`) under M-1, M-2, M-3.
- `eq_sampleMean_of_hasPartialDerivAt` and `eq_sampleMean_of_differentiableAt_update`
  (Proposition 2.2): M-1, M-2, M-3 plus partial derivatives continuous at `0` characterize the
  sample mean.
- `eq_sampleMean_of_condensation` (Proposition 2.3): M-1, M-2, M-3, and M-4 characterize the
  sample mean.
- `eq_sampleMean_of_condensationAt_two` and `eq_sampleMean_of_unit_of_two_of_condensation`:
  strengthening Proposition 2.3 to `m = 2` condensation, and replacing M-3 by `F n 1 = 1`
  together with `F 2 = sampleMean`.
- `strong_law_forward`, `strong_law_forward_infinitePi`, `strong_law_converse`,
  `strong_law_converse_exists`, `strong_law_converse_infinitePi`: both directions of the Strong
  Law of Large Numbers.

## Source correspondence

From `main.tex` (`arXiv:1210.3908v2`, Section 2):

- Axioms M-1..M-3 and auxiliary order/additivity axioms (lines 188–224): `SatisfiesHomogeneity`,
  `SatisfiesSymmetry`, `SatisfiesTranslationInvariance`, `SatisfiesPositiveHomogeneity`,
  `SatisfiesNonnegativity`, `SatisfiesPositivity`, `SatisfiesStrictPositivity`,
  `SatisfiesAdditivity`.
- Sample mean, median, convex combinations, and rank extremes (lines 234–245, 273–274, 360–362):
  `sampleMean_*`, `centralSampleMedian_*`, `meanMedianCombo_*`, `sampleMax_*`, `sampleMin_*`.
- Proposition 2.1 (lines 248–272): `fin_one_eq_of_hom_of_trans`,
  `fin_two_eq_of_hom_of_sym_of_trans`, `fin_two_eq_sampleMean_and_median`, `prop_2_1`.
- Proposition 2.2 (lines 280–320): `eq_sampleMean_of_hasPartialDerivAt`,
  `eq_sampleMean_of_differentiableAt_update`.
- Axiom M-4 (lines 325–339): `SatisfiesCondensationAt`, `SatisfiesCondensation`.
- Proposition 2.3 (lines 365–393): `eq_sampleMean_of_condensation`.
- Remarks on `m = 2` condensation and unit normalization (lines 395–412):
  `condensationAt_pow_two_of_condensationAt_two`, `eq_sampleMean_of_condensationAt_two`,
  `eq_sampleMean_of_unit_of_two_of_condensation`.
- Strong Law of Large Numbers, converse and forward directions (lines 430–452):
  `strong_law_converse`, `strong_law_converse_exists`, `strong_law_converse_infinitePi`,
  `strong_law_forward`, `strong_law_forward_infinitePi`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_1210_3908

section Axioms

/-- Axiom M-1 (Homogeneity): scaling every coordinate by `a : ℝ` scales the output by `a`. -/
def SatisfiesHomogeneity {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (x : Fin n → ℝ) (a : ℝ), f (fun i ↦ a * x i) = a * f x

/-- Axiom M-2 (Symmetry): permuting coordinates leaves `f` invariant. -/
def SatisfiesSymmetry {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), f (x ∘ σ) = f x

/-- Axiom M-3 (Translation Invariance): adding a constant `c` to every coordinate shifts `f`
by `c`. -/
def SatisfiesTranslationInvariance {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (x : Fin n → ℝ) (c : ℝ), f (fun i ↦ x i + c) = f x + c

/-- Positive Homogeneity: scaling every coordinate by `r > 0` scales the output by `r`. -/
def SatisfiesPositiveHomogeneity {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (x : Fin n → ℝ) {r : ℝ}, 0 < r → f (fun i ↦ r * x i) = r * f x

/-- Nonnegativity (coordinatewise monotonicity, as named in Section 2 of the paper):
if `x i ≤ y i` for all `i`, then `f x ≤ f y`. -/
def SatisfiesNonnegativity {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, (∀ i, x i ≤ y i) → f x ≤ f y

/-- Positivity (strict monotonicity under a single strict increase): if `x i ≤ y i` for all `i`
and `x i < y i` for some `i`, then `f x < f y`. -/
def SatisfiesPositivity {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, (∀ i, x i ≤ y i) → (∃ i, x i < y i) → f x < f y

/-- Strict Positivity: if `x i < y i` for all `i`, then `f x < f y`. -/
def SatisfiesStrictPositivity {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, (∀ i, x i < y i) → f x < f y

/-- Additivity: `f` distributes over coordinatewise addition. -/
def SatisfiesAdditivity {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, f (fun i ↦ x i + y i) = f x + f y

/-- Condensation at fixed block size `m`: for every `n > m`, replacing the first `m` entries of
`x : Fin n → ℝ` by `F m (x_0, ..., x_{m-1})` leaves `F n x` unchanged. -/
def SatisfiesCondensationAt (F : (n : ℕ) → [NeZero n] → (Fin n → ℝ) → ℝ)
    (m : ℕ) [NeZero m] : Prop :=
  ∀ {n : ℕ} [NeZero n] (hmn : m < n) (x : Fin n → ℝ),
    F n x = F n fun i : Fin n ↦
      if (i : ℕ) < m then F m (fun j ↦ x (Fin.castLE hmn.le j)) else x i

/-- Axiom M-4 (Condensation): `SatisfiesCondensationAt F m` holds for all `m ≥ 1`. -/
def SatisfiesCondensation (F : (n : ℕ) → [NeZero n] → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (m : ℕ) [NeZero m], SatisfiesCondensationAt F m

lemma SatisfiesHomogeneity.positiveHomogeneity {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : SatisfiesHomogeneity f) : SatisfiesPositiveHomogeneity f :=
  fun x _ _ ↦ hf x _

lemma SatisfiesPositivity.strictPositivity {n : ℕ} [NeZero n] {f : (Fin n → ℝ) → ℝ}
    (hf : SatisfiesPositivity f) : SatisfiesStrictPositivity f :=
  fun x y h ↦ hf x y (fun i ↦ (h i).le) ⟨0, h 0⟩

lemma SatisfiesHomogeneity.apply_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : SatisfiesHomogeneity f) : f 0 = 0 := by
  have h := hf (0 : Fin n → ℝ) 0
  have h0 : (fun i : Fin n ↦ (0 : ℝ) * (0 : Fin n → ℝ) i) = 0 := by ext; simp
  rw [h0, zero_mul] at h
  exact h

lemma SatisfiesTranslationInvariance.apply_const_one {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hhom : SatisfiesHomogeneity f) (htrans : SatisfiesTranslationInvariance f) :
    f (fun _ ↦ 1) = 1 := by
  have h := htrans 0 1
  simpa [hhom.apply_zero] using h

end Axioms

section Examples

private lemma sum_prefix_eq {m n : ℕ} (hmn : m ≤ n) (x : Fin n → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), x i =
      ∑ j : Fin m, x (Fin.castLE hmn j) := by
  refine (Finset.sum_bij (fun (j : Fin m) _ ↦ Fin.castLE hmn j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
    (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma card_prefix_eq {m n : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).card = m := by
  symm
  simpa [Fintype.card_fin] using Finset.card_bij (fun (j : Fin m) _ ↦ Fin.castLE hmn j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
    (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)

/-- The sample mean satisfies Axiom M-1 (homogeneity). -/
theorem sampleMean_satisfiesHomogeneity {n : ℕ} :
    SatisfiesHomogeneity (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) :=
  fun x a ↦ sampleMean_const_mul a x

/-- The sample mean satisfies Axiom M-2 (symmetry). -/
theorem sampleMean_satisfiesSymmetry {n : ℕ} :
    SatisfiesSymmetry (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) :=
  fun x σ ↦ sampleMean_comp_equiv σ x

/-- On nonempty tuples (`[NeZero n]`), the sample mean satisfies Axiom M-3 (translation
invariance). -/
theorem sampleMean_satisfiesTranslationInvariance {n : ℕ} [NeZero n] :
    SatisfiesTranslationInvariance (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) :=
  fun x c ↦ sampleMean_add_const x c

/-- The sample mean satisfies positive homogeneity. -/
theorem sampleMean_satisfiesPositiveHomogeneity {n : ℕ} :
    SatisfiesPositiveHomogeneity (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) :=
  sampleMean_satisfiesHomogeneity.positiveHomogeneity

/-- The sample mean satisfies nonnegativity (coordinatewise monotonicity). -/
theorem sampleMean_satisfiesNonnegativity {n : ℕ} :
    SatisfiesNonnegativity (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) :=
  fun _ _ h ↦ sampleMean_mono h

/-- On nonempty tuples, the sample mean satisfies positivity. -/
theorem sampleMean_satisfiesPositivity {n : ℕ} [NeZero n] :
    SatisfiesPositivity (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) := by
  intro x y hle ⟨i₀, hi₀⟩
  rw [sampleMean_apply, sampleMean_apply, Fintype.card_fin]
  exact div_lt_div_of_pos_right
    (Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩)
    (Nat.cast_pos.mpr (NeZero.pos n))

/-- On nonempty tuples, the sample mean satisfies strict positivity. -/
theorem sampleMean_satisfiesStrictPositivity {n : ℕ} [NeZero n] :
    SatisfiesStrictPositivity (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) :=
  sampleMean_satisfiesPositivity.strictPositivity

/-- The sample mean satisfies additivity. -/
theorem sampleMean_satisfiesAdditivity {n : ℕ} :
    SatisfiesAdditivity (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) :=
  fun x y ↦ sampleMean_add x y

/-- The family of sample means satisfies Axiom M-4 (condensation). -/
theorem sampleMean_satisfiesCondensation :
    SatisfiesCondensation (fun n _ ↦ (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ)) := by
  intro m _ n _ hmn x
  dsimp only
  rw [sampleMean_apply, sampleMean_apply, Fintype.card_fin]
  congr 1
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m
  let c : ℝ := sampleMean (fun j : Fin m ↦ x (Fin.castLE hmn.le j))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < m) x,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < m)]
  have hleft : ∑ i ∈ s, (if (i : ℕ) < m then c else x i) = ∑ i ∈ s, x i := by
    have hconst : ∑ i ∈ s, (if (i : ℕ) < m then c else x i) = (s.card : ℝ) * c := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2
    rw [hconst, card_prefix_eq hmn.le]
    change (m : ℝ) * sampleMean (fun j : Fin m ↦ x (Fin.castLE hmn.le j)) = ∑ i ∈ s, x i
    rw [sampleMean_apply, Fintype.card_fin, mul_div_cancel₀ _ hm0, ← sum_prefix_eq hmn.le x]
  have hright :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < m),
        (if (i : ℕ) < m then c else x i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < m), x i :=
    Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2
  change ∑ i ∈ s, x i + _ = _
  rw [hleft, hright]

/-- The central sample median satisfies Axiom M-1 (homogeneity). -/
theorem centralSampleMedian_satisfiesHomogeneity {n : ℕ} [NeZero n] :
    SatisfiesHomogeneity (ProbabilityTheory.centralSampleMedian : (Fin n → ℝ) → ℝ) := by
  intro x a
  by_cases ha : 0 ≤ a
  · exact centralSampleMedian_smul ha x
  · have hneg : (fun i ↦ a * x i) = -(fun i ↦ (-a) * x i) := by ext i; simp [Pi.neg_apply]
    rw [hneg, centralSampleMedian_neg, centralSampleMedian_smul (neg_nonneg.mpr (le_of_not_ge ha))]
    ring

/-- The central sample median satisfies Axiom M-2 (symmetry). -/
theorem centralSampleMedian_satisfiesSymmetry {n : ℕ} [NeZero n] :
    SatisfiesSymmetry (ProbabilityTheory.centralSampleMedian : (Fin n → ℝ) → ℝ) :=
  fun x σ ↦ centralSampleMedian_comp_perm x σ

/-- The central sample median satisfies Axiom M-3 (translation invariance). -/
theorem centralSampleMedian_satisfiesTranslationInvariance {n : ℕ} [NeZero n] :
    SatisfiesTranslationInvariance
      (ProbabilityTheory.centralSampleMedian : (Fin n → ℝ) → ℝ) :=
  fun x c ↦ centralSampleMedian_add_const x c

/-- The central sample median satisfies nonnegativity (coordinatewise monotonicity). -/
theorem centralSampleMedian_satisfiesNonnegativity {n : ℕ} [NeZero n] :
    SatisfiesNonnegativity (ProbabilityTheory.centralSampleMedian : (Fin n → ℝ) → ℝ) :=
  fun _ _ h ↦ centralSampleMedian_mono h

/-- For every `n ≥ 3`, the central sample median fails additivity. -/
theorem centralSampleMedian_not_satisfiesAdditivity {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ¬ SatisfiesAdditivity (ProbabilityTheory.centralSampleMedian : (Fin n → ℝ) → ℝ) := by
  intro hadd
  let k : ℕ := (n - 1) / 2
  let x : Fin n → ℝ := fun i ↦ if (i : ℕ) < k then 1 else 0
  let y : Fin n → ℝ := fun i ↦ if k ≤ (i : ℕ) ∧ (i : ℕ) < 2 * k then 1 else 0
  have hmed_zero : ∀ (z : Fin n → ℝ), (∀ i, 0 ≤ z i) →
      n / 2 < (Finset.univ.filter fun i : Fin n ↦ z i ≤ 0).card →
      centralSampleMedian z = 0 := by
    intro z hz hcard
    refine le_antisymm ?_ (centralSampleMedian_nonneg_of_forall_nonneg hz)
    rw [centralSampleMedian_def]
    have h₁ : TauCeti.orderStatistic ⟨(n - 1) / 2, by omega⟩ z ≤ 0 :=
      (TauCeti.orderStatistic_le_iff _ _ _).mpr (by dsimp only; omega)
    have h₂ : TauCeti.orderStatistic ⟨n / 2, by omega⟩ z ≤ 0 :=
      (TauCeti.orderStatistic_le_iff _ _ _).mpr (by dsimp only; omega)
    linarith
  have hcard_x : n - k ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≤ 0).card := by
    let g : Fin (n - k) → Fin n := fun j ↦ ⟨j.1 + k, by omega⟩
    have hmap : ∀ j ∈ (Finset.univ : Finset (Fin (n - k))),
        g j ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≤ 0) := by
      intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, g]
      rw [ite_eq_right (by omega)]
    have hinj : ∀ a ∈ (Finset.univ : Finset (Fin (n - k))),
        ∀ b ∈ (Finset.univ : Finset (Fin (n - k))), g a = g b → a = b := by
      intro a _ b _ hab
      exact Fin.ext (by have := congrArg Fin.val hab; dsimp [g] at this; omega)
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn g hmap hinj
  have hx0 : centralSampleMedian x = 0 :=
    hmed_zero x (fun i ↦ by dsimp [x]; split_ifs <;> norm_num) (by omega)
  have hcard_y : n - k ≤ (Finset.univ.filter fun i : Fin n ↦ y i ≤ 0).card := by
    let g : Fin (n - k) → Fin n := fun j ↦
      if hj : (j : ℕ) < k then ⟨j.1, by omega⟩ else ⟨j.1 + k, by omega⟩
    have hmap : ∀ j ∈ (Finset.univ : Finset (Fin (n - k))),
        g j ∈ Finset.univ.filter (fun i : Fin n ↦ y i ≤ 0) := by
      intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y, g]
      by_cases hj : (j : ℕ) < k
      · rw [dite_eq_left hj, ite_eq_right (by dsimp only; omega)]
      · rw [dite_eq_right hj, ite_eq_right (by dsimp only; omega)]
    have hinj : ∀ a ∈ (Finset.univ : Finset (Fin (n - k))),
        ∀ b ∈ (Finset.univ : Finset (Fin (n - k))), g a = g b → a = b := by
      intro a _ b _ hab
      dsimp [g] at hab
      by_cases ha : (a : ℕ) < k <;> by_cases hb : (b : ℕ) < k
      · rw [dite_eq_left ha, dite_eq_left hb] at hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
      · rw [dite_eq_left ha, dite_eq_right hb] at hab
        exfalso; have := congrArg Fin.val hab; dsimp at this; omega
      · rw [dite_eq_right ha, dite_eq_left hb] at hab
        exfalso; have := congrArg Fin.val hab; dsimp at this; omega
      · rw [dite_eq_right ha, dite_eq_right hb] at hab
        exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn g hmap hinj
  have hy0 : centralSampleMedian y = 0 :=
    hmed_zero y (fun i ↦ by dsimp [y]; split_ifs <;> norm_num) (by omega)
  have hxy_sum :
      (fun i : Fin n ↦ x i + y i) = fun i : Fin n ↦ if (i : ℕ) < 2 * k then (1 : ℝ) else 0 := by
    ext i; dsimp [x, y]; split_ifs <;> try omega
    all_goals norm_num
  have hxy_ge : 1 / 2 ≤ centralSampleMedian (fun i ↦ x i + y i) := by
    rw [hxy_sum, centralSampleMedian_def]
    let z : Fin n → ℝ := fun i ↦ if (i : ℕ) < 2 * k then 1 else 0
    have h₁ : 0 ≤ TauCeti.orderStatistic ⟨(n - 1) / 2, by omega⟩ z := by
      refine not_lt.mp fun hlt ↦ ?_
      rw [TauCeti.orderStatistic_lt_iff] at hlt
      have hempty : (Finset.univ.filter fun i : Fin n ↦ z i < 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _; dsimp [z]; split_ifs <;> norm_num
      rw [hempty, Finset.card_empty] at hlt; omega
    have h₂ : 1 ≤ TauCeti.orderStatistic ⟨n / 2, by omega⟩ z := by
      refine not_lt.mp fun hlt ↦ ?_
      rw [TauCeti.orderStatistic_lt_iff] at hlt
      have hsub : (Finset.univ.filter fun i : Fin n ↦ z i < 1) ⊆
          Finset.image (fun j : Fin (n - 2 * k) ↦ ⟨2 * k + j.1, by omega⟩) Finset.univ := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, z] at hi
        have hik : ¬ (i : ℕ) < 2 * k := fun hlt' ↦ by
          rw [ite_eq_left hlt'] at hi; exact lt_irrefl (1 : ℝ) hi
        refine Finset.mem_image.mpr ⟨⟨i.1 - 2 * k, by omega⟩, Finset.mem_univ _, ?_⟩
        exact Fin.ext (by dsimp only; omega)
      have hcard : (Finset.univ.filter fun i : Fin n ↦ z i < 1).card ≤ n - 2 * k :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [Fintype.card_fin]))
      change n / 2 < _ at hlt; omega
    linarith
  have heq := hadd x y
  rw [hx0, hy0, add_zero] at heq
  linarith

/-- For every `n ≥ 3`, the central sample median fails strict positivity under single-coordinate
increase (`SatisfiesPositivity`). -/
theorem centralSampleMedian_not_satisfiesPositivity {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ¬ SatisfiesPositivity (ProbabilityTheory.centralSampleMedian : (Fin n → ℝ) → ℝ) := by
  intro hpos
  let x : Fin n → ℝ := fun _ ↦ 0
  let y : Fin n → ℝ := fun i ↦ if (i : ℕ) + 1 = n then 1 else 0
  have hle : ∀ i, x i ≤ y i := fun i ↦ by dsimp [x, y]; split_ifs <;> norm_num
  have hlt : ∃ i, x i < y i :=
    ⟨⟨n - 1, by omega⟩, by dsimp [x, y]; rw [ite_eq_left (by omega)]; norm_num⟩
  have hmed_x : centralSampleMedian x = 0 := centralSampleMedian_const 0
  have hcard : n - 1 ≤ (Finset.univ.filter fun i : Fin n ↦ y i ≤ 0).card := by
    let g : Fin (n - 1) → Fin n := fun j ↦ ⟨j.1, by omega⟩
    have hmap : ∀ j ∈ (Finset.univ : Finset (Fin (n - 1))),
        g j ∈ Finset.univ.filter (fun i : Fin n ↦ y i ≤ 0) := by
      intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y, g]
      rw [ite_eq_right (by omega)]
    have hinj : ∀ a ∈ (Finset.univ : Finset (Fin (n - 1))),
        ∀ b ∈ (Finset.univ : Finset (Fin (n - 1))), g a = g b → a = b := by
      intro a _ b _ hab
      exact Fin.ext (by simpa [g] using congrArg Fin.val hab)
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn g hmap hinj
  have hmed_y : centralSampleMedian y ≤ 0 := by
    rw [centralSampleMedian_def]
    have h₁ : TauCeti.orderStatistic ⟨(n - 1) / 2, by omega⟩ y ≤ 0 :=
      (TauCeti.orderStatistic_le_iff _ _ _).mpr (by dsimp only; omega)
    have h₂ : TauCeti.orderStatistic ⟨n / 2, by omega⟩ y ≤ 0 :=
      (TauCeti.orderStatistic_le_iff _ _ _).mpr (by dsimp only; omega)
    linarith
  have hstrict := hpos x y hle hlt
  linarith

/-- Convex combination `(1 - t) * sampleMean x + t * centralSampleMedian x` for `t ∈ [0, 1)`. -/
noncomputable def meanMedianCombo {n : ℕ} [NeZero n] (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 - t) * sampleMean x + t * centralSampleMedian x

/-- Every affine combination `meanMedianCombo t` satisfies Axiom M-1 (homogeneity). -/
theorem meanMedianCombo_satisfiesHomogeneity {n : ℕ} [NeZero n] (t : ℝ) :
    SatisfiesHomogeneity (meanMedianCombo (n := n) t) := by
  intro x a
  simp only [meanMedianCombo]
  rw [sampleMean_satisfiesHomogeneity x a, centralSampleMedian_satisfiesHomogeneity x a]
  ring

/-- Every affine combination `meanMedianCombo t` satisfies Axiom M-2 (symmetry). -/
theorem meanMedianCombo_satisfiesSymmetry {n : ℕ} [NeZero n] (t : ℝ) :
    SatisfiesSymmetry (meanMedianCombo (n := n) t) := by
  intro x σ
  simp only [meanMedianCombo]
  rw [sampleMean_satisfiesSymmetry x σ, centralSampleMedian_satisfiesSymmetry x σ]

/-- Every affine combination `meanMedianCombo t` satisfies Axiom M-3 (translation invariance). -/
theorem meanMedianCombo_satisfiesTranslationInvariance {n : ℕ} [NeZero n] (t : ℝ) :
    SatisfiesTranslationInvariance (meanMedianCombo (n := n) t) := by
  intro x c
  simp only [meanMedianCombo]
  rw [sampleMean_satisfiesTranslationInvariance x c,
    centralSampleMedian_satisfiesTranslationInvariance x c]
  ring

/-- For `t ∈ [0, 1]`, `meanMedianCombo t` satisfies nonnegativity (monotonicity). -/
theorem meanMedianCombo_satisfiesNonnegativity {n : ℕ} [NeZero n] {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    SatisfiesNonnegativity (meanMedianCombo (n := n) t) := by
  intro x y hle
  simp only [meanMedianCombo]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sampleMean_satisfiesNonnegativity x y hle) (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left (centralSampleMedian_satisfiesNonnegativity x y hle) ht0)

/-- For `t ∈ [0, 1)` (i.e. any convex combination other than the median itself),
`meanMedianCombo t` satisfies positivity. -/
theorem meanMedianCombo_satisfiesPositivity {n : ℕ} [NeZero n] {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    SatisfiesPositivity (meanMedianCombo (n := n) t) := by
  intro x y hle hlt
  simp only [meanMedianCombo]
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (sampleMean_satisfiesPositivity x y hle hlt) (sub_pos.mpr ht1))
    (mul_le_mul_of_nonneg_left (centralSampleMedian_satisfiesNonnegativity x y hle) ht0)

/-- For `t ∈ [0, 1)`, `meanMedianCombo t` satisfies strict positivity. -/
theorem meanMedianCombo_satisfiesStrictPositivity {n : ℕ} [NeZero n] {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    SatisfiesStrictPositivity (meanMedianCombo (n := n) t) :=
  (meanMedianCombo_satisfiesPositivity ht0 ht1).strictPositivity

/-- The sample maximum `Finset.univ.sup'` satisfies positive homogeneity. -/
theorem sampleMax_satisfiesPositiveHomogeneity {n : ℕ} [NeZero n] :
    SatisfiesPositiveHomogeneity
      (fun x : Fin n → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) := by
  intro x r hr
  dsimp only
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun i _ ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ i)) hr.le
  · rw [← le_div_iff₀' hr]
    exact Finset.sup'_le _ _ fun i _ ↦ (le_div_iff₀' hr).mpr
      (Finset.le_sup' (fun j ↦ r * x j) (Finset.mem_univ i))

/-- The sample maximum `Finset.univ.sup'` satisfies Axiom M-2 (symmetry). -/
theorem sampleMax_satisfiesSymmetry {n : ℕ} [NeZero n] :
    SatisfiesSymmetry (fun x : Fin n → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) := by
  intro x σ
  dsimp only
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' x (Finset.mem_univ (σ i))
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    calc x i = (x ∘ σ) (σ.symm i) := by simp
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (x ∘ σ) :=
          Finset.le_sup' (x ∘ σ) (Finset.mem_univ (σ.symm i))

/-- The sample maximum `Finset.univ.sup'` satisfies Axiom M-3 (translation invariance). -/
theorem sampleMax_satisfiesTranslationInvariance {n : ℕ} [NeZero n] :
    SatisfiesTranslationInvariance
      (fun x : Fin n → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) := by
  intro x c
  dsimp only
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun i _ ↦
      add_le_add (Finset.le_sup' x (Finset.mem_univ i)) le_rfl
  · rw [← le_sub_iff_add_le]
    exact Finset.sup'_le _ _ fun i _ ↦ le_sub_iff_add_le.mpr
      (Finset.le_sup' (fun j ↦ x j + c) (Finset.mem_univ i))

/-- The sample maximum `Finset.univ.sup'` satisfies nonnegativity (monotonicity). -/
theorem sampleMax_satisfiesNonnegativity {n : ℕ} [NeZero n] :
    SatisfiesNonnegativity (fun x : Fin n → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) :=
  fun _ y hle ↦ Finset.sup'_le _ _ fun i _ ↦
    (hle i).trans (Finset.le_sup' y (Finset.mem_univ i))

/-- For `n ≥ 2`, the sample maximum `Finset.univ.sup'` fails full homogeneity. -/
theorem sampleMax_not_satisfiesHomogeneity {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ¬ SatisfiesHomogeneity (fun x : Fin n → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) := by
  intro hhom
  let x : Fin n → ℝ := fun i ↦ if (i : ℕ) = 0 then 0 else 1
  have h1 : Finset.univ.sup' Finset.univ_nonempty x = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by dsimp [x]; split_ifs <;> norm_num) ?_
    have hmem : x ⟨1, by omega⟩ = 1 := by simp [x]
    exact hmem.ge.trans (Finset.le_sup' x (Finset.mem_univ ⟨1, by omega⟩))
  have h0 : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (-1 : ℝ) * x i) = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by dsimp [x]; split_ifs <;> norm_num) ?_
    refine le_trans ?_ (Finset.le_sup' (fun i ↦ (-1 : ℝ) * x i) (Finset.mem_univ ⟨0, by omega⟩))
    dsimp [x]; simp
  have heq := hhom x (-1)
  dsimp only at heq
  rw [h1, h0] at heq
  norm_num at heq

/-- The sample minimum `Finset.univ.inf'` satisfies positive homogeneity. -/
theorem sampleMin_satisfiesPositiveHomogeneity {n : ℕ} [NeZero n] :
    SatisfiesPositiveHomogeneity
      (fun x : Fin n → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty x) := by
  intro x r hr
  dsimp only
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hr]
    exact Finset.le_inf' _ _ fun i _ ↦ (div_le_iff₀' hr).mpr
      (Finset.inf'_le (fun j ↦ r * x j) (Finset.mem_univ i))
  · exact Finset.le_inf' _ _ fun i _ ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le x (Finset.mem_univ i)) hr.le

/-- The sample minimum `Finset.univ.inf'` satisfies Axiom M-2 (symmetry). -/
theorem sampleMin_satisfiesSymmetry {n : ℕ} [NeZero n] :
    SatisfiesSymmetry (fun x : Fin n → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty x) := by
  intro x σ
  dsimp only
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    calc Finset.univ.inf' Finset.univ_nonempty (x ∘ σ)
        ≤ (x ∘ σ) (σ.symm i) := Finset.inf'_le (x ∘ σ) (Finset.mem_univ (σ.symm i))
      _ = x i := by simp
  · exact Finset.le_inf' _ _ fun i _ ↦ Finset.inf'_le x (Finset.mem_univ (σ i))

/-- The sample minimum `Finset.univ.inf'` satisfies Axiom M-3 (translation invariance). -/
theorem sampleMin_satisfiesTranslationInvariance {n : ℕ} [NeZero n] :
    SatisfiesTranslationInvariance
      (fun x : Fin n → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty x) := by
  intro x c
  dsimp only
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    exact Finset.le_inf' _ _ fun i _ ↦ sub_le_iff_le_add.mpr
      (Finset.inf'_le (fun j ↦ x j + c) (Finset.mem_univ i))
  · exact Finset.le_inf' _ _ fun i _ ↦
      add_le_add (Finset.inf'_le x (Finset.mem_univ i)) le_rfl

/-- The sample minimum `Finset.univ.inf'` satisfies nonnegativity (monotonicity). -/
theorem sampleMin_satisfiesNonnegativity {n : ℕ} [NeZero n] :
    SatisfiesNonnegativity (fun x : Fin n → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty x) :=
  fun x _ hle ↦ Finset.le_inf' _ _ fun i _ ↦
    (Finset.inf'_le x (Finset.mem_univ i)).trans (hle i)

/-- For `n ≥ 2`, the sample minimum `Finset.univ.inf'` fails full homogeneity. -/
theorem sampleMin_not_satisfiesHomogeneity {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ¬ SatisfiesHomogeneity (fun x : Fin n → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty x) := by
  intro hhom
  let x : Fin n → ℝ := fun i ↦ if (i : ℕ) = 0 then 0 else 1
  have h0 : Finset.univ.inf' Finset.univ_nonempty x = 0 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ by dsimp [x]; split_ifs <;> norm_num)
    refine le_trans (Finset.inf'_le x (Finset.mem_univ ⟨0, by omega⟩)) ?_
    dsimp [x]; simp
  have h1 : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (-1 : ℝ) * x i) = -1 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ by dsimp [x]; split_ifs <;> norm_num)
    have hmem : (-1 : ℝ) * x ⟨1, by omega⟩ = -1 := by simp [x]
    exact (Finset.inf'_le (fun i ↦ (-1 : ℝ) * x i) (Finset.mem_univ ⟨1, by omega⟩)).trans hmem.le
  have heq := hhom x (-1)
  dsimp only at heq
  rw [h0, h1] at heq
  norm_num at heq

end Examples

section Propositions

/-- Proposition 2.1 (part 1): any homogeneous and translation-invariant function on `Fin 1 → ℝ`
equals `x 0` (and hence equals `sampleMean` and `centralSampleMedian`). -/
theorem fin_one_eq_of_hom_of_trans {f : (Fin 1 → ℝ) → ℝ}
    (hhom : SatisfiesHomogeneity f) (htrans : SatisfiesTranslationInvariance f)
    (x : Fin 1 → ℝ) :
    f x = x 0 := by
  have hx : x = fun i : Fin 1 ↦ (0 : Fin 1 → ℝ) i + x 0 := by
    ext i; fin_cases i; simp
  conv_lhs => rw [hx]
  rw [htrans 0 (x 0), hhom.apply_zero, zero_add]

/-- Proposition 2.1 (part 2): any function on `Fin 2 → ℝ` satisfying homogeneity, symmetry, and
translation invariance equals `(x 0 + x 1) / 2`. -/
theorem fin_two_eq_of_hom_of_sym_of_trans {f : (Fin 2 → ℝ) → ℝ}
    (hhom : SatisfiesHomogeneity f) (hsym : SatisfiesSymmetry f)
    (htrans : SatisfiesTranslationInvariance f) (x : Fin 2 → ℝ) :
    f x = (x 0 + x 1) / 2 := by
  let d : ℝ := (x 1 - x 0) / 2
  let m : ℝ := (x 0 + x 1) / 2
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
  have hx : x = fun i ↦ d * u i + m := by
    ext i; fin_cases i <;> simp [d, m, u] <;> ring
  have huswap : u ∘ Equiv.swap (0 : Fin 2) 1 = fun i ↦ (-1 : ℝ) * u i := by
    ext i; fin_cases i <;> simp [u]
  have hu0 : f u = 0 := by
    have h1 : f (u ∘ Equiv.swap 0 1) = f u := hsym u (Equiv.swap 0 1)
    rw [huswap, hhom u (-1)] at h1
    linarith
  conv_lhs => rw [hx]
  rw [htrans (fun i ↦ d * u i) m, hhom u d, hu0, mul_zero, zero_add]

/-- Proposition 2.1 (part 2, mean/median coincidence): any `f : (Fin 2 → ℝ) → ℝ` satisfying M-1,
M-2, and M-3 coincides with both `sampleMean` and `centralSampleMedian`. -/
theorem fin_two_eq_sampleMean_and_median {f : (Fin 2 → ℝ) → ℝ}
    (hhom : SatisfiesHomogeneity f) (hsym : SatisfiesSymmetry f)
    (htrans : SatisfiesTranslationInvariance f) (x : Fin 2 → ℝ) :
    f x = sampleMean x ∧ f x = centralSampleMedian x := by
  have hf := fin_two_eq_of_hom_of_sym_of_trans hhom hsym htrans x
  have hmean : sampleMean x = (x 0 + x 1) / 2 := by
    rw [sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin]; norm_num
  have hvec : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  have hmed : centralSampleMedian x = (x 0 + x 1) / 2 := by
    conv_lhs => rw [hvec]
    exact centralSampleMedian_fin_two (x 0) (x 1)
  exact ⟨hf.trans hmean.symm, hf.trans hmed.symm⟩

/-- Proposition 2.1: any `f : (Fin n → ℝ) → ℝ` satisfying homogeneity, symmetry, and translation
invariance equals `x 0` when `n = 1` and `(x 0 + x 1) / 2` when `n = 2`. -/
theorem prop_2_1 {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hhom : SatisfiesHomogeneity f) (hsym : SatisfiesSymmetry f)
    (htrans : SatisfiesTranslationInvariance f) :
    (∀ h1 : n = 1, ∀ x : Fin n → ℝ, f x = x (Fin.cast h1.symm 0)) ∧
    (∀ h2 : n = 2, ∀ x : Fin n → ℝ,
      f x = (x (Fin.cast h2.symm 0) + x (Fin.cast h2.symm 1)) / 2) := by
  refine ⟨?_, ?_⟩
  · rintro rfl x; exact fin_one_eq_of_hom_of_trans hhom htrans x
  · rintro rfl x; exact fin_two_eq_of_hom_of_sym_of_trans hhom hsym htrans x

private lemma partial_deriv_const_of_hom_of_continuousAt_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hhom : SatisfiesHomogeneity f) {d : Fin n → (Fin n → ℝ) → ℝ}
    (hd : ∀ (i : Fin n) (x : Fin n → ℝ),
      HasDerivAt (fun t : ℝ ↦ f (Function.update x i t)) (d i x) (x i))
    (hcont : ∀ i : Fin n, ContinuousAt (d i) 0) (i : Fin n) (x : Fin n → ℝ) :
    d i x = d i 0 := by
  have hscale : ∀ {r : ℝ}, r ≠ 0 → d i (r • x) = d i x := by
    intro r hr
    have hfun :
        (fun t : ℝ ↦ f (Function.update (r • x) i (r * t))) =
        fun t : ℝ ↦ r * f (Function.update x i t) := by
      ext t
      have hupd : Function.update (r • x) i (r * t) = fun j ↦ r * Function.update x i t j := by
        ext j; by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hupd, hhom]
    have hcomp :
        HasDerivAt (fun t : ℝ ↦ f (Function.update (r • x) i (r * t)))
          (d i (r • x) * r) (x i) := by
      have hmul : HasDerivAt (fun t : ℝ ↦ r * t) r (x i) := by
        simpa using (hasDerivAt_id (x i)).const_mul r
      have houter : HasDerivAt (fun u : ℝ ↦ f (Function.update (r • x) i u))
          (d i (r • x)) (r * x i) := by
        simpa [Pi.smul_apply, smul_eq_mul] using hd i (r • x)
      exact HasDerivAt.comp (x i) houter hmul
    have hrhs : HasDerivAt (fun t : ℝ ↦ r * f (Function.update x i t)) (r * d i x) (x i) :=
      (hd i x).const_mul r
    rw [hfun] at hcomp
    exact mul_right_cancel₀ hr (by linarith [hcomp.unique hrhs])
  have htend_zero : Tendsto (fun r : ℝ ↦ d i (r • x)) (𝓝[≠] (0 : ℝ)) (𝓝 (d i 0)) := by
    have hφ : ContinuousAt (fun r : ℝ ↦ r • x) (0 : ℝ) :=
      (continuous_id.smul continuous_const).continuousAt
    have h0 : (fun r : ℝ ↦ r • x) 0 = 0 := zero_smul ℝ x
    have hlim : Tendsto (fun r : ℝ ↦ d i (r • x)) (𝓝 (0 : ℝ)) (𝓝 (d i 0)) :=
      (hcont i).tendsto.comp (by simpa [h0] using hφ.tendsto)
    exact hlim.mono_left nhdsWithin_le_nhds
  have htend_const : Tendsto (fun r : ℝ ↦ d i (r • x)) (𝓝[≠] (0 : ℝ)) (𝓝 (d i x)) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with r hr; exact (hscale hr).symm)
  exact tendsto_nhds_unique htend_const htend_zero

/-- Proposition 2.2: any function `f : (Fin n → ℝ) → ℝ` (`n ≥ 1`) satisfying M-1, M-2, and M-3
that has partial derivatives everywhere which are continuous at `0` equals `sampleMean`. -/
theorem eq_sampleMean_of_hasPartialDerivAt {n : ℕ} [NeZero n] {f : (Fin n → ℝ) → ℝ}
    (hhom : SatisfiesHomogeneity f) (hsym : SatisfiesSymmetry f)
    (htrans : SatisfiesTranslationInvariance f) {d : Fin n → (Fin n → ℝ) → ℝ}
    (hd : ∀ (i : Fin n) (x : Fin n → ℝ),
      HasDerivAt (fun t : ℝ ↦ f (Function.update x i t)) (d i x) (x i))
    (hcont : ∀ i : Fin n, ContinuousAt (d i) 0) (x : Fin n → ℝ) :
    f x = sampleMean x := by
  have hconst_d := partial_deriv_const_of_hom_of_continuousAt_zero hhom hd hcont
  have hline : ∀ (i : Fin n) (y : Fin n → ℝ),
      f y - f (Function.update y i 0) = d i 0 * y i := by
    intro i y
    let φ : ℝ → ℝ := fun t ↦ f (Function.update y i t) - d i 0 * t
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ 0 t := by
      intro t
      have ht : HasDerivAt (fun s : ℝ ↦ f (Function.update y i s)) (d i 0) t := by
        have hupd : (fun s : ℝ ↦ f (Function.update (Function.update y i t) i s)) =
            fun s : ℝ ↦ f (Function.update y i s) := by
          ext s; congr 1; ext j; by_cases hj : j = i <;> simp [hj]
        have hdy := hd i (Function.update y i t)
        simp only [Function.update_self] at hdy
        rw [hupd, hconst_d i (Function.update y i t)] at hdy
        exact hdy
      have hlin : HasDerivAt (fun s : ℝ ↦ d i 0 * s) (d i 0) t := by
        simpa using (hasDerivAt_id t).const_mul (d i 0)
      have hsub := ht.sub hlin
      rw [sub_self] at hsub
      exact hsub
    have heq := is_const_of_deriv_eq_zero (fun t ↦ (hφ_deriv t).differentiableAt)
      (fun t ↦ (hφ_deriv t).deriv) (y i) 0
    dsimp [φ] at heq
    rw [Function.update_eq_self, mul_zero, sub_zero] at heq
    linarith
  have hlinear : ∀ y : Fin n → ℝ, f y = ∑ i : Fin n, d i 0 * y i := by
    intro y
    let trunc : ℕ → Fin n → ℝ := fun k i ↦ if (i : ℕ) < k then y i else 0
    have ht0 : trunc 0 = 0 := by ext i; simp [trunc]
    have htn : trunc n = y := by ext i; simp [trunc, i.isLt]
    have hstep : ∀ k, (hk : k ∈ Finset.range n) →
        f (trunc (k + 1)) - f (trunc k) =
          d ⟨k, Finset.mem_range.mp hk⟩ 0 * y ⟨k, Finset.mem_range.mp hk⟩ := by
      intro k hk
      let i₀ : Fin n := ⟨k, Finset.mem_range.mp hk⟩
      have hupd : Function.update (trunc (k + 1)) i₀ 0 = trunc k := by
        ext j
        by_cases hj : j = i₀
        · subst hj; simp [trunc, i₀]
        · have hjne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
          dsimp only [trunc]
          rw [Function.update_of_ne hj]
          by_cases hjk : (j : ℕ) < k
          · rw [ite_eq_left (by omega), ite_eq_left hjk]
          · rw [ite_eq_right (by omega), ite_eq_right hjk]
      have hval : trunc (k + 1) i₀ = y i₀ := by simp [trunc, i₀]
      have hl := hline i₀ (trunc (k + 1))
      rwa [hupd, hval] at hl
    have htel := (Finset.sum_range_sub (fun k ↦ f (trunc k)) n).symm
    rw [htn, ht0, hhom.apply_zero, sub_zero] at htel
    rw [htel]
    refine Finset.sum_bij (fun (k : ℕ) hk ↦ (⟨k, Finset.mem_range.mp hk⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hab ↦ congrArg Fin.val hab)
      (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.isLt, Fin.ext rfl⟩)
      (fun k hk ↦ hstep k hk)
  have hsym_d : ∀ i : Fin n, d i 0 = d 0 0 := by
    intro i
    have hsingle : (Pi.single (0 : Fin n) (1 : ℝ)) ∘ Equiv.swap i 0 = Pi.single i 1 := by
      ext j
      simp only [Function.comp_apply, Pi.single_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    have heq := hsym (Pi.single (0 : Fin n) (1 : ℝ)) (Equiv.swap i 0)
    rw [hsingle, hlinear (Pi.single i (1 : ℝ)), hlinear (Pi.single (0 : Fin n) (1 : ℝ))] at heq
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at heq
    exact heq
  have hconst_c : (n : ℝ) * d 0 0 = 1 := by
    have h1 := hlinear (fun _ ↦ 1)
    rw [htrans.apply_const_one hhom] at h1
    have hsum : ∑ i : Fin n, d i 0 * (1 : ℝ) = (n : ℝ) * d 0 0 := by
      simp_rw [mul_one, hsym_d, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    linarith
  have hc : d 0 0 = (n : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hconst_c
  rw [hlinear x, sampleMean_apply, Fintype.card_fin]
  simp_rw [hsym_d, hc, ← Finset.mul_sum, inv_mul_eq_div]

/-- Proposition 2.2 (derivative-operator form): if every coordinate derivative of `f` exists at
every point and is continuous at `0`, then M-1, M-2, and M-3 force `f = sampleMean`. -/
theorem eq_sampleMean_of_differentiableAt_update {n : ℕ} [NeZero n] {f : (Fin n → ℝ) → ℝ}
    (hhom : SatisfiesHomogeneity f) (hsym : SatisfiesSymmetry f)
    (htrans : SatisfiesTranslationInvariance f)
    (hdiff : ∀ (i : Fin n) (x : Fin n → ℝ),
      DifferentiableAt ℝ (fun t : ℝ ↦ f (Function.update x i t)) (x i))
    (hcont : ∀ i : Fin n,
      ContinuousAt (fun x : Fin n → ℝ ↦ deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i)) 0)
    (x : Fin n → ℝ) :
    f x = sampleMean x :=
  eq_sampleMean_of_hasPartialDerivAt hhom hsym htrans (fun i x ↦ (hdiff i x).hasDerivAt) hcont x

/-- Proposition 2.3: any family `F : (n : ℕ) → [NeZero n] → (Fin n → ℝ) → ℝ` satisfying M-1,
M-2, M-3, and M-4 equals `sampleMean` on every `n ≥ 1`. -/
theorem eq_sampleMean_of_condensation (F : (n : ℕ) → [NeZero n] → (Fin n → ℝ) → ℝ)
    (hhom : ∀ n [NeZero n], SatisfiesHomogeneity (F n))
    (hsym : ∀ n [NeZero n], SatisfiesSymmetry (F n))
    (htrans : ∀ n [NeZero n], SatisfiesTranslationInvariance (F n))
    (hcond : SatisfiesCondensation F) (n : ℕ) [NeZero n] (x : Fin n → ℝ) :
    F n x = sampleMean x := by
  have hmain : ∀ m : ℕ, ∀ [NeZero m], ∀ y : Fin m → ℝ, F m y = sampleMean y := by
    intro m
    induction m with
    | zero => intro hm0 _; exact absurd rfl hm0.out
    | succ k ih =>
      intro _ y
      cases k with
      | zero =>
        have h1 := fin_one_eq_of_hom_of_trans (hhom 1) (htrans 1) y
        rw [h1, sampleMean_apply, Fin.sum_univ_one, Fintype.card_fin]; norm_num
      | succ p =>
        let k := p + 1
        have hih : ∀ z : Fin k → ℝ, F k z = sampleMean z := ih
        let eLast : Fin (k + 1) → ℝ := Pi.single (Fin.last k) (1 : ℝ)
        let a : ℝ := F (k + 1) eLast
        have hformula : ∀ z : Fin (k + 1) → ℝ,
            F (k + 1) z =
              a * (z (Fin.last k) - sampleMean (fun j : Fin k ↦ z (Fin.castSucc j))) +
                sampleMean (fun j : Fin k ↦ z (Fin.castSucc j)) := by
          intro z
          let c : ℝ := sampleMean (fun j : Fin k ↦ z (Fin.castSucc j))
          have hcd := hcond k (Nat.lt_succ_self k) z
          have hpref : (fun j : Fin k ↦ z (Fin.castLE (Nat.le_succ k) j)) =
              fun j : Fin k ↦ z (Fin.castSucc j) := rfl
          rw [hpref, hih] at hcd
          have hvec1 :
              (fun i : Fin (k + 1) ↦ if (i : ℕ) < k then c else z i) =
              fun i : Fin (k + 1) ↦ (z (Fin.last k) - c) * eLast i + c := by
            ext i
            by_cases hi : i = Fin.last k
            · subst hi; simp [eLast]
            · have hilt : (i : ℕ) < k := by
                have := i.isLt; have := Fin.val_injective.ne hi; simp only [Fin.val_last] at this
                omega
              simp [eLast, hi, hilt]
          rw [hvec1, htrans (k + 1) (fun i ↦ (z (Fin.last k) - c) * eLast i) c,
            hhom (k + 1) eLast (z (Fin.last k) - c)] at hcd
          rw [hcd]
          change ((z (Fin.last k) - c) * a + c) = a * (z (Fin.last k) - c) + c
          ring
        have he0 : F (k + 1) (Pi.single (0 : Fin (k + 1)) (1 : ℝ)) = a := by
          have hsw : eLast ∘ Equiv.swap (0 : Fin (k + 1)) (Fin.last k) =
              Pi.single (0 : Fin (k + 1)) (1 : ℝ) := by
            ext i; simp only [eLast, Function.comp_apply, Pi.single_apply, Equiv.swap_apply_def]
            split_ifs <;> simp_all
          rw [← hsw]
          exact hsym (k + 1) eLast (Equiv.swap (0 : Fin (k + 1)) (Fin.last k))
        have he0_eval := hformula (Pi.single (0 : Fin (k + 1)) (1 : ℝ))
        have h0last :
            (Pi.single (0 : Fin (k + 1)) (1 : ℝ) : Fin (k + 1) → ℝ) (Fin.last k) = 0 := by
          have hne : (Fin.last k : Fin (k + 1)) ≠ 0 := by
            intro h; exact absurd (congrArg Fin.val h) (by simp [k])
          simp [hne]
        have h0mean :
            sampleMean
              (fun j : Fin k ↦
                (Pi.single (0 : Fin (k + 1)) (1 : ℝ) : Fin (k + 1) → ℝ) j.castSucc) =
              1 / (k : ℝ) := by
          rw [sampleMean_apply, Fintype.card_fin]
          have hsingle :
              (fun j : Fin k ↦
                (Pi.single (0 : Fin (k + 1)) (1 : ℝ) : Fin (k + 1) → ℝ) j.castSucc) =
              Pi.single (0 : Fin k) (1 : ℝ) := by
            ext j; simp only [Pi.single_apply]
            by_cases hj : j = 0
            · subst hj; simp
            · have hjne : j.castSucc ≠ (0 : Fin (k + 1)) :=
                fun h ↦ hj (Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) h))
              simp [hj, hjne]
          rw [hsingle, Finset.sum_pi_single']; simp
        rw [he0, h0last, h0mean] at he0_eval
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have ha_eq : (k + 1 : ℝ) * a = 1 := by field_simp at he0_eval; linarith
        have ha_val : a = 1 / (k + 1 : ℝ) := eq_one_div_of_mul_eq_one_right ha_eq
        rw [hformula y, ha_val, sampleMean_apply, sampleMean_apply, Fintype.card_fin,
          Fintype.card_fin]
        have hsum : (∑ j : Fin k, y (Fin.castSucc j)) + y (Fin.last k) =
            ∑ i : Fin (k + 1), y i := (Fin.sum_univ_castSucc y).symm
        field_simp
        rw [← hsum]
        dsimp only [k]
        push_cast
        ring
  exact hmain n x

private lemma condensation_pair {F : (n : ℕ) → [NeZero n] → (Fin n → ℝ) → ℝ}
    (hsym : ∀ n [NeZero n], SatisfiesSymmetry (F n))
    (h2 : ∀ x : Fin 2 → ℝ, F 2 x = sampleMean x)
    (hcond2 : SatisfiesCondensationAt F 2)
    {n : ℕ} [NeZero n] {a b : Fin n} (hab : a ≠ b) (y : Fin n → ℝ) :
    F n y = F n fun i ↦ if i = a ∨ i = b then (y a + y b) / 2 else y i := by
  have hn2 : 2 ≤ n := by
    by_contra! hlt
    exact hab (Fin.ext (by omega))
  rcases eq_or_lt_of_le hn2 with rfl | hn_gt
  · have htot : ∀ i : Fin 2, i = a ∨ i = b := by
      intro i; fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all
    have hconst : (fun i : Fin 2 ↦ if i = a ∨ i = b then (y a + y b) / 2 else y i) =
        fun _ ↦ (y a + y b) / 2 := by ext i; rw [ite_eq_left (htot i)]
    have hmean_ab : sampleMean y = (y a + y b) / 2 := by
      rw [sampleMean_apply, Fintype.card_fin]
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · simp [Fin.sum_univ_two]
      · simp [Fin.sum_univ_two]; ring
      · exact absurd rfl hab
    rw [hconst, h2 y, h2 (fun _ ↦ (y a + y b) / 2), hmean_ab, sampleMean_const]
  · let σ₁ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ a
    let b' : Fin n := σ₁.symm b
    have hb0 : b' ≠ ⟨0, by omega⟩ := by
      intro h; apply hab
      calc a = σ₁ ⟨0, by omega⟩ := (Equiv.swap_apply_left _ _).symm
        _ = σ₁ b' := by rw [h]
        _ = b := σ₁.apply_symm_apply b
    let σ : Equiv.Perm (Fin n) := σ₁ * Equiv.swap ⟨1, by omega⟩ b'
    have hσ0 : σ ⟨0, by omega⟩ = a := by
      simp only [σ, Equiv.Perm.mul_apply]
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := mt (congrArg Fin.val) (by simp)
      rw [Equiv.swap_apply_of_ne_of_ne hne hb0.symm, Equiv.swap_apply_left]
    have hσ1 : σ ⟨1, by omega⟩ = b := by
      simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact σ₁.apply_symm_apply b
    have hcond_step := hcond2 hn_gt (y ∘ σ)
    have h2mean : F 2 (fun j : Fin 2 ↦ (y ∘ σ) (Fin.castLE hn_gt.le j)) = (y a + y b) / 2 := by
      rw [h2, sampleMean_apply, Fintype.card_fin, Fin.sum_univ_two]
      have h0 : Fin.castLE hn_gt.le (0 : Fin 2) = ⟨0, by omega⟩ := rfl
      have h1 : Fin.castLE hn_gt.le (1 : Fin 2) = ⟨1, by omega⟩ := rfl
      simp only [Function.comp_apply, h0, h1, hσ0, hσ1]; norm_num
    rw [h2mean] at hcond_step
    have hback :
        (fun i : Fin n ↦
          if ((σ.symm i : Fin n) : ℕ) < 2 then (y a + y b) / 2 else (y ∘ σ) (σ.symm i)) =
        fun i : Fin n ↦ if i = a ∨ i = b then (y a + y b) / 2 else y i := by
      ext i
      have hiff : ((σ.symm i : Fin n) : ℕ) < 2 ↔ i = a ∨ i = b := by
        constructor
        · intro hlt
          have hor : σ.symm i = ⟨0, by omega⟩ ∨ σ.symm i = ⟨1, by omega⟩ := by
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with h1 | h0
            · right; exact Fin.ext h1
            · left; exact Fin.ext (by dsimp only; omega)
          rcases hor with h0 | h1
          · left; rw [← hσ0, ← h0, σ.apply_symm_apply]
          · right; rw [← hσ1, ← h1, σ.apply_symm_apply]
        · rintro (rfl | rfl)
          · rw [← hσ0, σ.symm_apply_apply]; simp
          · rw [← hσ1, σ.symm_apply_apply]; simp
      simp only [Function.comp_apply, σ.apply_symm_apply, hiff]
    calc F n y = F n (y ∘ σ) := (hsym n y σ).symm
      _ = F n (fun i : Fin n ↦ if (i : ℕ) < 2 then (y a + y b) / 2 else (y ∘ σ) i) := hcond_step
      _ = F n (fun i : Fin n ↦
            if ((σ.symm i : Fin n) : ℕ) < 2 then (y a + y b) / 2 else (y ∘ σ) (σ.symm i)) :=
          (hsym n _ σ.symm).symm
      _ = F n (fun i ↦ if i = a ∨ i = b then (y a + y b) / 2 else y i) := by rw [hback]

private lemma condensation_subset_of_pow_two {F : (n : ℕ) → [NeZero n] → (Fin n → ℝ) → ℝ}
    (hsym : ∀ n [NeZero n], SatisfiesSymmetry (F n))
    (h2 : ∀ x : Fin 2 → ℝ, F 2 x = sampleMean x)
    (hcond2 : SatisfiesCondensationAt F 2) :
    ∀ k {n : ℕ} [NeZero n] (s : Finset (Fin n)), s.card = 2 ^ k → ∀ x : Fin n → ℝ,
      F n x = F n fun i ↦ if i ∈ s then (∑ j ∈ s, x j) / (2 ^ k : ℝ) else x i := by
  intro k
  induction k with
  | zero =>
    intro n _ s hcard x
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard
    have hfun :
        (fun i : Fin n ↦ if i ∈ ({i₀} : Finset (Fin n)) then
          (∑ j ∈ ({i₀} : Finset (Fin n)), x j) / (2 ^ 0 : ℝ) else x i) = x := by
      ext i; by_cases hi : i = i₀ <;> simp [hi]
    rw [hfun]
  | succ k ih =>
    intro n _ s hcard x
    have hk2 : 2 ^ k ≤ s.card := by rw [hcard, pow_succ]; omega
    obtain ⟨A, hAs, hAcard⟩ := Finset.exists_subset_card_eq hk2
    let B : Finset (Fin n) := s \ A
    have hdisjAB : Disjoint A B := Finset.disjoint_sdiff
    have hAB_eq : A ∪ B = s := Finset.union_sdiff_of_subset hAs
    have hBcard : B.card = 2 ^ k := by
      have h := Finset.card_sdiff_add_card_eq_card hAs; change B.card + A.card = s.card at h; omega
    let cA : ℝ := (∑ j ∈ A, x j) / (2 ^ k : ℝ)
    let cB : ℝ := (∑ j ∈ B, x j) / (2 ^ k : ℝ)
    let x₁ : Fin n → ℝ := fun i ↦ if i ∈ A then cA else x i
    let x₂ : Fin n → ℝ := fun i ↦ if i ∈ B then cB else x₁ i
    have hx1 : F n x = F n x₁ := ih A hAcard x
    have hx2_sum : (∑ j ∈ B, x₁ j) / (2 ^ k : ℝ) = cB := by
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [x₁, (Finset.mem_sdiff.mp hj).2]
    have hx2 : F n x₁ = F n x₂ := by have h := ih B hBcard x₁; rwa [hx2_sum] at h
    have hx2_eq : ∀ i, x₂ i = if i ∈ A then cA else if i ∈ B then cB else x i := by
      intro i; dsimp [x₂, x₁]; by_cases hiB : i ∈ B
      · simp [hiB, Finset.disjoint_right.mp hdisjAB hiB]
      · simp [hiB]
    let eAB : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simp [hAcard, hBcard])
    have hcS : (cA + cB) / 2 = (∑ j ∈ s, x j) / ((2 ^ (k + 1) : ℕ) : ℝ) := by
      have hsum : ∑ j ∈ s, x j = ∑ j ∈ A, x j + ∑ j ∈ B, x j := by
        rw [← hAB_eq, Finset.sum_union hdisjAB]
      have h2k : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp [cA, cB]; rw [hsum, pow_succ]; push_cast; field_simp
    have hpair_ind : ∀ (T : Finset A),
        F n x₂ = F n fun i ↦
          if (∃ a ∈ T, i = a.1) ∨ (∃ a ∈ T, i = (eAB a).1) then (cA + cB) / 2 else x₂ i := by
      intro T
      induction T using Finset.induction with
      | empty =>
        have hid : (fun i : Fin n ↦
            if (∃ a ∈ (∅ : Finset A), i = a.1) ∨ (∃ a ∈ (∅ : Finset A), i = (eAB a).1)
            then (cA + cB) / 2 else x₂ i) = x₂ := by ext i; simp
        rw [hid]
      | insert a T haT ihT =>
        let y : Fin n → ℝ := fun i ↦
          if (∃ b ∈ T, i = b.1) ∨ (∃ b ∈ T, i = (eAB b).1) then (cA + cB) / 2 else x₂ i
        have hab : a.1 ≠ (eAB a).1 := fun heq ↦
          Finset.disjoint_left.mp hdisjAB a.2 (heq ▸ (eAB a).2)
        have hya : y a.1 = cA := by
          have hn1 : ¬ ∃ b ∈ T, a.1 = b.1 := fun ⟨b, hb, h⟩ ↦ haT (Subtype.ext h ▸ hb)
          have hn2 : ¬ ∃ b ∈ T, a.1 = (eAB b).1 := fun ⟨b, _, h⟩ ↦
            Finset.disjoint_left.mp hdisjAB a.2 (h ▸ (eAB b).2)
          dsimp [y]; rw [ite_eq_right (not_or.mpr ⟨hn1, hn2⟩), hx2_eq, ite_eq_left a.2]
        have hyb : y (eAB a).1 = cB := by
          have hn1 : ¬ ∃ b ∈ T, (eAB a).1 = b.1 := fun ⟨b, _, h⟩ ↦
            Finset.disjoint_right.mp hdisjAB (eAB a).2 (h ▸ b.2)
          have hn2 : ¬ ∃ b ∈ T, (eAB a).1 = (eAB b).1 := fun ⟨b, hb, h⟩ ↦
            haT (eAB.injective (Subtype.ext h) ▸ hb)
          have haB : (eAB a).1 ∉ A := Finset.disjoint_right.mp hdisjAB (eAB a).2
          dsimp [y]
          rw [ite_eq_right (not_or.mpr ⟨hn1, hn2⟩), hx2_eq, ite_eq_right haB,
            ite_eq_left (eAB a).2]
        have hstep := condensation_pair hsym h2 hcond2 hab y
        rw [hya, hyb] at hstep
        have hfinal :
            (fun i ↦ if i = a.1 ∨ i = (eAB a).1 then (cA + cB) / 2 else y i) =
            fun i ↦
              if (∃ b ∈ insert a T, i = b.1) ∨ (∃ b ∈ insert a T, i = (eAB b).1)
              then (cA + cB) / 2 else x₂ i := by
          ext i
          by_cases h1 : i = a.1 ∨ i = (eAB a).1
          · rw [ite_eq_left h1, ite_eq_left]
            rcases h1 with rfl | rfl
            · left; exact ⟨a, Finset.mem_insert_self a T, rfl⟩
            · right; exact ⟨a, Finset.mem_insert_self a T, rfl⟩
          · rw [ite_eq_right h1]
            have hiff :
                ((∃ b ∈ T, i = b.1) ∨ (∃ b ∈ T, i = (eAB b).1)) ↔
                ((∃ b ∈ insert a T, i = b.1) ∨ (∃ b ∈ insert a T, i = (eAB b).1)) := by
              simp only [Finset.mem_insert]
              constructor
              · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
                · left; exact ⟨b, Or.inr hb, rfl⟩
                · right; exact ⟨b, Or.inr hb, rfl⟩
              · rintro (⟨b, rfl | hb, rfl⟩ | ⟨b, rfl | hb, rfl⟩)
                · exact absurd (Or.inl rfl) h1
                · left; exact ⟨b, hb, rfl⟩
                · exact absurd (Or.inr rfl) h1
                · right; exact ⟨b, hb, rfl⟩
            dsimp [y]; simp only [hiff]
        change F n x₂ = F n y at ihT
        rw [ihT, hstep, hfinal]
    have hfull := hpair_ind Finset.univ
    have hfull_eq :
        (fun i : Fin n ↦
          if (∃ a ∈ (Finset.univ : Finset A), i = a.1) ∨
             (∃ a ∈ (Finset.univ : Finset A), i = (eAB a).1)
          then (cA + cB) / 2 else x₂ i) =
        fun i : Fin n ↦ if i ∈ s then (∑ j ∈ s, x j) / ((2 ^ (k + 1) : ℕ) : ℝ) else x i := by
      ext i; rw [← hcS]
      have hmem :
          ((∃ a ∈ (Finset.univ : Finset A), i = a.1) ∨
           (∃ a ∈ (Finset.univ : Finset A), i = (eAB a).1)) ↔ i ∈ s := by
        rw [← hAB_eq, Finset.mem_union]
        constructor
        · rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩)
          · left; exact a.2
          · right; exact (eAB a).2
        · rintro (hiA | hiB)
          · left; exact ⟨⟨i, hiA⟩, Finset.mem_univ _, rfl⟩
          · right; refine ⟨eAB.symm ⟨i, hiB⟩, Finset.mem_univ _, ?_⟩
            exact congrArg Subtype.val (eAB.apply_symm_apply ⟨i, hiB⟩).symm
      by_cases his : i ∈ s
      · rw [ite_eq_left (hmem.mpr his), ite_eq_left his]
      · have his' := his; rw [← hAB_eq, Finset.mem_union, not_or] at his'
        rw [ite_eq_right (mt hmem.mp his), ite_eq_right his, hx2_eq,
          ite_eq_right his'.1, ite_eq_right his'.2]
    rw [hx1, hx2, hfull, hfull_eq]
    norm_cast

/-- Remark (condensation at powers of `2`): under homogeneity, symmetry, unit normalization
`F n (fun _ ↦ 1) = 1`, `F 2 = sampleMean`, and `m = 2` condensation, condensation holds at
every power of `2`, and `F (2 ^ k) = sampleMean`. -/
theorem condensationAt_pow_two_of_condensationAt_two
    (F : (n : ℕ) → [NeZero n] → (Fin n → ℝ) → ℝ)
    (hhom : ∀ n [NeZero n], SatisfiesHomogeneity (F n))
    (hsym : ∀ n [NeZero n], SatisfiesSymmetry (F n))
    (hunit : ∀ n [NeZero n], F n (fun _ ↦ 1) = 1)
    (h2 : ∀ x : Fin 2 → ℝ, F 2 x = sampleMean x)
    (hcond2 : SatisfiesCondensationAt F 2) (k : ℕ) :
    (∀ y : Fin (2 ^ k) → ℝ, F (2 ^ k) y = sampleMean y) ∧ SatisfiesCondensationAt F (2 ^ k) := by
  have hpow : ∀ y : Fin (2 ^ k) → ℝ, F (2 ^ k) y = sampleMean y := by
    intro y
    have hstep := condensation_subset_of_pow_two hsym h2 hcond2 k
      (Finset.univ : Finset (Fin (2 ^ k))) (by simp [Fintype.card_fin]) y
    have hconst :
        (fun _ : Fin (2 ^ k) ↦ (∑ j : Fin (2 ^ k), y j) / (2 ^ k : ℝ)) =
        fun _ : Fin (2 ^ k) ↦ sampleMean y * (1 : ℝ) := by
      ext _; rw [sampleMean_apply, Fintype.card_fin]; simp [Nat.cast_pow]
    simp only [Finset.mem_univ, ↓reduceIte] at hstep
    rw [hstep, hconst, hhom (2 ^ k) (fun _ ↦ 1) (sampleMean y), hunit (2 ^ k), mul_one]
  refine ⟨hpow, ?_⟩
  intro n _ hmn x
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < 2 ^ k
  have hstep := condensation_subset_of_pow_two hsym h2 hcond2 k s (card_prefix_eq hmn.le) x
  have hsum :
      (∑ j ∈ s, x j) / (2 ^ k : ℝ) = F (2 ^ k) (fun j : Fin (2 ^ k) ↦ x (Fin.castLE hmn.le j)) := by
    rw [hpow, sampleMean_apply, Fintype.card_fin, sum_prefix_eq hmn.le x]
    push_cast; rfl
  rw [hsum] at hstep
  simpa [s] using hstep

/-- Unified axiomatization remark (covering both the `m = 2` condensation remark and the unit
normalization remark): homogeneity, symmetry, `F n 1 = 1`, `F 2 = sampleMean`, and condensation
at `m = 2` force `F n = sampleMean` for every `n ≥ 1`. -/
theorem eq_sampleMean_of_unit_of_two_of_condensationAt_two
    (F : (n : ℕ) → [NeZero n] → (Fin n → ℝ) → ℝ)
    (hhom : ∀ n [NeZero n], SatisfiesHomogeneity (F n))
    (hsym : ∀ n [NeZero n], SatisfiesSymmetry (F n))
    (hunit : ∀ n [NeZero n], F n (fun _ ↦ 1) = 1)
    (h2 : ∀ x : Fin 2 → ℝ, F 2 x = sampleMean x)
    (hcond2 : SatisfiesCondensationAt F 2) (n : ℕ) [NeZero n] (x : Fin n → ℝ) :
    F n x = sampleMean x := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos n)) with rfl | hn_gt1
  · have hx : x = fun _ : Fin 1 ↦ x 0 * 1 := by ext i; fin_cases i; simp
    conv_lhs => rw [hx]
    rw [hhom 1 (fun _ ↦ 1) (x 0), hunit 1, mul_one, sampleMean_apply, Fin.sum_univ_one,
      Fintype.card_fin]
    norm_num
  · let k : ℕ := Nat.log 2 n
    let m : ℕ := 2 ^ k
    have hm_le : m ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 * m := by
      simpa [m, pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have hpow := condensationAt_pow_two_of_condensationAt_two F hhom hsym hunit h2 hcond2 k
    rcases eq_or_lt_of_le hm_le with hmn_eq | hmn_lt
    · have htr : ∀ (n' : ℕ) [NeZero n'], m = n' → ∀ x' : Fin n' → ℝ, F n' x' = sampleMean x' := by
        rintro n' _ rfl x'; exact hpow.1 x'
      exact htr n hmn_eq x
    · let j : ℕ := n - m
      have hm_ge1 : 1 ≤ m := Nat.one_le_pow k 2 (by omega)
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      let σFun : Fin n → Fin n := fun i ↦
        if _ : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ j then ⟨(i : ℕ) - 1 + m, by omega⟩
        else if _ : m ≤ (i : ℕ) then ⟨(i : ℕ) - m + 1, by omega⟩
        else i
      have hσ_inv : Function.Involutive σFun := by
        intro i; dsimp only [σFun]
        by_cases h1 : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ j
        · rw [dite_eq_left h1]
          have hnot1 : ¬ (1 ≤ (i : ℕ) - 1 + m ∧ (i : ℕ) - 1 + m ≤ j) := by omega
          have h2' : m ≤ (i : ℕ) - 1 + m := by omega
          rw [dite_eq_right hnot1, dite_eq_left h2']
          exact Fin.ext (by dsimp only; omega)
        · rw [dite_eq_right h1]
          by_cases h2' : m ≤ (i : ℕ)
          · rw [dite_eq_left h2']
            have h1' : 1 ≤ (i : ℕ) - m + 1 ∧ (i : ℕ) - m + 1 ≤ j := by omega
            rw [dite_eq_left h1']
            exact Fin.ext (by dsimp only; omega)
          · rw [dite_eq_right h2', dite_eq_right h1, dite_eq_right h2']
      let σ : Equiv.Perm (Fin n) := hσ_inv.toPerm
      let ePref : Fin n → ℝ := fun i ↦ if (i : ℕ) < m then 1 else 0
      have h_all : ∀ z : Fin n → ℝ, F n z = ((∑ l : Fin n, z l) / (m : ℝ)) * F n ePref := by
        intro z
        let cz : ℝ := sampleMean (fun l : Fin m ↦ z (Fin.castLE hmn_lt.le l))
        have hcz_mul : (m : ℝ) * cz = ∑ l : Fin m, z (Fin.castLE hmn_lt.le l) := by
          change (m : ℝ) * sampleMean _ = _
          rw [sampleMean_apply, Fintype.card_fin, mul_div_cancel₀ _ hm0]
        let yz : Fin n → ℝ :=
          fun i ↦ if (i : ℕ) = 0 then (m : ℝ) * cz else if (i : ℕ) < m then 0 else z i
        have hyz_pref : sampleMean (fun l : Fin m ↦ yz (Fin.castLE hmn_lt.le l)) = cz := by
          rw [sampleMean_apply, Fintype.card_fin]
          have hsum_yz : ∑ l : Fin m, yz (Fin.castLE hmn_lt.le l) = (m : ℝ) * cz := by
            rw [← Finset.add_sum_erase Finset.univ
              (fun l : Fin m ↦ yz (Fin.castLE hmn_lt.le l)) (Finset.mem_univ ⟨0, hm_ge1⟩)]
            have hy0 : yz (Fin.castLE hmn_lt.le ⟨0, hm_ge1⟩) = (m : ℝ) * cz := rfl
            have hrest :
                ∑ l ∈ Finset.univ.erase ⟨0, hm_ge1⟩, yz (Fin.castLE hmn_lt.le l) = 0 := by
              refine Finset.sum_eq_zero fun l hl ↦ ?_
              have hlval : (l : ℕ) ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hl (Fin.ext h)
              dsimp [yz]; rw [ite_eq_right hlval, ite_eq_left l.isLt]
            rw [hy0, hrest, add_zero]
          rw [hsum_yz, mul_div_cancel_left₀ _ hm0]
        have hFz_eq_yz : F n z = F n yz := by
          have h1 := hpow.2 hmn_lt z
          have h2' := hpow.2 hmn_lt yz
          rw [hpow.1] at h1 h2'
          rw [hyz_pref] at h2'
          have hsame :
              (fun i : Fin n ↦ if (i : ℕ) < m then cz else z i) =
              fun i : Fin n ↦ if (i : ℕ) < m then cz else yz i := by
            ext i; by_cases hi : (i : ℕ) < m
            · simp [hi]
            · have hne0 : (i : ℕ) ≠ 0 := by omega
              dsimp [yz]; rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hne0, ite_eq_right hi]
          rw [h1, hsame, ← h2']
        have hyzs_tail : ∀ i : Fin n, m ≤ (i : ℕ) → (yz ∘ σ) i = 0 := by
          intro i hi
          have hσval : σ i = ⟨(i : ℕ) - m + 1, by omega⟩ := by
            change σFun i = _; dsimp only [σFun]
            rw [dite_eq_right (by omega), dite_eq_left hi]
          simp only [Function.comp_apply, hσval, yz]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        have hsum_yz_eq : ∑ i : Fin n, yz i = ∑ i : Fin n, z i := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun i : Fin n ↦ (i : ℕ) < m) yz,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun i : Fin n ↦ (i : ℕ) < m) z]
          have hleft_y :
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), yz i = (m : ℝ) * cz := by
            have h0mem : (⟨0, by omega⟩ : Fin n) ∈
                Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_ge1⟩
            rw [← Finset.add_sum_erase _ yz h0mem]
            have hy0 : yz ⟨0, by omega⟩ = (m : ℝ) * cz := rfl
            have hzero :
                ∑ i ∈ (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)).erase ⟨0, by omega⟩,
                  yz i = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              have hival : (i : ℕ) ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
              have hilt : (i : ℕ) < m := (Finset.mem_filter.mp (Finset.erase_subset _ _ hi)).2
              dsimp [yz]; rw [ite_eq_right hival, ite_eq_left hilt]
            rw [hy0, hzero, add_zero]
          have hleft_z :
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), z i = (m : ℝ) * cz := by
            rw [hcz_mul, sum_prefix_eq hmn_lt.le z]
          have hright_eq :
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < m), yz i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < m), z i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hnlt : ¬ (i : ℕ) < m := (Finset.mem_filter.mp hi).2
            dsimp [yz]; rw [ite_eq_right (by omega), ite_eq_right hnlt]
          rw [hleft_y, hleft_z, hright_eq]
        have hyzs_pref :
            sampleMean (fun l : Fin m ↦ (yz ∘ σ) (Fin.castLE hmn_lt.le l)) =
              (∑ i : Fin n, z i) / (m : ℝ) := by
          rw [sampleMean_apply, Fintype.card_fin]
          congr 1
          have htail0 :
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < m), (yz ∘ σ) i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ hyzs_tail i (le_of_not_gt (Finset.mem_filter.mp hi).2)
          rw [← sum_prefix_eq hmn_lt.le (yz ∘ σ),
            ← add_zero (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), (yz ∘ σ) i),
            ← htail0,
            Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun i : Fin n ↦ (i : ℕ) < m) (yz ∘ σ)]
          simp only [Function.comp_apply]
          rw [Equiv.sum_comp σ yz, hsum_yz_eq]
        have hcond_z := hpow.2 hmn_lt (yz ∘ σ)
        rw [hpow.1, hyzs_pref] at hcond_z
        have hvec_z :
            (fun i : Fin n ↦
              if (i : ℕ) < m then (∑ l : Fin n, z l) / (m : ℝ) else (yz ∘ σ) i) =
            fun i : Fin n ↦ ((∑ l : Fin n, z l) / (m : ℝ)) * ePref i := by
          ext i; by_cases hi : (i : ℕ) < m
          · simp [ePref, hi]
          · simp only [ePref, hi, ↓reduceIte, mul_zero]; exact hyzs_tail i (le_of_not_gt hi)
        rw [hFz_eq_yz, (hsym n yz σ).symm, hcond_z, hvec_z, hhom n ePref]
      have h1_eval := h_all (fun _ ↦ 1)
      rw [hunit n] at h1_eval
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        at h1_eval
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have hePref_val : F n ePref = (m : ℝ) / (n : ℝ) := by
        field_simp at h1_eval ⊢; linarith
      rw [h_all x, hePref_val, sampleMean_apply, Fintype.card_fin]
      field_simp

/-- Remark (strengthening Proposition 2.3): condensation is only needed at `m = 2`. -/
theorem eq_sampleMean_of_condensationAt_two
    (F : (n : ℕ) → [NeZero n] → (Fin n → ℝ) → ℝ)
    (hhom : ∀ n [NeZero n], SatisfiesHomogeneity (F n))
    (hsym : ∀ n [NeZero n], SatisfiesSymmetry (F n))
    (htrans : ∀ n [NeZero n], SatisfiesTranslationInvariance (F n))
    (hcond2 : SatisfiesCondensationAt F 2) (n : ℕ) [NeZero n] (x : Fin n → ℝ) :
    F n x = sampleMean x :=
  eq_sampleMean_of_unit_of_two_of_condensationAt_two F hhom hsym
    (fun k _ ↦ (htrans k).apply_const_one (hhom k))
    (fun y ↦ (fin_two_eq_sampleMean_and_median (hhom 2) (hsym 2) (htrans 2) y).1)
    hcond2 n x

/-- Remark (replacing M-3 by unit normalization): translation invariance M-3 can be replaced by
`F n (fun _ ↦ 1) = 1` for all `n ≥ 1` together with `F 2 = sampleMean`. -/
theorem eq_sampleMean_of_unit_of_two_of_condensation
    (F : (n : ℕ) → [NeZero n] → (Fin n → ℝ) → ℝ)
    (hhom : ∀ n [NeZero n], SatisfiesHomogeneity (F n))
    (hsym : ∀ n [NeZero n], SatisfiesSymmetry (F n))
    (hunit : ∀ n [NeZero n], F n (fun _ ↦ 1) = 1)
    (h2 : ∀ x : Fin 2 → ℝ, F 2 x = sampleMean x)
    (hcond : SatisfiesCondensation F) (n : ℕ) [NeZero n] (x : Fin n → ℝ) :
    F n x = sampleMean x :=
  eq_sampleMean_of_unit_of_two_of_condensationAt_two F hhom hsym hunit h2 (hcond 2) n x

end Propositions

section StrongLaw

/-- Forward Strong Law of Large Numbers (abstract probability space): for i.i.d. integrable
real-valued random variables `X`, the sample means converge almost surely to `∫ X 0 dP`. -/
theorem strong_law_forward {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) P)
    (hindep : iIndepFun X P) (hident : ∀ n : ℕ, IdentDistrib (X n) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop
      (𝓝 (∫ ω, X 0 ω ∂P)) :=
  strong_law_ae_real X hint (fun _ _ hij ↦ hindep.indepFun hij) hident

/-- Forward Strong Law of Large Numbers on the canonical countably infinite product space
`Measure.infinitePi (fun _ : ℕ ↦ Q)`. -/
theorem strong_law_forward_infinitePi {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] {f : α → ℝ} (hint : Integrable f Q) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (x i)) / n) atTop (𝓝 (∫ y, f y ∂Q)) := by
  filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi Q hint] with x hx
  simpa only [smul_eq_mul, ← div_eq_inv_mul] using hx

private lemma hasFiniteIntegral_of_tsum_meas_ge_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P)
    (htsum : (∑' n : ℕ, P {ω : Ω | (n + 1 : ℝ) ≤ |f ω|}) ≠ ∞) :
    HasFiniteIntegral f P := by
  change ∫⁻ ω, ‖f ω‖ₑ ∂P < ⊤
  have hlayer := MeasureTheory.lintegral_eq_lintegral_meas_le P
    (Eventually.of_forall fun ω ↦ abs_nonneg (f ω)) (continuous_abs.measurable.comp_aemeasurable hf)
  have hiUnion : (⋃ n : ℕ, Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ)) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    refine ⟨fun ⟨n, hn1, _⟩ ↦ lt_of_le_of_lt (Nat.cast_nonneg n) hn1, fun ht ↦ ?_⟩
    have hm0_pos : 1 ≤ ⌈t⌉₊ := Nat.ceil_pos.mpr ht
    refine ⟨⌈t⌉₊ - 1, ?_, ?_⟩
    · by_contra! hle; have hceil : ⌈t⌉₊ ≤ ⌈t⌉₊ - 1 := Nat.ceil_le.mpr hle; omega
    · rw [show ((⌈t⌉₊ - 1 + 1 : ℕ) : ℝ) = (⌈t⌉₊ : ℝ) by congr 1; omega]; exact Nat.le_ceil t
  have hdisj : Pairwise fun i j : ℕ ↦
      Disjoint (Set.Ioc (i : ℝ) ((i + 1 : ℕ) : ℝ)) (Set.Ioc (j : ℝ) ((j + 1 : ℕ) : ℝ)) := by
    intro i j hij; rw [Set.disjoint_left]; intro t hti htj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hlt; linarith [hti.2, htj.1]
    · have hle : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hlt; linarith [hti.1, htj.2]
  have hl_eq : ∫⁻ ω, ‖f ω‖ₑ ∂P =
      ∑' n : ℕ, ∫⁻ t in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), P {ω | t ≤ |f ω|} := by
    simp_rw [Real.eNorm_eq_ofReal_abs]
    rw [hlayer, ← hiUnion, lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj]
  let g : ℕ → ℝ≥0∞ := fun n ↦ if n = 0 then 1 else P {ω | (n : ℝ) ≤ |f ω|}
  have hterm_le : ∀ n : ℕ,
      ∫⁻ t in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), P {ω | t ≤ |f ω|} ≤ g n := by
    intro n
    have hvol : volume (Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ)) = 1 := by
      rw [Real.volume_Ioc, show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring,
        ENNReal.ofReal_one]
    cases n with
    | zero =>
      dsimp only [g]; simp only [↓reduceIte]
      calc ∫⁻ t in Set.Ioc ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ), P {ω | t ≤ |f ω|}
          ≤ ∫⁻ _ in Set.Ioc ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ), (1 : ℝ≥0∞) :=
            setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun _ _ ↦ prob_le_one)
        _ = 1 := by rw [setLIntegral_const, hvol, mul_one]
    | succ k =>
      dsimp only [g]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      calc ∫⁻ t in Set.Ioc ((k + 1 : ℕ) : ℝ) ((k + 1 + 1 : ℕ) : ℝ), P {ω | t ≤ |f ω|}
          ≤ ∫⁻ _ in Set.Ioc ((k + 1 : ℕ) : ℝ) ((k + 1 + 1 : ℕ) : ℝ),
              P {ω | ((k + 1 : ℕ) : ℝ) ≤ |f ω|} :=
            setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun t ht ↦
              measure_mono fun ω hω ↦ ht.1.le.trans hω)
        _ = P {ω | ((k + 1 : ℕ) : ℝ) ≤ |f ω|} := by rw [setLIntegral_const, hvol, mul_one]
  have htsum_bound : ∑' n : ℕ, g n < ⊤ := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    have hg_succ : (fun n : ℕ ↦ g (n + 1)) = fun n : ℕ ↦ P {ω | (n + 1 : ℝ) ≤ |f ω|} := by
      ext n; simp [g]
    rw [show g 0 = 1 from rfl, hg_succ]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, lt_top_iff_ne_top.mpr htsum⟩
  calc ∫⁻ ω, ‖f ω‖ₑ ∂P
      = ∑' n : ℕ, ∫⁻ t in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), P {ω | t ≤ |f ω|} := hl_eq
    _ ≤ ∑' n : ℕ, g n := tsum_le_tsum hterm_le
    _ < ⊤ := htsum_bound

/-- Converse Strong Law of Large Numbers (Pollard): if `X` is a sequence of i.i.d.
real-valued random variables whose sample means `(∑ i < n, X i) / n` converge almost surely to
a finite constant `m`, then `X 0` is integrable and `∫ ω, X 0 ω ∂P = m`. -/
theorem strong_law_converse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hmeas0 : AEMeasurable (X 0) P)
    (hindep : iIndepFun X P) (hident : ∀ n : ℕ, IdentDistrib (X n) (X 0) P P)
    {m : ℝ}
    (hm : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop (𝓝 m)) :
    Integrable (X 0) P ∧ ∫ ω, X 0 ω ∂P = m := by
  have hP : IsProbabilityMeasure P := hindep.iIndep.isProbabilityMeasure
  have hmeas : ∀ n : ℕ, AEMeasurable (X n) P := fun n ↦ (hident n).aemeasurable_fst
  let Y : ℕ → Ω → ℝ := fun n ↦ (hmeas n).mk (X n)
  have hYm : ∀ n : ℕ, Measurable (Y n) := fun n ↦ (hmeas n).measurable_mk
  have hXY : ∀ n : ℕ, X n =ᵐ[P] Y n := fun n ↦ (hmeas n).ae_eq_mk
  have hY_indep : iIndepFun Y P := hindep.congr hXY
  have hY_ident : ∀ n : ℕ, IdentDistrib (Y n) (X 0) P P :=
    fun n ↦ (hmeas n).identDistrib_mk.symm.trans (hident n)
  let s : ℕ → Set Ω := fun n ↦ {ω : Ω | (n + 1 : ℝ) ≤ |Y n ω|}
  have hsm : ∀ n : ℕ, MeasurableSet (s n) :=
    fun n ↦ measurableSet_Ici.preimage (continuous_abs.measurable.comp (hYm n))
  have hYs : iIndepSet s P := by
    rw [iIndepSet_iff_meas_biInter hsm]
    intro t
    exact hY_indep.meas_biInter fun i _ ↦
      ⟨{r : ℝ | (i + 1 : ℝ) ≤ |r|}, measurableSet_Ici.preimage continuous_abs.measurable, rfl⟩
  have hY_div_zero :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Y n ω / (n + 1 : ℝ)) atTop (𝓝 0) := by
    filter_upwards [hm, ae_all_iff.mpr hXY] with ω hω hωXY
    have hshift :
        Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (n + 1), X i ω) / ((n + 1 : ℕ) : ℝ))
          atTop (𝓝 m) :=
      hω.comp (tendsto_add_atTop_nat 1)
    have hsub := hshift.sub ((tendsto_natCast_div_add_atTop (1 : ℝ)).mul hω)
    rw [one_mul, sub_self] at hsub
    refine hsub.congr fun n ↦ ?_
    rw [← hωXY n]
    cases n with
    | zero => simp
    | succ k =>
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hk2 : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
      rw [Finset.sum_range_succ]; push_cast; field_simp; ring
  have hnot_limsup : ∀ᵐ ω ∂P, ω ∉ limsup s atTop := by
    filter_upwards [hY_div_zero] with ω hω
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently]
    have hlt1 : ∀ᶠ n : ℕ in atTop, |Y n ω / (n + 1 : ℝ)| < 1 := by
      filter_upwards [hω.eventually (Metric.ball_mem_nhds 0 one_pos)] with n hn
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hn
    filter_upwards [hlt1] with n hn
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [abs_div, abs_of_pos hn_pos, div_lt_one hn_pos] at hn
    exact not_le_of_gt hn
  have htsum_ne_top : (∑' n : ℕ, P (s n)) ≠ ∞ := fun htop ↦
    zero_ne_one ((measure_eq_zero_iff_ae_notMem.mpr hnot_limsup).symm.trans
      (ProbabilityTheory.measure_limsup_eq_one hsm hYs htop))
  have htsum_X0 : (∑' n : ℕ, P {ω : Ω | (n + 1 : ℝ) ≤ |X 0 ω|}) ≠ ∞ := by
    have hcongr : ∀ n : ℕ, P (s n) = P {ω : Ω | (n + 1 : ℝ) ≤ |X 0 ω|} :=
      fun n ↦ (hY_ident n).measure_mem_eq (measurableSet_Ici.preimage continuous_abs.measurable)
    simpa only [hcongr] using htsum_ne_top
  have hint : Integrable (X 0) P :=
    ⟨hmeas0.aestronglyMeasurable, hasFiniteIntegral_of_tsum_meas_ge_ne_top hmeas0 htsum_X0⟩
  obtain ⟨ω, hω1, hω2⟩ := ((strong_law_forward X hint hindep hident).and hm).exists
  exact ⟨hint, tendsto_nhds_unique hω1 hω2⟩

/-- Existential form of the converse Strong Law of Large Numbers: if the sample means of an
i.i.d. sequence `X` converge almost surely to some finite constant, then `X 0` is integrable
and the limit equals `∫ ω, X 0 ω ∂P`. -/
theorem strong_law_converse_exists {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hmeas0 : AEMeasurable (X 0) P)
    (hindep : iIndepFun X P) (hident : ∀ n : ℕ, IdentDistrib (X n) (X 0) P P)
    (hconv : ∃ m : ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop (𝓝 m)) :
    Integrable (X 0) P ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop
        (𝓝 (∫ ω, X 0 ω ∂P)) := by
  obtain ⟨m, hm⟩ := hconv
  obtain ⟨hint, heq⟩ := strong_law_converse X hmeas0 hindep hident hm
  exact ⟨hint, by simpa [heq] using hm⟩

/-- Converse Strong Law of Large Numbers on the canonical countably infinite product space
`Measure.infinitePi (fun _ : ℕ ↦ Q)`: if the path averages of `f` converge `Q^{⊗ℕ}`-a.e. to
`m`, then `f` is `Q`-integrable and `∫ y, f y ∂Q = m`. -/
theorem strong_law_converse_infinitePi {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] {f : α → ℝ} (hf : AEMeasurable f Q) {m : ℝ}
    (hm : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (x i)) / n) atTop (𝓝 m)) :
    Integrable f Q ∧ ∫ y, f y ∂Q = m := by
  set P : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ Q
  have heval : ∀ i : ℕ, MeasurePreserving (fun x : ℕ → α ↦ x i) P Q := fun i ↦
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i
  have hf_meas : ∀ i : ℕ, AEMeasurable f (P.map fun x : ℕ → α ↦ x i) := fun i ↦ by
    rw [(heval i).map_eq]; exact hf
  have hindep : iIndepFun (fun i (x : ℕ → α) ↦ f (x i)) P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).comp₀ (fun _ ↦ f)
      (fun i ↦ (measurable_pi_apply i).aemeasurable) hf_meas
  have hident : ∀ i : ℕ,
      IdentDistrib (fun x : ℕ → α ↦ f (x i)) (fun x : ℕ → α ↦ f (x 0)) P P :=
    fun i ↦ (Q.identDistrib_eval_infinitePi i 0).comp_of_aemeasurable (hf_meas i)
  have hmeas0 : AEMeasurable (fun x : ℕ → α ↦ f (x 0)) P :=
    (hf_meas 0).comp_aemeasurable (measurable_pi_apply 0).aemeasurable
  have hconv := strong_law_converse (P := P) (fun i x ↦ f (x i)) hmeas0 hindep hident hm
  have hint : Integrable f Q := ((heval 0).integrable_comp hf.aestronglyMeasurable).mp hconv.1
  have hint_eq : ∫ x, f (x 0) ∂P = ∫ y, f y ∂Q := by
    rw [← (heval 0).map_eq, integral_map (measurable_pi_apply 0).aemeasurable
      (by rw [(heval 0).map_eq]; exact hf.aestronglyMeasurable)]
  exact ⟨hint, hint_eq.symm.trans hconv.2⟩

end StrongLaw

end Papers.arxiv_1210_3908
