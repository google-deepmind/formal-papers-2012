module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Fagnani, Sophie M. Fosson, Chiara
   Ravazzi, "A distributed classification/estimation algorithm for sensor networks",
   arXiv:1206.3793 (v1), https://arxiv.org/abs/1206.3793. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1206_3793.ProfileLikelihood
public import Papers.arxiv_1206_3793.GaussianMixtureProb
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.StrongLaw

/-!
# Concentration of Local Maxima, ML Consistency, and Asymptotic Classification Error

Formalizes Section 4.3 and Appendix B (Theorem 4.2, Corollary 4.3, Proposition 4.4, and the three
parameter limits of `q(p, α, β)`) of Fagnani, Fosson, and Ravazzi (`arXiv:1206.3793v1`), proved
under standard Lean axioms.

## Formalization notes

* In Appendix B (proof of Theorem 4.2), `\mathcal{B}_2` and `\mathcal{B}_3` omit `i ≠ j` (with
  `i = j`, `|y_i - y_j| = 0 < N⁻⁴` has probability `1`), `\mathcal{B}_3` uses `(2δ, 2δ + N⁻⁴)`
  rather than `||y_i - y_j| - 2δ| ≤ N⁻⁴`, and the remainder deviation event reverses `> ε/2` to
  `≤ ε/2`.
* In the Appendix B proof of Proposition 4.4, conditioning on `ω_i⋆` treats `θ̂_N` as independent
  of `y_i` at finite `N`; we prove the exact limit rigorously via an `η`-neighborhood sandwich
  around `θ⋆`. In the displayed limit after Proposition 4.4 in Section 4.3,
  `\lim_{β/α → 1⁺} q(p, α, β)` is written as `1`, whereas for `0 < p ≤ 1 / 2` the true limit is
  `p`.
-/

public section

namespace Papers.arxiv_1206_3793

open Finset Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Measurable Global ML Selector -/

private noncomputable def bitScale {V : Type*} (α β : ℝ) (e : V → Fin 2) (j : V) : ℝ :=
  if e j = 0 then α else β
private lemma bitScale_mem {V : Type*} (α β : ℝ) (e : V → Fin 2) (j : V) :
    bitScale α β e j = α ∨ bitScale α β e j = β := by dsimp [bitScale]; split_ifs <;> simp
private noncomputable def mlScore {V : Type*} [Fintype V] [DecidableEq V] (α β p : ℝ)
    (y : V → ℝ) (k : Fin (Fintype.card (V → Fin 2))) : ℝ :=
  scaledLogLikelihood y α β p (thetaHat y (bitScale α β ((Fintype.equivFin (V → Fin 2)).symm k)))
    (bitScale α β ((Fintype.equivFin (V → Fin 2)).symm k))
private lemma mlPred_exists {V : Type*} [Fintype V] [DecidableEq V] (α β p : ℝ) (y : V → ℝ) :
    ∃ n : ℕ, ∃ h : n < Fintype.card (V → Fin 2), mlScore α β p y ⟨n, h⟩ =
      Finset.univ.sup' Finset.univ_nonempty (mlScore α β p y) :=
  let ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (mlScore α β p y)
  ⟨k.1, k.2, hk.symm⟩
private noncomputable def mlNatIdx {V : Type*} [Fintype V] [DecidableEq V] (α β p : ℝ)
    (y : V → ℝ) : ℕ := @Nat.find _ (Classical.decPred _) (mlPred_exists α β p y)

/-- Measurable global ML/MAP estimator `θ̂_ML(y)` choosing the first maximizing branch. -/
noncomputable def mlTheta {V : Type*} [Fintype V] (α β p : ℝ) (y : V → ℝ) : ℝ :=
  let : DecidableEq V := Classical.decEq V; thetaHat y (bitScale α β ((Fintype.equivFin
    (V → Fin 2)).symm ⟨mlNatIdx α β p y, by classical exact
      (@Nat.find_spec _ (Classical.decPred _) (mlPred_exists α β p y)).1⟩))

/-- Measurable global ML/MAP scale-classification estimator `ω̂_ML(y) = ω̂(θ̂_ML(y))`. -/
noncomputable def mlOmega {V : Type*} [Fintype V] (α β p : ℝ) (y : V → ℝ) : V → ℝ :=
  omegaHat y α β (thresholdDelta α β p) (mlTheta α β p y)
theorem mlOmega_def {V : Type*} [Fintype V] (α β p : ℝ) (y : V → ℝ) :
    mlOmega α β p y = omegaHat y α β (thresholdDelta α β p) (mlTheta α β p y) := by rfl
@[simp] theorem mlOmega_apply {V : Type*} [Fintype V] (α β p : ℝ) (y : V → ℝ)
    (i : V) : mlOmega α β p y i =
      if |y i - mlTheta α β p y| < thresholdDelta α β p then α else β := by
  rw [mlOmega_def, omegaHat_apply]
theorem measurable_mlTheta {V : Type*} [Fintype V] (α β p : ℝ) :
    Measurable (mlTheta α β p : (V → ℝ) → ℝ) := by
  let : DecidableEq V := Classical.decEq V; let enum := (Fintype.equivFin (V → Fin 2)).symm
  have hjoint : Measurable fun q : (V → ℝ) × (V → ℝ) ↦ thetaHat q.1 q.2 := by
    simp_rw [thetaHat_def]; fun_prop
  have hscore (k : Fin (Fintype.card (V → Fin 2))) : Measurable (mlScore α β p · k) := by
    have hθ := hjoint.comp (measurable_id.prodMk (measurable_const (a := bitScale α β (enum k))))
    simp only [mlScore, scaledLogLikelihood_def, jointDensity_def, gaussianDensityAt_def,
      gaussianPDFReal_def]
    exact measurable_const.mul (Real.measurable_log.comp (Finset.measurable_prod _ fun j _ ↦ by
      fun_prop))
  let ωNat (n : ℕ) : V → ℝ :=
    if h : n < Fintype.card (V → Fin 2) then bitScale α β (enum ⟨n, h⟩) else fun _ ↦ α
  rw [show (mlTheta α β p : (V → ℝ) → ℝ) = fun z ↦ thetaHat z (ωNat (mlNatIdx α β p z)) from
    funext fun z ↦ by
      change thetaHat z (bitScale α β (enum ⟨mlNatIdx α β p z, _⟩)) = _; dsimp only [ωNat]
      split_ifs with h <;> [rfl; exact absurd (by classical exact
        (@Nat.find_spec _ (Classical.decPred _) (mlPred_exists α β p z)).1) h]]
  refine hjoint.comp (measurable_id.prodMk ((measurable_of_countable ωNat).comp
    (@measurable_find (V → ℝ) _ _ (fun _ ↦ Classical.decPred _) (mlPred_exists α β p) fun n ↦ by
      by_cases hn : n < Fintype.card (V → Fin 2)
      · refine (measurableSet_eq_fun (hscore ⟨n, hn⟩) ?_).congr <| by
          ext z; simp only [Set.mem_ofPred_eq]; exact ⟨fun h ↦ ⟨hn, h⟩, fun ⟨_, h⟩ ↦ h⟩
        convert Finset.measurable_sup' Finset.univ_nonempty (f := fun k z ↦ mlScore α β p z k)
          fun k _ ↦ hscore k using 1; ext z; simp
      · exact MeasurableSet.empty.congr <| Set.ext fun _ ↦ ⟨False.elim, fun ⟨h, _⟩ ↦ hn h⟩)))
theorem measurable_mlOmega {V : Type*} [Fintype V] (α β p : ℝ) :
    Measurable (mlOmega α β p : (V → ℝ) → V → ℝ) := measurable_pi_iff.mpr fun i ↦ by
  simp_rw [mlOmega_apply]; exact Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp
    ((measurable_pi_apply i).sub (measurable_mlTheta α β p))) measurable_const)
    measurable_const measurable_const
theorem isMaxOn_profileLogLikelihood_mlTheta {V : Type*} [Fintype V] [Nonempty V] (y : V → ℝ)
    {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) :
    IsMaxOn (profileLogLikelihood y α β p) Set.univ (mlTheta α β p y) := by
  classical let : DecidableEq V := Classical.decEq V; intro θ _
  change profileLogLikelihood y α β p θ ≤ profileLogLikelihood y α β p (mlTheta α β p y)
  rw [profileLogLikelihood_eq_sup y hα hαβ hp0 hp1 hp_thresh θ]
  refine Finset.sup'_le _ _ fun e _ ↦ ?_; let ke := Fintype.equivFin (V → Fin 2) e
  exact (show scaledLogLikelihood y α β p θ (bitScale α β e) ≤ mlScore α β p y ke by
    dsimp [mlScore]; rw [(Fintype.equivFin (V → Fin 2)).symm_apply_apply e]
    exact thetaHat_isMaxOn y hα hαβ hp0 hp1 (bitScale_mem α β e) θ).trans
    (((@Nat.find_spec _ (Classical.decPred _) (mlPred_exists α β p y)).2.symm ▸
      Finset.le_sup' (mlScore α β p y) (Finset.mem_univ ke)).trans (profileLogLikelihood_def y α β
        p _ ▸ omegaHat_isMaxOn y hα hαβ hp0 hp1 hp_thresh _ (bitScale_mem α β _)))
theorem mlTheta_mem_mlLocalMaxSet {V : Type*} [Fintype V] [Nonempty V] (y : V → ℝ) {α β p : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) : mlTheta α β p y ∈ mlLocalMaxSet y α β p :=
  (mlLocalMaxSet_def y α β p).symm ▸ (isMaxOn_profileLogLikelihood_mlTheta y hα hαβ hp0 hp1
    hp_thresh).isLocalMax Filter.univ_mem

/-- Finite-network global ML/MAP parameter estimator `θ̂_ML` on `Fin N → ℝ`. -/
noncomputable def mlThetaN (N : ℕ) (α β p : ℝ) (y : Fin N → ℝ) : ℝ := mlTheta α β p y
theorem mlThetaN_def (N : ℕ) (α β p : ℝ) : mlThetaN N α β p = mlTheta α β p := by rfl
@[simp] theorem mlThetaN_apply (N : ℕ) (α β p : ℝ) (y : Fin N → ℝ) :
    mlThetaN N α β p y = mlTheta α β p y := by rfl
/-- Finite-network global ML/MAP scale-classification estimator `ω̂_ML` on `Fin N → ℝ`. -/
noncomputable def mlOmegaN (N : ℕ) (α β p : ℝ) (y : Fin N → ℝ) : Fin N → ℝ :=
  omegaHat y α β (thresholdDelta α β p) (mlThetaN N α β p y)
theorem mlOmegaN_def (N : ℕ) (α β p : ℝ) (y : Fin N → ℝ) :
    mlOmegaN N α β p y = omegaHat y α β (thresholdDelta α β p) (mlThetaN N α β p y) := by rfl
@[simp] theorem mlOmegaN_apply (N : ℕ) (α β p : ℝ) (y : Fin N → ℝ) (i : Fin N) :
    mlOmegaN N α β p y i =
      if |y i - mlThetaN N α β p y| < thresholdDelta α β p then α else β := by
  rw [mlOmegaN_def, omegaHat_apply]
theorem measurable_mlThetaN (N : ℕ) (α β p : ℝ) : Measurable (mlThetaN N α β p) :=
  measurable_mlTheta α β p
theorem measurable_mlOmegaN (N : ℕ) (α β p : ℝ) : Measurable (mlOmegaN N α β p) :=
  measurable_mlOmega α β p
theorem isMaxOn_profileLogLikelihood_mlThetaN (N : ℕ) [NeZero N] (y : Fin N → ℝ) {α β p : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α))
    : IsMaxOn (profileLogLikelihood y α β p) Set.univ (mlThetaN N α β p y) :=
  isMaxOn_profileLogLikelihood_mlTheta y hα hαβ hp0 hp1 hp_thresh
theorem mlThetaN_mem_mlLocalMaxSet (N : ℕ) [NeZero N] (y : Fin N → ℝ) {α β p : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) :
    mlThetaN N α β p y ∈ mlLocalMaxSet y α β p :=
  mlTheta_mem_mlLocalMaxSet y hα hαβ hp0 hp1 hp_thresh

/-! ### 2. Bad Events `B₁, B₂, B₃`, Polynomial Mesh Reduction, and `O(N⁻²)` Tail Bound -/

/-- Outlier event `B₁ = {∃ i < N, |y_i - θ⋆| > N}`. -/
def badEvent1 (N : ℕ) (θStar : ℝ) : Set (ℕ → ℝ) := {ω | ∃ i : Fin N, (N : ℝ) < |ω i.1 - θStar|}
theorem badEvent1_def (N : ℕ) (θStar : ℝ) :
    badEvent1 N θStar = {ω | ∃ i : Fin N, (N : ℝ) < |ω i.1 - θStar|} := by rfl
@[simp] theorem mem_badEvent1_iff (N : ℕ) (θStar : ℝ) (ω : ℕ → ℝ) :
    ω ∈ badEvent1 N θStar ↔ ∃ i : Fin N, (N : ℝ) < |ω i.1 - θStar| := by rfl
/-- Near-collision event `B₂ = {∃ i ≠ j, |y_i - y_j| ≤ N⁻⁴}`. -/
def badEvent2 (N : ℕ) : Set (ℕ → ℝ) :=
  {ω | ∃ i j : Fin N, i ≠ j ∧ |ω i.1 - ω j.1| ≤ (N : ℝ)⁻¹ ^ 4}
theorem badEvent2_def (N : ℕ) : badEvent2 N =
    {ω | ∃ i j : Fin N, i ≠ j ∧ |ω i.1 - ω j.1| ≤ (N : ℝ)⁻¹ ^ 4} := by rfl
@[simp] theorem mem_badEvent2_iff (N : ℕ) (ω : ℕ → ℝ) :
    ω ∈ badEvent2 N ↔ ∃ i j : Fin N, i ≠ j ∧ |ω i.1 - ω j.1| ≤ (N : ℝ)⁻¹ ^ 4 := by rfl
/-- Near-`2δ`-spacing event `B₃ = {∃ i ≠ j, ||y_i - y_j| - 2δ| ≤ N⁻⁴}`. -/
def badEvent3 (N : ℕ) (δ : ℝ) : Set (ℕ → ℝ) :=
  {ω | ∃ i j : Fin N, i ≠ j ∧ |(|ω i.1 - ω j.1|) - 2 * δ| ≤ (N : ℝ)⁻¹ ^ 4}
theorem badEvent3_def (N : ℕ) (δ : ℝ) : badEvent3 N δ =
    {ω | ∃ i j : Fin N, i ≠ j ∧ |(|ω i.1 - ω j.1|) - 2 * δ| ≤ (N : ℝ)⁻¹ ^ 4} := by rfl
@[simp] theorem mem_badEvent3_iff (N : ℕ) (δ : ℝ) (ω : ℕ → ℝ) : ω ∈ badEvent3 N δ ↔
    ∃ i j : Fin N, i ≠ j ∧ |(|ω i.1 - ω j.1|) - 2 * δ| ≤ (N : ℝ)⁻¹ ^ 4 := by rfl
private lemma prob_badEvents_le {α β p θStar δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      (iidMixtureMeasure α β p θStar).real (badEvent1 N θStar) ≤ C / (N : ℝ) ^ 2 ∧
      (iidMixtureMeasure α β p θStar).real (badEvent2 N) ≤ C / (N : ℝ) ^ 2 ∧
      (iidMixtureMeasure α β p θStar).real (badEvent3 N δ) ≤ C / (N : ℝ) ^ 2 := by
  set μ := gaussianMixtureMeasure α β p θStar; set P := iidMixtureMeasure α β p θStar
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  have := isProbabilityMeasure_iidMixtureMeasure α β p θStar
  have hint4 : Integrable (fun y : ℝ ↦ (y - θStar) ^ 4) μ :=
    (gaussianMixtureMeasure_map_sub_const α β p θStar θStar ▸
      integrable_pow_gaussianMixtureMeasure α β p (θStar - θStar) 4).comp_measurable
      (measurable_id.sub measurable_const)
  set M₄ := ∫ y, (y - θStar) ^ 4 ∂μ; have hM₄_nn : 0 ≤ M₄ := integral_nonneg fun _ ↦ by positivity
  set K := (1 - p) * (α * √(2 * π))⁻¹ + p * (β * √(2 * π))⁻¹
  refine ⟨max (M₄ + 1) (4 * K), lt_max_of_lt_left (by linarith), fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; set r : ℝ := (N : ℝ)⁻¹ ^ 4
  let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun q ↦ q.1 ≠ q.2
  have hfinish (A : Set (ℕ → ℝ)) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
      (hcov : A = ⋃ q ∈ pairs, (fun ω : ℕ → ℝ ↦ (ω q.1.1, ω q.2.1)) ⁻¹' S)
      (hslice : ∀ x : ℝ, μ (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal (4 * K * r)) :
      P.real A ≤ max (M₄ + 1) (4 * K) / (N : ℝ) ^ 2 := by
    rw [hcov]; refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (g :=
      fun _ ↦ 4 * K * r) fun q hq ↦ ?_).trans ?_)
    · rw [Measure.real, ← Measure.map_apply ((measurable_pi_apply q.1.1).prodMk
          (measurable_pi_apply q.2.1)) hS, show P.map (fun ω : ℕ → ℝ ↦ (ω q.1.1, ω q.2.1)) =
          μ.prod μ from by dsimp only [P, μ]; rw [iidMixtureMeasure_def]; exact
          Measure.infinitePi_map_eval_prod (Fin.val_ne_of_ne (Finset.mem_filter.mp hq).2)]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (by
        rw [Measure.prod_apply hS]; exact (lintegral_mono hslice).trans (by simp))).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    · have hm : (pairs.card : ℝ) * (4 * K * r) ≤ (N : ℝ) ^ 2 * (4 * K * r) :=
        mul_le_mul_of_nonneg_right (((Nat.cast_le (α := ℝ)).mpr (Finset.card_filter_le
          Finset.univ (fun q : Fin N × Fin N ↦ q.1 ≠ q.2))).trans_eq
          (by simp [Fintype.card_prod, Fintype.card_fin, ← sq])) (by positivity)
      rw [show (N : ℝ) ^ 2 * (4 * K * r) = 4 * K / (N : ℝ) ^ 2 by dsimp [r]; field_simp] at hm
      simpa [nsmul_eq_mul] using hm.trans (div_le_div_of_nonneg_right (le_max_right _ _)
        (sq_nonneg _))
  have hIcc_2r (a : ℝ) : μ (Set.Icc (a - r) (a + r)) ≤ ENNReal.ofReal (2 * K * r) := by
    have hc {σ : ℝ} (hσ : 0 < σ) (y : ℝ) : gaussianDensityAt θStar σ y ≤ (σ * √(2 * π))⁻¹ :=
      (gaussianDensityAt_eq hσ).symm ▸ mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
    dsimp only [μ]; rw [gaussianMixtureMeasure_eq_withDensity hα hβ,
      withDensity_apply _ measurableSet_Icc]
    refine (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (gaussianMixturePDF_eq hp0 hp1 .. ▸
      add_le_add (mul_le_mul_of_nonneg_left (hc hα y) (sub_nonneg.mpr hp1))
        (mul_le_mul_of_nonneg_left (hc hβ y) hp0))).trans_eq ?_
    simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
      Real.volume_Icc]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [K]; ring
  refine ⟨?_, hfinish _ {q | |q.1 - q.2| ≤ r} (measurableSet_le (by fun_prop) measurable_const)
      (by ext ω; simp [badEvent2_def, pairs, r]) fun x ↦ (measure_mono fun y hy ↦ by
        have := abs_le.mp (show |x - y| ≤ r from hy); exact ⟨by linarith, by linarith⟩).trans
      ((hIcc_2r x).trans (ENNReal.ofReal_le_ofReal (by
        linarith [show 0 ≤ K * r by positivity]))),
    hfinish _ {q | |(|q.1 - q.2|) - 2 * δ| ≤ r}
      (measurableSet_le (by fun_prop) measurable_const) (by ext ω; simp [badEvent3_def, pairs, r])
      fun x ↦ (measure_mono (fun y hy ↦ by
        obtain ⟨h1, h2⟩ := abs_le.mp (show |(|x - y|) - 2 * δ| ≤ r from hy)
        rcases le_or_gt y x with hyx | hyx <;> [rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at h1 h2;
          rw [abs_of_neg (sub_neg.mpr hyx)] at h1 h2] <;>
          [exact Or.inl ⟨by linarith, by linarith⟩; exact Or.inr ⟨by linarith, by linarith⟩] :
          Prod.mk x ⁻¹' _ ⊆ Set.Icc (x - 2 * δ - r) (x - 2 * δ + r) ∪
            Set.Icc (x + 2 * δ - r) (x + 2 * δ + r))).trans ((measure_union_le _ _).trans
        ((add_le_add (hIcc_2r (x - 2 * δ)) (hIcc_2r (x + 2 * δ))).trans_eq (by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)))⟩
  have hm : MeasurableSet {y : ℝ | (N : ℝ) < |y - θStar|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [show badEvent1 N θStar = ⋃ i ∈ (Finset.univ : Finset (Fin N)),
    (fun ω : ℕ → ℝ ↦ ω i.1) ⁻¹' {y | (N : ℝ) < |y - θStar|} by ext ω; simp [badEvent1_def]]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (g :=
    fun _ ↦ M₄ / (N : ℝ) ^ 4) fun i _ ↦ ?_).trans ?_)
  · rw [Measure.real, ← Measure.map_apply (measurable_pi_apply i.1) hm,
      (hasLaw_eval_iidMixtureMeasure α β p θStar i.1).map_eq,
      ← Measure.real, le_div_iff₀ (pow_pos hN_pos 4)]
    have hle := integral_mono ((integrable_const _).indicator hm) hint4 fun y ↦ by
      by_cases hy : (N : ℝ) < |y - θStar|
      · rw [Set.indicator_of_mem hy]; exact (pow_le_pow_left₀ hN_pos.le hy.le 4).trans_eq
          (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
      · rw [Set.indicator_of_notMem hy]; positivity
    rwa [integral_indicator hm, setIntegral_const, smul_eq_mul] at hle
  · simpa [nsmul_eq_mul, show (N : ℝ) * (M₄ / (N : ℝ) ^ 4) = M₄ / (N : ℝ) ^ 3 by field_simp] using
      (div_le_div_of_nonneg_left hM₄_nn (pow_pos hN_pos 2) (by nlinarith [show (1 : ℝ) ≤ N from
        mod_cast hN])).trans (div_le_div_of_nonneg_right ((by linarith : M₄ ≤ M₄ + 1).trans
        (le_max_left _ _)) (by positivity))
private noncomputable def meshPoints (N : ℕ) (θStar δ : ℝ) : Finset ℝ :=
  (Finset.range (Nat.ceil ((N : ℝ) ^ 4 * (2 * N + 2 * δ)) + 1)).image
    fun k : ℕ ↦ θStar - N - δ + (k : ℝ) * (N : ℝ)⁻¹ ^ 4
private lemma omegaHat_eq_on_interval_of_at_most_one_kink {N : ℕ} (y : Fin N → ℝ) (α β : ℝ)
    {δ a b : ℝ} (hsep : ∀ (i j : Fin N) (si sj : Bool), (i, si) ≠ (j, sj) →
      b - a < |(if si then y i + δ else y i - δ) - (if sj then y j + δ else y j - δ)|)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    omegaHat y α β δ x = omegaHat y α β δ a ∨ omegaHat y α β δ x = omegaHat y α β δ b := by
  classical have hab : a ≤ b := hx.1.trans hx.2
  have hconst (i : Fin N) (hm : y i - δ ∉ Set.Icc a b) (hp : y i + δ ∉ Set.Icc a b)
      {z : ℝ} (hz : z ∈ Set.Icc a b) : (|y i - z| < δ) ↔ (|y i - a| < δ) := by
    rw [abs_sub_lt_iff, abs_sub_lt_iff]; rcases lt_or_ge b (y i - δ) with h1 | h1
    · exact ⟨fun h ↦ by linarith [hz.2], fun h ↦ by linarith⟩
    · have ha : y i - δ < a := lt_of_not_ge fun ha ↦ hm ⟨ha, h1⟩
      rcases lt_or_ge (y i + δ) a with h2 | h2
      · exact ⟨fun h ↦ by linarith [hz.1], fun h ↦ by linarith⟩
      · have hb : b < y i + δ := lt_of_not_ge fun hb ↦ hp ⟨h2, hb⟩
        exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩,
          fun _ ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  by_cases hex : ∃ (i₀ : Fin N) (s₀ : Bool), (if s₀ then y i₀ + δ else y i₀ - δ) ∈ Set.Icc a b
  · obtain ⟨i₀, s₀, hi₀⟩ := hex; have huniq (j : Fin N) (s : Bool) (hne : (j, s) ≠ (i₀, s₀)) :
        (if s then y j + δ else y j - δ) ∉ Set.Icc a b := fun hj ↦ by
      rcases lt_abs.mp (hsep j i₀ s s₀ hne) with h | h <;> linarith [hi₀.1, hi₀.2, hj.1, hj.2]
    have hother (j : Fin N) (hj : j ≠ i₀) : omegaHat y α β δ x j = omegaHat y α β δ a j ∧
        omegaHat y α β δ x j = omegaHat y α β δ b j := by
      have huj (s) := huniq j s fun h ↦ hj (Prod.mk.inj h).1
      simp only [omegaHat_apply, hconst j (huj false) (huj true) hx,
        hconst j (huj false) (huj true) ⟨hab, le_rfl⟩, and_self]
    have hit0 : (|y i₀ - x| < δ ↔ |y i₀ - a| < δ) ∨ (|y i₀ - x| < δ ↔ |y i₀ - b| < δ) := by
      rw [abs_sub_lt_iff, abs_sub_lt_iff, abs_sub_lt_iff]
      rcases lt_or_ge (y i₀ - δ) a with hL | hL <;> by_cases hrx : y i₀ - x < δ ∧ x - y i₀ < δ
      · exact Or.inl (iff_of_true hrx ⟨by linarith, by linarith [hx.1]⟩)
      · exact .inr (iff_of_false hrx fun hb ↦ hrx ⟨by linarith [hx.1], by linarith [hx.2, hb.2]⟩)
      · have h2δ : b - a < 2 * δ := by
          simpa [show y i₀ + δ - (y i₀ - δ) = 2 * δ by ring, abs_of_pos (show 0 < 2 * δ by
            linarith [hrx.1, hrx.2])] using hsep i₀ i₀ true false (by simp)
        exact Or.inr (iff_of_true hrx ⟨by linarith [hx.2], by linarith⟩)
      · exact .inl (iff_of_false hrx fun ha ↦ hrx ⟨by linarith [hx.1, ha.1], by linarith [hx.2]⟩)
    rcases hit0 with hax | hbx <;> [left; right] <;> ext j <;> by_cases hj : j = i₀
    exacts [by rw [hj]; simp [omegaHat_apply, hax], (hother j hj).1,
      by rw [hj]; simp [omegaHat_apply, hbx], (hother j hj).2]
  · left; ext j; push Not at hex; simp [omegaHat_apply,
      hconst j (by simpa using hex j false) (by simpa using hex j true) hx]
private lemma stationary_subset_mesh_on_good_event {N : ℕ} (hN : 1 ≤ N) {α β θStar δ : ℝ}
    (hαβ : α < β) (hδ : 0 < δ) (hstep : (N : ℝ)⁻¹ ^ 4 < 2 * δ) {ω : ℕ → ℝ}
    (h1 : ω ∉ badEvent1 N θStar) (h2 : ω ∉ badEvent2 N) (h3 : ω ∉ badEvent3 N δ)
    {ξ : ℝ} (hξ : ξ ∈ stationaryThetaSet (fun i : Fin N ↦ ω i.1) α β δ) :
    ∃ ζ ∈ meshPoints N θStar δ, ξ = gammaN N α β δ ζ ω ∧ inGammaRegion N α β δ ζ ω := by
  set y : Fin N → ℝ := fun i ↦ ω i.1; set h : ℝ := (N : ℝ)⁻¹ ^ 4
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hh_pos : 0 < h := by positivity
  set jMax := Nat.ceil ((N : ℝ) ^ 4 * (2 * N + 2 * δ)); let ζf (k : ℕ) := θStar - N - δ + k * h
  have hζ_mem {k : ℕ} (hk : k ≤ jMax) : ζf k ∈ meshPoints N θStar δ :=
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  have hy_bound (i : Fin N) : |y i - θStar| ≤ N := by
    rw [mem_badEvent1_iff] at h1; push Not at h1; exact h1 i
  have hex_ζ : ∃ ζ ∈ meshPoints N θStar δ, omegaHat y α β δ ξ = omegaHat y α β δ ζ := by
    have hζ0_eq : ζf 0 = θStar - N - δ := by simp [ζf]
    have hζ_top : θStar + N + δ ≤ ζf jMax := by
      have hm := mul_le_mul_of_nonneg_right (Nat.le_ceil ((N : ℝ) ^ 4 * (2 * N + 2 * δ)))
        hh_pos.le
      rw [show (N : ℝ) ^ 4 * (2 * N + 2 * δ) * h = 2 * N + 2 * δ by
        dsimp [h]; field_simp [hN_pos.ne']] at hm; dsimp [ζf]; linarith
    rcases le_or_gt ξ (ζf 0) with hlo | hlo
    · refine ⟨ζf 0, hζ_mem (Nat.zero_le _), funext fun i ↦ ?_⟩
      have hb := (abs_le.mp (hy_bound i)).1; simp [omegaHat_apply,
        not_lt.mpr ((show δ ≤ y i - ξ by linarith [hζ0_eq]).trans (le_abs_self _)),
        not_lt.mpr ((show δ ≤ y i - ζf 0 by linarith [hζ0_eq]).trans (le_abs_self _))]
    · rcases le_or_gt (ζf jMax) ξ with hhi | hhi
      · refine ⟨ζf jMax, hζ_mem le_rfl, funext fun i ↦ ?_⟩
        have hb := (abs_le.mp (hy_bound i)).2; simp [omegaHat_apply,
          not_lt.mpr ((show δ ≤ -(y i - ξ) by linarith).trans (neg_le_abs _)),
          not_lt.mpr ((show δ ≤ -(y i - ζf jMax) by linarith).trans (neg_le_abs _))]
      · set k : ℕ := Nat.floor ((ξ - ζf 0) / h)
        have hdiv_nn : 0 ≤ (ξ - ζf 0) / h := div_nonneg (sub_nonneg.mpr hlo.le) hh_pos.le
        have hk_lt : k < jMax := (Nat.floor_lt hdiv_nn).mpr
          ((div_lt_iff₀ hh_pos).mpr (by dsimp [ζf] at hhi; linarith [hζ0_eq]))
        rcases omegaHat_eq_on_interval_of_at_most_one_kink y α β (δ := δ) (x := ξ)
          (fun i j si sj hne ↦ by
          rw [show ζf (k + 1) - ζf k = h by dsimp [ζf]; push_cast; ring]; by_cases hij : i = j
          · subst hij; cases si <;> cases sj <;> first | exact absurd rfl hne |
              exact hstep.trans_eq (by simp [show y i - δ - (y i + δ) = -(2 * δ) by ring,
                show y i + δ - (y i - δ) = 2 * δ by ring, abs_of_pos (mul_pos two_pos hδ)])
          · rw [mem_badEvent2_iff] at h2; rw [mem_badEvent3_iff] at h3; push Not at h2 h3
            have h3ft (a b : Fin N) (hab : a ≠ b) : h < |(y a - δ) - (y b + δ)| := by
              have hrev := abs_abs_sub_abs_le_abs_sub (y a - y b) (2 * δ)
              rw [abs_of_pos (mul_pos two_pos hδ), show y a - y b - 2 * δ = (y a - δ) - (y b + δ)
                by ring] at hrev; exact (h3 a b hab).trans_le hrev
            cases si <;> cases sj <;> first | exact h3ft i j hij |
              exact (by simpa [abs_sub_comm] using h3ft j i (Ne.symm hij)) |
              exact (by simpa [h] using h2 i j hij)) ⟨by
            have := (le_div_iff₀ hh_pos).mp (Nat.floor_le hdiv_nn); dsimp [ζf]; linarith [hζ0_eq],
            by have := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one ((ξ - ζf 0) / h))
               dsimp [ζf]; push_cast; linarith [hζ0_eq]⟩ with ha | hb
        exacts [⟨ζf k, hζ_mem hk_lt.le, ha⟩, ⟨ζf (k + 1), hζ_mem hk_lt, hb⟩]
  obtain ⟨ζ, hζ_mem, hω_eq⟩ := hex_ζ; have hg_eq : ξ = gammaN N α β δ ζ ω := by
    rw [gammaN_def, ← hω_eq, ← (mem_stationaryThetaSet_iff_fixed y hαβ).mp hξ]
  refine ⟨ζ, hζ_mem, hg_eq, ?_⟩; rw [inGammaRegion_iff, ← hg_eq]; intro i
  have hi := congr_fun hω_eq i; rw [omegaHat_apply, omegaHat_apply] at hi
  by_cases hlt1 : |y i - ξ| < δ <;> by_cases hlt2 : |y i - ζ| < δ <;>
    simp only [hlt1, hlt2, ↓reduceIte] at hi
  exacts [iff_of_true hlt1 hlt2, absurd hi hαβ.ne, absurd hi.symm hαβ.ne, iff_of_false hlt1 hlt2]

/-- **`O(N⁻²)` tail bound for `stationaryThetaSet`** (Appendix B). -/
theorem prob_stationary_error_le_div_sq {α β p θStar δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → (iidMixtureMeasure α β p θStar).real
      {ω | ∃ ξ ∈ stationaryThetaSet (fun i : Fin N ↦ ω i.1) α β δ, ε < |ξ - θStar|} ≤
      C / (N : ℝ) ^ 2 := by
  set P := iidMixtureMeasure α β p θStar; have hβ : 0 < β := hα.trans hαβ
  have := isProbabilityMeasure_iidMixtureMeasure α β p θStar
  obtain ⟨C₀, _, hBad⟩ := prob_badEvents_le (θStar := θStar) (δ := δ) hα hβ hp0 hp1
  obtain ⟨q₁, hq₁, hlem1⟩ := lemma1_prob_bound (θStar := θStar) (δ := δ) hα hαβ.le hp0 hp1
    (half_pos hε)
  obtain ⟨εTilde, hεT_pos, hεT⟩ := Metric.continuousAt_iff.mp ((continuous_gammaInfty
    (θStar := θStar) (δ := δ) hα hαβ.le hp0 hp1).continuousAt (x := θStar)) (ε / 2) (half_pos hε)
  obtain ⟨q₂, χ₂, hq₂, _, hlem2⟩ := prob_gammaN_mem_thetaRegion_le (θStar := θStar)
    hα hαβ.le hp0 hp1 hδ (half_pos hεT_pos); set q : ℝ := max q₁ q₂
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_pow_const_mul_const_pow_of_lt_one 7
    (le_max_of_le_left hq₁.1) (max_lt hq₁.2 hq₂.2)).eventually (gt_mem_nhds one_pos))
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((2 * δ)⁻¹)
  set N₀ : ℕ := max (max M₀ M₁) 1; set C_mesh : ℝ := (4 + 2 * δ) * max 2 χ₂
  refine ⟨3 * C₀ + C_mesh + (N₀ : ℝ) ^ 2, by positivity, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; by_cases hN_large : N₀ ≤ N
  · have hstep : (N : ℝ)⁻¹ ^ 4 < 2 * δ := (pow_le_of_le_one (inv_nonneg.mpr hN_pos.le)
      (inv_le_one_of_one_le₀ (by exact_mod_cast hN)) (by decide : 4 ≠ 0)).trans_lt
      ((inv_lt_comm₀ (mul_pos two_pos hδ) hN_pos).mp (hM₁.trans_le (by
        exact_mod_cast (le_max_right M₀ M₁).trans ((le_max_left _ 1).trans hN_large))))
    let Z := meshPoints N θStar δ; let E (ζ : ℝ) : Set (ℕ → ℝ) :=
      {ω | inGammaRegion N α β δ ζ ω ∧ ε < |gammaN N α β δ ζ ω - θStar|}
    have hE_le (ζ : ℝ) : P.real (E ζ) ≤ max 2 χ₂ * q ^ N := by
      by_cases hg : |gammaInfty α β p θStar δ ζ - θStar| ≤ ε / 2
      · refine (measureReal_mono fun ω hω ↦ ?_).trans ((hlem1 N ζ hN).trans (mul_le_mul
          (le_max_left 2 χ₂) (pow_le_pow_left₀ hq₁.1 (le_max_left q₁ q₂) N)
          (pow_nonneg hq₁.1 N) (by positivity)))
        change ε / 2 < |gammaN N α β δ ζ ω - gammaInfty α β p θStar δ ζ|
        linarith [abs_sub_le (gammaN N α β δ ζ ω) (gammaInfty α β p θStar δ ζ) θStar, hω.2]
      · push Not at hg; have hζ_far : εTilde / 2 < |ζ - θStar| := by
          by_contra hle; push Not at hle; have hlt := hεT (by rw [Real.dist_eq]; linarith)
          rw [gammaInfty_thetaStar (δ := δ) hα hαβ.le hp0 hp1, Real.dist_eq] at hlt; linarith
        exact (measureReal_mono (s₁ := E ζ) (s₂ := {ω | inGammaRegion N α β δ ζ ω})
          fun _ h ↦ h.1).trans ((hlem2 N ζ hN hζ_far).trans (mul_le_mul (le_max_right 2 χ₂)
            (pow_le_pow_left₀ hq₂.1 (le_max_right q₁ q₂) N) (pow_nonneg hq₂.1 N) (by positivity)))
    have hZ_union : P.real (⋃ ζ ∈ Z, E ζ) ≤ C_mesh / (N : ℝ) ^ 2 := by
      have hcard : (Z.card : ℝ) ≤ (4 + 2 * δ) * (N : ℝ) ^ 5 := by
        have h1 : (Z.card : ℝ) ≤ Nat.ceil ((N : ℝ) ^ 4 * (2 * N + 2 * δ)) + 1 := by
          exact_mod_cast Finset.card_image_le.trans (by simp)
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have hceil := Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ) ^ 4 * (2 * N + 2 * δ) by positivity)
        have h45 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ hN1 (by decide)
        nlinarith [one_le_pow₀ (n := 5) hN1]
      have hqN : (N : ℝ) ^ 5 * q ^ N ≤ 1 / (N : ℝ) ^ 2 := by
        rw [le_div_iff₀ (pow_pos hN_pos 2), show (N : ℝ) ^ 5 * q ^ N * (N : ℝ) ^ 2 =
          (N : ℝ) ^ 7 * q ^ N by ring]
        exact (hM₀ N ((le_max_left M₀ M₁).trans ((le_max_left _ 1).trans hN_large))).le
      have hmul := mul_le_mul_of_nonneg_right hcard (mul_nonneg (le_max_of_le_left (c := χ₂)
        zero_le_two) (pow_nonneg (le_max_of_le_left (c := q₂) hq₁.1) N))
      exact (measureReal_biUnion_finset_le Z E).trans ((Finset.sum_le_sum fun ζ _ ↦ hE_le ζ).trans
        (by simpa [nsmul_eq_mul] using hmul.trans ((show ((4 + 2 * δ) * (N : ℝ) ^ 5) *
          (max 2 χ₂ * q ^ N) = C_mesh * ((N : ℝ) ^ 5 * q ^ N) by dsimp [C_mesh]; ring).le.trans
          (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hqN (by positivity)))))
    have hunion := (measureReal_mono (μ := P) (s₁ := {ω | ∃ ξ ∈ stationaryThetaSet
        (fun i : Fin N ↦ ω i.1) α β δ, ε < |ξ - θStar|}) (s₂ := ((badEvent1 N θStar ∪
        badEvent2 N) ∪ badEvent3 N δ) ∪ (⋃ ζ ∈ Z, E ζ)) fun ω hω ↦ by
      by_cases hb : ω ∈ (badEvent1 N θStar ∪ badEvent2 N) ∪ badEvent3 N δ; · exact Or.inl hb
      · simp only [Set.mem_union, not_or] at hb; obtain ⟨ξ, hξ, hεξ⟩ := hω
        obtain ⟨ζ, hζZ, rfl, hreg⟩ := stationary_subset_mesh_on_good_event hN hαβ hδ hstep
          hb.1.1 hb.1.2 hb.2 hξ; exact Or.inr (Set.mem_biUnion hζZ ⟨hreg, hεξ⟩)).trans
      ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add ((measureReal_union_le _ _).trans (add_le_add (hBad N hN).1 (hBad N hN).2.1))
          (hBad N hN).2.2)) hZ_union))
    exact hunion.trans (by
      rw [← add_div, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (N₀ : ℝ)]) (sq_nonneg _))
  · push Not at hN_large; have hCm : 0 ≤ C_mesh := by dsimp [C_mesh]; positivity
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans
      (((one_le_div (pow_pos hN_pos 2)).mpr (pow_le_pow_left₀ hN_pos.le
        (show (N : ℝ) ≤ N₀ by exact_mod_cast hN_large.le) 2)).trans
        (div_le_div_of_nonneg_right (by linarith [sq_nonneg (N₀ : ℝ)]) (sq_nonneg _)))

/-! ### 3. Theorem `concentration2` (Almost-Sure and Mean-Square Convergence of `S_N`) -/

/-- Worst-case estimation error `max_{ξ ∈ S_N} |ξ - θ⋆|` over local maxima (`0` when `N = 0`). -/
noncomputable def maxLocalMaxError (N : ℕ) (α β p θStar : ℝ) (ω : ℕ → ℝ) : ℝ :=
  if 0 < N then sSup ((fun ξ ↦ |ξ - θStar|) '' mlLocalMaxSet (fun i : Fin N ↦ ω i.1) α β p) else 0
theorem maxLocalMaxError_def (N : ℕ) (α β p θStar : ℝ) : maxLocalMaxError N α β p θStar = fun ω ↦
    if 0 < N then sSup ((fun ξ ↦ |ξ - θStar|) '' mlLocalMaxSet (fun i : Fin N ↦ ω i.1) α β p)
    else 0 := by rfl
@[simp] theorem maxLocalMaxError_apply (N : ℕ) (α β p θStar : ℝ) (ω : ℕ → ℝ) :
    maxLocalMaxError N α β p θStar ω = if 0 < N then
      sSup ((fun ξ ↦ |ξ - θStar|) '' mlLocalMaxSet (fun i : Fin N ↦ ω i.1) α β p) else 0 := by rfl
/-- Worst-case error `max_{ξ ∈ stationaryThetaSet} |ξ - θ⋆|` (`0` when `N = 0`). -/
noncomputable def maxStationaryError (N : ℕ) (α β δ θStar : ℝ) (ω : ℕ → ℝ) : ℝ :=
  if 0 < N then sSup ((fun ξ ↦ |ξ - θStar|) '' stationaryThetaSet (fun i : Fin N ↦ ω i.1) α β δ)
  else 0
theorem maxStationaryError_def (N : ℕ) (α β δ θStar : ℝ) : maxStationaryError N α β δ θStar =
    fun ω ↦ if 0 < N then sSup ((fun ξ ↦ |ξ - θStar|) ''
      stationaryThetaSet (fun i : Fin N ↦ ω i.1) α β δ) else 0 := by rfl
@[simp] theorem maxStationaryError_apply (N : ℕ) (α β δ θStar : ℝ) (ω : ℕ → ℝ) :
    maxStationaryError N α β δ θStar ω = if 0 < N then sSup ((fun ξ ↦ |ξ - θStar|) ''
      stationaryThetaSet (fun i : Fin N ↦ ω i.1) α β δ) else 0 := by rfl
private lemma sSup_dist_bounds {N : ℕ} [NeZero N] {y : Fin N → ℝ} {α β p : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) (c : ℝ) :
    0 ≤ sSup ((fun ξ ↦ |ξ - c|) '' stationaryThetaSet y α β (thresholdDelta α β p)) ∧
    (∀ {B : ℝ}, (∀ ξ ∈ stationaryThetaSet y α β (thresholdDelta α β p), |ξ - c| ≤ B) →
      sSup ((fun ξ ↦ |ξ - c|) '' stationaryThetaSet y α β (thresholdDelta α β p)) ≤ B) ∧
    (∀ {ξ : ℝ}, ξ ∈ stationaryThetaSet y α β (thresholdDelta α β p) →
      |ξ - c| ≤ sSup ((fun x ↦ |x - c|) '' stationaryThetaSet y α β (thresholdDelta α β p))) := by
  obtain ⟨_, ξ₀, hξ₀⟩ := stationaryThetaSet_nonempty y hα hαβ hp0 hp1 hp_thresh
  have hfin := ((stationaryThetaSet_finite y α β (thresholdDelta α β p)).image (|· - c|)).bddAbove
  exact ⟨(abs_nonneg _).trans (le_csSup hfin ⟨ξ₀, hξ₀, rfl⟩), fun hB ↦ csSup_le
    ⟨_, ξ₀, hξ₀, rfl⟩ fun _ ⟨ξ, hξ, hEq⟩ ↦ hEq ▸ hB ξ hξ, fun hξ ↦ le_csSup hfin ⟨_, hξ, rfl⟩⟩
private lemma stationaryThetaSet_eq_bitScale_image {V : Type*} [Fintype V] (y : V → ℝ)
    {α β : ℝ} (hαβ : α < β) (δ : ℝ) :
    stationaryThetaSet y α β δ = {θ : ℝ | ∃ e : V → Fin 2, θ = thetaHat y (bitScale α β e) ∧
      ∀ i : V, |y i - thetaHat y (bitScale α β e)| < δ ↔ e i = 0} := by
  ext θ; rw [stationaryThetaSet_def]; constructor
  · rintro ⟨w, hw, rfl, hmem⟩; let e : V → Fin 2 := fun i ↦ if w i = α then 0 else 1
    have hwe : bitScale α β e = w := funext fun i ↦ by
      dsimp [bitScale, e]; rcases hw i with h | h <;> simp [h, hαβ.ne']
    exact ⟨e, by rw [hwe], fun i ↦ by
      rw [hwe, hmem i]; dsimp [e]; by_cases h : w i = α <;> simp [h]⟩
  · rintro ⟨e, rfl, he⟩; exact ⟨bitScale α β e, bitScale_mem α β e, rfl, fun i ↦ (he i).trans
      (by dsimp [bitScale]; by_cases hi : e i = 0 <;> simp [hi, hαβ.ne'])⟩
private lemma measurable_stationarySup {N : ℕ} (hN : 1 ≤ N) {α β p : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α))
    {c : (ℕ → ℝ) → ℝ} (hc : Measurable c) : Measurable fun ω : ℕ → ℝ ↦
      sSup ((fun ξ ↦ |ξ - c ω|) '' stationaryThetaSet (fun i : Fin N ↦ ω i.1) α β
        (thresholdDelta α β p)) := by
  classical let : NeZero N := ⟨by omega⟩; set δ := thresholdDelta α β p
  let f (e : Fin N → Fin 2) (ω : ℕ → ℝ) : ℝ := let y : Fin N → ℝ := fun i ↦ ω i.1
    if (∀ i : Fin N, |y i - thetaHat y (bitScale α β e)| < δ ↔ e i = 0)
      then |thetaHat y (bitScale α β e) - c ω| else 0
  have heq (ω : ℕ → ℝ) : sSup ((fun ξ ↦ |ξ - c ω|) '' stationaryThetaSet (fun i : Fin N ↦ ω i.1)
      α β δ) = (Finset.univ : Finset (Fin N → Fin 2)).sup' Finset.univ_nonempty (f · ω) := by
    set y : Fin N → ℝ := fun i ↦ ω i.1
    have hbd := sSup_dist_bounds (y := y) hα hαβ hp0 hp1 hp_thresh (c ω)
    refine le_antisymm (hbd.2.1 fun ξ hξ ↦ ?_) (Finset.sup'_le _ _ fun e _ ↦ ?_)
    · obtain ⟨e, rfl, he⟩ := (stationaryThetaSet_eq_bitScale_image y hαβ δ) ▸ hξ
      exact (show |thetaHat y (bitScale α β e) - c ω| ≤ f e ω by
        dsimp [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]).trans
        (Finset.le_sup' (fun e' ↦ f e' ω) (Finset.mem_univ e))
    · dsimp [f]; split_ifs with he
      · exact hbd.2.2 ((stationaryThetaSet_eq_bitScale_image y hαβ δ).symm ▸ ⟨e, rfl, he⟩)
      · exact hbd.1
  simp_rw [funext heq]; convert Finset.measurable_sup' (s := Finset.univ) Finset.univ_nonempty
      (f := f) fun e _ ↦ by
    have hθ : Measurable fun ω : ℕ → ℝ ↦ thetaHat (fun i : Fin N ↦ ω i.1) (bitScale α β e) := by
      simp_rw [thetaHat_def]; fun_prop
    refine Measurable.ite ?_ (continuous_abs.measurable.comp (hθ.sub hc)) measurable_const
    rw [show {ω : ℕ → ℝ | ∀ i : Fin N, |ω i.1 - thetaHat (fun j : Fin N ↦ ω j.1)
          (bitScale α β e)| < δ ↔ e i = 0} = ⋂ i : Fin N, if e i = 0 then
        {ω | |ω i.1 - thetaHat (fun j : Fin N ↦ ω j.1) (bitScale α β e)| < δ}
        else {ω | |ω i.1 - thetaHat (fun j : Fin N ↦ ω j.1) (bitScale α β e)| < δ}ᶜ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact forall_congr' fun i ↦ by by_cases hi : e i = 0 <;> simp [hi]]
    refine MeasurableSet.iInter fun i ↦ ?_; have hlt := measurableSet_lt
      (continuous_abs.measurable.comp ((measurable_pi_apply i.1).sub hθ))
      (measurable_const (a := δ)); split_ifs <;> [exact hlt; exact hlt.compl]
  using 1; ext ω; simp
theorem measurable_maxStationaryError (N : ℕ) {α β p : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hp0 : 0 < p) (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ) :
    Measurable (maxStationaryError N α β (thresholdDelta α β p) θStar) := by
  rw [maxStationaryError_def]; rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [lt_irrefl, ↓reduceIte]; exact measurable_const
  · simp only [hN, ↓reduceIte]
    exact measurable_stationarySup hN hα hαβ hp0 hp1 hp_thresh measurable_const
theorem maxLocalMaxError_nonneg_and_le {N : ℕ} {α β p : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hp0 : 0 < p) (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ)
    (ω : ℕ → ℝ) : 0 ≤ maxLocalMaxError N α β p θStar ω ∧ maxLocalMaxError N α β p θStar ω ≤
        maxStationaryError N α β (thresholdDelta α β p) θStar ω := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  · let : NeZero N := ⟨Nat.ne_of_gt hN⟩; set y : Fin N → ℝ := fun i ↦ ω i.1
    simp only [maxLocalMaxError_apply, maxStationaryError_apply, hN, ↓reduceIte]
    obtain ⟨⟨ξ₁, hξ₁⟩, _⟩ := stationaryThetaSet_nonempty y hα hαβ hp0 hp1 hp_thresh
    have hsub := mlLocalMaxSet_subset_stationaryThetaSet y hα hαβ hp0 hp1 hp_thresh
    have hfin := (stationaryThetaSet_finite y α β (thresholdDelta α β p)).image (|· - θStar|)
    exact ⟨(abs_nonneg _).trans (le_csSup (hfin.subset (Set.image_mono hsub)).bddAbove
      ⟨ξ₁, hξ₁, rfl⟩), csSup_le_csSup hfin.bddAbove ⟨_, ξ₁, hξ₁, rfl⟩ (Set.image_mono hsub)⟩
private lemma measure_kink_eq_zero {N : ℕ} {α β p θStar δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) (hδ : 0 < δ) (e : Fin N → Fin 2) (i : Fin N) :
    iidMixtureMeasure α β p θStar
      {ω | |ω i.1 - thetaHat (fun j : Fin N ↦ ω j.1) (bitScale α β e)| = δ} = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · exact Fin.elim0 i
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hN2
  · have hw0 : bitScale α β e i ≠ 0 := by rcases bitScale_mem α β e i with h | h <;> linarith
    refine measure_mono_null (fun ω hω ↦ hδ.ne (by
      rw [Set.mem_ofPred_eq, thetaHat_def, Fintype.sum_subsingleton _ i,
        Fintype.sum_subsingleton _ i, show (ω i.1 / bitScale α β e i ^ 2) /
        (1 / bitScale α β e i ^ 2) = ω i.1 by field_simp [hw0], sub_self, abs_zero] at hω
      exact hω)) measure_empty
  · set P := iidMixtureMeasure α β p θStar; have hβ : 0 < β := hα.trans hαβ
    have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
    have := isProbabilityMeasure_iidMixtureMeasure α β p θStar
    have := nullSingletonClass_gaussianMixtureMeasure (p := p) (θStar := θStar) hα hβ
    let : NeZero N := ⟨Nat.ne_of_gt hN⟩; let w := bitScale α β e
    have hw_pos (j : Fin N) : 0 < w j := by rcases bitScale_mem α β e j with h | h <;> linarith
    set W : ℝ := ∑ j : Fin N, 1 / w j ^ 2
    have hW_pos : 0 < W := Finset.sum_pos (fun j _ ↦ one_div_pos.mpr
      (sq_pos_of_pos (hw_pos j))) Finset.univ_nonempty
    let j₀ : Fin N := if i.1 = 0 then ⟨1, hN2⟩ else ⟨0, hN⟩; have hj₀_ne : j₀ ≠ i := fun h ↦ by
      have hv := congrArg Fin.val h; by_cases hi0 : i.1 = 0 <;> simp [j₀, hi0] at hv
      exact hi0 hv.symm
    set c := 1 - (1 / w i ^ 2) / W; have hc_pos : 0 < c := sub_pos.mpr ((div_lt_one hW_pos).mpr
      (by have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin N ↦ 1 / w k ^ 2)
            (Finset.subset_univ ({i, j₀} : Finset (Fin N))) fun k _ _ ↦ by positivity
          rw [Finset.sum_pair hj₀_ne.symm] at hs
          linarith [one_div_pos.mpr (sq_pos_of_pos (hw_pos j₀))]))
    let T : Finset ℕ := (Finset.range N).erase i.1
    let wNat (k : ℕ) : ℝ := if hk : k < N then w ⟨k, hk⟩ ^ 2 else 1
    let gR : (T → ℝ) → ℝ := fun v ↦ (∑ k ∈ T.attach, v k / wNat k.1) / W
    let R (ω : ℕ → ℝ) : ℝ := gR fun k : T ↦ ω k.1; have hgR : Measurable gR :=
      (Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).div_const _).div_const W
    have hind_R : IndepFun (fun ω : ℕ → ℝ ↦ ω i.1) R P :=
      ((iIndepFun_eval_iidMixtureMeasure α β p θStar).indepFun_finset {i.1} T
        (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _))
        (fun _ ↦ measurable_pi_apply _)).comp
        (measurable_pi_apply (⟨i.1, Finset.mem_singleton_self _⟩ : ({i.1} : Finset ℕ))) hgR
    have hzero_shift (s : ℝ) : P {ω | ω i.1 = (R ω + s) / c} = 0 := by
      have hZ_meas : Measurable (fun ω : ℕ → ℝ ↦ (R ω + s) / c) := ((hgR.comp (Measurable.of_eval
        fun t : T ↦ measurable_pi_apply t.1)).add measurable_const).div_const c
      have hdiag : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      rw [show {ω : ℕ → ℝ | ω i.1 = (R ω + s) / c} = (fun ω ↦ (ω i.1, (R ω + s) / c)) ⁻¹'
          {q | q.1 = q.2} from rfl, ← Measure.map_apply ((measurable_pi_apply i.1).prodMk hZ_meas)
          hdiag, (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i.1).aemeasurable
          hZ_meas.aemeasurable).mp (hind_R.comp measurable_id
          ((measurable_id.add measurable_const).div_const c)),
        (hasLaw_eval_iidMixtureMeasure α β p θStar i.1).map_eq, Measure.prod_apply_symm hdiag]
      simp [Set.preimage]
    refine measure_mono_null (fun ω hω ↦ ?_)
      (measure_union_null (hzero_shift δ) (hzero_shift (-δ)))
    have hdiff_eq : ω i.1 - thetaHat (fun j : Fin N ↦ ω j.1) w = c * ω i.1 - R ω := by
      rw [thetaHat_def]; change ω i.1 - (∑ j : Fin N, ω j.1 / w j ^ 2) / W = c * ω i.1 - R ω
      rw [show ∑ j : Fin N, ω j.1 / w j ^ 2 = ω i.1 / w i ^ 2 + ∑ k ∈ T, ω k / wNat k by
        rw [Finset.sum_congr rfl fun j _ ↦ show ω j.1 / w j ^ 2 = ω j.1 / wNat j.1 by
              simp [wNat, j.2], Fin.sum_univ_eq_sum_range (fun k ↦ ω k / wNat k),
          ← Finset.add_sum_erase (Finset.range N) (fun k ↦ ω k / wNat k)
            (Finset.mem_range.mpr i.2)]; simp [wNat, i.2, T], add_div]
      dsimp [c, R, gR]; rw [Finset.sum_attach T fun k ↦ ω k / wNat k]
      field_simp [hW_pos.ne', (hw_pos i).ne']; ring
    rw [Set.mem_ofPred_eq, hdiff_eq] at hω; rcases (abs_eq hδ.le).mp hω with h | h
      <;> [left; right] <;> exact (eq_div_iff hc_pos.ne').mpr (by linarith)
theorem maxLocalMaxError_ae_eq_maxStationaryError (N : ℕ) {α β p : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α))
    (θStar : ℝ) : maxLocalMaxError N α β p θStar =ᵐ[iidMixtureMeasure α β p θStar]
      maxStationaryError N α β (thresholdDelta α β p) θStar := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · exact Filter.Eventually.of_forall fun _ ↦ by simp
  · set δ := thresholdDelta α β p; have hδ : 0 < δ := thresholdDelta_pos hα hαβ hp_thresh
    let : NeZero N := ⟨Nat.ne_of_gt hN⟩
    have hkink_all : ∀ᵐ ω ∂iidMixtureMeasure α β p θStar, ∀ (e : Fin N → Fin 2) (i : Fin N),
        |ω i.1 - thetaHat (fun j : Fin N ↦ ω j.1) (bitScale α β e)| ≠ δ :=
      ae_all_iff.mpr fun e ↦ ae_all_iff.mpr fun i ↦ ae_iff.mpr <| by
        simpa [not_not] using measure_kink_eq_zero (θStar := θStar) hα hαβ hp0.le hp1.le hδ e i
    filter_upwards [hkink_all] with ω hω; set y : Fin N → ℝ := fun j ↦ ω j.1
    have hset_eq : mlLocalMaxSet y α β p = stationaryThetaSet y α β δ :=
      Set.Subset.antisymm (mlLocalMaxSet_subset_stationaryThetaSet y hα hαβ hp0 hp1 hp_thresh)
        fun ξ hξ ↦ by obtain ⟨e, rfl, _⟩ := (stationaryThetaSet_eq_bitScale_image y hαβ δ) ▸ hξ
                      exact mem_mlLocalMaxSet_of_stationary_nonboundary y hα hαβ hp0 hp1 hξ (hω e)
    simp [hN, δ, y, hset_eq]
theorem aestronglyMeasurable_maxLocalMaxError (N : ℕ) {α β p : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hp0 : 0 < p) (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ) :
    AEStronglyMeasurable (maxLocalMaxError N α β p θStar) (iidMixtureMeasure α β p θStar) :=
  (measurable_maxStationaryError N hα hαβ hp0 hp1 hp_thresh θStar).aestronglyMeasurable.congr
    (maxLocalMaxError_ae_eq_maxStationaryError N hα hαβ hp0 hp1 hp_thresh θStar).symm
theorem tendsto_maxStationaryError_ae {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p)
    (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ) :
    ∀ᵐ ω ∂iidMixtureMeasure α β p θStar,
      Tendsto (fun N ↦ maxStationaryError N α β (thresholdDelta α β p) θStar ω) atTop (𝓝 0) := by
  set P := iidMixtureMeasure α β p θStar; set δ := thresholdDelta α β p
  have := isProbabilityMeasure_iidMixtureMeasure α β p θStar
  have hδ : 0 < δ := thresholdDelta_pos hα hαβ hp_thresh
  have h_eps (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ N in atTop,
      maxStationaryError N α β δ θStar ω ≤ ((k : ℝ) + 1)⁻¹ := by
    set ε : ℝ := ((k : ℝ) + 1)⁻¹; obtain ⟨C, _, htail⟩ := prob_stationary_error_le_div_sq
      (θStar := θStar) hα hαβ hp0.le hp1.le hδ (by positivity : 0 < ε)
    let B (N : ℕ) : Set (ℕ → ℝ) :=
      if N = 0 then ∅ else {ω | ε < maxStationaryError N α β δ θStar ω}
    have hB_le (N : ℕ) : P (B N) ≤ ENNReal.ofReal (C * ((N : ℝ) ^ 2)⁻¹) := by
      rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [B]
      · let : NeZero N := ⟨Nat.ne_of_gt hN⟩
        have hset : B N = {ω | ∃ ξ ∈ stationaryThetaSet (fun i : Fin N ↦ ω i.1) α β δ,
            ε < |ξ - θStar|} := by
          ext ω; simp only [B, Nat.ne_of_gt hN, ↓reduceIte, Set.mem_ofPred_eq,
            maxStationaryError_apply, hN]; set y : Fin N → ℝ := fun i ↦ ω i.1
          obtain ⟨_, ξ₀, hξ₀⟩ := stationaryThetaSet_nonempty y hα hαβ hp0 hp1 hp_thresh
          simp [lt_csSup_iff ((stationaryThetaSet_finite y α β δ).image
            fun ξ ↦ |ξ - θStar|).bddAbove ⟨_, ξ₀, hξ₀, rfl⟩]
        rw [← ofReal_measureReal, hset]
        exact ENNReal.ofReal_le_ofReal ((htail N hN).trans_eq (div_eq_mul_inv _ _))
    have hae_notB : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∉ B N := by
      rw [ae_iff, show {ω : ℕ → ℝ | ¬ ∀ᶠ N in atTop, ω ∉ B N} = limsup B atTop from by
        ext ω; simp [mem_limsup_iff_frequently_mem, Filter.frequently_atTop]]
      refine measure_limsup_atTop_eq_zero (ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hB_le) ?_))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left C)]; exact ENNReal.ofReal_lt_top
    filter_upwards [hae_notB] with ω hω; filter_upwards [hω, eventually_ge_atTop 1] with N hNB _
    dsimp only [B] at hNB; split_ifs at hNB with h0 <;> [omega; exact not_lt.mp hNB]
  filter_upwards [ae_all_iff.mpr h_eps] with ω hω
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_; obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hω k); refine ⟨max M 1, fun N hN ↦ ?_⟩
  have hb := maxLocalMaxError_nonneg_and_le (N := N) hα hαβ hp0 hp1 hp_thresh θStar ω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb.1.trans hb.2)]
  exact (hM N ((le_max_left M 1).trans hN)).trans_lt
    ((inv_lt_comm₀ (by positivity : 0 < (k : ℝ) + 1) hε).mpr (lt_trans hk (by linarith)))

/-- **Theorem `concentration2` (almost-sure half)**:
`max_{ξ ∈ S_N} |ξ - θ⋆| → 0` almost surely. -/
theorem tendsto_maxLocalMaxError_ae {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p)
    (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ) :
    ∀ᵐ ω ∂iidMixtureMeasure α β p θStar,
      Tendsto (fun N ↦ maxLocalMaxError N α β p θStar ω) atTop (𝓝 0) :=
  (tendsto_maxStationaryError_ae hα hαβ hp0 hp1 hp_thresh θStar).mono fun ω ↦ squeeze_zero
    (fun _ ↦ (maxLocalMaxError_nonneg_and_le hα hαβ hp0 hp1 hp_thresh θStar ω).1)
    (fun _ ↦ (maxLocalMaxError_nonneg_and_le hα hαβ hp0 hp1 hp_thresh θStar ω).2)
private lemma integrable_and_tendsto_sampleMean_sq {α β p θStar : ℝ} :
    (∀ N : ℕ, 1 ≤ N → Integrable (fun ω : ℕ → ℝ ↦
      (sampleMean (fun i : Fin N ↦ ω i.1) - θStar) ^ 2) (iidMixtureMeasure α β p θStar)) ∧
    Tendsto (fun N : ℕ ↦ ∫ ω, (sampleMean (fun i : Fin N ↦ ω i.1) - θStar) ^ 2
      ∂iidMixtureMeasure α β p θStar) atTop (𝓝 0) := by
  set μ := gaussianMixtureMeasure α β p θStar; set P := iidMixtureMeasure α β p θStar
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  have := isProbabilityMeasure_iidMixtureMeasure α β p θStar
  let Z (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i - θStar
  have hZ2_int_μ : Integrable (fun y : ℝ ↦ (y - θStar) ^ 2) μ := by
    have h0 := integrable_pow_gaussianMixtureMeasure α β p (θStar - θStar) 2
    rw [← gaussianMixtureMeasure_map_sub_const α β p θStar θStar] at h0
    exact h0.comp_measurable (measurable_id.sub measurable_const)
  set σ2 : ℝ := ∫ y, (y - θStar) ^ 2 ∂μ
  have hlaw (i : ℕ) : P.map (fun ω : ℕ → ℝ ↦ ω i) = μ :=
    (hasLaw_eval_iidMixtureMeasure α β p θStar i).map_eq
  have hZ_zero (i : ℕ) : ∫ ω, Z i ω ∂P = 0 := by
    have h := integral_map (μ := P) (measurable_pi_apply i).aemeasurable
      (f := fun y : ℝ ↦ y - θStar) (measurable_id.sub measurable_const).aestronglyMeasurable
    rw [hlaw i, integral_sub (integrable_id_gaussianMixtureMeasure α β p θStar)
      (integrable_const _), integral_id_gaussianMixtureMeasure, integral_const,
      probReal_univ, one_smul, sub_self] at h; exact h.symm
  have hZ2_eq (i : ℕ) : ∫ ω, (Z i ω) ^ 2 ∂P = σ2 := by
    dsimp only [σ2, Z]; rw [← hlaw i]; exact (integral_map (μ := P)
      (measurable_pi_apply i).aemeasurable (f := fun y : ℝ ↦ (y - θStar) ^ 2)
      ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable).symm
  have hind_Z : iIndepFun Z P := (iIndepFun_eval_iidMixtureMeasure α β p θStar).comp
    (fun _ y ↦ y - θStar) (fun _ ↦ measurable_id.sub measurable_const)
  have hZ_mul_int (i j : ℕ) : Integrable (fun ω ↦ Z i ω * Z j ω) P :=
    (((hlaw i ▸ hZ2_int_μ).comp_measurable (measurable_pi_apply i)).add
      ((hlaw j ▸ hZ2_int_μ).comp_measurable (measurable_pi_apply j))).mono'
      (((measurable_pi_apply i).sub measurable_const).mul
        ((measurable_pi_apply j).sub measurable_const)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        change |Z i ω * Z j ω| ≤ Z i ω ^ 2 + Z j ω ^ 2; rw [abs_mul]
        nlinarith [sq_abs (Z i ω), sq_abs (Z j ω), sq_nonneg (|Z i ω| - |Z j ω|)])
  have hN_calc (N : ℕ) (hN : 1 ≤ N) :
      Integrable (fun ω ↦ (sampleMean (fun i : Fin N ↦ ω i.1) - θStar) ^ 2) P ∧
        ∫ ω, (sampleMean (fun i : Fin N ↦ ω i.1) - θStar) ^ 2 ∂P = σ2 / (N : ℝ) := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsq_exp (ω : ℕ → ℝ) : (sampleMean (fun i : Fin N ↦ ω i.1) - θStar) ^ 2 =
        (N : ℝ)⁻¹ ^ 2 * ∑ p ∈ Finset.range N ×ˢ Finset.range N, Z p.1 ω * Z p.2 ω := by
      have hm : sampleMean (fun i : Fin N ↦ ω i.1) - θStar =
          (N : ℝ)⁻¹ * ∑ i ∈ range N, Z i ω := by
        rw [sampleMean_apply, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range, div_eq_inv_mul]
        simp only [Z, sum_sub_distrib, sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
      rw [hm, mul_pow, sq (∑ i ∈ range N, Z i ω), sum_mul_sum, ← sum_product']
    simp_rw [hsq_exp]; refine ⟨(integrable_finsetSum (range N ×ˢ range N)
      fun q _ ↦ hZ_mul_int q.1 q.2).const_mul _, ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun q _ ↦ hZ_mul_int q.1 q.2]
    have hterm (q : ℕ × ℕ) : ∫ ω, Z q.1 ω * Z q.2 ω ∂P = if q.1 = q.2 then σ2 else 0 := by
      by_cases hq : q.1 = q.2
      · simp only [hq, ↓reduceIte, ← sq]; exact hZ2_eq q.2
      · simp only [hq, ↓reduceIte]; have h := (hind_Z.indepFun hq).integral_mul_eq_mul_integral
          ((measurable_pi_apply q.1).sub measurable_const).aestronglyMeasurable
          ((measurable_pi_apply q.2).sub measurable_const).aestronglyMeasurable
        change ∫ ω, Z q.1 ω * Z q.2 ω ∂P = (∫ ω, Z q.1 ω ∂P) * ∫ ω, Z q.2 ω ∂P at h
        rw [h, hZ_zero q.1, zero_mul]
    simp_rw [hterm, show ∑ q ∈ range N ×ˢ range N, (if q.1 = q.2 then σ2 else 0) = (N : ℝ) * σ2 by
      rw [sum_product, sum_congr rfl fun x hx ↦ (Finset.sum_ite_eq (range N) x
        (fun _ ↦ σ2)).trans (ite_eq_left_iff.mpr fun h ↦ absurd hx h),
        sum_const, card_range, nsmul_eq_mul]]; field_simp [hN_ne]
  exact ⟨fun N hN ↦ (hN_calc N hN).1, (by
    simpa [mul_zero] using (tendsto_const_nhds (x := σ2)).mul tendsto_inv_atTop_nhds_zero_nat :
      Tendsto (fun N : ℕ ↦ σ2 * (N : ℝ)⁻¹) atTop (𝓝 0)).congr' ((eventually_ge_atTop 1).mono
        fun N hN ↦ by dsimp only; rw [(hN_calc N hN).2, div_eq_mul_inv])⟩

/-- **Theorem `concentration2` (mean-square half)**: `(max_{ξ ∈ S_N} |ξ - θ⋆|)^2` is integrable
for all `N ≥ 1` and its expectation converges to `0` as `N → ∞`. -/
theorem tendsto_maxLocalMaxError_L2 {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p)
    (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ) :
    (∀ N ≥ 1, Integrable (fun ω ↦ maxLocalMaxError N α β p θStar ω ^ 2)
      (iidMixtureMeasure α β p θStar)) ∧
    Tendsto (fun N ↦ ∫ ω, maxLocalMaxError N α β p θStar ω ^ 2 ∂iidMixtureMeasure α β p θStar)
      atTop (𝓝 0) := by
  set μ := gaussianMixtureMeasure α β p θStar; set P := iidMixtureMeasure α β p θStar
  set δ := thresholdDelta α β p; have hδ : 0 < δ := thresholdDelta_pos hα hαβ hp_thresh
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  have := isProbabilityMeasure_iidMixtureMeasure α β p θStar
  set B : ℝ := (β ^ 2 / α ^ 2 - 1) * δ
  let errMean (N : ℕ) (ω : ℕ → ℝ) : ℝ := if 0 < N then sSup ((|· - sampleMean
    (fun i : Fin N ↦ ω i.1)|) '' stationaryThetaSet (fun i : Fin N ↦ ω i.1) α β δ) else 0
  have herrMean_meas (N : ℕ) : Measurable (errMean N) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [errMean]
    · have hm_mean : Measurable fun ω : ℕ → ℝ ↦ sampleMean (fun i : Fin N ↦ ω i.1) := by
        simp_rw [sampleMean_apply]; fun_prop
      dsimp only [errMean]; simp only [hN, ↓reduceIte]
      exact measurable_stationarySup hN hα hαβ hp0 hp1 hp_thresh hm_mean
  have herrMean_bounds (N : ℕ) (ω : ℕ → ℝ) : 0 ≤ errMean N ω ∧ errMean N ω ≤ B := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [errMean, lt_irrefl, ↓reduceIte]
      exact ⟨le_rfl, mul_nonneg (sub_nonneg.mpr ((one_le_div (sq_pos_of_pos hα)).mpr
        (sq_le_sq' (by linarith) hαβ.le))) hδ.le⟩
    · let : NeZero N := ⟨Nat.ne_of_gt hN⟩; set y : Fin N → ℝ := fun i ↦ ω i.1
      simp only [errMean, hN, ↓reduceIte]
      exact ⟨(sSup_dist_bounds hα hαβ hp0 hp1 hp_thresh (sampleMean y)).1,
        (sSup_dist_bounds hα hαβ hp0 hp1 hp_thresh (sampleMean y)).2.1 fun ξ hξ ↦
          abs_sub_sampleMean_le_of_mem_stationaryThetaSet y hα hαβ hδ.le hξ⟩
  have herrMean_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ errMean N ω ^ 2) atTop (𝓝 0) := by
    have hslln : ∀ᵐ ω ∂P,
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ range N, ω i) atTop (𝓝 θStar) := by
      have h := TauCeti.Probability.strong_law_ae_infinitePi μ
        (integrable_id_gaussianMixtureMeasure α β p θStar)
      rw [integral_id_gaussianMixtureMeasure] at h; dsimp only [P]
      rw [iidMixtureMeasure_def]; exact h.mono fun _ hω ↦ by simpa [smul_eq_mul] using hω
    filter_upwards [tendsto_maxStationaryError_ae hα hαβ hp0 hp1 hp_thresh θStar, hslln]
      with ω hstat hmean
    have hmean_sub :
        Tendsto (fun N : ℕ ↦ |(N : ℝ)⁻¹ * (∑ i ∈ range N, ω i) - θStar|) atTop (𝓝 0) := by
      simpa [Function.comp_def, sub_self, abs_zero] using
        (continuous_abs.tendsto (θStar - θStar)).comp (hmean.sub_const θStar)
    have herr_to_zero : Tendsto (fun N ↦ errMean N ω) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun N ↦ (herrMean_bounds N ω).1) ?_
        (by simpa using hstat.add hmean_sub)
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : 0 < N := hN; let : NeZero N := ⟨Nat.ne_of_gt hN0⟩
      set y : Fin N → ℝ := fun i ↦ ω i.1
      dsimp only [errMean]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hN0 h]
      refine (sSup_dist_bounds hα hαβ hp0 hp1 hp_thresh (sampleMean y)).2.1 fun ξ hξ ↦ ?_
      rw [sampleMean_apply, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range, div_eq_inv_mul]
      refine ((abs_sub_le ξ θStar _).trans_eq (by rw [abs_sub_comm θStar])).trans
        (add_le_add (((sSup_dist_bounds hα hαβ hp0 hp1 hp_thresh θStar).2.2 hξ).trans_eq
          (ite_eq_left_iff.mpr fun h ↦ absurd hN0 h).symm) le_rfl)
    simpa using herr_to_zero.pow 2
  obtain ⟨hmean_int, hmean_L2⟩ := integrable_and_tendsto_sampleMean_sq
  have hdom_pt (N : ℕ) (hN : 1 ≤ N) (ω : ℕ → ℝ) : maxLocalMaxError N α β p θStar ω ^ 2 ≤
      2 * errMean N ω ^ 2 + 2 * (sampleMean (fun i : Fin N ↦ ω i.1) - θStar) ^ 2 := by
    have hN0 : 0 < N := hN; let : NeZero N := ⟨Nat.ne_of_gt hN0⟩
    set y : Fin N → ℝ := fun i ↦ ω i.1
    have hle_sum : maxStationaryError N α β δ θStar ω ≤
        errMean N ω + |sampleMean y - θStar| := by
      rw [maxStationaryError_apply, ite_eq_left_iff.mpr fun h ↦ absurd hN0 h]
      dsimp only [errMean]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hN0 h]
      exact (sSup_dist_bounds hα hαβ hp0 hp1 hp_thresh θStar).2.1 fun ξ hξ ↦
        (abs_sub_le ξ (sampleMean y) θStar).trans
          (add_le_add ((sSup_dist_bounds hα hαβ hp0 hp1 hp_thresh (sampleMean y)).2.2 hξ) le_rfl)
    have hb := maxLocalMaxError_nonneg_and_le (N := N) hα hαβ hp0 hp1 hp_thresh θStar ω
    exact (pow_le_pow_left₀ hb.1 (hb.2.trans hle_sum) 2).trans
      (by nlinarith [sq_nonneg (errMean N ω - |sampleMean y - θStar|),
        sq_abs (sampleMean y - θStar)])
  have he_int (N : ℕ) : Integrable (fun ω ↦ errMean N ω ^ 2) P :=
    (integrable_const (B ^ 2)).mono' ((herrMean_meas N).pow_const 2).aestronglyMeasurable
      (.of_forall fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (pow_le_pow_left₀ (herrMean_bounds N ω).1 (herrMean_bounds N ω).2 2))
  have hint_ml (N : ℕ) (hN : 1 ≤ N) :
      Integrable (fun ω ↦ maxLocalMaxError N α β p θStar ω ^ 2) P :=
    (((he_int N).const_mul 2).add ((hmean_int N hN).const_mul 2)).mono'
      ((aestronglyMeasurable_maxLocalMaxError N hα hαβ hp0 hp1 hp_thresh θStar).pow 2)
      (.of_forall fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hdom_pt N hN ω))
  have herr_L2 : Tendsto (fun N ↦ ∫ ω, errMean N ω ^ 2 ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := P) (fun _ ↦ B ^ 2)
      (fun N ↦ ((herrMean_meas N).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun N ↦ .of_forall fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (pow_le_pow_left₀ (herrMean_bounds N ω).1 (herrMean_bounds N ω).2 2)) herrMean_ae
  refine ⟨hint_ml, squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ?_ (by simpa only [mul_zero, add_zero] using
      (herr_L2.const_mul 2).add (hmean_L2.const_mul 2))⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine (integral_mono (hint_ml N hN) (((he_int N).const_mul 2).add
    ((hmean_int N hN).const_mul 2)) (hdom_pt N hN)).trans_eq ?_
  change ∫ ω, (2 * errMean N ω ^ 2 + 2 * (sampleMean (fun i : Fin N ↦ ω i.1) - θStar) ^ 2) ∂P = _
  rw [integral_add ((he_int N).const_mul 2) ((hmean_int N hN).const_mul 2),
    integral_const_mul, integral_const_mul]

/-- **Theorem `concentration2`** (combined almost-sure and mean-square convergence of `S_N`). -/
theorem concentration2 {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ) :
    (∀ᵐ ω ∂iidMixtureMeasure α β p θStar,
      Tendsto (fun N ↦ maxLocalMaxError N α β p θStar ω) atTop (𝓝 0)) ∧
    (∀ N ≥ 1, Integrable (fun ω ↦ maxLocalMaxError N α β p θStar ω ^ 2)
      (iidMixtureMeasure α β p θStar)) ∧
    Tendsto (fun N ↦ ∫ ω, maxLocalMaxError N α β p θStar ω ^ 2 ∂iidMixtureMeasure α β p θStar)
      atTop (𝓝 0) :=
  ⟨tendsto_maxLocalMaxError_ae hα hαβ hp0 hp1 hp_thresh θStar,
    tendsto_maxLocalMaxError_L2 hα hαβ hp0 hp1 hp_thresh θStar⟩

/-! ### 4. General `S_N`-Selector Consistency and Corollary `concentration3` -/

/-- General `S_N`-selector consistency: on any probability space with `obs` distributed as
`iidMixtureMeasure α β p θStar`, any a.e. strongly measurable selector in `mlLocalMaxSet`
converges almost surely and in mean square to `θStar`. -/
theorem tendsto_selector_ae_and_L2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ)
    {obs : Ω → ℕ → ℝ} (hLaw : HasLaw obs (iidMixtureMeasure α β p θStar) P)
    {θEst : ℕ → Ω → ℝ} (hMeas : ∀ N ≥ 1, AEStronglyMeasurable (θEst N) P)
    (hMem : ∀ N, 1 ≤ N → ∀ᵐ s ∂P,
      θEst N s ∈ mlLocalMaxSet (fun i : Fin N ↦ obs s i.1) α β p) :
    (∀ᵐ s ∂P, Tendsto (fun N ↦ θEst N s) atTop (𝓝 θStar)) ∧
      (∀ N ≥ 1, Integrable (fun s ↦ (θEst N s - θStar) ^ 2) P) ∧
      Tendsto (fun N ↦ ∫ s, (θEst N s - θStar) ^ 2 ∂P) atTop (𝓝 0) := by
  set μ_iid := iidMixtureMeasure α β p θStar; set δ := thresholdDelta α β p
  have := isProbabilityMeasure_iidMixtureMeasure α β p θStar
  have hst_pull_ae : ∀ᵐ s ∂P,
      Tendsto (fun N ↦ maxStationaryError N α β δ θStar (obs s)) atTop (𝓝 0) :=
    (ae_map_iff hLaw.aemeasurable (measurableSet_tendsto_fun (fun N ↦
        measurable_maxStationaryError N hα hαβ hp0 hp1 hp_thresh θStar) measurable_const)).mp
      (hLaw.map_eq.symm ▸ tendsto_maxStationaryError_ae hα hαβ hp0 hp1 hp_thresh θStar)
  have hpt_le (N : ℕ) (hN : 1 ≤ N) (s : Ω)
      (hs : θEst N s ∈ mlLocalMaxSet (fun i : Fin N ↦ obs s i.1) α β p) :
      |θEst N s - θStar| ≤ maxStationaryError N α β δ θStar (obs s) := by
    have hN0 : 0 < N := hN; let : NeZero N := ⟨Nat.ne_of_gt hN0⟩
    rw [maxStationaryError_apply, ite_eq_left_iff.mpr fun h ↦ absurd hN0 h]
    exact (sSup_dist_bounds hα hαβ hp0 hp1 hp_thresh θStar).2.2
      (mlLocalMaxSet_subset_stationaryThetaSet _ hα hαβ hp0 hp1 hp_thresh hs)
  have hae_conv : ∀ᵐ s ∂P, Tendsto (fun N ↦ θEst N s) atTop (𝓝 θStar) := by
    filter_upwards [hst_pull_ae, ae_all_iff.mpr (fun N : ℕ ↦ if hN : 1 ≤ N then
      (hMem N hN).mono fun _ hs (_ : 1 ≤ N) ↦ hs else
      Eventually.of_forall fun _ (h : 1 ≤ N) ↦ absurd h hN)] with s hst hs
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa [Real.norm_eq_abs] using squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (eventually_ge_atTop 1 |>.mono fun N hN ↦ hpt_le N hN s (hs N hN)) hst)
  obtain ⟨hint_ml, htend_ml⟩ := tendsto_maxLocalMaxError_L2 hα hαβ hp0 hp1 hp_thresh θStar
  have hint_pull (N : ℕ) (hN : 1 ≤ N) :
      Integrable (fun s ↦ maxStationaryError N α β δ θStar (obs s) ^ 2) P :=
    (integrable_map_measure ((measurable_maxStationaryError N hα hαβ hp0 hp1 hp_thresh
      θStar).pow_const 2).aestronglyMeasurable hLaw.aemeasurable).mp
      (hLaw.map_eq.symm ▸ (hint_ml N hN).congr ((maxLocalMaxError_ae_eq_maxStationaryError N hα
        hαβ hp0 hp1 hp_thresh θStar).mono fun _ h ↦ by dsimp only; rw [h]))
  have hint_est (N : ℕ) (hN : 1 ≤ N) : Integrable (fun s ↦ (θEst N s - θStar) ^ 2) P :=
    (hint_pull N hN).mono' (((hMeas N hN).sub aestronglyMeasurable_const).pow 2)
      ((hMem N hN).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (θEst N s - θStar)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpt_le N hN s hs) 2)
  refine ⟨hae_conv, hint_est, squeeze_zero'
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ htend_ml⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine (integral_mono_ae (hint_est N hN) (hint_pull N hN) ((hMem N hN).mono fun s hs ↦ by
    dsimp only; rw [← sq_abs (θEst N s - θStar)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpt_le N hN s hs) 2)).trans_eq ?_
  have him := integral_map hLaw.aemeasurable ((measurable_maxStationaryError N hα hαβ hp0 hp1
    hp_thresh θStar).pow_const 2).aestronglyMeasurable
  rw [hLaw.map_eq] at him
  exact him.symm.trans (integral_congr_ae ((maxLocalMaxError_ae_eq_maxStationaryError N hα hαβ
    hp0 hp1 hp_thresh θStar).symm.mono fun _ h ↦ by dsimp only; rw [h]))

/-- **Corollary `concentration3` (global ML estimator half)**: `θ̂_ML → θ⋆` a.s. and in `L^2`. -/
theorem tendsto_mlThetaN_ae_and_L2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ)
    {obs : Ω → ℕ → ℝ} (hLaw : HasLaw obs (iidMixtureMeasure α β p θStar) P) :
    let θML : ℕ → Ω → ℝ := fun N s ↦
      if 0 < N then mlThetaN N α β p (fun i : Fin N ↦ obs s i.1) else 0
    (∀ᵐ s ∂P, Tendsto (fun N ↦ θML N s) atTop (𝓝 θStar)) ∧
      (∀ N ≥ 1, Integrable (fun s ↦ (θML N s - θStar) ^ 2) P) ∧
      Tendsto (fun N ↦ ∫ s, (θML N s - θStar) ^ 2 ∂P) atTop (𝓝 0) := by
  intro θML; refine tendsto_selector_ae_and_L2 hα hαβ hp0 hp1 hp_thresh θStar hLaw
    (fun N hN ↦ ?_) (fun N hN ↦ ?_)
  · rw [show θML N = ((mlThetaN N α β p) ∘ fun ω : ℕ → ℝ ↦ fun i : Fin N ↦ ω i.1) ∘ obs from
      funext fun s ↦ by dsimp [θML]; simp [show 0 < N from hN]]
    exact (((measurable_mlThetaN N α β p).comp (Measurable.of_eval fun i ↦
      measurable_pi_apply i.1)).comp_aemeasurable hLaw.aemeasurable).aestronglyMeasurable
  · let : NeZero N := ⟨Nat.ne_of_gt hN⟩; exact Eventually.of_forall fun s ↦ by
      dsimp [θML]; simp only [show 0 < N from hN, ↓reduceIte]
      exact mlThetaN_mem_mlLocalMaxSet N _ hα hαβ hp0 hp1 hp_thresh

/-! ### 5. Joint `(ω⋆, y)` Sensor Model, Proposition `concentration4`, and Limits of `q` -/

/-- Single-sensor joint law of `(ω_i⋆, y_i)` on `ℝ × ℝ`. -/
noncomputable def jointSensorMeasure (α β p θStar : ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (1 - p)) • (Measure.dirac α).prod (gaussianReal θStar (Real.toNNReal (α ^ 2))) +
    (ENNReal.ofReal p) • (Measure.dirac β).prod (gaussianReal θStar (Real.toNNReal (β ^ 2)))
theorem jointSensorMeasure_def (α β p θStar : ℝ) : jointSensorMeasure α β p θStar =
    (ENNReal.ofReal (1 - p)) • (Measure.dirac α).prod (gaussianReal θStar
      (Real.toNNReal (α ^ 2))) + (ENNReal.ofReal p) • (Measure.dirac β).prod
      (gaussianReal θStar (Real.toNNReal (β ^ 2))) := by rfl
/-- Countable i.i.d. product law `jointSensorMeasure^{⊗ ℕ}` on `ℕ → ℝ × ℝ`. -/
noncomputable def jointSensorProductMeasure (α β p θStar : ℝ) : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi fun _ ↦ jointSensorMeasure α β p θStar
theorem jointSensorProductMeasure_def (α β p θStar : ℝ) : jointSensorProductMeasure α β p θStar =
    Measure.infinitePi fun _ ↦ jointSensorMeasure α β p θStar := by rfl
/-- True noise scale `ω_i⋆` extracted from `s : ℕ → ℝ × ℝ`. -/
def trueScaleAt (s : ℕ → ℝ × ℝ) (i : ℕ) : ℝ := (s i).1
theorem trueScaleAt_def (s : ℕ → ℝ × ℝ) : trueScaleAt s = fun i ↦ (s i).1 := by rfl
@[simp] theorem trueScaleAt_apply (s : ℕ → ℝ × ℝ) (i : ℕ) : trueScaleAt s i = (s i).1 := by rfl
/-- Observation `y_i` extracted from `s : ℕ → ℝ × ℝ`. -/
def obsAt (s : ℕ → ℝ × ℝ) (i : ℕ) : ℝ := (s i).2
theorem obsAt_def (s : ℕ → ℝ × ℝ) : obsAt s = fun i ↦ (s i).2 := by rfl
@[simp] theorem obsAt_apply (s : ℕ → ℝ × ℝ) (i : ℕ) : obsAt s i = (s i).2 := by rfl
theorem isProbabilityMeasure_jointSensorMeasure {α β p θStar : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (jointSensorMeasure α β p θStar) where
  measure_univ := by
    simp only [jointSensorMeasure_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]
theorem isProbabilityMeasure_jointSensorProductMeasure {α β p θStar : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : IsProbabilityMeasure (jointSensorProductMeasure α β p θStar) := by
  have := isProbabilityMeasure_jointSensorMeasure (α := α) (β := β) (θStar := θStar) hp0 hp1
  rw [jointSensorProductMeasure_def]; infer_instance
theorem jointSensorMeasure_map_snd {α β p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θStar : ℝ) :
    (jointSensorMeasure α β p θStar).map Prod.snd = gaussianMixtureMeasure α β p θStar := by
  ext s hs; rw [Measure.map_apply measurable_snd hs, jointSensorMeasure_def,
    gaussianMixtureMeasure_eq_add hp0 hp1]; simp only [add_apply, smul_apply, smul_eq_mul]
  simp only [← Measure.map_apply measurable_snd hs, Measure.map_snd_prod, measure_univ, one_smul]
theorem hasLaw_obsAt_jointSensorProductMeasure {α β p θStar : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasLaw obsAt (iidMixtureMeasure α β p θStar) (jointSensorProductMeasure α β p θStar) := by
  have := isProbabilityMeasure_jointSensorMeasure (α := α) (β := β) (θStar := θStar) hp0 hp1
  refine ⟨(Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)).aemeasurable,
    ?_⟩
  rw [jointSensorProductMeasure_def, show obsAt = fun s i ↦ Prod.snd (s i) from rfl,
    Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ jointSensorMeasure α β p θStar)
      (fun _ ↦ measurable_snd)]
  simp only [jointSensorMeasure_map_snd hp0 hp1, iidMixtureMeasure_def]

/-- Asymptotic per-sensor classification error rate `q(p, α, β)`. -/
noncomputable def classificationErrorLimit (p α β : ℝ) : ℝ :=
  let δ := thresholdDelta α β p
  (1 - p) * TauCeti.Real.erfc (δ / (α * √2)) + p * (1 - TauCeti.Real.erfc (δ / (β * √2)))
theorem classificationErrorLimit_def (p α β : ℝ) : classificationErrorLimit p α β =
    (1 - p) * TauCeti.Real.erfc (thresholdDelta α β p / (α * √2)) +
      p * (1 - TauCeti.Real.erfc (thresholdDelta α β p / (β * √2))) := by rfl
private lemma gaussianReal_tail_and_central_prob {θStar σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    (gaussianReal θStar (Real.toNNReal (σ ^ 2))).real {y | r ≤ |y - θStar|} =
      TauCeti.Real.erfc (r / (σ * √2)) ∧
    (gaussianReal θStar (Real.toNNReal (σ ^ 2))).real {y | |y - θStar| < r} =
      1 - TauCeti.Real.erfc (r / (σ * √2)) := by
  set γ := gaussianReal θStar (Real.toNNReal (σ ^ 2)); set u := r / σ
  have hmap01 : γ.map (fun y ↦ (y - θStar) / σ) = gaussianReal 0 1 := by
    rw [show (fun y : ℝ ↦ (y - θStar) / σ) = (· / σ) ∘ (· - θStar) from rfl, ← Measure.map_map
      (by fun_prop) (by fun_prop), gaussianReal_map_sub_const, sub_self,
      gaussianReal_map_div_const, zero_div]
    congr 1; ext; simp [Real.coe_toNNReal _ (sq_nonneg σ), div_self (pow_pos hσ 2).ne']
  have : NullSingletonClass (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; infer_instance
  have hm_aff : Measurable fun y : ℝ ↦ (y - θStar) / σ := by fun_prop
  have hpre_ge : {y : ℝ | r ≤ |y - θStar|} = (fun y ↦ (y - θStar) / σ) ⁻¹' {z | u ≤ |z|} := by
    ext y; simp [u, div_le_iff₀ hσ, abs_div, abs_of_pos hσ, div_mul_cancel₀ _ hσ.ne']
  have hm_ge : MeasurableSet {z : ℝ | u ≤ |z|} := measurableSet_le measurable_const (by fun_prop)
  have hIci_eq : (gaussianReal 0 1).real (Set.Ici u) = (gaussianReal 0 1).real (Set.Ioi u) := by
    rw [Measure.real, Measure.real,
      show Set.Ici u = Set.Ioi u ∪ {u} by ext; simp [le_iff_lt_or_eq, eq_comm],
      measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl u)) (measurableSet_singleton u),
      measure_singleton, add_zero]
  have htail : γ.real {y | r ≤ |y - θStar|} = TauCeti.Real.erfc (r / (σ * √2)) := by
    rw [Measure.real, hpre_ge, ← Measure.map_apply hm_aff hm_ge, hmap01, ← Measure.real,
      show {z : ℝ | u ≤ |z|} = Set.Iic (-u) ∪ Set.Ici u by ext z; simp [le_abs, le_neg, or_comm],
      measureReal_union (Set.Iic_disjoint_Ici.mpr (not_le_of_gt (neg_lt_self (div_pos hr hσ))))
        measurableSet_Ici,
      show (gaussianReal 0 1).real (Set.Iic (-u)) = (gaussianReal 0 1).real (Set.Ioi u) by
        rw [show Set.Iic (-u) = (fun z : ℝ ↦ -z) ⁻¹' Set.Ici u from by ext; simp [le_neg],
          Measure.real, ← Measure.map_apply measurable_neg measurableSet_Ici,
          gaussianReal_map_neg, neg_zero, ← Measure.real, hIci_eq], hIci_eq,
      ← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi,
      ProbabilityTheory.gaussianQ_eq_erfc_div_two, show u / √2 = r / (σ * √2) by
        dsimp [u]; rw [div_div]]; ring
  exact ⟨htail, by rw [show {y : ℝ | |y - θStar| < r} = ({y : ℝ | r ≤ |y - θStar|})ᶜ by
    ext y; simp [not_le], probReal_compl_eq_one_sub (hpre_ge ▸ hm_ge.preimage hm_aff), htail]⟩
private noncomputable def sensorInd (α θStar r₁ r₂ : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.1 = α then (if r₁ ≤ |z.2 - θStar| then 1 else 0) else (if |z.2 - θStar| < r₂ then 1 else 0)
private lemma measurable_sensorInd (α θStar r₁ r₂ : ℝ) : Measurable (sensorInd α θStar r₁ r₂) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) (Measurable.ite
    (measurableSet_le measurable_const (by fun_prop)) measurable_const measurable_const)
    (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const)
private lemma integrable_sensorInd {α θStar r₁ r₂ : ℝ} (ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ν] : Integrable (sensorInd α θStar r₁ r₂) ν :=
  (integrable_const (1 : ℝ)).mono' (measurable_sensorInd α θStar r₁ r₂).aestronglyMeasurable
    (.of_forall fun z ↦ by dsimp [sensorInd]; split_ifs <;> norm_num)
private lemma integral_sensorInd_jointSensorMeasure {α β p θStar r₁ r₂ : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∫ z, sensorInd α θStar r₁ r₂ z ∂jointSensorMeasure α β p θStar =
      (1 - p) * TauCeti.Real.erfc (r₁ / (α * √2)) +
        p * (1 - TauCeti.Real.erfc (r₂ / (β * √2))) := by
  have hg1 := integrable_sensorInd (α := α) (θStar := θStar) (r₁ := r₁) (r₂ := r₂)
    ((Measure.dirac α).prod (gaussianReal θStar (Real.toNNReal (α ^ 2))))
  have hg2 := integrable_sensorInd (α := α) (θStar := θStar) (r₁ := r₁) (r₂ := r₂)
    ((Measure.dirac β).prod (gaussianReal θStar (Real.toNNReal (β ^ 2))))
  rw [jointSensorMeasure_def, integral_add_measure (hg1.smul_measure ENNReal.ofReal_ne_top)
    (hg2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0, smul_eq_mul,
    smul_eq_mul, integral_prod _ hg1, integral_prod _ hg2]
  simp only [integral_dirac, sensorInd, ↓reduceIte, hαβ.ne']
  simp_rw [show ∀ y, (if r₁ ≤ |y - θStar| then (1 : ℝ) else 0) =
    {z : ℝ | r₁ ≤ |z - θStar|}.indicator (1 : ℝ → ℝ) y from fun _ ↦ by simp [Set.indicator],
    show ∀ y, (if |y - θStar| < r₂ then (1 : ℝ) else 0) =
    {z : ℝ | |z - θStar| < r₂}.indicator (1 : ℝ → ℝ) y from fun _ ↦ by simp [Set.indicator]]
  rw [integral_indicator_one (measurableSet_le measurable_const (by fun_prop)),
    integral_indicator_one (measurableSet_lt (by fun_prop) measurable_const),
    (gaussianReal_tail_and_central_prob hα hr₁).1,
    (gaussianReal_tail_and_central_prob (hα.trans hαβ) hr₂).2]
private lemma ae_trueScale_mem_jointSensorProductMeasure (α β : ℝ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (θStar : ℝ) : ∀ᵐ s ∂jointSensorProductMeasure α β p θStar,
      ∀ i : ℕ, trueScaleAt s i = α ∨ trueScaleAt s i = β := by
  have := isProbabilityMeasure_jointSensorMeasure (α := α) (β := β) (θStar := θStar) hp0 hp1
  refine ae_all_iff.mpr fun i ↦ ?_; let Sbad : Set (ℝ × ℝ) := {z | ¬ (z.1 = α ∨ z.1 = β)}
  have hSbad : MeasurableSet Sbad := ((isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_fst continuous_const)).measurableSet.compl
  have hprod0 (c : ℝ) (hc : c = α ∨ c = β) (v : ℝ≥0) :
      ((Measure.dirac c).prod (gaussianReal θStar v)) Sbad = 0 := by
    rw [Measure.prod_apply hSbad, lintegral_dirac, show Prod.mk c ⁻¹' Sbad = ∅ from
      Set.ext fun _ ↦ ⟨fun h ↦ h hc, False.elim⟩, measure_empty]
  rw [ae_iff, show {s : ℕ → ℝ × ℝ | ¬ (trueScaleAt s i = α ∨ trueScaleAt s i = β)} =
      (fun s : ℕ → ℝ × ℝ ↦ s i) ⁻¹' Sbad from rfl, ← Measure.map_apply (measurable_pi_apply i)
      hSbad, jointSensorProductMeasure_def, Measure.infinitePi_map_eval, jointSensorMeasure_def]
  simp [hprod0 α (Or.inl rfl), hprod0 β (Or.inr rfl)]
private lemma sensorInd_sandwich_pt {α β θStar θEst δ η scale y : ℝ} (hαβ : α < β)
    (hsc : scale = α ∨ scale = β) (hfar : |θEst - θStar| < η) :
    sensorInd α θStar (δ + η) (δ - η) (scale, y) ≤
      (if (if |y - θEst| < δ then α else β) ≠ scale then (1 : ℝ) else 0) ∧
    (if (if |y - θEst| < δ then α else β) ≠ scale then (1 : ℝ) else 0) ≤
      sensorInd α θStar (δ - η) (δ + η) (scale, y) := by
  have h1 : |y - θStar| - |θEst - θStar| ≤ |y - θEst| := by linarith [abs_sub_le y θEst θStar]
  have h2 : |y - θEst| ≤ |y - θStar| + |θEst - θStar| :=
    (abs_sub_le y θStar θEst).trans_eq (by rw [abs_sub_comm θStar])
  dsimp only [sensorInd]; rcases hsc with rfl | rfl <;> by_cases hlt : |y - θEst| < δ <;>
    simp only [hlt, hαβ.ne, hαβ.ne', ↓reduceIte, ne_eq, not_true_eq_false] <;>
    constructor <;> split_ifs <;>
      first | (norm_num; done) | contradiction | (exfalso; linarith)

/-- **Proposition `concentration4` (general selector form)**: for any sequence `(θEst N, ωEst N)`
with `θEst N` a.e. measurable, `θEst N → θ⋆` a.s., and `ωEst N = ω̂(θEst N)` a.s., the expected
normalized Hamming error `(1 / N) E[d_H(ωEst N, ω⋆)]` converges to `q(p, α, β)`. -/
theorem tendsto_expected_hammingDist_of_tendsto_ae
    {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ)
    {θEst : ℕ → (ℕ → ℝ × ℝ) → ℝ} {ωEst : ∀ N, (ℕ → ℝ × ℝ) → Fin N → ℝ}
    (hθ_meas : ∀ N ≥ 1, AEMeasurable (θEst N) (jointSensorProductMeasure α β p θStar))
    (hθ_ae : ∀ᵐ s ∂jointSensorProductMeasure α β p θStar,
      Tendsto (fun N ↦ θEst N s) atTop (𝓝 θStar))
    (hω_ae : ∀ N ≥ 1, ∀ᵐ s ∂jointSensorProductMeasure α β p θStar,
      ωEst N s = omegaHat (fun i : Fin N ↦ obsAt s i.1) α β (thresholdDelta α β p) (θEst N s)) :
    (∀ N ≥ 1, Integrable (fun s ↦ (hammingDist (ωEst N s) (fun i : Fin N ↦ trueScaleAt s i.1) :
      ℝ)) (jointSensorProductMeasure α β p θStar)) ∧ Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∫ s,
        (hammingDist (ωEst N s) (fun i : Fin N ↦ trueScaleAt s i.1) : ℝ)
          ∂jointSensorProductMeasure α β p θStar)
      atTop (𝓝 (classificationErrorLimit p α β)) := by
  set ν := jointSensorMeasure α β p θStar; set Q := jointSensorProductMeasure α β p θStar
  set δ := thresholdDelta α β p; have hδ : 0 < δ := thresholdDelta_pos hα hαβ hp_thresh
  have := isProbabilityMeasure_jointSensorMeasure (α := α) (β := β) (θStar := θStar) hp0.le hp1.le
  have := isProbabilityMeasure_jointSensorProductMeasure (α := α) (β := β) (θStar := θStar)
    hp0.le hp1.le
  let θMk (N : ℕ) : (ℕ → ℝ × ℝ) → ℝ :=
    if hN : 1 ≤ N then (hθ_meas N hN).mk (θEst N) else fun _ ↦ θStar
  have hθMk_meas (N : ℕ) : Measurable (θMk N) := by
    by_cases hN : 1 ≤ N <;> simp only [θMk, hN, ↓reduceDIte]
    exacts [(hθ_meas N hN).measurable_mk, measurable_const]
  let Hclean (N : ℕ) (s : ℕ → ℝ × ℝ) : ℝ := ∑ i : Fin N,
    if (if |obsAt s i.1 - θMk N s| < δ then α else β) ≠ trueScaleAt s i.1 then (1 : ℝ) else 0
  have hham_ae_eq (N : ℕ) (hN : 1 ≤ N) : (fun s ↦ (hammingDist (ωEst N s)
      (fun i : Fin N ↦ trueScaleAt s i.1) : ℝ)) =ᵐ[Q] Hclean N := by
    filter_upwards [hω_ae N hN, show θEst N =ᵐ[Q] θMk N by
      simp only [θMk, hN, ↓reduceDIte]; exact (hθ_meas N hN).ae_eq_mk] with s hωs hθs
    unfold _root_.hammingDist; rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hωs, hθs, omegaHat_apply]; split_ifs <;> norm_num
  have hint_ham (N : ℕ) (hN : 1 ≤ N) :
      Integrable (fun s ↦ (hammingDist (ωEst N s) (fun i : Fin N ↦ trueScaleAt s i.1) : ℝ)) Q :=
    (integrable_const (N : ℝ)).mono' ((Finset.measurable_sum _ fun i _ ↦ Measurable.ite
      (measurableSet_eq_fun (Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp
        ((measurable_snd.comp (measurable_pi_apply i.1)).sub (hθMk_meas N))) measurable_const)
        measurable_const measurable_const) (measurable_fst.comp (measurable_pi_apply i.1))).compl
      measurable_const measurable_const).aestronglyMeasurable.congr (hham_ae_eq N hN).symm)
      (.of_forall fun s ↦ by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast
        (hammingDist_le_card_fintype).trans_eq (Fintype.card_fin N))
  refine ⟨hint_ham, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hθMk_tend : ∀ᵐ s ∂Q, Tendsto (fun N ↦ θMk N s) atTop (𝓝 θStar) := by
    have hall : ∀ᵐ s ∂Q, ∀ N : ℕ, 1 ≤ N → θEst N s = θMk N s := ae_all_iff.mpr fun N ↦
      if hN : 1 ≤ N then by
        simpa only [θMk, hN, ↓reduceDIte] using ((hθ_meas N hN).ae_eq_mk).mono fun _ hs _ ↦ hs
      else Eventually.of_forall fun _ h ↦ absurd h hN
    filter_upwards [hθ_ae, hall] with s ht heq
    exact ht.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ heq N hN)
  let F (s₁ s₂ x : ℝ) : ℝ := (1 - p) * TauCeti.Real.erfc ((δ + s₁ * x) / (α * √2)) +
    p * (1 - TauCeti.Real.erfc ((δ + s₂ * x) / (β * √2)))
  have hcF (s₁ s₂ : ℝ) : Continuous (F s₁ s₂) := by have := TauCeti.Real.continuous_erfc; fun_prop
  obtain ⟨r₁, hr₁p, hr₁⟩ := Metric.continuousAt_iff.mp ((hcF (-1) 1).continuousAt (x := 0)) _
    (half_pos hε)
  obtain ⟨r₂, hr₂p, hr₂⟩ := Metric.continuousAt_iff.mp ((hcF 1 (-1)).continuousAt (x := 0)) _
    (half_pos hε)
  set η : ℝ := min (δ / 2) (min (r₁ / 2) (r₂ / 2))
  have hη_pos : 0 < η := lt_min (half_pos hδ) (lt_min (half_pos hr₁p) (half_pos hr₂p))
  have hδη : η ≤ δ / 2 := min_le_left _ _
  have hInd_close (s₁ s₂ r : ℝ) (hrp : 0 < r) (hηr : η ≤ r / 2)
      (hcont : ∀ ⦃x : ℝ⦄, dist x 0 < r → dist (F s₁ s₂ x) (F s₁ s₂ 0) < ε / 2)
      (hp1' : 0 < δ + s₁ * η) (hp2' : 0 < δ + s₂ * η) : |∫ z, sensorInd α θStar
        (δ + s₁ * η) (δ + s₂ * η) z ∂ν - classificationErrorLimit p α β| < ε / 2 := by
    rw [integral_sensorInd_jointSensorMeasure hα hαβ hp0.le hp1.le hp1' hp2']
    simpa [Real.dist_eq, classificationErrorLimit_def, F] using hcont
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]; exact hηr.trans_lt (half_lt_self hrp))
  have hU_close := hInd_close (-1) 1 r₁ hr₁p ((min_le_right _ _).trans (min_le_left _ _)) hr₁
    (by linarith) (by linarith)
  have hL_close := hInd_close 1 (-1) r₂ hr₂p ((min_le_right _ _).trans (min_le_right _ _)) hr₂
    (by linarith) (by linarith)
  let badInd (N : ℕ) (s : ℕ → ℝ × ℝ) : ℝ := if η ≤ |θMk N s - θStar| then 1 else 0
  have hbad_meas (N : ℕ) : Measurable (badInd N) := Measurable.ite (measurableSet_le
    measurable_const (continuous_abs.measurable.comp ((hθMk_meas N).sub measurable_const)))
    measurable_const measurable_const
  have hbad_tend : Tendsto (fun N ↦ ∫ s, badInd N s ∂Q) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := Q) (f := fun _ ↦ (0 : ℝ))
      (fun _ ↦ (1 : ℝ)) (fun N ↦ (hbad_meas N).aestronglyMeasurable) (integrable_const _)
      (fun N ↦ .of_forall fun s ↦ by dsimp [badInd]; split_ifs <;> norm_num)
      (hθMk_tend.mono fun s hs ↦ tendsto_const_nhds.congr' (by
        filter_upwards [Metric.tendsto_nhds.mp hs η hη_pos] with N hN
        rw [Real.dist_eq] at hN; simp [badInd, hN.not_ge]))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hbad_tend.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  refine ⟨max M₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right M₀ 1).trans hN; have hN_pos : (0 : ℝ) < N := by positivity
  have havg_int (r₁ r₂ : ℝ) : Integrable (fun s : ℕ → ℝ × ℝ ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, sensorInd α θStar r₁ r₂ (s i.1)) Q ∧
      ∫ s, (N : ℝ)⁻¹ * (∑ i : Fin N, sensorInd α θStar r₁ r₂ (s i.1)) ∂Q =
        ∫ z, sensorInd α θStar r₁ r₂ z ∂ν := by
    have hmap (i : Fin N) : Q.map (fun s : ℕ → ℝ × ℝ ↦ s i.1) = ν := by
      dsimp only [Q, ν]; rw [jointSensorProductMeasure_def]; exact Measure.infinitePi_map_eval _ _
    have hci (i : Fin N) : Integrable (fun s : ℕ → ℝ × ℝ ↦ sensorInd α θStar r₁ r₂ (s i.1)) Q :=
      (hmap i ▸ integrable_sensorInd ν).comp_measurable (measurable_pi_apply i.1)
    refine ⟨(integrable_finsetSum _ fun i _ ↦ hci i).const_mul _, ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hci i, Finset.sum_congr rfl fun i _ ↦
      (integral_map (measurable_pi_apply i.1).aemeasurable
        (measurable_sensorInd α θStar r₁ r₂).aestronglyMeasurable).symm.trans (by rw [hmap]),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hU_avg := havg_int (δ - η) (δ + η); have hL_avg := havg_int (δ + η) (δ - η)
  have hbad_int : Integrable (badInd N) Q := (integrable_const (1 : ℝ)).mono' (hbad_meas
    N).aestronglyMeasurable (.of_forall fun s ↦ by dsimp [badInd]; split_ifs <;> norm_num)
  have hH_int : Integrable (fun s ↦ (N : ℝ)⁻¹ * Hclean N s) Q :=
    ((hint_ham N hN1).congr (hham_ae_eq N hN1)).const_mul _
  have havg_bd (g : Fin N → ℝ) (h01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
      0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, g i ∧ (N : ℝ)⁻¹ * ∑ i : Fin N, g i ≤ 1 :=
    ⟨mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun i _ ↦ (h01 i).1),
      (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ (h01 i).2).trans_eq (by simp))
        (inv_nonneg.mpr hN_pos.le)).trans_eq (inv_mul_cancel₀ hN_pos.ne')⟩
  have hsandwich_ae : ∀ᵐ s ∂Q,
      (N : ℝ)⁻¹ * (∑ i : Fin N, sensorInd α θStar (δ + η) (δ - η) (s i.1)) - badInd N s ≤
        (N : ℝ)⁻¹ * Hclean N s ∧ (N : ℝ)⁻¹ * Hclean N s ≤
        (N : ℝ)⁻¹ * (∑ i : Fin N, sensorInd α θStar (δ - η) (δ + η) (s i.1)) + badInd N s := by
    filter_upwards [ae_trueScale_mem_jointSensorProductMeasure α β hp0.le hp1.le θStar]
      with s hs_scale
    by_cases hfar : η ≤ |θMk N s - θStar|
    · have hb (r₁ r₂) := havg_bd (fun i : Fin N ↦ sensorInd α θStar r₁ r₂ (s i.1))
        fun _ ↦ by dsimp [sensorInd]; split_ifs <;> norm_num
      have hH := havg_bd (fun i : Fin N ↦ if (if |obsAt s i.1 - θMk N s| < δ then α else β) ≠
        trueScaleAt s i.1 then (1 : ℝ) else 0) fun _ ↦ by split_ifs <;> norm_num
      rw [show badInd N s = 1 from ite_eq_left_iff.mpr fun h ↦ absurd hfar h]
      constructor <;> linarith [hH.1, hH.2, (hb (δ + η) (δ - η)).2, (hb (δ - η) (δ + η)).1]
    · push Not at hfar
      rw [show badInd N s = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hfar.not_ge,
        sub_zero, add_zero]
      have hterm (i : Fin N) := sensorInd_sandwich_pt (δ := δ) hαβ (hs_scale i.1) hfar
        (y := (s i.1).2)
      exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hterm i).1)
          (inv_nonneg.mpr hN_pos.le), mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ (hterm i).2) (inv_nonneg.mpr hN_pos.le)⟩
  have hlo := integral_mono_ae (hL_avg.1.sub hbad_int) hH_int (hsandwich_ae.mono fun _ h ↦ h.1)
  have hhi := integral_mono_ae hH_int (hU_avg.1.add hbad_int) (hsandwich_ae.mono fun _ h ↦ h.2)
  simp only [Pi.sub_apply, integral_sub hL_avg.1 hbad_int, hL_avg.2] at hlo
  simp only [Pi.add_apply, integral_add hU_avg.1 hbad_int, hU_avg.2] at hhi
  have hbad_small : ∫ s, badInd N s ∂Q < ε / 2 := by
    have hnn : 0 ≤ ∫ s, badInd N s ∂Q :=
      integral_nonneg fun s ↦ by dsimp [badInd]; split_ifs <;> norm_num
    have hm : dist (∫ s, badInd N s ∂Q) 0 < ε / 2 := hM₀ N ((le_max_left M₀ 1).trans hN)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hm
  rw [Real.dist_eq, integral_congr_ae (hham_ae_eq N hN1), ← integral_const_mul, abs_lt]
  have hL1 := (abs_lt.mp hL_close).1; have hU2 := (abs_lt.mp hU_close).2
  rw [show δ + (1 : ℝ) * η = δ + η by ring, show δ + (-1 : ℝ) * η = δ - η by ring] at hL1 hU2
  exact ⟨by linarith, by linarith⟩

/-- **Proposition `concentration4` (global ML estimator half)**:
`(1 / N) E[d_H(ω̂_ML, ω⋆)] → q(p, α, β)`. -/
theorem tendsto_expected_hammingDist_mlOmegaN
    {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ) :
    let ωML : ∀ N, (ℕ → ℝ × ℝ) → Fin N → ℝ := fun N s ↦
      if 0 < N then mlOmegaN N α β p (fun i : Fin N ↦ obsAt s i.1) else fun _ ↦ α
    (∀ N ≥ 1, Integrable (fun s ↦ (hammingDist (ωML N s) (fun i : Fin N ↦ trueScaleAt s i.1) :
      ℝ)) (jointSensorProductMeasure α β p θStar)) ∧ Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∫ s,
        (hammingDist (ωML N s) (fun i : Fin N ↦ trueScaleAt s i.1) : ℝ)
          ∂jointSensorProductMeasure α β p θStar)
      atTop (𝓝 (classificationErrorLimit p α β)) := by
  intro ωML; let θML : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun N s ↦ if 0 < N then
    mlThetaN N α β p (fun i : Fin N ↦ obsAt s i.1) else 0
  refine tendsto_expected_hammingDist_of_tendsto_ae hα hαβ hp0 hp1 hp_thresh θStar (θEst := θML)
    (ωEst := ωML) (fun N hN ↦ ?_) (tendsto_mlThetaN_ae_and_L2 hα hαβ hp0 hp1 hp_thresh θStar
      (hasLaw_obsAt_jointSensorProductMeasure hp0.le hp1.le)).1 (fun N hN ↦ .of_forall fun s ↦ by
        dsimp only [ωML, θML]; simp [show 0 < N from hN, mlOmegaN_def])
  rw [show θML N = (mlThetaN N α β p) ∘ fun s : ℕ → ℝ × ℝ ↦ fun i : Fin N ↦ obsAt s i.1 from
    funext fun s ↦ by dsimp [θML]; simp [show 0 < N from hN]]
  exact ((measurable_mlThetaN N α β p).comp (Measurable.of_eval fun i ↦
    measurable_snd.comp (measurable_pi_apply i.1))).aemeasurable

/-! ### 6. Scale Invariance, Parameter Limits of `q(p, α, β)`, and Joint Non-Vacuity Witness -/

theorem thresholdDelta_scale {α : ℝ} (hα : 0 < α) (r p : ℝ) :
    thresholdDelta α (r * α) p = α * thresholdDelta 1 r p := by
  have hden : α⁻¹ ^ 2 - (r * α)⁻¹ ^ 2 = α⁻¹ ^ 2 * (1⁻¹ ^ 2 - r⁻¹ ^ 2) := by rw [mul_inv]; ring
  have hin : 2 * Real.log ((1 - p) / p * r) / (α⁻¹ ^ 2 - (r * α)⁻¹ ^ 2) =
      α ^ 2 * (2 * Real.log ((1 - p) / p * r) / (1⁻¹ ^ 2 - r⁻¹ ^ 2)) := by
    rw [hden]; field_simp [hα.ne']
  rw [thresholdDelta_def, thresholdDelta_def, mul_div_cancel_right₀ r hα.ne', div_one, hin,
    Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]

/-- Scale invariance of `q(p, α, β)`: `q(p, α, r * α) = q(p, 1, r)` for `α > 0`. -/
theorem classificationErrorLimit_scale {α : ℝ} (hα : 0 < α) (p r : ℝ) :
    classificationErrorLimit p α (r * α) = classificationErrorLimit p 1 r := by
  rw [classificationErrorLimit_def, classificationErrorLimit_def, thresholdDelta_scale hα,
    show α * thresholdDelta 1 r p / (α * √2) = thresholdDelta 1 r p / (1 * √2) by
      field_simp [hα.ne'], show α * thresholdDelta 1 r p / (r * α * √2) =
      thresholdDelta 1 r p / (r * √2) by
      rw [mul_comm r α, mul_assoc α r √2, mul_div_mul_left _ _ hα.ne']]

/-- **Limit 1 (`p → 0+`)**: for fixed `0 < α < β`, `lim_{p → 0+} q(p, α, β) = 0`. -/
theorem tendsto_classificationErrorLimit_p_zero {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    Tendsto (fun p ↦ classificationErrorLimit p α β) (𝓝[>] 0) (𝓝 0) := by
  have hβ : 0 < β := hα.trans hαβ
  have hdiff : 0 < α⁻¹ ^ 2 - β⁻¹ ^ 2 := by nlinarith [inv_strictAnti₀ hα hαβ, inv_pos.mpr hβ]
  have harg : Tendsto (fun p : ℝ ↦ (1 - p) / p * (β / α)) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.const_mul_atTop
      (by positivity : 0 < 1 / 2 * (β / α)))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num :
      (0 : ℝ) < 1 / 2))] with p hp0 hp_half
    exact (show 1 / 2 * (β / α) * p⁻¹ = 1 / 2 / p * (β / α) by ring).trans_le
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by linarith [Set.mem_Iio.mp hp_half]) (show (0 : ℝ) < p from hp0).le) (by positivity))
  have hδ : Tendsto (fun p ↦ thresholdDelta α β p / (α * √2)) (𝓝[>] 0) atTop := by
    simp_rw [thresholdDelta_def]; exact (Real.tendsto_sqrt_atTop.comp
      (((Real.tendsto_log_atTop.comp harg).const_mul_atTop two_pos).atTop_div_const
        hdiff)).atTop_div_const (by positivity)
  have hp0_lim : Tendsto (fun p : ℝ ↦ p) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun p : ℝ ↦
      p * (1 - TauCeti.Real.erfc (thresholdDelta α β p / (β * √2)))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm ?_
      (by simpa using hp0_lim.abs : Tendsto (fun p : ℝ ↦ |p|) (𝓝[>] 0) (𝓝 0))
    intro p; rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg p)
      (abs_le.mpr ⟨by linarith [TauCeti.Real.erfc_lt_two (thresholdDelta α β p / (β * √2))],
        by linarith [TauCeti.Real.erfc_pos (thresholdDelta α β p / (β * √2))]⟩)
  simpa [classificationErrorLimit_def, mul_zero] using (((tendsto_const_nhds (x := (1 : ℝ))).sub
    hp0_lim).mul (TauCeti.Real.tendsto_erfc_atTop.comp hδ)).add hsq
private lemma one_sub_inv_sq_pos {r : ℝ} (hr1 : 1 < r) : 0 < 1⁻¹ ^ 2 - r⁻¹ ^ 2 := by
  have := inv_lt_one_of_one_lt₀ hr1; rw [inv_one, one_pow]
  exact sub_pos.mpr (by nlinarith [inv_pos.mpr (zero_lt_one.trans hr1)])

/-- **Limit 2 (`β / α → +∞`)**: for fixed `α > 0` and `0 < p < 1`,
`lim_{r → +∞} q(p, α, r * α) = 0`. -/
theorem tendsto_classificationErrorLimit_ratio_atTop {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p)
    (hp1 : p < 1) : Tendsto (fun r ↦ classificationErrorLimit p α (r * α)) atTop (𝓝 0) := by
  simp_rw [classificationErrorLimit_scale hα]
  have hc_pos : 0 < (1 - p) / p := div_pos (by linarith) hp0
  have hδ1_atTop : Tendsto (fun r ↦ thresholdDelta 1 r p / (1 * √2)) atTop atTop := by
    simp_rw [thresholdDelta_def]; refine (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono' _ ?_
      ((Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc_pos)).const_mul_atTop
        two_pos))).atTop_div_const (by positivity)
    filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop (p / (1 - p))] with r hr1 hrp
    have hgt1 : 1 < (1 - p) / p * r := by
      rw [div_mul_eq_mul_div, one_lt_div hp0]; linarith [(div_lt_iff₀ (sub_pos.mpr hp1)).mp hrp]
    dsimp only [Function.comp_def, id_eq]; rw [div_one, le_div_iff₀ (one_sub_inv_sq_pos hr1)]
    simpa using mul_le_mul_of_nonneg_left (show 1⁻¹ ^ 2 - r⁻¹ ^ 2 ≤ 1 by norm_num; positivity)
      (mul_nonneg zero_le_two (Real.log_pos hgt1).le)
  have hδ2_zero : Tendsto (fun r ↦ thresholdDelta 1 r p / (r * √2)) atTop (𝓝 0) := by
    have hp1_zero : Tendsto (fun r : ℝ ↦ Real.log ((1 - p) / p) / (r ^ 2 - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add
        tendsto_const_nhds)
    have hp2_zero : Tendsto (fun r : ℝ ↦ Real.log r / (r ^ 2 - 1)) atTop (𝓝 0) :=
      squeeze_zero' (eventually_gt_atTop 1 |>.mono fun r hr1 ↦ div_nonneg (Real.log_pos hr1).le
        (by nlinarith)) (eventually_gt_atTop 1 |>.mono fun r hr1 ↦ (div_le_div_of_nonneg_right
          (Real.log_le_sub_one_of_pos (zero_lt_one.trans hr1)) (by nlinarith)).trans_eq (by
            rw [show r ^ 2 - 1 = (r - 1) * (r + 1) by ring, div_mul_eq_div_div,
              div_self (sub_ne_zero.mpr hr1.ne')]; rfl))
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    refine (by simpa [Real.sqrt_zero, add_div] using (hp1_zero.add hp2_zero).sqrt :
      Tendsto (fun r : ℝ ↦ Real.sqrt ((Real.log ((1 - p) / p) + Real.log r) / (r ^ 2 - 1)))
        atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with r hr1
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hinside : (Real.log ((1 - p) / p) + Real.log r) / (r ^ 2 - 1) =
        (2 * Real.log ((1 - p) / p * r) / (1⁻¹ ^ 2 - r⁻¹ ^ 2)) / (2 * r ^ 2) := by
      rw [Real.log_mul hc_pos.ne' hr_pos.ne']
      field_simp [hr_pos.ne', (show r ^ 2 - 1 ≠ 0 by nlinarith)]
    rw [thresholdDelta_def, div_one, hinside, Real.sqrt_div' _ (by positivity),
      Real.sqrt_mul zero_le_two, Real.sqrt_sq hr_pos.le, mul_comm √2 r]
  simpa [classificationErrorLimit_def, TauCeti.Real.erfc_zero, sub_self, mul_zero, add_zero] using
    ((tendsto_const_nhds (x := 1 - p)).mul (TauCeti.Real.tendsto_erfc_atTop.comp hδ1_atTop)).add
      ((tendsto_const_nhds (x := p)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((TauCeti.Real.continuous_erfc.tendsto 0).comp hδ2_zero)))

/-- **Limit 3 (`β / α → 1+`)**: for fixed `α > 0` and `0 < p ≤ 1 / 2`,
`lim_{r → 1+} q(p, α, r * α) = p`. -/
theorem tendsto_classificationErrorLimit_ratio_one {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p)
    (hp_half : p ≤ 1 / 2) :
    Tendsto (fun r ↦ classificationErrorLimit p α (r * α)) (𝓝[>] 1) (𝓝 p) := by
  simp_rw [classificationErrorLimit_scale hα]
  rcases hp_half.lt_or_eq with hp_lt | rfl
  · have hcp_pos : 0 < (1 - p) / p := div_pos (by linarith) hp0
    have hlog_pos : 0 < 2 * Real.log ((1 - p) / p) :=
      mul_pos two_pos (Real.log_pos ((one_lt_div hp0).mpr (by linarith)))
    have hden_zero : Tendsto (fun r : ℝ ↦ 1⁻¹ ^ 2 - r⁻¹ ^ 2) (𝓝[>] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (((continuousAt_inv₀ one_ne_zero).pow 2).tendsto.mono_left nhdsWithin_le_nhds)),
        eventually_mem_nhdsWithin.mono fun _ hr ↦ one_sub_inv_sq_pos hr⟩
    have hδ_atTop : Tendsto (fun r : ℝ ↦ thresholdDelta 1 r p) (𝓝[>] 1) atTop := by
      simp_rw [thresholdDelta_def]; refine Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono' _ ?_
        ((tendsto_inv_nhdsGT_zero.comp hden_zero).const_mul_atTop hlog_pos))
      filter_upwards [self_mem_nhdsWithin] with r hr1
      rw [div_one, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log hcp_pos (le_mul_of_one_le_right hcp_pos.le (le_of_lt hr1))) zero_le_two)
        (inv_nonneg.mpr (one_sub_inv_sq_pos hr1).le)
    have hδ2_atTop : Tendsto (fun r : ℝ ↦ thresholdDelta 1 r p / (r * √2)) (𝓝[>] 1) atTop := by
      refine tendsto_atTop_mono' _ ?_ (hδ_atTop.atTop_div_const (r := 2 * √2) (by positivity))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_lt_two)]
        with r hr1 hr2
      have hr_pos : 0 < r := zero_lt_one.trans hr1; rw [thresholdDelta_def]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_right (le_of_lt hr2) (Real.sqrt_nonneg 2))
    simpa [classificationErrorLimit_def] using
      ((tendsto_const_nhds (x := 1 - p)).mul (TauCeti.Real.tendsto_erfc_atTop.comp
        (hδ_atTop.atTop_div_const (show 0 < (1 : ℝ) * √2 by positivity)))).add
      ((tendsto_const_nhds (x := p)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (TauCeti.Real.tendsto_erfc_atTop.comp hδ2_atTop)))
  · have hslope_log : Tendsto (fun r : ℝ ↦ Real.log r / (r - 1)) (𝓝[>] 1) (𝓝 1) := by
      have h : Tendsto (fun r : ℝ ↦ slope Real.log 1 r) (𝓝[>] 1) (𝓝 (1 : ℝ)⁻¹) :=
        (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log one_ne_zero)).mono_left
          (nhdsWithin_mono 1 fun _ hr ↦ ne_of_gt (Set.mem_Ioi.mp hr))
      simpa [slope_def_field, inv_one] using h
    have hden_ratio : Tendsto (fun r : ℝ ↦ (r + 1) / r ^ 2) (𝓝[>] 1) (𝓝 2) := by
      have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using ((hid.add (tendsto_const_nhds
        (x := (1 : ℝ)))).div (hid.pow 2) (by norm_num)).congr (fun r ↦ Pi.div_apply _ _ r)
    have hδ_one : Tendsto (fun r : ℝ ↦ thresholdDelta 1 r (1 / 2)) (𝓝[>] 1) (𝓝 1) := by
      refine (by simpa [Real.sqrt_one] using (((tendsto_const_nhds (x := (2 : ℝ))).mul
          hslope_log).div hden_ratio two_ne_zero).sqrt : Tendsto (fun r : ℝ ↦ Real.sqrt
        (2 * (Real.log r / (r - 1)) / ((r + 1) / r ^ 2))) (𝓝[>] 1) (𝓝 1)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr1
      have hr_gt1 : 1 < r := Set.mem_Ioi.mp hr1; rw [thresholdDelta_def, div_one]; congr 1
      rw [show (1 - (1 / 2 : ℝ)) / (1 / 2) * r = r by ring, show 1⁻¹ ^ 2 - r⁻¹ ^ 2 =
        (r - 1) * (r + 1) / r ^ 2 by field_simp [(zero_lt_one.trans hr_gt1).ne']; ring]
      field_simp [(zero_lt_one.trans hr_gt1).ne', sub_ne_zero.mpr hr_gt1.ne',
        (by linarith : r + 1 ≠ 0)]
    have he1 : Tendsto (fun r ↦ TauCeti.Real.erfc (thresholdDelta 1 r (1 / 2) / (1 * √2)))
        (𝓝[>] 1) (𝓝 (TauCeti.Real.erfc (1 / √2))) :=
      (TauCeti.Real.continuous_erfc.tendsto _).comp (by simpa using hδ_one.div_const (1 * √2))
    have he2 : Tendsto (fun r ↦ TauCeti.Real.erfc (thresholdDelta 1 r (1 / 2) / (r * √2)))
        (𝓝[>] 1) (𝓝 (TauCeti.Real.erfc (1 / √2))) := by
      refine (TauCeti.Real.continuous_erfc.tendsto (1 / √2)).comp ?_
      simpa [one_mul] using (hδ_one.div ((tendsto_id.mono_left
        nhdsWithin_le_nhds).mul_const √2) (by positivity)).congr (fun r ↦ Pi.div_apply _ _ r)
    simpa [classificationErrorLimit_def, one_div, show (1 - (2⁻¹ : ℝ)) *
        TauCeti.Real.erfc (√2)⁻¹ + 2⁻¹ * (1 - TauCeti.Real.erfc (√2)⁻¹) = 2⁻¹ by ring] using
      ((tendsto_const_nhds (x := (1 : ℝ) - 1 / 2)).mul he1).add ((tendsto_const_nhds
        (x := (1 / 2 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub he2))

/-- Concrete joint non-vacuity witness (`α = 1`, `β = 2`, `p = 1/3`, `θ⋆ = 0`) satisfying the
hypotheses of `concentration2`, `tendsto_mlThetaN_ae_and_L2`, and
`tendsto_expected_hammingDist_mlOmegaN` simultaneously. -/
theorem joint_concentration_nonvacuity_example :
    ∃ (α β p θStar : ℝ), 0 < α ∧ α < β ∧ 0 < p ∧ p < 1 ∧ 1 < (1 - p) / p * (β / α) ∧
      IsProbabilityMeasure (jointSensorProductMeasure α β p θStar) ∧
      HasLaw obsAt (iidMixtureMeasure α β p θStar) (jointSensorProductMeasure α β p θStar) ∧
      (∀ N ≥ 1, Integrable (fun ω ↦ maxLocalMaxError N α β p θStar ω ^ 2)
        (iidMixtureMeasure α β p θStar)) ∧
      Tendsto (fun N ↦ ∫ ω, maxLocalMaxError N α β p θStar ω ^ 2
        ∂iidMixtureMeasure α β p θStar) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∫ s,
        (hammingDist (if 0 < N then
            mlOmegaN N α β p (fun i : Fin N ↦ obsAt s i.1) else fun _ ↦ α)
          (fun i : Fin N ↦ trueScaleAt s i.1) : ℝ) ∂jointSensorProductMeasure α β p θStar)
        atTop (𝓝 (classificationErrorLimit p α β)) := by
  have hc2 := concentration2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : 1 < (1 - 1 / 3 : ℝ) / (1 / 3) * (2 / 1)) 0
  have hc4 := tendsto_expected_hammingDist_mlOmegaN (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num : 1 < (1 - 1 / 3 : ℝ) / (1 / 3) * (2 / 1)) 0
  exact ⟨1, 2, 1 / 3, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    isProbabilityMeasure_jointSensorProductMeasure (by norm_num) (by norm_num),
    hasLaw_obsAt_jointSensorProductMeasure (by norm_num) (by norm_num), hc2.2.1, hc2.2.2, hc4.2⟩

end Papers.arxiv_1206_3793
