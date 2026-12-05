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

public import Papers.arxiv_1206_3793.Model

/-!
# Centralized IML/EM and Distributed Input Driven Consensus Algorithm (IA)

Formalizes Section 3.3 (IML and EM iterations), Section 4.1 (Input Driven Consensus Algorithm
(IA)), and Appendix A (Eq. (19)) of Fagnani, Fosson, and Ravazzi (`arXiv:1206.3793v1`).

## Main declarations

* `imlStep`, `emPosteriori`, `emStep`, `scaledLogLikelihood_imlStep_mono`, `emPosteriori_mem_Ioo`,
  `emStep_mem_range`: centralized IML and EM algorithms and monotonicity/convex-hull properties.
* `linearConsensusSeq`: general input-driven linear consensus recursion
  `x^{(t+1)} = (1 - γ^{(t)}) P x^{(t)} + γ^{(t)} u^{(t)}`.
* `iaState`, `muSeq`, `nuSeq`, `thetaHatSeq`, `omegaHatSeq`: IA updates
  `(μ^{(t)}, ν^{(t)}, θ̂^{(t)}, ω̂^{(t)})`.
* `muSeq_eq_linearConsensusSeq`, `nuSeq_eq_linearConsensusSeq`, `nuSeq_pos`, `nuSeq_le_inv_sq`,
  `abs_muSeq_le`, `abs_thetaHatSeq_le`, `sampleMean_nuSeq_succ`, `sampleMean_muSeq_succ`,
  `nuSeq_ge_min_pos`: uniform positivity, boundedness, and mean recursions for IA iterates.

## Source correspondence (`IDCAforARXIV.tex`, `arXiv:1206.3793v1`)

* Section 3.3: `imlStep`, `emPosteriori`, `emStep`,
  `scaledLogLikelihood_imlStep_mono`, `emPosteriori_mem_Ioo`, `emStep_mem_range`.
* Section 4.1 (Eqs. (12)–(13)):
  `iaState`, `muSeq`, `nuSeq`, `thetaHatSeq`, `omegaHatSeq`.
* Appendix A (Eq. (19)): `linearConsensusSeq`, `muSeq_eq_linearConsensusSeq`,
  `nuSeq_eq_linearConsensusSeq`.

## Formalization notes

* The proof of Lemma A.3 writes `\bar{ν}^{(t)} ≥ α^{-2}` for all `t > 0`, whereas
  `(1 / ω_i^2) ≥ β^{-2}` gives the asymptotic lower bound `β^{-2}` (while for every `t ≥ 1` and
  `γ^{(0)} > 0`, `ν_i^{(t)} ≥ min (γ^{(0)} / α^2) (1 / β^2) > 0`, proved in `nuSeq_ge_min_pos`).
-/

public section

namespace Papers.arxiv_1206_3793

open Finset ProbabilityTheory Real
open scoped Matrix

/-! ### 1. Centralized IML and EM iterations -/

section Centralized

/-- One step of the centralized Iterative Maximum Likelihood (IML) algorithm (Section 3.3). -/
noncomputable def imlStep {V : Type*} [Fintype V] (y : V → ℝ) (α β δ : ℝ) :
    ℕ → V → ℝ
  | 0, _ => α
  | t + 1, i => omegaHat y α β δ (thetaHat y (imlStep y α β δ t)) i

theorem imlStep_zero {V : Type*} [Fintype V] (y : V → ℝ) (α β δ : ℝ) (i : V) :
    imlStep y α β δ 0 i = α := by rfl

theorem imlStep_succ {V : Type*} [Fintype V] (y : V → ℝ) (α β δ : ℝ) (t : ℕ) (i : V) :
    imlStep y α β δ (t + 1) i = omegaHat y α β δ (thetaHat y (imlStep y α β δ t)) i := by rfl

theorem imlStep_mem {V : Type*} [Fintype V] (y : V → ℝ) (α β δ : ℝ) (t : ℕ) (i : V) :
    imlStep y α β δ t i = α ∨ imlStep y α β δ t i = β := by
  cases t with
  | zero => exact Or.inl rfl
  | succ t => exact omegaHat_mem y α β δ (thetaHat y (imlStep y α β δ t)) i

/-- Monotonic ascent of `L_N(θ^{(t)}, ω^{(t)})` along centralized IML steps. -/
theorem scaledLogLikelihood_imlStep_mono {V : Type*} [Fintype V] [Nonempty V] (y : V → ℝ)
    {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) (t : ℕ) :
    let δ := thresholdDelta α β p
    let θt := thetaHat y (imlStep y α β δ t)
    let θnext := thetaHat y (imlStep y α β δ (t + 1))
    scaledLogLikelihood y α β p θt (imlStep y α β δ t) ≤
      scaledLogLikelihood y α β p θnext (imlStep y α β δ (t + 1)) := by
  intro δ θt θnext
  have h1 : scaledLogLikelihood y α β p θt (imlStep y α β δ t) ≤
      scaledLogLikelihood y α β p θt (imlStep y α β δ (t + 1)) := by
    rw [show imlStep y α β δ (t + 1) = omegaHat y α β δ θt from
      funext (imlStep_succ y α β δ t)]
    exact omegaHat_isMaxOn y hα hαβ hp0 hp1 hp_thresh θt (imlStep_mem y α β δ t)
  have h2 : scaledLogLikelihood y α β p θt (imlStep y α β δ (t + 1)) ≤
      scaledLogLikelihood y α β p θnext (imlStep y α β δ (t + 1)) :=
    thetaHat_isMaxOn y hα hαβ hp0 hp1 (imlStep_mem y α β δ (t + 1)) θt
  exact h1.trans h2

/-- E-step posterior weight `q_i(θ) = P(ω_i = α | y_i, θ)` in the EM algorithm (Section 3.3). -/
noncomputable def emPosteriori (α β p θ y_i : ℝ) : ℝ :=
  ((1 - p) * gaussianDensityAt θ α y_i) /
    ((1 - p) * gaussianDensityAt θ α y_i + p * gaussianDensityAt θ β y_i)

theorem emPosteriori_def (α β p θ y_i : ℝ) :
    emPosteriori α β p θ y_i =
      ((1 - p) * gaussianDensityAt θ α y_i) /
        ((1 - p) * gaussianDensityAt θ α y_i + p * gaussianDensityAt θ β y_i) := by rfl

theorem emPosteriori_mem_Ioo {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1)
    (θ y_i : ℝ) : emPosteriori α β p θ y_i ∈ Set.Ioo 0 1 := by
  have ha : 0 < (1 - p) * gaussianDensityAt θ α y_i :=
    mul_pos (sub_pos.mpr hp1) (gaussianDensityAt_pos hα)
  have hb : 0 < p * gaussianDensityAt θ β y_i :=
    mul_pos hp0 (gaussianDensityAt_pos hβ)
  rw [emPosteriori_def, Set.mem_Ioo]
  exact ⟨div_pos ha (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr (by linarith)⟩

/-- One step of the centralized Expectation-Maximization (EM) algorithm (Section 3.3). -/
noncomputable def emStep {V : Type*} [Fintype V] (y : V → ℝ) (α β p : ℝ) (θ : ℝ) : ℝ :=
  (∑ j : V, y j * (emPosteriori α β p θ (y j) * α⁻¹ ^ 2 +
      (1 - emPosteriori α β p θ (y j)) * β⁻¹ ^ 2)) /
    (∑ j : V, (emPosteriori α β p θ (y j) * α⁻¹ ^ 2 +
      (1 - emPosteriori α β p θ (y j)) * β⁻¹ ^ 2))

theorem emStep_def {V : Type*} [Fintype V] (y : V → ℝ) (α β p θ : ℝ) :
    emStep y α β p θ =
      (∑ j : V, y j * (emPosteriori α β p θ (y j) * α⁻¹ ^ 2 +
          (1 - emPosteriori α β p θ (y j)) * β⁻¹ ^ 2)) /
        (∑ j : V, (emPosteriori α β p θ (y j) * α⁻¹ ^ 2 +
          (1 - emPosteriori α β p θ (y j)) * β⁻¹ ^ 2)) := by rfl

theorem emStep_mem_range {V : Type*} [Fintype V] [Nonempty V] (y : V → ℝ)
    {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) (θ : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty y ≤ emStep y α β p θ ∧
      emStep y α β p θ ≤ Finset.univ.sup' Finset.univ_nonempty y := by
  have hw_pos (j : V) :
      0 < emPosteriori α β p θ (y j) * α⁻¹ ^ 2 + (1 - emPosteriori α β p θ (y j)) * β⁻¹ ^ 2 := by
    obtain ⟨h0, h1⟩ := emPosteriori_mem_Ioo hα hβ hp0 hp1 θ (y j)
    exact add_pos (mul_pos h0 (pow_pos (inv_pos.mpr hα) 2))
      (mul_pos (sub_pos.mpr h1) (pow_pos (inv_pos.mpr hβ) 2))
  have hden : 0 < ∑ j : V, (emPosteriori α β p θ (y j) * α⁻¹ ^ 2 +
      (1 - emPosteriori α β p θ (y j)) * β⁻¹ ^ 2) :=
    Finset.sum_pos (fun j _ ↦ hw_pos j) Finset.univ_nonempty
  rw [emStep_def, le_div_iff₀ hden, div_le_iff₀ hden, Finset.mul_sum, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun j _ ↦ ?_
  · exact mul_le_mul_of_nonneg_right (Finset.inf'_le y (Finset.mem_univ j)) (hw_pos j).le
  · exact mul_le_mul_of_nonneg_right (Finset.le_sup' y (Finset.mem_univ j)) (hw_pos j).le

end Centralized

/-! ### 2. Distributed Input Driven Consensus Algorithm (IA) -/

section DistributedIA

/-- General input-driven linear consensus iteration
`x^{(t+1)} = (1 - γ^{(t)}) P x^{(t)} + γ^{(t)} u^{(t)}` (equation `sistemadinamico`). -/
noncomputable def linearConsensusSeq {V : Type*} [Fintype V] (P : Matrix V V ℝ)
    (γ : ℕ → ℝ) (u : ℕ → V → ℝ) (x₀ : V → ℝ) : ℕ → V → ℝ
  | 0 => x₀
  | t + 1 => (1 - γ t) • (P *ᵥ linearConsensusSeq P γ u x₀ t) + γ t • u t

theorem linearConsensusSeq_zero {V : Type*} [Fintype V] (P : Matrix V V ℝ)
    (γ : ℕ → ℝ) (u : ℕ → V → ℝ) (x₀ : V → ℝ) :
    linearConsensusSeq P γ u x₀ 0 = x₀ := by rfl

theorem linearConsensusSeq_succ {V : Type*} [Fintype V] (P : Matrix V V ℝ)
    (γ : ℕ → ℝ) (u : ℕ → V → ℝ) (x₀ : V → ℝ) (t : ℕ) :
    linearConsensusSeq P γ u x₀ (t + 1) =
      (1 - γ t) • (P *ᵥ linearConsensusSeq P γ u x₀ t) + γ t • u t := by rfl

/-- Joint state `(μ^{(t)}, ν^{(t)}, ω̂^{(t)})` of the Input Driven Consensus Algorithm (IA)
from Section 4.1 (Eqs. (12)–(13)). -/
noncomputable def iaState {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) : ℕ → (V → ℝ) × (V → ℝ) × (V → ℝ)
  | 0 => (0, 0, fun _ ↦ α)
  | t + 1 =>
    let st := iaState P γ y α β δ t
    let μ' : V → ℝ := fun i ↦
      (1 - γ t) * (P *ᵥ st.1) i + γ t * (y i / st.2.2 i ^ 2)
    let ν' : V → ℝ := fun i ↦
      (1 - γ t) * (P *ᵥ st.2.1) i + γ t * (1 / st.2.2 i ^ 2)
    let θ' : V → ℝ := fun i ↦ μ' i / ν' i
    let ω' : V → ℝ := fun i ↦ if |y i - θ' i| < δ then α else β
    (μ', ν', ω')

/-- IA numerator vector `μ^{(t)}` (equation `mu`). -/
noncomputable def muSeq {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) (t : ℕ) : V → ℝ :=
  (iaState P γ y α β δ t).1

/-- IA denominator vector `ν^{(t)}` (equation `nu`). -/
noncomputable def nuSeq {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) (t : ℕ) : V → ℝ :=
  (iaState P γ y α β δ t).2.1

/-- IA parameter estimate vector `θ̂^{(t)} = μ^{(t)} / ν^{(t)}` (equation `sys1`). -/
noncomputable def thetaHatSeq {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) (t : ℕ) (i : V) : ℝ :=
  muSeq P γ y α β δ t i / nuSeq P γ y α β δ t i

/-- IA classification vector `ω̂^{(t)}` (equation `sys`). -/
noncomputable def omegaHatSeq {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) (t : ℕ) : V → ℝ :=
  (iaState P γ y α β δ t).2.2

@[simp]
theorem muSeq_zero {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) : muSeq P γ y α β δ 0 = 0 := by rfl

@[simp]
theorem nuSeq_zero {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) : nuSeq P γ y α β δ 0 = 0 := by rfl

@[simp]
theorem omegaHatSeq_zero {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) (i : V) : omegaHatSeq P γ y α β δ 0 i = α := by rfl

theorem muSeq_succ {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) (t : ℕ) :
    muSeq P γ y α β δ (t + 1) =
      (1 - γ t) • (P *ᵥ muSeq P γ y α β δ t) +
        γ t • (fun i ↦ y i / omegaHatSeq P γ y α β δ t i ^ 2) := by rfl

theorem nuSeq_succ {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) (t : ℕ) :
    nuSeq P γ y α β δ (t + 1) =
      (1 - γ t) • (P *ᵥ nuSeq P γ y α β δ t) +
        γ t • (fun i ↦ 1 / omegaHatSeq P γ y α β δ t i ^ 2) := by rfl

theorem thetaHatSeq_def {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) (t : ℕ) (i : V) :
    thetaHatSeq P γ y α β δ t i = muSeq P γ y α β δ t i / nuSeq P γ y α β δ t i := by rfl

theorem omegaHatSeq_succ {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) (t : ℕ) (i : V) :
    omegaHatSeq P γ y α β δ (t + 1) i =
      if |y i - thetaHatSeq P γ y α β δ (t + 1) i| < δ then α else β := by rfl

theorem omegaHatSeq_mem {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) (t : ℕ) (i : V) :
    omegaHatSeq P γ y α β δ t i = α ∨ omegaHatSeq P γ y α β δ t i = β := by
  cases t with
  | zero => exact Or.inl (omegaHatSeq_zero P γ y α β δ i)
  | succ t =>
    rw [omegaHatSeq_succ]
    by_cases h : |y i - thetaHatSeq P γ y α β δ (t + 1) i| < δ <;> simp [h]

theorem muSeq_eq_linearConsensusSeq {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) :
    muSeq P γ y α β δ =
      linearConsensusSeq P γ (fun t i ↦ y i / omegaHatSeq P γ y α β δ t i ^ 2) 0 := by
  ext t i
  induction t generalizing i with
  | zero => simp [linearConsensusSeq_zero]
  | succ t ih =>
    rw [muSeq_succ, linearConsensusSeq_succ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih j]

theorem nuSeq_eq_linearConsensusSeq {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) :
    nuSeq P γ y α β δ =
      linearConsensusSeq P γ (fun t i ↦ 1 / omegaHatSeq P γ y α β δ t i ^ 2) 0 := by
  ext t i
  induction t generalizing i with
  | zero => simp [linearConsensusSeq_zero]
  | succ t ih =>
    rw [nuSeq_succ, linearConsensusSeq_succ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih j]

theorem nuSeq_pos {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hPs : P ∈ Matrix.rowStochastic ℝ V) {γ : ℕ → ℝ} (hγ : ∀ t, γ t ∈ Set.Ioo 0 1)
    (y : V → ℝ) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (δ : ℝ) (t : ℕ) (i : V) :
    0 < nuSeq P γ y α β δ (t + 1) i := by
  have hω_pos (s : ℕ) (j : V) : 0 < 1 / omegaHatSeq P γ y α β δ s j ^ 2 := by
    rcases omegaHatSeq_mem P γ y α β δ s j with h | h <;> rw [h]
    · exact one_div_pos.mpr (sq_pos_of_pos hα)
    · exact one_div_pos.mpr (sq_pos_of_pos (hα.trans hαβ))
  have hnonneg (s : ℕ) (j : V) : 0 ≤ nuSeq P γ y α β δ s j := by
    induction s generalizing j with
    | zero => simp
    | succ s ih =>
      rw [nuSeq_succ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hPmul : 0 ≤ (P *ᵥ nuSeq P γ y α β δ s) j :=
        Matrix.nonneg_mulVec_of_mem_rowStochastic hPs ih j
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hγ s).2.le) hPmul)
        (mul_nonneg (hγ s).1.le (hω_pos s j).le)
  rw [nuSeq_succ]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hPmul : 0 ≤ (P *ᵥ nuSeq P γ y α β δ t) i :=
    Matrix.nonneg_mulVec_of_mem_rowStochastic hPs (hnonneg t) i
  have h1 : 0 ≤ (1 - γ t) * (P *ᵥ nuSeq P γ y α β δ t) i :=
    mul_nonneg (sub_nonneg.mpr (hγ t).2.le) hPmul
  have h2 : 0 < γ t * (1 / omegaHatSeq P γ y α β δ t i ^ 2) :=
    mul_pos (hγ t).1 (hω_pos t i)
  linarith

/-- Uniform positive lower bound `min (γ 0 * α⁻¹ ^ 2) (β⁻¹ ^ 2) ≤ nuSeq ... (t + 1) i` for
every positive step `t + 1`. -/
theorem nuSeq_ge_min_pos {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hPs : P ∈ Matrix.rowStochastic ℝ V) {γ : ℕ → ℝ} (hγ : ∀ t, γ t ∈ Set.Ioo 0 1)
    (y : V → ℝ) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (δ : ℝ) (t : ℕ) (i : V) :
    min (γ 0 * α⁻¹ ^ 2) (β⁻¹ ^ 2) ≤ nuSeq P γ y α β δ (t + 1) i := by
  have hβ : 0 < β := hα.trans hαβ
  have hω_ge (s : ℕ) (j : V) : β⁻¹ ^ 2 ≤ 1 / omegaHatSeq P γ y α β δ s j ^ 2 := by
    rcases omegaHatSeq_mem P γ y α β δ s j with h | h <;> rw [h]
    · rw [one_div, inv_pow]; gcongr
    · rw [one_div, inv_pow]
  induction t generalizing i with
  | zero =>
    rw [nuSeq_succ]
    simp only [nuSeq_zero, Matrix.mulVec_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      mul_zero, zero_add, smul_eq_mul, omegaHatSeq_zero, one_div, inv_pow]
    exact min_le_left _ _
  | succ t ih =>
    rw [nuSeq_succ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set m := min (γ 0 * α⁻¹ ^ 2) (β⁻¹ ^ 2)
    have hPmul : m ≤ (P *ᵥ nuSeq P γ y α β δ (t + 1)) i := by
      calc m = (∑ j : V, P i j) * m := by rw [Matrix.sum_row_of_mem_rowStochastic hPs i, one_mul]
        _ = ∑ j : V, P i j * m := Finset.sum_mul ..
        _ ≤ ∑ j : V, P i j * nuSeq P γ y α β δ (t + 1) j := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (ih j) (Matrix.nonneg_of_mem_rowStochastic hPs)
    have h1 : (1 - γ (t + 1)) * m ≤ (1 - γ (t + 1)) * (P *ᵥ nuSeq P γ y α β δ (t + 1)) i :=
      mul_le_mul_of_nonneg_left hPmul (sub_nonneg.mpr (hγ (t + 1)).2.le)
    have h2 : γ (t + 1) * m ≤ γ (t + 1) * (1 / omegaHatSeq P γ y α β δ (t + 1) i ^ 2) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hω_ge (t + 1) i)) (hγ (t + 1)).1.le
    linarith

theorem nuSeq_le_inv_sq {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hPs : P ∈ Matrix.rowStochastic ℝ V) {γ : ℕ → ℝ} (hγ : ∀ t, γ t ∈ Set.Ioo 0 1)
    (y : V → ℝ) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (δ : ℝ) (t : ℕ) (i : V) :
    nuSeq P γ y α β δ t i ≤ α⁻¹ ^ 2 := by
  have hω_le (s : ℕ) (j : V) : 1 / omegaHatSeq P γ y α β δ s j ^ 2 ≤ α⁻¹ ^ 2 := by
    rcases omegaHatSeq_mem P γ y α β δ s j with h | h <;> rw [h]
    · rw [one_div, inv_pow]
    · rw [one_div, inv_pow]; gcongr
  induction t generalizing i with
  | zero => simp [sq_nonneg]
  | succ t ih =>
    rw [nuSeq_succ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hPmul : (P *ᵥ nuSeq P γ y α β δ t) i ≤ α⁻¹ ^ 2 := by
      calc (P *ᵥ nuSeq P γ y α β δ t) i
        _ = ∑ j : V, P i j * nuSeq P γ y α β δ t j := rfl
        _ ≤ ∑ j : V, P i j * α⁻¹ ^ 2 := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (ih j) (Matrix.nonneg_of_mem_rowStochastic hPs)
        _ = (∑ j : V, P i j) * α⁻¹ ^ 2 := (Finset.sum_mul ..).symm
        _ = α⁻¹ ^ 2 := by rw [Matrix.sum_row_of_mem_rowStochastic hPs i, one_mul]
    have h1 : (1 - γ t) * (P *ᵥ nuSeq P γ y α β δ t) i ≤ (1 - γ t) * α⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left hPmul (sub_nonneg.mpr (hγ t).2.le)
    have h2 : γ t * (1 / omegaHatSeq P γ y α β δ t i ^ 2) ≤ γ t * α⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (hω_le t i) (hγ t).1.le
    linarith

theorem abs_muSeq_le {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {P : Matrix V V ℝ}
    (hPs : P ∈ Matrix.rowStochastic ℝ V) {γ : ℕ → ℝ} (hγ : ∀ t, γ t ∈ Set.Ioo 0 1)
    (y : V → ℝ) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (δ : ℝ) (t : ℕ) (i : V) :
    |muSeq P γ y α β δ t i| ≤
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |y j|) * α⁻¹ ^ 2 := by
  set M := Finset.univ.sup' Finset.univ_nonempty fun j ↦ |y j|
  have hM : 0 ≤ M := (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |y j|)
    (Finset.mem_univ (Classical.arbitrary V)))
  have hω_le (s : ℕ) (j : V) : |y j / omegaHatSeq P γ y α β δ s j ^ 2| ≤ M * α⁻¹ ^ 2 := by
    rw [abs_div, abs_pow, sq_abs]
    have h1 : |y j| ≤ M := Finset.le_sup' (fun k ↦ |y k|) (Finset.mem_univ j)
    have h2 : α ^ 2 ≤ omegaHatSeq P γ y α β δ s j ^ 2 := by
      rcases omegaHatSeq_mem P γ y α β δ s j with h | h
      · rw [h]
      · rw [h]; nlinarith
    calc |y j| / omegaHatSeq P γ y α β δ s j ^ 2
      _ ≤ M / α ^ 2 := div_le_div₀ hM h1 (sq_pos_of_pos hα) h2
      _ = M * α⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow]
  induction t generalizing i with
  | zero => simp only [muSeq_zero, Pi.zero_apply, abs_zero]; positivity
  | succ t ih =>
    rw [muSeq_succ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hPmul : |(P *ᵥ muSeq P γ y α β δ t) i| ≤ M * α⁻¹ ^ 2 := by
      calc |∑ j : V, P i j * muSeq P γ y α β δ t j|
        _ ≤ ∑ j : V, |P i j * muSeq P γ y α β δ t j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : V, P i j * |muSeq P γ y α β δ t j| := Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hPs)]
        _ ≤ ∑ j : V, P i j * (M * α⁻¹ ^ 2) := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (ih j) (Matrix.nonneg_of_mem_rowStochastic hPs)
        _ = (∑ j : V, P i j) * (M * α⁻¹ ^ 2) := (Finset.sum_mul ..).symm
        _ = M * α⁻¹ ^ 2 := by rw [Matrix.sum_row_of_mem_rowStochastic hPs i, one_mul]
    calc |(1 - γ t) * (P *ᵥ muSeq P γ y α β δ t) i +
          γ t * (y i / omegaHatSeq P γ y α β δ t i ^ 2)|
      _ ≤ |(1 - γ t) * (P *ᵥ muSeq P γ y α β δ t) i| +
            |γ t * (y i / omegaHatSeq P γ y α β δ t i ^ 2)| := abs_add_le _ _
      _ = (1 - γ t) * |(P *ᵥ muSeq P γ y α β δ t) i| +
            γ t * |y i / omegaHatSeq P γ y α β δ t i ^ 2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hγ t).2.le),
            abs_of_nonneg (hγ t).1.le]
      _ ≤ (1 - γ t) * (M * α⁻¹ ^ 2) + γ t * (M * α⁻¹ ^ 2) := by
          gcongr
          · exact sub_nonneg.mpr (hγ t).2.le
          · exact (hγ t).1.le
          · exact hω_le t i
      _ = M * α⁻¹ ^ 2 := by ring

theorem sampleMean_nuSeq_succ {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) (t : ℕ) :
    sampleMean (nuSeq P γ y α β δ (t + 1)) =
      (1 - γ t) * sampleMean (nuSeq P γ y α β δ t) +
        γ t * sampleMean (fun i ↦ 1 / omegaHatSeq P γ y α β δ t i ^ 2) := by
  rw [nuSeq_succ, sampleMean_add, sampleMean_smul_eq, sampleMean_smul_eq,
    sampleMean_mulVec_of_rowStochastic_isSymm hPs hPsym]

theorem sampleMean_muSeq_succ {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm) (γ : ℕ → ℝ)
    (y : V → ℝ) (α β δ : ℝ) (t : ℕ) :
    sampleMean (muSeq P γ y α β δ (t + 1)) =
      (1 - γ t) * sampleMean (muSeq P γ y α β δ t) +
        γ t * sampleMean (fun i ↦ y i / omegaHatSeq P γ y α β δ t i ^ 2) := by
  rw [muSeq_succ, sampleMean_add, sampleMean_smul_eq, sampleMean_smul_eq,
    sampleMean_mulVec_of_rowStochastic_isSymm hPs hPsym]

end DistributedIA

end Papers.arxiv_1206_3793
