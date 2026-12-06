module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John E. Gray, Andrew Vogt, "The Mean:
   Axiomatics, Generalizations, Applications", arXiv:1210.3908 (v2),
   https://arxiv.org/abs/1210.3908. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.LiouvilleFlow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket

/-!
# State Space Theory, Statistical Observables, and Hamiltonian Liouville Flow

Formalization of Section 5 ("State Space Theory") of John E. Gray and Andrew Vogt,
*The Mean: Axiomatics, Generalizations, Applications* (`arXiv:1210.3908v2`).

## Main declarations

- **Deterministic state space and Heisenberg evolution**:
  - `heisenbergEvolve`: pullback evolution `f ↦ f ∘ T t` of a classical observable `f : S → ℝ`.
  - `heisenbergEvolve_zero`, `heisenbergEvolve_add`, `heisenbergEvolve_iterate_add`: semigroup
    and discrete-time composition laws.
  - `eq_iff_forall_observable_eq`: separation of deterministic states by classical observables.
- **Statistical state space and probability observables**:
  - `statExpectation`, `statMoment`, `statVariance`: mean `E_P(f)`, `k`-th moment `E_P(f^k)`,
    and variance `E_P((f - E_P(f))^2)` with respect to a probability measure `P` on `S`.
  - `integrable_of_bounded`: every bounded measurable observable is integrable for every
    probability measure.
  - `prob_observable_mem_eq_statExpectation`: recovery of `P(f ∈ A)` as `E_P(χ_A ∘ f)`.
  - `statVariance_eq_statMoment_two_sub_sq`: identity `Var_P(f) = E_P(f^2) - E_P(f)^2`.
- **Schrödinger evolution, duality, Dirac states, and densities**:
  - `schrodingerEvolve`, `schrodingerEvolve_apply`: pushforward evolution `P_t = (T_t)_* P`.
  - `statExpectation_schrodingerEvolve`: Schrödinger–Heisenberg duality
    `E_{P_t}(f) = E_P(f ∘ T_t)`.
  - `statExpectation_dirac`, `schrodingerEvolve_dirac`: Dirac delta embedding `s ↦ δ_s`
    recovering deterministic expectations and evolutions.
  - `schrodingerEvolve_withDensity_of_measurePreserving`: pushforward of a density `ρ dμ` under
    a measure-preserving measurable equivalence `e : S ≃ᵐ S` yields `(ρ ∘ e⁻¹) dμ`.
- **Hamiltonian mechanics, Poisson Lie algebra, and Liouville's theorem**:
  - `hamilton_equations_stdSymplectic`, `hamilton_equations_coord`: Hamilton's equations
    `dq_i/dt = ∂H/∂p_i`, `dp_i/dt = -∂H/∂q_i` on standard symplectic phase space `V × V` and
    `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`.
  - `hasDerivAt_comp_hamiltonianTrajectory`, `hasDerivAt_hamiltonian_comp_trajectory`:
    observable evolution `df/dt = [f, H]` and conservation of energy `dH/dt = 0`.
  - `poissonBracket_jacobi_at`, `poissonBracket_jacobi`, `stdSymplecticForm_poissonBracket_jacobi`:
    bilinearity, skew-symmetry, Leibniz rule, and Jacobi identity for `[f, g]` on `C^∞` observables.
  - `liouville_measurePreserving`, `liouville_measure_image`,
    `liouville_schrodingerEvolve_withDensity`: Liouville volume invariance and density transport.

## Source correspondence

From `main.tex` (`arXiv:1210.3908v2`, Section 5, lines 1061–1156):

- Deterministic state space `S`, evolution `T_t : S → S`, and observables `f : S → ℝ`
  (lines 1063–1078): `heisenbergEvolve`, `heisenbergEvolve_zero`, `heisenbergEvolve_add`,
  `eq_iff_forall_observable_eq`.
- Hamiltonian phase space `(q, p)`, Hamilton's equations, canonical observables, observable
  evolution `df/dt = [f, H]`, and Poisson Lie algebra (lines 1079–1106):
  `hamilton_equations_stdSymplectic`, `hamilton_equations_coord`,
  `stdSymplecticForm_poissonBracket_coord`, `posCoordObservable`, `momCoordObservable`,
  `angMomObservable`, `hasDerivAt_comp_hamiltonianTrajectory`,
  `hasDerivAt_hamiltonian_comp_trajectory`, `poissonBracket_jacobi`,
  `stdSymplecticForm_poissonBracket_jacobi`.
- Statistical state space of Borel probability measures `P`, expectations `E_P(f)`, moments,
  variance, and distribution recovery `P(f ∈ A) = E_P(χ_A ∘ f)` (lines 1107–1129):
  `statExpectation`, `statMoment`, `statVariance`, `prob_observable_mem_eq_statExpectation`,
  `statVariance_eq_statMoment_two_sub_sq`.
- Schrödinger measure evolution `P_t(A) = P(T_{-t}(A))`, duality `t ↦ E_{P_t}(f)`, Liouville
  measure invariance `λ(T_t(A)) = λ(A)`, density states `ρ(q, p) dλ`, and Dirac reduction
  `δ(q - q_0) δ(p - p_0)` (lines 1130–1155): `schrodingerEvolve`, `schrodingerEvolve_apply`,
  `statExpectation_schrodingerEvolve`, `statExpectation_dirac`, `schrodingerEvolve_dirac`,
  `schrodingerEvolve_withDensity_of_measurePreserving`, `liouville_measurePreserving`,
  `liouville_measure_image`, `liouville_schrodingerEvolve_withDensity`.
-/

public section

namespace Papers.arxiv_1210_3908

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Deterministic State Space and Heisenberg Evolution of Observables -/

section Deterministic

/-- Heisenberg evolution of a classical observable `f : S → ℝ` along a state evolution
`T : τ → S → S` at time `t : τ`, given by `(f ∘ T t) s = f (T t s)`. -/
def heisenbergEvolve {τ S : Type*} (T : τ → S → S) (t : τ) (f : S → ℝ) : S → ℝ :=
  f ∘ T t

theorem heisenbergEvolve_def {τ S : Type*} (T : τ → S → S) (t : τ) (f : S → ℝ) :
    heisenbergEvolve T t f = f ∘ T t := by rfl

@[simp, grind =]
theorem heisenbergEvolve_apply {τ S : Type*} (T : τ → S → S) (t : τ) (f : S → ℝ) (s : S) :
    heisenbergEvolve T t f s = f (T t s) := by rfl

/-- If `T 0 = id`, then Heisenberg evolution at time `0` fixes every observable. -/
theorem heisenbergEvolve_zero {τ S : Type*} [Zero τ] {T : τ → S → S}
    (h0 : T 0 = id) (f : S → ℝ) :
    heisenbergEvolve T 0 f = f := by
  simp [heisenbergEvolve_def, h0]

/-- Semigroup law for Heisenberg evolution: if `T (s + t) = T s ∘ T t`, then evolving an
observable by `s + t` equals evolving first by `s` and then by `t`. -/
theorem heisenbergEvolve_add {τ S : Type*} [Add τ] {T : τ → S → S}
    (hadd : ∀ s t, T (s + t) = T s ∘ T t) (s t : τ) (f : S → ℝ) :
    heisenbergEvolve T (s + t) f = heisenbergEvolve T t (heisenbergEvolve T s f) := by
  funext x
  simp [heisenbergEvolve_def, hadd]

/-- Discrete-time (`τ = ℕ`) Heisenberg evolution under iterates `n ↦ T₁^[n]` of a single-step
transition `T₁ : S → S`. -/
theorem heisenbergEvolve_iterate_add {S : Type*} (T₁ : S → S) (m n : ℕ) (f : S → ℝ) :
    heisenbergEvolve (fun k : ℕ ↦ T₁^[k]) (m + n) f =
      heisenbergEvolve (fun k : ℕ ↦ T₁^[k]) n
        (heisenbergEvolve (fun k : ℕ ↦ T₁^[k]) m f) :=
  heisenbergEvolve_add (fun a b ↦ Function.iterate_add T₁ a b) m n f

/-- Heisenberg evolution preserves constant observables. -/
@[simp]
theorem heisenbergEvolve_const {τ S : Type*} (T : τ → S → S) (t : τ) (c : ℝ) :
    heisenbergEvolve T t (fun _ ↦ c) = fun _ ↦ c := by rfl

/-- Heisenberg evolution is additive in the observable. -/
theorem heisenbergEvolve_add_fun {τ S : Type*} (T : τ → S → S) (t : τ) (f g : S → ℝ) :
    heisenbergEvolve T t (f + g) = heisenbergEvolve T t f + heisenbergEvolve T t g := by rfl

/-- Heisenberg evolution is homogeneous in the observable. -/
theorem heisenbergEvolve_smul {τ S : Type*} (T : τ → S → S) (t : τ) (c : ℝ) (f : S → ℝ) :
    heisenbergEvolve T t (c • f) = c • heisenbergEvolve T t f := by rfl

/-- Heisenberg evolution is multiplicative in the observable. -/
theorem heisenbergEvolve_mul {τ S : Type*} (T : τ → S → S) (t : τ) (f g : S → ℝ) :
    heisenbergEvolve T t (f * g) = heisenbergEvolve T t f * heisenbergEvolve T t g := by rfl

/-- Two deterministic states are identical if and only if every classical observable assigns them
the same value. -/
theorem eq_iff_forall_observable_eq {S : Type*} (s₁ s₂ : S) :
    s₁ = s₂ ↔ ∀ f : S → ℝ, f s₁ = f s₂ := by
  classical
  refine ⟨fun h f ↦ congrArg f h, fun h ↦ ?_⟩
  have h0 := h (fun s ↦ if s = s₁ then (1 : ℝ) else 0)
  by_cases hs : s₂ = s₁
  · exact hs.symm
  · simp [hs] at h0

end Deterministic

/-! ### 2. Statistical State Space, Moments, Variance, and Distribution Recovery -/

section Statistical

/-- Statistical expectation `E_P(f) = ∫ s, f s ∂P` of a real-valued observable `f : S → ℝ`
with respect to a measure `P` on state space `S`. -/
noncomputable def statExpectation {S : Type*} [MeasurableSpace S]
    (P : Measure S) (f : S → ℝ) : ℝ :=
  ∫ s, f s ∂P

theorem statExpectation_def {S : Type*} [MeasurableSpace S]
    (P : Measure S) (f : S → ℝ) :
    statExpectation P f = ∫ s, f s ∂P := by rfl

/-- The `k`-th statistical moment `E_P(f^k)` of an observable `f : S → ℝ` under `P`. -/
noncomputable def statMoment {S : Type*} [MeasurableSpace S]
    (P : Measure S) (f : S → ℝ) (k : ℕ) : ℝ :=
  statExpectation P (fun s ↦ f s ^ k)

theorem statMoment_def {S : Type*} [MeasurableSpace S]
    (P : Measure S) (f : S → ℝ) (k : ℕ) :
    statMoment P f k = statExpectation P (fun s ↦ f s ^ k) := by rfl

/-- The statistical variance `Var_P(f) = E_P((f - E_P(f))^2)` of an observable `f` under `P`. -/
noncomputable def statVariance {S : Type*} [MeasurableSpace S]
    (P : Measure S) (f : S → ℝ) : ℝ :=
  statExpectation P (fun s ↦ (f s - statExpectation P f) ^ 2)

theorem statVariance_def {S : Type*} [MeasurableSpace S]
    (P : Measure S) (f : S → ℝ) :
    statVariance P f = statExpectation P (fun s ↦ (f s - statExpectation P f) ^ 2) := by rfl

/-- Expectation of a constant observable `s ↦ c` under a probability measure `P` equals `c`. -/
@[simp]
theorem statExpectation_const {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] (c : ℝ) :
    statExpectation P (fun _ ↦ c) = c := by
  simp [statExpectation_def]

/-- Linearity of `statExpectation` under addition of integrable observables. -/
theorem statExpectation_add {S : Type*} [MeasurableSpace S]
    (P : Measure S) {f g : S → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    statExpectation P (f + g) = statExpectation P f + statExpectation P g :=
  integral_add hf hg

/-- Homogeneity of `statExpectation` under scalar multiplication. -/
theorem statExpectation_const_mul {S : Type*} [MeasurableSpace S]
    (P : Measure S) (c : ℝ) (f : S → ℝ) :
    statExpectation P (fun s ↦ c * f s) = c * statExpectation P f :=
  integral_const_mul c f

/-- Every bounded measurable observable is integrable with respect to every probability measure
(and in fact every finite measure). -/
theorem integrable_of_bounded {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsFiniteMeasure P] {f : S → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ s, |f s| ≤ C) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun s ↦ by
    simpa [Real.norm_eq_abs] using hC s)

/-- Recovery of event probabilities as expectations of indicator observables:
`P.real B = E_P(χ_B)` for any measurable subset `B ⊆ S`. -/
theorem prob_mem_eq_statExpectation {S : Type*} [MeasurableSpace S]
    (P : Measure S) {B : Set S} (hB : MeasurableSet B) :
    P.real B = statExpectation P (B.indicator 1) := by
  rw [statExpectation_def, integral_indicator_one hB, Measure.real]

/-- Recovery of the probability distribution of an observable `f` as a mean of an original
observable: `P.real (f ⁻¹' A) = E_P(χ_A ∘ f)` for any Borel subset `A ⊆ ℝ`. -/
theorem prob_observable_mem_eq_statExpectation {S : Type*} [MeasurableSpace S]
    (P : Measure S) {f : S → ℝ} (hf : Measurable f) {A : Set ℝ} (hA : MeasurableSet A) :
    P.real (f ⁻¹' A) = statExpectation P (A.indicator 1 ∘ f) := by
  have hind : (A.indicator (1 : ℝ → ℝ) ∘ f) = (f ⁻¹' A).indicator (1 : S → ℝ) := by
    funext s
    by_cases hs : f s ∈ A <;> simp [hs]
  rw [hind, ← prob_mem_eq_statExpectation P (hf hA)]

/-- The `0`-th moment under a probability measure equals `1`. -/
@[simp]
theorem statMoment_zero {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] (f : S → ℝ) :
    statMoment P f 0 = 1 := by
  simp [statMoment_def]

/-- The `1`-st moment equals the statistical expectation. -/
@[simp]
theorem statMoment_one {S : Type*} [MeasurableSpace S]
    (P : Measure S) (f : S → ℝ) :
    statMoment P f 1 = statExpectation P f := by
  simp [statMoment_def]

/-- Statistical variance is always nonnegative. -/
theorem statVariance_nonneg {S : Type*} [MeasurableSpace S]
    (P : Measure S) (f : S → ℝ) :
    0 ≤ statVariance P f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Variance identity `Var_P(f) = E_P(f^2) - E_P(f)^2` for any square-integrable observable `f`
with respect to a probability measure `P`. -/
theorem statVariance_eq_statMoment_two_sub_sq {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {f : S → ℝ}
    (hf : Integrable (fun s ↦ f s ^ 2) P) :
    statVariance P f = statMoment P f 2 - (statExpectation P f) ^ 2 := by
  by_cases hmeas : AEStronglyMeasurable f P
  · have hmem : MemLp f 2 P :=
      (memLp_two_iff_integrable_sq hmeas).2 (by simpa [Real.norm_eq_abs] using hf)
    have hf₁ : Integrable f P := hmem.integrable one_le_two
    set μ : ℝ := statExpectation P f
    have hlin : Integrable (fun s ↦ 2 * μ * f s) P := hf₁.const_mul (2 * μ)
    have hconst : Integrable (fun _ : S ↦ μ ^ 2) P := integrable_const (μ ^ 2)
    have hadd1 : ∫ s, ((f s ^ 2 - 2 * μ * f s) + μ ^ 2) ∂P =
        (∫ s, (f s ^ 2 - 2 * μ * f s) ∂P) + ∫ _ : S, μ ^ 2 ∂P :=
      integral_add (hf.sub hlin) hconst
    have hsub1 : ∫ s, (f s ^ 2 - 2 * μ * f s) ∂P =
        (∫ s, f s ^ 2 ∂P) - ∫ s, 2 * μ * f s ∂P :=
      integral_sub hf hlin
    have hmul1 : ∫ s, 2 * μ * f s ∂P = 2 * μ * ∫ s, f s ∂P :=
      integral_const_mul (2 * μ) f
    have hc1 : ∫ _ : S, μ ^ 2 ∂P = μ ^ 2 := by simp
    rw [statVariance_def, statMoment_def]
    change ∫ s, (f s - μ) ^ 2 ∂P = (∫ s, f s ^ 2 ∂P) - μ ^ 2
    have hfun : (fun s ↦ (f s - μ) ^ 2) = fun s ↦ (f s ^ 2 - 2 * μ * f s) + μ ^ 2 := by
      funext s; ring
    rw [hfun, hadd1, hsub1, hmul1, hc1]
    change (∫ s, f s ^ 2 ∂P) - 2 * μ * μ + μ ^ 2 = (∫ s, f s ^ 2 ∂P) - μ ^ 2
    ring
  · have hzero : statExpectation P f = 0 :=
      integral_non_aestronglyMeasurable hmeas
    simp [statVariance_def, statMoment_def, hzero]

end Statistical

/-! ### 3. Schrödinger Evolution of Measures, Duality, Dirac States, and Densities -/

section SchrodingerDuality

/-- Schrödinger evolution `P_t = (T_t)_* P` of a probability measure `P` on `S` induced by
a deterministic state evolution `T : τ → S → S`. -/
noncomputable def schrodingerEvolve {τ S : Type*} [MeasurableSpace S]
    (T : τ → S → S) (t : τ) (P : Measure S) : Measure S :=
  P.map (T t)

theorem schrodingerEvolve_def {τ S : Type*} [MeasurableSpace S]
    (T : τ → S → S) (t : τ) (P : Measure S) :
    schrodingerEvolve T t P = P.map (T t) := by rfl

/-- Evaluation of the evolved measure `P_t` on a measurable event `A`: `P_t(A) = P(T_t⁻¹(A))`. -/
theorem schrodingerEvolve_apply {τ S : Type*} [MeasurableSpace S]
    {T : τ → S → S} {t : τ} (hT : Measurable (T t))
    (P : Measure S) {A : Set S} (hA : MeasurableSet A) :
    schrodingerEvolve T t P A = P (T t ⁻¹' A) :=
  Measure.map_apply hT hA

/-- Schrödinger evolution preserves the class of probability measures whenever `T t` is
`P`-a.e. measurable. -/
theorem isProbabilityMeasure_schrodingerEvolve {τ S : Type*} [MeasurableSpace S]
    {T : τ → S → S} {t : τ} (P : Measure S) [IsProbabilityMeasure P]
    (hT : AEMeasurable (T t) P) :
    IsProbabilityMeasure (schrodingerEvolve T t P) :=
  ⟨by
    rw [schrodingerEvolve_def, Measure.map_apply_of_aemeasurable hT MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

/-- If `T 0 = id`, then Schrödinger evolution at time `0` fixes every measure `P`. -/
theorem schrodingerEvolve_zero {τ S : Type*} [MeasurableSpace S] [Zero τ]
    {T : τ → S → S} (h0 : T 0 = id) (P : Measure S) :
    schrodingerEvolve T 0 P = P := by
  simp [schrodingerEvolve_def, h0]

/-- Semigroup law for Schrödinger evolution: if `T (s + t) = T s ∘ T t` with measurable maps,
then `P_{s+t}` equals evolving `P_t` by `T_s`. -/
theorem schrodingerEvolve_add {τ S : Type*} [MeasurableSpace S] [Add τ]
    {T : τ → S → S} (hadd : ∀ s t, T (s + t) = T s ∘ T t)
    {s t : τ} (hs : Measurable (T s)) (ht : Measurable (T t)) (P : Measure S) :
    schrodingerEvolve T (s + t) P = schrodingerEvolve T s (schrodingerEvolve T t P) := by
  rw [schrodingerEvolve_def, hadd s t, ← Measure.map_map hs ht]
  rfl

/-- **Schrödinger–Heisenberg duality:** the expectation of an observable `f` with respect to
the evolved state `P_t` equals the expectation of the evolved observable `f ∘ T_t` with respect
to the initial state `P`: `E_{P_t}(f) = E_P(f ∘ T_t)`. -/
theorem statExpectation_schrodingerEvolve {τ S : Type*} [MeasurableSpace S]
    {T : τ → S → S} {t : τ} {P : Measure S} (hT : AEMeasurable (T t) P)
    {f : S → ℝ} (hf : AEStronglyMeasurable f (P.map (T t))) :
    statExpectation (schrodingerEvolve T t P) f = statExpectation P (heisenbergEvolve T t f) :=
  integral_map hT hf

/-- **Dirac embedding of deterministic states:** the statistical expectation under the point
mass `δ_s` recovers the deterministic observable evaluation `f(s)`. -/
@[simp]
theorem statExpectation_dirac {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (s : S) (f : S → ℝ) :
    statExpectation (Measure.dirac s) f = f s :=
  integral_dirac f s

/-- **Dirac reduction of Schrödinger evolution:** pushing forward the point mass `δ_s` along
`T_t` yields the point mass `δ_{T_t(s)}`. -/
@[simp]
theorem schrodingerEvolve_dirac {τ S : Type*} [MeasurableSpace S]
    {T : τ → S → S} {t : τ} (hT : Measurable (T t)) (s : S) :
    schrodingerEvolve T t (Measure.dirac s) = Measure.dirac (T t s) := by
  refine Measure.ext fun A hA ↦ ?_
  rw [schrodingerEvolve_def, Measure.map_apply hT hA, Measure.dirac_apply' _ hA,
    Measure.dirac_apply' _ (hT hA)]
  rfl

/-- **Pushforward of a density state under a measure-preserving equivalence:** if `e : S ≃ᵐ S`
preserves a reference measure `μ`, then pushing forward `P = μ.withDensity ρ` along `e` yields
`μ.withDensity (ρ ∘ e.symm)`. -/
theorem schrodingerEvolve_withDensity_of_measurePreserving {S : Type*} [MeasurableSpace S]
    {μ : Measure S} (e : S ≃ᵐ S) (he : MeasurePreserving e μ μ)
    {ρ : S → ℝ≥0∞} (hρ : Measurable ρ) :
    (μ.withDensity ρ).map e = μ.withDensity (ρ ∘ e.symm) := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply e.measurable hA, withDensity_apply _ (e.measurable hA),
    withDensity_apply _ hA]
  conv_rhs => rw [← he.map_eq]
  rw [setLIntegral_map hA (hρ.comp e.symm.measurable) e.measurable]
  refine setLIntegral_congr_fun (e.measurable hA) fun x _ ↦ ?_
  simp

end SchrodingerDuality

/-! ### 4. Hamiltonian Mechanics on Standard Symplectic Phase Space `V × V` -/

section HamiltonianMechanics

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Hamilton's equations on standard symplectic phase space `V × V`:** if `H : V × V → ℝ` has
partial gradients `(∇_q H, ∇_p H) = (gradQ, gradP)` at `(q, p)`, then its Hamiltonian vector
field at `(q, p)` is `(gradP, -gradQ)`. -/
theorem hamilton_equations_stdSymplectic {H : V × V → ℝ} {q p gradQ gradP : V}
    (hH : HasFDerivAt H ((innerSL ℝ gradQ).coprod (innerSL ℝ gradP)) (q, p)) :
    (TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H (q, p) = (gradP, -gradQ) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField hH

/-- **Hamilton's equations along a phase-space trajectory:** if `γ : ℝ → V × V` is an integral
curve of the Hamiltonian vector field of `H` at time `t` and `H` has partial gradients
`(gradQ, gradP)` at `γ t`, then `dq/dt = gradP` and `dp/dt = -gradQ`. -/
theorem hasDerivAt_fst_snd_of_hamiltonianTrajectory
    {H : V × V → ℝ} {γ : ℝ → V × V} {t : ℝ} {gradQ gradP : V}
    (hγ : HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H (γ t)) t)
    (hH : HasFDerivAt H ((innerSL ℝ gradQ).coprod (innerSL ℝ gradP)) (γ t)) :
    HasDerivAt (fun s ↦ (γ s).1) gradP t ∧
      HasDerivAt (fun s ↦ (γ s).2) (-gradQ) t := by
  have hvec : (TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H (γ t) =
      (gradP, -gradQ) := by
    rcases hp : γ t with ⟨q, p⟩
    rw [hp] at hH
    exact hamilton_equations_stdSymplectic hH
  rw [hvec] at hγ
  exact ⟨hγ.fst, hγ.snd⟩

/-- **Coordinate form of Hamilton's equations on `EuclideanSpace ℝ (Fin n)` phase space:**
for `i : Fin n`, `dq_i/dt = gradP i` and `dp_i/dt = -gradQ i`, where `gradP i` and `gradQ i`
coincide with the partial derivatives of `H` in the `i`-th coordinate directions. -/
theorem hamilton_equations_coord {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {t : ℝ}
    {gradQ gradP : EuclideanSpace ℝ (Fin n)}
    (hγ : HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField
        H (γ t)) t)
    (hH : HasFDerivAt H ((innerSL ℝ gradQ).coprod (innerSL ℝ gradP)) (γ t))
    (i : Fin n) :
    HasDerivAt (fun s ↦ (γ s).1 i) (gradP i) t ∧
      HasDerivAt (fun s ↦ (γ s).2 i) (-gradQ i) t ∧
      gradQ i = fderiv ℝ H (γ t) (EuclideanSpace.single i 1, 0) ∧
      gradP i = fderiv ℝ H (γ t) (0, EuclideanSpace.single i 1) := by
  obtain ⟨hq, hp⟩ := hasDerivAt_fst_snd_of_hamiltonianTrajectory hγ hH
  let π : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i
  have hq_i : HasDerivAt (fun s ↦ (γ s).1 i) (gradP i) t :=
    π.hasFDerivAt.comp_hasDerivAt t hq
  have hp_i : HasDerivAt (fun s ↦ (γ s).2 i) (-gradQ i) t :=
    π.hasFDerivAt.comp_hasDerivAt t hp
  refine ⟨hq_i, hp_i, ?_, ?_⟩
  · rw [hH.fderiv]
    simp [EuclideanSpace.inner_single_right]
  · rw [hH.fderiv]
    simp [EuclideanSpace.inner_single_right]

/-- **Coordinate formula for the Poisson bracket on `EuclideanSpace ℝ (Fin n)` phase space:**
`[F, H](x) = ∑ i : Fin n, (∂F/∂q_i * ∂H/∂p_i - ∂F/∂p_i * ∂H/∂q_i)`. -/
theorem stdSymplecticForm_poissonBracket_coord {n : ℕ}
    {F H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {gradQF gradPF gradQH gradPH : EuclideanSpace ℝ (Fin n)}
    (hF : HasFDerivAt F ((innerSL ℝ gradQF).coprod (innerSL ℝ gradPF)) x)
    (hH : HasFDerivAt H ((innerSL ℝ gradQH).coprod (innerSL ℝ gradPH)) x) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).poissonBracket F H x =
      ∑ i : Fin n, (gradQF i * gradPH i - gradPF i * gradQH i) := by
  rw [TauCeti.stdSymplecticForm_poissonBracket hF hH,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

/-- Position coordinate observable `q_i` on `EuclideanSpace ℝ (Fin n)` phase space. -/
def posCoordObservable {n : ℕ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  x.1 i

/-- Momentum coordinate observable `p_i` on `EuclideanSpace ℝ (Fin n)` phase space. -/
def momCoordObservable {n : ℕ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  x.2 i

/-- Angular momentum observable `L_{ij}(q, p) = q_i p_j - q_j p_i` on
`EuclideanSpace ℝ (Fin n)` phase space. -/
def angMomObservable {n : ℕ} (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  x.1 i * x.2 j - x.1 j * x.2 i

/-- Canonical Poisson bracket relation `[q_i, p_j] = δ_{ij}`. -/
@[simp]
theorem stdSymplecticForm_poissonBracket_pos_mom {n : ℕ} (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).poissonBracket
      (posCoordObservable i) (momCoordObservable j) x = if i = j then 1 else 0 := by
  let πi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj (2 : ENNReal) (fun _ : Fin n ↦ ℝ) i
  let πj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj (2 : ENNReal) (fun _ : Fin n ↦ ℝ) j
  have hq : HasFDerivAt (posCoordObservable i)
      ((innerSL ℝ (EuclideanSpace.single i 1)).coprod (innerSL ℝ 0)) x := by
    have hp : HasFDerivAt (posCoordObservable i)
        (πi.comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) x :=
      πi.hasFDerivAt.comp x hasFDerivAt_fst
    refine hp.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp [πi, EuclideanSpace.inner_single_left]
  have hp : HasFDerivAt (momCoordObservable j)
      ((innerSL ℝ 0).coprod (innerSL ℝ (EuclideanSpace.single j 1))) x := by
    have hm : HasFDerivAt (momCoordObservable j)
        (πj.comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) x :=
      πj.hasFDerivAt.comp x hasFDerivAt_snd
    refine hm.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp [πj, EuclideanSpace.inner_single_left]
  rw [TauCeti.stdSymplecticForm_poissonBracket hq hp]
  simp [EuclideanSpace.inner_single_left, eq_comm]

/-- **Observable evolution along a Hamiltonian trajectory:** if `γ` solves Hamilton's equations
for `H` at time `t` and `f` is differentiable at `γ t`, then `d(f ∘ γ)/dt = [f, H](γ t)`. -/
theorem hasDerivAt_comp_hamiltonianTrajectory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ω : TauCeti.SymplecticForm E) {H f : E → ℝ} {γ : ℝ → E} {t : ℝ}
    (hγ : HasDerivAt γ (ω.hamiltonianVectorField H (γ t)) t)
    (hf : DifferentiableAt ℝ f (γ t)) :
    HasDerivAt (fun s ↦ f (γ s)) (ω.poissonBracket f H (γ t)) t := by
  rw [ω.poissonBracket_eq_fderiv f H (γ t)]
  exact hf.hasFDerivAt.comp_hasDerivAt t hγ

/-- **Observable evolution along a global standard Hamiltonian flow:** for
`Φ = ω₀.hamiltonianFlow H hX`, `d(f ∘ Φ_t(x))/dt = [f, H](Φ_t(x))` whenever `f` is
differentiable at `Φ_t(x)`. -/
theorem hasDerivAt_stdHamiltonianFlow_comp
    {H f : V × V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K ((TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H))
    (x : V × V) (t : ℝ)
    (hf : DifferentiableAt ℝ f ((TauCeti.stdSymplecticForm (V := V)).hamiltonianFlow H hX t x)) :
    HasDerivAt (fun s ↦ f ((TauCeti.stdSymplecticForm (V := V)).hamiltonianFlow H hX s x))
      ((TauCeti.stdSymplecticForm (V := V)).poissonBracket f H
        ((TauCeti.stdSymplecticForm (V := V)).hamiltonianFlow H hX t x)) t :=
  hasDerivAt_comp_hamiltonianTrajectory (TauCeti.stdSymplecticForm (V := V))
    ((TauCeti.stdSymplecticForm (V := V)).hasDerivAt_hamiltonianFlow H hX x t) hf

/-- **Conservation of energy along a Hamiltonian trajectory:** `d(H ∘ γ)/dt = 0`. -/
theorem hasDerivAt_hamiltonian_comp_trajectory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ω : TauCeti.SymplecticForm E) {H : E → ℝ} {γ : ℝ → E} {t : ℝ}
    (hγ : HasDerivAt γ (ω.hamiltonianVectorField H (γ t)) t)
    (hH : DifferentiableAt ℝ H (γ t)) :
    HasDerivAt (fun s ↦ H (γ s)) 0 t := by
  simpa only [ω.poissonBracket_self H (γ t)] using
    hasDerivAt_comp_hamiltonianTrajectory ω hγ hH

/-- Conservation of energy along a global standard Hamiltonian flow. -/
theorem stdHamiltonianFlow_conserves
    {H : V × V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K ((TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H))
    (t : ℝ) (x : V × V) :
    H ((TauCeti.stdSymplecticForm (V := V)).hamiltonianFlow H hX t x) = H x :=
  (TauCeti.stdSymplecticForm (V := V)).hamiltonianFlow_conserves H hX t x

end HamiltonianMechanics

/-! ### 5. Poisson Bracket Lie Algebra Structure and Jacobi Identity -/

section PoissonLieAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Skew-symmetry of the Poisson bracket: `[f, g] = -[g, f]`. -/
theorem poissonBracket_skew (ω : TauCeti.SymplecticForm E) (f g : E → ℝ) (x : E) :
    ω.poissonBracket f g x = -ω.poissonBracket g f x :=
  neg_eq_iff_eq_neg.mp (ω.neg_poissonBracket g f x)

/-- Left additivity of the Poisson bracket at a point of differentiability. -/
theorem poissonBracket_add_left (ω : TauCeti.SymplecticForm E) {f₁ f₂ : E → ℝ} (g : E → ℝ)
    {x : E} (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    ω.poissonBracket (f₁ + f₂) g x = ω.poissonBracket f₁ g x + ω.poissonBracket f₂ g x := by
  rw [ω.poissonBracket_eq_fderiv, ω.poissonBracket_eq_fderiv, ω.poissonBracket_eq_fderiv,
    (hf₁.hasFDerivAt.add hf₂.hasFDerivAt).fderiv]
  simp only [add_apply]

/-- Right additivity of the Poisson bracket at a point of differentiability. -/
theorem poissonBracket_add_right (ω : TauCeti.SymplecticForm E) (f : E → ℝ) {g₁ g₂ : E → ℝ}
    {x : E} (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    ω.poissonBracket f (g₁ + g₂) x = ω.poissonBracket f g₁ x + ω.poissonBracket f g₂ x := by
  rw [poissonBracket_skew ω f (g₁ + g₂) x, poissonBracket_add_left ω f hg₁ hg₂,
    poissonBracket_skew ω f g₁ x, poissonBracket_skew ω f g₂ x]
  ring

/-- Leibniz derivation rule in the first argument: `[f₁ * f₂, g] = f₁ * [f₂, g] + [f₁, g] * f₂`. -/
theorem poissonBracket_mul_left (ω : TauCeti.SymplecticForm E) {f₁ f₂ : E → ℝ} (g : E → ℝ)
    {x : E} (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    ω.poissonBracket (f₁ * f₂) g x =
      f₁ x * ω.poissonBracket f₂ g x + ω.poissonBracket f₁ g x * f₂ x := by
  rw [ω.poissonBracket_eq_fderiv, ω.poissonBracket_eq_fderiv, ω.poissonBracket_eq_fderiv,
    (hf₁.hasFDerivAt.mul hf₂.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Leibniz derivation rule in the second argument: `[f, g₁ * g₂] = g₁ * [f, g₂] + [f, g₁] * g₂`. -/
theorem poissonBracket_mul_right (ω : TauCeti.SymplecticForm E) (f : E → ℝ) {g₁ g₂ : E → ℝ}
    {x : E} (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    ω.poissonBracket f (g₁ * g₂) x =
      g₁ x * ω.poissonBracket f g₂ x + ω.poissonBracket f g₁ x * g₂ x := by
  rw [poissonBracket_skew ω f (g₁ * g₂) x, poissonBracket_mul_left ω f hg₁ hg₂,
    poissonBracket_skew ω f g₂ x, poissonBracket_skew ω f g₁ x]
  ring

private lemma differentiableAt_hamiltonianVectorField_of_contDiffAt
    (ω : TauCeti.SymplecticForm E) {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (ω.hamiltonianVectorField f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hX : ω.hamiltonianVectorField f =
      ω.toBilinForm.toContinuousBilinearMap.inverse ∘ fderiv ℝ f :=
    funext (ω.hamiltonianVectorField_def f)
  rw [hX]
  exact ω.toBilinForm.toContinuousBilinearMap.inverse.differentiableAt.comp x hd

/-- **Lie algebra homomorphism property of Hamiltonian vector fields:** for `C²` functions `f, g`
at `x`, the Hamiltonian vector field of `[f, g]` is `dX_f(x)(X_g(x)) - dX_g(x)(X_f(x))`
(the negative Lie bracket `-[X_f, X_g]`). -/
theorem hamiltonianVectorField_poissonBracket_eq (ω : TauCeti.SymplecticForm E)
    {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ω.hamiltonianVectorField (ω.poissonBracket f g) x =
      fderiv ℝ (ω.hamiltonianVectorField f) x (ω.hamiltonianVectorField g x) -
        fderiv ℝ (ω.hamiltonianVectorField g) x (ω.hamiltonianVectorField f x) := by
  have hXf := differentiableAt_hamiltonianVectorField_of_contDiffAt ω hf
  have hXg := differentiableAt_hamiltonianVectorField_of_contDiffAt ω hg
  rw [eq_comm, ω.eq_hamiltonianVectorField_iff]
  intro v
  let B : E →L[ℝ] E →L[ℝ] ℝ := ω.toBilinForm.toContinuousBilinearMap
  have hderiv := ((B.isBoundedBilinearMap.hasFDerivAt
    (ω.hamiltonianVectorField f x, ω.hamiltonianVectorField g x)).comp x
    (hXf.hasFDerivAt.prodMk hXg.hasFDerivAt)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ω.poissonBracket_def f g y)
  rw [hderiv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply,
    ContinuousLinearMap.prod_apply]
  change ω (fderiv ℝ (ω.hamiltonianVectorField f) x (ω.hamiltonianVectorField g x) -
      fderiv ℝ (ω.hamiltonianVectorField g) x (ω.hamiltonianVectorField f x)) v =
    B (ω.hamiltonianVectorField f x) (fderiv ℝ (ω.hamiltonianVectorField g) x v) +
      B (fderiv ℝ (ω.hamiltonianVectorField f) x v) (ω.hamiltonianVectorField g x)
  have h1 : B (fderiv ℝ (ω.hamiltonianVectorField f) x v) (ω.hamiltonianVectorField g x) =
      -ω v (fderiv ℝ (ω.hamiltonianVectorField f) x (ω.hamiltonianVectorField g x)) := by
    have hsym := ω.apply_fderiv_hamiltonianVectorField_add hf v (ω.hamiltonianVectorField g x)
    linarith [show B (fderiv ℝ (ω.hamiltonianVectorField f) x v) (ω.hamiltonianVectorField g x) =
      ω (fderiv ℝ (ω.hamiltonianVectorField f) x v) (ω.hamiltonianVectorField g x) from rfl]
  have h2 : B (ω.hamiltonianVectorField f x) (fderiv ℝ (ω.hamiltonianVectorField g) x v) =
      -ω (fderiv ℝ (ω.hamiltonianVectorField g) x (ω.hamiltonianVectorField f x)) v := by
    have hsym := ω.apply_fderiv_hamiltonianVectorField_add hg (ω.hamiltonianVectorField f x) v
    have hval : B (ω.hamiltonianVectorField f x) (fderiv ℝ (ω.hamiltonianVectorField g) x v) =
        ω (ω.hamiltonianVectorField f x) (fderiv ℝ (ω.hamiltonianVectorField g) x v) := rfl
    linarith [hval, hsym]
  rw [h1, h2]
  change (ω.toBilinForm
      (fderiv ℝ (ω.hamiltonianVectorField f) x (ω.hamiltonianVectorField g x) -
        fderiv ℝ (ω.hamiltonianVectorField g) x (ω.hamiltonianVectorField f x))) v = _
  rw [map_sub, LinearMap.sub_apply]
  linarith [ω.neg_eq v (fderiv ℝ (ω.hamiltonianVectorField f) x (ω.hamiltonianVectorField g x))]

/-- **Pointwise Jacobi identity for the Poisson bracket:** for `C²` functions `f, g, h` at `x`,
`[f, [g, h]](x) + [g, [h, f]](x) + [h, [f, g]](x) = 0`. -/
theorem poissonBracket_jacobi_at (ω : TauCeti.SymplecticForm E)
    {f g h : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    ω.poissonBracket f (ω.poissonBracket g h) x +
      ω.poissonBracket g (ω.poissonBracket h f) x +
      ω.poissonBracket h (ω.poissonBracket f g) x = 0 := by
  have hterm : ∀ {u v w : E → ℝ},
      ContDiffAt ℝ 2 u x → ContDiffAt ℝ 2 v x → ContDiffAt ℝ 2 w x →
      ω.poissonBracket u (ω.poissonBracket v w) x =
        fderiv ℝ (fderiv ℝ w) x (ω.hamiltonianVectorField v x)
            (ω.hamiltonianVectorField u x) -
          fderiv ℝ (fderiv ℝ v) x (ω.hamiltonianVectorField w x)
            (ω.hamiltonianVectorField u x) := by
    intro u v w _ hv hw
    have hdv : DifferentiableAt ℝ (fderiv ℝ v) x :=
      (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hdw : DifferentiableAt ℝ (fderiv ℝ w) x :=
      (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [ω.poissonBracket_eq_fderiv, hamiltonianVectorField_poissonBracket_eq ω hv hw, map_sub,
      ← ω.apply_hamiltonianVectorField u x, ← ω.apply_hamiltonianVectorField u x,
      ← ω.neg_eq _ (ω.hamiltonianVectorField u x),
      ← ω.neg_eq _ (ω.hamiltonianVectorField u x),
      ω.apply_fderiv_hamiltonianVectorField hdv, ω.apply_fderiv_hamiltonianVectorField hdw]
    ring
  rw [hterm hf hg hh, hterm hg hh hf, hterm hh hf hg]
  have hsf := hf.isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField])
    (ω.hamiltonianVectorField h x) (ω.hamiltonianVectorField g x)
  have hsg := hg.isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField])
    (ω.hamiltonianVectorField f x) (ω.hamiltonianVectorField h x)
  have hsh := hh.isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField])
    (ω.hamiltonianVectorField g x) (ω.hamiltonianVectorField f x)
  linarith

/-- **Jacobi identity for `C^∞` observables:** `[f, [g, h]] + [g, [h, f]] + [h, [f, g]] = 0`. -/
theorem poissonBracket_jacobi (ω : TauCeti.SymplecticForm E)
    {f g h : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ω.poissonBracket f (ω.poissonBracket g h) +
      ω.poissonBracket g (ω.poissonBracket h f) +
      ω.poissonBracket h (ω.poissonBracket f g) = 0 := by
  funext x
  simp only [Pi.add_apply, Pi.zero_apply]
  exact poissonBracket_jacobi_at ω
    (hf.of_le (by simp)).contDiffAt
    (hg.of_le (by simp)).contDiffAt
    (hh.of_le (by simp)).contDiffAt

/-- **Jacobi identity on standard symplectic phase space `V × V`:** `C^∞` observables on
phase space form a Lie algebra under the canonical Poisson bracket. -/
theorem stdSymplecticForm_poissonBracket_jacobi
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {f g h : V × V → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    (TauCeti.stdSymplecticForm (V := V)).poissonBracket f
        ((TauCeti.stdSymplecticForm (V := V)).poissonBracket g h) +
      (TauCeti.stdSymplecticForm (V := V)).poissonBracket g
        ((TauCeti.stdSymplecticForm (V := V)).poissonBracket h f) +
      (TauCeti.stdSymplecticForm (V := V)).poissonBracket h
        ((TauCeti.stdSymplecticForm (V := V)).poissonBracket f g) = 0 :=
  poissonBracket_jacobi (TauCeti.stdSymplecticForm (V := V)) hf hg hh

end PoissonLieAlgebra

/-! ### 6. Liouville's Theorem and Phase-Space Density Transport -/

section LiouvillePhaseSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Liouville's theorem on phase space `V × V`:** every time map `Φ_t` of a `C²` globally
Lipschitz Hamiltonian flow preserves Liouville (Lebesgue) measure `volume` on `V × V`. -/
theorem liouville_measurePreserving {H : V × V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K ((TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H))
    (hH : ContDiff ℝ 2 H) (t : ℝ) :
    MeasurePreserving ((TauCeti.stdSymplecticForm (V := V)).hamiltonianFlow H hX t)
      volume volume :=
  ODE.measurePreserving_stdHamiltonianFlow hX hH t

/-- **Liouville volume invariance `λ(T_t(A)) = λ(A)`:** for every Borel subset `A ⊆ V × V` and
every time `t : ℝ`, the image of `A` under a `C²` Hamiltonian flow has the same Liouville
measure as `A`. -/
theorem liouville_measure_image {H : V × V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K ((TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H))
    (hH : ContDiff ℝ 2 H) (t : ℝ) {A : Set (V × V)} (hA : MeasurableSet A) :
    volume ((TauCeti.stdSymplecticForm (V := V)).hamiltonianFlow H hX t '' A) = volume A :=
  ODE.measure_image_stdHamiltonianFlow hX hH t hA

/-- Liouville measure `volume` on `V × V` is stationary under Schrödinger evolution along any
`C²` Hamiltonian flow. -/
theorem liouville_schrodingerEvolve_invariant {H : V × V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K ((TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H))
    (hH : ContDiff ℝ 2 H) (t : ℝ) :
    schrodingerEvolve
        (fun s x ↦ (TauCeti.stdSymplecticForm (V := V)).hamiltonianFlow H hX s x) t volume =
      volume :=
  (liouville_measurePreserving hX hH t).map_eq

/-- **Liouville transport of probability densities on phase space:** if a statistical state on
`V × V` is given by `P = volume.withDensity ρ` with measurable density `ρ : V × V → ℝ≥0∞`,
then at time `t` its Schrödinger evolution under the Hamiltonian flow `Φ` has density `ρ ∘ Φ_{-t}`
with respect to Liouville measure `volume`. -/
theorem liouville_schrodingerEvolve_withDensity {H : V × V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K ((TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H))
    (hH : ContDiff ℝ 2 H) (t : ℝ) {ρ : V × V → ℝ≥0∞} (hρ : Measurable ρ) :
    schrodingerEvolve
        (fun s x ↦ (TauCeti.stdSymplecticForm (V := V)).hamiltonianFlow H hX s x) t
        (volume.withDensity ρ) =
      volume.withDensity
        (ρ ∘ fun x ↦ (TauCeti.stdSymplecticForm (V := V)).hamiltonianFlow H hX (-t) x) := by
  let Φ := (TauCeti.stdSymplecticForm (V := V)).hamiltonianFlow H hX
  let e : (V × V) ≃ᵐ (V × V) := (Φ.toHomeomorph t).toMeasurableEquiv
  have he_to : (e : V × V → V × V) = Φ t := rfl
  have he_symm : (e.symm : V × V → V × V) = Φ (-t) := rfl
  have he : MeasurePreserving e volume volume := liouville_measurePreserving hX hH t
  rw [schrodingerEvolve_def, ← he_to, ← he_symm]
  exact schrodingerEvolve_withDensity_of_measurePreserving e he hρ

/-- **Liouville invariance of phase-space expectations:** for any observable `f : V × V → ℝ`,
its phase-space integral against Liouville measure `volume` is invariant under Heisenberg
evolution along a `C²` Hamiltonian flow. -/
theorem liouville_statExpectation_invariant {H : V × V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K ((TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField H))
    (hH : ContDiff ℝ 2 H) (t : ℝ) (f : V × V → ℝ) :
    statExpectation volume
        (heisenbergEvolve
          (fun s x ↦ (TauCeti.stdSymplecticForm (V := V)).hamiltonianFlow H hX s x) t f) =
      statExpectation volume f := by
  let Φ := (TauCeti.stdSymplecticForm (V := V)).hamiltonianFlow H hX
  let e : (V × V) ≃ᵐ (V × V) := (Φ.toHomeomorph t).toMeasurableEquiv
  have he : MeasurePreserving e volume volume := liouville_measurePreserving hX hH t
  rw [statExpectation_def, statExpectation_def, heisenbergEvolve_def]
  exact he.integral_comp' f

/-- **Non-vacuous phase-space witness (1-DOF harmonic oscillator):** on `ℝ × ℝ` with
Hamiltonian `H(q, p) = (q ^ 2 + p ^ 2) / 2`, the flow preserves total energy and Liouville
measure `volume`. -/
theorem harmonicOscillator_energy_and_liouville (t : ℝ) (x : ℝ × ℝ) :
    ODE.planarHarmonicHamiltonian
        ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianFlow ODE.planarHarmonicHamiltonian
          ODE.lipschitzWith_stdSymplecticForm_planarHarmonic t x) =
      ODE.planarHarmonicHamiltonian x ∧
    MeasurePreserving
        ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianFlow ODE.planarHarmonicHamiltonian
          ODE.lipschitzWith_stdSymplecticForm_planarHarmonic t)
        volume volume :=
  ⟨stdHamiltonianFlow_conserves ODE.lipschitzWith_stdSymplecticForm_planarHarmonic t x,
    ODE.measurePreserving_planarHarmonicFlow t⟩

end LiouvillePhaseSpace

end Papers.arxiv_1210_3908
