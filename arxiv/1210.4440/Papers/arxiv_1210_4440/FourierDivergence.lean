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

public import PaperLib.Analysis.Fourier.MultipleFourier.LambdaConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1210_4440.Defs

/-!
# Divergence of Multiple Fourier Series for Bounded Partial Generalized Variation

This module recalls the Fourier partial-sum and convergence-class definitions from
`MultipleFourier` (`PaperLib.Analysis.Fourier.MultipleFourier.LambdaConvergence`) and
formalizes the Section 2 divergence criterion and test-function geometry from
U. Goginava and A. Sahakian, *"On the convergence of multiple Fourier series of functions of
bounded partial generalized variation"* (`arXiv:1210.4440v1`):

* The 1D Dirichlet kernel (`dirichletKernel`, `dirichletKernel_eq_sin_div`) and rectangular
  partial sums (`rectFourierPartialSum`, `rectFourierPartialSum_zero`).
* $C(T^d)$ (`IsContinuousPeriodic`), norms (`supNormTorus`, `pbvNorm`), regular points
  (`IsRegularPoint`, `HasOrthantLimit`, `regularValue`), **Definition 5**
  (`IsClassOfConvergence`), and `not_isClassOfConvergence_of_unbounded_at_zero`.
* The multidimensional test functions $f_N$ (`testFunction`, `periodicTestFunction`), weights
  `testWeight`, cutoff indices `testM` and `testNDelta`, and disjoint box geometry (`testBox`,
  `disjoint_testBox`, `testBox_subset_torusCube`, `main.tex`, lines 557–591).
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset MeasureTheory LambdaVariation MultipleFourier
open scoped ENNReal

/-- The 1D Dirichlet kernel $D_N(t) = \frac{1}{2} + \sum_{n=1}^N \cos(n t)$. -/
public abbrev dirichletKernel := MultipleFourier.dirichletKernel
/-- Rectangular partial sum $S_{N_1, \ldots, N_d}(f; x)$ of the multiple Fourier series on $T^d$. -/
public abbrev rectFourierPartialSum := @MultipleFourier.rectFourierPartialSum
/-- Continuous coordinatewise $2\pi$-periodic functions $C(T^d)$. -/
public abbrev IsContinuousPeriodic := @MultipleFourier.IsContinuousPeriodic
/-- Uniform supremum norm $\|f\|_C$ on $T^d = [0, 2\pi]^d$. -/
public abbrev supNormTorus := @MultipleFourier.supNormTorus
/-- The Banach-space norm $\|f\|_{PBV_\Lambda} = \|f\|_C + PV_\Lambda(f)$. -/
public abbrev pbvNorm := @MultipleFourier.pbvNorm
/-- Positive orthant filter $(t^1, \ldots, t^d) \downarrow 0$ on $\mathbb{R}^d$. -/
public abbrev posOrthantFilter := MultipleFourier.posOrthantFilter
/-- Signed orthant shift $(x^1 \pm t^1, \ldots, x^d \pm t^d)$. -/
public abbrev orthantShift := @MultipleFourier.orthantShift
/-- Existence of a signed orthant limit $f(x^1 \pm 0, \ldots, x^d \pm 0) = L$. -/
public abbrev HasOrthantLimit := @MultipleFourier.HasOrthantLimit
/-- Regular point where all $2^d$ orthant limits of $f$ exist. -/
public abbrev IsRegularPoint := @MultipleFourier.IsRegularPoint
/-- Averaged regular value $f^*(x) = 2^{-d} \sum_\varepsilon f(x^1 \pm 0, \ldots, x^d \pm 0)$. -/
public abbrev regularValue := @MultipleFourier.regularValue
/-- Class of convergence on $T^d$ for Pringsheim multiple Fourier sums
(Definition 5, `main.tex:489-498`). -/
public abbrev IsClassOfConvergence := @MultipleFourier.IsClassOfConvergence

/-- Specialization of the cubic Fourier partial sum at $x = (0, \ldots, 0)$
(Eq. (18), `main.tex:642-644`):
$\pi^d S_{N, \ldots, N}(f; 0, \ldots, 0) = \int_{T^d} f(t) \prod_{s=1}^d D_N(t_s)\, dt$. -/
theorem rectFourierPartialSum_zero {d : ℕ} (N : ℕ) (f : (Fin d → ℝ) → ℝ) :
    Real.pi ^ d * rectFourierPartialSum (fun _ ↦ N) f 0 =
      ∫ t in torusCube d, f t * ∏ s : Fin d, dirichletKernel N (t s) := by
  change Real.pi ^ d * MultipleFourier.rectFourierPartialSum (fun _ ↦ N) f 0 =
      ∫ t in torusCube d, f t * ∏ s : Fin d, dirichletKernel N (t s)
  rw [MultipleFourier.rectFourierPartialSum_def, ← mul_assoc,
    mul_one_div_cancel (pow_ne_zero d Real.pi_ne_zero), one_mul]
  simp only [zero_add]

/-- If $V$ contains a function $f$ that is continuous at $0$ and has unbounded cubic Fourier partial
sums $|S_{N, \ldots, N}(f; 0)|$, then $V$ is not a class of convergence on $T^d$. -/
theorem not_isClassOfConvergence_of_unbounded_at_zero {d : ℕ}
    {V : Set ((Fin d → ℝ) → ℝ)} {f : (Fin d → ℝ) → ℝ}
    (hfV : f ∈ V) (hf0 : ContinuousAt f 0)
    (hunb : ∀ M : ℝ, ∃ N : ℕ, M < |rectFourierPartialSum (fun _ ↦ N) f 0|) :
    ¬ IsClassOfConvergence V := by
  intro hV
  change MultipleFourier.IsClassOfConvergence V at hV
  rw [MultipleFourier.isClassOfConvergence_def] at hV
  have hconv := (hV f hfV).1 0 (zero_mem_torusCube d) (isRegularPoint_of_continuousAt hf0)
  have hdiag : Tendsto (fun n : ℕ ↦ (fun _ : Fin d ↦ n)) atTop (Filter.pi fun _ ↦ atTop) :=
    Filter.tendsto_pi.mpr fun _ ↦ tendsto_id
  have h_abs : Tendsto (fun n : ℕ ↦ |rectFourierPartialSum (fun _ ↦ n) f 0|)
      atTop (𝓝 |regularValue f 0|) :=
    (continuous_abs.tendsto _).comp (hconv.comp hdiag)
  have hev : ∀ᶠ n : ℕ in atTop,
      |rectFourierPartialSum (fun _ ↦ n) f 0| < |regularValue f 0| + 1 :=
    h_abs.eventually (gt_mem_nhds (by linarith))
  rcases Filter.eventually_atTop.mp hev with ⟨N₀, hN₀⟩
  let M : ℝ := (|regularValue f 0| + 1) +
    ∑ n ∈ Finset.range (N₀ + 1), |rectFourierPartialSum (fun _ ↦ n) f 0|
  rcases hunb M with ⟨N, hNM⟩
  have hsum_nonneg :
      0 ≤ ∑ n ∈ Finset.range (N₀ + 1), |rectFourierPartialSum (fun _ ↦ n) f 0| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hle : N ≤ N₀
  · have hmem : N ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
    have hterm : |rectFourierPartialSum (fun _ ↦ N) f 0| ≤
        ∑ n ∈ Finset.range (N₀ + 1), |rectFourierPartialSum (fun _ ↦ n) f 0| :=
      Finset.single_le_sum (f := fun n ↦ |rectFourierPartialSum (fun _ ↦ n) f 0|)
        (fun _ _ ↦ abs_nonneg _) hmem
    have : M < M := by
      calc
        M < |rectFourierPartialSum (fun _ ↦ N) f 0| := hNM
        _ ≤ ∑ n ∈ Finset.range (N₀ + 1), |rectFourierPartialSum (fun _ ↦ n) f 0| := hterm
        _ ≤ M := by dsimp [M]; linarith [abs_nonneg (regularValue f 0)]
    exact lt_irrefl _ this
  · have hgt : N₀ < N := Nat.lt_of_not_ge hle
    have hlt := hN₀ N hgt.le
    have : M < M := by
      calc
        M < |rectFourierPartialSum (fun _ ↦ N) f 0| := hNM
        _ < |regularValue f 0| + 1 := hlt
        _ ≤ M := by dsimp [M]; linarith
    exact lt_irrefl _ this

/-! ### Test-Function Family $f_N$ (`main.tex`, lines 557–591) -/

/-- The integer part $m_j := \lfloor j^\delta \rfloor$ (`main.tex`, line 572). -/
def testM (δ : ℝ) (j : ℕ) : ℕ :=
  Nat.floor ((j : ℝ) ^ δ)

theorem testM_def (δ : ℝ) (j : ℕ) :
    testM δ j = Nat.floor ((j : ℝ) ^ δ) := by rfl

/-- The cutoff index $N_\delta := \lfloor (N / 2)^{1 / \delta} \rfloor$ (`main.tex`, line 570). -/
def testNDelta (δ : ℝ) (N : ℕ) : ℕ :=
  Nat.floor (((N : ℝ) / 2) ^ (1 / δ))

theorem testNDelta_def (δ : ℝ) (N : ℕ) :
    testNDelta δ N = Nat.floor (((N : ℝ) / 2) ^ (1 / δ)) := by rfl

/-- The weight $t_j := (\sum_{i=1}^{m_j} \lambda_i^{-1})^{-1}$ (`main.tex`, line 571). -/
def testWeight (Λ : ℕ → ℝ) (δ : ℝ) (j : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 (testM δ j), 1 / Λ i)⁻¹

theorem testWeight_def (Λ : ℕ → ℝ) (δ : ℝ) (j : ℕ) :
    testWeight Λ δ j = (∑ i ∈ Finset.Icc 1 (testM δ j), 1 / Λ i)⁻¹ := by rfl

/-- The 1D half-open subinterval $[\frac{\pi k}{N + 1/2}, \frac{\pi (k + 1)}{N + 1/2})$
(`main.tex`, lines 559–561). -/
def testSubInterval (N k : ℕ) : Set ℝ :=
  Set.Ico (Real.pi * (k : ℝ) / ((N : ℝ) + 1 / 2))
    (Real.pi * ((k : ℝ) + 1) / ((N : ℝ) + 1 / 2))

theorem testSubInterval_def (N k : ℕ) :
    testSubInterval N k =
      Set.Ico (Real.pi * (k : ℝ) / ((N : ℝ) + 1 / 2))
        (Real.pi * ((k : ℝ) + 1) / ((N : ℝ) + 1 / 2)) := by rfl

/-- The $d$-dimensional half-open box
$A_{i_1, \ldots, i_d} := \prod_{s=1}^d [\frac{\pi i_s}{N + 1/2}, \frac{\pi (i_s + 1)}{N + 1/2})$
(`main.tex`, lines 559–561). -/
def testBox {d : ℕ} (N : ℕ) (idx : Fin d → ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun s ↦ testSubInterval N (idx s)

theorem testBox_def {d : ℕ} (N : ℕ) (idx : Fin d → ℕ) :
    testBox N idx = Set.pi Set.univ fun s ↦ testSubInterval N (idx s) := by rfl

/-- The last coordinate $i_d$ of a multi-index $i : \mathrm{Fin}\, d \to \mathbb{N}$
(or $0$ if $d = 0$). -/
def lastCoord {d : ℕ} (idx : Fin d → ℕ) : ℕ :=
  if h : 0 < d then idx ⟨d - 1, Nat.sub_lt h zero_lt_one⟩ else 0

theorem lastCoord_def {d : ℕ} (idx : Fin d → ℕ) :
    lastCoord idx = if h : 0 < d then idx ⟨d - 1, Nat.sub_lt h zero_lt_one⟩ else 0 := by rfl

/-- The fiber of the index set $W$ with fixed last coordinate $i_d = j$:
$i_d = j$ and $j < i_s < j + m_j$ for all $1 \le s < d$ (`main.tex`, lines 565–566). -/
def testIndexFiber (d : ℕ) (δ : ℝ) (j : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun s : Fin d ↦
    if s.val + 1 = d then {j} else Finset.Ioo j (j + testM δ j)

theorem testIndexFiber_def (d : ℕ) (δ : ℝ) (j : ℕ) :
    testIndexFiber d δ j =
      Fintype.piFinset fun s : Fin d ↦
        if s.val + 1 = d then {j} else Finset.Ioo j (j + testM δ j) := by rfl

/-- The index set
$W := \{(i_1, \ldots, i_d) : i_d < i_s < i_d + m_{i_d},\ 1 \le s < d,\ 1 \le i_d \le N_\delta\}$
(`main.tex`, lines 565–566). -/
def testIndexSet (d : ℕ) (δ : ℝ) (N : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.Icc 1 (testNDelta δ N)).biUnion (testIndexFiber d δ)

theorem testIndexSet_def (d : ℕ) (δ : ℝ) (N : ℕ) :
    testIndexSet d δ N = (Finset.Icc 1 (testNDelta δ N)).biUnion (testIndexFiber d δ) := by rfl

/-- The test function
$f_N(x_1, \ldots, x_d) := \sum_{(i_1, \ldots, i_d) \in W} t_{i_d} 1_{A_{i_1, \ldots, i_d}}(x)
\prod_{s=1}^d \sin((N + 1/2) x_s)$ (`main.tex`, lines 584–589). -/
def testFunction {d : ℕ} (Λ : ℕ → ℝ) (δ : ℝ) (N : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ idx ∈ testIndexSet d δ N,
    (testBox N idx).indicator
      (fun y ↦ testWeight Λ δ (lastCoord idx) *
        ∏ s : Fin d, Real.sin (((N : ℝ) + 1 / 2) * y s)) x

theorem testFunction_def {d : ℕ} (Λ : ℕ → ℝ) (δ : ℝ) (N : ℕ) (x : Fin d → ℝ) :
    testFunction Λ δ N x =
      ∑ idx ∈ testIndexSet d δ N,
        (testBox N idx).indicator
          (fun y ↦ testWeight Λ δ (lastCoord idx) *
            ∏ s : Fin d, Real.sin (((N : ℝ) + 1 / 2) * y s)) x := by rfl

/-- 1D reduction modulo $2\pi$ into $[0, 2\pi)$:
$u \mapsto u - 2\pi \lfloor u / (2\pi) \rfloor$. -/
def toTorusCoord (u : ℝ) : ℝ :=
  u - 2 * Real.pi * (Int.floor (u / (2 * Real.pi)) : ℝ)

theorem toTorusCoord_def (u : ℝ) :
    toTorusCoord u = u - 2 * Real.pi * (Int.floor (u / (2 * Real.pi)) : ℝ) := by rfl

/-- Coordinatewise reduction modulo $2\pi$ into $[0, 2\pi)^d$. -/
def toTorus {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  fun s ↦ toTorusCoord (x s)

theorem toTorus_def {d : ℕ} (x : Fin d → ℝ) :
    toTorus x = fun s ↦ toTorusCoord (x s) := by rfl

@[simp]
theorem toTorus_apply {d : ℕ} (x : Fin d → ℝ) (s : Fin d) :
    toTorus x s = toTorusCoord (x s) := by rfl

/-- The coordinatewise $2\pi$-periodic extension of $f_N$ from $T^d = [0, 2\pi]^d$ to
$\mathbb{R}^d$. -/
def periodicTestFunction {d : ℕ} (Λ : ℕ → ℝ) (δ : ℝ) (N : ℕ) (x : Fin d → ℝ) : ℝ :=
  testFunction Λ δ N (toTorus x)

theorem periodicTestFunction_def {d : ℕ} (Λ : ℕ → ℝ) (δ : ℝ) (N : ℕ) (x : Fin d → ℝ) :
    periodicTestFunction Λ δ N x = testFunction Λ δ N (toTorus x) := by rfl

theorem testM_pos {δ : ℝ} (hδ : 0 ≤ δ) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ testM δ j := by
  unfold testM
  rw [Nat.one_le_floor_iff]
  exact Real.one_le_rpow (by exact_mod_cast hj) hδ

theorem testM_mono {δ : ℝ} (hδ : 0 ≤ δ) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    testM δ j₁ ≤ testM δ j₂ := by
  unfold testM
  exact Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) hδ)

theorem self_le_testM {δ : ℝ} (hδ : 1 ≤ δ) (j : ℕ) :
    j ≤ testM δ j := by
  rcases eq_or_ne j 0 with rfl | hj0
  · exact Nat.zero_le _
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    unfold testM
    rw [Nat.le_floor_iff (by positivity)]
    calc
      (j : ℝ) = (j : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (j : ℝ) ^ δ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hj1) hδ

theorem testWeight_pos {Λ : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hΛ : ∀ n ≥ 1, 0 < Λ n) {j : ℕ} (hj : 1 ≤ j) :
    0 < testWeight Λ δ j := by
  unfold testWeight
  rw [inv_pos]
  refine Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, testM_pos hδ hj⟩⟩
  exact one_div_pos.mpr (hΛ i (Finset.mem_Icc.mp hi).1)

theorem testWeight_anti {Λ : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hΛ : ∀ n ≥ 1, 0 < Λ n) {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj : j₁ ≤ j₂) :
    testWeight Λ δ j₂ ≤ testWeight Λ δ j₁ := by
  unfold testWeight
  rw [inv_le_inv₀]
  · refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (testM_mono hδ hj)) fun i hi _ ↦ ?_
    exact le_of_lt (one_div_pos.mpr (hΛ i (Finset.mem_Icc.mp hi).1))
  · refine Finset.sum_pos (fun i hi ↦ ?_)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, testM_pos hδ (hj₁.trans hj)⟩⟩
    exact one_div_pos.mpr (hΛ i (Finset.mem_Icc.mp hi).1)
  · refine Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, testM_pos hδ hj₁⟩⟩
    exact one_div_pos.mpr (hΛ i (Finset.mem_Icc.mp hi).1)

theorem testWeight_one (Λ : ℕ → ℝ) (δ : ℝ) :
    testWeight Λ δ 1 = Λ 1 := by
  have hm : testM δ 1 = 1 := by
    unfold testM
    simp
  simp [testWeight, hm]

theorem testWeight_le_first {Λ : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hΛ : ∀ n ≥ 1, 0 < Λ n) {j : ℕ} (hj : 1 ≤ j) :
    testWeight Λ δ j ≤ Λ 1 := by
  simpa [testWeight_one] using testWeight_anti hδ hΛ le_rfl hj

theorem disjoint_testSubInterval (N : ℕ) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (testSubInterval N k₁) (testSubInterval N k₂) := by
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  simp only [testSubInterval, Set.mem_Ico] at hu₁ hu₂
  have hpos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    have hdiv : Real.pi * ((k₁ : ℝ) + 1) / ((N : ℝ) + 1 / 2) ≤
        Real.pi * (k₂ : ℝ) / ((N : ℝ) + 1 / 2) := by
      gcongr
    linarith [hu₁.2, hu₂.1]
  · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
    have hdiv : Real.pi * ((k₂ : ℝ) + 1) / ((N : ℝ) + 1 / 2) ≤
        Real.pi * (k₁ : ℝ) / ((N : ℝ) + 1 / 2) := by
      gcongr
    linarith [hu₂.2, hu₁.1]

theorem disjoint_testBox {d : ℕ} (N : ℕ) {idx₁ idx₂ : Fin d → ℕ} (hne : idx₁ ≠ idx₂) :
    Disjoint (testBox N idx₁) (testBox N idx₂) := by
  rw [Function.ne_iff] at hne
  rcases hne with ⟨s, hs⟩
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact Set.disjoint_left.mp (disjoint_testSubInterval N hs) (hx₁ s trivial) (hx₂ s trivial)

theorem mem_testIndexFiber_iff {d : ℕ} {δ : ℝ} {j : ℕ} {idx : Fin d → ℕ} :
    idx ∈ testIndexFiber d δ j ↔
      (∀ s : Fin d, s.val + 1 = d → idx s = j) ∧
      (∀ s : Fin d, s.val + 1 ≠ d → j < idx s ∧ idx s < j + testM δ j) := by
  simp only [testIndexFiber, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have := h s; simpa [hs] using this
    · have := h s; simpa [hs] using this
  · rintro ⟨h₁, h₂⟩ s
    by_cases hs : s.val + 1 = d
    · simp [hs, h₁ s hs]
    · simp [hs, h₂ s hs]

theorem lastCoord_of_mem_testIndexFiber {d : ℕ} (hd : 0 < d) {δ : ℝ} {j : ℕ}
    {idx : Fin d → ℕ} (hidx : idx ∈ testIndexFiber d δ j) :
    lastCoord idx = j := by
  unfold lastCoord
  simp only [hd, ↓reduceDIte]
  exact (mem_testIndexFiber_iff.mp hidx).1 ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
    (Nat.sub_add_cancel hd)

theorem disjoint_testIndexFiber {d : ℕ} (hd : 0 < d) (δ : ℝ) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (testIndexFiber d δ j₁) (testIndexFiber d δ j₂) := by
  rw [Finset.disjoint_left]
  intro idx h₁ h₂
  have e₁ := lastCoord_of_mem_testIndexFiber hd h₁
  have e₂ := lastCoord_of_mem_testIndexFiber hd h₂
  exact hne (e₁.symm.trans e₂)

theorem mem_testIndexSet_bounds {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 1 < δ) {N : ℕ}
    {idx : Fin d → ℕ} (hidx : idx ∈ testIndexSet d δ N) :
    1 ≤ lastCoord idx ∧ lastCoord idx ≤ testNDelta δ N ∧
      ∀ s : Fin d, 1 ≤ idx s ∧ idx s + 1 ≤ N := by
  rw [testIndexSet, Finset.mem_biUnion] at hidx
  rcases hidx with ⟨j, hjIcc, hjFib⟩
  rw [Finset.mem_Icc] at hjIcc
  have hlast : lastCoord idx = j := lastCoord_of_mem_testIndexFiber hd hjFib
  refine ⟨hlast.symm ▸ hjIcc.1, hlast.symm ▸ hjIcc.2, fun s ↦ ?_⟩
  have hNpos : 0 < N := by
    by_contra hN0
    have hN : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst hN
    have hnd : testNDelta δ 0 = 0 := by
      unfold testNDelta
      rw [Nat.floor_eq_zero, Nat.cast_zero, zero_div, Real.zero_rpow (by positivity)]
      exact zero_lt_one
    omega
  have hj_rpow : (j : ℝ) ^ δ ≤ (N : ℝ) / 2 := by
    have hj_le : (j : ℝ) ≤ (((N : ℝ) / 2) ^ (1 / δ)) := by
      calc
        (j : ℝ) ≤ (testNDelta δ N : ℝ) := by exact_mod_cast hjIcc.2
        _ ≤ ((N : ℝ) / 2) ^ (1 / δ) := Nat.floor_le (by positivity)
    calc
      (j : ℝ) ^ δ ≤ (((N : ℝ) / 2) ^ (1 / δ)) ^ δ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hj_le (by linarith)
      _ = (N : ℝ) / 2 := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
  have hmj_le : (testM δ j : ℝ) ≤ (N : ℝ) / 2 :=
    (Nat.floor_le (by positivity)).trans hj_rpow
  have hj_le_mj : j ≤ testM δ j := self_le_testM hδ.le j
  have hsum_le : j + testM δ j ≤ N := by
    have : ((j + testM δ j : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      have : (j : ℝ) ≤ (testM δ j : ℝ) := by exact_mod_cast hj_le_mj
      linarith
    exact_mod_cast this
  rcases mem_testIndexFiber_iff.mp hjFib with ⟨h₁, h₂⟩
  by_cases hs : s.val + 1 = d
  · have hjs : idx s = j := h₁ s hs
    have hmj_pos : 1 ≤ testM δ j := testM_pos (by linarith) hjIcc.1
    omega
  · have hjs := h₂ s hs
    omega

theorem testSubInterval_subset_Ioo_zero_pi {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k + 1 ≤ N) :
    testSubInterval N k ⊆ Set.Ioo 0 Real.pi := by
  intro u hu
  simp only [testSubInterval, Set.mem_Ico] at hu
  have hpos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  have hk_pos : (0 : ℝ) < Real.pi * (k : ℝ) / ((N : ℝ) + 1 / 2) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    positivity
  have hk_lt : Real.pi * ((k : ℝ) + 1) / ((N : ℝ) + 1 / 2) < Real.pi := by
    rw [div_lt_iff₀ hpos]
    have hle : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
    nlinarith [Real.pi_pos]
  exact ⟨hk_pos.trans_le hu.1, hu.2.trans hk_lt⟩

theorem testSubInterval_subset_torusInterval {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k + 1 ≤ N) :
    testSubInterval N k ⊆ torusInterval := by
  intro u hu
  have h := testSubInterval_subset_Ioo_zero_pi hk1 hkN hu
  rw [mem_torusInterval_iff]
  exact ⟨h.1.le, h.2.le.trans (by linarith [Real.pi_pos])⟩

theorem testBox_subset_torusCube {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 1 < δ) {N : ℕ}
    {idx : Fin d → ℕ} (hidx : idx ∈ testIndexSet d δ N) :
    testBox N idx ⊆ torusCube d := by
  rcases mem_testIndexSet_bounds hd hδ hidx with ⟨_, _, hbounds⟩
  intro x hx
  rw [mem_torusCube_iff]
  intro s
  rw [← mem_torusInterval_iff]
  exact testSubInterval_subset_torusInterval (hbounds s).1 (hbounds s).2 (hx s trivial)

end Papers.arxiv_1210_4440

end
end

