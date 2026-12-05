module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehrdad Mahdavi, Tianbao Yang, Rong Jin,
   "Online Stochastic Optimization with Multiple Objectives", arXiv:1211.6013 (v1),
   https://arxiv.org/abs/1211.6013. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

/-!
# Definitions and Algorithm 1 for Stochastic Multi-Objective Optimization

Core definitions, optimality notions, Lagrangians, Algorithm 1 iterates, and Hilbert-space
projection inequalities for Mehrdad Mahdavi, Tianbao Yang, and Rong Jin,
*Online Stochastic Optimization with Multiple Objectives* (`arXiv:1211.6013v1`).

## Main declarations

- `primalBall`, `dualBox`, `probSimplex`: feasible primal ball $\mathcal{B}$, dual box
  $\Lambda = \prod_{i=1}^m [0, \lambda_i^0]$, and probability simplex $\Delta_m$.
- `feasibleSet`, `IsOptimalSolution`: constrained multi-objective problem.
- `expectedLagrangian`, `stochLagrangian`, `primalGrad`, `dualGrad`: expected and stochastic
  Lagrangians and their gradients.
- `IsSaddlePoint`, `IsMaxSaddlePoint`: saddle-point formulations.
- `empiricalAvg`, `relaxedEmpiricalDomain`, `HasUniformConvergence`: empirical constraint
  estimation and Assumption 1.
- `HasBoundedGradients`: uniform $\ell_2$ gradient boundedness, Assumption 2.
- `primalStep`, `dualStep`, `primalDualIter`, `ergodicPrimalAvg`, `ergodicDualAvg`:
  Primal-Dual Stochastic Optimization.
- `dualRadius`, `optimalStepSize`, `rateBound`: step-size and high-probability rate parameters.
- `inner_sub_le_proj_step`: one-step projected-gradient inner-product inequality.

## Source correspondence

- Section 2: `primalBall`, `feasibleSet`,
  `IsOptimalSolution`.
- Section 3.2: `empiricalAvg`,
  `relaxedEmpiricalDomain`, `HasUniformConvergence`.
- Algorithm 1: `primalStep`, `dualStep`, `primalDualIter`, `ergodicPrimalAvg`,
  `ergodicDualAvg`.
- Section 4:
  `expectedLagrangian`, `stochLagrangian`, `IsSaddlePoint`, `IsMaxSaddlePoint`,
  `HasBoundedGradients`, `dualRadius`, `optimalStepSize`, `rateBound`.

## Formalization notes

`rateBound` implements the corrected Azuma–Hoeffding factor `4 * G * (R + D)` in `\label{eqn:mu}`;
see `Papers/arxiv_1211_6013/README.md` (`## Formalization Notes`) for details and counterexamples
for Theorem 1, Theorem 2, and Proposition 1.
-/

open scoped InnerProductSpace RealInnerProductSpace

public section

namespace Papers.arxiv_1211_6013

/-! ### Domains: Primal Ball, Dual Box, and Probability Simplex -/

section Domains

/-- The closed Euclidean ball $\mathcal{B} = \{w \in H : \|w\| \le R\}$ of radius `R`. -/
@[expose] def primalBall {H : Type*} [NormedAddCommGroup H] (R : ℝ) : Set H :=
  Metric.closedBall (0 : H) R

theorem primalBall_def {H : Type*} [NormedAddCommGroup H] (R : ℝ) :
    (primalBall R : Set H) = Metric.closedBall (0 : H) R := rfl

@[simp] theorem mem_primalBall_iff {H : Type*} [NormedAddCommGroup H] {R : ℝ} {w : H} :
    w ∈ primalBall R ↔ ‖w‖ ≤ R := by
  simp [primalBall, dist_zero_right]

theorem zero_mem_primalBall {H : Type*} [NormedAddCommGroup H] {R : ℝ} (hR : 0 ≤ R) :
    (0 : H) ∈ primalBall R := by
  simp [hR]

theorem nonempty_primalBall {H : Type*} [NormedAddCommGroup H] {R : ℝ} (hR : 0 ≤ R) :
    (primalBall R : Set H).Nonempty :=
  ⟨0, zero_mem_primalBall hR⟩

theorem isClosed_primalBall {H : Type*} [NormedAddCommGroup H] (R : ℝ) :
    IsClosed (primalBall R : Set H) :=
  Metric.isClosed_closedBall

theorem convex_primalBall {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (R : ℝ) :
    Convex ℝ (primalBall R : Set H) :=
  convex_closedBall (0 : H) R

theorem norm_sub_le_two_mul_of_mem_primalBall {H : Type*} [NormedAddCommGroup H]
    {R : ℝ} {w w' : H} (hw : w ∈ primalBall R) (hw' : w' ∈ primalBall R) :
    ‖w - w'‖ ≤ 2 * R := by
  rw [mem_primalBall_iff] at hw hw'
  calc ‖w - w'‖ ≤ ‖w‖ + ‖w'‖ := norm_sub_le w w'
    _ ≤ R + R := add_le_add hw hw'
    _ = 2 * R := by ring

/-- The compact dual box $\Lambda = \prod_{i=1}^m [0, \lambda_i^0]$ in
`EuclideanSpace ℝ (Fin m)`. -/
@[expose] def dualBox {m : ℕ} (lam0 : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {lam | ∀ i : Fin m, 0 ≤ lam i ∧ lam i ≤ lam0 i}

theorem dualBox_def {m : ℕ} (lam0 : Fin m → ℝ) :
    dualBox lam0 = {lam : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, 0 ≤ lam i ∧ lam i ≤ lam0 i} :=
  rfl

@[simp] theorem mem_dualBox_iff {m : ℕ} {lam0 : Fin m → ℝ} {lam : EuclideanSpace ℝ (Fin m)} :
    lam ∈ dualBox lam0 ↔ ∀ i : Fin m, 0 ≤ lam i ∧ lam i ≤ lam0 i :=
  Iff.rfl

theorem zero_mem_dualBox {m : ℕ} {lam0 : Fin m → ℝ} (hlam0 : ∀ i, 0 ≤ lam0 i) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ dualBox lam0 :=
  fun i ↦ ⟨le_rfl, hlam0 i⟩

theorem nonempty_dualBox {m : ℕ} {lam0 : Fin m → ℝ} (hlam0 : ∀ i, 0 ≤ lam0 i) :
    (dualBox lam0).Nonempty :=
  ⟨0, zero_mem_dualBox hlam0⟩

theorem isClosed_dualBox {m : ℕ} (lam0 : Fin m → ℝ) : IsClosed (dualBox lam0) := by
  have h1 : dualBox lam0 =
      ⋂ i : Fin m, {lam : EuclideanSpace ℝ (Fin m) | 0 ≤ lam i ∧ lam i ≤ lam0 i} := by
    ext lam
    simp
  rw [h1]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun lam : EuclideanSpace ℝ (Fin m) ↦ lam i) :=
    (EuclideanSpace.proj i).continuous
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

theorem convex_dualBox {m : ℕ} (lam0 : Fin m → ℝ) : Convex ℝ (dualBox lam0) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases hx i with ⟨hx0, hx1⟩
  rcases hy i with ⟨hy0, hy1⟩
  refine ⟨by positivity, ?_⟩
  calc a * x i + b * y i ≤ a * lam0 i + b * lam0 i := by gcongr
    _ = (a + b) * lam0 i := by ring
    _ = lam0 i := by rw [hab, one_mul]

/-- The dual box diameter / radius parameter $D = \sqrt{\sum_{i=1}^m (\lambda_i^0)^2}$. -/
@[expose] noncomputable def dualRadius {m : ℕ} (lam0 : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, (lam0 i) ^ 2)

theorem dualRadius_def {m : ℕ} (lam0 : Fin m → ℝ) :
    dualRadius lam0 = Real.sqrt (∑ i : Fin m, (lam0 i) ^ 2) := rfl

theorem dualRadius_nonneg {m : ℕ} (lam0 : Fin m → ℝ) : 0 ≤ dualRadius lam0 :=
  Real.sqrt_nonneg _

theorem dualRadius_sq {m : ℕ} (lam0 : Fin m → ℝ) :
    (dualRadius lam0) ^ 2 = ∑ i : Fin m, (lam0 i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem norm_le_dualRadius_of_mem_dualBox {m : ℕ} {lam0 : Fin m → ℝ}
    {lam : EuclideanSpace ℝ (Fin m)} (hlam : lam ∈ dualBox lam0) :
    ‖lam‖ ≤ dualRadius lam0 := by
  rw [dualRadius_def, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rcases hlam i with ⟨h0, h1⟩
  rw [Real.norm_of_nonneg h0]
  exact sq_le_sq' (by linarith) h1

theorem norm_sub_le_dualRadius_of_mem_dualBox {m : ℕ} {lam0 : Fin m → ℝ}
    {lam lam' : EuclideanSpace ℝ (Fin m)} (hlam : lam ∈ dualBox lam0)
    (hlam' : lam' ∈ dualBox lam0) :
    ‖lam - lam'‖ ≤ dualRadius lam0 := by
  rw [dualRadius_def, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rcases hlam i with ⟨h0, h1⟩
  rcases hlam' i with ⟨h0', h1'⟩
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  have habs : |lam i - lam' i| ≤ lam0 i := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  exact sq_le_sq' (by linarith [abs_nonneg (lam i - lam' i)]) habs

/-- The standard probability simplex
$\Delta_m = \{\alpha \in \mathbb{R}_+^m : \sum_{i=1}^m \alpha_i = 1\}$. -/
@[expose] def probSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  {alpha | (∀ i : Fin m, 0 ≤ alpha i) ∧ ∑ i : Fin m, alpha i = 1}

theorem probSimplex_def (m : ℕ) :
    probSimplex m = {alpha : Fin m → ℝ | (∀ i : Fin m, 0 ≤ alpha i) ∧ ∑ i : Fin m, alpha i = 1} :=
  rfl

@[simp] theorem mem_probSimplex_iff {m : ℕ} {alpha : Fin m → ℝ} :
    alpha ∈ probSimplex m ↔ (∀ i : Fin m, 0 ≤ alpha i) ∧ ∑ i : Fin m, alpha i = 1 :=
  Iff.rfl

end Domains

/-! ### Multi-Objective Problem, Saddle Points, and Empirical Reduction -/

section ProblemAndLagrangian

/-- The true expected constraint set
$\mathcal{W} = \{w : \bar{f}_i(w) \le \gamma_i,\ \forall i \in [m]\}$. -/
@[expose] def feasibleSet {H : Type*} {m : ℕ} (fbar : Fin m → H → ℝ) (gamma : Fin m → ℝ) :
    Set H :=
  {w | ∀ i : Fin m, fbar i w ≤ gamma i}

theorem feasibleSet_def {H : Type*} {m : ℕ} (fbar : Fin m → H → ℝ) (gamma : Fin m → ℝ) :
    feasibleSet fbar gamma = {w | ∀ i : Fin m, fbar i w ≤ gamma i} := rfl

@[simp] theorem mem_feasibleSet_iff {H : Type*} {m : ℕ} {fbar : Fin m → H → ℝ}
    {gamma : Fin m → ℝ} {w : H} :
    w ∈ feasibleSet fbar gamma ↔ ∀ i : Fin m, fbar i w ≤ gamma i := Iff.rfl

/-- An optimal primal solution $w_* \in \mathcal{B} \cap \mathcal{W}$ minimizing $\bar{f}_0$
(`\\label{eqn:opt-1}`). -/
@[expose] def IsOptimalSolution {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    (fbar0 : H → ℝ) (fbar : Fin m → H → ℝ) (gamma : Fin m → ℝ) (R : ℝ) (wStar : H) : Prop :=
  wStar ∈ primalBall R ∧ wStar ∈ feasibleSet fbar gamma ∧
    ∀ w ∈ primalBall R, w ∈ feasibleSet fbar gamma → fbar0 wStar ≤ fbar0 w

/-- The expected Lagrangian
$\bar{\mathcal{L}}(w, \lambda) = \bar{f}_0(w) + \sum_{i=1}^m \lambda_i (\bar{f}_i(w) - \gamma_i)$.
-/
@[expose] def expectedLagrangian {H : Type*} {m : ℕ} (fbar0 : H → ℝ) (fbar : Fin m → H → ℝ)
    (gamma : Fin m → ℝ) (w : H) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  fbar0 w + ∑ i : Fin m, lam i * (fbar i w - gamma i)

theorem expectedLagrangian_def {H : Type*} {m : ℕ} (fbar0 : H → ℝ) (fbar : Fin m → H → ℝ)
    (gamma : Fin m → ℝ) (w : H) (lam : EuclideanSpace ℝ (Fin m)) :
    expectedLagrangian fbar0 fbar gamma w lam =
      fbar0 w + ∑ i : Fin m, lam i * (fbar i w - gamma i) := rfl

/-- The stochastic Lagrangian
$\mathcal{L}_t(w, \lambda) = f_t^0(w) + \sum_{i=1}^m \lambda_i (f_t^i(w) - \gamma_i)$ at round $t$.
-/
@[expose] def stochLagrangian {H : Type*} {m : ℕ} (f0 : H → ℝ) (f : Fin m → H → ℝ)
    (gamma : Fin m → ℝ) (w : H) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  f0 w + ∑ i : Fin m, lam i * (f i w - gamma i)

theorem stochLagrangian_def {H : Type*} {m : ℕ} (f0 : H → ℝ) (f : Fin m → H → ℝ)
    (gamma : Fin m → ℝ) (w : H) (lam : EuclideanSpace ℝ (Fin m)) :
    stochLagrangian f0 f gamma w lam =
      f0 w + ∑ i : Fin m, lam i * (f i w - gamma i) := rfl

/-- A primal-dual saddle point $(w_*, \lambda_*)$ of $\bar{\mathcal{L}}$ on
$\mathcal{B} \times \mathbb{R}_+^m$. -/
@[expose] def IsSaddlePoint {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    (fbar0 : H → ℝ) (fbar : Fin m → H → ℝ) (gamma : Fin m → ℝ) (R : ℝ)
    (wStar : H) (lamStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  wStar ∈ primalBall R ∧ (∀ i : Fin m, 0 ≤ lamStar i) ∧
    (∀ w ∈ primalBall R,
      expectedLagrangian fbar0 fbar gamma wStar lamStar ≤
        expectedLagrangian fbar0 fbar gamma w lamStar) ∧
    (∀ lam : EuclideanSpace ℝ (Fin m), (∀ i : Fin m, 0 ≤ lam i) →
      expectedLagrangian fbar0 fbar gamma wStar lam ≤
        expectedLagrangian fbar0 fbar gamma wStar lamStar)

/-- A saddle point $(w_*, \lambda_a)$ of the max-constraint Lagrangian
$\bar{f}_0(w) + \lambda \max_{i} (\bar{f}_i(w) - \gamma_i)$ on $\mathcal{B} \times \mathbb{R}_+$. -/
@[expose] noncomputable def IsMaxSaddlePoint {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    (hm : 0 < m) (fbar0 : H → ℝ) (fbar : Fin m → H → ℝ)
    (gamma : Fin m → ℝ) (R : ℝ) (wStar : H) (lamA : ℝ) : Prop :=
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  wStar ∈ primalBall R ∧ 0 ≤ lamA ∧
    (∀ w ∈ primalBall R,
      fbar0 wStar + lamA * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ fbar i wStar - gamma i) ≤
        fbar0 w + lamA * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ fbar i w - gamma i)) ∧
    (∀ lam : ℝ, 0 ≤ lam →
      fbar0 wStar + lam * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ fbar i wStar - gamma i) ≤
        fbar0 wStar + lamA * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ fbar i wStar - gamma i))

/-- Empirical average $\hat{f}_N(w) = \frac{1}{N} \sum_{k=0}^{N-1} f_k(w)$ over $N$ samples. -/
@[expose] noncomputable def empiricalAvg {H : Type*} (N : ℕ) (fSeq : ℕ → H → ℝ) (w : H) : ℝ :=
  (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, fSeq k w

theorem empiricalAvg_def {H : Type*} (N : ℕ) (fSeq : ℕ → H → ℝ) (w : H) :
    empiricalAvg N fSeq w = (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, fSeq k w := rfl

/-- Relaxed empirical constraint domain
$\mathcal{W}' = \{w : \hat{f}^i(w) \le \gamma_i + \hat{\gamma}_i,\ \forall i \in [m]\}$. -/
@[expose] def relaxedEmpiricalDomain {H : Type*} {m : ℕ} (fhat : Fin m → H → ℝ)
    (gamma gammaHat : Fin m → ℝ) : Set H :=
  {w | ∀ i : Fin m, fhat i w ≤ gamma i + gammaHat i}

@[simp] theorem mem_relaxedEmpiricalDomain_iff {H : Type*} {m : ℕ} {fhat : Fin m → H → ℝ}
    {gamma gammaHat : Fin m → ℝ} {w : H} :
    w ∈ relaxedEmpiricalDomain fhat gamma gammaHat ↔ ∀ i : Fin m, fhat i w ≤ gamma i + gammaHat i :=
  Iff.rfl

/-- Uniform convergence bound $\sup_{w \in S} |\hat{f}^i(w) - \bar{f}_i(w)| \le \varepsilon_i$. -/
@[expose] def HasUniformConvergence {H : Type*} {m : ℕ} (S : Set H) (fhat fbar : Fin m → H → ℝ)
    (eps : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, ∀ w ∈ S, |fhat i w - fbar i w| ≤ eps i

end ProblemAndLagrangian

/-! ### Gradients and Algorithm 1 (Primal-Dual Stochastic Optimization) -/

section Algorithm1

/-- Primal gradient
$\nabla_w \mathcal{L}(w, \lambda) = \nabla f^0(w) + \sum_{i=1}^m \lambda_i \nabla f^i(w)$. -/
@[expose] def primalGrad {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (grad0 : H → H) (grad : Fin m → H → H) (w : H) (lam : EuclideanSpace ℝ (Fin m)) : H :=
  grad0 w + ∑ i : Fin m, lam i • grad i w

theorem primalGrad_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {m : ℕ}
    (grad0 : H → H) (grad : Fin m → H → H) (w : H) (lam : EuclideanSpace ℝ (Fin m)) :
    primalGrad grad0 grad w lam = grad0 w + ∑ i : Fin m, lam i • grad i w := rfl

/-- Dual gradient
$\nabla_\lambda \mathcal{L}(w, \lambda) = (f^i(w) - \gamma_i)_{i=1}^m$ in
`EuclideanSpace ℝ (Fin m)`. -/
@[expose] def dualGrad {H : Type*} {m : ℕ} (f : Fin m → H → ℝ) (gamma : Fin m → ℝ) (w : H) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ f i w - gamma i

theorem dualGrad_def {H : Type*} {m : ℕ} (f : Fin m → H → ℝ) (gamma : Fin m → ℝ) (w : H) :
    dualGrad f gamma w = WithLp.toLp 2 fun i : Fin m ↦ f i w - gamma i := rfl

@[simp] theorem dualGrad_apply {H : Type*} {m : ℕ} (f : Fin m → H → ℝ) (gamma : Fin m → ℝ)
    (w : H) (i : Fin m) : dualGrad f gamma w i = f i w - gamma i := rfl

/-- Uniform $\ell_2$ boundedness of stochastic primal and dual gradients on
$\mathcal{B} \times \Lambda$. -/
@[expose] def HasBoundedGradients {H : Type*} [NormedAddCommGroup H] [Module ℝ H] {m : ℕ}
    (grad0 : ℕ → H → H) (grad : ℕ → Fin m → H → H)
    (f : ℕ → Fin m → H → ℝ) (gamma lam0 : Fin m → ℝ) (R G : ℝ) : Prop :=
  0 < G ∧ ∀ (t : ℕ) (w : H) (lam : EuclideanSpace ℝ (Fin m)),
    w ∈ primalBall R → lam ∈ dualBox lam0 →
      ‖primalGrad (grad0 t) (grad t) w lam‖ ≤ G ∧ ‖dualGrad (f t) gamma w‖ ≤ G

/-- One projected primal gradient descent step
$w_{t+1} = \Pi_{\mathcal{B}}(w_t - \eta \nabla_w \mathcal{L}_t(w_t, \lambda_t))$. -/
@[expose] noncomputable def primalStep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}
    (R eta : ℝ) (grad0 : H → H) (grad : Fin m → H → H)
    (w : H) (lam : EuclideanSpace ℝ (Fin m)) : H :=
  Optimization.metricProj (primalBall R) (w - eta • primalGrad grad0 grad w lam)

theorem primalStep_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}
    (R eta : ℝ) (grad0 : H → H) (grad : Fin m → H → H)
    (w : H) (lam : EuclideanSpace ℝ (Fin m)) :
    primalStep R eta grad0 grad w lam =
      Optimization.metricProj (primalBall R) (w - eta • primalGrad grad0 grad w lam) := rfl

theorem primalStep_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}
    {R : ℝ} (hR : 0 ≤ R) (eta : ℝ) (grad0 : H → H)
    (grad : Fin m → H → H) (w : H) (lam : EuclideanSpace ℝ (Fin m)) :
    primalStep R eta grad0 grad w lam ∈ primalBall R :=
  Optimization.metricProj_mem (nonempty_primalBall hR) (isClosed_primalBall R)
    (convex_primalBall R) _

/-- One projected dual gradient ascent step
$\lambda_{t+1} = \Pi_{\Lambda}(\lambda_t + \eta \nabla_\lambda \mathcal{L}_t(w_t, \lambda_t))$.
-/
@[expose] noncomputable def dualStep {H : Type*} {m : ℕ} (lam0 : Fin m → ℝ) (eta : ℝ)
    (f : Fin m → H → ℝ) (gamma : Fin m → ℝ) (w : H) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  Optimization.metricProj (dualBox lam0) (lam + eta • dualGrad f gamma w)

theorem dualStep_def {H : Type*} {m : ℕ} (lam0 : Fin m → ℝ) (eta : ℝ) (f : Fin m → H → ℝ)
    (gamma : Fin m → ℝ) (w : H) (lam : EuclideanSpace ℝ (Fin m)) :
    dualStep lam0 eta f gamma w lam =
      Optimization.metricProj (dualBox lam0) (lam + eta • dualGrad f gamma w) := rfl

theorem dualStep_mem {H : Type*} {m : ℕ} {lam0 : Fin m → ℝ} (hlam0 : ∀ i, 0 ≤ lam0 i) (eta : ℝ)
    (f : Fin m → H → ℝ) (gamma : Fin m → ℝ) (w : H) (lam : EuclideanSpace ℝ (Fin m)) :
    dualStep lam0 eta f gamma w lam ∈ dualBox lam0 :=
  Optimization.metricProj_mem (nonempty_dualBox hlam0) (isClosed_dualBox lam0)
    (convex_dualBox lam0) _

/-- The trajectory $(w_t, \lambda_t)$ generated by Algorithm 1 starting from $(0, 0)$. -/
@[expose] noncomputable def primalDualIter {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}
    (R : ℝ) (lam0 : Fin m → ℝ) (eta : ℝ)
    (grad0 : ℕ → H → H) (grad : ℕ → Fin m → H → H) (f : ℕ → Fin m → H → ℝ)
    (gamma : Fin m → ℝ) : ℕ → H × EuclideanSpace ℝ (Fin m)
  | 0 => (0, 0)
  | t + 1 =>
    let cur := primalDualIter R lam0 eta grad0 grad f gamma t
    (primalStep R eta (grad0 t) (grad t) cur.1 cur.2,
     dualStep lam0 eta (f t) gamma cur.1 cur.2)

@[simp] theorem primalDualIter_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}
    (R : ℝ) (lam0 : Fin m → ℝ) (eta : ℝ)
    (grad0 : ℕ → H → H) (grad : ℕ → Fin m → H → H) (f : ℕ → Fin m → H → ℝ)
    (gamma : Fin m → ℝ) :
    primalDualIter R lam0 eta grad0 grad f gamma 0 = (0, 0) := rfl

theorem primalDualIter_succ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}
    (R : ℝ) (lam0 : Fin m → ℝ) (eta : ℝ)
    (grad0 : ℕ → H → H) (grad : ℕ → Fin m → H → H) (f : ℕ → Fin m → H → ℝ)
    (gamma : Fin m → ℝ) (t : ℕ) :
    primalDualIter R lam0 eta grad0 grad f gamma (t + 1) =
      let cur := primalDualIter R lam0 eta grad0 grad f gamma t
      (primalStep R eta (grad0 t) (grad t) cur.1 cur.2,
       dualStep lam0 eta (f t) gamma cur.1 cur.2) := rfl

theorem primalDualIter_fst_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}
    {R : ℝ} (hR : 0 ≤ R) (lam0 : Fin m → ℝ) (eta : ℝ)
    (grad0 : ℕ → H → H) (grad : ℕ → Fin m → H → H) (f : ℕ → Fin m → H → ℝ)
    (gamma : Fin m → ℝ) (t : ℕ) :
    (primalDualIter R lam0 eta grad0 grad f gamma t).1 ∈ primalBall R := by
  cases t with
  | zero => exact zero_mem_primalBall hR
  | succ t => exact primalStep_mem hR _ _ _ _ _

theorem primalDualIter_snd_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}
    (R : ℝ) {lam0 : Fin m → ℝ} (hlam0 : ∀ i, 0 ≤ lam0 i)
    (eta : ℝ) (grad0 : ℕ → H → H) (grad : ℕ → Fin m → H → H) (f : ℕ → Fin m → H → ℝ)
    (gamma : Fin m → ℝ) (t : ℕ) :
    (primalDualIter R lam0 eta grad0 grad f gamma t).2 ∈ dualBox lam0 := by
  cases t with
  | zero => exact zero_mem_dualBox hlam0
  | succ t => exact dualStep_mem hlam0 _ _ _ _ _

/-- The ergodic average primal output $\hat{w}_T = \frac{1}{T}\sum_{t=0}^{T-1} w_t$
of Algorithm 1. -/
@[expose] noncomputable def ergodicPrimalAvg {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (T : ℕ) (wSeq : ℕ → H) : H :=
  ((1 : ℝ) / (T : ℝ)) • ∑ t ∈ Finset.range T, wSeq t

theorem ergodicPrimalAvg_def {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (T : ℕ) (wSeq : ℕ → H) :
    ergodicPrimalAvg T wSeq = ((1 : ℝ) / (T : ℝ)) • ∑ t ∈ Finset.range T, wSeq t := rfl

/-- The ergodic average dual iterate $\hat{\lambda}_T = \frac{1}{T}\sum_{t=0}^{T-1} \lambda_t$.
-/
@[expose] noncomputable def ergodicDualAvg {m : ℕ} (T : ℕ)
    (lamSeq : ℕ → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ((1 : ℝ) / (T : ℝ)) • ∑ t ∈ Finset.range T, lamSeq t

theorem ergodicDualAvg_def {m : ℕ} (T : ℕ) (lamSeq : ℕ → EuclideanSpace ℝ (Fin m)) :
    ergodicDualAvg T lamSeq = ((1 : ℝ) / (T : ℝ)) • ∑ t ∈ Finset.range T, lamSeq t := rfl

/-- The step size $\eta = \frac{\sqrt{(R^2 + D^2)/(2T)}}{G}$ prescribed in Theorem 1. -/
@[expose] noncomputable def optimalStepSize (R D G : ℝ) (T : ℕ) : ℝ :=
  Real.sqrt ((R ^ 2 + D ^ 2) / (2 * (T : ℝ))) / G

theorem optimalStepSize_def (R D G : ℝ) (T : ℕ) :
    optimalStepSize R D G T = Real.sqrt ((R ^ 2 + D ^ 2) / (2 * (T : ℝ))) / G := rfl

theorem optimalStepSize_pos {R D G : ℝ} (hRD : 0 < R ^ 2 + D ^ 2) (hG : 0 < G)
    {T : ℕ} (hT : 0 < T) : 0 < optimalStepSize R D G T := by
  rw [optimalStepSize_def]
  have hT' : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  exact div_pos (Real.sqrt_pos.mpr (div_pos hRD (by positivity))) hG

/-- The high-probability convergence numerator
$\mu(\delta) = \sqrt{2} G \sqrt{R^2 + D^2} + 4 G (R + D) \sqrt{2 \ln(1/\delta)}$
with exact Azuma-Hoeffding diameter factor $4G(R+D)$. -/
@[expose] noncomputable def rateBound (R D G delta : ℝ) : ℝ :=
  Real.sqrt 2 * G * Real.sqrt (R ^ 2 + D ^ 2) +
    4 * G * (R + D) * Real.sqrt (2 * Real.log (1 / delta))

theorem rateBound_def (R D G delta : ℝ) :
    rateBound R D G delta =
      Real.sqrt 2 * G * Real.sqrt (R ^ 2 + D ^ 2) +
        4 * G * (R + D) * Real.sqrt (2 * Real.log (1 / delta)) := rfl

end Algorithm1

/-! ### Hilbert Projection One-Step Inequality -/

section ProjectionLemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Fundamental projected-gradient inequality: if `x' = Optimization.metricProj Ω (x - η • g)`
for a nonempty closed convex set `Ω` and `η > 0`, then for every `y ∈ Ω`,
`⟪g, x - y⟫_ℝ ≤ (‖x - y‖ ^ 2 - ‖x' - y‖ ^ 2) / (2 * η) + (η / 2) * ‖g‖ ^ 2`. -/
theorem inner_sub_le_proj_step {Ω : Set E} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x y : E} (hy : y ∈ Ω) (g : E) {eta : ℝ} (heta : 0 < eta) :
    let x' := Optimization.metricProj Ω (x - eta • g)
    ⟪g, x - y⟫_ℝ ≤ (‖x - y‖ ^ 2 - ‖x' - y‖ ^ 2) / (2 * eta) + (eta / 2) * ‖g‖ ^ 2 := by
  intro x'
  have hproj : ⟪(x - eta • g) - x', y - x'⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hne hclosed hconv (x - eta • g) hy
  have hproj' : ⟪x - x', y - x'⟫_ℝ ≤ eta * ⟪g, y - x'⟫_ℝ := by
    have hsub : (x - eta • g) - x' = (x - x') - eta • g := sub_right_comm x (eta • g) x'
    rw [hsub, inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hproj
    linarith
  have hyung : 2 * eta * ⟪g, x - x'⟫_ℝ - ‖x - x'‖ ^ 2 ≤ eta ^ 2 * ‖g‖ ^ 2 := by
    have hsq : 0 ≤ ‖eta • g - (x - x')‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg heta.le, mul_pow,
      inner_smul_left, RCLike.conj_to_real] at hsq
    linarith
  have hnorm_id : ‖x - y‖ ^ 2 - ‖x' - y‖ ^ 2 = ‖x - x'‖ ^ 2 - 2 * ⟪x - x', y - x'⟫_ℝ := by
    have hsplit : x - y = (x - x') + (x' - y) := (sub_add_sub_cancel x x' y).symm
    have hsplit2 : x' - y = -(y - x') := (neg_sub y x').symm
    rw [hsplit, norm_add_sq_real, hsplit2, inner_neg_right]
    ring
  have hinner_split : ⟪g, y - x'⟫_ℝ = ⟪g, x - x'⟫_ℝ - ⟪g, x - y⟫_ℝ := by
    have hsplit : y - x' = (x - x') - (x - y) := by abel
    rw [hsplit, inner_sub_right]
  have hmul : 2 * eta * ⟪g, x - y⟫_ℝ ≤ ‖x - y‖ ^ 2 - ‖x' - y‖ ^ 2 + eta ^ 2 * ‖g‖ ^ 2 := by
    have h1 : 2 * ⟪x - x', y - x'⟫_ℝ ≤ 2 * (eta * ⟪g, y - x'⟫_ℝ) := by linarith
    have h2 : 2 * (eta * ⟪g, y - x'⟫_ℝ) =
        2 * eta * ⟪g, x - x'⟫_ℝ - 2 * eta * ⟪g, x - y⟫_ℝ := by
      rw [hinner_split]
      ring
    linarith
  have h2eta : 0 < 2 * eta := by positivity
  have hdiv : (2 * eta * ⟪g, x - y⟫_ℝ) / (2 * eta) ≤
      (‖x - y‖ ^ 2 - ‖x' - y‖ ^ 2 + eta ^ 2 * ‖g‖ ^ 2) / (2 * eta) :=
    div_le_div_of_nonneg_right hmul h2eta.le
  calc ⟪g, x - y⟫_ℝ = (2 * eta * ⟪g, x - y⟫_ℝ) / (2 * eta) := by
        rw [mul_div_cancel_left₀ _ h2eta.ne']
    _ ≤ (‖x - y‖ ^ 2 - ‖x' - y‖ ^ 2 + eta ^ 2 * ‖g‖ ^ 2) / (2 * eta) := hdiv
    _ = (‖x - y‖ ^ 2 - ‖x' - y‖ ^ 2) / (2 * eta) + (eta / 2) * ‖g‖ ^ 2 := by
        field_simp [h2eta.ne']

end ProjectionLemma

end Papers.arxiv_1211_6013
