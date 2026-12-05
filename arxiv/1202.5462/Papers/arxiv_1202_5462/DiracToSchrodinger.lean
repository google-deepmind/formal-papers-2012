module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregg M. Gallatin, Ben McMorran,
   "Propagation of Vortex Electron Wave Functions in a Magnetic Field", arXiv:1202.5462 (v1),
   https://arxiv.org/abs/1202.5462v1, DOI: https://doi.org/10.1103/PhysRevA.86.012701. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dirac.ThreeOne
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# From the Dirac Equation to the Weak-Field Pauli Equation

Formalization of Section 2 and Equations `(1.1)`–`(1.7)` of Gallatin–McMorran (`arXiv:1202.5462v1`):

* Levi-Civita tensors `leviCivita3` and `leviCivita2`, Pauli basis matrices `pauliMat`, and
  Dirac-basis gamma matrices `diracBasisGamma` satisfying the `(1, 3)` Clifford relations;
* Covariant derivatives `covDeriv`, field strength `fieldStrength`, commutator `(1.2)`, and
  squared Dirac equation `(1.3)` for any `(1, 3)` Clifford representation (`TauCeti.diracGamma`
  and `diracBasisGamma`);
* Symmetric gauge expansion `(1.4)` isolating the quadratic `A²` term, `(1.5)`, and block
  decoupling `(1.6)`–`(1.7)` with `g_L = 1` and `g_S = 2` for general constant magnetic field
  `B_vec`.
-/

public section

open Matrix Complex
open scoped Topology

namespace Papers.arxiv_1202_5462

/-! ### Levi-Civita tensors, Pauli matrices, and Dirac-basis gamma matrices -/

/-- Three-dimensional totally antisymmetric Levi-Civita tensor on `Fin 3`. -/
def leviCivita3 (i j k : Fin 3) : ℝ :=
  if (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (2, 0, 1) then 1
  else if (i, j, k) = (0, 2, 1) ∨ (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (1, 0, 2) then -1
  else 0

/-- Applied formula for `leviCivita3`. -/
theorem leviCivita3_apply (i j k : Fin 3) :
    leviCivita3 i j k =
      if (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (2, 0, 1) then 1
      else if (i, j, k) = (0, 2, 1) ∨ (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (1, 0, 2) then -1
      else 0 := by rfl

@[simp] theorem leviCivita3_012 : leviCivita3 0 1 2 = 1 := by simp [leviCivita3_apply]
@[simp] theorem leviCivita3_120 : leviCivita3 1 2 0 = 1 := by simp [leviCivita3_apply]
@[simp] theorem leviCivita3_201 : leviCivita3 2 0 1 = 1 := by simp [leviCivita3_apply]
@[simp] theorem leviCivita3_021 : leviCivita3 0 2 1 = -1 := by simp [leviCivita3_apply]
@[simp] theorem leviCivita3_210 : leviCivita3 2 1 0 = -1 := by simp [leviCivita3_apply]
@[simp] theorem leviCivita3_102 : leviCivita3 1 0 2 = -1 := by simp [leviCivita3_apply]

/-- `leviCivita3` vanishes when the first two indices agree. -/
@[simp] theorem leviCivita3_self_left (i j : Fin 3) : leviCivita3 i i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [leviCivita3_apply]

/-- `leviCivita3` vanishes when the outer two indices agree. -/
@[simp] theorem leviCivita3_self_mid (i j : Fin 3) : leviCivita3 i j i = 0 := by
  fin_cases i <;> fin_cases j <;> simp [leviCivita3_apply]

/-- `leviCivita3` vanishes when the last two indices agree. -/
@[simp] theorem leviCivita3_self_right (i j : Fin 3) : leviCivita3 j i i = 0 := by
  fin_cases i <;> fin_cases j <;> simp [leviCivita3_apply]

/-- Cyclic invariance of `leviCivita3`. -/
theorem leviCivita3_cyclic (i j k : Fin 3) : leviCivita3 i j k = leviCivita3 j k i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3_apply]

/-- Antisymmetry of `leviCivita3` in its first two arguments. -/
theorem leviCivita3_swap_left (i j k : Fin 3) : leviCivita3 i j k = -leviCivita3 j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3_apply]

/-- Contraction identity `∑ i j, ε_{ijk} ε_{ijm} = 2 δ_{km}`. -/
theorem leviCivita3_sum_mul (k m : Fin 3) :
    ∑ i : Fin 3, ∑ j : Fin 3, leviCivita3 i j k * leviCivita3 i j m =
      if k = m then 2 else 0 := by
  fin_cases k <;> fin_cases m <;> simp [Fin.sum_univ_three, leviCivita3_apply] <;> norm_num

/-- Cross product expressed via `leviCivita3`. -/
theorem crossProduct_eq_sum_leviCivita3 (u v : Fin 3 → ℝ) (k : Fin 3) :
    (u ⨯₃ v) k = ∑ i : Fin 3, ∑ j : Fin 3, leviCivita3 i j k * u i * v j := by
  fin_cases k <;> simp [crossProduct, Fin.sum_univ_three, leviCivita3_apply] <;> ring

/-- Two-dimensional totally antisymmetric Levi-Civita tensor on `Fin 2`. -/
def leviCivita2 (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Applied formula for `leviCivita2`. -/
theorem leviCivita2_apply (i j : Fin 2) :
    leviCivita2 i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by rfl

@[simp] theorem leviCivita2_01 : leviCivita2 0 1 = 1 := by simp [leviCivita2_apply]
@[simp] theorem leviCivita2_10 : leviCivita2 1 0 = -1 := by simp [leviCivita2_apply]

/-- Diagonal entries of `leviCivita2` vanish. -/
@[simp] theorem leviCivita2_self (i : Fin 2) : leviCivita2 i i = 0 := by
  fin_cases i <;> simp [leviCivita2_apply]

/-- Embedding of `leviCivita2` as the third-axis slice of `leviCivita3`. -/
theorem leviCivita3_castSucc_two (i j : Fin 2) :
    leviCivita3 i.castSucc j.castSucc 2 = leviCivita2 i j := by
  fin_cases i <;> fin_cases j <;> simp [leviCivita3_apply, leviCivita2_apply]

/-- The `k`-th Pauli matrix `σ^{k+1}` via `TauCeti.pauli`. -/
def pauliMat (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli (Pi.single k 1)

/-- Function-level definition of `pauliMat`. -/
theorem pauliMat_def : pauliMat = fun k : Fin 3 => TauCeti.pauli (Pi.single k 1) := by rfl

/-- Applied formula for `pauliMat`. -/
@[simp] theorem pauliMat_apply (k : Fin 3) :
    pauliMat k = TauCeti.pauli (Pi.single k 1) := by rfl

/-- Explicit matrix entries of the first Pauli matrix. -/
theorem pauliMat_zero : pauliMat 0 = !![0, 1; 1, 0] := by
  rw [pauliMat_apply, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit matrix entries of the second Pauli matrix. -/
theorem pauliMat_one : pauliMat 1 = !![0, -I; I, 0] := by
  rw [pauliMat_apply, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit matrix entries of the third Pauli matrix. -/
theorem pauliMat_two : pauliMat 2 = !![1, 0; 0, -1] := by
  rw [pauliMat_apply, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Pauli anticommutation relation `{σ^i, σ^j} = 2 δ_{ij} I`. -/
theorem pauliMat_mul_add_mul_swap (i j : Fin 3) :
    pauliMat i * pauliMat j + pauliMat j * pauliMat i = (if i = j then (2 : ℂ) else 0) • 1 := by
  rw [pauliMat_apply, pauliMat_apply, TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli,
    dotProduct_comm (Pi.single j 1), ← cross_anticomm, map_neg, smul_neg]
  fin_cases i <;> fin_cases j <;> simp [two_smul]

/-- Pauli commutation relation `[σ^i, σ^j] = 2 i ∑_k ε_{ijk} σ^k`. -/
theorem pauliMat_mul_sub_mul_pauliMat (i j : Fin 3) :
    pauliMat i * pauliMat j - pauliMat j * pauliMat i =
      (2 * I) • ∑ k : Fin 3, leviCivita3 i j k • pauliMat k := by
  rw [pauliMat_apply, pauliMat_apply, TauCeti.pauli_mul_sub_mul_pauli]
  have hcross : Pi.single i (1 : ℝ) ⨯₃ Pi.single j 1 =
      ∑ k : Fin 3, leviCivita3 i j k • Pi.single k 1 := by
    ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [crossProduct, Fin.sum_univ_three]
  rw [hcross, map_sum]; simp only [map_smul, pauliMat_apply]

/-- Standard Dirac-basis gamma matrices `γ^μ` in block form. -/
def diracBasisGamma (μ : Fin 4) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Fin.cases (fromBlocks 1 0 0 (-1)) (fun k => fromBlocks 0 (pauliMat k) (-pauliMat k) 0) μ

/-- Time-component Dirac-basis gamma matrix `γ⁰`. -/
@[simp] theorem diracBasisGamma_zero : diracBasisGamma 0 = fromBlocks 1 0 0 (-1) := by rfl

/-- Spatial Dirac-basis gamma matrices `γ^{k+1}`. -/
@[simp] theorem diracBasisGamma_succ (k : Fin 3) :
    diracBasisGamma k.succ = fromBlocks 0 (pauliMat k) (-pauliMat k) 0 := by rfl

/-- Dirac-basis gamma matrices satisfy the Minkowski Clifford anticommutation relations. -/
theorem diracBasisGamma_mul_add_mul_swap (μ ν : Fin 4) :
    diracBasisGamma μ * diracBasisGamma ν + diracBasisGamma ν * diracBasisGamma μ =
      (if μ = ν then 2 * (TauCeti.realCliffordWeight 1 3 μ : ℂ) else 0) • 1 := by
  induction μ using Fin.cases with
  | zero => induction ν using Fin.cases with
    | zero =>
      simp only [diracBasisGamma_zero, fromBlocks_multiply, mul_one, mul_zero, add_zero,
        zero_add, neg_mul, fromBlocks_add, ↓reduceIte]
      rw [TauCeti.realCliffordWeight_of_lt (by decide)]
      ext (a | a) (b | b) <;> simp [Matrix.one_apply] <;> split_ifs <;> norm_num
    | succ j => simp [diracBasisGamma_zero, diracBasisGamma_succ, fromBlocks_multiply,
        fromBlocks_add, (Fin.succ_ne_zero j).symm]
  | succ i => induction ν using Fin.cases with
    | zero => simp [diracBasisGamma_zero, diracBasisGamma_succ, fromBlocks_multiply,
        fromBlocks_add, Fin.succ_ne_zero i]
    | succ j =>
      simp only [diracBasisGamma_succ, fromBlocks_multiply, mul_zero, add_zero, zero_mul,
        mul_neg, neg_mul, zero_add, neg_zero, Fin.succ_inj, fromBlocks_add]
      rw [TauCeti.realCliffordWeight_of_le (Nat.succ_le_succ (Nat.zero_le _)), ← neg_add,
        pauliMat_mul_add_mul_swap]
      split_ifs with hij
      · subst hij; ext (a | a) (b | b) <;> simp [Matrix.one_apply] <;> split_ifs <;> norm_num
      · simp

/-- Predicate asserting that `γ` satisfies the Minkowski Clifford relations. -/
def IsDiracClifford {n : Type*} [Fintype n] [DecidableEq n] (γ : Fin 4 → Matrix n n ℂ) : Prop :=
  ∀ μ ν : Fin 4, γ μ * γ ν + γ ν * γ μ =
    (if μ = ν then 2 * (TauCeti.realCliffordWeight 1 3 μ : ℂ) else 0) • 1

/-- `TauCeti.diracGamma` satisfies `IsDiracClifford`. -/
theorem isDiracClifford_tauCeti : IsDiracClifford TauCeti.diracGamma :=
  TauCeti.diracGamma_mul_add_mul_swap

/-- `diracBasisGamma` satisfies `IsDiracClifford`. -/
theorem isDiracClifford_diracBasis : IsDiracClifford diracBasisGamma :=
  diracBasisGamma_mul_add_mul_swap

/-- Spin matrix `σ^{μν} = (i / 2) [γ^μ, γ^ν]` associated to gamma matrices `γ`. -/
noncomputable def diracSigma {n : Type*} [Fintype n]
    (γ : Fin 4 → Matrix n n ℂ) (μ ν : Fin 4) : Matrix n n ℂ := (I / 2) • (γ μ * γ ν - γ ν * γ μ)

/-- Applied formula for `diracSigma`. -/
theorem diracSigma_apply {n : Type*} [Fintype n] (γ : Fin 4 → Matrix n n ℂ)
    (μ ν : Fin 4) : diracSigma γ μ ν = (I / 2) • (γ μ * γ ν - γ ν * γ μ) := by rfl

/-- Antisymmetry `σ^{νμ} = -σ^{μν}` of `diracSigma`. -/
theorem diracSigma_antisymm {n : Type*} [Fintype n]
    (γ : Fin 4 → Matrix n n ℂ) (μ ν : Fin 4) : diracSigma γ ν μ = -diracSigma γ μ ν := by
  simp only [diracSigma_apply, ← smul_neg, neg_sub]

/-- Diagonal entries `σ^{μμ}` vanish. -/
@[simp] theorem diracSigma_self {n : Type*} [Fintype n]
    (γ : Fin 4 → Matrix n n ℂ) (μ : Fin 4) : diracSigma γ μ μ = 0 := by simp [diracSigma_apply]

/-- Spatial block form of `diracSigma` in the Dirac basis. -/
theorem diracSigma_diracBasisGamma_spatial (i j : Fin 3) :
    diracSigma diracBasisGamma i.succ j.succ =
      ∑ k : Fin 3, leviCivita3 i j k • fromBlocks (pauliMat k) 0 0 (pauliMat k) := by
  rw [diracSigma_apply, diracBasisGamma_succ, diracBasisGamma_succ]
  simp only [fromBlocks_multiply, mul_zero, add_zero, zero_mul, mul_neg, neg_mul, zero_add,
    neg_zero, sub_eq_add_neg, fromBlocks_neg, neg_neg, fromBlocks_add]
  rw [show -(pauliMat i * pauliMat j) + pauliMat j * pauliMat i =
      -(pauliMat i * pauliMat j - pauliMat j * pauliMat i) by abel,
    pauliMat_mul_sub_mul_pauliMat, fromBlocks_smul, smul_zero, smul_neg, smul_smul,
    show (I / 2) * (2 * I) = (-1 : ℂ) by linear_combination I_mul_I, neg_one_smul, neg_neg,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [fromBlocks_smul, smul_zero, fromBlocks_add, add_zero]

/-! ### Spacetime partials, covariant derivatives, and squared Dirac equation -/

/-- Directional partial derivative `∂_μ f` along standard basis vector `e_μ` on `Fin 4 → ℝ`. -/
noncomputable def spacetimePartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Fin 4) (f : (Fin 4 → ℝ) → E) (x : Fin 4 → ℝ) : E := fderiv ℝ f x (Pi.single μ 1)

/-- Function-level definition of `spacetimePartial`. -/
theorem spacetimePartial_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (spacetimePartial : Fin 4 → ((Fin 4 → ℝ) → E) → (Fin 4 → ℝ) → E) =
      fun μ f x => fderiv ℝ f x (Pi.single μ 1) := by rfl

/-- Applied formula for `spacetimePartial`. -/
@[simp] theorem spacetimePartial_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Fin 4) (f : (Fin 4 → ℝ) → E) (x : Fin 4 → ℝ) :
    spacetimePartial μ f x = fderiv ℝ f x (Pi.single μ 1) := by rfl

/-- Second partial derivative `∂_μ (∂_ν f)` on `Fin 4 → ℝ`. -/
noncomputable def secondPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ ν : Fin 4) (f : (Fin 4 → ℝ) → E) (x : Fin 4 → ℝ) : E :=
  spacetimePartial μ (spacetimePartial ν f) x

/-- Applied formula for `secondPartial`. -/
@[simp] theorem secondPartial_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ ν : Fin 4) (f : (Fin 4 → ℝ) → E) (x : Fin 4 → ℝ) :
    secondPartial μ ν f x = spacetimePartial μ (spacetimePartial ν f) x := by rfl

/-- Symmetry of mixed second partial derivatives for `C²` functions on `Fin 4 → ℝ`. -/
theorem secondPartial_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (hf : ContDiffAt ℝ 2 f x) (μ ν : Fin 4) :
    secondPartial μ ν f x = secondPartial ν μ f x := by
  simp only [secondPartial_apply, spacetimePartial_def]
  exact TauCeti.fderiv_fderiv_apply_comm hf (by simp) (Pi.single ν 1) (Pi.single μ 1)

/-- Gauge covariant derivative `D_μ ψ = ħ ∂_μ ψ - i e A_μ ψ`. -/
noncomputable def covDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] (hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (μ : Fin 4) (ψ : (Fin 4 → ℝ) → E) (x : Fin 4 → ℝ) : E :=
  (hbar : ℂ) • spacetimePartial μ ψ x - (I * ((e * A μ x : ℝ) : ℂ)) • ψ x

/-- Function-level definition of `covDeriv`. -/
theorem covDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ) : covDeriv (E := E) hbar e A = fun μ ψ x =>
      (hbar : ℂ) • spacetimePartial μ ψ x - (I * ((e * A μ x : ℝ) : ℂ)) • ψ x := by rfl

/-- Applied formula for `covDeriv`. -/
@[simp] theorem covDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] (hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ : Fin 4)
    (ψ : (Fin 4 → ℝ) → E) (x : Fin 4 → ℝ) : covDeriv hbar e A μ ψ x =
      (hbar : ℂ) • spacetimePartial μ ψ x - (I * ((e * A μ x : ℝ) : ℂ)) • ψ x := by rfl

/-- Electromagnetic field strength tensor `F_{μν} = ∂_μ A_ν - ∂_ν A_μ`. -/
noncomputable def fieldStrength (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  spacetimePartial μ (A ν) x - spacetimePartial ν (A μ) x

/-- Applied formula for `fieldStrength`. -/
theorem fieldStrength_apply (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    fieldStrength A μ ν x = spacetimePartial μ (A ν) x - spacetimePartial ν (A μ) x := by rfl

/-- Antisymmetry `F_{νμ} = -F_{μν}` of `fieldStrength`. -/
theorem fieldStrength_antisymm (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    fieldStrength A ν μ x = -fieldStrength A μ ν x := by simp [fieldStrength_apply]

/-- Diagonal components `F_{μμ}` vanish. -/
@[simp] theorem fieldStrength_self (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    fieldStrength A μ μ x = 0 := by simp [fieldStrength_apply]

private def mulVecCLM {m n : Type*} [Fintype n] (M : Matrix m n ℂ) :
    (n → ℂ) →L[ℝ] (m → ℂ) where
  toFun := M.mulVec
  map_add' := Matrix.mulVec_add M
  map_smul' c u := by
    change M.mulVec ((c : ℝ) • u) = (c : ℝ) • M.mulVec u
    rw [← Complex.coe_smul, Matrix.mulVec_smul, Complex.coe_smul]
  cont := by
    change Continuous fun u : n → ℂ => fun i => ∑ j : n, M i j * u j
    classical
    exact continuous_pi fun i => Finset.induction_on Finset.univ (by simp [continuous_const])
      fun j s hjs hs => by
        simp_rw [Finset.sum_insert hjs]
        exact (continuous_const.mul (continuous_apply j)).add hs

private lemma spacetimePartial_const_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (μ : Fin 4)
    {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f x) :
    spacetimePartial μ (fun y => L (f y)) x = L (spacetimePartial μ f x) := by
  rw [spacetimePartial_apply, spacetimePartial_apply]
  change fderiv ℝ (⇑L ∘ f) x (Pi.single μ 1) = _
  rw [(L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]

private lemma spacetimePartial_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (c : ℂ) (μ : Fin 4) {f : (Fin 4 → ℝ) → E}
    {x : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f x) :
    spacetimePartial μ (fun y => c • f y) x = c • spacetimePartial μ f x :=
  spacetimePartial_const_clm ((c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ) μ hf

private lemma spacetimePartial_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Fin 4) {f g : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : spacetimePartial μ (fun y => f y - g y) x =
      spacetimePartial μ f x - spacetimePartial μ g x := by
  change fderiv ℝ (f - g) x (Pi.single μ 1) = _; rw [fderiv_sub hf hg]; rfl

private lemma spacetimePartial_real_smul_cplx {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (c : ℂ) (μ : Fin 4)
    {a : (Fin 4 → ℝ) → ℝ} {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    spacetimePartial μ (fun y => (c * (a y : ℂ)) • f y) x =
      (c * ((spacetimePartial μ a x : ℝ) : ℂ)) • f x +
        (c * (a x : ℂ)) • spacetimePartial μ f x := by
  let L : ℝ →L[ℝ] ℂ := c • Complex.ofRealCLM
  rw [spacetimePartial_apply,
    show (fun y => (c * (a y : ℂ)) • f y) = (⇑L ∘ a) • f from by ext y; simp [L, smul_eq_mul],
    ((L.hasFDerivAt.comp x ha.hasFDerivAt).smul hf.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, L, Complex.ofRealCLM_apply, spacetimePartial_apply,
    smul_eq_mul]; exact add_comm _ _

private lemma differentiableAt_spacetimePartial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ν : Fin 4) {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (spacetimePartial ν f) x := by
  rw [spacetimePartial_def]
  exact (ContinuousLinearMap.apply ℝ E (Pi.single ν 1)).differentiableAt.comp x
    ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp))

private lemma differentiableAt_covDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (ν : Fin 4) {ψ : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : DifferentiableAt ℝ (A ν) x) : DifferentiableAt ℝ (covDeriv hbar e A ν ψ) x := by
  let L : ℝ →L[ℝ] ℂ := (I * (e : ℂ)) • Complex.ofRealCLM
  rw [covDeriv_def]; dsimp only
  rw [show (fun y => (hbar : ℂ) • spacetimePartial ν ψ y - (I * ((e * A ν y : ℝ) : ℂ)) • ψ y) =
      ((hbar : ℂ) • spacetimePartial ν ψ) - ((fun y => L (A ν y)) • ψ) from by
    ext y; change _ = (hbar : ℂ) • spacetimePartial ν ψ y - L (A ν y) • ψ y
    congr 2; simp [L, smul_apply, mul_assoc]]
  exact ((differentiableAt_spacetimePartial ν hψ).const_smul (hbar : ℂ)).sub
    ((L.differentiableAt.comp x hA).smul (hψ.differentiableAt (by simp)))

private lemma covDeriv_expand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (μ ν : Fin 4) {ψ : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : DifferentiableAt ℝ (A ν) x) : covDeriv hbar e A μ (covDeriv hbar e A ν ψ) x =
      ((hbar ^ 2 : ℝ) : ℂ) • secondPartial μ ν ψ x -
        (I * ((e * hbar * spacetimePartial μ (A ν) x : ℝ) : ℂ)) • ψ x -
        (I * ((e * hbar * A ν x : ℝ) : ℂ)) • spacetimePartial μ ψ x -
        (I * ((e * hbar * A μ x : ℝ) : ℂ)) • spacetimePartial ν ψ x -
        ((e ^ 2 * A μ x * A ν x : ℝ) : ℂ) • ψ x := by
  let L : ℝ →L[ℝ] ℂ := (I * (e : ℂ)) • Complex.ofRealCLM
  have hdψ := hψ.differentiableAt (by simp); have hdP := differentiableAt_spacetimePartial ν hψ
  have hcov_eq : covDeriv hbar e A ν ψ =
      (hbar : ℂ) • spacetimePartial ν ψ - ((fun z => L (A ν z)) • ψ) := by
    ext y; change _ = (hbar : ℂ) • spacetimePartial ν ψ y - L (A ν y) • ψ y
    rw [covDeriv_apply]; congr 2; simp [L, smul_apply, mul_assoc]
  have hL_eq : (fun z => L (A ν z)) • ψ = fun y => ((I * (e : ℂ)) * (A ν y : ℂ)) • ψ y := by
    ext y; change L (A ν y) • ψ y = _; simp [L, smul_apply, mul_assoc]
  rw [covDeriv_apply, show spacetimePartial μ (covDeriv hbar e A ν ψ) x =
      spacetimePartial μ (fun y => (hbar : ℂ) • spacetimePartial ν ψ y) x -
        spacetimePartial μ (fun y => ((I * (e : ℂ)) * (A ν y : ℂ)) • ψ y) x from by
    rw [hcov_eq, ← hL_eq]; exact spacetimePartial_sub μ (hdP.const_smul (hbar : ℂ))
      ((L.differentiableAt.comp x hA).smul hdψ),
    spacetimePartial_const_smul (hbar : ℂ) μ hdP,
    spacetimePartial_real_smul_cplx (I * (e : ℂ)) μ hA hdψ]
  simp only [covDeriv_apply, smul_sub, smul_add, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  have hsq : ((I * (e : ℂ) * (A μ x : ℂ)) * (I * (e : ℂ) * (A ν x : ℂ))) =
      -((e : ℂ) ^ 2 * (A μ x : ℂ) * (A ν x : ℂ)) := by
    linear_combination (e : ℂ) ^ 2 * (A μ x : ℂ) * (A ν x : ℂ) * I_mul_I
  calc _ = ((hbar : ℂ) * (hbar : ℂ)) • secondPartial μ ν ψ x -
        ((hbar : ℂ) * (I * (e : ℂ) * ((spacetimePartial μ (A ν) x : ℝ) : ℂ))) • ψ x -
        ((hbar : ℂ) * (I * (e : ℂ) * (A ν x : ℂ))) • spacetimePartial μ ψ x -
        (I * (e : ℂ) * (A μ x : ℂ) * (hbar : ℂ)) • spacetimePartial ν ψ x +
        ((I * (e : ℂ) * (A μ x : ℂ)) * (I * (e : ℂ) * (A ν x : ℂ))) • ψ x := by
          rw [secondPartial_apply]; simp only [mul_assoc]; abel
    _ = _ := by rw [hsq, neg_smul, ← sub_eq_add_neg]; congr 2 <;> ring_nf

/-- Commutator `[D_μ, D_ν] ψ = -i e ħ F_{μν} ψ` on `C²` spinor fields and differentiable
gauge potentials. -/
theorem covDeriv_commutator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (μ ν : Fin 4) {ψ : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (hAμ : DifferentiableAt ℝ (A μ) x) (hAν : DifferentiableAt ℝ (A ν) x) :
    covDeriv hbar e A μ (covDeriv hbar e A ν ψ) x -
        covDeriv hbar e A ν (covDeriv hbar e A μ ψ) x =
      (-I * ((e * hbar * fieldStrength A μ ν x : ℝ) : ℂ)) • ψ x := by
  rw [covDeriv_expand hbar e A μ ν hψ hAν, covDeriv_expand hbar e A ν μ hψ hAμ,
    secondPartial_comm hψ μ ν, show e ^ 2 * A ν x * A μ x = e ^ 2 * A μ x * A ν x by ring]
  simp only [fieldStrength_apply, Complex.ofReal_sub, Complex.ofReal_mul]
  calc _ = (-(I * ((e : ℂ) * (hbar : ℂ) * ((spacetimePartial μ (A ν) x : ℝ) : ℂ))) +
        I * ((e : ℂ) * (hbar : ℂ) * ((spacetimePartial ν (A μ) x : ℝ) : ℂ))) • ψ x := by
          simp only [add_smul, neg_smul]; abel
    _ = _ := by congr 1; ring

/-- Decomposition `γ^μ γ^ν D_μ D_ν ψ = D^μ D_μ ψ - (e ħ / 2) σ^{μν} F_{μν} ψ` for any
`(1, 3)` Clifford matrices `γ`. -/
theorem gamma_covDeriv_sq {n : Type*} [Fintype n] [DecidableEq n]
    {γ : Fin 4 → Matrix n n ℂ} (hγ : IsDiracClifford γ) (hbar e : ℝ)
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) {ψ : (Fin 4 → ℝ) → (n → ℂ)} {x : Fin 4 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hA : ∀ μ, ContDiffAt ℝ 1 (A μ) x) : ∑ μ : Fin 4, ∑ ν : Fin 4,
      (γ μ * γ ν).mulVec (covDeriv hbar e A μ (covDeriv hbar e A ν ψ) x) =
      ∑ μ : Fin 4, (TauCeti.realCliffordWeight 1 3 μ : ℂ) •
          covDeriv hbar e A μ (covDeriv hbar e A μ ψ) x - ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((e * hbar * fieldStrength A μ ν x / 2 : ℝ) : ℂ) • (diracSigma γ μ ν).mulVec (ψ x) := by
  let T : Fin 4 → Fin 4 → (n → ℂ) := fun μ ν => covDeriv hbar e A μ (covDeriv hbar e A ν ψ) x
  have hsplit : ∀ μ ν : Fin 4, γ μ * γ ν = (if μ = ν then
      (TauCeti.realCliffordWeight 1 3 μ : ℂ) else 0) • 1 + (-I) • diracSigma γ μ ν := fun μ ν => by
    have hcl := hγ μ ν; rw [diracSigma_apply, smul_smul,
      show -I * (I / 2) = (1 / 2 : ℂ) by linear_combination -(1 / 2 : ℂ) * I_mul_I]
    ext a b; have hij := congr_fun (congr_fun hcl a) b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply] at hij ⊢; split_ifs at hij ⊢ <;> linear_combination (1 / 2 : ℂ) * hij
  have hsum_symm : ∑ μ : Fin 4, ∑ ν : Fin 4, ((if μ = ν then
        (TauCeti.realCliffordWeight 1 3 μ : ℂ) else 0) • (1 : Matrix n n ℂ)).mulVec (T μ ν) =
      ∑ μ : Fin 4, (TauCeti.realCliffordWeight 1 3 μ : ℂ) • T μ μ := Finset.sum_congr rfl fun μ _ =>
    by rw [Finset.sum_eq_single μ (fun ν _ hne => by simp [hne.symm]) (by simp)]
       simp [smul_mulVec, one_mulVec]
  have hsum_anti : ∑ μ : Fin 4, ∑ ν : Fin 4, ((-I) • diracSigma γ μ ν).mulVec (T μ ν) =
      - ∑ μ : Fin 4, ∑ ν : Fin 4,
        ((e * hbar * fieldStrength A μ ν x / 2 : ℝ) : ℂ) • (diracSigma γ μ ν).mulVec (ψ x) := by
    have h2 : (2 : ℂ) • ∑ μ : Fin 4, ∑ ν : Fin 4, ((-I) • diracSigma γ μ ν).mulVec (T μ ν) =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          -((e * hbar * fieldStrength A μ ν x : ℝ) : ℂ) • (diracSigma γ μ ν).mulVec (ψ x) := by
      rw [two_smul]; conv_lhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ν _ => ?_
      have hcomm := covDeriv_commutator hbar e A μ ν hψ
        ((hA μ).differentiableAt (by simp)) ((hA ν).differentiableAt (by simp))
      rw [diracSigma_antisymm γ μ ν, smul_neg, neg_mulVec, ← sub_eq_add_neg, ← mulVec_sub, hcomm,
        smul_mulVec, mulVec_smul, smul_smul]
      congr 1; linear_combination ((e * hbar * fieldStrength A μ ν x : ℝ) : ℂ) * I_mul_I
    rw [show ∑ μ : Fin 4, ∑ ν : Fin 4, ((-I) • diracSigma γ μ ν).mulVec (T μ ν) = (1 / 2 : ℂ) •
        ((2 : ℂ) • ∑ μ : Fin 4, ∑ ν : Fin 4, ((-I) • diracSigma γ μ ν).mulVec (T μ ν))
      from by rw [smul_smul]; norm_num, h2, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_; rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => by
      rw [neg_smul, smul_neg, smul_smul]; congr 2; push_cast; ring
  simp_rw [hsplit, add_mulVec, Finset.sum_add_distrib]; rw [hsum_symm, hsum_anti, sub_eq_add_neg]

/-- Instantiation of the covariant-derivative square identity for `TauCeti.diracGamma`. -/
theorem gamma_covDeriv_sq_tauCeti (hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    {ψ : (Fin 4 → ℝ) → (Fin 2 ⊕ Fin 2 → ℂ)} {x : Fin 4 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : ∀ μ, ContDiffAt ℝ 1 (A μ) x) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, (TauCeti.diracGamma μ * TauCeti.diracGamma ν).mulVec
        (covDeriv hbar e A μ (covDeriv hbar e A ν ψ) x) =
      ∑ μ : Fin 4, (TauCeti.realCliffordWeight 1 3 μ : ℂ) •
          covDeriv hbar e A μ (covDeriv hbar e A μ ψ) x - ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((e * hbar * fieldStrength A μ ν x / 2 : ℝ) : ℂ) •
            (diracSigma TauCeti.diracGamma μ ν).mulVec (ψ x) :=
  gamma_covDeriv_sq isDiracClifford_tauCeti hbar e A hψ hA

/-- Instantiation of the covariant-derivative square identity for `diracBasisGamma`. -/
theorem gamma_covDeriv_sq_diracBasis (hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    {ψ : (Fin 4 → ℝ) → (Fin 2 ⊕ Fin 2 → ℂ)} {x : Fin 4 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : ∀ μ, ContDiffAt ℝ 1 (A μ) x) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, (diracBasisGamma μ * diracBasisGamma ν).mulVec
        (covDeriv hbar e A μ (covDeriv hbar e A ν ψ) x) =
      ∑ μ : Fin 4, (TauCeti.realCliffordWeight 1 3 μ : ℂ) •
          covDeriv hbar e A μ (covDeriv hbar e A μ ψ) x - ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((e * hbar * fieldStrength A μ ν x / 2 : ℝ) : ℂ) •
            (diracSigma diracBasisGamma μ ν).mulVec (ψ x) :=
  gamma_covDeriv_sq isDiracClifford_diracBasis hbar e A hψ hA

/-- Relativistic Dirac operator `(i γ^μ D_μ - m c) ψ`. -/
noncomputable def diracOp {n : Type*} [Fintype n]
    (γ : Fin 4 → Matrix n n ℂ) (m c hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (ψ : (Fin 4 → ℝ) → (n → ℂ)) (x : Fin 4 → ℝ) : n → ℂ :=
  ∑ μ : Fin 4, (I • γ μ).mulVec (covDeriv hbar e A μ ψ x) - ((m * c : ℝ) : ℂ) • ψ x

/-- Applied formula for `diracOp`. -/
@[simp] theorem diracOp_apply {n : Type*} [Fintype n]
    (γ : Fin 4 → Matrix n n ℂ) (m c hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (ψ : (Fin 4 → ℝ) → (n → ℂ)) (x : Fin 4 → ℝ) : diracOp γ m c hbar e A ψ x =
      ∑ μ : Fin 4, (I • γ μ).mulVec (covDeriv hbar e A μ ψ x) - ((m * c : ℝ) : ℂ) • ψ x := by rfl

/-- Conjugate Dirac operator `(i γ^μ D_μ + m c) ψ`. -/
noncomputable def diracOpConj {n : Type*} [Fintype n]
    (γ : Fin 4 → Matrix n n ℂ) (m c hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (ψ : (Fin 4 → ℝ) → (n → ℂ)) (x : Fin 4 → ℝ) : n → ℂ :=
  ∑ μ : Fin 4, (I • γ μ).mulVec (covDeriv hbar e A μ ψ x) + ((m * c : ℝ) : ℂ) • ψ x

/-- Applied formula for `diracOpConj`. -/
@[simp] theorem diracOpConj_apply {n : Type*} [Fintype n]
    (γ : Fin 4 → Matrix n n ℂ) (m c hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (ψ : (Fin 4 → ℝ) → (n → ℂ)) (x : Fin 4 → ℝ) : diracOpConj γ m c hbar e A ψ x =
      ∑ μ : Fin 4, (I • γ μ).mulVec (covDeriv hbar e A μ ψ x) + ((m * c : ℝ) : ℂ) • ψ x := by rfl

/-- Squared Dirac operator `(D^μ D_μ - (e ħ / 2) σ^{μν} F_{μν} + m² c²) ψ`. -/
noncomputable def diracSqOp {n : Type*} [Fintype n]
    (γ : Fin 4 → Matrix n n ℂ) (m c hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (ψ : (Fin 4 → ℝ) → (n → ℂ)) (x : Fin 4 → ℝ) : n → ℂ :=
  ∑ μ : Fin 4, (TauCeti.realCliffordWeight 1 3 μ : ℂ) •
      covDeriv hbar e A μ (covDeriv hbar e A μ ψ) x - ∑ μ : Fin 4, ∑ ν : Fin 4,
      ((e * hbar * fieldStrength A μ ν x / 2 : ℝ) : ℂ) • (diracSigma γ μ ν).mulVec (ψ x) +
    ((m ^ 2 * c ^ 2 : ℝ) : ℂ) • ψ x

/-- Applied formula for `diracSqOp`. -/
@[simp] theorem diracSqOp_apply {n : Type*} [Fintype n]
    (γ : Fin 4 → Matrix n n ℂ) (m c hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (ψ : (Fin 4 → ℝ) → (n → ℂ)) (x : Fin 4 → ℝ) : diracSqOp γ m c hbar e A ψ x =
      ∑ μ : Fin 4, (TauCeti.realCliffordWeight 1 3 μ : ℂ) •
          covDeriv hbar e A μ (covDeriv hbar e A μ ψ) x - ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((e * hbar * fieldStrength A μ ν x / 2 : ℝ) : ℂ) • (diracSigma γ μ ν).mulVec (ψ x) +
        ((m ^ 2 * c ^ 2 : ℝ) : ℂ) • ψ x := by rfl

private lemma covDeriv_const_clm {n m : Type*} [Fintype n] [Fintype m]
    (L : (n → ℂ) →L[ℝ] (m → ℂ)) (hL : ∀ c : ℂ, ∀ v, L (c • v) = c • L v) (hbar e : ℝ)
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ : Fin 4) {ψ : (Fin 4 → ℝ) → (n → ℂ)} {x : Fin 4 → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) :
    covDeriv hbar e A μ (fun y => L (ψ y)) x = L (covDeriv hbar e A μ ψ x) := by
  rw [covDeriv_apply, covDeriv_apply, spacetimePartial_const_clm L μ hψ, map_sub, hL, hL]

private lemma covDeriv_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ : Fin 4) {f g : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    covDeriv hbar e A μ (fun y => f y - g y) x =
      covDeriv hbar e A μ f x - covDeriv hbar e A μ g x := by
  simp only [covDeriv_apply, spacetimePartial_sub μ hf hg, smul_sub]; abel

private lemma covDeriv_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (c : ℂ) (hbar e : ℝ)
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ : Fin 4) {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    covDeriv hbar e A μ (fun y => c • f y) x = c • covDeriv hbar e A μ f x := by
  simp only [covDeriv_apply, spacetimePartial_const_smul c μ hf, smul_sub, smul_smul]
  congr 2 <;> ring

private lemma covDeriv_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (s : Finset ι) (hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ : Fin 4)
    {f : ι → (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    covDeriv hbar e A μ (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, covDeriv hbar e A μ (f i) x := by
  simp only [covDeriv_apply, spacetimePartial_apply]
  rw [(HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt).fderiv, sum_apply,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]

/-- Algebraic composition `(i γ^μ D_μ + m c)(i γ^ν D_ν - m c) ψ = -diracSqOp ψ`. -/
theorem diracOpConj_comp_diracOp {n : Type*} [Fintype n] [DecidableEq n]
    {γ : Fin 4 → Matrix n n ℂ} (hγ : IsDiracClifford γ) (m c hbar e : ℝ)
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) {ψ : (Fin 4 → ℝ) → (n → ℂ)} {x : Fin 4 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hA : ∀ μ, ContDiffAt ℝ 1 (A μ) x) :
    diracOpConj γ m c hbar e A (diracOp γ m c hbar e A ψ) x = -diracSqOp γ m c hbar e A ψ x := by
  have hdψ := hψ.differentiableAt (by simp)
  have hdD : ∀ ν, DifferentiableAt ℝ (covDeriv hbar e A ν ψ) x := fun ν =>
    differentiableAt_covDeriv hbar e A ν hψ ((hA ν).differentiableAt (by simp))
  have hdTerm : ∀ ν, DifferentiableAt ℝ (fun y => (I • γ ν).mulVec (covDeriv hbar e A ν ψ y)) x :=
    fun ν => (mulVecCLM (I • γ ν)).differentiableAt.comp x (hdD ν)
  have hcov : ∀ μ, covDeriv hbar e A μ (diracOp γ m c hbar e A ψ) x = ∑ ν : Fin 4,
      (I • γ ν).mulVec (covDeriv hbar e A μ (covDeriv hbar e A ν ψ) x) -
        ((m * c : ℝ) : ℂ) • covDeriv hbar e A μ ψ x := fun μ => by
    have hsm : DifferentiableAt ℝ (fun y => ((m * c : ℝ) : ℂ) • ψ y) x :=
      hdψ.const_smul ((m * c : ℝ) : ℂ)
    rw [show diracOp γ m c hbar e A ψ = fun y => (∑ ν : Fin 4,
          (I • γ ν).mulVec (covDeriv hbar e A ν ψ y)) - ((m * c : ℝ) : ℂ) • ψ y from rfl,
      covDeriv_sub hbar e A μ (DifferentiableAt.fun_sum fun ν _ => hdTerm ν) hsm,
      covDeriv_sum Finset.univ hbar e A μ fun ν _ => hdTerm ν,
      covDeriv_const_smul ((m * c : ℝ) : ℂ) hbar e A μ hdψ]
    congr 1; exact Finset.sum_congr rfl fun ν _ => covDeriv_const_clm (mulVecCLM (I • γ ν))
      (fun r v => Matrix.mulVec_smul (I • γ ν) r v) hbar e A μ (hdD ν)
  rw [diracOpConj_apply, show ∑ μ : Fin 4,
      (I • γ μ).mulVec (covDeriv hbar e A μ (diracOp γ m c hbar e A ψ) x) =
      -(∑ μ : Fin 4, ∑ ν : Fin 4, (γ μ * γ ν).mulVec (covDeriv hbar e A μ (covDeriv hbar e A ν ψ)
        x)) - ((m * c : ℝ) : ℂ) • ∑ μ : Fin 4, (I • γ μ).mulVec (covDeriv hbar e A μ ψ x) from by
    simp only [hcov, mulVec_sub, mulVec_sum, mulVec_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
    congr 1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun ν _ => ?_
    rw [smul_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec, smul_smul, I_mul_I, neg_one_smul],
    diracOp_apply, smul_sub, smul_smul, gamma_covDeriv_sq hγ hbar e A hψ hA, diracSqOp_apply,
    show ((m * c : ℝ) : ℂ) * ((m * c : ℝ) : ℂ) = ((m ^ 2 * c ^ 2 : ℝ) : ℂ) by push_cast; ring]
  abel

/-- Squaring the Dirac equation on a neighborhood of `x` yields the Pauli-type second-order
equation `(D^μ D_μ - (e ħ / 2) σ^{μν} F_{μν} + m² c²) ψ = 0`. -/
theorem squared_dirac_of_dirac {n : Type*} [Fintype n] [DecidableEq n]
    {γ : Fin 4 → Matrix n n ℂ} (hγ : IsDiracClifford γ) (m c hbar e : ℝ)
    (A : Fin 4 → (Fin 4 → ℝ) → ℝ) {ψ : (Fin 4 → ℝ) → (n → ℂ)} {x : Fin 4 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hA : ∀ μ, ContDiffAt ℝ 1 (A μ) x)
    (hdirac : ∀ᶠ y in 𝓝 x, diracOp γ m c hbar e A ψ y = 0) :
    diracSqOp γ m c hbar e A ψ x = 0 := by
  have hfd : ∀ μ, spacetimePartial μ (diracOp γ m c hbar e A ψ) x = 0 := fun μ => by
    rw [spacetimePartial_apply, Filter.EventuallyEq.fderiv_eq hdirac]; simp
  have hconj : diracOpConj γ m c hbar e A (diracOp γ m c hbar e A ψ) x = 0 := by
    simp only [diracOpConj_apply, covDeriv_apply, hfd, hdirac.self_of_nhds, smul_zero, sub_zero,
      mulVec_zero, Finset.sum_const_zero, add_zero]
  rw [diracOpConj_comp_diracOp hγ m c hbar e A hψ hA, neg_eq_zero] at hconj; exact hconj

/-- Squared Dirac equation instantiated for `TauCeti.diracGamma`. -/
theorem squared_dirac_of_dirac_tauCeti (m c hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    {ψ : (Fin 4 → ℝ) → (Fin 2 ⊕ Fin 2 → ℂ)} {x : Fin 4 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : ∀ μ, ContDiffAt ℝ 1 (A μ) x)
    (hdirac : ∀ᶠ y in 𝓝 x, diracOp TauCeti.diracGamma m c hbar e A ψ y = 0) :
    diracSqOp TauCeti.diracGamma m c hbar e A ψ x = 0 :=
  squared_dirac_of_dirac isDiracClifford_tauCeti m c hbar e A hψ hA hdirac

/-- Squared Dirac equation instantiated for `diracBasisGamma`. -/
theorem squared_dirac_of_dirac_diracBasis (m c hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    {ψ : (Fin 4 → ℝ) → (Fin 2 ⊕ Fin 2 → ℂ)} {x : Fin 4 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : ∀ μ, ContDiffAt ℝ 1 (A μ) x)
    (hdirac : ∀ᶠ y in 𝓝 x, diracOp diracBasisGamma m c hbar e A ψ y = 0) :
    diracSqOp diracBasisGamma m c hbar e A ψ x = 0 :=
  squared_dirac_of_dirac isDiracClifford_diracBasis m c hbar e A hψ hA hdirac

/-! ### Symmetric gauge, weak-field expansion, and block decoupling -/

/-- Symmetric gauge four-potential `A = (0, -(B/2) x₂, (B/2) x₁, 0)` for constant `B` on `z`. -/
noncomputable def symmGauge4 (B : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  if μ = 1 then -(B / 2) * x 2 else if μ = 2 then (B / 2) * x 1 else 0

/-- Function-level definition of `symmGauge4`. -/
theorem symmGauge4_def (B : ℝ) : symmGauge4 B = fun μ x =>
    if μ = 1 then -(B / 2) * x 2 else if μ = 2 then (B / 2) * x 1 else 0 := by rfl

@[simp] theorem symmGauge4_zero (B : ℝ) (x : Fin 4 → ℝ) : symmGauge4 B 0 x = 0 := by
  simp [symmGauge4_def]
@[simp] theorem symmGauge4_one (B : ℝ) (x : Fin 4 → ℝ) : symmGauge4 B 1 x = -(B / 2) * x 2 := by
  simp [symmGauge4_def]
@[simp] theorem symmGauge4_two (B : ℝ) (x : Fin 4 → ℝ) : symmGauge4 B 2 x = (B / 2) * x 1 := by
  simp [symmGauge4_def]
@[simp] theorem symmGauge4_three (B : ℝ) (x : Fin 4 → ℝ) : symmGauge4 B 3 x = 0 := by
  simp [symmGauge4_def]

/-- Symmetric gauge four-potential `A = (0, (1/2) B × r)` for arbitrary constant `B_vec`. -/
noncomputable def symmGauge4Vec (B_vec : Fin 3 → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  Fin.cases 0 (fun i => (1 / 2 : ℝ) * (B_vec ⨯₃ (fun j => x j.succ)) i) μ

/-- Applied formula for `symmGauge4Vec`. -/
theorem symmGauge4Vec_apply (B_vec : Fin 3 → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    symmGauge4Vec B_vec μ x =
      Fin.cases 0 (fun i => (1 / 2 : ℝ) * (B_vec ⨯₃ (fun j => x j.succ)) i) μ := by rfl

@[simp] theorem symmGauge4Vec_zero (B_vec : Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    symmGauge4Vec B_vec 0 x = 0 := by rfl
@[simp] theorem symmGauge4Vec_succ (B_vec : Fin 3 → ℝ) (i : Fin 3) (x : Fin 4 → ℝ) :
    symmGauge4Vec B_vec i.succ x = (1 / 2 : ℝ) * (B_vec ⨯₃ (fun j => x j.succ)) i := by rfl

/-- `symmGauge4 B` agrees with `symmGauge4Vec ![0, 0, B]`. -/
theorem symmGauge4_eq_symmGauge4Vec (B : ℝ) : symmGauge4 B = symmGauge4Vec ![0, 0, B] := by
  ext μ x; induction μ using Fin.cases with
  | zero => simp
  | succ i => simp only [symmGauge4Vec_succ]; fin_cases i <;> simp [crossProduct] <;> ring

private noncomputable def symmGauge4VecCLM (B_vec : Fin 3 → ℝ) (i : Fin 3) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  let L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => (1 / 2 : ℝ) * (B_vec ⨯₃ (fun j => x j.succ)) i
      map_add' := fun x y => by
        rw [show (fun j : Fin 3 => (x + y) j.succ) = (fun j => x j.succ) + fun j => y j.succ
          from rfl, map_add, Pi.add_apply, mul_add]
      map_smul' := fun r x => by
        rw [show (fun j : Fin 3 => (r • x) j.succ) = r • fun j => x j.succ from rfl,
          map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply]; ring }
  ⟨L, LinearMap.continuous_of_finiteDimensional L⟩

/-- Smoothness of `symmGauge4Vec`. -/
theorem contDiff_symmGauge4Vec (B_vec : Fin 3 → ℝ) (μ : Fin 4) (k : WithTop ℕ∞) :
    ContDiff ℝ k (symmGauge4Vec B_vec μ) := by
  induction μ using Fin.cases with
  | zero => simpa [show symmGauge4Vec B_vec 0 = fun _ => 0 from by ext y; simp] using contDiff_const
  | succ i =>
    rw [show symmGauge4Vec B_vec i.succ = symmGauge4VecCLM B_vec i from by ext x; rfl]
    exact (symmGauge4VecCLM B_vec i).contDiff

/-- Partial derivatives of `symmGauge4Vec`. -/
theorem spacetimePartial_symmGauge4Vec (B_vec : Fin 3 → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    spacetimePartial μ (symmGauge4Vec B_vec ν) x = Fin.cases 0 (fun j =>
      Fin.cases 0 (fun i => (1 / 2 : ℝ) * ∑ a : Fin 3, leviCivita3 i j a * B_vec a) μ) ν := by
  rw [spacetimePartial_apply]; induction ν using Fin.cases with
  | zero => rw [show symmGauge4Vec B_vec 0 = 0 from by ext y; simp]; simp
  | succ j =>
    rw [show symmGauge4Vec B_vec j.succ = symmGauge4VecCLM B_vec j from by ext y; rfl,
      ContinuousLinearMap.fderiv]; induction μ using Fin.cases with
    | zero => simp only [Fin.cases_succ, Fin.cases_zero, symmGauge4VecCLM,
        ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        crossProduct_eq_sum_leviCivita3]; simp
    | succ i =>
      simp only [Fin.cases_succ, symmGauge4VecCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, crossProduct_eq_sum_leviCivita3, Pi.single_apply, Fin.succ_inj, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1; exact Finset.sum_congr rfl fun a _ => by rw [leviCivita3_cyclic]

/-- Spatial field strength `F_{i+1, j+1} = ∑ k, ε_{ijk} B_k` for `symmGauge4Vec`. -/
theorem fieldStrength_symmGauge4Vec_spatial (B_vec : Fin 3 → ℝ) (i j : Fin 3) (x : Fin 4 → ℝ) :
    fieldStrength (symmGauge4Vec B_vec) i.succ j.succ x =
      ∑ k : Fin 3, leviCivita3 i j k * B_vec k := by
  simp only [fieldStrength_apply, spacetimePartial_symmGauge4Vec, Fin.cases_succ, ← mul_sub,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [leviCivita3_swap_left j i k]; ring

/-- Time-space components `F_{0, ν}` vanish for `symmGauge4Vec`. -/
theorem fieldStrength_symmGauge4Vec_zero_left (B_vec : Fin 3 → ℝ) (ν : Fin 4) (x : Fin 4 → ℝ) :
    fieldStrength (symmGauge4Vec B_vec) 0 ν x = 0 := by
  induction ν using Fin.cases <;> simp only [fieldStrength_apply,
    spacetimePartial_symmGauge4Vec, Fin.cases_zero, Fin.cases_succ, sub_self]

/-- Smoothness of `symmGauge4`. -/
theorem contDiff_symmGauge4 (B : ℝ) (μ : Fin 4) (k : WithTop ℕ∞) :
    ContDiff ℝ k (symmGauge4 B μ) := by
  rw [symmGauge4_eq_symmGauge4Vec]; exact contDiff_symmGauge4Vec ![0, 0, B] μ k

/-- Partial derivatives of `symmGauge4`. -/
theorem spacetimePartial_symmGauge4 (B : ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    spacetimePartial μ (symmGauge4 B ν) x =
      if μ = 2 ∧ ν = 1 then -(B / 2) else if μ = 1 ∧ ν = 2 then B / 2 else 0 := by
  rw [symmGauge4_eq_symmGauge4Vec, spacetimePartial_symmGauge4Vec]
  induction ν using Fin.cases with
  | zero => simp
  | succ j => induction μ using Fin.cases with
    | zero => simp
    | succ i =>
      simp only [Fin.cases_succ]
      have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
      have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
      have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
      fin_cases j <;> fin_cases i <;> simp [leviCivita3_apply, h1, h2, h3] <;> ring

/-- Symmetric gauge expressed in terms of `leviCivita2`. -/
theorem symmGauge4_eq_leviCivita2 (B : ℝ) (i : Fin 2) (x : Fin 4 → ℝ) :
    symmGauge4 B i.castSucc.succ x =
      -(B / 2) * ∑ j : Fin 2, leviCivita2 i j * x j.castSucc.succ := by
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- Symmetric gauge expressed in terms of `leviCivita3`. -/
theorem symmGauge4_eq_leviCivita3 (B : ℝ) (i : Fin 3) (x : Fin 4 → ℝ) :
    symmGauge4 B i.succ x = -(B / 2) * ∑ j : Fin 3, leviCivita3 i j 2 * x j.succ := by
  fin_cases i <;> simp [Fin.sum_univ_three]

/-- Symmetric gauge is divergence-free (`∑ i, ∂_i A_i = 0`). -/
theorem symmGauge4_div_zero (B : ℝ) (x : Fin 4 → ℝ) :
    ∑ i : Fin 3, spacetimePartial i.succ (symmGauge4 B i.succ) x = 0 := by
  simp only [Fin.sum_univ_three, spacetimePartial_symmGauge4]; simp

/-- `F_{12} = B` in symmetric gauge. -/
@[simp] theorem fieldStrength_symmGauge4_one_two (B : ℝ) (x : Fin 4 → ℝ) :
    fieldStrength (symmGauge4 B) 1 2 x = B := by
  simp only [fieldStrength_apply, spacetimePartial_symmGauge4]; norm_num

/-- `F_{21} = -B` in symmetric gauge. -/
@[simp] theorem fieldStrength_symmGauge4_two_one (B : ℝ) (x : Fin 4 → ℝ) :
    fieldStrength (symmGauge4 B) 2 1 x = -B := by
  simp only [fieldStrength_apply, spacetimePartial_symmGauge4]; simp; ring

/-- All remaining components of `F_{μν}` vanish in symmetric gauge. -/
theorem fieldStrength_symmGauge4_eq_zero (B : ℝ) {μ ν : Fin 4} (h12 : ¬(μ = 1 ∧ ν = 2))
    (h21 : ¬(μ = 2 ∧ ν = 1)) (x : Fin 4 → ℝ) : fieldStrength (symmGauge4 B) μ ν x = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    (simp only [fieldStrength_apply, spacetimePartial_symmGauge4]; simp_all)

private lemma covDeriv_sq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (hbar e : ℝ) (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (μ : Fin 4) {ψ : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : DifferentiableAt ℝ (A μ) x) (hdiv : spacetimePartial μ (A μ) x = 0) :
    covDeriv hbar e A μ (covDeriv hbar e A μ ψ) x = ((hbar ^ 2 : ℝ) : ℂ) • secondPartial μ μ ψ x -
      (2 * I * ((e * hbar * A μ x : ℝ) : ℂ)) • spacetimePartial μ ψ x -
      ((e ^ 2 * A μ x ^ 2 : ℝ) : ℂ) • ψ x := by
  rw [covDeriv_expand hbar e A μ μ hψ hA, hdiv]
  simp only [mul_zero, Complex.ofReal_zero, zero_smul, sub_zero]
  conv_lhs => lhs; rw [sub_sub, ← add_smul]
  rw [show I * ((e * hbar * A μ x : ℝ) : ℂ) + I * ((e * hbar * A μ x : ℝ) : ℂ) =
      2 * I * ((e * hbar * A μ x : ℝ) : ℂ) by ring,
    show e ^ 2 * A μ x * A μ x = e ^ 2 * A μ x ^ 2 by ring]

/-- Weak-field squared Dirac operator obtained by dropping the `A²` term in symmetric gauge. -/
noncomputable def weakFieldDiracSq4 {n : Type*} [Fintype n]
    (γ : Fin 4 → Matrix n n ℂ) (m c hbar e B : ℝ)
    (ψ : (Fin 4 → ℝ) → (n → ℂ)) (x : Fin 4 → ℝ) : n → ℂ :=
  ((hbar ^ 2 : ℝ) : ℂ) • (secondPartial 0 0 ψ x - ∑ i : Fin 3, secondPartial i.succ i.succ ψ x) +
    (I * ((e * hbar * B : ℝ) : ℂ)) •
      ((x 1 : ℂ) • spacetimePartial 2 ψ x - (x 2 : ℂ) • spacetimePartial 1 ψ x) -
    ((e * hbar * B : ℝ) : ℂ) • (diracSigma γ 1 2).mulVec (ψ x) + ((m ^ 2 * c ^ 2 : ℝ) : ℂ) • ψ x

/-- Applied formula for `weakFieldDiracSq4`. -/
@[simp] theorem weakFieldDiracSq4_apply {n : Type*} [Fintype n]
    (γ : Fin 4 → Matrix n n ℂ) (m c hbar e B : ℝ) (ψ : (Fin 4 → ℝ) → (n → ℂ)) (x : Fin 4 → ℝ) :
    weakFieldDiracSq4 γ m c hbar e B ψ x = ((hbar ^ 2 : ℝ) : ℂ) • (secondPartial 0 0 ψ x -
        ∑ i : Fin 3, secondPartial i.succ i.succ ψ x) + (I * ((e * hbar * B : ℝ) : ℂ)) •
        ((x 1 : ℂ) • spacetimePartial 2 ψ x - (x 2 : ℂ) • spacetimePartial 1 ψ x) -
      ((e * hbar * B : ℝ) : ℂ) • (diracSigma γ 1 2).mulVec (ψ x) +
      ((m ^ 2 * c ^ 2 : ℝ) : ℂ) • ψ x := by rfl

/-- Exact symmetric-gauge expansion of `diracSqOp` isolating the `e² (B² / 4) (x₁² + x₂²)`
quadratic vector-potential term dropped in the weak-field limit. -/
theorem squared_dirac_symmGauge4 {n : Type*} [Fintype n]
    (γ : Fin 4 → Matrix n n ℂ) (m c hbar e B : ℝ) {ψ : (Fin 4 → ℝ) → (n → ℂ)} {x : Fin 4 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) : diracSqOp γ m c hbar e (symmGauge4 B) ψ x =
      weakFieldDiracSq4 γ m c hbar e B ψ x +
        ((e ^ 2 * (B ^ 2 / 4) * (x 1 ^ 2 + x 2 ^ 2) : ℝ) : ℂ) • ψ x := by
  have hA : ∀ μ, DifferentiableAt ℝ (symmGauge4 B μ) x := fun μ =>
    (contDiff_symmGauge4 B μ 1).contDiffAt.differentiableAt (by simp)
  have hdiag : ∀ μ, spacetimePartial μ (symmGauge4 B μ) x = 0 := fun μ => by
    rw [spacetimePartial_symmGauge4]; fin_cases μ <;> simp
  have hDD : ∑ μ : Fin 4, (TauCeti.realCliffordWeight 1 3 μ : ℂ) •
      covDeriv hbar e (symmGauge4 B) μ (covDeriv hbar e (symmGauge4 B) μ ψ) x =
      ((hbar ^ 2 : ℝ) : ℂ) • (secondPartial 0 0 ψ x -
          ∑ i : Fin 3, secondPartial i.succ i.succ ψ x) + (I * ((e * hbar * B : ℝ) : ℂ)) •
          ((x 1 : ℂ) • spacetimePartial 2 ψ x - (x 2 : ℂ) • spacetimePartial 1 ψ x) +
        ((e ^ 2 * (B ^ 2 / 4) * (x 1 ^ 2 + x 2 ^ 2) : ℝ) : ℂ) • ψ x := by
    have hw0 : TauCeti.realCliffordWeight 1 3 0 = 1 := TauCeti.realCliffordWeight_of_lt (by decide)
    have hw_s : ∀ i : Fin 3, TauCeti.realCliffordWeight 1 3 i.succ = -1 := fun _ =>
      TauCeti.realCliffordWeight_of_le (Nat.succ_le_succ (Nat.zero_le _))
    rw [Fin.sum_univ_succ]; simp only [covDeriv_sq_self hbar e (symmGauge4 B) _ hψ (hA _)
      (hdiag _), hw0, hw_s, Fin.sum_univ_three, symmGauge4_zero]
    rw [show ((0 : Fin 3).succ : Fin 4) = 1 from rfl, show ((1 : Fin 3).succ : Fin 4) = 2 from rfl,
      show ((2 : Fin 3).succ : Fin 4) = 3 from rfl, symmGauge4_one, symmGauge4_two,
      symmGauge4_three]
    ext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have hF : ∑ μ : Fin 4, ∑ ν : Fin 4, ((e * hbar * fieldStrength (symmGauge4 B) μ ν x / 2 : ℝ) :
      ℂ) • (diracSigma γ μ ν).mulVec (ψ x) =
      ((e * hbar * B : ℝ) : ℂ) • (diracSigma γ 1 2).mulVec (ψ x) := by
    have hrow : ∀ μ ν : Fin 4, fieldStrength (symmGauge4 B) μ ν x =
        if μ = 1 ∧ ν = 2 then B else if μ = 2 ∧ ν = 1 then -B else 0 := fun μ ν => by
      split_ifs with h12 h21
      · simp [h12.1, h12.2]
      · simp [h21.1, h21.2]
      · exact fieldStrength_symmGauge4_eq_zero B h12 h21 x
    simp only [Fin.sum_univ_four, hrow, Fin.isValue, Fin.reduceEq, and_true, and_false,
      ↓reduceIte, mul_zero, zero_div, Complex.ofReal_zero, zero_smul, add_zero, zero_add,
      diracSigma_antisymm γ 1 2, neg_mulVec]
    ext a; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; push_cast; ring
  rw [diracSqOp_apply, hDD, hF, weakFieldDiracSq4_apply]; abel

/-- Symmetric-gauge expansion of `(i γ^μ D_μ - m c) ψ = 0` on a neighborhood of `x`. -/
theorem squared_dirac_symmGauge4_of_dirac {n : Type*} [Fintype n] [DecidableEq n]
    {γ : Fin 4 → Matrix n n ℂ} (hγ : IsDiracClifford γ) (m c hbar e B : ℝ)
    {ψ : (Fin 4 → ℝ) → (n → ℂ)} {x : Fin 4 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (hdirac : ∀ᶠ y in 𝓝 x, diracOp γ m c hbar e (symmGauge4 B) ψ y = 0) :
    weakFieldDiracSq4 γ m c hbar e B ψ x +
      ((e ^ 2 * (B ^ 2 / 4) * (x 1 ^ 2 + x 2 ^ 2) : ℝ) : ℂ) • ψ x = 0 := by
  rw [← squared_dirac_symmGauge4 γ m c hbar e B hψ]; exact squared_dirac_of_dirac hγ m c hbar e
    (symmGauge4 B) hψ (fun μ => (contDiff_symmGauge4 B μ 1).contDiffAt) hdirac

/-- Orbital angular momentum operator `L_i = -i ħ ∑_{j,k} ε_{ijk} x_{j+1} ∂_{k+1}`. -/
noncomputable def orbitalAngularMomentum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] (hbar : ℝ) (i : Fin 3) (φ : (Fin 4 → ℝ) → E) (x : Fin 4 → ℝ) : E :=
  (-I * (hbar : ℂ)) • ∑ j : Fin 3, ∑ k : Fin 3,
    ((leviCivita3 i j k * x j.succ : ℝ) : ℂ) • spacetimePartial k.succ φ x

/-- Applied formula for `orbitalAngularMomentum`. -/
@[simp] theorem orbitalAngularMomentum_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (hbar : ℝ) (i : Fin 3) (φ : (Fin 4 → ℝ) → E)
    (x : Fin 4 → ℝ) : orbitalAngularMomentum hbar i φ x = (-I * (hbar : ℂ)) •
      ∑ j : Fin 3, ∑ k : Fin 3,
        ((leviCivita3 i j k * x j.succ : ℝ) : ℂ) • spacetimePartial k.succ φ x := by rfl

/-- Third component `L₃ φ = -i ħ (x₁ ∂₂ φ - x₂ ∂₁ φ)` of orbital angular momentum. -/
theorem orbitalAngularMomentum_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] (hbar : ℝ) (φ : (Fin 4 → ℝ) → E) (x : Fin 4 → ℝ) :
    orbitalAngularMomentum hbar 2 φ x = (-I * (hbar : ℂ)) •
      ((x 1 : ℂ) • spacetimePartial 2 φ x - (x 2 : ℂ) • spacetimePartial 1 φ x) := by
  simp [orbitalAngularMomentum_apply, Fin.sum_univ_three, sub_eq_add_neg, neg_smul]

/-- Spin angular momentum operator `S_i = (ħ / 2) σ^{i+1}` on two-component spinors. -/
noncomputable def spinAngularMomentum (hbar : ℝ) (i : Fin 3) (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ((hbar / 2 : ℝ) : ℂ) • (pauliMat i).mulVec u

/-- Applied formula for `spinAngularMomentum`. -/
@[simp] theorem spinAngularMomentum_apply (hbar : ℝ) (i : Fin 3) (u : Fin 2 → ℂ) :
    spinAngularMomentum hbar i u = ((hbar / 2 : ℝ) : ℂ) • (pauliMat i).mulVec u := by rfl

/-- Third component `S₃ = (ħ / 2) σ³` of spin angular momentum. -/
theorem spinAngularMomentum_two (hbar : ℝ) (u : Fin 2 → ℂ) :
    spinAngularMomentum hbar 2 u = ((hbar / 2 : ℝ) : ℂ) • (pauliMat 2).mulVec u := by rfl

/-- Orbital gyromagnetic ratio `g_L = 1`. -/
def gL : ℝ := 1

/-- Unfolding lemma for `gL`. -/
theorem gL_def : gL = 1 := (rfl)

/-- Spin gyromagnetic ratio `g_S = 2`. -/
def gS : ℝ := 2

/-- Unfolding lemma for `gS`. -/
theorem gS_def : gS = 2 := (rfl)

/-- Weak-field two-component Pauli-Klein-Gordon operator
`(ħ² (∂₀² - ∑ ∂_i²) - e B · (g_L L + g_S S) + m² c²) φ`. -/
noncomputable def weakFieldPauliSq (m c hbar e : ℝ) (B_vec : Fin 3 → ℝ)
    (φ : (Fin 4 → ℝ) → (Fin 2 → ℂ)) (x : Fin 4 → ℝ) : Fin 2 → ℂ :=
  ((hbar ^ 2 : ℝ) : ℂ) • (secondPartial 0 0 φ x - ∑ i : Fin 3, secondPartial i.succ i.succ φ x) -
    (e : ℂ) • ∑ k : Fin 3, (B_vec k : ℂ) •
      ((gL : ℂ) • orbitalAngularMomentum hbar k φ x +
        (gS : ℂ) • spinAngularMomentum hbar k (φ x)) + ((m ^ 2 * c ^ 2 : ℝ) : ℂ) • φ x

/-- Applied formula for `weakFieldPauliSq`. -/
@[simp] theorem weakFieldPauliSq_apply (m c hbar e : ℝ) (B_vec : Fin 3 → ℝ)
    (φ : (Fin 4 → ℝ) → (Fin 2 → ℂ)) (x : Fin 4 → ℝ) : weakFieldPauliSq m c hbar e B_vec φ x =
      ((hbar ^ 2 : ℝ) : ℂ) • (secondPartial 0 0 φ x -
          ∑ i : Fin 3, secondPartial i.succ i.succ φ x) - (e : ℂ) • ∑ k : Fin 3, (B_vec k : ℂ) •
          ((gL : ℂ) • orbitalAngularMomentum hbar k φ x +
            (gS : ℂ) • spinAngularMomentum hbar k (φ x)) + ((m ^ 2 * c ^ 2 : ℝ) : ℂ) • φ x := by rfl

private def elimZeroCLM : (Fin 2 → ℂ) →L[ℝ] (Fin 2 ⊕ Fin 2 → ℂ) :=
  let L : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 ⊕ Fin 2 → ℂ) :=
    { toFun := fun u => Sum.elim u (0 : Fin 2 → ℂ), map_add' := fun _ _ => by ext (i | i) <;> simp
      map_smul' := fun _ _ => by ext (i | i) <;> simp }
  ⟨L, continuous_pi fun x => match x with
    | Sum.inl i => continuous_apply i
    | Sum.inr _ => continuous_const⟩

private lemma spacetimePartial_elim_zero (μ : Fin 4) {φ : (Fin 4 → ℝ) → (Fin 2 → ℂ)}
    {x : Fin 4 → ℝ} (hφ : DifferentiableAt ℝ φ x) : spacetimePartial μ
      (fun y => Sum.elim (φ y) (0 : Fin 2 → ℂ)) x =
      Sum.elim (spacetimePartial μ φ x) (0 : Fin 2 → ℂ) :=
  spacetimePartial_const_clm elimZeroCLM μ hφ

private lemma secondPartial_elim_zero (μ ν : Fin 4) {φ : (Fin 4 → ℝ) → (Fin 2 → ℂ)}
    {x : Fin 4 → ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    secondPartial μ ν (fun y => Sum.elim (φ y) (0 : Fin 2 → ℂ)) x =
      Sum.elim (secondPartial μ ν φ x) (0 : Fin 2 → ℂ) := by
  have hev : spacetimePartial ν (fun y => Sum.elim (φ y) (0 : Fin 2 → ℂ)) =ᶠ[𝓝 x]
      fun y => Sum.elim (spacetimePartial ν φ y) (0 : Fin 2 → ℂ) :=
    ((hφ.of_le (by norm_num)).eventually_differentiableAt le_rfl).mono fun y hy =>
      spacetimePartial_elim_zero ν hy
  rw [secondPartial_apply, spacetimePartial_apply, hev.fderiv_eq, ← spacetimePartial_apply]
  exact spacetimePartial_const_clm elimZeroCLM μ (differentiableAt_spacetimePartial ν hφ)

private lemma fromBlocks_diag_mulVec_elim_zero (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) :
    (fromBlocks M 0 0 M).mulVec (Sum.elim u (0 : Fin 2 → ℂ)) =
      Sum.elim (M.mulVec u) (0 : Fin 2 → ℂ) := by ext (i | i) <;> simp [fromBlocks_mulVec]

/-- Block decoupling of `weakFieldDiracSq4` in the Dirac basis for `ψ_D = (φ, 0)` and
`B = (0, 0, B)`. -/
theorem weakFieldDiracSq4_elim_zero (m c hbar e B : ℝ)
    {φ : (Fin 4 → ℝ) → (Fin 2 → ℂ)} {x : Fin 4 → ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    weakFieldDiracSq4 diracBasisGamma m c hbar e B (fun y => Sum.elim (φ y) (0 : Fin 2 → ℂ)) x =
      Sum.elim (weakFieldPauliSq m c hbar e ![0, 0, B] φ x) (0 : Fin 2 → ℂ) := by
  have hsig : diracSigma diracBasisGamma 1 2 = fromBlocks (pauliMat 2) 0 0 (pauliMat 2) := by
    simpa [Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] using
      diracSigma_diracBasisGamma_spatial 0 1
  rw [weakFieldDiracSq4_apply, weakFieldPauliSq_apply, hsig, fromBlocks_diag_mulVec_elim_zero,
    secondPartial_elim_zero 0 0 hφ]; simp only [secondPartial_elim_zero _ _ hφ,
    spacetimePartial_elim_zero _ (hφ.differentiableAt (by simp))]
  ext (i | i) <;> simp [Fin.sum_univ_three, gL, gS, smul_eq_mul]; ring

/-- Equivalence between the decoupled upper-spinor weak-field equation and the two-component
Pauli-type equation. -/
theorem weakFieldDiracSq4_elim_zero_iff (m c hbar e B : ℝ)
    {φ : (Fin 4 → ℝ) → (Fin 2 → ℂ)} {x : Fin 4 → ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    weakFieldDiracSq4 diracBasisGamma m c hbar e B (fun y => Sum.elim (φ y) (0 : Fin 2 → ℂ)) x =
        0 ↔ weakFieldPauliSq m c hbar e ![0, 0, B] φ x = 0 := by
  rw [weakFieldDiracSq4_elim_zero m c hbar e B hφ]
  exact ⟨fun h => by ext i; simpa using congr_fun h (Sum.inl i),
    fun h => by rw [h]; ext (i | i) <;> simp⟩

/-- Exact block decoupling of `diracSqOp` in the Dirac basis for `ψ_D = (φ, 0)` and a general
constant magnetic field `B_vec : Fin 3 → ℝ`, yielding `g_L = 1`, `g_S = 2`, plus the
`e² / 4 ‖B_vec × r‖²` quadratic potential term. -/
theorem squared_dirac_symmGauge4Vec_elim_zero (m c hbar e : ℝ) (B_vec : Fin 3 → ℝ)
    {φ : (Fin 4 → ℝ) → (Fin 2 → ℂ)} {x : Fin 4 → ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    diracSqOp diracBasisGamma m c hbar e (symmGauge4Vec B_vec)
        (fun y => Sum.elim (φ y) (0 : Fin 2 → ℂ)) x =
      Sum.elim (weakFieldPauliSq m c hbar e B_vec φ x +
          ((e ^ 2 / 4 * ∑ i : Fin 3, (B_vec ⨯₃ (fun j => x j.succ)) i ^ 2 : ℝ) : ℂ) • φ x)
        (0 : Fin 2 → ℂ) := by
  have hdφ := hφ.differentiableAt (by simp)
  have hA : ∀ μ, DifferentiableAt ℝ (symmGauge4Vec B_vec μ) x := fun μ =>
    (contDiff_symmGauge4Vec B_vec μ 1).contDiffAt.differentiableAt (by simp)
  have hdiag : ∀ μ, spacetimePartial μ (symmGauge4Vec B_vec μ) x = 0 := fun μ => by
    rw [spacetimePartial_symmGauge4Vec]; induction μ using Fin.cases <;> simp
  have hpsi : ContDiffAt ℝ 2 (fun y => Sum.elim (φ y) (0 : Fin 2 → ℂ)) x :=
    elimZeroCLM.contDiff.contDiffAt.comp x hφ
  have hDD : ∑ μ : Fin 4, (TauCeti.realCliffordWeight 1 3 μ : ℂ) •
      covDeriv hbar e (symmGauge4Vec B_vec) μ
        (covDeriv hbar e (symmGauge4Vec B_vec) μ (fun y => Sum.elim (φ y) (0 : Fin 2 → ℂ))) x =
      Sum.elim (((hbar ^ 2 : ℝ) : ℂ) • (secondPartial 0 0 φ x -
          ∑ i : Fin 3, secondPartial i.succ i.succ φ x) - (e : ℂ) • ∑ k : Fin 3, (B_vec k : ℂ) •
          ((gL : ℂ) • orbitalAngularMomentum hbar k φ x) +
        ((e ^ 2 / 4 * ∑ i : Fin 3, (B_vec ⨯₃ (fun j => x j.succ)) i ^ 2 : ℝ) : ℂ) • φ x)
        (0 : Fin 2 → ℂ) := by
    have hw0 : TauCeti.realCliffordWeight 1 3 0 = 1 := TauCeti.realCliffordWeight_of_lt (by decide)
    have hw_s : ∀ i : Fin 3, TauCeti.realCliffordWeight 1 3 i.succ = -1 := fun _ =>
      TauCeti.realCliffordWeight_of_le (Nat.succ_le_succ (Nat.zero_le _))
    rw [Fin.sum_univ_succ]; simp only [covDeriv_sq_self hbar e (symmGauge4Vec B_vec) _ hpsi (hA _)
      (hdiag _), hw0, hw_s, secondPartial_elim_zero _ _ hφ, spacetimePartial_elim_zero _ hdφ,
      symmGauge4Vec_zero]
    ext (a | a)
    · simp only [Fin.sum_univ_three, Sum.elim_inl, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, symmGauge4Vec_succ, gL, orbitalAngularMomentum_apply,
        crossProduct_eq_sum_leviCivita3, leviCivita3_012, leviCivita3_120, leviCivita3_201,
        leviCivita3_021, leviCivita3_210, leviCivita3_102, leviCivita3_self_left,
        leviCivita3_self_mid, leviCivita3_self_right]; push_cast; ring
    · simp
  have hF : ∑ μ : Fin 4, ∑ ν : Fin 4, ((e * hbar * fieldStrength (symmGauge4Vec B_vec) μ ν x / 2 :
      ℝ) : ℂ) • (diracSigma diracBasisGamma μ ν).mulVec (Sum.elim (φ x) (0 : Fin 2 → ℂ)) =
      Sum.elim ((e : ℂ) • ∑ k : Fin 3, (B_vec k : ℂ) •
        ((gS : ℂ) • spinAngularMomentum hbar k (φ x))) (0 : Fin 2 → ℂ) := by
    rw [Fin.sum_univ_succ]; simp only [fieldStrength_symmGauge4Vec_zero_left, mul_zero, zero_div,
      Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, zero_add]
    have hinner : ∀ i : Fin 3, (∑ ν : Fin 4, ((e * hbar * fieldStrength (symmGauge4Vec B_vec)
          i.succ ν x / 2 : ℝ) : ℂ) • (diracSigma diracBasisGamma i.succ ν).mulVec
          (Sum.elim (φ x) (0 : Fin 2 → ℂ))) = ∑ j : Fin 3, ((e * hbar * (∑ k : Fin 3,
          leviCivita3 i j k * B_vec k) / 2 : ℝ) : ℂ) • ∑ m : Fin 3, (leviCivita3 i j m : ℂ) •
          Sum.elim ((pauliMat m).mulVec (φ x)) (0 : Fin 2 → ℂ) := fun i => by
      rw [Fin.sum_univ_succ]
      have h0i : fieldStrength (symmGauge4Vec B_vec) i.succ 0 x = 0 := by
        rw [fieldStrength_antisymm, fieldStrength_symmGauge4Vec_zero_left, neg_zero]
      simp only [h0i, mul_zero, zero_div, Complex.ofReal_zero, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fieldStrength_symmGauge4Vec_spatial, diracSigma_diracBasisGamma_spatial, sum_mulVec]
      exact congrArg _ <| Finset.sum_congr rfl fun m _ => by
        rw [smul_mulVec, fromBlocks_diag_mulVec_elim_zero, Complex.coe_smul]
    simp only [hinner]; ext (a | a)
    · simp only [Fin.sum_univ_three, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, gS, spinAngularMomentum_apply, leviCivita3_012, leviCivita3_120,
        leviCivita3_201, leviCivita3_021, leviCivita3_210, leviCivita3_102, leviCivita3_self_left,
        leviCivita3_self_mid, leviCivita3_self_right]; push_cast; ring
    · simp
  rw [diracSqOp_apply, hDD, hF, weakFieldPauliSq_apply]
  ext (a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  · ring
  · simp

end Papers.arxiv_1202_5462
