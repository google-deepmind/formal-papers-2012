module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Lacruz, "Hardy-Littlewood
   inequalities for norms of positive operators on sequence spaces", arXiv:1208.3246,
   https://arxiv.org/abs/1208.3246. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Preliminaries and Definitions for `arXiv:1208.3246`

This module formalizes the sequence-space carriers, matrix representations, diagonal operators,
exponent relations, and Maurey factorization structures for Miguel Lacruz,
*Hardy-Littlewood inequalities for norms of positive operators on sequence spaces*
(`arXiv:1208.3246`).

## Main definitions

- `Papers.arxiv_1208_3246.SeqLp`: the complex sequence space $\ell_p(\mathbb{N}, \mathbb{C})$
  on Mathlib's canonical `lp (fun _ : ℕ ↦ ℂ) p` carrier.
- `Papers.arxiv_1208_3246.SeqC0`: the Banach space $c_0 = C_0(\mathbb{N}, \mathbb{C})$ of null
  complex sequences (`ZeroAtInftyContinuousMap ℕ ℂ`).
- `Papers.arxiv_1208_3246.basisVec`: the standard unit basis vector $e_k \in \ell_p$.
- `Papers.arxiv_1208_3246.matrixEntry`: the $(j, k)$ matrix coefficient $a_{j,k} = (A e_k)_j$
  of a bounded linear operator $A \in \mathcal{B}(\ell_p, \ell_q)$ with respect to the usual bases.
- `Papers.arxiv_1208_3246.HasNonnegEntries`: predicate that all matrix entries $a_{j,k}$ of $A$
  are non-negative real numbers.
- `Papers.arxiv_1208_3246.IsMatrixRepresented`: predicate that $(A x)_j = \sum_k a_{j,k} x_k$
  for all $x \in \ell_p$ (automatic whenever $1 \le p < \infty$).
- `Papers.arxiv_1208_3246.IsPositiveOperator`: positive matrix operator on sequence spaces.
- `Papers.arxiv_1208_3246.IsDiffExponent`: the Hardy-Littlewood / Maurey relation
  $1 / r = 1 / q - 1 / p$ in $\mathbb{R}_{\ge 0\infty}$ (`r⁻¹ + p⁻¹ = q⁻¹`).
- `Papers.arxiv_1208_3246.littlewoodExponent`: the Littlewood exponent $s$ defined by
  $1 / s = 1 / (2 r) + 1 / 4$.
- `Papers.arxiv_1208_3246.diagOp`: the diagonal operator $D = \mathrm{diag}(d) \in
  \mathcal{B}(\ell_p, \ell_q)$ associated to $d \in \ell_r$ when $1 / r = 1 / q - 1 / p$.
- `Papers.arxiv_1208_3246.MaureyFactorization`: a factorization $A = D B$ of a positive
  operator $A \in \mathcal{B}(\ell_p, \ell_q)$ with $d \in \ell_r^+$ and
  $B \in \mathcal{B}(\ell_p, \ell_p)^+$.
-/

public section

open Filter TopologicalSpace Function Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_1208_3246

/-! ### 1. Sequence Space Carriers and Standard Basis -/

/-- The complex sequence space $\ell_p(\mathbb{N}, \mathbb{C})$ for $p \in [0, \infty]$, as an
abbreviation for Mathlib's canonical `lp (fun _ : ℕ ↦ ℂ) p`. -/
abbrev SeqLp (p : ℝ≥0∞) : Type :=
  lp (fun _ : ℕ ↦ ℂ) p

/-- The Banach space $c_0(\mathbb{N}, \mathbb{C})$ of null complex sequences with the supremum norm,
as an abbreviation for Mathlib's `ZeroAtInftyContinuousMap ℕ ℂ`. -/
abbrev SeqC0 : Type :=
  ZeroAtInftyContinuousMap ℕ ℂ

/-- The $k$-th standard basis vector $e_k \in \ell_p(\mathbb{N}, \mathbb{C})$. -/
noncomputable def basisVec (p : ℝ≥0∞) (k : ℕ) : SeqLp p :=
  lp.single p k (1 : ℂ)

theorem basisVec_def (p : ℝ≥0∞) (k : ℕ) :
    basisVec p k = lp.single p k (1 : ℂ) := by
  rfl

@[simp]
theorem basisVec_apply (p : ℝ≥0∞) (k j : ℕ) :
    basisVec p k j = if j = k then (1 : ℂ) else 0 := by
  simp [basisVec, lp.single_apply, Pi.single_apply]

theorem basisVec_apply_self (p : ℝ≥0∞) (k : ℕ) :
    basisVec p k k = 1 := by
  simp [basisVec_apply]

theorem basisVec_apply_of_ne (p : ℝ≥0∞) {k j : ℕ} (h : j ≠ k) :
    basisVec p k j = 0 := by
  simp [basisVec_apply, h]

@[simp]
theorem norm_basisVec {p : ℝ≥0∞} (hp : 0 < p) (k : ℕ) :
    ‖basisVec p k‖ = 1 := by
  simpa [basisVec] using (lp.norm_single (E := fun _ : ℕ ↦ ℂ) hp k (1 : ℂ))

/-! ### 2. Matrix Representation of Bounded Linear Operators -/

/-- The $(j, k)$ matrix entry $a_{j,k} = (A e_k)_j$ of a continuous linear operator
$A \in \mathcal{B}(\ell_p, \ell_q)$ with respect to the usual bases. -/
noncomputable def matrixEntry {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : SeqLp p →L[ℂ] SeqLp q) (j k : ℕ) : ℂ :=
  A (basisVec p k) j

theorem matrixEntry_def {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : SeqLp p →L[ℂ] SeqLp q) (j k : ℕ) :
    matrixEntry A j k = A (basisVec p k) j := by
  rfl

@[simp]
theorem matrixEntry_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (j k : ℕ) :
    matrixEntry (0 : SeqLp p →L[ℂ] SeqLp q) j k = 0 := by
  rfl

@[simp]
theorem matrixEntry_add {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A B : SeqLp p →L[ℂ] SeqLp q) (j k : ℕ) :
    matrixEntry (A + B) j k = matrixEntry A j k + matrixEntry B j k := by
  rfl

@[simp]
theorem matrixEntry_smul {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (c : ℂ) (A : SeqLp p →L[ℂ] SeqLp q) (j k : ℕ) :
    matrixEntry (c • A) j k = c * matrixEntry A j k := by
  rfl

/-- The real part of the $(j, k)$ matrix entry of $A$, used for positive operators whose entries
are non-negative real numbers. -/
noncomputable def realMatrixEntry {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : SeqLp p →L[ℂ] SeqLp q) (j k : ℕ) : ℝ :=
  (matrixEntry A j k).re

theorem realMatrixEntry_def {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : SeqLp p →L[ℂ] SeqLp q) (j k : ℕ) :
    realMatrixEntry A j k = (matrixEntry A j k).re := by
  rfl

/-- Every matrix entry of $A \in \mathcal{B}(\ell_p, \ell_q)$ is bounded in norm by
$\|A\|_{p,q}$. -/
theorem norm_matrixEntry_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : SeqLp p →L[ℂ] SeqLp q) (j k : ℕ) :
    ‖matrixEntry A j k‖ ≤ ‖A‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  calc
    ‖matrixEntry A j k‖ = ‖A (basisVec p k) j‖ := rfl
    _ ≤ ‖A (basisVec p k)‖ := lp.norm_apply_le_norm hq0 (A (basisVec p k)) j
    _ ≤ ‖A‖ * ‖basisVec p k‖ := A.le_opNorm (basisVec p k)
    _ = ‖A‖ := by rw [norm_basisVec hp0, mul_one]

/-- Evaluating $A$ on a finite linear combination of standard basis vectors gives the finite
matrix-vector product $\sum_{k \in s} a_{j,k} x_k$. -/
theorem apply_sum_single_eq_sum_matrixEntry {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : SeqLp p →L[ℂ] SeqLp q) (s : Finset ℕ) (x : ℕ → ℂ) (j : ℕ) :
    A (∑ k ∈ s, x k • basisVec p k) j = ∑ k ∈ s, matrixEntry A j k * x k := by
  rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm, matrixEntry]

/-- Note that `lp.single p k (x k) = x k • basisVec p k`. -/
theorem single_eq_smul_basisVec (p : ℝ≥0∞) (k : ℕ) (c : ℂ) :
    lp.single p k c = c • basisVec p k := by
  ext j
  simp [basisVec_apply, lp.single_apply, Pi.single_apply]

/-- A continuous linear operator $A \in \mathcal{B}(\ell_p, \ell_q)$ is represented by its matrix
$(a_{j,k})$ with respect to the usual bases if $(A x)_j = \sum_{k=0}^\infty a_{j,k} x_k$ for all
$x \in \ell_p$ and $j \in \mathbb{N}$. -/
def IsMatrixRepresented {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : SeqLp p →L[ℂ] SeqLp q) : Prop :=
  ∀ (x : SeqLp p) (j : ℕ), HasSum (fun k : ℕ => matrixEntry A j k * x k) (A x j)

theorem isMatrixRepresented_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : SeqLp p →L[ℂ] SeqLp q) :
    IsMatrixRepresented A ↔
      ∀ (x : SeqLp p) (j : ℕ), HasSum (fun k : ℕ => matrixEntry A j k * x k) (A x j) := by
  rfl

/-- When $1 \le p < \infty$, every bounded linear operator $A \in \mathcal{B}(\ell_p, \ell_q)$ is
automatically represented by its matrix $(a_{j,k})$ with respect to the usual bases. -/
theorem isMatrixRepresented_of_ne_top {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : p ≠ ∞) (A : SeqLp p →L[ℂ] SeqLp q) :
    IsMatrixRepresented A := by
  intro x j
  have hsum : HasSum (fun k : ℕ => lp.single p k (x k)) x := lp.hasSum_single hp x
  have hA : HasSum (fun k : ℕ => A (lp.single p k (x k))) (A x) :=
    hsum.map A A.continuous
  have eval_cont : Continuous (fun y : SeqLp q => y j) :=
    (lp.lipschitzWith_one_eval q j).continuous
  let evalHom : SeqLp q →+ ℂ :=
    { toFun := fun y => y j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have heval : HasSum (fun k : ℕ => A (lp.single p k (x k)) j) (A x j) :=
    hA.map evalHom eval_cont
  refine heval.congr_fun fun k => ?_
  rw [single_eq_smul_basisVec, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    mul_comm, matrixEntry]

theorem IsMatrixRepresented.apply_eq_tsum {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsMatrixRepresented A) (x : SeqLp p) (j : ℕ) :
    A x j = ∑' k : ℕ, matrixEntry A j k * x k :=
  (hA x j).tsum_eq.symm

theorem IsMatrixRepresented.summable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsMatrixRepresented A) (x : SeqLp p) (j : ℕ) :
    Summable (fun k : ℕ => matrixEntry A j k * x k) :=
  (hA x j).summable

/-! ### 3. Positive Operators (Non-Negative Matrix Entries) -/

/-- A bounded linear operator $A \in \mathcal{B}(\ell_p, \ell_q)$ has non-negative entries if
every matrix coefficient $a_{j,k}$ is a non-negative real number ($a_{j,k} \ge 0$). -/
def HasNonnegEntries {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : SeqLp p →L[ℂ] SeqLp q) : Prop :=
  ∀ j k : ℕ, 0 ≤ (matrixEntry A j k).re ∧ (matrixEntry A j k).im = 0

theorem hasNonnegEntries_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : SeqLp p →L[ℂ] SeqLp q) :
    HasNonnegEntries A ↔ ∀ j k : ℕ, 0 ≤ (matrixEntry A j k).re ∧ (matrixEntry A j k).im = 0 := by
  rfl

theorem HasNonnegEntries.realMatrixEntry_nonneg {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : HasNonnegEntries A) (j k : ℕ) :
    0 ≤ realMatrixEntry A j k :=
  (hA j k).1

theorem HasNonnegEntries.matrixEntry_im {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : HasNonnegEntries A) (j k : ℕ) :
    (matrixEntry A j k).im = 0 :=
  (hA j k).2

theorem HasNonnegEntries.matrixEntry_eq_ofReal {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : HasNonnegEntries A) (j k : ℕ) :
    matrixEntry A j k = (realMatrixEntry A j k : ℂ) := by
  apply Complex.ext
  · simp [realMatrixEntry]
  · simp [hA.matrixEntry_im j k]

@[simp]
theorem HasNonnegEntries.norm_matrixEntry {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : HasNonnegEntries A) (j k : ℕ) :
    ‖matrixEntry A j k‖ = realMatrixEntry A j k := by
  rw [hA.matrixEntry_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (hA.realMatrixEntry_nonneg j k)]

/-- A sequence $x \in \ell_p(\mathbb{N}, \mathbb{C})$ has non-negative entries if each coordinate
$x_k$ is a non-negative real number. -/
def IsNonnegSeq {p : ℝ≥0∞} (x : SeqLp p) : Prop :=
  ∀ k : ℕ, 0 ≤ (x k).re ∧ (x k).im = 0

theorem isNonnegSeq_iff {p : ℝ≥0∞} (x : SeqLp p) :
    IsNonnegSeq x ↔ ∀ k : ℕ, 0 ≤ (x k).re ∧ (x k).im = 0 := by
  rfl

theorem IsNonnegSeq.re_nonneg {p : ℝ≥0∞} {x : SeqLp p} (hx : IsNonnegSeq x) (k : ℕ) :
    0 ≤ (x k).re :=
  (hx k).1

theorem IsNonnegSeq.im_eq_zero {p : ℝ≥0∞} {x : SeqLp p} (hx : IsNonnegSeq x) (k : ℕ) :
    (x k).im = 0 :=
  (hx k).2

theorem IsNonnegSeq.eq_ofReal {p : ℝ≥0∞} {x : SeqLp p} (hx : IsNonnegSeq x) (k : ℕ) :
    x k = ((x k).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [hx.im_eq_zero k]

@[simp]
theorem IsNonnegSeq.norm_apply {p : ℝ≥0∞} {x : SeqLp p} (hx : IsNonnegSeq x) (k : ℕ) :
    ‖x k‖ = (x k).re := by
  calc
    ‖x k‖ = ‖((x k).re : ℂ)‖ := by rw [← hx.eq_ofReal k]
    _ = (x k).re := by rw [Complex.norm_real, Real.norm_of_nonneg (hx.re_nonneg k)]

/-- Following line 36 and line 50 of `arXiv:1208.3246`, a positive operator on sequence spaces is
a matrix-represented bounded linear operator $A \in \mathcal{B}(\ell_p, \ell_q)$ with non-negative
entries $a_{j,k} \ge 0$. When $1 \le p < \infty$, `IsMatrixRepresented A` is automatic, so
`IsPositiveOperator A` is equivalent to `HasNonnegEntries A`. -/
def IsPositiveOperator {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : SeqLp p →L[ℂ] SeqLp q) : Prop :=
  HasNonnegEntries A ∧ IsMatrixRepresented A

theorem isPositiveOperator_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (A : SeqLp p →L[ℂ] SeqLp q) :
    IsPositiveOperator A ↔ HasNonnegEntries A ∧ IsMatrixRepresented A := by
  rfl

theorem isPositiveOperator_iff_hasNonnegEntries_of_ne_top {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (A : SeqLp p →L[ℂ] SeqLp q) :
    IsPositiveOperator A ↔ HasNonnegEntries A :=
  ⟨fun h => h.1, fun h => ⟨h, isMatrixRepresented_of_ne_top hp A⟩⟩

/-! ### 4. Exponent Relations ($1/r = 1/q - 1/p$ and $1/s = 1/(2r) + 1/4$) -/

/-- The exponent relation $1 / r = 1 / q - 1 / p$ (equivalently $1 / r + 1 / p = 1 / q$) in
$\mathbb{R}_{\ge 0\infty}$, used in Theorems 1, 2, and 3 of `arXiv:1208.3246`. -/
def IsDiffExponent (p q r : ℝ≥0∞) : Prop :=
  r⁻¹ + p⁻¹ = q⁻¹

@[simp]
theorem isDiffExponent_iff (p q r : ℝ≥0∞) :
    IsDiffExponent p q r ↔ r⁻¹ + p⁻¹ = q⁻¹ := by
  rfl

/-- Explicit formula for the difference exponent $r$ defined by $1 / r = 1 / q - 1 / p$. -/
noncomputable def diffExponent (p q : ℝ≥0∞) : ℝ≥0∞ :=
  (q⁻¹ - p⁻¹)⁻¹

theorem diffExponent_def (p q : ℝ≥0∞) :
    diffExponent p q = (q⁻¹ - p⁻¹)⁻¹ := by
  rfl

theorem isDiffExponent_diffExponent {p q : ℝ≥0∞} (hqp : q ≤ p) :
    IsDiffExponent p q (diffExponent p q) := by
  rw [isDiffExponent_iff, diffExponent, inv_inv]
  exact tsub_add_cancel_of_le (ENNReal.inv_le_inv.2 hqp)

/-- The Littlewood exponent $s$ defined by $1 / s = 1 / (2 r) + 1 / 4$ in Theorem 2. -/
noncomputable def littlewoodExponent (r : ℝ) : ℝ :=
  (1 / (2 * r) + 1 / 4)⁻¹

theorem littlewoodExponent_def (r : ℝ) :
    littlewoodExponent r = (1 / (2 * r) + 1 / 4)⁻¹ := by
  rfl

theorem one_div_littlewoodExponent (r : ℝ) :
    1 / littlewoodExponent r = 1 / (2 * r) + 1 / 4 := by
  rw [littlewoodExponent, one_div, inv_inv]

theorem littlewoodExponent_pos {r : ℝ} (hr : 0 < r) :
    0 < littlewoodExponent r := by
  rw [littlewoodExponent]
  positivity

/-- As noted on line 118 of `arXiv:1208.3246`, if $0 < r \le 2$ then $r \le s \le 2$. -/
theorem le_littlewoodExponent_and_le_two {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    r ≤ littlewoodExponent r ∧ littlewoodExponent r ≤ 2 := by
  have hpos : 0 < 1 / (2 * r) + 1 / 4 := by positivity
  have hquarter : (1 : ℝ) / 4 ≤ 1 / (2 * r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h1 : (1 : ℝ) / 2 ≤ 1 / (2 * r) + 1 / 4 := by linarith
  have h2 : 1 / (2 * r) + 1 / 4 ≤ 1 / r := by
    have hident : 1 / r = 1 / (2 * r) + 1 / (2 * r) := by field_simp; ring
    linarith
  constructor
  · rw [littlewoodExponent]
    exact (by rw [one_div, inv_inv] : r = (1 / r)⁻¹).trans_le (inv_anti₀ hpos h2)
  · have htwo_inv : (2 : ℝ) = ((1 : ℝ) / 2)⁻¹ := by norm_num
    rw [littlewoodExponent]
    exact (inv_anti₀ (by norm_num) h1).trans_eq htwo_inv.symm

/-! ### 5. Diagonal Operators and Maurey Factorizations -/

private theorem holderConjugate_of_isDiffExponent {p q r : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (hq0 : q ≠ 0) (hq_top : q ≠ ∞)
    (hr0 : r ≠ 0) (hr_top : r ≠ ∞) (h : IsDiffExponent p q r) :
    (r.toReal / q.toReal).HolderConjugate (p.toReal / q.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have h_inv_ne_top_r : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hr0
  have h_inv_ne_top_p : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hp0
  have h_toReal : (r⁻¹ + p⁻¹).toReal = (q⁻¹).toReal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add h_inv_ne_top_r h_inv_ne_top_p,
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv] at h_toReal
  have hsum : (r.toReal / q.toReal)⁻¹ + (p.toReal / q.toReal)⁻¹ = 1 := by
    calc
      (r.toReal / q.toReal)⁻¹ + (p.toReal / q.toReal)⁻¹
        = q.toReal * (r.toReal⁻¹ + p.toReal⁻¹) := by
          rw [inv_div, inv_div]
          ring
      _ = q.toReal * q.toReal⁻¹ := by rw [h_toReal]
      _ = 1 := mul_inv_cancel₀ hq_pos.ne'
  have h_lt_r : r⁻¹ < q⁻¹ := by
    rw [← h]
    exact ENNReal.lt_add_right h_inv_ne_top_r (ENNReal.inv_ne_zero.2 hp_top)
  have hq_lt_r : q.toReal < r.toReal := by
    have hqr : q < r := ENNReal.inv_lt_inv.1 h_lt_r
    exact (ENNReal.toReal_lt_toReal hq_top hr_top).2 hqr
  have hu : 1 < r.toReal / q.toReal := (one_lt_div hq_pos).2 hq_lt_r
  exact Real.holderConjugate_iff.2 ⟨hu, hsum⟩

/-- Pointwise multiplication of $d \in \ell_r$ and $x \in \ell_p$ lies in $\ell_q$ whenever
$1 / r + 1 / p = 1 / q$ and $q > 0$, with finite-sum bound
$\sum_{j \in s} \|d_j x_j\|^q \le (\|d\|_r \|x\|_p)^q$. -/
theorem sum_mul_rpow_le_of_isDiffExponent {p q r : ℝ≥0∞}
    (hq_pos : 0 < q.toReal) (h : IsDiffExponent p q r)
    (d : SeqLp r) (x : SeqLp p) (s : Finset ℕ) :
    ∑ j ∈ s, ‖d j * x j‖ ^ q.toReal ≤ (‖d‖ * ‖x‖) ^ q.toReal := by
  have hq0 : q ≠ 0 := by
    intro h0
    simp [h0] at hq_pos
  have hq_top : q ≠ ∞ := by
    intro htop
    simp [htop] at hq_pos
  have hr0 : r ≠ 0 := by
    intro hr
    have : q⁻¹ = ∞ := by rw [← h, hr, ENNReal.inv_zero, top_add]
    exact hq0 (ENNReal.inv_eq_top.1 this)
  have hp0 : p ≠ 0 := by
    intro hp
    have : q⁻¹ = ∞ := by rw [← h, hp, ENNReal.inv_zero, add_top]
    exact hq0 (ENNReal.inv_eq_top.1 this)
  rcases eq_or_ne r ∞ with rfl | hr_top
  · have hpq : p = q := inv_injective (by simpa [IsDiffExponent] using h)
    subst hpq
    calc
      ∑ j ∈ s, ‖d j * x j‖ ^ p.toReal
        = ∑ j ∈ s, (‖d j‖ * ‖x j‖) ^ p.toReal := by simp_rw [norm_mul]
      _ ≤ ∑ j ∈ s, (‖d‖ * ‖x j‖) ^ p.toReal := by
          gcongr with j _
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero d j
      _ = ‖d‖ ^ p.toReal * ∑ j ∈ s, ‖x j‖ ^ p.toReal := by
          simp_rw [Real.mul_rpow (lp.norm_nonneg' d) (norm_nonneg _), ← Finset.mul_sum]
      _ ≤ ‖d‖ ^ p.toReal * ‖x‖ ^ p.toReal := by
          gcongr
          exact lp.sum_rpow_le_norm_rpow hq_pos x s
      _ = (‖d‖ * ‖x‖) ^ p.toReal := by
          rw [Real.mul_rpow (lp.norm_nonneg' d) (lp.norm_nonneg' x)]
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · have hrq : r = q := inv_injective (by simpa [IsDiffExponent] using h)
      subst hrq
      calc
        ∑ j ∈ s, ‖d j * x j‖ ^ r.toReal
          = ∑ j ∈ s, (‖d j‖ * ‖x j‖) ^ r.toReal := by simp_rw [norm_mul]
        _ ≤ ∑ j ∈ s, (‖d j‖ * ‖x‖) ^ r.toReal := by
            gcongr with j _
            exact lp.norm_apply_le_norm ENNReal.top_ne_zero x j
        _ = (∑ j ∈ s, ‖d j‖ ^ r.toReal) * ‖x‖ ^ r.toReal := by
            simp_rw [Real.mul_rpow (norm_nonneg _) (lp.norm_nonneg' x), ← Finset.sum_mul]
        _ ≤ ‖d‖ ^ r.toReal * ‖x‖ ^ r.toReal := by
            gcongr
            exact lp.sum_rpow_le_norm_rpow hq_pos d s
        _ = (‖d‖ * ‖x‖) ^ r.toReal := by
            rw [Real.mul_rpow (lp.norm_nonneg' d) (lp.norm_nonneg' x)]
    · have hconj := holderConjugate_of_isDiffExponent hp0 hp_top hq0 hq_top hr0 hr_top h
      have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      let f : ℕ → ℝ := fun j => ‖d j‖ ^ q.toReal
      let g : ℕ → ℝ := fun j => ‖x j‖ ^ q.toReal
      have hfg : ∑ j ∈ s, ‖d j * x j‖ ^ q.toReal = ∑ j ∈ s, f j * g j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [f, g]
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      rw [hfg]
      have hholder := Real.inner_le_Lp_mul_Lq s f g hconj
      refine hholder.trans ?_
      have hf_eq : ∀ j, |f j| ^ (r.toReal / q.toReal) = ‖d j‖ ^ r.toReal := fun j => by
        dsimp [f]
        rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (norm_nonneg _),
          mul_div_cancel₀ _ hq_pos.ne']
      have hg_eq : ∀ j, |g j| ^ (p.toReal / q.toReal) = ‖x j‖ ^ p.toReal := fun j => by
        dsimp [g]
        rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (norm_nonneg _),
          mul_div_cancel₀ _ hq_pos.ne']
      simp_rw [hf_eq, hg_eq]
      have hd_sum : (∑ j ∈ s, ‖d j‖ ^ r.toReal) ^ (1 / (r.toReal / q.toReal)) ≤
          ‖d‖ ^ q.toReal := by
        have h1 : (∑ j ∈ s, ‖d j‖ ^ r.toReal) ≤ ‖d‖ ^ r.toReal :=
          lp.sum_rpow_le_norm_rpow hr_pos d s
        have h2 : 0 ≤ 1 / (r.toReal / q.toReal) := by positivity
        calc
          (∑ j ∈ s, ‖d j‖ ^ r.toReal) ^ (1 / (r.toReal / q.toReal))
            ≤ (‖d‖ ^ r.toReal) ^ (1 / (r.toReal / q.toReal)) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) h1 h2
          _ = ‖d‖ ^ q.toReal := by
              rw [← Real.rpow_mul (lp.norm_nonneg' d), one_div_div,
                mul_div_cancel₀ _ hr_pos.ne']
      have hx_sum : (∑ j ∈ s, ‖x j‖ ^ p.toReal) ^ (1 / (p.toReal / q.toReal)) ≤
          ‖x‖ ^ q.toReal := by
        have h1 : (∑ j ∈ s, ‖x j‖ ^ p.toReal) ≤ ‖x‖ ^ p.toReal :=
          lp.sum_rpow_le_norm_rpow hp_pos x s
        have h2 : 0 ≤ 1 / (p.toReal / q.toReal) := by positivity
        calc
          (∑ j ∈ s, ‖x j‖ ^ p.toReal) ^ (1 / (p.toReal / q.toReal))
            ≤ (‖x‖ ^ p.toReal) ^ (1 / (p.toReal / q.toReal)) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) h1 h2
          _ = ‖x‖ ^ q.toReal := by
              rw [← Real.rpow_mul (lp.norm_nonneg' x), one_div_div,
                mul_div_cancel₀ _ hp_pos.ne']
      calc
        (∑ j ∈ s, ‖d j‖ ^ r.toReal) ^ (1 / (r.toReal / q.toReal)) *
            (∑ j ∈ s, ‖x j‖ ^ p.toReal) ^ (1 / (p.toReal / q.toReal))
          ≤ ‖d‖ ^ q.toReal * ‖x‖ ^ q.toReal :=
            mul_le_mul hd_sum hx_sum
              (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _)
              (Real.rpow_nonneg (lp.norm_nonneg' d) _)
        _ = (‖d‖ * ‖x‖) ^ q.toReal := by
            rw [Real.mul_rpow (lp.norm_nonneg' d) (lp.norm_nonneg' x)]

/-- Pointwise multiplication $j \mapsto d_j x_j$ belongs to $\ell_q$ whenever $d \in \ell_r$,
$x \in \ell_p$, $q > 0$, and $1 / r + 1 / p = 1 / q$. -/
theorem memℓp_mul_of_isDiffExponent {p q r : ℝ≥0∞} (hq0 : q ≠ 0) (h : IsDiffExponent p q r)
    (d : SeqLp r) (x : SeqLp p) :
    Memℓp (fun j : ℕ => d j * x j) q := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · have hr_top : r = ∞ := by
      have : r⁻¹ = 0 := by
        have h0 : r⁻¹ + p⁻¹ = 0 := by simpa [IsDiffExponent] using h
        exact add_eq_zero.1 h0 |>.1
      exact ENNReal.inv_eq_zero.1 this
    have hp_top : p = ∞ := by
      have : p⁻¹ = 0 := by
        have h0 : r⁻¹ + p⁻¹ = 0 := by simpa [IsDiffExponent] using h
        exact add_eq_zero.1 h0 |>.2
      exact ENNReal.inv_eq_zero.1 this
    subst hr_top hp_top
    refine memℓp_infty ⟨‖d‖ * ‖x‖, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [norm_mul]
    exact mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero d j)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero x j) (norm_nonneg _) (lp.norm_nonneg' d)
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    exact memℓp_gen' (sum_mul_rpow_le_of_isDiffExponent hq_pos h d x)

/-- The diagonal sequence $D x = (d_j x_j)_j \in \ell_q$ for $d \in \ell_r$ and $x \in \ell_p$
when $1 / r = 1 / q - 1 / p$. -/
noncomputable def diagSeq {p q r : ℝ≥0∞} (hq0 : q ≠ 0) (h : IsDiffExponent p q r)
    (d : SeqLp r) (x : SeqLp p) : SeqLp q :=
  ⟨fun j : ℕ => d j * x j, memℓp_mul_of_isDiffExponent hq0 h d x⟩

@[simp]
theorem diagSeq_apply {p q r : ℝ≥0∞} (hq0 : q ≠ 0) (h : IsDiffExponent p q r)
    (d : SeqLp r) (x : SeqLp p) (j : ℕ) :
    diagSeq hq0 h d x j = d j * x j := by
  rfl

/-- Norm bound $\|D x\|_q \le \|d\|_r \|x\|_p$ for all $0 < q, p, r \le \infty$ with
$1 / r = 1 / q - 1 / p$. -/
theorem norm_diagSeq_le {p q r : ℝ≥0∞} (hq0 : q ≠ 0) (h : IsDiffExponent p q r)
    (d : SeqLp r) (x : SeqLp p) :
    ‖diagSeq hq0 h d x‖ ≤ ‖d‖ * ‖x‖ := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · have hr_top : r = ∞ := by
      have h0 : r⁻¹ + p⁻¹ = 0 := by simpa [IsDiffExponent] using h
      exact ENNReal.inv_eq_zero.1 (add_eq_zero.1 h0).1
    have hp_top : p = ∞ := by
      have h0 : r⁻¹ + p⁻¹ = 0 := by simpa [IsDiffExponent] using h
      exact ENNReal.inv_eq_zero.1 (add_eq_zero.1 h0).2
    subst hr_top hp_top
    refine lp.norm_le_of_forall_le (mul_nonneg (lp.norm_nonneg' d) (lp.norm_nonneg' x)) fun j => ?_
    rw [diagSeq_apply, norm_mul]
    exact mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero d j)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero x j) (norm_nonneg _) (lp.norm_nonneg' d)
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    exact lp.norm_le_of_forall_sum_le hq_pos
      (mul_nonneg (lp.norm_nonneg' d) (lp.norm_nonneg' x))
      (sum_mul_rpow_le_of_isDiffExponent hq_pos h d x)

/-- The diagonal bounded linear operator $D = \mathrm{diag}(d) \in \mathcal{B}(\ell_p, \ell_q)$
associated to $d \in \ell_r$ when $1 \le q \le p \le \infty$ and $1 / r = 1 / q - 1 / p$. -/
noncomputable def diagOp (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : IsDiffExponent p q r) (d : SeqLp r) : SeqLp p →L[ℂ] SeqLp q :=
  LinearMap.mkContinuous
    { toFun := diagSeq (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' h d
      map_add' := fun x y => by
        ext j
        simp [diagSeq_apply, mul_add]
      map_smul' := fun c x => by
        ext j
        simp [diagSeq_apply, mul_left_comm] }
    ‖d‖
    (fun x => norm_diagSeq_le (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' h d x)

@[simp]
theorem diagOp_apply {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : IsDiffExponent p q r) (d : SeqLp r) (x : SeqLp p) (j : ℕ) :
    diagOp p q r h d x j = d j * x j := by
  rfl

theorem norm_diagOp_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : IsDiffExponent p q r) (d : SeqLp r) :
    ‖diagOp p q r h d‖ ≤ ‖d‖ :=
  LinearMap.mkContinuous_norm_le _ (lp.norm_nonneg' d) _

@[simp]
theorem matrixEntry_diagOp {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : IsDiffExponent p q r) (d : SeqLp r) (j k : ℕ) :
    matrixEntry (diagOp p q r h d) j k = if j = k then d j else 0 := by
  simp [matrixEntry, diagOp_apply, basisVec_apply]

@[simp]
theorem matrixEntry_diagOp_comp {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : IsDiffExponent p q r) (d : SeqLp r)
    (B : SeqLp p →L[ℂ] SeqLp p) (j k : ℕ) :
    matrixEntry ((diagOp p q r h d).comp B) j k = d j * matrixEntry B j k := by
  rfl

theorem hasNonnegEntries_diagOp {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : IsDiffExponent p q r) {d : SeqLp r} (hd : IsNonnegSeq d) :
    HasNonnegEntries (diagOp p q r h d) := by
  intro j k
  rw [matrixEntry_diagOp]
  split_ifs
  · exact hd j
  · simp

theorem isMatrixRepresented_diagOp {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : IsDiffExponent p q r) (d : SeqLp r) :
    IsMatrixRepresented (diagOp p q r h d) := by
  intro x j
  rw [diagOp_apply]
  refine (hasSum_ite_eq j (d j * x j)).congr_fun fun k => ?_
  rcases eq_or_ne k j with rfl | hkj
  · simp [matrixEntry_diagOp]
  · simp [matrixEntry_diagOp, hkj, hkj.symm]

theorem isPositiveOperator_diagOp {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : IsDiffExponent p q r) {d : SeqLp r} (hd : IsNonnegSeq d) :
    IsPositiveOperator (diagOp p q r h d) :=
  ⟨hasNonnegEntries_diagOp h hd, isMatrixRepresented_diagOp h d⟩

/-- A Maurey factorization $A = D B$ of an operator $A \in \mathcal{B}(\ell_p, \ell_q)$ into a
positive operator $B \in \mathcal{B}(\ell_p, \ell_p)$ and a non-negative diagonal operator
$D = \mathrm{diag}(d) \in \mathcal{B}(\ell_p, \ell_q)$ with $d \in \ell_r$
($1 / r = 1 / q - 1 / p$), as in Theorem 3 of `arXiv:1208.3246`. -/
structure MaureyFactorization {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : IsDiffExponent p q r) (A : SeqLp p →L[ℂ] SeqLp q) where
  /-- The diagonal weight sequence $d \in \ell_r$. -/
  d : SeqLp r
  /-- The diagonal weight sequence $d$ has non-negative entries. -/
  d_nonneg : IsNonnegSeq d
  /-- The bounded linear operator $B \in \mathcal{B}(\ell_p, \ell_p)$. -/
  B : SeqLp p →L[ℂ] SeqLp p
  /-- The operator $B$ has non-negative matrix entries and is represented by its matrix. -/
  B_pos : IsPositiveOperator B
  /-- The operator factorization $A = \mathrm{diag}(d) \circ B$. -/
  comp_eq : (diagOp p q r h d).comp B = A

theorem MaureyFactorization.apply_eq {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {h : IsDiffExponent p q r} {A : SeqLp p →L[ℂ] SeqLp q}
    (F : MaureyFactorization h A) (x : SeqLp p) (j : ℕ) :
    A x j = F.d j * F.B x j := by
  have hcomp := congrArg (fun T : SeqLp p →L[ℂ] SeqLp q => T x j) F.comp_eq
  exact hcomp.symm

theorem MaureyFactorization.matrixEntry_eq {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {h : IsDiffExponent p q r} {A : SeqLp p →L[ℂ] SeqLp q}
    (F : MaureyFactorization h A) (j k : ℕ) :
    matrixEntry A j k = F.d j * matrixEntry F.B j k := by
  exact F.apply_eq (basisVec p k) j

theorem MaureyFactorization.realMatrixEntry_eq {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {h : IsDiffExponent p q r} {A : SeqLp p →L[ℂ] SeqLp q}
    (F : MaureyFactorization h A) (j k : ℕ) :
    realMatrixEntry A j k = (F.d j).re * realMatrixEntry F.B j k := by
  have h1 := F.matrixEntry_eq j k
  have hd_im := F.d_nonneg.im_eq_zero j
  have hB_im := F.B_pos.1.matrixEntry_im j k
  have hre := congrArg Complex.re h1
  simpa [realMatrixEntry, Complex.mul_re, hd_im, hB_im] using hre

theorem MaureyFactorization.norm_op_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {h : IsDiffExponent p q r} {A : SeqLp p →L[ℂ] SeqLp q}
    (F : MaureyFactorization h A) :
    ‖A‖ ≤ ‖F.d‖ * ‖F.B‖ := by
  have hcomp := congrArg Norm.norm F.comp_eq
  rw [← hcomp]
  refine (ContinuousLinearMap.opNorm_comp_le (diagOp p q r h F.d) F.B).trans ?_
  gcongr
  exact norm_diagOp_le h F.d

end Papers.arxiv_1208_3246
