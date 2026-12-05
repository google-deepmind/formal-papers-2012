module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyun Dai, Bican Xia, "Non-Termination Sets
   of Simple Linear Loops", arXiv:1206.0232, https://arxiv.org/abs/1206.0232. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Simple Linear Loops and Non-Termination Sets

Core definitions for the formalization of Liyun Dai and Bican Xia,
*Non-Termination Sets of Simple Linear Loops* (`arXiv:1206.0232`), Section 2 (`sec:pre`,
`main.tex:90-137`) and geometric cone/ray/sector definitions for Section 3 (`sec:two`,
`main.tex:139-294`).

## Main definitions

* `Papers.arxiv_1206_0232.SimpleLinearLoop`: general simple linear loop `P1`,
  `while (B x > b) { x := A x + c }` (`main.tex:95-97`).
* `Papers.arxiv_1206_0232.SimpleLinearLoop.nonTerminationSet`: non-termination set `NT(P1)`
  (`Definition 1`, `def:NT`, `main.tex:98-103`).
* `Papers.arxiv_1206_0232.SimpleLinearLoop.homogeneous`: homogeneous simple linear loop `P2`,
  `while (B x > 0) { x := A x }` (`main.tex:117-122`).
* `Papers.arxiv_1206_0232.homogNT`: single-guard strict homogeneous non-termination set
  `{x | ∀ k, B ⬝ᵥ (A ^ k *ᵥ x) > 0}`.
* `Papers.arxiv_1206_0232.weakHomogNT`: single-guard non-strict homogeneous non-termination set
  `{x | ∀ k, B ⬝ᵥ (A ^ k *ᵥ x) ≥ 0}` (used for `P3` in Section 4, `main.tex:489-514`).
* `Papers.arxiv_1206_0232.openRay`, `Papers.arxiv_1206_0232.closedRay`,
  `Papers.arxiv_1206_0232.openSector`, `Papers.arxiv_1206_0232.halfClosedSector`,
  `Papers.arxiv_1206_0232.IsSectorBetween`: planar rays and sectors starting from the origin
  (`main.tex:148-155`).
-/

public section

namespace Papers.arxiv_1206_0232

open Matrix

/-- A general simple linear loop `P1` over `ℝ` (`main.tex:95-97`):
`while (B x > b) { x := A x + c }`, where `A` is `n × n`, `B` is `m × n`, `b ∈ ℝᵐ`, and
`c ∈ ℝⁿ`. -/
@[ext]
structure SimpleLinearLoop (m n : ℕ) where
  /-- The `n × n` linear update matrix `A`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- The `m × n` linear guard matrix `B`. -/
  B : Matrix (Fin m) (Fin n) ℝ
  /-- The `m`-vector `b` of guard thresholds. -/
  b : Fin m → ℝ
  /-- The `n`-vector `c` of affine update offsets. -/
  c : Fin n → ℝ

namespace SimpleLinearLoop

/-- One iteration of the affine update `x ↦ A x + c` of a simple linear loop. -/
def step {m n : ℕ} (L : SimpleLinearLoop m n) (x : Fin n → ℝ) : Fin n → ℝ :=
  L.A *ᵥ x + L.c

/-- The strict linear loop guard `B x > b` (componentwise over all `m` inequalities). -/
def guard {m n : ℕ} (L : SimpleLinearLoop m n) (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin m, L.b i < (L.B *ᵥ x) i

/-- The non-termination set `NT(L)` (`Definition 1`, `def:NT`, `main.tex:98-103`): the set of
inputs `x ∈ ℝⁿ` for which every iterate `step^[k] x` satisfies the loop guard. -/
def nonTerminationSet {m n : ℕ} (L : SimpleLinearLoop m n) : Set (Fin n → ℝ) :=
  {x | ∀ k : ℕ, L.guard (L.step^[k] x)}

/-- The homogeneous simple linear loop `P2` (`main.tex:117`):
`while (B x > 0) { x := A x }`. -/
def homogeneous {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    SimpleLinearLoop m n where
  A := A
  B := B
  b := 0
  c := 0

@[simp]
theorem homogeneous_A {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    (homogeneous A B).A = A := by
  rfl

@[simp]
theorem homogeneous_B {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    (homogeneous A B).B = B := by
  rfl

@[simp]
theorem homogeneous_b {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    (homogeneous A B).b = 0 := by
  rfl

@[simp]
theorem homogeneous_c {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    (homogeneous A B).c = 0 := by
  rfl

/-- Evaluation of the affine update step `x ↦ A x + c`. -/
theorem step_eq {m n : ℕ} (L : SimpleLinearLoop m n) (x : Fin n → ℝ) :
    L.step x = L.A *ᵥ x + L.c := by
  rfl

/-- Characterization of the componentwise guard predicate `B x > b`. -/
theorem guard_iff {m n : ℕ} (L : SimpleLinearLoop m n) (x : Fin n → ℝ) :
    L.guard x ↔ ∀ i : Fin m, L.b i < (L.B *ᵥ x) i := by
  rfl

/-- Membership characterization for `SimpleLinearLoop.nonTerminationSet`. -/
theorem mem_nonTerminationSet_iff {m n : ℕ} (L : SimpleLinearLoop m n) (x : Fin n → ℝ) :
    x ∈ L.nonTerminationSet ↔ ∀ k : ℕ, L.guard (L.step^[k] x) := by
  rfl

/-- Iterating the step map of a homogeneous loop `k` times multiplies by `A ^ k`. -/
@[simp]
theorem step_iterate_homogeneous {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) :
    (homogeneous A B).step^[k] x = (A ^ k) *ᵥ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, step_eq, homogeneous_A, homogeneous_c, add_zero,
      mulVec_mulVec, ← pow_succ]

/-- Membership characterization for a homogeneous loop `P2`. -/
theorem mem_nonTerminationSet_homogeneous_iff {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ∈ (homogeneous A B).nonTerminationSet ↔
      ∀ k : ℕ, ∀ i : Fin m, 0 < (B *ᵥ ((A ^ k) *ᵥ x)) i := by
  simp only [mem_nonTerminationSet_iff, guard_iff, step_iterate_homogeneous, homogeneous_B,
    homogeneous_b, Pi.zero_apply]

end SimpleLinearLoop

/-- The non-termination set of the single-guard strict homogeneous linear loop
`while (B ⬝ᵥ x > 0) { x := A x }` (`main.tex:120-122`). -/
def homogNT {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ k : ℕ, 0 < B ⬝ᵥ ((A ^ k) *ᵥ x)}

/-- The non-termination set of the single-guard non-strict homogeneous linear loop
`while (B ⬝ᵥ x ≥ 0) { x := A x }` (used for `P3` in Section 4, `main.tex:489-514`). -/
def weakHomogNT {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ k : ℕ, 0 ≤ B ⬝ᵥ ((A ^ k) *ᵥ x)}

/-- Membership characterization for `homogNT`. -/
theorem mem_homogNT_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B x : Fin n → ℝ} :
    x ∈ homogNT A B ↔ ∀ k : ℕ, 0 < B ⬝ᵥ ((A ^ k) *ᵥ x) := by
  rfl

/-- Membership characterization for `weakHomogNT`. -/
theorem mem_weakHomogNT_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B x : Fin n → ℝ} :
    x ∈ weakHomogNT A B ↔ ∀ k : ℕ, 0 ≤ B ⬝ᵥ ((A ^ k) *ᵥ x) := by
  rfl

/-- Multi-guard decomposition (`main.tex:119-122`): `NT(P2) = ⋂ i, NT(L_i)`, where `L_i` is the
single-guard loop corresponding to the `i`-th row of `B`. -/
theorem nonTerminationSet_homogeneous_eq_iInter {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    (SimpleLinearLoop.homogeneous A B).nonTerminationSet =
      ⋂ i : Fin m, homogNT A (fun j ↦ B i j) := by
  ext x
  simp only [SimpleLinearLoop.mem_nonTerminationSet_homogeneous_iff, Set.mem_iInter,
    mem_homogNT_iff]
  exact ⟨fun h i k ↦ h k i, fun h k i ↦ h i k⟩

/-- Equivalence between a `1`-row `SimpleLinearLoop.homogeneous` and `homogNT`. -/
theorem nonTerminationSet_homogeneous_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin n → ℝ) :
    (SimpleLinearLoop.homogeneous A (Matrix.of fun (_ : Fin 1) j ↦ B j)).nonTerminationSet =
      homogNT A B := by
  rw [nonTerminationSet_homogeneous_eq_iInter]
  ext x
  simp only [Set.mem_iInter, Matrix.of_apply, Unique.forall_iff]

/-- Every point of `homogNT A B` satisfies `B ⬝ᵥ x > 0`. -/
theorem dotProduct_pos_of_mem_homogNT {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B x : Fin n → ℝ}
    (hx : x ∈ homogNT A B) : 0 < B ⬝ᵥ x := by
  simpa using hx 0

/-- Every point of `weakHomogNT A B` satisfies `B ⬝ᵥ x ≥ 0`. -/
theorem dotProduct_nonneg_of_mem_weakHomogNT {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B x : Fin n → ℝ} (hx : x ∈ weakHomogNT A B) : 0 ≤ B ⬝ᵥ x := by
  simpa using hx 0

/-- `homogNT A B` is positively invariant under `x ↦ A *ᵥ x`. -/
theorem mulVec_mem_homogNT {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B x : Fin n → ℝ}
    (hx : x ∈ homogNT A B) : A *ᵥ x ∈ homogNT A B := by
  intro k
  have hk := hx (k + 1)
  rwa [pow_succ, ← mulVec_mulVec] at hk

/-- `weakHomogNT A B` is positively invariant under `x ↦ A *ᵥ x`. -/
theorem mulVec_mem_weakHomogNT {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B x : Fin n → ℝ}
    (hx : x ∈ weakHomogNT A B) : A *ᵥ x ∈ weakHomogNT A B := by
  intro k
  have hk := hx (k + 1)
  rwa [pow_succ, ← mulVec_mulVec] at hk

/-- Characterization of `x ∈ homogNT A B` in terms of `B ⬝ᵥ x > 0` and `A *ᵥ x ∈ homogNT A B`. -/
theorem mem_homogNT_iff_pos_and_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B x : Fin n → ℝ} :
    x ∈ homogNT A B ↔ 0 < B ⬝ᵥ x ∧ A *ᵥ x ∈ homogNT A B := by
  refine ⟨fun hx ↦ ⟨dotProduct_pos_of_mem_homogNT hx, mulVec_mem_homogNT hx⟩, ?_⟩
  rintro ⟨h0, hA⟩ k
  cases k with
  | zero => simpa using h0
  | succ k =>
    rw [pow_succ, ← mulVec_mulVec]
    exact hA k

/-- Characterization of `x ∈ weakHomogNT A B` in terms of `B ⬝ᵥ x ≥ 0` and
`A *ᵥ x ∈ weakHomogNT A B`. -/
theorem mem_weakHomogNT_iff_nonneg_and_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B x : Fin n → ℝ} :
    x ∈ weakHomogNT A B ↔ 0 ≤ B ⬝ᵥ x ∧ A *ᵥ x ∈ weakHomogNT A B := by
  refine ⟨fun hx ↦ ⟨dotProduct_nonneg_of_mem_weakHomogNT hx, mulVec_mem_weakHomogNT hx⟩, ?_⟩
  rintro ⟨h0, hA⟩ k
  cases k with
  | zero => simpa using h0
  | succ k =>
    rw [pow_succ, ← mulVec_mulVec]
    exact hA k

/-- `homogNT A B` is a positive cone: closed under scaling by positive reals (`main.tex:157`). -/
theorem smul_mem_homogNT {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B x : Fin n → ℝ}
    (hx : x ∈ homogNT A B) {k : ℝ} (hk : 0 < k) : k • x ∈ homogNT A B := by
  intro m
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  exact mul_pos hk (hx m)

/-- Positive scaling preserves membership in `homogNT A B`. -/
theorem smul_mem_homogNT_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B x : Fin n → ℝ}
    {k : ℝ} (hk : 0 < k) : k • x ∈ homogNT A B ↔ x ∈ homogNT A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ smul_mem_homogNT h hk⟩
  have h1 := smul_mem_homogNT h (inv_pos.mpr hk)
  rwa [inv_smul_smul₀ hk.ne'] at h1

/-- `homogNT A B` is closed under vector addition. -/
theorem add_mem_homogNT {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B x y : Fin n → ℝ}
    (hx : x ∈ homogNT A B) (hy : y ∈ homogNT A B) : x + y ∈ homogNT A B := by
  intro m
  rw [mulVec_add, dotProduct_add]
  exact add_pos (hx m) (hy m)

/-- Real positive-eigenvalue predicate on `n × n` real matrices via Mathlib's
`Module.End.HasEigenvalue`. -/
def HasPosRealEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ Module.End.HasEigenvalue (Matrix.toLin' A) lam

/-- Characterization of `Module.End.HasEigenvalue (Matrix.toLin' A) lam` in matrix-vector form. -/
theorem hasEigenvalue_toLin'_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' A) lam ↔
      ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = lam • v := by
  rw [Module.End.hasEigenvalue_iff]
  constructor
  · intro hne
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨v, hv_ne, by simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hv_mem⟩
  · rintro ⟨v, hv_ne, hv_eq⟩
    refine (Submodule.ne_bot_iff _).mpr ⟨v, ?_, hv_ne⟩
    simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hv_eq

/-- Positive-eigenvalue characterization in matrix-vector form. -/
theorem hasPosRealEigenvalue_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasPosRealEigenvalue A ↔
      ∃ lam : ℝ, 0 < lam ∧ ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = lam • v := by
  simp only [HasPosRealEigenvalue, hasEigenvalue_toLin'_iff]

/-- The open ray starting from the origin through `v` in `ℝ²` (`main.tex:148,153`). -/
def openRay (v : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {x | ∃ k : ℝ, 0 < k ∧ x = k • v}

/-- The closed ray starting from the origin through `v` in `ℝ²` (used for boundary rays of
`∂NT`, `main.tex:213,277`). -/
def closedRay (v : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {x | ∃ k : ℝ, 0 ≤ k ∧ x = k • v}

/-- The open sector strictly between two rays `u` and `v` in `ℝ²` (`main.tex:181,253,365`). -/
def openSector (u v : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {x | ∃ k₁ k₂ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧ x = k₁ • u + k₂ • v}

/-- The half-closed sector `{k₁ • u + k₂ • v | k₁ ≥ 0, k₂ > 0}` containing the open ray through
`v` and excluding the ray through `u` (`main.tex:178,332,341`). -/
def halfClosedSector (u v : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {x | ∃ k₁ k₂ : ℝ, 0 ≤ k₁ ∧ 0 < k₂ ∧ x = k₁ • u + k₂ • v}

/-- A set `S ⊆ ℝ²` is a planar sector between two distinct rays starting from the origin through
nonzero vectors `u` and `v` (`Proposition 2`, `prop:2`, `main.tex:150-155`). Either `u, v` are
linearly independent (strictly less than a half-plane, with `S` containing `openSector u v` and
contained in `openSector u v ∪ openRay u ∪ openRay v` as a positive cone) or `v = -u` (an open
half-plane `{x | 0 < f ⬝ᵥ x}` bounded by the opposite rays `closedRay u` and `closedRay (-u)`). -/
def IsSectorBetween (S : Set (Fin 2 → ℝ)) (u v : Fin 2 → ℝ) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ (∀ k : ℝ, 0 < k → v ≠ k • u) ∧
    (∀ x ∈ S, ∀ k : ℝ, 0 < k → k • x ∈ S) ∧
    ((LinearIndependent ℝ ![u, v] ∧
        openSector u v ⊆ S ∧ S ⊆ openSector u v ∪ openRay u ∪ openRay v) ∨
      (v = -u ∧ ∃ f : Fin 2 → ℝ, f ≠ 0 ∧ f ⬝ᵥ u = 0 ∧ S = {x | 0 < f ⬝ᵥ x}))

/-- Characterization of `IsSectorBetween S u v`. -/
theorem isSectorBetween_iff {S : Set (Fin 2 → ℝ)} {u v : Fin 2 → ℝ} :
    IsSectorBetween S u v ↔
      u ≠ 0 ∧ v ≠ 0 ∧ (∀ k : ℝ, 0 < k → v ≠ k • u) ∧
        (∀ x ∈ S, ∀ k : ℝ, 0 < k → k • x ∈ S) ∧
        ((LinearIndependent ℝ ![u, v] ∧
            openSector u v ⊆ S ∧ S ⊆ openSector u v ∪ openRay u ∪ openRay v) ∨
          (v = -u ∧ ∃ f : Fin 2 → ℝ, f ≠ 0 ∧ f ⬝ᵥ u = 0 ∧ S = {x | 0 < f ⬝ᵥ x})) := by
  rfl

/-- Membership characterization for `openRay`. -/
theorem mem_openRay_iff {v x : Fin 2 → ℝ} :
    x ∈ openRay v ↔ ∃ k : ℝ, 0 < k ∧ x = k • v := by
  rfl

/-- Membership characterization for `closedRay`. -/
theorem mem_closedRay_iff {v x : Fin 2 → ℝ} :
    x ∈ closedRay v ↔ ∃ k : ℝ, 0 ≤ k ∧ x = k • v := by
  rfl

/-- Membership characterization for `openSector`. -/
theorem mem_openSector_iff {u v x : Fin 2 → ℝ} :
    x ∈ openSector u v ↔ ∃ k₁ k₂ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧ x = k₁ • u + k₂ • v := by
  rfl

/-- Membership characterization for `halfClosedSector`. -/
theorem mem_halfClosedSector_iff {u v x : Fin 2 → ℝ} :
    x ∈ halfClosedSector u v ↔ ∃ k₁ k₂ : ℝ, 0 ≤ k₁ ∧ 0 < k₂ ∧ x = k₁ • u + k₂ • v := by
  rfl

/-- The origin belongs to every closed ray. -/
theorem zero_mem_closedRay (v : Fin 2 → ℝ) : (0 : Fin 2 → ℝ) ∈ closedRay v :=
  ⟨0, le_rfl, (zero_smul ℝ v).symm⟩

/-- Every vector belongs to its own open ray. -/
theorem self_mem_openRay (v : Fin 2 → ℝ) : v ∈ openRay v :=
  ⟨1, zero_lt_one, (one_smul ℝ v).symm⟩

/-- Every vector belongs to its own closed ray. -/
theorem self_mem_closedRay (v : Fin 2 → ℝ) : v ∈ closedRay v :=
  ⟨1, zero_le_one, (one_smul ℝ v).symm⟩

/-- Every open ray is contained in the corresponding closed ray. -/
theorem openRay_subset_closedRay (v : Fin 2 → ℝ) : openRay v ⊆ closedRay v :=
  fun _ ⟨k, hk, hx⟩ ↦ ⟨k, hk.le, hx⟩

/-- Scaling the generator of an open ray by a positive real preserves the ray. -/
theorem openRay_smul_pos {v : Fin 2 → ℝ} {c : ℝ} (hc : 0 < c) :
    openRay (c • v) = openRay v := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k * c, mul_pos hk hc, (mul_smul k c v).symm⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k / c, div_pos hk hc, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hc.ne']

/-- Scaling the generator of a closed ray by a positive real preserves the ray. -/
theorem closedRay_smul_pos {v : Fin 2 → ℝ} {c : ℝ} (hc : 0 < c) :
    closedRay (c • v) = closedRay v := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k * c, mul_nonneg hk hc.le, (mul_smul k c v).symm⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k / c, div_nonneg hk hc.le, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hc.ne']

end Papers.arxiv_1206_0232
