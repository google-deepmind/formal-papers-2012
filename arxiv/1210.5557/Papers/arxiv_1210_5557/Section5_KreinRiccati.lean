module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafa Espínola, Miguel Lacruz, "Applications
   of fixed point theorems in the theory of invariant subspaces", arXiv:1210.5557v1,
   https://arxiv.org/abs/1210.5557v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.KreinGraph
public import PaperLib.Analysis.Spectral.SylvesterNormBound

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Section 5: Invariant Subspaces for Operators on Krein Space

Formalization of Section 5 (lines 359–452) of Rafa Espínola and Miguel Lacruz,
*Applications of fixed point theorems in the theory of invariant subspaces* (`arXiv:1210.5557v1`).

## Main declarations

* `Papers.arxiv_1210_5557.fundamentalSymmetry`,
  `Papers.arxiv_1210_5557.fundamentalSymmetry_mul_self`,
  `Papers.arxiv_1210_5557.isSelfAdjoint_fundamentalSymmetry`,
  `Papers.arxiv_1210_5557.isFundamentalSymmetry_fundamentalSymmetry`,
  `Papers.arxiv_1210_5557.kreinPosProj_fundamentalSymmetry`, and
  `Papers.arxiv_1210_5557.kreinNegProj_fundamentalSymmetry`: fundamental symmetry
  `J := P₁ - P₂` on `H₁ ⊕₂ H₂`, involution/self-adjointness, and `KreinSpace` bridges.
* `Papers.arxiv_1210_5557.kreinInner`, `Papers.arxiv_1210_5557.kreinInner_eq_kreinSpace`,
  `Papers.arxiv_1210_5557.kreinInner_eq_star_kreinSpace`,
  `Papers.arxiv_1210_5557.IsKreinNonnegVector`, `Papers.arxiv_1210_5557.IsKreinNonnegSubspace`,
  `Papers.arxiv_1210_5557.IsKreinMaxNonneg`, `Papers.arxiv_1210_5557.kreinGraph`,
  `Papers.arxiv_1210_5557.kreinGraph_eq_graphSubspace`, and
  `Papers.arxiv_1210_5557.isAngularOperator_kreinGraph`: Krein indefinite inner product
  `[x, y] := ⟪J x, y⟫_ℂ` bridged to `InnerProductSpace.kreinInner`, nonnegative vectors and
  subspaces bridged to `InnerProductSpace.IsKreinNonnegSubspace`, maximal nonnegative subspaces,
  and graph subspaces bridged to `Submodule.graphSubspace` and `Submodule.IsAngularOperator`.
* `Papers.arxiv_1210_5557.IsJSelfAdjoint`,
  `Papers.arxiv_1210_5557.isJSelfAdjoint_iff_kreinAdjoint`,
  `Papers.arxiv_1210_5557.isJSelfAdjoint_iff_kreinInner`,
  `Papers.arxiv_1210_5557.isJSelfAdjoint_iff_blockEntries`, and
  `Papers.arxiv_1210_5557.kreinRiccati`: `J`-selfadjoint Hamiltonian operators
  (`InnerProductSpace.kreinAdjoint J T = T`, equivalently `[T x, y] = [x, T y]` or
  `T₁₁† = T₁₁ ∧ T₂₂† = T₂₂ ∧ T₁₂† = -T₂₁`) and the operator Riccati expression
  `X ∘L T₁₂ ∘L X + X ∘L T₁₁ - T₂₂ ∘L X - T₂₁`.
* `Papers.arxiv_1210_5557.kreinRiccati_bijection`: the 1-to-1 and onto correspondence (`Equiv`)
  between maximal Krein-nonnegative `T`-invariant subspaces `M ⊆ H₁ ⊕₂ H₂` and contractive
  solutions `X : H₁ →L[ℂ] H₂` (`‖X‖ ≤ 1`) of the operator Riccati equation
  `X ∘L T₁₂ ∘L X + X ∘L T₁₁ - T₂₂ ∘L X - T₂₁ = 0`.
* `Papers.arxiv_1210_5557.theorem_riccati_paper_proof` and
  `Papers.arxiv_1210_5557.theorem_riccati` (Theorem 5.2): Albeverio–Motovilov–Shkalikov
  existence and uniqueness of contractive Riccati solutions (via the paper's explicit contraction
  `S = R⁻¹ ∘ Q` on the closed unit ball) and maximal Krein-nonnegative invariant subspaces.
* `Papers.arxiv_1210_5557.theorem_inverse` and `Papers.arxiv_1210_5557.theorem_inverse_sep`
  (Theorem 5.3): the Albeverio–Makarov–Motovilov `π / (2 · dist[σ(T₁₁), σ(T₂₂)])`
  upper bound on `‖R⁻¹‖`.
* `Papers.arxiv_1210_5557.theorem_universal_one_div_pi` and
  `Papers.arxiv_1210_5557.theorem_universal` (Theorem 5.1): the universal constant
  `c = 1 / π` theorem deduced as a corollary of `theorem_riccati` and `theorem_inverse`.
* `Papers.arxiv_1210_5557.section5_krein_finTwo_witness`: explicit positive witness on
  `EuclideanSpace ℂ (Fin 2)` satisfying every hypothesis of Section 5 with non-vanishing corner
  block `T₁₂`.

## Source correspondence

Corresponds to `espinola_lacruz.tex`, Section 5 (lines 359–452). Note that `$J$-selfadjointness`
of the Hamiltonian operator `T` (`line 385`) supplies `T₁₁† = T₁₁`, `T₂₂† = T₂₂`, and
`‖T₂₁‖ = ‖T₁₂‖` used in Theorem 5.2, Theorem 5.3, and Theorem 5.1, and
`[Nontrivial H₁] [Nontrivial H₂]` ensures the spectra are nonempty
(`dist[σ(T₁₁), σ(T₂₂)] > 0` and `‖R⁻¹‖ ≠ 0`).
-/

@[expose] public section

noncomputable section

open Complex InnerProductSpace Metric Set

namespace Papers.arxiv_1210_5557

section Definitions

section FundamentalSymmetry

variable (H₁ H₂ : Type*)
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Fundamental symmetry `J := P₁ - P₂` on the orthogonal direct sum `H₁ ⊕₂ H₂`. -/
def fundamentalSymmetry : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
  ContinuousLinearMap.fundamentalSymmetry ℂ H₁ H₂

/-- Definitional bridge from `fundamentalSymmetry` to
`ContinuousLinearMap.fundamentalSymmetry`. -/
theorem fundamentalSymmetry_def :
    fundamentalSymmetry H₁ H₂ = ContinuousLinearMap.fundamentalSymmetry ℂ H₁ H₂ :=
  rfl

/-- `fundamentalSymmetry` equals the difference `P₁ - P₂` of orthogonal coordinate
projections onto `H₁` and `H₂`. -/
theorem fundamentalSymmetry_eq_proj_sub :
    fundamentalSymmetry H₁ H₂ =
      WithLp.inlL 2 ℂ H₁ H₂ ∘L WithLp.fstL 2 ℂ H₁ H₂ -
        WithLp.inrL 2 ℂ H₁ H₂ ∘L WithLp.sndL 2 ℂ H₁ H₂ :=
  ContinuousLinearMap.fundamentalSymmetry_eq_proj_sub ℂ H₁ H₂

/-- Coordinate action of `fundamentalSymmetry`: `J (x₁, x₂) = (x₁, -x₂)`. -/
@[simp]
theorem fundamentalSymmetry_apply (x : WithLp 2 (H₁ × H₂)) :
    fundamentalSymmetry H₁ H₂ x = WithLp.toLp 2 (x.fst, -x.snd) :=
  ContinuousLinearMap.fundamentalSymmetry_apply ℂ H₁ H₂ x

/-- The fundamental symmetry is an involution: `J² = I`. -/
theorem fundamentalSymmetry_mul_self :
    fundamentalSymmetry H₁ H₂ * fundamentalSymmetry H₁ H₂ = 1 :=
  ContinuousLinearMap.fundamentalSymmetry_mul_self ℂ H₁ H₂

/-- On complete Hilbert spaces, the fundamental symmetry is self-adjoint: `J* = J`. -/
theorem isSelfAdjoint_fundamentalSymmetry [CompleteSpace H₁] [CompleteSpace H₂] :
    IsSelfAdjoint (fundamentalSymmetry H₁ H₂) :=
  ContinuousLinearMap.isSelfAdjoint_fundamentalSymmetry ℂ H₁ H₂

/-- On complete Hilbert spaces, `fundamentalSymmetry H₁ H₂` satisfies
`InnerProductSpace.IsFundamentalSymmetry`. -/
theorem isFundamentalSymmetry_fundamentalSymmetry [CompleteSpace H₁] [CompleteSpace H₂] :
    InnerProductSpace.IsFundamentalSymmetry (fundamentalSymmetry H₁ H₂) :=
  ContinuousLinearMap.isFundamentalSymmetry_fundamentalSymmetry ℂ H₁ H₂

/-- Positive fundamental projection `InnerProductSpace.kreinPosProj` for `fundamentalSymmetry`. -/
theorem kreinPosProj_fundamentalSymmetry :
    InnerProductSpace.kreinPosProj (fundamentalSymmetry H₁ H₂) =
      WithLp.inlL 2 ℂ H₁ H₂ ∘L WithLp.fstL 2 ℂ H₁ H₂ :=
  ContinuousLinearMap.kreinPosProj_fundamentalSymmetry ℂ H₁ H₂

/-- Negative fundamental projection `InnerProductSpace.kreinNegProj` for `fundamentalSymmetry`. -/
theorem kreinNegProj_fundamentalSymmetry :
    InnerProductSpace.kreinNegProj (fundamentalSymmetry H₁ H₂) =
      WithLp.inrL 2 ℂ H₁ H₂ ∘L WithLp.sndL 2 ℂ H₁ H₂ :=
  ContinuousLinearMap.kreinNegProj_fundamentalSymmetry ℂ H₁ H₂

end FundamentalSymmetry

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- The Krein indefinite inner product `[x, y] := ⟪J x, y⟫_ℂ` on `H₁ ⊕₂ H₂` (the paper's
left-conjugate convention, bridged to `InnerProductSpace.kreinInner J y x`). -/
def kreinInner (x y : WithLp 2 (H₁ × H₂)) : ℂ :=
  InnerProductSpace.kreinInner (fundamentalSymmetry H₁ H₂) y x

/-- Definitional expansion of `kreinInner` as `⟪J x, y⟫_ℂ`. -/
theorem kreinInner_def (x y : WithLp 2 (H₁ × H₂)) :
    kreinInner x y = ⟪fundamentalSymmetry H₁ H₂ x, y⟫_ℂ :=
  rfl

/-- Convention bridge between the paper's left-conjugate `[x, y] = ⟪J x, y⟫_ℂ` and
`KreinSpace`'s right-conjugate `InnerProductSpace.kreinInner J x y = ⟪J y, x⟫_ℂ`. -/
theorem kreinInner_eq_kreinSpace (x y : WithLp 2 (H₁ × H₂)) :
    kreinInner x y = InnerProductSpace.kreinInner (fundamentalSymmetry H₁ H₂) y x :=
  rfl

/-- Conjugate bridge from `kreinInner x y` to `InnerProductSpace.kreinInner J x y`. -/
theorem kreinInner_eq_star_kreinSpace (x y : WithLp 2 (H₁ × H₂)) :
    kreinInner x y =
      starRingEnd ℂ (InnerProductSpace.kreinInner (fundamentalSymmetry H₁ H₂) x y) :=
  InnerProductSpace.inner_fundamentalSymmetry_left_eq_star_kreinInner ℂ x y

/-- Coordinate expansion `[x, y] = ⟪x₁, y₁⟫_ℂ - ⟪x₂, y₂⟫_ℂ`. -/
@[simp]
theorem kreinInner_apply (x y : WithLp 2 (H₁ × H₂)) :
    kreinInner x y = ⟪x.fst, y.fst⟫_ℂ - ⟪x.snd, y.snd⟫_ℂ :=
  InnerProductSpace.kreinInner_fundamentalSymmetry_apply ℂ y x

/-- A vector `x ∈ H₁ ⊕₂ H₂` is *Krein-nonnegative* when `re [x, x] ≥ 0`. -/
def IsKreinNonnegVector (x : WithLp 2 (H₁ × H₂)) : Prop :=
  0 ≤ Complex.re (kreinInner x x)

/-- Definitional unfolding of `IsKreinNonnegVector`. -/
theorem isKreinNonnegVector_def (x : WithLp 2 (H₁ × H₂)) :
    IsKreinNonnegVector x ↔ 0 ≤ Complex.re (kreinInner x x) :=
  Iff.rfl

/-- A vector `x` is Krein-nonnegative if and only if `‖x.snd‖ ≤ ‖x.fst‖`. -/
@[simp]
theorem isKreinNonnegVector_iff_norm_snd_le_norm_fst (x : WithLp 2 (H₁ × H₂)) :
    IsKreinNonnegVector x ↔ ‖x.snd‖ ≤ ‖x.fst‖ := by
  have hre : Complex.re (kreinInner x x) = ‖x.fst‖ ^ 2 - ‖x.snd‖ ^ 2 :=
    InnerProductSpace.re_kreinInner_fundamentalSymmetry_self_eq ℂ x
  rw [isKreinNonnegVector_def, hre, sub_nonneg, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- A subspace `M ⊆ H₁ ⊕₂ H₂` is *Krein-nonnegative* when `[x, x] ≥ 0` for all `x ∈ M`
(reusing `InnerProductSpace.IsKreinNonnegSubspace`). -/
def IsKreinNonnegSubspace (M : Submodule ℂ (WithLp 2 (H₁ × H₂))) : Prop :=
  InnerProductSpace.IsKreinNonnegSubspace (fundamentalSymmetry H₁ H₂) M

/-- Definitional bridge from `IsKreinNonnegSubspace` to
`InnerProductSpace.IsKreinNonnegSubspace`. -/
theorem isKreinNonnegSubspace_def (M : Submodule ℂ (WithLp 2 (H₁ × H₂))) :
    IsKreinNonnegSubspace M ↔
      InnerProductSpace.IsKreinNonnegSubspace (fundamentalSymmetry H₁ H₂) M :=
  Iff.rfl

/-- A subspace `M` is Krein-nonnegative iff every `x ∈ M` is a Krein-nonnegative vector. -/
theorem isKreinNonnegSubspace_iff_forall_isKreinNonnegVector
    (M : Submodule ℂ (WithLp 2 (H₁ × H₂))) :
    IsKreinNonnegSubspace M ↔ ∀ x ∈ M, IsKreinNonnegVector x :=
  Iff.rfl

/-- A subspace `M ⊆ H₁ ⊕₂ H₂` is *maximal Krein-nonnegative* when it is Krein-nonnegative and
admits no strictly larger Krein-nonnegative subspace. -/
def IsKreinMaxNonneg (M : Submodule ℂ (WithLp 2 (H₁ × H₂))) : Prop :=
  M.IsKreinMaxNonneg

/-- Definitional bridge from `IsKreinMaxNonneg` to `Submodule.IsKreinMaxNonneg`. -/
theorem isKreinMaxNonneg_def (M : Submodule ℂ (WithLp 2 (H₁ × H₂))) :
    IsKreinMaxNonneg M ↔ M.IsKreinMaxNonneg :=
  Iff.rfl

/-- Characterization of `IsKreinMaxNonneg` via `IsKreinNonnegSubspace`. -/
theorem isKreinMaxNonneg_iff (M : Submodule ℂ (WithLp 2 (H₁ × H₂))) :
    IsKreinMaxNonneg M ↔ IsKreinNonnegSubspace M ∧
      ∀ N : Submodule ℂ (WithLp 2 (H₁ × H₂)), IsKreinNonnegSubspace N → M ≤ N → N = M :=
  Submodule.isKreinMaxNonneg_def M

/-- Graph subspace `{x₁ ⊕ X x₁ : x₁ ∈ H₁}` of `X : H₁ →L[ℂ] H₂` inside `H₁ ⊕₂ H₂`. -/
def kreinGraph (X : H₁ →L[ℂ] H₂) : Submodule ℂ (WithLp 2 (H₁ × H₂)) :=
  Submodule.kreinGraph X

/-- Definitional bridge from `kreinGraph` to `Submodule.kreinGraph`. -/
theorem kreinGraph_def (X : H₁ →L[ℂ] H₂) :
    kreinGraph X = Submodule.kreinGraph X :=
  rfl

/-- Bridge from `kreinGraph` to `Submodule.graphSubspace`. -/
theorem kreinGraph_eq_graphSubspace (X : H₁ →L[ℂ] H₂) :
    kreinGraph X =
      (kreinGraph (0 : H₁ →L[ℂ] H₂)).graphSubspace
        (WithLp.inrL 2 ℂ H₁ H₂ ∘L X ∘L WithLp.fstL 2 ℂ H₁ H₂) :=
  Submodule.kreinGraph_eq_graphSubspace X

/-- Bridge from `kreinGraph` to `Submodule.IsAngularOperator`. -/
theorem isAngularOperator_kreinGraph [CompleteSpace H₁] [CompleteSpace H₂]
    (X : H₁ →L[ℂ] H₂) :
    let _ : CompleteSpace (kreinGraph (0 : H₁ →L[ℂ] H₂)) :=
      Submodule.completeSpace_kreinGraph 0
    (kreinGraph (0 : H₁ →L[ℂ] H₂)).IsAngularOperator
      (WithLp.inrL 2 ℂ H₁ H₂ ∘L X ∘L WithLp.fstL 2 ℂ H₁ H₂) :=
  Submodule.isAngularOperator_kreinGraph X

/-- Coordinate characterization of membership in `kreinGraph X`. -/
@[simp]
theorem mem_kreinGraph_iff {X : H₁ →L[ℂ] H₂} {x : WithLp 2 (H₁ × H₂)} :
    x ∈ kreinGraph X ↔ x.snd = X x.fst :=
  Submodule.mem_kreinGraph_iff

/-- Graph membership characterization `kreinGraph X = {x₁ ⊕ X x₁ : x₁ ∈ H₁}`. -/
theorem mem_kreinGraph_iff_exists {X : H₁ →L[ℂ] H₂} {x : WithLp 2 (H₁ × H₂)} :
    x ∈ kreinGraph X ↔ ∃ x₁ : H₁, WithLp.toLp 2 (x₁, X x₁) = x :=
  Submodule.mem_kreinGraph_iff_exists

/-- An operator `T` on `H₁ ⊕₂ H₂` is *`J`-selfadjoint* when `kreinAdjoint J T = T`
(equivalently `J ∘L T = T† ∘L J`). -/
def IsJSelfAdjoint [CompleteSpace H₁] [CompleteSpace H₂]
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) : Prop :=
  T.IsJSelfAdjoint

/-- Bridge from `IsJSelfAdjoint` to `InnerProductSpace.kreinAdjoint`. -/
theorem isJSelfAdjoint_iff_kreinAdjoint [CompleteSpace H₁] [CompleteSpace H₂]
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :
    IsJSelfAdjoint T ↔ InnerProductSpace.kreinAdjoint (fundamentalSymmetry H₁ H₂) T = T :=
  Iff.rfl

/-- Characterization `IsJSelfAdjoint T ↔ J ∘L T = T† ∘L J`. -/
theorem isJSelfAdjoint_def [CompleteSpace H₁] [CompleteSpace H₂]
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :
    IsJSelfAdjoint T ↔
      fundamentalSymmetry H₁ H₂ ∘L T = T.adjoint ∘L fundamentalSymmetry H₁ H₂ :=
  ContinuousLinearMap.isJSelfAdjoint_iff_comp_eq_adjoint_comp T

/-- `T` is `J`-selfadjoint iff `[T x, y] = [x, T y]` for all `x, y ∈ H₁ ⊕₂ H₂`. -/
theorem isJSelfAdjoint_iff_kreinInner [CompleteSpace H₁] [CompleteSpace H₂]
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :
    IsJSelfAdjoint T ↔ ∀ x y, kreinInner (T x) y = kreinInner x (T y) := by
  rw [IsJSelfAdjoint, ContinuousLinearMap.isJSelfAdjoint_iff_kreinInner]
  exact ⟨fun h x y ↦ (h y x).symm, fun h x y ↦ (h y x).symm⟩

/-- Block-entry characterization of `J`-selfadjointness:
`T₁₁† = T₁₁ ∧ T₂₂† = T₂₂ ∧ T₁₂† = -T₂₁`. -/
theorem isJSelfAdjoint_iff_blockEntries [CompleteSpace H₁] [CompleteSpace H₂]
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :
    IsJSelfAdjoint T ↔
      T.blockEntry11.adjoint = T.blockEntry11 ∧
      T.blockEntry22.adjoint = T.blockEntry22 ∧
      T.blockEntry12.adjoint = -T.blockEntry21 := by
  rw [IsJSelfAdjoint, ContinuousLinearMap.isJSelfAdjoint_iff_blockEntries,
    ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.isSelfAdjoint_iff']

/-- The operator Riccati expression `X ∘L T₁₂ ∘L X + X ∘L T₁₁ - T₂₂ ∘L X - T₂₁`. -/
def kreinRiccati (T₁₁ : H₁ →L[ℂ] H₁) (T₁₂ : H₂ →L[ℂ] H₁) (T₂₁ : H₁ →L[ℂ] H₂)
    (T₂₂ : H₂ →L[ℂ] H₂) (X : H₁ →L[ℂ] H₂) : H₁ →L[ℂ] H₂ :=
  ContinuousLinearMap.kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X

/-- Definitional expansion of `kreinRiccati`. -/
theorem kreinRiccati_def (T₁₁ : H₁ →L[ℂ] H₁) (T₁₂ : H₂ →L[ℂ] H₁) (T₂₁ : H₁ →L[ℂ] H₂)
    (T₂₂ : H₂ →L[ℂ] H₂) (X : H₁ →L[ℂ] H₂) :
    kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X =
      X ∘L T₁₂ ∘L X + X ∘L T₁₁ - T₂₂ ∘L X - T₂₁ :=
  ContinuousLinearMap.kreinRiccati_def T₁₁ T₁₂ T₂₁ T₂₂ X

/-- Pointwise evaluation of `kreinRiccati`. -/
@[simp]
theorem kreinRiccati_apply (T₁₁ : H₁ →L[ℂ] H₁) (T₁₂ : H₂ →L[ℂ] H₁) (T₂₁ : H₁ →L[ℂ] H₂)
    (T₂₂ : H₂ →L[ℂ] H₂) (X : H₁ →L[ℂ] H₂) (x₁ : H₁) :
    kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X x₁ =
      X (T₁₂ (X x₁)) + X (T₁₁ x₁) - T₂₂ (X x₁) - T₂₁ x₁ :=
  ContinuousLinearMap.kreinRiccati_apply T₁₁ T₁₂ T₂₁ T₂₂ X x₁

end Definitions


section KreinRiccati

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- **Krein–Riccati graph bijection**: maximal Krein-nonnegative `T`-invariant subspaces of
`WithLp 2 (H₁ × H₂)` stand in canonical bijection (`Equiv`) with contractive solutions
`X : H₁ →L[ℂ] H₂` (`‖X‖ ≤ 1`) of the Krein–Riccati equation
`X ∘L T₁₂ ∘L X + X ∘L T₁₁ - T₂₂ ∘L X - T₂₁ = 0`. -/
def kreinRiccati_bijection (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :
    {M : Submodule ℂ (WithLp 2 (H₁ × H₂)) //
      M.IsKreinMaxNonneg ∧ M ∈ Module.End.invtSubmodule T.toLinearMap} ≃
    {X : H₁ →L[ℂ] H₂ //
      ‖X‖ ≤ 1 ∧ ContinuousLinearMap.kreinRiccati
        T.blockEntry11 T.blockEntry12 T.blockEntry21 T.blockEntry22 X = 0} where
  toFun M :=
    let h := (ContinuousLinearMap.isKreinMaxNonneg_and_mem_invtSubmodule_iff T M.1).1 M.2
    ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
  invFun X :=
    ⟨Submodule.kreinGraph X.1,
      (ContinuousLinearMap.isKreinMaxNonneg_and_mem_invtSubmodule_iff T
        (Submodule.kreinGraph X.1)).2 ⟨X.1, X.2.1, X.2.2, rfl⟩⟩
  left_inv M := by
    have h := (ContinuousLinearMap.isKreinMaxNonneg_and_mem_invtSubmodule_iff T M.1).1 M.2
    exact Subtype.ext (Classical.choose_spec h).2.2.symm
  right_inv X := by
    refine Subtype.ext ?_
    set Y := Submodule.kreinGraph X.1
    have h := (ContinuousLinearMap.isKreinMaxNonneg_and_mem_invtSubmodule_iff T Y).1
      ((ContinuousLinearMap.isKreinMaxNonneg_and_mem_invtSubmodule_iff T Y).2
        ⟨X.1, X.2.1, X.2.2, rfl⟩)
    exact Submodule.kreinGraph_injective (Classical.choose_spec h).2.2.symm

/-- Inverse of `kreinRiccati_bijection` sends a contractive Riccati solution `X` to its graph
subspace. -/
@[simp]
lemma coe_kreinRiccati_bijection_symm (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂))
    (X : {X : H₁ →L[ℂ] H₂ //
      ‖X‖ ≤ 1 ∧ ContinuousLinearMap.kreinRiccati
        T.blockEntry11 T.blockEntry12 T.blockEntry21 T.blockEntry22 X = 0}) :
    ((kreinRiccati_bijection T).symm X).1 = Submodule.kreinGraph X.1 :=
  rfl

/-- Graph of `kreinRiccati_bijection T M` recovers the subspace `M`. -/
@[simp]
lemma kreinGraph_kreinRiccati_bijection (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂))
    (M : {M : Submodule ℂ (WithLp 2 (H₁ × H₂)) //
      M.IsKreinMaxNonneg ∧ M ∈ Module.End.invtSubmodule T.toLinearMap}) :
    Submodule.kreinGraph ((kreinRiccati_bijection T M).1) = M.1 := by
  have h := (ContinuousLinearMap.isKreinMaxNonneg_and_mem_invtSubmodule_iff T M.1).1 M.2
  exact (Classical.choose_spec h).2.2.symm

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma opNorm_sylvester_inv_pos [Nontrivial H₁] [Nontrivial H₂]
    {T₁₁ : H₁ →L[ℂ] H₁} {T₂₂ : H₂ →L[ℂ] H₂} (hR : IsUnit (T₂₂.sylvester T₁₁)) :
    0 < ‖(↑hR.unit⁻¹ : (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖ := by
  let R := T₂₂.sylvester T₁₁
  let Rinv : (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂) := ↑hR.unit⁻¹
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H₁)
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : H₂)
  obtain ⟨φ, _, hφx⟩ := exists_dual_vector' ℂ x₀
  let Z : H₁ →L[ℂ] H₂ := φ.smulRight y₀
  have hZ_ne : Z ≠ 0 := by
    intro h0
    have hZx : Z x₀ = 0 := by rw [h0]; rfl
    have hval : Z x₀ = ‖x₀‖ • y₀ := by
      simp [Z, ContinuousLinearMap.smulRight_apply, hφx]
    rw [hval] at hZx
    have hnx : (‖x₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx₀)
    have hsm : (‖x₀‖ : ℂ) • y₀ = 0 := by simpa [Complex.real_smul] using hZx
    exact hy₀ ((smul_eq_zero.mp hsm).resolve_left hnx)
  have hRinv_ne : Rinv ≠ 0 := by
    intro h0
    have h1 : R (Rinv Z) = Z := DFunLike.congr_fun hR.mul_val_inv Z
    rw [h0, zero_apply, map_zero] at h1
    exact hZ_ne h1.symm
  exact norm_pos_iff.mpr hRinv_ne

/-- **Theorem 5.2 (direct contraction proof on the unit ball)**: if `T` is a
`J`-selfadjoint operator on `H₁ ⊕₂ H₂` with `Disjoint (spectrum ℂ T₁₁) (spectrum ℂ T₂₂)` and
`2 * ‖R⁻¹‖ * ‖T₁₂‖ < 1`, then the operator Riccati equation has a unique contractive solution
`‖X‖ ≤ 1`, obtained as the unique fixed point of `S(X) := R⁻¹(X ∘L T₁₂ ∘L X - T₂₁)` on the closed
unit ball via the Banach fixed-point theorem. -/
theorem theorem_riccati_paper_proof
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) (hJ : T.IsJSelfAdjoint)
    (hdisj : Disjoint (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22))
    (hbound :
      2 * ‖(↑(ContinuousLinearMap.isUnit_sylvester_of_disjoint_spectrum hdisj.symm).unit⁻¹ :
        (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖ * ‖T.blockEntry12‖ < 1) :
    ∃! X : H₁ →L[ℂ] H₂, ‖X‖ ≤ 1 ∧ ContinuousLinearMap.kreinRiccati
      T.blockEntry11 T.blockEntry12 T.blockEntry21 T.blockEntry22 X = 0 := by
  let T₁₁ := T.blockEntry11
  let T₁₂ := T.blockEntry12
  let T₂₁ := T.blockEntry21
  let T₂₂ := T.blockEntry22
  have hR : IsUnit (T₂₂.sylvester T₁₁) :=
    ContinuousLinearMap.isUnit_sylvester_of_disjoint_spectrum hdisj.symm
  let R := T₂₂.sylvester T₁₁
  let Rinv : (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂) := ↑hR.unit⁻¹
  let Q : (H₁ →L[ℂ] H₂) → (H₁ →L[ℂ] H₂) := fun X ↦ X ∘L T₁₂ ∘L X - T₂₁
  let S : (H₁ →L[ℂ] H₂) → (H₁ →L[ℂ] H₂) := fun X ↦ Rinv (Q X)
  have h21 : ‖T₂₁‖ = ‖T₁₂‖ := hJ.norm_blockEntry21_eq
  have hfix_iff (X : H₁ →L[ℂ] H₂) :
      S X = X ↔ ContinuousLinearMap.kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = 0 := by
    rw [ContinuousLinearMap.kreinRiccati_eq_sylvester]
    constructor
    · intro h
      have h' := congrArg R h
      have hRR : R (Rinv (Q X)) = Q X := DFunLike.congr_fun hR.mul_val_inv (Q X)
      rw [hRR] at h'
      have hsub : X ∘L T₁₂ ∘L X - T₂₂.sylvester T₁₁ X - T₂₁ = Q X - R X := by
        dsimp only [Q, R]
        abel
      rw [hsub, h', sub_self]
    · intro h
      have h' : R X = Q X := by
        have hsub : Q X - R X = 0 := by
          have heq : Q X - R X = X ∘L T₁₂ ∘L X - T₂₂.sylvester T₁₁ X - T₂₁ := by
            dsimp only [Q, R]
            abel
          rw [heq, h]
        exact (sub_eq_zero.mp hsub).symm
      change Rinv (Q X) = X
      rw [← h']
      exact DFunLike.congr_fun hR.val_inv_mul X
  let ball : Set (H₁ →L[ℂ] H₂) := Metric.closedBall 0 1
  have hball_complete : IsComplete ball := Metric.isClosed_closedBall.isComplete
  have hS_maps : Set.MapsTo S ball ball := by
    intro X hX
    rw [Metric.mem_closedBall, dist_zero_right] at hX ⊢
    have hQ : ‖Q X‖ ≤ ‖T₁₂‖ * ‖X‖ ^ 2 + ‖T₂₁‖ := by
      calc ‖X ∘L T₁₂ ∘L X - T₂₁‖
          ≤ ‖X ∘L T₁₂ ∘L X‖ + ‖T₂₁‖ := norm_sub_le _ _
        _ ≤ ‖X‖ * ‖T₁₂‖ * ‖X‖ + ‖T₂₁‖ := by
            gcongr
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
        _ = ‖T₁₂‖ * ‖X‖ ^ 2 + ‖T₂₁‖ := by ring
    calc ‖S X‖ ≤ ‖Rinv‖ * ‖Q X‖ := Rinv.le_opNorm _
      _ ≤ ‖Rinv‖ * (‖T₁₂‖ * ‖X‖ ^ 2 + ‖T₂₁‖) := by gcongr
      _ ≤ ‖Rinv‖ * (‖T₁₂‖ * 1 ^ 2 + ‖T₁₂‖) := by rw [h21]; gcongr
      _ = 2 * ‖Rinv‖ * ‖T₁₂‖ := by ring
      _ ≤ 1 := hbound.le
  let k : ℝ := 2 * ‖Rinv‖ * ‖T₁₂‖
  have hk0 : 0 ≤ k := by positivity
  have hk1 : k < 1 := hbound
  let K : NNReal := ⟨k, hk0⟩
  have hS_contr : ContractingWith K (hS_maps.restrict S ball ball) := by
    refine ⟨hk1, LipschitzWith.of_dist_le_mul fun ⟨X, hX⟩ ⟨Y, hY⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hX hY
    rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    dsimp only [Set.MapsTo.restrict]
    have hQ_lip : ‖Q X - Q Y‖ ≤ 2 * ‖T₁₂‖ * ‖X - Y‖ := by
      have hdiff : Q X - Q Y = (X - Y) ∘L T₁₂ ∘L X + Y ∘L T₁₂ ∘L (X - Y) := by
        simp only [Q, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
        abel
      have h1 : ‖(X - Y) ∘L T₁₂ ∘L X‖ ≤ ‖X‖ * ‖T₁₂‖ * ‖X - Y‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _)).trans_eq (by ring))
      have h2 : ‖Y ∘L T₁₂ ∘L (X - Y)‖ ≤ ‖Y‖ * ‖T₁₂‖ * ‖X - Y‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _)).trans_eq (by ring))
      calc ‖Q X - Q Y‖ ≤ ‖(X - Y) ∘L T₁₂ ∘L X‖ + ‖Y ∘L T₁₂ ∘L (X - Y)‖ := by
            rw [hdiff]; exact norm_add_le _ _
        _ ≤ ‖X‖ * ‖T₁₂‖ * ‖X - Y‖ + ‖Y‖ * ‖T₁₂‖ * ‖X - Y‖ := add_le_add h1 h2
        _ = (‖X‖ + ‖Y‖) * ‖T₁₂‖ * ‖X - Y‖ := by ring
        _ ≤ (1 + 1) * ‖T₁₂‖ * ‖X - Y‖ := by gcongr
        _ = 2 * ‖T₁₂‖ * ‖X - Y‖ := by ring
    calc ‖S X - S Y‖ = ‖Rinv (Q X - Q Y)‖ := by rw [← map_sub]
      _ ≤ ‖Rinv‖ * ‖Q X - Q Y‖ := Rinv.le_opNorm _
      _ ≤ ‖Rinv‖ * (2 * ‖T₁₂‖ * ‖X - Y‖) := by gcongr
      _ = (K : ℝ) * ‖X - Y‖ := by
          rw [show (K : ℝ) = 2 * ‖Rinv‖ * ‖T₁₂‖ from rfl]
          ring
  have h0_ball : (0 : H₁ →L[ℂ] H₂) ∈ ball := by simp [ball]
  obtain ⟨X, hX_ball, hX_fix, -, -⟩ :=
    hS_contr.exists_fixedPoint' hball_complete hS_maps h0_ball (edist_ne_top _ _)
  have hX_norm : ‖X‖ ≤ 1 := by simpa [ball] using hX_ball
  refine ⟨X, ⟨hX_norm, (hfix_iff X).1 hX_fix⟩, fun Y ⟨hY_norm, hY_ric⟩ ↦ ?_⟩
  have hY_ball : Y ∈ ball := by simpa [ball] using hY_norm
  have hY_fix : S Y = Y := (hfix_iff Y).2 hY_ric
  exact congrArg Subtype.val
    (hS_contr.fixedPoint_unique' (x := (⟨Y, hY_ball⟩ : ball)) (y := (⟨X, hX_ball⟩ : ball))
      (Subtype.ext hY_fix) (Subtype.ext hX_fix))

/-- **Theorem 5.2 (Albeverio–Motovilov–Shkalikov Theorem 4.1)**: if `T` is a
`J`-selfadjoint operator on `H₁ ⊕₂ H₂` (`H₁`, `H₂` nontrivial) whose diagonal blocks have disjoint
spectra, and `‖T₁₂‖ < (2 * ‖R⁻¹‖)⁻¹`, then the operator Riccati equation has a unique contractive
solution `‖X‖ ≤ 1`. -/
theorem theorem_riccati [Nontrivial H₁] [Nontrivial H₂]
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) (hJ : T.IsJSelfAdjoint)
    (hdisj : Disjoint (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22))
    (hbound :
      ‖T.blockEntry12‖ <
        (2 * ‖(↑(ContinuousLinearMap.isUnit_sylvester_of_disjoint_spectrum hdisj.symm).unit⁻¹ :
          (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖)⁻¹) :
    ∃! X : H₁ →L[ℂ] H₂, ‖X‖ ≤ 1 ∧ ContinuousLinearMap.kreinRiccati
      T.blockEntry11 T.blockEntry12 T.blockEntry21 T.blockEntry22 X = 0 := by
  have hR := ContinuousLinearMap.isUnit_sylvester_of_disjoint_spectrum hdisj.symm
  have hpos : 0 < 2 * ‖(↑hR.unit⁻¹ : (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖ :=
    mul_pos two_pos (opNorm_sylvester_inv_pos hR)
  have hmul : 2 * ‖(↑hR.unit⁻¹ : (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖ * ‖T.blockEntry12‖ < 1 :=
    calc 2 * ‖(↑hR.unit⁻¹ : (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖ * ‖T.blockEntry12‖
        < 2 * ‖(↑hR.unit⁻¹ : (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖ *
            (2 * ‖(↑hR.unit⁻¹ : (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  exact theorem_riccati_paper_proof T hJ hdisj hmul

/-- Subspace formulation of **Theorem 5.2**: under `‖T₁₂‖ < (2 * ‖R⁻¹‖)⁻¹`, `T`
admits a unique maximal Krein-nonnegative invariant subspace. -/
theorem theorem_riccati_subspace [Nontrivial H₁] [Nontrivial H₂]
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) (hJ : T.IsJSelfAdjoint)
    (hdisj : Disjoint (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22))
    (hbound :
      ‖T.blockEntry12‖ <
        (2 * ‖(↑(ContinuousLinearMap.isUnit_sylvester_of_disjoint_spectrum hdisj.symm).unit⁻¹ :
          (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖)⁻¹) :
    ∃! M : Submodule ℂ (WithLp 2 (H₁ × H₂)),
      M.IsKreinMaxNonneg ∧ M ∈ Module.End.invtSubmodule T.toLinearMap := by
  obtain ⟨X, hX, huniq⟩ := theorem_riccati T hJ hdisj hbound
  refine ⟨Submodule.kreinGraph X,
    (ContinuousLinearMap.isKreinMaxNonneg_and_mem_invtSubmodule_iff T
      (Submodule.kreinGraph X)).2 ⟨X, hX.1, hX.2, rfl⟩,
    fun M hM ↦ ?_⟩
  obtain ⟨Y, hY_norm, hY_ric, rfl⟩ :=
    (ContinuousLinearMap.isKreinMaxNonneg_and_mem_invtSubmodule_iff T M).1 hM
  rw [huniq Y ⟨hY_norm, hY_ric⟩]

/-- **Theorem 5.3 (Albeverio–Makarov–Motovilov Theorem 2.7)**: if self-adjoint
operators `T₁₁`, `T₂₂` on nontrivial complete complex Hilbert spaces have disjoint spectra, then
the inverse of the Sylvester operator `R(X) := T₂₂ X - X T₁₁` satisfies
`‖R⁻¹‖ ≤ π / (2 · dist[σ(T₁₁), σ(T₂₂)])`. -/
theorem theorem_inverse [Nontrivial H₁] [Nontrivial H₂]
    {T₁₁ : H₁ →L[ℂ] H₁} {T₂₂ : H₂ →L[ℂ] H₂}
    (hT₁₁ : IsSelfAdjoint T₁₁) (hT₂₂ : IsSelfAdjoint T₂₂)
    (hdisj : Disjoint (spectrum ℂ T₁₁) (spectrum ℂ T₂₂)) :
    ‖(↑(ContinuousLinearMap.isUnit_sylvester_of_disjoint_spectrum hdisj.symm).unit⁻¹ :
        (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖ ≤
      Real.pi / (2 * Metric.infSetDist (spectrum ℂ T₁₁) (spectrum ℂ T₂₂)) := by
  rw [Metric.infSetDist_comm]
  exact ContinuousLinearMap.norm_sylvester_inv_le_infSetDist_of_isSelfAdjoint
    hT₂₂ hT₁₁ hdisj.symm

/-- Explicit separation version of **Theorem 5.3**: if `δ > 0` separates the spectra
of self-adjoint `T₁₁` and `T₂₂`, then `‖R⁻¹‖ ≤ π / (2 * δ)`. -/
theorem theorem_inverse_sep {T₁₁ : H₁ →L[ℂ] H₁} {T₂₂ : H₂ →L[ℂ] H₂}
    (hT₁₁ : IsSelfAdjoint T₁₁) (hT₂₂ : IsSelfAdjoint T₂₂) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ μ ∈ spectrum ℂ T₂₂, ∀ ν ∈ spectrum ℂ T₁₁, δ ≤ ‖μ - ν‖) :
    ‖(↑(ContinuousLinearMap.isUnit_sylvester_of_disjoint_spectrum
        (ContinuousLinearMap.disjoint_spectrum_of_sep hδ hsep)).unit⁻¹ :
        (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖ ≤ Real.pi / (2 * δ) :=
  ContinuousLinearMap.norm_sylvester_inv_le_of_isSelfAdjoint hT₂₂ hT₁₁ hδ hsep

/-- **Theorem 5.1 (explicit constant `c = 1 / π`)**: if `T` is a `J`-selfadjoint
operator on `H₁ ⊕₂ H₂` (`H₁`, `H₂` nontrivial) with disjoint diagonal spectra satisfying
`‖T₁₂‖ < (1 / π) * dist[σ(T₁₁), σ(T₂₂)]`, then the operator Riccati equation has a unique
contractive solution `‖X‖ ≤ 1` (proved as a corollary of `theorem_riccati` and
`theorem_inverse`). -/
theorem theorem_universal_one_div_pi [Nontrivial H₁] [Nontrivial H₂]
    (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) (hJ : T.IsJSelfAdjoint)
    (hdisj : Disjoint (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22))
    (hbound : ‖T.blockEntry12‖ <
      (1 / Real.pi) * Metric.infSetDist (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22)) :
    ∃! X : H₁ →L[ℂ] H₂, ‖X‖ ≤ 1 ∧ ContinuousLinearMap.kreinRiccati
      T.blockEntry11 T.blockEntry12 T.blockEntry21 T.blockEntry22 X = 0 := by
  have hJ_entries := (ContinuousLinearMap.isJSelfAdjoint_iff_blockEntries T).1 hJ
  have hinv := theorem_inverse hJ_entries.1 hJ_entries.2.1 hdisj
  have hdist_pos :
      0 < Metric.infSetDist (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22) := by
    rw [Metric.infSetDist_comm]
    exact ContinuousLinearMap.pos_infSetDist_spectrum_of_disjoint hdisj.symm
  have hR := ContinuousLinearMap.isUnit_sylvester_of_disjoint_spectrum hdisj.symm
  have hR_pos : 0 < ‖(↑hR.unit⁻¹ : (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖ :=
    opNorm_sylvester_inv_pos hR
  have h2R : 2 * ‖(↑hR.unit⁻¹ : (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖ ≤
      Real.pi / Metric.infSetDist (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22) := by
    calc 2 * ‖(↑hR.unit⁻¹ : (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖
        ≤ 2 * (Real.pi /
            (2 * Metric.infSetDist (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22))) :=
          mul_le_mul_of_nonneg_left hinv two_pos.le
      _ = Real.pi / Metric.infSetDist (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22) := by
          field_simp
  have hlt : ‖T.blockEntry12‖ <
      (2 * ‖(↑hR.unit⁻¹ : (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖)⁻¹ := by
    have hinv_le : (Real.pi /
        Metric.infSetDist (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22))⁻¹ ≤
        (2 * ‖(↑hR.unit⁻¹ : (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖)⁻¹ :=
      inv_anti₀ (mul_pos two_pos hR_pos) h2R
    have heq : (1 / Real.pi) *
        Metric.infSetDist (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22) =
        (Real.pi /
          Metric.infSetDist (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22))⁻¹ := by
      rw [inv_div, one_div, inv_mul_eq_div]
    rw [heq] at hbound
    exact lt_of_lt_of_le hbound hinv_le
  exact theorem_riccati T hJ hdisj hlt

/-- **Theorem 5.1 (Albeverio–Makarov–Motovilov Theorem 3.6 and Lemma 3.11)**:
there exists a universal constant `c > 0` (explicitly `c = 1 / π`) such that for any nontrivial
complete complex Hilbert spaces `H₁`, `H₂` and any `J`-selfadjoint operator `T` on `H₁ ⊕₂ H₂` with
disjoint diagonal spectra and `‖T₁₂‖ < c * dist[σ(T₁₁), σ(T₂₂)]`, the operator Riccati equation
admits a unique contractive solution `‖X‖ ≤ 1`. -/
theorem theorem_universal :
    ∃ c : ℝ, 0 < c ∧
      ∀ {H₁ : Type*} {H₂ : Type*}
        [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
        (T : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)),
        T.IsJSelfAdjoint →
        (hdisj : Disjoint (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22)) →
        ‖T.blockEntry12‖ <
          c * Metric.infSetDist (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22) →
        ∃! X : H₁ →L[ℂ] H₂, ‖X‖ ≤ 1 ∧ ContinuousLinearMap.kreinRiccati
          T.blockEntry11 T.blockEntry12 T.blockEntry21 T.blockEntry22 X = 0 :=
  ⟨1 / Real.pi, one_div_pos.mpr Real.pi_pos,
    fun T hJ hdisj hbound ↦ theorem_universal_one_div_pi T hJ hdisj hbound⟩

end KreinRiccati

section Witness

private lemma spectrum_smul_one_complex (a : ℂ) :
    spectrum ℂ (a • (1 : ℂ →L[ℂ] ℂ)) = {a} := by
  ext z
  rw [spectrum.mem_iff, Set.mem_singleton_iff]
  have heq : algebraMap ℂ (ℂ →L[ℂ] ℂ) z - a • (1 : ℂ →L[ℂ] ℂ) = (z - a) • (1 : ℂ →L[ℂ] ℂ) := by
    ext
    simp [ContinuousLinearMap.algebraMap_apply, sub_smul]
  rw [heq]
  constructor
  · intro hnot
    by_contra hne
    apply hnot
    refine isUnit_iff_exists.mpr ⟨(z - a)⁻¹ • (1 : ℂ →L[ℂ] ℂ), ?_, ?_⟩
    · exact ContinuousLinearMap.ext fun w ↦ by simp [sub_ne_zero.mpr hne]
    · exact ContinuousLinearMap.ext fun w ↦ by simp [sub_ne_zero.mpr hne]
  · rintro rfl hu
    rw [sub_self, zero_smul] at hu
    obtain ⟨g, hg, -⟩ := isUnit_iff_exists.1 hu
    have h0 : (0 : ℂ →L[ℂ] ℂ) = 1 := by rw [← zero_mul g]; exact hg
    have h1 := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) h0
    simp at h1

/-- Explicit positive non-vacuity witness for Section 5 on `WithLp 2 (ℂ × ℂ)`: the `J`-selfadjoint
block operator `T = [[5, 1], [-1, -5]]` has diagonal spectra `{5}` and `{-5}` at distance `10`,
satisfies `‖T₁₂‖ = 1 < (1 / π) * 10`, and admits a unique contractive Riccati solution (and unique
maximal Krein-nonnegative invariant subspace). -/
theorem section5_krein_finTwo_witness :
    ∃ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ),
      T.IsJSelfAdjoint ∧
      T.blockEntry12 ≠ 0 ∧
      Disjoint (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22) ∧
      Metric.infSetDist (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22) = 10 ∧
      ‖T.blockEntry12‖ <
        (1 / Real.pi) * Metric.infSetDist (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22) ∧
      (∃! X : ℂ →L[ℂ] ℂ, ‖X‖ ≤ 1 ∧ ContinuousLinearMap.kreinRiccati
        T.blockEntry11 T.blockEntry12 T.blockEntry21 T.blockEntry22 X = 0) ∧
      ∃! M : Submodule ℂ (WithLp 2 (ℂ × ℂ)),
        M.IsKreinMaxNonneg ∧ M ∈ Module.End.invtSubmodule T.toLinearMap := by
  let T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
    ContinuousLinearMap.blockOp ((5 : ℂ) • 1) (1 : ℂ →L[ℂ] ℂ) (-1 : ℂ →L[ℂ] ℂ) ((-5 : ℂ) • 1)
  have hJ : T.IsJSelfAdjoint := by
    rw [ContinuousLinearMap.isJSelfAdjoint_blockOp_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff', map_smulₛₗ, ContinuousLinearMap.adjoint_one,
        map_ofNat]
    · rw [ContinuousLinearMap.isSelfAdjoint_iff', map_smulₛₗ, ContinuousLinearMap.adjoint_one,
        map_neg, map_ofNat]
    · simp [ContinuousLinearMap.adjoint_one]
  have h12_ne : T.blockEntry12 ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 (1 : ℂ)
    simp [T] at h1
  have hspec11 : spectrum ℂ T.blockEntry11 = {(5 : ℂ)} := by
    simpa [T] using spectrum_smul_one_complex 5
  have hspec22 : spectrum ℂ T.blockEntry22 = {(-5 : ℂ)} := by
    simpa [T] using spectrum_smul_one_complex (-5)
  have hdisj : Disjoint (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22) := by
    rw [hspec11, hspec22, Set.disjoint_left]
    rintro z rfl h
    norm_num at h
  have hdist :
      Metric.infSetDist (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22) = 10 := by
    rw [hspec11, hspec22]
    refine le_antisymm ?_ ?_
    · have hle : Metric.infSetDist {(5 : ℂ)} {(-5 : ℂ)} ≤ dist (5 : ℂ) (-5) :=
        Metric.infSetDist_le_dist_of_mem rfl rfl
      simpa [Complex.dist_eq, show (5 : ℂ) - (-5) = (10 : ℂ) by norm_num] using hle
    · refine (Metric.le_infSetDist_iff ⟨5, rfl⟩ ⟨-5, rfl⟩).2 ?_
      rintro z rfl w rfl
      simp [Complex.dist_eq, show (5 : ℂ) - (-5) = (10 : ℂ) by norm_num]
  have h12_norm : ‖T.blockEntry12‖ = 1 := by
    simp [T]
  have hbound : ‖T.blockEntry12‖ <
      (1 / Real.pi) *
        Metric.infSetDist (spectrum ℂ T.blockEntry11) (spectrum ℂ T.blockEntry22) := by
    rw [h12_norm, hdist, one_div, inv_mul_eq_div, one_lt_div Real.pi_pos]
    linarith [Real.pi_lt_four]
  have huniqX := theorem_universal_one_div_pi T hJ hdisj hbound
  refine ⟨T, hJ, h12_ne, hdisj, hdist, hbound, huniqX, ?_⟩
  obtain ⟨X, hX, huniq⟩ := huniqX
  refine ⟨Submodule.kreinGraph X,
    (ContinuousLinearMap.isKreinMaxNonneg_and_mem_invtSubmodule_iff T
      (Submodule.kreinGraph X)).2 ⟨X, hX.1, hX.2, rfl⟩,
    fun M hM ↦ ?_⟩
  obtain ⟨Y, hY_norm, hY_ric, rfl⟩ :=
    (ContinuousLinearMap.isKreinMaxNonneg_and_mem_invtSubmodule_iff T M).1 hM
  rw [huniq Y ⟨hY_norm, hY_ric⟩]

end Witness

end Papers.arxiv_1210_5557
