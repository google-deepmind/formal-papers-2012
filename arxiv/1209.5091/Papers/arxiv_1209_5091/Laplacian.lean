module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.Cochain

/-!
# Combinatorial Up, Down, and Total Simplicial Laplacians

Operator-theoretic coordinate bridges and combinatorial up-, down-, and total Hodge Laplacians for
`arXiv:1209.5091` (*A Cheeger-type inequality on simplicial complexes* by John Steenbergen, Caroline
Klivans, and Sayan Mukherjee), connecting unit-weight `ℓ²` Hilbert chains on
`AbstractSimplicialComplex.HilbertChain` to ordered simplicial chains and simplicial cochains.

## Main declarations

- **Hilbert chain/cochain coordinate bridges** (`Papers.arxiv_1209_5091`):
  `hilbertToChainEquiv`, `prevHilbertToChainEquiv`, `hilbertToCochainEquiv`,
  `prevHilbertToCochainEquiv`, `hilbertConstantZero`.
- **Hilbert coboundary operators and combinatorial Laplacians** (`Papers.arxiv_1209_5091`):
  `hilbertCoboundary`, `hilbertInCoboundary`, `upLaplacian`, `downLaplacian`, `laplacian`,
  `laplacian_eq_upLaplacian_add_downLaplacian`, `isPositive_upLaplacian`,
  `isPositive_downLaplacian`, `isSelfAdjoint_upLaplacian`, `isSelfAdjoint_downLaplacian`,
  `inner_upLaplacian_self`, `inner_downLaplacian_self`, `upLaplacian_comp_downLaplacian`,
  `downLaplacian_comp_upLaplacian`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 2.3 (lines 187–192): combinatorial up-Laplacian $L_k^{\mathrm{up}} = \partial_{k+1}
    \delta^k$, down-Laplacian $L_k^{\mathrm{down}} = \delta^{k-1} \partial_k$, and total Laplacian
    $L_k = L_k^{\mathrm{up}} + L_k^{\mathrm{down}}$ in unit-weight Euclidean coordinates.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

universe u

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

/-! ### 1. Hilbert chain/cochain coordinate bridges -/

section CoordinateEquivs

variable {ι : Type u} (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]

/-- Unit-weight linear equivalence $\mathcal{H}_k(K) \simeq_{\mathbb{R}} C_k(K; \mathbb{R})$
identifying `ℓ²` $k$-chains with finitely supported ordered $k$-chains on a finite simplicial
complex. -/
@[expose] def hilbertToChainEquiv (k : ℕ) :
    K.HilbertChain k ≃ₗ[ℝ] TauCeti.OrderedSimplicialChain K ℝ k :=
  K.weightScaleEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight k

/-- Definitional equation for `hilbertToChainEquiv`. -/
theorem hilbertToChainEquiv_def (k : ℕ) :
    hilbertToChainEquiv K k =
      K.weightScaleEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight k :=
  rfl

@[simp, grind =]
theorem hilbertToChainEquiv_apply (k : ℕ) (f : K.HilbertChain k) (c : K.RealizationCell k) :
    hilbertToChainEquiv K k f c = f c := by
  rw [hilbertToChainEquiv_def, K.weightScaleEquiv_apply]
  simp

@[simp, grind =]
theorem hilbertToChainEquiv_symm_apply (k : ℕ) (z : TauCeti.OrderedSimplicialChain K ℝ k)
    (c : K.RealizationCell k) :
    (hilbertToChainEquiv K k).symm z c = z c := by
  rw [hilbertToChainEquiv_def, K.weightScaleEquiv_symm_apply]
  simp

/-- Unit-weight linear equivalence $\mathcal{H}_k^{\mathrm{prev}}(K) \simeq_{\mathbb{R}}
C_k^{\mathrm{prev}}(K; \mathbb{R})$ on predecessor cells in degree $k$. -/
@[expose] def prevHilbertToChainEquiv :
    (k : ℕ) → K.PrevHilbertChain k ≃ₗ[ℝ] K.OrderedPrevChain ℝ k
  | 0 =>
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun g ↦ by ext c; exact PEmpty.elim c
      right_inv := fun z ↦ Finsupp.ext fun c ↦ PEmpty.elim c
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  | n + 1 => hilbertToChainEquiv K n

/-- Definitional equation for `prevHilbertToChainEquiv`. -/
theorem prevHilbertToChainEquiv_def (k : ℕ) :
    prevHilbertToChainEquiv K k =
      match k with
      | 0 =>
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ 0
          left_inv := fun g ↦ by ext c; exact PEmpty.elim c
          right_inv := fun z ↦ Finsupp.ext fun c ↦ PEmpty.elim c
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      | n + 1 => hilbertToChainEquiv K n := by
  cases k <;> rfl

@[simp, grind =]
theorem prevHilbertToChainEquiv_apply :
    (k : ℕ) → (g : K.PrevHilbertChain k) → (c : K.OrderedPrevCell k) →
      prevHilbertToChainEquiv K k g c = g c
  | 0, _, c => PEmpty.elim c
  | n + 1, g, c => hilbertToChainEquiv_apply K n g c

@[simp, grind =]
theorem prevHilbertToChainEquiv_symm_apply :
    (k : ℕ) → (z : K.OrderedPrevChain ℝ k) → (c : K.OrderedPrevCell k) →
      (prevHilbertToChainEquiv K k).symm z c = z c
  | 0, _, c => PEmpty.elim c
  | n + 1, z, c => hilbertToChainEquiv_symm_apply K n z c

@[simp]
theorem prevHilbertToChainEquiv_succ (n : ℕ) :
    prevHilbertToChainEquiv K (n + 1) = hilbertToChainEquiv K n :=
  rfl

/-- Coordinate linear equivalence $\mathcal{H}_k(K) \simeq_{\mathbb{R}} C^k(K; \mathbb{R})$
identifying `ℓ²` $k$-chains with real simplicial $k$-cochains on a finite simplicial complex. -/
@[expose] def hilbertToCochainEquiv (k : ℕ) :
    K.HilbertChain k ≃ₗ[ℝ] SimplicialCochain K ℝ k where
  toFun f c := f c
  invFun φ :=
    let _ := Fintype.ofFinite (K.RealizationCell k)
    ⟨φ, Memℓp.all φ⟩
  left_inv f := by ext c; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional evaluation formula for `hilbertToCochainEquiv`. -/
theorem hilbertToCochainEquiv_def (k : ℕ) (f : K.HilbertChain k) :
    hilbertToCochainEquiv K k f = fun c ↦ f c :=
  rfl

@[simp, grind =]
theorem hilbertToCochainEquiv_apply (k : ℕ) (f : K.HilbertChain k) (c : K.RealizationCell k) :
    hilbertToCochainEquiv K k f c = f c :=
  rfl

@[simp, grind =]
theorem hilbertToCochainEquiv_symm_apply (k : ℕ) (φ : SimplicialCochain K ℝ k)
    (c : K.RealizationCell k) :
    (hilbertToCochainEquiv K k).symm φ c = φ c :=
  rfl

/-- Coordinate linear equivalence $\mathcal{H}_k^{\mathrm{prev}}(K) \simeq_{\mathbb{R}}
C^{k - 1}(K; \mathbb{R})$ on predecessor cochains in degree $k$. -/
@[expose] def prevHilbertToCochainEquiv :
    (k : ℕ) → K.PrevHilbertChain k ≃ₗ[ℝ] PrevSimplicialCochain K ℝ k
  | 0 =>
    { toFun := fun _ c ↦ PEmpty.elim c
      invFun := fun _ ↦ 0
      left_inv := fun g ↦ by ext c; exact PEmpty.elim c
      right_inv := fun ψ ↦ funext fun c ↦ PEmpty.elim c
      map_add' := fun _ _ ↦ funext fun c ↦ PEmpty.elim c
      map_smul' := fun _ _ ↦ funext fun c ↦ PEmpty.elim c }
  | n + 1 => hilbertToCochainEquiv K n

/-- Definitional evaluation formula for `prevHilbertToCochainEquiv`. -/
theorem prevHilbertToCochainEquiv_def :
    (k : ℕ) → (g : K.PrevHilbertChain k) →
      prevHilbertToCochainEquiv K k g = fun c ↦ g c
  | 0, _ => funext fun c ↦ PEmpty.elim c
  | _ + 1, _ => rfl

@[simp, grind =]
theorem prevHilbertToCochainEquiv_apply :
    (k : ℕ) → (g : K.PrevHilbertChain k) → (c : K.OrderedPrevCell k) →
      prevHilbertToCochainEquiv K k g c = g c
  | 0, _, c => PEmpty.elim c
  | _ + 1, _, _ => rfl

@[simp, grind =]
theorem prevHilbertToCochainEquiv_symm_apply :
    (k : ℕ) → (ψ : PrevSimplicialCochain K ℝ k) → (c : K.OrderedPrevCell k) →
      (prevHilbertToCochainEquiv K k).symm ψ c = ψ c
  | 0, _, c => PEmpty.elim c
  | _ + 1, _, _ => rfl

@[simp]
theorem prevHilbertToCochainEquiv_succ (n : ℕ) :
    prevHilbertToCochainEquiv K (n + 1) = hilbertToCochainEquiv K n :=
  rfl

/-- Constant-one $0$-chain $\mathbf{1} \in \mathcal{H}_0(K)$ taking value $1$ on every vertex cell
of a finite simplicial complex $K$. -/
@[expose] def hilbertConstantZero : K.HilbertChain 0 :=
  (hilbertToCochainEquiv K 0).symm (constantCochainMap K ℝ 1)

/-- Definitional equation for `hilbertConstantZero`. -/
theorem hilbertConstantZero_def :
    hilbertConstantZero K = (hilbertToCochainEquiv K 0).symm (constantCochainMap K ℝ 1) :=
  rfl

@[simp, grind =]
theorem hilbertConstantZero_apply (c : K.RealizationCell 0) :
    hilbertConstantZero K c = 1 :=
  rfl

end CoordinateEquivs

/-! ### 2. Hilbert coboundaries and combinatorial Laplacians -/

section Laplacians

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Hilbert-space coboundary operator $\delta^k : \mathcal{H}_k(K) \to_L \mathcal{H}_{k + 1}(K)$,
defined as the Hilbert adjoint of the unit-weight simplicial boundary
`K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k`. -/
@[expose] def hilbertCoboundary (k : ℕ) : K.HilbertChain k →L[ℝ] K.HilbertChain (k + 1) :=
  ContinuousLinearMap.adjoint
    (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k)

/-- Definitional equation for `hilbertCoboundary`. -/
theorem hilbertCoboundary_def (k : ℕ) :
    hilbertCoboundary K k =
      ContinuousLinearMap.adjoint
        (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k) :=
  rfl

/-- Incoming Hilbert-space coboundary operator
$\delta^{\mathrm{in}}_k : \mathcal{H}_k^{\mathrm{prev}}(K) \to_L \mathcal{H}_k(K)$, defined as the
Hilbert adjoint of `K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k`. -/
@[expose] def hilbertInCoboundary (k : ℕ) : K.PrevHilbertChain k →L[ℝ] K.HilbertChain k :=
  ContinuousLinearMap.adjoint
    (K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k)

/-- Definitional equation for `hilbertInCoboundary`. -/
theorem hilbertInCoboundary_def (k : ℕ) :
    hilbertInCoboundary K k =
      ContinuousLinearMap.adjoint
        (K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k) :=
  rfl

@[simp, grind =]
theorem hilbertInCoboundary_zero : hilbertInCoboundary K 0 = 0 := by
  rw [hilbertInCoboundary_def, K.weightedOutBoundary_zero, map_zero]

@[simp, grind =]
theorem hilbertInCoboundary_succ (n : ℕ) :
    hilbertInCoboundary K (n + 1) = hilbertCoboundary K n :=
  rfl

/-- `hilbertToChainEquiv` intertwines the unit-weight Hilbert boundary with
`TauCeti.OrderedSimplicialChain.boundary ℝ k`. -/
@[simp, grind =]
theorem hilbertToChainEquiv_weightedBoundary (k : ℕ) (f : K.HilbertChain (k + 1)) :
    hilbertToChainEquiv K k
        (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k f) =
      TauCeti.OrderedSimplicialChain.boundary ℝ k (hilbertToChainEquiv K (k + 1) f) := by
  rw [hilbertToChainEquiv_def, hilbertToChainEquiv_def, K.weightScaleEquiv_weightedBoundary]

/-- `(hilbertToChainEquiv _).symm` intertwines `TauCeti.OrderedSimplicialChain.boundary ℝ k` with
the unit-weight Hilbert boundary. -/
@[simp, grind =]
theorem weightedBoundary_hilbertToChainEquiv_symm (k : ℕ)
    (z : TauCeti.OrderedSimplicialChain K ℝ (k + 1)) :
    K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k
        ((hilbertToChainEquiv K (k + 1)).symm z) =
      (hilbertToChainEquiv K k).symm (TauCeti.OrderedSimplicialChain.boundary ℝ k z) := by
  rw [hilbertToChainEquiv_def, hilbertToChainEquiv_def, K.weightedBoundary_symm_weightScaleEquiv]

/-- `hilbertToChainEquiv` and `prevHilbertToChainEquiv` intertwine `K.weightedOutBoundary` (at unit
weight) with `K.orderedOutBoundary ℝ k`. -/
@[simp, grind =]
theorem prevHilbertToChainEquiv_weightedOutBoundary :
    (k : ℕ) → ∀ f : K.HilbertChain k,
      prevHilbertToChainEquiv K k
          (K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k f) =
        K.orderedOutBoundary ℝ k (hilbertToChainEquiv K k f)
  | 0, _ => Finsupp.ext fun c ↦ PEmpty.elim c
  | n + 1, f => hilbertToChainEquiv_weightedBoundary K n f

/-- Inverse intertwining between `K.orderedOutBoundary ℝ k` and `K.weightedOutBoundary` (at unit
weight). -/
@[simp, grind =]
theorem weightedOutBoundary_hilbertToChainEquiv_symm :
    (k : ℕ) → ∀ z : TauCeti.OrderedSimplicialChain K ℝ k,
      K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k
          ((hilbertToChainEquiv K k).symm z) =
        (prevHilbertToChainEquiv K k).symm (K.orderedOutBoundary ℝ k z)
  | 0, _ => by ext c; exact PEmpty.elim c
  | n + 1, z => weightedBoundary_hilbertToChainEquiv_symm K n z

/-- Explicit alternating-sum evaluation of `hilbertCoboundary K k` on a $(k + 1)$-cell $\tau$. -/
@[simp, grind =]
theorem hilbertCoboundary_apply (k : ℕ) (f : K.HilbertChain k) (τ : K.RealizationCell (k + 1)) :
    hilbertCoboundary K k f τ = ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * f (τ.face j) := by
  rw [← K.inner_hilbertBasis_left (k + 1) τ, hilbertCoboundary_def,
    ContinuousLinearMap.adjoint_inner_right,
    K.weightedBoundary_hilbertBasis K.isPositiveSimplicialWeight_unitSimplicialWeight k τ,
    sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [real_inner_smul_left]

/-- `hilbertToCochainEquiv` intertwines `hilbertCoboundary K k` with `coboundaryMap K ℝ k`. -/
@[simp, grind =]
theorem hilbertToCochainEquiv_hilbertCoboundary (k : ℕ) (f : K.HilbertChain k) :
    hilbertToCochainEquiv K (k + 1) (hilbertCoboundary K k f) =
      coboundaryMap K ℝ k (hilbertToCochainEquiv K k f) := by
  ext τ
  simp

/-- `(hilbertToCochainEquiv _).symm` intertwines `coboundaryMap K ℝ k` with
`hilbertCoboundary K k`. -/
@[simp, grind =]
theorem hilbertCoboundary_hilbertToCochainEquiv_symm (k : ℕ) (φ : SimplicialCochain K ℝ k) :
    hilbertCoboundary K k ((hilbertToCochainEquiv K k).symm φ) =
      (hilbertToCochainEquiv K (k + 1)).symm (coboundaryMap K ℝ k φ) := by
  ext τ
  simp

/-- `hilbertToCochainEquiv` and `prevHilbertToCochainEquiv` intertwine `hilbertInCoboundary K k`
with `inCoboundaryMap K ℝ k`. -/
@[simp, grind =]
theorem hilbertToCochainEquiv_hilbertInCoboundary :
    (k : ℕ) → ∀ g : K.PrevHilbertChain k,
      hilbertToCochainEquiv K k (hilbertInCoboundary K k g) =
        inCoboundaryMap K ℝ k (prevHilbertToCochainEquiv K k g)
  | 0, _ => by simp
  | n + 1, g => hilbertToCochainEquiv_hilbertCoboundary K n g

/-- Inverse intertwining between `inCoboundaryMap K ℝ k` and `hilbertInCoboundary K k`. -/
@[simp, grind =]
theorem hilbertInCoboundary_prevHilbertToCochainEquiv_symm :
    (k : ℕ) → ∀ ψ : PrevSimplicialCochain K ℝ k,
      hilbertInCoboundary K k ((prevHilbertToCochainEquiv K k).symm ψ) =
        (hilbertToCochainEquiv K k).symm (inCoboundaryMap K ℝ k ψ)
  | 0, _ => by simp
  | n + 1, ψ => hilbertCoboundary_hilbertToCochainEquiv_symm K n ψ

/-- Cochain complex identity $\delta^{k + 1} \circ \delta^k = 0$ on `HilbertChain`. -/
@[simp, grind =]
theorem hilbertCoboundary_comp_hilbertCoboundary (k : ℕ) :
    hilbertCoboundary K (k + 1) ∘L hilbertCoboundary K k = 0 := by
  ext f τ
  have h0 : hilbertToCochainEquiv K (k + 2)
      (hilbertCoboundary K (k + 1) (hilbertCoboundary K k f)) = 0 := by
    rw [hilbertToCochainEquiv_hilbertCoboundary, hilbertToCochainEquiv_hilbertCoboundary,
      ← LinearMap.comp_apply, coboundaryMap_comp_coboundaryMap, LinearMap.zero_apply]
  exact congrFun h0 τ

/-- Cochain complex identity $\delta^k \circ \delta^{\mathrm{in}}_k = 0$ on `HilbertChain`. -/
@[simp, grind =]
theorem hilbertCoboundary_comp_hilbertInCoboundary :
    (k : ℕ) → hilbertCoboundary K k ∘L hilbertInCoboundary K k = 0
  | 0 => by rw [hilbertInCoboundary_zero, ContinuousLinearMap.comp_zero]
  | n + 1 => hilbertCoboundary_comp_hilbertCoboundary K n

/-- Combinatorial $k$-th up-Laplacian
$L_k^{\mathrm{up}} = \partial_{k + 1} \circ \delta^k : \mathcal{H}_k(K) \to_L \mathcal{H}_k(K)$ at
unit simplicial weight. -/
@[expose] def upLaplacian (k : ℕ) : K.HilbertChain k →L[ℝ] K.HilbertChain k :=
  K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k ∘L hilbertCoboundary K k

/-- Definitional equation for `upLaplacian`. -/
theorem upLaplacian_def (k : ℕ) :
    upLaplacian K k =
      K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k ∘L
        hilbertCoboundary K k :=
  rfl

@[simp, grind =]
theorem upLaplacian_apply (k : ℕ) (f : K.HilbertChain k) :
    upLaplacian K k f =
      K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k
        (hilbertCoboundary K k f) :=
  rfl

/-- Combinatorial $k$-th down-Laplacian
$L_k^{\mathrm{down}} = \delta^{\mathrm{in}}_k \circ \partial_k^{\mathrm{out}} : \mathcal{H}_k(K)
\to_L \mathcal{H}_k(K)$ at unit simplicial weight. -/
@[expose] def downLaplacian (k : ℕ) : K.HilbertChain k →L[ℝ] K.HilbertChain k :=
  hilbertInCoboundary K k ∘L
    K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k

/-- Definitional equation for `downLaplacian`. -/
theorem downLaplacian_def (k : ℕ) :
    downLaplacian K k =
      hilbertInCoboundary K k ∘L
        K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k :=
  rfl

@[simp, grind =]
theorem downLaplacian_apply (k : ℕ) (f : K.HilbertChain k) :
    downLaplacian K k f =
      hilbertInCoboundary K k
        (K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k f) :=
  rfl

@[simp, grind =]
theorem downLaplacian_zero : downLaplacian K 0 = 0 := by
  rw [downLaplacian_def, hilbertInCoboundary_zero, ContinuousLinearMap.zero_comp]

/-- Degree-$(n + 1)$ formula for `downLaplacian K (n + 1)` as $\delta^n \circ \partial_{n + 1}$. -/
theorem downLaplacian_succ (n : ℕ) :
    downLaplacian K (n + 1) =
      hilbertCoboundary K n ∘L
        K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n :=
  rfl

/-- Combinatorial $k$-th Hodge Laplacian $L_k : \mathcal{H}_k(K) \to_L \mathcal{H}_k(K)$ at unit
simplicial weight. -/
@[expose] def laplacian (k : ℕ) : K.HilbertChain k →L[ℝ] K.HilbertChain k :=
  K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight k

/-- Definitional equation for `laplacian`. -/
theorem laplacian_def (k : ℕ) :
    laplacian K k = K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight k :=
  rfl

/-- Decomposition $L_k = L_k^{\mathrm{up}} + L_k^{\mathrm{down}}$ of the combinatorial $k$-th
Laplacian into its up and down components. -/
theorem laplacian_eq_upLaplacian_add_downLaplacian (k : ℕ) :
    laplacian K k = upLaplacian K k + downLaplacian K k := by
  rw [laplacian_def, K.hodgeLaplacian_def, ContinuousLinearMap.hodgeLaplacian_def,
    upLaplacian_def, hilbertCoboundary_def, downLaplacian_def, hilbertInCoboundary_def]

/-- Positivity of the combinatorial up-Laplacian $L_k^{\mathrm{up}}$. -/
theorem isPositive_upLaplacian (k : ℕ) : (upLaplacian K k).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint
    (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k)

/-- Positivity of the combinatorial down-Laplacian $L_k^{\mathrm{down}}$. -/
theorem isPositive_downLaplacian (k : ℕ) : (downLaplacian K k).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self
    (K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k)

/-- Self-adjointness of the combinatorial up-Laplacian $L_k^{\mathrm{up}}$. -/
theorem isSelfAdjoint_upLaplacian (k : ℕ) : IsSelfAdjoint (upLaplacian K k) :=
  (isPositive_upLaplacian K k).isSelfAdjoint

/-- Self-adjointness of the combinatorial down-Laplacian $L_k^{\mathrm{down}}$. -/
theorem isSelfAdjoint_downLaplacian (k : ℕ) : IsSelfAdjoint (downLaplacian K k) :=
  (isPositive_downLaplacian K k).isSelfAdjoint

/-- Quadratic form identity $\langle L_k^{\mathrm{up}} f, f \rangle = \lVert \delta^k f \rVert_2^2$
for the up-Laplacian. -/
theorem inner_upLaplacian_self (k : ℕ) (f : K.HilbertChain k) :
    ⟪upLaplacian K k f, f⟫_ℝ = ‖hilbertCoboundary K k f‖ ^ 2 := by
  rw [upLaplacian_apply, ← ContinuousLinearMap.adjoint_inner_right, ← hilbertCoboundary_def,
    real_inner_self_eq_norm_sq]

/-- Quadratic form identity $\langle L_k^{\mathrm{down}} f, f \rangle =
\lVert \partial_k^{\mathrm{out}} f \rVert_2^2$ for the down-Laplacian. -/
theorem inner_downLaplacian_self (k : ℕ) (f : K.HilbertChain k) :
    ⟪downLaplacian K k f, f⟫_ℝ =
      ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k f‖ ^ 2 := by
  rw [downLaplacian_apply, hilbertInCoboundary_def, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]

/-- Mutual annihilation $L_k^{\mathrm{up}} \circ L_k^{\mathrm{down}} = 0$ of the up- and
down-Laplacians. -/
@[simp, grind =]
theorem upLaplacian_comp_downLaplacian (k : ℕ) :
    upLaplacian K k ∘L downLaplacian K k = 0 := by
  ext f c
  simp only [ContinuousLinearMap.comp_apply, downLaplacian_apply, upLaplacian_apply]
  have h0 : hilbertCoboundary K k (hilbertInCoboundary K k
      (K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k f)) = 0 := by
    rw [← ContinuousLinearMap.comp_apply, hilbertCoboundary_comp_hilbertInCoboundary, zero_apply]
  rw [h0, map_zero, zero_apply]

/-- Mutual annihilation $L_k^{\mathrm{down}} \circ L_k^{\mathrm{up}} = 0$ of the down- and
up-Laplacians. -/
@[simp, grind =]
theorem downLaplacian_comp_upLaplacian (k : ℕ) :
    downLaplacian K k ∘L upLaplacian K k = 0 := by
  ext f c
  simp only [ContinuousLinearMap.comp_apply, upLaplacian_apply, downLaplacian_apply]
  have h0 : K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k
      (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k
        (hilbertCoboundary K k f)) = 0 := by
    rw [← ContinuousLinearMap.comp_apply, K.weightedOutBoundary_comp_weightedBoundary, zero_apply]
  rw [h0, map_zero, zero_apply]

end Laplacians

end Papers.arxiv_1209_5091
