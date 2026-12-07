module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.Defs
import Mathlib.Algebra.Ring.ULift
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Simplicial Cochain Complexes, Universal Coefficient Duality, and Ball Acyclicity

Simplicial cochain complexes, alternating coboundary maps, simplicial cohomology, Universal
Coefficient Theorem duality over fields, reduced degree-$0$ homology and cohomology, and positive
degree homological/cohomological vanishing for simplicial $m$-balls in `arXiv:1209.5091` (*A
Cheeger-type inequality on simplicial complexes* by John Steenbergen, Caroline Klivans, and Sayan
Mukherjee).

## Main declarations

- **Simplicial cochain complexes, cohomology, and Universal Coefficient Theorem duality**
  (`Papers.arxiv_1209_5091`):
  `SimplicialCochain`, `PrevSimplicialCochain`, `cochainDualEquiv`, `coboundaryMap`,
  `inCoboundaryMap`, `SimplicialCohomology`, `cohomologyDualHomologyEquiv`.
- **Reduced degree-$0$ homology and cohomology** (`Papers.arxiv_1209_5091`):
  `constantCochainMap`, `augmentationMap`, `ReducedHomologyZero`, `ReducedCohomologyZero`.
- **Homological and cohomological acyclicity of simplicial $m$-balls** (`Papers.arxiv_1209_5091`):
  `IsSimplicialBall.contractibleSpace_realization`,
  `IsSimplicialBall.subsingleton_simplicialHomology`,
  `IsSimplicialBall.subsingleton_simplicialCohomology`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 2.2 (lines 162–186) and Sections 2.3–2.4 (lines 205, 232–233): ordered simplicial
    cochains as duals of ordered chains, alternating coboundary maps over arbitrary rings and over
    $\mathbb{Z}_2$, simplicial cohomology, Universal Coefficient Theorem duality
    $H^k(K; F) \simeq (H_k(K; F))^*$ over fields, and reduced degree-$0$ homology and cohomology.
  - Section 2.1 (lines 152–161) and Section 2.6 (lines 425–452): contractibility and positive-degree
    acyclicity of simplicial $m$-balls.

## Formalization Notes

None.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

/-! ### 1. Cochain carriers and chain-dual equivalence -/

section CochainCarriers

variable {ι : Type u}

/-- Space $C^k(K; F)$ of $k$-cochains on $K$ with coefficients in $F$, modeled as functions
`K.RealizationCell k → F` on the canonical $k$-cells. -/
abbrev SimplicialCochain (K : AbstractSimplicialComplex ι) (F : Type v) (k : ℕ) :
    Type (max u v) :=
  K.RealizationCell k → F

/-- Predecessor cochain family $C^{k - 1}(K; F)$ for incoming coboundaries in degree $k$:
indexed by `PEmpty` in degree $0$ and `K.RealizationCell (k - 1)` in positive degrees. -/
abbrev PrevSimplicialCochain (K : AbstractSimplicialComplex ι) (F : Type v) (k : ℕ) :
    Type (max u v) :=
  K.OrderedPrevCell k → F

end CochainCarriers

section CochainDual

variable {ι : Type u}

/-- Canonical $F$-linear isomorphism $C^k(K; F) \simeq_F (C_k(K; F))^*$ identifying $k$-cochains
with linear functionals on `TauCeti.OrderedSimplicialChain K F k` via `Finsupp.lsum`. -/
@[expose] def cochainDualEquiv (K : AbstractSimplicialComplex ι) (F : Type v) [CommRing F] (k : ℕ) :
    SimplicialCochain K F k ≃ₗ[F] Module.Dual F (TauCeti.OrderedSimplicialChain K F k) :=
  (LinearEquiv.piCongrRight fun _ ↦ (LinearMap.ringLmapEquivSelf F F F).symm).trans
    (Finsupp.lsum F)

/-- Definitional equation for `cochainDualEquiv`. -/
theorem cochainDualEquiv_def (K : AbstractSimplicialComplex ι) (F : Type v) [CommRing F] (k : ℕ) :
    cochainDualEquiv K F k =
      (LinearEquiv.piCongrRight fun _ ↦ (LinearMap.ringLmapEquivSelf F F F).symm).trans
        (Finsupp.lsum F) :=
  rfl

@[simp, grind =]
theorem cochainDualEquiv_apply_single (K : AbstractSimplicialComplex ι) (F : Type v) [CommRing F]
    (k : ℕ) (φ : SimplicialCochain K F k) (σ : K.RealizationCell k) (a : F) :
    cochainDualEquiv K F k φ (Finsupp.single σ a) = a * φ σ := by
  simp [cochainDualEquiv_def]

@[simp, grind =]
theorem cochainDualEquiv_symm_apply (K : AbstractSimplicialComplex ι) (F : Type v) [CommRing F]
    (k : ℕ) (α : Module.Dual F (TauCeti.OrderedSimplicialChain K F k)) (σ : K.RealizationCell k) :
    (cochainDualEquiv K F k).symm α σ = α (Finsupp.single σ 1) :=
  rfl

end CochainDual

/-! ### 2. Alternating coboundary maps and simplicial cohomology -/

section CoboundaryAndCohomology

variable {ι : Type u} [LinearOrder ι]

/-- Alternating simplicial coboundary map $\delta^k : C^k(K; F) \to_F C^{k + 1}(K; F)$ over an
arbitrary ring $F$, sending $\varphi \mapsto (\tau \mapsto \sum_{j = 0}^{k + 1} (-1)^j
\varphi(\partial_j \tau))$. -/
@[expose] def coboundaryMap (K : AbstractSimplicialComplex ι) (F : Type v) [Ring F] (k : ℕ) :
    SimplicialCochain K F k →ₗ[F] SimplicialCochain K F (k + 1) where
  toFun φ τ := ∑ j : Fin (k + 2), (-1 : F) ^ (j : ℕ) * φ (τ.face j)
  map_add' φ ψ := funext fun τ ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r φ := funext fun τ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ((Commute.neg_one_left r).pow_left (j : ℕ)).eq, mul_assoc]

/-- Definitional evaluation formula for `coboundaryMap`. -/
theorem coboundaryMap_def (K : AbstractSimplicialComplex ι) (F : Type v) [Ring F] (k : ℕ)
    (φ : SimplicialCochain K F k) :
    coboundaryMap K F k φ = fun τ ↦ ∑ j : Fin (k + 2), (-1 : F) ^ (j : ℕ) * φ (τ.face j) :=
  rfl

@[simp, grind =]
theorem coboundaryMap_apply (K : AbstractSimplicialComplex ι) (F : Type v) [Ring F] (k : ℕ)
    (φ : SimplicialCochain K F k) (τ : K.RealizationCell (k + 1)) :
    coboundaryMap K F k φ τ = ∑ j : Fin (k + 2), (-1 : F) ^ (j : ℕ) * φ (τ.face j) :=
  rfl

/-- Transpose identity: over any commutative ring $F$, `coboundaryMap K F k` corresponds under
`cochainDualEquiv` to precomposition with `TauCeti.OrderedSimplicialChain.boundary F k`. -/
theorem cochainDualEquiv_coboundaryMap (K : AbstractSimplicialComplex ι) (F : Type v) [CommRing F]
    (k : ℕ) (φ : SimplicialCochain K F k) :
    cochainDualEquiv K F (k + 1) (coboundaryMap K F k φ) =
      (cochainDualEquiv K F k φ).comp (TauCeti.OrderedSimplicialChain.boundary F k) := by
  refine Finsupp.lhom_ext' fun τ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    cochainDualEquiv_apply_single, one_mul, coboundaryMap_apply,
    TauCeti.OrderedSimplicialChain.boundary_single, map_sum, map_smul, smul_eq_mul]

/-- Over $\mathbb{Z}_2$, the coboundary $\delta^k \varphi(\tau)$ is the unsigned sum of $\varphi$
over the $(k + 2)$ codimension-one faces of $\tau$. -/
@[simp 1100]
theorem coboundaryMap_zmod2_apply (K : AbstractSimplicialComplex ι) (k : ℕ)
    (φ : SimplicialCochain K (ZMod 2) k) (τ : K.RealizationCell (k + 1)) :
    coboundaryMap K (ZMod 2) k φ τ = ∑ j : Fin (k + 2), φ (τ.face j) := by
  rw [coboundaryMap_apply]
  have hneg : (-1 : ZMod 2) = 1 := by decide
  simp [hneg]

/-- Cochain complex identity $\delta^{k + 1} \circ \delta^k = 0$ over any ring $F$. -/
@[simp, grind =]
theorem coboundaryMap_comp_coboundaryMap (K : AbstractSimplicialComplex ι) (F : Type v) [Ring F]
    (k : ℕ) :
    (coboundaryMap K F (k + 1)).comp (coboundaryMap K F k) = 0 := by
  ext φ c
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, Pi.zero_apply,
    coboundaryMap_apply]
  have h := TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
      (fun i j ↦ φ ((c.face i).face j)) fun i j hij ↦ by
        exact congrArg φ
          (by simpa [Fin.succAbove_castSucc_of_le i j hij,
              Fin.predAbove_castSucc_of_le j i hij] using
            (RealizationCell.face_face c i.castSucc j).symm)
  simp_rw [← Int.cast_smul_eq_zsmul F] at h
  simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul] using h

/-- Incoming coboundary map $\delta^{\mathrm{in}}_k : C^{k - 1}(K; F) \to_F C^k(K; F)$: equal to
$0$ in degree $0$ and `coboundaryMap K F n` in degree $n + 1$. -/
@[expose] def inCoboundaryMap (K : AbstractSimplicialComplex ι) (F : Type v) [Ring F] :
    (k : ℕ) → PrevSimplicialCochain K F k →ₗ[F] SimplicialCochain K F k
  | 0 => 0
  | n + 1 => coboundaryMap K F n

/-- Definitional equation for `inCoboundaryMap`. -/
theorem inCoboundaryMap_def (K : AbstractSimplicialComplex ι) (F : Type v) [Ring F] (k : ℕ) :
    inCoboundaryMap K F k =
      match k with
      | 0 => 0
      | n + 1 => coboundaryMap K F n := by
  cases k <;> rfl

@[simp, grind =]
theorem inCoboundaryMap_zero (K : AbstractSimplicialComplex ι) (F : Type v) [Ring F] :
    inCoboundaryMap K F 0 = 0 :=
  rfl

@[simp, grind =]
theorem inCoboundaryMap_succ (K : AbstractSimplicialComplex ι) (F : Type v) [Ring F] (n : ℕ) :
    inCoboundaryMap K F (n + 1) = coboundaryMap K F n :=
  rfl

/-- Cochain complex identity $\delta^k \circ \delta^{\mathrm{in}}_k = 0$ in every degree $k$. -/
@[simp, grind =]
theorem coboundaryMap_comp_inCoboundaryMap (K : AbstractSimplicialComplex ι) (F : Type v) [Ring F] :
    (k : ℕ) → (coboundaryMap K F k).comp (inCoboundaryMap K F k) = 0
  | 0 => LinearMap.comp_zero _
  | n + 1 => coboundaryMap_comp_coboundaryMap K F n

/-- Every $k$-coboundary lies in the kernel of `coboundaryMap K F k`. -/
theorem range_inCoboundaryMap_le_ker_coboundaryMap (K : AbstractSimplicialComplex ι) (F : Type v)
    [Ring F] (k : ℕ) :
    LinearMap.range (inCoboundaryMap K F k) ≤ LinearMap.ker (coboundaryMap K F k) :=
  LinearMap.range_le_ker_iff.mpr (coboundaryMap_comp_inCoboundaryMap K F k)

/-- Concrete $k$-th simplicial cohomology module
$H^k(K; F) = \ker \delta^k / \mathrm{im}\, \delta^{\mathrm{in}}_k$ of $K$ over a ring $F$. -/
abbrev SimplicialCohomology (K : AbstractSimplicialComplex ι) (F : Type v) [Ring F] (k : ℕ) :
    Type (max u v) :=
  LinearMap.ker (coboundaryMap K F k) ⧸
    (LinearMap.range (inCoboundaryMap K F k)).comap (LinearMap.ker (coboundaryMap K F k)).subtype

private theorem subsingleton_quotient_comap_iff {R : Type v} [Ring R] {M : Type*}
    [AddCommGroup M] [Module R M] {A B : Submodule R M} (hAB : A ≤ B) :
    Subsingleton (B ⧸ A.comap B.subtype) ↔ B = A := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  refine ⟨fun h ↦ le_antisymm (fun x hx ↦ ?_) hAB, fun h ⟨x, hx⟩ _ ↦ ?_⟩
  · exact Submodule.mem_comap.mp (h (Submodule.mem_top (x := ⟨x, hx⟩)))
  · exact Submodule.mem_comap.mpr (h ▸ hx)

private theorem nontrivial_quotient_comap_iff {R : Type v} [Ring R] {M : Type*}
    [AddCommGroup M] [Module R M] {A B : Submodule R M} (hAB : A ≤ B) :
    Nontrivial (B ⧸ A.comap B.subtype) ↔ ∃ x ∈ B, x ∉ A := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_quotient_comap_iff hAB]
  refine ⟨fun hne ↦ ?_, fun ⟨x, hxB, hxA⟩ heq ↦ hxA (heq ▸ hxB)⟩
  have hnotle : ¬ B ≤ A := fun hBA ↦ hne (le_antisymm hBA hAB)
  rw [IsConcreteLE.not_le_iff_exists] at hnotle
  exact hnotle

/-- Simplicial cohomology $H^k(K; F)$ vanishes (`Subsingleton`) if and only if every $k$-cocycle is
a $k$-coboundary ($\ker \delta^k = \mathrm{im}\, \delta^{\mathrm{in}}_k$). -/
theorem subsingleton_simplicialCohomology_iff (K : AbstractSimplicialComplex ι) (F : Type v)
    [Ring F] (k : ℕ) :
    Subsingleton (SimplicialCohomology K F k) ↔
      LinearMap.ker (coboundaryMap K F k) = LinearMap.range (inCoboundaryMap K F k) :=
  subsingleton_quotient_comap_iff (range_inCoboundaryMap_le_ker_coboundaryMap K F k)

/-- Simplicial cohomology $H^k(K; F)$ is nontrivial if and only if there exists a $k$-cocycle not
in the image of `inCoboundaryMap K F k`. -/
theorem nontrivial_simplicialCohomology_iff (K : AbstractSimplicialComplex ι) (F : Type v)
    [Ring F] (k : ℕ) :
    Nontrivial (SimplicialCohomology K F k) ↔
      ∃ φ : SimplicialCochain K F k,
        coboundaryMap K F k φ = 0 ∧ φ ∉ LinearMap.range (inCoboundaryMap K F k) :=
  nontrivial_quotient_comap_iff (range_inCoboundaryMap_le_ker_coboundaryMap K F k)

/-- Simplicial homology $H_k(K; F)$ vanishes (`Subsingleton`) if and only if every $k$-cycle is a
$k$-boundary ($\ker \partial^{\mathrm{out}}_k = \mathrm{im}\, \partial_k$). -/
theorem subsingleton_simplicialHomology_iff (K : AbstractSimplicialComplex ι) (F : Type v)
    [Ring F] (k : ℕ) :
    Subsingleton (K.SimplicialHomology F k) ↔
      LinearMap.ker (K.orderedOutBoundary F k) =
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary F k) :=
  subsingleton_quotient_comap_iff (K.boundary_le_ker_orderedOutBoundary F k)

/-- Simplicial homology $H_k(K; F)$ is nontrivial if and only if there exists a $k$-cycle not in
the image of `TauCeti.OrderedSimplicialChain.boundary F k`. -/
theorem nontrivial_simplicialHomology_iff (K : AbstractSimplicialComplex ι) (F : Type v)
    [Ring F] (k : ℕ) :
    Nontrivial (K.SimplicialHomology F k) ↔
      ∃ c : TauCeti.OrderedSimplicialChain K F k,
        K.orderedOutBoundary F k c = 0 ∧
          c ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary F k) :=
  nontrivial_quotient_comap_iff (K.boundary_le_ker_orderedOutBoundary F k)

end CoboundaryAndCohomology

/-! ### 3. Universal Coefficient Theorem duality over fields -/

section UniversalCoefficientDuality

variable {ι : Type u} [LinearOrder ι]

private theorem mem_range_inCoboundaryMap_iff_ker_le (K : AbstractSimplicialComplex ι) (F : Type v)
    [Field F] :
    (k : ℕ) → ∀ φ : SimplicialCochain K F k,
      φ ∈ LinearMap.range (inCoboundaryMap K F k) ↔
        LinearMap.ker (K.orderedOutBoundary F k) ≤ LinearMap.ker (cochainDualEquiv K F k φ)
  | 0, φ => by
    rw [inCoboundaryMap_zero, LinearMap.range_zero, Submodule.mem_bot,
      K.orderedOutBoundary_zero, LinearMap.ker_zero, top_le_iff, LinearMap.ker_eq_top,
      map_eq_zero_iff _ (cochainDualEquiv K F 0).injective]
  | n + 1, φ => by
    change (∃ ψ : SimplicialCochain K F n, coboundaryMap K F n ψ = φ) ↔
      LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary F n) ≤
        LinearMap.ker (cochainDualEquiv K F (n + 1) φ)
    let d := TauCeti.OrderedSimplicialChain.boundary (K := K) F n
    constructor
    · rintro ⟨ψ, rfl⟩ z hz
      rw [LinearMap.mem_ker, cochainDualEquiv_coboundaryMap, LinearMap.comp_apply,
        LinearMap.mem_ker.mp hz, map_zero]
    · intro hle
      let αQ : (TauCeti.OrderedSimplicialChain K F (n + 1) ⧸ LinearMap.ker d) →ₗ[F] F :=
        (LinearMap.ker d).liftQ (cochainDualEquiv K F (n + 1) φ) hle
      let αR : LinearMap.range d →ₗ[F] F := αQ.comp d.quotKerEquivRange.symm.toLinearMap
      obtain ⟨β, hβ⟩ := αR.exists_extend
      refine ⟨(cochainDualEquiv K F n).symm β, (cochainDualEquiv K F (n + 1)).injective ?_⟩
      rw [cochainDualEquiv_coboundaryMap, LinearEquiv.apply_symm_apply]
      refine LinearMap.ext fun x ↦ ?_
      have h1 : β (d x) = αR (d.rangeRestrict x) := by
        simpa [LinearMap.comp_apply] using congr($hβ (d.rangeRestrict x))
      have h2 : d.quotKerEquivRange.symm (d.rangeRestrict x) = Submodule.Quotient.mk x :=
        d.quotKerEquivRange.symm_apply_eq.mpr rfl
      rw [LinearMap.comp_apply, h1]
      dsimp only [αR, αQ]
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h2, Submodule.liftQ_apply]

/-- Universal Coefficient Theorem duality over a field $F$: canonical $F$-linear isomorphism
$H^k(K; F) \simeq_F (H_k(K; F))^*$ induced by evaluating cocycles on cycles. -/
@[expose]
def cohomologyDualHomologyEquiv (K : AbstractSimplicialComplex ι) (F : Type v) [Field F] (k : ℕ) :
    SimplicialCohomology K F k ≃ₗ[F] Module.Dual F (K.SimplicialHomology F k) :=
  let Zsub : Submodule F (TauCeti.OrderedSimplicialChain K F k) :=
    LinearMap.ker (K.orderedOutBoundary F k)
  let Bsub : Submodule F Zsub :=
    (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) F k)).comap Zsub.subtype
  let cocycleToDual :
      LinearMap.ker (coboundaryMap K F k) →ₗ[F] (Zsub ⧸ Bsub →ₗ[F] F) :=
    { toFun := fun φ ↦ Submodule.liftQ Bsub
        ((cochainDualEquiv K F k φ.1).comp Zsub.subtype)
        (by
          intro z hz
          obtain ⟨y, hy⟩ := Submodule.mem_comap.mp hz
          rw [LinearMap.mem_ker, LinearMap.comp_apply, ← hy,
            ← LinearMap.comp_apply, ← cochainDualEquiv_coboundaryMap,
            LinearMap.mem_ker.mp φ.2, map_zero, LinearMap.zero_apply])
      map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective Bsub q
        rw [Submodule.liftQ_apply, LinearMap.add_apply, Submodule.liftQ_apply,
          Submodule.liftQ_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, Submodule.coe_add, map_add, LinearMap.add_apply]
      map_smul' := fun r φ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective Bsub q
        rw [Submodule.liftQ_apply, RingHom.id_apply, LinearMap.smul_apply, Submodule.liftQ_apply,
          LinearMap.comp_apply, LinearMap.comp_apply, Submodule.coe_smul_of_tower,
          map_smul, LinearMap.smul_apply] }
  have hker :
      (LinearMap.range (inCoboundaryMap K F k)).comap
          (LinearMap.ker (coboundaryMap K F k)).subtype =
        LinearMap.ker cocycleToDual := by
    ext φ
    rw [Submodule.mem_comap, Submodule.coe_subtype, mem_range_inCoboundaryMap_iff_ker_le,
      LinearMap.mem_ker]
    refine ⟨fun hle ↦ LinearMap.ext fun q ↦ ?_, fun hzero z hz ↦ ?_⟩
    · obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective Bsub q
      exact LinearMap.mem_ker.mp (hle hz)
    · exact LinearMap.mem_ker.mpr (congr($hzero (Submodule.Quotient.mk ⟨z, hz⟩)))
  have hsurj : Function.Surjective cocycleToDual := fun α ↦ by
    obtain ⟨β, hβ⟩ := (α.comp Bsub.mkQ).exists_extend
    let φ₀ : SimplicialCochain K F k := (cochainDualEquiv K F k).symm β
    have hφ₀ : φ₀ ∈ LinearMap.ker (coboundaryMap K F k) := by
      rw [LinearMap.mem_ker]
      apply (cochainDualEquiv K F (k + 1)).injective
      rw [map_zero, cochainDualEquiv_coboundaryMap, LinearEquiv.apply_symm_apply]
      refine LinearMap.ext fun y ↦ ?_
      have hyZ : TauCeti.OrderedSimplicialChain.boundary F k y ∈ Zsub :=
        K.boundary_le_ker_orderedOutBoundary F k ⟨y, rfl⟩
      have hyB : (⟨TauCeti.OrderedSimplicialChain.boundary F k y, hyZ⟩ : Zsub) ∈ Bsub := ⟨y, rfl⟩
      have hext := congr($hβ ⟨TauCeti.OrderedSimplicialChain.boundary F k y, hyZ⟩)
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply] at hext ⊢
      rw [hext, (Submodule.Quotient.mk_eq_zero Bsub).mpr hyB, map_zero, LinearMap.zero_apply]
    refine ⟨⟨φ₀, hφ₀⟩, LinearMap.ext fun q ↦ ?_⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective Bsub q
    change cochainDualEquiv K F k φ₀ z.1 = α (Submodule.Quotient.mk z)
    rw [LinearEquiv.apply_symm_apply]
    exact congr($hβ z)
  (Submodule.quotEquivOfEq _ _ hker).trans (cocycleToDual.quotKerEquivOfSurjective hsurj)

@[simp, grind =]
theorem cohomologyDualHomologyEquiv_apply_mk (K : AbstractSimplicialComplex ι) (F : Type v)
    [Field F] (k : ℕ) (φ : LinearMap.ker (coboundaryMap K F k))
    (z : LinearMap.ker (K.orderedOutBoundary F k)) :
    cohomologyDualHomologyEquiv K F k (Submodule.Quotient.mk φ) (Submodule.Quotient.mk z) =
      cochainDualEquiv K F k φ.1 z.1 :=
  rfl

/-- Over any field $F$, $H^k(K; F)$ vanishes if and only if $H_k(K; F)$ vanishes. -/
theorem subsingleton_simplicialCohomology_iff_simplicialHomology (K : AbstractSimplicialComplex ι)
    (F : Type v) [Field F] (k : ℕ) :
    Subsingleton (SimplicialCohomology K F k) ↔ Subsingleton (K.SimplicialHomology F k) := by
  rw [(cohomologyDualHomologyEquiv K F k).toEquiv.subsingleton_congr]
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hnot
  rw [not_subsingleton_iff_nontrivial] at hnot
  exact false_of_nontrivial_of_subsingleton (Module.Dual F (K.SimplicialHomology F k))

/-- Over any field $F$, $H^k(K; F)$ is nontrivial if and only if $H_k(K; F)$ is nontrivial. -/
theorem nontrivial_simplicialCohomology_iff_simplicialHomology (K : AbstractSimplicialComplex ι)
    (F : Type v) [Field F] (k : ℕ) :
    Nontrivial (SimplicialCohomology K F k) ↔ Nontrivial (K.SimplicialHomology F k) := by
  rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial,
    subsingleton_simplicialCohomology_iff_simplicialHomology]

end UniversalCoefficientDuality

/-! ### 4. Reduced degree-zero homology and cohomology -/

section ReducedDegreeZero

variable {ι : Type u}

/-- Constant-cochain map $F \to_F C^0(K; F)$ sending $c \mapsto (\_ \mapsto c)$ over a semiring
$F$. -/
@[expose] def constantCochainMap (K : AbstractSimplicialComplex ι) (F : Type v) [Semiring F] :
    F →ₗ[F] SimplicialCochain K F 0 :=
  LinearMap.pi fun _ ↦ LinearMap.id

/-- Definitional equation for `constantCochainMap`. -/
theorem constantCochainMap_def (K : AbstractSimplicialComplex ι) (F : Type v) [Semiring F] :
    constantCochainMap K F = LinearMap.pi fun _ ↦ LinearMap.id :=
  rfl

@[simp, grind =]
theorem constantCochainMap_apply (K : AbstractSimplicialComplex ι) (F : Type v) [Semiring F]
    (c : F) (v : K.RealizationCell 0) :
    constantCochainMap K F c v = c :=
  rfl

variable [LinearOrder ι]

/-- Augmentation map $\varepsilon : C_0(K; F) \to_F F$ summing the coefficients of a $0$-chain over
a semiring $F$. -/
@[expose] def augmentationMap (K : AbstractSimplicialComplex ι) (F : Type v) [Semiring F] :
    TauCeti.OrderedSimplicialChain K F 0 →ₗ[F] F :=
  Finsupp.linearCombination F fun _ ↦ (1 : F)

omit [LinearOrder ι] in
/-- Definitional equation for `augmentationMap`. -/
theorem augmentationMap_def (K : AbstractSimplicialComplex ι) (F : Type v) [Semiring F] :
    augmentationMap K F = Finsupp.linearCombination F fun _ ↦ (1 : F) :=
  rfl

omit [LinearOrder ι] in
@[simp, grind =]
theorem augmentationMap_single (K : AbstractSimplicialComplex ι) (F : Type v) [Semiring F]
    (v : K.RealizationCell 0) (a : F) :
    augmentationMap K F (Finsupp.single v a) = a := by
  simp [augmentationMap_def]

/-- Over any ring $F$, the augmentation of a $0$-boundary vanishes ($\varepsilon \circ \partial_0 =
0$). -/
@[simp, grind =]
theorem augmentationMap_comp_boundary_zero (K : AbstractSimplicialComplex ι) (F : Type v)
    [Ring F] :
    (augmentationMap K F).comp (TauCeti.OrderedSimplicialChain.boundary F 0) = 0 :=
  TauCeti.OrderedSimplicialChain.augmentation_comp_boundary F

/-- Every $0$-boundary lies in the kernel of `augmentationMap K F`. -/
theorem range_boundary_zero_le_ker_augmentationMap (K : AbstractSimplicialComplex ι) (F : Type v)
    [Ring F] :
    LinearMap.range (TauCeti.OrderedSimplicialChain.boundary F 0) ≤
      LinearMap.ker (augmentationMap K F) :=
  LinearMap.range_le_ker_iff.mpr (augmentationMap_comp_boundary_zero K F)

/-- Reduced $0$-th simplicial homology module
$\widetilde{H}_0(K; F) = \ker \varepsilon / \mathrm{im}\, \partial_0$ of $K$ over a ring $F$. -/
abbrev ReducedHomologyZero (K : AbstractSimplicialComplex ι) (F : Type v) [Ring F] :
    Type (max u v) :=
  LinearMap.ker (augmentationMap K F) ⧸
    (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary F 0)).comap
      (LinearMap.ker (augmentationMap K F)).subtype

/-- Reduced $0$-th homology $\widetilde{H}_0(K; F)$ vanishes if and only if
$\ker \varepsilon = \mathrm{im}\, \partial_0$. -/
theorem subsingleton_reducedHomologyZero_iff (K : AbstractSimplicialComplex ι) (F : Type v)
    [Ring F] :
    Subsingleton (ReducedHomologyZero K F) ↔
      LinearMap.ker (augmentationMap K F) =
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary F 0) :=
  subsingleton_quotient_comap_iff (range_boundary_zero_le_ker_augmentationMap K F)

/-- Reduced $0$-th homology $\widetilde{H}_0(K; F)$ is nontrivial if and only if there exists a
$0$-chain of augmentation $0$ outside $\mathrm{im}\, \partial_0$. -/
theorem nontrivial_reducedHomologyZero_iff (K : AbstractSimplicialComplex ι) (F : Type v)
    [Ring F] :
    Nontrivial (ReducedHomologyZero K F) ↔
      ∃ c : TauCeti.OrderedSimplicialChain K F 0,
        augmentationMap K F c = 0 ∧
          c ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary F 0) :=
  nontrivial_quotient_comap_iff (range_boundary_zero_le_ker_augmentationMap K F)

/-- Every constant $0$-cochain has zero coboundary ($\delta^0 \circ \mathrm{const} = 0$). -/
@[simp, grind =]
theorem coboundaryMap_zero_comp_constantCochainMap (K : AbstractSimplicialComplex ι) (F : Type v)
    [Ring F] :
    (coboundaryMap K F 0).comp (constantCochainMap K F) = 0 := by
  refine LinearMap.ext fun c ↦ funext fun e ↦ ?_
  simp [Fin.sum_univ_two]

/-- The image of `constantCochainMap K F` lies in `ker (coboundaryMap K F 0)`. -/
theorem range_constantCochainMap_le_ker_coboundaryMap_zero (K : AbstractSimplicialComplex ι)
    (F : Type v) [Ring F] :
    LinearMap.range (constantCochainMap K F) ≤ LinearMap.ker (coboundaryMap K F 0) :=
  LinearMap.range_le_ker_iff.mpr (coboundaryMap_zero_comp_constantCochainMap K F)

/-- Reduced $0$-th simplicial cohomology module
$\widetilde{H}^0(K; F) = \ker \delta^0 / \mathrm{im}(\mathrm{constantCochainMap})$ of $K$ over a
ring $F$. -/
abbrev ReducedCohomologyZero (K : AbstractSimplicialComplex ι) (F : Type v) [Ring F] :
    Type (max u v) :=
  LinearMap.ker (coboundaryMap K F 0) ⧸
    (LinearMap.range (constantCochainMap K F)).comap
      (LinearMap.ker (coboundaryMap K F 0)).subtype

/-- Reduced $0$-th cohomology $\widetilde{H}^0(K; F)$ vanishes if and only if every $0$-cocycle is
a constant cochain. -/
theorem subsingleton_reducedCohomologyZero_iff (K : AbstractSimplicialComplex ι) (F : Type v)
    [Ring F] :
    Subsingleton (ReducedCohomologyZero K F) ↔
      LinearMap.ker (coboundaryMap K F 0) = LinearMap.range (constantCochainMap K F) :=
  subsingleton_quotient_comap_iff (range_constantCochainMap_le_ker_coboundaryMap_zero K F)

/-- Reduced $0$-th cohomology $\widetilde{H}^0(K; F)$ is nontrivial if and only if there exists a
non-constant $0$-cocycle. -/
theorem nontrivial_reducedCohomologyZero_iff (K : AbstractSimplicialComplex ι) (F : Type v)
    [Ring F] :
    Nontrivial (ReducedCohomologyZero K F) ↔
      ∃ φ : SimplicialCochain K F 0,
        coboundaryMap K F 0 φ = 0 ∧ φ ∉ LinearMap.range (constantCochainMap K F) :=
  nontrivial_quotient_comap_iff (range_constantCochainMap_le_ker_coboundaryMap_zero K F)

end ReducedDegreeZero

/-! ### 5. Homological and cohomological acyclicity of simplicial $m$-balls -/

section BallAcyclicity

/-- The geometric realization of any simplicial $m$-ball is a contractible topological space. -/
theorem IsSimplicialBall.contractibleSpace_realization {ι : Type u}
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hball : IsSimplicialBall K m) :
    ContractibleSpace K.Realization := by
  obtain ⟨-, ⟨e⟩⟩ := hball
  have _ : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).contractibleSpace
      (Metric.nonempty_closedBall.mpr zero_le_one)
  exact e.toHomotopyEquiv.contractibleSpace

private theorem subsingleton_simplicialHomology_same_univ {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [ContractibleSpace K.Realization]
    (R : Type u) [Ring R] (q : ℕ) :
    Subsingleton (K.SimplicialHomology R (q + 1)) := by
  have hsing : Subsingleton
      (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) (q + 1)).obj
        (ModuleCat.of R R)).obj (TopCat.of (Realization K))) :=
    inferInstance
  have hhom : Subsingleton ((TauCeti.orderedSimplicialChainComplex K R).homology (q + 1)) :=
    (TauCeti.orderedSimplicialHomologyIsoSingularHomology K R (q + 1)).toLinearEquiv.toEquiv
      |>.subsingleton_congr.mpr hsing
  exact (K.orderedSimplicialChainComplexHomologyEquiv R (q + 1)).toEquiv.subsingleton_congr.mp hhom

private theorem subsingleton_simplicialHomology_of_ringEquiv {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {R : Type v} {S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (q : ℕ) (hS : Subsingleton (K.SimplicialHomology S (q + 1))) :
    Subsingleton (K.SimplicialHomology R (q + 1)) := by
  let φ : ∀ n : ℕ, TauCeti.OrderedSimplicialChain K R n ≃+
      TauCeti.OrderedSimplicialChain K S n := fun _ ↦
    Finsupp.mapRange.addEquiv e.toAddEquiv
  have hbdry : ∀ (n : ℕ) (z : TauCeti.OrderedSimplicialChain K R (n + 1)),
      φ n (TauCeti.OrderedSimplicialChain.boundary R n z) =
        TauCeti.OrderedSimplicialChain.boundary S n (φ (n + 1) z) := by
    intro n z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single c a =>
      have hsingle : ∀ (m : ℕ) (d : K.RealizationCell m) (r : R),
          φ m (Finsupp.single d r) = Finsupp.single d (e r) := fun _ _ _ ↦ by
        simp [φ]
      rw [hsingle (n + 1) c a, TauCeti.OrderedSimplicialChain.boundary_single,
        TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.smul_single, Finsupp.smul_single, hsingle]
      simp
  rw [subsingleton_simplicialHomology_iff] at hS ⊢
  refine le_antisymm (fun z hz ↦ ?_) (K.boundary_le_ker_orderedOutBoundary R (q + 1))
  have hz0 : TauCeti.OrderedSimplicialChain.boundary R q z = 0 := hz
  have hzS : φ (q + 1) z ∈ LinearMap.ker (K.orderedOutBoundary S (q + 1)) := by
    change TauCeti.OrderedSimplicialChain.boundary S q (φ (q + 1) z) = 0
    rw [← hbdry q z, hz0, map_zero]
  rw [hS] at hzS
  obtain ⟨w, hw⟩ := hzS
  refine ⟨(φ (q + 2)).symm w, (φ (q + 1)).injective ?_⟩
  rw [hbdry (q + 1), (φ (q + 2)).apply_symm_apply, hw]

private theorem subsingleton_simplicialHomology_of_orderIso {ι : Type u} {κ : Type*}
    [LinearOrder ι] [LinearOrder κ] (K : AbstractSimplicialComplex ι)
    [ContractibleSpace K.Realization] (e : ι ≃o κ) (S : Type*) [Ring S] (q : ℕ)
    (hsame : ∀ (L : AbstractSimplicialComplex κ) [ContractibleSpace L.Realization],
      Subsingleton (L.SimplicialHomology S (q + 1))) :
    Subsingleton (K.SimplicialHomology S (q + 1)) := by
  let L : AbstractSimplicialComplex κ :=
    { toPreAbstractSimplicialComplex := K.toPreAbstractSimplicialComplex.map e
      singleton_mem := fun w ↦ PreAbstractSimplicialComplex.mem_map_iff.mpr
        ⟨{e.symm w}, K.singleton_mem (e.symm w), by simp⟩ }
  let f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex :=
    ⟨e, fun s hs ↦ PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨s, hs, rfl⟩⟩
  let g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    ⟨e.symm, fun t ht ↦ by
      obtain ⟨s, hs, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp ht
      simpa [Finset.image_image, Function.comp_def] using hs⟩
  have hgf : g.comp f = PreAbstractSimplicialComplex.SimplicialMap.id
      K.toPreAbstractSimplicialComplex :=
    DFunLike.ext _ _ fun x ↦ by simp [f, g]
  have hfg : f.comp g = PreAbstractSimplicialComplex.SimplicialMap.id
      L.toPreAbstractSimplicialComplex :=
    DFunLike.ext _ _ fun x ↦ by simp [f, g]
  have _ : ContractibleSpace L.Realization :=
    (PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph f g hgf hfg)
      |>.symm.toHomotopyEquiv.contractibleSpace
  have hL : Subsingleton (L.SimplicialHomology S (q + 1)) := hsame L
  let cellEquiv : ∀ n : ℕ, K.RealizationCell n ≃ L.RealizationCell n := fun n ↦
    { toFun := fun c ↦ c.map f (e.strictMono.strictMonoOn _).injOn
      invFun := fun d ↦ d.map g (e.symm.strictMono.strictMonoOn _).injOn
      left_inv := fun c ↦ RealizationCell.ext <| by
        simp [Finset.image_image, Function.comp_def, f, g]
      right_inv := fun d ↦ RealizationCell.ext <| by
        simp [Finset.image_image, Function.comp_def, f, g] }
  have hface : ∀ (n : ℕ) (c : K.RealizationCell (n + 1)) (j : Fin (n + 2)),
      (cellEquiv (n + 1) c).face j = cellEquiv n (c.face j) := fun _ c j ↦
    (c.face_map f (e.strictMono.strictMonoOn _) j).symm
  let chainEquiv : ∀ n : ℕ, TauCeti.OrderedSimplicialChain K S n ≃+
      TauCeti.OrderedSimplicialChain L S n := fun n ↦
    Finsupp.domCongr (cellEquiv n)
  have hbdry : ∀ (n : ℕ) (z : TauCeti.OrderedSimplicialChain K S (n + 1)),
      chainEquiv n (TauCeti.OrderedSimplicialChain.boundary S n z) =
        TauCeti.OrderedSimplicialChain.boundary S n (chainEquiv (n + 1) z) := by
    intro n z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single c a =>
      have hsingle : ∀ (m : ℕ) (d : K.RealizationCell m) (r : S),
          chainEquiv m (Finsupp.single d r) = Finsupp.single (cellEquiv m d) r := fun _ _ _ ↦ by
        simp [chainEquiv]
      rw [hsingle (n + 1) c a, TauCeti.OrderedSimplicialChain.boundary_single,
        TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finsupp.smul_single, Finsupp.smul_single, hsingle, hface]
  rw [subsingleton_simplicialHomology_iff] at hL ⊢
  refine le_antisymm (fun z hz ↦ ?_) (K.boundary_le_ker_orderedOutBoundary S (q + 1))
  have hz0 : TauCeti.OrderedSimplicialChain.boundary S q z = 0 := hz
  have hzL : chainEquiv (q + 1) z ∈ LinearMap.ker (L.orderedOutBoundary S (q + 1)) := by
    change TauCeti.OrderedSimplicialChain.boundary S q (chainEquiv (q + 1) z) = 0
    rw [← hbdry q z, hz0, map_zero]
  rw [hL] at hzL
  obtain ⟨w, hw⟩ := hzL
  refine ⟨(chainEquiv (q + 2)).symm w, (chainEquiv (q + 1)).injective ?_⟩
  rw [hbdry (q + 1), (chainEquiv (q + 2)).apply_symm_apply, hw]

/-- On any simplicial $m$-ball, positive-degree simplicial homology vanishes over any ring $R$. -/
theorem IsSimplicialBall.subsingleton_simplicialHomology {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hball : IsSimplicialBall K m)
    (R : Type v) [Ring R] (q : ℕ) :
    Subsingleton (K.SimplicialHomology R (q + 1)) := by
  have _ : ContractibleSpace K.Realization := hball.contractibleSpace_realization
  refine subsingleton_simplicialHomology_of_ringEquiv K ULift.ringEquiv.symm q ?_
  let _ : LinearOrder (ULift.{v} ι) := LinearOrder.lift' ULift.down ULift.down_injective
  let eOrder : ι ≃o ULift.{v} ι :=
    { toEquiv := Equiv.ulift.symm
      map_rel_iff' := Iff.rfl }
  exact subsingleton_simplicialHomology_of_orderIso K eOrder (ULift.{u} R) q
    fun L _ ↦ subsingleton_simplicialHomology_same_univ L (ULift.{u} R) q

/-- On any simplicial $m$-ball, positive-degree simplicial cohomology vanishes over any field
$F$. -/
theorem IsSimplicialBall.subsingleton_simplicialCohomology {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hball : IsSimplicialBall K m)
    (F : Type v) [Field F] (q : ℕ) :
    Subsingleton (SimplicialCohomology K F (q + 1)) :=
  (subsingleton_simplicialCohomology_iff_simplicialHomology K F (q + 1)).mpr
    (hball.subsingleton_simplicialHomology F q)

end BallAcyclicity

end Papers.arxiv_1209_5091
