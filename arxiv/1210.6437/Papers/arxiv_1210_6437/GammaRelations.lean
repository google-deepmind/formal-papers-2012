/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.PivotalRotation
public import Papers.arxiv_1210_6437.RepSLn
public import Papers.arxiv_1210_6437.Spider
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The functor $\Gamma_n$ on strands and generators

Constructs the generating data `gammaData` for the functor
$\Gamma_n : \mathcal{FS}p(\mathrm{SL}_n) \to \mathcal{R}ep(\mathrm{SL}_n)$ (`arXiv:1210.6437v4`,
§3.2) and computes it on basis vectors.

- Basis vectors `fundVec`, `fundDualVec` of $\bigwedge_q^k \mathbb{C}_q^n$ and its dual, and the
  generating morphisms on them (`qExtMerge_fundVec`, `qExtSplit_fundVec`, `qExtTagUp_fundVec`).
- `gammaMapIso`, `gammaUnitIso`, `gammaTensorIso`: the identifications of the image of an
  isomorphism, of the unit and of a tensor product. A morphism $\Gamma_n(f)$ is described as a
  conjugate `eX.hom ≫ f' ≫ eY.inv`, and such descriptions pass through tensor products, whiskers
  and unitors (`gammaFree_map_tensorHom_hom`, `gammaFree_map_whiskerLeft_hom`, ...).
- `strandIso`: for $k \le n$, the image of the strand $k^+$ is $\bigwedge_q^k \mathbb{C}_q^n$,
  including the labels $0$ and $n$ where the strand is the unit object.
- `gammaFree_map_mergeGen`, `gammaFree_map_splitGen`, `gammaFree_map_tagUpLGen`,
  `gammaFree_map_tagDownLGen`: the images of the generating vertices and tags.
- `pivotalIsoApp_hom_comp_qExtTagUp_mate`: the transposition identity for the duality map.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

section GammaSetup

variable {K : Type u} [Field K] {q : K}

/-! ### Basis and pairing helpers on `fundObj K q n k` -/

/-- The identification of `fundObj K q n k` with $\Lambda_q^k(K^n)$ is $K$-linear. -/
theorem fundObjEquiv_smul {n k : ℕ} (c : K) (v : fundObj K q n k) :
    fundObjEquiv q n k (c • v) = c • fundObjEquiv q n k v :=
  (fundObjEquiv q n k).toLinearMap.map_smul_of_tower c v

/-- The identification of `fundObj K q n k ⊗ fundObj K q n l` with
$\Lambda_q^k(K^n) \otimes \Lambda_q^l(K^n)$ is $K$-linear. -/
theorem fundObjTensorEquiv_smul {n k l : ℕ} (c : K)
    (v : ↑(fundObj K q n k ⊗ fundObj K q n l)) :
    fundObjTensorEquiv q n k l (c • v) = c • fundObjTensorEquiv q n k l v :=
  (fundObjTensorEquiv q n k l).toLinearMap.map_smul_of_tower c v

/-- The identification of `fundObj K q n k ⊗ fundObj K q n l` with
$\Lambda_q^k(K^n) \otimes \Lambda_q^l(K^n)$ acts factorwise on pure tensors. -/
theorem fundObjTensorEquiv_fundVec_tmul {n k l : ℕ} (S T : Finset (Fin n)) :
    fundObjTensorEquiv q n k l (FiniteHopfModuleCat.tmul (fundVec S) (fundVec T)) =
      BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T) := by
  rw [FiniteHopfModuleCat.tmul_def, fundObjTensorEquiv_tmul, fundObjEquiv_fundVec,
    fundObjEquiv_fundVec]

/-- The basis $(x_S)_S$ of $\bigwedge_q^k \mathbb{C}_q^n$, indexed by the $k$-element subsets of
$\{1, \dots, n\}$. -/
def fundBasis (q : K) (n k : ℕ) :
    Module.Basis (powersetCard k (univ : Finset (Fin n))) K ↑(fundObj K q n k) :=
  .ofRepr (((fundObjEquiv q n k).restrictScalars K).trans (QExtMod.basis K q n k).repr)

/-- The vectors of the basis `fundBasis` are the vectors $x_S$. -/
@[simp]
theorem fundBasis_apply {n k : ℕ} (S : powersetCard k (univ : Finset (Fin n))) :
    fundBasis q n k S = fundVec S.val :=
  Module.Basis.apply_eq_iff.mpr <|
    (congrArg (QExtMod.basis K q n k).repr
      ((fundObjEquiv_fundVec S.val).trans (QExtMod.basis_apply S).symm)).trans
      (Module.Basis.repr_self _ S)

/-- The functional $x_S^* \in (\bigwedge_q^k \mathbb{C}_q^n)^*$ inside `(fundObj K q n k)ᘁ`, for
every subset $S$ of $\{1, \dots, n\}$: the coordinate of $x_S$ if $|S| = k$, and zero
otherwise. -/
def fundDualVec {n k : ℕ} (S : Finset (Fin n)) :
    ↑((fundObj K q n k)ᘁ : FiniteHopfModuleCat K (UqSl K q n)) :=
  (FiniteHopfModuleCat.rightDualEquiv (fundObj K q n k)).symm <|
    QExtMod.lift (Pi.single S (1 : K)) ∘ₗ ((fundObjEquiv q n k).restrictScalars K).toLinearMap

/-- The pairing of the functionals $x_S^*$ with the vectors $x_T$ of
$\bigwedge_q^k \mathbb{C}_q^n$ is $1$ if $S = T$ has $k$ elements, and $0$ otherwise. -/
theorem rightDualEquiv_fundDualVec_fundVec {n k : ℕ} (S T : Finset (Fin n)) :
    FiniteHopfModuleCat.rightDualEquiv (fundObj K q n k) (fundDualVec S) (fundVec T) =
      if T = S ∧ T.card = k then 1 else 0 := by
  rw [fundDualVec, LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.restrictScalars_apply, fundObjEquiv_fundVec, QExtMod.lift_basisVec]
  by_cases hT : T.card = k
  · simp [hT, Pi.single_apply]
  · simp [hT]

/-- The dual basis: $x_S^*(x_T) = \delta_{S,T}$ for $|S| = k$. -/
theorem rightDualEquiv_fundDualVec_apply {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k)
    (T : Finset (Fin n)) :
    FiniteHopfModuleCat.rightDualEquiv (fundObj K q n k) (fundDualVec S) (fundVec T) =
      if T = S then 1 else 0 := by
  rw [rightDualEquiv_fundDualVec_fundVec]
  refine if_congr ⟨And.left, fun h ↦ ⟨h, h ▸ hS⟩⟩ rfl rfl

/-- Functionals on $\Lambda_q^k(K^n)$ are equal if they agree on the basis vectors $x_T$. -/
theorem fundObj_to_dual_eq {n k : ℕ}
    {φ ψ : ↑((fundObj K q n k)ᘁ : FiniteHopfModuleCat K (UqSl K q n))}
    (h : ∀ T : Finset (Fin n), T.card = k →
      FiniteHopfModuleCat.rightDualEquiv (fundObj K q n k) φ (fundVec T) =
      FiniteHopfModuleCat.rightDualEquiv (fundObj K q n k) ψ (fundVec T)) :
    φ = ψ :=
  FiniteHopfModuleCat.rightDual_ext_basis (fundBasis q n k) fun T ↦ by
    simpa using h T.val (mem_powersetCard_univ.mp T.property)

/-- The functional $x_S^*$ vanishes for $|S| \ne k$. -/
theorem fundDualVec_of_card_ne {n k : ℕ} {S : Finset (Fin n)} (h : S.card ≠ k) :
    (fundDualVec S : ↑((fundObj K q n k)ᘁ : FiniteHopfModuleCat K (UqSl K q n))) = 0 :=
  fundObj_to_dual_eq fun T hT ↦ by
    rw [rightDualEquiv_fundDualVec_fundVec, map_zero, LinearMap.zero_apply]
    exact ite_eq_right fun hTS : T = S ∧ T.card = k ↦ h (hTS.left ▸ hT)

/-- The functionals `fundDualVec` form the dual basis of `fundBasis`. -/
@[simp]
theorem rightDualBasis_fundBasis_apply {n k : ℕ} (S : powersetCard k (univ : Finset (Fin n))) :
    FiniteHopfModuleCat.rightDualBasis (fundBasis q n k) S = fundDualVec S.val :=
  fundObj_to_dual_eq fun T hT ↦ by
    rw [rightDualEquiv_fundDualVec_apply (mem_powersetCard_univ.mp S.property),
      ← fundBasis_apply ⟨T, mem_powersetCard_univ.mpr hT⟩,
      FiniteHopfModuleCat.rightDualEquiv_rightDualBasis_apply]
    simp only [Subtype.ext_iff]

/-- Every vector of $\Lambda_q^k(K^n)$ is $\sum_{|S| = k} x_S^*(v)\, x_S$. -/
theorem fundObj_basis_decomp {n k : ℕ} (v : fundObj K q n k) :
    v = ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
      (FiniteHopfModuleCat.rightDualEquiv (fundObj K q n k)
        (fundDualVec (q := q) S) v) • fundVec (q := q) S := by
  conv_lhs => rw [← (fundBasis q n k).sum_repr v]
  rw [← Finset.sum_coe_sort (powersetCard k univ)]
  simp only [← rightDualBasis_fundBasis_apply, FiniteHopfModuleCat.rightDualEquiv_rightDualBasis,
    Module.Basis.coord_apply, fundBasis_apply]

/-- Morphisms out of $\Lambda_q^k(K^n)$ are equal if they agree on the basis vectors $x_S$. -/
theorem fundObj_ext {n k : ℕ} {W : FiniteHopfModuleCat K (UqSl K q n)}
    {f g : fundObj K q n k ⟶ W}
    (h : ∀ S : Finset (Fin n), S.card = k →
      f.hom.hom (fundVec (q := q) S) = g.hom.hom (fundVec S)) :
    f = g :=
  FiniteHopfModuleCat.hom_ext_basis (fundBasis q n k) fun S ↦ by
    simpa using h S.val (mem_powersetCard_univ.mp S.property)

/-- Morphisms out of $\Lambda_q^k(K^n) \otimes \Lambda_q^l(K^n)$ are equal if they agree on the
basis vectors $x_S \otimes x_T$. -/
theorem fundObj_tensor_ext {n k l : ℕ}
    {W : FiniteHopfModuleCat K (UqSl K q n)}
    {f g : fundObj K q n k ⊗ fundObj K q n l ⟶ W}
    (h : ∀ S T : Finset (Fin n), S.card = k → T.card = l →
      f.hom.hom (FiniteHopfModuleCat.tmul (fundVec (q := q) S) (fundVec T)) =
      g.hom.hom (FiniteHopfModuleCat.tmul (fundVec (q := q) S) (fundVec T))) :
    f = g :=
  FiniteHopfModuleCat.tmul_hom_ext_basis (fundBasis q n k) (fundBasis q n l) fun S T ↦ by
    simpa using h S.val T.val (mem_powersetCard_univ.mp S.property)
      (mem_powersetCard_univ.mp T.property)

/-- Morphisms out of $(\Lambda_q^k(K^n) \otimes \Lambda_q^l(K^n)) \otimes \Lambda_q^m(K^n)$ are
equal if they agree on the basis vectors $(x_S \otimes x_T) \otimes x_U$. -/
theorem fundObj_tensor_tensor_ext {n k l m : ℕ}
    {W : FiniteHopfModuleCat K (UqSl K q n)}
    {f g : (fundObj K q n k ⊗ fundObj K q n l) ⊗ fundObj K q n m ⟶ W}
    (h : ∀ S T U : Finset (Fin n), S.card = k → T.card = l → U.card = m →
      f.hom.hom (FiniteHopfModuleCat.tmul
        (FiniteHopfModuleCat.tmul (fundVec (q := q) S) (fundVec T)) (fundVec U)) =
      g.hom.hom (FiniteHopfModuleCat.tmul
        (FiniteHopfModuleCat.tmul (fundVec (q := q) S) (fundVec T)) (fundVec U))) :
    f = g :=
  FiniteHopfModuleCat.tmul_tmul_hom_ext_basis (fundBasis q n k) (fundBasis q n l)
    (fundBasis q n m) fun S T U ↦ by
      simpa using h S.val T.val U.val (mem_powersetCard_univ.mp S.property)
        (mem_powersetCard_univ.mp T.property) (mem_powersetCard_univ.mp U.property)

/-- Morphisms out of $\Lambda_q^k(K^n) \otimes \Lambda_q^l(K^n)^*$ are equal if they agree on
the basis vectors $x_S \otimes x_T^*$. -/
theorem fundObj_tensor_dual_ext {n k l : ℕ}
    {W : FiniteHopfModuleCat K (UqSl K q n)}
    {f g : fundObj K q n k ⊗ (fundObj K q n l)ᘁ ⟶ W}
    (h : ∀ S T : Finset (Fin n), S.card = k → T.card = l →
      f.hom.hom (FiniteHopfModuleCat.tmul (fundVec (q := q) S) (fundDualVec T)) =
      g.hom.hom (FiniteHopfModuleCat.tmul (fundVec (q := q) S) (fundDualVec T))) :
    f = g :=
  FiniteHopfModuleCat.tmul_hom_ext_basis (fundBasis q n k)
    (FiniteHopfModuleCat.rightDualBasis (fundBasis q n l)) fun S T ↦ by
      simpa using h S.val T.val (mem_powersetCard_univ.mp S.property)
        (mem_powersetCard_univ.mp T.property)

/-- Morphisms out of $\Lambda_q^k(K^n)^* \otimes \Lambda_q^l(K^n)$ are equal if they agree on
the basis vectors $x_S^* \otimes x_T$. -/
theorem fundObj_dual_tensor_ext {n k l : ℕ}
    {W : FiniteHopfModuleCat K (UqSl K q n)}
    {f g : (fundObj K q n k)ᘁ ⊗ fundObj K q n l ⟶ W}
    (h : ∀ S T : Finset (Fin n), S.card = k → T.card = l →
      f.hom.hom (FiniteHopfModuleCat.tmul (fundDualVec S) (fundVec (q := q) T)) =
      g.hom.hom (FiniteHopfModuleCat.tmul (fundDualVec S) (fundVec (q := q) T))) :
    f = g :=
  FiniteHopfModuleCat.tmul_hom_ext_basis (FiniteHopfModuleCat.rightDualBasis (fundBasis q n k))
    (fundBasis q n l) fun S T ↦ by
      simpa using h S.val T.val (mem_powersetCard_univ.mp S.property)
        (mem_powersetCard_univ.mp T.property)

/-- The inverse pivotal element $K_{2\rho}^{-1}$ acts on $x_S \in \Lambda_q^k(K^n)$ by the scalar
$q^{k(n - k) - 2\ell(S, S^c)}$. -/
theorem fundObj_pivotal_inv_smul (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (S : Finset (Fin n)) :
    (((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ) : UqSl K q n) • (fundVec S : fundObj K q n k) =
      q ^ ((k : ℤ) * ((n : ℤ) - k) - 2 * (invCount S (univ \ S) : ℤ)) • fundVec S := by
  apply (fundObjEquiv q n k).injective
  rw [map_smul, fundObjEquiv_smul, fundObjEquiv_fundVec,
    QExtMod.pivotalUnit_inv_smul_basisVec hq]

/-- The pivotal element $K_{2\rho}$ acts on $x_S \in \Lambda_q^k(K^n)$ by the scalar
$q^{2\ell(S, S^c) - k(n - k)}$. -/
theorem fundObj_pivotal_smul (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (S : Finset (Fin n)) :
    ((pivotalUnit q n : (UqSl K q n)ˣ) : UqSl K q n) • (fundVec S : fundObj K q n k) =
      q ^ (2 * (invCount S (univ \ S) : ℤ) - (k : ℤ) * ((n : ℤ) - k)) • fundVec S := by
  apply (fundObjEquiv q n k).injective
  rw [map_smul, fundObjEquiv_smul, fundObjEquiv_fundVec,
    QExtMod.pivotalUnit_smul_basisVec hq]

/-- The multiplication $M : \bigwedge_q^k \otimes \bigwedge_q^l \to \bigwedge_q^m$ on the vectors
$x_S$: $x_S \otimes x_T \mapsto (-q)^{\ell(S, T)} x_{S \cup T}$ for disjoint $S$, $T$, and zero
otherwise (`arXiv:1210.6437v4`, §3.1), for $k + l = m$ and $|S| = k$ or $|T| = l$. -/
theorem qExtMerge_fundVec {n k l m : ℕ} (h : k + l = m) {S T : Finset (Fin n)}
    (hST : S.card = k ∨ T.card = l) :
    (qExtMerge q n k l m).hom.hom
        (FiniteHopfModuleCat.tmul (fundVec (q := q) S) (fundVec T)) =
      if Disjoint S T then ((-q) ^ invCount S T) • fundVec (S ∪ T) else 0 := by
  apply (fundObjEquiv q n m).injective
  rw [← (fundObjTensorEquiv q n k l).symm_apply_apply (FiniteHopfModuleCat.tmul _ _),
    fundObjTensorEquiv_fundVec_tmul, qExtMerge_tmul_basis h hST]
  split_ifs with hd
  · rw [fundObjEquiv_smul, fundObjEquiv_fundVec]
  · simp

/-- The comultiplication $M' : \bigwedge_q^m \to \bigwedge_q^k \otimes \bigwedge_q^l$ on the
vectors $x_S$, for $k + l = m$: $x_S \mapsto (-1)^{kl} \sum_{T \subseteq S,\, |T| = k}
(-q)^{-\ell(S \setminus T, T)} x_T \otimes x_{S \setminus T}$ (`arXiv:1210.6437v4`, §3.1). -/
theorem qExtSplit_fundVec {n k l m : ℕ} (h : k + l = m) (S : Finset (Fin n)) :
    (qExtSplit q n m k l).hom.hom (fundVec (q := q) S) =
      ((-1 : K) ^ (k * l)) •
        ∑ T ∈ powersetCard k S,
          ((-q) ^ (-(invCount (S \ T) T : ℤ))) •
            FiniteHopfModuleCat.tmul (fundVec (q := q) T) (fundVec (q := q) (S \ T)) := by
  apply (fundObjTensorEquiv q n k l).injective
  rw [fundVec_eq_symm_basisVec, qExtSplit_basis h S]
  simp only [fundObjTensorEquiv_smul, map_sum, fundObjTensorEquiv_fundVec_tmul]

/-- The comultiplication $M' : \bigwedge_q^m \to \bigwedge_q^1 \otimes \bigwedge_q^l$ splitting
off one strand on the left:
$x_S \mapsto (-1)^l \sum_{r \in S} (-q)^{-\ell(S \setminus r, r)} x_r \otimes x_{S \setminus r}$. -/
theorem qExtSplit_one_left_fundVec {n l m : ℕ} (h : 1 + l = m) (S : Finset (Fin n)) :
    (qExtSplit q n m 1 l).hom.hom (fundVec (q := q) S) =
      (-1 : K) ^ l • ∑ r ∈ S, (-q) ^ (-(invCount (S.erase r) {r} : ℤ)) •
        FiniteHopfModuleCat.tmul (fundVec (q := q) {r}) (fundVec (q := q) (S.erase r)) := by
  rw [qExtSplit_fundVec h, one_mul, powersetCard_one, sum_map]
  simp only [Function.Embedding.coeFn_mk, sdiff_singleton_eq_erase]

/-- The comultiplication $M' : \bigwedge_q^m \to \bigwedge_q^k \otimes \bigwedge_q^1$ splitting
off one strand on the right:
$x_S \mapsto (-1)^k \sum_{r \in S} (-q)^{-\ell(r, S \setminus r)} x_{S \setminus r} \otimes x_r$. -/
theorem qExtSplit_one_right_fundVec {n k m : ℕ} (h : k + 1 = m) (S : Finset (Fin n)) :
    (qExtSplit q n m k 1).hom.hom (fundVec (q := q) S) =
      (-1 : K) ^ k • ∑ r ∈ S, (-q) ^ (-(invCount {r} (S.erase r) : ℤ)) •
        FiniteHopfModuleCat.tmul (fundVec (q := q) (S.erase r)) (fundVec (q := q) {r}) := by
  by_cases hS : S.card = m
  · rw [qExtSplit_fundVec h, mul_one]
    congr 1
    symm
    refine Finset.sum_nbij (S.erase ·) (fun r hr ↦ mem_powersetCard.mpr
      ⟨erase_subset _ _, by rw [card_erase_of_mem hr, hS]; omega⟩)
      (fun r₁ hr₁ r₂ _ hEq ↦ (erase_inj S hr₁).mp hEq) ?_ ?_
    · intro A hA
      obtain ⟨hAS, hAk⟩ := mem_powersetCard.mp hA
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp
        (show (S \ A).card = 1 by rw [card_sdiff_of_subset hAS, hS, hAk]; omega)
      refine ⟨r, (mem_sdiff.mp (hr ▸ mem_singleton_self r)).left, ?_⟩
      exact (sdiff_singleton_eq_erase r S).symm.trans
        ((congrArg (S \ ·) hr.symm).trans (Finset.sdiff_sdiff_eq_self hAS))
    · intro r hr
      simp only [sdiff_erase_self hr]
  · rw [fundVec_of_card_ne hS, map_zero, sum_eq_zero, smul_zero]
    intro r hr
    have hne : (S.erase r).card ≠ k := by
      have := card_pos.mpr ⟨r, hr⟩
      rw [card_erase_of_mem hr]; omega
    rw [fundVec_of_card_ne hne, FiniteHopfModuleCat.zero_tmul, smul_zero]

/-- The duality map $D : \bigwedge_q^k \to (\bigwedge_q^l)^*$ on basis vectors, for $k + l = n$,
$|S| = k$ and $|T| = l$: $D(x_S)(x_T) = (-q)^{\ell(S, T)}$ for disjoint $S$, $T$, and zero
otherwise (`arXiv:1210.6437v4`, §3.1). -/
theorem qExtTagUp_fundVec (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (h : k + l = n)
    {S T : Finset (Fin n)} (hS : S.card = k) (hT : T.card = l) :
    FiniteHopfModuleCat.rightDualEquiv (fundObj K q n l)
        ((qExtTagUp q n k l).hom.hom (fundVec (q := q) S)) (fundVec T) =
      if Disjoint S T then (-q) ^ invCount S T else 0 := by
  have hST := qExtTagUp_basis hq h hS hT
  rw [fundObjDualEquiv_apply] at hST
  rw [FiniteHopfModuleCat.rightDualEquiv_apply, fundVec_eq_symm_basisVec,
    fundVec_eq_symm_basisVec]
  exact hST

/-- The inverse of the duality isomorphism $D_k$ on the dual basis, for $k + l = n$:
$x_T^* \mapsto (-q)^{-\ell(T^c, T)} x_{T^c}$. -/
theorem qExtTagIso_inv_fundDualVec (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (h : k + l = n)
    (T : Finset (Fin n)) :
    (qExtTagIso hq n k l h).inv.hom.hom (fundDualVec (q := q) T) =
      ((-q) ^ (-(invCount (univ \ T) T : ℤ))) • fundVec (q := q) (univ \ T) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq0
  have hc : (univ \ T).card = n - T.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hTn : T.card ≤ n := (card_le_univ T).trans_eq (Fintype.card_fin n)
  by_cases hT : T.card = l
  swap
  · have hne : (univ \ T).card ≠ k := by omega
    rw [fundDualVec_of_card_ne hT, map_zero, fundVec_of_card_ne hne, smul_zero]
  have hS₀ : (univ \ T).card = k := by omega
  have hD : (qExtTagUp q n k l).hom.hom (fundVec (q := q) (univ \ T)) =
      ((-q) ^ invCount (univ \ T) T) • fundDualVec (q := q) T := by
    refine fundObj_to_dual_eq fun U hU ↦ ?_
    rw [qExtTagUp_fundVec hq h hS₀ hU, map_smul, LinearMap.smul_apply, smul_eq_mul,
      rightDualEquiv_fundDualVec_apply hT]
    have hdisj : Disjoint (univ \ T) U ↔ U = T := by
      refine ⟨fun hd ↦ ?_, fun hUT ↦ hUT ▸ disjoint_sdiff_self_left⟩
      refine eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hU, hT])
      by_contra hxT
      exact Finset.disjoint_left.mp hd (mem_sdiff.mpr ⟨mem_univ x, hxT⟩) hx
    by_cases hUT : U = T
    · subst hUT; simp [hdisj.mpr rfl]
    · simp [hUT, mt hdisj.mp hUT]
  have hinv_D : (qExtTagIso hq n k l h).inv.hom.hom
      ((qExtTagUp q n k l).hom.hom (fundVec (q := q) (univ \ T))) =
        fundVec (q := q) (univ \ T) := by
    have hcomp : qExtTagUp q n k l ≫ (qExtTagIso hq n k l h).inv = 𝟙 _ := by
      rw [qExtTagUp_eq hq h]; exact (qExtTagIso hq n k l h).hom_inv_id
    have h1 := congrArg
      (fun f : fundObj K q n k ⟶ fundObj K q n k ↦ f.hom.hom (fundVec (univ \ T))) hcomp
    rw [FiniteHopfModuleCat.hom_hom_comp, LinearMap.comp_apply,
      FiniteHopfModuleCat.id_hom_hom_apply] at h1
    exact h1
  rw [hD, FiniteHopfModuleCat.hom_hom_smul] at hinv_D
  have hsc := congrArg (((-q) ^ (-(invCount (univ \ T) T : ℤ))) • ·) hinv_D
  rw [smul_smul, ← zpow_natCast, ← zpow_add₀ hnq, neg_add_cancel, zpow_zero, one_smul] at hsc
  exact hsc

/-- The coevaluation of $\Lambda_q^k(K^n)$ is $1 \mapsto \sum_{|S| = k} x_S \otimes x_S^*$. -/
theorem coeval_fundObj_apply (n k : ℕ) :
    (η_ (fundObj K q n k) (fundObj K q n k)ᘁ).hom.hom
        ((FiniteHopfModuleCat.unitEquiv K (UqSl K q n)).symm 1) =
      ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
        FiniteHopfModuleCat.tmul (fundVec (q := q) S) (fundDualVec S) := by
  rw [← Finset.sum_coe_sort (powersetCard k univ)]
  simpa using FiniteHopfModuleCat.coevaluation_apply (fundBasis q n k)

/-- The right cap $M \otimes M^* \to K$ of a $U_q(\mathfrak{sl}_n)$-module is
$m \otimes \varphi \mapsto \varphi(K_{2\rho} m)$. -/
theorem rightCap_hom_hom_tmul {n : ℕ} {M : FiniteHopfModuleCat K (UqSl K q n)} (m : M)
    (φ : ↑(Mᘁ : FiniteHopfModuleCat K (UqSl K q n))) :
    (rightCap M).hom.hom (FiniteHopfModuleCat.tmul m φ) =
      (FiniteHopfModuleCat.unitEquiv K (UqSl K q n)).symm
        (FiniteHopfModuleCat.rightDualEquiv M φ ((pivotalUnit q n : UqSl K q n) • m)) := by
  rw [rightCap, pivotalExactPairing_evaluation, uqSl_pivotalIsoApp]
  exact FiniteHopfModuleCat.unitEvalIso_hom_whiskerRight_comp_evaluation_apply _ _ m φ

/-- The left cup $K \to M^* \otimes M$ of a $U_q(\mathfrak{sl}_n)$-module is
$1 \mapsto \sum_i b_i^* \otimes K_{2\rho}^{-1} b_i$ for any basis $b$ of $M$. -/
theorem leftCup_hom_hom_apply {n : ℕ} {M : FiniteHopfModuleCat K (UqSl K q n)} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K M) :
    (leftCup M).hom.hom ((FiniteHopfModuleCat.unitEquiv K (UqSl K q n)).symm 1) =
      ∑ i, FiniteHopfModuleCat.tmul (FiniteHopfModuleCat.rightDualBasis b i)
        ((((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ) : UqSl K q n) • b i) := by
  rw [leftCup, pivotalExactPairing_coevaluation, uqSl_pivotalIsoApp]
  exact FiniteHopfModuleCat.coevaluation_comp_whiskerLeft_unitEvalIso_inv_apply _ _ b

/-- The right cap of $\Lambda_q^k(K^n)$ on basis vectors, for $|T| = k$:
$x_S \otimes x_T^* \mapsto \delta_{S,T}\, q^{2\ell(S, S^c) - k(n - k)}$. -/
theorem rightCap_fundVec_fundDualVec (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (S : Finset (Fin n))
    {T : Finset (Fin n)} (hT : T.card = k) :
    (rightCap (fundObj K q n k)).hom.hom
        (FiniteHopfModuleCat.tmul (fundVec S) (fundDualVec T)) =
      (FiniteHopfModuleCat.unitEquiv K (UqSl K q n)).symm
        (if S = T then q ^ (2 * (invCount S (univ \ S) : ℤ) - (k : ℤ) * ((n : ℤ) - k))
          else 0) := by
  rw [rightCap_hom_hom_tmul, fundObj_pivotal_smul hq, map_smul, smul_eq_mul,
    rightDualEquiv_fundDualVec_apply hT, mul_ite, mul_one, mul_zero]

/-- The left cup $K \to (\Lambda_q^k(K^n))^* \otimes \Lambda_q^k(K^n)$ is
$1 \mapsto \sum_{|S| = k} q^{k(n - k) - 2\ell(S, S^c)} x_S^* \otimes x_S$. -/
theorem leftCup_fundObj_apply (hq : q - q⁻¹ ≠ 0) (n k : ℕ) :
    (leftCup (fundObj K q n k)).hom.hom ((FiniteHopfModuleCat.unitEquiv K (UqSl K q n)).symm 1) =
      ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
        q ^ ((k : ℤ) * ((n : ℤ) - k) - 2 * (invCount S (univ \ S) : ℤ)) •
          FiniteHopfModuleCat.tmul (fundDualVec (q := q) S) (fundVec S) := by
  rw [leftCup_hom_hom_apply (fundBasis q n k), ← Finset.sum_coe_sort (powersetCard k univ)]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [fundBasis_apply, fundObj_pivotal_inv_smul hq, FiniteHopfModuleCat.tmul_smul,
    rightDualBasis_fundBasis_apply]

/-! ### Signs of the multiplication and the comultiplication -/

/-- For disjoint $X$, $Y$ the signed powers of $-q$ of the multiplication and the
comultiplication combine to $q^{\ell(X, Y) - \ell(Y, X)}$. -/
theorem neg_pow_invCount_mul_zpow_swap {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    {n a b : ℕ} {X Y : Finset (Fin n)}
    (hX : X.card = a) (hY : Y.card = b) (hd : Disjoint X Y) :
    (-q) ^ invCount X Y * ((-1 : K) ^ (a * b) * (-q) ^ (-(invCount Y X : ℤ))) =
      q ^ ((invCount X Y : ℤ) - invCount Y X) := by
  have hsw : (invCount X Y : ℤ) + invCount Y X = ((a * b : ℕ) : ℤ) := by
    rw [← hX, ← hY]; exact_mod_cast invCount_add_swap hd
  have hneg : (-1 : K) ^ (invCount X Y : ℤ) * (-1) ^ ((a * b : ℕ) : ℤ) *
      (-1) ^ (-(invCount Y X : ℤ)) = 1 := by
    rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
      show (invCount X Y : ℤ) + ((a * b : ℕ) : ℤ) + -(invCount Y X : ℤ) =
        2 * (invCount X Y : ℤ) by omega,
      zpow_mul, zpow_ofNat, neg_one_sq, one_zpow]
  rw [neg_eq_neg_one_mul q, mul_pow, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
    sub_eq_add_neg, zpow_add₀ hq0]
  linear_combination (q ^ (invCount X Y : ℤ) * q ^ (-(invCount Y X : ℤ))) * hneg

/-! ### Contracting the comultiplication against a dual basis vector -/

/-- A `K`-linear map on $\bigwedge_q^k \otimes \bigwedge_q^l$ vanishing on
$x_A \otimes x_B$ unless $A = T$ sees a single term of the comultiplication $M'(x_S)$: the one
with $A = T$, present when $T \subseteq S$. -/
theorem qExtSplit_fundVec_contract_left {n k l m : ℕ} (h : k + l = m)
    {P : Type*} [AddCommGroup P] [Module K P]
    (g : ↑(fundObj K q n k ⊗ fundObj K q n l) →ₗ[K] P) (S T : Finset (Fin n))
    (hg : ∀ A B : Finset (Fin n), A ≠ T →
      g (FiniteHopfModuleCat.tmul (fundVec A) (fundVec B)) = 0) :
    g ((qExtSplit q n m k l).hom.hom (fundVec S)) =
      if T ⊆ S then
        ((-1 : K) ^ (k * l) * (-q) ^ (-(invCount (S \ T) T : ℤ))) •
          g (FiniteHopfModuleCat.tmul (fundVec T) (fundVec (S \ T)))
      else 0 := by
  rw [qExtSplit_fundVec h, map_smul, map_sum]
  split_ifs with hTS
  · rw [sum_eq_single T (fun A _ hA ↦ by rw [map_smul, hg _ _ hA, smul_zero]) fun hT ↦ ?_,
      map_smul, mul_smul]
    rw [fundVec_of_card_ne fun hk ↦ hT (mem_powersetCard.mpr ⟨hTS, hk⟩),
      FiniteHopfModuleCat.zero_tmul, smul_zero, map_zero]
  · rw [sum_eq_zero, smul_zero]
    intro A hA
    rw [map_smul, hg _ _ fun hEq ↦ hTS (hEq ▸ (mem_powersetCard.mp hA).left), smul_zero]

/-- A `K`-linear map on $\bigwedge_q^k \otimes \bigwedge_q^l$ vanishing on
$x_A \otimes x_B$ unless $B = T$ sees a single term of the comultiplication $M'(x_S)$: the one
with $B = T$, present when $T \subseteq S$. -/
theorem qExtSplit_fundVec_contract_right {n k l m : ℕ} (h : k + l = m)
    {P : Type*} [AddCommGroup P] [Module K P]
    (g : ↑(fundObj K q n k ⊗ fundObj K q n l) →ₗ[K] P) (S T : Finset (Fin n))
    (hg : ∀ A B : Finset (Fin n), B ≠ T →
      g (FiniteHopfModuleCat.tmul (fundVec A) (fundVec B)) = 0) :
    g ((qExtSplit q n m k l).hom.hom (fundVec S)) =
      if T ⊆ S then
        ((-1 : K) ^ (k * l) * (-q) ^ (-(invCount T (S \ T) : ℤ))) •
          g (FiniteHopfModuleCat.tmul (fundVec (S \ T)) (fundVec T))
      else 0 := by
  rw [qExtSplit_fundVec h, map_smul, map_sum]
  split_ifs with hTS
  · rw [sum_eq_single (S \ T) (fun A hA hne ↦ ?_) fun hT ↦ ?_, map_smul, mul_smul,
      Finset.sdiff_sdiff_eq_self hTS]
    · rw [map_smul, hg _ _ fun hEq ↦ hne ?_, smul_zero]
      rw [← hEq, Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hA).left]
    · rw [fundVec_of_card_ne fun hk ↦ hT (mem_powersetCard.mpr ⟨sdiff_subset, hk⟩),
        FiniteHopfModuleCat.zero_tmul, smul_zero, map_zero]
  · rw [sum_eq_zero, smul_zero]
    intro A _
    rw [map_smul, hg _ _ fun hEq ↦ hTS (hEq ▸ sdiff_subset), smul_zero]

/-- The comultiplication with its right factor pulled down, on basis vectors, for $|T| = l$:
$x_S \otimes x_T^* \mapsto (-1)^{kl} (-q)^{-\ell(T, S \setminus T)}
q^{2\ell(T, T^c) - l(n - l)} x_{S \setminus T}$ for $T \subseteq S$, and zero otherwise. -/
theorem pullRightDown_qExtSplit_fundVec (hq : q - q⁻¹ ≠ 0) {n k l m : ℕ} (h : k + l = m)
    (S : Finset (Fin n)) {T : Finset (Fin n)} (hT : T.card = l) :
    (pullRightDown (qExtSplit q n m k l)).hom.hom
        (FiniteHopfModuleCat.tmul (fundVec S) (fundDualVec T)) =
      if T ⊆ S then
        ((-1 : K) ^ (k * l) * (-q) ^ (-(invCount T (S \ T) : ℤ)) *
          q ^ (2 * (invCount T (univ \ T) : ℤ) - (l : ℤ) * ((n : ℤ) - l))) •
          fundVec (q := q) (S \ T)
      else 0 := by
  have key := qExtSplit_fundVec_contract_right h
    (FiniteHopfModuleCat.linearMap ((α_ _ _ _).hom ≫
        fundObj K q n k ◁ rightCap (fundObj K q n l) ≫ (ρ_ _).hom) ∘ₗ
      FiniteHopfModuleCat.tmulRight (fundDualVec T)) S T fun A B hB ↦ by
    simp [rightCap_fundVec_fundDualVec hq _ hT, hB]
  simpa [pullRightDown, rightCap_fundVec_fundDualVec hq _ hT, mul_smul] using key

/-- The comultiplication with its left factor pulled down, on basis vectors, for $|T| = k$:
$x_T^* \otimes x_S \mapsto (-1)^{kl} (-q)^{-\ell(S \setminus T, T)} x_{S \setminus T}$ for
$T \subseteq S$, and zero otherwise. -/
theorem pullLeftDown_qExtSplit_fundVec {n k l m : ℕ} (h : k + l = m)
    {T : Finset (Fin n)} (hT : T.card = k) (S : Finset (Fin n)) :
    (pullLeftDown (qExtSplit q n m k l)).hom.hom
        (FiniteHopfModuleCat.tmul (fundDualVec T) (fundVec S)) =
      if T ⊆ S then
        ((-1 : K) ^ (k * l) * (-q) ^ (-(invCount (S \ T) T : ℤ))) • fundVec (q := q) (S \ T)
      else 0 := by
  have key := qExtSplit_fundVec_contract_left h
    (FiniteHopfModuleCat.linearMap ((α_ _ _ _).inv ≫
        ε_ (fundObj K q n k) (fundObj K q n k)ᘁ ▷ fundObj K q n l ≫ (λ_ _).hom) ∘ₗ
      FiniteHopfModuleCat.tmulLeft (fundDualVec T)) S T fun A B hA ↦ by
    simp [rightDualEquiv_fundDualVec_apply hT, hA]
  simpa [pullLeftDown, rightDualEquiv_fundDualVec_apply hT] using key

/-! ### Generating data `gammaData`, free lift `gammaFree`, and $0$/$n$-strand isomorphism -/

/-- Generating data for $\Gamma_n : \mathcal{FS}p(\mathrm{SL}_n) \to \mathcal{R}ep(\mathrm{SL}_n)$
(`arXiv:1210.6437v4`, §3.2): $k^+ \mapsto \bigwedge_q^k \mathbb{C}_q^n$, merges and splits go to
the multiplication and comultiplication of the quantum exterior algebra, the left upward tag
goes to the duality map $D$ and the left downward tag to $(-1)^{kl} D^{-1}$. -/
@[expose]
def gammaData (q : K) (n : ℕ) : FreeSpiderData K n (RepSLn K q n) where
  obj k := repSLnFund K q n k.val k.property.left k.property.right
  merge k l m _ := ObjectProperty.homMk (qExtMerge q n k.val l.val m.val)
  split m k l _ := ObjectProperty.homMk (qExtSplit q n m.val k.val l.val)
  tagUpL k l _ := ObjectProperty.homMk (qExtTagUp q n k.val l.val)
  tagDownL k l _ := ObjectProperty.homMk (qExtTagDown q n k.val l.val)

variable (K) in
/-- The free pivotal functor $\Gamma_n^{\mathrm{free}} : \mathcal{FS}p(\mathrm{SL}_n) \to
\mathcal{R}ep(\mathrm{SL}_n)$ obtained from `gammaData`. -/
abbrev gammaFree (q : K) (n : ℕ) : FreeSpider K n ⥤ RepSLn K q n :=
  FreeSpider.lift (gammaData q n)

/-! ### Identifications of the images of objects

The functor $\Gamma_n^{\mathrm{free}}$ is strong monoidal but not strict, so the image of a
morphism is described after identifying the images of its source and target with modules. The
lemmas below express $\Gamma_n^{\mathrm{free}}(f)$ as a conjugate `eX.hom ≫ f' ≫ eY.inv` and
propagate such descriptions through tensor products and unitors. -/

/-- The tensorators of $\Gamma_n$ compose to the identity on underlying modules: `δ ≫ μ = 𝟙`. -/
@[reassoc]
theorem gammaFree_δ_hom_comp_μ_hom {n : ℕ} (X Y : FreeSpider K n) :
    (δ (gammaFree K q n) X Y).hom ≫ (μ (gammaFree K q n) X Y).hom = 𝟙 _ :=
  congrArg (·.hom) (Functor.Monoidal.δ_μ (gammaFree K q n) X Y)

/-- The tensorators of $\Gamma_n$ compose to the identity on underlying modules: `μ ≫ δ = 𝟙`. -/
@[reassoc]
theorem gammaFree_μ_hom_comp_δ_hom {n : ℕ} (X Y : FreeSpider K n) :
    (μ (gammaFree K q n) X Y).hom ≫ (δ (gammaFree K q n) X Y).hom =
      𝟙 (((gammaFree K q n).obj X).obj ⊗ ((gammaFree K q n).obj Y).obj) :=
  congrArg (·.hom) (Functor.Monoidal.μ_δ (gammaFree K q n) X Y)

@[reassoc]
private theorem gammaFree_μ_hom_comp_δ_hom_id {n : ℕ}
    (X Y : FreeSpider K n) :
    (μ (gammaFree K q n) X Y).hom ≫ (δ (gammaFree K q n) X Y).hom = 𝟙 _ :=
  congrArg (·.hom) (Functor.Monoidal.μ_δ (gammaFree K q n) X Y)

/-- $\Gamma_n$ applied to an isomorphism, as an isomorphism of the underlying modules. -/
@[expose, simps]
def gammaMapIso (q : K) {n : ℕ} {X Y : FreeSpider K n} (e : X ≅ Y) :
    ((gammaFree K q n).obj X).obj ≅ ((gammaFree K q n).obj Y).obj where
  hom := ((gammaFree K q n).map e.hom).hom
  inv := ((gammaFree K q n).map e.inv).hom
  hom_inv_id := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp, e.hom_inv_id,
      CategoryTheory.Functor.map_id]
    rfl
  inv_hom_id := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp, e.inv_hom_id,
      CategoryTheory.Functor.map_id]
    rfl

/-- The identification of $\Gamma_n(\mathbf{1})$ with the trivial module. -/
@[expose]
def gammaUnitIso (q : K) (n : ℕ) :
    ((gammaFree K q n).obj (𝟙_ (FreeSpider K n))).obj ≅
      𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) where
  hom := (η (gammaFree K q n)).hom
  inv := (ε (gammaFree K q n)).hom
  hom_inv_id := congrArg (·.hom) (Functor.Monoidal.η_ε (gammaFree K q n))
  inv_hom_id := congrArg (·.hom) (Functor.Monoidal.ε_η (gammaFree K q n))

/-- The morphism underlying `gammaUnitIso` is the counit comparison of $\Gamma_n$. -/
theorem gammaUnitIso_hom (n : ℕ) :
    (gammaUnitIso (K := K) q n).hom = (η (gammaFree K q n)).hom :=
  rfl

/-- The inverse of `gammaUnitIso` is the unit comparison of $\Gamma_n$. -/
theorem gammaUnitIso_inv (n : ℕ) :
    (gammaUnitIso (K := K) q n).inv = (ε (gammaFree K q n)).hom :=
  rfl

/-- The identification of $\Gamma_n$ of the generating object $k^+$ with
$\bigwedge_q^k \mathbb{C}_q^n$, for $0 < k < n$. -/
@[expose]
def gammaUpIso (q : K) (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    ((gammaFree K q n).obj (FreeSpider.up K n ⟨k, hk, hkn⟩)).obj ≅ fundObj K q n k :=
  ρ_ (fundObj K q n k)

/-- The identification of $\Gamma_n$ of the generating object $k^-$ with
$(\bigwedge_q^k \mathbb{C}_q^n)^*$, for $0 < k < n$. -/
@[expose]
def gammaDownIso (q : K) (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    ((gammaFree K q n).obj (FreeSpider.down K n ⟨k, hk, hkn⟩)).obj ≅
      (fundObj K q n k)ᘁ :=
  ρ_ (fundObj K q n k)ᘁ

/-- Identifications of $\Gamma_n(X)$ and $\Gamma_n(Y)$ with modules $M$ and $N$ induce an
identification of $\Gamma_n(X \otimes Y)$ with $M \otimes N$. -/
@[expose]
def gammaTensorIso (q : K) {n : ℕ} {X Y : FreeSpider K n}
    {M N : FiniteHopfModuleCat K (UqSl K q n)} (eX : ((gammaFree K q n).obj X).obj ≅ M)
    (eY : ((gammaFree K q n).obj Y).obj ≅ N) : ((gammaFree K q n).obj (X ⊗ Y)).obj ≅ M ⊗ N where
  hom := (δ (gammaFree K q n) X Y).hom ≫ (eX.hom ⊗ₘ eY.hom)
  inv := (eX.inv ⊗ₘ eY.inv) ≫ (μ (gammaFree K q n) X Y).hom
  hom_inv_id := by
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
      id_tensorHom_id, Category.id_comp]
    exact gammaFree_δ_hom_comp_μ_hom _ _
  inv_hom_id := by
    simp only [Category.assoc, gammaFree_μ_hom_comp_δ_hom_id_assoc, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, id_tensorHom_id]

/-- The morphism underlying `gammaTensorIso`. -/
theorem gammaTensorIso_hom {n : ℕ} {X Y : FreeSpider K n}
    {M N : FiniteHopfModuleCat K (UqSl K q n)} (eX : ((gammaFree K q n).obj X).obj ≅ M)
    (eY : ((gammaFree K q n).obj Y).obj ≅ N) :
    (gammaTensorIso q eX eY).hom = (δ (gammaFree K q n) X Y).hom ≫ (eX.hom ⊗ₘ eY.hom) :=
  rfl

/-- The inverse of `gammaTensorIso`. -/
theorem gammaTensorIso_inv {n : ℕ} {X Y : FreeSpider K n}
    {M N : FiniteHopfModuleCat K (UqSl K q n)} (eX : ((gammaFree K q n).obj X).obj ≅ M)
    (eY : ((gammaFree K q n).obj Y).obj ≅ N) :
    (gammaTensorIso q eX eY).inv = (eX.inv ⊗ₘ eY.inv) ≫ (μ (gammaFree K q n) X Y).hom :=
  rfl

/-- $\Gamma_n$ on a tensor product of morphisms, under the identifications `gammaTensorIso`. -/
theorem gammaFree_map_tensorHom_hom {n : ℕ} {X X' Y Y' : FreeSpider K n}
    {L L' M M' : FiniteHopfModuleCat K (UqSl K q n)} (eX : ((gammaFree K q n).obj X).obj ≅ L)
    (eX' : ((gammaFree K q n).obj X').obj ≅ L') (eY : ((gammaFree K q n).obj Y).obj ≅ M)
    (eY' : ((gammaFree K q n).obj Y').obj ≅ M')
    {f : X ⟶ X'} {f' : L ⟶ L'} (hf : ((gammaFree K q n).map f).hom = eX.hom ≫ f' ≫ eX'.inv)
    {g : Y ⟶ Y'} {g' : M ⟶ M'} (hg : ((gammaFree K q n).map g).hom = eY.hom ≫ g' ≫ eY'.inv) :
    ((gammaFree K q n).map (f ⊗ₘ g)).hom =
      (gammaTensorIso q eX eY).hom ≫ (f' ⊗ₘ g') ≫ (gammaTensorIso q eX' eY').inv := by
  rw [Functor.Monoidal.map_tensor]
  -- The underlying morphism of a composite and of a tensor product in `RepSLn`.
  change (δ (gammaFree K q n) _ _).hom ≫ (((gammaFree K q n).map f).hom ⊗ₘ
    ((gammaFree K q n).map g).hom) ≫ (μ (gammaFree K q n) _ _).hom = _
  rw [hf, hg]
  simp [gammaTensorIso]

/-- $\Gamma_n$ on a left whiskering, under the identifications `gammaTensorIso`. -/
theorem gammaFree_map_whiskerLeft_hom {n : ℕ} {X Y Y' : FreeSpider K n}
    {L M M' : FiniteHopfModuleCat K (UqSl K q n)} (eX : ((gammaFree K q n).obj X).obj ≅ L)
    (eY : ((gammaFree K q n).obj Y).obj ≅ M) (eY' : ((gammaFree K q n).obj Y').obj ≅ M')
    {g : Y ⟶ Y'} {g' : M ⟶ M'} (hg : ((gammaFree K q n).map g).hom = eY.hom ≫ g' ≫ eY'.inv) :
    ((gammaFree K q n).map (X ◁ g)).hom =
      (gammaTensorIso q eX eY).hom ≫ L ◁ g' ≫ (gammaTensorIso q eX eY').inv := by
  have hf : ((gammaFree K q n).map (𝟙 X)).hom = eX.hom ≫ 𝟙 L ≫ eX.inv := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
    rfl
  rw [← id_tensorHom, ← id_tensorHom]
  exact gammaFree_map_tensorHom_hom eX eX eY eY' hf hg

/-- $\Gamma_n$ on a right whiskering, under the identifications `gammaTensorIso`. -/
theorem gammaFree_map_whiskerRight_hom {n : ℕ} {X X' Y : FreeSpider K n}
    {L L' M : FiniteHopfModuleCat K (UqSl K q n)} (eX : ((gammaFree K q n).obj X).obj ≅ L)
    (eX' : ((gammaFree K q n).obj X').obj ≅ L') (eY : ((gammaFree K q n).obj Y).obj ≅ M)
    {g : X ⟶ X'} {g' : L ⟶ L'} (hg : ((gammaFree K q n).map g).hom = eX.hom ≫ g' ≫ eX'.inv) :
    ((gammaFree K q n).map (g ▷ Y)).hom =
      (gammaTensorIso q eX eY).hom ≫ g' ▷ M ≫ (gammaTensorIso q eX' eY).inv := by
  have hf : ((gammaFree K q n).map (𝟙 Y)).hom = eY.hom ≫ 𝟙 M ≫ eY.inv := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
    rfl
  rw [← tensorHom_id, ← tensorHom_id]
  exact gammaFree_map_tensorHom_hom eX eX' eY eY hg hf

/-- $\Gamma_n$ on a left unitor, under the identifications `gammaTensorIso` and
`gammaUnitIso`. -/
theorem gammaFree_map_leftUnitor_hom {n : ℕ} {Y : FreeSpider K n}
    {M : FiniteHopfModuleCat K (UqSl K q n)} (eY : ((gammaFree K q n).obj Y).obj ≅ M) :
    ((gammaFree K q n).map (λ_ Y).hom).hom =
      (gammaTensorIso q (gammaUnitIso q n) eY).hom ≫ (λ_ M).hom ≫ eY.inv := by
  rw [Functor.Monoidal.map_leftUnitor]
  -- The underlying morphism of a composite and of a whiskering in `RepSLn`.
  change (δ (gammaFree K q n) _ _).hom ≫ (η (gammaFree K q n)).hom ▷ _ ≫ (λ_ _).hom = _
  simp [gammaTensorIso, gammaUnitIso_hom, tensorHom_def]

/-- $\Gamma_n$ on a right unitor, under the identifications `gammaTensorIso` and
`gammaUnitIso`. -/
theorem gammaFree_map_rightUnitor_hom {n : ℕ} {Y : FreeSpider K n}
    {M : FiniteHopfModuleCat K (UqSl K q n)} (eY : ((gammaFree K q n).obj Y).obj ≅ M) :
    ((gammaFree K q n).map (ρ_ Y).hom).hom =
      (gammaTensorIso q eY (gammaUnitIso q n)).hom ≫ (ρ_ M).hom ≫ eY.inv := by
  rw [Functor.Monoidal.map_rightUnitor]
  -- The underlying morphism of a composite and of a whiskering in `RepSLn`.
  change (δ (gammaFree K q n) _ _).hom ≫ _ ◁ (η (gammaFree K q n)).hom ≫ (ρ_ _).hom = _
  simp [gammaTensorIso, gammaUnitIso_hom, tensorHom_def']

/-- $\Gamma_n$ on an inverse left unitor, under the identifications `gammaTensorIso` and
`gammaUnitIso`. -/
theorem gammaFree_map_leftUnitor_inv {n : ℕ} {Y : FreeSpider K n}
    {M : FiniteHopfModuleCat K (UqSl K q n)} (eY : ((gammaFree K q n).obj Y).obj ≅ M) :
    ((gammaFree K q n).map (λ_ Y).inv).hom =
      eY.hom ≫ (λ_ M).inv ≫ (gammaTensorIso q (gammaUnitIso q n) eY).inv := by
  have h : ((gammaFree K q n).map (λ_ Y).inv).hom ≫ ((gammaFree K q n).map (λ_ Y).hom).hom =
      𝟙 _ := (gammaMapIso q (λ_ Y)).inv_hom_id
  rw [gammaFree_map_leftUnitor_hom eY] at h
  rw [← cancel_mono ((gammaTensorIso q (gammaUnitIso q n) eY).hom ≫ (λ_ M).hom ≫ eY.inv), h]
  simp

/-- $\Gamma_n$ on an inverse right unitor, under the identifications `gammaTensorIso` and
`gammaUnitIso`. -/
theorem gammaFree_map_rightUnitor_inv {n : ℕ} {Y : FreeSpider K n}
    {M : FiniteHopfModuleCat K (UqSl K q n)} (eY : ((gammaFree K q n).obj Y).obj ≅ M) :
    ((gammaFree K q n).map (ρ_ Y).inv).hom =
      eY.hom ≫ (ρ_ M).inv ≫ (gammaTensorIso q eY (gammaUnitIso q n)).inv := by
  have h : ((gammaFree K q n).map (ρ_ Y).inv).hom ≫ ((gammaFree K q n).map (ρ_ Y).hom).hom =
      𝟙 _ := (gammaMapIso q (ρ_ Y)).inv_hom_id
  rw [gammaFree_map_rightUnitor_hom eY] at h
  rw [← cancel_mono ((gammaTensorIso q eY (gammaUnitIso q n)).hom ≫ (ρ_ M).hom ≫ eY.inv), h]
  simp

/-! ### The strand identification `strandIso` -/

/-- The identification of $\Gamma_n(k^+)$ with $\bigwedge_q^k \mathbb{C}_q^n$ for
$0 \le k \le n$ (`arXiv:1210.6437v4`, §3.2). For $0 < k < n$ the strand is a generating object;
for $k = 0$ and $k = n$ it is the unit object and $\bigwedge_q^k \mathbb{C}_q^n$ is trivial. -/
def strandIso (q : K) (n k : ℕ) (hk : k ≤ n) :
    ((gammaFree K q n).obj (FreeSpider.strandObj K n k)).obj ≅ fundObj K q n k :=
  if h : 0 < k ∧ k < n then
    gammaMapIso q (FreeSpider.strandObjIsoUp K n k h.left h.right) ≪≫
      gammaUpIso q n k h.left h.right
  else
    gammaMapIso q (FreeSpider.strandObjIsoUnit K n k (by omega)) ≪≫ gammaUnitIso q n ≪≫
      (fundObjUnitIso q n k (by omega)).symm

/-- For $0 < k < n$, `strandIso` is the identification of the generating object. -/
theorem strandIso_of_pos_of_lt {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    strandIso q n k hkn.le =
      gammaMapIso q (FreeSpider.strandObjIsoUp K n k hk hkn) ≪≫ gammaUpIso q n k hk hkn := by
  simp [strandIso, hk, hkn]

/-- For $k = 0$, `strandIso` identifies the image of the unit object with
$\bigwedge_q^0 \mathbb{C}_q^n$. -/
theorem strandIso_zero (n : ℕ) :
    strandIso q n 0 (Nat.zero_le n) =
      gammaMapIso q (FreeSpider.strandObjIsoUnit K n 0 (.inl rfl)) ≪≫ gammaUnitIso q n ≪≫
        (fundObjZeroIso q n).symm := by
  simp [strandIso]

/-- For $k = n$, `strandIso` identifies the image of the unit object with
$\bigwedge_q^n \mathbb{C}_q^n$. -/
theorem strandIso_top (n : ℕ) :
    strandIso q n n le_rfl =
      gammaMapIso q (FreeSpider.strandObjIsoUnit K n n (.inr le_rfl)) ≪≫ gammaUnitIso q n ≪≫
        (fundObjTopIso q n).symm := by
  simp [strandIso]

/-- $\Gamma_n$ on the identification of the strand $k^+$ with the generating object, for
$0 < k < n$. -/
theorem gammaFree_map_strandObjIsoUp_hom {n k : ℕ} (hk : 0 < k)
    (hkn : k < n) :
    ((gammaFree K q n).map (FreeSpider.strandObjIsoUp K n k hk hkn).hom).hom =
      (strandIso q n k hkn.le).hom ≫ (gammaUpIso q n k hk hkn).inv := by
  simp [strandIso_of_pos_of_lt hk hkn]

/-- $\Gamma_n$ on the inverse identification of the strand $k^+$ with the generating object,
for $0 < k < n$. -/
theorem gammaFree_map_strandObjIsoUp_inv {n k : ℕ} (hk : 0 < k)
    (hkn : k < n) :
    ((gammaFree K q n).map (FreeSpider.strandObjIsoUp K n k hk hkn).inv).hom =
      (gammaUpIso q n k hk hkn).hom ≫ (strandIso q n k hkn.le).inv := by
  simp [strandIso_of_pos_of_lt hk hkn]

/-- $\Gamma_n$ on the identification of the strand $0^+$ with the unit object. -/
theorem gammaFree_map_strandObjIsoUnit_zero_hom (n : ℕ) :
    ((gammaFree K q n).map (FreeSpider.strandObjIsoUnit K n 0 (.inl rfl)).hom).hom =
      (strandIso q n 0 (Nat.zero_le n)).hom ≫ (fundObjZeroIso q n).hom ≫
        (gammaUnitIso q n).inv := by
  simp [strandIso_zero]

/-- $\Gamma_n$ on the inverse identification of the strand $0^+$ with the unit object. -/
theorem gammaFree_map_strandObjIsoUnit_zero_inv (n : ℕ) :
    ((gammaFree K q n).map (FreeSpider.strandObjIsoUnit K n 0 (.inl rfl)).inv).hom =
      (gammaUnitIso q n).hom ≫ (fundObjZeroIso q n).inv ≫
        (strandIso q n 0 (Nat.zero_le n)).inv := by
  simp [strandIso_zero]

/-- $\Gamma_n$ on the identification of the strand $n^+$ with the unit object. -/
theorem gammaFree_map_strandObjIsoUnit_top_hom (n : ℕ) :
    ((gammaFree K q n).map (FreeSpider.strandObjIsoUnit K n n (.inr le_rfl)).hom).hom =
      (strandIso q n n le_rfl).hom ≫ (fundObjTopIso q n).hom ≫ (gammaUnitIso q n).inv := by
  simp [strandIso_top n]

/-- $\Gamma_n$ on the inverse identification of the strand $n^+$ with the unit object. -/
theorem gammaFree_map_strandObjIsoUnit_top_inv (n : ℕ) :
    ((gammaFree K q n).map (FreeSpider.strandObjIsoUnit K n n (.inr le_rfl)).inv).hom =
      (gammaUnitIso q n).hom ≫ (fundObjTopIso q n).inv ≫ (strandIso q n n le_rfl).inv := by
  simp [strandIso_top n]

/-! ### The images of the generating vertices and tags -/

/-- $\Gamma_n$ sends the generating merge vertex to the multiplication of the quantum exterior
algebra (`arXiv:1210.6437v4`, §3.2). -/
theorem gammaFree_map_mergeGen {n k l m : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hm : m < n) (h : k + l = m) :
    ((gammaFree K q n).map (FreeSpider.mergeGen ⟨k, hk, by omega⟩ ⟨l, hl, by omega⟩
        ⟨m, by omega, hm⟩ h)).hom =
      (gammaTensorIso q (gammaUpIso q n k hk (by omega))
          (gammaUpIso q n l hl (by omega))).hom ≫
        qExtMerge q n k l m ≫ (gammaUpIso q n m (by omega) hm).inv := by
  subst h
  have key : (μ (gammaFree K q n) (FreeSpider.up K n ⟨k, hk, by omega⟩)
        (FreeSpider.up K n ⟨l, hl, by omega⟩)).hom ≫
      ((gammaFree K q n).map (FreeSpider.mergeGen ⟨k, hk, by omega⟩ ⟨l, hl, by omega⟩
        ⟨k + l, by omega, hm⟩ rfl)).hom =
      ((ρ_ (fundObj K q n k)).hom ⊗ₘ (ρ_ (fundObj K q n l)).hom) ≫
        qExtMerge q n k l (k + l) ≫ (ρ_ (fundObj K q n (k + l))).inv := by
    let A := fundObj K q n k
    let B := fundObj K q n l
    let C := fundObj K q n (k + l)
    let B1 : FiniteHopfModuleCat K (UqSl K q n) := B ⊗ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n))
    -- Unfold `μ (gammaFree K q n)` and `gammaFree.map merge` in terms of `A, B, C, B1`.
    change ((α_ A (𝟙_ _) B1).hom ≫ (A ◁ (λ_ B1).hom)) ≫
      ((A ◁ (ρ_ B).hom) ≫ qExtMerge q n k l (k + l) ≫ (ρ_ C).inv) =
      ((ρ_ A).hom ⊗ₘ (ρ_ B).hom) ≫ qExtMerge q n k l (k + l) ≫ (ρ_ C).inv
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1; congr 1
    have h1 : (α_ A (𝟙_ (FiniteHopfModuleCat K (UqSl K q n))) B1).hom ≫
        (A ◁ (λ_ B1).hom) = (ρ_ A).hom ▷ B1 :=
      MonoidalCategory.triangle A B1
    rw [h1, ← MonoidalCategory.tensorHom_def]
  rw [gammaTensorIso_hom, Category.assoc]
  exact ((gammaFree_δ_hom_comp_μ_hom_assoc _ _ _).symm.trans
    (congrArg ((δ (gammaFree K q n) _ _).hom ≫ ·) key))

/-- $\Gamma_n$ sends the generating split vertex to the comultiplication of the quantum
exterior algebra (`arXiv:1210.6437v4`, §3.2). -/
theorem gammaFree_map_splitGen {n k l m : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hm : m < n) (h : k + l = m) :
    ((gammaFree K q n).map (FreeSpider.splitGen ⟨m, by omega, hm⟩ ⟨k, hk, by omega⟩
        ⟨l, hl, by omega⟩ h)).hom =
      (gammaUpIso q n m (by omega) hm).hom ≫ qExtSplit q n m k l ≫
        (gammaTensorIso q (gammaUpIso q n k hk (by omega))
          (gammaUpIso q n l hl (by omega))).inv := by
  subst h
  have key : ((gammaFree K q n).map (FreeSpider.splitGen ⟨k + l, by omega, hm⟩
        ⟨k, hk, by omega⟩ ⟨l, hl, by omega⟩ rfl)).hom ≫
      (δ (gammaFree K q n) (FreeSpider.up K n ⟨k, hk, by omega⟩)
        (FreeSpider.up K n ⟨l, hl, by omega⟩)).hom =
      (ρ_ (fundObj K q n (k + l))).hom ≫
        qExtSplit q n (k + l) k l ≫
          ((ρ_ (fundObj K q n k)).inv ⊗ₘ (ρ_ (fundObj K q n l)).inv) := by
    let A := fundObj K q n k
    let B := fundObj K q n l
    let C := fundObj K q n (k + l)
    let B1 : FiniteHopfModuleCat K (UqSl K q n) := B ⊗ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n))
    -- Unfold `gammaFree.map split` and `δ (gammaFree K q n)` in terms of `A, B, C, B1`.
    change ((ρ_ C).hom ≫ qExtSplit q n (k + l) k l ≫ (A ◁ (ρ_ B).inv)) ≫
      ((A ◁ (λ_ B1).inv) ≫ (α_ A (𝟙_ _) B1).inv) =
      (ρ_ C).hom ≫ qExtSplit q n (k + l) k l ≫ ((ρ_ A).inv ⊗ₘ (ρ_ B).inv)
    simp only [Category.assoc]
    congr 1; congr 1
    rw [MonoidalCategory.tensorHom_def]
    have h1 : (A ◁ (λ_ B1).inv) ≫ (α_ A (𝟙_ _) B1).inv = (ρ_ A).inv ▷ B1 := by
      apply (cancel_mono (α_ A (𝟙_ _) B1).hom).mp
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      apply (cancel_mono (A ◁ (λ_ B1).hom)).mp
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, MonoidalCategory.triangle,
        ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight]
    rw [h1, ← whisker_exchange]
  rw [gammaTensorIso_inv]
  have key' := congrArg (· ≫ (μ (gammaFree K q n) _ _).hom) key
  simp only [Category.assoc, gammaFree_δ_hom_comp_μ_hom, Category.comp_id] at key'
  exact key'

/-- $\Gamma_n$ sends the generating left tag $k^+ \to l^-$ to the duality map $D$ of the quantum
exterior algebra (`arXiv:1210.6437v4`, §3.2). -/
theorem gammaFree_map_tagUpLGen {n k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (h : k + l = n) :
    ((gammaFree K q n).map (FreeSpider.tagUpLGen ⟨k, hk, by omega⟩ ⟨l, hl, by omega⟩ h)).hom =
      (gammaUpIso q n k hk (by omega)).hom ≫ qExtTagUp q n k l ≫
        (gammaDownIso q n l hl (by omega)).inv :=
  rfl

/-- $\Gamma_n$ sends the generating left tag $k^- \to l^+$ to the signed inverse
$(-1)^{kl} D^{-1}$ of the duality map (`arXiv:1210.6437v4`, §3.2). -/
theorem gammaFree_map_tagDownLGen {n k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (h : k + l = n) :
    ((gammaFree K q n).map (FreeSpider.tagDownLGen ⟨k, hk, by omega⟩ ⟨l, hl, by omega⟩ h)).hom =
      (gammaDownIso q n k hk (by omega)).hom ≫ qExtTagDown q n k l ≫
        (gammaUpIso q n l hl (by omega)).inv :=
  rfl

/-- Helper: `RepSLn` right adjoint mate agrees with the underlying `FiniteHopfModuleCat` mate. -/
theorem repSLn_rightAdjointMate_hom {n : ℕ}
    {A B : RepSLn K q n} (f : A ⟶ B) :
    (rightAdjointMate f).hom = rightAdjointMate f.hom := by
  refine @ExactPairing.rightHom_ext _ _ _ A.obj A.objᘁ B.objᘁ inferInstance _ _ ?_
  have hp := congrArg (fun g ↦ g.hom) (rightAdjointMate_comp_evaluation f)
  exact hp.trans (rightAdjointMate_comp_evaluation f.hom).symm

/-- The right-dual comparison isomorphism of `gammaFree` on a single upward strand $k^+$. -/
theorem gammaFree_mapRightDualIso_up {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ((gammaFree K q n).mapRightDualIso (FreeSpider.up K n ⟨k, hk, hkn⟩)).hom =
      (ρ_ (repSLnFund K q n k hk hkn)ᘁ).hom ≫ ((ρ_ (repSLnFund K q n k hk hkn)).hom)ᘁ := by
  let d := gammaData q n
  let X : StrictSpider K n := ⟨[.up ⟨k, hk, hkn⟩]⟩
  apply ExactPairing.rightHom_ext (X := (gammaFree K q n).obj (FreeSpider.up K n ⟨k, hk, hkn⟩))
  rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation]
  have hZ : ε_ (FreeSpider.up K n ⟨k, hk, hkn⟩) (FreeSpider.up K n ⟨k, hk, hkn⟩)ᘁ =
      (toFreeSpider K n).map (ε_ X Xᘁ) :=
    MonoidalQuotient.evaluation_rightDual_obj (I := pivotalIdeal K n) X
  rw [hZ, StrictSpider.eval_singleton (K := K) (.up ⟨k, hk, hkn⟩)]
  let A := repSLnFund K q n k hk hkn
  let A1 : RepSLn K q n := A ⊗ 𝟙_ (RepSLn K q n)
  -- Unfold `gammaFree` and `appendIso` on the upward strand `k⁺` via `A, A1`.
  change ((α_ Aᘁ (𝟙_ _) A1).hom ≫ Aᘁ ◁ (λ_ A1).hom) ≫
    (Aᘁ ◁ (ρ_ A).hom ≫ ε_ A Aᘁ) ≫ 𝟙 (𝟙_ (RepSLn K q n)) =
    ((ρ_ Aᘁ).hom ≫ ((ρ_ A).hom)ᘁ) ▷ A1 ≫ ε_ A1 A1ᘁ
  simp only [Category.comp_id, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [MonoidalCategory.triangle_assoc, rightAdjointMate_comp_evaluation]

/-- The duality map $D : \bigwedge_q^k \to (\bigwedge_q^l)^*$ is, up to the sign $(-1)^{kl}$,
the transpose of $D : \bigwedge_q^l \to (\bigwedge_q^k)^*$ under the pivotal structure
$K_{2\rho}$ (`arXiv:1210.6437v4`, §3.1). -/
@[reassoc]
theorem pivotalIsoApp_hom_comp_qExtTagUp_mate (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) :
    (pivotalIsoApp (fundObj K q n k)).hom ≫ (qExtTagUp q n l k)ᘁ =
      ((-1 : K) ^ (k * l)) • qExtTagUp q n k l := by
  by_cases h : k + l = n
  swap
  · rw [qExtTagUp_eq_zero h, qExtTagUp_eq_zero (show l + k ≠ n by omega),
      rightAdjointMate_zero, Limits.comp_zero, smul_zero]
  obtain rfl : l = n - k := by omega
  have hkn : k ≤ n := by omega
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  refine fundObj_ext fun S hS ↦ fundObj_to_dual_eq fun T hT ↦ ?_
  rw [FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.rightDualEquiv_rightAdjointMate_apply,
    rightDualEquiv_pivotalIsoApp_hom_apply, fundObj_pivotal_smul hq, map_smul,
    smul_eq_mul, qExtTagUp_fundVec hq (show n - k + k = n by omega) hT hS,
    FiniteHopfModuleCat.smul_hom_hom_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    qExtTagUp_fundVec hq h hS hT]
  by_cases hdisj : Disjoint S T
  · have hdisj' : Disjoint T S := hdisj.symm
    simp only [hdisj, hdisj', ↓reduceIte]
    have hcomp : T = univ \ S := by
      apply eq_of_subset_of_card_le
      · intro x hx
        exact mem_sdiff.mpr ⟨mem_univ x, fun hxS ↦ Finset.disjoint_left.mp hdisj hxS hx⟩
      · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS, hT]
    have hsum : invCount S T + invCount T S = k * (n - k) := by
      have := invCount_add_swap hdisj
      rw [hS, hT] at this; exact this
    rw [← hcomp]
    have hsign : (-q) ^ invCount T S =
        (-1 : K) ^ invCount T S * q ^ invCount T S := by
      rw [← mul_pow, neg_one_mul]
    have hsign2 : (-q) ^ invCount S T =
        (-1 : K) ^ invCount S T * q ^ invCount S T := by
      rw [← mul_pow, neg_one_mul]
    rw [hsign, hsign2]
    have hqpow : q ^ (2 * (invCount S T : ℤ) - (k : ℤ) * ((n : ℤ) - k)) *
        q ^ (invCount T S : ℕ) = q ^ (invCount S T : ℕ) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq0]
      congr 1
      have hsumZ : (invCount S T : ℤ) + invCount T S = (k : ℤ) * ((n : ℤ) - k) := by
        have := congrArg (Nat.cast (R := ℤ)) hsum
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hkn] at this
        exact this
      linarith
    have hneg1 : (-1 : K) ^ invCount T S =
        (-1 : K) ^ (k * (n - k)) * (-1 : K) ^ invCount S T := by
      rw [← pow_add, ← hsum]
      have h2 : invCount S T + invCount T S + invCount S T =
          invCount T S + 2 * invCount S T := by omega
      rw [h2, pow_add, pow_mul]
      simp
    calc q ^ (2 * (invCount S T : ℤ) - (k : ℤ) * ((n : ℤ) - k)) *
          ((-1 : K) ^ invCount T S * q ^ invCount T S)
        = (-1 : K) ^ invCount T S *
          (q ^ (2 * (invCount S T : ℤ) - (k : ℤ) * ((n : ℤ) - k)) *
            q ^ invCount T S) := by ring
      _ = (-1 : K) ^ (k * (n - k)) *
            ((-1 : K) ^ invCount S T * q ^ invCount S T) := by
          rw [hqpow, hneg1]; ring
  · have hnd' : ¬ Disjoint T S := fun h ↦ hdisj h.symm
    simp [hdisj, hnd']

end GammaSetup

end Papers.arxiv_1210_6437
