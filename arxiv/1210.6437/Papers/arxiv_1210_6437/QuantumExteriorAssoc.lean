/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.GammaRelations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The quantum exterior algebra: unit, top degree and associativity

The multiplication `qExtMerge` and comultiplication `qExtSplit` of the quantum exterior algebra
$\bigwedge_q^\bullet \mathbb{C}_q^n$ (`arXiv:1210.6437v4`, §3.1) satisfy:
1. `qExtMerge_zero_left`, `qExtMerge_zero_right`, `qExtSplit_zero_left`, `qExtSplit_zero_right`:
   the degree $0$ part is the unit and counit;
2. `qExtTagUp_whiskerRight_comp_evaluation`, `coevaluation_comp_whiskerLeft_qExtTagDown`: in top
   degree the multiplication is the duality map followed by the evaluation, and the
   comultiplication is the coevaluation followed by the signed inverse duality map;
3. `qExtMerge_assoc`, `qExtSplit_coassoc`: associativity and coassociativity
   (`arXiv:1210.6437v4`, Lemma 3.1.2), the representation-theoretic content of Relation (2.6).

These are the identities in $\mathcal{R}ep(\mathrm{SL}_n)$ matching the conventions of
`arXiv:1210.6437v4`, §2.1 for webs with an edge labelled $0$ or $n$.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

variable {K : Type u} [Field K] {q : K}

/-! ### The unit and counit -/

/-- The degree $0$ part of the quantum exterior algebra is a left unit for the multiplication. -/
theorem qExtMerge_zero_left (n l : ℕ) :
    qExtMerge q n 0 l l = (fundObjZeroIso q n).hom ▷ fundObj K q n l ≫ (λ_ _).hom := by
  refine fundObj_tensor_ext fun S T hS _ ↦ ?_
  obtain rfl := card_eq_zero.mp hS
  rw [qExtMerge_fundVec (Nat.zero_add l) (.inl card_empty),
    FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.whiskerRight_hom_hom_tmul,
    fundObjUnitIso_hom_apply _ card_empty, FiniteHopfModuleCat.leftUnitor_hom_hom_hom_tmul,
    LinearEquiv.apply_symm_apply, one_smul]
  simp only [disjoint_empty_left, ↓reduceIte, invCount_empty_left, pow_zero, one_smul,
    empty_union]

/-- The degree $0$ part of the quantum exterior algebra is a right unit for the
multiplication. -/
theorem qExtMerge_zero_right (n k : ℕ) :
    qExtMerge q n k 0 k = fundObj K q n k ◁ (fundObjZeroIso q n).hom ≫ (ρ_ _).hom := by
  refine fundObj_tensor_ext fun S T _ hT ↦ ?_
  obtain rfl := card_eq_zero.mp hT
  rw [qExtMerge_fundVec (Nat.add_zero k) (.inr card_empty),
    FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul,
    fundObjUnitIso_hom_apply _ card_empty, FiniteHopfModuleCat.rightUnitor_hom_hom_hom_tmul,
    LinearEquiv.apply_symm_apply, one_smul]
  simp only [disjoint_empty_right, ↓reduceIte, invCount_empty_right, pow_zero, one_smul,
    union_empty]

/-- The degree $0$ part of the quantum exterior algebra is a left counit for the
comultiplication. -/
theorem qExtSplit_zero_left (n l : ℕ) :
    qExtSplit q n l 0 l = (λ_ _).inv ≫ (fundObjZeroIso q n).inv ▷ fundObj K q n l := by
  refine fundObj_ext fun S _ ↦ ?_
  rw [qExtSplit_fundVec (Nat.zero_add l), powersetCard_zero, sum_singleton,
    FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.leftUnitor_inv_hom_hom_apply,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul, fundObjUnitIso_inv_apply _ card_empty]
  simp only [zero_mul, pow_zero, one_smul, sdiff_empty, invCount_empty_right, Nat.cast_zero,
    neg_zero, zpow_zero]

/-- The degree $0$ part of the quantum exterior algebra is a right counit for the
comultiplication. -/
theorem qExtSplit_zero_right (n k : ℕ) :
    qExtSplit q n k k 0 = (ρ_ _).inv ≫ fundObj K q n k ◁ (fundObjZeroIso q n).inv := by
  refine fundObj_ext fun S hS ↦ ?_
  subst hS
  rw [qExtSplit_fundVec (Nat.add_zero _), powersetCard_self, sum_singleton,
    FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.rightUnitor_inv_hom_hom_apply,
    FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul, fundObjUnitIso_inv_apply _ card_empty]
  simp only [mul_zero, pow_zero, one_smul, sdiff_self, Finset.bot_eq_empty, invCount_empty_left,
    Nat.cast_zero, neg_zero, zpow_zero]

/-! ### The top degree -/

/-- The signed inverse duality map $(\bigwedge_q^k)^* \to \bigwedge_q^l$ on the dual basis:
$x_T^* \mapsto (-1)^{kl} (-q)^{-\ell(T^c, T)} x_{T^c}$. -/
theorem qExtTagDown_fundDualVec (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (h : k + l = n)
    (T : Finset (Fin n)) :
    (qExtTagDown q n k l).hom.hom (fundDualVec (q := q) T) =
      ((-1 : K) ^ (k * l)) • (((-q) ^ (-(invCount (univ \ T) T : ℤ))) •
        fundVec (q := q) (univ \ T)) := by
  rw [qExtTagDown_eq hq h, FiniteHopfModuleCat.smul_hom_hom_apply, qExtTagIso_inv_fundDualVec hq]

/-- For $k + l = n$ the multiplication $M_{k,l}$ is the duality map followed by the evaluation
(`arXiv:1210.6437v4`, §3.1). -/
theorem qExtTagUp_whiskerRight_comp_evaluation (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (hkl : k + l = n) :
    qExtTagUp q n k l ▷ fundObj K q n l ≫ ε_ (fundObj K q n l) (fundObj K q n l)ᘁ ≫
      (fundObjTopIso q n).inv = qExtMerge q n k l n := by
  refine fundObj_tensor_ext fun S T hS hT ↦ ?_
  rw [FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul, FiniteHopfModuleCat.evaluation_hom_hom_tmul,
    qExtTagUp_fundVec hq hkl hS hT, qExtMerge_fundVec hkl (.inl hS)]
  by_cases hd : Disjoint S T
  · simp only [hd, ↓reduceIte]
    have hsm : (FiniteHopfModuleCat.unitEquiv K (UqSl K q n)).symm ((-q) ^ invCount S T) =
        ((-q) ^ invCount S T) • (FiniteHopfModuleCat.unitEquiv K (UqSl K q n)).symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hsm, FiniteHopfModuleCat.hom_hom_smul,
      fundObjUnitIso_inv_apply _ (by rw [card_union_of_disjoint hd, hS, hT, hkl])]
  · simp only [hd, ↓reduceIte, map_zero]

/-- For $k + l = n$ the comultiplication $M'_{k,l}$ is the coevaluation followed by the signed
inverse duality map (`arXiv:1210.6437v4`, §3.1). -/
theorem coevaluation_comp_whiskerLeft_qExtTagDown (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (hkl : k + l = n) :
    (fundObjTopIso q n).hom ≫ η_ (fundObj K q n k) (fundObj K q n k)ᘁ ≫
      fundObj K q n k ◁ qExtTagDown q n k l = qExtSplit q n n k l := by
  refine fundObj_ext fun S hS ↦ ?_
  obtain rfl := Finset.eq_univ_of_card S (hS.trans (Fintype.card_fin n).symm)
  rw [qExtSplit_fundVec hkl, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.comp_hom_hom_apply, fundObjUnitIso_hom_apply _ hS, coeval_fundObj_apply,
    map_sum, smul_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul, qExtTagDown_fundDualVec hq hkl,
    FiniteHopfModuleCat.tmul_smul, FiniteHopfModuleCat.tmul_smul]

/-! ### Associativity and coassociativity -/

/-- Associativity of the multiplication of the quantum exterior algebra (`arXiv:1210.6437v4`,
§3.1): $M_{k+l,m} \circ (M_{k,l} \otimes 1) = M_{k,l+m} \circ (1 \otimes M_{l,m}) \circ \alpha$ as
morphisms $\bigwedge_q^k \otimes \bigwedge_q^l \otimes \bigwedge_q^m \to \bigwedge_q^c$ of
$\mathcal{R}ep(\mathrm{SL}_n)$, for all labels: associativity of the product of the algebra
$\bigwedge_q^\bullet \mathbb{C}_q^n$ (`QExt.mulHom`), which is graded (`QExt.mul_mem_deg`). -/
theorem qExtMerge_assoc {n k l m a b c : ℕ} (ha : k + l = a) (hb : l + m = b) :
    qExtMerge q n k l a ▷ fundObj K q n m ≫ qExtMerge q n a m c =
      (α_ _ _ _).hom ≫ fundObj K q n k ◁ qExtMerge q n l m b ≫ qExtMerge q n k b c := by
  subst ha hb
  refine FiniteHopfModuleCat.tmul_tmul_hom_ext fun x y z ↦ ?_
  rw [FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.whiskerRight_hom_hom_tmul,
    FiniteHopfModuleCat.associator_hom_hom_hom_tmul, FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul]
  simp only [FiniteHopfModuleCat.tmul_def]
  rw [qExtMerge_hom_hom_tmul, qExtMerge_hom_hom_tmul, qExtMerge_hom_hom_tmul,
    qExtMerge_hom_hom_tmul, fundObjIncl_fundObjProj, fundObjIncl_fundObjProj,
    QExt.mem_deg_iff.mp (QExt.mul_mem_deg (fundObjIncl_mem_deg x) (fundObjIncl_mem_deg y)),
    QExt.mem_deg_iff.mp (QExt.mul_mem_deg (fundObjIncl_mem_deg y) (fundObjIncl_mem_deg z)),
    mul_assoc]

/-- The iterated comultiplication $(M'_{k,l} \otimes 1) \circ M'_{k+l,m}$ is the component in
degrees `(k, l, m)` of $(\Delta \otimes 1) \circ \Delta$. -/
private theorem tensorMap_qExtSplit_id_tensorMap_fundObjProj {n : ℕ} (k l m : ℕ)
    (w : BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n)) :
    BialgebraModule.tensorMap K (UqSl K q n)
        (BialgebraModule.tensorMap K (UqSl K q n) (fundObjProj q n k) (fundObjProj q n l) ∘ₗ
          QExt.comulHom q n ∘ₗ fundObjIncl q n (k + l))
        (LinearMap.id : fundObj K q n m →ₗ[UqSl K q n] fundObj K q n m)
        (BialgebraModule.tensorMap K (UqSl K q n) (fundObjProj q n (k + l)) (fundObjProj q n m)
          w) =
      BialgebraModule.tensorMap K (UqSl K q n)
        (BialgebraModule.tensorMap K (UqSl K q n) (fundObjProj q n k) (fundObjProj q n l))
        (fundObjProj q n m)
        (BialgebraModule.tensorMap K (UqSl K q n) (QExt.comulHom q n) LinearMap.id w) := by
  induction w using BialgebraModule.Tensor.inductionOn with
  | htmul u v =>
    simp only [BialgebraModule.tensorMap_tmul, LinearMap.comp_apply, LinearMap.id_apply,
      fundObjIncl_fundObjProj, tensorMap_fundObjProj_comulHom_degProj]
  | hadd u v hu hv => simp only [map_add, hu, hv]

/-- The iterated comultiplication $\alpha^{-1} \circ (1 \otimes M'_{l,m}) \circ M'_{k,l+m}$ is the
component in degrees `(k, l, m)` of $\alpha^{-1} \circ (1 \otimes \Delta) \circ \Delta$. -/
private theorem tensorMap_id_qExtSplit_tensorMap_fundObjProj {n : ℕ} (k l m : ℕ)
    (w : BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n)) :
    (BialgebraModule.assoc K (UqSl K q n) (fundObj K q n k) (fundObj K q n l)
        (fundObj K q n m)).symm
      (BialgebraModule.tensorMap K (UqSl K q n)
        (LinearMap.id : fundObj K q n k →ₗ[UqSl K q n] fundObj K q n k)
        (BialgebraModule.tensorMap K (UqSl K q n) (fundObjProj q n l) (fundObjProj q n m) ∘ₗ
          QExt.comulHom q n ∘ₗ fundObjIncl q n (l + m))
        (BialgebraModule.tensorMap K (UqSl K q n) (fundObjProj q n k) (fundObjProj q n (l + m))
          w)) =
      BialgebraModule.tensorMap K (UqSl K q n)
        (BialgebraModule.tensorMap K (UqSl K q n) (fundObjProj q n k) (fundObjProj q n l))
        (fundObjProj q n m)
        ((BialgebraModule.assoc K (UqSl K q n) (QExt K q n) (QExt K q n) (QExt K q n)).symm
          (BialgebraModule.tensorMap K (UqSl K q n) LinearMap.id (QExt.comulHom q n) w)) := by
  rw [BialgebraModule.tensorMap_tensorMap_assoc_symm]
  congr 1
  induction w using BialgebraModule.Tensor.inductionOn with
  | htmul u v =>
    simp only [BialgebraModule.tensorMap_tmul, LinearMap.comp_apply, LinearMap.id_apply,
      fundObjIncl_fundObjProj, tensorMap_fundObjProj_comulHom_degProj]
  | hadd u v hu hv => simp only [map_add, hu, hv]

/-- **Lemma 3.1.2** (`le:coalg`) of `arXiv:1210.6437v4` in graded, equivariant form:
coassociativity of the comultiplication of the quantum exterior algebra,
$(M'_{k,l} \otimes 1) \circ M'_{k+l,m} = \alpha^{-1} \circ (1 \otimes M'_{l,m}) \circ M'_{k,l+m}$ as
morphisms $\bigwedge_q^c \to (\bigwedge_q^k \otimes \bigwedge_q^l) \otimes \bigwedge_q^m$ of
$\mathcal{R}ep(\mathrm{SL}_n)$, for all labels and every `q : K`: coassociativity of the
coproduct of the coalgebra $\bigwedge_q^\bullet \mathbb{C}_q^n$ (`QExt.comulHom_coassoc`), which
is graded (`QExt.tensorMap_toDeg_comulHom_degProj`). -/
theorem qExtSplit_coassoc {n k l m a b c : ℕ} (ha : k + l = a) (hb : l + m = b) :
    qExtSplit q n c a m ≫ qExtSplit q n a k l ▷ fundObj K q n m =
      qExtSplit q n c k b ≫ fundObj K q n k ◁ qExtSplit q n b l m ≫ (α_ _ _ _).inv := by
  subst ha hb
  refine FiniteHopfModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  rw [FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.whiskerRight_hom_hom,
    FiniteHopfModuleCat.whiskerLeft_hom_hom, FiniteHopfModuleCat.associator_inv_hom,
    qExtSplit_hom_hom, qExtSplit_hom_hom, qExtSplit_hom_hom, qExtSplit_hom_hom]
  simp only [LinearMap.comp_apply]
  refine (tensorMap_qExtSplit_id_tensorMap_fundObjProj k l m _).trans
    (Eq.trans ?_ (tensorMap_id_qExtSplit_tensorMap_fundObjProj k l m _).symm)
  rw [← QExt.comulHom_coassoc, LinearEquiv.symm_apply_apply]

end Papers.arxiv_1210_6437
