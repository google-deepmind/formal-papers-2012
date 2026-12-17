/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaRotations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tag Migration Relations (2.7) under $\Gamma_n^{\mathrm{free}}$

Proves Relation (2.7) (`gammaFree_map_tag_migration`) and its mirror image
(`gammaFree_map_tag_migration_mirror`) under `gammaFree`. Each is the corresponding identity in
the quantum exterior algebra (`qExtMerge_comp_qExtTagUp_eq_rotateClockwise`,
`qExtMerge_comp_qExtTagUp_eq_rotateCounterclockwise`) transported along the values of
$\Gamma_n$ on merges, tags and rotations.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

section TagMigration

variable {K : Type u} [Field K] {q : K}

/-! ### Rotations of morphisms of $U_q(\mathfrak{sl}_n)$-modules on vectors -/

section Rotations

variable {n : ℕ} {A X B : FiniteHopfModuleCat K (UqSl K q n)} {ι : Type*} [Finite ι]
  (b : Module.Basis ι K A)

/-- The clockwise rotation of `f : A ⊗ X ⟶ B` sends $x \otimes \varphi$ to the functional
$a \mapsto \varphi(K_{2\rho} f(K_{2\rho}^{-1} a \otimes x))$, evaluated here on a basis of
`A`. -/
theorem rightDualEquiv_rotateClockwise_apply (f : A ⊗ X ⟶ B) (x : X)
    (φ : ↑(Bᘁ : FiniteHopfModuleCat K (UqSl K q n))) (j : ι) :
    FiniteHopfModuleCat.rightDualEquiv A
        ((rotateClockwise f).hom.hom (FiniteHopfModuleCat.tmul x φ)) (b j) =
      FiniteHopfModuleCat.rightDualEquiv B φ ((pivotalUnit q n : UqSl K q n) •
        f.hom.hom (FiniteHopfModuleCat.tmul
          ((((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ) : UqSl K q n) • b j) x)) := by
  classical
  have := Fintype.ofFinite ι
  simp only [rotateClockwise, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.leftUnitor_inv_hom_hom_apply,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul, leftCup_hom_hom_apply b,
    FiniteHopfModuleCat.sum_tmul, map_sum, FiniteHopfModuleCat.associator_hom_hom_hom_tmul,
    FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul,
    FiniteHopfModuleCat.associator_inv_hom_hom_tmul, rightCap_hom_hom_tmul,
    FiniteHopfModuleCat.rightUnitor_hom_hom_hom_tmul, LinearEquiv.apply_symm_apply, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply,
    FiniteHopfModuleCat.rightDualEquiv_rightDualBasis_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, sum_ite_eq, mem_univ, ite_true]

/-- The counterclockwise rotation of `f : X ⊗ A ⟶ B` sends $\varphi \otimes x$ to the
functional $a \mapsto \varphi(f(x \otimes a))$, evaluated here on a basis of `A`. -/
theorem rightDualEquiv_rotateCounterclockwise_apply (f : X ⊗ A ⟶ B)
    (φ : ↑(Bᘁ : FiniteHopfModuleCat K (UqSl K q n))) (x : X) (j : ι) :
    FiniteHopfModuleCat.rightDualEquiv A
        ((rotateCounterclockwise f).hom.hom (FiniteHopfModuleCat.tmul φ x)) (b j) =
      FiniteHopfModuleCat.rightDualEquiv B φ
        (f.hom.hom (FiniteHopfModuleCat.tmul x (b j))) := by
  classical
  have := Fintype.ofFinite ι
  simp only [rotateCounterclockwise, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.rightUnitor_inv_hom_hom_apply,
    FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul, FiniteHopfModuleCat.coevaluation_apply b,
    FiniteHopfModuleCat.tmul_sum, map_sum, FiniteHopfModuleCat.associator_inv_hom_hom_tmul,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul,
    FiniteHopfModuleCat.associator_hom_hom_hom_tmul,
    FiniteHopfModuleCat.evaluation_hom_hom_tmul,
    FiniteHopfModuleCat.leftUnitor_hom_hom_hom_tmul, LinearEquiv.apply_symm_apply, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply,
    FiniteHopfModuleCat.rightDualEquiv_rightDualBasis_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, sum_ite_eq, mem_univ, ite_true]

end Rotations

/-! ### The tag migration relation (2.7) and its mirror image -/

/-- The duality map $D_k$ on vectors: $D_k(x)(y)$ is the coefficient of
$x \wedge y \in \bigwedge_q^n$. -/
theorem rightDualEquiv_qExtTagUp_apply (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (h : k + l = n)
    (x : fundObj K q n k) (y : fundObj K q n l) :
    FiniteHopfModuleCat.rightDualEquiv (fundObj K q n l) ((qExtTagUp q n k l).hom.hom x) y =
      FiniteHopfModuleCat.unitEquiv K (UqSl K q n)
        ((fundObjTopIso q n).hom.hom.hom
          ((qExtMerge q n k l n).hom.hom (FiniteHopfModuleCat.tmul x y))) := by
  rw [← qExtTagUp_whiskerRight_comp_evaluation hq h, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.hom_hom_hom_inv_hom_hom_apply,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul, FiniteHopfModuleCat.evaluation_hom_hom_tmul,
    LinearEquiv.apply_symm_apply]

/-- The duality maps are symmetric up to a sign and the pivotal element:
$D_l(y)(K_{2\rho} w) = (-1)^{kl} D_k(w)(y)$. -/
theorem rightDualEquiv_qExtTagUp_pivotalUnit_smul (hq : q - q⁻¹ ≠ 0) (n k l : ℕ)
    (y : fundObj K q n l) (w : fundObj K q n k) :
    FiniteHopfModuleCat.rightDualEquiv (fundObj K q n k) ((qExtTagUp q n l k).hom.hom y)
        ((pivotalUnit q n : UqSl K q n) • w) =
      (-1 : K) ^ (k * l) *
        FiniteHopfModuleCat.rightDualEquiv (fundObj K q n l) ((qExtTagUp q n k l).hom.hom w) y := by
  have key := congrArg (fun f ↦ FiniteHopfModuleCat.rightDualEquiv (fundObj K q n l)
    (f.hom.hom w) y) (pivotalIsoApp_hom_comp_qExtTagUp_mate hq n k l)
  simpa only [FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.rightDualEquiv_rightAdjointMate_apply,
    rightDualEquiv_pivotalIsoApp_hom_apply, FiniteHopfModuleCat.smul_hom_hom_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul] using key

/-- **Relation (2.7)** for the quantum exterior algebra: the multiplication followed by the
signed duality map on $\bigwedge_q^{k+l}$ is the signed duality map on $\bigwedge_q^l$ followed
by the clockwise rotation of the multiplication $\bigwedge_q^c \otimes \bigwedge_q^k \to
\bigwedge_q^b$, where $c = n - k - l$ and $b = n - l$ (`arXiv:1210.6437v4`, (2.7)). Both sides
send $x \otimes y$ to the functional $z \mapsto \pm$ the top coefficient of
$K_{2\rho}^{-1} z \wedge x \wedge y$, by associativity of the multiplication. -/
theorem qExtMerge_comp_qExtTagUp_eq_rotateClockwise (hq : q - q⁻¹ ≠ 0) {n k l a b c : ℕ}
    (ha : k + l = a) (hb : c + k = b) (hn : a + c = n) :
    qExtMerge q n k l a ≫ (((-1 : K) ^ (a * c)) • qExtTagUp q n a c) =
      fundObj K q n k ◁ (((-1 : K) ^ (l * b)) • qExtTagUp q n l b) ≫
        rotateClockwise (qExtMerge q n c k b) := by
  refine fundObj_tensor_ext fun S T _ _ ↦ fundObj_to_dual_eq fun U hU ↦ ?_
  have hbU := fundBasis_apply (q := q) ⟨U, mem_powersetCard_univ.mpr hU⟩
  have hassoc := congrArg (fun f ↦ FiniteHopfModuleCat.unitEquiv K (UqSl K q n)
      ((fundObjTopIso q n).hom.hom.hom (f.hom.hom
        (FiniteHopfModuleCat.tmul (FiniteHopfModuleCat.tmul
          ((((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ) : UqSl K q n) • fundVec U) (fundVec S))
          (fundVec T)))))
    (qExtMerge_assoc (m := l) (c := n) hb ha)
  simp only [FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul,
    FiniteHopfModuleCat.associator_hom_hom_hom_tmul,
    FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul,
    ← rightDualEquiv_qExtTagUp_apply hq (show b + l = n by omega),
    ← rightDualEquiv_qExtTagUp_apply hq (show c + a = n by omega)] at hassoc
  have hsym := rightDualEquiv_qExtTagUp_pivotalUnit_smul hq n c a
    ((qExtMerge q n k l a).hom.hom (FiniteHopfModuleCat.tmul (fundVec S) (fundVec T)))
    ((((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ) : UqSl K q n) • fundVec U)
  rw [smul_smul, Units.mul_inv, one_smul] at hsym
  rw [FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul, FiniteHopfModuleCat.smul_hom_hom_apply,
    FiniteHopfModuleCat.smul_hom_hom_apply, FiniteHopfModuleCat.tmul_smul,
    FiniteHopfModuleCat.hom_hom_smul, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← hbU,
    rightDualEquiv_rotateClockwise_apply, hbU,
    rightDualEquiv_qExtTagUp_pivotalUnit_smul hq, hassoc, hsym, ← mul_assoc, ← mul_assoc,
    ← pow_add, ← pow_add, mul_comm c a, mul_comm b l, Even.neg_one_pow ⟨a * c, rfl⟩,
    Even.neg_one_pow ⟨l * b, rfl⟩]

/-- The mirror image of **Relation (2.7)** for the quantum exterior algebra: the
multiplication followed by the duality map on $\bigwedge_q^{k+l}$ is the duality map on
$\bigwedge_q^k$ followed by the counterclockwise rotation of the multiplication
$\bigwedge_q^l \otimes \bigwedge_q^c \to \bigwedge_q^b$, where $c = n - k - l$ and $b = n - k$
(`arXiv:1210.6437v4`, (2.7)). Both sides send $x \otimes y$ to the functional taking $z$ to the
top coefficient of $x \wedge y \wedge z$, by associativity of the multiplication. -/
theorem qExtMerge_comp_qExtTagUp_eq_rotateCounterclockwise (hq : q - q⁻¹ ≠ 0)
    {n k l a b c : ℕ} (ha : k + l = a) (hb : l + c = b) (hn : a + c = n) :
    qExtMerge q n k l a ≫ qExtTagUp q n a c =
      qExtTagUp q n k b ▷ fundObj K q n l ≫
        rotateCounterclockwise (qExtMerge q n l c b) := by
  refine fundObj_tensor_ext fun S T _ _ ↦ fundObj_to_dual_eq fun U hU ↦ ?_
  have hbU := fundBasis_apply (q := q) ⟨U, mem_powersetCard_univ.mpr hU⟩
  have hassoc := congrArg (fun f ↦ FiniteHopfModuleCat.unitEquiv K (UqSl K q n)
      ((fundObjTopIso q n).hom.hom.hom (f.hom.hom
        (FiniteHopfModuleCat.tmul (FiniteHopfModuleCat.tmul (fundVec S) (fundVec T))
          (fundVec U)))))
    (qExtMerge_assoc (c := n) ha hb)
  simp only [FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul,
    FiniteHopfModuleCat.associator_hom_hom_hom_tmul,
    FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul,
    ← rightDualEquiv_qExtTagUp_apply hq hn,
    ← rightDualEquiv_qExtTagUp_apply hq (show k + b = n by omega)] at hassoc
  rw [FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul, ← hbU,
    rightDualEquiv_rotateCounterclockwise_apply, hbU, hassoc]

/-- $\Gamma_n$ respects **Relation (2.7) (`eq:tag-migration`)**: a right tag on $(k + l)^+$ migrates
across the merge vertex to the strand $l^+$. -/
theorem gammaFree_map_tag_migration (hq : q - q⁻¹ ≠ 0) {n k l a b c : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hc : 0 < c) (ha : k + l = a) (hb : c + k = b) (hn : a + c = n) :
    (gammaFree K q n).map (FreeSpider.merge K n k l a ≫ FreeSpider.tagUpR K n a c) =
      (gammaFree K q n).map (FreeSpider.strandObj K n k ◁ FreeSpider.tagUpR K n l b ≫
        rotateClockwise (FreeSpider.merge K n c k b)) := by
  have hkn : k ≤ n := by omega
  have hln : l ≤ n := by omega
  have han : a ≤ n := by omega
  have hbn : b ≤ n := by omega
  have hcn : c ≤ n := by omega
  have hrot := gammaFree_map_rotateClockwise_hom (strandIso q n c hcn) (strandIso q n k hkn)
    (strandIso q n b hbn) (gammaFree_map_merge hq hcn hkn hbn)
  rw [gammaDualIso_strandIso, gammaDualIso_strandIso] at hrot
  apply ObjectProperty.hom_ext
  simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom]
  rw [gammaFree_map_merge hq hkn hln han, gammaFree_map_tagUpR hq (by omega) hc han hcn,
    gammaFree_map_whiskerLeft_hom (strandIso q n k hkn) (strandIso q n l hln)
      (strandDualIso q n b hbn) (gammaFree_map_tagUpR hq hl (by omega) hln hbn), hrot]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← gammaTensorIso_strandIso,
    reassoc_of% qExtMerge_comp_qExtTagUp_eq_rotateClockwise hq ha hb hn]

/-- $\Gamma_n$ respects the mirror image of **Relation (2.7) (`eq:tag-migration`)**: a left tag on
$(k + l)^+$ migrates across the merge vertex to the strand $k^+$. -/
theorem gammaFree_map_tag_migration_mirror (hq : q - q⁻¹ ≠ 0) {n k l a b c : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hc : 0 < c) (ha : k + l = a) (hb : l + c = b) (hn : a + c = n) :
    (gammaFree K q n).map (FreeSpider.merge K n k l a ≫ FreeSpider.tagUpL K n a c) =
      (gammaFree K q n).map (FreeSpider.tagUpL K n k b ▷ FreeSpider.strandObj K n l ≫
        rotateCounterclockwise (FreeSpider.merge K n l c b)) := by
  have hkn : k ≤ n := by omega
  have hln : l ≤ n := by omega
  have han : a ≤ n := by omega
  have hbn : b ≤ n := by omega
  have hcn : c ≤ n := by omega
  have hrot := gammaFree_map_rotateCounterclockwise_hom (strandIso q n c hcn)
    (strandIso q n l hln) (strandIso q n b hbn) (gammaFree_map_merge hq hln hcn hbn)
  rw [gammaDualIso_strandIso, gammaDualIso_strandIso] at hrot
  apply ObjectProperty.hom_ext
  simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom]
  rw [gammaFree_map_merge hq hkn hln han, gammaFree_map_tagUpL (by omega) hc han hcn,
    gammaFree_map_whiskerRight_hom (strandIso q n k hkn) (strandDualIso q n b hbn)
      (strandIso q n l hln) (gammaFree_map_tagUpL hk (by omega) hkn hbn), hrot]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← gammaTensorIso_strandIso,
    reassoc_of% qExtMerge_comp_qExtTagUp_eq_rotateCounterclockwise hq ha hb hn]

end TagMigration

end Papers.arxiv_1210_6437
