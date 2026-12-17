/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.MainEquivalence
public import Papers.arxiv_1210_6437.YangBaxter

public import TauCeti.KnotTheory.Jimbo.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The $R$-Matrix on $\mathbb{C}_q^n \otimes \mathbb{C}_q^n$

The braiding of the vector representation $V = \mathbb{C}_q^n$ of $U_q(\mathfrak{sl}_n)$ with
itself (§6.2). In the basis $e_a \otimes e_b$ of $V \otimes V$ the Hecke generator $\tilde{R}$
is Jimbo's matrix

* $e_a \otimes e_a \mapsto q\, e_a \otimes e_a$,
* $e_a \otimes e_b \mapsto e_b \otimes e_a$ for $a < b$,
* $e_a \otimes e_b \mapsto e_b \otimes e_a + (q - q^{-1})\, e_a \otimes e_b$ for $a > b$.

This matrix is the definition of $\tilde{R}$, for every $q$; for $q \ne 0$ it is
`TauCeti.KnotTheory.jimboGenerator` on words of length two. The braiding is
$\beta_{V, V} = q^{-1/n} \tilde{R}$.

## Main definitions

* `heckeRLinear`, `heckeR`: the Hecke generator $\tilde{R}$ as a linear map, defined by the matrix
  above, and as a morphism of $U_q(\mathfrak{sl}_n)$-modules.
* `heckeRIso`, `jimboRIso`: for $q \ne 0$, the Hecke generator and the normalized $R$-matrix as
  isomorphisms.
* `jimboR`: the normalized $R$-matrix $v^{-1} \tilde{R}$ for a scalar $v$ (in §6.2, $v^n = q$).

## Main results

* `heckeR_tmul_basis`: the matrix of $\tilde{R}$, which holds for every $q$ by definition.
* `heckeRLinear_eq_conj_jimboGenerator`: for $q \ne 0$, $\tilde{R}$ is the library operator
  `TauCeti.KnotTheory.jimboGenerator`.
* `heckeR_eq_smul_id_sub_rungE_comp_rungF`: for $q \ne 0$, $\tilde{R} = q - F E$, where $E$ and
  $F$ are the rungs through $\bigwedge_q^0 \otimes \bigwedge_q^2$ (Lemma 6.2.2 for $k = l = 1$);
  equivalently $\tilde{R} = q - M' M$ (`heckeR_eq_smul_id_sub_qExtMerge_comp_qExtSplit`). This is
  a comparison of matrices, and it fails at $q = 0$. It is also what makes $\tilde{R}$ a morphism
  of modules when $q - q^{-1} \ne 0$; when $q - q^{-1} = 0$ the modules carry the action through
  the counit and every linear map is a morphism.
* `heckeR_comp_self`, `heckeR_sub_comp_heckeR_add`: for $q \ne 0$, the Hecke relation
  $(\tilde{R} - q)(\tilde{R} + q^{-1}) = 0$, from `TauCeti.KnotTheory.jimboGenerator_mul_self`.
* `qExtSplit_comp_heckeR`, `comp_heckeR_of_comp_qExtMerge_eq_zero`: $\tilde{R}$ acts by $-q^{-1}$
  on $\bigwedge_q^2 \mathbb{C}_q^n$ (for $q - q^{-1} \ne 0$) and by $q$ on
  $S_q^2 \mathbb{C}_q^n = \ker M$ (for $q \ne 0$); hence `jimboR` acts by $-q^{-1-1/n}$ and
  $q^{1-1/n}$ (`qExtSplit_comp_jimboR`, `comp_jimboR_of_comp_qExtMerge_eq_zero`).
* `heckeR_braid`, `jimboR_braid`: for $q \ne 0$, the Yang–Baxter equation, from
  `TauCeti.KnotTheory.jimboGenerator_braid`.

`IsHeckeYangBaxter` records the two properties of an operator on $V \otimes V$ used downstream:
the Yang–Baxter equation and that $\tilde{R}$ is a linear combination of it and the identity. Both
the normalized $R$-matrix and its inverse satisfy it (`isHeckeYangBaxter_jimboRIso`,
`isHeckeYangBaxter_jimboRIso_symm`), which is what lets statements about the braiding with a
strand on the left and on the right be proved once.

In the proof of Theorem 6.2.1 this file supplies the braiding on the generating object
$\mathbb{C}_q^n$ of $\mathcal{R}ep(\mathrm{SL}_n)$; `BraidingAntisym` and `BraidingFund` extend it
to the exterior powers.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

section JimboRMatrix

variable {K : Type u} [Field K] {q : K}

/-- Standard basis vector $e_a \in \mathbb{C}_q^n$ (`fundObj K q n 1`) for $a : \mathrm{Fin}\,
n$. -/
def fundOneVec {n : ℕ} (a : Fin n) : fundObj K q n 1 :=
  fundVec {a}

/-- The basis vector $e_a$ of $\mathbb{C}_q^n$ is the basis vector $x_{\{a\}}$ of
$\bigwedge_q^1$. -/
theorem fundOneVec_def {n : ℕ} (a : Fin n) :
    fundOneVec (q := q) a = fundVec {a} := by rfl

private theorem invCount_singleton_singleton {n : ℕ} (a b : Fin n) :
    invCount ({a} : Finset (Fin n)) {b} = if a < b then 1 else 0 := by
  rw [invCount_eq_sum, sum_singleton, Finset.filter_singleton]
  by_cases h : a < b <;> simp [h]

/-! ### Bases -/

/-- The singletons are the one-element subsets. -/
private def singletonEquiv (n : ℕ) : Fin n ≃ powersetCard 1 (univ : Finset (Fin n)) :=
  Equiv.ofBijective (fun a ↦ ⟨{a}, mem_powersetCard_univ.mpr (card_singleton a)⟩)
    ⟨fun _ _ h ↦ Finset.singleton_injective (congrArg Subtype.val h), fun S ↦
      (Finset.card_eq_one.mp (mem_powersetCard_univ.mp S.property)).imp fun _ h ↦
        Subtype.ext h.symm⟩

/-- The basis $(e_a)_a$ of $\mathbb{C}_q^n$. -/
def fundOneBasis (q : K) (n : ℕ) : Module.Basis (Fin n) K ↑(fundObj K q n 1) :=
  (fundBasis q n 1).reindex (singletonEquiv n).symm

/-- The vectors of the basis `fundOneBasis` are the vectors $e_a$. -/
@[simp]
theorem fundOneBasis_apply {n : ℕ} (a : Fin n) :
    fundOneBasis q n a = fundOneVec a := by
  rw [fundOneBasis, Module.Basis.reindex_apply, Equiv.symm_symm, fundBasis_apply]
  rfl

/-- The basis $(e_{w_0} \otimes e_{w_1})_w$ of $\mathbb{C}_q^n \otimes \mathbb{C}_q^n$, indexed
by the words of length two. -/
def fundOneTensorBasis (q : K) (n : ℕ) :
    Module.Basis (Fin 2 → Fin n) K ↑(fundObj K q n 1 ⊗ fundObj K q n 1) :=
  (FiniteHopfModuleCat.tmulBasis (fundOneBasis q n) (fundOneBasis q n)).reindex
    (finTwoArrowEquiv (Fin n)).symm

/-- The vectors of the basis `fundOneTensorBasis` are the vectors $e_{w_0} \otimes e_{w_1}$. -/
theorem fundOneTensorBasis_apply {n : ℕ} (w : Fin 2 → Fin n) :
    fundOneTensorBasis q n w = FiniteHopfModuleCat.tmul (fundOneVec (w 0)) (fundOneVec (w 1)) := by
  -- `finTwoArrowEquiv` evaluates a function on `Fin 2` at `0` and `1` by definition; restating
  -- it as a pair lets `tmulBasis_apply` fire.
  rw [fundOneTensorBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    show finTwoArrowEquiv (Fin n) w = (w 0, w 1) from rfl,
    FiniteHopfModuleCat.tmulBasis_apply, fundOneBasis_apply, fundOneBasis_apply]

/-- A word of length three is the triple of its letters. -/
private def finThreeArrowEquiv (α : Type*) : (Fin 3 → α) ≃ α × α × α where
  toFun w := (w 0, w 1, w 2)
  invFun := fun (a, b, c) ↦ ![a, b, c]
  left_inv w := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- The basis $(e_{w_0} \otimes (e_{w_1} \otimes e_{w_2}))_w$ of the three-fold tensor power of
$\mathbb{C}_q^n$, indexed by the words of length three. -/
private def fundOneTensorBasis₃ (q : K) (n : ℕ) :
    Module.Basis (Fin 3 → Fin n) K
      ↑(fundObj K q n 1 ⊗ (fundObj K q n 1 ⊗ fundObj K q n 1)) :=
  (FiniteHopfModuleCat.tmulBasis (fundOneBasis q n)
    (FiniteHopfModuleCat.tmulBasis (fundOneBasis q n) (fundOneBasis q n))).reindex
    (finThreeArrowEquiv (Fin n)).symm

private theorem fundOneTensorBasis₃_apply {n : ℕ} (w : Fin 3 → Fin n) :
    fundOneTensorBasis₃ q n w = FiniteHopfModuleCat.tmul (fundOneVec (w 0))
      (FiniteHopfModuleCat.tmul (fundOneVec (w 1)) (fundOneVec (w 2))) := by
  -- `finThreeArrowEquiv` evaluates a function on `Fin 3` at `0`, `1` and `2` by definition;
  -- restating it as a triple lets `tmulBasis_apply` fire.
  rw [fundOneTensorBasis₃, Module.Basis.reindex_apply, Equiv.symm_symm,
    show finThreeArrowEquiv (Fin n) w = (w 0, w 1, w 2) from rfl,
    FiniteHopfModuleCat.tmulBasis_apply, FiniteHopfModuleCat.tmulBasis_apply, fundOneBasis_apply,
    fundOneBasis_apply, fundOneBasis_apply]

/-! ### The Hecke generator -/

/-- The Hecke generator $\tilde{R}$ on $\mathbb{C}_q^n \otimes \mathbb{C}_q^n$ as a linear map,
defined for every $q$ by Jimbo's matrix in the basis $e_a \otimes e_b$ (`fundOneTensorBasis`):
it sends $e_a \otimes e_a$ to $q\, e_a \otimes e_a$, sends $e_a \otimes e_b$ to
$e_b \otimes e_a$ for $a < b$, and to $e_b \otimes e_a + (q - q^{-1})\, e_a \otimes e_b$ for
$a > b$ (`heckeRLinear_tmul`). For $q \ne 0$ it is `TauCeti.KnotTheory.jimboGenerator` on words
of length two (`heckeRLinear_eq_conj_jimboGenerator`). -/
def heckeRLinear (q : K) (n : ℕ) :
    Module.End K ↑(fundObj K q n 1 ⊗ fundObj K q n 1) :=
  (fundOneTensorBasis q n).constr K fun w ↦
    if w 0 = w 1 then q • fundOneTensorBasis q n w
    else if w 0 < w 1 then fundOneTensorBasis q n (w ∘ Equiv.swap 0 1)
    else fundOneTensorBasis q n (w ∘ Equiv.swap 0 1) + (q - q⁻¹) • fundOneTensorBasis q n w

/-- The Hecke generator on a basis vector, in terms of words: the letters are exchanged, with
the coefficients of Jimbo's $R$-matrix. -/
private theorem heckeRLinear_basis (q : K) {n : ℕ} (w : Fin 2 → Fin n) :
    heckeRLinear q n (fundOneTensorBasis q n w) =
    if w 0 = w 1 then q • fundOneTensorBasis q n w
    else if w 0 < w 1 then fundOneTensorBasis q n (w ∘ Equiv.swap 0 1)
    else fundOneTensorBasis q n (w ∘ Equiv.swap 0 1) +
      (q - q⁻¹) • fundOneTensorBasis q n w := by
  rw [heckeRLinear, Module.Basis.constr_basis]

/-- The matrix of the Hecke generator in the basis $e_a \otimes e_b$, for every $q$. -/
theorem heckeRLinear_tmul (q : K) {n : ℕ} (a b : Fin n) :
    heckeRLinear q n (FiniteHopfModuleCat.tmul (fundOneVec a) (fundOneVec b)) =
    if a = b then
      q • FiniteHopfModuleCat.tmul (fundOneVec a) (fundOneVec a)
    else if a < b then
      FiniteHopfModuleCat.tmul (fundOneVec b) (fundOneVec a)
    else
      FiniteHopfModuleCat.tmul (fundOneVec b) (fundOneVec a) +
        (q - q⁻¹) • FiniteHopfModuleCat.tmul (fundOneVec a) (fundOneVec b) := by
  have h := heckeRLinear_basis q ![a, b]
  simp only [fundOneTensorBasis_apply, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h]
  split_ifs with hab
  · rw [hab]
  · rfl
  · rfl

/-- For $q \ne 0$ the Hecke generator is Jimbo's $R$-matrix
`TauCeti.KnotTheory.jimboGenerator` at the unit $q$, on the two strands of the words of length
two, transported along the basis $e_a \otimes e_b$. -/
theorem heckeRLinear_eq_conj_jimboGenerator (hq : q ≠ 0) (n : ℕ) :
    heckeRLinear q n = (fundOneTensorBasis q n).repr.symm.conj
      (KnotTheory.jimboGenerator (Units.mk0 q hq) 0 1) := by
  refine (fundOneTensorBasis q n).ext fun w ↦ ?_
  rw [heckeRLinear_basis, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
    Module.Basis.repr_self, KnotTheory.jimboGenerator_single_one]
  split_ifs <;> simp [sub_smul]

/-- The Hecke relation $\tilde{R}^2 = (q - q^{-1}) \tilde{R} + 1$ for the linear map, for
$q \ne 0$, from `TauCeti.KnotTheory.jimboGenerator_mul_self`. -/
theorem heckeRLinear_mul_self (hq : q ≠ 0) (n : ℕ) :
    heckeRLinear q n * heckeRLinear q n = (q - q⁻¹) • heckeRLinear q n + 1 := by
  rw [heckeRLinear_eq_conj_jimboGenerator hq, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp,
    ← Module.End.mul_eq_comp,
    KnotTheory.jimboGenerator_mul_self _ (by decide), map_add, map_smul, Module.End.one_eq_id,
    LinearEquiv.conj_id]
  simp [Module.End.one_eq_id]

/-! ### The rungs through $\bigwedge_q^0 \otimes \bigwedge_q^2$ -/

/-- The composite $M' \circ M$ on $\bigwedge_q^1 \otimes \bigwedge_q^1$ is the composite of rungs
$F \circ E$ through $\bigwedge_q^0 \otimes \bigwedge_q^2$. -/
theorem qExtMerge_comp_qExtSplit_one_one (n : ℕ) :
    qExtMerge q n 1 1 2 ≫ qExtSplit q n 2 1 1 =
      qExtRungE q n 1 1 1 0 2 ≫ qExtRungF q n 1 0 2 1 1 := by
  rw [qExtRungE, qExtRungF, qExtSplit_zero_left, qExtMerge_zero_left]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight,
    inv_hom_whiskerRight, Category.id_comp]
  monoidal

/-- The comultiplication $\bigwedge_q^2 \to \bigwedge_q^1 \otimes \bigwedge_q^1$ on $x_{\{a, b\}}$
is $-(-q)^{-\ell(b, a)} e_a \otimes e_b - (-q)^{-\ell(a, b)} e_b \otimes e_a$. -/
private theorem qExtSplit_one_one_fundVec_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (qExtSplit q n 2 1 1).hom.hom (fundVec ({a} ∪ {b})) =
      -((-q) ^ (-(invCount ({b} : Finset (Fin n)) {a} : ℤ)) •
          FiniteHopfModuleCat.tmul (fundOneVec a) (fundOneVec b) +
        (-q) ^ (-(invCount ({a} : Finset (Fin n)) {b} : ℤ)) •
          FiniteHopfModuleCat.tmul (fundOneVec b) (fundOneVec a)) := by
  have hea : (insert a ({b} : Finset (Fin n))).erase a = {b} :=
    erase_insert fun hm ↦ hab (mem_singleton.mp hm)
  have heb : (insert a ({b} : Finset (Fin n))).erase b = {a} := by
    rw [insert_eq, union_comm, ← insert_eq,
      erase_insert fun hm ↦ hab (mem_singleton.mp hm).symm]
  rw [fundOneVec_def, fundOneVec_def, ← insert_eq,
    qExtSplit_one_left_fundVec (show 1 + 1 = 2 from rfl), pow_one,
    sum_insert fun hm ↦ hab (mem_singleton.mp hm), sum_singleton, hea, heb, neg_one_smul]

/-- Basis action of the composite $F E$ of rungs through $\bigwedge_q^0 \otimes \bigwedge_q^2$
on $e_a \otimes e_b$. -/
theorem qExtRungEF_one_one_basis (hq : q ≠ 0) {n : ℕ} (a b : Fin n) :
    (qExtRungE q n 1 1 1 0 2 ≫ qExtRungF q n 1 0 2 1 1).hom.hom
      (FiniteHopfModuleCat.tmul (fundOneVec a) (fundOneVec b)) =
    if a = b then 0
    else if a < b then
      q • FiniteHopfModuleCat.tmul (fundOneVec a) (fundOneVec b) -
        FiniteHopfModuleCat.tmul (fundOneVec b) (fundOneVec a)
    else
      q⁻¹ • FiniteHopfModuleCat.tmul (fundOneVec a) (fundOneVec b) -
        FiniteHopfModuleCat.tmul (fundOneVec b) (fundOneVec a) := by
  have hmq0 : (-q : K) ≠ 0 := neg_ne_zero.mpr hq
  have hM := qExtMerge_fundVec (q := q) (show 1 + 1 = 2 from rfl) (S := {a}) (T := {b})
    (.inl (card_singleton a))
  rw [← fundOneVec_def, ← fundOneVec_def] at hM
  rw [← qExtMerge_comp_qExtSplit_one_one, FiniteHopfModuleCat.comp_hom_hom_apply, hM]
  by_cases hab : a = b
  · subst hab
    simp
  · have hd : Disjoint ({a} : Finset (Fin n)) {b} := disjoint_singleton.mpr hab
    simp only [hd, hab, ↓reduceIte, FiniteHopfModuleCat.hom_hom_smul,
      qExtSplit_one_one_fundVec_pair hab, invCount_singleton_singleton]
    by_cases hlt : a < b
    · simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte, Nat.cast_one, Nat.cast_zero, neg_zero,
        zpow_zero, zpow_neg_one, pow_one, one_smul, smul_neg, smul_add, smul_smul,
        mul_inv_cancel₀ hmq0]
      module
    · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
      simp only [hlt, hgt, ↓reduceIte, Nat.cast_one, Nat.cast_zero, neg_zero, zpow_zero,
        zpow_neg_one, pow_zero, one_smul, inv_neg, neg_smul]
      module

/-- For $q \ne 0$ Jimbo's matrix is the linear map underlying $q - F E$, where $E$ and $F$ are
the rungs through $\bigwedge_q^0 \otimes \bigwedge_q^2$: a comparison of the two sides on the
basis vectors $e_a \otimes e_b$. -/
private theorem heckeRLinear_apply (hq : q ≠ 0) (n : ℕ)
    (x : ↑(fundObj K q n 1 ⊗ fundObj K q n 1)) :
    heckeRLinear q n x =
      (q • 𝟙 _ - (qExtRungE q n 1 1 1 0 2 ≫ qExtRungF q n 1 0 2 1 1)).hom.hom x := by
  refine (FiniteHopfModuleCat.hom_hom_apply_eq_of_basis (fundOneTensorBasis q n) _ _
    (fun w ↦ ?_) x).symm
  rw [fundOneTensorBasis_apply, heckeRLinear_tmul,
    FiniteHopfModuleCat.sub_hom_hom_apply, FiniteHopfModuleCat.smul_hom_hom_apply,
    FiniteHopfModuleCat.id_hom_hom_apply, qExtRungEF_one_one_basis hq]
  split_ifs with hab hlt
  · rw [hab, sub_zero]
  · abel
  · rw [sub_smul]; abel

/-- Jimbo's matrix commutes with the action of $U_q(\mathfrak{sl}_n)$. For $q - q^{-1} \ne 0$
this holds because the matrix is that of $q - F E$, a composite of module maps; for
$q - q^{-1} = 0$ the action is through the counit, so every linear map commutes with it. -/
private theorem heckeRLinear_smul (q : K) (n : ℕ) (a : UqSl K q n)
    (x : ↑(fundObj K q n 1 ⊗ fundObj K q n 1)) :
    heckeRLinear q n (a • x) = a • heckeRLinear q n x := by
  have hc (hq : q - q⁻¹ = 0) :
      IsCounitAction K (UqSl K q n) ↑(fundObj K q n 1 ⊗ fundObj K q n 1) :=
    ((QExtMod.isCounitAction hq n 1).tensor (QExtMod.isCounitAction hq n 1)).of_linearEquiv
      (fundObjTensorEquiv q n 1 1)
  refine uqSl_linear_of_ne (heckeRLinear q n) hc hc (fun hq a x ↦ ?_) a x
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [heckeRLinear_apply hq0, heckeRLinear_apply hq0, map_smul]

/-- The Hecke generator $\tilde{R}$ on $\mathbb{C}_q^n \otimes \mathbb{C}_q^n$, for every $q$:
the morphism of $U_q(\mathfrak{sl}_n)$-modules whose underlying linear map is Jimbo's matrix
`heckeRLinear`, namely $e_a \otimes e_a \mapsto q\, e_a \otimes e_a$,
$e_a \otimes e_b \mapsto e_b \otimes e_a$ for $a < b$ and
$e_a \otimes e_b \mapsto e_b \otimes e_a + (q - q^{-1})\, e_a \otimes e_b$ for $a > b$
(`heckeR_tmul_basis`). That it is a ladder, $\tilde{R} = q - F E$, is the theorem
`heckeR_eq_smul_id_sub_rungE_comp_rungF`. The braiding of §6.2 is $q^{-1/n} \tilde{R}$
(`jimboR`). -/
def heckeR (q : K) (n : ℕ) :
    fundObj K q n 1 ⊗ fundObj K q n 1 ⟶ fundObj K q n 1 ⊗ fundObj K q n 1 :=
  ObjectProperty.homMk (HopfModuleCat.ofHom
    { toFun := heckeRLinear q n
      map_add' := map_add _
      map_smul' := heckeRLinear_smul q n })

/-- The linear map underlying the Hecke generator is `heckeRLinear`. -/
theorem heckeR_hom_hom_apply (q : K) (n : ℕ)
    (x : ↑(fundObj K q n 1 ⊗ fundObj K q n 1)) :
    (heckeR q n).hom.hom x = heckeRLinear q n x := by
  rfl

/-- The matrix of the Hecke generator `heckeR` in the basis $e_a \otimes e_b$, for every $q$:
this is its definition. -/
theorem heckeR_tmul_basis (q : K) {n : ℕ} (a b : Fin n) :
    (heckeR q n).hom.hom
      (FiniteHopfModuleCat.tmul (fundOneVec a) (fundOneVec b)) =
    if a = b then
      q • FiniteHopfModuleCat.tmul (fundOneVec a) (fundOneVec a)
    else if a < b then
      FiniteHopfModuleCat.tmul (fundOneVec b) (fundOneVec a)
    else
      FiniteHopfModuleCat.tmul (fundOneVec b) (fundOneVec a) +
        (q - q⁻¹) • FiniteHopfModuleCat.tmul (fundOneVec a) (fundOneVec b) := by
  rw [heckeR_hom_hom_apply, heckeRLinear_tmul]

/-- **Lemma 6.2.2 (`le:standardbraid`)**, the case $k = l = 1$ for the unnormalized matrix: for
$q \ne 0$ Jimbo's matrix is a ladder, $\tilde{R} = q - F E$, where $E$ and $F$ are the rungs
`qExtRungE`, `qExtRungF` through $\bigwedge_q^0 \otimes \bigwedge_q^2$. The hypothesis is
needed: at $q = 0$ the right-hand side vanishes on $e_a \otimes e_b$ for $a < b$, which
$\tilde{R}$ sends to $e_b \otimes e_a$. -/
theorem heckeR_eq_smul_id_sub_rungE_comp_rungF (hq : q ≠ 0) (n : ℕ) :
    heckeR q n = q • 𝟙 _ - (qExtRungE q n 1 1 1 0 2 ≫ qExtRungF q n 1 0 2 1 1) :=
  FiniteHopfModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    rw [heckeR_hom_hom_apply, heckeRLinear_apply hq]

/-- The Hecke generator in terms of the multiplication and comultiplication of the quantum
exterior algebra: $\tilde{R} = q - M' M$ for $q \ne 0$. -/
theorem heckeR_eq_smul_id_sub_qExtMerge_comp_qExtSplit (hq : q ≠ 0) (n : ℕ) :
    heckeR q n = q • 𝟙 _ - (qExtMerge q n 1 1 2 ≫ qExtSplit q n 2 1 1) := by
  rw [heckeR_eq_smul_id_sub_rungE_comp_rungF hq, qExtMerge_comp_qExtSplit_one_one]

/-- The Hecke relation $\tilde{R}^2 = (q - q^{-1}) \tilde{R} + 1$, for $q \ne 0$. -/
theorem heckeR_comp_self (hq : q ≠ 0) (n : ℕ) :
    heckeR q n ≫ heckeR q n = (q - q⁻¹) • heckeR q n + 𝟙 _ :=
  FiniteHopfModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    simp only [FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.add_hom_hom_apply,
      FiniteHopfModuleCat.smul_hom_hom_apply, FiniteHopfModuleCat.id_hom_hom_apply,
      heckeR_hom_hom_apply]
    exact LinearMap.congr_fun (heckeRLinear_mul_self hq n) x

/-- The Hecke relation $(\tilde{R} - q)(\tilde{R} + q^{-1}) = 0$: the eigenvalues of the Hecke
generator are $q$ and $-q^{-1}$. -/
theorem heckeR_sub_comp_heckeR_add (hq : q ≠ 0) (n : ℕ) :
    (heckeR q n - q • 𝟙 _) ≫ (heckeR q n + q⁻¹ • 𝟙 _) = 0 := by
  simp only [Preadditive.sub_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id, heckeR_comp_self hq]
  match_scalars
  · ring
  · rw [mul_neg, inv_mul_cancel₀ hq, add_neg_cancel]

/-- The Hecke generator acts by $-q^{-1}$ on $\bigwedge_q^2 \mathbb{C}_q^n$, embedded in
$\mathbb{C}_q^n \otimes \mathbb{C}_q^n$ by the comultiplication. -/
theorem qExtSplit_comp_heckeR (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    qExtSplit q n 2 1 1 ≫ heckeR q n = (-q⁻¹) • qExtSplit q n 2 1 1 := by
  rw [heckeR_eq_smul_id_sub_qExtMerge_comp_qExtSplit (ne_zero_of_sub_inv_ne_zero hq),
    Preadditive.comp_sub, Linear.comp_smul,
    Category.comp_id, ← Category.assoc, qExtSplit_comp_qExtMerge hq (show 1 + 1 = 2 from rfl),
    Linear.smul_comp, Category.id_comp, ← sub_smul,
    ← qBinom_natCast_of_ne_zero (ne_zero_of_sub_inv_ne_zero hq), qBinom_one_right hq,
    Nat.cast_ofNat, quantumInteger_two hq]
  congr 1
  ring

/-- The Hecke generator acts by $q$ on the quantum symmetric square
$S_q^2 \mathbb{C}_q^n \subset \mathbb{C}_q^n \otimes \mathbb{C}_q^n$, the kernel of the
multiplication $M$. -/
theorem comp_heckeR_of_comp_qExtMerge_eq_zero (hq : q ≠ 0) {n : ℕ}
    {X : FiniteHopfModuleCat K (UqSl K q n)} (f : X ⟶ fundObj K q n 1 ⊗ fundObj K q n 1)
    (hf : f ≫ qExtMerge q n 1 1 2 = 0) : f ≫ heckeR q n = q • f := by
  rw [heckeR_eq_smul_id_sub_qExtMerge_comp_qExtSplit hq, Preadditive.comp_sub, Linear.comp_smul,
    Category.comp_id, ← Category.assoc, hf, Limits.zero_comp, sub_zero]

/-- For $q \ne 0$ the Hecke generator is invertible, with inverse $\tilde{R} - (q - q^{-1})$.
At $q = 0$ it is not: $\tilde{R}(e_a \otimes e_a) = 0$. -/
def heckeRIso (hq : q ≠ 0) (n : ℕ) :
    fundObj K q n 1 ⊗ fundObj K q n 1 ≅ fundObj K q n 1 ⊗ fundObj K q n 1 where
  hom := heckeR q n
  inv := heckeR q n - (q - q⁻¹) • 𝟙 _
  hom_inv_id := by
    rw [Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, heckeR_comp_self hq]
    abel
  inv_hom_id := by
    rw [Preadditive.sub_comp, Linear.smul_comp, Category.id_comp, heckeR_comp_self hq]
    abel

/-- The morphism underlying `heckeRIso` is the Hecke generator. -/
theorem heckeRIso_hom (hq : q ≠ 0) (n : ℕ) : (heckeRIso hq n).hom = heckeR q n := by rfl

/-! ### The normalized $R$-matrix -/

/-- The normalized $R$-matrix $v^{-1} \tilde{R}$ on $\mathbb{C}_q^n \otimes \mathbb{C}_q^n$ for
a scalar $v \in K^\times$. For $v^n = q$ this is the braiding
$\beta_{\mathbb{C}_q^n, \mathbb{C}_q^n} = q^{-1/n} \tilde{R}$ of §6.2. -/
def jimboR (q : K) (v : Kˣ) (n : ℕ) :
    fundObj K q n 1 ⊗ fundObj K q n 1 ⟶ fundObj K q n 1 ⊗ fundObj K q n 1 :=
  (v⁻¹ : K) • heckeR q n

/-- The normalized $R$-matrix is $v^{-1}$ times the Hecke generator. -/
theorem jimboR_def (q : K) (v : Kˣ) (n : ℕ) :
    jimboR q v n = (v⁻¹ : K) • heckeR q n := by rfl

/-- The normalized $R$-matrix acts by $-v^{-1} q^{-1}$ on $\bigwedge_q^2 \mathbb{C}_q^n$; for
$v^n = q$ this is the eigenvalue $-q^{-1-1/n}$ of Lemma 6.2.2. -/
theorem qExtSplit_comp_jimboR (hq : q - q⁻¹ ≠ 0) (v : Kˣ) (n : ℕ) :
    qExtSplit q n 2 1 1 ≫ jimboR q v n = (-((v⁻¹ : K) * q⁻¹)) • qExtSplit q n 2 1 1 := by
  rw [jimboR, Linear.comp_smul, qExtSplit_comp_heckeR hq, smul_smul, mul_neg]

/-- The normalized $R$-matrix acts by $v^{-1} q$ on the quantum symmetric square
$S_q^2 \mathbb{C}_q^n = \ker M$; for $v^n = q$ this is the eigenvalue $q^{1-1/n}$ of
Lemma 6.2.2. -/
theorem comp_jimboR_of_comp_qExtMerge_eq_zero (hq : q ≠ 0) (v : Kˣ) {n : ℕ}
    {X : FiniteHopfModuleCat K (UqSl K q n)} (f : X ⟶ fundObj K q n 1 ⊗ fundObj K q n 1)
    (hf : f ≫ qExtMerge q n 1 1 2 = 0) : f ≫ jimboR q v n = ((v⁻¹ : K) * q) • f := by
  rw [jimboR, Linear.comp_smul, comp_heckeR_of_comp_qExtMerge_eq_zero hq f hf, smul_smul]

/-- The normalized $R$-matrix as an isomorphism, for $q \ne 0$. -/
def jimboRIso (hq : q ≠ 0) (v : Kˣ) (n : ℕ) :
    fundObj K q n 1 ⊗ fundObj K q n 1 ≅ fundObj K q n 1 ⊗ fundObj K q n 1 where
  hom := jimboR q v n
  inv := (v : K) • (heckeRIso hq n).inv
  hom_inv_id := by
    rw [jimboR, Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ v.ne_zero,
      one_smul, ← heckeRIso_hom hq, Iso.hom_inv_id]
  inv_hom_id := by
    rw [jimboR, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ v.ne_zero,
      one_smul, ← heckeRIso_hom hq, Iso.inv_hom_id]

/-- The morphism underlying `jimboRIso` is the normalized $R$-matrix. -/
theorem jimboRIso_hom (hq : q ≠ 0) (v : Kˣ) (n : ℕ) :
    (jimboRIso hq v n).hom = jimboR q v n := by rfl

/-! ### The Yang–Baxter equation -/

/-- The Hecke generator on the first two factors of the three-fold tensor power is Jimbo's
$R$-matrix on the first two letters of a word. -/
private theorem heckeR_whiskerRight_apply (hq : q ≠ 0) (n : ℕ)
    (x : ↑(fundObj K q n 1 ⊗ (fundObj K q n 1 ⊗ fundObj K q n 1))) :
    (α_ (fundObj K q n 1) (fundObj K q n 1) (fundObj K q n 1)).hom.hom.hom
        ((heckeR q n ▷ fundObj K q n 1).hom.hom
          ((α_ (fundObj K q n 1) (fundObj K q n 1) (fundObj K q n 1)).inv.hom.hom x)) =
      (fundOneTensorBasis₃ q n).repr.symm
        (KnotTheory.jimboGenerator (Units.mk0 q hq) 0 1 ((fundOneTensorBasis₃ q n).repr x)) := by
  refine FiniteHopfModuleCat.hom_hom_apply_eq_of_basis (fundOneTensorBasis₃ q n)
    ((α_ _ _ _).inv ≫ heckeR q n ▷ _ ≫ (α_ _ _ _).hom)
    ((fundOneTensorBasis₃ q n).repr.symm.conj (KnotTheory.jimboGenerator (Units.mk0 q hq) 0 1))
    (fun w ↦ ?_) x
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, Module.Basis.repr_self,
    KnotTheory.jimboGenerator_single_one]
  simp only [FiniteHopfModuleCat.comp_hom_hom_apply, fundOneTensorBasis₃_apply,
    FiniteHopfModuleCat.associator_inv_hom_hom_tmul,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul, heckeR_tmul_basis]
  split_ifs with hab hlt
  · simp [fundOneTensorBasis₃_apply, hab]
  · simp [fundOneTensorBasis₃_apply, Equiv.swap_apply_of_ne_of_ne]
  · simp only [fundOneTensorBasis₃_apply, Equiv.swap_apply_of_ne_of_ne, map_add, map_smul,
      Module.Basis.repr_symm_single_one, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, ne_eq, Fin.reduceEq, not_false_eq_true, Units.val_mk0,
      Units.val_inv_eq_inv_val, FiniteHopfModuleCat.add_tmul, FiniteHopfModuleCat.smul_tmul,
      FiniteHopfModuleCat.hom_hom_smul, FiniteHopfModuleCat.associator_hom_hom_hom_tmul]

/-- The Hecke generator on the last two factors of the three-fold tensor power is Jimbo's
$R$-matrix on the last two letters of a word. -/
private theorem heckeR_whiskerLeft_apply (hq : q ≠ 0) (n : ℕ)
    (x : ↑(fundObj K q n 1 ⊗ (fundObj K q n 1 ⊗ fundObj K q n 1))) :
    (fundObj K q n 1 ◁ heckeR q n).hom.hom x =
      (fundOneTensorBasis₃ q n).repr.symm
        (KnotTheory.jimboGenerator (Units.mk0 q hq) 1 2 ((fundOneTensorBasis₃ q n).repr x)) := by
  refine FiniteHopfModuleCat.hom_hom_apply_eq_of_basis (fundOneTensorBasis₃ q n)
    (fundObj K q n 1 ◁ heckeR q n)
    ((fundOneTensorBasis₃ q n).repr.symm.conj (KnotTheory.jimboGenerator (Units.mk0 q hq) 1 2))
    (fun w ↦ ?_) x
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, Module.Basis.repr_self,
    KnotTheory.jimboGenerator_single_one]
  simp only [fundOneTensorBasis₃_apply, FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul,
    heckeR_tmul_basis]
  split_ifs with hab hlt
  · simp [fundOneTensorBasis₃_apply, hab]
  · simp [fundOneTensorBasis₃_apply, Equiv.swap_apply_of_ne_of_ne]
  · simp only [fundOneTensorBasis₃_apply, Equiv.swap_apply_of_ne_of_ne, map_add, map_smul,
      Module.Basis.repr_symm_single_one, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, ne_eq, Fin.reduceEq, not_false_eq_true, Units.val_mk0,
      Units.val_inv_eq_inv_val, FiniteHopfModuleCat.tmul_add, FiniteHopfModuleCat.tmul_smul]

/-- The Yang–Baxter equation for the Hecke generator, from the braid relation
`TauCeti.KnotTheory.jimboGenerator_braid` for Jimbo's $R$-matrix. -/
theorem heckeR_braid (hq : q ≠ 0) (n : ℕ) : IsYangBaxter (heckeR q n) :=
  FiniteHopfModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    simp only [FiniteHopfModuleCat.comp_hom_hom_apply, heckeR_whiskerRight_apply hq,
      heckeR_whiskerLeft_apply hq, LinearEquiv.apply_symm_apply]
    exact congrArg (fundOneTensorBasis₃ q n).repr.symm (LinearMap.congr_fun
      (KnotTheory.jimboGenerator_braid (ι := Fin n) (Units.mk0 q hq) (j := 0) (k := 1) (l := 2)
        (by decide) (by decide) (by decide)) ((fundOneTensorBasis₃ q n).repr x))

/-- The Yang–Baxter equation for the normalized $R$-matrix `jimboR`. -/
theorem jimboR_braid (hq : q ≠ 0) (v : Kˣ) (n : ℕ) : IsYangBaxter (jimboR q v n) := by
  unfold IsYangBaxter jimboR
  simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, smul_smul]
  exact congrArg (((v⁻¹ : K) * (v⁻¹ : K) * (v⁻¹ : K)) • ·) (heckeR_braid hq n)

/-! ### Yang–Baxter operators in the Hecke algebra -/

/-- An isomorphism `R` of $V \otimes V$, for $V = \mathbb{C}_q^n$, is a *Hecke Yang–Baxter
operator* if it satisfies the Yang–Baxter equation and the Hecke generator $\tilde{R}$ is a linear
combination of `R` and the identity. The normalized $R$-matrix `jimboRIso` and its inverse are the
two examples; they give the braiding of §6.2 and its inverse. -/
structure IsHeckeYangBaxter (n : ℕ)
    (R : fundObj K q n 1 ⊗ fundObj K q n 1 ≅ fundObj K q n 1 ⊗ fundObj K q n 1) : Prop where
  /-- The Yang–Baxter equation for `R`. -/
  isYangBaxter : IsYangBaxter R.hom
  /-- The Hecke generator is a linear combination of `R` and the identity. -/
  exists_heckeR_eq : ∃ a b : K, heckeR q n = a • R.hom + b • 𝟙 _

/-- The normalized $R$-matrix is a Hecke Yang–Baxter operator: $\tilde{R} = v \cdot R$. -/
theorem isHeckeYangBaxter_jimboRIso (hq : q ≠ 0) (v : Kˣ) (n : ℕ) :
    IsHeckeYangBaxter n (jimboRIso hq v n) where
  isYangBaxter := jimboR_braid hq v n
  exists_heckeR_eq := ⟨v, 0, by
    rw [jimboRIso_hom, jimboR_def, smul_smul, mul_inv_cancel₀ v.ne_zero, one_smul, zero_smul,
      add_zero]⟩

/-- The inverse of the normalized $R$-matrix is a Hecke Yang–Baxter operator:
$\tilde{R} = v^{-1} \cdot R^{-1} + (q - q^{-1})$. -/
theorem isHeckeYangBaxter_jimboRIso_symm (hq : q ≠ 0) (v : Kˣ) (n : ℕ) :
    IsHeckeYangBaxter n (jimboRIso hq v n).symm where
  isYangBaxter := (jimboR_braid hq v n).inv (R := jimboRIso hq v n)
  exists_heckeR_eq := ⟨(v⁻¹ : K), q - q⁻¹, by
    -- Unfold `jimboRIso` to its inverse morphism `v • (heckeR - (q - q⁻¹) • 𝟙)`
    change heckeR q n = (v⁻¹ : K) • (v : K) • (heckeR q n - (q - q⁻¹) • 𝟙 _) + _
    rw [smul_smul, inv_mul_cancel₀ v.ne_zero, one_smul, sub_add_cancel]⟩

end JimboRMatrix

end Papers.arxiv_1210_6437
