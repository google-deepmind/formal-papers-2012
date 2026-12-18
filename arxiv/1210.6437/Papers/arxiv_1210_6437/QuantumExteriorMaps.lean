/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumExteriorDeg

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The duality maps and ladder rungs of the quantum exterior algebra

Formalizes **Lemma 3.1.1 (`lem:slnmaps`)** of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`,
§3.1): the duality map $D_k$ is an isomorphism of $U_q(\mathfrak{sl}_n)$-modules. (The
multiplication $M_{k,l}$ and the comultiplication $M'_{k,l}$ are `qExtMerge` and `qExtSplit` in
`QuantumExteriorDeg.lean`.)

All morphisms are defined for all labels and are zero unless the labels are related as required:
- `qExtTagIso hq n k l h` $: \bigwedge_q^k \cong (\bigwedge_q^l)^*$ for `h : k + l = n`, the
  duality isomorphism $D_k$, with `qExtTagUp` its forward map and `qExtTagDown` its signed inverse;
- `qExtRungE`, `qExtRungF`, the ladder rungs, composites of a comultiplication and a
  multiplication.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

section GeneratingMapsEquiv

variable {K : Type*} [Field K] {q : K}

/-! ### Lemma 3.1.1 (`lem:slnmaps`), part 2: the duality isomorphism $D_k$ -/

/-- Subsets $S$, $T$ of $\{1, \dots, n\}$ with $|S| + |T| = n$ are disjoint if and only if $T$
is the complement of $S$. -/
private theorem disjoint_iff_eq_univ_sdiff {n : ℕ} {S T : Finset (Fin n)}
    (h : S.card + T.card = n) : Disjoint S T ↔ T = univ \ S := by
  constructor
  · intro hd
    apply Finset.eq_of_subset_of_card_le
    · intro x hxT; exact mem_sdiff.mpr ⟨mem_univ x, fun hxS ↦ Finset.disjoint_left.mp hd hxS hxT⟩
    · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
  · intro h; rw [h]; exact disjoint_sdiff_self_right

/-- The complement of a $k$-element subset of $\{1, \dots, n\}$ has $l$ elements, for
$k + l = n$. -/
private theorem card_univ_sdiff {n k l : ℕ} (h : k + l = n) {S : Finset (Fin n)}
    (hS : S.card = k) : (univ \ S).card = l := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS]; omega

/-- The duality map $D_k : \bigwedge_q^k \mathbb{C}_q^n \to (\bigwedge_q^l \mathbb{C}_q^n)^*$ on
underlying vector spaces: $D_k(x_S)(x_T) = (-q)^{\ell(S, T)}$ if $S \cap T = \emptyset$ and $0$
otherwise. -/
private def qExtDualKLinear (q : K) (n k l : ℕ) :
    QExtMod K q n k →ₗ[K] BialgebraModule.Dual K (UqSl K q n) (QExtMod K q n l) :=
  QExtMod.lift fun S ↦ (BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n l)).symm <|
    QExtMod.lift fun T ↦ if Disjoint S T then (-q) ^ invCount S T else 0

private theorem qExtDualKLinear_basis {n k l : ℕ} {S T : Finset (Fin n)} (hS : S.card = k)
    (hT : T.card = l) :
    BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n l)
        (qExtDualKLinear q n k l (QExtMod.basisVec S)) (QExtMod.basisVec T) =
      if Disjoint S T then (-q) ^ invCount S T else 0 := by
  rw [qExtDualKLinear, QExtMod.lift_basisVec_of_card_eq _ hS, LinearEquiv.apply_symm_apply,
    QExtMod.lift_basisVec_of_card_eq _ hT]

private theorem qExtDualKLinear_smul_uqSlE (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (h : k + l = n)
    (i : Fin (n - 1)) (S : Finset (Fin n)) (hS : S.card = k) :
    qExtDualKLinear q n k l (uqSlE q i • QExtMod.basisVec S) =
      uqSlE q i • qExtDualKLinear q n k l (QExtMod.basisVec S) := by
  refine qExtMod_dual_ext fun T hT ↦ ?_
  rw [QExtMod.uqSlE_smul_basisVec hq, BialgebraModule.dualEquiv_smul_apply, antipode_uqSlE,
    neg_smul, map_neg, mul_smul, QExtMod.uqSlKInv_smul_basisVec hq, smul_comm (uqSlE q i),
    QExtMod.uqSlE_smul_basisVec hq, map_smul]
  set a : Fin n := ⟨i.val + 1, by omega⟩; set b : Fin n := ⟨i.val, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  by_cases hS' : a ∈ S ∧ b ∉ S <;> by_cases hT' : a ∈ T ∧ b ∉ T
  · have hSc : (swapElem S a b).card = k := (card_swapElem hS'.left hS'.right).trans hS
    have hTc : (swapElem T a b).card = l := (card_swapElem hT'.left hT'.right).trans hT
    rw [ite_eq_left hS', ite_eq_left hT', qExtDualKLinear_basis hSc hT,
      qExtDualKLinear_basis hS hTc]
    have hkw : qExtKWeight q⁻¹ i T = q := by
      dsimp only [a, b] at hT'
      simp [qExtKWeight, hT'.left, hT'.right, inv_inv]
    rw [hkw]
    have hiff := swapElem_disjoint_iff (a := a) hS'.right hT'.right
    by_cases hd : Disjoint (swapElem S a b) T
    · have hd' : Disjoint S (swapElem T a b) := hiff.mp hd
      simp only [hd, hd', ↓reduceIte]
      have hinv : invCount (swapElem S a b) T = invCount S (swapElem T a b) + 1 := by
        have h1 := invCount_swapElem_adj_left i (T := T) hS'.left hS'.right
        have h2 := invCount_swapElem_adj_right i (S := S) hT'.left hT'.right
        dsimp only [a, b] at h1 h2 hS' hT' ⊢
        simp only [hS'.right, hT'.left, ↓reduceIte] at h1 h2; omega
      rw [hinv, pow_succ']; simp only [smul_eq_mul]; ring
    · simp [hd, mt hiff.mpr hd]
  · have hSc : (swapElem S a b).card = k := (card_swapElem hS'.left hS'.right).trans hS
    rw [ite_eq_left hS', ite_eq_right hT', qExtDualKLinear_basis hSc hT, map_zero, smul_zero,
      neg_zero]
    refine ite_eq_right fun hd ↦ hT' ?_
    have hc := (disjoint_iff_eq_univ_sdiff (by rw [hSc, hT, h])).mp hd
    refine ⟨?_, ?_⟩
    · rw [hc, mem_sdiff]; refine ⟨mem_univ _, ?_⟩
      rw [swapElem_mem_iff]; push Not; exact ⟨hab, fun h ↦ absurd rfl h⟩
    · rw [hc, mem_sdiff]; intro h; exact h.right (swapElem_mem_iff.mpr (Or.inl rfl))
  · have hTc : (swapElem T a b).card = l := (card_swapElem hT'.left hT'.right).trans hT
    rw [ite_eq_right hS', ite_eq_left hT', map_zero, map_zero, LinearMap.zero_apply,
      qExtDualKLinear_basis hS hTc]
    have hnd : ¬ Disjoint S (swapElem T a b) := fun hd ↦ by
      have hc := (disjoint_iff_eq_univ_sdiff (by rw [hS, hTc, h])).mp hd
      refine hS' ⟨by by_contra hna
                     have ha' : a ∈ swapElem T a b := by
                       rw [hc, mem_sdiff]; exact ⟨mem_univ _, hna⟩
                     rcases swapElem_mem_iff.mp ha' with heq | ⟨hne, _⟩
                     · exact hab heq
                     · exact hne rfl,
                  fun hbS ↦ by
                    have hb' : b ∈ swapElem T a b := swapElem_mem_iff.mpr (Or.inl rfl)
                    rw [hc, mem_sdiff] at hb'; exact hb'.right hbS⟩
    simp [hnd]
  · simp [hS', hT']

/-- For complementary degrees, $K_i$ acts on $x_S$ and on $x_T$ with $T$ disjoint from $S$ by
inverse scalars. -/
private theorem qExtKWeight_of_disjoint {n : ℕ} (i : Fin (n - 1)) {S T : Finset (Fin n)}
    (h : S.card + T.card = n) (hd : Disjoint S T) (c : K) :
    qExtKWeight c i S = qExtKWeight c⁻¹ i T := by
  rw [(disjoint_iff_eq_univ_sdiff h).mp hd]; unfold qExtKWeight
  set a : Fin n := ⟨i.val, by omega⟩; set b : Fin n := ⟨i.val + 1, by omega⟩
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb, inv_inv]

private theorem qExtDualKLinear_smul_uqSlK (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (h : k + l = n)
    (i : Fin (n - 1)) (S : Finset (Fin n)) (hS : S.card = k) :
    qExtDualKLinear q n k l (uqSlK q i • QExtMod.basisVec S) =
      uqSlK q i • qExtDualKLinear q n k l (QExtMod.basisVec S) := by
  refine qExtMod_dual_ext fun T hT ↦ ?_
  rw [QExtMod.uqSlK_smul_basisVec hq, map_smul, map_smul, LinearMap.smul_apply,
    BialgebraModule.dualEquiv_smul_apply, antipode_uqSlK, QExtMod.uqSlKInv_smul_basisVec hq,
    map_smul, qExtDualKLinear_basis hS hT, smul_eq_mul, smul_eq_mul]
  split_ifs with hd
  · rw [qExtKWeight_of_disjoint i (by rw [hS, hT, h]) hd]
  · simp

private theorem qExtDualKLinear_smul_uqSlKInv (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (h : k + l = n)
    (i : Fin (n - 1)) (S : Finset (Fin n)) (hS : S.card = k) :
    qExtDualKLinear q n k l (uqSlKInv q i • QExtMod.basisVec S) =
      uqSlKInv q i • qExtDualKLinear q n k l (QExtMod.basisVec S) := by
  refine qExtMod_dual_ext fun T hT ↦ ?_
  rw [QExtMod.uqSlKInv_smul_basisVec hq, map_smul, map_smul, LinearMap.smul_apply,
    BialgebraModule.dualEquiv_smul_apply, antipode_uqSlKInv, QExtMod.uqSlK_smul_basisVec hq,
    map_smul, qExtDualKLinear_basis hS hT, smul_eq_mul, smul_eq_mul]
  split_ifs with hd
  · rw [qExtKWeight_of_disjoint i (by rw [hS, hT, h]) hd, inv_inv]
  · simp

/-- The duality pairing is symmetric under order reversal:
$D_k(x^{\mathrm{rev}})(y^{\mathrm{rev}}) = D_l(y)(x)$. -/
private theorem qExtDualKLinear_rev {n k l : ℕ} (x : QExtMod K q n k)
    (y : QExtMod K q n l) :
    BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n l)
        (qExtDualKLinear q n k l (QExtMod.rev x)) (QExtMod.rev y) =
      BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n k)
        (qExtDualKLinear q n l k y) x := by
  refine qExtMod_induction (P := fun x ↦
      BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n l)
        (qExtDualKLinear q n k l (QExtMod.rev x)) (QExtMod.rev y) =
      BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n k) (qExtDualKLinear q n l k y) x)
    (by simp) (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb])
    (fun c a ha ↦ by simp only [map_smul, LinearMap.smul_apply, ha]) (fun S hS ↦ ?_) x
  refine qExtMod_induction (P := fun y ↦
      BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n l)
        (qExtDualKLinear q n k l (QExtMod.rev (QExtMod.basisVec S))) (QExtMod.rev y) =
      BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n k) (qExtDualKLinear q n l k y)
        (QExtMod.basisVec S))
    (by simp) (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb])
    (fun c a ha ↦ by simp only [map_smul, LinearMap.smul_apply, ha]) (fun T hT ↦ ?_) y
  rw [QExtMod.rev_basisVec, QExtMod.rev_basisVec,
    qExtDualKLinear_basis ((card_map _).trans hS) ((card_map _).trans hT),
    qExtDualKLinear_basis hT hS]
  simp only [disjoint_map, invCount_map_rev, disjoint_comm]

/-- The duality map commutes with $F_i$: by order reversal this follows from the statements for
$E_{n - 2 - i}$ and $K_i^{-1}$. -/
private theorem qExtDualKLinear_smul_uqSlF (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (h : k + l = n)
    (i : Fin (n - 1)) (S : Finset (Fin n)) (_ : S.card = k) :
    qExtDualKLinear q n k l (uqSlF q i • QExtMod.basisVec S) =
      uqSlF q i • qExtDualKLinear q n k l (QExtMod.basisVec S) := by
  refine qExtMod_dual_ext fun T _ ↦ ?_
  have hE := uqSl_eq_on_qExtMod (qExtDualKLinear q n l k) _
    (qExtDualKLinear_smul_uqSlE hq (Nat.add_comm l k ▸ h) i.rev)
  have hK := uqSl_eq_on_qExtMod (qExtDualKLinear q n k l) _
    (qExtDualKLinear_smul_uqSlKInv hq h i)
  have h1 := qExtDualKLinear_rev (q := q) (k := k) (l := l)
    (QExtMod.rev (uqSlF q i • QExtMod.basisVec S))
    (QExtMod.rev (QExtMod.basisVec T))
  have h2 : BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n k)
        (qExtDualKLinear q n l k (uqSlE q i.rev • QExtMod.rev (QExtMod.basisVec T)))
        (uqSlK q i.rev • QExtMod.rev (QExtMod.basisVec S)) =
      -BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n k)
        (qExtDualKLinear q n l k (QExtMod.rev (QExtMod.basisVec T)))
        (uqSlE q i.rev • QExtMod.rev (QExtMod.basisVec S)) := by
    rw [hE, BialgebraModule.dualEquiv_smul_apply, antipode_uqSlE, neg_smul, map_neg, mul_smul,
      ← mul_smul (uqSlKInv q i.rev), uqSlKInv_mul_uqSlK, one_smul]
  rw [QExtMod.rev_rev, QExtMod.rev_rev] at h1
  rw [h1, QExtMod.rev_uqSlF_smul hq, ← neg_eq_iff_eq_neg.mpr h2, ← QExtMod.rev_uqSlF_smul hq,
    ← QExtMod.rev_uqSlKInv_smul hq, qExtDualKLinear_rev, hK, BialgebraModule.dualEquiv_smul_apply,
    BialgebraModule.dualEquiv_smul_apply, antipode_uqSlKInv, antipode_uqSlF, neg_smul, map_neg,
    mul_smul]

/-- The duality map $D_k$ as a map of $U_q(\mathfrak{sl}_n)$-modules, for $k + l = n$. -/
private def qExtDualLinear (q : K) {n k l : ℕ} (h : k + l = n) :
    QExtMod K q n k →ₗ[UqSl K q n] BialgebraModule.Dual K (UqSl K q n) (QExtMod K q n l) :=
  let φ := qExtDualKLinear q n k l
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := uqSl_linear_of_ne φ (fun hq ↦ QExtMod.isCounitAction hq n k)
      (fun hq ↦ (QExtMod.isCounitAction hq n l).dual) fun hq ↦
      uqSl_linear_of_generators φ
        (fun i ↦ uqSl_eq_on_qExtMod φ (uqSlE q i) (qExtDualKLinear_smul_uqSlE hq h i))
        (fun i ↦ uqSl_eq_on_qExtMod φ (uqSlF q i) (qExtDualKLinear_smul_uqSlF hq h i))
        (fun i ↦ uqSl_eq_on_qExtMod φ (uqSlK q i) (qExtDualKLinear_smul_uqSlK hq h i))
        (fun i ↦ uqSl_eq_on_qExtMod φ (uqSlKInv q i) (qExtDualKLinear_smul_uqSlKInv hq h i)) }

/-- The inverse of the duality map on underlying vector spaces:
$\alpha \mapsto \sum_{|S| = k} (-q)^{-\ell(S, S^c)} \alpha(x_{S^c}) x_S$. -/
private def qExtDualInvKLinear (q : K) (n k l : ℕ) :
    BialgebraModule.Dual K (UqSl K q n) (QExtMod K q n l) →ₗ[K] QExtMod K q n k where
  toFun α := ∑ S ∈ powersetCard k univ,
    ((-q) ^ (-(invCount S (univ \ S) : ℤ)) *
      BialgebraModule.dualEquiv K (UqSl K q n) _ α (QExtMod.basisVec (univ \ S))) •
        QExtMod.basisVec S
  map_add' α β := by
    simp only [map_add, LinearMap.add_apply, mul_add, add_smul, sum_add_distrib]
  map_smul' c α := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sum,
      smul_smul]
    refine sum_congr rfl fun S _ ↦ by congr 1; ring

private theorem qExtDualInvKLinear_qExtDualKLinear (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (h : k + l = n) (v : QExtMod K q n k) :
    qExtDualInvKLinear q n k l (qExtDualKLinear q n k l v) = v := by
  have hnq : -q ≠ 0 := neg_ne_zero.mpr (ne_zero_of_sub_inv_ne_zero hq)
  refine qExtMod_induction
    (P := fun v ↦ qExtDualInvKLinear q n k l (qExtDualKLinear q n k l v) = v) (by simp)
    (fun _ _ hx hy ↦ by simp [hx, hy]) (fun c x hx ↦ by rw [map_smul, map_smul, hx])
    (fun S hS ↦ ?_) v
  dsimp only [qExtDualInvKLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_eq_single_of_mem S (mem_powersetCard_univ.mpr hS)]
  · rw [qExtDualKLinear_basis hS (card_univ_sdiff h hS), ite_eq_left disjoint_sdiff_self_right,
      ← zpow_natCast, ← zpow_add₀ hnq, neg_add_cancel, zpow_zero, one_smul]
  · intro T hT hTS
    have hTk := mem_powersetCard_univ.mp hT
    have hnd : ¬ Disjoint S (univ \ T) := fun hd ↦ hTS <| .symm <|
      eq_of_subset_of_card_le (fun x hx ↦ by
        by_contra hxT
        exact Finset.disjoint_left.mp hd hx (mem_sdiff.mpr ⟨mem_univ x, hxT⟩))
        (by rw [hS, hTk])
    rw [qExtDualKLinear_basis hS (card_univ_sdiff h hTk), ite_eq_right hnd, mul_zero, zero_smul]

private theorem qExtDualKLinear_qExtDualInvKLinear (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (h : k + l = n) (α : BialgebraModule.Dual K (UqSl K q n) (QExtMod K q n l)) :
    qExtDualKLinear q n k l (qExtDualInvKLinear q n k l α) = α := by
  have hnq : -q ≠ 0 := neg_ne_zero.mpr (ne_zero_of_sub_inv_ne_zero hq)
  refine qExtMod_dual_ext fun T hT ↦ ?_
  dsimp only [qExtDualInvKLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  have hS₀ : (univ \ T).card = k := card_univ_sdiff ((Nat.add_comm l k).trans h) hT
  rw [sum_eq_single_of_mem (univ \ T) (mem_powersetCard_univ.mpr hS₀)]
  · rw [map_smul, map_smul, LinearMap.smul_apply, qExtDualKLinear_basis hS₀ hT,
      ite_eq_left disjoint_sdiff_self_left, Finset.sdiff_sdiff_eq_self (subset_univ T),
      smul_eq_mul, mul_assoc, mul_comm _ ((-q) ^ invCount (univ \ T) T), ← mul_assoc,
      ← zpow_natCast, ← zpow_add₀ hnq, neg_add_cancel, zpow_zero, one_mul]
  · intro S hS hne
    have hSk := mem_powersetCard_univ.mp hS
    have hnd : ¬ Disjoint S T := fun hd ↦ hne <|
      eq_of_subset_of_card_le
        (fun x hx ↦ mem_sdiff.mpr ⟨mem_univ x, Finset.disjoint_left.mp hd hx⟩)
        (by rw [hS₀, hSk])
    rw [map_smul, map_smul, LinearMap.smul_apply, qExtDualKLinear_basis hSk hT,
      ite_eq_right hnd, smul_zero]

/-- The duality map $D_k$ as an isomorphism of $U_q(\mathfrak{sl}_n)$-modules, for
$k + l = n$. -/
private def qExtDualEquiv (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (h : k + l = n) :
    QExtMod K q n k ≃ₗ[UqSl K q n] BialgebraModule.Dual K (UqSl K q n) (QExtMod K q n l) :=
  { qExtDualLinear q h with
    invFun := qExtDualInvKLinear q n k l
    left_inv := qExtDualInvKLinear_qExtDualKLinear hq h
    right_inv := qExtDualKLinear_qExtDualInvKLinear hq h }

/-- **Lemma 3.1.1 (`lem:slnmaps`)**, part 2: for $k + l = n$ the duality map
$D_k : \bigwedge_q^k \mathbb{C}_q^n \to (\bigwedge_q^l \mathbb{C}_q^n)^*$, given by
$D_k(x_S)(x_T) = (-q)^{\ell(S, T)}$ if $S \cap T = \emptyset$ and $0$ otherwise, is an isomorphism
of $U_q(\mathfrak{sl}_n)$-modules (`arXiv:1210.6437v4`, §3.1). Its inverse sends
$\alpha \in (\bigwedge_q^l \mathbb{C}_q^n)^*$ to
$\sum_{|S|=k} (-q)^{-\ell(S, S^c)} \alpha(x_{S^c}) x_S$. -/
def qExtTagIso (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) (h : k + l = n) :
    fundObj K q n k ≅ FiniteHopfModuleCat.dual (fundObj K q n l) :=
  LinearEquiv.toFiniteHopfModuleCatIso (M := fundObj K q n k)
    (N := FiniteHopfModuleCat.dual (fundObj K q n l))
    ((fundObjEquiv q n k).trans ((qExtDualEquiv hq h).trans (fundObjDualEquiv q n l).symm))

private theorem qExtTagIso_hom_basis (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (h : k + l = n)
    {S T : Finset (Fin n)} (hS : S.card = k) (hT : T.card = l) :
    BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n l)
        (fundObjDualEquiv q n l
          ((qExtTagIso hq n k l h).hom.hom.hom ((fundObjEquiv q n k).symm (QExtMod.basisVec S))))
        (QExtMod.basisVec T) =
      if Disjoint S T then (-q) ^ invCount S T else 0 := by
  rw [qExtTagIso, LinearEquiv.toFiniteHopfModuleCatIso_hom_hom, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact qExtDualKLinear_basis hS hT

/-! ### The tags and rungs with free endpoints

The duality maps and the ladder rungs are stated here for all labels, and are zero unless the
labels satisfy the required relation. -/

/-- The inverse of the duality map $D_k$ as a map of $U_q(\mathfrak{sl}_n)$-modules, for
$k + l = n$. -/
private def qExtDualInvLinear (q : K) {n k l : ℕ} (h : k + l = n) :
    BialgebraModule.Dual K (UqSl K q n) (QExtMod K q n l) →ₗ[UqSl K q n] QExtMod K q n k :=
  let φ := qExtDualInvKLinear q n k l
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := uqSl_linear_of_ne φ (fun hq ↦ (QExtMod.isCounitAction hq n l).dual)
      (fun hq ↦ QExtMod.isCounitAction hq n k) fun hq ↦ (qExtDualEquiv hq h).symm.map_smul }

/-- The duality map $D : \bigwedge_q^k \to (\bigwedge_q^l)^*$ (`arXiv:1210.6437v4`, §3.1),
which is zero unless $k + l = n$. For $q - q^{-1} \ne 0$ and $k + l = n$ it is the isomorphism
`qExtTagIso` (`qExtTagUp_eq`). -/
def qExtTagUp (q : K) (n k l : ℕ) :
    fundObj K q n k ⟶ FiniteHopfModuleCat.dual (fundObj K q n l) :=
  if h : k + l = n then
    ObjectProperty.homMk (HopfModuleCat.ofHom
      ((fundObjDualEquiv q n l).symm.toLinearMap ∘ₗ qExtDualLinear q h ∘ₗ
        (fundObjEquiv q n k).toLinearMap))
  else 0

/-- The signed inverse duality map $(-1)^{kl} D^{-1} : (\bigwedge_q^k)^* \to \bigwedge_q^l$
(`arXiv:1210.6437v4`, §3.2), which is zero unless $k + l = n$. For $q - q^{-1} \ne 0$ and
$k + l = n$ it is $(-1)^{kl}$ times the inverse of `qExtTagIso` (`qExtTagDown_eq`). -/
def qExtTagDown (q : K) (n k l : ℕ) :
    FiniteHopfModuleCat.dual (fundObj K q n k) ⟶ fundObj K q n l :=
  if h : k + l = n then
    ((-1 : K) ^ (k * l)) • ObjectProperty.homMk (HopfModuleCat.ofHom
      ((fundObjEquiv q n l).symm.toLinearMap ∘ₗ
        qExtDualInvLinear q ((Nat.add_comm l k).trans h) ∘ₗ (fundObjDualEquiv q n k).toLinearMap))
  else 0

/-- On its support, `qExtTagUp` is the duality isomorphism $D_k$. -/
theorem qExtTagUp_eq (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (h : k + l = n) :
    qExtTagUp q n k l = (qExtTagIso hq n k l h).hom := by
  simp only [qExtTagUp, h, ↓reduceDIte]
  refine TauCeti.FiniteHopfModuleCat.hom_ext ?_
  rw [qExtTagIso, LinearEquiv.toFiniteHopfModuleCatIso_hom_hom]
  rfl

/-- On its support, `qExtTagDown` is the signed inverse $(-1)^{kl} D_l^{-1}$ of the duality
isomorphism. -/
theorem qExtTagDown_eq (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (h : k + l = n) :
    qExtTagDown q n k l =
      ((-1 : K) ^ (k * l)) • (qExtTagIso hq n l k ((Nat.add_comm l k).trans h)).inv := by
  simp only [qExtTagDown, h, ↓reduceDIte]
  congr 1
  refine TauCeti.FiniteHopfModuleCat.hom_ext ?_
  rw [qExtTagIso, LinearEquiv.toFiniteHopfModuleCatIso_inv_hom]
  rfl

/-- The duality map $D$ on basis vectors, read through `fundObjEquiv`: for $k + l = n$,
$|S| = k$ and $|T| = l$, $D(x_S)(x_T)$ is $(-q)^{\ell(S,T)}$ if $S \cap T = \emptyset$, and $0$
otherwise
(`arXiv:1210.6437v4`, §3.1). -/
theorem qExtTagUp_basis (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (h : k + l = n)
    {S T : Finset (Fin n)} (hS : S.card = k) (hT : T.card = l) :
    BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n l)
        (fundObjDualEquiv q n l
          ((qExtTagUp q n k l).hom.hom ((fundObjEquiv q n k).symm (QExtMod.basisVec S))))
        (QExtMod.basisVec T) =
      if Disjoint S T then (-q) ^ invCount S T else 0 := by
  rw [qExtTagUp_eq hq h]
  exact qExtTagIso_hom_basis hq h hS hT

/-- `qExtTagUp` vanishes unless $k + l = n$. -/
theorem qExtTagUp_eq_zero {n k l : ℕ} (h : k + l ≠ n) :
    qExtTagUp q n k l = 0 := by
  simp [qExtTagUp, h]

/-- `qExtTagDown` vanishes unless $k + l = n$. -/
theorem qExtTagDown_eq_zero {n k l : ℕ} (h : k + l ≠ n) :
    qExtTagDown q n k l = 0 := by
  simp [qExtTagDown, h]

/-- The ladder rung $E^{(s)} : \bigwedge_q^k \otimes \bigwedge_q^l \to \bigwedge_q^{k'} \otimes
\bigwedge_q^{l'}$, a comultiplication followed by a multiplication. It is zero unless
$k' + s = k$ and $s + l = l'$. -/
@[expose]
def qExtRungE (q : K) (n s k l k' l' : ℕ) :
    fundObj K q n k ⊗ fundObj K q n l ⟶ fundObj K q n k' ⊗ fundObj K q n l' :=
  qExtSplit q n k k' s ▷ fundObj K q n l ≫ (α_ _ _ _).hom ≫ fundObj K q n k' ◁ qExtMerge q n s l l'

/-- The ladder rung $F^{(r)} : \bigwedge_q^k \otimes \bigwedge_q^l \to \bigwedge_q^{k'} \otimes
\bigwedge_q^{l'}$, a comultiplication followed by a multiplication. It is zero unless
$k + r = k'$ and $r + l' = l$. -/
@[expose]
def qExtRungF (q : K) (n r k l k' l' : ℕ) :
    fundObj K q n k ⊗ fundObj K q n l ⟶ fundObj K q n k' ⊗ fundObj K q n l' :=
  fundObj K q n k ◁ qExtSplit q n l r l' ≫ (α_ _ _ _).inv ≫ qExtMerge q n k r k' ▷ fundObj K q n l'

/-- The rung $E^{(s)}$ vanishes unless it moves $s$ from the left strand to the right strand. -/
theorem qExtRungE_eq_zero {n s k l k' l' : ℕ} (h : ¬(k' + s = k ∧ l + s = l')) :
    qExtRungE q n s k l k' l' = 0 := by
  by_cases h₁ : k' + s = k
  · rw [qExtRungE, qExtMerge_eq_zero (by omega)]
    simp
  · rw [qExtRungE, qExtSplit_eq_zero h₁]
    simp

/-- The rung $F^{(r)}$ vanishes unless it moves $r$ from the right strand to the left strand. -/
theorem qExtRungF_eq_zero {n r k l k' l' : ℕ} (h : ¬(k + r = k' ∧ l' + r = l)) :
    qExtRungF q n r k l k' l' = 0 := by
  by_cases h₁ : k + r = k'
  · rw [qExtRungF, qExtSplit_eq_zero (by omega)]
    simp
  · rw [qExtRungF, qExtMerge_eq_zero h₁]
    simp

end GeneratingMapsEquiv

end Papers.arxiv_1210_6437
