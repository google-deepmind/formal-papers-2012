/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaTagMigration
public import Papers.arxiv_1210_6437.GammaPullDown

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tag Migration Relations (2.8) under $\Gamma_n^{\mathrm{free}}$

Proves Relation (2.8) (`gammaFree_map_tag_migration2`) and its mirror image
(`gammaFree_map_tag_migration2_mirror`) under `gammaFree`. Each follows from the corresponding
identity in the quantum exterior algebra (`qExt_tag_migration2`,
`qExt_tag_migration2_mirror`), because $\Gamma_n$ commutes with pulling strands down and with
mates (`GammaPullDown.lean`).

Both sides of (2.8) contract the comultiplication against a functional in one tensor factor.
Against a dual basis vector $x_T^*$ only one term of $M'(x_S)$ survives
(`qExtSplit_fundVec_contract_left`, `qExtSplit_fundVec_contract_right` in `GammaRelations.lean`),
which gives the values of the bent comultiplications (`pullRightDown_qExtSplit_fundVec`,
`pullLeftDown_qExtSplit_fundVec`) and of the mate of the comultiplication
(`rightDualEquiv_qExtMergeDown_tmul_fundDualVec`,
`rightDualEquiv_qExtMergeDown_fundDualVec_tmul`). The relation is then an identity between powers
of $-q$ indexed by a decomposition $\{1, \dots, n\} = A \sqcup T \sqcup C$.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

section TagMigrationDual

variable {K : Type u} [Field K] {q : K}

/-! ### The mate of the comultiplication on basis vectors -/

/-- The functional $\psi \otimes \varphi$ under `rightDualTensorIso` is
$v \otimes w \mapsto \varphi(v) \psi(w)$. -/
theorem rightDualEquiv_rightDualTensorIso_inv_tmul {n : ℕ}
    (M N : FiniteHopfModuleCat K (UqSl K q n))
    (ψ : (Nᘁ : FiniteHopfModuleCat K (UqSl K q n)))
    (φ : (Mᘁ : FiniteHopfModuleCat K (UqSl K q n))) (v : M) (w : N) :
    FiniteHopfModuleCat.rightDualEquiv (M ⊗ N)
        ((rightDualTensorIso M N).inv.hom.hom (FiniteHopfModuleCat.tmul ψ φ))
        (FiniteHopfModuleCat.tmul v w) =
      FiniteHopfModuleCat.rightDualEquiv M φ v * FiniteHopfModuleCat.rightDualEquiv N ψ w := by
  have he : (rightDualTensorIso M N).inv ▷ (M ⊗ N) ≫ ε_ (M ⊗ N) (M ⊗ N)ᘁ =
      (α_ Nᘁ Mᘁ (M ⊗ N)).hom ≫ Nᘁ ◁ (α_ Mᘁ M N).inv ≫ Nᘁ ◁ (ε_ M Mᘁ ▷ N) ≫
        Nᘁ ◁ (λ_ N).hom ≫ ε_ N Nᘁ := by
    rw [rightDualTensorIso, ExactPairing.rightDualIso_inv_whiskerRight_evaluation]
    exact tensor_evaluation_rightDual
  simpa using congrArg (fun f ↦ FiniteHopfModuleCat.unitEquiv K (UqSl K q n)
    (f.hom.hom (FiniteHopfModuleCat.tmul (FiniteHopfModuleCat.tmul ψ φ)
      (FiniteHopfModuleCat.tmul v w)))) he

/-- The mate of the comultiplication on $\psi \otimes x_T^*$, evaluated on a basis vector:
$x_U \mapsto (-1)^{lk} (-q)^{-\ell(U \setminus T, T)} \psi(x_{U \setminus T})$ for
$T \subseteq U$, and zero otherwise. -/
theorem rightDualEquiv_qExtMergeDown_tmul_fundDualVec {n k l m : ℕ}
    (h : l + k = m) (ψ : ((fundObj K q n k)ᘁ : FiniteHopfModuleCat K (UqSl K q n)))
    {T : Finset (Fin n)} (hT : T.card = l) (U : Finset (Fin n)) :
    FiniteHopfModuleCat.rightDualEquiv (fundObj K q n m)
        ((qExtMergeDown q n k l m).hom.hom (FiniteHopfModuleCat.tmul ψ (fundDualVec T)))
        (fundVec U) =
      if T ⊆ U then
        (-1 : K) ^ (l * k) * (-q) ^ (-(invCount (U \ T) T : ℤ)) *
          FiniteHopfModuleCat.rightDualEquiv (fundObj K q n k) ψ (fundVec (U \ T))
      else 0 := by
  have key := qExtSplit_fundVec_contract_left h
    (FiniteHopfModuleCat.rightDualEquiv (fundObj K q n l ⊗ fundObj K q n k)
      ((rightDualTensorIso (fundObj K q n l) (fundObj K q n k)).inv.hom.hom
        (FiniteHopfModuleCat.tmul ψ (fundDualVec T)))) U T fun A B hA ↦ by
    simp [rightDualEquiv_rightDualTensorIso_inv_tmul, rightDualEquiv_fundDualVec_apply hT, hA]
  simpa [qExtMergeDown, rightDualEquiv_rightDualTensorIso_inv_tmul,
    rightDualEquiv_fundDualVec_apply hT, mul_assoc] using key

/-- The mate of the comultiplication on $x_T^* \otimes \varphi$, evaluated on a basis vector:
$x_U \mapsto (-1)^{lk} (-q)^{-\ell(T, U \setminus T)} \varphi(x_{U \setminus T})$ for
$T \subseteq U$, and zero otherwise. -/
theorem rightDualEquiv_qExtMergeDown_fundDualVec_tmul {n k l m : ℕ}
    (h : l + k = m) {T : Finset (Fin n)} (hT : T.card = k)
    (φ : ((fundObj K q n l)ᘁ : FiniteHopfModuleCat K (UqSl K q n))) (U : Finset (Fin n)) :
    FiniteHopfModuleCat.rightDualEquiv (fundObj K q n m)
        ((qExtMergeDown q n k l m).hom.hom (FiniteHopfModuleCat.tmul (fundDualVec T) φ))
        (fundVec U) =
      if T ⊆ U then
        (-1 : K) ^ (l * k) * (-q) ^ (-(invCount T (U \ T) : ℤ)) *
          FiniteHopfModuleCat.rightDualEquiv (fundObj K q n l) φ (fundVec (U \ T))
      else 0 := by
  have key := qExtSplit_fundVec_contract_right h
    (FiniteHopfModuleCat.rightDualEquiv (fundObj K q n l ⊗ fundObj K q n k)
      ((rightDualTensorIso (fundObj K q n l) (fundObj K q n k)).inv.hom.hom
        (FiniteHopfModuleCat.tmul (fundDualVec T) φ))) U T fun A B hB ↦ by
    simp [rightDualEquiv_rightDualTensorIso_inv_tmul, rightDualEquiv_fundDualVec_apply hT, hB]
  simpa [qExtMergeDown, rightDualEquiv_rightDualTensorIso_inv_tmul,
    rightDualEquiv_fundDualVec_apply hT, mul_assoc] using key

/-! ### Relation (2.8) in the quantum exterior algebra -/

/-- If $T \subseteq S$, the sets $S \setminus T$ and $U$ are disjoint and
$|S| + |U| \ge n + |T|$, then $T \subseteq U$. -/
private theorem subset_of_disjoint_sdiff {n : ℕ} {S T U : Finset (Fin n)}
    (hcard : n + T.card ≤ S.card + U.card) (hTS : T ⊆ S) (hd : Disjoint (S \ T) U) : T ⊆ U := by
  have hun : S \ T ∪ U = univ := eq_univ_of_card _ (le_antisymm (card_le_univ _) (by
    rw [card_union_of_disjoint hd, card_sdiff_of_subset hTS, Fintype.card_fin]
    have := card_le_card hTS
    omega))
  intro x hx
  have hx' := mem_univ x
  rw [← hun, mem_union, mem_sdiff] at hx'
  tauto

/-- The pivotal scalar of $x_T$ as a power of $-q$:
$q^{2\ell(T, T^c) - k(n - k)} = (-1)^{k(n - k)} (-q)^{\ell(T, T^c) - \ell(T^c, T)}$. -/
private theorem zpow_pivotal_eq {n k : ℕ} {T : Finset (Fin n)} (hT : T.card = k)
    (hk : k ≤ n) :
    q ^ (2 * (invCount T (univ \ T) : ℤ) - (k : ℤ) * ((n : ℤ) - k)) =
      (-1 : K) ^ (k * (n - k)) *
        (-q) ^ ((invCount T (univ \ T) : ℤ) - invCount (univ \ T) T) := by
  have hsw := invCount_add_swap (S := T) (T := univ \ T) disjoint_sdiff_self_right
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hT] at hsw
  have hsw' : (invCount T (univ \ T) : ℤ) + invCount (univ \ T) T =
      (k : ℤ) * ((n : ℤ) - k) := by
    rw [← Nat.cast_sub hk]; exact_mod_cast hsw
  rw [neg_eq_neg_one_mul q, mul_zpow, ← zpow_natCast (-1 : K), ← mul_assoc, ← zpow_add₀ (by simp),
    show ((k * (n - k) : ℕ) : ℤ) + ((invCount T (univ \ T) : ℤ) -
        invCount (univ \ T) T) = 2 * invCount T (univ \ T) by
      rw [← hsw]; push_cast; ring,
    zpow_mul, zpow_ofNat, neg_one_sq, one_zpow, one_mul]
  congr 1
  linarith

private theorem neg_one_pow_eq_of_even_add {x y : ℕ} (h : Even (x + y)) :
    (-1 : K) ^ x = (-1) ^ y := by
  have h1 : (-1 : K) ^ (x + y) = 1 := h.neg_one_pow
  have h2 : (-1 : K) ^ (y + y) = 1 := Even.neg_one_pow ⟨y, rfl⟩
  rw [pow_add] at h1 h2
  calc (-1 : K) ^ x = (-1) ^ x * ((-1) ^ y * (-1) ^ y) := by rw [h2, mul_one]
    _ = (-1) ^ y := by rw [← mul_assoc, h1, one_mul]

/-- The scalars of the two sides of Relation (2.8) agree: for $T \subseteq S$, $T \subseteq U$
with $A = S \setminus T$ disjoint from $U$ and $C = U \setminus T$, so that
$\{1, \dots, n\} = A \sqcup T \sqcup C$, both are
$(-1)^{kc} (-q)^{\ell(A, C) + \ell(T, C) - \ell(C, T)}$. -/
private theorem tag_migration2_scalar (hq0 : q ≠ 0) {n k l a b c : ℕ} (ha : l + k = a)
    (hb : k + c = b) (hn : a + c = n) {S T U : Finset (Fin n)} (hS : S.card = a)
    (hT : T.card = k) (hU : U.card = b) (hTS : T ⊆ S) (hTU : T ⊆ U) (hd : Disjoint (S \ T) U) :
    (-1 : K) ^ (l * k) * (-q) ^ (-(invCount T (S \ T) : ℤ)) *
        q ^ (2 * (invCount T (univ \ T) : ℤ) - (k : ℤ) * ((n : ℤ) - k)) *
        (-q) ^ invCount (S \ T) U =
      (-1) ^ (k * c) * (-q) ^ (-(invCount (U \ T) T : ℤ)) *
        (-q) ^ invCount S (U \ T) := by
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq0
  have hAC : Disjoint (S \ T) (U \ T) := hd.mono_right sdiff_subset
  have hcompl : S \ T ∪ U \ T = univ \ T :=
    eq_of_subset_of_card_le (union_subset (sdiff_subset_sdiff (subset_univ _) le_rfl)
      (sdiff_subset_sdiff (subset_univ _) le_rfl)) (by
        rw [card_union_of_disjoint hAC, card_sdiff_of_subset hTS, card_sdiff_of_subset hTU,
          card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS, hT, hU]
        omega)
  have h1 := invCount_sdiff_right (S \ T) hTU
  have h2 := invCount_sdiff_left (U \ T) hTS
  have h3 := invCount_union_right (S := T) hAC
  have h4 := invCount_union_left (T := T) hAC
  rw [hcompl] at h3 h4
  have hsign : (-1 : K) ^ (l * k) * (-1) ^ (k * (n - k)) = (-1) ^ (k * c) := by
    rw [← pow_add]
    refine neg_one_pow_eq_of_even_add ⟨l * k + k * c, ?_⟩
    rw [show n - k = l + c by omega]
    ring
  have key : (-q) ^ (-(invCount T (S \ T) : ℤ)) *
      (-q) ^ ((invCount T (univ \ T) : ℤ) - invCount (univ \ T) T) *
      (-q) ^ (invCount (S \ T) U : ℤ) =
      (-q) ^ (-(invCount (U \ T) T : ℤ)) *
        (-q) ^ (invCount S (U \ T) : ℤ) := by
    rw [← zpow_add₀ hnq, ← zpow_add₀ hnq, ← zpow_add₀ hnq]
    congr 1
    omega
  rw [zpow_pivotal_eq hT (by omega), ← zpow_natCast (-q), ← zpow_natCast (-q)]
  linear_combination
    ((-q) ^ (-(invCount T (S \ T) : ℤ)) *
      (-q) ^ ((invCount T (univ \ T) : ℤ) - invCount (univ \ T) T) *
      (-q) ^ (invCount (S \ T) U : ℤ)) * hsign + (-1 : K) ^ (k * c) * key

/-- The scalars of the two sides of the mirror image of Relation (2.8) agree: for
$T \subseteq S$, $T \subseteq U$ with $A = S \setminus T$ and $C = U \setminus T$, both are
$(-1)^{lc} (-q)^{\ell(A, C)}$. -/
private theorem tag_migration2_mirror_scalar (hq0 : q ≠ 0) {n k l a b c : ℕ} (ha : k + l = a)
    (hb : c + k = b) {S T U : Finset (Fin n)} (hTS : T ⊆ S) (hTU : T ⊆ U) :
    (-1 : K) ^ (k * l) * (-q) ^ (-(invCount (S \ T) T : ℤ)) *
        ((-1) ^ (l * b) * (-q) ^ invCount (S \ T) U) =
      (-1) ^ (c * k) * (-q) ^ (-(invCount T (U \ T) : ℤ)) *
        ((-1) ^ (a * c) * (-q) ^ invCount S (U \ T)) := by
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq0
  have hcancel : ∀ x y : ℕ, (-q) ^ (-(x : ℤ)) * (-q) ^ (y + x) = (-q) ^ y := fun x y ↦ by
    rw [← zpow_natCast, ← zpow_add₀ hnq, ← zpow_natCast]
    congr 1
    omega
  have hsign : (-1 : K) ^ (k * l) * (-1) ^ (l * b) = (-1) ^ (c * k) * (-1) ^ (a * c) := by
    rw [← pow_add, ← pow_add]
    refine neg_one_pow_eq_of_even_add ⟨k * l + l * c + c * k, ?_⟩
    rw [← ha, ← hb]
    ring
  rw [← invCount_sdiff_right (S \ T) hTU, ← invCount_sdiff_left (U \ T) hTS, mul_mul_mul_comm,
    mul_mul_mul_comm ((-1 : K) ^ (c * k)), hcancel, hcancel, hsign]

/-- **Relation (2.8) (`eq:tag-migration2`)** in the quantum exterior algebra: pulling the
factor $\bigwedge_q^k$ of the comultiplication $\bigwedge_q^a \to \bigwedge_q^l \otimes
\bigwedge_q^k$ down and applying the duality map equals the duality map on $\bigwedge_q^a$
followed by the mate of the comultiplication. Here $a = l + k$, $c = n - a$ and $b = k + c$. -/
theorem qExt_tag_migration2 (hq : q - q⁻¹ ≠ 0) {n k l a b c : ℕ}
    (ha : l + k = a) (hb : k + c = b) (hn : a + c = n) :
    pullRightDown (qExtSplit q n a l k) ≫ qExtTagUp q n l b =
      qExtTagUp q n a c ▷ (fundObj K q n k)ᘁ ≫ qExtMergeDown q n c k b := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  refine fundObj_tensor_dual_ext fun S T hS hT ↦ fundObj_to_dual_eq fun U hU ↦ ?_
  rw [FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul, pullRightDown_qExtSplit_fundVec hq ha _ hT,
    rightDualEquiv_qExtMergeDown_tmul_fundDualVec hb _ hT]
  have hcard : n + T.card ≤ S.card + U.card := by rw [hS, hT, hU]; omega
  have hST : T ⊆ S → (S \ T).card = l := fun hTS ↦ by
    rw [card_sdiff_of_subset hTS, hS, hT]; omega
  have hUT : T ⊆ U → (U \ T).card = c := fun hTU ↦ by
    rw [card_sdiff_of_subset hTU, hU, hT]; omega
  have hlb : l + b = n := by omega
  by_cases hTS : T ⊆ S <;> by_cases hTU : T ⊆ U <;>
    simp only [hTS, hTU, ↓reduceIte, FiniteHopfModuleCat.hom_hom_smul, map_smul, map_zero,
      LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
  · rw [qExtTagUp_fundVec hq hlb (hST hTS) hU, qExtTagUp_fundVec hq hn hS (hUT hTU)]
    by_cases hd : Disjoint (S \ T) U
    · simp only [hd, disjoint_sdiff_comm.mp hd, ↓reduceIte]
      exact tag_migration2_scalar hq0 ha hb hn hS hT hU hTS hTU hd
    · simp only [hd, mt disjoint_sdiff_comm.mpr hd, ↓reduceIte, mul_zero]
  · rw [qExtTagUp_fundVec hq hlb (hST hTS) hU, ite_eq_right fun hd ↦
      hTU (subset_of_disjoint_sdiff hcard hTS hd), mul_zero]
  · rw [qExtTagUp_fundVec hq hn hS (hUT hTU), ite_eq_right fun hd ↦
      hTS (subset_of_disjoint_sdiff (by omega) hTU hd.symm), mul_zero]

/-- The mirror image of **Relation (2.8) (`eq:tag-migration2`)** in the quantum exterior
algebra, with the factor $\bigwedge_q^k$ of the comultiplication $\bigwedge_q^a \to \bigwedge_q^k
\otimes \bigwedge_q^l$ pulled down on the left and signed duality maps. Here $a = k + l$,
$c = n - a$ and $b = c + k$. -/
theorem qExt_tag_migration2_mirror (hq : q - q⁻¹ ≠ 0) {n k l a b c : ℕ}
    (ha : k + l = a) (hb : c + k = b) (hn : a + c = n) :
    pullLeftDown (qExtSplit q n a k l) ≫ (((-1 : K) ^ (l * b)) • qExtTagUp q n l b) =
      (fundObj K q n k)ᘁ ◁ (((-1 : K) ^ (a * c)) • qExtTagUp q n a c) ≫
        qExtMergeDown q n k c b := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  refine fundObj_dual_tensor_ext fun T S hT hS ↦ fundObj_to_dual_eq fun U hU ↦ ?_
  rw [FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul, pullLeftDown_qExtSplit_fundVec ha hT,
    rightDualEquiv_qExtMergeDown_fundDualVec_tmul hb hT]
  have hcard : n + T.card ≤ S.card + U.card := by rw [hS, hT, hU]; omega
  have hST : T ⊆ S → (S \ T).card = l := fun hTS ↦ by
    rw [card_sdiff_of_subset hTS, hS, hT]; omega
  have hUT : T ⊆ U → (U \ T).card = c := fun hTU ↦ by
    rw [card_sdiff_of_subset hTU, hU, hT]; omega
  have hlb : l + b = n := by omega
  by_cases hTS : T ⊆ S <;> by_cases hTU : T ⊆ U <;>
    simp only [hTS, hTU, ↓reduceIte, FiniteHopfModuleCat.hom_hom_smul, map_smul, map_zero,
      FiniteHopfModuleCat.smul_hom_hom_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
  · rw [qExtTagUp_fundVec hq hlb (hST hTS) hU, qExtTagUp_fundVec hq hn hS (hUT hTU)]
    by_cases hd : Disjoint (S \ T) U
    · simp only [hd, disjoint_sdiff_comm.mp hd, ↓reduceIte]
      exact tag_migration2_mirror_scalar hq0 ha hb hTS hTU
    · simp only [hd, mt disjoint_sdiff_comm.mpr hd, ↓reduceIte, mul_zero]
  · rw [qExtTagUp_fundVec hq hlb (hST hTS) hU, ite_eq_right fun hd ↦
      hTU (subset_of_disjoint_sdiff hcard hTS hd), mul_zero, mul_zero]
  · rw [qExtTagUp_fundVec hq hn hS (hUT hTU), ite_eq_right fun hd ↦
      hTS (subset_of_disjoint_sdiff (by omega) hTU hd.symm), mul_zero, mul_zero]

/-- $\Gamma_n$ respects **Relation (2.8) (`eq:tag-migration2`)**: a left tag migrates across a
vertex with one downward strand, $(k + l)^+ \otimes k^- \to l^+$. -/
theorem gammaFree_map_tag_migration2 (hq : q - q⁻¹ ≠ 0) {n k l a b c : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hc : 0 < c) (ha : l + k = a) (hb : k + c = b) (hn : a + c = n) :
    (gammaFree K q n).map (pullRightDown (FreeSpider.split K n a l k) ≫ FreeSpider.tagUpL K n l b) =
      (gammaFree K q n).map (FreeSpider.tagUpL K n a c ▷ (FreeSpider.strandObj K n k)ᘁ ≫
        FreeSpider.mergeDown K n c k b) := by
  have hkn : k ≤ n := by omega
  have hln : l ≤ n := by omega
  have han : a ≤ n := by omega
  have hbn : b ≤ n := by omega
  have hcn : c ≤ n := by omega
  apply ObjectProperty.hom_ext
  rw [Functor.map_comp, Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom,
    gammaFree_map_pullRightDown_hom (strandIso q n a han) (strandIso q n l hln)
      (strandIso q n k hkn) (gammaFree_map_split hq hln hkn han),
    gammaFree_map_tagUpL hl (by omega) hln hbn,
    gammaFree_map_whiskerRight_hom (strandIso q n a han)
      (gammaDualIso q (strandIso q n c hcn)) (gammaDualIso q (strandIso q n k hkn))
      (gammaFree_map_tagUpL (by omega) hc han hcn),
    gammaFree_map_mergeDown hq hcn hkn hbn]
  simp only [strandDualIso, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% qExt_tag_migration2 hq ha hb hn]

/-- $\Gamma_n$ respects the mirror image of **Relation (2.8) (`eq:tag-migration2`)**: a right tag
migrates across a vertex with one downward strand, $k^- \otimes (k + l)^+ \to l^+$. -/
theorem gammaFree_map_tag_migration2_mirror (hq : q - q⁻¹ ≠ 0) {n k l a b c : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hc : 0 < c) (ha : k + l = a) (hb : c + k = b) (hn : a + c = n) :
    (gammaFree K q n).map (pullLeftDown (FreeSpider.split K n a k l) ≫ FreeSpider.tagUpR K n l b) =
      (gammaFree K q n).map ((FreeSpider.strandObj K n k)ᘁ ◁ FreeSpider.tagUpR K n a c ≫
        FreeSpider.mergeDown K n k c b) := by
  have hkn : k ≤ n := by omega
  have hln : l ≤ n := by omega
  have han : a ≤ n := by omega
  have hbn : b ≤ n := by omega
  have hcn : c ≤ n := by omega
  apply ObjectProperty.hom_ext
  rw [Functor.map_comp, Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom,
    gammaFree_map_pullLeftDown_hom (strandIso q n a han) (strandIso q n l hln)
      (strandIso q n k hkn) (gammaFree_map_split hq hkn hln han),
    gammaFree_map_tagUpR hq hl (by omega) hln hbn,
    gammaFree_map_whiskerLeft_hom (gammaDualIso q (strandIso q n k hkn))
      (strandIso q n a han) (gammaDualIso q (strandIso q n c hcn))
      (gammaFree_map_tagUpR hq (by omega) hc han hcn),
    gammaFree_map_mergeDown hq hkn hcn hbn]
  simp only [strandDualIso, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% qExt_tag_migration2_mirror hq ha hb hn]

end TagMigrationDual

end Papers.arxiv_1210_6437
