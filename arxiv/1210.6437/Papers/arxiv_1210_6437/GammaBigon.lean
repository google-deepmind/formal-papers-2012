/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaGenerators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Antiparallel Bigon Relations (2.5) under $\Gamma_n^{\mathrm{free}}$

Continues `GammaGenerators.lean` by proving:
1. Pivotal-functor compatibility with `rightCap`, `leftCup`, `partialTraceLeft`,
   `partialTraceRight`,
   `rightDualTensorIso`, `pivLeftAdj`, and `rightAdj`;
2. Antiparallel bigon relations (2.5) (`gammaFree_map_bigon2_left`,
   `gammaFree_map_bigon2_right`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

section AntiparallelBigons

variable {K : Type u} [Field K] {q : K}

/-! ### Antiparallel bigon relations (2.5) (`eq:bigon2`) and mirror -/

private theorem invCount_compl_decomp {n : ℕ} {S T : Finset (Fin n)} (hST : Disjoint S T) :
    invCount T (univ \ T) = invCount T S + invCount T ((univ \ S) \ T) := by
  have hun : univ \ T = S ∪ ((univ \ S) \ T) := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_union]
    by_cases hxS : x ∈ S
    · exact ⟨fun _ ↦ Or.inl hxS, fun _ hT ↦ Finset.disjoint_left.mp hST hxS hT⟩
    · simp [hxS]
  have hd : Disjoint S ((univ \ S) \ T) :=
    disjoint_sdiff_self_right.mono_right sdiff_subset
  rw [hun, invCount_union_right hd]

/-- The underlying morphism of the pivotal cup of an object of
$\mathcal{R}ep(\mathrm{SL}_n)$. -/
theorem leftCup_repSLn_hom (n : ℕ) (Y : RepSLn K q n) :
    (leftCup Y).hom = leftCup Y.obj := by
  rw [leftCup, leftCup, pivotalExactPairing_coevaluation, pivotalExactPairing_coevaluation,
    ← repSLn_pivotalIsoApp_inv]
  rfl

/-- The underlying morphism of the pivotal cap of an object of
$\mathcal{R}ep(\mathrm{SL}_n)$. -/
theorem rightCap_repSLn_hom (n : ℕ) (Y : RepSLn K q n) :
    (rightCap Y).hom = rightCap Y.obj := by
  rw [rightCap, rightCap, pivotalExactPairing_evaluation, pivotalExactPairing_evaluation,
    ← repSLn_pivotalIsoApp_hom]
  rfl

/-- The underlying morphism of a left partial trace in $\mathcal{R}ep(\mathrm{SL}_n)$. -/
theorem partialTraceLeft_repSLn_hom (n : ℕ)
    (Y X : RepSLn K q n) (f : Y ⊗ X ⟶ Y ⊗ X) :
    (partialTraceLeft f).hom = partialTraceLeft (A := Y.obj) (X := X.obj) (Y := X.obj) f.hom := by
  simp only [partialTraceLeft, ObjectProperty.FullSubcategory.comp_hom]
  rw [← leftCup_repSLn_hom]
  rfl

/-- The underlying morphism of a right partial trace in $\mathcal{R}ep(\mathrm{SL}_n)$. -/
theorem partialTraceRight_repSLn_hom (n : ℕ)
    (X Y : RepSLn K q n) (f : X ⊗ Y ⟶ X ⊗ Y) :
    (partialTraceRight f).hom =
      partialTraceRight (A := Y.obj) (X := X.obj) (Y := X.obj) f.hom := by
  simp only [partialTraceRight, ObjectProperty.FullSubcategory.comp_hom]
  rw [← rightCap_repSLn_hom]
  rfl

/-- The underlying morphism of a pivotal left adjunct in $\mathcal{R}ep(\mathrm{SL}_n)$. -/
theorem pivLeftAdj_repSLn_hom (n : ℕ)
    (Y Z : RepSLn K q n) (g : Y ⊗ Z ⟶ 𝟙_ _) :
    (pivLeftAdj Y Z g).hom = pivLeftAdj Y.obj Z.obj g.hom := by
  simp only [pivLeftAdj, ObjectProperty.FullSubcategory.comp_hom]
  rw [← leftCup_repSLn_hom]
  rfl

/-- The sum of $q^{l(n - k - l) - 2\ell(T, S^c \setminus T)}$ over the $l$-element subsets $T$
disjoint from a $k$-element subset $S$ is the quantum binomial coefficient
$\binom{n - k}{l}_q$ (`arXiv:1210.6437v4`, Lemma 3.2.2). -/
private theorem sum_ite_disjoint_zpow_neg (hq0 : q ≠ 0) {n k : ℕ} (l : ℕ) {S : Finset (Fin n)}
    (hS : S.card = k) :
    ∑ T ∈ powersetCard l (univ : Finset (Fin n)), (if Disjoint T S then
        q ^ ((l : ℤ) * (((n - k : ℕ) : ℤ) - l) -
          2 * (invCount T ((univ \ S) \ T) : ℤ)) else 0) =
      qBinom q ((n - k : ℕ) : ℤ) l := by
  have hcard : (univ \ S).card = n - k := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS]
  have hfilter : {T ∈ powersetCard l (univ : Finset (Fin n)) | Disjoint T S} =
      powersetCard l (univ \ S) := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_sdiff, subset_univ, true_and, and_comm]
  rw [← sum_filter, hfilter, ← hcard, qBinom_eq_sum_invCount_neg_subset hq0 (univ \ S) l, hcard,
    mul_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [← zpow_add₀ hq0]
  congr 1

/-- The sum of $q^{2\ell(T, S^c \setminus T) - l(n - k - l)}$ over the $l$-element subsets $T$
disjoint from a $k$-element subset $S$ is the quantum binomial coefficient
$\binom{n - k}{l}_q$ (`arXiv:1210.6437v4`, Lemma 3.2.2). -/
private theorem sum_ite_disjoint_zpow (hq0 : q ≠ 0) {n k : ℕ} (l : ℕ) {S : Finset (Fin n)}
    (hS : S.card = k) :
    ∑ T ∈ powersetCard l (univ : Finset (Fin n)), (if Disjoint S T then
        q ^ (2 * (invCount T ((univ \ S) \ T) : ℤ) -
          (l : ℤ) * (((n - k : ℕ) : ℤ) - l)) else 0) =
      qBinom q ((n - k : ℕ) : ℤ) l := by
  have hcard : (univ \ S).card = n - k := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS]
  have hfilter : {T ∈ powersetCard l (univ : Finset (Fin n)) | Disjoint S T} =
      powersetCard l (univ \ S) := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_sdiff, subset_univ, true_and, and_comm,
      disjoint_comm]
  rw [← sum_filter, hfilter, ← hcard, qBinom_eq_sum_invCount_subset hq0 (univ \ S) l, hcard,
    mul_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [← zpow_add₀ hq0]
  congr 1; ring

/-- **Relation (2.5)** in the quantum exterior algebra: the left partial trace of
$M' \circ M$ on $\bigwedge_q^l \otimes \bigwedge_q^k$ is $\binom{n - k}{l}_q$ times the identity
of $\bigwedge_q^k$. On $x_S$ it is the sum over the $l$-element subsets $T$ disjoint from $S$ of
the scalars of the cup, the multiplication and the bent comultiplication. -/
theorem bigon2_left_rep (hq : q - q⁻¹ ≠ 0) {n k l m : ℕ} (h : l + k = m)
    (hm : m ≤ n) :
    partialTraceLeft (qExtMerge q n l k m ≫ qExtSplit q n m l k) =
      qBinom q ((n - k : ℕ) : ℤ) l • 𝟙 (fundObj K q n k) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  refine fundObj_ext fun S hS ↦ ?_
  have hterm : ∀ T ∈ powersetCard l (univ : Finset (Fin n)),
      q ^ ((l : ℤ) * ((n : ℤ) - l) - 2 * (invCount T (univ \ T) : ℤ)) •
        (pullLeftDown (qExtSplit q n m l k)).hom.hom
          (FiniteHopfModuleCat.tmul (fundDualVec T) ((qExtMerge q n l k m).hom.hom
            (FiniteHopfModuleCat.tmul (fundVec T) (fundVec S)))) =
      (if Disjoint T S then
        q ^ ((l : ℤ) * (((n - k : ℕ) : ℤ) - l) -
          2 * (invCount T ((univ \ S) \ T) : ℤ)) else 0) • fundVec S := by
    intro T hT
    replace hT := mem_powersetCard_univ.mp hT
    rw [qExtMerge_fundVec h (.inl hT)]
    by_cases hd : Disjoint T S
    · simp only [hd, ↓reduceIte, FiniteHopfModuleCat.tmul_smul,
        FiniteHopfModuleCat.hom_hom_smul, pullLeftDown_qExtSplit_fundVec h hT,
        subset_union_left, union_sdiff_cancel_left hd, smul_smul]
      congr 1
      have hcompl := invCount_compl_decomp hd.symm
      have hsw := invCount_add_swap hd
      rw [hT, hS] at hsw
      rw [neg_pow_invCount_mul_zpow_swap hq0 hT hS hd, ← zpow_add₀ hq0]
      congr 1
      zify at hcompl hsw
      rw [Nat.cast_sub (by omega), hcompl]
      linarith
    · simp only [hd, ↓reduceIte, FiniteHopfModuleCat.tmul_zero, map_zero, smul_zero,
        zero_smul]
  rw [partialTraceLeft_comp]
  simp only [FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.leftUnitor_inv_hom_hom_apply,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul, leftCup_fundObj_apply hq,
    FiniteHopfModuleCat.sum_tmul, FiniteHopfModuleCat.smul_tmul, map_sum,
    FiniteHopfModuleCat.hom_hom_smul, FiniteHopfModuleCat.associator_hom_hom_hom_tmul,
    FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul,
    FiniteHopfModuleCat.smul_hom_hom_apply, FiniteHopfModuleCat.id_hom_hom_apply]
  rw [sum_congr rfl hterm, ← sum_smul, sum_ite_disjoint_zpow_neg hq0 l hS]

/-- $\Gamma_n$ respects **Relation (2.5) (`eq:bigon2`)**: an antiparallel bigon on $k^+$ with a
downward strand $l^-$ on the left is a quantum binomial coefficient. -/
theorem gammaFree_map_bigon2_left (hq : q - q⁻¹ ≠ 0) {n k l m : ℕ}
    (h : l + k = m) (hm : m ≤ n) :
    (gammaFree K q n).map
        (partialTraceLeft (FreeSpider.merge K n l k m ≫ FreeSpider.split K n m l k)) =
      (gammaFree K q n).map
        (qBinom q ((n : ℤ) - k) l • 𝟙 (FreeSpider.strandObj K n k)) := by
  let F := gammaFree K q n
  let hsub := hq
  have hk : k ≤ n := by omega
  have hl : l ≤ n := by omega
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, ← Nat.cast_sub hk]
  apply ObjectProperty.hom_ext
  apply (cancel_epi (strandIso q n k hk).inv).mp
  apply (cancel_mono (strandIso q n k hk).hom).mp
  simp only [Category.assoc]
  rw [pivotalFunctor_map_partialTraceLeft, partialTraceLeft_repSLn_hom,
    partialTraceLeft_congr (strandIso q n l (by omega))
      (strandIso q n k (by omega))]
  have hinner' : (strandTensorIso q n l k (by omega) (by omega)).inv ≫
      (F.map (FreeSpider.merge K n l k m ≫ FreeSpider.split K n m l k)).hom ≫
      (strandTensorIso q n l k (by omega) (by omega)).hom =
      qExtMerge q n l k m ≫ qExtSplit q n m l k := by
    rw [F.map_comp, ObjectProperty.FullSubcategory.comp_hom,
      gammaFree_map_merge hsub (by omega) (by omega) hm,
      gammaFree_map_split hsub (by omega) (by omega) hm]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hinner :
      ((strandIso q n l (by omega)).inv ⊗ₘ (strandIso q n k (by omega)).inv) ≫
        (μ F (FreeSpider.strandObj K n l) (FreeSpider.strandObj K n k) ≫
          F.map (FreeSpider.merge K n l k m ≫ FreeSpider.split K n m l k) ≫
          δ F (FreeSpider.strandObj K n l) (FreeSpider.strandObj K n k)).hom ≫
        ((strandIso q n l (by omega)).hom ⊗ₘ (strandIso q n k (by omega)).hom) =
      qExtMerge q n l k m ≫ qExtSplit q n m l k := by
    simpa only [strandTensorIso, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
      using hinner'
  rw [hinner, bigon2_left_rep hq h hm]
  rw [repSLn_smul_hom, ObjectProperty.FullSubcategory.id_hom]
  simp [Linear.comp_smul, Linear.smul_comp]

/-- The mirror image of **Relation (2.5)** in the quantum exterior algebra: the right partial
trace of $M' \circ M$ on $\bigwedge_q^k \otimes \bigwedge_q^l$ is $\binom{n - k}{l}_q$ times the
identity of $\bigwedge_q^k$. -/
theorem bigon2_right_rep (hq : q - q⁻¹ ≠ 0) {n k l m : ℕ} (h : k + l = m)
    (hm : m ≤ n) :
    partialTraceRight (qExtMerge q n k l m ≫ qExtSplit q n m k l) =
      qBinom q ((n - k : ℕ) : ℤ) l • 𝟙 (fundObj K q n k) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  refine fundObj_ext fun S hS ↦ ?_
  have hterm : ∀ T ∈ powersetCard l (univ : Finset (Fin n)),
      (pullRightDown (qExtSplit q n m k l)).hom.hom
          (FiniteHopfModuleCat.tmul ((qExtMerge q n k l m).hom.hom
            (FiniteHopfModuleCat.tmul (fundVec S) (fundVec T))) (fundDualVec T)) =
      (if Disjoint S T then
        q ^ (2 * (invCount T ((univ \ S) \ T) : ℤ) -
          (l : ℤ) * (((n - k : ℕ) : ℤ) - l)) else 0) • fundVec S := by
    intro T hT
    replace hT := mem_powersetCard_univ.mp hT
    rw [qExtMerge_fundVec h (.inl hS)]
    by_cases hd : Disjoint S T
    · simp only [hd, ↓reduceIte, FiniteHopfModuleCat.smul_tmul,
        FiniteHopfModuleCat.hom_hom_smul, pullRightDown_qExtSplit_fundVec hq h _ hT,
        subset_union_right, union_sdiff_cancel_right hd, smul_smul]
      congr 1
      have hcompl := invCount_compl_decomp hd
      have hsw := invCount_add_swap hd
      rw [hT, hS] at hsw
      rw [← mul_assoc, ← mul_assoc, mul_assoc ((-q) ^ invCount S T),
        neg_pow_invCount_mul_zpow_swap hq0 hS hT hd, ← zpow_add₀ hq0]
      congr 1
      zify at hcompl hsw
      rw [Nat.cast_sub (by omega), hcompl]
      linarith
    · simp only [hd, ↓reduceIte, FiniteHopfModuleCat.zero_tmul, map_zero, zero_smul]
  rw [partialTraceRight_comp]
  simp only [FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.rightUnitor_inv_hom_hom_apply,
    FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul, coeval_fundObj_apply,
    FiniteHopfModuleCat.tmul_sum, map_sum, FiniteHopfModuleCat.associator_inv_hom_hom_tmul,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul,
    FiniteHopfModuleCat.smul_hom_hom_apply, FiniteHopfModuleCat.id_hom_hom_apply]
  rw [sum_congr rfl hterm, ← sum_smul, sum_ite_disjoint_zpow hq0 l hS]

/-- $\Gamma_n$ respects the mirror image of **Relation (2.5) (`eq:bigon2`)**, with the downward
strand $l^-$ on the right. -/
theorem gammaFree_map_bigon2_right (hq : q - q⁻¹ ≠ 0) {n k l m : ℕ}
    (h : k + l = m) (hm : m ≤ n) :
    (gammaFree K q n).map
        (partialTraceRight (FreeSpider.merge K n k l m ≫ FreeSpider.split K n m k l)) =
      (gammaFree K q n).map
        (qBinom q ((n : ℤ) - k) l • 𝟙 (FreeSpider.strandObj K n k)) := by
  let F := gammaFree K q n
  let hsub := hq
  have hk : k ≤ n := by omega
  have hl : l ≤ n := by omega
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, ← Nat.cast_sub hk]
  apply ObjectProperty.hom_ext
  apply (cancel_epi (strandIso q n k hk).inv).mp
  apply (cancel_mono (strandIso q n k hk).hom).mp
  simp only [Category.assoc]
  rw [pivotalFunctor_map_partialTraceRight, partialTraceRight_repSLn_hom,
    partialTraceRight_congr (strandIso q n k (by omega))
      (strandIso q n l (by omega))]
  have hinner' : (strandTensorIso q n k l (by omega) (by omega)).inv ≫
      (F.map (FreeSpider.merge K n k l m ≫ FreeSpider.split K n m k l)).hom ≫
      (strandTensorIso q n k l (by omega) (by omega)).hom =
      qExtMerge q n k l m ≫ qExtSplit q n m k l := by
    rw [F.map_comp, ObjectProperty.FullSubcategory.comp_hom,
      gammaFree_map_merge hsub (by omega) (by omega) hm,
      gammaFree_map_split hsub (by omega) (by omega) hm]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hinner :
      ((strandIso q n k (by omega)).inv ⊗ₘ (strandIso q n l (by omega)).inv) ≫
        (μ F (FreeSpider.strandObj K n k) (FreeSpider.strandObj K n l) ≫
          F.map (FreeSpider.merge K n k l m ≫ FreeSpider.split K n m k l) ≫
          δ F (FreeSpider.strandObj K n k) (FreeSpider.strandObj K n l)).hom ≫
        ((strandIso q n k (by omega)).hom ⊗ₘ (strandIso q n l (by omega)).hom) =
      qExtMerge q n k l m ≫ qExtSplit q n m k l := by
    simpa only [strandTensorIso, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
      using hinner'
  rw [hinner, bigon2_right_rep hq h hm]
  rw [repSLn_smul_hom, ObjectProperty.FullSubcategory.id_hom]
  simp [Linear.comp_smul, Linear.smul_comp]

end AntiparallelBigons

end Papers.arxiv_1210_6437
