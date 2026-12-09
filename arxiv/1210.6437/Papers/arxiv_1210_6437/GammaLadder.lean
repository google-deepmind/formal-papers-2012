/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaTagMig2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Pivotal Functor $\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \to \mathcal{R}ep(\mathrm{SL}_n)$

Completes the verification of all remaining spider relations under `gammaFree`:
- Parallel bigon Eq. (2.4) (`gammaFree_bigon1`);
- Square removal Eq. (2.9) and its mirror (`gammaFree_square_removal_E`,
  `gammaFree_square_removal_F`);
- Square switch Eq. (2.10) and its mirror (`gammaFree_square_switch_FE`,
  `gammaFree_square_switch_EF`), proved via Eq. (3.7) (`commutator_subset_sum`) and Lusztig
  induction;

and constructs the $K$-linear pivotal functor
`gammaFunctor : Spider K q n ⥤ RepSLn hq.sub_inv_ne_zero n` (**Theorem 3.2.1 `thm:gamma`** of
Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality*, `arXiv:1210.6437v4`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section ParallelBigon

variable {K : Type u} [Field K] {q : K}

attribute [local instance] repSLnRigidCategory repSLnPivotalCategory

/-- Parallel bigon identity directly on `fundObj`:
$\mathrm{mul}_{k,l} \circ \mathrm{comul}_{k,l} = \begin{bmatrix} k + l \\ l \end{bmatrix}_q
\mathrm{id}$. -/
theorem qExtComul_comp_qExtMul (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) :
    qExtComul hq n k l ≫ qExtMul hq n k l =
      quantumBinomial q (k + l) l • 𝟙 (fundObj hq n (k + l)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  apply fundObj_ext; intro S
  simp only [hom_hom_comp_apply]
  rw [qExtComul_fundVec, hom_hom_tensor_smul, map_sum]
  have hterm : ∀ A ∈ (powersetCard k S.val).attach,
      (qExtMul hq n k l).hom.hom
        ((-q) ^ (-(invCount (S.val \ A.val) A.val : ℤ)) •
          BialgebraModule.tmul K (UqSl K q n)
            (fundVec (hq := hq) ⟨A.val, (mem_powersetCard.mp A.property).right⟩)
            (fundVec (hq := hq) ⟨S.val \ A.val, by
              have h := mem_powersetCard.mp A.property
              rw [card_sdiff_of_subset h.left, S.property, h.right]; omega⟩)) =
      ((-1 : K) ^ (k * l) * q ^ (-(k * l : ℤ)) * q ^ (2 * (invCount A.val (S.val \ A.val) : ℤ))) •
        fundVec (hq := hq) S := by
    intro A _
    have hA := mem_powersetCard.mp A.property
    have hdisj : Disjoint A.val (S.val \ A.val) := disjoint_sdiff_self_right
    have hunion : A.val ∪ (S.val \ A.val) = S.val := union_sdiff_of_subset hA.left
    rw [hom_hom_tensor_smul, qExtMul_fundVec]
    simp only [hdisj, ↓reduceDIte, smul_smul]
    have hvec : (⟨A.val ∪ (S.val \ A.val), by
        rw [card_union_of_disjoint hdisj, hA.right, card_sdiff_of_subset hA.left, S.property,
          hA.right]; omega⟩ :
        SubsetCard n (k + l)) = S := Subtype.ext hunion
    rw [hvec]
    congr 1
    have hsw : invCount A.val (S.val \ A.val) + invCount (S.val \ A.val) A.val = k * l := by
      have h := invCount_add_swap hdisj
      rw [hA.right, card_sdiff_of_subset hA.left, S.property, hA.right] at h
      simpa only [Nat.add_sub_cancel_left] using h
    have hswZ : (invCount A.val (S.val \ A.val) : ℤ) + invCount (S.val \ A.val) A.val =
        (k : ℤ) * l := by
      exact_mod_cast hsw
    have hnq : (-q : K) ≠ 0 := neg_ne_zero.mpr hq0
    rw [← zpow_natCast (-q), ← zpow_add₀ hnq, show (-q : K) = (-1 : K) * q by ring, mul_zpow]
    have hexp : -(invCount (S.val \ A.val) A.val : ℤ) + (invCount A.val (S.val \ A.val) : ℤ) =
        2 * (invCount A.val (S.val \ A.val) : ℤ) - (k : ℤ) * l := by linarith
    rw [hexp, zpow_sub₀ (by norm_num), zpow_sub₀ hq0, zpow_mul, zpow_two, neg_one_mul, neg_neg,
      one_zpow, one_div]
    have hneg_inv : ((-1 : K) ^ ((k : ℤ) * l))⁻¹ = (-1 : K) ^ (k * l) := by
      have h1 : ((-1 : K) ^ ((k : ℤ) * l)) = (-1 : K) ^ (k * l) := by
        rw [← zpow_natCast, Nat.cast_mul]
      rw [h1, ← inv_pow, inv_neg, inv_one]
    rw [hneg_inv]
    have hsub : q ^ (2 * (invCount A.val (S.val \ A.val) : ℤ)) / q ^ ((k : ℤ) * l) =
        q ^ (-(k * l : ℤ)) * q ^ (2 * (invCount A.val (S.val \ A.val) : ℤ)) := by
      rw [div_eq_mul_inv, ← zpow_neg]; ring
    rw [hsub]; ring
  rw [sum_congr rfl hterm, ← sum_smul, smul_smul]
  have hsum : (∑ A ∈ (powersetCard k S.val).attach,
      (-1 : K) ^ (k * l) * q ^ (-(k * l : ℤ)) * q ^ (2 * (invCount A.val (S.val \ A.val) : ℤ))) =
      (-1 : K) ^ (k * l) *
        (q ^ (-(k * l : ℤ)) *
          ∑ A ∈ powersetCard k S.val, q ^ (2 * (invCount A (S.val \ A) : ℤ))) := by
    rw [← sum_attach (powersetCard k S.val) (fun A ↦ q ^ (2 * (invCount A (S.val \ A) : ℤ))),
      mul_sum, mul_sum]
    refine sum_congr rfl fun A _ ↦ by ring
  rw [hsum]
  have hbin := qBinom_eq_sum_invCount_subset hq0 S.val k
  rw [S.property] at hbin
  have hsub : ((k + l : ℕ) : ℤ) - (k : ℤ) = (l : ℤ) := by omega
  have hkl : -((k : ℤ) * ((k + l : ℕ) - k)) = -((k : ℤ) * l) := by rw [hsub]
  rw [hkl] at hbin
  have hsymm : quantumBinomial q (k + l) k = quantumBinomial q (k + l) l := by
    have h := quantumBinomial_symm (q := q) (n := k + l) (k := l) (Nat.le_add_left l k)
    simpa only [Nat.add_sub_cancel] using h
  rw [← hbin, hsymm]
  have hsign : (-1 : K) ^ (k * l) * (-1 : K) ^ (k * l) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsc : (-1 : K) ^ (k * l) * ((-1 : K) ^ (k * l) * quantumBinomial q (k + l) l) =
      quantumBinomial q (k + l) l := by
    rw [← mul_assoc, hsign, one_mul]
  rw [hsc]; rfl

/-- **Relation (2.4) (`eq:bigon1`)** holds under `gammaFree`. -/
theorem gammaFree_bigon1 (hq : IsGenericQuantumParameter q) {n k l : ℕ} (hkl : k + l ≤ n) :
    (gammaFree hq.sub_inv_ne_zero n).map
      (FreeSpider.split0n K n k l hkl ≫ FreeSpider.merge0n K n k l hkl -
        qBinom q ((k + l : ℕ) : ℤ) l • 𝟙 (FreeSpider.strandObj K n (k + l) .up)) = 0 := by
  let hq' := hq.sub_inv_ne_zero
  let F := gammaFree hq' n
  rw [Functor.map_sub, sub_eq_zero]
  apply ObjectProperty.hom_ext
  apply (cancel_epi (strandIso hq' n (k + l) hkl).inv).mp
  apply (cancel_mono (strandIso hq' n (k + l) hkl).hom).mp
  have hsp := gammaFree_map_split0n hq' hkl
  have hm := gammaFree_map_merge0n hq' hkl
  have hLHS :
      (strandIso hq' n (k + l) hkl).inv ≫
        (F.map (FreeSpider.split0n K n k l hkl ≫ FreeSpider.merge0n K n k l hkl)).hom ≫
        (strandIso hq' n (k + l) hkl).hom =
      qExtComul hq' n k l ≫ qExtMul hq' n k l := by
    rw [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    have hδμ : (δ F (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)).hom ≫
        (μ F (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)).hom = 𝟙 _ :=
      congrArg (fun f ↦ f.hom)
        (δ_μ F (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up))
    calc (strandIso hq' n (k + l) hkl).inv ≫
          (F.map (FreeSpider.split0n K n k l hkl)).hom ≫
          (F.map (FreeSpider.merge0n K n k l hkl)).hom ≫
          (strandIso hq' n (k + l) hkl).hom
        = (strandIso hq' n (k + l) hkl).inv ≫
            (F.map (FreeSpider.split0n K n k l hkl)).hom ≫
            (δ F (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)).hom ≫
            (μ F (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)).hom ≫
            (F.map (FreeSpider.merge0n K n k l hkl)).hom ≫
            (strandIso hq' n (k + l) hkl).hom := by
              rw [reassoc_of% hδμ]
      _ = (strandIso hq' n (k + l) hkl).inv ≫
            (F.map (FreeSpider.split0n K n k l hkl)).hom ≫
            (δ F (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)).hom ≫
            ((strandIso hq' n k (by omega)).hom ⊗ₘ (strandIso hq' n l (by omega)).hom) ≫
            qExtMul hq' n k l := by rw [hm]
      _ = qExtComul hq' n k l ≫ qExtMul hq' n k l := by
            rw [← Category.assoc ((δ F _ _).hom), ← Category.assoc ((F.map _).hom),
              ← Category.assoc ((strandIso _ _ _ _).inv), hsp]
  -- Fold `gammaFree hq.sub_inv_ne_zero n` into `F` on both sides
  change (strandIso hq' n (k + l) hkl).inv ≫
      (F.map (FreeSpider.split0n K n k l hkl ≫ FreeSpider.merge0n K n k l hkl)).hom ≫
      (strandIso hq' n (k + l) hkl).hom =
    (strandIso hq' n (k + l) hkl).inv ≫
      (F.map (qBinom q ((k + l : ℕ) : ℤ) l • 𝟙 (FreeSpider.strandObj K n (k + l) .up))).hom ≫
      (strandIso hq' n (k + l) hkl).hom
  rw [hLHS, qExtComul_comp_qExtMul, F.map_smul, F.map_id]
  have hRHS :
      (strandIso hq' n (k + l) hkl).inv ≫
        (qBinom q ((k + l : ℕ) : ℤ) l •
          𝟙 (F.obj (FreeSpider.strandObj K n (k + l) .up))).hom ≫
        (strandIso hq' n (k + l) hkl).hom =
      quantumBinomial q (k + l) l • 𝟙 (fundObj hq' n (k + l)) := by
    -- Unfold `ObjectProperty.FullSubcategory` scalar multiplication and identity `.hom`
    change (strandIso hq' n (k + l) hkl).inv ≫
      (qBinom q ((k + l : ℕ) : ℤ) l • 𝟙 _) ≫ (strandIso hq' n (k + l) hkl).hom = _
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id, qBinom_natCast hq]
  exact hRHS.symm

end ParallelBigon

section LadderOperators

variable {K : Type u} [Field K] {q : K}

attribute [local instance] repSLnRigidCategory repSLnPivotalCategory

/-- Ladder operator $E^{(s)} : \bigwedge_q^k \otimes \bigwedge_q^l \to
\bigwedge_q^{k-s} \otimes \bigwedge_q^{l+s}$ directly on `fundObj` (zero when $s > k$). -/
def repLadderE (hq : q - q⁻¹ ≠ 0) (n k l s : ℕ) :
    fundObj hq n k ⊗ fundObj hq n l ⟶ fundObj hq n (k - s) ⊗ fundObj hq n (l + s) :=
  if hs : s ≤ k then
    (((eqToIso (congrArg (fundObj hq n) (Nat.sub_add_cancel hs).symm)).hom ≫
        qExtComul hq n (k - s) s) ▷ fundObj hq n l) ≫
    (α_ (fundObj hq n (k - s)) (fundObj hq n s) (fundObj hq n l)).hom ≫
    (fundObj hq n (k - s) ◁
      (qExtMul hq n s l ≫ (eqToIso (congrArg (fundObj hq n) (Nat.add_comm s l))).hom))
  else 0

lemma repLadderE_of_le (hq : q - q⁻¹ ≠ 0) {n k l s : ℕ} (hs : s ≤ k) :
    repLadderE hq n k l s =
      (((eqToIso (congrArg (fundObj hq n) (Nat.sub_add_cancel hs).symm)).hom ≫
          qExtComul hq n (k - s) s) ▷ fundObj hq n l) ≫
      (α_ (fundObj hq n (k - s)) (fundObj hq n s) (fundObj hq n l)).hom ≫
      (fundObj hq n (k - s) ◁
        (qExtMul hq n s l ≫ (eqToIso (congrArg (fundObj hq n) (Nat.add_comm s l))).hom)) := by
  unfold repLadderE; simp only [hs, ↓reduceDIte]

/-- Ladder operator $F^{(r)} : \bigwedge_q^k \otimes \bigwedge_q^l \to
\bigwedge_q^{k+r} \otimes \bigwedge_q^{l-r}$ directly on `fundObj` (zero when $r > l$). -/
def repLadderF (hq : q - q⁻¹ ≠ 0) (n k l r : ℕ) :
    fundObj hq n k ⊗ fundObj hq n l ⟶ fundObj hq n (k + r) ⊗ fundObj hq n (l - r) :=
  if hr : r ≤ l then
    (fundObj hq n k ◁
      ((eqToIso (congrArg (fundObj hq n) (Nat.add_sub_of_le hr).symm)).hom ≫
        qExtComul hq n r (l - r))) ≫
    (α_ (fundObj hq n k) (fundObj hq n r) (fundObj hq n (l - r))).inv ≫
    (qExtMul hq n k r ▷ fundObj hq n (l - r))
  else 0

lemma repLadderF_of_le (hq : q - q⁻¹ ≠ 0) {n k l r : ℕ} (hr : r ≤ l) :
    repLadderF hq n k l r =
      (fundObj hq n k ◁
        ((eqToIso (congrArg (fundObj hq n) (Nat.add_sub_of_le hr).symm)).hom ≫
          qExtComul hq n r (l - r))) ≫
      (α_ (fundObj hq n k) (fundObj hq n r) (fundObj hq n (l - r))).inv ≫
      (qExtMul hq n k r ▷ fundObj hq n (l - r)) := by
  unfold repLadderF; simp only [hr, ↓reduceDIte]

lemma strandIso_eqToIso (hq : q - q⁻¹ ≠ 0) {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hab : a = b) (h : FreeSpider.strandObj K n a .up = FreeSpider.strandObj K n b .up) :
    (strandIso hq n a ha).inv ≫ ((gammaFree hq n).map (eqToIso h).hom).hom ≫
      (strandIso hq n b hb).hom = (eqToIso (congrArg (fundObj hq n) hab)).hom := by
  subst hab
  simp only [eqToIso_refl, Iso.refl_hom, CategoryTheory.Functor.map_id,
    ObjectProperty.FullSubcategory.id_hom, Category.id_comp, Iso.inv_hom_id]

/-- `fundObj hq n m` is a zero object when `m > n`. -/
private lemma fundObj_eq_zero_of_gt (hq : q - q⁻¹ ≠ 0) {n m : ℕ} (hm : n < m)
    (v : fundObj hq n m) : v = 0 := by
  rw [fundObj_basis_decomp (hq := hq) v]
  refine sum_eq_zero fun S _ ↦ ?_
  have := S.property ▸ Finset.card_le_univ S.val
  simp only [Fintype.card_fin] at this
  omega

lemma repLadderE_eq_zero_of_gt (hq : q - q⁻¹ ≠ 0) {n k l s : ℕ} (h : n < l + s) :
    repLadderE hq n k l s = 0 := by
  apply fundObj_tensor_ext; intro S T
  have he : ∀ (x : (fundObj hq n (k - s) ⊗ fundObj hq n (l + s) :
      FiniteHopfModuleCat K (UqSl K q n))), x = 0 := by
    intro x
    let e := BialgebraModule.tensorEquiv K (UqSl K q n)
      (fundObj hq n (k - s)) (fundObj hq n (l + s))
    apply e.injective; rw [map_zero]
    refine TensorProduct.inductionOn (motive := fun y ↦ y = 0) (e x) ?_ ?_
    · intro a b
      rw [fundObj_eq_zero_of_gt hq h b, TensorProduct.tmul_zero]
    · intro y₁ y₂ h1 h2; rw [h1, h2, add_zero]
  exact he _

lemma repLadderF_eq_zero_of_gt (hq : q - q⁻¹ ≠ 0) {n k l r : ℕ} (h : n < k + r) :
    repLadderF hq n k l r = 0 := by
  apply fundObj_tensor_ext; intro S T
  have he : ∀ (x : (fundObj hq n (k + r) ⊗ fundObj hq n (l - r) :
      FiniteHopfModuleCat K (UqSl K q n))), x = 0 := by
    intro x
    let e := BialgebraModule.tensorEquiv K (UqSl K q n)
      (fundObj hq n (k + r)) (fundObj hq n (l - r))
    apply e.injective; rw [map_zero]
    refine TensorProduct.inductionOn (motive := fun y ↦ y = 0) (e x) ?_ ?_
    · intro a b
      rw [fundObj_eq_zero_of_gt hq h a, TensorProduct.zero_tmul]
    · intro y₁ y₂ h1 h2; rw [h1, h2, add_zero]
  exact he _

/-- `strandIso` conjugates `gammaFree (FreeSpider.ladderE k l s)` to `repLadderE`. -/
theorem gammaFree_map_ladderE (hq : q - q⁻¹ ≠ 0) {n k l s : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) (hs : s ≤ k) (hls : l + s ≤ n) :
    ((strandIso hq n k hk).inv ⊗ₘ (strandIso hq n l hl).inv) ≫
      (μ (gammaFree hq n) (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)).hom ≫
      ((gammaFree hq n).map (FreeSpider.ladderE K n k l s)).hom ≫
      (δ (gammaFree hq n) (FreeSpider.strandObj K n (k - s) .up)
        (FreeSpider.strandObj K n (l + s) .up)).hom ≫
      ((strandIso hq n (k - s) (by omega)).hom ⊗ₘ (strandIso hq n (l + s) hls).hom) =
      repLadderE hq n k l s := by
  let F := gammaFree hq n
  let Sk := FreeSpider.strandObj K n k .up
  let Sl := FreeSpider.strandObj K n l .up
  let Sks := FreeSpider.strandObj K n (k - s) .up
  let Ss := FreeSpider.strandObj K n s .up
  let Sls := FreeSpider.strandObj K n (l + s) .up
  have hlE : FreeSpider.ladderE K n k l s =
      (((eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
          FreeSpider.split0n K n (k - s) s (by omega)) ▷ Sl) ≫
      (α_ Sks Ss Sl).hom ≫
      (Sks ◁ (FreeSpider.merge0n K n s l (by omega) ≫
        (eqToIso (by rw [Nat.add_comm])).hom)) := by
    simp only [FreeSpider.ladderE, hk, hl, hs, hls, and_self, ↓reduceDIte]
    rfl
  rw [hlE]
  have hRep :
      μ F Sk Sl ≫ F.map ((((eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
          FreeSpider.split0n K n (k - s) s (by omega)) ▷ Sl) ≫
        (α_ Sks Ss Sl).hom ≫
        (Sks ◁ (FreeSpider.merge0n K n s l (by omega) ≫
          (eqToIso (by rw [Nat.add_comm])).hom))) ≫ δ F Sks Sls =
      ((F.map ((eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
          FreeSpider.split0n K n (k - s) s (by omega)) ≫ δ F Sks Ss) ▷ F.obj Sl) ≫
      (α_ (F.obj Sks) (F.obj Ss) (F.obj Sl)).hom ≫
      (F.obj Sks ◁ (μ F Ss Sl ≫
        F.map (FreeSpider.merge0n K n s l (by omega) ≫
          (eqToIso (by rw [Nat.add_comm])).hom))) := by
    simp only [F.map_comp, Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc]
    have ha : (δ F Sks Ss ▷ F.obj Sl) ≫ (α_ (F.obj Sks) (F.obj Ss) (F.obj Sl)).hom ≫
        (F.obj Sks ◁ μ F Ss Sl) ≫ μ F Sks (Ss ⊗ Sl) =
        μ F (Sks ⊗ Ss) Sl ≫ F.map (α_ Sks Ss Sl).hom := by
      have h := congrArg ((δ F Sks Ss ▷ F.obj Sl) ≫ ·)
        (Functor.LaxMonoidal.associativity F Sks Ss Sl).symm
      simp only [← MonoidalCategory.comp_whiskerRight_assoc, δ_μ F Sks Ss,
        MonoidalCategory.id_whiskerRight, Category.id_comp] at h
      exact h
    rw [← reassoc_of% ha, ← Functor.LaxMonoidal.μ_natural_right_assoc, μ_δ, Category.comp_id]
    simp only [F.map_comp, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  have hRep_hom := congrArg (fun f ↦ f.hom) hRep
  simp only [ObjectProperty.FullSubcategory.comp_hom] at hRep_hom
  rw [reassoc_of% hRep_hom]
  unfold repLadderE
  simp only [hs, ↓reduceDIte]
  have hsp : (strandIso hq n k hk).inv ≫
      (F.map ((eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
        FreeSpider.split0n K n (k - s) s (by omega))).hom ≫
      (δ F Sks Ss).hom ≫
      ((strandIso hq n (k - s) (by omega)).hom ⊗ₘ (strandIso hq n s (by omega)).hom) =
      (eqToIso (congrArg (fundObj hq n) (Nat.sub_add_cancel hs).symm)).hom ≫
        qExtComul hq n (k - s) s := by
    rw [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    let eMid := strandIso hq n (k - s + s) (by omega)
    rw [← Iso.hom_inv_id_assoc eMid
        ((F.map (FreeSpider.split0n K n (k - s) s (by omega))).hom ≫ _),
      ← Category.assoc ((F.map (eqToIso _).hom).hom) eMid.hom,
      ← Category.assoc (strandIso hq n k hk).inv,
      strandIso_eqToIso (hab := (Nat.sub_add_cancel hs).symm), gammaFree_map_split0n]
  have hm : ((strandIso hq n s (by omega)).inv ⊗ₘ (strandIso hq n l hl).inv) ≫
      (μ F Ss Sl).hom ≫
      (F.map (FreeSpider.merge0n K n s l (by omega) ≫
        (eqToIso (by rw [Nat.add_comm])).hom)).hom ≫
      (strandIso hq n (l + s) hls).hom =
      qExtMul hq n s l ≫ (eqToIso (congrArg (fundObj hq n) (Nat.add_comm s l))).hom := by
    rw [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    let eMid := strandIso hq n (s + l) (by omega)
    rw [← Iso.hom_inv_id_assoc eMid
        ((F.map (eqToIso _).hom).hom ≫ (strandIso hq n (l + s) hls).hom),
      ← Category.assoc ((F.map (FreeSpider.merge0n K n s l (by omega))).hom) eMid.hom,
      ← Category.assoc (μ F Ss Sl).hom, ← Category.assoc (_ ⊗ₘ _)]
    have hm0 := gammaFree_map_merge0n hq (n := n) (k := s) (l := l) (by omega)
    rw [Category.assoc ((strandIso hq n s (by omega)).inv ⊗ₘ _), hm0]
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp]
    exact congrArg (qExtMul hq n s l ≫ ·) (strandIso_eqToIso hq (by omega) hls (Nat.add_comm s l) _)
  have hsp' : (strandIso hq n k hk).inv ≫
      (F.map ((eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
        FreeSpider.split0n K n (k - s) s (by omega))).hom ≫
      (δ F Sks Ss).hom =
      (eqToIso (congrArg (fundObj hq n) (Nat.sub_add_cancel hs).symm)).hom ≫
        qExtComul hq n (k - s) s ≫
        ((strandIso hq n (k - s) (by omega)).inv ⊗ₘ (strandIso hq n s (by omega)).inv) := by
    apply (cancel_mono ((strandIso hq n (k - s) (by omega)).hom ⊗ₘ
      (strandIso hq n s (by omega)).hom)).mp
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id,
      MonoidalCategory.id_tensorHom_id, Category.comp_id]
    exact hsp
  have h1 : (((F.map ((eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
        FreeSpider.split0n K n (k - s) s (by omega)) ≫ δ F Sks Ss) ▷ F.obj Sl).hom) =
      (((F.map ((eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
        FreeSpider.split0n K n (k - s) s (by omega))).hom ≫ (δ F Sks Ss).hom) ▷ (F.obj Sl).obj) :=
    rfl
  have h2 : (α_ (F.obj Sks) (F.obj Ss) (F.obj Sl)).hom.hom =
      (α_ (F.obj Sks).obj (F.obj Ss).obj (F.obj Sl).obj).hom := rfl
  have h3 : (F.obj Sks ◁ (μ F Ss Sl ≫
        F.map (FreeSpider.merge0n K n s l (by omega) ≫
          (eqToIso (by rw [Nat.add_comm])).hom))).hom =
      ((F.obj Sks).obj ◁ ((μ F Ss Sl).hom ≫
        (F.map (FreeSpider.merge0n K n s l (by omega) ≫
          (eqToIso (by rw [Nat.add_comm])).hom)).hom)) := rfl
  rw [h1, h2, h3]
  rw [MonoidalCategory.tensorHom_def', Category.assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, hsp']
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, ← MonoidalCategory.tensorHom_def'_assoc,
    associator_naturality_assoc]
  rw [MonoidalCategory.tensorHom_def ((strandIso hq n (k - s) (by omega)).inv),
    MonoidalCategory.tensorHom_def' ((strandIso hq n (k - s) (by omega)).hom)]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc ((F.obj Sks).obj),
    ← MonoidalCategory.whiskerLeft_comp_assoc ((F.obj Sks).obj)]
  have hm' : ((strandIso hq n s (by omega)).inv ⊗ₘ (strandIso hq n l hl).inv) ≫
      ((μ F Ss Sl).hom ≫
        (F.map (FreeSpider.merge0n K n s l (by omega) ≫
          (eqToIso (by rw [Nat.add_comm])).hom)).hom) ≫
      (strandIso hq n (l + s) hls).hom =
      qExtMul hq n s l ≫ (eqToIso (congrArg (fundObj hq n) (Nat.add_comm s l))).hom := by
    simpa only [Category.assoc] using hm
  rw [Category.assoc (((strandIso hq n s (by omega)).inv ⊗ₘ (strandIso hq n l hl).inv)),
    hm', ← whisker_exchange_assoc, ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id,
    MonoidalCategory.id_whiskerRight, Category.comp_id]

/-- `strandIso` conjugates `gammaFree (FreeSpider.ladderF k l r)` to `repLadderF`. -/
theorem gammaFree_map_ladderF (hq : q - q⁻¹ ≠ 0) {n k l r : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) (hr : r ≤ l) (hkr : k + r ≤ n) :
    ((strandIso hq n k hk).inv ⊗ₘ (strandIso hq n l hl).inv) ≫
      (μ (gammaFree hq n) (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)).hom ≫
      ((gammaFree hq n).map (FreeSpider.ladderF K n k l r)).hom ≫
      (δ (gammaFree hq n) (FreeSpider.strandObj K n (k + r) .up)
        (FreeSpider.strandObj K n (l - r) .up)).hom ≫
      ((strandIso hq n (k + r) hkr).hom ⊗ₘ (strandIso hq n (l - r) (by omega)).hom) =
      repLadderF hq n k l r := by
  let F := gammaFree hq n
  let Sk := FreeSpider.strandObj K n k .up
  let Sl := FreeSpider.strandObj K n l .up
  let Skr := FreeSpider.strandObj K n (k + r) .up
  let Sr := FreeSpider.strandObj K n r .up
  let Slr := FreeSpider.strandObj K n (l - r) .up
  have hlF : FreeSpider.ladderF K n k l r =
      (Sk ◁ ((eqToIso (by rw [Nat.add_sub_of_le hr])).hom ≫
          FreeSpider.split0n K n r (l - r) (by omega))) ≫
      (α_ Sk Sr Slr).inv ≫
      (FreeSpider.merge0n K n k r (by omega) ▷ Slr) := by
    simp only [FreeSpider.ladderF, hk, hl, hr, hkr, and_self, ↓reduceDIte]
    rfl
  rw [hlF]
  have hRep :
      μ F Sk Sl ≫ F.map ((Sk ◁ ((eqToIso (by rw [Nat.add_sub_of_le hr])).hom ≫
          FreeSpider.split0n K n r (l - r) (by omega))) ≫
        (α_ Sk Sr Slr).inv ≫
        (FreeSpider.merge0n K n k r (by omega) ▷ Slr)) ≫ δ F Skr Slr =
      (F.obj Sk ◁ (F.map ((eqToIso (by rw [Nat.add_sub_of_le hr])).hom ≫
          FreeSpider.split0n K n r (l - r) (by omega)) ≫ δ F Sr Slr)) ≫
      (α_ (F.obj Sk) (F.obj Sr) (F.obj Slr)).inv ≫
      ((μ F Sk Sr ≫ F.map (FreeSpider.merge0n K n k r (by omega))) ▷ F.obj Slr) := by
    simp only [F.map_comp, Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc]
    have ha : (F.obj Sk ◁ δ F Sr Slr) ≫ (α_ (F.obj Sk) (F.obj Sr) (F.obj Slr)).inv ≫
        (μ F Sk Sr ▷ F.obj Slr) ≫ μ F (Sk ⊗ Sr) Slr =
        μ F Sk (Sr ⊗ Slr) ≫ F.map (α_ Sk Sr Slr).inv := by
      have h := congrArg ((α_ (F.obj Sk) (F.obj Sr) (F.obj Slr)).inv ≫ · ≫
        F.map (α_ Sk Sr Slr).inv) (Functor.LaxMonoidal.associativity F Sk Sr Slr).symm
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, Iso.hom_inv_id,
        F.map_id, Category.comp_id] at h
      have h2 := congrArg ((F.obj Sk ◁ δ F Sr Slr) ≫ ·) h
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc, δ_μ F Sr Slr,
        MonoidalCategory.whiskerLeft_id, Category.id_comp] at h2
      exact h2.symm
    rw [← reassoc_of% ha, ← Functor.LaxMonoidal.μ_natural_left_assoc, μ_δ, Category.comp_id]
    simp only [F.map_comp, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  have hRep_hom := congrArg (fun f ↦ f.hom) hRep
  simp only [ObjectProperty.FullSubcategory.comp_hom] at hRep_hom
  rw [reassoc_of% hRep_hom]
  unfold repLadderF
  simp only [hr, ↓reduceDIte]
  have hsp' : (strandIso hq n l hl).inv ≫
      (F.map ((eqToIso (by rw [Nat.add_sub_of_le hr])).hom ≫
        FreeSpider.split0n K n r (l - r) (by omega))).hom ≫
      (δ F Sr Slr).hom =
      (eqToIso (congrArg (fundObj hq n) (Nat.add_sub_of_le hr).symm)).hom ≫
        qExtComul hq n r (l - r) ≫
        ((strandIso hq n r (by omega)).inv ⊗ₘ (strandIso hq n (l - r) (by omega)).inv) := by
    apply (cancel_mono ((strandIso hq n r (by omega)).hom ⊗ₘ
      (strandIso hq n (l - r) (by omega)).hom)).mp
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id,
      MonoidalCategory.id_tensorHom_id, Category.comp_id]
    rw [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    let eMid := strandIso hq n (r + (l - r)) (by omega)
    rw [← Iso.hom_inv_id_assoc eMid
        ((F.map (FreeSpider.split0n K n r (l - r) (by omega))).hom ≫ _),
      ← Category.assoc ((F.map (eqToIso _).hom).hom) eMid.hom,
      ← Category.assoc (strandIso hq n l hl).inv,
      strandIso_eqToIso (hab := (Nat.add_sub_of_le hr).symm), gammaFree_map_split0n]
  have hm : ((strandIso hq n k hk).inv ⊗ₘ (strandIso hq n r (by omega)).inv) ≫
      (μ F Sk Sr).hom ≫
      (F.map (FreeSpider.merge0n K n k r (by omega))).hom ≫
      (strandIso hq n (k + r) hkr).hom = qExtMul hq n k r := by
    rw [gammaFree_map_merge0n, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id, Iso.inv_hom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  have h1 : (F.obj Sk ◁ (F.map ((eqToIso (by rw [Nat.add_sub_of_le hr])).hom ≫
        FreeSpider.split0n K n r (l - r) (by omega)) ≫ δ F Sr Slr)).hom =
      ((F.obj Sk).obj ◁ ((F.map ((eqToIso (by rw [Nat.add_sub_of_le hr])).hom ≫
        FreeSpider.split0n K n r (l - r) (by omega))).hom ≫ (δ F Sr Slr).hom)) := rfl
  have h2 : (α_ (F.obj Sk) (F.obj Sr) (F.obj Slr)).inv.hom =
      (α_ (F.obj Sk).obj (F.obj Sr).obj (F.obj Slr).obj).inv := rfl
  have h3 : ((μ F Sk Sr ≫ F.map (FreeSpider.merge0n K n k r (by omega))) ▷ F.obj Slr).hom =
      (((μ F Sk Sr).hom ≫ (F.map (FreeSpider.merge0n K n k r (by omega))).hom) ▷
        (F.obj Slr).obj) := rfl
  rw [h1, h2, h3]
  rw [MonoidalCategory.tensorHom_def, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hsp']
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← MonoidalCategory.tensorHom_def_assoc,
    associator_inv_naturality_assoc]
  rw [MonoidalCategory.tensorHom_def' _ ((strandIso hq n (l - r) (by omega)).inv),
    MonoidalCategory.tensorHom_def _ ((strandIso hq n (l - r) (by omega)).hom)]
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc _ _ ((F.obj Slr).obj),
    ← MonoidalCategory.comp_whiskerRight_assoc _ _ ((F.obj Slr).obj)]
  have hm' : ((strandIso hq n k hk).inv ⊗ₘ (strandIso hq n r (by omega)).inv) ≫
      ((μ F Sk Sr).hom ≫ (F.map (FreeSpider.merge0n K n k r (by omega))).hom) ≫
      (strandIso hq n (k + r) hkr).hom = qExtMul hq n k r := by
    simpa only [Category.assoc] using hm
  rw [Category.assoc (((strandIso hq n k hk).inv ⊗ₘ (strandIso hq n r (by omega)).inv)),
    hm', whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

theorem repLadderE_zero (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) :
    repLadderE hq n k l 0 = 𝟙 (fundObj hq n k ⊗ fundObj hq n l) := by
  apply fundObj_tensor_ext; intro S T
  unfold repLadderE
  simp only [Nat.zero_le, ↓reduceDIte, hom_hom_comp_apply, hom_hom_id_apply]
  erw [FiniteHopfModuleCat.whiskerRight_tmul]
  have h0 :
      (eqToIso (congrArg (fundObj hq n) (Nat.sub_add_cancel (Nat.zero_le k)).symm)).hom.hom.hom
      (fundVec (hq := hq) S) = fundVec (hq := hq) S := by
    -- Reduce `(k - 0 + 0 = k)` to `rfl` by proof irrelevance
    change (eqToIso (congrArg (fundObj hq n) (rfl : k = k))).hom.hom.hom (fundVec S) = fundVec S
    simp
  rw [hom_hom_comp_apply, h0, qExtComul_fundVec]
  have hsingle : powersetCard k S.val = {S.val} := by
    simpa only [S.property] using powersetCard_self S.val
  have hSmem : (⟨S.val, mem_powersetCard.mpr ⟨Subset.rfl, S.property⟩⟩ : ↥(powersetCard k S.val)) ∈
      (powersetCard k S.val).attach := mem_attach _ _
  rw [sum_eq_single_of_mem ⟨S.val, mem_powersetCard.mpr ⟨Subset.rfl, S.property⟩⟩ hSmem]
  · simp only [sdiff_self, bot_eq_empty, invCount_empty_left, Nat.cast_zero, neg_zero, zpow_zero,
      one_smul, mul_zero, pow_zero]
    erw [FiniteHopfModuleCat.associator_hom_tmul, FiniteHopfModuleCat.whiskerLeft_tmul]
    rw [hom_hom_comp_apply, qExtMul_fundVec]
    simp only [disjoint_empty_left, ↓reduceDIte, empty_union, invCount_empty_left, pow_zero,
      one_smul]
    have h1 : ∀ (a : ℕ) (ha : a = l) (X : SubsetCard n a),
        (eqToIso (congrArg (fundObj hq n) ha)).hom.hom.hom (fundVec (hq := hq) X) =
          fundVec (hq := hq) ⟨X.val, X.property.trans ha⟩ := by intro a ha X; subst ha; rfl
    rw [h1 (0 + l) (Nat.add_comm 0 l)]; rfl
  · intro A _ hne
    exfalso; apply hne; apply Subtype.ext
    have hA : A.val ∈ powersetCard k S.val := A.property
    rw [hsingle, mem_singleton] at hA; exact hA

theorem repLadderF_zero (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) :
    repLadderF hq n k l 0 = 𝟙 (fundObj hq n k ⊗ fundObj hq n l) := by
  apply fundObj_tensor_ext; intro S T
  unfold repLadderF
  simp only [Nat.zero_le, ↓reduceDIte, hom_hom_comp_apply, hom_hom_id_apply]
  erw [FiniteHopfModuleCat.whiskerLeft_tmul]
  have h0 : ∀ (a : ℕ) (ha : a = 0 + l) (X : SubsetCard n a),
      (eqToIso (congrArg (fundObj hq n) ha)).hom.hom.hom (fundVec (hq := hq) X) =
        fundVec (hq := hq) ⟨X.val, X.property.trans ha⟩ := by intro a ha X; subst ha; rfl
  rw [hom_hom_comp_apply, h0 l (Nat.add_sub_of_le (Nat.zero_le l)).symm T, qExtComul_fundVec]
  have hsingle : powersetCard 0 T.val = {∅} := powersetCard_zero T.val
  have hEmem : (⟨∅, mem_powersetCard.mpr ⟨empty_subset _, card_empty⟩⟩ :
      ↥(powersetCard 0 T.val)) ∈ (powersetCard 0 T.val).attach := mem_attach _ _
  rw [sum_eq_single_of_mem ⟨∅, mem_powersetCard.mpr ⟨empty_subset _, card_empty⟩⟩ hEmem]
  · simp only [sdiff_empty, invCount_empty_right, Nat.cast_zero, neg_zero, zpow_zero, one_smul,
      zero_mul, pow_zero]
    erw [FiniteHopfModuleCat.associator_inv_tmul, FiniteHopfModuleCat.whiskerRight_tmul]
    rw [qExtMul_fundVec]
    simp only [disjoint_empty_right, ↓reduceDIte, union_empty, invCount_empty_right, pow_zero,
      one_smul]
    rfl
  · intro A _ hne
    exfalso; apply hne; apply Subtype.ext
    exact mem_singleton.mp (by simpa only [powersetCard_zero] using A.property)

/-- **Square removal for $E$ (`eq:id1b`)** directly on `fundObj`, unconditionally for all
`k l r s : ℕ`. -/
theorem repLadderE_comp (hq : q - q⁻¹ ≠ 0) (n k l r s : ℕ) :
    repLadderE hq n k l s ≫ repLadderE hq n (k - s) (l + s) r ≫
      ((eqToIso (congrArg (fundObj hq n) (show k - s - r = k - (r + s) by omega))).hom ⊗ₘ
        (eqToIso (congrArg (fundObj hq n) (show l + s + r = l + (r + s) by omega))).hom) =
      quantumBinomial q (r + s) r • repLadderE hq n k l (r + s) := by
  by_cases hrs : r + s ≤ k
  · have hs : s ≤ k := by omega
    have hr : r ≤ k - s := by omega
    unfold repLadderE
    simp only [hs, hr, hrs, ↓reduceDIte]
    have heq_co :
        (eqToIso (congrArg (fundObj hq n) (Nat.sub_add_cancel hs).symm)).hom ≫
          qExtComul hq n (k - s) s ≫
          (((eqToIso (congrArg (fundObj hq n) (Nat.sub_add_cancel hr).symm)).hom ≫
            qExtComul hq n (k - s - r) r) ▷ fundObj hq n s) =
        (eqToIso (congrArg (fundObj hq n) (Nat.sub_add_cancel hrs).symm)).hom ≫
          qExtComul hq n (k - (r + s)) (r + s) ≫
          (fundObj hq n (k - (r + s)) ◁ qExtComul hq n r s) ≫
          ((eqToIso (congrArg (fundObj hq n) (show k - (r + s) = k - s - r by omega))).hom ▷
            (fundObj hq n r ⊗ fundObj hq n s)) ≫
          (α_ (fundObj hq n (k - s - r)) (fundObj hq n r) (fundObj hq n s)).inv := by
      have h1 :
          (eqToIso (congrArg (fundObj hq n) (show k = k - s - r + r + s by omega))).hom ≫
            qExtComul hq n (k - s - r + r) s ≫
            (qExtComul hq n (k - s - r) r ▷ fundObj hq n s) =
          (eqToIso (congrArg (fundObj hq n) (show k = k - s - r + (r + s) by omega))).hom ≫
            qExtComul hq n (k - s - r) (r + s) ≫
            (fundObj hq n (k - s - r) ◁ qExtComul hq n r s) ≫
            (α_ (fundObj hq n (k - s - r)) (fundObj hq n r) (fundObj hq n s)).inv := by
        rw [qExtComul_coassoc hq n (k - s - r) r s]
        simp only [← Category.assoc]
        congr 1; congr 1; congr 1
        simp only [eqToIso.hom, eqToHom_trans]
      have hnat_c : ∀ (b c : ℕ) (hbc : b = c) (hb : k = b + s),
          (eqToIso (congrArg (fundObj hq n) hb)).hom ≫ qExtComul hq n b s ≫
            ((eqToIso (congrArg (fundObj hq n) hbc)).hom ▷ fundObj hq n s) =
          (eqToIso (congrArg (fundObj hq n) (by omega : k = c + s))).hom ≫
            qExtComul hq n c s := by intro b c hbc hb; subst hbc; simp
      rw [MonoidalCategory.comp_whiskerRight, ← Category.assoc (qExtComul hq n (k - s) s),
        ← Category.assoc (eqToIso _).hom,
        hnat_c (k - s) (k - s - r + r) (Nat.sub_add_cancel hr).symm (Nat.sub_add_cancel hs).symm,
        Category.assoc, h1]
      have hg2 : ∀ (a b : ℕ) (hab : a = b) (ha : k = a + (r + s)),
          (eqToIso (congrArg (fundObj hq n) ha)).hom ≫ qExtComul hq n a (r + s) ≫
            (fundObj hq n a ◁ qExtComul hq n r s) ≫
            (α_ (fundObj hq n a) (fundObj hq n r) (fundObj hq n s)).inv =
          (eqToIso (congrArg (fundObj hq n) (by omega : k = b + (r + s)))).hom ≫
            qExtComul hq n b (r + s) ≫ (fundObj hq n b ◁ qExtComul hq n r s) ≫
            ((eqToIso (congrArg (fundObj hq n) hab.symm)).hom ▷
              (fundObj hq n r ⊗ fundObj hq n s)) ≫
            (α_ (fundObj hq n a) (fundObj hq n r) (fundObj hq n s)).inv := by
        intro a b hab ha; subst hab; simp
      exact hg2 (k - s - r) (k - (r + s)) (by omega) (by omega)
    have heq_mul :
        (fundObj hq n r ◁ (qExtMul hq n s l ≫
          (eqToIso (congrArg (fundObj hq n) (Nat.add_comm s l))).hom)) ≫
        qExtMul hq n r (l + s) ≫
        (eqToIso (congrArg (fundObj hq n) (Nat.add_comm r (l + s)))).hom ≫
        (eqToIso (congrArg (fundObj hq n) (show l + s + r = l + (r + s) by omega))).hom =
        (α_ (fundObj hq n r) (fundObj hq n s) (fundObj hq n l)).inv ≫
        (qExtMul hq n r s ▷ fundObj hq n l) ≫ qExtMul hq n (r + s) l ≫
        (eqToIso (congrArg (fundObj hq n) (Nat.add_comm (r + s) l))).hom := by
      have hnat_m : ∀ (a b : ℕ) (hab : a = b) (hc : r + b = l + (r + s)),
          (fundObj hq n r ◁ (eqToIso (congrArg (fundObj hq n) hab)).hom) ≫
            qExtMul hq n r b ≫
            (eqToIso (congrArg (fundObj hq n) hc)).hom =
          qExtMul hq n r a ≫
            (eqToIso (congrArg (fundObj hq n) (by omega : r + a = l + (r + s)))).hom := by
        intro a b hab hc; subst hab; simp
      rw [MonoidalCategory.whiskerLeft_comp_assoc]
      have hcomp :
          (eqToIso (congrArg (fundObj hq n) (Nat.add_comm r (l + s)))).hom ≫
          (eqToIso (congrArg (fundObj hq n) (show l + s + r = l + (r + s) by omega))).hom =
          (eqToIso (congrArg (fundObj hq n) (show r + (l + s) = l + (r + s) by omega))).hom := by
        simp only [eqToIso.hom, eqToHom_trans]
      rw [hcomp, hnat_m (s + l) (l + s) (Nat.add_comm s l) (by omega)]
      have ha := congrArg ((α_ (fundObj hq n r) (fundObj hq n s) (fundObj hq n l)).inv ≫ · ≫
        (eqToIso (congrArg (fundObj hq n) (show r + s + l = l + (r + s) by omega))).hom)
        (qExtMul_assoc hq n r s l)
      simp only [Category.assoc, Iso.inv_hom_id_assoc] at ha
      have he1 :
          (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc r s l).symm)).hom ≫
          (eqToIso (congrArg (fundObj hq n) (show r + s + l = l + (r + s) by omega))).hom =
          (eqToIso (congrArg (fundObj hq n) (show r + (s + l) = l + (r + s) by omega))).hom := by
        simp only [eqToIso.hom, eqToHom_trans]
      rw [he1] at ha
      exact ha.symm
    have hmid :
        ((α_ (fundObj hq n (k - s - r)) (fundObj hq n r) (fundObj hq n s)).inv ▷ fundObj hq n l) ≫
        (α_ (fundObj hq n (k - s - r) ⊗ fundObj hq n r) (fundObj hq n s) (fundObj hq n l)).hom ≫
        ((fundObj hq n (k - s - r) ⊗ fundObj hq n r) ◁
          (qExtMul hq n s l ≫ (eqToIso (congrArg (fundObj hq n) (Nat.add_comm s l))).hom)) ≫
        (α_ (fundObj hq n (k - s - r)) (fundObj hq n r) (fundObj hq n (l + s))).hom ≫
        (fundObj hq n (k - s - r) ◁
          (qExtMul hq n r (l + s) ≫
            (eqToIso (congrArg (fundObj hq n) (Nat.add_comm r (l + s)))).hom)) ≫
        (fundObj hq n (k - s - r) ◁
          (eqToIso (congrArg (fundObj hq n) (show l + s + r = l + (r + s) by omega))).hom) =
        (α_ (fundObj hq n (k - s - r)) (fundObj hq n r ⊗ fundObj hq n s) (fundObj hq n l)).hom ≫
        (fundObj hq n (k - s - r) ◁
          ((qExtMul hq n r s ▷ fundObj hq n l) ≫ qExtMul hq n (r + s) l ≫
            (eqToIso (congrArg (fundObj hq n) (Nat.add_comm (r + s) l))).hom)) := by
      rw [associator_naturality_right_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc (fundObj hq n (k - s - r)),
        ← MonoidalCategory.whiskerLeft_comp (fundObj hq n (k - s - r))]
      simp only [Category.assoc]
      rw [heq_mul, MonoidalCategory.whiskerLeft_comp]
      have hp2 :
          ((α_ (fundObj hq n (k - s - r)) (fundObj hq n r) (fundObj hq n s)).inv ▷ fundObj hq n l) ≫
          (α_ (fundObj hq n (k - s - r) ⊗ fundObj hq n r) (fundObj hq n s) (fundObj hq n l)).hom ≫
          (α_ (fundObj hq n (k - s - r)) (fundObj hq n r) (fundObj hq n s ⊗ fundObj hq n l)).hom ≫
          (fundObj hq n (k - s - r) ◁
            (α_ (fundObj hq n r) (fundObj hq n s) (fundObj hq n l)).inv) =
          (α_ (fundObj hq n (k - s - r)) (fundObj hq n r ⊗ fundObj hq n s)
            (fundObj hq n l)).hom := by
        have hp := MonoidalCategory.pentagon
          (fundObj hq n (k - s - r)) (fundObj hq n r) (fundObj hq n s) (fundObj hq n l)
        have h1 := congrArg ((α_ (fundObj hq n (k - s - r)) (fundObj hq n r)
          (fundObj hq n s)).inv ▷ fundObj hq n l ≫ · ≫
          (fundObj hq n (k - s - r) ◁
            (α_ (fundObj hq n r) (fundObj hq n s) (fundObj hq n l)).inv)) hp
        simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
          MonoidalCategory.id_whiskerRight, Category.id_comp,
          ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
          MonoidalCategory.whiskerLeft_id, Category.comp_id] at h1
        exact h1.symm
      rw [reassoc_of% hp2]
    have hbin : qExtComul hq n r s ≫ qExtMul hq n r s =
        quantumBinomial q (r + s) r • 𝟙 (fundObj hq n (r + s)) := by
      rw [qExtComul_comp_qExtMul,
        ← quantumBinomial_symm (q := q) (n := r + s) (k := r) (Nat.le_add_right r s)]
      simp only [Nat.add_sub_cancel_left]
    simp only [Category.assoc]
    rw [MonoidalCategory.tensorHom_def', whisker_exchange_assoc,
      ← associator_naturality_left_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      Category.assoc ((eqToIso _).hom), heq_co]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [reassoc_of% hmid, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      ← MonoidalCategory.comp_whiskerRight]
    have heq_id : (eqToIso (congrArg (fundObj hq n) (show k - (r + s) = k - s - r by omega))).hom ≫
        (eqToIso (congrArg (fundObj hq n) (show k - s - r = k - (r + s) by omega))).hom = 𝟙 _ := by
      simp only [eqToIso.hom, eqToHom_trans, eqToHom_refl]
    rw [heq_id, MonoidalCategory.id_whiskerRight, Category.comp_id,
      associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.comp_whiskerRight_assoc (qExtComul hq n r s), hbin]
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, Linear.smul_comp, MonoidalCategory.id_whiskerRight, Category.id_comp]
  · unfold repLadderE
    simp only [hrs, ↓reduceDIte, smul_zero]
    by_cases hs : s ≤ k
    · have hnr : ¬ r ≤ k - s := by omega
      simp only [hs, hnr, ↓reduceDIte, Limits.zero_comp, Limits.comp_zero]
    · simp only [hs, ↓reduceDIte, Limits.zero_comp]

/-- Mirror of **square removal (`eq:id1b`) for $F$** directly on `fundObj`, unconditionally for all
`k l r s : ℕ`. -/
theorem repLadderF_comp (hq : q - q⁻¹ ≠ 0) (n k l r s : ℕ) :
    repLadderF hq n k l s ≫ repLadderF hq n (k + s) (l - s) r ≫
      ((eqToIso (congrArg (fundObj hq n) (show k + s + r = k + (r + s) by omega))).hom ⊗ₘ
        (eqToIso (congrArg (fundObj hq n) (show l - s - r = l - (r + s) by omega))).hom) =
      quantumBinomial q (r + s) r • repLadderF hq n k l (r + s) := by
  by_cases hrs : r + s ≤ l
  · have hs : s ≤ l := by omega
    have hr : r ≤ l - s := by omega
    unfold repLadderF
    simp only [hs, hr, hrs, ↓reduceDIte]
    have heq_co :
        (eqToIso (congrArg (fundObj hq n) (Nat.add_sub_of_le hs).symm)).hom ≫
          qExtComul hq n s (l - s) ≫
          (fundObj hq n s ◁
            ((eqToIso (congrArg (fundObj hq n) (Nat.add_sub_of_le hr).symm)).hom ≫
              qExtComul hq n r (l - s - r))) =
        (eqToIso (congrArg (fundObj hq n) (Nat.add_sub_of_le hrs).symm)).hom ≫
          qExtComul hq n (r + s) (l - (r + s)) ≫
          (((eqToIso (congrArg (fundObj hq n) (Nat.add_comm r s))).hom ≫
            qExtComul hq n s r) ▷ fundObj hq n (l - (r + s))) ≫
          ((fundObj hq n s ⊗ fundObj hq n r) ◁
            (eqToIso (congrArg (fundObj hq n) (show l - (r + s) = l - s - r by omega))).hom) ≫
          (α_ (fundObj hq n s) (fundObj hq n r) (fundObj hq n (l - s - r))).hom := by
      have h1 :
          (eqToIso (congrArg (fundObj hq n) (show l = s + (r + (l - s - r)) by omega))).hom ≫
            qExtComul hq n s (r + (l - s - r)) ≫
            (fundObj hq n s ◁ qExtComul hq n r (l - s - r)) =
          (eqToIso (congrArg (fundObj hq n) (show l = s + r + (l - s - r) by omega))).hom ≫
            qExtComul hq n (s + r) (l - s - r) ≫
            (qExtComul hq n s r ▷ fundObj hq n (l - s - r)) ≫
            (α_ (fundObj hq n s) (fundObj hq n r) (fundObj hq n (l - s - r))).hom := by
        have hc := congrArg ((eqToIso (congrArg (fundObj hq n)
            (show l = s + r + (l - s - r) by omega))).hom ≫ · ≫
            (α_ (fundObj hq n s) (fundObj hq n r) (fundObj hq n (l - s - r))).hom)
          (qExtComul_coassoc hq n s r (l - s - r))
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hc
        have he :
            (eqToIso (congrArg (fundObj hq n) (show l = s + r + (l - s - r) by omega))).hom ≫
            (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc s r (l - s - r)))).hom =
            (eqToIso (congrArg (fundObj hq n) (show l = s + (r + (l - s - r)) by omega))).hom := by
          simp only [eqToIso.hom, eqToHom_trans]
        rw [← Category.assoc ((eqToIso _).hom) ((eqToIso _).hom), he] at hc
        exact hc.symm
      have hnat_c : ∀ (b c : ℕ) (hbc : b = c) (hb : l = s + b),
          (eqToIso (congrArg (fundObj hq n) hb)).hom ≫ qExtComul hq n s b ≫
            (fundObj hq n s ◁ (eqToIso (congrArg (fundObj hq n) hbc)).hom) =
          (eqToIso (congrArg (fundObj hq n) (by omega : l = s + c))).hom ≫
            qExtComul hq n s c := by intro b c hbc hb; subst hbc; simp
      rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc (qExtComul hq n s (l - s)),
        ← Category.assoc (eqToIso _).hom,
        hnat_c (l - s) (r + (l - s - r)) (Nat.add_sub_of_le hr).symm (Nat.add_sub_of_le hs).symm,
        Category.assoc, h1]
      have hg2 : ∀ (v a b : ℕ) (huv : s + r = v) (hab : a = b) (hu : l = (s + r) + a),
          (eqToIso (congrArg (fundObj hq n) hu)).hom ≫ qExtComul hq n (s + r) a ≫
            (qExtComul hq n s r ▷ fundObj hq n a) ≫
            (α_ (fundObj hq n s) (fundObj hq n r) (fundObj hq n a)).hom =
          (eqToIso (congrArg (fundObj hq n) (by omega : l = v + b))).hom ≫
            qExtComul hq n v b ≫
            (((eqToIso (congrArg (fundObj hq n) huv.symm)).hom ≫ qExtComul hq n s r) ▷
              fundObj hq n b) ≫
            ((fundObj hq n s ⊗ fundObj hq n r) ◁
              (eqToIso (congrArg (fundObj hq n) hab.symm)).hom) ≫
            (α_ (fundObj hq n s) (fundObj hq n r) (fundObj hq n a)).hom := by
        intro v a b huv hab hu; subst huv; subst hab; simp
      exact hg2 (r + s) (l - s - r) (l - (r + s)) (Nat.add_comm s r) (by omega) (by omega)
    have heq_mul :
        (qExtMul hq n k s ▷ fundObj hq n r) ≫ qExtMul hq n (k + s) r ≫
        (eqToIso (congrArg (fundObj hq n) (show k + s + r = k + (r + s) by omega))).hom =
        (α_ (fundObj hq n k) (fundObj hq n s) (fundObj hq n r)).hom ≫
        (fundObj hq n k ◁ (qExtMul hq n s r ≫
          (eqToIso (congrArg (fundObj hq n) (Nat.add_comm s r))).hom)) ≫
        qExtMul hq n k (r + s) := by
      rw [reassoc_of% (qExtMul_assoc hq n k s r)]
      have hnat_m : ∀ (a b : ℕ) (hab : a = b),
          (fundObj hq n k ◁ (eqToIso (congrArg (fundObj hq n) hab)).hom) ≫
            qExtMul hq n k b =
          qExtMul hq n k a ≫
            (eqToIso (congrArg (fundObj hq n) (show k + a = k + b by omega))).hom := by
        intro a b hab; subst hab; simp
      rw [MonoidalCategory.whiskerLeft_comp_assoc, hnat_m (s + r) (r + s) (Nat.add_comm s r)]
      congr 1; congr 1; congr 1
      simp only [eqToIso.hom, eqToHom_trans]
    have hmid :
        (fundObj hq n k ◁ (α_ (fundObj hq n s) (fundObj hq n r) (fundObj hq n (l - s - r))).hom) ≫
        (α_ (fundObj hq n k) (fundObj hq n s) (fundObj hq n r ⊗ fundObj hq n (l - s - r))).inv ≫
        (qExtMul hq n k s ▷ (fundObj hq n r ⊗ fundObj hq n (l - s - r))) ≫
        (α_ (fundObj hq n (k + s)) (fundObj hq n r) (fundObj hq n (l - s - r))).inv ≫
        (qExtMul hq n (k + s) r ▷ fundObj hq n (l - s - r)) ≫
        ((eqToIso (congrArg (fundObj hq n) (show k + s + r = k + (r + s) by omega))).hom ▷
          fundObj hq n (l - s - r)) =
        (α_ (fundObj hq n k) (fundObj hq n s ⊗ fundObj hq n r) (fundObj hq n (l - s - r))).inv ≫
        (((fundObj hq n k ◁ (qExtMul hq n s r ≫
          (eqToIso (congrArg (fundObj hq n) (Nat.add_comm s r))).hom)) ≫
          qExtMul hq n k (r + s)) ▷ fundObj hq n (l - s - r)) := by
      rw [associator_inv_naturality_left_assoc,
        ← MonoidalCategory.comp_whiskerRight_assoc _ _ (fundObj hq n (l - s - r)),
        ← MonoidalCategory.comp_whiskerRight _ _ (fundObj hq n (l - s - r))]
      simp only [Category.assoc]
      rw [heq_mul, MonoidalCategory.comp_whiskerRight]
      have hp2 :
          (fundObj hq n k ◁ (α_ (fundObj hq n s) (fundObj hq n r) (fundObj hq n (l - s - r))).hom) ≫
          (α_ (fundObj hq n k) (fundObj hq n s) (fundObj hq n r ⊗ fundObj hq n (l - s - r))).inv ≫
          (α_ (fundObj hq n k ⊗ fundObj hq n s) (fundObj hq n r) (fundObj hq n (l - s - r))).inv ≫
          ((α_ (fundObj hq n k) (fundObj hq n s) (fundObj hq n r)).hom ▷ fundObj hq n (l - s - r)) =
          (α_ (fundObj hq n k) (fundObj hq n s ⊗ fundObj hq n r)
            (fundObj hq n (l - s - r))).inv := by
        have hp := MonoidalCategory.pentagon_inv
          (W := fundObj hq n k) (X := fundObj hq n s)
          (Y := fundObj hq n r) (Z := fundObj hq n (l - s - r))
        have h1 := congrArg ((fundObj hq n k ◁
          (α_ (fundObj hq n s) (fundObj hq n r) (fundObj hq n (l - s - r))).hom) ≫ · ≫
          ((α_ (fundObj hq n k) (fundObj hq n s) (fundObj hq n r)).hom ▷
            fundObj hq n (l - s - r))) hp.symm
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp,
          ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id,
          MonoidalCategory.id_whiskerRight, Category.comp_id] at h1
        exact h1
      rw [reassoc_of% hp2]
    have hbin :
        (eqToIso (congrArg (fundObj hq n) (Nat.add_comm r s))).hom ≫
        qExtComul hq n s r ≫ qExtMul hq n s r ≫
        (eqToIso (congrArg (fundObj hq n) (Nat.add_comm s r))).hom =
        quantumBinomial q (r + s) r • 𝟙 (fundObj hq n (r + s)) := by
      rw [← Category.assoc (qExtComul hq n s r), qExtComul_comp_qExtMul, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, eqToIso.hom, eqToIso.hom, eqToHom_trans, eqToHom_refl]
      congr 1; rw [Nat.add_comm s r]
    simp only [Category.assoc]
    rw [MonoidalCategory.tensorHom_def, ← whisker_exchange_assoc,
      ← associator_inv_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc ((eqToIso _).hom), heq_co]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% hmid, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp]
    have heq_id : (eqToIso (congrArg (fundObj hq n) (show l - (r + s) = l - s - r by omega))).hom ≫
        (eqToIso (congrArg (fundObj hq n) (show l - s - r = l - (r + s) by omega))).hom = 𝟙 _ := by
      simp only [eqToIso.hom, eqToHom_trans, eqToHom_refl]
    rw [heq_id, MonoidalCategory.whiskerLeft_id, Category.comp_id,
      associator_inv_naturality_middle_assoc, ← MonoidalCategory.comp_whiskerRight,
      ← MonoidalCategory.whiskerLeft_comp_assoc (fundObj hq n k)
        ((eqToIso (congrArg (fundObj hq n) (Nat.add_comm r s))).hom ≫ qExtComul hq n s r)]
    simp only [Category.assoc]
    rw [hbin]
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.comp_smul, Linear.smul_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · unfold repLadderF
    simp only [hrs, ↓reduceDIte, smul_zero]
    by_cases hs : s ≤ l
    · have hnr : ¬ r ≤ l - s := by omega
      simp only [hs, hnr, ↓reduceDIte, Limits.zero_comp, Limits.comp_zero]
    · simp only [hs, ↓reduceDIte, Limits.zero_comp]

/-- **Relation (2.9) (`eq:id1b`)** holds under `gammaFree`. -/
theorem gammaFree_square_removal_E (hq : IsGenericQuantumParameter q) {n k l r s : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) (hrs : r + s ≤ k) (hlrs : l + (r + s) ≤ n) :
    (gammaFree hq.sub_inv_ne_zero n).map
      (FreeSpider.ladderE K n k l s ≫ FreeSpider.ladderE K n (k - s) (l + s) r ≫
          ((eqToIso (by rw [Nat.sub_sub, Nat.add_comm s r])).hom ⊗ₘ
            (eqToIso (by rw [Nat.add_assoc, Nat.add_comm s r])).hom) -
        qBinom q ((r + s : ℕ) : ℤ) r • FreeSpider.ladderE K n k l (r + s)) = 0 := by
  let hq' := hq.sub_inv_ne_zero
  let F := gammaFree hq' n
  rw [Functor.map_sub, sub_eq_zero]
  apply ObjectProperty.hom_ext
  apply (cancel_epi (((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫
    (μ F (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)).hom)).mp
  apply (cancel_mono ((δ F (FreeSpider.strandObj K n (k - (r + s)) .up)
      (FreeSpider.strandObj K n (l + (r + s)) .up)).hom ≫
    ((strandIso hq' n (k - (r + s)) (by omega)).hom ⊗ₘ
      (strandIso hq' n (l + (r + s)) hlrs).hom))).mp
  simp only [Functor.map_comp, Functor.map_smul, ObjectProperty.FullSubcategory.comp_hom,
    Category.assoc]
  have hE1 := gammaFree_map_ladderE hq' (n := n) hk hl (s := s) (by omega) (by omega)
  have hE2 := gammaFree_map_ladderE hq' (n := n) (k := k - s) (l := l + s) (s := r)
    (by omega) (by omega) (by omega) (by omega)
  have hE3 := gammaFree_map_ladderE hq' (n := n) hk hl (s := r + s) hrs hlrs
  have hδμ : (δ F (FreeSpider.strandObj K n (k - s) .up)
      (FreeSpider.strandObj K n (l + s) .up)).hom ≫
      (μ F (FreeSpider.strandObj K n (k - s) .up)
        (FreeSpider.strandObj K n (l + s) .up)).hom = 𝟙 _ :=
    congrArg (fun f ↦ f.hom)
      (δ_μ F (FreeSpider.strandObj K n (k - s) .up) (FreeSpider.strandObj K n (l + s) .up))
  have hδμ2 : (δ F (FreeSpider.strandObj K n (k - s - r) .up)
      (FreeSpider.strandObj K n (l + s + r) .up)).hom ≫
      ((F.map (eqToIso (by rw [Nat.sub_sub, Nat.add_comm s r])).hom).hom ⊗ₘ
        (F.map (eqToIso (by rw [Nat.add_assoc, Nat.add_comm s r])).hom).hom) =
      (F.map ((eqToIso (by rw [Nat.sub_sub, Nat.add_comm s r])).hom ⊗ₘ
        (eqToIso (by rw [Nat.add_assoc, Nat.add_comm s r])).hom)).hom ≫
      (δ F (FreeSpider.strandObj K n (k - (r + s)) .up)
        (FreeSpider.strandObj K n (l + (r + s)) .up)).hom :=
    congrArg (fun f ↦ f.hom) (Functor.OplaxMonoidal.δ_natural F
      (eqToIso (congrArg (fun m ↦ FreeSpider.strandObj K n m .up)
        (show k - s - r = k - (r + s) by omega))).hom
      (eqToIso (congrArg (fun m ↦ FreeSpider.strandObj K n m .up)
        (show l + s + r = l + (r + s) by omega))).hom)
  have hLHS :
      ((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫
      (μ F _ _).hom ≫ (F.map (FreeSpider.ladderE K n k l s)).hom ≫
      (F.map (FreeSpider.ladderE K n (k - s) (l + s) r)).hom ≫
      (F.map ((eqToIso (by rw [Nat.sub_sub, Nat.add_comm s r])).hom ⊗ₘ
        (eqToIso (by rw [Nat.add_assoc, Nat.add_comm s r])).hom)).hom ≫
      (δ F _ _).hom ≫
      ((strandIso hq' n (k - (r + s)) (by omega)).hom ⊗ₘ
        (strandIso hq' n (l + (r + s)) hlrs).hom) =
      repLadderE hq' n k l s ≫ repLadderE hq' n (k - s) (l + s) r ≫
        ((eqToIso (congrArg (fundObj hq' n) (show k - s - r = k - (r + s) by omega))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq' n) (show l + s + r = l + (r + s) by omega))).hom) := by
    rw [← reassoc_of% hδμ2]
    have hmid1 :
        ((strandIso hq' n (k - s) (by omega)).hom ⊗ₘ (strandIso hq' n (l + s) (by omega)).hom) ≫
        ((strandIso hq' n (k - s) (by omega)).inv ⊗ₘ (strandIso hq' n (l + s) (by omega)).inv) =
        𝟙 _ := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
        MonoidalCategory.id_tensorHom_id]
    have hmid2 :
        ((strandIso hq' n (k - s - r) (by omega)).hom ⊗ₘ
          (strandIso hq' n (l + s + r) (by omega)).hom) ≫
        ((strandIso hq' n (k - s - r) (by omega)).inv ⊗ₘ
          (strandIso hq' n (l + s + r) (by omega)).inv) = 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
        MonoidalCategory.id_tensorHom_id]
    have heq_t :
        ((strandIso hq' n (k - s - r) (by omega)).inv ⊗ₘ
          (strandIso hq' n (l + s + r) (by omega)).inv) ≫
        ((F.map (eqToIso (by rw [Nat.sub_sub, Nat.add_comm s r])).hom).hom ⊗ₘ
          (F.map (eqToIso (by rw [Nat.add_assoc, Nat.add_comm s r])).hom).hom) ≫
        ((strandIso hq' n (k - (r + s)) (by omega)).hom ⊗ₘ
          (strandIso hq' n (l + (r + s)) hlrs).hom) =
        ((eqToIso (congrArg (fundObj hq' n) (show k - s - r = k - (r + s) by omega))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq' n) (show l + s + r = l + (r + s) by omega))).hom) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        strandIso_eqToIso (hab := by omega), strandIso_eqToIso (hab := by omega)]
    calc _ = ((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫
            (μ F _ _).hom ≫ (F.map (FreeSpider.ladderE K n k l s)).hom ≫
            (δ F _ _).hom ≫
            ((strandIso hq' n (k - s) (by omega)).hom ⊗ₘ
              (strandIso hq' n (l + s) (by omega)).hom) ≫
            (((strandIso hq' n (k - s) (by omega)).inv ⊗ₘ
              (strandIso hq' n (l + s) (by omega)).inv) ≫
            (μ F _ _).hom ≫ (F.map (FreeSpider.ladderE K n (k - s) (l + s) r)).hom ≫
            (δ F _ _).hom ≫
            ((strandIso hq' n (k - s - r) (by omega)).hom ⊗ₘ
              (strandIso hq' n (l + s + r) (by omega)).hom)) ≫
            (((strandIso hq' n (k - s - r) (by omega)).inv ⊗ₘ
              (strandIso hq' n (l + s + r) (by omega)).inv) ≫
            ((F.map (eqToIso _).hom).hom ⊗ₘ (F.map (eqToIso _).hom).hom) ≫
            ((strandIso hq' n (k - (r + s)) (by omega)).hom ⊗ₘ
              (strandIso hq' n (l + (r + s)) hlrs).hom)) := by
              simp only [Category.assoc, reassoc_of% hmid1, reassoc_of% hmid2, reassoc_of% hδμ]
      _ = _ := by
            rw [heq_t, hE2]
            simpa only [Category.assoc] using (reassoc_of% hE1)
              (repLadderE hq' n (k - s) (l + s) r ≫
                ((eqToIso (congrArg (fundObj hq' n) (show k - s - r = k - (r + s) by omega))).hom ⊗ₘ
                  (eqToIso (congrArg (fundObj hq' n)
                    (show l + s + r = l + (r + s) by omega))).hom))
  rw [hLHS, repLadderE_comp]
  have hRHS :
      ((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫
      (μ F _ _).hom ≫
      (qBinom q ((r + s : ℕ) : ℤ) r • F.map (FreeSpider.ladderE K n k l (r + s))).hom ≫
      (δ F _ _).hom ≫
      ((strandIso hq' n (k - (r + s)) (by omega)).hom ⊗ₘ
        (strandIso hq' n (l + (r + s)) hlrs).hom) =
      quantumBinomial q (r + s) r • repLadderE hq' n k l (r + s) := by
    have hsm : (qBinom q ((r + s : ℕ) : ℤ) r • F.map (FreeSpider.ladderE K n k l (r + s))).hom =
        qBinom q ((r + s : ℕ) : ℤ) r • (F.map (FreeSpider.ladderE K n k l (r + s))).hom := rfl
    rw [hsm, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, hE3, qBinom_natCast hq]
  exact hRHS.symm

/-- Mirror of **Relation (2.9) (`eq:id1b`)** holds under `gammaFree`. -/
theorem gammaFree_square_removal_F (hq : IsGenericQuantumParameter q) {n k l r s : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) (hrs : r + s ≤ l) (hkrs : k + (r + s) ≤ n) :
    (gammaFree hq.sub_inv_ne_zero n).map
      (FreeSpider.ladderF K n k l s ≫ FreeSpider.ladderF K n (k + s) (l - s) r ≫
          ((eqToIso (by rw [Nat.add_assoc, Nat.add_comm s r])).hom ⊗ₘ
            (eqToIso (by rw [Nat.sub_sub, Nat.add_comm s r])).hom) -
        qBinom q ((r + s : ℕ) : ℤ) r • FreeSpider.ladderF K n k l (r + s)) = 0 := by
  let hq' := hq.sub_inv_ne_zero
  let F := gammaFree hq' n
  rw [Functor.map_sub, sub_eq_zero]
  apply ObjectProperty.hom_ext
  apply (cancel_epi (((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫
    (μ F (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)).hom)).mp
  apply (cancel_mono ((δ F (FreeSpider.strandObj K n (k + (r + s)) .up)
      (FreeSpider.strandObj K n (l - (r + s)) .up)).hom ≫
    ((strandIso hq' n (k + (r + s)) hkrs).hom ⊗ₘ
      (strandIso hq' n (l - (r + s)) (by omega)).hom))).mp
  simp only [Functor.map_comp, Functor.map_smul, ObjectProperty.FullSubcategory.comp_hom,
    Category.assoc]
  have hF1 := gammaFree_map_ladderF hq' (n := n) hk hl (r := s) (by omega) (by omega)
  have hF2 := gammaFree_map_ladderF hq' (n := n) (k := k + s) (l := l - s) (r := r)
    (by omega) (by omega) (by omega) (by omega)
  have hF3 := gammaFree_map_ladderF hq' (n := n) hk hl (r := r + s) hrs hkrs
  have hδμ : (δ F (FreeSpider.strandObj K n (k + s) .up)
      (FreeSpider.strandObj K n (l - s) .up)).hom ≫
      (μ F (FreeSpider.strandObj K n (k + s) .up)
        (FreeSpider.strandObj K n (l - s) .up)).hom = 𝟙 _ :=
    congrArg (fun f ↦ f.hom)
      (δ_μ F (FreeSpider.strandObj K n (k + s) .up) (FreeSpider.strandObj K n (l - s) .up))
  have hδμ2 : (δ F (FreeSpider.strandObj K n (k + s + r) .up)
      (FreeSpider.strandObj K n (l - s - r) .up)).hom ≫
      ((F.map (eqToIso (by rw [Nat.add_assoc, Nat.add_comm s r])).hom).hom ⊗ₘ
        (F.map (eqToIso (by rw [Nat.sub_sub, Nat.add_comm s r])).hom).hom) =
      (F.map ((eqToIso (by rw [Nat.add_assoc, Nat.add_comm s r])).hom ⊗ₘ
        (eqToIso (by rw [Nat.sub_sub, Nat.add_comm s r])).hom)).hom ≫
      (δ F (FreeSpider.strandObj K n (k + (r + s)) .up)
        (FreeSpider.strandObj K n (l - (r + s)) .up)).hom :=
    congrArg (fun f ↦ f.hom) (Functor.OplaxMonoidal.δ_natural F
      (eqToIso (congrArg (fun m ↦ FreeSpider.strandObj K n m .up)
        (show k + s + r = k + (r + s) by omega))).hom
      (eqToIso (congrArg (fun m ↦ FreeSpider.strandObj K n m .up)
        (show l - s - r = l - (r + s) by omega))).hom)
  have hLHS :
      ((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫
      (μ F _ _).hom ≫ (F.map (FreeSpider.ladderF K n k l s)).hom ≫
      (F.map (FreeSpider.ladderF K n (k + s) (l - s) r)).hom ≫
      (F.map ((eqToIso (by rw [Nat.add_assoc, Nat.add_comm s r])).hom ⊗ₘ
        (eqToIso (by rw [Nat.sub_sub, Nat.add_comm s r])).hom)).hom ≫
      (δ F _ _).hom ≫
      ((strandIso hq' n (k + (r + s)) hkrs).hom ⊗ₘ
        (strandIso hq' n (l - (r + s)) (by omega)).hom) =
      repLadderF hq' n k l s ≫ repLadderF hq' n (k + s) (l - s) r ≫
        ((eqToIso (congrArg (fundObj hq' n) (show k + s + r = k + (r + s) by omega))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq' n) (show l - s - r = l - (r + s) by omega))).hom) := by
    rw [← reassoc_of% hδμ2]
    have hmid1 :
        ((strandIso hq' n (k + s) (by omega)).hom ⊗ₘ (strandIso hq' n (l - s) (by omega)).hom) ≫
        ((strandIso hq' n (k + s) (by omega)).inv ⊗ₘ (strandIso hq' n (l - s) (by omega)).inv) =
        𝟙 _ := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
        MonoidalCategory.id_tensorHom_id]
    have hmid2 :
        ((strandIso hq' n (k + s + r) (by omega)).hom ⊗ₘ
          (strandIso hq' n (l - s - r) (by omega)).hom) ≫
        ((strandIso hq' n (k + s + r) (by omega)).inv ⊗ₘ
          (strandIso hq' n (l - s - r) (by omega)).inv) = 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
        MonoidalCategory.id_tensorHom_id]
    have heq_t :
        ((strandIso hq' n (k + s + r) (by omega)).inv ⊗ₘ
          (strandIso hq' n (l - s - r) (by omega)).inv) ≫
        ((F.map (eqToIso (by rw [Nat.add_assoc, Nat.add_comm s r])).hom).hom ⊗ₘ
          (F.map (eqToIso (by rw [Nat.sub_sub, Nat.add_comm s r])).hom).hom) ≫
        ((strandIso hq' n (k + (r + s)) hkrs).hom ⊗ₘ
          (strandIso hq' n (l - (r + s)) (by omega)).hom) =
        ((eqToIso (congrArg (fundObj hq' n) (show k + s + r = k + (r + s) by omega))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq' n) (show l - s - r = l - (r + s) by omega))).hom) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        strandIso_eqToIso (hab := by omega), strandIso_eqToIso (hab := by omega)]
    calc _ = ((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫
            (μ F _ _).hom ≫ (F.map (FreeSpider.ladderF K n k l s)).hom ≫
            (δ F _ _).hom ≫
            ((strandIso hq' n (k + s) (by omega)).hom ⊗ₘ
              (strandIso hq' n (l - s) (by omega)).hom) ≫
            (((strandIso hq' n (k + s) (by omega)).inv ⊗ₘ
              (strandIso hq' n (l - s) (by omega)).inv) ≫
            (μ F _ _).hom ≫ (F.map (FreeSpider.ladderF K n (k + s) (l - s) r)).hom ≫
            (δ F _ _).hom ≫
            ((strandIso hq' n (k + s + r) (by omega)).hom ⊗ₘ
              (strandIso hq' n (l - s - r) (by omega)).hom)) ≫
            (((strandIso hq' n (k + s + r) (by omega)).inv ⊗ₘ
              (strandIso hq' n (l - s - r) (by omega)).inv) ≫
            ((F.map (eqToIso _).hom).hom ⊗ₘ (F.map (eqToIso _).hom).hom) ≫
            ((strandIso hq' n (k + (r + s)) hkrs).hom ⊗ₘ
              (strandIso hq' n (l - (r + s)) (by omega)).hom)) := by
              simp only [Category.assoc, reassoc_of% hmid1, reassoc_of% hmid2, reassoc_of% hδμ]
      _ = _ := by
            rw [heq_t, hF2]
            simpa only [Category.assoc] using (reassoc_of% hF1)
              (repLadderF hq' n (k + s) (l - s) r ≫
                ((eqToIso (congrArg (fundObj hq' n) (show k + s + r = k + (r + s) by omega))).hom ⊗ₘ
                  (eqToIso (congrArg (fundObj hq' n)
                    (show l - s - r = l - (r + s) by omega))).hom))
  rw [hLHS, repLadderF_comp]
  have hRHS :
      ((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫
      (μ F _ _).hom ≫
      (qBinom q ((r + s : ℕ) : ℤ) r • F.map (FreeSpider.ladderF K n k l (r + s))).hom ≫
      (δ F _ _).hom ≫
      ((strandIso hq' n (k + (r + s)) hkrs).hom ⊗ₘ
        (strandIso hq' n (l - (r + s)) (by omega)).hom) =
      quantumBinomial q (r + s) r • repLadderF hq' n k l (r + s) := by
    have hsm : (qBinom q ((r + s : ℕ) : ℤ) r • F.map (FreeSpider.ladderF K n k l (r + s))).hom =
        qBinom q ((r + s : ℕ) : ℤ) r • (F.map (FreeSpider.ladderF K n k l (r + s))).hom := rfl
    rw [hsm, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, hF3, qBinom_natCast hq]
  exact hRHS.symm

end LadderOperators

end Papers.arxiv_1210_6437
