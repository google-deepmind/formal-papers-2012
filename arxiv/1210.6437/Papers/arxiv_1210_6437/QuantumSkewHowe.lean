/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweLadder

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The skew Howe functor $\Phi_m^n$ and Theorem 4.4.1 (`th:functorfullyfaithful`)

This file formalizes sections 4.3 and 4.4 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew
Howe duality* (`arXiv:1210.6437v4`).

1. **The functors $\Phi_m$ and $\Phi_m^n$**: `phiTruncFunctor` and `phiFunctor`, from
   `DotUqGlTrunc K q m n` and `DotUqGl K q m` to `FiniteHopfModuleCat K (UqSl K q n)`. The object
   map `phiObj` is total: it sends every weight $\underline{k}$ to the tensor product of
   fundamental representations labelled by `weightLabel n k`, which is the zero object unless
   $\underline{k}$ is $n$-bounded. The morphism map `phiTruncMap` is defined for all pairs of
   objects by Eq. (4.6): a morphism $\underline{k} \to \underline{l}$ acts, as the single entry
   `DotAlgOfFinset.single k l f` of the truncated algebra, on
   $\bigwedge_q^d(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$, between the images of the tensor
   products labelled by $\underline{k}$ and $\underline{l}$; `phiTruncMap_apply` is this formula
   with the degree $d$ a free variable.
2. **Theorem 4.4.1 (`th:functorfullyfaithful`)**: `phiTruncFunctor_faithful` (faithfulness
   on all objects) and `phiTruncFunctor_map_bijective_of_weightSum_eq` (bijectivity on every
   Hom-space $\mathrm{Hom}(\underline{k}, \underline{l})$ with $\sum k_j = \sum l_j$, or when
   either weight is not $n$-bounded), together with the example
   `phiTruncFunctor_not_full_of_sum_ne` showing that fullness fails when $\sum k_j$ and
   $\sum l_j$ differ by a multiple of $n$.
3. **Action on generators** (Lemma 4.2.3): `phiTruncFunctor_map_divE` and
   `phiTruncFunctor_map_divF` identify the images of the divided powers
   $E_p^{(r)} \mathbf{1}_{\underline{k}}$ and $F_p^{(r)} \mathbf{1}_{\underline{k}}$, as morphisms
   $\underline{k} \to \underline{l}$ for all $r$ and all pairs of weights, with the rungs
   `repTensorRungF` and `repTensorRungE`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section PhiFunctor

variable {K : Type u} [Field K]

/-! ### Strand labels of weights -/

/-- The strand label of an entry of a $\mathfrak{gl}_m$-weight: the entry itself if it is
nonnegative, and the out-of-range label $n + 1$ if it is negative. Since
$\bigwedge_q^k \mathbb{C}_q^n = 0$ for $k > n$, an entry outside $[0, n]$ labels the zero
representation. -/
@[expose] def strandLabel (n : ℕ) : ℤ → ℕ
  | .ofNat a => a
  | .negSucc _ => n + 1

/-- The tuple of strand labels of a $\mathfrak{gl}_m$-weight. -/
@[expose] def weightLabel (n : ℕ) {m : ℕ} (k : GlWeight m) : Fin m → ℕ :=
  fun j ↦ strandLabel n (k j)

/-- The labels of a weight with nonnegative entries are its entries. -/
@[simp]
theorem weightLabel_natCast (n : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    weightLabel n (fun j ↦ (k j : ℤ)) = k := rfl

/-- The strand label of a nonnegative entry is the entry itself. -/
theorem natCast_strandLabel {n : ℕ} {a : ℤ} (h : 0 ≤ a) : (strandLabel n a : ℤ) = a := by
  cases a with
  | ofNat a => rfl
  | negSucc a => exact absurd h (Int.negSucc_lt_zero a).not_ge

/-- The strand label of a negative entry exceeds $n$. -/
private theorem lt_strandLabel_of_neg {n : ℕ} {a : ℤ} (h : a < 0) : n < strandLabel n a := by
  cases a with
  | ofNat a => exact absurd h (Int.natCast_nonneg a).not_gt
  | negSucc a => exact Nat.lt_succ_self n

/-- The labels of an $n$-bounded weight are its entries. -/
theorem natCast_weightLabel {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k) :
    (fun j ↦ (weightLabel n k j : ℤ)) = k :=
  funext fun j ↦ natCast_strandLabel (hk j).left

/-- The labels of an $n$-bounded weight, as natural numbers. -/
theorem weightLabel_of_isNBounded {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k) :
    weightLabel n k = fun j ↦ (k j).toNat :=
  funext fun j ↦ by
    have := natCast_strandLabel (n := n) (hk j).left
    simp only [weightLabel]
    omega

/-- A weight that is not $n$-bounded has a label exceeding $n$. -/
private theorem exists_lt_weightLabel {m n : ℕ} {k : GlWeight m} (hk : ¬ IsNBounded n k) :
    ∃ j, n < weightLabel n k j := by
  simp only [IsNBounded, not_forall, not_and_or, not_le] at hk
  obtain ⟨j, hj⟩ := hk
  refine ⟨j, ?_⟩
  rcases hj with hj | hj
  · exact lt_strandLabel_of_neg hj
  · have := natCast_strandLabel (n := n) (show 0 ≤ k j by omega)
    simp only [weightLabel]
    omega

/-- The labels of an $n$-bounded weight sum to the sum of its entries. -/
theorem natSum_weightLabel {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k) :
    ((∑ j : Fin m, weightLabel n k j : ℕ) : ℤ) = weightSum k := by
  rw [weightSum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ natCast_strandLabel (hk j).left

/-- The labels of two $n$-bounded weights with equal sums of entries have equal sums. -/
theorem sum_weightLabel_eq {m n : ℕ} {k l : GlWeight m} (hk : IsNBounded n k)
    (hl : IsNBounded n l) (hsum : weightSum k = weightSum l) :
    (∑ j : Fin m, weightLabel n l j) = ∑ j : Fin m, weightLabel n k j :=
  Int.ofNat.inj ((natSum_weightLabel hl).trans (hsum.symm.trans (natSum_weightLabel hk).symm))

/-! ### The object map -/

variable (K) in
/-- Fundamental representation object in `RepSLn K q n` for any degree `0 ≤ k ≤ n`
(mapping `0` and `n` to `𝟙_ (RepSLn K q n)`). -/
def repFund0n (q : K) (n k : ℕ) : RepSLn K q n :=
  if hk0 : 0 < k then
    if hkn : k < n then repSLnFund K q n k hk0 hkn
    else 𝟙_ (RepSLn K q n)
  else 𝟙_ (RepSLn K q n)

/-- Canonical isomorphism `(repFund0n K q n k).obj ≅ fundObj K q n k` for `k ≤ n`. -/
def repFund0nIso (q : K) (n k : ℕ) (hk : k ≤ n) :
    (repFund0n K q n k).obj ≅ fundObj K q n k := by
  unfold repFund0n
  split_ifs with hk0 hkn
  · exact Iso.refl _
  · have hkeq : k = n := by omega
    subst hkeq; exact (fundObjTopIso q k).symm
  · have hkeq : k = 0 := by omega
    subst hkeq; exact (fundObjZeroIso q n).symm

variable (K) in
/-- Tensor product of `repFund0n` objects strictly inside `RepSLn K q n`. -/
@[expose] def repFundTensor (q : K) (n : ℕ) :
    ∀ {m : ℕ}, (Fin m → ℕ) → RepSLn K q n
  | 0, _ => 𝟙_ (RepSLn K q n)
  | _ + 1, k => repFund0n K q n (k 0) ⊗ repFundTensor q n (fun j ↦ k j.succ)

/-- Canonical isomorphism `(repFundTensor K q n k).obj ≅ fundTensorObj K q n k` when
`∀ j, k j ≤ n`. -/
@[expose] def repFundTensorIso (q : K) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (_ : ∀ j, k j ≤ n),
      (repFundTensor K q n k).obj ≅ fundTensorObj K q n k
  | 0, _, _ => Iso.refl _
  | _ + 1, k, hk =>
    tensorIso (repFund0nIso q n (k 0) (hk 0))
      (repFundTensorIso q n (fun j ↦ k j.succ) (fun j ↦ hk j.succ))

/-- Underlying `GlWeight m` of an object in `DotUqGlTrunc K q m n`. -/
abbrev dotTruncWeight {q : K} {m n : ℕ} (X : DotUqGlTrunc K q m n) : GlWeight m :=
  X.as.as.weight

variable (K) in
/-- Object map of $\Phi_m^n$ (`arXiv:1210.6437v4`, §4.3): the weight $\underline{k}$ is sent to
$\bigwedge_q^{k_1} \mathbb{C}_q^n \otimes \cdots \otimes \bigwedge_q^{k_m} \mathbb{C}_q^n$. For
$\underline{k}$ not $n$-bounded some label of `weightLabel n k` exceeds $n$, so this is the zero
object. -/
abbrev phiObj (q : K) (m n : ℕ) (k : GlWeight m) :
    FiniteHopfModuleCat K (UqSl K q n) :=
  fundTensorObj K q n (weightLabel n k)

/-- $\Phi_m^n$ sends a weight that is not $n$-bounded to a zero object. -/
theorem phiObj_isZero {q : K} {m n : ℕ} {k : GlWeight m}
    (hk : ¬ IsNBounded n k) : Limits.IsZero (phiObj K q m n k) :=
  fundTensorObj_isZero (exists_lt_weightLabel hk)

/-- The identity morphism on a non-`n`-bounded object of `DotUqGlTrunc` is zero. -/
theorem dotTrunc_id_eq_zero_of_not_isNBounded {q : K} {m n : ℕ}
    {X : DotUqGlTrunc K q m n} (hX : ¬ IsNBounded n (dotTruncWeight X)) :
    𝟙 X = 0 :=
  toDotSubQuot_map_id_eq_zero (K := K) (q := q) (P := IsNBounded n) hX

/-- A morphism of `DotUqGlTrunc` vanishes unless both weights are $n$-bounded with equal
coordinate sums. -/
theorem dotTrunc_hom_eq_zero {q : K} {m n : ℕ} {X Y : DotUqGlTrunc K q m n}
    (h : ¬ (IsNBounded n (dotTruncWeight X) ∧ IsNBounded n (dotTruncWeight Y) ∧
      weightSum (dotTruncWeight X) = weightSum (dotTruncWeight Y))) (f : X ⟶ Y) : f = 0 := by
  by_cases hX : IsNBounded n (dotTruncWeight X)
  · by_cases hY : IsNBounded n (dotTruncWeight Y)
    · exact dotSubQuot_hom_eq_zero_of_weightSum_ne (IsNBounded n)
        (k := dotTruncWeight X) (l := dotTruncWeight Y) (fun hs ↦ h ⟨hX, hY, hs⟩) f
    · rw [← Category.comp_id f, dotTrunc_id_eq_zero_of_not_isNBounded hY, Limits.comp_zero]
  · rw [← Category.id_comp f, dotTrunc_id_eq_zero_of_not_isNBounded hX, Limits.zero_comp]

/-! ### The morphism map -/

/-- Underlying morphism map of $\Phi_m^n$ on `DotUqGlTrunc K q m n`, Eq. (4.6) of
`arXiv:1210.6437v4`: a morphism $\underline{k} \to \underline{l}$ between $n$-bounded weights of
equal sum $K$ acts on $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$, and is restricted
to the $\underline{k}$ weight space and projected to the $\underline{l}$ weight space. For other
pairs of weights the morphism is zero, and so is its image. -/
def phiTruncMap {q : K} (hq : IsGenericQuantumParameter q) (m n : ℕ)
    {X Y : DotUqGlTrunc K q m n} (f : X ⟶ Y) :
    phiObj K q m n (dotTruncWeight X) ⟶
      phiObj K q m n (dotTruncWeight Y) :=
  let lin : phiObj K q m n (dotTruncWeight X) →ₗ[K]
      phiObj K q m n (dotTruncWeight Y) :=
    qExtNMToFundTensor q (weightLabel n (dotTruncWeight Y)) ∘ₗ
      qExtNMDegDotAlgTruncRep hq n m (∑ j : Fin m, weightLabel n (dotTruncWeight X) j)
        (DotAlgOfFinset.single (dotTruncWeight X) (dotTruncWeight Y) f) ∘ₗ
      fundTensorToQExtNM hq.sub_inv_ne_zero (weightLabel n (dotTruncWeight X)) rfl
  ObjectProperty.homMk (HopfModuleCat.ofHom
    { toFun := lin
      map_add' := lin.map_add
      map_smul' := fun a v ↦ by
        by_cases hXY : IsNBounded n (dotTruncWeight X) ∧ IsNBounded n (dotTruncWeight Y) ∧
            weightSum (dotTruncWeight X) = weightSum (dotTruncWeight Y)
        · obtain ⟨hX, hY, hsum⟩ := hXY
          simp only [lin, LinearMap.comp_apply]
          rw [fundTensorToQExtNM_smul hq.sub_inv_ne_zero _ rfl,
            ← LinearMap.comp_apply (qExtNMDegDotAlgTruncRep hq n m _ _),
            qExtNMDegDotAlgTruncRep_comm_uqSl, LinearMap.comp_apply,
            qExtNMToFundTensor_smul hq.sub_inv_ne_zero _ (sum_weightLabel_eq hX hY hsum)]
          rfl
        · simp [lin, dotTrunc_hom_eq_zero hXY f] })

/-- The defining formula of `phiTruncMap`, with the degree `d` of the ambient exterior power a
free variable. -/
theorem phiTruncMap_apply {q : K} (hq : IsGenericQuantumParameter q) (m n : ℕ)
    {k l : GlWeight m} {d : ℕ} (hd : (∑ j : Fin m, weightLabel n k j) = d)
    (f : (toDotSubQuot K q m (IsNBounded n)).obj (DotUqGl.obj k) ⟶
      (toDotSubQuot K q m (IsNBounded n)).obj (DotUqGl.obj l))
    (v : fundTensorObj K q n (weightLabel n k)) :
    (phiTruncMap hq m n f).hom.hom v =
      qExtNMToFundTensor q (weightLabel n l)
        (qExtNMDegDotAlgTruncRep hq n m d (DotAlgOfFinset.single k l f)
          (fundTensorToQExtNM hq.sub_inv_ne_zero (weightLabel n k) hd v)) := by
  subst hd
  rfl

/-- `phiTruncMap` sends the zero morphism to zero. -/
@[simp]
theorem phiTruncMap_zero {q : K} (hq : IsGenericQuantumParameter q) (m n : ℕ)
    (X Y : DotUqGlTrunc K q m n) : phiTruncMap hq m n (0 : X ⟶ Y) = 0 := by
  refine FiniteHopfModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
  refine (phiTruncMap_apply hq m n (l := dotTruncWeight Y) rfl 0 v).trans ?_
  rw [DotAlgOfFinset.single_zero, map_zero, LinearMap.zero_apply, map_zero]
  rfl

/-- The weight `l` lies in the weight block of degree `d` when it is $n$-bounded with labels
summing to `d`. -/
private theorem mem_nBoundedSumFinset_of_sum_weightLabel {m n d : ℕ} {l : GlWeight m}
    (hl : IsNBounded n l) (hd : (∑ j : Fin m, weightLabel n l j) = d) :
    l ∈ nBoundedSumFinset m n d :=
  mem_nBoundedSumFinset.mpr ⟨hl, by rw [← natSum_weightLabel hl, hd]⟩

/-- The idempotent of an $n$-bounded weight `l` acts on the exterior power as the projection onto
the image of the tensor product of fundamental representations labelled by `l`. -/
private theorem qExtNMDegDotAlgTruncRep_idemp_apply {q : K} (hq : IsGenericQuantumParameter q)
    {m n d : ℕ} {l : GlWeight m} (hl : IsNBounded n l)
    (hd : (∑ j : Fin m, weightLabel n l j) = d) (hlS : l ∈ nBoundedSumFinset m n d)
    (w : QExtNMDeg K n m d) :
    qExtNMDegDotAlgTruncRep hq n m d (DotAlgOfFinset.idemp ⟨l, hlS⟩) w =
      fundTensorToQExtNM hq.sub_inv_ne_zero (weightLabel n l) hd
        (qExtNMToFundTensor q (weightLabel n l) w) := by
  rw [qExtNMDegDotAlgTruncRep_idemp,
    fundTensorToQExtNM_comp_qExtNMToFundTensor hq.sub_inv_ne_zero _ hd, natCast_weightLabel hl]

/-- The action of a single entry into the weight `l` takes values in the `l` weight space,
which is the image of the tensor product of fundamental representations labelled by `l`. -/
private theorem fundTensorToQExtNM_qExtNMToFundTensor_single {q : K}
    (hq : IsGenericQuantumParameter q) {m n d : ℕ} {k l : GlWeight m} (hl : IsNBounded n l)
    (hd : (∑ j : Fin m, weightLabel n l j) = d)
    (f : (toDotSubQuot K q m (IsNBounded n)).obj (DotUqGl.obj k) ⟶
      (toDotSubQuot K q m (IsNBounded n)).obj (DotUqGl.obj l))
    (w : QExtNMDeg K n m d) :
    fundTensorToQExtNM hq.sub_inv_ne_zero (weightLabel n l) hd
        (qExtNMToFundTensor q (weightLabel n l)
          (qExtNMDegDotAlgTruncRep hq n m d (DotAlgOfFinset.single k l f) w)) =
      qExtNMDegDotAlgTruncRep hq n m d (DotAlgOfFinset.single k l f) w := by
  have hlS := mem_nBoundedSumFinset_of_sum_weightLabel hl hd
  rw [← qExtNMDegDotAlgTruncRep_idemp_apply hq hl hd hlS, ← mul_apply_eq_comp, ← map_mul,
    ← DotAlgOfFinset.single_id hlS, DotAlgOfFinset.single_mul_single hlS, Category.comp_id]

/-- The action of a single entry from `k` to `l` on the exterior power is the image under
`phiTruncMap` of that entry, transported along the identifications of the `k` and `l` weight
spaces with tensor products of fundamental representations. -/
private theorem qExtNMDegDotAlgTruncRep_single {q : K} (hq : IsGenericQuantumParameter q)
    {m n d : ℕ} {k l : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l)
    (hdk : (∑ j : Fin m, weightLabel n k j) = d) (hdl : (∑ j : Fin m, weightLabel n l j) = d)
    (f : (toDotSubQuot K q m (IsNBounded n)).obj (DotUqGl.obj k) ⟶
      (toDotSubQuot K q m (IsNBounded n)).obj (DotUqGl.obj l))
    (w : QExtNMDeg K n m d) :
    qExtNMDegDotAlgTruncRep hq n m d (DotAlgOfFinset.single k l f) w =
      fundTensorToQExtNM hq.sub_inv_ne_zero (weightLabel n l) hdl
        ((phiTruncMap hq m n f).hom.hom
          (qExtNMToFundTensor q (weightLabel n k) w)) := by
  have hkS := mem_nBoundedSumFinset_of_sum_weightLabel hk hdk
  rw [phiTruncMap_apply hq m n hdk, fundTensorToQExtNM_qExtNMToFundTensor_single hq hl hdl,
    ← qExtNMDegDotAlgTruncRep_idemp_apply hq hk hdk hkS, ← mul_apply_eq_comp, ← map_mul,
    ← DotAlgOfFinset.single_id hkS, DotAlgOfFinset.single_mul_single hkS, Category.id_comp]

/-- The functor $\Phi_m^n : \dot{U}^n(\mathfrak{gl}_m) \to \mathrm{Rep}_f(U_q(\mathfrak{sl}_n))$
(`arXiv:1210.6437v4`, §4.3–§4.4). -/
@[expose]
def phiTruncFunctor {q : K} (hq : IsGenericQuantumParameter q) (m n : ℕ) :
    DotUqGlTrunc K q m n ⥤ FiniteHopfModuleCat K (UqSl K q n) where
  obj X := phiObj K q m n (dotTruncWeight X)
  map f := phiTruncMap hq m n f
  map_id X := by
    by_cases hk : IsNBounded n (dotTruncWeight X)
    · have hkS := mem_nBoundedSumFinset_of_sum_weightLabel hk rfl
      refine FiniteHopfModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
      refine (phiTruncMap_apply hq m n rfl (k := dotTruncWeight X) (l := dotTruncWeight X)
        (𝟙 _) v).trans ?_
      rw [DotAlgOfFinset.single_id hkS, qExtNMDegDotAlgTruncRep_idemp_apply hq hk rfl,
        qExtNMToFundTensor_comp_fundTensorToQExtNM, qExtNMToFundTensor_comp_fundTensorToQExtNM]
      rfl
    · exact (phiObj_isZero hk).eq_of_src _ _
  map_comp {X Y Z} f g := by
    by_cases hXY : IsNBounded n (dotTruncWeight X) ∧ IsNBounded n (dotTruncWeight Y) ∧
        weightSum (dotTruncWeight X) = weightSum (dotTruncWeight Y)
    swap
    · simp only [dotTrunc_hom_eq_zero hXY f, Limits.zero_comp, phiTruncMap_zero]
    obtain ⟨hkX, hkY, hsXY⟩ := hXY
    have hdY := sum_weightLabel_eq hkX hkY hsXY
    have hmul : DotAlgOfFinset.single (dotTruncWeight X) (dotTruncWeight Z) (f ≫ g) =
        DotAlgOfFinset.single (dotTruncWeight Y) (dotTruncWeight Z) g *
          DotAlgOfFinset.single (dotTruncWeight X) (dotTruncWeight Y) f :=
      (DotAlgOfFinset.single_mul_single (mem_nBoundedSumFinset_of_sum_weightLabel hkY hdY)
        g f).symm
    refine FiniteHopfModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    refine (phiTruncMap_apply hq m n rfl (k := dotTruncWeight X) (l := dotTruncWeight Z)
      (f ≫ g) v).trans (Eq.trans ?_ (phiTruncMap_apply hq m n hdY (k := dotTruncWeight Y)
        (l := dotTruncWeight Z) g ((phiTruncMap hq m n f).hom.hom v)).symm)
    rw [phiTruncMap_apply hq m n rfl (k := dotTruncWeight X) (l := dotTruncWeight Y) f v,
      fundTensorToQExtNM_qExtNMToFundTensor_single hq hkY hdY, hmul, map_mul, mul_apply_eq_comp]

/-- $\Phi_m^n$ is additive: the action of Eq. (4.6) is additive in the morphism. -/
instance phiTruncFunctor_additive {q : K} (hq : IsGenericQuantumParameter q) (m n : ℕ) :
    (phiTruncFunctor hq m n).Additive where
  map_add {X Y} {f g} := by
    refine FiniteHopfModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    refine (phiTruncMap_apply hq m n rfl (k := dotTruncWeight X) (l := dotTruncWeight Y)
      (f + g) v).trans ?_
    rw [DotAlgOfFinset.single_add, map_add, LinearMap.add_apply, map_add]
    rfl

/-- $\Phi_m^n$ is $K$-linear: the action of Eq. (4.6) is $K$-linear in the morphism. -/
instance phiTruncFunctor_linear {q : K} (hq : IsGenericQuantumParameter q) (m n : ℕ) :
    (phiTruncFunctor hq m n).Linear K where
  map_smul {X Y} f c := by
    refine FiniteHopfModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    refine (phiTruncMap_apply hq m n rfl (k := dotTruncWeight X) (l := dotTruncWeight Y)
      (c • f) v).trans ?_
    rw [DotAlgOfFinset.single_smul, map_smul, LinearMap.smul_apply, map_smul]
    rfl

/-- The functor $\Phi_m : \dot{U}_q(\mathfrak{gl}_m) \to \mathrm{Rep}_f(U_q(\mathfrak{sl}_n))$ of
`arXiv:1210.6437v4`, §4.3: the composite of the quotient functor to
$\dot{U}_q^n(\mathfrak{gl}_m)$ with `phiTruncFunctor`. -/
def phiFunctor {q : K} (hq : IsGenericQuantumParameter q) (m n : ℕ) :
    DotUqGl K q m ⥤ FiniteHopfModuleCat K (UqSl K q n) :=
  toDotSubQuot K q m (IsNBounded n) ⋙ phiTruncFunctor hq m n

/-! ### Theorem 4.4.1: full faithfulness on each block -/

/-- If an element `a` of $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_d$ acts on the image of the tensor
product labelled by `k` in $\bigwedge_q^d(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ as the morphism
`g` into the tensor product labelled by `l`, then $\Phi_m^n$ sends the entry of `a` from `k` to
`l` to `g`. -/
private theorem phiTruncFunctor_map_apply_eq {q : K} (hq : IsGenericQuantumParameter q)
    {m n d : ℕ} {k l : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l)
    (hdk : (∑ j : Fin m, weightLabel n k j) = d) (hdl : (∑ j : Fin m, weightLabel n l j) = d)
    (a : DotAlgTrunc K q m n d)
    (g : fundTensorObj K q n (weightLabel n k) ⟶
      fundTensorObj K q n (weightLabel n l))
    (ha : ∀ v, qExtNMDegDotAlgTruncRep hq n m d a
        (fundTensorToQExtNM hq.sub_inv_ne_zero (weightLabel n k) hdk v) =
      fundTensorToQExtNM hq.sub_inv_ne_zero (weightLabel n l) hdl (g.hom.hom v)) :
    (phiTruncFunctor hq m n).map (a (⟨l, mem_nBoundedSumFinset_of_sum_weightLabel hl hdl⟩,
      ⟨k, mem_nBoundedSumFinset_of_sum_weightLabel hk hdk⟩)) = g := by
  refine FiniteHopfModuleCat.hom_ext (LinearMap.ext
    fun (v : fundTensorObj K q n (weightLabel n k)) ↦ ?_)
  refine (phiTruncMap_apply hq m n hdk (k := k) (l := l) _ v).trans ?_
  rw [← DotAlgOfFinset.idemp_mul_mul_idemp
      ⟨l, mem_nBoundedSumFinset_of_sum_weightLabel hl hdl⟩
      ⟨k, mem_nBoundedSumFinset_of_sum_weightLabel hk hdk⟩,
    map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    qExtNMDegDotAlgTruncRep_idemp_apply hq hk hdk,
    qExtNMToFundTensor_comp_fundTensorToQExtNM, ha,
    qExtNMDegDotAlgTruncRep_idemp_apply hq hl hdl,
    qExtNMToFundTensor_comp_fundTensorToQExtNM]
  exact qExtNMToFundTensor_comp_fundTensorToQExtNM _ _ hdl _

/-- The labels of an $n$-bounded weight of $\mathfrak{gl}_m$ sum to at most $mn$. -/
private theorem sum_weightLabel_le {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k) :
    (∑ j : Fin m, weightLabel n k j) ≤ m * n := by
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by simp : (∑ _j : Fin m, n) = m * n)
  have h1 := (hk j).right
  have h2 := congrFun (natCast_weightLabel hk) j
  omega

/-- Injectivity in Theorem 4.4.1: between $n$-bounded weights of equal sum $d$, a morphism is
determined by its action on $\bigwedge_q^d(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$, which is
faithful by Theorem 4.2.2(2). -/
private theorem phiTruncMap_injective [CharZero K] {q : K} (hq : Transcendental ℚ q) {m n : ℕ}
    {k l : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l)
    (hd : (∑ j : Fin m, weightLabel n l j) = ∑ j : Fin m, weightLabel n k j) :
    Function.Injective (phiTruncMap (isGenericQuantumParameter_of_transcendental hq) m n
      (X := (toDotSubQuot K q m (IsNBounded n)).obj (DotUqGl.obj k))
      (Y := (toDotSubQuot K q m (IsNBounded n)).obj (DotUqGl.obj l))) := by
  intro f₁ f₂ hf
  have hgen := isGenericQuantumParameter_of_transcendental hq
  have h : (DotAlgOfFinset.single k l f₁ :
      DotAlgTrunc K q m n (∑ j : Fin m, weightLabel n k j)) = DotAlgOfFinset.single k l f₂ := by
    refine (quantumSkewHoweDoubleCentralizerUqSl hq n m _ (sum_weightLabel_le hk)).injective
      (Subtype.ext ?_)
    rw [quantumSkewHoweDoubleCentralizerUqSl_coe, quantumSkewHoweDoubleCentralizerUqSl_coe]
    refine LinearMap.ext fun w ↦ ?_
    rw [qExtNMDegDotAlgTruncRep_single hgen hk hl rfl hd,
      qExtNMDegDotAlgTruncRep_single hgen hk hl rfl hd, hf]
  simpa using congrArg (fun a : DotAlgTrunc K q m n _ ↦
    a (⟨l, mem_nBoundedSumFinset_of_sum_weightLabel hl hd⟩,
      ⟨k, mem_nBoundedSumFinset_of_sum_weightLabel hk rfl⟩)) h

/-- Surjectivity in Theorem 4.4.1: an intertwiner between the tensor products labelled by
$n$-bounded weights of equal sum $d$ extends by zero to an endomorphism of
$\bigwedge_q^d(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ commuting with $U_q(\mathfrak{sl}_n)$, which
by Theorem 4.2.2(2) is the action of an element of $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_d$. -/
private theorem phiTruncMap_surjective [CharZero K] {q : K} (hq : Transcendental ℚ q) {m n : ℕ}
    {k l : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l)
    (hd : (∑ j : Fin m, weightLabel n l j) = ∑ j : Fin m, weightLabel n k j) :
    Function.Surjective (phiTruncMap (isGenericQuantumParameter_of_transcendental hq) m n
      (X := (toDotSubQuot K q m (IsNBounded n)).obj (DotUqGl.obj k))
      (Y := (toDotSubQuot K q m (IsNBounded n)).obj (DotUqGl.obj l))) := by
  have hgen := isGenericQuantumParameter_of_transcendental hq
  have hq' := hgen.sub_inv_ne_zero
  intro (g : fundTensorObj K q n (weightLabel n k) ⟶ fundTensorObj K q n (weightLabel n l))
  let T : Module.End K (QExtNMDeg K n m (∑ j : Fin m, weightLabel n k j)) :=
    fundTensorToQExtNM hq' (weightLabel n l) hd ∘ₗ g.hom.hom.restrictScalars K ∘ₗ
      qExtNMToFundTensor q (weightLabel n k)
  have hT : T ∈ Subalgebra.centralizer K (Set.range (qExtNMDegUqSlAlgHom
      q n m (∑ j : Fin m, weightLabel n k j))) := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨a, rfl⟩
    refine LinearMap.ext fun w ↦ ?_
    simp only [T, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.coe_restrictScalars]
    rw [qExtNMToFundTensor_smul hq' _ rfl, g.hom.hom.map_smul, fundTensorToQExtNM_smul hq' _ hd]
  let e := quantumSkewHoweDoubleCentralizerUqSl hq n m _ (sum_weightLabel_le hk)
  have he : qExtNMDegDotAlgTruncRep hgen n m _ (e.symm ⟨T, hT⟩) = T :=
    (quantumSkewHoweDoubleCentralizerUqSl_coe hq n m _ _ _).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨T, hT⟩))
  refine ⟨_, phiTruncFunctor_map_apply_eq hgen hk hl rfl hd (e.symm ⟨T, hT⟩) g fun v ↦ ?_⟩
  rw [he]
  exact congrArg (fun x ↦ fundTensorToQExtNM hq' (weightLabel n l) hd (g.hom.hom x))
    (qExtNMToFundTensor_comp_fundTensorToQExtNM hq' _ rfl v)

/-- **Theorem 4.4.1 (`th:functorfullyfaithful`, blockwise bijectivity)**: for transcendental `q`,
`phiTruncFunctor` induces a bijection on $\mathrm{Hom}(\underline{k}, \underline{l})$ whenever
$\sum k_j = \sum l_j$ (and whenever either weight is not $n$-bounded). -/
theorem phiTruncFunctor_map_bijective_of_weightSum_eq [CharZero K] {q : K}
    (hq : Transcendental ℚ q) (m n : ℕ) {X Y : DotUqGlTrunc K q m n}
    (hsum : weightSum (dotTruncWeight X) = weightSum (dotTruncWeight Y) ∨
      ¬ IsNBounded n (dotTruncWeight X) ∨ ¬ IsNBounded n (dotTruncWeight Y)) :
    Function.Bijective
      ((phiTruncFunctor (isGenericQuantumParameter_of_transcendental hq) m n).map
        (X := X) (Y := Y)) := by
  have hq' := (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero
  by_cases hX : IsNBounded n (dotTruncWeight X)
  swap
  · exact ⟨fun f₁ f₂ _ ↦ (dotTrunc_hom_eq_zero (fun h ↦ hX h.left) f₁).trans
      (dotTrunc_hom_eq_zero (fun h ↦ hX h.left) f₂).symm,
      fun g ↦ ⟨0, (phiObj_isZero hX).eq_of_src _ _⟩⟩
  by_cases hY : IsNBounded n (dotTruncWeight Y)
  swap
  · exact ⟨fun f₁ f₂ _ ↦ (dotTrunc_hom_eq_zero (fun h ↦ hY h.right.left) f₁).trans
      (dotTrunc_hom_eq_zero (fun h ↦ hY h.right.left) f₂).symm,
      fun g ↦ ⟨0, (phiObj_isZero hY).eq_of_tgt _ _⟩⟩
  have hd := sum_weightLabel_eq hX hY
    (hsum.resolve_right (not_or.mpr ⟨not_not.mpr hX, not_not.mpr hY⟩))
  exact ⟨phiTruncMap_injective hq hX hY hd, phiTruncMap_surjective hq hX hY hd⟩

/-- **Theorem 4.4.1 (`th:functorfullyfaithful`, faithfulness)**: for transcendental `q`,
`phiTruncFunctor` is faithful on the entire category `DotUqGlTrunc K q m n`. -/
theorem phiTruncFunctor_faithful [CharZero K] {q : K}
    (hq : Transcendental ℚ q) (m n : ℕ) :
    (phiTruncFunctor (isGenericQuantumParameter_of_transcendental hq) m n).Faithful where
  map_injective {X Y} f₁ f₂ hfeq := by
    by_cases hsum : weightSum (dotTruncWeight X) = weightSum (dotTruncWeight Y)
    · exact (phiTruncFunctor_map_bijective_of_weightSum_eq hq m n (Or.inl hsum)).left hfeq
    · have h0 : ∀ f : X ⟶ Y, f = 0 := dotTrunc_hom_eq_zero fun h ↦ hsum h.right.right
      exact (h0 f₁).trans (h0 f₂).symm

/-- Sharpness remark for Theorem 4.4.1 (`th:functorfullyfaithful`): when `n ≥ 1`, `m = 1`,
`k = (0)`, and `l = (n)`, $\sum k_j \neq \sum l_j$ differ by $n$, so `Hom((0), (n)) = 0` in
$\dot{U}^n(\mathfrak{gl}_1)$ while $\mathrm{Hom}_{U_q(\mathfrak{sl}_n)}(\Phi_1^n(0), \Phi_1^n(n))
\neq 0$; thus `phiTruncFunctor` is not full across distinct degree blocks of different sums. -/
theorem phiTruncFunctor_not_full_of_sum_ne {q : K}
    (hq : IsGenericQuantumParameter q) {n : ℕ} (hn : 1 ≤ n) :
    ¬ Function.Surjective ((phiTruncFunctor hq 1 n).map
      (X := (toDotSubQuot K q 1 (IsNBounded n)).obj (DotUqGl.obj fun _ : Fin 1 ↦ (0 : ℤ)))
      (Y := (toDotSubQuot K q 1 (IsNBounded n)).obj (DotUqGl.obj fun _ : Fin 1 ↦ (n : ℤ)))) := by
  intro hsurj
  let X := (toDotSubQuot K q 1 (IsNBounded n)).obj (DotUqGl.obj fun _ : Fin 1 ↦ (0 : ℤ))
  let Y := (toDotSubQuot K q 1 (IsNBounded n)).obj (DotUqGl.obj fun _ : Fin 1 ↦ (n : ℤ))
  let hq' := hq.sub_inv_ne_zero
  let isoX : (phiTruncFunctor hq 1 n).obj X ≅ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) :=
    (tensorIso (fundObjZeroIso q n) (Iso.refl _)).trans (ρ_ _)
  let isoY : (phiTruncFunctor hq 1 n).obj Y ≅ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) :=
    (tensorIso (fundObjTopIso q n) (Iso.refl _)).trans (ρ_ _)
  let g : (phiTruncFunctor hq 1 n).obj X ⟶ (phiTruncFunctor hq 1 n).obj Y :=
    isoX.hom ≫ isoY.inv
  obtain ⟨f, hf⟩ := hsurj g
  have hsum : weightSum (fun _ : Fin 1 ↦ (0 : ℤ)) ≠ weightSum (fun _ : Fin 1 ↦ (n : ℤ)) := by
    simp only [weightSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    omega
  have hf0 : f = 0 := dotSubQuot_hom_eq_zero_of_weightSum_ne (IsNBounded n) hsum f
  rw [hf0, Functor.map_zero] at hf
  have hid0 : 𝟙 (𝟙_ (FiniteHopfModuleCat K (UqSl K q n))) = 0 := by
    have := congrArg (fun h ↦ isoX.inv ≫ h ≫ isoY.hom) hf.symm
    simpa [g, Category.assoc] using this
  have h10 : (1 : K) = 0 := by
    let e0 := BialgebraModule.trivialEquiv K (UqSl K q n)
    have hval := congrArg (fun h : 𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) ⟶ _ ↦
      e0 (h.hom.hom (e0.symm 1))) hid0
    simp at hval
  exact one_ne_zero h10

/-! ### Action on generators -/

/-- The labels of an $n$-bounded weight $\underline{l}$ are those of an $n$-bounded weight
$\underline{k}$ shifted by $r\alpha_p$ if and only if
$\underline{l} = \underline{k} + r\alpha_p$. -/
private theorem forall_natCast_weightLabel_eq_add_iff {m n : ℕ} {k l : GlWeight m}
    {p : Fin (m - 1)} {r : ℕ} (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (∀ j, (weightLabel n l j : ℤ) = weightLabel n k j + r * simpleRoot p j) ↔
      l = k + r • simpleRoot p := by
  have hk' := congrFun (natCast_weightLabel hk)
  have hl' := congrFun (natCast_weightLabel hl)
  simp only [hk', hl', funext_iff, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply]

/-- The labels of an $n$-bounded weight $\underline{l}$ are those of an $n$-bounded weight
$\underline{k}$ shifted by $-r\alpha_p$ if and only if
$\underline{l} = \underline{k} - r\alpha_p$. -/
private theorem forall_natCast_weightLabel_eq_sub_iff {m n : ℕ} {k l : GlWeight m}
    {p : Fin (m - 1)} {r : ℕ} (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (∀ j, (weightLabel n l j : ℤ) = weightLabel n k j - r * simpleRoot p j) ↔
      l = k - r • simpleRoot p := by
  have hk' := congrFun (natCast_weightLabel hk)
  have hl' := congrFun (natCast_weightLabel hl)
  simp only [hk', hl', funext_iff, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply]

/-- If $\underline{k}$ and $\underline{k} + r\alpha_i$ are $n$-bounded then so is
$\underline{k} + t\alpha_i$ for $t \le r$. -/
theorem isNBounded_add_simpleRoot_of_le {m n : ℕ} {k : GlWeight m} {i : Fin (m - 1)}
    {t r : ℕ} (htr : t ≤ r) (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)) :
    IsNBounded n (k + t • simpleRoot i) := by
  intro j
  have h1 := hk j
  have h2 := hl j
  have htr' : (t : ℤ) ≤ (r : ℤ) := Int.ofNat_le.mpr htr
  simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot] at h2 ⊢
  split_ifs at h2 ⊢ <;> omega

/-- If $\underline{k}$ and $\underline{k} - r\alpha_i$ are $n$-bounded then so is
$\underline{k} - t\alpha_i$ for $t \le r$. -/
theorem isNBounded_sub_simpleRoot_of_le {m n : ℕ} {k : GlWeight m} {i : Fin (m - 1)}
    {t r : ℕ} (htr : t ≤ r) (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)) :
    IsNBounded n (k - t • simpleRoot i) := by
  intro j
  have h1 := hk j
  have h2 := hl j
  have htr' : (t : ℤ) ≤ (r : ℤ) := Int.ofNat_le.mpr htr
  simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot] at h2 ⊢
  split_ifs at h2 ⊢ <;> omega

/-- Lemma 4.2.3 (`lem:Eaction`) of `arXiv:1210.6437v4`: on $n$-bounded weights, $\Phi_m^n$ sends
$E_p \mathbf{1}_{\underline{k}}$ to the rung $F_p^{(1)}$. -/
private theorem phiTruncFunctor_map_divE_one {q : K} (hq : IsGenericQuantumParameter q)
    {m n : ℕ} (p : Fin (m - 1)) {k : GlWeight m} (hk : IsNBounded n k)
    (hl : IsNBounded n (k + 1 • simpleRoot p)) :
    (phiTruncFunctor hq m n).map ((toDotSubQuot K q m (IsNBounded n)).map
        (DotUqGl.divE p 1 k (k + 1 • simpleRoot p))) =
      repTensorRungF q n p 1 (weightLabel n k)
        (weightLabel n (k + 1 • simpleRoot p)) := by
  have hd := sum_weightLabel_eq hk hl
    (by rw [weightSum_add, one_smul, weightSum_simpleRoot, add_zero])
  refine phiTruncFunctor_map_apply_eq hq hk hl rfl hd (DotAlgOfFinset.eDivElem p 1) _
    fun v ↦ ?_
  rw [qExtNMDegDotAlgTruncRep_eDivElem_one]
  exact (fundTensorToQExtNM_repTensorRungF_one hq.sub_inv_ne_zero p
    (fun j ↦ by simpa using (forall_natCast_weightLabel_eq_add_iff hk hl).mpr rfl j) rfl hd
    v).symm

/-- **Lemma 4.2.3 (`lem:Eaction`) and the definition of $\Phi_m^n$ on generators**
(`arXiv:1210.6437v4`, §4.2 and §4.3): for all $r$ and all weights $\underline{k}, \underline{l}$,
the functor $\Phi_m^n$ sends the divided power $E_p^{(r)} \mathbf{1}_{\underline{k}} :
\underline{k} \to \underline{l}$ to the rung `repTensorRungF` labelled $r$ between strands $p$
and $p + 1$ of the tensor product of fundamental representations. Both sides are zero unless
$\underline{l} = \underline{k} + r\alpha_p$ and both weights are $n$-bounded. -/
theorem phiTruncFunctor_map_divE {q : K} (hq : IsGenericQuantumParameter q)
    {m n : ℕ} (p : Fin (m - 1)) (r : ℕ) (k l : GlWeight m) :
    (phiTruncFunctor hq m n).map
        ((toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.divE p r k l)) =
      repTensorRungF q n p r (weightLabel n k) (weightLabel n l) := by
  have hq' := hq.sub_inv_ne_zero
  by_cases hk : IsNBounded n k
  swap
  · exact (phiObj_isZero hk).eq_of_src _ _
  by_cases hl : IsNBounded n l
  swap
  · exact (phiObj_isZero hl).eq_of_tgt _ _
  by_cases hkl : l = k + r • simpleRoot p
  swap
  · rw [DotUqGl.divE_eq_zero p r hkl, Functor.map_zero, Functor.map_zero]
    exact (repTensorRungF_eq_zero n p r
      (mt (forall_natCast_weightLabel_eq_add_iff hk hl).mp hkl)).symm
  induction r generalizing k with
  | zero =>
    obtain rfl : l = k := by simpa using hkl
    rw [DotUqGl.divE_zero, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      repTensorRungF_zero]
    rfl
  | succ r ih =>
    have hmid : IsNBounded n (k + 1 • simpleRoot p) :=
      isNBounded_add_simpleRoot_of_le (Nat.le_add_left 1 r) hk (hkl ▸ hl)
    have h := congrArg
      (fun f ↦ (phiTruncFunctor hq m n).map ((toDotSubQuot K q m (IsNBounded n)).map f))
      (DotUqGl.divE_comp_divE (K := K) (q := q) p 1 r l (rfl : k + 1 • simpleRoot p = _))
    simp only [Functor.map_comp, Functor.map_smul] at h
    rw [phiTruncFunctor_map_divE_one hq p hk hmid,
      ih (k + 1 • simpleRoot p) hmid (by rw [hkl, add_assoc, ← add_smul, Nat.add_comm 1 r]),
      Nat.add_comm 1 r, qBinom_one_right hq'] at h
    have h' := (repTensorRungF_comp_repTensorRungF hq' n p r 1 (weightLabel n l)
      ((forall_natCast_weightLabel_eq_add_iff hk hmid).mpr rfl)).symm.trans h
    rw [quantumBinomial_succ_self hq'] at h'
    exact (smul_right_injective _ (quantumInteger_ne_zero hq (by omega)) h').symm

/-- Lemma 4.2.3 (`lem:Eaction`) of `arXiv:1210.6437v4`: on $n$-bounded weights, $\Phi_m^n$ sends
$F_p \mathbf{1}_{\underline{k}}$ to the rung $E_p^{(1)}$. -/
private theorem phiTruncFunctor_map_divF_one {q : K} (hq : IsGenericQuantumParameter q)
    {m n : ℕ} (p : Fin (m - 1)) {k : GlWeight m} (hk : IsNBounded n k)
    (hl : IsNBounded n (k - 1 • simpleRoot p)) :
    (phiTruncFunctor hq m n).map ((toDotSubQuot K q m (IsNBounded n)).map
        (DotUqGl.divF p 1 k (k - 1 • simpleRoot p))) =
      repTensorRungE q n p 1 (weightLabel n k)
        (weightLabel n (k - 1 • simpleRoot p)) := by
  have hd := sum_weightLabel_eq hk hl
    (by rw [weightSum_sub, one_smul, weightSum_simpleRoot, sub_zero])
  refine phiTruncFunctor_map_apply_eq hq hk hl rfl hd (DotAlgOfFinset.fDivElem p 1) _
    fun v ↦ ?_
  rw [qExtNMDegDotAlgTruncRep_fDivElem_one]
  exact (fundTensorToQExtNM_repTensorRungE_one hq.sub_inv_ne_zero p
    (fun j ↦ by simpa using (forall_natCast_weightLabel_eq_sub_iff hk hl).mpr rfl j) rfl hd
    v).symm

/-- **Lemma 4.2.3 (`lem:Eaction`) and the definition of $\Phi_m^n$ on generators**
(`arXiv:1210.6437v4`, §4.2 and §4.3): for all $r$ and all weights $\underline{k}, \underline{l}$,
the functor $\Phi_m^n$ sends the divided power $F_p^{(r)} \mathbf{1}_{\underline{k}} :
\underline{k} \to \underline{l}$ to the rung `repTensorRungE` labelled $r$ between strands $p$
and $p + 1$ of the tensor product of fundamental representations. Both sides are zero unless
$\underline{l} = \underline{k} - r\alpha_p$ and both weights are $n$-bounded. -/
theorem phiTruncFunctor_map_divF {q : K} (hq : IsGenericQuantumParameter q)
    {m n : ℕ} (p : Fin (m - 1)) (r : ℕ) (k l : GlWeight m) :
    (phiTruncFunctor hq m n).map
        ((toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.divF p r k l)) =
      repTensorRungE q n p r (weightLabel n k) (weightLabel n l) := by
  have hq' := hq.sub_inv_ne_zero
  by_cases hk : IsNBounded n k
  swap
  · exact (phiObj_isZero hk).eq_of_src _ _
  by_cases hl : IsNBounded n l
  swap
  · exact (phiObj_isZero hl).eq_of_tgt _ _
  by_cases hkl : l = k - r • simpleRoot p
  swap
  · rw [DotUqGl.divF_eq_zero p r hkl, Functor.map_zero, Functor.map_zero]
    exact (repTensorRungE_eq_zero n p r
      (mt (forall_natCast_weightLabel_eq_sub_iff hk hl).mp hkl)).symm
  induction r generalizing k with
  | zero =>
    obtain rfl : l = k := by simpa using hkl
    rw [DotUqGl.divF_zero, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      repTensorRungE_zero]
    rfl
  | succ r ih =>
    have hmid : IsNBounded n (k - 1 • simpleRoot p) :=
      isNBounded_sub_simpleRoot_of_le (Nat.le_add_left 1 r) hk (hkl ▸ hl)
    have h := congrArg
      (fun f ↦ (phiTruncFunctor hq m n).map ((toDotSubQuot K q m (IsNBounded n)).map f))
      (DotUqGl.divF_comp_divF (K := K) (q := q) p 1 r l (rfl : k - 1 • simpleRoot p = _))
    simp only [Functor.map_comp, Functor.map_smul] at h
    rw [phiTruncFunctor_map_divF_one hq p hk hmid,
      ih (k - 1 • simpleRoot p) hmid (by rw [hkl, sub_sub, ← add_smul, Nat.add_comm 1 r]),
      Nat.add_comm 1 r, qBinom_one_right hq'] at h
    have h' := (repTensorRungE_comp_repTensorRungE hq' n p r 1 (weightLabel n l)
      ((forall_natCast_weightLabel_eq_sub_iff hk hmid).mpr rfl)).symm.trans h
    rw [quantumBinomial_succ_self hq'] at h'
    exact (smul_right_injective _ (quantumInteger_ne_zero hq (by omega)) h').symm

end PhiFunctor

end Papers.arxiv_1210_6437
