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
# The Skew Howe Functor $\Phi_m^n$ and Theorem 4.4.1 (`th:functorfullyfaithful`)

Completes §4.3–§4.4 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality*
(`arXiv:1210.6437v4`):

1. **The functors $\Phi_m$ and $\Phi_m^n$**: constructs `phiTruncFunctor` and `phiFunctor`
   from `DotUqGlTrunc K (u : K) m n` to `FiniteHopfModuleCat K (UqSl K (u : K) n)`.
2. **Theorem 4.4.1 (`th:functorfullyfaithful`)**: proves `phiTruncFunctor_faithful` (faithfulness
   on all objects) and `phiTruncFunctor_map_bijective_of_weightSum_eq` (bijectivity on every
   Hom-space $\mathrm{Hom}(\underline{k}, \underline{l})$ with $\sum k_j = \sum l_j$, or when
   either weight is not $n$-bounded), together with the sharpness counterexample
   `phiTruncFunctor_not_full_of_sum_ne` when $\sum k_j \neq \sum l_j$ differ by a multiple of $n$.
3. **Action on generators**: `phiTruncFunctor_map_eDiv_one` and `phiTruncFunctor_map_fDiv_one`
   identify the images of $E_p, F_p$ with `repTensorLadderF` and `repTensorLadderE`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section PhiFunctor

variable {K : Type u} [Field K]

/-- Single-entry matrix element in `DotAlgOfFinset K q P S`. -/
def DotAlgOfFinset.singleEntry {q : K} {m : ℕ} {P : GlWeight m → Prop}
    {S : Finset (GlWeight m)} (l k : S)
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj k.val) ⟶
      (toDotSubQuot K q m P).obj (DotUqGl.obj l.val)) :
    DotAlgOfFinset K q P S :=
  fun p ↦ if h : p.fst = l ∧ p.snd = k then
    eqToHom (by rw [h.right]) ≫ f ≫ eqToHom (by rw [h.left])
  else 0

theorem DotAlgOfFinset.singleEntry_apply_self {q : K} {m : ℕ} {P : GlWeight m → Prop}
    {S : Finset (GlWeight m)} (l k : S)
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj k.val) ⟶
      (toDotSubQuot K q m P).obj (DotUqGl.obj l.val)) :
    DotAlgOfFinset.singleEntry l k f (l, k) = f := by
  simp [DotAlgOfFinset.singleEntry]

theorem DotAlgOfFinset.singleEntry_id {q : K} {m : ℕ} {P : GlWeight m → Prop}
    {S : Finset (GlWeight m)} (k : S) :
    DotAlgOfFinset.singleEntry (K := K) (q := q) (P := P) k k
        (𝟙 ((toDotSubQuot K q m P).obj (DotUqGl.obj k.val))) =
      DotAlgOfFinset.idemp k := by
  funext ⟨l', k'⟩
  simp only [DotAlgOfFinset.singleEntry, DotAlgOfFinset.idemp]
  split_ifs with h
  · simp
  · rfl

theorem DotAlgOfFinset.singleEntry_mul {q : K} {m : ℕ} {P : GlWeight m → Prop}
    {S : Finset (GlWeight m)} (a b c : S)
    (g : (toDotSubQuot K q m P).obj (DotUqGl.obj b.val) ⟶
      (toDotSubQuot K q m P).obj (DotUqGl.obj a.val))
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj c.val) ⟶
      (toDotSubQuot K q m P).obj (DotUqGl.obj b.val)) :
    DotAlgOfFinset.singleEntry a b g * DotAlgOfFinset.singleEntry b c f =
      DotAlgOfFinset.singleEntry a c (f ≫ g) := by
  funext ⟨l', k'⟩
  rw [DotAlgOfFinset.mul_apply, Finset.sum_eq_single b]
  · simp only [DotAlgOfFinset.singleEntry]
    by_cases h1 : l' = a <;> by_cases h2 : k' = c
    · subst h1; subst h2; simp
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  · intro ν _ hne
    simp [DotAlgOfFinset.singleEntry, hne]
  · simp

theorem DotAlgOfFinset.idemp_mul_mul_idemp {q : K} {m : ℕ} {P : GlWeight m → Prop}
    {S : Finset (GlWeight m)} (l k : S) (a : DotAlgOfFinset K q P S) :
    DotAlgOfFinset.idemp l * a * DotAlgOfFinset.idemp k =
      DotAlgOfFinset.singleEntry l k (a (l, k)) := by
  funext ⟨l', k'⟩
  rw [DotAlgOfFinset.mul_apply, Finset.sum_eq_single k]
  · rw [DotAlgOfFinset.mul_apply, Finset.sum_eq_single l]
    · simp only [DotAlgOfFinset.idemp, DotAlgOfFinset.singleEntry]
      by_cases h1 : l' = l <;> by_cases h2 : k' = k
      · subst h1; subst h2; simp
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · intro ν _ hne; simp [DotAlgOfFinset.idemp, hne]
    · simp
  · intro ν _ hne; simp [DotAlgOfFinset.idemp, hne]
  · simp

/-- The zero object in `FiniteHopfModuleCat K (UqSl K q n)`. -/
def repZeroObj (q : K) (n : ℕ) : FiniteHopfModuleCat K (UqSl K q n) :=
  letI : Module (UqSl K q n) PUnit.{u + 1} :=
    { smul := fun _ _ ↦ PUnit.unit
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl
      smul_add := fun _ _ _ ↦ rfl
      add_smul := fun _ _ _ ↦ rfl
      zero_smul := fun _ ↦ rfl }
  letI : IsScalarTower K (UqSl K q n) PUnit.{u + 1} := ⟨fun _ _ _ ↦ rfl⟩
  FiniteHopfModuleCat.of (k := K) (H := UqSl K q n) PUnit.{u + 1}

theorem repZeroObj_hom_eq_zero_left {q : K} {n : ℕ} {Y : FiniteHopfModuleCat K (UqSl K q n)}
    (f : repZeroObj q n ⟶ Y) : f = 0 := by
  apply FiniteHopfModuleCat.hom_ext; ext x
  have hx : x = (0 : repZeroObj q n) := rfl
  rw [hx, map_zero]; rfl

theorem repZeroObj_hom_eq_zero_right {q : K} {n : ℕ} {X : FiniteHopfModuleCat K (UqSl K q n)}
    (f : X ⟶ repZeroObj q n) : f = 0 := by
  apply FiniteHopfModuleCat.hom_ext; ext x; rfl

/-- Fundamental representation object in `RepSLn hq n` for any degree `0 ≤ k ≤ n`
(mapping `0` and `n` to `𝟙_ (RepSLn hq n)`). -/
def repFund0n {q : K} (hq : q - q⁻¹ ≠ 0) (n k : ℕ) : RepSLn hq n :=
  if hk0 : 0 < k then
    if hkn : k < n then repSLnFund hq n k hk0 hkn
    else 𝟙_ (RepSLn hq n)
  else 𝟙_ (RepSLn hq n)

/-- Canonical isomorphism `(repFund0n hq n k).obj ≅ fundObj hq n k` for `k ≤ n`. -/
def repFund0nIso {q : K} (hq : q - q⁻¹ ≠ 0) (n k : ℕ) (hk : k ≤ n) :
    (repFund0n hq n k).obj ≅ fundObj hq n k := by
  unfold repFund0n
  split_ifs with hk0 hkn
  · exact Iso.refl _
  · have hkeq : k = n := by omega
    subst hkeq; exact (fundObjTopIso hq k).symm
  · have hkeq : k = 0 := by omega
    subst hkeq; exact (fundObjZeroIso hq n).symm

/-- Tensor product of `repFund0n` objects strictly inside `RepSLn hq n`. -/
def repFundTensor {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m : ℕ}, (Fin m → ℕ) → RepSLn hq n
  | 0, _ => 𝟙_ (RepSLn hq n)
  | _ + 1, k => repFund0n hq n (k 0) ⊗ repFundTensor hq n (fun j ↦ k j.succ)

/-- Canonical isomorphism `(repFundTensor hq n k).obj ≅ fundTensorObj hq n k` when
`∀ j, k j ≤ n`. -/
def repFundTensorIso {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (_ : ∀ j, k j ≤ n),
      (repFundTensor hq n k).obj ≅ fundTensorObj hq n k
  | 0, _, _ => Iso.refl _
  | _ + 1, k, hk =>
    tensorIso (repFund0nIso hq n (k 0) (hk 0))
      (repFundTensorIso hq n (fun j ↦ k j.succ) (fun j ↦ hk j.succ))

/-- Underlying `GlWeight m` of an object in `DotUqGlTrunc K q m n`. -/
abbrev dotTruncWeight {q : K} {m n : ℕ} (X : DotUqGlTrunc K q m n) : GlWeight m :=
  X.as.as.vertex.weight

theorem dotTrunc_obj_eq_of_weight {q : K} {m n : ℕ} (X : DotUqGlTrunc K q m n) :
    X = (toDotSubQuot K q m (IsNBounded n)).obj (DotUqGl.obj (dotTruncWeight X)) := by
  rcases X with ⟨⟨⟨⟨w⟩⟩⟩⟩; rfl

/-- Object map of $\Phi_m^n$: sends $n$-bounded `k` to `fundTensorObj hq n (fun j ↦ (k j).toNat)`
and non-$n$-bounded `k` to `repZeroObj`. -/
def phiObj {q : K} (hq : q - q⁻¹ ≠ 0) (m n : ℕ) (k : GlWeight m) :
    FiniteHopfModuleCat K (UqSl K q n) :=
  if IsNBounded n k then fundTensorObj hq n (fun j ↦ (k j).toNat) else repZeroObj q n

theorem phiObj_of_isNBounded {q : K} (hq : q - q⁻¹ ≠ 0) {m n : ℕ} {k : GlWeight m}
    (hk : IsNBounded n k) :
    phiObj hq m n k = fundTensorObj hq n (fun j ↦ (k j).toNat) := by
  simp only [phiObj, hk, ↓reduceIte]

theorem phiObj_of_not_isNBounded {q : K} (hq : q - q⁻¹ ≠ 0) {m n : ℕ} {k : GlWeight m}
    (hk : ¬ IsNBounded n k) :
    phiObj hq m n k = repZeroObj q n := by
  simp only [phiObj, hk, ↓reduceIte]

theorem natSum_of_isNBounded {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k) :
    ((∑ j : Fin m, (k j).toNat : ℕ) : ℤ) = weightSum k := by
  rw [weightSum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hk j).left

theorem mem_nBoundedSumFinset_of_isNBounded {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k) :
    k ∈ nBoundedSumFinset m n (∑ j : Fin m, (k j).toNat) := by
  rw [mem_nBoundedSumFinset]
  exact ⟨hk, (natSum_of_isNBounded hk).symm⟩

/-- The identity morphism on a non-`n`-bounded object of `DotUqGlTrunc` is zero. -/
theorem dotTrunc_id_eq_zero_of_not_isNBounded {q : K} {m n : ℕ}
    {X : DotUqGlTrunc K q m n} (hX : ¬ IsNBounded n (dotTruncWeight X)) :
    𝟙 X = 0 := by
  rcases X with ⟨⟨⟨⟨w⟩⟩⟩⟩
  exact toDotSubQuot_map_id_eq_zero (K := K) (q := q) (P := IsNBounded n) hX

/-- Underlying morphism map of $\Phi_m^n$ on `DotUqGlTrunc K (u : K) m n`. -/
def phiTruncMap {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (m n : ℕ)
    {X Y : DotUqGlTrunc K (u : K) m n} (f : X ⟶ Y) :
    phiObj hq.sub_inv_ne_zero m n (dotTruncWeight X) ⟶
      phiObj hq.sub_inv_ne_zero m n (dotTruncWeight Y) := by
  classical
  let hq' := hq.sub_inv_ne_zero
  let kX := dotTruncWeight X
  let kY := dotTruncWeight Y
  by_cases hXY : IsNBounded n kX ∧ IsNBounded n kY ∧ weightSum kX = weightSum kY
  · let K_deg := ∑ j : Fin m, (kX j).toNat
    have hKX : (∑ j : Fin m, (kX j).toNat) = K_deg := rfl
    have hKY : (∑ j : Fin m, (kY j).toNat) = K_deg := by
      exact Int.ofNat.inj ((natSum_of_isNBounded hXY.right.left).trans
        (hXY.right.right.symm.trans (natSum_of_isNBounded hXY.left).symm))
    let S := nBoundedSumFinset m n K_deg
    have hkX_mem : kX ∈ S := mem_nBoundedSumFinset_of_isNBounded hXY.left
    have hkY_mem : kY ∈ S := by
      rw [mem_nBoundedSumFinset]
      exact ⟨hXY.right.left, hXY.right.right.symm.trans (natSum_of_isNBounded hXY.left).symm⟩
    let f' : (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj kX) ⟶
        (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj kY) :=
      eqToHom (dotTrunc_obj_eq_of_weight X).symm ≫ f ≫ eqToHom (dotTrunc_obj_eq_of_weight Y)
    let aCat : DotAlgTrunc K (u : K) m n K_deg :=
      DotAlgOfFinset.singleEntry ⟨kY, hkY_mem⟩ ⟨kX, hkX_mem⟩ f'
    let eBridge := dotAlgRingEquivDotAlgOfFinset (K := K) (u := u) hq (IsNBounded n) S (K_deg : ℤ)
      (fun _ ↦ mem_nBoundedSumFinset)
    let T : Module.End K (QExtNMDeg K n m K_deg) :=
      qExtNMDegDotAlgRep hq' n m K_deg (eBridge.symm aCat)
    let linK : fundTensorObj hq' n (fun j ↦ (kX j).toNat) →ₗ[K]
        fundTensorObj hq' n (fun j ↦ (kY j).toNat) :=
      qExtNMToFundTensor hq' (fun j ↦ (kY j).toNat) ∘ₗ T ∘ₗ
        fundTensorToQExtNM hq' (fun j ↦ (kX j).toNat) hKX
    have hsmul : ∀ (a : UqSl K (u : K) n) (v : fundTensorObj hq' n (fun j ↦ (kX j).toNat)),
        linK (a • v) = a • linK v := by
      intro a v
      simp only [linK, LinearMap.comp_apply]
      rw [fundTensorToQExtNM_smul hq' _ hKX]
      have hcomm := LinearMap.congr_fun
        (qExtNMDegDotAlgRep_comm_uqSl hq' n m K_deg (eBridge.symm aCat) a)
        (fundTensorToQExtNM hq' (fun j ↦ (kX j).toNat) hKX v)
      simp only [LinearMap.comp_apply] at hcomm
      rw [show T (qExtNMDegUqSlAlgHom hq' n m K_deg a _) =
        qExtNMDegUqSlAlgHom hq' n m K_deg a (T _) from hcomm,
        qExtNMToFundTensor_smul hq' _ hKY]
    let hom : fundTensorObj hq' n (fun j ↦ (kX j).toNat) ⟶
        fundTensorObj hq' n (fun j ↦ (kY j).toNat) :=
      ObjectProperty.homMk (HopfModuleCat.ofHom
        { toFun := linK, map_add' := linK.map_add, map_smul' := hsmul })
    exact (eqToIso (phiObj_of_isNBounded hq' hXY.left)).hom ≫ hom ≫
      (eqToIso (phiObj_of_isNBounded hq' hXY.right.left)).inv
  · exact 0

theorem phiTruncMap_eq_of_isNBounded {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (m n : ℕ)
    {k l : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l)
    (hsum : weightSum k = weightSum l)
    (f : (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj k) ⟶
      (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj l))
    (v : fundTensorObj hq.sub_inv_ne_zero n (fun j ↦ (k j).toNat)) :
    let hq' := hq.sub_inv_ne_zero
    let K_deg := ∑ j : Fin m, (k j).toNat
    let S := nBoundedSumFinset m n K_deg
    let hk_mem : k ∈ S := mem_nBoundedSumFinset_of_isNBounded hk
    let hl_mem : l ∈ S := by
      rw [mem_nBoundedSumFinset]; exact ⟨hl, hsum.symm.trans (natSum_of_isNBounded hk).symm⟩
    let eBridge := dotAlgRingEquivDotAlgOfFinset (K := K) (u := u) hq (IsNBounded n) S (K_deg : ℤ)
      (fun _ ↦ mem_nBoundedSumFinset)
    ((eqToIso (phiObj_of_isNBounded hq' hk)).inv ≫ phiTruncMap hq m n f ≫
        (eqToIso (phiObj_of_isNBounded hq' hl)).hom).hom.hom v =
      qExtNMToFundTensor hq' (fun j ↦ (l j).toNat)
        (qExtNMDegDotAlgRep hq' n m K_deg
          (eBridge.symm (DotAlgOfFinset.singleEntry ⟨l, hl_mem⟩ ⟨k, hk_mem⟩ f))
          (fundTensorToQExtNM hq' (fun j ↦ (k j).toNat) rfl v)) := by
  classical
  have hXY : IsNBounded n (dotTruncWeight ((toDotSubQuot K (u : K) m (IsNBounded n)).obj
      (DotUqGl.obj k))) ∧
      IsNBounded n (dotTruncWeight ((toDotSubQuot K (u : K) m (IsNBounded n)).obj
        (DotUqGl.obj l))) ∧
      weightSum (dotTruncWeight ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj k))) =
        weightSum (dotTruncWeight
          ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj l))) :=
    ⟨hk, hl, hsum⟩
  dsimp only [phiTruncMap]
  rw [dite_eq_left_of_eq_true (eq_true hXY)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have h1 : eqToHom (dotTrunc_obj_eq_of_weight
      ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj k))).symm ≫ f ≫
      eqToHom (dotTrunc_obj_eq_of_weight
        ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj l))) = f := by
    simp
  let hq' := hq.sub_inv_ne_zero
  -- Unfold `HopfModuleCat.ofHom` composition into `qExtNMToFundTensor` / `fundTensorToQExtNM`
  change qExtNMToFundTensor hq' (fun j ↦ (l j).toNat)
      (qExtNMDegDotAlgRep hq' n m (∑ j : Fin m, (k j).toNat)
        ((dotAlgRingEquivDotAlgOfFinset (K := K) (u := u) hq (IsNBounded n) _ _ _).symm
          (DotAlgOfFinset.singleEntry _ _ _))
        (fundTensorToQExtNM hq' (fun j ↦ (k j).toNat) rfl v)) = _
  rw [h1]
  rfl

/-- The functor $\Phi_m^n : \dot{U}^n(\mathfrak{gl}_m) \to \mathrm{Rep}_f(U_q(\mathfrak{sl}_n))$
(`arXiv:1210.6437v4`, §4.3–§4.4). -/
@[expose]
def phiTruncFunctor {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (m n : ℕ) :
    DotUqGlTrunc K (u : K) m n ⥤ FiniteHopfModuleCat K (UqSl K (u : K) n) where
  obj X := phiObj hq.sub_inv_ne_zero m n (dotTruncWeight X)
  map f := phiTruncMap hq m n f
  map_id X := by
    classical
    let hq' := hq.sub_inv_ne_zero
    let k := dotTruncWeight X
    by_cases hk : IsNBounded n k
    · have hXY : IsNBounded n k ∧ IsNBounded n k ∧ weightSum k = weightSum k := ⟨hk, hk, rfl⟩
      dsimp only [phiTruncMap]
      rw [dite_eq_left_of_eq_true (eq_true hXY)]
      rw [← Iso.eq_inv_comp, Category.comp_id, Iso.comp_inv_eq, Iso.inv_hom_id]
      have hid : DotAlgOfFinset.singleEntry
          (K := K) (q := (u : K)) (P := IsNBounded n)
          (S := nBoundedSumFinset m n (∑ j : Fin m, (k j).toNat))
          ⟨k, mem_nBoundedSumFinset_of_isNBounded hk⟩ ⟨k, mem_nBoundedSumFinset_of_isNBounded hk⟩
          (eqToHom (dotTrunc_obj_eq_of_weight X).symm ≫ 𝟙 X ≫
            eqToHom (dotTrunc_obj_eq_of_weight X)) =
          DotAlgOfFinset.idemp ⟨k, mem_nBoundedSumFinset_of_isNBounded hk⟩ := by
        simpa using DotAlgOfFinset.singleEntry_id (K := K) (q := (u : K)) (P := IsNBounded n)
          ⟨k, mem_nBoundedSumFinset_of_isNBounded hk⟩
      have hid_ring :
          (dotAlgRingEquivDotAlgOfFinset (K := K) (u := u) hq (IsNBounded n)
            (nBoundedSumFinset m n (∑ j : Fin m, (k j).toNat))
            ((∑ j : Fin m, (k j).toNat : ℕ) : ℤ) (fun _ ↦ mem_nBoundedSumFinset)).symm
            (DotAlgOfFinset.idemp ⟨k, mem_nBoundedSumFinset_of_isNBounded hk⟩) =
          DotAlgRing.idemp u ⟨k, mem_nBoundedSumFinset_of_isNBounded hk⟩ := by
        apply (dotAlgRingEquivDotAlgOfFinset (K := K) (u := u) hq (IsNBounded n)
          (nBoundedSumFinset m n (∑ j : Fin m, (k j).toNat))
          ((∑ j : Fin m, (k j).toNat : ℕ) : ℤ) (fun _ ↦ mem_nBoundedSumFinset)).injective
        rw [AlgEquiv.apply_symm_apply, dotAlgRingEquivDotAlgOfFinset_apply]
        exact (dotAlgToOfFinset_idemp hq _ _ _ _ _).symm
      refine FiniteHopfModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
      -- Unfold `HopfModuleCat.ofHom` composition and identity on `v`
      change qExtNMToFundTensor hq' (fun j ↦ (k j).toNat)
        (qExtNMDegDotAlgRep hq' n m _ _ (fundTensorToQExtNM hq' (fun j ↦ (k j).toNat) rfl v)) = v
      rw [hid, hid_ring, qExtNMDegDotAlgRep_idemp]
      have hk_eq : k = fun j : Fin m ↦ ((k j).toNat : ℤ) := by
        funext j; exact (Int.toNat_of_nonneg (hk j).left).symm
      rw [show (⟨k, mem_nBoundedSumFinset_of_isNBounded hk⟩ :
          nBoundedSumFinset m n (∑ j : Fin m, (k j).toNat)).val = fun j : Fin m ↦ ((k j).toNat : ℤ)
          from hk_eq,
        ← fundTensorToQExtNM_comp_qExtNMToFundTensor hq' _ rfl,
        qExtNMToFundTensor_comp_fundTensorToQExtNM, qExtNMToFundTensor_comp_fundTensorToQExtNM]
    · have hXY : ¬ (IsNBounded n k ∧ IsNBounded n k ∧ weightSum k = weightSum k) :=
        fun h ↦ hk h.left
      dsimp only [phiTruncMap]
      rw [dite_eq_right_of_eq_false (eq_false hXY)]
      have hobj := phiObj_of_not_isNBounded hq' hk
      have h1 := repZeroObj_hom_eq_zero_right (𝟙 (phiObj hq' m n k) ≫ (eqToIso hobj).hom)
      simpa using (congrArg (· ≫ (eqToIso hobj).inv) h1).symm
  map_comp {X Y Z} f g := by
    classical
    let hq' := hq.sub_inv_ne_zero
    let kX := dotTruncWeight X
    let kY := dotTruncWeight Y
    let kZ := dotTruncWeight Z
    by_cases hXYZ : IsNBounded n kX ∧ IsNBounded n kY ∧ IsNBounded n kZ ∧
        weightSum kX = weightSum kY ∧ weightSum kY = weightSum kZ
    · rcases hXYZ with ⟨hkX, hkY, hkZ, hsXY, hsYZ⟩
      have hsXZ : weightSum kX = weightSum kZ := hsXY.trans hsYZ
      have hXY : IsNBounded n kX ∧ IsNBounded n kY ∧ weightSum kX = weightSum kY :=
        ⟨hkX, hkY, hsXY⟩
      have hYZ : IsNBounded n kY ∧ IsNBounded n kZ ∧ weightSum kY = weightSum kZ :=
        ⟨hkY, hkZ, hsYZ⟩
      have hXZ : IsNBounded n kX ∧ IsNBounded n kZ ∧ weightSum kX = weightSum kZ :=
        ⟨hkX, hkZ, hsXZ⟩
      dsimp only [phiTruncMap]
      rw [dite_eq_left_of_eq_true (eq_true hXZ), dite_eq_left_of_eq_true (eq_true hXY),
        dite_eq_left_of_eq_true (eq_true hYZ)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      congr 1
      rw [← Category.assoc _ _ (eqToIso (phiObj_of_isNBounded hq' hkZ)).inv]
      congr 1
      apply FiniteHopfModuleCat.hom_ext
      apply LinearMap.ext; intro v
      let K_deg := ∑ j : Fin m, (kX j).toNat
      have hKY : (∑ j : Fin m, (kY j).toNat) = K_deg :=
        Int.ofNat.inj ((natSum_of_isNBounded hkY).trans
          (hsXY.symm.trans (natSum_of_isNBounded hkX).symm))
      have hKZ : (∑ j : Fin m, (kZ j).toNat) = K_deg :=
        Int.ofNat.inj ((natSum_of_isNBounded hkZ).trans
          (hsXZ.symm.trans (natSum_of_isNBounded hkX).symm))
      let S := nBoundedSumFinset m n K_deg
      have hkX_mem : kX ∈ S := mem_nBoundedSumFinset_of_isNBounded hkX
      have hkY_mem : kY ∈ S := by
        rw [mem_nBoundedSumFinset]; exact ⟨hkY, hsXY.symm.trans (natSum_of_isNBounded hkX).symm⟩
      have hkZ_mem : kZ ∈ S := by
        rw [mem_nBoundedSumFinset]; exact ⟨hkZ, hsXZ.symm.trans (natSum_of_isNBounded hkX).symm⟩
      let eBridge := dotAlgRingEquivDotAlgOfFinset (K := K) (u := u) hq (IsNBounded n) S (K_deg : ℤ)
        (fun _ ↦ mem_nBoundedSumFinset)
      let f' := eqToHom (dotTrunc_obj_eq_of_weight X).symm ≫ f ≫
        eqToHom (dotTrunc_obj_eq_of_weight Y)
      let g' := eqToHom (dotTrunc_obj_eq_of_weight Y).symm ≫ g ≫
        eqToHom (dotTrunc_obj_eq_of_weight Z)
      have hcomp_eq : eqToHom (dotTrunc_obj_eq_of_weight X).symm ≫ f ≫ g ≫
          eqToHom (dotTrunc_obj_eq_of_weight Z) = f' ≫ g' := by
        simp [f', g']
      have hmul := DotAlgOfFinset.singleEntry_mul ⟨kZ, hkZ_mem⟩ ⟨kY, hkY_mem⟩ ⟨kX, hkX_mem⟩ g' f'
      have hmul_id : DotAlgOfFinset.singleEntry ⟨kY, hkY_mem⟩ ⟨kX, hkX_mem⟩ f' =
          DotAlgOfFinset.idemp ⟨kY, hkY_mem⟩ *
            DotAlgOfFinset.singleEntry ⟨kY, hkY_mem⟩ ⟨kX, hkX_mem⟩ f' := by
        have h1 := DotAlgOfFinset.singleEntry_mul ⟨kY, hkY_mem⟩ ⟨kY, hkY_mem⟩ ⟨kX, hkX_mem⟩
          (𝟙 _) f'
        rw [Category.comp_id, DotAlgOfFinset.singleEntry_id] at h1
        exact h1.symm
      have hidY_ring :
          eBridge.symm (DotAlgOfFinset.idemp ⟨kY, hkY_mem⟩) = DotAlgRing.idemp u ⟨kY, hkY_mem⟩ := by
        apply eBridge.injective
        rw [AlgEquiv.apply_symm_apply, dotAlgRingEquivDotAlgOfFinset_apply]
        exact (dotAlgToOfFinset_idemp hq _ _ _ _ _).symm
      -- Unfold `HopfModuleCat.ofHom` compositions and fold `K_deg`, `eBridge`, `f'`
      change qExtNMToFundTensor hq' (fun j ↦ (kZ j).toNat)
          (qExtNMDegDotAlgRep hq' n m K_deg
            (eBridge.symm (DotAlgOfFinset.singleEntry ⟨kZ, hkZ_mem⟩ ⟨kX, hkX_mem⟩ _))
            (fundTensorToQExtNM hq' (fun j ↦ (kX j).toNat) rfl v)) =
        qExtNMToFundTensor hq' (fun j ↦ (kZ j).toNat)
          (qExtNMDegDotAlgRep hq' n m (∑ j : Fin m, (kY j).toNat) _
            (fundTensorToQExtNM hq' (fun j ↦ (kY j).toNat) rfl
              (qExtNMToFundTensor hq' (fun j ↦ (kY j).toNat)
                (qExtNMDegDotAlgRep hq' n m K_deg
                  (eBridge.symm (DotAlgOfFinset.singleEntry ⟨kY, hkY_mem⟩ ⟨kX, hkX_mem⟩ f'))
                  (fundTensorToQExtNM hq' (fun j ↦ (kX j).toNat) rfl v)))))
      generalize_proofs
      have hKY_eq : (∑ j : Fin m, (kY j).toNat) = K_deg := hKY
      rw [hcomp_eq, ← hmul, map_mul, map_mul, mul_apply_eq_comp]
      have hprojY :
          qExtNMDegDotAlgRep hq' n m K_deg
              (eBridge.symm (DotAlgOfFinset.singleEntry ⟨kY, hkY_mem⟩ ⟨kX, hkX_mem⟩ f'))
              (fundTensorToQExtNM hq' (fun j ↦ (kX j).toNat) rfl v) =
            fundTensorToQExtNM hq' (fun j ↦ (kY j).toNat) hKY_eq
              (qExtNMToFundTensor hq' (fun j ↦ (kY j).toNat)
                (qExtNMDegDotAlgRep hq' n m K_deg
                  (eBridge.symm (DotAlgOfFinset.singleEntry ⟨kY, hkY_mem⟩ ⟨kX, hkX_mem⟩ f'))
                  (fundTensorToQExtNM hq' (fun j ↦ (kX j).toNat) rfl v))) := by
        rw [fundTensorToQExtNM_comp_qExtNMToFundTensor hq' _ hKY_eq]
        have hkY_eq : (fun j : Fin m ↦ ((kY j).toNat : ℤ)) = kY := by
          funext j; exact Int.toNat_of_nonneg (hkY j).left
        rw [hkY_eq, ← qExtNMDegDotAlgRep_idemp hq' n m K_deg ⟨kY, hkY_mem⟩, ← hidY_ring,
          ← mul_apply_eq_comp, ← map_mul, ← map_mul, ← hmul_id]
      conv_lhs => rw [hprojY]
      have hcast_rhs : ∀ (K' : ℕ) (hK' : K' = K_deg)
          (w : fundTensorObj hq' n (fun j ↦ (kY j).toNat)),
          qExtNMToFundTensor hq' (fun j ↦ (kZ j).toNat)
            (qExtNMDegDotAlgRep hq' n m K'
              ((dotAlgRingEquivDotAlgOfFinset (K := K) (u := u) hq (IsNBounded n)
                (nBoundedSumFinset m n K') (K' : ℤ) (fun _ ↦ mem_nBoundedSumFinset)).symm
                (DotAlgOfFinset.singleEntry ⟨kZ, by rw [hK']; exact hkZ_mem⟩
                  ⟨kY, by rw [hK']; exact hkY_mem⟩ g'))
              (fundTensorToQExtNM hq' (fun j ↦ (kY j).toNat) (hKY_eq.trans hK'.symm) w)) =
          qExtNMToFundTensor hq' (fun j ↦ (kZ j).toNat)
            (qExtNMDegDotAlgRep hq' n m K_deg
              (eBridge.symm (DotAlgOfFinset.singleEntry ⟨kZ, hkZ_mem⟩ ⟨kY, hkY_mem⟩ g'))
              (fundTensorToQExtNM hq' (fun j ↦ (kY j).toNat) hKY_eq w)) := by
        intro K' hK' w; subst hK'; rfl
      exact (hcast_rhs _ hKY_eq _).symm
    · have hzero_lhs : phiTruncMap hq m n (f ≫ g) = 0 := by
        by_cases hXZ : IsNBounded n kX ∧ IsNBounded n kZ ∧ weightSum kX = weightSum kZ
        · have hf0 : f = 0 := by
            by_cases hkY : IsNBounded n kY
            · have hsum_ne : weightSum kX ≠ weightSum kY := fun hs ↦
                hXYZ ⟨hXZ.left, hkY, hXZ.right.left, hs, hs.symm.trans hXZ.right.right⟩
              have h0 := dotSubQuot_hom_eq_zero_of_weightSum_ne (IsNBounded n) hsum_ne
                (eqToHom (dotTrunc_obj_eq_of_weight X).symm ≫ f ≫
                  eqToHom (dotTrunc_obj_eq_of_weight Y))
              simpa [Category.assoc] using
                congrArg (fun h ↦ eqToHom (dotTrunc_obj_eq_of_weight X) ≫ h ≫
                  eqToHom (dotTrunc_obj_eq_of_weight Y).symm) h0
            · rw [← Category.comp_id f, dotTrunc_id_eq_zero_of_not_isNBounded hkY, Limits.comp_zero]
          rw [hf0, Limits.zero_comp]
          dsimp only [phiTruncMap]
          rw [dite_eq_left_of_eq_true (eq_true hXZ)]
          rw [← Iso.eq_inv_comp, Limits.comp_zero, Iso.comp_inv_eq]
          conv_rhs => rw [Limits.zero_comp]
          apply FiniteHopfModuleCat.hom_ext
          apply LinearMap.ext; intro v
          -- Unfold `HopfModuleCat.ofHom` composition and zero morphism on `v`
          change qExtNMToFundTensor hq' (fun j ↦ (kZ j).toNat)
            (qExtNMDegDotAlgRep hq' n m (∑ j : Fin m, (kX j).toNat) _
              (fundTensorToQExtNM hq' (fun j ↦ (kX j).toNat) rfl v)) = 0
          have ha0 : DotAlgOfFinset.singleEntry (K := K) (q := (u : K)) (P := IsNBounded n)
              (S := nBoundedSumFinset m n (∑ j : Fin m, (kX j).toNat))
              ⟨kZ, by rw [mem_nBoundedSumFinset]; exact ⟨hXZ.right.left, hXZ.right.right.symm.trans
                (natSum_of_isNBounded hXZ.left).symm⟩⟩
              ⟨kX, mem_nBoundedSumFinset_of_isNBounded hXZ.left⟩
              (eqToHom (dotTrunc_obj_eq_of_weight X).symm ≫ (0 : X ⟶ Z) ≫
                eqToHom (dotTrunc_obj_eq_of_weight Z)) = 0 := by
            funext p; simp [DotAlgOfFinset.singleEntry]
          rw [ha0, map_zero, map_zero]; simp
        · dsimp only [phiTruncMap]; rw [dite_eq_right_of_eq_false (eq_false hXZ)]
      have hzero_rhs : phiTruncMap hq m n f ≫ phiTruncMap hq m n g = 0 := by
        by_cases hXY : IsNBounded n kX ∧ IsNBounded n kY ∧ weightSum kX = weightSum kY
        · have hYZ : ¬ (IsNBounded n kY ∧ IsNBounded n kZ ∧ weightSum kY = weightSum kZ) :=
            fun h ↦ hXYZ ⟨hXY.left, hXY.right.left, h.right.left, hXY.right.right, h.right.right⟩
          dsimp only [phiTruncMap]; rw [dite_eq_right_of_eq_false (eq_false hYZ), Limits.comp_zero]
        · dsimp only [phiTruncMap]; rw [dite_eq_right_of_eq_false (eq_false hXY), Limits.zero_comp]
      rw [hzero_lhs, hzero_rhs]

private theorem singleEntry_add {q : K} {m : ℕ} {P : GlWeight m → Prop}
    {S : Finset (GlWeight m)} (l k : S)
    (f g : (toDotSubQuot K q m P).obj (DotUqGl.obj k.val) ⟶
      (toDotSubQuot K q m P).obj (DotUqGl.obj l.val)) :
    DotAlgOfFinset.singleEntry l k (f + g) =
      DotAlgOfFinset.singleEntry l k f + DotAlgOfFinset.singleEntry l k g := by
  funext p
  -- Unfold pointwise addition on `DotAlgOfFinset`
  change DotAlgOfFinset.singleEntry l k (f + g) p =
    DotAlgOfFinset.singleEntry l k f p + DotAlgOfFinset.singleEntry l k g p
  simp only [DotAlgOfFinset.singleEntry]
  split_ifs
  · rw [Preadditive.add_comp, Preadditive.comp_add]
  · simp

private theorem singleEntry_smul {q : K} {m : ℕ} {P : GlWeight m → Prop}
    {S : Finset (GlWeight m)} (l k : S) (c : K)
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj k.val) ⟶
      (toDotSubQuot K q m P).obj (DotUqGl.obj l.val)) :
    DotAlgOfFinset.singleEntry l k (c • f) = c • DotAlgOfFinset.singleEntry l k f := by
  funext p
  -- Unfold pointwise scalar multiplication on `DotAlgOfFinset`
  change DotAlgOfFinset.singleEntry l k (c • f) p = c • DotAlgOfFinset.singleEntry l k f p
  simp only [DotAlgOfFinset.singleEntry]
  split_ifs
  · rw [Linear.smul_comp, Linear.comp_smul]
  · simp

instance phiTruncFunctor_additive {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (m n : ℕ) :
    (phiTruncFunctor hq m n).Additive where
  map_add {X Y} {f g} := by
    classical
    rcases X with ⟨⟨⟨⟨kX⟩⟩⟩⟩; rcases Y with ⟨⟨⟨⟨kY⟩⟩⟩⟩
    -- Unfold `phiTruncFunctor.map` and `dotTruncWeight` on the unpacked objects
    change phiTruncMap hq m n (f + g) = phiTruncMap hq m n f + phiTruncMap hq m n g
    by_cases hXY : IsNBounded n kX ∧ IsNBounded n kY ∧ weightSum kX = weightSum kY
    · have h1 := phiTruncMap_eq_of_isNBounded hq m n hXY.left hXY.right.left hXY.right.right (f + g)
      have h2 := phiTruncMap_eq_of_isNBounded hq m n hXY.left hXY.right.left hXY.right.right f
      have h3 := phiTruncMap_eq_of_isNBounded hq m n hXY.left hXY.right.left hXY.right.right g
      have hconj : (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.left)).inv ≫
          phiTruncMap hq m n (f + g) ≫
          (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.right.left)).hom =
          (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.left)).inv ≫
          (phiTruncMap hq m n f + phiTruncMap hq m n g) ≫
          (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.right.left)).hom := by
        rw [Preadditive.add_comp, Preadditive.comp_add]
        refine FiniteHopfModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
        have hsum_v : ((eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.left)).inv ≫
            phiTruncMap hq m n f ≫
            (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.right.left)).hom +
            (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.left)).inv ≫
            phiTruncMap hq m n g ≫
            (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.right.left)).hom).hom.hom v =
            ((eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.left)).inv ≫
              phiTruncMap hq m n f ≫
              (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.right.left)).hom).hom.hom v +
            ((eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.left)).inv ≫
              phiTruncMap hq m n g ≫
              (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.right.left)).hom).hom.hom v :=
          rfl
        rw [hsum_v, h1 v, h2 v, h3 v, singleEntry_add, map_add, map_add, LinearMap.add_apply,
          map_add]
      have hres := congrArg (fun h ↦
        (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.left)).hom ≫ h ≫
        (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.right.left)).inv) hconj
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using hres
    · dsimp only [phiTruncMap, dotTruncWeight]
      simp only [hXY, ↓reduceDIte, add_zero]

instance phiTruncFunctor_linear {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (m n : ℕ) :
    (phiTruncFunctor hq m n).Linear K where
  map_smul {X Y} f c := by
    classical
    rcases X with ⟨⟨⟨⟨kX⟩⟩⟩⟩; rcases Y with ⟨⟨⟨⟨kY⟩⟩⟩⟩
    -- Unfold `phiTruncFunctor.map` and `dotTruncWeight` on the unpacked objects
    change phiTruncMap hq m n (c • f) = c • phiTruncMap hq m n f
    by_cases hXY : IsNBounded n kX ∧ IsNBounded n kY ∧ weightSum kX = weightSum kY
    · have h1 := phiTruncMap_eq_of_isNBounded hq m n hXY.left hXY.right.left hXY.right.right (c • f)
      have h2 := phiTruncMap_eq_of_isNBounded hq m n hXY.left hXY.right.left hXY.right.right f
      have hconj : (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.left)).inv ≫
          phiTruncMap hq m n (c • f) ≫
          (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.right.left)).hom =
          (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.left)).inv ≫
          (c • phiTruncMap hq m n f) ≫
          (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.right.left)).hom := by
        rw [Linear.smul_comp, Linear.comp_smul]
        refine FiniteHopfModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
        have hsm_v : (c • ((eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.left)).inv ≫
            phiTruncMap hq m n f ≫
            (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.right.left)).hom)).hom.hom v =
            c • ((eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.left)).inv ≫
              phiTruncMap hq m n f ≫
              (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.right.left)).hom).hom.hom v :=
          rfl
        rw [hsm_v, h1 v, h2 v, singleEntry_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul]
      have hres := congrArg (fun h ↦
        (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.left)).hom ≫ h ≫
        (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero hXY.right.left)).inv) hconj
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using hres
    · dsimp only [phiTruncMap, dotTruncWeight]
      simp only [hXY, ↓reduceDIte, smul_zero]

/-- The functor $\Phi_m : \dot{U}(\mathfrak{gl}_m) \to \mathrm{Rep}_f(U_q(\mathfrak{sl}_n))$
factoring through `phiTruncFunctor`. -/
def phiFunctor {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (m n : ℕ) :
    DotUqGl K (u : K) m ⥤ FiniteHopfModuleCat K (UqSl K (u : K) n) :=
  toDotSubQuot K (u : K) m (IsNBounded n) ⋙ phiTruncFunctor hq m n

/-- **Theorem 4.4.1 (`th:functorfullyfaithful`, blockwise bijectivity)**: for transcendental `u`,
`phiTruncFunctor` induces a bijection on $\mathrm{Hom}(\underline{k}, \underline{l})$ whenever
$\sum k_j = \sum l_j$ (and whenever either weight is not $n$-bounded). -/
theorem phiTruncFunctor_map_bijective_of_weightSum_eq [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m n : ℕ) {X Y : DotUqGlTrunc K (u : K) m n}
    (hsum : weightSum (dotTruncWeight X) = weightSum (dotTruncWeight Y) ∨
      ¬ IsNBounded n (dotTruncWeight X) ∨ ¬ IsNBounded n (dotTruncWeight Y)) :
    Function.Bijective
      ((phiTruncFunctor (isGenericQuantumParameter_of_transcendental hq) m n).map
        (X := X) (Y := Y)) := by
  classical
  let hgen := isGenericQuantumParameter_of_transcendental hq
  let hq' := hgen.sub_inv_ne_zero
  let kX := dotTruncWeight X
  let kY := dotTruncWeight Y
  by_cases hnb : IsNBounded n kX ∧ IsNBounded n kY
  · have hsum_eq : weightSum kX = weightSum kY := by
      rcases hsum with h | h | h
      · exact h
      · exact absurd hnb.left h
      · exact absurd hnb.right h
    let K_deg := ∑ j : Fin m, (kX j).toNat
    have hK_le : K_deg ≤ m * n := by
      have : ∀ j : Fin m, (kX j).toNat ≤ n := fun j ↦ by
        have := (hnb.left j).right; omega
      calc K_deg = ∑ j : Fin m, (kX j).toNat := rfl
        _ ≤ ∑ _j : Fin m, n := Finset.sum_le_sum fun j _ ↦ this j
        _ = m * n := by simp
    have hKY : (∑ j : Fin m, (kY j).toNat) = K_deg :=
      Int.ofNat.inj ((natSum_of_isNBounded hnb.right).trans
        (hsum_eq.symm.trans (natSum_of_isNBounded hnb.left).symm))
    let S := nBoundedSumFinset m n K_deg
    have hkX_mem : kX ∈ S := mem_nBoundedSumFinset_of_isNBounded hnb.left
    have hkY_mem : kY ∈ S := by
      rw [mem_nBoundedSumFinset]
      exact ⟨hnb.right, hsum_eq.symm.trans (natSum_of_isNBounded hnb.left).symm⟩
    let eBridge := dotAlgRingEquivDotAlgOfFinset (K := K) (u := u) hgen (IsNBounded n) S (K_deg : ℤ)
      (fun _ ↦ mem_nBoundedSumFinset)
    let eDC := quantumSkewHoweDoubleCentralizerUqSl hq n m K_deg hK_le
    let _ : Module (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
      Module.compHom _ (qExtNMDegUqSlAlgHom hq' n m K_deg).toRingHom
    let _ : IsScalarTower K (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
      ⟨fun c a v ↦ by
        -- Unfold `Module.compHom` scalar action of `UqSl` via `qExtNMDegUqSlAlgHom`
        change qExtNMDegUqSlAlgHom hq' n m K_deg (c • a) v =
          c • qExtNMDegUqSlAlgHom hq' n m K_deg a v
        rw [map_smul, LinearMap.smul_apply]⟩
    have hid_bridge : ∀ ν : S, eBridge.symm (DotAlgOfFinset.idemp ν) = DotAlgRing.idemp u ν := by
      intro ν; apply eBridge.injective
      rw [AlgEquiv.apply_symm_apply, dotAlgRingEquivDotAlgOfFinset_apply]
      exact (dotAlgToOfFinset_idemp hgen _ _ _ _ _).symm
    have heDC_idemp : ∀ ν : S, (eDC (DotAlgOfFinset.idemp ν)).val = qExtNMWeightProj ν.val := by
      intro ν
      rw [quantumSkewHoweDoubleCentralizerUqSl_coe, hid_bridge ν, qExtNMDegDotAlgRep_idemp]
    have hXY : IsNBounded n kX ∧ IsNBounded n kY ∧ weightSum kX = weightSum kY :=
      ⟨hnb.left, hnb.right, hsum_eq⟩
    constructor
    · -- Injectivity
      intro f₁ f₂ hfeq
      let f₁' := eqToHom (dotTrunc_obj_eq_of_weight X).symm ≫ f₁ ≫
        eqToHom (dotTrunc_obj_eq_of_weight Y)
      let f₂' := eqToHom (dotTrunc_obj_eq_of_weight X).symm ≫ f₂ ≫
        eqToHom (dotTrunc_obj_eq_of_weight Y)
      let a₁ := DotAlgOfFinset.singleEntry ⟨kY, hkY_mem⟩ ⟨kX, hkX_mem⟩ f₁'
      let a₂ := DotAlgOfFinset.singleEntry ⟨kY, hkY_mem⟩ ⟨kX, hkX_mem⟩ f₂'
      have ha_eq : a₁ = a₂ := by
        apply eDC.injective; apply Subtype.ext; apply LinearMap.ext; intro w
        have hproj1 :
            (eDC a₁).val = qExtNMWeightProj kY ∘ₗ (eDC a₁).val ∘ₗ qExtNMWeightProj kX := by
          have ha1 : a₁ = DotAlgOfFinset.idemp ⟨kY, hkY_mem⟩ * a₁ *
              DotAlgOfFinset.idemp ⟨kX, hkX_mem⟩ := by
            rw [DotAlgOfFinset.idemp_mul_mul_idemp]
            simp only [a₁, DotAlgOfFinset.singleEntry_apply_self]
          conv_lhs => rw [ha1]
          simp only [map_mul, Subalgebra.coe_mul, heDC_idemp, Module.End.mul_eq_comp,
            LinearMap.comp_assoc]
        have hproj2 :
            (eDC a₂).val = qExtNMWeightProj kY ∘ₗ (eDC a₂).val ∘ₗ qExtNMWeightProj kX := by
          have ha2 : a₂ = DotAlgOfFinset.idemp ⟨kY, hkY_mem⟩ * a₂ *
              DotAlgOfFinset.idemp ⟨kX, hkX_mem⟩ := by
            rw [DotAlgOfFinset.idemp_mul_mul_idemp]
            simp only [a₂, DotAlgOfFinset.singleEntry_apply_self]
          conv_lhs => rw [ha2]
          simp only [map_mul, Subalgebra.coe_mul, heDC_idemp, Module.End.mul_eq_comp,
            LinearMap.comp_assoc]
        rw [hproj1, hproj2]
        have hkX_eq : kX = fun j : Fin m ↦ ((kX j).toNat : ℤ) := by
          funext j; exact (Int.toNat_of_nonneg (hnb.left j).left).symm
        have hkY_eq : kY = fun j : Fin m ↦ ((kY j).toNat : ℤ) := by
          funext j; exact (Int.toNat_of_nonneg (hnb.right j).left).symm
        simp only [LinearMap.comp_apply]
        rw [hkX_eq, hkY_eq]
        simp only [← fundTensorToQExtNM_comp_qExtNMToFundTensor hq' _ rfl,
          ← fundTensorToQExtNM_comp_qExtNMToFundTensor hq' _ hKY]
        apply congrArg (fundTensorToQExtNM hq' (fun j ↦ (kY j).toNat) hKY)
        have hhom := congrArg (fun h ↦
          ((eqToIso (phiObj_of_isNBounded hq' hnb.left)).inv ≫ h ≫
            (eqToIso (phiObj_of_isNBounded hq' hnb.right)).hom).hom.hom
            (qExtNMToFundTensor hq' (fun j ↦ (kX j).toNat) w)) hfeq
        dsimp only [phiTruncFunctor, phiTruncMap] at hhom
        rw [dite_eq_left_of_eq_true (eq_true hXY), dite_eq_left_of_eq_true (eq_true hXY)] at hhom
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at hhom
        -- Unfold `HopfModuleCat.ofHom` and fold `K_deg`, `eBridge`, `a₁`, `a₂` in `hhom`
        change qExtNMToFundTensor hq' (fun j ↦ (kY j).toNat)
            (qExtNMDegDotAlgRep hq' n m K_deg (eBridge.symm a₁)
              (fundTensorToQExtNM hq' (fun j ↦ (kX j).toNat) rfl
                (qExtNMToFundTensor hq' (fun j ↦ (kX j).toNat) w))) =
          qExtNMToFundTensor hq' (fun j ↦ (kY j).toNat)
            (qExtNMDegDotAlgRep hq' n m K_deg (eBridge.symm a₂)
              (fundTensorToQExtNM hq' (fun j ↦ (kX j).toNat) rfl
                (qExtNMToFundTensor hq' (fun j ↦ (kX j).toNat) w))) at hhom
        simpa only [quantumSkewHoweDoubleCentralizerUqSl_coe, eDC, eBridge] using hhom
      have hf'_eq : f₁' = f₂' := by
        have := congrArg
          (fun a : DotAlgTrunc K (u : K) m n K_deg ↦ a (⟨kY, hkY_mem⟩, ⟨kX, hkX_mem⟩)) ha_eq
        simpa [a₁, a₂, DotAlgOfFinset.singleEntry_apply_self] using this
      have := congrArg (fun h ↦ eqToHom (dotTrunc_obj_eq_of_weight X) ≫ h ≫
        eqToHom (dotTrunc_obj_eq_of_weight Y).symm) hf'_eq
      simpa [f₁', f₂', Category.assoc] using this
    · -- Surjectivity
      intro g
      let g0 : fundTensorObj hq' n (fun j ↦ (kX j).toNat) ⟶
          fundTensorObj hq' n (fun j ↦ (kY j).toNat) :=
        (eqToIso (phiObj_of_isNBounded hq' hnb.left)).inv ≫ g ≫
          (eqToIso (phiObj_of_isNBounded hq' hnb.right)).hom
      let T : Module.End K (QExtNMDeg K n m K_deg) :=
        fundTensorToQExtNM hq' (fun j ↦ (kY j).toNat) hKY ∘ₗ
          g0.hom.hom.restrictScalars K ∘ₗ
          qExtNMToFundTensor hq' (fun j ↦ (kX j).toNat)
      have hT_mem : T ∈ Subalgebra.centralizer K
          (Set.range (Algebra.lsmul K K (QExtNMDeg K n m K_deg) (A := UqSl K (u : K) n))) := by
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ ⟨a, rfl⟩
        apply LinearMap.ext; intro w
        -- Unfold `Algebra.lsmul` and `Module.compHom` action via `qExtNMDegUqSlAlgHom`
        change qExtNMDegUqSlAlgHom hq' n m K_deg a (T w) = T (qExtNMDegUqSlAlgHom hq' n m K_deg a w)
        simp only [T, LinearMap.comp_apply, LinearMap.coe_restrictScalars]
        rw [qExtNMToFundTensor_smul hq' _ rfl, g0.hom.hom.map_smul,
          fundTensorToQExtNM_smul hq' _ hKY]
      let aCat : DotAlgTrunc K (u : K) m n K_deg := eDC.symm ⟨T, hT_mem⟩
      let f' := aCat (⟨kY, hkY_mem⟩, ⟨kX, hkX_mem⟩)
      let f : X ⟶ Y :=
        eqToHom (dotTrunc_obj_eq_of_weight X) ≫ f' ≫ eqToHom (dotTrunc_obj_eq_of_weight Y).symm
      refine ⟨f, ?_⟩
      have hT_eq : (eDC aCat).val = T := congrArg Subtype.val (eDC.apply_symm_apply ⟨T, hT_mem⟩)
      have ha_single : DotAlgOfFinset.singleEntry ⟨kY, hkY_mem⟩ ⟨kX, hkX_mem⟩
          (eqToHom (dotTrunc_obj_eq_of_weight X).symm ≫ f ≫
            eqToHom (dotTrunc_obj_eq_of_weight Y)) =
          DotAlgOfFinset.idemp ⟨kY, hkY_mem⟩ * aCat * DotAlgOfFinset.idemp ⟨kX, hkX_mem⟩ := by
        rw [DotAlgOfFinset.idemp_mul_mul_idemp]
        congr 1; simp [f, f']
      let g' : phiObj hq' m n kX ⟶ phiObj hq' m n kY := g
      have hg_eq : g' =
          (eqToIso (phiObj_of_isNBounded hq' hnb.left)).hom ≫ g0 ≫
            (eqToIso (phiObj_of_isNBounded hq' hnb.right)).inv := by
        -- Unfold `g0` and keep `g'` typed between `phiObj` endpoints
        change g' = (eqToIso _).hom ≫ ((eqToIso _).inv ≫ g' ≫ (eqToIso _).hom) ≫ (eqToIso _).inv
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
      -- Unfold `phiTruncFunctor.map` and fold `g'`
      change phiTruncMap hgen m n f = g'
      dsimp only [phiTruncMap]
      rw [dite_eq_left_of_eq_true (eq_true hXY), hg_eq]
      congr 1; congr 1
      apply FiniteHopfModuleCat.hom_ext
      apply LinearMap.ext; intro v
      -- Unfold `HopfModuleCat.ofHom` composition and fold `K_deg`, `eBridge`
      change qExtNMToFundTensor hq' (fun j ↦ (kY j).toNat)
          (qExtNMDegDotAlgRep hq' n m K_deg
            (eBridge.symm (DotAlgOfFinset.singleEntry ⟨kY, hkY_mem⟩ ⟨kX, hkX_mem⟩ _))
            (fundTensorToQExtNM hq' (fun j ↦ (kX j).toNat) rfl v)) = g0.hom.hom v
      have hcoe : qExtNMDegDotAlgRep hq' n m K_deg
            (eBridge.symm (DotAlgOfFinset.idemp ⟨kY, hkY_mem⟩ * aCat *
              DotAlgOfFinset.idemp ⟨kX, hkX_mem⟩)) =
          (eDC (DotAlgOfFinset.idemp ⟨kY, hkY_mem⟩ * aCat *
            DotAlgOfFinset.idemp ⟨kX, hkX_mem⟩)).val :=
        (quantumSkewHoweDoubleCentralizerUqSl_coe hq n m K_deg hK_le _).symm
      rw [ha_single, hcoe]
      simp only [map_mul, Subalgebra.coe_mul, heDC_idemp, hT_eq, mul_apply_eq_comp]
      have hkX_eq : kX = fun j : Fin m ↦ ((kX j).toNat : ℤ) := by
        funext j; exact (Int.toNat_of_nonneg (hnb.left j).left).symm
      have hkY_eq : kY = fun j : Fin m ↦ ((kY j).toNat : ℤ) := by
        funext j; exact (Int.toNat_of_nonneg (hnb.right j).left).symm
      rw [congrArg qExtNMWeightProj hkX_eq, congrArg qExtNMWeightProj hkY_eq,
        ← fundTensorToQExtNM_comp_qExtNMToFundTensor hq' _ rfl,
        ← fundTensorToQExtNM_comp_qExtNMToFundTensor hq' _ hKY]
      simp only [T, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
        qExtNMToFundTensor_comp_fundTensorToQExtNM]
  · -- At least one of X, Y is not n-bounded: both Hom spaces are Subsingleton (0)!
    have hX0 : ¬ IsNBounded n kX ∨ ¬ IsNBounded n kY := by
      by_contra h; push Not at h; exact hnb h
    have hdom0 : ∀ f : X ⟶ Y, f = 0 := by
      intro f
      rcases hX0 with hX | hY
      · rw [← Category.id_comp f, dotTrunc_id_eq_zero_of_not_isNBounded hX, Limits.zero_comp]
      · rw [← Category.comp_id f, dotTrunc_id_eq_zero_of_not_isNBounded hY, Limits.comp_zero]
    have hcod0 : ∀ g : (phiTruncFunctor hgen m n).obj X ⟶ (phiTruncFunctor hgen m n).obj Y,
        g = 0 := by
      intro g
      rcases hX0 with hX | hY
      · have hobj : (phiTruncFunctor hgen m n).obj X = repZeroObj (u : K) n :=
          phiObj_of_not_isNBounded hq' hX
        have := repZeroObj_hom_eq_zero_left ((eqToIso hobj).inv ≫ g)
        simpa using congrArg ((eqToIso hobj).hom ≫ ·) this
      · have hobj : (phiTruncFunctor hgen m n).obj Y = repZeroObj (u : K) n :=
          phiObj_of_not_isNBounded hq' hY
        have := repZeroObj_hom_eq_zero_right (g ≫ (eqToIso hobj).hom)
        simpa using congrArg (· ≫ (eqToIso hobj).inv) this
    exact ⟨fun f₁ f₂ _ ↦ (hdom0 f₁).trans (hdom0 f₂).symm,
      fun g ↦ ⟨0, (hcod0 _).trans (hcod0 g).symm⟩⟩

/-- **Theorem 4.4.1 (`th:functorfullyfaithful`, faithfulness)**: for transcendental `u`,
`phiTruncFunctor` is faithful on the entire category `DotUqGlTrunc K (u : K) m n`. -/
theorem phiTruncFunctor_faithful [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m n : ℕ) :
    (phiTruncFunctor (isGenericQuantumParameter_of_transcendental hq) m n).Faithful where
  map_injective {X Y} f₁ f₂ hfeq := by
    by_cases hsum : weightSum (dotTruncWeight X) = weightSum (dotTruncWeight Y)
    · exact (phiTruncFunctor_map_bijective_of_weightSum_eq hq m n (Or.inl hsum)).left hfeq
    · have h0 : ∀ f : X ⟶ Y, f = 0 := fun f ↦ by
        have hz := dotSubQuot_hom_eq_zero_of_weightSum_ne (IsNBounded n) hsum
          (eqToHom (dotTrunc_obj_eq_of_weight X).symm ≫ f ≫ eqToHom (dotTrunc_obj_eq_of_weight Y))
        simpa [Category.assoc] using
          congrArg (fun h ↦ eqToHom (dotTrunc_obj_eq_of_weight X) ≫ h ≫
            eqToHom (dotTrunc_obj_eq_of_weight Y).symm) hz
      exact (h0 f₁).trans (h0 f₂).symm

/-- Sharpness remark for Theorem 4.4.1 (`th:functorfullyfaithful`): when `n ≥ 1`, `m = 1`,
`k = (0)`, and `l = (n)`, $\sum k_j \neq \sum l_j$ differ by $n$, so `Hom((0), (n)) = 0` in
$\dot{U}^n(\mathfrak{gl}_1)$ while $\mathrm{Hom}_{U_q(\mathfrak{sl}_n)}(\Phi_1^n(0), \Phi_1^n(n))
\neq 0$; thus `phiTruncFunctor` is not full across distinct degree blocks of different sums. -/
theorem phiTruncFunctor_not_full_of_sum_ne {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {n : ℕ} (hn : 1 ≤ n) :
    let X := (toDotSubQuot K (u : K) 1 (IsNBounded n)).obj (DotUqGl.obj (fun _ : Fin 1 ↦ (0 : ℤ)))
    let Y := (toDotSubQuot K (u : K) 1 (IsNBounded n)).obj (DotUqGl.obj (fun _ : Fin 1 ↦ (n : ℤ)))
    ¬ Function.Surjective ((phiTruncFunctor hq 1 n).map (X := X) (Y := Y)) := by
  intro X Y hsurj
  have hnbX : IsNBounded n (fun _ : Fin 1 ↦ (0 : ℤ)) := fun _ ↦ ⟨le_rfl, Nat.cast_nonneg n⟩
  have hnbY : IsNBounded n (fun _ : Fin 1 ↦ (n : ℤ)) := fun _ ↦ ⟨Nat.cast_nonneg n, le_rfl⟩
  let hq' := hq.sub_inv_ne_zero
  have hXeq : (phiTruncFunctor hq 1 n).obj X =
      fundObj hq' n 0 ⊗ 𝟙_ (FiniteHopfModuleCat K (UqSl K (u : K) n)) :=
    (phiObj_of_isNBounded hq' hnbX).trans rfl
  have hYeq : (phiTruncFunctor hq 1 n).obj Y =
      fundObj hq' n n ⊗ 𝟙_ (FiniteHopfModuleCat K (UqSl K (u : K) n)) := by
    rw [show (phiTruncFunctor hq 1 n).obj Y = phiObj hq' 1 n (fun _ : Fin 1 ↦ (n : ℤ)) from rfl,
      phiObj_of_isNBounded hq' hnbY]
    dsimp only [fundTensorObj]
    simp
  let isoX : (phiTruncFunctor hq 1 n).obj X ≅ 𝟙_ (FiniteHopfModuleCat K (UqSl K (u : K) n)) :=
    (eqToIso hXeq).trans ((tensorIso (fundObjZeroIso hq' n) (Iso.refl _)).trans (ρ_ _))
  let isoY : (phiTruncFunctor hq 1 n).obj Y ≅ 𝟙_ (FiniteHopfModuleCat K (UqSl K (u : K) n)) :=
    (eqToIso hYeq).trans ((tensorIso (fundObjTopIso hq' n) (Iso.refl _)).trans (ρ_ _))
  let g : (phiTruncFunctor hq 1 n).obj X ⟶ (phiTruncFunctor hq 1 n).obj Y :=
    isoX.hom ≫ isoY.inv
  obtain ⟨f, hf⟩ := hsurj g
  have hsum : weightSum (fun _ : Fin 1 ↦ (0 : ℤ)) ≠ weightSum (fun _ : Fin 1 ↦ (n : ℤ)) := by
    simp only [weightSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    omega
  have hf0 : f = 0 := dotSubQuot_hom_eq_zero_of_weightSum_ne (IsNBounded n) hsum f
  have hmap0 : (phiTruncFunctor hq 1 n).map f = 0 := by
    rw [hf0]
    dsimp only [phiTruncFunctor, phiTruncMap]
    have hnot : ¬ (IsNBounded n (dotTruncWeight X) ∧ IsNBounded n (dotTruncWeight Y) ∧
        weightSum (dotTruncWeight X) = weightSum (dotTruncWeight Y)) := fun h ↦ hsum h.right.right
    exact dite_eq_right_of_eq_false (eq_false hnot)
  rw [hmap0] at hf
  have hid0 : 𝟙 (𝟙_ (FiniteHopfModuleCat K (UqSl K (u : K) n))) = 0 := by
    have := congrArg (fun h ↦ isoX.inv ≫ h ≫ isoY.hom) hf.symm
    simpa [g, Category.assoc] using this
  have h10 : (1 : K) = 0 := by
    let e0 := BialgebraModule.trivialEquiv K (UqSl K (u : K) n)
    have hval := congrArg (fun h : 𝟙_ (FiniteHopfModuleCat K (UqSl K (u : K) n)) ⟶ _ ↦
      e0 (h.hom.hom (e0.symm 1))) hid0
    simp at hval
  exact one_ne_zero h10

theorem toNat_add_simpleRoot {m n : ℕ} {k : GlWeight m} {p : Fin (m - 1)}
    (hk : IsNBounded n k) (hl : IsNBounded n (k + 1 • simpleRoot p)) :
    (fun j : Fin m ↦ ((k + 1 • simpleRoot p) j).toNat) =
      natWeightAdd (fun j ↦ (k j).toNat) p := by
  funext j
  have hkp1 := (hl ⟨p.val + 1, by omega⟩).left
  have hk0 := (hk j).left
  simp only [Pi.add_apply, one_smul, simpleRoot] at hkp1 ⊢
  rw [natWeightAdd_apply]
  by_cases h1 : j = ⟨p.val + 1, by omega⟩
  · have hne : ¬ (p.val + 1 = p.val) := by omega
    simp only [h1, hne, ↓reduceIte] at hkp1 ⊢
    omega
  · by_cases h2 : j = ⟨p.val, by omega⟩
    · have hne : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; omega
      simp only [h2, hne, ↓reduceIte] at hk0 ⊢
      omega
    · have hv1 : j.val ≠ p.val := fun h ↦ h2 (Fin.ext h)
      have hv2 : j.val ≠ p.val + 1 := fun h ↦ h1 (Fin.ext h)
      simp only [h1, h2, hv1, hv2, ↓reduceIte, add_zero]

theorem toNat_sub_simpleRoot {m n : ℕ} {k : GlWeight m} {p : Fin (m - 1)}
    (hk : IsNBounded n k) (hl : IsNBounded n (k - 1 • simpleRoot p)) :
    (fun j : Fin m ↦ ((k - 1 • simpleRoot p) j).toNat) =
      natWeightSub (fun j ↦ (k j).toNat) p := by
  funext j
  have hkp0 := (hl ⟨p.val, by omega⟩).left
  have hk0 := (hk j).left
  simp only [Pi.sub_apply, one_smul, simpleRoot] at hkp0 ⊢
  rw [natWeightSub_apply]
  by_cases h1 : j = ⟨p.val + 1, by omega⟩
  · have hne : ¬ (p.val + 1 = p.val) := by omega
    simp only [h1, hne, ↓reduceIte] at hk0 ⊢
    omega
  · by_cases h2 : j = ⟨p.val, by omega⟩
    · have hne : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; omega
      simp only [h2, hne, ↓reduceIte] at hkp0 ⊢
      omega
    · have hv1 : j.val ≠ p.val := fun h ↦ h2 (Fin.ext h)
      have hv2 : j.val ≠ p.val + 1 := fun h ↦ h1 (Fin.ext h)
      simp only [h1, h2, hv1, hv2, ↓reduceIte, sub_zero]

/-- Action of `phiTruncFunctor` on the raising generator `DotUqGl.eDiv p 1 k` matches
`repTensorLadderF` on `fundTensorObj`. -/
theorem phiTruncFunctor_map_eDiv_one {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m n : ℕ} (k : GlWeight m) (p : Fin (m - 1))
    (hk : IsNBounded n k) (hl : IsNBounded n (k + 1 • simpleRoot p)) :
    let hq' := hq.sub_inv_ne_zero
    let kn : Fin m → ℕ := fun j ↦ (k j).toNat
    (eqToIso (phiObj_of_isNBounded hq' hk)).inv ≫
      (phiTruncFunctor hq m n).map
        ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv p 1 k)) ≫
      (eqToIso (phiObj_of_isNBounded hq' hl)).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_add_simpleRoot hk hl))).hom =
      repTensorLadderF hq' n kn p := by
  intro hq' kn
  have hnat := toNat_add_simpleRoot hk hl
  have hsum : weightSum k = weightSum (k + 1 • simpleRoot p) := by
    rw [weightSum_add, one_smul, weightSum_simpleRoot, add_zero]
  have hpos : 1 ≤ kn ⟨p.val + 1, by omega⟩ := by
    have hkp1 := (hl ⟨p.val + 1, by omega⟩).left
    simp only [Pi.add_apply, one_smul, simpleRoot] at hkp1
    have hne : ¬ (p.val + 1 = p.val) := by omega
    simp only [hne, ↓reduceIte] at hkp1
    dsimp only [kn]; omega
  let K_deg := ∑ j : Fin m, kn j
  have hK' : (∑ j : Fin m, natWeightAdd kn p j) = K_deg := by
    rw [← hnat]
    exact Int.ofNat.inj
      ((natSum_of_isNBounded hl).trans (hsum.symm.trans (natSum_of_isNBounded hk).symm))
  apply FiniteHopfModuleCat.hom_ext
  apply LinearMap.ext; intro v
  let S := nBoundedSumFinset m n K_deg
  have hk_mem : k ∈ S := mem_nBoundedSumFinset_of_isNBounded hk
  have hl_mem : k + 1 • simpleRoot p ∈ S := by
    rw [mem_nBoundedSumFinset]; exact ⟨hl, hsum.symm.trans (natSum_of_isNBounded hk).symm⟩
  let eBridge := dotAlgRingEquivDotAlgOfFinset (K := K) (u := u) hq (IsNBounded n) S (K_deg : ℤ)
    (fun _ ↦ mem_nBoundedSumFinset)
  have hval := phiTruncMap_eq_of_isNBounded hq m n hk hl hsum
    ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv p 1 k)) v
  have hsing : DotAlgOfFinset.singleEntry ⟨k + 1 • simpleRoot p, hl_mem⟩ ⟨k, hk_mem⟩
      ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv p 1 k)) =
      DotAlgOfFinset.idemp ⟨k + 1 • simpleRoot p, hl_mem⟩ *
        DotAlgOfFinset.eDivElem p 1 * DotAlgOfFinset.idemp ⟨k, hk_mem⟩ := by
    rw [DotAlgOfFinset.idemp_mul_mul_idemp]
    congr 1; simp [DotAlgOfFinset.eDivElem]
  have hring : eBridge.symm (DotAlgOfFinset.idemp ⟨k + 1 • simpleRoot p, hl_mem⟩ *
      DotAlgOfFinset.eDivElem p 1 * DotAlgOfFinset.idemp ⟨k, hk_mem⟩) =
      DotAlgRing.idemp u ⟨k + 1 • simpleRoot p, hl_mem⟩ *
        DotAlgRing.genE u p * DotAlgRing.idemp u ⟨k, hk_mem⟩ := by
    apply eBridge.injective
    simp [eBridge, map_mul, dotAlgRingEquivDotAlgOfFinset_apply]
  have hstep : ((eqToIso (congrArg (fundTensorObj hq' n) hnat)).hom.hom.hom
      (((eqToIso (phiObj_of_isNBounded hq' hk)).inv ≫
        phiTruncMap hq m n ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv p 1 k)) ≫
        (eqToIso (phiObj_of_isNBounded hq' hl)).hom).hom.hom v)) =
      (repTensorLadderF hq' n kn p).hom.hom v := by
    rw [hval, hsing, hring]
    simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
      qExtNMDegDotAlgRep_idemp, qExtNMDegDotAlgRep_genE]
    have hk_eq : k = fun j : Fin m ↦ (kn j : ℤ) := by
      funext j; exact (Int.toNat_of_nonneg (hk j).left).symm
    have hl_eq : k + 1 • simpleRoot p = fun j : Fin m ↦ (natWeightAdd kn p j : ℤ) := by
      funext j; rw [← hnat]; exact (Int.toNat_of_nonneg (hl j).left).symm
    have hinner : qExtNMWeightProj (k + 1 • simpleRoot p)
        (qExtNMLadderE (u : K) p (qExtNMWeightProj k (fundTensorToQExtNM hq' kn rfl v))) =
        fundTensorToQExtNM hq' (natWeightAdd kn p) hK'
          ((repTensorLadderF hq' n kn p).hom.hom v) := by
      rw [hl_eq, hk_eq, ← fundTensorToQExtNM_comp_qExtNMToFundTensor hq' kn rfl,
        qExtNMToFundTensor_comp_fundTensorToQExtNM,
        ← fundTensorToQExtNM_repTensorLadderF hq' kn p rfl hK' hpos v,
        ← fundTensorToQExtNM_comp_qExtNMToFundTensor hq' (natWeightAdd kn p) hK',
        qExtNMToFundTensor_comp_fundTensorToQExtNM]
    rw [hinner]
    generalize (repTensorLadderF hq' n kn p).hom.hom v = w
    have hcast : ∀ (f1 f2 : Fin m → ℕ) (hf : f1 = f2) (x : QExtNMDeg K n m K_deg),
        (eqToIso (congrArg (fundTensorObj hq' n) hf)).hom.hom.hom (qExtNMToFundTensor hq' f1 x) =
          qExtNMToFundTensor hq' f2 x := by
      intro f1 f2 hf x; subst hf; rfl
    rw [hcast _ _ hnat, qExtNMToFundTensor_comp_fundTensorToQExtNM]
  -- Unfold `Category.comp` and `phiTruncFunctor.map` on `v` to match `hstep`
  change ((eqToIso (congrArg (fundTensorObj hq' n) hnat)).hom.hom.hom
    (((eqToIso (phiObj_of_isNBounded hq' hk)).inv ≫
      phiTruncMap hq m n ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv p 1 k)) ≫
      (eqToIso (phiObj_of_isNBounded hq' hl)).hom).hom.hom v)) = _
  exact hstep

/-- Action of `phiTruncFunctor` on the lowering generator `DotUqGl.fDiv p 1 k` matches
`repTensorLadderE` on `fundTensorObj`. -/
theorem phiTruncFunctor_map_fDiv_one {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m n : ℕ} (k : GlWeight m) (p : Fin (m - 1))
    (hk : IsNBounded n k) (hl : IsNBounded n (k - 1 • simpleRoot p)) :
    let hq' := hq.sub_inv_ne_zero
    let kn : Fin m → ℕ := fun j ↦ (k j).toNat
    (eqToIso (phiObj_of_isNBounded hq' hk)).inv ≫
      (phiTruncFunctor hq m n).map
        ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv p 1 k)) ≫
      (eqToIso (phiObj_of_isNBounded hq' hl)).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_sub_simpleRoot hk hl))).hom =
      repTensorLadderE hq' n kn p := by
  intro hq' kn
  have hnat := toNat_sub_simpleRoot hk hl
  have hsum : weightSum k = weightSum (k - 1 • simpleRoot p) := by
    rw [weightSum_sub, one_smul, weightSum_simpleRoot, sub_zero]
  have hpos : 1 ≤ kn ⟨p.val, by omega⟩ := by
    have hkp0 := (hl ⟨p.val, by omega⟩).left
    simp only [Pi.sub_apply, one_smul, simpleRoot, ↓reduceIte] at hkp0
    dsimp only [kn]; omega
  let K_deg := ∑ j : Fin m, kn j
  have hK' : (∑ j : Fin m, natWeightSub kn p j) = K_deg := by
    rw [← hnat]
    exact Int.ofNat.inj
      ((natSum_of_isNBounded hl).trans (hsum.symm.trans (natSum_of_isNBounded hk).symm))
  apply FiniteHopfModuleCat.hom_ext
  apply LinearMap.ext; intro v
  let S := nBoundedSumFinset m n K_deg
  have hk_mem : k ∈ S := mem_nBoundedSumFinset_of_isNBounded hk
  have hl_mem : k - 1 • simpleRoot p ∈ S := by
    rw [mem_nBoundedSumFinset]; exact ⟨hl, hsum.symm.trans (natSum_of_isNBounded hk).symm⟩
  let eBridge := dotAlgRingEquivDotAlgOfFinset (K := K) (u := u) hq (IsNBounded n) S (K_deg : ℤ)
    (fun _ ↦ mem_nBoundedSumFinset)
  have hval := phiTruncMap_eq_of_isNBounded hq m n hk hl hsum
    ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv p 1 k)) v
  have hsing : DotAlgOfFinset.singleEntry ⟨k - 1 • simpleRoot p, hl_mem⟩ ⟨k, hk_mem⟩
      ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv p 1 k)) =
      DotAlgOfFinset.idemp ⟨k - 1 • simpleRoot p, hl_mem⟩ *
        DotAlgOfFinset.fDivElem p 1 * DotAlgOfFinset.idemp ⟨k, hk_mem⟩ := by
    rw [DotAlgOfFinset.idemp_mul_mul_idemp]
    congr 1; simp [DotAlgOfFinset.fDivElem]
  have hring : eBridge.symm (DotAlgOfFinset.idemp ⟨k - 1 • simpleRoot p, hl_mem⟩ *
      DotAlgOfFinset.fDivElem p 1 * DotAlgOfFinset.idemp ⟨k, hk_mem⟩) =
      DotAlgRing.idemp u ⟨k - 1 • simpleRoot p, hl_mem⟩ *
        DotAlgRing.genF u p * DotAlgRing.idemp u ⟨k, hk_mem⟩ := by
    apply eBridge.injective
    simp [eBridge, map_mul, dotAlgRingEquivDotAlgOfFinset_apply]
  have hstep : ((eqToIso (congrArg (fundTensorObj hq' n) hnat)).hom.hom.hom
      (((eqToIso (phiObj_of_isNBounded hq' hk)).inv ≫
        phiTruncMap hq m n ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv p 1 k)) ≫
        (eqToIso (phiObj_of_isNBounded hq' hl)).hom).hom.hom v)) =
      (repTensorLadderE hq' n kn p).hom.hom v := by
    rw [hval, hsing, hring]
    simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
      qExtNMDegDotAlgRep_idemp, qExtNMDegDotAlgRep_genF]
    have hk_eq : k = fun j : Fin m ↦ (kn j : ℤ) := by
      funext j; exact (Int.toNat_of_nonneg (hk j).left).symm
    have hl_eq : k - 1 • simpleRoot p = fun j : Fin m ↦ (natWeightSub kn p j : ℤ) := by
      funext j; rw [← hnat]; exact (Int.toNat_of_nonneg (hl j).left).symm
    have hinner : qExtNMWeightProj (k - 1 • simpleRoot p)
        (qExtNMLadderF (u : K) p (qExtNMWeightProj k (fundTensorToQExtNM hq' kn rfl v))) =
        fundTensorToQExtNM hq' (natWeightSub kn p) hK'
          ((repTensorLadderE hq' n kn p).hom.hom v) := by
      rw [hl_eq, hk_eq, ← fundTensorToQExtNM_comp_qExtNMToFundTensor hq' kn rfl,
        qExtNMToFundTensor_comp_fundTensorToQExtNM,
        ← fundTensorToQExtNM_repTensorLadderE hq' kn p rfl hK' hpos v,
        ← fundTensorToQExtNM_comp_qExtNMToFundTensor hq' (natWeightSub kn p) hK',
        qExtNMToFundTensor_comp_fundTensorToQExtNM]
    rw [hinner]
    generalize (repTensorLadderE hq' n kn p).hom.hom v = w
    have hcast : ∀ (f1 f2 : Fin m → ℕ) (hf : f1 = f2) (x : QExtNMDeg K n m K_deg),
        (eqToIso (congrArg (fundTensorObj hq' n) hf)).hom.hom.hom (qExtNMToFundTensor hq' f1 x) =
          qExtNMToFundTensor hq' f2 x := by
      intro f1 f2 hf x; subst hf; rfl
    rw [hcast _ _ hnat, qExtNMToFundTensor_comp_fundTensorToQExtNM]
  -- Unfold `Category.comp` and `phiTruncFunctor.map` on `v` to match `hstep`
  change ((eqToIso (congrArg (fundTensorObj hq' n) hnat)).hom.hom.hom
    (((eqToIso (phiObj_of_isNBounded hq' hk)).inv ≫
      phiTruncMap hq m n ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv p 1 k)) ≫
      (eqToIso (phiObj_of_isNBounded hq' hl)).hom).hom.hom v)) = _
  exact hstep

end PhiFunctor

end Papers.arxiv_1210_6437
