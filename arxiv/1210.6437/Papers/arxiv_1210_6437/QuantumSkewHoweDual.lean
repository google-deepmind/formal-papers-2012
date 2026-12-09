/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweAction

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring
import PaperLib.RepresentationTheory.ClassicalGroups.PieriCauchy.CauchyHowe
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Differential

/-!
# Transpose Grading, Commuting Dual Action, and Cauchy–Howe Dimension Identity

Prepares the dual `DotAlgRing` action and dimension count for Theorem 4.2.2(2)–(3) (`th:qSkewHowe`)
of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`):

1. **Transpose grading and dual action**: proves `bzTransposeEquiv` preserves `BZExtAlgDeg`,
   defines `qExtNMDegTransposeEquiv` and `qExtNMDegDualDotAlgRep`, and proves full commutativity
   `qExtNMDegDotAlgRep_comm_dual` between the `gl_m` and `gl_n` `DotAlgRing` actions.
2. **Wedderburn isomorphism and Cauchy–Howe dimension identity**: defines
   `dotAlgRingNBoundedEquivPiEnd`, `transposeWeightEquiv`, proves `finrank_dotAlgIrred_pos`,
   and proves `sum_finrank_dotAlgIrred_mul_transpose`.
-/

public noncomputable section

open scoped BigOperators
open Finset TauCeti PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. Transpose Grading and Commuting Dual `DotAlgRing` Action -/

section TransposeGrading

variable {K : Type u} [Field K]

private def qExtNMCardSpan (K : Type u) [Field K] (n m d : ℕ) : Submodule K (QExtNM K n m) :=
  Submodule.span K {v : QExtNM K n m | ∃ S : Fin m → Finset (Fin n),
    (∑ j : Fin m, (S j).card) = d ∧ v = zTuple S}

private lemma sum_card_update {n m : ℕ} (S : Fin m → Finset (Fin n)) (c : Fin m)
    (T : Finset (Fin n)) :
    (∑ j : Fin m, (Function.update S c T j).card) + (S c).card =
      (∑ j : Fin m, (S j).card) + T.card := by
  have hc : c ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ c
  rw [← Finset.add_sum_erase _ _ hc, ← Finset.add_sum_erase _ _ hc]
  have hrest :
      (∑ j ∈ Finset.univ.erase c, (Function.update S c T j).card) =
        ∑ j ∈ Finset.univ.erase c, (S j).card := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).left]
  rw [hrest, Function.update_self]
  omega

private lemma leftMulStep_mem_qExtNMCardSpan (q : K) {n m : ℕ} (j : Fin m) :
    ∀ (d : ℕ) (p : ℕ) (hp : p ≤ j.val) (_hd : j.val - p = d) (i : Fin n)
      (S : Fin m → Finset (Fin n)),
      leftMulStep q j p hp i S ∈ qExtNMCardSpan K n m ((∑ c : Fin m, (S c).card) + 1)
  | 0, p, hp, hd, i, S => by
    have hpj : p = j.val := by omega
    subst hpj
    rw [leftMulStep_eq_self, leftInsertCol_eq]
    by_cases hi : i ∈ S j
    · simp [hi]
    · simp only [hi, ↓reduceIte, Finsupp.sum_single_index, zero_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨Function.update S j (insert i (S j)), ?_, rfl⟩
      have hupd := sum_card_update S j (insert i (S j))
      rw [Finset.card_insert_of_notMem hi] at hupd
      omega
  | d + 1, p, hp, hd, i, S => by
    have hlt : p < j.val := by omega
    rw [leftMulStep_of_lt q j p hlt]
    refine Submodule.sum_mem _ fun tl htl ↦ Submodule.smul_mem _ _ ?_
    have hcard_tl : tl.fst.card = (S ⟨p, lt_trans hlt j.isLt⟩).card := by
      rw [Finsupp.mem_support_iff, crossCol_eq] at htl
      have hne : (Finsupp.single (S ⟨p, lt_trans hlt j.isLt⟩, i)
            ((-1 : K) ^ (S ⟨p, lt_trans hlt j.isLt⟩).card *
              if i ∈ S ⟨p, lt_trans hlt j.isLt⟩ then q⁻¹ else 1) +
          if i ∈ S ⟨p, lt_trans hlt j.isLt⟩ then 0
          else ∑ l ∈ (S ⟨p, lt_trans hlt j.isLt⟩).filter (i < ·),
            Finsupp.single (insert i ((S ⟨p, lt_trans hlt j.isLt⟩).erase l), l)
              ((-1 : K) ^ ((S ⟨p, lt_trans hlt j.isLt⟩).card - 1) * (q - q⁻¹) *
                (-q) ^ ((S ⟨p, lt_trans hlt j.isLt⟩).filter fun s ↦ i < s ∧ s < l).card)) tl ≠ 0 :=
        htl
      by_cases h1 : tl = (S ⟨p, lt_trans hlt j.isLt⟩, i)
      · rw [h1]
      · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h1, zero_add] at hne
        split_ifs at hne with hi
        · exact absurd Finsupp.zero_apply hne
        · have hsum_app : ∀ (s : Finset (Fin n))
              (g : Fin n → (Finset (Fin n) × Fin n) →₀ K),
              (∑ l ∈ s, g l) tl = ∑ l ∈ s, g l tl := fun s g ↦ by
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih => simp
          rw [hsum_app] at hne
          obtain ⟨l, hl, hlnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          have htl_eq : tl = (insert i ((S ⟨p, lt_trans hlt j.isLt⟩).erase l), l) := by
            by_contra hne'
            exact hlnz (Finsupp.single_eq_of_ne hne')
          rw [htl_eq]
          have hlS : l ∈ S ⟨p, lt_trans hlt j.isLt⟩ := (Finset.mem_filter.mp hl).left
          have hi_not : i ∉ (S ⟨p, lt_trans hlt j.isLt⟩).erase l := fun h ↦
            hi (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hi_not, Finset.card_erase_of_mem hlS]
          have hpos : 1 ≤ (S ⟨p, lt_trans hlt j.isLt⟩).card := Finset.card_pos.mpr ⟨l, hlS⟩
          omega
    have hsum_eq :
        (∑ c : Fin m, (Function.update S ⟨p, lt_trans hlt j.isLt⟩ tl.fst c).card) =
          ∑ c : Fin m, (S c).card := by
      have hupd := sum_card_update S ⟨p, lt_trans hlt j.isLt⟩ tl.fst
      omega
    rw [← hsum_eq]
    exact leftMulStep_mem_qExtNMCardSpan q j d (p + 1) hlt (by omega) tl.snd _

/-- Left multiplication by a generator `bzGen q i j` shifts `BZExtAlgDeg` by `+1`. -/
theorem bzGen_mul_mem_bzExtAlgDeg (q : K) (hq0 : q ≠ 0) {n m K_deg : ℕ}
    (i : Fin n) (j : Fin m) {x : BZExtAlg K q n m} (hx : x ∈ BZExtAlgDeg q n m K_deg) :
    bzGen q i j * x ∈ BZExtAlgDeg q n m (K_deg + 1) := by
  rw [bzExtAlgDeg_eq] at hx
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha) hx
  rintro _ ⟨S, rfl⟩
  have hmem : bzExtAlgEquiv q hq0 n m (bzGen q i j * bzTuple q S.val) ∈
      qExtNMCardSpan K n m (K_deg + 1) := by
    rw [bzExtAlgEquiv_mul_bzGen, bzExtAlgEquiv_bzTuple, zTuple_eq, leftMulStepLin_single,
      one_smul]
    have hstep := leftMulStep_mem_qExtNMCardSpan q j j.val 0 (Nat.zero_le _) (by omega) i S.val
    rwa [S.property] at hstep
  have himg : ∀ v ∈ qExtNMCardSpan K n m (K_deg + 1),
      (bzExtAlgEquiv q hq0 n m).symm v ∈ BZExtAlgDeg q n m (K_deg + 1) := by
    intro v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hv
    rintro _ ⟨T, hT, rfl⟩
    rw [bzExtAlgEquiv_symm_zTuple]
    exact bzTuple_mem_bzExtAlgDeg q n m (K_deg + 1) ⟨T, hT⟩
  have hres := himg _ hmem
  simpa using hres

private lemma bzListProd_mem_bzExtAlgDeg (q : K) (hq0 : q ≠ 0) {n m : ℕ} :
    ∀ (L : List (Fin n × Fin m)),
      (L.map fun p ↦ bzGen (K := K) q p.fst p.snd).prod ∈ BZExtAlgDeg q n m L.length
  | [] => by
    simp only [List.map_nil, List.prod_nil, List.length_nil]
    have h1 : (1 : BZExtAlg K q n m) = bzTuple q (fun _ : Fin m ↦ (∅ : Finset (Fin n))) := by
      simp [bzTuple_empty]
    rw [h1]
    exact bzTuple_mem_bzExtAlgDeg q n m 0 ⟨fun _ ↦ ∅, by simp⟩
  | p :: L => by
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    exact bzGen_mul_mem_bzExtAlgDeg q hq0 p.fst p.snd (bzListProd_mem_bzExtAlgDeg q hq0 L)

/-- The transpose isomorphism `bzTransposeEquiv` preserves the degree grading `BZExtAlgDeg`. -/
theorem bzTransposeEquiv_mem_bzExtAlgDeg (q : K) (hq0 : q ≠ 0) {n m K_deg : ℕ}
    {x : BZExtAlg K q n m} (hx : x ∈ BZExtAlgDeg q n m K_deg) :
    bzTransposeEquiv q n m x ∈ BZExtAlgDeg q m n K_deg := by
  rw [bzExtAlgDeg_eq] at hx
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hx
  rintro _ ⟨S, rfl⟩
  let colList : Fin m → List (Fin m × Fin n) :=
    fun j ↦ ((S.val j).sort (· ≥ ·)).map fun i ↦ (j, i)
  let L : List (Fin m × Fin n) := ((List.finRange m).map colList).flatten
  have hlen : L.length = K_deg := by
    rw [← S.property]
    dsimp only [L, colList]
    rw [List.length_flatten, List.map_map]
    have h1 : (List.finRange m).map (List.length ∘ fun j ↦ ((S.val j).sort (· ≥ ·)).map
        fun i ↦ (j, i)) = (List.finRange m).map fun j ↦ (S.val j).card := by
      refine List.map_congr_left fun j _ ↦ ?_
      simp [Finset.length_sort]
    rw [h1, ← List.ofFn_eq_map, List.sum_ofFn]
  have hprod : bzTransposeEquiv q n m (bzTuple q S.val) =
      (L.map fun p ↦ bzGen (K := K) q p.fst p.snd).prod := by
    rw [bzTuple_eq, map_list_prod]
    dsimp only [L]
    rw [List.map_flatten, List.prod_flatten, List.map_map, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply, bzCol_eq, map_list_prod, colList, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp [bzTransposeEquiv_bzGen]
  rw [hprod, ← hlen]
  exact bzListProd_mem_bzExtAlgDeg q hq0 L

/-- Degree-preserving transpose equivalence `BZExtAlgDeg q n m K_deg ≃ₗ[K] BZExtAlgDeg q m n K_deg`.
-/
def bzTransposeDegEquiv (q : K) (hq0 : q ≠ 0) (n m K_deg : ℕ) :
    BZExtAlgDeg (K := K) q n m K_deg ≃ₗ[K] BZExtAlgDeg (K := K) q m n K_deg :=
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ ⟨bzTransposeEquiv q n m x.val,
        bzTransposeEquiv_mem_bzExtAlgDeg q hq0 x.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.val) }
    { toFun := fun y ↦ ⟨bzTransposeEquiv q m n y.val,
        bzTransposeEquiv_mem_bzExtAlgDeg q hq0 y.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.val) }
    (by
      ext y
      dsimp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← bzTransposeEquiv_symm (K := K) q n m, AlgEquiv.apply_symm_apply])
    (by
      ext x
      dsimp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← bzTransposeEquiv_symm (K := K) q m n, AlgEquiv.apply_symm_apply])

@[simp] theorem bzTransposeDegEquiv_coe (q : K) (hq0 : q ≠ 0) (n m K_deg : ℕ)
    (x : BZExtAlgDeg (K := K) q n m K_deg) :
    (bzTransposeDegEquiv q hq0 n m K_deg x).val = bzTransposeEquiv q n m x.val := by rfl

@[simp] theorem bzTransposeDegEquiv_symm_coe (q : K) (hq0 : q ≠ 0) (n m K_deg : ℕ)
    (y : BZExtAlgDeg (K := K) q m n K_deg) :
    ((bzTransposeDegEquiv q hq0 n m K_deg).symm y).val = bzTransposeEquiv q m n y.val := by rfl

/-- Degree-preserving transpose equivalence on the concrete model `QExtNMDeg`. -/
def qExtNMDegTransposeEquiv (q : K) (hq0 : q ≠ 0) (n m K_deg : ℕ) :
    QExtNMDeg K n m K_deg ≃ₗ[K] QExtNMDeg K m n K_deg :=
  ((bzExtAlgDegEquiv q hq0 n m K_deg).symm.trans (bzTransposeDegEquiv q hq0 n m K_deg)).trans
    (bzExtAlgDegEquiv q hq0 m n K_deg)

theorem qExtNMDegTransposeEquiv_apply (q : K) (hq0 : q ≠ 0) (n m K_deg : ℕ)
    (v : QExtNMDeg K n m K_deg) :
    qExtNMDegTransposeEquiv q hq0 n m K_deg v =
      bzExtAlgDegEquiv q hq0 m n K_deg
        (bzTransposeDegEquiv q hq0 n m K_deg
          ((bzExtAlgDegEquiv q hq0 n m K_deg).symm v)) := by rfl

/-- Dual `DotAlgRing K u (nBoundedSumFinset n m K_deg)`-representation on `QExtNMDeg K n m K_deg`,
obtained by conjugating `qExtNMDegDotAlgRep` across `qExtNMDegTransposeEquiv`. -/
def qExtNMDegDualDotAlgRep {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) (n m K_deg : ℕ) :
    DotAlgRing K u (nBoundedSumFinset n m K_deg) →ₐ[K]
      Module.End K (QExtNMDeg K n m K_deg) :=
  let eT := qExtNMDegTransposeEquiv (K := K) (u : K) u.ne_zero n m K_deg
  { toFun := fun b ↦
      eT.symm.toLinearMap ∘ₗ qExtNMDegDotAlgRep hq m n K_deg b ∘ₗ eT.toLinearMap
    map_one' := by ext v; simp [Module.End.one_eq_id]
    map_mul' := fun b₁ b₂ ↦ by ext v; simp [Module.End.mul_eq_comp]
    map_zero' := by ext v; simp
    map_add' := fun b₁ b₂ ↦ by ext v; simp
    commutes' := fun c ↦ by
      ext v; simp [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id] }

theorem qExtNMDegDualDotAlgRep_apply {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (b : DotAlgRing K u (nBoundedSumFinset n m K_deg))
    (v : QExtNMDeg K n m K_deg) :
    let eT := qExtNMDegTransposeEquiv (K := K) (u : K) u.ne_zero n m K_deg
    qExtNMDegDualDotAlgRep hq n m K_deg b v =
      eT.symm (qExtNMDegDotAlgRep hq m n K_deg b (eT v)) := by rfl

theorem bzExtAlgDegEquiv_bzDualE {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (i : Fin (n - 1)) (v : QExtNMDeg K n m K_deg) :
    bzDualE (u : K) u.ne_zero i
        ((bzExtAlgDegEquiv (u : K) u.ne_zero n m K_deg).symm v).val =
      ((bzExtAlgDegEquiv (u : K) u.ne_zero n m K_deg).symm
        (qExtNMDegDualDotAlgRep hq n m K_deg (DotAlgRing.genE u i) v)).val := by
  have hq0 : (u : K) ≠ 0 := u.ne_zero
  simp only [qExtNMDegDualDotAlgRep_apply, qExtNMDegDotAlgRep_genE, qExtNMDegTransposeEquiv,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_apply, bzTransposeDegEquiv_symm_coe]
  rw [← bzExtAlgDegEquiv_bzActE (u : K) hq0 i]
  simp only [LinearEquiv.symm_apply_apply, bzTransposeDegEquiv_coe]
  rw [bzDualE_eq, bzTransposeEquiv_symm]

theorem bzExtAlgDegEquiv_bzDualF {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (i : Fin (n - 1)) (v : QExtNMDeg K n m K_deg) :
    bzDualF (u : K) u.ne_zero i
        ((bzExtAlgDegEquiv (u : K) u.ne_zero n m K_deg).symm v).val =
      ((bzExtAlgDegEquiv (u : K) u.ne_zero n m K_deg).symm
        (qExtNMDegDualDotAlgRep hq n m K_deg (DotAlgRing.genF u i) v)).val := by
  have hq0 : (u : K) ≠ 0 := u.ne_zero
  simp only [qExtNMDegDualDotAlgRep_apply, qExtNMDegDotAlgRep_genF, qExtNMDegTransposeEquiv,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_apply, bzTransposeDegEquiv_symm_coe]
  rw [← bzExtAlgDegEquiv_bzActF (u : K) hq0 i]
  simp only [LinearEquiv.symm_apply_apply, bzTransposeDegEquiv_coe]
  rw [bzDualF_eq, bzTransposeEquiv_symm]

/-- Dual column-scaling automorphism `L_a^{\mathfrak{gl}_n}` on `BZExtAlg K q n m`. -/
def bzDualL (q : K) (hq0 : q ≠ 0) {n m : ℕ} (a : Fin n) :
    BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q n m :=
  ((bzTransposeEquiv q n m).trans (bzActL q hq0 a)).trans (bzTransposeEquiv q n m).symm

theorem bzDualL_eq (q : K) (hq0 : q ≠ 0) {n m : ℕ} (a : Fin n) (x : BZExtAlg K q n m) :
    bzDualL q hq0 a x =
      (bzTransposeEquiv q n m).symm (bzActL q hq0 a (bzTransposeEquiv q n m x)) := by rfl

@[simp] theorem bzDualL_bzGen (q : K) (hq0 : q ≠ 0) {n m : ℕ} (a : Fin n)
    (i : Fin n) (j : Fin m) :
    bzDualL q hq0 a (bzGen q i j) = (if i = a then q else 1) • bzGen q i j := by
  simp only [bzDualL_eq, bzTransposeEquiv_bzGen, bzActL_bzGen, map_smul,
    bzTransposeEquiv_symm_bzGen]

theorem bzActL_bzCol (q : K) (hq0 : q ≠ 0) {n m : ℕ} (c : Fin m)
    (S : Finset (Fin n)) (j : Fin m) :
    bzActL q hq0 c (bzCol q S j) = (if j = c then q ^ S.card else 1) • bzCol q S j := by
  rw [bzCol_eq, map_list_prod]
  have hlen : (S.sort (· ≥ ·)).length = S.card := Finset.length_sort _
  rw [← hlen]
  induction (S.sort (· ≥ ·)) with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, bzActL_bzGen, smul_mul_assoc, ih,
      mul_smul_comm, smul_smul]
    congr 1
    split_ifs <;> ring

theorem bzActL_bzTuple (q : K) (hq0 : q ≠ 0) {n m : ℕ} (c : Fin m)
    (S : Fin m → Finset (Fin n)) :
    bzActL q hq0 c (bzTuple q S) = (q ^ (S c).card) • bzTuple q S := by
  rw [bzTuple_eq, map_list_prod, List.map_map]
  dsimp only [Function.comp_def]
  have h1 : ((List.finRange m).map fun j ↦ bzActL q hq0 c (bzCol q (S j) j)) =
      (List.finRange m).map fun j ↦ (if j = c then q ^ (S j).card else 1) • bzCol q (S j) j :=
    List.map_congr_left fun j _ ↦ bzActL_bzCol q hq0 c (S j) j
  rw [h1]
  have hprod : ∀ (L : List (Fin m)), L.Nodup →
      (L.map fun j ↦ (if j = c then q ^ (S j).card else 1) • bzCol q (S j) j).prod =
        (if c ∈ L then q ^ (S c).card else 1) • (L.map fun j ↦ bzCol q (S j) j).prod := by
    intro L hnod
    induction L with
    | nil => simp
    | cons a as ih =>
      rcases List.nodup_cons.mp hnod with ⟨ha, hnod'⟩
      simp only [List.map_cons, List.prod_cons, ih hnod', smul_mul_assoc, mul_smul_comm, smul_smul,
        List.mem_cons]
      congr 1
      by_cases hac : a = c
      · subst hac; simp [ha]
      · have hca : c ≠ a := Ne.symm hac
        simp [hac, hca]
  have hres := hprod (List.finRange m) (List.nodup_finRange m)
  simp only [List.mem_finRange, ↓reduceIte] at hres
  exact hres

theorem bzActL_comm_dualL (q : K) (hq0 : q ≠ 0) {n m : ℕ} (c : Fin m) (a : Fin n)
    (x : BZExtAlg K q n m) :
    bzActL q hq0 c (bzDualL q hq0 a x) = bzDualL q hq0 a (bzActL q hq0 c x) := by
  have h : (bzActL q hq0 c).toAlgHom.comp (bzDualL q hq0 a).toAlgHom =
      (bzDualL q hq0 a).toAlgHom.comp (bzActL q hq0 c).toAlgHom := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨i, j⟩
    simp only [AlgHom.comp_apply, Function.comp_apply, AlgEquiv.coe_toAlgHom, ← bzGen_eq,
      bzActL_bzGen, bzDualL_bzGen, map_smul, smul_smul, mul_comm]
  exact AlgHom.congr_fun h x

theorem bzActL_comm_dualK (q : K) (hq0 : q ≠ 0) {n m : ℕ} (c : Fin m) (i : Fin (n - 1))
    (x : BZExtAlg K q n m) :
    bzActL q hq0 c (bzDualK q hq0 i x) = bzDualK q hq0 i (bzActL q hq0 c x) := by
  have h : (bzActL q hq0 c).toAlgHom.comp (bzDualK q hq0 i).toAlgHom =
      (bzDualK q hq0 i).toAlgHom.comp (bzActL q hq0 c).toAlgHom := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨a, b⟩
    simp only [AlgHom.comp_apply, Function.comp_apply, AlgEquiv.coe_toAlgHom, ← bzGen_eq,
      bzActL_bzGen, bzDualK_bzGen, map_smul, smul_smul, mul_comm]
  exact AlgHom.congr_fun h x

theorem bzActL_comm_dualKInv (q : K) (hq0 : q ≠ 0) {n m : ℕ} (c : Fin m) (i : Fin (n - 1))
    (x : BZExtAlg K q n m) :
    bzActL q hq0 c (bzDualKInv q hq0 i x) = bzDualKInv q hq0 i (bzActL q hq0 c x) := by
  have h : (bzActL q hq0 c).toAlgHom.comp (bzDualKInv q hq0 i).toAlgHom =
      (bzDualKInv q hq0 i).toAlgHom.comp (bzActL q hq0 c).toAlgHom := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨a, b⟩
    simp only [AlgHom.comp_apply, Function.comp_apply, AlgEquiv.coe_toAlgHom, ← bzGen_eq,
      bzActL_bzGen, bzDualKInv_bzGen, map_smul, smul_smul, mul_comm]
  exact AlgHom.congr_fun h x

theorem bzActL_comm_dualE (q : K) (hq0 : q ≠ 0) {n m : ℕ} (c : Fin m) (i : Fin (n - 1)) :
    (bzActL q hq0 c).toLinearMap ∘ₗ bzDualE q hq0 i =
      bzDualE q hq0 i ∘ₗ (bzActL q hq0 c).toLinearMap := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _
    (bzActL q hq0 c).toAlgHom
    ((bzActL q hq0 c).toAlgHom.comp (bzDualK q hq0 i).toAlgHom)
    (fun x y ↦ ?_) (by simp) (fun a b ↦ ?_)
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul, bzDualE_mul, map_add,
      bzActL_comm_dualK q hq0 c i y]
    noncomm_ring
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      bzDualE_bzGen, bzActL_bzGen, map_smul]
    by_cases ha : a = ⟨i.val + 1, by omega⟩
    · by_cases hb : b = c <;> simp [ha, hb]
    · simp [ha]

theorem bzActL_comm_dualF (q : K) (hq0 : q ≠ 0) {n m : ℕ} (c : Fin m) (i : Fin (n - 1)) :
    (bzActL q hq0 c).toLinearMap ∘ₗ bzDualF q hq0 i =
      bzDualF q hq0 i ∘ₗ (bzActL q hq0 c).toLinearMap := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _
    ((bzActL q hq0 c).toAlgHom.comp (bzDualKInv q hq0 i).toAlgHom)
    (bzActL q hq0 c).toAlgHom
    (fun x y ↦ ?_) (by simp) (fun a b ↦ ?_)
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul, bzDualF_mul, map_add,
      bzActL_comm_dualKInv q hq0 c i x]
    noncomm_ring
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      bzDualF_bzGen, bzActL_bzGen, map_smul]
    by_cases ha : a = ⟨i.val, by omega⟩
    · by_cases hb : b = c <;> simp [ha, hb]
    · simp [ha]

theorem bzActL_mem_bzExtAlgDeg (q : K) (hq0 : q ≠ 0) {n m K_deg : ℕ} (c : Fin m)
    {x : BZExtAlg K q n m} (hx : x ∈ BZExtAlgDeg q n m K_deg) :
    bzActL q hq0 c x ∈ BZExtAlgDeg q n m K_deg := by
  rw [bzExtAlgDeg_eq] at hx
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hx
  rintro _ ⟨S, rfl⟩
  rw [bzActL_bzTuple]
  exact Submodule.smul_mem _ _ (bzTuple_mem_bzExtAlgDeg q n m K_deg S)

/-- If `q ^ a = q ^ b → a = b`, any linear endomorphism `T` of `QExtNMDeg K n m K_deg` whose lift
to `BZExtAlg` commutes with every `bzActL q hq0 c` commutes with every `qExtNMWeightProj ν`. -/
theorem comm_qExtNMWeightProj_of_comm_bzActL (q : K) (hq0 : q ≠ 0)
    (hq_inj : ∀ a b : ℕ, q ^ a = q ^ b → a = b) {n m K_deg : ℕ}
    (T : Module.End K (QExtNMDeg K n m K_deg))
    (hcomm : ∀ (c : Fin m) (v : QExtNMDeg K n m K_deg),
      bzActL q hq0 c ((bzExtAlgDegEquiv q hq0 n m K_deg).symm (T v)).val =
        ((bzExtAlgDegEquiv q hq0 n m K_deg).symm (T
          (bzExtAlgDegEquiv q hq0 n m K_deg
            ⟨bzActL q hq0 c ((bzExtAlgDegEquiv q hq0 n m K_deg).symm v).val,
              bzActL_mem_bzExtAlgDeg q hq0 c
                ((bzExtAlgDegEquiv q hq0 n m K_deg).symm v).property⟩))).val)
    (ν : GlWeight m) :
    T ∘ₗ qExtNMWeightProj ν = qExtNMWeightProj ν ∘ₗ T := by
  let e := bzExtAlgDegEquiv (K := K) q hq0 n m K_deg
  have hL_eval : ∀ (c : Fin m) (w : QExtNMDeg K n m K_deg)
      (S' : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}),
      (e ⟨bzActL q hq0 c (e.symm w).val, bzActL_mem_bzExtAlgDeg q hq0 c (e.symm w).property⟩) S' =
        q ^ (S'.val c).card * w S' := by
    intro c w S'
    induction w using Finsupp.induction_linear with
    | zero =>
      have hz : (⟨bzActL q hq0 c (e.symm 0).val,
          bzActL_mem_bzExtAlgDeg q hq0 c (e.symm 0).property⟩ :
          BZExtAlgDeg (K := K) q n m K_deg) = 0 :=
        Subtype.ext (by simp)
      rw [hz, map_zero, Finsupp.zero_apply, mul_zero]
    | add a b ha hb =>
      have hadd : (⟨bzActL q hq0 c (e.symm (a + b)).val,
          bzActL_mem_bzExtAlgDeg q hq0 c (e.symm (a + b)).property⟩ :
          BZExtAlgDeg (K := K) q n m K_deg) =
          ⟨bzActL q hq0 c (e.symm a).val, bzActL_mem_bzExtAlgDeg q hq0 c (e.symm a).property⟩ +
          ⟨bzActL q hq0 c (e.symm b).val, bzActL_mem_bzExtAlgDeg q hq0 c (e.symm b).property⟩ := by
        apply Subtype.ext; simp [map_add]
      rw [hadd, map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb, mul_add]
    | single U r =>
      have h1 : (e.symm (Finsupp.single U r)).val = r • bzTuple q U.val := by
        have hsr : Finsupp.single U r = r • Finsupp.single U (1 : K) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsr, map_smul, Submodule.coe_smul_of_tower, bzExtAlgDegEquiv_symm_single]
      have h2 : (⟨bzActL q hq0 c (e.symm (Finsupp.single U r)).val,
          bzActL_mem_bzExtAlgDeg q hq0 c (e.symm (Finsupp.single U r)).property⟩ :
          BZExtAlgDeg (K := K) q n m K_deg) =
          (r * q ^ (U.val c).card) • ⟨bzTuple q U.val, bzTuple_mem_bzExtAlgDeg q n m K_deg U⟩ := by
        apply Subtype.ext
        dsimp only [Submodule.coe_smul_of_tower]
        rw [h1, map_smul, bzActL_bzTuple, smul_smul]
      rw [h2, map_smul, bzExtAlgDegEquiv_bzTuple]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      by_cases hUS : U = S'
      · subst hUS; simp [mul_comm]
      · simp [Finsupp.single_eq_of_ne (Ne.symm hUS)]
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, qExtNMWeightProj_single]
  have hsupp : ∀ S' ∈ (T (Finsupp.single S 1)).support,
      (fun j : Fin m ↦ ((S'.val j).card : ℤ)) = (fun j : Fin m ↦ ((S.val j).card : ℤ)) := by
    intro S' hS'
    funext c
    have hcoeff : (T (Finsupp.single S 1)) S' ≠ 0 := Finsupp.mem_support_iff.mp hS'
    have hL_single : e ⟨bzActL q hq0 c (e.symm (Finsupp.single S 1)).val,
        bzActL_mem_bzExtAlgDeg q hq0 c (e.symm (Finsupp.single S 1)).property⟩ =
        q ^ (S.val c).card • Finsupp.single S 1 := by
      ext U
      rw [hL_eval c (Finsupp.single S 1) U, Finsupp.smul_apply, smul_eq_mul]
      by_cases hSU : S = U
      · subst hSU; simp
      · simp [Finsupp.single_eq_of_ne (Ne.symm hSU)]
    have hEq1 : (e ⟨bzActL q hq0 c (e.symm (T (Finsupp.single S 1))).val,
        bzActL_mem_bzExtAlgDeg q hq0 c (e.symm (T (Finsupp.single S 1))).property⟩) S' =
        q ^ (S.val c).card * (T (Finsupp.single S 1)) S' := by
      have hsub : (⟨bzActL q hq0 c (e.symm (T (Finsupp.single S 1))).val,
          bzActL_mem_bzExtAlgDeg q hq0 c (e.symm (T (Finsupp.single S 1))).property⟩ :
          BZExtAlgDeg (K := K) q n m K_deg) =
          e.symm (T (q ^ (S.val c).card • Finsupp.single S 1)) := by
        apply Subtype.ext
        have hstep := hcomm c (Finsupp.single S 1)
        rwa [hL_single] at hstep
      rw [hsub, LinearEquiv.apply_symm_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hL_eval c (T (Finsupp.single S 1)) S'] at hEq1
    have hqpow : q ^ (S'.val c).card = q ^ (S.val c).card := mul_right_cancel₀ hcoeff hEq1
    exact congrArg Nat.cast (hq_inj _ _ hqpow)
  have hproj_T : qExtNMWeightProj ν (T (Finsupp.single S 1)) =
      if (fun j : Fin m ↦ ((S.val j).card : ℤ)) = ν then T (Finsupp.single S 1) else 0 := by
    have hdecomp : T (Finsupp.single S 1) =
        ∑ S' ∈ (T (Finsupp.single S 1)).support,
          (T (Finsupp.single S 1) S') • Finsupp.single S' 1 := by
      conv_lhs => rw [← Finsupp.sum_single (T (Finsupp.single S 1))]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun S' _ ↦ ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    split_ifs with hν
    · conv_rhs => rw [hdecomp]
      refine Finset.sum_congr rfl fun S' hS' ↦ ?_
      rw [map_smul, qExtNMWeightProj_single, hsupp S' hS', hν]
      simp
    · refine Finset.sum_eq_zero fun S' hS' ↦ ?_
      rw [map_smul, qExtNMWeightProj_single, hsupp S' hS']
      simp [hν]
  rw [hproj_T]
  split_ifs <;> simp

/-- Any transcendental element `u : Kˣ` satisfies `u ^ a = u ^ b → a = b`. -/
theorem pow_injective_of_transcendental {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) :
    ∀ a b : ℕ, (u : K) ^ a = (u : K) ^ b → a = b :=
  fun _ _ h ↦ (isGenericQuantumParameter_of_transcendental hq).pow_injective h

/-- The `DotAlgRing` actions `qExtNMDegDotAlgRep` (`gl_m`) and `qExtNMDegDualDotAlgRep` (`gl_n`)
on `QExtNMDeg K n m K_deg` commute pairwise. -/
theorem qExtNMDegDotAlgRep_comm_dual {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (n m K_deg : ℕ)
    (a : DotAlgRing K u (nBoundedSumFinset m n K_deg))
    (b : DotAlgRing K u (nBoundedSumFinset n m K_deg)) :
    qExtNMDegDotAlgRep (HeckeAlgebra.sub_inv_ne_zero_of_transcendental hq) n m K_deg a *
        qExtNMDegDualDotAlgRep (HeckeAlgebra.sub_inv_ne_zero_of_transcendental hq) n m K_deg b =
      qExtNMDegDualDotAlgRep (HeckeAlgebra.sub_inv_ne_zero_of_transcendental hq) n m K_deg b *
        qExtNMDegDotAlgRep (HeckeAlgebra.sub_inv_ne_zero_of_transcendental hq) n m K_deg a := by
  have hq' := HeckeAlgebra.sub_inv_ne_zero_of_transcendental hq
  have hq0 : (u : K) ≠ 0 := u.ne_zero
  have hq_inj := pow_injective_of_transcendental hq
  let ρA := qExtNMDegDotAlgRep hq' n m K_deg
  let ρB := qExtNMDegDualDotAlgRep hq' n m K_deg
  let e := bzExtAlgDegEquiv (K := K) (u : K) hq0 n m K_deg
  let e' := bzExtAlgDegEquiv (K := K) (u : K) hq0 m n K_deg
  let eT := qExtNMDegTransposeEquiv (K := K) (u : K) hq0 n m K_deg
  have hinj : Function.Injective fun v : QExtNMDeg K n m K_deg ↦ (e.symm v).val := fun v₁ v₂ h ↦
    e.symm.injective (Subtype.ext h)
  have hEE : ∀ (p : Fin (m - 1)) (i : Fin (n - 1)),
      ρA (DotAlgRing.genE u p) * ρB (DotAlgRing.genE u i) =
        ρB (DotAlgRing.genE u i) * ρA (DotAlgRing.genE u p) := fun p i ↦ by
    refine LinearMap.ext fun v ↦ hinj ?_
    simp only [ρA, ρB, Module.End.mul_eq_comp, LinearMap.comp_apply, qExtNMDegDotAlgRep_genE]
    rw [← bzExtAlgDegEquiv_bzActE, ← bzExtAlgDegEquiv_bzDualE hq',
      ← bzExtAlgDegEquiv_bzDualE hq', ← bzExtAlgDegEquiv_bzActE]
    exact LinearMap.congr_fun (bzActE_comm_dualE (u : K) hq0 p i) (e.symm v).val
  have hEF : ∀ (p : Fin (m - 1)) (i : Fin (n - 1)),
      ρA (DotAlgRing.genE u p) * ρB (DotAlgRing.genF u i) =
        ρB (DotAlgRing.genF u i) * ρA (DotAlgRing.genE u p) := fun p i ↦ by
    refine LinearMap.ext fun v ↦ hinj ?_
    simp only [ρA, ρB, Module.End.mul_eq_comp, LinearMap.comp_apply, qExtNMDegDotAlgRep_genE]
    rw [← bzExtAlgDegEquiv_bzActE, ← bzExtAlgDegEquiv_bzDualF hq',
      ← bzExtAlgDegEquiv_bzDualF hq', ← bzExtAlgDegEquiv_bzActE]
    exact LinearMap.congr_fun (bzActE_comm_dualF (u : K) hq0 p i) (e.symm v).val
  have hFE : ∀ (p : Fin (m - 1)) (i : Fin (n - 1)),
      ρA (DotAlgRing.genF u p) * ρB (DotAlgRing.genE u i) =
        ρB (DotAlgRing.genE u i) * ρA (DotAlgRing.genF u p) := fun p i ↦ by
    refine LinearMap.ext fun v ↦ hinj ?_
    simp only [ρA, ρB, Module.End.mul_eq_comp, LinearMap.comp_apply, qExtNMDegDotAlgRep_genF]
    rw [← bzExtAlgDegEquiv_bzActF, ← bzExtAlgDegEquiv_bzDualE hq',
      ← bzExtAlgDegEquiv_bzDualE hq', ← bzExtAlgDegEquiv_bzActF]
    exact LinearMap.congr_fun (bzActF_comm_dualE (u : K) hq0 p i) (e.symm v).val
  have hFF : ∀ (p : Fin (m - 1)) (i : Fin (n - 1)),
      ρA (DotAlgRing.genF u p) * ρB (DotAlgRing.genF u i) =
        ρB (DotAlgRing.genF u i) * ρA (DotAlgRing.genF u p) := fun p i ↦ by
    refine LinearMap.ext fun v ↦ hinj ?_
    simp only [ρA, ρB, Module.End.mul_eq_comp, LinearMap.comp_apply, qExtNMDegDotAlgRep_genF]
    rw [← bzExtAlgDegEquiv_bzActF, ← bzExtAlgDegEquiv_bzDualF hq',
      ← bzExtAlgDegEquiv_bzDualF hq', ← bzExtAlgDegEquiv_bzActF]
    exact LinearMap.congr_fun (bzActF_comm_dualF (u : K) hq0 p i) (e.symm v).val
  have hIE : ∀ (ν : nBoundedSumFinset m n K_deg) (i : Fin (n - 1)),
      ρA (DotAlgRing.idemp u ν) * ρB (DotAlgRing.genE u i) =
        ρB (DotAlgRing.genE u i) * ρA (DotAlgRing.idemp u ν) := fun ν i ↦ by
    simp only [ρA, qExtNMDegDotAlgRep_idemp, Module.End.mul_eq_comp]
    symm
    refine comm_qExtNMWeightProj_of_comm_bzActL (u : K) hq0 hq_inj _ (fun c v ↦ ?_) ν.val
    rw [← bzExtAlgDegEquiv_bzDualE hq', ← bzExtAlgDegEquiv_bzDualE hq',
      LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun (bzActL_comm_dualE (u : K) hq0 c i) (e.symm v).val
  have hIF : ∀ (ν : nBoundedSumFinset m n K_deg) (i : Fin (n - 1)),
      ρA (DotAlgRing.idemp u ν) * ρB (DotAlgRing.genF u i) =
        ρB (DotAlgRing.genF u i) * ρA (DotAlgRing.idemp u ν) := fun ν i ↦ by
    simp only [ρA, qExtNMDegDotAlgRep_idemp, Module.End.mul_eq_comp]
    symm
    refine comm_qExtNMWeightProj_of_comm_bzActL (u : K) hq0 hq_inj _ (fun c v ↦ ?_) ν.val
    rw [← bzExtAlgDegEquiv_bzDualF hq', ← bzExtAlgDegEquiv_bzDualF hq',
      LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun (bzActL_comm_dualF (u : K) hq0 c i) (e.symm v).val
  have hEI : ∀ (p : Fin (m - 1)) (η : nBoundedSumFinset n m K_deg),
      ρA (DotAlgRing.genE u p) * ρB (DotAlgRing.idemp u η) =
        ρB (DotAlgRing.idemp u η) * ρA (DotAlgRing.genE u p) := fun p η ↦ by
    have hconj : (eT.toLinearMap ∘ₗ ρA (DotAlgRing.genE u p) ∘ₗ eT.symm.toLinearMap) ∘ₗ
        qExtNMWeightProj η.val =
        qExtNMWeightProj η.val ∘ₗ
          (eT.toLinearMap ∘ₗ ρA (DotAlgRing.genE u p) ∘ₗ eT.symm.toLinearMap) := by
      refine comm_qExtNMWeightProj_of_comm_bzActL (u : K) hq0 hq_inj _ (fun r w ↦ ?_) η.val
      have hT : ∀ z : QExtNMDeg K m n K_deg,
          (e'.symm ((eT.toLinearMap ∘ₗ ρA (DotAlgRing.genE u p) ∘ₗ eT.symm.toLinearMap) z)).val =
            bzDualE (u : K) hq0 p (e'.symm z).val := fun z ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ρA, qExtNMDegDotAlgRep_genE,
          e', eT, qExtNMDegTransposeEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
          LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply, bzTransposeDegEquiv_coe]
        rw [← bzExtAlgDegEquiv_bzActE (u : K) hq0 p]
        simp only [LinearEquiv.symm_apply_apply, bzTransposeDegEquiv_symm_coe]
        rw [bzDualE_eq, bzTransposeEquiv_symm]
      rw [hT, hT, LinearEquiv.symm_apply_apply]
      exact LinearMap.congr_fun (bzActL_comm_dualE (u : K) hq0 r p) (e'.symm w).val
    apply LinearMap.ext; intro v
    have hv := LinearMap.congr_fun hconj (eT v)
    have hres := congrArg eT.symm hv
    simpa [ρB, qExtNMDegDualDotAlgRep_apply, qExtNMDegDotAlgRep_idemp, Module.End.mul_eq_comp] using
      hres
  have hFI : ∀ (p : Fin (m - 1)) (η : nBoundedSumFinset n m K_deg),
      ρA (DotAlgRing.genF u p) * ρB (DotAlgRing.idemp u η) =
        ρB (DotAlgRing.idemp u η) * ρA (DotAlgRing.genF u p) := fun p η ↦ by
    have hconj : (eT.toLinearMap ∘ₗ ρA (DotAlgRing.genF u p) ∘ₗ eT.symm.toLinearMap) ∘ₗ
        qExtNMWeightProj η.val =
        qExtNMWeightProj η.val ∘ₗ
          (eT.toLinearMap ∘ₗ ρA (DotAlgRing.genF u p) ∘ₗ eT.symm.toLinearMap) := by
      refine comm_qExtNMWeightProj_of_comm_bzActL (u : K) hq0 hq_inj _ (fun r w ↦ ?_) η.val
      have hT : ∀ z : QExtNMDeg K m n K_deg,
          (e'.symm ((eT.toLinearMap ∘ₗ ρA (DotAlgRing.genF u p) ∘ₗ eT.symm.toLinearMap) z)).val =
            bzDualF (u : K) hq0 p (e'.symm z).val := fun z ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ρA, qExtNMDegDotAlgRep_genF,
          e', eT, qExtNMDegTransposeEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
          LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply, bzTransposeDegEquiv_coe]
        rw [← bzExtAlgDegEquiv_bzActF (u : K) hq0 p]
        simp only [LinearEquiv.symm_apply_apply, bzTransposeDegEquiv_symm_coe]
        rw [bzDualF_eq, bzTransposeEquiv_symm]
      rw [hT, hT, LinearEquiv.symm_apply_apply]
      exact LinearMap.congr_fun (bzActL_comm_dualF (u : K) hq0 r p) (e'.symm w).val
    apply LinearMap.ext; intro v
    have hv := LinearMap.congr_fun hconj (eT v)
    have hres := congrArg eT.symm hv
    simpa [ρB, qExtNMDegDualDotAlgRep_apply, qExtNMDegDotAlgRep_idemp, Module.End.mul_eq_comp] using
      hres
  have hII : ∀ (ν : nBoundedSumFinset m n K_deg) (η : nBoundedSumFinset n m K_deg),
      ρA (DotAlgRing.idemp u ν) * ρB (DotAlgRing.idemp u η) =
        ρB (DotAlgRing.idemp u η) * ρA (DotAlgRing.idemp u ν) := fun ν η ↦ by
    simp only [ρA, qExtNMDegDotAlgRep_idemp, Module.End.mul_eq_comp]
    symm
    refine comm_qExtNMWeightProj_of_comm_bzActL (u : K) hq0 hq_inj _ (fun c v ↦ ?_) ν.val
    let Lc : Module.End K (QExtNMDeg K n m K_deg) :=
      { toFun := fun w ↦ e ⟨bzActL (u : K) hq0 c (e.symm w).val,
          bzActL_mem_bzExtAlgDeg (u : K) hq0 c (e.symm w).property⟩
        map_add' := fun x y ↦ by
          have : (⟨bzActL (u : K) hq0 c (e.symm (x + y)).val,
              bzActL_mem_bzExtAlgDeg (u : K) hq0 c (e.symm (x + y)).property⟩ :
              BZExtAlgDeg (K := K) (u : K) n m K_deg) =
              ⟨bzActL (u : K) hq0 c (e.symm x).val,
                bzActL_mem_bzExtAlgDeg (u : K) hq0 c (e.symm x).property⟩ +
              ⟨bzActL (u : K) hq0 c (e.symm y).val,
                bzActL_mem_bzExtAlgDeg (u : K) hq0 c (e.symm y).property⟩ := Subtype.ext (by simp)
          rw [this, map_add]
        map_smul' := fun r x ↦ by
          have : (⟨bzActL (u : K) hq0 c (e.symm (r • x)).val,
              bzActL_mem_bzExtAlgDeg (u : K) hq0 c (e.symm (r • x)).property⟩ :
              BZExtAlgDeg (K := K) (u : K) n m K_deg) =
              r • ⟨bzActL (u : K) hq0 c (e.symm x).val,
                bzActL_mem_bzExtAlgDeg (u : K) hq0 c (e.symm x).property⟩ := Subtype.ext (by simp)
          rw [this, map_smul]; rfl }
    have hconjL : (eT.toLinearMap ∘ₗ Lc ∘ₗ eT.symm.toLinearMap) ∘ₗ qExtNMWeightProj η.val =
        qExtNMWeightProj η.val ∘ₗ (eT.toLinearMap ∘ₗ Lc ∘ₗ eT.symm.toLinearMap) := by
      refine comm_qExtNMWeightProj_of_comm_bzActL (u : K) hq0 hq_inj _ (fun r w ↦ ?_) η.val
      have hTL : ∀ z : QExtNMDeg K m n K_deg,
          (e'.symm ((eT.toLinearMap ∘ₗ Lc ∘ₗ eT.symm.toLinearMap) z)).val =
            bzDualL (u : K) hq0 c (e'.symm z).val := fun z ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Lc, LinearMap.coe_mk, AddHom.coe_mk,
          e, e', eT, qExtNMDegTransposeEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
          LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply, bzTransposeDegEquiv_coe,
          bzTransposeDegEquiv_symm_coe]
        rw [bzDualL_eq, bzTransposeEquiv_symm]
      rw [hTL, hTL, LinearEquiv.symm_apply_apply]
      exact bzActL_comm_dualL (u : K) hq0 r c (e'.symm w).val
    have hv := LinearMap.congr_fun hconjL (eT v)
    have hres := congrArg (fun w ↦ (e.symm (eT.symm w)).val) hv
    simpa [Lc, ρB, qExtNMDegDualDotAlgRep_apply, qExtNMDegDotAlgRep_idemp] using hres
  have hcomm_genA : ∀ (a : DotAlgRing K u (nBoundedSumFinset m n K_deg))
      (T : Module.End K (QExtNMDeg K n m K_deg)),
      (∀ ν, ρA (DotAlgRing.idemp u ν) * T = T * ρA (DotAlgRing.idemp u ν)) →
      (∀ p, ρA (DotAlgRing.genE u p) * T = T * ρA (DotAlgRing.genE u p)) →
      (∀ p, ρA (DotAlgRing.genF u p) * T = T * ρA (DotAlgRing.genF u p)) →
      ρA a * T = T * ρA a := by
    intro a T hI hE hF
    obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective K _ a
    induction f using FreeAlgebra.induction with
    | grade0 r =>
      have : RingQuot.mkAlgHom K (DotAlgRel (R := K) u (nBoundedSumFinset m n K_deg))
          (algebraMap K _ r) = algebraMap K _ r := AlgHom.commutes _ r
      rw [this, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      simp
    | grade1 g =>
      cases g with
      | idemp ν => exact hI ν
      | genE p => exact hE p
      | genF p => exact hF p
    | add x y hx hy => rw [map_add, map_add, add_mul, mul_add, hx, hy]
    | mul x y hx hy => rw [map_mul, map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  have hcomm_genB : ∀ (b : DotAlgRing K u (nBoundedSumFinset n m K_deg))
      (T : Module.End K (QExtNMDeg K n m K_deg)),
      (∀ η, T * ρB (DotAlgRing.idemp u η) = ρB (DotAlgRing.idemp u η) * T) →
      (∀ i, T * ρB (DotAlgRing.genE u i) = ρB (DotAlgRing.genE u i) * T) →
      (∀ i, T * ρB (DotAlgRing.genF u i) = ρB (DotAlgRing.genF u i) * T) →
      T * ρB b = ρB b * T := by
    intro b T hI hE hF
    obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective K _ b
    induction f using FreeAlgebra.induction with
    | grade0 r =>
      have : RingQuot.mkAlgHom K (DotAlgRel (R := K) u (nBoundedSumFinset n m K_deg))
          (algebraMap K _ r) = algebraMap K _ r := AlgHom.commutes _ r
      rw [this, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      simp
    | grade1 g =>
      cases g with
      | idemp η => exact hI η
      | genE i => exact hE i
      | genF i => exact hF i
    | add x y hx hy => rw [map_add, map_add, add_mul, mul_add, hx, hy]
    | mul x y hx hy => rw [map_mul, map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
  exact hcomm_genB b (ρA a)
    (fun η ↦ hcomm_genA a _ (fun ν ↦ hII ν η) (fun p ↦ hEI p η) (fun p ↦ hFI p η))
    (fun i ↦ hcomm_genA a _ (fun ν ↦ hIE ν i) (fun p ↦ hEE p i) (fun p ↦ hFE p i))
    (fun i ↦ hcomm_genA a _ (fun ν ↦ hIF ν i) (fun p ↦ hEF p i) (fun p ↦ hFF p i))

end TransposeGrading

/-! ### 2. Wedderburn Isomorphism, Transpose Weights, and Cauchy–Howe Dimension Identity -/

section TransposeWeightsAndDim

open DotAlgRing

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem dominatedFinset_subset_nBoundedSumFinset {m n K_deg : ℕ} (hK : K_deg ≤ m * n)
    {μ : GlWeight m} (hμ : μ ∈ (nBoundedSumFinset m n K_deg).filter IsDominant) :
    dominatedFinset μ ⊆ nBoundedSumFinset m n K_deg := by
  have hS := nBoundedSumFinset_eq_dominatedFinset hK
  rw [hS]
  exact dominatedFinset_subset_dominatedFinset (hS ▸ (Finset.mem_filter.mp hμ).left)
    (Finset.mem_filter.mp hμ).right

/-- Explicit Wedderburn algebra isomorphism for `DotAlgRing K u (nBoundedSumFinset m n K_deg)` with
canonical evaluation on each dominant `n`-bounded irreducible `dotAlgIrred`. -/
def dotAlgRingNBoundedEquivPiEnd {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m n K_deg : ℕ) (hK : K_deg ≤ m * n) :
    DotAlgRing K u (nBoundedSumFinset m n K_deg) ≃ₐ[K]
      ∀ μ : (nBoundedSumFinset m n K_deg).filter IsDominant,
        Module.End K (dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right) := by
  let S := nBoundedSumFinset m n K_deg
  let D := S.filter IsDominant
  have hS : S = dominatedFinset (maxWeight m n K_deg) := nBoundedSumFinset_eq_dominatedFinset hK
  let Φ : DotAlgRing K u S →ₐ[K]
      ∀ μ : D, Module.End K (dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right) :=
    AlgHom.pi fun μ : D ↦ dotAlgIrredRep u (Finset.mem_filter.mp μ.property).right
      (dominatedFinset_subset_nBoundedSumFinset hK μ.property)
  have hSubNonneg : S ⊆ nonnegSumFinset m K_deg := fun ν hν ↦ by
    rw [mem_nonnegSumFinset]
    rw [mem_nBoundedSumFinset] at hν
    exact ⟨fun j ↦ (hν.left j).left, hν.right⟩
  have hsurj : Function.Surjective Φ := by
    intro g
    let g' : ∀ μ : domNonnegSumFinset m K_deg,
        Module.End K (dotAlgIrred K u μ.val (mem_domNonnegSumFinset.mp μ.property).left) :=
      fun μ ↦ if hm : μ.val ∈ S then
        g ⟨μ.val, Finset.mem_filter.mpr ⟨hm, (mem_domNonnegSumFinset.mp μ.property).left⟩⟩
      else 0
    let a : DotAlgRing K u (nonnegSumFinset m K_deg) :=
      (dotAlgRingNonnegEquivPiEnd hq m K_deg).symm g'
    refine ⟨DotAlgRing.restrictFinset u hSubNonneg a, ?_⟩
    funext μ
    have hμS : μ.val ∈ S := (Finset.mem_filter.mp μ.property).left
    have hμ_dom : IsDominant μ.val := (Finset.mem_filter.mp μ.property).right
    have hμ_nonneg : μ.val ∈ domNonnegSumFinset m K_deg :=
      mem_domNonnegSumFinset.mpr ⟨hμ_dom, (mem_nonnegSumFinset.mp (hSubNonneg hμS)).left,
        (mem_nonnegSumFinset.mp (hSubNonneg hμS)).right⟩
    have hcomp : dotAlgIrredRep u hμ_dom (dominatedFinset_subset_nBoundedSumFinset hK μ.property)
          (DotAlgRing.restrictFinset u hSubNonneg a) =
        dotAlgIrredRep u hμ_dom (dominatedFinset_subset_nonnegSumFinset hμ_nonneg) a := by
      rw [dotAlgIrredRep_eq, dotAlgIrredRep_eq]
      congr 1
      exact AlgHom.congr_fun
        (DotAlgRing.restrictFinset_comp u (dominatedFinset_subset_nBoundedSumFinset hK μ.property)
          hSubNonneg) a
    have happly := congrFun
      ((dotAlgRingNonnegEquivPiEnd hq m K_deg).apply_symm_apply g') ⟨μ.val, hμ_nonneg⟩
    rw [dotAlgRingNonnegEquivPiEnd_apply] at happly
    dsimp only [Φ]
    rw [AlgHom.pi_apply, hcomp, happly]
    simp only [g', hμS, ↓reduceDIte]
  have hmax_nonneg : ∀ j : Fin m, 0 ≤ maxWeight m n K_deg j := fun j ↦ by
    have hmem : maxWeight m n K_deg ∈ S := by
      rw [hS, mem_dominatedFinset]
      exact dominates_refl (isDominant_maxWeight m n K_deg)
    exact ((mem_nBoundedSumFinset.mp hmem).left j).left
  haveI : FiniteDimensional K (DotAlgRing K u S) := DotAlgRing.moduleFinite K u S
  have hfin_eq : Module.finrank K (DotAlgRing K u S) =
      Module.finrank K
        (∀ μ : D, Module.End K
          (dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right)) := by
    let eEq : DotAlgRing K u S ≃ₐ[K] DotAlgRing K u (dominatedFinset (maxWeight m n K_deg)) :=
      DotAlgRing.equivOfEq u hS
    let eDom := dotAlgRingDominatedEquivPiEndOfNonneg hq (maxWeight m n K_deg)
      (isDominant_maxWeight m n K_deg) hmax_nonneg
    rw [eEq.toLinearEquiv.finrank_eq, eDom.toLinearEquiv.finrank_eq,
      Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun μ ↦ by simp [D, hS]) _ _ fun μ ↦ rfl
  have hinj : Function.Injective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ.toLinearMap) hfin_eq).mpr
      hsurj
  exact AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩

@[simp] theorem dotAlgRingNBoundedEquivPiEnd_apply {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m n K_deg : ℕ) (hK : K_deg ≤ m * n)
    (a : DotAlgRing K u (nBoundedSumFinset m n K_deg))
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    dotAlgRingNBoundedEquivPiEnd hq m n K_deg hK a μ =
      dotAlgIrredRep u (Finset.mem_filter.mp μ.property).right
        (dominatedFinset_subset_nBoundedSumFinset hK μ.property) a := by rfl

/-- Conjugate/transpose of a `gl_m`-weight into a `gl_n`-weight:
`(μ^t)_i = #{j : Fin m | i < μ_j}`. -/
def transposeWeight (m n : ℕ) (μ : GlWeight m) : GlWeight n :=
  fun i ↦ ((Finset.univ.filter fun j : Fin m ↦ (i.val : ℤ) < μ j).card : ℤ)

theorem transposeWeight_apply (m n : ℕ) (μ : GlWeight m) (i : Fin n) :
    transposeWeight m n μ i =
      ((Finset.univ.filter fun j : Fin m ↦ (i.val : ℤ) < μ j).card : ℤ) := by rfl

theorem isDominant_transposeWeight {m n : ℕ} (μ : GlWeight m) :
    IsDominant (transposeWeight m n μ) := by
  intro i
  simp only [transposeWeight, Nat.cast_le]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

theorem isNBounded_transposeWeight {m n : ℕ} (μ : GlWeight m) :
    IsNBounded m (transposeWeight m n μ) := fun i ↦ by
  refine ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr ?_⟩
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

theorem weightSum_transposeWeight {m n : ℕ} {μ : GlWeight m} (hb : IsNBounded n μ) :
    weightSum (transposeWeight m n μ) = weightSum μ := by
  simp only [weightSum, transposeWeight, ← Nat.cast_sum]
  have h1 : (∑ i : Fin n, (Finset.univ.filter fun j : Fin m ↦ (i.val : ℤ) < μ j).card) =
      ∑ j : Fin m, (Finset.univ.filter fun i : Fin n ↦ (i.val : ℤ) < μ j).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h0 : 0 ≤ μ j := (hb j).left
  have hn : μ j ≤ n := (hb j).right
  have hcard : (Finset.univ.filter fun i : Fin n ↦ (i.val : ℤ) < μ j).card = (μ j).toNat := by
    have hbij : (Finset.univ.filter fun i : Fin n ↦ (i.val : ℤ) < μ j).card =
        (Finset.range (μ j).toNat).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_range]; omega
      · rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard, Int.toNat_of_nonneg h0]

theorem transposeWeight_mem_filter {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    transposeWeight m n μ.val ∈ (nBoundedSumFinset n m K_deg).filter IsDominant := by
  have hμ := mem_nBoundedSumFinset.mp (Finset.mem_filter.mp μ.property).left
  rw [Finset.mem_filter, mem_nBoundedSumFinset]
  exact ⟨⟨isNBounded_transposeWeight μ.val, (weightSum_transposeWeight hμ.left).trans hμ.right⟩,
    isDominant_transposeWeight μ.val⟩

theorem transposeWeight_involutive {m n : ℕ} {μ : GlWeight m} (hdom : IsDominant μ)
    (hb : IsNBounded n μ) :
    transposeWeight n m (transposeWeight m n μ) = μ := by
  funext j
  -- Unfold only the outer transposeWeight (keeping the inner transposeWeight folded for hfilt)
  change ((Finset.univ.filter fun i : Fin n ↦
    (j.val : ℤ) < transposeWeight m n μ i).card : ℤ) = μ j
  have hfilt : (Finset.univ.filter fun i : Fin n ↦
      (j.val : ℤ) < transposeWeight m n μ i) =
      Finset.univ.filter fun i : Fin n ↦ (i.val : ℤ) < μ j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [transposeWeight]
    constructor
    · intro hcard
      by_contra hle
      push Not at hle
      have hsub : (Finset.univ.filter fun j' : Fin m ↦ (i.val : ℤ) < μ j') ⊆
          Finset.univ.filter fun j' : Fin m ↦ j'.val < j.val := by
        intro j' hj'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
        by_contra hge
        have hdom' := isDominant_antitone hdom (Fin.le_def.mpr (Nat.le_of_not_lt hge))
        omega
      have hle_card : (Finset.univ.filter fun j' : Fin m ↦ (i.val : ℤ) < μ j').card ≤ j.val := by
        calc (Finset.univ.filter fun j' : Fin m ↦ (i.val : ℤ) < μ j').card
            ≤ (Finset.univ.filter fun j' : Fin m ↦ j'.val < j.val).card := Finset.card_le_card hsub
          _ = (Finset.range j.val).card := by
            refine Finset.card_bij (fun k _ ↦ k.val)
              (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).right)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) j.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
          _ = j.val := Finset.card_range j.val
      omega
    · intro hlt
      have hsub : (Finset.univ.filter fun j' : Fin m ↦ j'.val ≤ j.val) ⊆
          Finset.univ.filter fun j' : Fin m ↦ (i.val : ℤ) < μ j' := by
        intro j' hj'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
        have hdom' := isDominant_antitone hdom (Fin.le_def.mpr hj')
        omega
      have hge_card :
          j.val + 1 ≤ (Finset.univ.filter fun j' : Fin m ↦ (i.val : ℤ) < μ j').card := by
        calc j.val + 1 = (Finset.range (j.val + 1)).card := (Finset.card_range _).symm
          _ = (Finset.univ.filter fun j' : Fin m ↦ j'.val ≤ j.val).card := by
            refine Finset.card_bij (fun k hk ↦ ⟨k, by have := Finset.mem_range.mp hk; omega⟩)
              (fun k hk ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have := Finset.mem_range.mp hk; omega)
              (fun _ _ _ _ h ↦ congrArg Fin.val h)
              (fun k hk ↦ ⟨k.val, Finset.mem_range.mpr
                (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).right), Fin.ext rfl⟩)
          _ ≤ (Finset.univ.filter fun j' : Fin m ↦ (i.val : ℤ) < μ j').card :=
            Finset.card_le_card hsub
      omega
  rw [hfilt]
  have h0 : 0 ≤ μ j := (hb j).left
  have hn : μ j ≤ n := (hb j).right
  have hcard : (Finset.univ.filter fun i : Fin n ↦ (i.val : ℤ) < μ j).card = (μ j).toNat := by
    have hbij : (Finset.univ.filter fun i : Fin n ↦ (i.val : ℤ) < μ j).card =
        (Finset.range (μ j).toNat).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_range]; omega
      · rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard, Int.toNat_of_nonneg h0]

/-- Bijection between dominant `n`-bounded `gl_m`-weights of sum `K_deg` and dominant `m`-bounded
`gl_n`-weights of sum `K_deg`. -/
def transposeWeightEquiv (m n K_deg : ℕ) :
    (nBoundedSumFinset m n K_deg).filter IsDominant ≃
      (nBoundedSumFinset n m K_deg).filter IsDominant where
  toFun μ := ⟨transposeWeight m n μ.val, transposeWeight_mem_filter μ⟩
  invFun η := ⟨transposeWeight n m η.val, transposeWeight_mem_filter η⟩
  left_inv μ := Subtype.ext <| transposeWeight_involutive
    (Finset.mem_filter.mp μ.property).right
    (mem_nBoundedSumFinset.mp (Finset.mem_filter.mp μ.property).left).left
  right_inv η := Subtype.ext <| transposeWeight_involutive
    (Finset.mem_filter.mp η.property).right
    (mem_nBoundedSumFinset.mp (Finset.mem_filter.mp η.property).left).left

@[simp] theorem transposeWeightEquiv_coe (m n K_deg : ℕ)
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    (transposeWeightEquiv m n K_deg μ).val = transposeWeight m n μ.val := by rfl

private lemma ofPartition_conjugate_eq_transpose {d : ℕ} (P : d.Partition) :
    YoungDiagram.ofPartition P.conjugate = (YoungDiagram.ofPartition P).transpose :=
  YoungDiagram.ofPartition_toPartition _

private lemma filter_nonzero_getD_of_sortedGE :
    ∀ (L : List ℕ), L.SortedGE →
      ∀ k : ℕ, (L.filter fun x ↦ decide (x ≠ 0)).getD k 0 = L.getD k 0
  | [], _, k => by simp
  | a :: as, hL, k => by
    have has : as.SortedGE := by
      rw [List.sortedGE_iff_pairwise] at hL ⊢
      exact (List.pairwise_cons.mp hL).right
    by_cases ha : a = 0
    · subst ha
      have hall0 : ∀ x ∈ as, x = 0 := fun x hx ↦ by
        have hle : 0 ≥ x := (List.pairwise_cons.mp hL.pairwise).left x hx
        omega
      have hfilt0 : as.filter (fun x ↦ decide (x ≠ 0)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [hall0 x hx]
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, hfilt0, List.getD_nil]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [List.getD_cons_succ]
        by_cases hk' : k' < as.length
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk',
            hall0 _ (List.getElem_mem hk')]
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk')]
    · simp only [List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte]
      cases k with
      | zero => simp
      | succ k' => exact filter_nonzero_getD_of_sortedGE as has k'

/-- Construct the Young diagram corresponding to a dominant nonnegative `gl_m`-weight `μ`. -/
private def youngDiagramOfDomWeight {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ) :
    YoungDiagram :=
  let w0 : List ℕ := List.ofFn fun j : Fin m ↦ (μ j).toNat
  have hw0_sorted : w0.SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    simp only [w0, List.length_ofFn] at hi hj
    simp only [w0, List.getElem_ofFn]
    have hdom' := isDominant_antitone hdom (a := ⟨i, hi⟩) (b := ⟨j, hj⟩)
      (Fin.le_def.mpr (le_of_lt hij))
    omega
  YoungDiagram.ofRowLens (w0.filter fun x ↦ decide (x ≠ 0))
    (by rw [List.sortedGE_iff_pairwise]; exact hw0_sorted.pairwise.filter _)

private lemma youngDiagramOfDomWeight_rowLen {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ)
    (j : Fin m) : (youngDiagramOfDomWeight μ hdom).rowLen j.val = (μ j).toNat := by
  let w0 : List ℕ := List.ofFn fun k : Fin m ↦ (μ k).toNat
  have hw0_sorted : w0.SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    refine List.pairwise_iff_getElem.mpr fun i k hi hk hik ↦ ?_
    simp only [w0, List.length_ofFn] at hi hk
    simp only [w0, List.getElem_ofFn]
    have hdom' := isDominant_antitone hdom (a := ⟨i, hi⟩) (b := ⟨k, hk⟩)
      (Fin.le_def.mpr (le_of_lt hik))
    omega
  have hw_pos : ∀ x ∈ w0.filter (fun x ↦ decide (x ≠ 0)), 0 < x := fun x hx ↦ by
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact Nat.pos_of_ne_zero hx.right
  rw [← YoungDiagram.getD_rowLens, youngDiagramOfDomWeight,
    YoungDiagram.rowLens_ofRowLens_eq_self hw_pos,
    filter_nonzero_getD_of_sortedGE w0 hw0_sorted j.val]
  simp [w0, List.getD_eq_getElem?_getD]

private lemma youngDiagramOfDomWeight_colLen_le {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ) :
    (youngDiagramOfDomWeight μ hdom).colLen 0 ≤ m := by
  let w0 : List ℕ := List.ofFn fun k : Fin m ↦ (μ k).toNat
  have hw_pos : ∀ x ∈ w0.filter (fun x ↦ decide (x ≠ 0)), 0 < x := fun x hx ↦ by
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact Nat.pos_of_ne_zero hx.right
  rw [← YoungDiagram.length_rowLens, youngDiagramOfDomWeight,
    YoungDiagram.rowLens_length_ofRowLens hw_pos]
  exact (List.length_filter_le _ _).trans (by simp [w0])

/-- Helper: `finrank ℂ (weylModuleOfShape ℂ m D).toSubmodule = finrank ℂ (glIrreducible m ...)`. -/
private lemma finrank_weylModuleOfShape_eq_glIrreducible {m : ℕ} (D : YoungDiagram)
    (hcol : D.colLen 0 ≤ m) :
    Module.finrank ℂ (weylModuleOfShape ℂ m D).toSubmodule =
      Module.finrank ℂ (TauCeti.glIrreducible m fun j : Fin m ↦ (D.rowLen j.val : ℂ)) := by
  let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) (weylModuleOfShape ℂ m D).toSubmodule :=
    LieRingModule.compLieHom (weylModuleOfShape ℂ m D).toSubmodule
      (TauCeti.isPolynomialRep_weylRepOfShape m D).isRationalRep.differential
  let _ : LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) (weylModuleOfShape ℂ m D).toSubmodule :=
    LieModule.compLieHom (weylModuleOfShape ℂ m D).toSubmodule
      (TauCeti.isPolynomialRep_weylRepOfShape m D).isRationalRep.differential
  obtain ⟨e⟩ := TauCeti.nonempty_lieModuleEquiv_weylRepOfShape_glIrreducible hcol
  exact e.toLinearEquiv.finrank_eq

/-- Every dominant nonnegative irreducible `dotAlgIrred K u μ hdom` has positive dimension. -/
theorem finrank_dotAlgIrred_pos {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ)
    (hnonneg : ∀ j : Fin m, 0 ≤ μ j) :
    0 < Module.finrank K (dotAlgIrred K u μ hdom) := by
  rw [finrank_dotAlgIrred_eq_glIrreducible hq μ hdom hnonneg]
  let D := youngDiagramOfDomWeight μ hdom
  have hcol : D.colLen 0 ≤ m := youngDiagramOfDomWeight_colLen_le μ hdom
  have hμ_eq : (fun j : Fin m ↦ (D.rowLen j.val : ℂ)) = fun j : Fin m ↦ (μ j : ℂ) := by
    funext j
    rw [youngDiagramOfDomWeight_rowLen μ hdom j]
    exact_mod_cast Int.toNat_of_nonneg (hnonneg j)
  rw [← hμ_eq, ← finrank_weylModuleOfShape_eq_glIrreducible D hcol]
  have : Nontrivial (weylModuleOfShape ℂ m D).toSubmodule :=
    TauCeti.nontrivial_weylModuleOfShape ℂ m D hcol
  exact Module.finrank_pos

/-- Cauchy–Howe dimension identity for `dotAlgIrred`:
`binom(m * n, K_deg) = ∑ μ, dim_K V_m(μ) * dim_K V_n(μ^t)`. -/
theorem sum_finrank_dotAlgIrred_mul_transpose {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m n K_deg : ℕ) :
    (m * n).choose K_deg =
      ∑ μ : (nBoundedSumFinset m n K_deg).filter IsDominant,
        Module.finrank K (dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right) *
          Module.finrank K (dotAlgIrred K u (transposeWeight m n μ.val)
            (isDominant_transposeWeight μ.val)) := by
  rw [TauCeti.choose_mul_eq_sum_finrank_weylModuleOfShape_conjugate m n K_deg]
  let ι := {P : K_deg.Partition //
    (YoungDiagram.ofPartition P).colLen 0 ≤ m ∧
      (YoungDiagram.ofPartition P.conjugate).colLen 0 ≤ n}
  let toW : ι → (nBoundedSumFinset m n K_deg).filter IsDominant := fun P ↦
    ⟨fun j : Fin m ↦ ((YoungDiagram.ofPartition P.val).rowLen j.val : ℤ), by
      rw [Finset.mem_filter, mem_nBoundedSumFinset]
      refine ⟨⟨fun j ↦ ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr ?_⟩, ?_⟩, ?_⟩
      · calc (YoungDiagram.ofPartition P.val).rowLen j.val
            ≤ (YoungDiagram.ofPartition P.val).rowLen 0 :=
              (YoungDiagram.ofPartition P.val).rowLen_anti 0 j.val (Nat.zero_le _)
          _ = (YoungDiagram.ofPartition P.val).transpose.colLen 0 := by simp
          _ = (YoungDiagram.ofPartition P.val.conjugate).colLen 0 := by
              rw [ofPartition_conjugate_eq_transpose]
          _ ≤ n := P.property.right
      · simp only [weightSum, ← Nat.cast_sum]
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ (YoungDiagram.ofPartition P.val).rowLen k) m,
          ← YoungDiagram.card_eq_sum_range_rowLen _ P.property.left, YoungDiagram.card_ofPartition]
      · intro i
        exact Int.ofNat_le.mpr ((YoungDiagram.ofPartition P.val).rowLen_anti i.val (i.val + 1)
          (Nat.le_succ _))⟩
  have htrans : ∀ P : ι,
      transposeWeight m n (toW P).val =
        fun i : Fin n ↦ ((YoungDiagram.ofPartition P.val.conjugate).rowLen i.val : ℤ) := by
    intro P; funext i
    simp only [transposeWeight, toW, Nat.cast_inj]
    rw [ofPartition_conjugate_eq_transpose, YoungDiagram.rowLen_transpose]
    have hcol_le : (YoungDiagram.ofPartition P.val).colLen i.val ≤ m :=
      ((YoungDiagram.ofPartition P.val).colLen_anti 0 i.val (Nat.zero_le _)).trans P.property.left
    have hbij : (Finset.univ.filter fun j : Fin m ↦
        (i.val : ℤ) < ((YoungDiagram.ofPartition P.val).rowLen j.val : ℤ)).card =
        (Finset.range ((YoungDiagram.ofPartition P.val).colLen i.val)).card := by
      refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_lt] at hj
        rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
        exact hj
      · rw [Finset.mem_range] at hk
        refine ⟨⟨k, lt_of_lt_of_le hk hcol_le⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_lt]
        rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
        exact hk
    rw [hbij, Finset.card_range]
  have hbij_toW : Function.Bijective toW := by
    constructor
    · intro P₁ P₂ hEq
      apply Subtype.ext
      apply YoungDiagram.ofPartition_injective
      apply YoungDiagram.rowLen_injective
      funext k
      by_cases hk : k < m
      · have h1 := congrArg (fun μ : (nBoundedSumFinset m n K_deg).filter IsDominant ↦
          μ.val ⟨k, hk⟩) hEq
        simpa [toW] using h1
      · have h1 := YoungDiagram.rowLen_eq_zero_of_colLen_le
          (le_trans P₁.property.left (Nat.le_of_not_lt hk))
        have h2 := YoungDiagram.rowLen_eq_zero_of_colLen_le
          (le_trans P₂.property.left (Nat.le_of_not_lt hk))
        rw [h1, h2]
    · intro μ
      have hμ_mem := mem_nBoundedSumFinset.mp (Finset.mem_filter.mp μ.property).left
      have hμ_dom := (Finset.mem_filter.mp μ.property).right
      let D : YoungDiagram := youngDiagramOfDomWeight μ.val hμ_dom
      have hD_col : D.colLen 0 ≤ m := youngDiagramOfDomWeight_colLen_le μ.val hμ_dom
      have hD_card : D.card = K_deg := by
        rw [YoungDiagram.card_eq_sum_range_rowLen D hD_col, ← Fin.sum_univ_eq_sum_range]
        have hsum : (∑ j : Fin m, (D.rowLen j.val : ℤ)) = (K_deg : ℤ) := by
          rw [← hμ_mem.right, weightSum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [youngDiagramOfDomWeight_rowLen μ.val hμ_dom j,
            Int.toNat_of_nonneg (hμ_mem.left j).left]
        rw [← Nat.cast_sum] at hsum
        exact Int.ofNat.inj hsum
      let P : K_deg.Partition := D.toPartition hD_card
      have hP_diag : YoungDiagram.ofPartition P = D := YoungDiagram.ofPartition_toPartition hD_card
      have hP_col2 : (YoungDiagram.ofPartition P.conjugate).colLen 0 ≤ n := by
        rw [ofPartition_conjugate_eq_transpose, hP_diag, YoungDiagram.colLen_transpose]
        by_cases hm : m = 0
        · subst hm
          have : D.colLen 0 = 0 := Nat.eq_zero_of_le_zero hD_col
          rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]
          exact Nat.zero_le n
        · have h0 : 0 < m := Nat.pos_of_ne_zero hm
          rw [youngDiagramOfDomWeight_rowLen μ.val hμ_dom ⟨0, h0⟩]
          have hle := (hμ_mem.left ⟨0, h0⟩).right
          omega
      refine ⟨⟨P, hP_diag ▸ hD_col, hP_col2⟩, Subtype.ext <| funext fun j ↦ ?_⟩
      dsimp only [toW]
      rw [hP_diag, youngDiagramOfDomWeight_rowLen μ.val hμ_dom j,
        Int.toNat_of_nonneg (hμ_mem.left j).left]
  refine Fintype.sum_equiv (Equiv.ofBijective toW hbij_toW) _ _ fun P ↦ ?_
  have h1 : Module.finrank ℂ (weylModuleOfShape ℂ m (YoungDiagram.ofPartition P.val)).toSubmodule =
      Module.finrank K
        (dotAlgIrred K u (toW P).val (Finset.mem_filter.mp (toW P).property).right) := by
    rw [finrank_weylModuleOfShape_eq_glIrreducible _ P.property.left,
      finrank_dotAlgIrred_eq_glIrreducible hq (toW P).val
        (Finset.mem_filter.mp (toW P).property).right
        (fun j ↦ (mem_nBoundedSumFinset.mp
          (Finset.mem_filter.mp (toW P).property).left).left j |>.left)]
    rfl
  have h2 : Module.finrank ℂ
        (weylModuleOfShape ℂ n (YoungDiagram.ofPartition P.val.conjugate)).toSubmodule =
      Module.finrank K (dotAlgIrred K u (transposeWeight m n (toW P).val)
        (isDominant_transposeWeight (toW P).val)) := by
    rw [finrank_weylModuleOfShape_eq_glIrreducible _ P.property.right,
      finrank_dotAlgIrred_eq_glIrreducible hq (transposeWeight m n (toW P).val)
        (isDominant_transposeWeight (toW P).val)
        (fun i ↦ (isNBounded_transposeWeight (toW P).val i).left), htrans P]
    rfl
  rw [h1, h2]
  rfl

end TransposeWeightsAndDim

end Papers.arxiv_1210_6437
