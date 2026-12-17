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
# The dual action on the quantum exterior algebra of $\mathbb{C}_q^n \otimes \mathbb{C}_q^m$

Section 4.2 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality*
(`arXiv:1210.6437v4`), considers the commuting actions of $U_q(\mathfrak{gl}_m)$ and
$U_q(\mathfrak{sl}_n)$ on $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$. The first
acts on the column index of the generators $z_{i,j}$, the second on the row index. This file
constructs the second action from the first by transposition, and proves that the two commute.

## Main definitions

* `bzTransposeDegEquiv`, `qExtNMDegTransposeEquiv`: the transpose $z_{i,j} \mapsto z_{j,i}$
  preserves the degree, so it identifies the degree $d$ parts of
  $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ and
  $\bigwedge_q^\bullet(\mathbb{C}_q^m \otimes \mathbb{C}_q^n)$.
* `qExtNMDegDualDotAlgRep`: the action of the idempotent form of $U_q(\mathfrak{gl}_n)$ on the
  degree $d$ part, the conjugate by the transpose of the action `qExtNMDegDotAlgRep` with $m$ and
  $n$ exchanged.
* `transposeWeight`, `transposeWeightEquiv`: the transpose $\mu \mapsto \mu^t$ of a dominant
  weight, a bijection between dominant $n$-bounded weights of $\mathfrak{gl}_m$ and dominant
  $m$-bounded weights of $\mathfrak{gl}_n$ of the same sum.

## Main results

* `qExtNMDegDotAlgRep_comm_dual`: the two actions on the degree $d$ part commute, for generic
  $q$ (the commuting actions underlying Theorem 4.2.2, `th:qSkewHowe`).
* `sum_finrank_dotAlgIrred_mul_transpose`: the dimension count
  $\binom{mn}{d} = \sum_\mu \dim V_m(\mu) \dim V_n(\mu^t)$ behind the decomposition of
  Theorem 4.2.2(3).
-/

public noncomputable section

open scoped BigOperators
open Finset TauCeti PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

/-! ### The transpose preserves the degree -/

section TransposeGrading

variable {K : Type u} [Field K]

/-- A linear map sending every monomial of degree `d` into a submodule sends the whole degree `d`
part into it. -/
private lemma map_mem_of_mem_bzExtAlgDeg {q : K} {n m d : ℕ} {M : Type*} [AddCommGroup M]
    [Module K M] (f : BZExtAlg K q n m →ₗ[K] M) (N : Submodule K M)
    (h : ∀ S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = d},
      f (bzTuple q S.val) ∈ N)
    {x : BZExtAlg K q n m} (hx : x ∈ BZExtAlgDeg q n m d) : f x ∈ N := by
  rw [bzExtAlgDeg_eq] at hx
  refine (Submodule.map_span_le f _ N).mpr ?_ (Submodule.mem_map_of_mem hx)
  rintro _ ⟨S, rfl⟩
  exact h S

/-- Left multiplication by a generator $z_{i,j}$ raises the degree by one. -/
theorem bzGen_mul_mem_bzExtAlgDeg (q : K) (hq : q ≠ 0) {n m K_deg : ℕ}
    (i : Fin n) (j : Fin m) {x : BZExtAlg K q n m} (hx : x ∈ BZExtAlgDeg q n m K_deg) :
    bzGen q i j * x ∈ BZExtAlgDeg q n m (K_deg + 1) := by
  refine map_mem_of_mem_bzExtAlgDeg (LinearMap.mulLeft K (bzGen q i j)) _ (fun S ↦ ?_) hx
  obtain ⟨S, rfl⟩ := S
  exact bzGen_mul_bzTuple_mem_bzExtAlgDeg q hq i j S

/-- Left multiplication by a product of generators raises the degree by the number of factors. -/
private lemma list_prod_bzGen_mul_mem_bzExtAlgDeg (q : K) (hq : q ≠ 0) {n m d : ℕ} (i : Fin n)
    (l : List (Fin m)) {x : BZExtAlg K q n m} (hx : x ∈ BZExtAlgDeg q n m d) :
    (l.map fun j ↦ bzGen q i j).prod * x ∈ BZExtAlgDeg q n m (l.length + d) := by
  induction l with
  | nil => simpa using hx
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, List.length_cons, add_right_comm]
    exact bzGen_mul_mem_bzExtAlgDeg q hq i j ih

/-- The transpose $z_{i,j} \mapsto z_{j,i}$ preserves the degree. -/
theorem bzTransposeEquiv_mem_bzExtAlgDeg (q : K) (hq : q ≠ 0) {n m K_deg : ℕ}
    {x : BZExtAlg K q n m} (hx : x ∈ BZExtAlgDeg q n m K_deg) :
    bzTransposeEquiv q n m x ∈ BZExtAlgDeg q m n K_deg := by
  refine map_mem_of_mem_bzExtAlgDeg (bzTransposeEquiv q n m).toLinearMap _ (fun S ↦ ?_) hx
  -- The transpose of a product of column monomials is a product of generators, one row at a time.
  have hcols : ∀ cols : List (Fin m),
      bzTransposeEquiv q n m (cols.map fun j ↦ bzCol q (S.val j) j).prod ∈
        BZExtAlgDeg q m n (cols.map fun j ↦ (S.val j).card).sum := by
    intro cols
    induction cols with
    | nil => simpa using bzTuple_mem_bzExtAlgDeg q m n 0 ⟨fun _ ↦ ∅, by simp⟩
    | cons j cols ih =>
      have h := list_prod_bzGen_mul_mem_bzExtAlgDeg q hq j ((S.val j).sort (· ≥ ·)) ih
      simpa [bzCol_eq, map_list_prod, Function.comp_def] using h
  have h := hcols (List.finRange m)
  rwa [← bzTuple_eq, ← List.ofFn_eq_map, List.sum_ofFn, S.property] at h

/-- The transpose $z_{i,j} \mapsto z_{j,i}$ on the degree $d$ parts of
$\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ and
$\bigwedge_q^\bullet(\mathbb{C}_q^m \otimes \mathbb{C}_q^n)$. -/
def bzTransposeDegEquiv (q : K) (hq : q ≠ 0) (n m K_deg : ℕ) :
    BZExtAlgDeg (K := K) q n m K_deg ≃ₗ[K] BZExtAlgDeg (K := K) q m n K_deg :=
  (bzTransposeEquiv q n m).toLinearEquiv.ofSubmodules _ _ <| le_antisymm
    (Submodule.map_le_iff_le_comap.mpr fun _ hx ↦ bzTransposeEquiv_mem_bzExtAlgDeg q hq hx)
    fun y hy ↦ ⟨bzTransposeEquiv q m n y, bzTransposeEquiv_mem_bzExtAlgDeg q hq hy, by
      rw [← bzTransposeEquiv_symm q n m]
      exact (bzTransposeEquiv q n m).apply_symm_apply y⟩

/-- `bzTransposeDegEquiv` is the restriction of the transpose. -/
@[simp] theorem bzTransposeDegEquiv_coe (q : K) (hq : q ≠ 0) (n m K_deg : ℕ)
    (x : BZExtAlgDeg (K := K) q n m K_deg) :
    (bzTransposeDegEquiv q hq n m K_deg x).val = bzTransposeEquiv q n m x.val := by rfl

/-- The inverse of `bzTransposeDegEquiv` is the restriction of the transpose in the other
direction. -/
@[simp] theorem bzTransposeDegEquiv_symm_coe (q : K) (hq : q ≠ 0) (n m K_deg : ℕ)
    (y : BZExtAlgDeg (K := K) q m n K_deg) :
    ((bzTransposeDegEquiv q hq n m K_deg).symm y).val = bzTransposeEquiv q m n y.val := by
  rw [← bzTransposeEquiv_symm q n m]
  rfl

/-- The transpose on the degree $d$ part, in the monomial basis model `QExtNMDeg`. -/
def qExtNMDegTransposeEquiv (q : K) (hq : q ≠ 0) (n m K_deg : ℕ) :
    QExtNMDeg K n m K_deg ≃ₗ[K] QExtNMDeg K m n K_deg :=
  ((bzExtAlgDegEquiv q hq n m K_deg).symm.trans (bzTransposeDegEquiv q hq n m K_deg)).trans
    (bzExtAlgDegEquiv q hq m n K_deg)

/-- `qExtNMDegTransposeEquiv` is `bzTransposeDegEquiv` read through `bzExtAlgDegEquiv`. -/
theorem qExtNMDegTransposeEquiv_apply (q : K) (hq : q ≠ 0) (n m K_deg : ℕ)
    (v : QExtNMDeg K n m K_deg) :
    qExtNMDegTransposeEquiv q hq n m K_deg v =
      bzExtAlgDegEquiv q hq m n K_deg
        (bzTransposeDegEquiv q hq n m K_deg
          ((bzExtAlgDegEquiv q hq n m K_deg).symm v)) := by rfl

end TransposeGrading

/-! ### The dual action and its commutation with the idempotent algebra action -/

section DualAction

variable {K : Type u} [Field K]

/-- The action of the idempotent form of $U_q(\mathfrak{gl}_n)$ on the degree $d$ part of
$\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ through the row index of the
generators $z_{i,j}$: the conjugate by the transpose `qExtNMDegTransposeEquiv` of the action
`qExtNMDegDotAlgRep` on $\bigwedge_q^\bullet(\mathbb{C}_q^m \otimes \mathbb{C}_q^n)$ (§4.2). -/
def qExtNMDegDualDotAlgRep {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) (n m K_deg : ℕ) :
    DotAlgRing K u (nBoundedSumFinset n m K_deg) →ₐ[K]
      Module.End K (QExtNMDeg K n m K_deg) :=
  ((qExtNMDegTransposeEquiv (u : K) u.ne_zero n m K_deg).symm.conjAlgEquiv K).toAlgHom.comp
    (qExtNMDegDotAlgRep hq m n K_deg)

/-- The dual action is the conjugate of `qExtNMDegDotAlgRep` by the transpose. -/
theorem qExtNMDegDualDotAlgRep_apply {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (b : DotAlgRing K u (nBoundedSumFinset n m K_deg))
    (v : QExtNMDeg K n m K_deg) :
    qExtNMDegDualDotAlgRep hq n m K_deg b v =
      (qExtNMDegTransposeEquiv (u : K) u.ne_zero n m K_deg).symm
        (qExtNMDegDotAlgRep hq m n K_deg b
          (qExtNMDegTransposeEquiv (u : K) u.ne_zero n m K_deg v)) := by rfl

/-- The endomorphism `T` of the degree `d` part, written in the monomial basis, is the restriction
of the endomorphism `f` of $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$. -/
@[reducible] private def IsDegreePart (q : K) (hq : q ≠ 0) {n m d : ℕ}
    (f : Module.End K (BZExtAlg K q n m)) (T : Module.End K (QExtNMDeg K n m d)) : Prop :=
  ∀ v, ((bzExtAlgDegEquiv q hq n m d).symm (T v)).val = f ((bzExtAlgDegEquiv q hq n m d).symm v).val

/-- Restrictions to the degree `d` part of commuting endomorphisms commute. -/
private theorem IsDegreePart.commute {q : K} {hq : q ≠ 0} {n m d : ℕ}
    {f g : Module.End K (BZExtAlg K q n m)} {T T' : Module.End K (QExtNMDeg K n m d)}
    (hf : IsDegreePart q hq f T) (hg : IsDegreePart q hq g T') (h : Commute f g) :
    Commute T T' :=
  LinearMap.ext fun v ↦ (bzExtAlgDegEquiv q hq n m d).symm.injective <| Subtype.ext <| by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hf, hg, hg, hf]
    exact LinearMap.congr_fun h.eq _

/-- The restriction to the degree `d` part of the conjugate of `f` by the transpose is the
conjugate of the restriction of `f`. -/
private theorem IsDegreePart.transpose {q : K} {hq : q ≠ 0} {n m d : ℕ}
    {f : Module.End K (BZExtAlg K q m n)} {T : Module.End K (QExtNMDeg K m n d)}
    (hf : IsDegreePart q hq f T) {g : Module.End K (BZExtAlg K q n m)}
    (hg : ∀ x, g x = (bzTransposeEquiv q n m).symm (f (bzTransposeEquiv q n m x))) :
    IsDegreePart q hq g ((qExtNMDegTransposeEquiv q hq n m d).symm.conjAlgEquiv K T) := fun v ↦ by
  simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_symm, qExtNMDegTransposeEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply, bzTransposeDegEquiv_symm_coe, hf,
    bzTransposeDegEquiv_coe, hg, bzTransposeEquiv_symm]

/-- The raising operators of Lemma 4.2.3 are the restrictions of the operators $E_p$. -/
private theorem isDegreePart_qExtNMLadderE (q : K) (hq : q ≠ 0) {n m d : ℕ} (p : Fin (m - 1)) :
    IsDegreePart q hq (bzActE q hq p) (qExtNMLadderE (n := n) (K_deg := d) q p) := fun v ↦
  (bzExtAlgDegEquiv_bzActE q hq p v).symm

/-- The lowering operators of Lemma 4.2.3 are the restrictions of the operators $F_p$. -/
private theorem isDegreePart_qExtNMLadderF (q : K) (hq : q ≠ 0) {n m d : ℕ} (p : Fin (m - 1)) :
    IsDegreePart q hq (bzActF q hq p) (qExtNMLadderF (n := n) (K_deg := d) q p) := fun v ↦
  (bzExtAlgDegEquiv_bzActF q hq p v).symm

/-- The generator $E_i$ of the idempotent algebra acts in the dual action by the restriction of
the row operator $E_i$. -/
private theorem isDegreePart_dual_genE {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) (n m d : ℕ)
    (i : Fin (n - 1)) :
    IsDegreePart (u : K) u.ne_zero (bzDualE (u : K) u.ne_zero i)
      (qExtNMDegDualDotAlgRep hq n m d (DotAlgRing.genE u i)) := by
  rw [qExtNMDegDualDotAlgRep, AlgHom.comp_apply, qExtNMDegDotAlgRep_genE]
  exact (isDegreePart_qExtNMLadderE (u : K) u.ne_zero i).transpose (bzDualE_eq (u : K) u.ne_zero i)

/-- The generator $F_i$ of the idempotent algebra acts in the dual action by the restriction of
the row operator $F_i$. -/
private theorem isDegreePart_dual_genF {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) (n m d : ℕ)
    (i : Fin (n - 1)) :
    IsDegreePart (u : K) u.ne_zero (bzDualF (u : K) u.ne_zero i)
      (qExtNMDegDualDotAlgRep hq n m d (DotAlgRing.genF u i)) := by
  rw [qExtNMDegDualDotAlgRep, AlgHom.comp_apply, qExtNMDegDotAlgRep_genF]
  exact (isDegreePart_qExtNMLadderF (u : K) u.ne_zero i).transpose (bzDualF_eq (u : K) u.ne_zero i)

/-- The dual raising operator $E_i \in U_q(\mathfrak{sl}_n)$ preserves the degree, and on the
degree $d$ part it is the action of the generator $E_i$ of the idempotent algebra. -/
theorem bzExtAlgDegEquiv_bzDualE {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (i : Fin (n - 1)) (v : QExtNMDeg K n m K_deg) :
    bzDualE (u : K) u.ne_zero i
        ((bzExtAlgDegEquiv (u : K) u.ne_zero n m K_deg).symm v).val =
      ((bzExtAlgDegEquiv (u : K) u.ne_zero n m K_deg).symm
        (qExtNMDegDualDotAlgRep hq n m K_deg (DotAlgRing.genE u i) v)).val :=
  (isDegreePart_dual_genE hq n m K_deg i v).symm

/-- The dual lowering operator $F_i \in U_q(\mathfrak{sl}_n)$ preserves the degree, and on the
degree $d$ part it is the action of the generator $F_i$ of the idempotent algebra. -/
theorem bzExtAlgDegEquiv_bzDualF {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (i : Fin (n - 1)) (v : QExtNMDeg K n m K_deg) :
    bzDualF (u : K) u.ne_zero i
        ((bzExtAlgDegEquiv (u : K) u.ne_zero n m K_deg).symm v).val =
      ((bzExtAlgDegEquiv (u : K) u.ne_zero n m K_deg).symm
        (qExtNMDegDualDotAlgRep hq n m K_deg (DotAlgRing.genF u i) v)).val :=
  (isDegreePart_dual_genF hq n m K_deg i v).symm

/-- The automorphism $L_a$ of $U_q(\mathfrak{gl}_n)$ acting on rows: it multiplies the generators
$z_{a,j}$ of row `a` by $q$ and fixes the other generators (§4.2). -/
def bzDualL (q : K) (hq : q ≠ 0) {n m : ℕ} (a : Fin n) :
    BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q n m :=
  ((bzTransposeEquiv q n m).trans (bzActL q hq a)).trans (bzTransposeEquiv q n m).symm

/-- The row operator $L_a$ is the conjugate of the column operator $L_a$ by the transpose. -/
theorem bzDualL_eq (q : K) (hq : q ≠ 0) {n m : ℕ} (a : Fin n) (x : BZExtAlg K q n m) :
    bzDualL q hq a x =
      (bzTransposeEquiv q n m).symm (bzActL q hq a (bzTransposeEquiv q n m x)) := by rfl

/-- The row operator $L_a$ multiplies $z_{a,j}$ by $q$ and fixes $z_{i,j}$ for $i \ne a$. -/
@[simp] theorem bzDualL_bzGen (q : K) (hq : q ≠ 0) {n m : ℕ} (a : Fin n)
    (i : Fin n) (j : Fin m) :
    bzDualL q hq a (bzGen q i j) = (if i = a then q else 1) • bzGen q i j := by
  simp only [bzDualL_eq, bzTransposeEquiv_bzGen, bzActL_bzGen, map_smul,
    bzTransposeEquiv_symm_bzGen]

/-- The row operator $L_a$ is the rescaling of row `a` by $q$. -/
private theorem bzDualL_apply (q : K) (hq : q ≠ 0) {n m : ℕ} (a : Fin n) (x : BZExtAlg K q n m) :
    bzDualL q hq a x = bzScale q (fun i ↦ if i = a then q else 1) 1 x := by
  rw [bzDualL_eq, bzActL_apply, ← bzTransposeEquiv_bzScale, AlgEquiv.symm_apply_apply]

/-- $L_c$ multiplies the column monomial `bzCol q S j` by $q^{|S|}$ if $j = c$, and fixes it
otherwise. -/
theorem bzActL_bzCol (q : K) (hq : q ≠ 0) {n m : ℕ} (c : Fin m)
    (S : Finset (Fin n)) (j : Fin m) :
    bzActL q hq c (bzCol q S j) = (if j = c then q ^ S.card else 1) • bzCol q S j := by
  rw [bzActL_apply, bzScale_bzCol]
  split_ifs <;> simp

/-- $L_c$ multiplies the monomial $z_{S_1,1} \wedge_q \cdots \wedge_q z_{S_m,m}$ by
$q^{|S_c|}$. -/
theorem bzActL_bzTuple (q : K) (hq : q ≠ 0) {n m : ℕ} (c : Fin m)
    (S : Fin m → Finset (Fin n)) :
    bzActL q hq c (bzTuple q S) = (q ^ (S c).card) • bzTuple q S := by
  rw [bzActL_apply, bzScale_bzTuple]
  simp [Finset.prod_ite_eq']

/-- The column operators $L_c$ commute with the row operators $L_a$. -/
private theorem commute_bzActL_bzDualL (q : K) (hq : q ≠ 0) {n m : ℕ} (c : Fin m) (a : Fin n) :
    Commute (bzActL (n := n) q hq c).toLinearMap (bzDualL q hq a).toLinearMap :=
  LinearMap.ext fun x ↦ by
    simp only [mul_apply_eq_comp, AlgEquiv.toLinearMap_apply, bzActL_apply, bzDualL_apply]
    exact bzScale_comm q _ _ _ _ x

/-- The column operators $L_c$ commute with the row operators $E_i$. -/
private theorem commute_bzActL_bzDualE (q : K) (hq : q ≠ 0) {n m : ℕ} (c : Fin m)
    (i : Fin (n - 1)) : Commute (bzActL (n := n) q hq c).toLinearMap (bzDualE q hq i) :=
  LinearMap.ext fun x ↦ by
    simpa [bzActL_apply] using bzScale_bzDualE q hq i 1 _ one_ne_zero x

/-- The column operators $L_c$ commute with the row operators $F_i$. -/
private theorem commute_bzActL_bzDualF (q : K) (hq : q ≠ 0) {n m : ℕ} (c : Fin m)
    (i : Fin (n - 1)) : Commute (bzActL (n := n) q hq c).toLinearMap (bzDualF q hq i) :=
  LinearMap.ext fun x ↦ by
    simpa [bzActL_apply] using bzScale_bzDualF q hq i 1 _ one_ne_zero x

/-- The column operators $E_p$ commute with the row operators $L_a$. -/
private theorem commute_bzActE_bzDualL (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (a : Fin n) : Commute (bzActE (n := n) q hq p) (bzDualL q hq a).toLinearMap :=
  LinearMap.ext fun x ↦ by
    simpa [bzDualL_apply] using (bzScale_bzActE q hq p _ 1 one_ne_zero x).symm

/-- The column operators $F_p$ commute with the row operators $L_a$. -/
private theorem commute_bzActF_bzDualL (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (a : Fin n) : Commute (bzActF (n := n) q hq p) (bzDualL q hq a).toLinearMap :=
  LinearMap.ext fun x ↦ by
    simpa [bzDualL_apply] using (bzScale_bzActF q hq p _ 1 one_ne_zero x).symm

/-- The diagonal operator on the degree `d` part multiplying the basis monomial
$z_{S_1,1} \wedge_q \cdots \wedge_q z_{S_m,m}$ by $q^{|S_c|}$. -/
private def qExtNMColScale (q : K) {n m d : ℕ} (c : Fin m) : Module.End K (QExtNMDeg K n m d) :=
  Finsupp.lsum K fun S ↦ q ^ (S.val c).card • Finsupp.lsingle S

private theorem qExtNMColScale_single (q : K) {n m d : ℕ} (c : Fin m)
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = d}) (r : K) :
    qExtNMColScale q c (Finsupp.single S r) = q ^ (S.val c).card • Finsupp.single S r := by
  simp [qExtNMColScale]

private theorem qExtNMColScale_apply (q : K) {n m d : ℕ} (c : Fin m) (v : QExtNMDeg K n m d)
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = d}) :
    qExtNMColScale q c v S = q ^ (S.val c).card * v S := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb, Finsupp.add_apply, mul_add]
  | single U r =>
    rw [qExtNMColScale_single, Finsupp.smul_apply, smul_eq_mul]
    by_cases hU : U = S
    · rw [hU]
    · simp [hU]

/-- The weight projection keeps the coefficients of the monomials of the given weight. -/
private theorem qExtNMWeightProj_apply {n m d : ℕ} (ν : GlWeight m) (v : QExtNMDeg K n m d)
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = d}) :
    qExtNMWeightProj ν v S = if (fun j : Fin m ↦ ((S.val j).card : ℤ)) = ν then v S else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb, Finsupp.add_apply, ite_add_zero]
  | single U r =>
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, qExtNMWeightProj_single]
    by_cases hU : U = S
    · subst hU; split_ifs <;> simp
    · split_ifs <;> simp [hU]

/-- The diagonal operator `qExtNMColScale q c` is the restriction of $L_c$. -/
private theorem isDegreePart_qExtNMColScale (q : K) (hq : q ≠ 0) {n m d : ℕ} (c : Fin m) :
    IsDegreePart q hq (bzActL (n := n) q hq c).toLinearMap (qExtNMColScale (d := d) q c) :=
  fun v ↦ LinearMap.congr_fun
    (f := (BZExtAlgDeg q n m d).subtype ∘ₗ (bzExtAlgDegEquiv q hq n m d).symm.toLinearMap ∘ₗ
      qExtNMColScale q c)
    (g := (bzActL q hq c).toLinearMap ∘ₗ (BZExtAlgDeg q n m d).subtype ∘ₗ
      (bzExtAlgDegEquiv q hq n m d).symm.toLinearMap)
    (Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring <| by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
        Submodule.subtype_apply, AlgEquiv.toLinearMap_apply, qExtNMColScale_single, map_smul,
        bzExtAlgDegEquiv_symm_single, bzActL_bzTuple]) v

/-- The weight spaces of the degree `d` part are the joint eigenspaces of the operators $L_c$:
for generic $q$, an endomorphism commuting with all $L_c$ commutes with the weight projections. -/
private theorem commute_qExtNMWeightProj {q : K} (hq_inj : ∀ a b : ℕ, q ^ a = q ^ b → a = b)
    {n m d : ℕ} (T : Module.End K (QExtNMDeg K n m d))
    (h : ∀ c : Fin m, Commute (qExtNMColScale q c) T) (ν : GlWeight m) :
    Commute (qExtNMWeightProj ν) T := by
  have hweight : ∀ S S', T (Finsupp.single S 1) S' ≠ 0 →
      (fun j : Fin m ↦ ((S'.val j).card : ℤ)) = fun j : Fin m ↦ ((S.val j).card : ℤ) := by
    intro S S' hne
    funext c
    have hc := DFunLike.congr_fun (LinearMap.congr_fun (h c).eq (Finsupp.single S 1)) S'
    rw [mul_apply_eq_comp, mul_apply_eq_comp, qExtNMColScale_apply, qExtNMColScale_single,
      map_smul, Finsupp.smul_apply, smul_eq_mul] at hc
    exact congrArg Nat.cast (hq_inj _ _ (mul_right_cancel₀ hne hc))
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring (Finsupp.ext fun S' ↦ ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
    qExtNMWeightProj_apply, qExtNMWeightProj_single]
  by_cases h0 : T (Finsupp.single S 1) S' = 0
  · split_ifs <;> simp [h0]
  · rw [hweight S S' h0]
    split_ifs <;> simp

/-- For generic $q$, the restriction to the degree $d$ part of an endomorphism commuting with the
row operators $L_a$, $E_i$, $F_i$ commutes with the dual action of the idempotent algebra. -/
private theorem IsDegreePart.commute_dual {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {n m d : ℕ} {f : Module.End K (BZExtAlg K (u : K) n m)} {T : Module.End K (QExtNMDeg K n m d)}
    (hT : IsDegreePart (u : K) u.ne_zero f T)
    (hL : ∀ a, Commute f (bzDualL (u : K) u.ne_zero a).toLinearMap)
    (hE : ∀ i, Commute f (bzDualE (u : K) u.ne_zero i))
    (hF : ∀ i, Commute f (bzDualF (u : K) u.ne_zero i))
    (b : DotAlgRing K u (nBoundedSumFinset n m d)) :
    Commute T (qExtNMDegDualDotAlgRep hq.sub_inv_ne_zero n m d b) := by
  have hq0 : (u : K) ≠ 0 := u.ne_zero
  refine (DotAlgRing.commute_map _ T (fun η ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) b).symm
  · -- The dual idempotents are the conjugates of the weight projections, which are spectral
    -- projections of the conjugates of the row operators `L_a`.
    obtain ⟨T', rfl⟩ :=
      ((qExtNMDegTransposeEquiv (u : K) hq0 n m d).symm.conjAlgEquiv K).surjective T
    rw [qExtNMDegDualDotAlgRep, AlgHom.comp_apply, qExtNMDegDotAlgRep_idemp]
    refine (commute_qExtNMWeightProj (fun _ _ h ↦ hq.pow_injective h) T' (fun a ↦ ?_) η.val).map _
    exact Commute.of_map (AlgEquiv.injective _)
      (((isDegreePart_qExtNMColScale (u : K) hq0 a).transpose
        (bzDualL_eq (u : K) hq0 a)).commute hT (hL a).symm)
  · exact (isDegreePart_dual_genE hq.sub_inv_ne_zero n m d i).commute hT (hE i).symm
  · exact (isDegreePart_dual_genF hq.sub_inv_ne_zero n m d i).commute hT (hF i).symm

/-- For generic $q$, the action of the idempotent form of $U_q(\mathfrak{gl}_m)$ on
$\bigwedge_q^d(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ commutes with the dual action of the
idempotent form of $U_q(\mathfrak{gl}_n)$ (§4.2; these are the two commuting actions of
Theorem 4.2.2, `th:qSkewHowe`). -/
theorem qExtNMDegDotAlgRep_comm_dual {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (n m K_deg : ℕ)
    (a : DotAlgRing K u (nBoundedSumFinset m n K_deg))
    (b : DotAlgRing K u (nBoundedSumFinset n m K_deg)) :
    qExtNMDegDotAlgRep hq.sub_inv_ne_zero n m K_deg a *
        qExtNMDegDualDotAlgRep hq.sub_inv_ne_zero n m K_deg b =
      qExtNMDegDualDotAlgRep hq.sub_inv_ne_zero n m K_deg b *
        qExtNMDegDotAlgRep hq.sub_inv_ne_zero n m K_deg a := by
  have hq0 : (u : K) ≠ 0 := u.ne_zero
  refine (DotAlgRing.commute_map _ _ (fun ν ↦ ?_) (fun p ↦ ?_) (fun p ↦ ?_) a).eq
  · rw [qExtNMDegDotAlgRep_idemp]
    exact commute_qExtNMWeightProj (fun _ _ h ↦ hq.pow_injective h) _ (fun c ↦
      (isDegreePart_qExtNMColScale (u : K) hq0 c).commute_dual hq
        (commute_bzActL_bzDualL _ hq0 c) (commute_bzActL_bzDualE _ hq0 c)
        (commute_bzActL_bzDualF _ hq0 c) b) ν.val
  · rw [qExtNMDegDotAlgRep_genE]
    exact (isDegreePart_qExtNMLadderE (u : K) hq0 p).commute_dual hq
      (commute_bzActE_bzDualL _ hq0 p) (bzActE_comm_dualE _ hq0 p) (bzActE_comm_dualF _ hq0 p) b
  · rw [qExtNMDegDotAlgRep_genF]
    exact (isDegreePart_qExtNMLadderF (u : K) hq0 p).commute_dual hq
      (commute_bzActF_bzDualL _ hq0 p) (bzActF_comm_dualE _ hq0 p) (bzActF_comm_dualF _ hq0 p) b

end DualAction

/-! ### The truncated idempotent algebra as a product of matrix algebras -/

section TransposeWeightsAndDim

open DotAlgRing

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ### The transpose of a dominant weight -/

/-- The transpose (conjugate partition) $\mu^t$ of a weight $\mu$ of $\mathfrak{gl}_m$, as a
weight of $\mathfrak{gl}_n$: $(\mu^t)_i = \#\{j : i < \mu_j\}$ (Theorem 4.2.2(3)). -/
def transposeWeight (m n : ℕ) (μ : GlWeight m) : GlWeight n :=
  fun i ↦ ((Finset.univ.filter fun j : Fin m ↦ (i.val : ℤ) < μ j).card : ℤ)

/-- The entries of the transpose: $(\mu^t)_i = \#\{j : i < \mu_j\}$. -/
theorem transposeWeight_apply (m n : ℕ) (μ : GlWeight m) (i : Fin n) :
    transposeWeight m n μ i =
      ((Finset.univ.filter fun j : Fin m ↦ (i.val : ℤ) < μ j).card : ℤ) := by rfl

/-- The transpose of any weight is dominant. -/
theorem isDominant_transposeWeight {m n : ℕ} (μ : GlWeight m) :
    IsDominant (transposeWeight m n μ) := by
  intro i
  simp only [transposeWeight, Nat.cast_le]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

/-- The transpose of a weight of $\mathfrak{gl}_m$ is $m$-bounded. -/
theorem isNBounded_transposeWeight {m n : ℕ} (μ : GlWeight m) :
    IsNBounded m (transposeWeight m n μ) := fun i ↦ by
  refine ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr ?_⟩
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- For $0 \le a \le n$ there are $a$ elements of $\{0, \dots, n - 1\}$ below $a$. -/
lemma card_filter_natCast_lt {n : ℕ} {a : ℤ} (h0 : 0 ≤ a) (hn : a ≤ n) :
    ((Finset.univ.filter fun i : Fin n ↦ (i.val : ℤ) < a).card : ℤ) = a := by
  rw [Finset.filter_congr (q := fun i : Fin n ↦ i.val < a.toNat) fun i _ ↦ by omega,
    Fin.card_filter_val_lt]
  omega

/-- The transpose of an $n$-bounded weight has the same sum. -/
theorem weightSum_transposeWeight {m n : ℕ} {μ : GlWeight m} (hb : IsNBounded n μ) :
    weightSum (transposeWeight m n μ) = weightSum μ := by
  simp only [weightSum, transposeWeight, ← Nat.cast_sum, Finset.card_filter]
  rw [Finset.sum_comm, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.card_filter]
  exact card_filter_natCast_lt (hb j).left (hb j).right

/-- The transpose of a dominant $n$-bounded weight of $\mathfrak{gl}_m$ of sum $d$ is a dominant
$m$-bounded weight of $\mathfrak{gl}_n$ of sum $d$. -/
theorem transposeWeight_mem_filter {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    transposeWeight m n μ.val ∈ (nBoundedSumFinset n m K_deg).filter IsDominant := by
  have hμ := mem_nBoundedSumFinset.mp (Finset.mem_filter.mp μ.property).left
  rw [Finset.mem_filter, mem_nBoundedSumFinset]
  exact ⟨⟨isNBounded_transposeWeight μ.val, (weightSum_transposeWeight hμ.left).trans hμ.right⟩,
    isDominant_transposeWeight μ.val⟩

/-- For a dominant weight $\mu$, the cell $(j, i)$ lies in the diagram of $\mu^t$ exactly when
the cell $(i, j)$ lies in the diagram of $\mu$. -/
private lemma lt_transposeWeight_iff {m n : ℕ} {μ : GlWeight m} (hdom : IsDominant μ)
    (i : Fin n) (j : Fin m) : (j.val : ℤ) < transposeWeight m n μ i ↔ (i.val : ℤ) < μ j := by
  rw [transposeWeight_apply, Nat.cast_lt]
  constructor
  · intro hlt
    by_contra hle
    have hsub : (Finset.univ.filter fun j' : Fin m ↦ (i.val : ℤ) < μ j') ⊆ Finset.Iio j := by
      intro j' hj'
      rw [Finset.mem_filter] at hj'
      rw [Finset.mem_Iio]
      by_contra hge
      have := isDominant_antitone hdom (not_lt.mp hge)
      omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro hlt
    have hsub : Finset.Iic j ⊆ Finset.univ.filter fun j' : Fin m ↦ (i.val : ℤ) < μ j' := by
      intro j' hj'
      have := isDominant_antitone hdom (Finset.mem_Iic.mp hj')
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

/-- Transposing twice returns a dominant $n$-bounded weight. -/
theorem transposeWeight_involutive {m n : ℕ} {μ : GlWeight m} (hdom : IsDominant μ)
    (hb : IsNBounded n μ) :
    transposeWeight n m (transposeWeight m n μ) = μ := by
  funext j
  rw [transposeWeight_apply, Finset.filter_congr fun i _ ↦ lt_transposeWeight_iff hdom i j]
  exact card_filter_natCast_lt (hb j).left (hb j).right

/-- The transpose $\mu \mapsto \mu^t$ as a bijection between the dominant $n$-bounded weights of
$\mathfrak{gl}_m$ of sum $d$ and the dominant $m$-bounded weights of $\mathfrak{gl}_n$ of sum $d$,
the index sets of the two sides of the decomposition of Theorem 4.2.2(3). -/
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

/-- `transposeWeightEquiv` is `transposeWeight` on the underlying weights. -/
@[simp] theorem transposeWeightEquiv_coe (m n K_deg : ℕ)
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    (transposeWeightEquiv m n K_deg μ).val = transposeWeight m n μ.val := by rfl

/-! ### The dimension count of quantum skew Howe duality -/

/-- The weight of $\mathfrak{gl}_m$ given by the first $m$ row lengths of a Young diagram. -/
private def rowLenWeight (m : ℕ) (D : YoungDiagram) : GlWeight m :=
  fun j ↦ (D.rowLen j.val : ℤ)

private lemma isDominant_rowLenWeight (m : ℕ) (D : YoungDiagram) :
    IsDominant (rowLenWeight m D) := fun i ↦
  Int.ofNat_le.mpr (D.rowLen_anti i.val (i.val + 1) (Nat.le_succ _))

private lemma weightSum_rowLenWeight {m : ℕ} {D : YoungDiagram} (hD : D.colLen 0 ≤ m) :
    weightSum (rowLenWeight m D) = D.card := by
  simp only [weightSum, rowLenWeight, ← Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ D.rowLen k) m,
    ← YoungDiagram.card_eq_sum_range_rowLen _ hD]

/-- A Young diagram with at most `m` rows is determined by its first `m` row lengths. -/
private lemma eq_of_rowLenWeight_eq {m : ℕ} {D D' : YoungDiagram} (hD : D.colLen 0 ≤ m)
    (hD' : D'.colLen 0 ≤ m) (h : rowLenWeight m D = rowLenWeight m D') : D = D' := by
  refine YoungDiagram.rowLen_injective (funext fun k ↦ ?_)
  by_cases hk : k < m
  · exact Int.ofNat.inj (congrFun h ⟨k, hk⟩)
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hD.trans (not_lt.mp hk)),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hD'.trans (not_lt.mp hk))]

/-- The transpose of the weight of a Young diagram is the weight of the transposed diagram. -/
private lemma transposeWeight_rowLenWeight {m : ℕ} (n : ℕ) {D : YoungDiagram}
    (hD : D.colLen 0 ≤ m) :
    transposeWeight m n (rowLenWeight m D) = rowLenWeight n D.transpose := by
  funext i
  rw [transposeWeight_apply, rowLenWeight, YoungDiagram.rowLen_transpose,
    Finset.filter_congr (q := fun j : Fin m ↦ j.val < D.colLen i.val) fun j _ ↦ by
      rw [rowLenWeight, Nat.cast_lt, ← YoungDiagram.mem_iff_lt_rowLen,
        YoungDiagram.mem_iff_lt_colLen],
    Fin.card_filter_val_lt, min_eq_right ((D.colLen_anti 0 i.val (Nat.zero_le _)).trans hD)]

/-- A dominant nonnegative weight is the weight of the Young diagram with its entries as row
lengths. -/
private lemma rowLenWeight_ofRowLensFin {m : ℕ} {μ : GlWeight m}
    (hanti : Antitone fun j : Fin m ↦ (μ j).toNat) (hnonneg : ∀ j, 0 ≤ μ j) :
    rowLenWeight m (YoungDiagram.ofRowLensFin (fun j : Fin m ↦ (μ j).toNat) hanti) = μ :=
  funext fun j ↦ by
    rw [rowLenWeight, YoungDiagram.rowLen_ofRowLensFin, Int.toNat_of_nonneg (hnonneg j)]

/-- Every dominant $n$-bounded weight of $\mathfrak{gl}_m$ of sum $d$ is the weight of a Young
diagram with $d$ cells, at most $m$ rows and at most $n$ columns. -/
private lemma exists_rowLenWeight_eq {m n d : ℕ} {μ : GlWeight m}
    (hμ : μ ∈ (nBoundedSumFinset m n d).filter IsDominant) :
    ∃ D : YoungDiagram, D.card = d ∧ D.colLen 0 ≤ m ∧ D.rowLen 0 ≤ n ∧ rowLenWeight m D = μ := by
  obtain ⟨hμS, hdom⟩ := Finset.mem_filter.mp hμ
  obtain ⟨hb, hsum⟩ := mem_nBoundedSumFinset.mp hμS
  have hanti : Antitone fun j : Fin m ↦ (μ j).toNat := fun _ _ h ↦
    Int.toNat_le_toNat (isDominant_antitone hdom h)
  have hD := rowLenWeight_ofRowLensFin hanti fun j ↦ (hb j).left
  have hcol := YoungDiagram.colLen_zero_ofRowLensFin_le _ hanti
  refine ⟨_, ?_, hcol, ?_, hD⟩
  · exact Int.ofNat.inj
      ((weightSum_rowLenWeight hcol).symm.trans ((congrArg weightSum hD).trans hsum))
  · by_cases hm : 0 < m
    · have h0 : ((YoungDiagram.rowLen _ 0 : ℕ) : ℤ) = μ ⟨0, hm⟩ := congrFun hD ⟨0, hm⟩
      have := (hb ⟨0, hm⟩).right
      omega
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans (not_lt.mp hm))]
      exact Nat.zero_le n

private lemma ofPartition_conjugate_eq_transpose {d : ℕ} (P : d.Partition) :
    YoungDiagram.ofPartition P.conjugate = (YoungDiagram.ofPartition P).transpose :=
  YoungDiagram.ofPartition_toPartition _

/-- The Weyl module of a Young diagram with at most $m$ rows has the dimension of the irreducible
$\mathfrak{gl}_m(\mathbb{C})$-module whose highest weight is given by the row lengths. -/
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

/-- For transcendental $q$, the irreducible module `dotAlgIrred` whose highest weight is given by
the row lengths of a Young diagram with at most $m$ rows has the dimension of the Weyl module of
that diagram. -/
private lemma finrank_dotAlgIrred_eq_weylModuleOfShape {K : Type u} [Field K] [CharZero K]
    {u : Kˣ} (hq : Transcendental ℚ (u : K)) {m : ℕ} {μ : GlWeight m}
    {D : YoungDiagram} (hD : D.colLen 0 ≤ m) (hμ : μ = rowLenWeight m D) :
    Module.finrank K (dotAlgIrred K u μ) =
      Module.finrank ℂ (weylModuleOfShape ℂ m D).toSubmodule := by
  subst hμ
  rw [finrank_weylModuleOfShape_eq_glIrreducible D hD,
    finrank_dotAlgIrred_eq_glIrreducible hq _ (isDominant_rowLenWeight m D) fun j ↦
      Int.natCast_nonneg _]
  rfl

/-- For transcendental $q$, the irreducible module `dotAlgIrred` of a dominant nonnegative highest
weight is nonzero. -/
theorem finrank_dotAlgIrred_pos {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ)
    (hnonneg : ∀ j : Fin m, 0 ≤ μ j) :
    0 < Module.finrank K (dotAlgIrred K u μ) := by
  have hanti : Antitone fun j : Fin m ↦ (μ j).toNat := fun _ _ h ↦
    Int.toNat_le_toNat (isDominant_antitone hdom h)
  have hcol := YoungDiagram.colLen_zero_ofRowLensFin_le _ hanti
  rw [finrank_dotAlgIrred_eq_weylModuleOfShape hq hcol
    (rowLenWeight_ofRowLensFin hanti hnonneg).symm]
  have := TauCeti.nontrivial_weylModuleOfShape ℂ m _ hcol
  exact Module.finrank_pos

/-- The dimension count behind Theorem 4.2.2(3) (`th:qSkewHowe`), for transcendental $q$:
$\binom{mn}{d} = \sum_\mu \dim V_m(\mu) \dim V_n(\mu^t)$, the sum over the dominant $n$-bounded
weights $\mu$ of $\mathfrak{gl}_m$ of sum $d$. -/
theorem sum_finrank_dotAlgIrred_mul_transpose {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m n K_deg : ℕ) :
    (m * n).choose K_deg =
      ∑ μ : (nBoundedSumFinset m n K_deg).filter IsDominant,
        Module.finrank K (dotAlgIrred K u μ.val) *
          Module.finrank K (dotAlgIrred K u (transposeWeight m n μ.val)) := by
  rw [TauCeti.choose_mul_eq_sum_finrank_weylModuleOfShape_conjugate m n K_deg]
  -- Partitions of `d` inside the `m × n` rectangle correspond to the weights `μ` by row lengths.
  let toW : {P : K_deg.Partition // (YoungDiagram.ofPartition P).colLen 0 ≤ m ∧
        (YoungDiagram.ofPartition P.conjugate).colLen 0 ≤ n} →
      (nBoundedSumFinset m n K_deg).filter IsDominant := fun P ↦
    ⟨rowLenWeight m (YoungDiagram.ofPartition P.val), by
      rw [Finset.mem_filter, mem_nBoundedSumFinset, weightSum_rowLenWeight P.property.left,
        YoungDiagram.card_ofPartition]
      refine ⟨⟨fun j ↦ ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr ?_⟩, rfl⟩,
        isDominant_rowLenWeight m _⟩
      have h := P.property.right
      rw [ofPartition_conjugate_eq_transpose, YoungDiagram.colLen_transpose] at h
      exact ((YoungDiagram.ofPartition P.val).rowLen_anti 0 j.val (Nat.zero_le _)).trans h⟩
  have hbij : Function.Bijective toW := by
    refine ⟨fun P₁ P₂ h ↦ Subtype.ext (YoungDiagram.ofPartition_injective
      (eq_of_rowLenWeight_eq P₁.property.left P₂.property.left (congrArg Subtype.val h))),
      fun μ ↦ ?_⟩
    obtain ⟨D, hcard, hcol, hrow, hD⟩ := exists_rowLenWeight_eq μ.property
    have hP : YoungDiagram.ofPartition (D.toPartition hcard) = D :=
      YoungDiagram.ofPartition_toPartition hcard
    refine ⟨⟨D.toPartition hcard, hP.symm ▸ hcol, ?_⟩, Subtype.ext ?_⟩
    · rwa [ofPartition_conjugate_eq_transpose, hP, YoungDiagram.colLen_transpose]
    · exact (congrArg (rowLenWeight m) hP).trans hD
  refine Fintype.sum_equiv (Equiv.ofBijective toW hbij) _ _ fun P ↦ ?_
  rw [Equiv.ofBijective_apply,
    finrank_dotAlgIrred_eq_weylModuleOfShape hq P.property.left rfl,
    finrank_dotAlgIrred_eq_weylModuleOfShape hq P.property.right
      (by rw [ofPartition_conjugate_eq_transpose]
          exact transposeWeight_rowLenWeight n P.property.left)]

end TransposeWeightsAndDim

end Papers.arxiv_1210_6437
