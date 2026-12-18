/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweDual

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.SimpleModule.Basic
import Papers.arxiv_1210_6437.SplitSemisimple
import TauCeti.Algebra.CentralSimple.End

/-!
# The bimodule decomposition: Theorem 4.2.2(2) and (3) (`th:qSkewHowe`)

For Theorem 4.2.2 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality*
(`arXiv:1210.6437v4`), over a field `K` of characteristic zero with a transcendental parameter
`u : Kˣ` and for $0 \le K \le mn$:

* `skewHoweHWVec μ`: the monomial of $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ which
  is a highest weight vector of weight $\mu$ for $\mathfrak{gl}_m$
  (`qExtNMDegDotAlgRep_idemp_hwVec`, `qExtNMDegDotAlgRep_genE_hwVec`) and of weight $\mu^t$ for
  $\mathfrak{gl}_n$ (`qExtNMDegDualDotAlgRep_idemp_hwVec`, `qExtNMDegDualDotAlgRep_genE_hwVec`).
* `centralIdemp_apply_hwVec`, `centralIdemp_apply_hwVec_of_ne`: in any module over the presented
  algebra, a highest weight vector of weight $\mu$ is fixed by the central idempotent of the block
  $\mu$ and killed by the central idempotents of the other blocks.
* `exists_quantumSkewHowe_bimodule_equiv`: Theorem 4.2.2(3), the decomposition
  $\bigoplus_\mu V_m(\mu) \otimes V_n(\mu^t)$ as a module over the presented algebras of
  $\mathfrak{gl}_m$ and $\mathfrak{gl}_n$.
* `quantumSkewHoweDoubleCentralizerA`: Theorem 4.2.2(2) for these two algebras.

The general statements about commuting actions of split semisimple algebras used in the proofs are
in `SplitSemisimple.lean` and `DotAlgWedderburn.lean`.
-/

public noncomputable section

open scoped BigOperators DirectSum TensorProduct
open Finset TauCeti PaperLib.DrinfeldJimbo.TypeA
open HeckeAlgebra (sub_inv_ne_zero_of_transcendental)

namespace Papers.arxiv_1210_6437

universe u

open DotAlgRing

/-! ### The highest weight vectors `skewHoweHWVec μ` -/

/-- The tuple of initial segments $S_j = \{0, 1, \dots, \mu_j - 1\}$ of a dominant $n$-bounded
weight $\mu$ of $\mathfrak{gl}_m$ with sum $K$: the Young diagram of $\mu$, read by columns of
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$. -/
def skewHoweHWTuple {m n K_deg : ℕ} (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg} :=
  ⟨fun j ↦ Finset.univ.filter fun i : Fin n ↦ (i.val : ℤ) < μ.val j, by
    have hμ := mem_nBoundedSumFinset.mp (Finset.mem_filter.mp μ.property).left
    have h : (∑ j : Fin m,
        ((Finset.univ.filter fun i : Fin n ↦ (i.val : ℤ) < μ.val j).card : ℤ)) = K_deg :=
      (Finset.sum_congr rfl fun j _ ↦
        card_filter_natCast_lt (hμ.left j).left (hμ.left j).right).trans hμ.right
    exact_mod_cast h⟩

private lemma mem_skewHoweHWTuple {m n K_deg : ℕ}
    {μ : (nBoundedSumFinset m n K_deg).filter IsDominant} {j : Fin m} {i : Fin n} :
    i ∈ (skewHoweHWTuple μ).val j ↔ (i.val : ℤ) < μ.val j := by
  simp [skewHoweHWTuple]

private lemma card_skewHoweHWTuple {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    (fun j : Fin m ↦ (((skewHoweHWTuple μ).val j).card : ℤ)) = μ.val :=
  funext fun j ↦
    have hμ := (mem_nBoundedSumFinset.mp (Finset.mem_filter.mp μ.property).left).left j
    card_filter_natCast_lt hμ.left hμ.right

/-- The monomial basis vector $v_\mu$ of $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$
indexed by the Young diagram of a dominant $n$-bounded weight $\mu$ of sum $K$. It is a highest
weight vector of weight $\mu$ for $\mathfrak{gl}_m$ and of weight $\mu^t$ for $\mathfrak{gl}_n$
(proof of Theorem 4.2.2). -/
def skewHoweHWVec (K : Type u) [Field K] {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    QExtNMDeg K n m K_deg :=
  Finsupp.single (skewHoweHWTuple μ) 1

/-- The vector $v_\mu$ is nonzero. -/
theorem skewHoweHWVec_ne_zero (K : Type u) [Field K] {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    skewHoweHWVec K μ ≠ 0 :=
  Finsupp.single_ne_zero.mpr one_ne_zero

/-- The vector $v_\mu$ has weight $\mu$ for $\mathfrak{gl}_m$: it is fixed by the idempotent
$1_\mu$. -/
theorem qExtNMDegDotAlgRep_idemp_hwVec {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    qExtNMDegDotAlgRep hq n m K_deg
        (DotAlgRing.idemp u ⟨μ.val, (Finset.mem_filter.mp μ.property).left⟩)
        (skewHoweHWVec K μ) =
      skewHoweHWVec K μ := by
  simp [skewHoweHWVec, qExtNMWeightProj_single, card_skewHoweHWTuple]

/-- The vector $v_\mu$ is killed by the raising operators $E_p$ of $\mathfrak{gl}_m$: column
$p + 1$ of the Young diagram of $\mu$ is contained in column $p$. -/
theorem qExtNMDegDotAlgRep_genE_hwVec {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) (p : Fin (m - 1)) :
    qExtNMDegDotAlgRep hq n m K_deg (DotAlgRing.genE u p) (skewHoweHWVec K μ) = 0 := by
  simp only [qExtNMDegDotAlgRep_genE, skewHoweHWVec,
    qExtNMLadderE_single _ p (p0 := ⟨p.val, by omega⟩) (p1 := ⟨p.val + 1, by omega⟩) rfl rfl]
  rw [Finset.sum_eq_zero, smul_zero]
  intro r _
  have hr : r.val ∈ (skewHoweHWTuple μ).val ⟨p.val, by omega⟩ := mem_skewHoweHWTuple.mpr
    ((mem_skewHoweHWTuple.mp r.property).trans_le ((Finset.mem_filter.mp μ.property).right p))
  simp [hr]

/-! ### The row operators on the monomial of a Young diagram -/

/-- The column monomial of the initial segment $\{0, \dots, k\}$ begins with $z_{k,j}$. -/
private lemma bzCol_filter_val_lt_succ {K : Type u} [Field K] (q : K) {n m k : ℕ} (hk : k < n)
    (j : Fin m) :
    bzCol (K := K) q (Finset.univ.filter fun a : Fin n ↦ a.val < k + 1) j =
      bzGen q ⟨k, hk⟩ j * bzCol q (Finset.univ.filter fun a : Fin n ↦ a.val < k) j := by
  have hins : (Finset.univ.filter fun a : Fin n ↦ a.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun a : Fin n ↦ a.val < k) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [bzCol_eq, bzCol_eq, hins, Finset.sort_insert (· ≥ ·) (fun b hb ↦ ?_) (by simp), List.map_cons,
    List.prod_cons]
  exact Fin.le_def.mpr (Finset.mem_filter.mp hb).right.le

/-- The row operator $E_i$ kills the column monomial of an initial segment. -/
private lemma bzDualE_bzCol_filter_val_lt {K : Type u} [Field K] (q : K) (hq : q ≠ 0) {n m : ℕ}
    (i : Fin (n - 1)) {k : ℕ} (hk : k ≤ n) (j : Fin m) :
    bzDualE q hq i (bzCol (K := K) q (Finset.univ.filter fun a : Fin n ↦ a.val < k) j) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bzCol_filter_val_lt_succ q hk, bzDualE_mul, ih (Nat.le_of_succ_le hk), mul_zero, add_zero,
      bzDualE_bzGen]
    split_ifs with h
    · -- `k = i + 1`, and the next factor is `z_{i,j}`, whose square vanishes.
      obtain rfl : k = i.val + 1 := congrArg Fin.val h
      rw [bzCol_filter_val_lt_succ q (by omega), map_mul, bzDualK_bzGen, smul_mul_assoc,
        mul_smul_comm, ← mul_assoc, bzGen_sq_zero, zero_mul, smul_zero]
    · exact zero_mul _

/-- The row operator $E_i$ kills a monomial all of whose column monomials it kills. -/
private lemma bzDualE_bzTuple_eq_zero {K : Type u} [Field K] (q : K) (hq : q ≠ 0) {n m : ℕ}
    (i : Fin (n - 1)) (S : Fin m → Finset (Fin n))
    (h : ∀ j, bzDualE q hq i (bzCol (K := K) q (S j) j) = 0) :
    bzDualE q hq i (bzTuple (K := K) q S) = 0 := by
  rw [bzTuple_eq]
  induction List.finRange m with
  | nil => simp
  | cons j js ih => rw [List.map_cons, List.prod_cons, bzDualE_mul, ih, h, zero_mul, mul_zero,
      add_zero]

private lemma bzDualL_bzCol {K : Type u} [Field K] (q : K) (hq : q ≠ 0) {n m : ℕ}
    (a : Fin n) (S : Finset (Fin n)) (j : Fin m) :
    bzDualL q hq a (bzCol (K := K) q S j) = (if a ∈ S then q else 1) • bzCol q S j := by
  have h : (bzDualL q hq a ∘ fun x ↦ bzGen (K := K) q x j) =
      fun x ↦ (if x = a then q else 1) • bzGen q x j := funext fun x ↦ bzDualL_bzGen q hq a x j
  rw [bzCol_eq, map_list_prod, List.map_map, h, list_prod_map_smul,
    ← List.prod_toFinset _ (Finset.sort_nodup S (· ≥ ·)), Finset.sort_toFinset,
    Finset.prod_ite_eq']

/-- The row operator $L_a$ multiplies a monomial by $q$ to the number of its columns containing
`a`. -/
private lemma bzDualL_bzTuple {K : Type u} [Field K] (q : K) (hq : q ≠ 0) {n m : ℕ}
    (a : Fin n) (S : Fin m → Finset (Fin n)) :
    bzDualL q hq a (bzTuple (K := K) q S) =
      (q ^ (Finset.univ.filter fun j : Fin m ↦ a ∈ S j).card) • bzTuple q S := by
  have h : (bzDualL q hq a ∘ fun j ↦ bzCol (K := K) q (S j) j) =
      fun j ↦ (if a ∈ S j then q else 1) • bzCol q (S j) j :=
    funext fun j ↦ bzDualL_bzCol q hq a (S j) j
  rw [bzTuple_eq, map_list_prod, List.map_map, h, list_prod_map_smul, ← Fin.prod_univ_def,
    Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The vector $v_\mu$ is killed by the raising operators $E_i$ of $\mathfrak{gl}_n$. -/
theorem qExtNMDegDualDotAlgRep_genE_hwVec {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) (i : Fin (n - 1)) :
    qExtNMDegDualDotAlgRep hq n m K_deg (DotAlgRing.genE u i) (skewHoweHWVec K μ) = 0 := by
  apply (bzExtAlgDegEquiv (K := K) (u : K) u.ne_zero n m K_deg).symm.injective
  apply Subtype.ext
  rw [map_zero, Submodule.coe_zero, ← bzExtAlgDegEquiv_bzDualE hq n m K_deg i,
    skewHoweHWVec, bzExtAlgDegEquiv_symm_single]
  refine bzDualE_bzTuple_eq_zero _ _ i _ fun j ↦ ?_
  have hμ := (mem_nBoundedSumFinset.mp (Finset.mem_filter.mp μ.property).left).left j
  have hcol : (skewHoweHWTuple μ).val j =
      Finset.univ.filter fun a : Fin n ↦ a.val < (μ.val j).toNat := by
    ext a
    simp only [mem_skewHoweHWTuple, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hcol]
  exact bzDualE_bzCol_filter_val_lt _ _ i (by omega) j

/-- For generic $q$, a vector of the degree $d$ part on which every column operator $L_c$ acts by
$q^{\nu_c}$ has weight $\nu$. -/
private lemma qExtNMWeightProj_eq_self_of_bzActL {K : Type u} [Field K] {q : K} (hq : q ≠ 0)
    (hinj : ∀ a b : ℕ, q ^ a = q ^ b → a = b) {n m d : ℕ} (ν : GlWeight m) (hν : ∀ c, 0 ≤ ν c)
    (w : QExtNMDeg K n m d)
    (h : ∀ c : Fin m, bzActL q hq c ((bzExtAlgDegEquiv q hq n m d).symm w).val =
      q ^ (ν c).toNat • ((bzExtAlgDegEquiv q hq n m d).symm w).val) :
    qExtNMWeightProj ν w = w := by
  let e := bzExtAlgDegEquiv (K := K) q hq n m d
  have hcoeff : ∀ (c : Fin m) T, q ^ (T.val c).card * w T = q ^ (ν c).toNat * w T := by
    intro c T
    -- The diagonal operator multiplying the basis monomial `U` by `q ^ |U c|` is `L_c`.
    let D : QExtNMDeg K n m d →ₗ[K] QExtNMDeg K n m d :=
      Finsupp.lsum K fun U ↦ q ^ (U.val c).card • Finsupp.lsingle U
    have hD : ∀ x, (e.symm (D x)).val = bzActL q hq c (e.symm x).val := by
      intro x
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
      | single U r =>
        have hr : Finsupp.single U r = r • Finsupp.single U (1 : K) := by simp
        have hDU : D (Finsupp.single U 1) = q ^ (U.val c).card • Finsupp.single U 1 := by
          simp [D]
        simp only [hr, map_smul, Submodule.coe_smul, hDU, e, bzExtAlgDegEquiv_symm_single,
          bzActL_bzTuple]
    have hDw : D w = q ^ (ν c).toNat • w :=
      e.symm.injective (Subtype.ext (by rw [hD, h c, map_smul, Submodule.coe_smul]))
    have hDT : ∀ x : QExtNMDeg K n m d, D x T = q ^ (T.val c).card * x T := by
      intro x
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, mul_add]
      | single U r =>
        obtain rfl | hU := eq_or_ne U T
        · simp [D]
        · simp [D, Finsupp.single_eq_of_ne' hU]
    rw [← hDT, hDw, Finsupp.smul_apply, smul_eq_mul]
  have hsupp : ∀ T ∈ w.support, (fun c : Fin m ↦ ((T.val c).card : ℤ)) = ν := fun T hT ↦
    funext fun c ↦ by
      rw [hinj _ _ (mul_right_cancel₀ (Finsupp.mem_support_iff.mp hT) (hcoeff c T)),
        Int.toNat_of_nonneg (hν c)]
  calc qExtNMWeightProj ν w
      = ∑ T ∈ w.support, w T • qExtNMWeightProj ν (Finsupp.single T (1 : K)) := by
        conv_lhs => rw [← Finsupp.sum_single w, Finsupp.sum, map_sum]
        exact Finset.sum_congr rfl fun T _ ↦ by rw [← map_smul]; simp
    _ = ∑ T ∈ w.support, Finsupp.single T (w T) := Finset.sum_congr rfl fun T hT ↦ by
        simp [qExtNMWeightProj_single, hsupp T hT]
    _ = w := Finsupp.sum_single w

/-- For generic $q$, the vector $v_\mu$ has weight $\mu^t$ for $\mathfrak{gl}_n$: it is fixed by
the idempotent $1_{\mu^t}$. -/
theorem qExtNMDegDualDotAlgRep_idemp_hwVec {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    qExtNMDegDualDotAlgRep hq.sub_inv_ne_zero n m K_deg
        (DotAlgRing.idemp u ⟨(transposeWeightEquiv m n K_deg μ).val,
          (Finset.mem_filter.mp (transposeWeightEquiv m n K_deg μ).property).left⟩)
        (skewHoweHWVec K μ) =
      skewHoweHWVec K μ := by
  rw [qExtNMDegDualDotAlgRep_apply, qExtNMDegDotAlgRep_idemp, transposeWeightEquiv_coe]
  refine (LinearEquiv.symm_apply_eq _).mpr (qExtNMWeightProj_eq_self_of_bzActL u.ne_zero
    (fun _ _ h ↦ hq.pow_injective h) _ (fun a ↦ (isNBounded_transposeWeight μ.val a).left) _
    fun a ↦ ?_)
  -- The transpose of `v_μ` is the transpose of a monomial, on which `L_a` acts through rows.
  have hew : ((bzExtAlgDegEquiv (K := K) (u : K) u.ne_zero m n K_deg).symm
      (qExtNMDegTransposeEquiv (u : K) u.ne_zero n m K_deg (skewHoweHWVec K μ))).val =
      bzTransposeEquiv (u : K) n m (bzTuple (u : K) (skewHoweHWTuple μ).val) := by
    simp only [qExtNMDegTransposeEquiv_apply, LinearEquiv.symm_apply_apply,
      bzTransposeDegEquiv_coe, skewHoweHWVec, bzExtAlgDegEquiv_symm_single]
  rw [hew, ← map_smul, transposeWeight_apply, Int.toNat_natCast]
  simp only [← mem_skewHoweHWTuple]
  rw [← bzDualL_bzTuple (u : K) u.ne_zero, bzDualL_eq, AlgEquiv.apply_symm_apply]

/-! ### Central idempotents on highest weight vectors -/

/-- The simple module $V_m(\mu)$ of the presented algebra of $\mathfrak{gl}_m$ with dominant
$n$-bounded highest weight $\mu$ of sum $K$: the module `dotAlgIrred` of Lemma 4.4.2. -/
abbrev skewHoweIrred (K : Type u) [Field K] (u : Kˣ) {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) : Type u :=
  dotAlgIrred K u μ.val

/-- The action of `DotAlgRing K u (nBoundedSumFinset m n K_deg)` on the simple module
$V_m(\mu)$, for $0 \le K \le mn$. -/
abbrev skewHoweIrredRep {K : Type u} [Field K] (u : Kˣ) {m n K_deg : ℕ} (hK : K_deg ≤ m * n)
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    DotAlgRing K u (nBoundedSumFinset m n K_deg) →ₐ[K] Module.End K (skewHoweIrred K u μ) :=
  dotAlgIrredRep u (dominatedFinset_subset_nBoundedSumFinset hK μ.property)

private lemma nontrivial_skewHoweIrred {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) : Nontrivial (skewHoweIrred K u μ) :=
  Module.finrank_pos_iff.mp <| finrank_dotAlgIrred_pos hq _
    (Finset.mem_filter.mp μ.property).right fun j ↦
    ((mem_nBoundedSumFinset.mp (Finset.mem_filter.mp μ.property).left).left j).left

/-- The weight idempotent $1_\lambda$ acts on the simple module $V_m(\lambda)$ by a nonzero
operator: it fixes the generator. -/
private lemma skewHoweIrredRep_idemp_ne_zero {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m n K_deg : ℕ} (hK : K_deg ≤ m * n)
    (lam : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    skewHoweIrredRep u hK lam (idemp u ⟨lam.val, (Finset.mem_filter.mp lam.property).left⟩) ≠
      0 := by
  have := nontrivial_skewHoweIrred hq lam
  let lam' : dominatedFinset lam.val := ⟨lam.val, (mem_dominatedFinset lam.val).mpr
    (dominates_refl (Finset.mem_filter.mp lam.property).right)⟩
  intro h0
  have hid : idemp (R := K) u lam' = 0 := by
    have hmem : Dominates lam.val lam.val := (mem_dominatedFinset lam.val).mp lam'.property
    have h := congrArg (fun T ↦ (T ⟨idemp u lam', idemp_mem_cyclicIdeal lam'⟩).val) h0
    simpa [dotAlgIrredRep_eq, lam', idemp_mul, hmem] using h
  obtain ⟨x, hx⟩ := exists_ne (0 : skewHoweIrred K u lam)
  refine hx (Subtype.ext ?_)
  rw [← (mem_cyclicIdeal_iff lam' x.val).mp x.property, hid, mul_zero, Submodule.coe_zero]

private lemma weightHeight_lt_of_dominates_ne {m : ℕ} {lam μ : GlWeight m}
    (hdom : Dominates lam μ) (hne : lam ≠ μ) : weightHeight μ < weightHeight lam := by
  obtain ⟨c, rfl⟩ := dominanceLe_of_dominates hdom
  have hsum : weightHeight (∑ i, (c i : ℤ) • simpleRoot i) = ∑ i, (c i : ℤ) :=
    (map_sum (AddMonoidHom.mk' weightHeight weightHeight_add) _ _).trans <|
      Finset.sum_congr rfl fun i _ ↦
        (map_zsmul (AddMonoidHom.mk' weightHeight weightHeight_add) _ _).trans (by simp)
  have hpos : 0 < ∑ i, c i := Nat.pos_of_ne_zero fun h0 ↦ hne <| by
    simp [fun i ↦ Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)]
  rw [weightHeight_add, hsum, ← Nat.cast_sum]
  omega

/-- A product $1_\lambda F_{i_1} \cdots F_{i_r} 1_\mu$ vanishes when $\lambda$ is higher than
$\mu$: the lowering operators lower the height. -/
private lemma idemp_mul_wordF_mul_idemp_eq_zero {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (wf : List (Fin (m - 1))) (μ lam : S)
    (hlt : weightHeight μ.val < weightHeight lam.val) :
    idemp (R := K) u lam * wordF u wf * idemp u μ = 0 := by
  rw [← weightIdemp_coe lam, ← weightIdemp_coe μ]
  refine weightIdemp_mul_wordF_mul_weightIdemp_of_ne wf fun h ↦ ?_
  have hh := congrArg weightHeight h
  rw [weightHeight_sub, weightHeight_sum_map_simpleRoot] at hh
  omega

/-- In a module over the idempotented algebra, let `v` be a vector of weight $\mu$ killed by all
$E_i$, and let $\lambda$ be a weight higher than $\mu$. Then $1_\lambda a v = 0$ for every `a`:
by the triangular decomposition $a v$ is a combination of vectors $F_{i_1} \cdots F_{i_r} v$,
of weight lower than or equal to $\mu$. -/
private lemma idemp_mul_apply_eq_zero_of_weightHeight_lt {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : DotAlgRing K u S →ₐ[K] Module.End K V) {μ lam : S}
    (hlt : weightHeight μ.val < weightHeight lam.val) {v : V} (hw : ρ (idemp u μ) v = v)
    (hE : ∀ p : Fin (m - 1), ρ (genE u p) v = 0) (a : DotAlgRing K u S) :
    ρ (idemp u lam * a) v = 0 := by
  have hwordE : ∀ we : List (Fin (m - 1)), we ≠ [] → ρ (wordE u we) v = 0 := by
    intro we hwe
    induction we with
    | nil => exact absurd rfl hwe
    | cons p we ih =>
      rw [wordE_cons, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
      obtain rfl | hne := eq_or_ne we []
      · rw [wordE_nil, map_one, Module.End.one_eq_id, LinearMap.id_apply, hE]
      · rw [ih hne, map_zero]
  have ha : a ∈ Submodule.span K {x : DotAlgRing K u S |
      ∃ (wf we : List (Fin (m - 1))) (ν : S), x = wordF u wf * wordE u we * idemp u ν} := by
    rw [span_wordF_wordE_idemp_eq_top]
    trivial
  induction ha using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [mul_smul_comm, map_smul, LinearMap.smul_apply, hx, smul_zero]
  | mem x hx =>
    obtain ⟨wf, we, ν, rfl⟩ := hx
    have h1 : ρ (idemp u lam * (wordF u wf * wordE u we * idemp u ν)) v =
        ρ (idemp u lam * wordF u wf) (ρ (wordE u we) (ρ (idemp u ν * idemp u μ) v)) := by
      conv_lhs => rw [← hw]
      simp only [mul_assoc, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [h1, idemp_mul]
    split_ifs with hν
    · subst hν
      obtain rfl | hwe := eq_or_ne we []
      · rw [wordE_nil, map_one, Module.End.one_eq_id, LinearMap.id_apply,
          ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul,
          idemp_mul_wordF_mul_idemp_eq_zero wf ν lam hlt, map_zero, LinearMap.zero_apply]
      · rw [hw, hwordE we hwe, map_zero]
    · simp

/-- In a module over the presented algebra `DotAlgRing K u (nBoundedSumFinset m n K_deg)`, a
highest weight vector of weight $\mu$ (a vector of weight $\mu$ killed by all $E_p$) is killed by
the central idempotent of every block $\lambda \ne \mu$ of the Wedderburn decomposition
`dotAlgRingNBoundedEquivPiEnd`. -/
theorem centralIdemp_apply_hwVec_of_ne {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m n K_deg : ℕ} (hK : K_deg ≤ m * n)
    {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : DotAlgRing K u (nBoundedSumFinset m n K_deg) →ₐ[K] Module.End K V)
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) (v : V)
    (hw : ρ (DotAlgRing.idemp u ⟨μ.val, (Finset.mem_filter.mp μ.property).left⟩) v = v)
    (hE : ∀ p : Fin (m - 1), ρ (DotAlgRing.genE u p) v = 0)
    {lam : (nBoundedSumFinset m n K_deg).filter IsDominant} (hne : lam ≠ μ) :
    ρ ((dotAlgRingNBoundedEquivPiEnd hq m n K_deg hK).symm (Pi.single lam 1)) v = 0 := by
  by_cases hdom : Dominates lam.val μ.val
  · -- `λ` is higher than `μ`: the ideal generated by `1_λ` contains the central idempotent and
    -- kills `v`.
    have := nontrivial_skewHoweIrred hq lam
    refine apply_single_one_eq_zero _ ρ
      (p := idemp u ⟨lam.val, (Finset.mem_filter.mp lam.property).left⟩)
      (idemp_mul_apply_eq_zero_of_weightHeight_lt ρ
        (weightHeight_lt_of_dominates_ne hdom fun h ↦ hne (Subtype.ext h)) hw hE) ?_
    rw [dotAlgRingNBoundedEquivPiEnd_apply]
    exact skewHoweIrredRep_idemp_ne_zero hq hK lam
  · -- `μ` is not a weight of `V(λ)`, so the central idempotent kills `1_μ`.
    rw [← hw, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul]
    suffices h : (dotAlgRingNBoundedEquivPiEnd hq m n K_deg hK).symm (Pi.single lam 1) *
        idemp u ⟨μ.val, (Finset.mem_filter.mp μ.property).left⟩ = 0 by
      rw [h, map_zero, LinearMap.zero_apply]
    apply (dotAlgRingNBoundedEquivPiEnd hq m n K_deg hK).injective
    rw [map_mul, map_zero, AlgEquiv.apply_symm_apply, ← Pi.single_mul_left, one_mul,
      dotAlgRingNBoundedEquivPiEnd_apply, dotAlgIrredRep_eq, restrictFinset_idemp]
    simp [hdom]

/-- In a module over the presented algebra `DotAlgRing K u (nBoundedSumFinset m n K_deg)`, a
highest weight vector of weight $\mu$ is fixed by the central idempotent of the block $\mu$ of
the Wedderburn decomposition `dotAlgRingNBoundedEquivPiEnd`: it lies in the isotypic component of
$V_m(\mu)$. -/
theorem centralIdemp_apply_hwVec {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m n K_deg : ℕ} (hK : K_deg ≤ m * n)
    {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : DotAlgRing K u (nBoundedSumFinset m n K_deg) →ₐ[K] Module.End K V)
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) (v : V)
    (hw : ρ (DotAlgRing.idemp u ⟨μ.val, (Finset.mem_filter.mp μ.property).left⟩) v = v)
    (hE : ∀ p : Fin (m - 1), ρ (DotAlgRing.genE u p) v = 0) :
    ρ ((dotAlgRingNBoundedEquivPiEnd hq m n K_deg hK).symm (Pi.single μ 1)) v = v := by
  let eA := dotAlgRingNBoundedEquivPiEnd hq m n K_deg hK
  have hone : ∑ lam : (nBoundedSumFinset m n K_deg).filter IsDominant,
      Pi.single lam (1 : Module.End K (skewHoweIrred K u lam)) = 1 :=
    Finset.univ_sum_single
      (1 : ∀ lam : (nBoundedSumFinset m n K_deg).filter IsDominant, Module.End K _)
  calc ρ (eA.symm (Pi.single μ 1)) v
      = ∑ lam, ρ (eA.symm (Pi.single lam 1)) v :=
        (Fintype.sum_eq_single μ fun lam hne ↦
          centralIdemp_apply_hwVec_of_ne hq hK ρ μ v hw hE hne).symm
    _ = v := by
        rw [← LinearMap.sum_apply, ← map_sum, ← map_sum, hone, map_one, map_one,
          Module.End.one_eq_id, LinearMap.id_apply]

/-! ### The bimodule decomposition: Theorem 4.2.2(3) -/

/-- The Wedderburn decomposition of the presented algebra of $\mathfrak{gl}_n$, with its blocks
indexed by the dominant $n$-bounded weights $\mu$ of $\mathfrak{gl}_m$ through $\mu \mapsto
\mu^t$. -/
private def dualEquivPiEnd {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m n K_deg : ℕ) (hK : K_deg ≤ m * n) :
    DotAlgRing K u (nBoundedSumFinset n m K_deg) ≃ₐ[K]
      ∀ μ : (nBoundedSumFinset m n K_deg).filter IsDominant,
        Module.End K (skewHoweIrred K u (transposeWeightEquiv m n K_deg μ)) :=
  (dotAlgRingNBoundedEquivPiEnd hq n m K_deg (hK.trans_eq (mul_comm m n))).trans
    (AlgEquiv.piCongrLeft K
      (fun η : (nBoundedSumFinset n m K_deg).filter IsDominant ↦
        Module.End K (skewHoweIrred K u η))
      (transposeWeightEquiv m n K_deg)).symm

private lemma dualEquivPiEnd_apply {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m n K_deg : ℕ) (hK : K_deg ≤ m * n)
    (b : DotAlgRing K u (nBoundedSumFinset n m K_deg))
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    dualEquivPiEnd hq m n K_deg hK b μ =
      skewHoweIrredRep u (hK.trans_eq (mul_comm m n)) (transposeWeightEquiv m n K_deg μ) b :=
  dotAlgRingNBoundedEquivPiEnd_apply hq n m K_deg _ b _

private lemma dualEquivPiEnd_symm_single {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m n K_deg : ℕ) (hK : K_deg ≤ m * n)
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    (dualEquivPiEnd hq m n K_deg hK).symm (Pi.single μ 1) =
      (dotAlgRingNBoundedEquivPiEnd hq n m K_deg (hK.trans_eq (mul_comm m n))).symm
        (Pi.single (transposeWeightEquiv m n K_deg μ) 1) := by
  apply (dualEquivPiEnd hq m n K_deg hK).injective
  rw [AlgEquiv.apply_symm_apply]
  funext η
  rw [dualEquivPiEnd_apply, ← dotAlgRingNBoundedEquivPiEnd_apply hq n m K_deg
    (hK.trans_eq (mul_comm m n)), AlgEquiv.apply_symm_apply]
  obtain rfl | hη := eq_or_ne η μ
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hη,
      Pi.single_eq_of_ne ((transposeWeightEquiv m n K_deg).injective.ne hη)]

/-- **Theorem 4.2.2(3) (`th:qSkewHowe`, part 3)**: for a transcendental parameter and
$0 \le K \le mn$ there is a linear isomorphism
$$\textstyle\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m) \cong
  \bigoplus_\mu V_m(\mu) \otimes V_n(\mu^t),$$
the sum over dominant $n$-bounded weights $\mu$ of $\mathfrak{gl}_m$ with sum $K$, under which
the presented algebra of $\mathfrak{gl}_m$ acts on the first tensor factors and the presented
algebra of $\mathfrak{gl}_n$ (through `qExtNMDegDualDotAlgRep`) acts on the second. -/
theorem exists_quantumSkewHowe_bimodule_equiv {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (n m K_deg : ℕ) (hK : K_deg ≤ m * n) :
    ∃ e : QExtNMDeg K n m K_deg ≃ₗ[K]
        ⨁ μ : (nBoundedSumFinset m n K_deg).filter IsDominant,
          skewHoweIrred K u μ ⊗[K] skewHoweIrred K u (transposeWeightEquiv m n K_deg μ),
      (∀ (a : DotAlgRing K u (nBoundedSumFinset m n K_deg)) (v : QExtNMDeg K n m K_deg) μ,
        e (qExtNMDegDotAlgRep (sub_inv_ne_zero_of_transcendental hq) n m K_deg a v) μ =
          LinearMap.rTensor _ (skewHoweIrredRep u hK μ a) (e v μ)) ∧
      (∀ (b : DotAlgRing K u (nBoundedSumFinset n m K_deg)) (v : QExtNMDeg K n m K_deg) μ,
        e (qExtNMDegDualDotAlgRep (sub_inv_ne_zero_of_transcendental hq) n m K_deg b v) μ =
          LinearMap.lTensor _
            (skewHoweIrredRep u (hK.trans_eq (mul_comm m n)) (transposeWeightEquiv m n K_deg μ) b)
            (e v μ)) := by
  have hq' := sub_inv_ne_zero_of_transcendental hq
  have hgen := isGenericQuantumParameter_of_transcendental hq
  let eA := dotAlgRingNBoundedEquivPiEnd hq m n K_deg hK
  let eB := dualEquivPiEnd hq m n K_deg hK
  let ρA := qExtNMDegDotAlgRep hq' n m K_deg
  let ρB := qExtNMDegDualDotAlgRep hq' n m K_deg
  -- The vector `v_μ` lies in the isotypic component of `V_m(μ)` and in that of `V_n(μ^t)`.
  have hA : ∀ μ, ρA (eA.symm (Pi.single μ 1)) (skewHoweHWVec K μ) = skewHoweHWVec K μ := fun μ ↦
    centralIdemp_apply_hwVec hq hK ρA μ _ (qExtNMDegDotAlgRep_idemp_hwVec hq' μ)
      (qExtNMDegDotAlgRep_genE_hwVec hq' μ)
  have hB : ∀ μ, ρB (eB.symm (Pi.single μ 1)) (skewHoweHWVec K μ) = skewHoweHWVec K μ := fun μ ↦ by
    rw [dualEquivPiEnd_symm_single]
    exact centralIdemp_apply_hwVec hq _ ρB _ _ (qExtNMDegDualDotAlgRep_idemp_hwVec hgen μ)
      (qExtNMDegDualDotAlgRep_genE_hwVec hq' μ)
  -- The dimensions agree, by the Cauchy identity.
  have hdim : ∑ μ : (nBoundedSumFinset m n K_deg).filter IsDominant,
      Module.finrank K (skewHoweIrred K u μ) *
        Module.finrank K (skewHoweIrred K u (transposeWeightEquiv m n K_deg μ)) =
      Module.finrank K (QExtNMDeg K n m K_deg) := by
    rw [finrank_qExtNMDeg, sum_finrank_dotAlgIrred_mul_transpose hq m n K_deg]
    exact Finset.sum_congr rfl fun μ _ ↦ congrArg
      (fun w : GlWeight n ↦ _ * Module.finrank K (dotAlgIrred K u w))
      (transposeWeightEquiv_coe m n K_deg μ)
  obtain ⟨e, heA, heB⟩ := exists_linearEquiv_directSum_tensorProduct
    (ρ := ρA.comp eA.symm.toAlgHom) (σ := ρB.comp eB.symm.toAlgHom)
    (fun a b ↦ qExtNMDegDotAlgRep_comm_dual hgen n m K_deg _ _) (fun μ ↦ skewHoweHWVec K μ)
    (skewHoweHWVec_ne_zero K) hA hB hdim
  refine ⟨e, fun a v μ ↦ ?_, fun b v μ ↦ ?_⟩
  · simpa [eA, ρA] using heA (eA a) v μ
  · simpa [eB, ρB, dualEquivPiEnd_apply] using heB (eB b) v μ

/-! ### The double centralizer property: Theorem 4.2.2(2) -/

/-- **Theorem 4.2.2(2) (`th:qSkewHowe`, part 2), for the two general linear algebras**: for a
transcendental parameter and $0 \le K \le mn$, the action `qExtNMDegDotAlgRep` maps the presented
algebra `DotAlgRing K u (nBoundedSumFinset m n K_deg)` of $\mathfrak{gl}_m$ isomorphically onto
the commutant of the image of the action `qExtNMDegDualDotAlgRep` of the presented algebra of
$\mathfrak{gl}_n$ on $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$. -/
def quantumSkewHoweDoubleCentralizerA {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (n m K_deg : ℕ) (hK : K_deg ≤ m * n) :
    DotAlgRing K u (nBoundedSumFinset m n K_deg) ≃ₐ[K]
      Subalgebra.centralizer K
        (Set.range (qExtNMDegDualDotAlgRep (sub_inv_ne_zero_of_transcendental hq) n m K_deg)) :=
  AlgEquiv.ofBijective
    ((qExtNMDegDotAlgRep (sub_inv_ne_zero_of_transcendental hq) n m K_deg).codRestrict _ fun a ↦
      (Subalgebra.mem_centralizer_iff K).mpr <| by
        rintro _ ⟨b, rfl⟩
        exact (qExtNMDegDotAlgRep_comm_dual
          (isGenericQuantumParameter_of_transcendental hq) n m K_deg a b).symm) <| by
    obtain ⟨e, heA, heB⟩ := exists_quantumSkewHowe_bimodule_equiv hq n m K_deg hK
    have : ∀ μ : (nBoundedSumFinset m n K_deg).filter IsDominant,
        Nontrivial (skewHoweIrred K u (transposeWeightEquiv m n K_deg μ)) := fun μ ↦
      nontrivial_skewHoweIrred hq _
    exact bijective_of_linearEquiv_directSum_tensorProduct _ _
      (dotAlgRingNBoundedEquivPiEnd hq m n K_deg hK) (dualEquivPiEnd hq m n K_deg hK) _ _ e
      (fun a v μ ↦ by rw [dotAlgRingNBoundedEquivPiEnd_apply]; exact heA a v μ)
      (fun b v μ ↦ by rw [dualEquivPiEnd_apply]; exact heB b v μ)

/-- The isomorphism `quantumSkewHoweDoubleCentralizerA` is the action `qExtNMDegDotAlgRep`. -/
@[simp] theorem quantumSkewHoweDoubleCentralizerA_coe {K : Type u} [Field K] [CharZero K]
    {u : Kˣ} (hq : Transcendental ℚ (u : K)) (n m K_deg : ℕ) (hK : K_deg ≤ m * n)
    (a : DotAlgRing K u (nBoundedSumFinset m n K_deg)) :
    (quantumSkewHoweDoubleCentralizerA hq n m K_deg hK a).val =
      qExtNMDegDotAlgRep (sub_inv_ne_zero_of_transcendental hq) n m K_deg a := by rfl

end Papers.arxiv_1210_6437
