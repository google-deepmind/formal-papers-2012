/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweFlat

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The basis theorem for $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$

Theorem 4.2.2(1) of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`): the ordered monomials
`bzTuple q S` form a basis of `BZExtAlg K q n m` (`bzExtAlgEquiv`), so its degree `d` part has
dimension $\binom{mn}{d}$ (`finrank_bzExtAlgDeg`).

The monomials span because a generator multiplied onto a monomial can be moved to its column by
the crossing formula `bzGen_mul_bzCol_of_lt` (`span_bzTuple_eq_top`). They are independent
because the model `QExtNM K n m` is a module over the algebra (`bzLeftAction`), the generator
$z_{i,j}$ acting by the operator `leftMulFrom q j 0 i` of `QuantumSkewHoweFlat.lean`, and the
monomial `bzTuple q S` sends the vacuum vector to the basis vector `zTuple S`
(`bzToQExtNM_bzTuple`).
-/

public noncomputable section

open scoped BigOperators
open Finset
open Finsupp (linearCombination)

namespace Papers.arxiv_1210_6437

universe u

section Spanning

variable {K : Type u} [Field K]

/-- Homogeneous degree-$K_{\deg}$ subspace of `BZExtAlg K q n m`. -/
def BZExtAlgDeg (q : K) (n m K_deg : ℕ) : Submodule K (BZExtAlg K q n m) :=
  Submodule.span K (Set.range fun S : {S : Fin m → Finset (Fin n) //
    (∑ j : Fin m, (S j).card) = K_deg} ↦ bzTuple q S.val)

/-- The degree `d` part of `BZExtAlg K q n m` is the span of the monomials `bzTuple q S` with
$\sum_j |S_j| = d$. -/
theorem bzExtAlgDeg_eq (q : K) (n m K_deg : ℕ) :
    BZExtAlgDeg (K := K) q n m K_deg =
      Submodule.span K (Set.range fun S : {S : Fin m → Finset (Fin n) //
        (∑ j : Fin m, (S j).card) = K_deg} ↦ bzTuple q S.val) := by rfl

/-- A monomial `bzTuple q S` with $\sum_j |S_j| = d$ lies in degree `d`. -/
theorem bzTuple_mem_bzExtAlgDeg (q : K) (n m K_deg : ℕ)
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    bzTuple (K := K) q S.val ∈ BZExtAlgDeg q n m K_deg :=
  Submodule.subset_span ⟨S, rfl⟩

/-- The relations between generators in columns `p < j`, in terms of the signed crossing:
$z_{i,j} z_{a,p} = \sum_{x,y} \sigma(e_i \otimes e_a)_{x,y}\, z_{x,p} z_{y,j}$. -/
theorem bzGen_mul_bzGen_of_lt (q : K) (hq : q ≠ 0) {n m : ℕ} (i a : Fin n) {p j : Fin m}
    (hpj : p < j) :
    bzGen (K := K) q i j * bzGen q a p =
      linearCombination K (fun xy : Fin n × Fin n ↦ bzGen q xy.fst p * bzGen q xy.snd j)
        (sigmaBZPair q i a) := by
  rcases lt_trichotomy i a with h | rfl | h
  · simpa only [sigmaBZPair_lt q h, map_add, map_neg, map_smul, Finsupp.linearCombination_single,
      one_smul] using bzGen_lt_gt q h hpj
  · rw [sigmaBZPair_eq, map_smul, Finsupp.linearCombination_single, one_smul,
      bzGen_same_row q i hpj, smul_smul]
    simp [hq]
  · rw [sigmaBZPair_gt q h, map_neg, Finsupp.linearCombination_single, one_smul,
      bzGen_lt_lt q h hpj, neg_neg]

/-- The column monomials $z_{S,p}$ of column `p`, as a linear map on the quantum exterior algebra
of one column. -/
def bzColLin (q : K) {n m : ℕ} (p : Fin m) : (Finset (Fin n) →₀ K) →ₗ[K] BZExtAlg K q n m :=
  linearCombination K fun S ↦ bzCol q S p

/-- The linear map `bzColLin q p` sends the basis vector of `S` to the column monomial. -/
@[simp] theorem bzColLin_single (q : K) {n m : ℕ} (p : Fin m) (S : Finset (Fin n)) (c : K) :
    bzColLin q p (Finsupp.single S c) = c • bzCol q S p := by
  simp [bzColLin]

/-- Left multiplication of a column monomial by a generator of the same column is
`leftInsertCol`. -/
theorem bzGen_mul_bzColLin (q : K) {n m : ℕ} (i : Fin n) (j : Fin m) (v : Finset (Fin n) →₀ K) :
    bzGen (K := K) q i j * bzColLin q j v = bzColLin q j (leftInsertCol q i v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [mul_add, hv, hw]
  | single S c =>
    rw [bzColLin_single, mul_smul_comm, bzGen_mul_bzCol, leftInsertCol_single]
    split_ifs <;> simp [smul_smul]

/-- Moving the generator $z_{i,j}$ to the right past the column monomial $z_{S,p}$ of an earlier
column `p < j`: $z_{i,j} z_{S,p} = \sum_l z_{(\mathtt{crossCol}\ q\ i\ l)(S), p}\, z_{l,j}$. -/
theorem bzGen_mul_bzCol_of_lt (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin n) (S : Finset (Fin n))
    {p j : Fin m} (hpj : p < j) :
    bzGen (K := K) q i j * bzCol q S p =
      ∑ l, bzColLin q p (crossCol q i l (Finsupp.single S 1)) * bzGen q l j := by
  induction S using Finset.induction_on_max generalizing i with
  | empty => simp [crossCol_single_empty, apply_ite (bzColLin q p), ite_mul]
  | insert a S hmax ih =>
    rw [bzCol_insert_max q hmax p, ← mul_assoc, bzGen_mul_bzGen_of_lt q hq i a hpj,
      linearCombination_mul]
    simp only [crossCol_single_insert q hmax, mul_assoc, ih, Finset.mul_sum]
    rw [linearCombination_fun_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finsupp.apply_linearCombination, linearCombination_mul]
    refine congrArg (fun F ↦ linearCombination K F _) (funext fun s ↦ ?_)
    rw [← mul_assoc, bzGen_mul_bzColLin]
    rfl

/-- Inserting a generator of column `j` into a monomial at a column `p ≤ j` gives a combination
of ordered monomials of one degree higher. -/
private theorem bzPrefix_mul_bzGen_mul_bzSuffix_mem (q : K) (hq : q ≠ 0) {n m : ℕ} (j : Fin m)
    (p : ℕ) (hp : p ≤ j.val) (i : Fin n) (S : Fin m → Finset (Fin n)) :
    bzPrefix q S p * (bzGen q i j * bzSuffix q S p) ∈
      BZExtAlgDeg q n m ((∑ c : Fin m, (S c).card) + 1) := by
  induction hd : j.val - p generalizing p i S with
  | zero =>
    obtain rfl : p = j.val := by omega
    rw [bzSuffix_eq_mul q S j.isLt, ← mul_assoc (bzGen q i j), bzGen_mul_bzCol]
    split_ifs with hi
    · simp
    · have hi' : i ∉ S j := hi
      have hupd := sum_card_update S j (insert i (S j))
      rw [Finset.card_insert_of_notMem hi'] at hupd
      have hmem : bzTuple q (Function.update S j (insert i (S j))) ∈
          BZExtAlgDeg q n m ((∑ c : Fin m, (S c).card) + 1) :=
        bzTuple_mem_bzExtAlgDeg q n m _ ⟨Function.update S j (insert i (S j)), by omega⟩
      rw [← bzPrefix_mul_bzSuffix q _ j.val, bzSuffix_eq_mul q _ j.isLt,
        bzPrefix_update q S le_rfl, bzSuffix_update q S (Nat.lt_succ_self _),
        Function.update_self] at hmem
      rw [smul_mul_assoc, mul_smul_comm]
      exact Submodule.smul_mem _ _ hmem
  | succ d ih =>
    have hlt : p < j.val := by omega
    have hpj : (⟨p, hlt.trans j.isLt⟩ : Fin m) < j := hlt
    rw [bzSuffix_eq_mul q S (hlt.trans j.isLt), ← mul_assoc (bzGen q i j),
      bzGen_mul_bzCol_of_lt q hq i _ hpj, Finset.sum_mul, Finset.mul_sum]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    rw [bzColLin, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.sum_mul,
      Finset.mul_sum]
    refine Submodule.sum_mem _ fun T hT ↦ ?_
    have hcard : T.card = (S ⟨p, hlt.trans j.isLt⟩).card :=
      (Finsupp.mem_supported K _).mp (crossCol_single_mem_supported q i l _) (Finset.mem_coe.mpr hT)
    have hupd := sum_card_update S ⟨p, hlt.trans j.isLt⟩ T
    have h := ih (p + 1) (by omega) l (Function.update S ⟨p, hlt.trans j.isLt⟩ T) (by omega)
    rw [bzPrefix_succ q _ (hlt.trans j.isLt), bzPrefix_update q S le_rfl, Function.update_self,
      bzSuffix_update q S (Nat.lt_succ_self p),
      show ∑ c : Fin m, (Function.update S ⟨p, hlt.trans j.isLt⟩ T c).card =
        ∑ c : Fin m, (S c).card by omega] at h
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
    refine Submodule.smul_mem _ _ ?_
    simpa only [mul_assoc] using h

/-- Left multiplication by a generator sends a monomial of degree `d` to degree `d + 1`. -/
theorem bzGen_mul_bzTuple_mem_bzExtAlgDeg (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin n) (j : Fin m)
    (S : Fin m → Finset (Fin n)) :
    bzGen q i j * bzTuple q S ∈ BZExtAlgDeg q n m ((∑ c : Fin m, (S c).card) + 1) := by
  simpa using bzPrefix_mul_bzGen_mul_bzSuffix_mem q hq j 0 (Nat.zero_le _) i S

/-- Every element of `BZExtAlg K q n m` is a `K`-linear combination of the ordered monomials
`bzTuple q S`. -/
theorem span_bzTuple_eq_top (q : K) (hq : q ≠ 0) (n m : ℕ) :
    Submodule.span K (Set.range (bzTuple (K := K) (n := n) (m := m) q)) = ⊤ := by
  have hmul : ∀ x w : BZExtAlg K q n m, w ∈ Submodule.span K (Set.range (bzTuple q)) →
      x * w ∈ Submodule.span K (Set.range (bzTuple q)) := fun x ↦ by
    induction x using bzExtAlg_induction with
    | algebraMap c =>
      intro w hw
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ c hw
    | gen i j =>
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
        (fun c a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hw
      rintro _ ⟨S, rfl⟩
      exact Submodule.span_mono (by rintro _ ⟨T, rfl⟩; exact ⟨T.val, rfl⟩)
        (bzGen_mul_bzTuple_mem_bzExtAlgDeg q hq i j S)
    | add x y hx hy =>
      intro w hw
      rw [add_mul]
      exact add_mem (hx w hw) (hy w hw)
    | mul x y hx hy =>
      intro w hw
      rw [mul_assoc]
      exact hx _ (hy w hw)
  refine eq_top_iff.mpr fun x _ ↦ ?_
  simpa using hmul x 1 (Submodule.subset_span ⟨fun _ ↦ ∅, bzTuple_empty q⟩)

end Spanning

section BZFlatness

variable {K : Type u} [Field K]

/-- The action of `BZExtAlg K q n m` on the model `QExtNM K n m`, the generator $z_{i,j}$ acting
by `leftMulFrom q j 0 i`: the vector $e_i$ crosses the columns before `j` and is multiplied into
column `j`. -/
def bzLeftAction (q : K) (hq : q ≠ 0) (n m : ℕ) :
    BZExtAlg K q n m →ₐ[K] Module.End K (QExtNM K n m) :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun p : Fin n × Fin m ↦
      leftMulFrom q p.snd 0 p.fst, by
    intro a b hr
    cases hr with
    | sq_zero i j =>
      simpa only [map_mul, map_zero, FreeAlgebra.lift_ι_apply] using
        (isSkew_leftMulFrom q hq j 0).self i
    | @same_col i l hil j =>
      simpa only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] using
        (isSkew_leftMulFrom q hq j 0).of_lt i l hil
    | @same_row i j p hjp =>
      have h := leftMulFrom_mul_leftMulFrom q hq hjp 0 (Nat.zero_le _) i i
      rw [sigmaBZPair_eq, map_smul, Finsupp.linearCombination_single, one_smul] at h
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      rw [h, smul_smul]
      simp [hq]
    | @lt_lt i l j p hil hjp =>
      have h := leftMulFrom_mul_leftMulFrom q hq hjp 0 (Nat.zero_le _) l i
      rw [sigmaBZPair_gt q hil, map_neg, Finsupp.linearCombination_single, one_smul] at h
      simp only [map_mul, map_neg, FreeAlgebra.lift_ι_apply]
      rw [h, neg_neg]
    | @lt_gt i l j p hil hjp =>
      have h := leftMulFrom_mul_leftMulFrom q hq hjp 0 (Nat.zero_le _) i l
      rw [sigmaBZPair_lt q hil] at h
      simpa only [map_add, map_neg, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
        Finsupp.linearCombination_single, one_smul] using h⟩

/-- The generator $z_{i,j}$ acts on the model by `leftMulFrom q j 0 i`. -/
@[simp] theorem bzLeftAction_bzGen (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin n) (j : Fin m) :
    bzLeftAction q hq n m (bzGen q i j) = leftMulFrom q j 0 i := by
  simp [bzLeftAction, bzGen_eq]

/-- Evaluation of `bzLeftAction` on the vacuum vector `zTuple (fun _ ↦ ∅)`. -/
def bzToQExtNM (q : K) (hq : q ≠ 0) (n m : ℕ) : BZExtAlg K q n m →ₗ[K] QExtNM K n m where
  toFun x := bzLeftAction q hq n m x (zTuple fun _ ↦ ∅)
  map_add' x y := by simp
  map_smul' c x := by simp

/-- If the columns of `T` up to `j` are empty, the column monomial $z_{S,j}$ sends the basis
vector of `T` to the basis vector with `S` in column `j`. -/
private theorem bzLeftAction_bzCol_empty_prefix (q : K) (hq : q ≠ 0) {n m : ℕ}
    (j : Fin m) (S : Finset (Fin n)) (T : Fin m → Finset (Fin n))
    (hpref : ∀ c : Fin m, c ≤ j → T c = ∅) :
    bzLeftAction q hq n m (bzCol q S j) (zTuple T) = zTuple (Function.update T j S) := by
  induction S using Finset.induction_on_max with
  | empty =>
    have hupd : Function.update T j ∅ = T := by rw [← hpref j le_rfl, Function.update_eq_self]
    simp [hupd]
  | insert a S hmax ih =>
    rw [bzCol_insert_max q hmax j, map_mul, mul_apply_eq_comp, ih, bzLeftAction_bzGen, zTuple_eq,
      leftMulFrom_single q j 0 a _ fun c hc ↦ by
        rw [Function.update_of_ne hc.ne]; exact hpref c hc.le,
      colEnd_single, Function.update_self, leftInsertCol_single_of_forall_lt q hmax,
      Finsupp.mapDomain_single, Function.update_idem, zTuple_eq]

/-- The monomial `bzTuple q S` applied to the vacuum vector is the basis vector `zTuple S`. -/
@[simp] theorem bzToQExtNM_bzTuple (q : K) (hq : q ≠ 0) {n m : ℕ}
    (S : Fin m → Finset (Fin n)) :
    bzToQExtNM q hq n m (bzTuple q S) = zTuple S := by
  have hsuffix : ∀ p : ℕ, bzLeftAction q hq n m (bzSuffix q S p) (zTuple fun _ ↦ ∅) =
      zTuple (fun c : Fin m ↦ if p ≤ c.val then S c else ∅) := fun p ↦ by
    induction hd : m - p generalizing p with
    | zero =>
      have hfun : (fun c : Fin m ↦ if p ≤ c.val then S c else ∅) = fun _ ↦ ∅ :=
        funext fun c ↦ by simp only [show ¬ p ≤ c.val by omega, ↓reduceIte]
      simp [bzSuffix_of_le q S (show m ≤ p by omega), hfun]
    | succ d ih =>
      have hp : p < m := by omega
      rw [bzSuffix_eq_mul q S hp, map_mul, mul_apply_eq_comp, ih (p + 1) (by omega),
        bzLeftAction_bzCol_empty_prefix q hq ⟨p, hp⟩ (S ⟨p, hp⟩) _ fun c hc ↦ by
          have hcp : c.val ≤ p := hc
          simp only [show ¬ p + 1 ≤ c.val by omega, ↓reduceIte]]
      refine congrArg zTuple (funext fun c ↦ ?_)
      by_cases hc : c = ⟨p, hp⟩
      · subst hc
        simp
      · have hval : c.val ≠ p := fun h ↦ hc (Fin.ext h)
        simp only [Function.update_of_ne hc, show p + 1 ≤ c.val ↔ p ≤ c.val by omega]
  simpa [bzToQExtNM] using hsuffix 0

/-- Exact `K`-linear equivalence `BZExtAlg K q n m ≃ₗ[K] QExtNM K n m` sending `bzTuple q S` to
`zTuple S`, establishing Berenstein–Zwicknagl flatness (Theorem 4.2.2(1)) for all $q \ne 0$. -/
def bzExtAlgEquiv (q : K) (hq : q ≠ 0) (n m : ℕ) :
    BZExtAlg K q n m ≃ₗ[K] QExtNM K n m :=
  LinearEquiv.ofLinearMap (bzToQExtNM q hq n m)
    (Finsupp.lsum K fun S ↦ LinearMap.toSpanSingleton K _ (bzTuple q S))
    (by
      ext S T
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
        Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul, bzToQExtNM_bzTuple,
        zTuple_eq])
    (by
      have hspan := span_bzTuple_eq_top (K := K) q hq n m
      ext x
      have hx : x ∈ Submodule.span K (Set.range (bzTuple (K := K) (n := n) (m := m) q)) := by
        rw [hspan]; trivial
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
        simp only [map_add, LinearMap.comp_apply, LinearMap.id_apply] at ha hb ⊢
        rw [ha, hb]) (fun c a _ ha ↦ by
        simp only [map_smul, LinearMap.comp_apply, LinearMap.id_apply] at ha ⊢
        rw [ha]) hx
      rintro _ ⟨S, rfl⟩
      simp [zTuple_eq])

/-- The equivalence `bzExtAlgEquiv` sends the monomial `bzTuple q S` to the basis vector `zTuple
S`. -/
@[simp] theorem bzExtAlgEquiv_bzTuple (q : K) (hq : q ≠ 0) {n m : ℕ}
    (S : Fin m → Finset (Fin n)) :
    bzExtAlgEquiv q hq n m (bzTuple q S) = zTuple S :=
  bzToQExtNM_bzTuple q hq S

/-- The inverse of `bzExtAlgEquiv` sends the basis vector `zTuple S` to the monomial `bzTuple q S`.
-/
@[simp] theorem bzExtAlgEquiv_symm_zTuple (q : K) (hq : q ≠ 0) {n m : ℕ}
    (S : Fin m → Finset (Fin n)) :
    (bzExtAlgEquiv q hq n m).symm (zTuple S) = bzTuple q S := by
  simp [bzExtAlgEquiv, zTuple_eq]

/-- Under `bzExtAlgEquiv`, left multiplication by $z_{i,j}$ is the operator `leftMulFrom q j 0 i`
on the model. -/
theorem bzExtAlgEquiv_bzGen_mul (q : K) (hq : q ≠ 0) {n m : ℕ}
    (i : Fin n) (j : Fin m) (x : BZExtAlg K q n m) :
    bzExtAlgEquiv q hq n m (bzGen q i j * x) =
      leftMulFrom q j 0 i (bzExtAlgEquiv q hq n m x) := by
  simp only [bzExtAlgEquiv, LinearEquiv.coe_ofLinearMap, bzToQExtNM, LinearMap.coe_mk,
    AddHom.coe_mk, map_mul, bzLeftAction_bzGen, Module.End.mul_eq_comp, LinearMap.comp_apply]

/-- Flatness of the full Berenstein–Zwicknagl algebra: $\dim_K \bigwedge_q^\bullet(\mathbb{C}_q^n
\otimes \mathbb{C}_q^m) = 2^{mn}$ for every $q \ne 0$ (including $q = 1$). -/
theorem finrank_bzExtAlg (q : K) (hq : q ≠ 0) (n m : ℕ) :
    Module.finrank K (BZExtAlg K q n m) = 2 ^ (m * n) := by
  rw [(bzExtAlgEquiv q hq n m).finrank_eq, Module.finrank_finsupp_self,
    Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

/-- Theorem 4.2.2(1) (`th:qSkewHowe` part 1, flatness in every degree $K_{\deg}$):
$\dim_K \bigwedge_q^{K_{\deg}}(\mathbb{C}_q^n \otimes \mathbb{C}_q^m) = \binom{mn}{K_{\deg}}$
for every $q \ne 0$ (in particular matching the $q = 1$ classical exterior algebra). -/
def bzExtAlgDegEquiv (q : K) (hq : q ≠ 0) (n m K_deg : ℕ) :
    BZExtAlgDeg (K := K) q n m K_deg ≃ₗ[K] QExtNMDeg K n m K_deg :=
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ (bzExtAlgEquiv q hq n m x.val).comapDomain Subtype.val
        Subtype.val_injective.injOn
      map_add' := fun x y ↦ by ext S; simp
      map_smul' := fun c x ↦ by ext S; simp }
    { toFun := fun v ↦ ⟨v.sum fun S c ↦ c • bzTuple q S.val,
        Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)⟩
      map_add' := fun u v ↦ Subtype.ext <| by
        dsimp only [Submodule.coe_add]
        exact Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _)
      map_smul' := fun c v ↦ Subtype.ext <| finsupp_sum_smul c v _ }
    (by
      ext S T
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum_single_index, zero_smul, one_smul,
        bzExtAlgEquiv_bzTuple, zTuple_eq, Finsupp.comapDomain_apply]
      by_cases hST : S = T
      · subst hST; simp
      · have hne : S.val ≠ T.val := fun h ↦ hST (Subtype.ext h)
        simp only [Finsupp.single_eq_of_ne (Ne.symm hST), Finsupp.single_eq_of_ne (Ne.symm hne)])
    (by
      ext ⟨x, hx⟩
      dsimp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
        have hadd : ((bzExtAlgEquiv q hq n m (a + b)).comapDomain Subtype.val
            Subtype.val_injective.injOn : QExtNMDeg K n m K_deg) =
            (bzExtAlgEquiv q hq n m a).comapDomain Subtype.val Subtype.val_injective.injOn +
            (bzExtAlgEquiv q hq n m b).comapDomain Subtype.val Subtype.val_injective.injOn := by
          ext S; simp
        rw [hadd, Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _), ha, hb])
        (fun c a _ ha ↦ by
          have hcomap : ((bzExtAlgEquiv q hq n m (c • a)).comapDomain Subtype.val
              Subtype.val_injective.injOn : QExtNMDeg K n m K_deg) =
              c • (bzExtAlgEquiv q hq n m a).comapDomain Subtype.val
                Subtype.val_injective.injOn := by ext S; simp
          rw [hcomap, finsupp_sum_smul, ha]) hx
      rintro _ ⟨S, rfl⟩
      rw [bzExtAlgEquiv_bzTuple]
      have hcomap : (zTuple (K := K) S.val).comapDomain Subtype.val Subtype.val_injective.injOn =
          Finsupp.single S (1 : K) := by
        ext T
        simp only [Finsupp.comapDomain_apply, zTuple_eq]
        by_cases hST : S = T
        · subst hST; simp
        · have hne : S.val ≠ T.val := fun h ↦ hST (Subtype.ext h)
          simp only [Finsupp.single_eq_of_ne (Ne.symm hST), Finsupp.single_eq_of_ne (Ne.symm hne)]
      rw [hcomap, Finsupp.sum_single_index (by simp), one_smul])

/-- The inverse of `bzExtAlgDegEquiv` sends a basis vector to the corresponding monomial. -/
@[simp] theorem bzExtAlgDegEquiv_symm_single (q : K) (hq : q ≠ 0) (n m K_deg : ℕ)
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    ((bzExtAlgDegEquiv (K := K) q hq n m K_deg).symm (Finsupp.single S 1)).val =
      bzTuple q S.val := by
  simp [bzExtAlgDegEquiv]

/-- `bzExtAlgDegEquiv` sends a monomial of degree `d` to the corresponding basis vector. -/
@[simp] theorem bzExtAlgDegEquiv_bzTuple (q : K) (hq : q ≠ 0) (n m K_deg : ℕ)
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    bzExtAlgDegEquiv (K := K) q hq n m K_deg
      ⟨bzTuple q S.val, bzTuple_mem_bzExtAlgDeg q n m K_deg S⟩ = Finsupp.single S 1 := by
  apply (bzExtAlgDegEquiv (K := K) q hq n m K_deg).symm.injective
  apply Subtype.ext
  simp

/-- **Theorem 4.2.2(1)**: for $q \ne 0$ the degree $d$ part of $\bigwedge_q^\bullet(\mathbb{C}_q^n
\otimes \mathbb{C}_q^m)$ has dimension $\binom{mn}{d}$. -/
theorem finrank_bzExtAlgDeg (q : K) (hq : q ≠ 0) (n m K_deg : ℕ) :
    Module.finrank K (BZExtAlgDeg (K := K) q n m K_deg) = (m * n).choose K_deg := by
  rw [(bzExtAlgDegEquiv q hq n m K_deg).finrank_eq, finrank_qExtNMDeg]


end BZFlatness

end Papers.arxiv_1210_6437
