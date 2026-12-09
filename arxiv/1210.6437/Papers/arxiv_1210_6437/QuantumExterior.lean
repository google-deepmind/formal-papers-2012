/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.Coalgebra.Basic
public import PaperLib.Algebra.QuantumGroup.DrinfeldJimbo.TypeA
public import Papers.arxiv_1210_6437.QuantumBinomial
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Pivotal

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# $U_q(\mathfrak{sl}_n)$, the Quantum Exterior Algebra $\bigwedge_q^\bullet \mathbb{C}_q^n$, and
Coalgebra Structure

Formalizes Section 3.1 (through Lemma 3.1.2 `le:coalg`) of Cautis–Kamnitzer–Morrison, *Webs and
quantum skew Howe duality* (`arXiv:1210.6437v4`):
- The Hopf algebra $U_q(\mathfrak{sl}_n)$ (`PaperLib.DrinfeldJimbo.TypeA.UqSl`) under the
  Cartan-involution generator relabelling so Eqs. (3.1)–(3.3) match verbatim.
- The group-like pivotal element $K_{2\rho} = \prod_{j=1}^{n-1} K_j^{j(n-j)}$ implementing $S^2$,
  endowing `FiniteHopfModuleCat K (UqSl K q n)` with a `TauCeti.PivotalCategory` structure.
- The quantum exterior algebra $\bigwedge_q^\bullet \mathbb{C}_q^n$ and its graded pieces
  $\bigwedge_q^k \mathbb{C}_q^n$ as $U_q(\mathfrak{sl}_n)$-modules.
- **Lemma 3.1.2 (`le:coalg`)**: coassociative coalgebra structure on $\bigwedge_q^\bullet
  \mathbb{C}_q^n$.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

/-! ### 1. $U_q(\mathfrak{sl}_n)$ in CKM conventions and the pivotal element $K_{2\rho}$ -/

section UqSlCKM

variable {K : Type*} [Field K]

/-- CKM raising generator $E_i \in U_q(\mathfrak{sl}_n)$, realized as `f i` in `UqSl K q n`. -/
@[expose] def ckmE (q : K) {n : ℕ} (i : Fin (n - 1)) : UqSl K q n := f (typeADatum n) q i
/-- CKM lowering generator $F_i \in U_q(\mathfrak{sl}_n)$, realized as `e i` in `UqSl K q n`. -/
@[expose] def ckmF (q : K) {n : ℕ} (i : Fin (n - 1)) : UqSl K q n := e (typeADatum n) q i
/-- CKM Cartan generator $K_i \in U_q(\mathfrak{sl}_n)$, realized as `kInv i` in `UqSl K q n`. -/
@[expose] def ckmK (q : K) {n : ℕ} (i : Fin (n - 1)) : UqSl K q n := kInv (typeADatum n) q i
/-- Inverse Cartan generator $K_i^{-1} \in U_q(\mathfrak{sl}_n)$, realized as `k i`. -/
@[expose] def ckmKInv (q : K) {n : ℕ} (i : Fin (n - 1)) : UqSl K q n := k (typeADatum n) q i

@[simp] theorem comul_ckmE (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.comul (R := K) (ckmE q i) = ckmE q i ⊗ₜ[K] ckmK q i + 1 ⊗ₜ[K] ckmE q i :=
  comul_f (typeADatum n) q i
@[simp] theorem comul_ckmF (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.comul (R := K) (ckmF q i) = ckmF q i ⊗ₜ[K] 1 + ckmKInv q i ⊗ₜ[K] ckmF q i :=
  comul_e (typeADatum n) q i
@[simp] theorem comul_ckmK (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.comul (R := K) (ckmK q i) = ckmK q i ⊗ₜ[K] ckmK q i := comul_kInv (typeADatum n) q i
@[simp] theorem comul_ckmKInv (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.comul (R := K) (ckmKInv q i) = ckmKInv q i ⊗ₜ[K] ckmKInv q i :=
  comul_k (typeADatum n) q i
@[simp] theorem antipode_ckmE (q : K) {n : ℕ} (i : Fin (n - 1)) :
    HopfAlgebra.antipode K (ckmE q i) = -(ckmE q i * ckmKInv q i) := antipode_f (typeADatum n) q i
@[simp] theorem antipode_ckmF (q : K) {n : ℕ} (i : Fin (n - 1)) :
    HopfAlgebra.antipode K (ckmF q i) = -(ckmK q i * ckmF q i) := antipode_e (typeADatum n) q i
@[simp] theorem antipode_ckmK (q : K) {n : ℕ} (i : Fin (n - 1)) :
    HopfAlgebra.antipode K (ckmK q i) = ckmKInv q i := antipode_kInv (typeADatum n) q i
@[simp] theorem antipode_ckmKInv (q : K) {n : ℕ} (i : Fin (n - 1)) :
    HopfAlgebra.antipode K (ckmKInv q i) = ckmK q i := antipode_k (typeADatum n) q i
@[simp] theorem counit_ckmE (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.counit (R := K) (ckmE q i) = 0 := counit_f (typeADatum n) q i
@[simp] theorem counit_ckmF (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.counit (R := K) (ckmF q i) = 0 := counit_e (typeADatum n) q i

@[simp]
theorem counit_ckmK (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.counit (R := K) (ckmK q i) = 1 :=
  counit_kInv (typeADatum n) q i

@[simp]
theorem counit_ckmKInv (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.counit (R := K) (ckmKInv q i) = 1 :=
  counit_k (typeADatum n) q i

theorem ckmK_mul_ckmKInv (q : K) {n : ℕ} (i : Fin (n - 1)) :
    ckmK q i * ckmKInv q i = 1 :=
  kInv_mul_k (typeADatum n) q i

theorem ckmKInv_mul_ckmK (q : K) {n : ℕ} (i : Fin (n - 1)) :
    ckmKInv q i * ckmK q i = 1 :=
  k_mul_kInv (typeADatum n) q i

theorem ckmK_comm (q : K) {n : ℕ} (i j : Fin (n - 1)) :
    Commute (ckmK q i) (ckmK q j) :=
  kInv_mul_kInv (typeADatum n) q i j

/-- Unit element corresponding to `ckmK q i`. -/
def ckmKUnit (q : K) {n : ℕ} (i : Fin (n - 1)) : (UqSl K q n)ˣ where
  val := ckmK q i
  inv := ckmKInv q i
  val_inv := ckmK_mul_ckmKInv q i
  inv_val := ckmKInv_mul_ckmK q i

/-- The weight exponent `(j + 1) * (n - 1 - j)` of simple root $\alpha_{j+1}$ in $2\rho$. -/
def twoRhoCoeff (n : ℕ) (j : Fin (n - 1)) : ℕ :=
  (j.val + 1) * (n - 1 - j.val)

/-- The Cartan pairing $\langle 2\rho, \alpha_i \rangle = 2$ for every simple root $i$ in type
$A_{n-1}$. -/
theorem sum_twoRhoCoeff_cartanEntry {n : ℕ} (i : Fin (n - 1)) :
    ∑ j : Fin (n - 1), (twoRhoCoeff n j : ℤ) * cartanEntry j i = 2 := by
  have hi : i.val < n - 1 := i.isLt
  have hterm : ∀ j : Fin (n - 1),
      (twoRhoCoeff n j : ℤ) * cartanEntry j i =
        (if j = i then 2 * (twoRhoCoeff n j : ℤ) else 0) -
        (if j.val + 1 = i.val then (twoRhoCoeff n j : ℤ) else 0) -
        (if i.val + 1 = j.val then (twoRhoCoeff n j : ℤ) else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji
      rw [cartanEntry_self]
      simp only [↓reduceIte, Nat.add_eq_left, one_ne_zero, sub_zero]; ring
    · by_cases hpred : j.val + 1 = i.val
      · rw [cartanEntry_of_adj (Or.inl hpred)]
        have hnot : ¬ (i.val + 1 = j.val) := by omega
        simp [hji, hpred, hnot]
      · by_cases hsucc : i.val + 1 = j.val
        · rw [cartanEntry_of_adj (Or.inr hsucc)]
          simp [hji, hpred, hsucc]
        · have hdist : j.val + 2 ≤ i.val ∨ i.val + 2 ≤ j.val := by
            have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
            omega
          rw [cartanEntry_of_dist hdist]
          simp [hji, hpred, hsucc]
  have hsplit : ∑ j : Fin (n - 1), (twoRhoCoeff n j : ℤ) * cartanEntry j i =
      2 * (twoRhoCoeff n i : ℤ) -
      (if h : 0 < i.val then (twoRhoCoeff n ⟨i.val - 1, by omega⟩ : ℤ) else 0) -
      (if h : i.val + 1 < n - 1 then (twoRhoCoeff n ⟨i.val + 1, h⟩ : ℤ) else 0) := by
    simp_rw [hterm, sum_sub_distrib]
    congr 1
    · congr 1
      · simp
      · by_cases h0 : 0 < i.val
        · simp only [h0, ↓reduceDIte]
          rw [sum_eq_single ⟨i.val - 1, by omega⟩]
          · simp [show i.val - 1 + 1 = i.val by omega]
          · intro j _ hne
            have hne' : j.val + 1 ≠ i.val := fun heq ↦ hne (Fin.ext (by dsimp; omega))
            simp [hne']
          · intro hmem; exact absurd (mem_univ _) hmem
        · simp only [h0, ↓reduceDIte]
          refine sum_eq_zero fun j _ ↦ ?_
          have : j.val + 1 ≠ i.val := by omega
          simp [this]
    · by_cases hs : i.val + 1 < n - 1
      · simp only [hs, ↓reduceDIte]
        rw [sum_eq_single ⟨i.val + 1, hs⟩]
        · simp
        · intro j _ hne
          have hne' : i.val + 1 ≠ j.val := fun heq ↦ hne (Fin.ext heq.symm)
          simp [hne']
        · intro hmem; exact absurd (mem_univ _) hmem
      · simp only [hs, ↓reduceDIte]
        refine sum_eq_zero fun j _ ↦ ?_
        have hj : j.val < n - 1 := j.isLt
        have : i.val + 1 ≠ j.val := by omega
        simp [this]
  rw [hsplit]
  unfold twoRhoCoeff
  split_ifs with h0 hs
  · zify [(by omega : i.val - 1 ≤ n - 1), (by omega : i.val + 1 ≤ n - 1),
      (by omega : i.val ≤ n - 1), (by omega : 1 ≤ i.val)]
    ring
  · have h1 : (i.val : ℤ) + 1 = ((n - 1 : ℕ) : ℤ) := by
      exact_mod_cast (by omega : i.val + 1 = n - 1)
    zify [show i.val - 1 ≤ n - 1 by omega, show i.val ≤ n - 1 by omega, show 1 ≤ i.val by omega]
    rw [← h1]; ring
  · have h0' : i.val = 0 := by omega
    simp only [h0', zero_add, Nat.sub_zero]
    zify [show 1 ≤ n - 1 by omega]
    ring
  · have h0' : i.val = 0 := by omega
    have h1' : n - 1 = 1 := by omega
    simp [h0', h1']

/-- The pivotal group-like unit
$K_{2\rho} = \prod_{j=1}^{n-1} K_j^{j(n-j)} \in U_q(\mathfrak{sl}_n)^\times$. -/
def pivotalUnit (q : K) (n : ℕ) : (UqSl K q n)ˣ :=
  (List.finRange (n - 1)).foldr (fun j acc ↦ (ckmKUnit q j) ^ (twoRhoCoeff n j) * acc) 1

private theorem foldr_comm_prod_mul_left {α : Type*} {M : Type*} [Ring M] [Algebra K M]
    (f : α → M) (c : α → K) (x : M) (L : List α)
    (hstep : ∀ a ∈ L, f a * x = (c a) • (x * f a)) :
    (L.foldr (fun a acc ↦ f a * acc) 1) * x =
      (L.map c).prod • (x * L.foldr (fun a acc ↦ f a * acc) 1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, mul_assoc]
    rw [ih (fun b hb ↦ hstep b (List.mem_cons_of_mem a hb))]
    rw [mul_smul_comm, ← mul_assoc, hstep a List.mem_cons_self, smul_mul_assoc, smul_smul,
      mul_comm ((List.map c L).prod), mul_assoc]

theorem pivotalUnit_isGroupLike (q : K) (n : ℕ) :
    IsGroupLikeElem K ((pivotalUnit q n : (UqSl K q n)ˣ) : UqSl K q n) := by
  unfold pivotalUnit
  have hgl_one : IsGroupLikeElem K (1 : UqSl K q n) :=
    ⟨Bialgebra.counit_one, Bialgebra.comul_one⟩
  have hgl_mul : ∀ {x y : UqSl K q n}, IsGroupLikeElem K x → IsGroupLikeElem K y →
      IsGroupLikeElem K (x * y) := fun hx hy ↦
    ⟨by rw [Bialgebra.counit_mul, hx.counit_eq_one, hy.counit_eq_one, mul_one],
     by rw [Bialgebra.comul_mul, hx.comul_eq_tmul_self, hy.comul_eq_tmul_self,
        Algebra.TensorProduct.tmul_mul_tmul]⟩
  have hgl_pow : ∀ {x : UqSl K q n} (m : ℕ), IsGroupLikeElem K x → IsGroupLikeElem K (x ^ m) := by
    intro x m hx
    induction m with
    | zero => rw [pow_zero]; exact hgl_one
    | succ m ih => rw [pow_succ]; exact hgl_mul ih hx
  have hgl : ∀ j : Fin (n - 1), IsGroupLikeElem K (ckmK q j) := fun j ↦
    ⟨counit_ckmK q j, comul_ckmK q j⟩
  suffices h : ∀ L : List (Fin (n - 1)),
      IsGroupLikeElem K
        (((L.foldr (fun j acc ↦ (ckmKUnit q j) ^ (twoRhoCoeff n j) * acc) 1 :
          (UqSl K q n)ˣ) : UqSl K q n)) from h _
  intro L
  induction L with
  | nil => exact hgl_one
  | cons j L ih =>
    simp only [List.foldr_cons, Units.val_mul, Units.val_pow_eq_pow_val]
    exact hgl_mul (hgl_pow (twoRhoCoeff n j) (hgl j)) ih

private theorem ckmK_pow_mul_ckmE {q : K} (hq : q ≠ 0) {n : ℕ} (j i : Fin (n - 1)) (m : ℕ) :
    ckmK q j ^ m * ckmE q i = (q ^ ((m : ℤ) * cartanEntry j i)) • (ckmE q i * ckmK q j ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc]
    have h1 : ckmK q j * ckmE q i = (q ^ cartanEntry j i) • (ckmE q i * ckmK q j) := by
      simpa [ckmK, ckmE, symmetrizedMatrix_typeADatum] using kInv_mul_f (typeADatum n) q j i
    rw [h1, smul_mul_assoc, smul_smul, ← zpow_add₀ hq, mul_assoc]
    congr 2; push_cast; ring

private theorem ckmK_pow_mul_ckmF {q : K} (hq : q ≠ 0) {n : ℕ} (j i : Fin (n - 1)) (m : ℕ) :
    ckmK q j ^ m * ckmF q i =
      (q ^ (-((m : ℤ) * cartanEntry j i))) • (ckmF q i * ckmK q j ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc]
    have h1 : ckmK q j * ckmF q i = (q ^ (-cartanEntry j i)) • (ckmF q i * ckmK q j) := by
      simpa [ckmK, ckmF, symmetrizedMatrix_typeADatum] using kInv_mul_e (typeADatum n) q j i
    rw [h1, smul_mul_assoc, smul_smul, ← zpow_add₀ hq, mul_assoc]
    congr 2; push_cast; ring

private theorem list_prod_zpow {q : K} (hq : q ≠ 0) {α : Type*} (L : List α) (g : α → ℤ) :
    (L.map fun a ↦ q ^ (g a)).prod = q ^ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, zpow_add₀ hq]

private theorem pivotalUnit_val_eq_foldr (q : K) (n : ℕ) :
    ((pivotalUnit q n : (UqSl K q n)ˣ) : UqSl K q n) =
      (List.finRange (n - 1)).foldr (fun j acc ↦ ckmK q j ^ (twoRhoCoeff n j) * acc) 1 := by
  unfold pivotalUnit
  suffices h : ∀ L : List (Fin (n - 1)),
      ((L.foldr (fun j acc ↦ (ckmKUnit q j) ^ (twoRhoCoeff n j) * acc) 1 :
        (UqSl K q n)ˣ) : UqSl K q n) =
        L.foldr (fun j acc ↦ ckmK q j ^ (twoRhoCoeff n j) * acc) 1 from h _
  intro L
  induction L with
  | nil => rfl
  | cons j L ih => simp only [List.foldr_cons, Units.val_mul, Units.val_pow_eq_pow_val, ih]; rfl

theorem pivotalUnit_mul_ckmE {q : K} (hq : q ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    (pivotalUnit q n : UqSl K q n) * ckmE q i =
      (q ^ (2 : ℤ)) • (ckmE q i * (pivotalUnit q n : UqSl K q n)) := by
  rw [pivotalUnit_val_eq_foldr]
  have h := foldr_comm_prod_mul_left (K := K)
    (fun j ↦ ckmK q j ^ (twoRhoCoeff n j))
    (fun j ↦ q ^ ((twoRhoCoeff n j : ℤ) * cartanEntry j i))
    (ckmE q i) (List.finRange (n - 1))
    (fun j _ ↦ ckmK_pow_mul_ckmE hq j i (twoRhoCoeff n j))
  rw [h, list_prod_zpow hq]
  have hsum : ((List.finRange (n - 1)).map
      fun j ↦ (twoRhoCoeff n j : ℤ) * cartanEntry j i).sum = 2 := by
    rw [← Fin.sum_univ_def, sum_twoRhoCoeff_cartanEntry]
  rw [hsum]

theorem pivotalUnit_mul_ckmF {q : K} (hq : q ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    (pivotalUnit q n : UqSl K q n) * ckmF q i =
      (q ^ (-2 : ℤ)) • (ckmF q i * (pivotalUnit q n : UqSl K q n)) := by
  rw [pivotalUnit_val_eq_foldr]
  have h := foldr_comm_prod_mul_left (K := K)
    (fun j ↦ ckmK q j ^ (twoRhoCoeff n j))
    (fun j ↦ q ^ (-((twoRhoCoeff n j : ℤ) * cartanEntry j i)))
    (ckmF q i) (List.finRange (n - 1))
    (fun j _ ↦ ckmK_pow_mul_ckmF hq j i (twoRhoCoeff n j))
  rw [h, list_prod_zpow hq]
  have hsum : ((List.finRange (n - 1)).map
      fun j ↦ -((twoRhoCoeff n j : ℤ) * cartanEntry j i)).sum = -2 := by
    rw [← Fin.sum_univ_def, sum_neg_distrib, sum_twoRhoCoeff_cartanEntry]
  rw [hsum]

theorem pivotalUnit_comm_ckmK (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Commute (pivotalUnit q n : UqSl K q n) (ckmK q i) := by
  rw [pivotalUnit_val_eq_foldr]
  suffices h : ∀ L : List (Fin (n - 1)),
      Commute (L.foldr (fun j acc ↦ ckmK q j ^ (twoRhoCoeff n j) * acc) 1) (ckmK q i) from h _
  intro L
  induction L with
  | nil => exact Commute.one_left _
  | cons j L ih =>
    simp only [List.foldr_cons]
    exact ((ckmK_comm q j i).pow_left _).mul_left ih

/-- The square of the Hopf antipode on $U_q(\mathfrak{sl}_n)$ is conjugation by $K_{2\rho}$:
$S^2(a) = K_{2\rho} a K_{2\rho}^{-1}$ for every $a \in U_q(\mathfrak{sl}_n)$. -/
theorem antipode_antipode_eq_pivotalUnit_conj {q : K} (hq : q ≠ 0) (n : ℕ) (a : UqSl K q n) :
    HopfAlgebra.antipode K (HopfAlgebra.antipode K a) =
      (pivotalUnit q n : UqSl K q n) * a * ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ) := by
  let lhs : UqSl K q n →ₐ[K] UqSl K q n :=
    { toFun := fun x ↦ HopfAlgebra.antipode K (HopfAlgebra.antipode K x)
      map_one' := by simp [HopfAlgebra.antipode_one]
      map_mul' := fun x y ↦ by simp [HopfAlgebra.antipode_mul_antidistrib]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp
      commutes' := fun r ↦ by
        simp [Algebra.algebraMap_eq_smul_one, HopfAlgebra.antipode_one] }
  let rhs : UqSl K q n →ₐ[K] UqSl K q n :=
    { toFun := fun x ↦
        (pivotalUnit q n : UqSl K q n) * x * ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [mul_assoc]
        rw [← mul_assoc ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ).val, Units.inv_mul, one_mul]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [mul_add, add_mul]
      commutes' := fun r ↦ by
        simp [Algebra.algebraMap_eq_smul_one] }
  -- Fold antipode squared and conjugation by `pivotalUnit` into `lhs` and `rhs`.
  change lhs a = rhs a
  have hEq : lhs = rhs := by
    apply hom_ext_of_k (typeADatum n) q
    · intro i
      -- Unfold `lhs`, `rhs`, and fold `e (typeADatum n) q i` into `ckmF q i`.
      change HopfAlgebra.antipode K (HopfAlgebra.antipode K (ckmF q i)) =
        (pivotalUnit q n : UqSl K q n) * ckmF q i * ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ)
      rw [antipode_ckmF, map_neg, HopfAlgebra.antipode_mul_antidistrib, antipode_ckmF,
        antipode_ckmK, neg_mul, neg_neg, pivotalUnit_mul_ckmF hq i, smul_mul_assoc, mul_assoc]
      have hu : ((pivotalUnit q n : (UqSl K q n)ˣ) : UqSl K q n) *
          ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ) = 1 := Units.mul_inv (pivotalUnit q n)
      rw [mul_assoc (ckmF q i), hu, mul_one]
      have hcomm : ckmF q i * ckmKInv q i = (q ^ (-2 : ℤ)) • (ckmKInv q i * ckmF q i) := by
        have hke := k_mul_e (typeADatum n) q i i
        rw [symmetrizedMatrix_typeADatum, cartanEntry_self] at hke
        -- Fold Drinfeld–Jimbo `k`/`e` into `ckmKInv`/`ckmF` in `hke`.
        change ckmKInv q i * ckmF q i = q ^ (2 : ℤ) • (ckmF q i * ckmKInv q i) at hke
        calc ckmF q i * ckmKInv q i
            = (q ^ (-2 : ℤ)) • ((q ^ (2 : ℤ)) • (ckmF q i * ckmKInv q i)) := by
              rw [smul_smul, ← zpow_add₀ hq]; simp
          _ = (q ^ (-2 : ℤ)) • (ckmKInv q i * ckmF q i) := by rw [← hke]
      rw [hcomm, mul_smul_comm, ← mul_assoc, ckmK_mul_ckmKInv, one_mul]
    · intro i
      -- Unfold `lhs`, `rhs`, and fold `f (typeADatum n) q i` into `ckmE q i`.
      change HopfAlgebra.antipode K (HopfAlgebra.antipode K (ckmE q i)) =
        (pivotalUnit q n : UqSl K q n) * ckmE q i * ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ)
      rw [antipode_ckmE, map_neg, HopfAlgebra.antipode_mul_antidistrib, antipode_ckmE,
        antipode_ckmKInv, mul_neg, neg_neg, pivotalUnit_mul_ckmE hq i, smul_mul_assoc, mul_assoc]
      have hu : ((pivotalUnit q n : (UqSl K q n)ˣ) : UqSl K q n) *
          ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ) = 1 := Units.mul_inv (pivotalUnit q n)
      rw [hu, mul_one]
      have hcomm : ckmK q i * ckmE q i = (q ^ (2 : ℤ)) • (ckmE q i * ckmK q i) := by
        simpa [ckmK, ckmE, symmetrizedMatrix_typeADatum, cartanEntry_self] using
          kInv_mul_f (typeADatum n) q i i
      rw [← mul_assoc, hcomm, smul_mul_assoc, mul_assoc, ckmK_mul_ckmKInv, mul_one]
    · intro i
      -- Unfold `lhs`, `rhs`, and fold `k (typeADatum n) q i` into `ckmKInv q i`.
      change HopfAlgebra.antipode K (HopfAlgebra.antipode K (ckmKInv q i)) =
        (pivotalUnit q n : UqSl K q n) * ckmKInv q i * ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ)
      rw [antipode_ckmKInv, antipode_ckmK]
      have hc : Commute (pivotalUnit q n : UqSl K q n) (ckmKInv q i) := by
        have h := (pivotalUnit_comm_ckmK q i).eq
        calc (pivotalUnit q n : UqSl K q n) * ckmKInv q i
            = ckmKInv q i * (ckmK q i * (pivotalUnit q n : UqSl K q n)) * ckmKInv q i := by
              rw [← mul_assoc, ckmKInv_mul_ckmK, one_mul]
          _ = ckmKInv q i * ((pivotalUnit q n : UqSl K q n) * ckmK q i) * ckmKInv q i := by
              rw [← h]
          _ = ckmKInv q i * (pivotalUnit q n : UqSl K q n) := by
              rw [mul_assoc, mul_assoc, ckmK_mul_ckmKInv, mul_one]
      rw [hc.eq, mul_assoc, Units.mul_inv, mul_one]
  exact congrArg (fun φ ↦ φ a) hEq

/-- The rigid structure on `FiniteHopfModuleCat K (UqSl K q n)` whose left and right duals both
equal the contragredient `dual M`, obtained from `K_{2\rho}`. -/
@[instance_reducible]
def uqSlRigidCategory {q : K} (hq : q ≠ 0) (n : ℕ) :
    RigidCategory (FiniteHopfModuleCat K (UqSl K q n)) :=
  rigidCategoryOfIsoDoubleRightDual
    (FiniteHopfModuleCat.unitEvalNatIso (pivotalUnit q n)
      (antipode_antipode_eq_pivotalUnit_conj hq n)).app

/-- The pivotal structure on `FiniteHopfModuleCat K (UqSl K q n)` given by $K_{2\rho}$. -/
@[instance_reducible]
def uqSlPivotalCategory {q : K} (hq : q ≠ 0) (n : ℕ) :
    @PivotalCategory (FiniteHopfModuleCat K (UqSl K q n)) _ _ (uqSlRigidCategory hq n) :=
  letI := FiniteHopfModuleCat.unitEvalNatIso_isMonoidal
    (antipode_antipode_eq_pivotalUnit_conj hq n) (pivotalUnit_isGroupLike q n)
  pivotalCategoryOfRightRigid
    (FiniteHopfModuleCat.unitEvalNatIso (pivotalUnit q n)
      (antipode_antipode_eq_pivotalUnit_conj hq n))

end UqSlCKM

/-! ### 2. The quantum exterior algebra $\bigwedge_q^\bullet \mathbb{C}_q^n$ and graded pieces -/

section QuantumExteriorAlgebra

variable {K : Type*} [Field K]

/-- Subsets of `Fin n` of cardinality `k`, indexing the basis `{x_S}` of
$\bigwedge_q^k \mathbb{C}_q^n$. -/
abbrev SubsetCard (n k : ℕ) : Type := {S : Finset (Fin n) // S.card = k}

/-- The degree-`k` quantum exterior power $\bigwedge_q^k \mathbb{C}_q^n$ as a `K`-vector space. -/
abbrev QExtDeg (K : Type*) [Field K] (n k : ℕ) : Type _ :=
  SubsetCard n k →₀ K

/-- The basis element `x_S ∈ ⋀_q^k ℂ_q^n` for a `k`-element subset `S ⊆ Fin n`. -/
def qExtBasis (K : Type*) [Field K] {n k : ℕ} (S : SubsetCard n k) : QExtDeg K n k :=
  Finsupp.single S 1

/-- The full quantum exterior space $\bigwedge_q^\bullet \mathbb{C}_q^n$. -/
abbrev QExt (K : Type*) [Field K] (n : ℕ) : Type _ :=
  Finset (Fin n) →₀ K

/-- The basis element `x_S ∈ ⋀_q^• ℂ_q^n`. -/
def qExtFullBasis (K : Type*) [Field K] {n : ℕ} (S : Finset (Fin n)) : QExt K n :=
  Finsupp.single S 1

/-- Bilinear quantum wedge multiplication on $\bigwedge_q^\bullet \mathbb{C}_q^n$. -/
def qExtWedge (q : K) (n : ℕ) : QExt K n →ₗ[K] QExt K n →ₗ[K] QExt K n :=
  Finsupp.lsum K fun S ↦
    LinearMap.smulRight (LinearMap.id (R := K)) <|
      Finsupp.lsum K fun T ↦
        if Disjoint S T then ((-q) ^ (invCount S T)) • Finsupp.lsingle (S ∪ T) else 0

theorem qExtWedge_basis (q : K) {n : ℕ} (S T : Finset (Fin n)) :
    qExtWedge q n (qExtFullBasis K S) (qExtFullBasis K T) =
      if Disjoint S T then ((-q) ^ (invCount S T)) • qExtFullBasis K (S ∪ T) else 0 := by
  simp only [qExtWedge, qExtFullBasis, Finsupp.lsum_single, LinearMap.smulRight_apply,
    LinearMap.id_apply, one_smul]
  split_ifs <;> simp

/-- Associativity of the quantum exterior multiplication `∧_q`. -/
theorem qExtWedge_assoc (q : K) {n : ℕ} (u v w : QExt K n) :
    qExtWedge q n (qExtWedge q n u v) w = qExtWedge q n u (qExtWedge q n v w) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single S a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single T b =>
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | single U c =>
        have hs : Finsupp.single S a = a • qExtFullBasis K S := by simp [qExtFullBasis]
        have ht : Finsupp.single T b = b • qExtFullBasis K T := by simp [qExtFullBasis]
        have hu : Finsupp.single U c = c • qExtFullBasis K U := by simp [qExtFullBasis]
        rw [hs, ht, hu]
        simp only [map_smul, LinearMap.smul_apply]
        congr 3
        rw [qExtWedge_basis, qExtWedge_basis]
        by_cases hST : Disjoint S T <;> by_cases hTU : Disjoint T U <;>
          by_cases hSU : Disjoint S U
        · have hST_U : Disjoint (S ∪ T) U := disjoint_union_left.mpr ⟨hSU, hTU⟩
          have hS_TU : Disjoint S (T ∪ U) := disjoint_union_right.mpr ⟨hST, hSU⟩
          simp only [hST, hTU, hST_U, hS_TU, ↓reduceIte, map_smul, LinearMap.smul_apply,
            qExtWedge_basis, smul_smul, invCount_union_left hST, invCount_union_right hTU,
            Finset.union_assoc]
          rw [← pow_add, ← pow_add]
          congr 2; omega
        · have hST_U : ¬ Disjoint (S ∪ T) U := fun h ↦ hSU (disjoint_union_left.mp h).left
          have hS_TU : ¬ Disjoint S (T ∪ U) := fun h ↦ hSU (disjoint_union_right.mp h).right
          simp [hST, hTU, hST_U, hS_TU, qExtWedge_basis]
        · have hST_U : ¬ Disjoint (S ∪ T) U := fun h ↦ hTU (disjoint_union_left.mp h).right
          simp [hST, hTU, hST_U, qExtWedge_basis]
        · have hST_U : ¬ Disjoint (S ∪ T) U := fun h ↦ hTU (disjoint_union_left.mp h).right
          simp [hST, hTU, hST_U, qExtWedge_basis]
        · have hS_TU : ¬ Disjoint S (T ∪ U) := fun h ↦ hST (disjoint_union_right.mp h).left
          simp [hST, hTU, hS_TU, qExtWedge_basis]
        · have hS_TU : ¬ Disjoint S (T ∪ U) := fun h ↦ hST (disjoint_union_right.mp h).left
          simp [hST, hTU, hS_TU, qExtWedge_basis]
        · simp [hST, hTU]
        · simp [hST, hTU]

theorem qExtWedge_single_self (q : K) {n : ℕ} (i : Fin n) :
    qExtWedge q n (qExtFullBasis K {i}) (qExtFullBasis K {i}) = 0 := by
  rw [qExtWedge_basis]; simp

theorem qExtWedge_single_lt (q : K) {n : ℕ} {i j : Fin n} (hij : i < j) :
    qExtWedge q n (qExtFullBasis K {i}) (qExtFullBasis K {j}) +
      q • qExtWedge q n (qExtFullBasis K {j}) (qExtFullBasis K {i}) = 0 := by
  have hd1 : Disjoint ({i} : Finset (Fin n)) {j} := disjoint_singleton.mpr hij.ne
  have hd2 : Disjoint ({j} : Finset (Fin n)) {i} := hd1.symm
  have h1 : invCount ({i} : Finset (Fin n)) {j} = 1 := by
    rw [invCount_singleton_left]; simp [filter_singleton, hij]
  have h2 : invCount ({j} : Finset (Fin n)) {i} = 0 := by
    rw [invCount_singleton_left]; simp [filter_singleton, not_lt.mpr (le_of_lt hij)]
  rw [qExtWedge_basis, qExtWedge_basis]
  simp only [hd1, hd2, ↓reduceIte, h1, h2, Finset.union_comm {j} {i}, pow_one, pow_zero, one_smul]
  rw [← add_smul, neg_add_cancel, zero_smul]

/-! ### 3. Action of $U_q(\mathfrak{sl}_n)$ on $\bigwedge_q^k \mathbb{C}_q^n$ -/

/-- Swap element `a` for `b` in a subset `S`. -/
def swapElem {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) : Finset (Fin n) :=
  insert b (S.erase a)

theorem swapElem_mem_iff {n : ℕ} {S : Finset (Fin n)} {a b x : Fin n} :
    x ∈ swapElem S a b ↔ x = b ∨ (x ≠ a ∧ x ∈ S) := by
  simp [swapElem, mem_insert, mem_erase]

theorem card_swapElem {n : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ S) (hb : b ∉ S) : (swapElem S a b).card = S.card := by
  unfold swapElem
  have hnot : b ∉ S.erase a := fun h ↦ hb (mem_of_mem_erase h)
  rw [card_insert_of_notMem hnot, card_erase_of_mem ha]
  have hpos : 0 < S.card := card_pos.mpr ⟨a, ha⟩
  omega

theorem swapElem_swapElem {n : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ S) (hb : b ∉ S) : swapElem (swapElem S a b) b a = S := by
  ext x; simp only [swapElem_mem_iff]
  constructor
  · rintro (rfl | ⟨h1, rfl | ⟨_, hx⟩⟩)
    · exact ha
    · exact absurd rfl h1
    · exact hx
  · intro hx; by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr ⟨fun h ↦ hb (h ▸ hx), Or.inr ⟨hxa, hx⟩⟩

/-- Action of `ckmE q i` ($E_i$) on `QExtDeg K n k`. -/
def qExtActE (K : Type*) [Field K] {n k : ℕ} (i : Fin (n - 1)) :
    Module.End K (QExtDeg K n k) :=
  Finsupp.lsum K fun S ↦
    let a : Fin n := ⟨i.val + 1, by omega⟩
    let b : Fin n := ⟨i.val, by omega⟩
    if h : a ∈ S.val ∧ b ∉ S.val then
      Finsupp.lsingle ⟨swapElem S.val a b, (card_swapElem h.left h.right).trans S.property⟩
    else 0

/-- Action of `ckmF q i` ($F_i$) on `QExtDeg K n k`. -/
def qExtActF (K : Type*) [Field K] {n k : ℕ} (i : Fin (n - 1)) :
    Module.End K (QExtDeg K n k) :=
  Finsupp.lsum K fun S ↦
    let a : Fin n := ⟨i.val, by omega⟩
    let b : Fin n := ⟨i.val + 1, by omega⟩
    if h : a ∈ S.val ∧ b ∉ S.val then
      Finsupp.lsingle ⟨swapElem S.val a b, (card_swapElem h.left h.right).trans S.property⟩
    else 0

/-- Scalar weight of `ckmK q i` ($K_i$) on `x_S`. -/
@[expose] def qExtKWeight (q : K) {n : ℕ} (i : Fin (n - 1)) (S : Finset (Fin n)) : K :=
  let a : Fin n := ⟨i.val, by omega⟩; let b : Fin n := ⟨i.val + 1, by omega⟩
  if a ∈ S ∧ b ∉ S then q else if b ∈ S ∧ a ∉ S then q⁻¹ else 1

/-- Action of `ckmK q i` ($K_i$) on `QExtDeg K n k`. -/
def qExtActK (q : K) {n k : ℕ} (i : Fin (n - 1)) : Module.End K (QExtDeg K n k) :=
  Finsupp.lsum K fun S ↦ qExtKWeight q i S.val • Finsupp.lsingle S

/-- Action of `ckmKInv q i` ($K_i^{-1}$) on `QExtDeg K n k`. -/
def qExtActKInv (q : K) {n k : ℕ} (i : Fin (n - 1)) : Module.End K (QExtDeg K n k) :=
  Finsupp.lsum K fun S ↦ qExtKWeight q⁻¹ i S.val • Finsupp.lsingle S

theorem qExtActE_basis {n k : ℕ} (i : Fin (n - 1)) (S : SubsetCard n k) :
    qExtActE K i (qExtBasis K S) =
      if h : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S.val ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S.val then
        qExtBasis K ⟨swapElem S.val ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩,
          (card_swapElem h.left h.right).trans S.property⟩
      else 0 := by
  simp only [qExtActE, qExtBasis, Finsupp.lsum_single]
  split_ifs <;> simp

theorem qExtActF_basis {n k : ℕ} (i : Fin (n - 1)) (S : SubsetCard n k) :
    qExtActF K i (qExtBasis K S) =
      if h : (⟨i.val, by omega⟩ : Fin n) ∈ S.val ∧ (⟨i.val + 1, by omega⟩ : Fin n) ∉ S.val then
        qExtBasis K ⟨swapElem S.val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩,
          (card_swapElem h.left h.right).trans S.property⟩
      else 0 := by
  simp only [qExtActF, qExtBasis, Finsupp.lsum_single]
  split_ifs <;> simp

theorem qExtActK_basis (q : K) {n k : ℕ} (i : Fin (n - 1)) (S : SubsetCard n k) :
    qExtActK q i (qExtBasis K S) = qExtKWeight q i S.val • qExtBasis K S := by
  simp [qExtActK, qExtBasis]

theorem qExtActKInv_basis (q : K) {n k : ℕ} (i : Fin (n - 1)) (S : SubsetCard n k) :
    qExtActKInv q i (qExtBasis K S) = qExtKWeight q⁻¹ i S.val • qExtBasis K S := by
  simp [qExtActKInv, qExtBasis]

theorem qExtDeg_lhom_ext {n k : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    {φ ψ : QExtDeg K n k →ₗ[K] V}
    (h : ∀ S : SubsetCard n k, φ (qExtBasis K S) = ψ (qExtBasis K S)) : φ = ψ := by
  ext S; exact h S

theorem qExtKWeight_mul_inv {q : K} (hq : q ≠ 0) {n : ℕ} (i : Fin (n - 1))
    (S : Finset (Fin n)) : qExtKWeight q i S * qExtKWeight q⁻¹ i S = 1 := by
  unfold qExtKWeight
  by_cases h1 : (⟨i.val, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val + 1, by omega⟩ : Fin n) ∉ S
  · simp [h1, mul_inv_cancel₀ hq]
  · by_cases h2 : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S
    · simp [h2, inv_mul_cancel₀ hq]
    · simp [h1, h2]

theorem qExtKWeight_union {q : K} (hq : q ≠ 0) {n : ℕ} (i : Fin (n - 1))
    {S T : Finset (Fin n)} (hST : Disjoint S T) :
    qExtKWeight q i S * qExtKWeight q i T = qExtKWeight q i (S ∪ T) := by
  unfold qExtKWeight
  set a : Fin n := ⟨i.val, by omega⟩; set b : Fin n := ⟨i.val + 1, by omega⟩
  have hda : a ∈ S → a ∉ T := fun h ↦ Finset.disjoint_left.mp hST h
  have hdb : b ∈ S → b ∉ T := fun h ↦ Finset.disjoint_left.mp hST h
  by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;>
    by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T <;>
    simp_all

private theorem qExtKWeight_swapE {q : K} (hq : q ≠ 0) {n : ℕ} (j i : Fin (n - 1))
    {S : Finset (Fin n)}
    (ha : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S) (hb : (⟨i.val, by omega⟩ : Fin n) ∉ S) :
    qExtKWeight q j (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) =
      q ^ (cartanEntry j i) * qExtKWeight q j S := by
  unfold qExtKWeight
  set S' := swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩
  have hmem : ∀ x : Fin n, x ∈ S' ↔
      x = ⟨i.val, by omega⟩ ∨ (x ≠ ⟨i.val + 1, by omega⟩ ∧ x ∈ S) := fun _ ↦ swapElem_mem_iff
  by_cases hji : j = i
  · subst hji
    rw [cartanEntry_self]
    have h1 : (⟨j.val, by omega⟩ : Fin n) ∈ S' := (hmem _).mpr (Or.inl rfl)
    have h2 : (⟨j.val + 1, by omega⟩ : Fin n) ∉ S' := by
      rw [hmem]; push Not
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, fun h ↦ absurd rfl h⟩
    simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, ha, hb,
      not_true_eq_false, zpow_two]
    field_simp [hq]
  · by_cases h1 : j.val + 1 = i.val
    · rw [cartanEntry_of_adj (Or.inl h1)]
      have hj_lt : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ ∧
          (⟨j.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ :=
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
         fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      have hjp1 : (⟨j.val + 1, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ := Fin.ext h1
      have hm1 : (⟨j.val, by omega⟩ : Fin n) ∈ S' ↔ (⟨j.val, by omega⟩ : Fin n) ∈ S := by
        rw [hmem]; simp [hj_lt.left, hj_lt.right]
      have hm2 : (⟨j.val + 1, by omega⟩ : Fin n) ∈ S' := by
        rw [hjp1]; exact (hmem _).mpr (Or.inl rfl)
      have hm2S : (⟨j.val + 1, by omega⟩ : Fin n) ∉ S := by rwa [hjp1]
      simp only [hm1, hm2, hm2S, not_false_eq_true, not_true_eq_false, and_false, and_true,
        false_and, ↓reduceIte, zpow_neg, zpow_one]
      by_cases hjm : (⟨j.val, by omega⟩ : Fin n) ∈ S <;> simp [hjm, inv_mul_cancel₀ hq]
    · by_cases h2 : i.val + 1 = j.val
      · rw [cartanEntry_of_adj (Or.inr h2)]
        have hjp1_gt : (⟨j.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ ∧
            (⟨j.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ :=
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
           fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        have hj_eq : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := Fin.ext h2.symm
        have hm1 : (⟨j.val, by omega⟩ : Fin n) ∉ S' := by
          rw [hj_eq, hmem]; push Not
          exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, fun h ↦ absurd rfl h⟩
        have hm1S : (⟨j.val, by omega⟩ : Fin n) ∈ S := by rwa [hj_eq]
        have hm2 : (⟨j.val + 1, by omega⟩ : Fin n) ∈ S' ↔ (⟨j.val + 1, by omega⟩ : Fin n) ∈ S := by
          rw [hmem]; simp [hjp1_gt.left, hjp1_gt.right]
        simp only [hm1, hm1S, hm2, not_false_eq_true, not_true_eq_false, and_false, false_and,
          and_true, ↓reduceIte, zpow_neg, zpow_one]
        by_cases hjm : (⟨j.val + 1, by omega⟩ : Fin n) ∈ S <;> simp [hjm, inv_mul_cancel₀ hq]
      · have hdist : j.val + 2 ≤ i.val ∨ i.val + 2 ≤ j.val := by
          have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
          omega
        rw [cartanEntry_of_dist hdist]
        have hdisj1 : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ ∧
            (⟨j.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ :=
          ⟨fun h ↦ hji (Fin.ext (by simpa using congrArg Fin.val h)),
           fun h ↦ h2 (by simpa using (congrArg Fin.val h).symm)⟩
        have hdisj2 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ ∧
            (⟨j.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ :=
          ⟨fun h ↦ h1 (by simpa using congrArg Fin.val h),
           fun h ↦ hji (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))⟩
        have hm1 : (⟨j.val, by omega⟩ : Fin n) ∈ S' ↔ (⟨j.val, by omega⟩ : Fin n) ∈ S := by
          rw [hmem]; simp [hdisj1.left, hdisj1.right]
        have hm2 : (⟨j.val + 1, by omega⟩ : Fin n) ∈ S' ↔ (⟨j.val + 1, by omega⟩ : Fin n) ∈ S := by
          rw [hmem]; simp [hdisj2.left, hdisj2.right]
        simp [hm1, hm2]

private theorem qExtKWeight_swapF {q : K} (hq : q ≠ 0) {n : ℕ} (j i : Fin (n - 1))
    {S : Finset (Fin n)}
    (ha : (⟨i.val, by omega⟩ : Fin n) ∈ S) (hb : (⟨i.val + 1, by omega⟩ : Fin n) ∉ S) :
    qExtKWeight q j (swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) =
      q ^ (-cartanEntry j i) * qExtKWeight q j S := by
  set S' := swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
  have ha' : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S' := swapElem_mem_iff.mpr (Or.inl rfl)
  have hb' : (⟨i.val, by omega⟩ : Fin n) ∉ S' := by
    rw [swapElem_mem_iff]; push Not
    exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, fun h ↦ absurd rfl h⟩
  have h := qExtKWeight_swapE hq j i ha' hb'
  rw [swapElem_swapElem ha hb] at h
  rw [h, ← mul_assoc, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, one_mul]

private theorem swapElem_comm_of_disjoint {n : ℕ} {S : Finset (Fin n)} {a b c d : Fin n}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    swapElem (swapElem S c d) a b = swapElem (swapElem S a b) c d := by
  ext x; simp only [swapElem_mem_iff]
  by_cases hxa : x = a <;> by_cases hxb : x = b <;>
    by_cases hxc : x = c <;> by_cases hxd : x = d <;> simp_all

private theorem qExtActKInv_mul_F {q : K} (hq0 : q ≠ 0) {n k : ℕ} (i j : Fin (n - 1)) :
    qExtActKInv q (k := k) i * qExtActF K j =
      (q ^ cartanEntry i j) • (qExtActF K j * qExtActKInv q i) :=
  qExtDeg_lhom_ext fun S ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.smul_apply,
      qExtActKInv_basis, qExtActF_basis]
    split_ifs with h
    · rw [map_smul, qExtActKInv_basis, qExtActF_basis]
      simp only [h, smul_smul]; congr 1
      rw [qExtKWeight_swapF (inv_ne_zero hq0) i j h.left h.right, inv_zpow', neg_neg]
    · simp [qExtActF_basis, h]

private theorem qExtActKInv_mul_E {q : K} (hq0 : q ≠ 0) {n k : ℕ} (i j : Fin (n - 1)) :
    qExtActKInv q (k := k) i * qExtActE K j =
      (q ^ (-cartanEntry i j)) • (qExtActE K j * qExtActKInv q i) :=
  qExtDeg_lhom_ext fun S ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.smul_apply,
      qExtActKInv_basis, qExtActE_basis]
    split_ifs with h
    · rw [map_smul, qExtActKInv_basis, qExtActE_basis]
      simp only [h, smul_smul]; congr 1
      rw [qExtKWeight_swapE (inv_ne_zero hq0) i j h.left h.right, inv_zpow']
    · simp [qExtActE_basis, h]

private theorem qExtActFE_same {q : K} (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (i : Fin (n - 1)) :
    qExtActF K (k := k) i * qExtActE K i - qExtActE K i * qExtActF K i =
      (q - q⁻¹)⁻¹ • (qExtActKInv q i - qExtActK q i) :=
  qExtDeg_lhom_ext fun S ↦ by
    simp only [LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
      LinearMap.smul_apply, qExtActF_basis, qExtActE_basis, qExtActKInv_basis, qExtActK_basis]
    set a : Fin n := ⟨i.val, by omega⟩; set b : Fin n := ⟨i.val + 1, by omega⟩
    have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
    by_cases ha : a ∈ S.val <;> by_cases hb : b ∈ S.val
    · simp [ha, hb, qExtKWeight, a, b]
    · have ha' : a ∉ swapElem S.val a b := by rw [swapElem_mem_iff]; simp [hab]
      have hb' : b ∈ swapElem S.val a b := swapElem_mem_iff.mpr (Or.inl rfl)
      have hback : (⟨swapElem (swapElem S.val a b) b a, by
          rw [swapElem_swapElem ha hb]; exact S.property⟩ : SubsetCard n k) = S :=
        Subtype.ext (swapElem_swapElem ha hb)
      simp only [ha, hb, not_false_eq_true, and_self, false_and, ↓reduceDIte, ↓reduceIte,
        qExtActE_basis, ha', hb', map_zero, zero_sub, qExtKWeight, a, b, ← sub_smul, smul_smul]
      rw [hback, show (q - q⁻¹)⁻¹ * (q⁻¹ - q) = -1 by
        rw [← neg_sub q q⁻¹, mul_neg, inv_mul_cancel₀ hq], neg_one_smul]
    · have hb' : b ∉ swapElem S.val b a := by rw [swapElem_mem_iff]; simp [hab.symm]
      have ha' : a ∈ swapElem S.val b a := swapElem_mem_iff.mpr (Or.inl rfl)
      have hback : (⟨swapElem (swapElem S.val b a) a b, by
          rw [swapElem_swapElem hb ha]; exact S.property⟩ : SubsetCard n k) = S :=
        Subtype.ext (swapElem_swapElem hb ha)
      simp only [ha, hb, not_false_eq_true, and_self, false_and, ↓reduceDIte, ↓reduceIte,
        qExtActF_basis, ha', hb', map_zero, sub_zero, qExtKWeight, a, b, inv_inv,
        ← sub_smul, smul_smul]
      rw [hback, inv_mul_cancel₀ hq, one_smul]
    · simp [ha, hb, qExtKWeight, a, b]

private theorem qExtActFE_ne {n k : ℕ} (i j : Fin (n - 1)) (hij : i ≠ j) :
    qExtActF K (k := k) i * qExtActE K j = qExtActE K j * qExtActF K i :=
  qExtDeg_lhom_ext fun S ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, qExtActF_basis, qExtActE_basis]
    set ai : Fin n := ⟨i.val, by omega⟩; set bi : Fin n := ⟨i.val + 1, by omega⟩
    set aj : Fin n := ⟨j.val, by omega⟩; set bj : Fin n := ⟨j.val + 1, by omega⟩
    have hne_a : ai ≠ aj := fun h ↦ hij (Fin.ext (by simpa [ai, aj] using congrArg Fin.val h))
    have hne_b : bi ≠ bj := fun h ↦ hij (Fin.ext (by
      have := congrArg Fin.val h; dsimp [bi, bj] at this; omega))
    have hne_i : ai ≠ bi := fun h ↦ by have := congrArg Fin.val h; dsimp [ai, bi] at this; omega
    have hne_j : aj ≠ bj := fun h ↦ by have := congrArg Fin.val h; dsimp [aj, bj] at this; omega
    by_cases h1 : bj ∈ S.val ∧ aj ∉ S.val <;> by_cases h2 : ai ∈ S.val ∧ bi ∉ S.val
    · by_cases hbiaj : bi = aj
      · have hc1 : ¬ (ai ∈ swapElem S.val bj aj ∧ bi ∉ swapElem S.val bj aj) := by
          rw [hbiaj]; exact fun hc ↦ hc.right (swapElem_mem_iff.mpr (Or.inl rfl))
        have hc2 : ¬ (bj ∈ swapElem S.val ai bi ∧ aj ∉ swapElem S.val ai bi) := by
          rw [← hbiaj]; exact fun hc ↦ hc.right (swapElem_mem_iff.mpr (Or.inl rfl))
        simp [h1, h2, hc1, hc2, qExtActF_basis, qExtActE_basis, ai, bi, aj, bj]
      · by_cases haibj : ai = bj
        · have hc1 : ¬ (ai ∈ swapElem S.val bj aj ∧ bi ∉ swapElem S.val bj aj) := by
            rw [haibj]; intro hc
            rcases swapElem_mem_iff.mp hc.left with heq | ⟨hne, _⟩
            · exact hne_j heq.symm
            · exact hne rfl
          have hc2 : ¬ (bj ∈ swapElem S.val ai bi ∧ aj ∉ swapElem S.val ai bi) := by
            rw [← haibj]; intro hc
            rcases swapElem_mem_iff.mp hc.left with heq | ⟨hne, _⟩
            · exact hne_i heq
            · exact hne rfl
          simp [h1, h2, hc1, hc2, qExtActF_basis, qExtActE_basis, ai, bi, aj, bj]
        · have hc1 : ai ∈ swapElem S.val bj aj ∧ bi ∉ swapElem S.val bj aj := by
            simp [swapElem_mem_iff, h2.left, h2.right, hne_a, hne_b, hbiaj, haibj]
          have hc2 : bj ∈ swapElem S.val ai bi ∧ aj ∉ swapElem S.val ai bi := by
            simp [swapElem_mem_iff, h1.left, h1.right, hne_a.symm, hne_b.symm,
              Ne.symm hbiaj, Ne.symm haibj]
          have hset := swapElem_comm_of_disjoint (S := S.val) haibj hne_a hne_b hbiaj
          simp [h1, h2, qExtActF_basis, qExtActE_basis, hc1, hc2, ai, bi, aj, bj, hset]
    · by_cases hc1 : ai ∈ swapElem S.val bj aj ∧ bi ∉ swapElem S.val bj aj
      · exfalso
        by_cases haibj : ai = bj
        · rw [haibj, swapElem_mem_iff] at hc1
          rcases hc1.left with heq | ⟨hne, _⟩
          · exact hne_j heq.symm
          · exact hne rfl
        · have haiS : ai ∈ S.val := by
            rcases swapElem_mem_iff.mp hc1.left with heq | ⟨_, h⟩
            · exact absurd heq hne_a
            · exact h
          have hbiS : bi ∈ S.val := by by_contra hbi; exact h2 ⟨haiS, hbi⟩
          exact hc1.right (swapElem_mem_iff.mpr (Or.inr ⟨hne_b, hbiS⟩))
      · simp [h1, h2, hc1, qExtActF_basis, ai, bi, aj, bj]
    · by_cases hc2 : bj ∈ swapElem S.val ai bi ∧ aj ∉ swapElem S.val ai bi
      · exfalso
        have hbjS : bj ∈ S.val := by
          rcases swapElem_mem_iff.mp hc2.left with heq | ⟨_, h⟩
          · exact absurd heq.symm hne_b
          · exact h
        have hajS : aj ∈ S.val := by by_contra haj; exact h1 ⟨hbjS, haj⟩
        exact hc2.right (swapElem_mem_iff.mpr (Or.inr ⟨hne_a.symm, hajS⟩))
      · simp [h1, h2, hc2, qExtActE_basis, ai, bi, aj, bj]
    · simp [h1, h2, ai, bi, aj, bj]

private theorem qExtActF_far_comm {n k : ℕ} (i j : Fin (n - 1))
    (hdist : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    qExtActF K (k := k) i * qExtActF K j = qExtActF K j * qExtActF K i :=
  qExtDeg_lhom_ext fun S ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, qExtActF_basis]
    set ai : Fin n := ⟨i.val, by omega⟩; set bi : Fin n := ⟨i.val + 1, by omega⟩
    set aj : Fin n := ⟨j.val, by omega⟩; set bj : Fin n := ⟨j.val + 1, by omega⟩
    have h1 : ai ≠ aj := fun h ↦ by have := congrArg Fin.val h; dsimp [ai, aj] at this; omega
    have h2 : ai ≠ bj := fun h ↦ by have := congrArg Fin.val h; dsimp [ai, bj] at this; omega
    have h3 : bi ≠ aj := fun h ↦ by have := congrArg Fin.val h; dsimp [bi, aj] at this; omega
    have h4 : bi ≠ bj := fun h ↦ by have := congrArg Fin.val h; dsimp [bi, bj] at this; omega
    by_cases hi : ai ∈ S.val ∧ bi ∉ S.val <;> by_cases hj : aj ∈ S.val ∧ bj ∉ S.val
    · have hi' : ai ∈ swapElem S.val aj bj ∧ bi ∉ swapElem S.val aj bj := by
        simp [swapElem_mem_iff, hi.left, hi.right, h1, h2, h3, h4]
      have hj' : aj ∈ swapElem S.val ai bi ∧ bj ∉ swapElem S.val ai bi := by
        simp [swapElem_mem_iff, hj.left, hj.right, h1.symm, h2.symm, h3.symm, h4.symm]
      have hset := swapElem_comm_of_disjoint (S := S.val) h1 h2 h3 h4
      simp [hi, hj, qExtActF_basis, hi', hj', ai, bi, aj, bj, hset]
    · have hj' : ¬ (aj ∈ swapElem S.val ai bi ∧ bj ∉ swapElem S.val ai bi) := by
        simp [swapElem_mem_iff, hj, h1.symm, h2.symm, h3.symm, h4.symm]
      simp [hi, hj, hj', qExtActF_basis, ai, bi, aj, bj]
    · have hi' : ¬ (ai ∈ swapElem S.val aj bj ∧ bi ∉ swapElem S.val aj bj) := by
        simp [swapElem_mem_iff, hi, h1, h2, h3, h4]
      simp [hi, hj, hi', qExtActF_basis, ai, bi, aj, bj]
    · simp [hi, hj, ai, bi, aj, bj]

private theorem qExtActE_far_comm {n k : ℕ} (i j : Fin (n - 1))
    (hdist : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    qExtActE K (k := k) i * qExtActE K j = qExtActE K j * qExtActE K i :=
  qExtDeg_lhom_ext fun S ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, qExtActE_basis]
    set ai : Fin n := ⟨i.val, by omega⟩; set bi : Fin n := ⟨i.val + 1, by omega⟩
    set aj : Fin n := ⟨j.val, by omega⟩; set bj : Fin n := ⟨j.val + 1, by omega⟩
    have h1 : ai ≠ aj := fun h ↦ by have := congrArg Fin.val h; dsimp [ai, aj] at this; omega
    have h2 : ai ≠ bj := fun h ↦ by have := congrArg Fin.val h; dsimp [ai, bj] at this; omega
    have h3 : bi ≠ aj := fun h ↦ by have := congrArg Fin.val h; dsimp [bi, aj] at this; omega
    have h4 : bi ≠ bj := fun h ↦ by have := congrArg Fin.val h; dsimp [bi, bj] at this; omega
    by_cases hi : bi ∈ S.val ∧ ai ∉ S.val <;> by_cases hj : bj ∈ S.val ∧ aj ∉ S.val
    · have hi' : bi ∈ swapElem S.val bj aj ∧ ai ∉ swapElem S.val bj aj := by
        simp [swapElem_mem_iff, hi.left, hi.right, h1, h2, h3, h4]
      have hj' : bj ∈ swapElem S.val bi ai ∧ aj ∉ swapElem S.val bi ai := by
        simp [swapElem_mem_iff, hj.left, hj.right, h1.symm, h2.symm, h3.symm, h4.symm]
      have hset := swapElem_comm_of_disjoint (S := S.val) h4 h3 h2 h1
      simp [hi, hj, qExtActE_basis, hi', hj', ai, bi, aj, bj, hset]
    · have hj' : ¬ (bj ∈ swapElem S.val bi ai ∧ aj ∉ swapElem S.val bi ai) := by
        simp [swapElem_mem_iff, hj, h1.symm, h2.symm, h3.symm, h4.symm]
      simp [hi, hj, hj', qExtActE_basis, ai, bi, aj, bj]
    · have hi' : ¬ (bi ∈ swapElem S.val bj aj ∧ ai ∉ swapElem S.val bj aj) := by
        simp [swapElem_mem_iff, hi, h1, h2, h3, h4]
      simp [hi, hj, hi', qExtActE_basis, ai, bi, aj, bj]
    · simp [hi, hj, ai, bi, aj, bj]

private theorem qExtActF_serre {q : K} {n k : ℕ} (i j : Fin (n - 1))
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    qExtActF K (k := k) i * qExtActF K i * qExtActF K j -
      (q + q⁻¹) • (qExtActF K i * qExtActF K j * qExtActF K i) +
      qExtActF K j * (qExtActF K i * qExtActF K i) = 0 := by
  have hsq : qExtActF K (k := k) i * qExtActF K i = 0 := qExtDeg_lhom_ext fun T ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply, qExtActF_basis]
    split_ifs with h
    · rw [qExtActF_basis]
      have hno : ¬ ((⟨i.val, by omega⟩ : Fin n) ∈
          swapElem T.val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ∧
          (⟨i.val + 1, by omega⟩ : Fin n) ∉
          swapElem T.val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) :=
        fun hc ↦ hc.right (swapElem_mem_iff.mpr (Or.inl rfl))
      simp [hno]
    · simp
  have htri : qExtActF K (k := k) i * qExtActF K j * qExtActF K i = 0 := qExtDeg_lhom_ext fun S ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply, qExtActF_basis]
    split_ifs with h1
    · rw [qExtActF_basis]; split_ifs with h2
      · rw [qExtActF_basis]
        have hno : ¬ ((⟨i.val, by omega⟩ : Fin n) ∈
            swapElem (swapElem S.val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
              ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ ∧
            (⟨i.val + 1, by omega⟩ : Fin n) ∉
            swapElem (swapElem S.val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
              ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩) := by
          intro h3; rcases hadj with hlt | hgt
          · have hni : (⟨i.val, by omega⟩ : Fin n) ∉
                swapElem (swapElem S.val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
                  ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ := by
              rw [swapElem_mem_iff, swapElem_mem_iff]; push Not
              refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                fun _ ↦ ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                  fun h ↦ absurd rfl h⟩⟩
            exact hni h3.left
          · exact h3.right (by
              rw [swapElem_mem_iff, swapElem_mem_iff]
              exact Or.inr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                Or.inl rfl⟩)
        simp [hno]
      · simp
    · simp
  rw [hsq, htri, zero_mul, mul_zero, smul_zero, sub_zero, add_zero]

private theorem qExtActE_serre {q : K} {n k : ℕ} (i j : Fin (n - 1))
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    qExtActE K (k := k) i * qExtActE K i * qExtActE K j -
      (q + q⁻¹) • (qExtActE K i * qExtActE K j * qExtActE K i) +
      qExtActE K j * (qExtActE K i * qExtActE K i) = 0 := by
  have hsq : qExtActE K (k := k) i * qExtActE K i = 0 := qExtDeg_lhom_ext fun T ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply, qExtActE_basis]
    split_ifs with h
    · rw [qExtActE_basis]
      have hno : ¬ ((⟨i.val + 1, by omega⟩ : Fin n) ∈
          swapElem T.val ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ ∧
          (⟨i.val, by omega⟩ : Fin n) ∉
          swapElem T.val ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) :=
        fun hc ↦ hc.right (swapElem_mem_iff.mpr (Or.inl rfl))
      simp [hno]
    · simp
  have htri : qExtActE K (k := k) i * qExtActE K j * qExtActE K i = 0 := qExtDeg_lhom_ext fun S ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply, qExtActE_basis]
    split_ifs with h1
    · rw [qExtActE_basis]; split_ifs with h2
      · rw [qExtActE_basis]
        have hno : ¬ ((⟨i.val + 1, by omega⟩ : Fin n) ∈
            swapElem (swapElem S.val ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)
              ⟨j.val + 1, by omega⟩ ⟨j.val, by omega⟩ ∧
            (⟨i.val, by omega⟩ : Fin n) ∉
            swapElem (swapElem S.val ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)
              ⟨j.val + 1, by omega⟩ ⟨j.val, by omega⟩) := by
          intro h3; rcases hadj with hlt | hgt
          · exact h3.right (by
              rw [swapElem_mem_iff, swapElem_mem_iff]
              exact Or.inr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                Or.inl rfl⟩)
          · have hnbi : (⟨i.val + 1, by omega⟩ : Fin n) ∉
                swapElem (swapElem S.val ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)
                  ⟨j.val + 1, by omega⟩ ⟨j.val, by omega⟩ := by
              rw [swapElem_mem_iff, swapElem_mem_iff]; push Not
              refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                fun _ ↦ ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                  fun h ↦ absurd rfl h⟩⟩
            exact hnbi h3.left
        simp [hno]
      · simp
    · simp
  rw [hsq, htri, zero_mul, mul_zero, smul_zero, sub_zero, add_zero]

/-- The $U_q(\mathfrak{sl}_n)$-representation on $\bigwedge_q^k \mathbb{C}_q^n$. -/
def qExtAlgHom {q : K} (hq : q - q⁻¹ ≠ 0) (n k : ℕ) :
    UqSl K q n →ₐ[K] Module.End K (QExtDeg K n k) :=
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  liftTypeA (qExtActF K) (qExtActE K) (qExtActKInv q) (qExtActK q)
    (fun i ↦ qExtDeg_lhom_ext fun S ↦ by
      simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.one_eq_id,
        LinearMap.id_apply, qExtActKInv_basis, qExtActK_basis, map_smul, smul_smul]
      rw [qExtKWeight_mul_inv hq0 i S.val, one_smul])
    (fun i ↦ qExtDeg_lhom_ext fun S ↦ by
      simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.one_eq_id,
        LinearMap.id_apply, qExtActKInv_basis, qExtActK_basis, map_smul, smul_smul]
      rw [mul_comm, qExtKWeight_mul_inv hq0 i S.val, one_smul])
    (fun i j ↦ qExtDeg_lhom_ext fun S ↦ by
      simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, qExtActKInv_basis,
        map_smul, smul_smul, mul_comm])
    (qExtActKInv_mul_F hq0) (qExtActKInv_mul_E hq0) (qExtActFE_same hq) qExtActFE_ne
    qExtActF_far_comm qExtActE_far_comm qExtActF_serre qExtActE_serre

/-- Type synonym for $\bigwedge_q^k \mathbb{C}_q^n$ equipped with its $U_q(\mathfrak{sl}_n)$-module
structure. -/
@[expose] def QExtMod {K : Type*} [Field K] {q : K} (_hq : q - q⁻¹ ≠ 0) (n k : ℕ) : Type _ :=
  QExtDeg K n k

namespace QExtMod

variable {q : K} {hq : q - q⁻¹ ≠ 0} {n k : ℕ}

instance : AddCommGroup (QExtMod hq n k) :=
  inferInstanceAs (AddCommGroup (QExtDeg K n k))

instance : Module K (QExtMod hq n k) :=
  inferInstanceAs (Module K (QExtDeg K n k))

instance : Module (UqSl K q n) (QExtMod hq n k) where
  smul a x := qExtAlgHom hq n k a x
  one_smul x := congrArg (· x) (map_one (qExtAlgHom hq n k))
  mul_smul a b x := congrArg (· x) (map_mul (qExtAlgHom hq n k) a b)
  smul_zero a := map_zero (qExtAlgHom hq n k a)
  smul_add a x y := map_add (qExtAlgHom hq n k a) x y
  add_smul a b x := congrArg (· x) (map_add (qExtAlgHom hq n k) a b)
  zero_smul x := congrArg (· x) (map_zero (qExtAlgHom hq n k))

instance : IsScalarTower K (UqSl K q n) (QExtMod hq n k) where
  smul_assoc r a x := congrArg (· x) (map_smul (qExtAlgHom hq n k) r a)

/-- Linear equivalence between `QExtMod hq n k` and `QExtDeg K n k`. -/
@[expose] def toFinsuppEquiv : QExtMod hq n k ≃ₗ[K] QExtDeg K n k :=
  LinearEquiv.refl K (QExtDeg K n k)
instance : Module.Finite K (QExtMod hq n k) := inferInstanceAs (Module.Finite K (QExtDeg K n k))
/-- Basis element `x_S ∈ QExtMod hq n k`. -/
@[expose] def basisVec (S : SubsetCard n k) : QExtMod hq n k := qExtBasis K S
@[simp] theorem toFinsuppEquiv_basisVec (S : SubsetCard n k) :
    toFinsuppEquiv (basisVec (hq := hq) S) = qExtBasis K S := rfl
theorem basisVec_eq_single (S : SubsetCard n k) :
    (basisVec (hq := hq) S : SubsetCard n k →₀ K) = Finsupp.single S 1 := by rfl
theorem smul_basisVec_eq_single (S : SubsetCard n k) (c : K) :
    c • basisVec (hq := hq) S = (Finsupp.single S c : QExtMod hq n k) := by
  -- Unfold `QExtMod` scalar action and `basisVec` to `Finsupp.single`.
  change c • Finsupp.single S (1 : K) = Finsupp.single S c; simp

@[simp]
theorem ckmE_smul_basisVec (i : Fin (n - 1)) (S : SubsetCard n k) :
    ckmE q i • basisVec (hq := hq) S =
      if h : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S.val ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S.val then
        basisVec ⟨swapElem S.val ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩,
          (card_swapElem h.left h.right).trans S.property⟩
      else 0 := by
  dsimp only [HSMul.hSMul, SMul.smul, ckmE, basisVec]
  rw [qExtAlgHom, liftTypeA_f, qExtActE_basis]; rfl

@[simp]
theorem ckmF_smul_basisVec (i : Fin (n - 1)) (S : SubsetCard n k) :
    ckmF q i • basisVec (hq := hq) S =
      if h : (⟨i.val, by omega⟩ : Fin n) ∈ S.val ∧ (⟨i.val + 1, by omega⟩ : Fin n) ∉ S.val then
        basisVec ⟨swapElem S.val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩,
          (card_swapElem h.left h.right).trans S.property⟩
      else 0 := by
  dsimp only [HSMul.hSMul, SMul.smul, ckmF, basisVec]
  rw [qExtAlgHom, liftTypeA_e, qExtActF_basis]; rfl

@[simp]
theorem ckmK_smul_basisVec (i : Fin (n - 1)) (S : SubsetCard n k) :
    ckmK q i • basisVec (hq := hq) S = qExtKWeight q i S.val • basisVec S := by
  dsimp only [HSMul.hSMul, SMul.smul, ckmK, basisVec]
  rw [qExtAlgHom, liftTypeA_kInv, qExtActK_basis]; rfl

@[simp]
theorem ckmKInv_smul_basisVec (i : Fin (n - 1)) (S : SubsetCard n k) :
    ckmKInv q i • basisVec (hq := hq) S = qExtKWeight q⁻¹ i S.val • basisVec S := by
  dsimp only [HSMul.hSMul, SMul.smul, ckmKInv, basisVec]
  rw [qExtAlgHom, liftTypeA_k, qExtActKInv_basis]; rfl

/-- Action of $K_{2\rho}^{-1}$ on a basis vector $x_S \in \bigwedge_q^k \mathbb{C}_q^n$
(`webs.tex` line 730): $K_{2\rho}^{-1} \cdot x_S = q^{k(n-k) - 2\ell(S, S^c)} x_S$. -/
theorem pivotalUnit_inv_smul_basisVec (S : SubsetCard n k) :
    ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ).val • basisVec (hq := hq) S =
      q ^ ((k : ℤ) * ((n : ℤ) - k) - 2 * (invCount S.val (univ \ S.val) : ℤ)) • basisVec S := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  have hK_pow : ∀ (j : Fin (n - 1)) (m : ℕ),
      ckmK q j ^ m • basisVec (hq := hq) S =
        q ^ ((m : ℤ) * ((if (⟨j.val, by omega⟩ : Fin n) ∈ S.val then 1 else 0) -
          (if (⟨j.val + 1, by omega⟩ : Fin n) ∈ S.val then 1 else 0))) • basisVec S := by
    intro j m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_smul, ih, smul_comm, ckmK_smul_basisVec, smul_smul]
      congr 1
      unfold qExtKWeight
      by_cases ha : (⟨j.val, by omega⟩ : Fin n) ∈ S.val <;>
        by_cases hb : (⟨j.val + 1, by omega⟩ : Fin n) ∈ S.val
      · simp [ha, hb]
      · simp only [ha, hb, not_false_eq_true, and_self, ↓reduceIte, sub_zero, mul_one]
        rw [show q ^ (m : ℤ) * q = q ^ (m : ℤ) * q ^ (1 : ℤ) by rw [zpow_one], ← zpow_add₀ hq0]
        push_cast; rfl
      · simp only [ha, hb, not_false_eq_true, and_self, false_and, ↓reduceIte,
          zero_sub, mul_neg, mul_one]
        rw [← zpow_neg_one, ← zpow_add₀ hq0]; congr 1; push_cast; ring
      · simp [ha, hb]
  have hfold : ∀ L : List (Fin (n - 1)),
      (L.foldr (fun j acc ↦ ckmK q j ^ (twoRhoCoeff n j) * acc) 1) • basisVec (hq := hq) S =
        q ^ (L.map fun j ↦ (twoRhoCoeff n j : ℤ) *
          ((if (⟨j.val, by omega⟩ : Fin n) ∈ S.val then 1 else 0) -
           (if (⟨j.val + 1, by omega⟩ : Fin n) ∈ S.val then 1 else 0))).sum • basisVec S := by
    intro L
    induction L with
    | nil => simp
    | cons j L ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons, mul_smul, ih, smul_comm, hK_pow,
        smul_smul, ← zpow_add₀ hq0, add_comm]
  have hexp : ∑ j : Fin (n - 1), (twoRhoCoeff n j : ℤ) *
      ((if (⟨j.val, by omega⟩ : Fin n) ∈ S.val then 1 else 0) -
       (if (⟨j.val + 1, by omega⟩ : Fin n) ∈ S.val then 1 else 0)) =
      2 * (invCount S.val (univ \ S.val) : ℤ) - (k : ℤ) * ((n : ℤ) - k) := by
    have htel : ∑ j : Fin (n - 1), (twoRhoCoeff n j : ℤ) *
        ((if (⟨j.val, by omega⟩ : Fin n) ∈ S.val then 1 else 0) -
         (if (⟨j.val + 1, by omega⟩ : Fin n) ∈ S.val then 1 else 0)) =
        ∑ r : Fin n, (if r ∈ S.val then ((n : ℤ) - 1 - 2 * (r.val : ℤ)) else 0) := by
      cases n with
      | zero => simp
      | succ m =>
        have hcoeff : ∀ r : Fin (m + 1),
            (if h : r.val < m then (twoRhoCoeff (m + 1) ⟨r.val, h⟩ : ℤ) else 0) -
            (if h : 0 < r.val then (twoRhoCoeff (m + 1) ⟨r.val - 1, by omega⟩ : ℤ) else 0) =
              ((m + 1 : ℕ) : ℤ) - 1 - 2 * (r.val : ℤ) := by
          intro r; unfold twoRhoCoeff; split_ifs with hlt hpos
          · simp only [Nat.add_sub_cancel]
            zify [(by omega : r.val ≤ m), (by omega : r.val - 1 ≤ m),
              (by omega : 1 ≤ r.val)]; ring
          · have hr0 : r.val = 0 := by omega
            simp [hr0]
          · have hrm : r.val = m := by omega
            simp only [Nat.add_sub_cancel]
            zify [show r.val - 1 ≤ m by omega, show 1 ≤ r.val by omega]; rw [hrm]; ring
          · have hr0 : r.val = 0 := by omega
            have hrm : m = 0 := by omega
            simp [hr0, hrm]
        simp_rw [mul_sub, sum_sub_distrib]
        have hs1 : ∑ j : Fin (m + 1 - 1), (twoRhoCoeff (m + 1) j : ℤ) *
            (if (⟨j.val, by omega⟩ : Fin (m + 1)) ∈ S.val then 1 else 0) =
            ∑ r : Fin (m + 1),
              (if h : r.val < m then (twoRhoCoeff (m + 1) ⟨r.val, h⟩ : ℤ) else 0) *
                (if r ∈ S.val then 1 else 0) := by
          rw [Fin.sum_univ_castSucc]
          have hlast :
              (if h : (Fin.last m).val < m then (twoRhoCoeff (m + 1) ⟨_, h⟩ : ℤ) else 0) = 0 := by
            simp
          rw [hlast, zero_mul, add_zero]
          refine sum_congr rfl fun j _ ↦ ?_
          simp only [Fin.val_castSucc, show j.val < m from j.isLt, ↓reduceDIte]; rfl
        have hs2 : ∑ j : Fin (m + 1 - 1), (twoRhoCoeff (m + 1) j : ℤ) *
            (if (⟨j.val + 1, by omega⟩ : Fin (m + 1)) ∈ S.val then 1 else 0) =
            ∑ r : Fin (m + 1),
              (if h : 0 < r.val then (twoRhoCoeff (m + 1) ⟨r.val - 1, by omega⟩ : ℤ) else 0) *
                (if r ∈ S.val then 1 else 0) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
          refine sum_congr rfl fun j _ ↦ ?_
          simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]; rfl
        rw [hs1, hs2, ← sum_sub_distrib]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [← sub_mul, hcoeff r]; split_ifs <;> simp
    rw [htel, ← sum_filter, filter_mem_eq_inter, univ_inter]
    have hgt_cnt : ∀ r : Fin n, (univ.filter fun j : Fin n ↦ r < j).card = n - 1 - r.val := by
      intro r
      have hbi : (univ.filter fun j : Fin n ↦ r < j).card = (range (n - 1 - r.val)).card := by
        refine card_bij (fun j _ ↦ j.val - r.val - 1) ?_ ?_ ?_
        · intro j hj; rw [mem_filter] at hj; rw [mem_range]
          have h1 : r.val < j.val := hj.right; have h2 := j.isLt; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [mem_filter] at hj₁ hj₂
          have h1 : r.val < j₁.val := hj₁.right; have h2 : r.val < j₂.val := hj₂.right
          exact Fin.ext (by omega)
        · intro t ht; rw [mem_range] at ht; have hr := r.isLt
          refine ⟨⟨r.val + 1 + t, by omega⟩, ?_, by dsimp only; omega⟩
          rw [mem_filter]
          exact ⟨mem_univ _,
            Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))⟩
      rw [hbi, card_range]
    have hlt_cnt : ∀ r : Fin n, (univ.filter fun j : Fin n ↦ j < r).card = r.val := by
      intro r
      have hbi : (univ.filter fun j : Fin n ↦ j < r).card = (range r.val).card := by
        refine card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
        · intro j hj; rw [mem_filter] at hj; rw [mem_range]; exact hj.right
        · intro j₁ _ j₂ _ heq; exact Fin.ext heq
        · intro t ht; rw [mem_range] at ht; have hr := r.isLt
          refine ⟨⟨t, by omega⟩, ?_, rfl⟩
          rw [mem_filter]; exact ⟨mem_univ _, Fin.mk_lt_mk.mpr ht⟩
      rw [hbi, card_range]
    have hsum1 : ∑ r ∈ S.val, ((n - 1 - r.val : ℕ) : ℤ) =
        (invCount S.val (univ \ S.val) : ℤ) + (invCount S.val S.val : ℤ) := by
      rw [← Nat.cast_add, ← invCount_union_right disjoint_sdiff_self_left,
        sdiff_union_of_subset (subset_univ _), invCount_eq_sum, Nat.cast_sum]
      refine sum_congr rfl fun r _ ↦ congrArg Nat.cast (hgt_cnt r).symm
    have hsum2 : ∑ r ∈ S.val, (r.val : ℤ) =
        (invCount (univ \ S.val) S.val : ℤ) + (invCount S.val S.val : ℤ) := by
      rw [← Nat.cast_add, ← invCount_union_left disjoint_sdiff_self_left,
        sdiff_union_of_subset (subset_univ _)]
      have hsw : invCount univ S.val = ∑ r ∈ S.val, (univ.filter fun j : Fin n ↦ j < r).card := by
        have h1 : invCount univ S.val = ∑ r ∈ S.val, invCount univ {r} := by
          induction S.val using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [show insert a s = s ∪ {a} by ext x; simp,
              invCount_union_right (disjoint_singleton_right.mpr ha), ih,
              sum_union (disjoint_singleton_right.mpr ha), sum_singleton]
        rw [h1]
        refine sum_congr rfl fun r _ ↦ invCount_singleton_right univ r
      rw [hsw, Nat.cast_sum]
      refine sum_congr rfl fun r _ ↦ congrArg Nat.cast (hlt_cnt r).symm
    have hsub_sum : ∑ r ∈ S.val, ((n : ℤ) - 1 - 2 * (r.val : ℤ)) =
        (∑ r ∈ S.val, ((n - 1 - r.val : ℕ) : ℤ)) - ∑ r ∈ S.val, (r.val : ℤ) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun r _ ↦ ?_
      have hr := r.isLt; omega
    have hswap : invCount S.val (univ \ S.val) + invCount (univ \ S.val) S.val =
        S.val.card * (univ \ S.val).card :=
      invCount_add_swap disjoint_sdiff_self_right
    have hcomp_card : (univ \ S.val).card = n - k := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, S.property]
    have hkn : k ≤ n := by
      rw [← S.property]; exact (card_le_univ S.val).trans (by rw [Fintype.card_fin])
    rw [hsub_sum, hsum1, hsum2]
    have hswap' : (invCount S.val (univ \ S.val) : ℤ) + (invCount (univ \ S.val) S.val : ℤ) =
        (k : ℤ) * ((n : ℤ) - k) := by
      have := congrArg (Nat.cast (R := ℤ)) hswap
      rw [S.property, hcomp_card] at this
      push_cast [Nat.cast_sub hkn] at this
      exact this
    linarith
  have hpos : (pivotalUnit q n : UqSl K q n) • basisVec (hq := hq) S =
      q ^ (2 * (invCount S.val (univ \ S.val) : ℤ) - (k : ℤ) * ((n : ℤ) - k)) • basisVec S := by
    rw [pivotalUnit_val_eq_foldr, hfold, ← Fin.sum_univ_def, hexp]
  have h1 := congrArg (((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ).val • ·) hpos
  rw [← mul_smul, Units.inv_mul, one_smul, smul_comm] at h1
  have h2 := congrArg
    (q ^ ((k : ℤ) * ((n : ℤ) - k) - 2 * (invCount S.val (univ \ S.val) : ℤ)) • ·) h1
  rw [smul_smul, ← zpow_add₀ hq0] at h2
  have hzero : (k : ℤ) * ((n : ℤ) - k) - 2 * (invCount S.val (univ \ S.val) : ℤ) +
      (2 * (invCount S.val (univ \ S.val) : ℤ) - (k : ℤ) * ((n : ℤ) - k)) = 0 := by ring
  rw [hzero, zpow_zero, one_smul] at h2
  exact h2.symm

end QExtMod

/-! ### 4. Underlying linear maps and Lemma 3.1.2 (`le:coalg`) -/

section CoalgebraStructure

variable {q : K}

/-- Bundled object $\bigwedge_q^k \mathbb{C}_q^n$ in `FiniteHopfModuleCat K (UqSl K q n)`. -/
def fundObj (hq : q - q⁻¹ ≠ 0) (n k : ℕ) : FiniteHopfModuleCat K (UqSl K q n) :=
  FiniteHopfModuleCat.of (QExtMod hq n k)

/-- `UqSl K q n`-linear identification between `(fundObj hq n k : Type _)` and `QExtMod hq n k`. -/
def fundObjEquiv (hq : q - q⁻¹ ≠ 0) (n k : ℕ) :
    (fundObj hq n k : Type _) ≃ₗ[UqSl K q n] QExtMod hq n k :=
  LinearEquiv.refl (UqSl K q n) (QExtMod hq n k)

/-- Multiplication map $M_{k,l}$ on underlying `K`-vector spaces (§3.1). -/
def qExtMulLinear (q : K) (n k l : ℕ) :
    QExtDeg K n k ⊗[K] QExtDeg K n l →ₗ[K] QExtDeg K n (k + l) :=
  TensorProduct.lift <| Finsupp.lsum K fun S : SubsetCard n k ↦
    LinearMap.smulRight (LinearMap.id (R := K)) <|
      Finsupp.lsum K fun T : SubsetCard n l ↦
        if h : Disjoint S.val T.val then
          ((-q) ^ (invCount S.val T.val)) •
            Finsupp.lsingle
              ⟨S.val ∪ T.val, by rw [card_union_of_disjoint h, S.property, T.property]⟩
        else 0

theorem qExtMulLinear_tmul_basis (q : K) {n k l : ℕ} (S : SubsetCard n k) (T : SubsetCard n l) :
    qExtMulLinear q n k l (qExtBasis K S ⊗ₜ[K] qExtBasis K T) =
      if h : Disjoint S.val T.val then
        ((-q) ^ (invCount S.val T.val)) •
          qExtBasis K ⟨S.val ∪ T.val, by rw [card_union_of_disjoint h, S.property, T.property]⟩
      else 0 := by
  simp only [qExtMulLinear, qExtBasis, TensorProduct.lift.tmul, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
  split_ifs <;> simp

/-- Comultiplication map $M'_{k,l}$ on underlying `K`-vector spaces (§3.1). -/
def qExtComulLinear (q : K) (n k l : ℕ) :
    QExtDeg K n (k + l) →ₗ[K] QExtDeg K n k ⊗[K] QExtDeg K n l :=
  Finsupp.lsum K fun S ↦
    LinearMap.smulRight (LinearMap.id (R := K)) <|
      ((-1 : K) ^ (k * l)) •
        ∑ T ∈ (powersetCard k S.val).attach,
          ((-q) ^ (-(invCount (S.val \ T.val) T.val : ℤ))) •
            (qExtBasis K ⟨T.val, (mem_powersetCard.mp T.property).right⟩ ⊗ₜ[K]
              qExtBasis K ⟨S.val \ T.val, by
                have h := mem_powersetCard.mp T.property
                rw [card_sdiff_of_subset h.left, S.property, h.right]; omega⟩)

theorem qExtComulLinear_basis (q : K) {n k l : ℕ} (S : SubsetCard n (k + l)) :
    qExtComulLinear q n k l (qExtBasis K S) =
      ((-1 : K) ^ (k * l)) •
        ∑ T ∈ (powersetCard k S.val).attach,
          ((-q) ^ (-(invCount (S.val \ T.val) T.val : ℤ))) •
            (qExtBasis K ⟨T.val, (mem_powersetCard.mp T.property).right⟩ ⊗ₜ[K]
              qExtBasis K ⟨S.val \ T.val, by
                have h := mem_powersetCard.mp T.property
                rw [card_sdiff_of_subset h.left, S.property, h.right]; omega⟩) := by
  simp [qExtComulLinear, qExtBasis]

/-- Full comultiplication $\Delta = \bigoplus M'_{k,l}$ on $\bigwedge_q^\bullet \mathbb{C}_q^n$
(Lemma 3.1.2 / `le:coalg`). -/
def qExtFullComul (q : K) (n : ℕ) : QExt K n →ₗ[K] QExt K n ⊗[K] QExt K n :=
  Finsupp.lsum K fun S ↦
    LinearMap.smulRight (LinearMap.id (R := K)) <|
      ∑ T ∈ S.powerset,
        ((-1 : K) ^ (T.card * (S \ T).card) * (-q) ^ (-(invCount (S \ T) T : ℤ))) •
          (qExtFullBasis K T ⊗ₜ[K] qExtFullBasis K (S \ T))

theorem qExtFullComul_basis (q : K) {n : ℕ} (S : Finset (Fin n)) :
    qExtFullComul q n (qExtFullBasis K S) =
      ∑ T ∈ S.powerset,
        ((-1 : K) ^ (T.card * (S \ T).card) * (-q) ^ (-(invCount (S \ T) T : ℤ))) •
          (qExtFullBasis K T ⊗ₜ[K] qExtFullBasis K (S \ T)) := by
  simp [qExtFullComul, qExtFullBasis]

/-- Counit $\varepsilon : \bigwedge_q^\bullet \mathbb{C}_q^n \to K$,
sending $x_S \mapsto \delta_{S, \emptyset}$. -/
def qExtFullCounit (K : Type*) [Field K] (n : ℕ) : QExt K n →ₗ[K] K :=
  Finsupp.lsum K fun S ↦ if S = ∅ then LinearMap.id else 0

theorem qExtFullCounit_basis {n : ℕ} (S : Finset (Fin n)) :
    qExtFullCounit K n (qExtFullBasis K S) = if S = ∅ then 1 else 0 := by
  simp only [qExtFullCounit, qExtFullBasis, Finsupp.lsum_single]
  split_ifs <;> simp

/-- **Lemma 3.1.2 (`le:coalg`)**: coassociativity of $\Delta = \bigoplus M'_{k,l}$ on
$\bigwedge_q^\bullet \mathbb{C}_q^n$. -/
theorem qExtFullComul_coassoc {q : K} (hq : q ≠ 0) (n : ℕ) :
    (TensorProduct.assoc K (QExt K n) (QExt K n) (QExt K n)).toLinearMap ∘ₗ
      TensorProduct.map (qExtFullComul q n) LinearMap.id ∘ₗ qExtFullComul q n =
    TensorProduct.map LinearMap.id (qExtFullComul q n) ∘ₗ qExtFullComul q n := by
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq
  apply Finsupp.lhom_ext'
  intro S
  apply LinearMap.ext_ring
  have hL : ∀ (r : K) (x : QExt K n ⊗[K] QExt K n) (y : QExt K n),
      (r • x) ⊗ₜ[K] y = r • (x ⊗ₜ[K] y) :=
    fun r x y ↦ (TensorProduct.smul_tmul' r x y).symm
  have hR : ∀ (r : K) (x : QExt K n) (y : QExt K n ⊗[K] QExt K n),
      x ⊗ₜ[K] (r • y) = r • (x ⊗ₜ[K] y) :=
    fun r x y ↦ (TensorProduct.smul_tmul r x y).symm.trans (TensorProduct.smul_tmul' r x y).symm
  have hS : Finsupp.single S (1 : K) = qExtFullBasis K S := rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply, hS,
    qExtFullComul_basis, map_sum, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, hL, hR,
    TensorProduct.assoc_tmul, smul_sum, smul_smul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun p _ ↦ ⟨p.snd, p.fst \ p.snd⟩)
    (fun p _ ↦ ⟨p.fst ∪ p.snd, p.fst⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨T, A⟩ hp
    simp only [mem_sigma, mem_powerset] at hp ⊢
    exact ⟨hp.right.trans hp.left, sdiff_subset_sdiff hp.left subset_rfl⟩
  · intro ⟨A, B⟩ hp
    simp only [mem_sigma, mem_powerset] at hp ⊢
    exact ⟨union_subset hp.left (hp.right.trans sdiff_subset), subset_union_left⟩
  · intro ⟨T, A⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    exact Sigma.ext (union_sdiff_of_subset hp.right) (heq_of_eq rfl)
  · intro ⟨A, B⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    have hdisj : Disjoint A B := disjoint_sdiff_self_right.mono_right hp.right
    exact Sigma.ext rfl (heq_of_eq (union_sdiff_cancel_left hdisj))
  · intro ⟨T, A⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    have hAT : A ⊆ T := hp.right
    have hTS : T ⊆ S := hp.left
    have hdisj_AB : Disjoint A (T \ A) := disjoint_sdiff_self_right
    have hC_eq : (S \ A) \ (T \ A) = S \ T := by
      ext x; simp only [mem_sdiff]; constructor
      · rintro ⟨⟨hxS, hxA⟩, hnot⟩; exact ⟨hxS, fun hxT ↦ hnot ⟨hxT, hxA⟩⟩
      · rintro ⟨hxS, hxT⟩; exact ⟨⟨hxS, fun hxA ↦ hxT (hAT hxA)⟩, fun h ↦ hxT h.left⟩
    have hSA_eq : S \ A = (T \ A) ∪ (S \ T) := by
      ext x; simp only [mem_sdiff, mem_union]; constructor
      · rintro ⟨hxS, hxA⟩; by_cases hxT : x ∈ T
        · exact Or.inl ⟨hxT, hxA⟩
        · exact Or.inr ⟨hxS, hxT⟩
      · rintro (⟨hxT, hxA⟩ | ⟨hxS, hxT⟩)
        · exact ⟨hTS hxT, hxA⟩
        · exact ⟨hxS, fun hxA ↦ hxT (hAT hxA)⟩
    have hdisj_BC : Disjoint (T \ A) (S \ T) :=
      disjoint_sdiff_self_right.mono_left sdiff_subset
    have hT_eq : T = A ∪ (T \ A) := (union_sdiff_of_subset hAT).symm
    dsimp only
    rw [hC_eq]
    congr 1
    rw [show (-1 : K) ^ (T.card * (S \ T).card) * (-q) ^ (-(invCount (S \ T) T : ℤ)) *
          ((-1 : K) ^ (A.card * (T \ A).card) * (-q) ^ (-(invCount (T \ A) A : ℤ))) =
        (-1 : K) ^ (T.card * (S \ T).card + A.card * (T \ A).card) *
          (-q) ^ (-(invCount (S \ T) T : ℤ) + -(invCount (T \ A) A : ℤ)) by
        rw [pow_add, zpow_add₀ hnq]; ring]
    rw [show (-1 : K) ^ (A.card * (S \ A).card) * (-q) ^ (-(invCount (S \ A) A : ℤ)) *
          ((-1 : K) ^ ((T \ A).card * (S \ T).card) * (-q) ^ (-(invCount (S \ T) (T \ A) : ℤ))) =
        (-1 : K) ^ (A.card * (S \ A).card + (T \ A).card * (S \ T).card) *
          (-q) ^ (-(invCount (S \ A) A : ℤ) + -(invCount (S \ T) (T \ A) : ℤ)) by
        rw [pow_add, zpow_add₀ hnq]; ring]
    have hcardT : T.card = A.card + (T \ A).card := by
      rw [← card_union_of_disjoint hdisj_AB, ← hT_eq]
    have hcardSA : (S \ A).card = (T \ A).card + (S \ T).card := by
      rw [← card_union_of_disjoint hdisj_BC, ← hSA_eq]
    have hinv1 : invCount (S \ T) T = invCount (S \ T) A + invCount (S \ T) (T \ A) := by
      rw [← invCount_union_right hdisj_AB, ← hT_eq]
    have hinv2 : invCount (S \ A) A = invCount (T \ A) A + invCount (S \ T) A := by
      rw [← invCount_union_left hdisj_BC, ← hSA_eq]
    congr 1
    · congr 1; rw [hcardT, hcardSA]; ring
    · congr 1; rw [hinv1, hinv2]; push_cast; ring

theorem qExtFullComul_counit_left (q : K) (n : ℕ) :
    LinearMap.rTensor (QExt K n) (qExtFullCounit K n) ∘ₗ qExtFullComul q n =
      TensorProduct.mk K K (QExt K n) 1 := by
  apply Finsupp.lhom_ext'
  intro S
  apply LinearMap.ext_ring
  have hS : Finsupp.single S (1 : K) = qExtFullBasis K S := rfl
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, hS,
    qExtFullComul_basis, map_sum, map_smul, LinearMap.rTensor_tmul, qExtFullCounit_basis,
    TensorProduct.mk_apply]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro T _ hne; simp [hne]
  · intro hmem; exact absurd (mem_powerset.mpr (empty_subset S)) hmem

theorem qExtFullComul_counit_right (q : K) (n : ℕ) :
    LinearMap.lTensor (QExt K n) (qExtFullCounit K n) ∘ₗ qExtFullComul q n =
      (TensorProduct.mk K (QExt K n) K).flip 1 := by
  apply Finsupp.lhom_ext'
  intro S
  apply LinearMap.ext_ring
  have hS : Finsupp.single S (1 : K) = qExtFullBasis K S := rfl
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, hS,
    qExtFullComul_basis, map_sum, map_smul, LinearMap.lTensor_tmul, qExtFullCounit_basis,
    LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T hT hne
    have hsub : T ⊆ S := mem_powerset.mp hT
    have hne' : S \ T ≠ ∅ := by
      intro h; exact hne (Subset.antisymm hsub (sdiff_eq_empty_iff_subset.mp h))
    simp [hne']
  · intro hmem; exact absurd (mem_powerset.mpr Subset.rfl) hmem

/-- `Coalgebra K (QExt K n)` instance from **Lemma 3.1.2 (`le:coalg`)**. -/
@[instance_reducible]
def qExtCoalgebra {q : K} (hq : q ≠ 0) (n : ℕ) : Coalgebra K (QExt K n) where
  comul := qExtFullComul q n
  counit := qExtFullCounit K n
  coassoc := qExtFullComul_coassoc hq n
  rTensor_counit_comp_comul := qExtFullComul_counit_left q n
  lTensor_counit_comp_comul := qExtFullComul_counit_right q n

end CoalgebraStructure

end QuantumExteriorAlgebra

end Papers.arxiv_1210_6437
