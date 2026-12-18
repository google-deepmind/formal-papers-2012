/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.QuantumGroup.DrinfeldJimbo.TypeA
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Pivotal

import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# $U_q(\mathfrak{sl}_n)$ in the conventions of the paper and its pivotal structure

Formalizes the quantum group of Section 3.1 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew
Howe duality* (`arXiv:1210.6437v4`):
- The generators `uqSlE`, `uqSlF`, `uqSlK`, `uqSlKInv` of the Hopf algebra $U_q(\mathfrak{sl}_n)$
  (`PaperLib.DrinfeldJimbo.TypeA.UqSl`), relabelled by the Cartan involution so that the coproduct,
  antipode and counit formulas of Eqs. (3.1)–(3.3) hold verbatim.
- The group-like pivotal element $K_{2\rho} = \prod_{j=1}^{n-1} K_j^{j(n-j)}$ (`pivotalUnit`),
  whose conjugation action is $S^2$ (`antipode_antipode_eq_pivotalUnit_conj`).
- The resulting rigid and pivotal structures `uqSlRigidCategory`, `uqSlPivotalCategory` on
  `FiniteHopfModuleCat K (UqSl K q n)`.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

/-! ### $U_q(\mathfrak{sl}_n)$ in CKM conventions and the pivotal element $K_{2\rho}$ -/

section UqSlCKM

variable {K : Type*} [Field K]

/-- The raising generator $E_i \in U_q(\mathfrak{sl}_n)$ of the paper, the generator `f i` of
`UqSl K q n`. -/
@[expose] def uqSlE (q : K) {n : ℕ} (i : Fin (n - 1)) : UqSl K q n := f (typeADatum n) q i
/-- The lowering generator $F_i \in U_q(\mathfrak{sl}_n)$ of the paper, the generator `e i` of
`UqSl K q n`. -/
@[expose] def uqSlF (q : K) {n : ℕ} (i : Fin (n - 1)) : UqSl K q n := e (typeADatum n) q i
/-- The Cartan generator $K_i \in U_q(\mathfrak{sl}_n)$ of the paper, the generator `kInv i` of
`UqSl K q n`. -/
@[expose] def uqSlK (q : K) {n : ℕ} (i : Fin (n - 1)) : UqSl K q n := kInv (typeADatum n) q i
/-- The inverse Cartan generator $K_i^{-1} \in U_q(\mathfrak{sl}_n)$ of the paper, the generator
`k i` of `UqSl K q n`. -/
@[expose] def uqSlKInv (q : K) {n : ℕ} (i : Fin (n - 1)) : UqSl K q n := k (typeADatum n) q i

/-- Eq. (3.1): $\Delta(E_i) = E_i \otimes K_i + 1 \otimes E_i$. -/
@[simp] theorem comul_uqSlE (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.comul (R := K) (uqSlE q i) = uqSlE q i ⊗ₜ[K] uqSlK q i + 1 ⊗ₜ[K] uqSlE q i :=
  comul_f (typeADatum n) q i
/-- Eq. (3.1): $\Delta(F_i) = F_i \otimes 1 + K_i^{-1} \otimes F_i$. -/
@[simp] theorem comul_uqSlF (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.comul (R := K) (uqSlF q i) = uqSlF q i ⊗ₜ[K] 1 + uqSlKInv q i ⊗ₜ[K] uqSlF q i :=
  comul_e (typeADatum n) q i
/-- Eq. (3.1): $\Delta(K_i) = K_i \otimes K_i$. -/
@[simp] theorem comul_uqSlK (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.comul (R := K) (uqSlK q i) = uqSlK q i ⊗ₜ[K] uqSlK q i :=
  comul_kInv (typeADatum n) q i
/-- $\Delta(K_i^{-1}) = K_i^{-1} \otimes K_i^{-1}$. -/
@[simp] theorem comul_uqSlKInv (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.comul (R := K) (uqSlKInv q i) = uqSlKInv q i ⊗ₜ[K] uqSlKInv q i :=
  comul_k (typeADatum n) q i
/-- Eq. (3.2): $S(E_i) = -E_i K_i^{-1}$. -/
@[simp] theorem antipode_uqSlE (q : K) {n : ℕ} (i : Fin (n - 1)) :
    HopfAlgebra.antipode K (uqSlE q i) = -(uqSlE q i * uqSlKInv q i) :=
  antipode_f (typeADatum n) q i
/-- Eq. (3.2): $S(F_i) = -K_i F_i$. -/
@[simp] theorem antipode_uqSlF (q : K) {n : ℕ} (i : Fin (n - 1)) :
    HopfAlgebra.antipode K (uqSlF q i) = -(uqSlK q i * uqSlF q i) := antipode_e (typeADatum n) q i
/-- Eq. (3.2): $S(K_i) = K_i^{-1}$. -/
@[simp] theorem antipode_uqSlK (q : K) {n : ℕ} (i : Fin (n - 1)) :
    HopfAlgebra.antipode K (uqSlK q i) = uqSlKInv q i := antipode_kInv (typeADatum n) q i
/-- $S(K_i^{-1}) = K_i$. -/
@[simp] theorem antipode_uqSlKInv (q : K) {n : ℕ} (i : Fin (n - 1)) :
    HopfAlgebra.antipode K (uqSlKInv q i) = uqSlK q i := antipode_k (typeADatum n) q i
/-- Eq. (3.3): $\epsilon(E_i) = 0$. -/
@[simp] theorem counit_uqSlE (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.counit (R := K) (uqSlE q i) = 0 := counit_f (typeADatum n) q i
/-- Eq. (3.3): $\epsilon(F_i) = 0$. -/
@[simp] theorem counit_uqSlF (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.counit (R := K) (uqSlF q i) = 0 := counit_e (typeADatum n) q i

/-- Eq. (3.3): $\epsilon(K_i) = 1$. -/
@[simp]
theorem counit_uqSlK (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.counit (R := K) (uqSlK q i) = 1 :=
  counit_kInv (typeADatum n) q i

/-- $\epsilon(K_i^{-1}) = 1$. -/
@[simp]
theorem counit_uqSlKInv (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Coalgebra.counit (R := K) (uqSlKInv q i) = 1 :=
  counit_k (typeADatum n) q i

/-- $K_i K_i^{-1} = 1$. -/
theorem uqSlK_mul_uqSlKInv (q : K) {n : ℕ} (i : Fin (n - 1)) :
    uqSlK q i * uqSlKInv q i = 1 :=
  kInv_mul_k (typeADatum n) q i

/-- $K_i^{-1} K_i = 1$. -/
theorem uqSlKInv_mul_uqSlK (q : K) {n : ℕ} (i : Fin (n - 1)) :
    uqSlKInv q i * uqSlK q i = 1 :=
  k_mul_kInv (typeADatum n) q i

private theorem uqSlK_comm (q : K) {n : ℕ} (i j : Fin (n - 1)) :
    Commute (uqSlK q i) (uqSlK q j) :=
  kInv_mul_kInv (typeADatum n) q i j

/-- Unit element corresponding to `uqSlK q i`. -/
def uqSlKUnit (q : K) {n : ℕ} (i : Fin (n - 1)) : (UqSl K q n)ˣ where
  val := uqSlK q i
  inv := uqSlKInv q i
  val_inv := uqSlK_mul_uqSlKInv q i
  inv_val := uqSlKInv_mul_uqSlK q i

/-- The weight exponent `(j + 1) * (n - 1 - j)` of simple root $\alpha_{j+1}$ in $2\rho$. -/
@[expose] def twoRhoCoeff (n : ℕ) (j : Fin (n - 1)) : ℕ :=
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
$K_{2\rho} = \prod_{j=1}^{n-1} K_j^{j(n-j)} \in U_q(\mathfrak{sl}_n)^\times$. The factor of
index `j : Fin (n - 1)` is $K_{j+1}^{(j+1)(n-1-j)}$; the $K_j$ commute, so the order of the
factors is immaterial. -/
def pivotalUnit (q : K) (n : ℕ) : (UqSl K q n)ˣ :=
  ((List.finRange (n - 1)).map fun j ↦ uqSlKUnit q j ^ ((j.val + 1) * (n - 1 - j.val))).prod

/-- The pivotal element as the product $\prod_j K_j^{j(n-j)}$ in $U_q(\mathfrak{sl}_n)$. -/
theorem pivotalUnit_val (q : K) (n : ℕ) :
    ((pivotalUnit q n : (UqSl K q n)ˣ) : UqSl K q n) =
      ((List.finRange (n - 1)).map fun j ↦ uqSlK q j ^ twoRhoCoeff n j).prod := by
  rw [pivotalUnit, ← Units.coeHom_apply, map_list_prod, List.map_map]
  rfl

/-- If each factor of a product commutes with `x` up to a scalar, then the product commutes
with `x` up to the product of the scalars. -/
private theorem list_prod_mul_eq_smul {α M : Type*} [Ring M] [Algebra K M] (L : List α)
    (f : α → M) (c : α → K) (x : M) (hstep : ∀ a ∈ L, f a * x = c a • (x * f a)) :
    (L.map f).prod * x = (L.map c).prod • (x * (L.map f).prod) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc,
      ih fun b hb ↦ hstep b (List.mem_cons_of_mem a hb), mul_smul_comm, ← mul_assoc,
      hstep a List.mem_cons_self, smul_mul_assoc, smul_smul, mul_comm (List.map c L).prod,
      mul_assoc]

/-- The pivotal element $K_{2\rho}$ is group-like. -/
theorem pivotalUnit_isGroupLike (q : K) (n : ℕ) :
    IsGroupLikeElem K ((pivotalUnit q n : (UqSl K q n)ˣ) : UqSl K q n) := by
  rw [pivotalUnit_val]
  have hgl : ∀ j : Fin (n - 1), IsGroupLikeElem K (uqSlK q j) := fun j ↦
    ⟨counit_uqSlK q j, comul_uqSlK q j⟩
  generalize List.finRange (n - 1) = L
  induction L with
  | nil => exact .one
  | cons j L ih => exact (hgl j).pow.mul ih

private theorem uqSlK_pow_mul_uqSlE {q : K} (hq : q ≠ 0) {n : ℕ} (j i : Fin (n - 1)) (m : ℕ) :
    uqSlK q j ^ m * uqSlE q i =
      (q ^ ((m : ℤ) * cartanEntry j i)) • (uqSlE q i * uqSlK q j ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc]
    have h1 : uqSlK q j * uqSlE q i = (q ^ cartanEntry j i) • (uqSlE q i * uqSlK q j) := by
      simpa [uqSlK, uqSlE, symmetrizedMatrix_typeADatum] using kInv_mul_f (typeADatum n) q j i
    rw [h1, smul_mul_assoc, smul_smul, ← zpow_add₀ hq, mul_assoc]
    congr 2; push_cast; ring

private theorem uqSlK_pow_mul_uqSlF {q : K} (hq : q ≠ 0) {n : ℕ} (j i : Fin (n - 1)) (m : ℕ) :
    uqSlK q j ^ m * uqSlF q i =
      (q ^ (-((m : ℤ) * cartanEntry j i))) • (uqSlF q i * uqSlK q j ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc]
    have h1 : uqSlK q j * uqSlF q i = (q ^ (-cartanEntry j i)) • (uqSlF q i * uqSlK q j) := by
      simpa [uqSlK, uqSlF, symmetrizedMatrix_typeADatum] using kInv_mul_e (typeADatum n) q j i
    rw [h1, smul_mul_assoc, smul_smul, ← zpow_add₀ hq, mul_assoc]
    congr 2; push_cast; ring

private theorem list_prod_zpow {q : K} (hq : q ≠ 0) {α : Type*} (L : List α) (g : α → ℤ) :
    (L.map fun a ↦ q ^ (g a)).prod = q ^ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, zpow_add₀ hq]

private theorem pivotalUnit_mul_uqSlE {q : K} (hq : q ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    (pivotalUnit q n : UqSl K q n) * uqSlE q i =
      (q ^ (2 : ℤ)) • (uqSlE q i * (pivotalUnit q n : UqSl K q n)) := by
  rw [pivotalUnit_val, list_prod_mul_eq_smul _ _
    (fun j ↦ q ^ ((twoRhoCoeff n j : ℤ) * cartanEntry j i)) (uqSlE q i)
    (fun j _ ↦ uqSlK_pow_mul_uqSlE hq j i (twoRhoCoeff n j)), list_prod_zpow hq,
    ← Fin.sum_univ_def, sum_twoRhoCoeff_cartanEntry]

private theorem pivotalUnit_mul_uqSlF {q : K} (hq : q ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    (pivotalUnit q n : UqSl K q n) * uqSlF q i =
      (q ^ (-2 : ℤ)) • (uqSlF q i * (pivotalUnit q n : UqSl K q n)) := by
  rw [pivotalUnit_val, list_prod_mul_eq_smul _ _
    (fun j ↦ q ^ (-((twoRhoCoeff n j : ℤ) * cartanEntry j i))) (uqSlF q i)
    (fun j _ ↦ uqSlK_pow_mul_uqSlF hq j i (twoRhoCoeff n j)), list_prod_zpow hq,
    ← Fin.sum_univ_def, sum_neg_distrib, sum_twoRhoCoeff_cartanEntry]

private theorem pivotalUnit_comm_uqSlK (q : K) {n : ℕ} (i : Fin (n - 1)) :
    Commute (pivotalUnit q n : UqSl K q n) (uqSlK q i) := by
  rw [pivotalUnit_val]
  refine Commute.list_prod_left _ _ fun x hx ↦ ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  exact (uqSlK_comm q j i).pow_left _

/-- $K_i E_i = q^2 E_i K_i$. -/
private theorem uqSlK_mul_uqSlE_self (q : K) {n : ℕ} (i : Fin (n - 1)) :
    uqSlK q i * uqSlE q i = (q ^ (2 : ℤ)) • (uqSlE q i * uqSlK q i) := by
  simpa [uqSlK, uqSlE, symmetrizedMatrix_typeADatum, cartanEntry_self] using
    kInv_mul_f (typeADatum n) q i i

/-- $K_i^{-1} F_i = q^2 F_i K_i^{-1}$. -/
private theorem uqSlKInv_mul_uqSlF_self (q : K) {n : ℕ} (i : Fin (n - 1)) :
    uqSlKInv q i * uqSlF q i = (q ^ (2 : ℤ)) • (uqSlF q i * uqSlKInv q i) := by
  simpa [uqSlKInv, uqSlF, symmetrizedMatrix_typeADatum, cartanEntry_self] using
    k_mul_e (typeADatum n) q i i

/-- At $q = 0$ the relation $K_i E_i = q^2 E_i K_i$ forces $E_i = 0$. -/
private theorem uqSlE_eq_zero {q : K} (hq : q = 0) {n : ℕ} (i : Fin (n - 1)) : uqSlE q i = 0 := by
  have hcomm := uqSlK_mul_uqSlE_self q i
  have h0 : q ^ (2 : ℤ) = 0 := by rw [hq]; exact zero_zpow _ (by norm_num)
  rw [h0, zero_smul] at hcomm
  rw [← one_mul (uqSlE q i), ← uqSlKInv_mul_uqSlK q i, mul_assoc, hcomm, mul_zero]

/-- At $q = 0$ the relation $K_i^{-1} F_i = q^2 F_i K_i^{-1}$ forces $F_i = 0$. -/
private theorem uqSlF_eq_zero {q : K} (hq : q = 0) {n : ℕ} (i : Fin (n - 1)) : uqSlF q i = 0 := by
  have hke := uqSlKInv_mul_uqSlF_self q i
  have h0 : q ^ (2 : ℤ) = 0 := by rw [hq]; exact zero_zpow _ (by norm_num)
  rw [h0, zero_smul] at hke
  rw [← one_mul (uqSlF q i), ← uqSlK_mul_uqSlKInv q i, mul_assoc, hke, mul_zero]

/-- The square of the Hopf antipode on $U_q(\mathfrak{sl}_n)$ is conjugation by $K_{2\rho}$:
$S^2(a) = K_{2\rho} a K_{2\rho}^{-1}$ for every $a \in U_q(\mathfrak{sl}_n)$. -/
theorem antipode_antipode_eq_pivotalUnit_conj (q : K) (n : ℕ) (a : UqSl K q n) :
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
      -- Unfold `lhs`, `rhs`, and fold `e (typeADatum n) q i` into `uqSlF q i`.
      change HopfAlgebra.antipode K (HopfAlgebra.antipode K (uqSlF q i)) =
        (pivotalUnit q n : UqSl K q n) * uqSlF q i * ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ)
      rcases eq_or_ne q 0 with hq | hq
      · rw [uqSlF_eq_zero hq, map_zero, map_zero, mul_zero, zero_mul]
      rw [antipode_uqSlF, map_neg, HopfAlgebra.antipode_mul_antidistrib, antipode_uqSlF,
        antipode_uqSlK, neg_mul, neg_neg, pivotalUnit_mul_uqSlF hq i, smul_mul_assoc, mul_assoc]
      have hu : ((pivotalUnit q n : (UqSl K q n)ˣ) : UqSl K q n) *
          ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ) = 1 := Units.mul_inv (pivotalUnit q n)
      rw [mul_assoc (uqSlF q i), hu, mul_one]
      have hcomm : uqSlF q i * uqSlKInv q i = (q ^ (-2 : ℤ)) • (uqSlKInv q i * uqSlF q i) := by
        have hke := uqSlKInv_mul_uqSlF_self q i
        calc uqSlF q i * uqSlKInv q i
            = (q ^ (-2 : ℤ)) • ((q ^ (2 : ℤ)) • (uqSlF q i * uqSlKInv q i)) := by
              rw [smul_smul, ← zpow_add₀ hq]; simp
          _ = (q ^ (-2 : ℤ)) • (uqSlKInv q i * uqSlF q i) := by rw [← hke]
      rw [hcomm, mul_smul_comm, ← mul_assoc, uqSlK_mul_uqSlKInv, one_mul]
    · intro i
      -- Unfold `lhs`, `rhs`, and fold `f (typeADatum n) q i` into `uqSlE q i`.
      change HopfAlgebra.antipode K (HopfAlgebra.antipode K (uqSlE q i)) =
        (pivotalUnit q n : UqSl K q n) * uqSlE q i * ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ)
      rcases eq_or_ne q 0 with hq | hq
      · rw [uqSlE_eq_zero hq, map_zero, map_zero, mul_zero, zero_mul]
      rw [antipode_uqSlE, map_neg, HopfAlgebra.antipode_mul_antidistrib, antipode_uqSlE,
        antipode_uqSlKInv, mul_neg, neg_neg, pivotalUnit_mul_uqSlE hq i, smul_mul_assoc, mul_assoc]
      have hu : ((pivotalUnit q n : (UqSl K q n)ˣ) : UqSl K q n) *
          ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ) = 1 := Units.mul_inv (pivotalUnit q n)
      rw [hu, mul_one]
      rw [← mul_assoc, uqSlK_mul_uqSlE_self, smul_mul_assoc, mul_assoc, uqSlK_mul_uqSlKInv, mul_one]
    · intro i
      -- Unfold `lhs`, `rhs`, and fold `k (typeADatum n) q i` into `uqSlKInv q i`.
      change HopfAlgebra.antipode K (HopfAlgebra.antipode K (uqSlKInv q i)) =
        (pivotalUnit q n : UqSl K q n) * uqSlKInv q i * ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ)
      rw [antipode_uqSlKInv, antipode_uqSlK]
      have hc : Commute (pivotalUnit q n : UqSl K q n) (uqSlKInv q i) := by
        have h := (pivotalUnit_comm_uqSlK q i).eq
        calc (pivotalUnit q n : UqSl K q n) * uqSlKInv q i
            = uqSlKInv q i * (uqSlK q i * (pivotalUnit q n : UqSl K q n)) * uqSlKInv q i := by
              rw [← mul_assoc, uqSlKInv_mul_uqSlK, one_mul]
          _ = uqSlKInv q i * ((pivotalUnit q n : UqSl K q n) * uqSlK q i) * uqSlKInv q i := by
              rw [← h]
          _ = uqSlKInv q i * (pivotalUnit q n : UqSl K q n) := by
              rw [mul_assoc, mul_assoc, uqSlK_mul_uqSlKInv, mul_one]
      rw [hc.eq, mul_assoc, Units.mul_inv, mul_one]
  exact congrArg (fun φ ↦ φ a) hEq

/-- The rigid structure on `FiniteHopfModuleCat K (UqSl K q n)` whose left and right duals both
equal the contragredient `dual M`, obtained from `K_{2\rho}`. It is an instance in the namespace
of this formalization. -/
scoped instance uqSlRigidCategory (q : K) (n : ℕ) :
    RigidCategory (FiniteHopfModuleCat K (UqSl K q n)) :=
  rigidCategoryOfIsoDoubleRightDual
    (FiniteHopfModuleCat.unitEvalNatIso (pivotalUnit q n)
      (antipode_antipode_eq_pivotalUnit_conj q n)).app

/-- The pivotal structure on `FiniteHopfModuleCat K (UqSl K q n)` given by $K_{2\rho}$
(`arXiv:1210.6437v4`, §3.1). It is an instance in the namespace of this formalization. -/
scoped instance uqSlPivotalCategory (q : K) (n : ℕ) :
    PivotalCategory (FiniteHopfModuleCat K (UqSl K q n)) :=
  letI := FiniteHopfModuleCat.unitEvalNatIso_isMonoidal
    (antipode_antipode_eq_pivotalUnit_conj q n) (pivotalUnit_isGroupLike q n)
  pivotalCategoryOfRightRigid
    (FiniteHopfModuleCat.unitEvalNatIso (pivotalUnit q n)
      (antipode_antipode_eq_pivotalUnit_conj q n))

end UqSlCKM

end Papers.arxiv_1210_6437
