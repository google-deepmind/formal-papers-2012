/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumExteriorMul

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The graded pieces $\bigwedge_q^k \mathbb{C}_q^n$ of the quantum exterior algebra

Formalizes the fundamental representations of §3.1 of Cautis–Kamnitzer–Morrison
(`arXiv:1210.6437v4`) and the maps $M_{k,l}$, $M'_{k,l}$ of **Lemma 3.1.1 (`lem:slnmaps`)**:
- `QExt.deg K q n k`, the degree `k` part of $\bigwedge_q^\bullet \mathbb{C}_q^n$, a
  $U_q(\mathfrak{sl}_n)$-submodule; the degree parts are independent (`QExt.iSupIndep_deg`), span
  (`QExt.iSup_deg`), and the product is graded (`QExt.mul_mem_deg`).
- `QExtMod K q n k`, the module $\bigwedge_q^k \mathbb{C}_q^n$, with the vectors $x_S$
  (`QExtMod.basisVec S`) defined for every subset `S : Finset (Fin n)` as the degree `k` part of
  `QExt.basisVec S`: those with $|S| = k$ form the basis `QExtMod.basis`, the others vanish. Linear
  maps out of `QExtMod K q n k` are determined by their values on the $x_S$ with $|S| = k$
  (`QExtMod.linearMap_ext`) and can be prescribed there (`QExtMod.lift`). The module gives
  the fundamental representations `fundObj K q n k` as objects of
  `FiniteHopfModuleCat K (UqSl K q n)`.
- `qExtMerge q n k l m` $: \bigwedge_q^k \otimes \bigwedge_q^l \to \bigwedge_q^m$, the
  restriction of the product of $\bigwedge_q^\bullet \mathbb{C}_q^n$ followed by the projection
  to degree `m`; the paper's $M_{k,l}$ is `qExtMerge q n k l (k + l)`.
- `qExtSplit q n m k l` $: \bigwedge_q^m \to \bigwedge_q^k \otimes \bigwedge_q^l$, the
  component of the coproduct of $\bigwedge_q^\bullet \mathbb{C}_q^n$ in degrees `(k, l)`; the
  paper's $M'_{k,l}$ is `qExtSplit q n (k + l) k l`.

Both are morphisms of $U_q(\mathfrak{sl}_n)$-modules because the product and the coproduct of
$\bigwedge_q^\bullet \mathbb{C}_q^n$ are (`QExt.mulHom`, `QExt.comulHom`), and both vanish unless
the degrees add up.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

section GradedPieces

variable {K : Type*} [Field K] {q : K}

/-! ### The grading of $\bigwedge_q^\bullet \mathbb{C}_q^n$ -/

namespace QExt

variable {n : ℕ}

/-- The projection of $\bigwedge_q^\bullet \mathbb{C}_q^n$ onto its degree `k` part as a linear
map. -/
private def degProjKLinear (q : K) (n k : ℕ) : QExt K q n →ₗ[K] QExt K q n :=
  (basis K q n).constr K fun S ↦ if S.card = k then basisVec S else 0

private theorem degProjKLinear_basisVec (k : ℕ) (S : Finset (Fin n)) :
    degProjKLinear q n k (basisVec S) = if S.card = k then basisVec S else 0 :=
  constr_basisVec _ S

/-- The projection onto degree `k` commutes with every operator that sends each basis vector
$x_S$ to a multiple of a basis vector $x_{S'}$ with $|S'| = |S|$. -/
private theorem degProjKLinear_smul (k : ℕ) (a : UqSl K q n)
    (h : ∀ S : Finset (Fin n), a • (basisVec S : QExt K q n) = 0 ∨
      ∃ (c : K) (S' : Finset (Fin n)), S'.card = S.card ∧
        a • (basisVec S : QExt K q n) = c • (basisVec S' : QExt K q n))
    (S : Finset (Fin n)) :
    degProjKLinear q n k (a • basisVec S) = a • degProjKLinear q n k (basisVec S) := by
  rw [degProjKLinear_basisVec]
  rcases h S with h0 | ⟨c, S', hc, hS'⟩
  · rw [h0, map_zero]
    split_ifs
    · rw [h0]
    · rw [smul_zero]
  · rw [hS', map_smul, degProjKLinear_basisVec, hc]
    split_ifs
    · rw [hS']
    · rw [smul_zero, smul_zero]

/-- The projection of $\bigwedge_q^\bullet \mathbb{C}_q^n$ onto its degree `k` part, a map of
$U_q(\mathfrak{sl}_n)$-modules: $x_S \mapsto x_S$ if $|S| = k$, and $x_S \mapsto 0$ otherwise. -/
def degProj (q : K) (n k : ℕ) : QExt K q n →ₗ[UqSl K q n] QExt K q n :=
  let φ := degProjKLinear q n k
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := uqSl_linear_of_ne φ (fun hq ↦ isCounitAction hq n) (fun hq ↦ isCounitAction hq n)
      fun hq ↦ uqSl_linear_of_generators φ
        (fun i ↦ map_smul_of_basisVec φ (uqSlE q i) <| degProjKLinear_smul k _ fun S ↦ by
          rw [uqSlE_smul_basisVec hq]
          split_ifs with h
          · exact Or.inr ⟨1, _, card_swapElem h.left h.right, (one_smul K _).symm⟩
          · exact Or.inl rfl)
        (fun i ↦ map_smul_of_basisVec φ (uqSlF q i) <| degProjKLinear_smul k _ fun S ↦ by
          rw [uqSlF_smul_basisVec hq]
          split_ifs with h
          · exact Or.inr ⟨1, _, card_swapElem h.left h.right, (one_smul K _).symm⟩
          · exact Or.inl rfl)
        (fun i ↦ map_smul_of_basisVec φ (uqSlK q i) <| degProjKLinear_smul k _ fun S ↦
          Or.inr ⟨_, S, rfl, uqSlK_smul_basisVec hq i S⟩)
        (fun i ↦ map_smul_of_basisVec φ (uqSlKInv q i) <| degProjKLinear_smul k _ fun S ↦
          Or.inr ⟨_, S, rfl, uqSlKInv_smul_basisVec hq i S⟩) }

/-- The projection onto degree `k` sends $x_S$ to $x_S$ if $|S| = k$, and to $0$ otherwise. -/
theorem degProj_basisVec (k : ℕ) (S : Finset (Fin n)) :
    degProj q n k (basisVec S) = if S.card = k then basisVec S else 0 :=
  degProjKLinear_basisVec k S

/-- The projections onto the degree parts are orthogonal idempotents. -/
theorem degProj_degProj (k l : ℕ) (x : QExt K q n) :
    degProj q n k (degProj q n l x) = if l = k then degProj q n k x else 0 := by
  induction x using induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]; split_ifs <;> simp
  | smul c x hx =>
    rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hx,
      LinearMap.map_smul_of_tower]
    split_ifs <;> simp
  | basisVec S =>
    rw [degProj_basisVec, degProj_basisVec]
    by_cases hl : S.card = l
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hl), degProj_basisVec, hl]
      split_ifs <;> rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hl), map_zero]
      split_ifs with hlk hk
      · exact absurd (hk.trans hlk.symm) hl
      · rfl
      · rfl

variable (K) in
/-- The degree `k` part $\bigwedge_q^k \mathbb{C}_q^n$ of the quantum exterior algebra: the
$U_q(\mathfrak{sl}_n)$-submodule spanned by the basis vectors $x_S$ with $|S| = k$, the image of
the projection `QExt.degProj`. -/
def deg (q : K) (n k : ℕ) : Submodule (UqSl K q n) (QExt K q n) :=
  LinearMap.range (degProj q n k)

/-- A vector is of degree `k` if and only if the projection onto degree `k` fixes it. -/
theorem mem_deg_iff {k : ℕ} {x : QExt K q n} : x ∈ deg K q n k ↔ degProj q n k x = x := by
  refine ⟨?_, fun h ↦ ⟨x, h⟩⟩
  rintro ⟨y, rfl⟩
  rw [degProj_degProj, ite_eq_left_of_eq_true _ _ (eq_true rfl)]

/-- The basis vector $x_S$ has degree $|S|$. -/
theorem basisVec_mem_deg {k : ℕ} {S : Finset (Fin n)} (h : S.card = k) :
    basisVec S ∈ deg K q n k :=
  mem_deg_iff.mpr (by rw [degProj_basisVec, ite_eq_left_of_eq_true _ _ (eq_true h)])

/-- The projection onto degree `k` kills the degree `l` part for `l ≠ k`. -/
theorem degProj_of_mem_deg_of_ne {k l : ℕ} (h : l ≠ k) {x : QExt K q n}
    (hx : x ∈ deg K q n l) : degProj q n k x = 0 := by
  rw [← mem_deg_iff.mp hx, degProj_degProj, ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- The degree parts of $\bigwedge_q^\bullet \mathbb{C}_q^n$ are independent. -/
theorem iSupIndep_deg : iSupIndep (deg K q n) := by
  refine fun k ↦ Submodule.disjoint_def.mpr fun x hx hx' ↦ ?_
  have hker : ⨆ l, ⨆ (_ : l ≠ k), deg K q n l ≤ LinearMap.ker (degProj q n k) :=
    iSup₂_le fun l hl x hx ↦ degProj_of_mem_deg_of_ne hl hx
  rw [← mem_deg_iff.mp hx]
  exact hker hx'

/-- The degree parts of $\bigwedge_q^\bullet \mathbb{C}_q^n$ span it. -/
theorem iSup_deg : ⨆ k, deg K q n k = ⊤ := by
  refine eq_top_iff.mpr fun x hx ↦ ?_
  clear hx
  induction x using induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | smul c x hx => exact Submodule.smul_of_tower_mem _ c hx
  | basisVec S => exact Submodule.mem_iSup_of_mem S.card (basisVec_mem_deg rfl)

/-- The product of $\bigwedge_q^\bullet \mathbb{C}_q^n$ is graded: the product of vectors of
degrees `k` and `l` has degree `k + l`. -/
theorem mul_mem_deg {k l : ℕ} {x y : QExt K q n} (hx : x ∈ deg K q n k)
    (hy : y ∈ deg K q n l) : x * y ∈ deg K q n (k + l) := by
  rw [← mem_deg_iff.mp hx, ← mem_deg_iff.mp hy]
  generalize x = x
  generalize y = y
  induction x using induction_on with
  | zero => simp
  | add x x' hx hx' => rw [map_add, add_mul]; exact add_mem hx hx'
  | smul c x hx =>
    rw [LinearMap.map_smul_of_tower, smul_mul_assoc]; exact Submodule.smul_of_tower_mem _ c hx
  | basisVec S =>
    induction y using induction_on with
    | zero => simp
    | add y y' hy hy' => rw [map_add, mul_add]; exact add_mem hy hy'
    | smul c y hy =>
      rw [LinearMap.map_smul_of_tower, mul_smul_comm]; exact Submodule.smul_of_tower_mem _ c hy
    | basisVec T =>
      rw [degProj_basisVec, degProj_basisVec]
      split_ifs with hS hT
      · rw [basisVec_mul_basisVec]
        split_ifs with hd
        · exact Submodule.smul_of_tower_mem _ _
            (basisVec_mem_deg (by rw [card_union_of_disjoint hd, hS, hT]))
        · exact zero_mem _
      · rw [mul_zero]; exact zero_mem _
      · rw [zero_mul]; exact zero_mem _
      · rw [zero_mul]; exact zero_mem _

/-- The projection of $\bigwedge_q^\bullet \mathbb{C}_q^n$ to its degree `k` part
$\bigwedge_q^k \mathbb{C}_q^n$, as a map of $U_q(\mathfrak{sl}_n)$-modules. -/
def toDeg (q : K) (n k : ℕ) : QExt K q n →ₗ[UqSl K q n] deg K q n k :=
  (degProj q n k).rangeRestrict

@[simp]
theorem coe_toDeg (k : ℕ) (x : QExt K q n) : (toDeg q n k x : QExt K q n) = degProj q n k x :=
  (rfl)

/-- The projection to degree `k` is a retraction of the inclusion of the degree `k` part. -/
@[simp]
theorem toDeg_coe {k : ℕ} (x : deg K q n k) : toDeg q n k x = x :=
  Subtype.ext (mem_deg_iff.mp x.property)

/-- The projection to degree `k` kills the degree `l` part for `l ≠ k`. -/
theorem toDeg_coe_of_ne {k l : ℕ} (h : l ≠ k) (x : deg K q n l) : toDeg q n k x = 0 :=
  Subtype.ext (degProj_of_mem_deg_of_ne h x.property)

/-- The degree parts of $\bigwedge_q^\bullet \mathbb{C}_q^n$ are finite-dimensional. -/
instance (k : ℕ) : Module.Finite K (deg K q n k) :=
  Module.Finite.of_injective ((deg K q n k).subtype.restrictScalars K) Subtype.val_injective

end QExt

/-! ### The modules $\bigwedge_q^k \mathbb{C}_q^n$ -/

/-- The $U_q(\mathfrak{sl}_n)$-module $\bigwedge_q^k \mathbb{C}_q^n$ (§3.1): the degree `k` part
of the quantum exterior algebra. -/
abbrev QExtMod (K : Type*) [Field K] (q : K) (n k : ℕ) : Type _ :=
  QExt.deg K q n k

namespace QExtMod

variable {n k : ℕ}

/-- The vector $x_S$ of $\bigwedge_q^k \mathbb{C}_q^n$, for every subset $S$ of
$\{1, \dots, n\}$: the degree `k` part of `QExt.basisVec S`. It is the basis vector $x_S$ if
$|S| = k$ and zero otherwise. -/
def basisVec (S : Finset (Fin n)) : QExtMod K q n k :=
  QExt.toDeg q n k (QExt.basisVec S)

/-- The projection to degree `k` sends $x_S$ to the vector $x_S$ of
$\bigwedge_q^k \mathbb{C}_q^n$. -/
theorem toDeg_basisVec (S : Finset (Fin n)) :
    QExt.toDeg q n k (QExt.basisVec S) = basisVec S := (rfl)

/-- The vector $x_S$ of $\bigwedge_q^k \mathbb{C}_q^n$ is $x_S$ if $|S| = k$ and zero
otherwise. -/
theorem coe_basisVec (S : Finset (Fin n)) :
    ((basisVec S : QExtMod K q n k) : QExt K q n) =
      if S.card = k then QExt.basisVec S else 0 :=
  QExt.degProj_basisVec k S

theorem coe_basisVec_of_card_eq {S : Finset (Fin n)} (h : S.card = k) :
    ((basisVec S : QExtMod K q n k) : QExt K q n) = QExt.basisVec S := by
  simp only [coe_basisVec, h, ↓reduceIte]

/-- The projection to degree `k` kills $x_S$ for $|S| \ne k$. -/
theorem toDeg_basisVec_of_ne {S : Finset (Fin n)} (h : S.card ≠ k) :
    QExt.toDeg q n k (QExt.basisVec S) = 0 :=
  QExt.toDeg_coe_of_ne h ⟨QExt.basisVec S, QExt.basisVec_mem_deg rfl⟩

/-- The vector $x_S$ of $\bigwedge_q^k \mathbb{C}_q^n$ vanishes for $|S| \ne k$. -/
theorem basisVec_of_card_ne {S : Finset (Fin n)} (h : S.card ≠ k) :
    (basisVec S : QExtMod K q n k) = 0 :=
  toDeg_basisVec_of_ne h

/-- For $q - q^{-1} = 0$ the algebra `UqSl K q n` acts on $\bigwedge_q^k \mathbb{C}_q^n$ through
its counit. -/
theorem smul_eq_counit_smul (hq : q - q⁻¹ = 0) (a : UqSl K q n) (x : QExtMod K q n k) :
    a • x = Coalgebra.counit (R := K) a • x :=
  Subtype.ext (QExt.smul_eq_counit_smul hq a x.val)

/-- For $q - q^{-1} = 0$ the algebra `UqSl K q n` acts on $\bigwedge_q^k \mathbb{C}_q^n$ through
its counit. -/
theorem isCounitAction (hq : q - q⁻¹ = 0) (n k : ℕ) :
    IsCounitAction K (UqSl K q n) (QExtMod K q n k) :=
  smul_eq_counit_smul hq

/-- The action on $x_S \in \bigwedge_q^k \mathbb{C}_q^n$ is the degree `k` part of the action on
$x_S \in \bigwedge_q^\bullet \mathbb{C}_q^n$. -/
theorem smul_basisVec (a : UqSl K q n) (S : Finset (Fin n)) :
    a • (basisVec S : QExtMod K q n k) = QExt.toDeg q n k (a • QExt.basisVec S) :=
  (map_smul (QExt.toDeg q n k) a (QExt.basisVec S)).symm

/-- $E_i x_S = x_{S \setminus \{i+1\} \cup \{i\}}$ if $i + 1 \in S$ and $i \notin S$, else
$0$. -/
theorem uqSlE_smul_basisVec (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (S : Finset (Fin n)) :
    uqSlE q i • (basisVec S : QExtMod K q n k) =
      if (⟨i.val + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S then
        basisVec (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)
      else 0 := by
  rw [smul_basisVec, QExt.uqSlE_smul_basisVec hq]
  split_ifs
  · rfl
  · exact map_zero _

/-- $F_i x_S = x_{S \setminus \{i\} \cup \{i+1\}}$ if $i \in S$ and $i + 1 \notin S$, else
$0$. -/
theorem uqSlF_smul_basisVec (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (S : Finset (Fin n)) :
    uqSlF q i • (basisVec S : QExtMod K q n k) =
      if (⟨i.val, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val + 1, by omega⟩ : Fin n) ∉ S then
        basisVec (swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
      else 0 := by
  rw [smul_basisVec, QExt.uqSlF_smul_basisVec hq]
  split_ifs
  · rfl
  · exact map_zero _

/-- $K_i$ acts on $x_S$ by the scalar `qExtKWeight q i S`. -/
theorem uqSlK_smul_basisVec (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (S : Finset (Fin n)) :
    uqSlK q i • (basisVec S : QExtMod K q n k) = qExtKWeight q i S • basisVec S := by
  rw [smul_basisVec, QExt.uqSlK_smul_basisVec hq]
  exact LinearMap.map_smul_of_tower _ _ _

/-- $K_i^{-1}$ acts on $x_S$ by the scalar `qExtKWeight q⁻¹ i S`. -/
theorem uqSlKInv_smul_basisVec (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (S : Finset (Fin n)) :
    uqSlKInv q i • (basisVec S : QExtMod K q n k) = qExtKWeight q⁻¹ i S • basisVec S := by
  rw [smul_basisVec, QExt.uqSlKInv_smul_basisVec hq]
  exact LinearMap.map_smul_of_tower _ _ _

/-- Action of $K_{2\rho}$ on a basis vector $x_S \in \bigwedge_q^k \mathbb{C}_q^n$:
$K_{2\rho} \cdot x_S = q^{2\ell(S, S^c) - k(n-k)} x_S$. -/
theorem pivotalUnit_smul_basisVec (hq : q - q⁻¹ ≠ 0) (S : Finset (Fin n)) :
    (pivotalUnit q n : UqSl K q n) • (basisVec S : QExtMod K q n k) =
      q ^ (2 * (invCount S (univ \ S) : ℤ) - (k : ℤ) * ((n : ℤ) - k)) • basisVec S := by
  by_cases h : S.card = k
  · rw [smul_basisVec, QExt.pivotalUnit_smul_basisVec hq, h]
    exact LinearMap.map_smul_of_tower _ _ _
  · rw [basisVec_of_card_ne h, smul_zero, smul_zero]

/-- Action of $K_{2\rho}^{-1}$ on a basis vector $x_S \in \bigwedge_q^k \mathbb{C}_q^n$,
used in §3.2 to evaluate the cup in the proof of relation (2.5):
$K_{2\rho}^{-1} \cdot x_S = q^{k(n-k) - 2\ell(S, S^c)} x_S$. -/
theorem pivotalUnit_inv_smul_basisVec (hq : q - q⁻¹ ≠ 0) (S : Finset (Fin n)) :
    ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ).val • (basisVec S : QExtMod K q n k) =
      q ^ ((k : ℤ) * ((n : ℤ) - k) - 2 * (invCount S (univ \ S) : ℤ)) • basisVec S := by
  by_cases h : S.card = k
  · rw [smul_basisVec, QExt.pivotalUnit_inv_smul_basisVec hq, h]
    exact LinearMap.map_smul_of_tower _ _ _
  · rw [basisVec_of_card_ne h, smul_zero, smul_zero]

end QExtMod

/-- Basis induction principle for `QExtMod K q n k`: a property that holds for zero and for the
basis vectors $x_S$ with $|S| = k$, and is preserved by sums and scalar multiples, holds for all
vectors. -/
theorem qExtMod_induction {n k : ℕ}
    {P : QExtMod K q n k → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : K) x, P x → P (c • x))
    (hbas : ∀ S : Finset (Fin n), S.card = k → P (QExtMod.basisVec S)) (v : QExtMod K q n k) :
    P v := by
  have key : ∀ y : QExt K q n, P (QExt.toDeg q n k y) := fun y ↦ by
    induction y using QExt.induction_on with
    | zero => rw [map_zero]; exact h0
    | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
    | smul c a ha => rw [LinearMap.map_smul_of_tower]; exact hsmul c _ ha
    | basisVec S =>
      by_cases hS : S.card = k
      · exact hbas S hS
      · rw [QExtMod.toDeg_basisVec_of_ne hS]; exact h0
  exact QExt.toDeg_coe v ▸ key v

namespace QExtMod

variable {n k : ℕ}

/-- Linear maps out of $\bigwedge_q^k \mathbb{C}_q^n$ are equal if they agree on the basis
vectors $x_S$ with $|S| = k$. -/
theorem linearMap_ext {W : Type*} [AddCommMonoid W] [Module K W]
    {f g : QExtMod K q n k →ₗ[K] W}
    (h : ∀ S : Finset (Fin n), S.card = k → f (basisVec S) = g (basisVec S)) : f = g :=
  LinearMap.ext <| qExtMod_induction (by rw [map_zero, map_zero])
    (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
    (fun c _ hx ↦ by rw [map_smul, map_smul, hx]) h

/-- The linear map out of $\bigwedge_q^k \mathbb{C}_q^n$ with prescribed values on the basis
vectors $x_S$ with $|S| = k$. -/
def lift {W : Type*} [AddCommGroup W] [Module K W] (f : Finset (Fin n) → W) :
    QExtMod K q n k →ₗ[K] W :=
  (QExt.basis K q n).constr K f ∘ₗ (QExt.deg K q n k).subtype.restrictScalars K

theorem lift_basisVec {W : Type*} [AddCommGroup W] [Module K W] (f : Finset (Fin n) → W)
    (S : Finset (Fin n)) :
    lift f (basisVec S : QExtMod K q n k) = if S.card = k then f S else 0 := by
  rw [lift, LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
    coe_basisVec]
  split_ifs
  · exact QExt.constr_basisVec f S
  · exact map_zero _

theorem lift_basisVec_of_card_eq {W : Type*} [AddCommGroup W] [Module K W]
    (f : Finset (Fin n) → W) {S : Finset (Fin n)} (h : S.card = k) :
    lift f (basisVec S : QExtMod K q n k) = f S := by
  simp only [lift_basisVec, h, ↓reduceIte]

variable (K q) in
/-- The basis $\{x_S\}$ of $\bigwedge_q^k \mathbb{C}_q^n$ indexed by the `k`-element subsets of
$\{1, \dots, n\}$. -/
def basis (n k : ℕ) :
    Module.Basis (powersetCard k (univ : Finset (Fin n))) K (QExtMod K q n k) :=
  Module.Basis.mk (v := fun S ↦ basisVec S.val)
    (LinearIndependent.of_comp ((QExt.deg K q n k).subtype.restrictScalars K) (by
      have h := (QExt.basis K q n).linearIndependent.comp
        (Subtype.val : powersetCard k (univ : Finset (Fin n)) → Finset (Fin n))
        Subtype.val_injective
      convert h using 1
      funext S
      exact (coe_basisVec_of_card_eq (mem_powersetCard_univ.mp S.property)).trans
        (QExt.basis_apply S.val).symm))
    (fun v _ ↦ qExtMod_induction (P := fun v ↦
        v ∈ Submodule.span K (Set.range fun S : powersetCard k (univ : Finset (Fin n)) ↦
          (basisVec S.val : QExtMod K q n k)))
      (zero_mem _) (fun _ _ ↦ add_mem) (fun c _ ↦ Submodule.smul_mem _ c)
      (fun S hS ↦ Submodule.subset_span ⟨⟨S, mem_powersetCard_univ.mpr hS⟩, rfl⟩) v)

@[simp]
theorem basis_apply (S : powersetCard k (univ : Finset (Fin n))) :
    basis K q n k S = basisVec S.val :=
  Module.Basis.mk_apply _ _ S

end QExtMod

/-- A `K`-linear map on `QExtMod K q n k` is `a`-equivariant if it is so on the basis vectors
$x_S$ with $|S| = k$. -/
theorem uqSl_eq_on_qExtMod {n k : ℕ}
    {W : Type*} [AddCommGroup W] [Module K W] [Module (UqSl K q n) W]
    [IsScalarTower K (UqSl K q n) W] (φ : QExtMod K q n k →ₗ[K] W) (a : UqSl K q n)
    (h : ∀ S : Finset (Fin n), S.card = k →
      φ (a • QExtMod.basisVec S) = a • φ (QExtMod.basisVec S)) :
    ∀ v, φ (a • v) = a • φ v :=
  qExtMod_induction (by simp) (fun _ _ hx hy ↦ by simp [hx, hy])
    (fun c _ hx ↦ by rw [smul_comm, map_smul, hx, ← smul_comm, map_smul]) h

/-- Functionals on $\bigwedge_q^k \mathbb{C}_q^n$ are equal if they agree on the basis vectors
$x_S$ with $|S| = k$. -/
theorem qExtMod_dual_ext {n k : ℕ}
    {f g : BialgebraModule.Dual K (UqSl K q n) (QExtMod K q n k)}
    (h : ∀ T : Finset (Fin n), T.card = k →
      BialgebraModule.dualEquiv K (UqSl K q n) _ f (QExtMod.basisVec T) =
      BialgebraModule.dualEquiv K (UqSl K q n) _ g (QExtMod.basisVec T)) : f = g :=
  (BialgebraModule.dualEquiv K (UqSl K q n) _).injective (QExtMod.linearMap_ext h)

/-! ### Order reversal -/

/-- Order reversal of $\bigwedge_q^\bullet \mathbb{C}_q^n$ preserves the degree. -/
theorem QExt.degProj_rev {n : ℕ} (k : ℕ) (x : QExt K q n) :
    QExt.degProj q n k (QExt.rev x) = QExt.rev (QExt.degProj q n k x) := by
  induction x using QExt.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [map_smul, LinearMap.map_smul_of_tower, hx]
  | basisVec S =>
    rw [QExt.rev_basisVec, QExt.degProj_basisVec, QExt.degProj_basisVec, card_map]
    split_ifs
    · rw [QExt.rev_basisVec]
    · rw [map_zero]

namespace QExtMod

variable {n k : ℕ}

/-- The linear map $x_S \mapsto x_{S^{\mathrm{rev}}}$ of $\bigwedge_q^k \mathbb{C}_q^n$
reversing the order of the basis of $\mathbb{C}_q^n$, the restriction of `QExt.rev`. -/
def rev : QExtMod K q n k →ₗ[K] QExtMod K q n k :=
  (QExt.toDeg q n k).restrictScalars K ∘ₗ QExt.rev.toLinearMap ∘ₗ
    (QExt.deg K q n k).subtype.restrictScalars K

/-- Order reversal of $\bigwedge_q^k \mathbb{C}_q^n$ is the restriction of the order reversal of
$\bigwedge_q^\bullet \mathbb{C}_q^n$. -/
theorem coe_rev (v : QExtMod K q n k) : (rev v : QExt K q n) = QExt.rev (v : QExt K q n) :=
  (QExt.degProj_rev k v.val).trans (congrArg QExt.rev (QExt.mem_deg_iff.mp v.property))

@[simp]
theorem rev_basisVec (S : Finset (Fin n)) :
    rev (basisVec S : QExtMod K q n k) = basisVec (S.map Fin.revPerm.toEmbedding) :=
  Subtype.ext <| (coe_rev _).trans <| by
    rw [coe_basisVec, coe_basisVec, card_map]
    split_ifs
    · rw [QExt.rev_basisVec]
    · rw [map_zero]

@[simp]
theorem rev_rev (v : QExtMod K q n k) : rev (rev v) = v :=
  Subtype.ext (by rw [coe_rev, coe_rev, QExt.rev_rev])

/-- Order reversal exchanges $E_i$ and $F_{n - 2 - i}$. -/
theorem rev_uqSlE_smul (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (v : QExtMod K q n k) :
    rev (uqSlE q i • v) = uqSlF q i.rev • rev v :=
  Subtype.ext (by
    rw [coe_rev, Submodule.coe_smul, Submodule.coe_smul, coe_rev, QExt.rev_uqSlE_smul hq])

/-- Order reversal exchanges $F_i$ and $E_{n - 2 - i}$. -/
theorem rev_uqSlF_smul (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (v : QExtMod K q n k) :
    rev (uqSlF q i • v) = uqSlE q i.rev • rev v :=
  Subtype.ext (by
    rw [coe_rev, Submodule.coe_smul, Submodule.coe_smul, coe_rev, QExt.rev_uqSlF_smul hq])

/-- Order reversal exchanges $K_i$ and $K_{n - 2 - i}^{-1}$. -/
theorem rev_uqSlK_smul (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (v : QExtMod K q n k) :
    rev (uqSlK q i • v) = uqSlKInv q i.rev • rev v :=
  Subtype.ext (by
    rw [coe_rev, Submodule.coe_smul, Submodule.coe_smul, coe_rev, QExt.rev_uqSlK_smul hq])

/-- Order reversal exchanges $K_i^{-1}$ and $K_{n - 2 - i}$. -/
theorem rev_uqSlKInv_smul (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (v : QExtMod K q n k) :
    rev (uqSlKInv q i • v) = uqSlK q i.rev • rev v :=
  Subtype.ext (by
    rw [coe_rev, Submodule.coe_smul, Submodule.coe_smul, coe_rev, QExt.rev_uqSlKInv_smul hq])

end QExtMod

/-! ### The fundamental representations -/

variable (K) in
/-- The fundamental representation $\bigwedge_q^k \mathbb{C}_q^n$ of $U_q(\mathfrak{sl}_n)$, as
an object of `FiniteHopfModuleCat K (UqSl K q n)`: the degree `k` part `QExt.deg K q n k` of the
quantum exterior algebra. It is defined for every `q : K`, with the module structure
`qExtAlgHom`: for $q - q^{-1} = 0$ this is the action through the counit
(`QExtMod.smul_eq_counit_smul`), a totalisation with no mathematical content. -/
def fundObj (q : K) (n k : ℕ) : FiniteHopfModuleCat K (UqSl K q n) :=
  FiniteHopfModuleCat.of (QExtMod K q n k)

/-- `UqSl K q n`-linear identification between `(fundObj K q n k : Type _)` and
`QExtMod K q n k`. -/
def fundObjEquiv (q : K) (n k : ℕ) :
    (fundObj K q n k : Type _) ≃ₗ[UqSl K q n] QExtMod K q n k :=
  LinearEquiv.refl (UqSl K q n) (QExtMod K q n k)

/-- Tensor identification between `(fundObj K q n k ⊗ fundObj K q n l : Type _)` and
`BialgebraModule.Tensor K (UqSl K q n) (QExtMod K q n k) (QExtMod K q n l)`. -/
def fundObjTensorEquiv (q : K) (n k l : ℕ) :
    ((fundObj K q n k ⊗ fundObj K q n l : FiniteHopfModuleCat K (UqSl K q n)) : Type _)
      ≃ₗ[UqSl K q n] BialgebraModule.Tensor K (UqSl K q n) (QExtMod K q n k) (QExtMod K q n l) :=
  BialgebraModule.tensorCongr K (UqSl K q n) (fundObjEquiv q n k) (fundObjEquiv q n l)

/-- The identification of a tensor product of fundamental representations acts factorwise on
pure tensors. -/
theorem fundObjTensorEquiv_tmul (n k l : ℕ)
    (v : fundObj K q n k) (w : fundObj K q n l) :
    fundObjTensorEquiv q n k l (BialgebraModule.tmul K (UqSl K q n) v w) =
      BialgebraModule.tmul K (UqSl K q n) (fundObjEquiv q n k v) (fundObjEquiv q n l w) :=
  BialgebraModule.tensorCongr_tmul K (UqSl K q n) (fundObjEquiv q n k) (fundObjEquiv q n l) v w

/-- Dual identification between `(FiniteHopfModuleCat.dual (fundObj K q n k) : Type _)` and
`BialgebraModule.Dual K (UqSl K q n) (QExtMod K q n k)`. -/
def fundObjDualEquiv (q : K) (n k : ℕ) :
    ((FiniteHopfModuleCat.dual (fundObj K q n k) : FiniteHopfModuleCat K (UqSl K q n)) : Type _)
      ≃ₗ[UqSl K q n] BialgebraModule.Dual K (UqSl K q n) (QExtMod K q n k) :=
  let eK : (fundObj K q n k : Type _) ≃ₗ[K] QExtMod K q n k :=
    (fundObjEquiv q n k).restrictScalars K
  let fwd (α : BialgebraModule.Dual K (UqSl K q n) (fundObj K q n k)) :
      BialgebraModule.Dual K (UqSl K q n) (QExtMod K q n k) :=
    (BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n k)).symm
      ((BialgebraModule.dualEquiv K (UqSl K q n) (fundObj K q n k) α).comp eK.symm.toLinearMap)
  let bwd (α : BialgebraModule.Dual K (UqSl K q n) (QExtMod K q n k)) :
      BialgebraModule.Dual K (UqSl K q n) (fundObj K q n k) :=
    (BialgebraModule.dualEquiv K (UqSl K q n) (fundObj K q n k)).symm
      ((BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n k) α).comp eK.toLinearMap)
  { toFun := fwd
    invFun := bwd
    left_inv := fun α ↦ (BialgebraModule.dualEquiv K (UqSl K q n) _).injective (by
      ext x
      dsimp only [fwd, bwd]
      rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply])
    right_inv := fun α ↦ (BialgebraModule.dualEquiv K (UqSl K q n) _).injective (by
      ext x
      dsimp only [fwd, bwd]
      rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply])
    map_add' := fun α β ↦ (BialgebraModule.dualEquiv K (UqSl K q n) _).injective (by
      ext x
      let α' : BialgebraModule.Dual K (UqSl K q n) (fundObj K q n k) := α
      let β' : BialgebraModule.Dual K (UqSl K q n) (fundObj K q n k) := β
      -- Identify the `FiniteHopfModuleCat.dual` carrier with `BialgebraModule.Dual`.
      change (BialgebraModule.dualEquiv K (UqSl K q n) _ (fwd (α' + β'))) x =
        (BialgebraModule.dualEquiv K (UqSl K q n) _ (fwd α' + fwd β')) x
      dsimp only [fwd]
      simp only [LinearEquiv.apply_symm_apply, map_add, LinearMap.add_apply,
        LinearMap.comp_apply])
    map_smul' := fun a α ↦ (BialgebraModule.dualEquiv K (UqSl K q n) _).injective (by
      ext x
      let α' : BialgebraModule.Dual K (UqSl K q n) (fundObj K q n k) := α
      -- Identify the `FiniteHopfModuleCat.dual` carrier with `BialgebraModule.Dual`.
      change (BialgebraModule.dualEquiv K (UqSl K q n) _ (fwd (a • α'))) x =
        (BialgebraModule.dualEquiv K (UqSl K q n) _ (a • fwd α')) x
      dsimp only [fwd]
      rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        BialgebraModule.dualEquiv_smul_apply, BialgebraModule.dualEquiv_smul_apply,
        LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact congrArg (BialgebraModule.dualEquiv K (UqSl K q n) _ α')
        (map_smul (fundObjEquiv q n k).symm (HopfAlgebra.antipode K a) x).symm) }

/-- The identification of the dual of a fundamental representation preserves the pairing with
vectors. -/
theorem fundObjDualEquiv_apply (n k : ℕ)
    (α : (FiniteHopfModuleCat.dual (fundObj K q n k) : FiniteHopfModuleCat K (UqSl K q n)))
    (v : QExtMod K q n k) :
    BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n k) (fundObjDualEquiv q n k α) v =
      BialgebraModule.dualEquiv K (UqSl K q n) (fundObj K q n k) α
        ((fundObjEquiv q n k).symm v) := by
  let α' : BialgebraModule.Dual K (UqSl K q n) (fundObj K q n k) := α
  -- Unfold `fundObjDualEquiv` and identify `FiniteHopfModuleCat.dual` with `BialgebraModule.Dual`.
  change (BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n k)
    ((BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod K q n k)).symm
      (BialgebraModule.dualEquiv K (UqSl K q n) (fundObj K q n k) α' ∘ₗ
        ((fundObjEquiv q n k).restrictScalars K).symm.toLinearMap))) v = _
  rw [LinearEquiv.apply_symm_apply]
  rfl


/-! ### The multiplication and comultiplication morphisms -/

/-- The map $M : \bigwedge_q^k \otimes \bigwedge_q^l \to \bigwedge_q^m$ of
$U_q(\mathfrak{sl}_n)$-modules: the product of $\bigwedge_q^\bullet \mathbb{C}_q^n$ on the parts
of degrees `k` and `l`, projected to degree `m`. -/
private def qExtMergeHom (q : K) (n k l m : ℕ) :
    BialgebraModule.Tensor K (UqSl K q n) (QExtMod K q n k) (QExtMod K q n l) →ₗ[UqSl K q n]
      QExtMod K q n m :=
  QExt.toDeg q n m ∘ₗ QExt.mulHom q n ∘ₗ
    BialgebraModule.tensorMap K (UqSl K q n) (QExt.deg K q n k).subtype (QExt.deg K q n l).subtype

private theorem coe_qExtMergeHom_tmul {n k l m : ℕ} (x : QExtMod K q n k)
    (y : QExtMod K q n l) :
    (qExtMergeHom q n k l m (BialgebraModule.tmul K (UqSl K q n) x y) : QExt K q n) =
      QExt.degProj q n m ((x : QExt K q n) * (y : QExt K q n)) := by
  simp [qExtMergeHom]

/-- The map $M' : \bigwedge_q^m \to \bigwedge_q^k \otimes \bigwedge_q^l$ of
$U_q(\mathfrak{sl}_n)$-modules: the coproduct of $\bigwedge_q^\bullet \mathbb{C}_q^n$ on the part
of degree `m`, projected to degrees `k` and `l`. -/
private def qExtSplitHom (q : K) (n m k l : ℕ) :
    QExtMod K q n m →ₗ[UqSl K q n]
      BialgebraModule.Tensor K (UqSl K q n) (QExtMod K q n k) (QExtMod K q n l) :=
  BialgebraModule.tensorMap K (UqSl K q n) (QExt.toDeg q n k) (QExt.toDeg q n l) ∘ₗ
    QExt.comulHom q n ∘ₗ (QExt.deg K q n m).subtype

/-- **Lemma 3.1.1 (`lem:slnmaps`)**: the multiplication
$M : \bigwedge_q^k \mathbb{C}_q^n \otimes \bigwedge_q^l \mathbb{C}_q^n \to
\bigwedge_q^m \mathbb{C}_q^n$ of the quantum exterior algebra, as a morphism of
$U_q(\mathfrak{sl}_n)$-modules (`arXiv:1210.6437v4`, §3.1): the restriction of the product of
$\bigwedge_q^\bullet \mathbb{C}_q^n$ (`QExt.mulHom`) to the parts of degrees `k` and `l`,
followed by the projection to degree `m`. It is defined for all labels and is zero unless
$k + l = m$; see `qExtMerge_tmul_basis` for its values on basis vectors. -/
def qExtMerge (q : K) (n k l m : ℕ) :
    fundObj K q n k ⊗ fundObj K q n l ⟶ fundObj K q n m :=
  ObjectProperty.homMk (HopfModuleCat.ofHom
    ((fundObjEquiv q n m).symm.toLinearMap ∘ₗ qExtMergeHom q n k l m ∘ₗ
      (fundObjTensorEquiv q n k l).toLinearMap))

private theorem qExtMerge_hom_hom_apply (n k l m : ℕ)
    (x : (fundObj K q n k ⊗ fundObj K q n l : FiniteHopfModuleCat K (UqSl K q n))) :
    (qExtMerge q n k l m).hom.hom x =
      (fundObjEquiv q n m).symm (qExtMergeHom q n k l m (fundObjTensorEquiv q n k l x)) :=
  rfl

/-- The multiplication on the vectors $x_S$, read through `fundObjEquiv`:
$x_S \otimes x_T \mapsto (-q)^{\ell(S,T)} x_{S \cup T}$ if $S \cap T = \emptyset$, and $0$
otherwise (`arXiv:1210.6437v4`, §3.1). Here $x_S \in \bigwedge_q^k$, $x_T \in \bigwedge_q^l$ and
$x_{S \cup T} \in \bigwedge_q^m$ with $k + l = m$, and one of $x_S$, $x_T$ is a basis vector. -/
theorem qExtMerge_tmul_basis {n k l m : ℕ} (h : k + l = m) {S T : Finset (Fin n)}
    (hST : S.card = k ∨ T.card = l) :
    fundObjEquiv q n m ((qExtMerge q n k l m).hom.hom
      ((fundObjTensorEquiv q n k l).symm
        (BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)))) =
      if Disjoint S T then ((-q) ^ invCount S T) • QExtMod.basisVec (S ∪ T) else 0 := by
  rw [qExtMerge_hom_hom_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [coe_qExtMergeHom_tmul, QExtMod.coe_basisVec, QExtMod.coe_basisVec]
  by_cases hd : Disjoint S T
  · simp only [hd, ↓reduceIte]
    by_cases hc : S.card = k ∧ T.card = l
    · simp only [hc.left, hc.right, ↓reduceIte, QExt.basisVec_mul_basisVec, hd,
        LinearMap.map_smul_of_tower]
      rfl
    · have hm : (S ∪ T).card ≠ m := by rw [card_union_of_disjoint hd]; omega
      rw [QExtMod.basisVec_of_card_ne hm, smul_zero]
      split_ifs <;> first | exact absurd ⟨‹_›, ‹_›⟩ hc | simp
  · simp only [hd, ↓reduceIte]
    split_ifs <;> simp [QExt.basisVec_mul_basisVec, hd]

/-- The multiplication $M : \bigwedge_q^k \otimes \bigwedge_q^l \to \bigwedge_q^m$ vanishes unless
$k + l = m$. -/
theorem qExtMerge_eq_zero {n k l m : ℕ} (h : k + l ≠ m) :
    qExtMerge q n k l m = 0 := by
  have hzero : qExtMergeHom q n k l m = 0 := by
    refine BialgebraModule.Tensor.ext fun x y ↦ Subtype.ext ?_
    rw [coe_qExtMergeHom_tmul]
    exact QExt.degProj_of_mem_deg_of_ne h (QExt.mul_mem_deg x.property y.property)
  refine FiniteHopfModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  rw [qExtMerge_hom_hom_apply, hzero]
  simp

/-- **Lemma 3.1.1 (`lem:slnmaps`)**, part 1: the comultiplication
$M' : \bigwedge_q^m \mathbb{C}_q^n \to \bigwedge_q^k \mathbb{C}_q^n \otimes
\bigwedge_q^l \mathbb{C}_q^n$ of the quantum exterior algebra, as a morphism of
$U_q(\mathfrak{sl}_n)$-modules (`arXiv:1210.6437v4`, §3.1): the component in degrees `(k, l)` of
the coproduct of $\bigwedge_q^\bullet \mathbb{C}_q^n$ (`QExt.comulHom`) on the part of degree
`m`. It is defined for all labels and is zero unless $k + l = m$; see `qExtSplit_basis` for its
values on basis vectors. -/
def qExtSplit (q : K) (n m k l : ℕ) :
    fundObj K q n m ⟶ fundObj K q n k ⊗ fundObj K q n l :=
  ObjectProperty.homMk (HopfModuleCat.ofHom
    ((fundObjTensorEquiv q n k l).symm.toLinearMap ∘ₗ qExtSplitHom q n m k l ∘ₗ
      (fundObjEquiv q n m).toLinearMap))

private theorem qExtSplit_hom_hom_apply (n m k l : ℕ) (x : fundObj K q n m) :
    (qExtSplit q n m k l).hom.hom x =
      (fundObjTensorEquiv q n k l).symm (qExtSplitHom q n m k l (fundObjEquiv q n m x)) :=
  rfl

/-- The component in degrees `(k, l)` of the coproduct of $x_S$ vanishes unless
$|S| = k + l$. -/
private theorem tensorMap_toDeg_comulHom_basisVec_of_ne {n k l : ℕ} {S : Finset (Fin n)}
    (h : S.card ≠ k + l) :
    BialgebraModule.tensorMap K (UqSl K q n) (QExt.toDeg q n k) (QExt.toDeg q n l)
      (QExt.comulHom q n (QExt.basisVec S)) = 0 := by
  rw [QExt.comulHom_basisVec, map_sum]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  rw [LinearMap.map_smul_of_tower, BialgebraModule.tensorMap_tmul]
  by_cases hk : T.card = k
  · have hl : (S \ T).card ≠ l := fun hl ↦ by
      have h3 := card_sdiff_add_card_eq_card (mem_powerset.mp hT)
      rw [hk, hl] at h3
      omega
    rw [QExtMod.toDeg_basisVec_of_ne hl, BialgebraModule.tmul_zero, smul_zero]
  · rw [QExtMod.toDeg_basisVec_of_ne hk, BialgebraModule.zero_tmul, smul_zero]

/-- The coproduct of $\bigwedge_q^\bullet \mathbb{C}_q^n$ is graded: its component in degrees
`(k, l)` only depends on the part of degree `k + l`. -/
theorem QExt.tensorMap_toDeg_comulHom_degProj {n : ℕ} (k l : ℕ) (x : QExt K q n) :
    BialgebraModule.tensorMap K (UqSl K q n) (QExt.toDeg q n k) (QExt.toDeg q n l)
        (QExt.comulHom q n (QExt.degProj q n (k + l) x)) =
      BialgebraModule.tensorMap K (UqSl K q n) (QExt.toDeg q n k) (QExt.toDeg q n l)
        (QExt.comulHom q n x) := by
  induction x using QExt.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [LinearMap.map_smul_of_tower, hx]
  | basisVec S =>
    rw [QExt.degProj_basisVec]
    split_ifs with h
    · rfl
    · rw [map_zero, map_zero, tensorMap_toDeg_comulHom_basisVec_of_ne h]

/-- The comultiplication on the vectors $x_S$, read through `fundObjEquiv`:
$x_S \mapsto (-1)^{kl} \sum_{T \subseteq S,\, |T| = k} (-q)^{-\ell(S \setminus T, T)}
x_T \otimes x_{S \setminus T}$ (`arXiv:1210.6437v4`, §3.1). Here $x_S \in \bigwedge_q^m$,
$x_T \in \bigwedge_q^k$ and $x_{S \setminus T} \in \bigwedge_q^l$ with $k + l = m$. -/
theorem qExtSplit_basis {n k l m : ℕ} (h : k + l = m) (S : Finset (Fin n)) :
    fundObjTensorEquiv q n k l
      ((qExtSplit q n m k l).hom.hom ((fundObjEquiv q n m).symm (QExtMod.basisVec S))) =
      ((-1 : K) ^ (k * l)) •
        ∑ T ∈ powersetCard k S,
          ((-q) ^ (-(invCount (S \ T) T : ℤ))) •
            BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec T)
              (QExtMod.basisVec (S \ T)) := by
  subst h
  rw [qExtSplit_hom_hom_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    qExtSplitHom, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    QExtMod.basisVec, QExt.coe_toDeg, QExt.tensorMap_toDeg_comulHom_degProj,
    QExt.comulHom_basisVec, map_sum, smul_sum,
    ← Finset.sum_subset (fun T hT ↦ mem_powerset.mpr (mem_powersetCard.mp hT).left)
      fun T _ hT ↦ ?_]
  · refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [LinearMap.map_smul_of_tower, BialgebraModule.tensorMap_tmul, QExtMod.toDeg_basisVec,
      QExtMod.toDeg_basisVec, mul_smul, (mem_powersetCard.mp hT).right]
    by_cases hl : (S \ T).card = l
    · rw [hl]
    · rw [QExtMod.basisVec_of_card_ne hl, BialgebraModule.tmul_zero, smul_zero, smul_zero,
        smul_zero]
  · have hk : T.card ≠ k := fun hk ↦ hT (mem_powersetCard.mpr ⟨mem_powerset.mp ‹_›, hk⟩)
    rw [LinearMap.map_smul_of_tower, BialgebraModule.tensorMap_tmul,
      QExtMod.toDeg_basisVec_of_ne hk, BialgebraModule.zero_tmul, smul_zero]

/-- The comultiplication $M' : \bigwedge_q^m \to \bigwedge_q^k \otimes \bigwedge_q^l$ vanishes
unless $k + l = m$. -/
theorem qExtSplit_eq_zero {n k l m : ℕ} (h : k + l ≠ m) :
    qExtSplit q n m k l = 0 := by
  have hzero : ∀ v, qExtSplitHom q n m k l v = 0 :=
    qExtMod_induction (by simp) (fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun c _ hx ↦ by rw [LinearMap.map_smul_of_tower, hx, smul_zero]) fun S hS ↦ by
      rw [qExtSplitHom, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        QExtMod.coe_basisVec_of_card_eq hS]
      exact tensorMap_toDeg_comulHom_basisVec_of_ne (hS.trans_ne h.symm)
  refine FiniteHopfModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  rw [qExtSplit_hom_hom_apply, hzero]
  simp

/-! ### The morphisms in terms of the product and coproduct of the full algebra -/

/-- The inclusion of the fundamental representation $\bigwedge_q^k \mathbb{C}_q^n$ into the
quantum exterior algebra $\bigwedge_q^\bullet \mathbb{C}_q^n$, as a map of
$U_q(\mathfrak{sl}_n)$-modules. -/
def fundObjIncl (q : K) (n k : ℕ) : fundObj K q n k →ₗ[UqSl K q n] QExt K q n :=
  (QExt.deg K q n k).subtype ∘ₗ (fundObjEquiv q n k).toLinearMap

/-- The projection of the quantum exterior algebra $\bigwedge_q^\bullet \mathbb{C}_q^n$ onto the
fundamental representation $\bigwedge_q^k \mathbb{C}_q^n$, as a map of
$U_q(\mathfrak{sl}_n)$-modules. -/
def fundObjProj (q : K) (n k : ℕ) : QExt K q n →ₗ[UqSl K q n] fundObj K q n k :=
  (fundObjEquiv q n k).symm.toLinearMap ∘ₗ QExt.toDeg q n k

/-- The inclusion `fundObjIncl` is the inclusion of the submodule `QExt.deg K q n k`, read
through `fundObjEquiv`. -/
theorem fundObjIncl_apply {n k : ℕ} (x : fundObj K q n k) :
    fundObjIncl q n k x = (fundObjEquiv q n k x : QExt K q n) := (rfl)

/-- The vectors of the fundamental representation $\bigwedge_q^k \mathbb{C}_q^n$ have degree
`k`. -/
theorem fundObjIncl_mem_deg {n k : ℕ} (x : fundObj K q n k) :
    fundObjIncl q n k x ∈ QExt.deg K q n k :=
  (fundObjEquiv q n k x).property

/-- Projecting to $\bigwedge_q^k \mathbb{C}_q^n$ and including back is the projection
`QExt.degProj` onto the degree `k` part. -/
@[simp]
theorem fundObjIncl_fundObjProj {n k : ℕ} (v : QExt K q n) :
    fundObjIncl q n k (fundObjProj q n k v) = QExt.degProj q n k v := (rfl)

/-- The projection `fundObjProj` is a retraction of the inclusion `fundObjIncl`. -/
@[simp]
theorem fundObjProj_fundObjIncl {n k : ℕ} (x : fundObj K q n k) :
    fundObjProj q n k (fundObjIncl q n k x) = x :=
  (LinearEquiv.symm_apply_eq _).mpr (QExt.toDeg_coe (fundObjEquiv q n k x))

/-- The inclusion `fundObjIncl` is injective. -/
theorem fundObjIncl_injective (q : K) (n k : ℕ) : Function.Injective (fundObjIncl q n k) :=
  Function.LeftInverse.injective fundObjProj_fundObjIncl

/-- The multiplication `qExtMerge` is the product `QExt.mulHom` of the quantum exterior algebra
$\bigwedge_q^\bullet \mathbb{C}_q^n$ on the parts of degrees `k` and `l`, projected to degree
`m`. -/
theorem qExtMerge_hom_hom (q : K) (n k l m : ℕ) :
    (qExtMerge q n k l m).hom.hom =
      fundObjProj q n m ∘ₗ QExt.mulHom q n ∘ₗ
        BialgebraModule.tensorMap K (UqSl K q n) (fundObjIncl q n k) (fundObjIncl q n l) :=
  BialgebraModule.Tensor.ext fun x y ↦ by
    rw [qExtMerge_hom_hom_apply, fundObjTensorEquiv_tmul]
    simp [qExtMergeHom, fundObjProj, fundObjIncl]

/-- The multiplication `qExtMerge` on pure tensors: the product of the quantum exterior algebra
$\bigwedge_q^\bullet \mathbb{C}_q^n$, projected to degree `m`. -/
theorem qExtMerge_hom_hom_tmul {n k l : ℕ} (m : ℕ) (x : fundObj K q n k)
    (y : fundObj K q n l) :
    (qExtMerge q n k l m).hom.hom (BialgebraModule.tmul K (UqSl K q n) x y) =
      fundObjProj q n m (fundObjIncl q n k x * fundObjIncl q n l y) := by
  rw [qExtMerge_hom_hom, LinearMap.comp_apply, LinearMap.comp_apply,
    BialgebraModule.tensorMap_tmul, QExt.mulHom_tmul]

/-- The comultiplication `qExtSplit` is the component in degrees `(k, l)` of the coproduct
`QExt.comulHom` of the quantum exterior algebra $\bigwedge_q^\bullet \mathbb{C}_q^n$ on the
part of degree `m`. -/
theorem qExtSplit_hom_hom (q : K) (n m k l : ℕ) :
    (qExtSplit q n m k l).hom.hom =
      BialgebraModule.tensorMap K (UqSl K q n) (fundObjProj q n k) (fundObjProj q n l) ∘ₗ
        QExt.comulHom q n ∘ₗ fundObjIncl q n m :=
  LinearMap.ext fun x ↦ by
    rw [qExtSplit_hom_hom_apply, LinearEquiv.symm_apply_eq]
    simp only [qExtSplitHom, LinearMap.comp_apply, Submodule.subtype_apply, fundObjIncl,
      fundObjProj, LinearEquiv.coe_coe]
    generalize QExt.comulHom q n (fundObjEquiv q n m x : QExt K q n) = w
    induction w using BialgebraModule.Tensor.inductionOn with
    | htmul u v => simp [fundObjTensorEquiv_tmul]
    | hadd u v hu hv => simp only [map_add, hu, hv]

/-- The component of the coproduct of $\bigwedge_q^\bullet \mathbb{C}_q^n$ in the fundamental
representations of degrees `k` and `l` only depends on the part of degree `k + l`. -/
theorem tensorMap_fundObjProj_comulHom_degProj {n : ℕ} (k l : ℕ) (x : QExt K q n) :
    BialgebraModule.tensorMap K (UqSl K q n) (fundObjProj q n k) (fundObjProj q n l)
        (QExt.comulHom q n (QExt.degProj q n (k + l) x)) =
      BialgebraModule.tensorMap K (UqSl K q n) (fundObjProj q n k) (fundObjProj q n l)
        (QExt.comulHom q n x) := by
  rw [fundObjProj, fundObjProj, BialgebraModule.tensorMap_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, QExt.tensorMap_toDeg_comulHom_degProj]

end GradedPieces

end Papers.arxiv_1210_6437
