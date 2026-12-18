/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotAlgNakayama
public import Papers.arxiv_1210_6437.GlChevalleySystem
public import Mathlib.Combinatorics.Young.YoungDiagram
public import TauCeti.Algebra.Lie.GeneralLinear.Carrier
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.NoncommRing
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Differential

/-!
# Weight Finsets, Young Diagrams, and $\mathfrak{gl}_m(\mathbb{C}) \to \dot{\mathcal{A}}(1, S)$

Constructs the classical ($q = 1$) weight finsets, Young diagrams, and Lie algebra homomorphism
from $\mathfrak{gl}_m(\mathbb{C})$ into `DotAlgRing ℂ 1 S`:

1. `nonnegSumFinset m r` ($\Lambda(m, r)$), `domNonnegSumFinset m r`, `youngDiagramOfWeight`, and
   `finrank_glIrreducible_eq_weylModuleOfShape`.
2. `glToDotAlgOne S : Matrix (Fin m) (Fin m) ℂ →ₗ⁅ℂ⁆ DotAlgRing ℂ 1 S`: the generators
   $\sum_\nu \nu_j \mathbf{1}_\nu$, $E_i$, $F_i$ satisfy the Chevalley–Serre relations of
   $\mathfrak{gl}_m$, so `IsGlChevalleySystem.lieHom` of `GlChevalleySystem.lean` applies. Its
   image generates the algebra (`adjoin_range_glToDotAlgOne`, by Lagrange interpolation on the
   Cartan generators), and the identity matrix acts by the common coordinate sum of the weights
   (`glToDotAlgOne_one`).
-/

public noncomputable section

open scoped BigOperators Matrix
open Finset

namespace Papers.arxiv_1210_6437

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ### Nonnegative Weight Finsets and Young Diagrams -/

section WeightFinsets

/-- The finite set $\Lambda(m, r)$ of nonnegative $\mathfrak{gl}_m$-weights of total sum $r$. -/
def nonnegSumFinset (m r : ℕ) : Finset (GlWeight m) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (0 : ℤ) (r : ℤ)).filter
    fun ν ↦ weightSum ν = (r : ℤ)

/-- A weight lies in $\Lambda(m, r)$ exactly when its entries are nonnegative and sum to $r$. -/
theorem mem_nonnegSumFinset {m r : ℕ} {ν : GlWeight m} :
    ν ∈ nonnegSumFinset m r ↔ (∀ j : Fin m, 0 ≤ ν j) ∧ weightSum ν = (r : ℤ) := by
  simp only [nonnegSumFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h, hsum⟩
    exact ⟨fun j ↦ (h j).left, hsum⟩
  · rintro ⟨hnn, hsum⟩
    refine ⟨fun j ↦ ⟨hnn j, ?_⟩, hsum⟩
    have hle : ν j ≤ ∑ k : Fin m, ν k :=
      Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ j)
    exact hle.trans_eq hsum

/-- The finite set of dominant nonnegative $\mathfrak{gl}_m$-weights of total sum $r$. -/
def domNonnegSumFinset (m r : ℕ) : Finset (GlWeight m) :=
  (nonnegSumFinset m r).filter IsDominant

/-- Membership in the set of dominant nonnegative weights of sum $r$. -/
theorem mem_domNonnegSumFinset {m r : ℕ} {ν : GlWeight m} :
    ν ∈ domNonnegSumFinset m r ↔
      IsDominant ν ∧ (∀ j : Fin m, 0 ≤ ν j) ∧ weightSum ν = (r : ℤ) := by
  rw [domNonnegSumFinset, Finset.mem_filter, mem_nonnegSumFinset]
  tauto

private theorem sortedGE_ofFn_toNat {m : ℕ} {μ : GlWeight m} (hdom : IsDominant μ) :
    (List.ofFn fun i : Fin m ↦ (μ i).toNat).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  have hle : μ ⟨j, hj⟩ ≤ μ ⟨i, hi⟩ := isDominant_antitone hdom (Fin.mk_le_mk.mpr (le_of_lt hij))
  omega

/-- The Young diagram whose row lengths are the coordinates of a nonnegative dominant weight. -/
def youngDiagramOfWeight {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn fun i : Fin m ↦ (μ i).toNat) (sortedGE_ofFn_toNat hdom)

/-- The $i$-th row of `youngDiagramOfWeight μ` has length $\mu_i$. -/
private theorem rowLen_youngDiagramOfWeight {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ)
    (i : Fin m) :
    (youngDiagramOfWeight μ hdom).rowLen i.val = (μ i).toNat := by
  simpa [youngDiagramOfWeight] using
    YoungDiagram.rowLen_ofRowLens (hw := sortedGE_ofFn_toNat hdom) ⟨i.val, by simp⟩

/-- `youngDiagramOfWeight μ` has at most $m$ rows. -/
private theorem colLen_youngDiagramOfWeight_le {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ) :
    (youngDiagramOfWeight μ hdom).colLen 0 ≤ m := by
  by_contra hlt
  push Not at hlt
  have hmem : (m, 0) ∈ youngDiagramOfWeight μ hdom :=
    YoungDiagram.mem_iff_lt_colLen.mpr hlt
  rw [youngDiagramOfWeight, YoungDiagram.mem_ofRowLens] at hmem
  rcases hmem with ⟨hm, _⟩
  simp at hm

/-- For a nonnegative dominant weight $\mu \in \mathbb{Z}^m$, the irreducible
$\mathfrak{gl}_m(\mathbb{C})$-module `TauCeti.glIrreducible m μ` has the same dimension as the
polynomial Weyl module `TauCeti.weylModuleOfShape ℂ m (youngDiagramOfWeight μ hdom)`. -/
theorem finrank_glIrreducible_eq_weylModuleOfShape {m : ℕ} (μ : GlWeight m)
    (hdom : IsDominant μ) (hnn : ∀ j : Fin m, 0 ≤ μ j) :
    Module.finrank ℂ (TauCeti.glIrreducible m (fun j ↦ (μ j : ℂ))) =
      Module.finrank ℂ
        (TauCeti.weylModuleOfShape ℂ m (youngDiagramOfWeight μ hdom)).toSubmodule := by
  have hcol := colLen_youngDiagramOfWeight_le μ hdom
  have hwt : (fun j : Fin m ↦ (((youngDiagramOfWeight μ hdom).rowLen j.val : ℕ) : ℂ)) =
      (fun j : Fin m ↦ (μ j : ℂ)) := by
    funext j
    rw [rowLen_youngDiagramOfWeight μ hdom j]
    have hj := hnn j
    exact_mod_cast Int.toNat_of_nonneg hj
  rw [← hwt]
  let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ)
      (TauCeti.weylModuleOfShape ℂ m (youngDiagramOfWeight μ hdom)).toSubmodule :=
    LieRingModule.compLieHom _
      (TauCeti.isPolynomialRep_weylRepOfShape m
        (youngDiagramOfWeight μ hdom)).isRationalRep.differential
  obtain ⟨e⟩ := TauCeti.nonempty_lieModuleEquiv_weylRepOfShape_glIrreducible hcol
  exact e.toLinearEquiv.finrank_eq.symm

end WeightFinsets

/-! ### Lie Algebra Homomorphism $\mathfrak{gl}_m(\mathbb{C}) \to \dot{\mathcal{A}}(1, S)$ -/

section ClassicalLieHom

open DotAlgRing

variable {m : ℕ} (S : Finset (GlWeight m))

private abbrev DotAlgAtOne (S : Finset (GlWeight m)) : Type :=
  DotAlgRing ℂ (1 : ℂˣ) S

/-- The Cartan element $H_j = \sum_\nu \nu_j \mathbf{1}_\nu$. -/
private def diagH (j : Fin m) : DotAlgAtOne S :=
  ∑ ν : S, (ν.val j : ℂ) • idemp (1 : ℂˣ) ν

private theorem diagH_eq_sum (j : Fin m) :
    diagH S j = ∑ ν ∈ S, (ν j : ℂ) • weightIdemp (1 : ℂˣ) ν := by
  rw [diagH, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [weightIdemp_coe]

private theorem diagH_mul_weightIdemp (j : Fin m) (ν : GlWeight m) :
    diagH S j * weightIdemp 1 ν = (ν j : ℂ) • weightIdemp 1 ν := by
  rw [diagH_eq_sum, Finset.sum_mul]
  simp only [smul_mul_assoc, weightIdemp_mul_weightIdemp, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hν
  · rfl
  · rw [weightIdemp_of_notMem hν, smul_zero]

private theorem diagH_mul_idemp (j : Fin m) (ν : S) :
    diagH S j * idemp 1 ν = (ν.val j : ℂ) • idemp 1 ν := by
  rw [← weightIdemp_coe, diagH_mul_weightIdemp]

/-- An element $x$ of weight $\beta$, in the sense that
$x \mathbf{1}_\nu = \mathbf{1}_{\nu + \beta} x$ for all $\nu$, satisfies
$[H_j, x] = \beta_j x$. -/
private theorem lie_diagH_of_weight {x : DotAlgAtOne S} {β : GlWeight m}
    (hx : ∀ ν, x * weightIdemp 1 ν = weightIdemp 1 (ν + β) * x) (j : Fin m) :
    ⁅diagH S j, x⁆ = (β j : ℂ) • x := by
  have h1 : diagH S j * x = ∑ ν ∈ S, ((ν + β) j : ℂ) • (x * weightIdemp 1 ν) := by
    conv_lhs => rw [← mul_one x, ← sum_weightIdemp (u := (1 : ℂˣ)), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by
      rw [hx, ← mul_assoc, diagH_mul_weightIdemp, smul_mul_assoc]
  have h2 : x * diagH S j = ∑ ν ∈ S, (ν j : ℂ) • (x * weightIdemp 1 ν) := by
    rw [diagH_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ mul_smul_comm _ _ _
  rw [Ring.lie_def, h1, h2, ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul, Pi.add_apply, Int.cast_add, add_sub_cancel_left, ← Finset.smul_sum,
    ← Finset.mul_sum, sum_weightIdemp, mul_one]

private theorem lie_diagH_diagH (j k : Fin m) : ⁅diagH S j, diagH S k⁆ = 0 := by
  have key : ∀ j k : Fin m, diagH S j * diagH S k =
      ∑ ν ∈ S, ((ν j : ℂ) * (ν k : ℂ)) • weightIdemp (1 : ℂˣ) ν := fun j k ↦ by
    conv_lhs => rhs; rw [diagH_eq_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by
      rw [mul_smul_comm, diagH_mul_weightIdemp, smul_smul, mul_comm]
  rw [Ring.lie_def, key j k, key k j, sub_eq_zero]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [mul_comm]

private theorem simpleRoot_apply_cast (i : Fin (m - 1)) (j : Fin m) :
    (simpleRoot i j : ℂ) =
      (if j.val = i.val then 1 else 0) - if j.val = i.val + 1 then 1 else 0 := by
  unfold simpleRoot
  split_ifs <;> first | omega | simp

private theorem lie_diagH_genE (j : Fin m) (i : Fin (m - 1)) :
    ⁅diagH S j, (genE 1 i : DotAlgAtOne S)⁆ =
      ((if j.val = i.val then (1 : ℂ) else 0) - if j.val = i.val + 1 then 1 else 0) •
        genE 1 i := by
  rw [lie_diagH_of_weight S (genE_mul_weightIdemp i), simpleRoot_apply_cast]

private theorem lie_diagH_genF (j : Fin m) (i : Fin (m - 1)) :
    ⁅diagH S j, (genF 1 i : DotAlgAtOne S)⁆ =
      ((if j.val = i.val + 1 then (1 : ℂ) else 0) - if j.val = i.val then 1 else 0) •
        genF 1 i := by
  rw [lie_diagH_of_weight S (β := -simpleRoot i)
    (fun ν ↦ by rw [genF_mul_weightIdemp, sub_eq_add_neg]), Pi.neg_apply, Int.cast_neg,
    simpleRoot_apply_cast, neg_sub]

private theorem lie_genE_genF_self (i : Fin (m - 1)) :
    ⁅genE (R := ℂ) (S := S) 1 i, genF 1 i⁆ =
      diagH S ⟨i.val, by omega⟩ - diagH S ⟨i.val + 1, by omega⟩ := by
  rw [Ring.lie_def, ef_comm_same]
  simp only [diagH, ← Finset.sum_sub_distrib, ringQInt_one_unit, weightPairing]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← sub_smul]; push_cast; rfl

/-- At $u = 1$ the quantum Serre relation $x^2 y + y x^2 = [2] x y x$ is the Lie-theoretic one
$[x, [x, y]] = 0$. -/
private theorem lie_lie_eq_zero_of_serre {x y : DotAlgAtOne S}
    (hs : x * x * y + y * x * x = (((1 : ℂˣ) : ℂ) + ((1⁻¹ : ℂˣ) : ℂ)) • (x * y * x)) :
    ⁅x, ⁅x, y⁆⁆ = 0 := by
  rw [inv_one, Units.val_one, add_smul, one_smul] at hs
  rw [Ring.lie_def, Ring.lie_def]
  calc x * (x * y - y * x) - (x * y - y * x) * x
      = x * x * y + y * x * x - (x * y * x + x * y * x) := by noncomm_ring
    _ = 0 := by rw [hs, sub_self]

/-- The Cartan elements extended by zero to all natural numbers. -/
private def cartanSeq (j : ℕ) : DotAlgAtOne S := if hj : j < m then diagH S ⟨j, hj⟩ else 0

/-- The generators $E_i$ extended by zero to all natural numbers. -/
private def genESeq (i : ℕ) : DotAlgAtOne S := if hi : i + 1 < m then genE 1 ⟨i, by omega⟩ else 0

/-- The generators $F_i$ extended by zero to all natural numbers. -/
private def genFSeq (i : ℕ) : DotAlgAtOne S := if hi : i + 1 < m then genF 1 ⟨i, by omega⟩ else 0

/-- The elements $H_j$, $E_i$, $F_i$ of $\dot{\mathcal{A}}_{\mathbb{C}}(1, S)$ satisfy the
Chevalley–Serre relations of $\mathfrak{gl}_m$. -/
private theorem isGlChevalleySystem :
    IsGlChevalleySystem ℂ m (cartanSeq S) (genESeq S) (genFSeq S) where
  lie_h_h j k := by
    unfold cartanSeq
    split_ifs <;> simp [lie_diagH_diagH]
  lie_h_e j i := by
    by_cases hi : i + 1 < m
    · by_cases hj : j < m
      · simp only [cartanSeq, genESeq, hj, hi, ↓reduceDIte]
        exact lie_diagH_genE S _ _
      · simp [cartanSeq, hj, show j ≠ i by omega, show j ≠ i + 1 by omega]
    · simp [genESeq, hi]
  lie_h_f j i := by
    by_cases hi : i + 1 < m
    · by_cases hj : j < m
      · simp only [cartanSeq, genFSeq, hj, hi, ↓reduceDIte]
        exact lie_diagH_genF S _ _
      · simp [cartanSeq, hj, show j ≠ i by omega, show j ≠ i + 1 by omega]
    · simp [genFSeq, hi]
  lie_e_f_self i hi := by
    simp only [cartanSeq, genESeq, genFSeq, hi, show i < m by omega, ↓reduceDIte]
    exact lie_genE_genF_self S _
  lie_e_f_of_ne i j hij := by
    unfold genESeq genFSeq
    split_ifs
    · rw [Ring.lie_def, ef_comm_ne (fun h ↦ hij (congrArg Fin.val h)), sub_self]
    all_goals simp
  lie_e_e_of_lt i j hij := by
    unfold genESeq
    split_ifs
    · rw [Ring.lie_def, ee_comm (Or.inl hij), sub_self]
    all_goals simp
  lie_f_f_of_lt i j hij := by
    unfold genFSeq
    split_ifs
    · rw [Ring.lie_def, ff_comm (Or.inl hij), sub_self]
    all_goals simp
  lie_e_lie_e_e i j hij := by
    unfold genESeq
    split_ifs
    · exact lie_lie_eq_zero_of_serre S (serre_e hij)
    all_goals simp
  lie_f_lie_f_f i j hij := by
    unfold genFSeq
    split_ifs
    · exact lie_lie_eq_zero_of_serre S (serre_f hij)
    all_goals simp

/-- The Lie algebra homomorphism
$\mathfrak{gl}_m(\mathbb{C}) \to \dot{\mathcal{A}}_{\mathbb{C}}(1, S)$ sending
$E_{i,i+1} \mapsto E_i$, $E_{i+1,i} \mapsto F_i$, and
$E_{j,j} \mapsto \sum_\nu \nu_j \mathbf{1}_\nu$. It exists because these elements satisfy the
Chevalley–Serre relations of $\mathfrak{gl}_m$ (`IsGlChevalleySystem.lieHom`). -/
def glToDotAlgOne : Matrix (Fin m) (Fin m) ℂ →ₗ⁅ℂ⁆ DotAlgRing ℂ (1 : ℂˣ) S :=
  (isGlChevalleySystem S).lieHom

private theorem glToDotAlgOne_single (a b : Fin m) :
    glToDotAlgOne S (Matrix.single a b 1) =
      glRootVector (cartanSeq S) (genESeq S) (genFSeq S) a b := by
  rw [glToDotAlgOne, IsGlChevalleySystem.lieHom_single, one_smul]

/-- The matrix unit $E_{jj}$ maps to $\sum_\nu \nu_j \mathbf{1}_\nu$. -/
theorem glToDotAlgOne_single_self (j : Fin m) :
    glToDotAlgOne S (Matrix.single j j 1) = ∑ ν : S, (ν.val j : ℂ) • idemp (1 : ℂˣ) ν := by
  rw [glToDotAlgOne_single, glRootVector_self]
  simp [cartanSeq, diagH]

/-- The matrix unit $E_{i,i+1}$ maps to the generator $E_i$. -/
theorem glToDotAlgOne_single_succ (i : Fin (m - 1)) :
    glToDotAlgOne S (Matrix.single ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ 1) =
      genE (1 : ℂˣ) i := by
  rw [glToDotAlgOne_single, glRootVector_self_succ]
  simp [genESeq, show i.val + 1 < m by omega]

/-- The matrix unit $E_{i+1,i}$ maps to the generator $F_i$. -/
theorem glToDotAlgOne_single_pred (i : Fin (m - 1)) :
    glToDotAlgOne S (Matrix.single ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ 1) =
      genF (1 : ℂˣ) i := by
  rw [glToDotAlgOne_single, glRootVector_succ_self]
  simp [genFSeq, show i.val + 1 < m by omega]

/-- For `a < b`, the raising matrix unit `E_{a, b}` maps into the `ℂ`-subalgebra generated by
`genE 1 i`. -/
theorem glToDotAlgOne_single_lt_mem_adjoin_genE {a b : Fin m} (hab : a < b) :
    glToDotAlgOne S (Matrix.single a b 1) ∈
      Algebra.adjoin ℂ (Set.range (genE (R := ℂ) (S := S) (1 : ℂˣ))) := by
  rw [glToDotAlgOne_single, glRootVector_of_lt _ _ _ hab]
  refine rootVector_mem (N := lieSubalgebraOfSubalgebra ℂ _
    (Algebra.adjoin ℂ (Set.range (genE (R := ℂ) (S := S) (1 : ℂˣ))))) (fun i ↦ ?_) a b
  unfold genESeq
  split_ifs
  · exact Algebra.subset_adjoin ⟨_, rfl⟩
  · exact zero_mem _

/-- If every weight of `S` has coordinate sum $c$, the identity matrix maps to the scalar $c$. -/
theorem glToDotAlgOne_one {c : ℤ} (hsum : ∀ ν ∈ S, weightSum ν = c) :
    glToDotAlgOne S (1 : Matrix (Fin m) (Fin m) ℂ) = (c : ℂ) • (1 : DotAlgRing ℂ (1 : ℂˣ) S) := by
  rw [← Matrix.sum_single_one, map_sum]
  simp_rw [glToDotAlgOne_single_self]
  rw [Finset.sum_comm, ← sum_idemp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← Finset.sum_smul, ← hsum ν.val ν.property, weightSum, Int.cast_sum]

/-- If $a e = c e$ then $p(a) e = p(c) e$ for every polynomial $p$. -/
private theorem aeval_mul_eq_eval_smul {a e : DotAlgAtOne S} {c : ℂ} (h : a * e = c • e)
    (p : Polynomial ℂ) : Polynomial.aeval a p * e = p.eval c • e := by
  have hpow : ∀ n : ℕ, a ^ n * e = c ^ n • e := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, h, mul_smul_comm, ih, smul_smul, pow_succ']
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n r =>
    rw [Polynomial.aeval_monomial, mul_assoc, hpow, Polynomial.eval_monomial, ← Algebra.smul_def,
      smul_smul]

/-- Lagrange interpolation in the commuting elements $H_j = \sum_\nu \nu_j \mathbf{1}_\nu$: each
weight idempotent is a product of polynomials in the $H_j$. -/
private theorem idemp_mem_adjoin_range_glToDotAlgOne (ν : S) :
    idemp (1 : ℂˣ) ν ∈ Algebra.adjoin ℂ (Set.range (glToDotAlgOne S)) := by
  classical
  -- `p j` takes the value `1` at `ν j` and `0` at the other values `μ j`, for `μ ∈ S`.
  let p : Fin m → Polynomial ℂ := fun j ↦
    Lagrange.basis (S.image fun μ ↦ (μ j : ℂ)) id (ν.val j : ℂ)
  have hp_self : ∀ j, (p j).eval (ν.val j : ℂ) = 1 := fun j ↦
    Lagrange.eval_basis_self (v := id) Function.injective_id.injOn
      (Finset.mem_image_of_mem _ ν.property)
  have hp_ne : ∀ (η : S) (j : Fin m), η.val j ≠ ν.val j → (p j).eval (η.val j : ℂ) = 0 :=
    fun η j hj ↦ Lagrange.eval_basis_of_ne (v := id) (fun h ↦ hj (by exact_mod_cast h.symm))
      (Finset.mem_image_of_mem _ η.property)
  have hprod : ∀ (l : List (Fin m)) (η : S),
      (l.map fun j ↦ Polynomial.aeval (diagH S j) (p j)).prod * idemp 1 η =
        (l.map fun j ↦ (p j).eval (η.val j : ℂ)).prod • idemp 1 η := fun l η ↦ by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons, List.prod_cons, mul_assoc, ih, mul_smul_comm,
        aeval_mul_eq_eval_smul S (diagH_mul_idemp S j η), smul_smul, mul_comm, List.map_cons,
        List.prod_cons]
  have hmul : ∀ η : S,
      ((List.finRange m).map fun j ↦ Polynomial.aeval (diagH S j) (p j)).prod * idemp 1 η =
        if η = ν then idemp 1 ν else 0 := fun η ↦ by
    rw [hprod]
    split_ifs with hη
    · subst hη
      rw [List.prod_eq_one, one_smul]
      intro x hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      exact hp_self j
    · obtain ⟨j, hj⟩ : ∃ j, η.val j ≠ ν.val j := by
        by_contra hall
        exact hη (Subtype.ext (funext fun j ↦ not_not.mp fun h ↦ hall ⟨j, h⟩))
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨j, List.mem_finRange j, hp_ne η j hj⟩), zero_smul]
  have hmem : ((List.finRange m).map fun j ↦ Polynomial.aeval (diagH S j) (p j)).prod ∈
      Algebra.adjoin ℂ (Set.range (glToDotAlgOne S)) := by
    refine Subalgebra.list_prod_mem _ fun x hx ↦ ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    have hH : diagH S j ∈ Algebra.adjoin ℂ (Set.range (glToDotAlgOne S)) :=
      Algebra.subset_adjoin ⟨Matrix.single j j 1, glToDotAlgOne_single_self S j⟩
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hH)
      (Polynomial.aeval_mem_adjoin_singleton _ (diagH S j))
  rw [← mul_one (List.prod _), ← sum_idemp (u := (1 : ℂˣ)), Finset.mul_sum,
    Finset.sum_congr rfl fun η _ ↦ hmul η] at hmem
  simpa using hmem

/-- The image of `glToDotAlgOne S` generates `DotAlgRing ℂ 1 S` as a $\mathbb{C}$-algebra: it
contains $E_i$, $F_i$ and, by Lagrange interpolation in the images of the diagonal matrix units,
every weight idempotent. -/
theorem adjoin_range_glToDotAlgOne :
    Algebra.adjoin ℂ (Set.range (glToDotAlgOne S)) = ⊤ := by
  rw [eq_top_iff]; rintro x -
  induction x using DotAlgRing.induction_on with
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | idemp ν => exact idemp_mem_adjoin_range_glToDotAlgOne S ν
  | genE i =>
    exact Algebra.subset_adjoin ⟨Matrix.single ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ 1,
      glToDotAlgOne_single_succ S i⟩
  | genF i =>
    exact Algebra.subset_adjoin ⟨Matrix.single ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ 1,
      glToDotAlgOne_single_pred S i⟩
  | add a b ha hb => exact Subalgebra.add_mem _ ha hb
  | mul a b ha hb => exact Subalgebra.mul_mem _ ha hb

end ClassicalLieHom

end Papers.arxiv_1210_6437
