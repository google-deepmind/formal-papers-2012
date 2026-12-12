/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotAlgNakayama
public import Mathlib.Combinatorics.Young.YoungDiagram
public import TauCeti.Algebra.Lie.GeneralLinear.Carrier
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Differential

/-!
# Weight Finsets, Young Diagrams, and $\mathfrak{gl}_m(\mathbb{C}) \to \dot{\mathcal{A}}(1, S)$

Constructs the classical ($q = 1$) weight finsets, Young diagrams, and Lie algebra homomorphism
from $\mathfrak{gl}_m(\mathbb{C})$ into `DotAlgRing ℂ 1 S`:

1. `nonnegSumFinset m r` ($\Lambda(m, r)$), `domNonnegSumFinset m r`, `youngDiagramOfWeight`, and
   `finrank_glIrreducible_eq_weylModuleOfShape`.
2. `glToDotAlgOne S : Matrix (Fin m) (Fin m) ℂ →ₗ⁅ℂ⁆ DotAlgRing ℂ 1 S` via iterated Lie brackets
   of the Chevalley generators, with `glToDotAlgOne_one` and `adjoin_range_glToDotAlgOne` (via
   Lagrange interpolation on the Cartan generators).
-/

public noncomputable section

open scoped BigOperators Matrix
open Finset

namespace Papers.arxiv_1210_6437

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ### 1. Nonnegative Weight Finsets and Young Diagrams -/

section WeightFinsets

/-- The finite set $\Lambda(m, r)$ of nonnegative $\mathfrak{gl}_m$-weights of total sum $r$. -/
def nonnegSumFinset (m r : ℕ) : Finset (GlWeight m) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (0 : ℤ) (r : ℤ)).filter
    fun ν ↦ weightSum ν = (r : ℤ)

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

theorem mem_domNonnegSumFinset {m r : ℕ} {ν : GlWeight m} :
    ν ∈ domNonnegSumFinset m r ↔
      IsDominant ν ∧ (∀ j : Fin m, 0 ≤ ν j) ∧ weightSum ν = (r : ℤ) := by
  rw [domNonnegSumFinset, Finset.mem_filter, mem_nonnegSumFinset]
  tauto

/-- The Young diagram whose row lengths are the coordinates of a nonnegative dominant weight. -/
def youngDiagramOfWeight {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn fun i : Fin m ↦ (μ i).toNat) <| by
    rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    have hle : μ ⟨j, hj⟩ ≤ μ ⟨i, hi⟩ := isDominant_antitone hdom (Fin.mk_le_mk.mpr (le_of_lt hij))
    omega

theorem rowLen_youngDiagramOfWeight {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ) (i : Fin m) :
    (youngDiagramOfWeight μ hdom).rowLen i.val = (μ i).toNat := by
  have h := YoungDiagram.rowLen_ofRowLens
    (w := List.ofFn fun j : Fin m ↦ (μ j).toNat)
    (hw := by
      rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.length_ofFn] at ha hb
      simp only [List.getElem_ofFn]
      have hle : μ ⟨b, hb⟩ ≤ μ ⟨a, ha⟩ :=
        isDominant_antitone hdom (Fin.mk_le_mk.mpr (le_of_lt hab))
      omega)
    ⟨i.val, by simp⟩
  simpa [youngDiagramOfWeight] using h

theorem colLen_youngDiagramOfWeight_le {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ) :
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

/-! ### 2. Lie Algebra Homomorphism $\mathfrak{gl}_m(\mathbb{C}) \to \dot{\mathcal{A}}(1, S)$ -/

section ClassicalLieHom

open DotAlgRing

variable {m : ℕ} (S : Finset (GlWeight m))

private abbrev A1 (S : Finset (GlWeight m)) : Type :=
  DotAlgRing ℂ (1 : ℂˣ) S

private def diagH (j : Fin m) : A1 S :=
  ∑ ν : S, (ν.1 j : ℂ) • idemp (1 : ℂˣ) ν

private def cheE (i : Fin (m - 1)) : A1 S := genE (1 : ℂˣ) i
private def cheF (i : Fin (m - 1)) : A1 S := genF (1 : ℂˣ) i

private theorem lie_swap (X Y : A1 S) : ⁅X, Y⁆ = -⁅Y, X⁆ :=
  (lie_skew X Y).symm

private theorem lie_leibniz (X Y Z : A1 S) :
    ⁅⁅X, Y⁆, Z⁆ = ⁅⁅X, Z⁆, Y⁆ + ⁅X, ⁅Y, Z⁆⁆ := by
  rw [lie_swap S ⁅X, Y⁆ Z, leibniz_lie, lie_swap S Z X, lie_swap S Z Y, neg_add, neg_lie, lie_neg,
    neg_neg, neg_neg]

private theorem diagH_mul_idemp (j : Fin m) (ν : S) :
    diagH S j * idemp 1 ν = (ν.1 j : ℂ) • idemp 1 ν := by
  simp only [diagH, Finset.sum_mul, smul_mul_assoc, idemp_mul]
  rw [Finset.sum_eq_single ν]
  · simp
  · intro μ _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ ν) h

private theorem idemp_mul_diagH (j : Fin m) (ν : S) :
    idemp 1 ν * diagH S j = (ν.1 j : ℂ) • idemp 1 ν := by
  simp only [diagH, Finset.mul_sum, mul_smul_comm, idemp_mul]
  rw [Finset.sum_eq_single ν]
  · simp
  · intro μ _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ ν) h

private theorem lie_diagH_diagH (j k : Fin m) : ⁅diagH S j, diagH S k⁆ = 0 := by
  rw [Ring.lie_def]
  have h1 : diagH S j * diagH S k =
      ∑ ν : S, ((ν.1 j : ℂ) * (ν.1 k : ℂ)) • idemp 1 ν := by
    conv_lhs => rhs; rw [diagH]
    simp only [Finset.mul_sum, mul_smul_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [diagH_mul_idemp, smul_smul, mul_comm]
  have h2 : diagH S k * diagH S j =
      ∑ ν : S, ((ν.1 j : ℂ) * (ν.1 k : ℂ)) • idemp 1 ν := by
    conv_lhs => rhs; rw [diagH]
    simp only [Finset.mul_sum, mul_smul_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [diagH_mul_idemp, smul_smul]
  rw [h1, h2, sub_self]

private theorem lie_diagH_cheE (j : Fin m) (i : Fin (m - 1)) :
    ⁅diagH S j, cheE S i⁆ =
      ((if j.val = i.val then (1 : ℂ) else if j.val = i.val + 1 then -1 else 0)) • cheE S i := by
  rw [Ring.lie_def]
  have hl : diagH S j * cheE S i =
      ∑ ν : S, (ν.1 j : ℂ) • (idemp 1 ν * genE 1 i) := by
    simp only [diagH, cheE, Finset.sum_mul, smul_mul_assoc]
  have hr : cheE S i * diagH S j =
      ∑ ν : S, ((ν.1 j - simpleRoot i j : ℤ) : ℂ) • (idemp 1 ν * genE 1 i) := by
    have hstep : cheE S i * diagH S j = (∑ ν : S, idemp 1 ν) * (cheE S i * diagH S j) := by
      rw [sum_idemp, one_mul]
    rw [hstep, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← mul_assoc]
    dsimp only [cheE]
    rw [idemp_mul_e]
    split_ifs with hm
    · rw [mul_assoc, idemp_mul_diagH, mul_smul_comm]; rfl
    · simp
  rw [hl, hr, ← Finset.sum_sub_distrib]
  have hsub : ∀ ν : S,
      (ν.1 j : ℂ) • (idemp (1 : ℂˣ) ν * genE 1 i) -
        ((ν.1 j - simpleRoot i j : ℤ) : ℂ) • (idemp 1 ν * genE 1 i) =
      (simpleRoot i j : ℂ) • (idemp 1 ν * genE 1 i) := fun ν ↦ by
    rw [← sub_smul]; push_cast; ring_nf
  simp_rw [hsub, ← Finset.smul_sum, ← Finset.sum_mul, sum_idemp, one_mul]
  dsimp only [cheE]
  simp only [simpleRoot]
  split_ifs <;> simp

private theorem lie_diagH_cheF (j : Fin m) (i : Fin (m - 1)) :
    ⁅diagH S j, cheF S i⁆ =
      ((if j.val = i.val then (-1 : ℂ) else if j.val = i.val + 1 then 1 else 0)) • cheF S i := by
  rw [Ring.lie_def]
  have hl : diagH S j * cheF S i =
      ∑ ν : S, (ν.1 j : ℂ) • (idemp 1 ν * genF 1 i) := by
    simp only [diagH, cheF, Finset.sum_mul, smul_mul_assoc]
  have hr : cheF S i * diagH S j =
      ∑ ν : S, ((ν.1 j + simpleRoot i j : ℤ) : ℂ) • (idemp 1 ν * genF 1 i) := by
    have hstep : cheF S i * diagH S j = (∑ ν : S, idemp 1 ν) * (cheF S i * diagH S j) := by
      rw [sum_idemp, one_mul]
    rw [hstep, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← mul_assoc]
    dsimp only [cheF]
    rw [idemp_mul_f]
    split_ifs with hm
    · rw [mul_assoc, idemp_mul_diagH, mul_smul_comm]; rfl
    · simp
  rw [hl, hr, ← Finset.sum_sub_distrib]
  have hsub : ∀ ν : S,
      (ν.1 j : ℂ) • (idemp (1 : ℂˣ) ν * genF 1 i) -
        ((ν.1 j + simpleRoot i j : ℤ) : ℂ) • (idemp 1 ν * genF 1 i) =
      (-(simpleRoot i j : ℂ)) • (idemp 1 ν * genF 1 i) := fun ν ↦ by
    rw [← sub_smul]; push_cast; ring_nf
  simp_rw [hsub, ← Finset.smul_sum, ← Finset.sum_mul, sum_idemp, one_mul]
  dsimp only [cheF]
  simp only [simpleRoot]
  split_ifs <;> simp

private theorem lie_cheE_cheF_same (i : Fin (m - 1)) :
    ⁅cheE S i, cheF S i⁆ = diagH S ⟨i.val, by omega⟩ - diagH S ⟨i.val + 1, by omega⟩ := by
  rw [Ring.lie_def, cheE, cheF, ef_comm_same]
  simp only [diagH, ← Finset.sum_sub_distrib, ringQInt_one_unit, weightPairing]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← sub_smul]; push_cast; rfl

private theorem lie_cheE_cheF_ne {i j : Fin (m - 1)} (hij : i ≠ j) :
    ⁅cheE S i, cheF S j⁆ = 0 := by
  rw [Ring.lie_def, cheE, cheF, ef_comm_ne hij, sub_self]

private theorem lie_cheE_cheE_far {i j : Fin (m - 1)} (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    ⁅cheE S i, cheE S j⁆ = 0 := by
  rw [Ring.lie_def, cheE, cheE, ee_comm h, sub_self]

private theorem lie_cheF_cheF_far {i j : Fin (m - 1)} (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    ⁅cheF S i, cheF S j⁆ = 0 := by
  rw [Ring.lie_def, cheF, cheF, ff_comm h, sub_self]

private theorem lie_serre_cheE {i j : Fin (m - 1)} (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ⁅cheE S i, ⁅cheE S i, cheE S j⁆⁆ = 0 := by
  have hs := serre_e (R := ℂ) (u := (1 : ℂˣ)) (S := S) h
  simp only [Units.val_one, inv_one] at hs
  rw [Ring.lie_def, Ring.lie_def, cheE, cheE, mul_sub, sub_mul, ← mul_assoc]
  set ei : A1 S := genE (1 : ℂˣ) i
  set ej : A1 S := genE (1 : ℂˣ) j
  have h2 : ((1 : ℂ) + 1) • (ei * ej * ei) = ei * (ej * ei) + ei * (ej * ei) := by
    rw [add_smul, one_smul, mul_assoc]
  rw [h2] at hs
  have hsub : ei * ei * ej - ei * (ej * ei) - (ei * (ej * ei) - ej * ei * ei) =
      (ei * ei * ej + ej * ei * ei) - (ei * (ej * ei) + ei * (ej * ei)) := by abel
  rw [show ei * ej * ei = ei * (ej * ei) from mul_assoc _ _ _, hsub, hs, sub_self]

private theorem lie_serre_cheF {i j : Fin (m - 1)} (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ⁅cheF S i, ⁅cheF S i, cheF S j⁆⁆ = 0 := by
  have hs := serre_f (R := ℂ) (u := (1 : ℂˣ)) (S := S) h
  simp only [Units.val_one, inv_one] at hs
  rw [Ring.lie_def, Ring.lie_def, cheF, cheF, mul_sub, sub_mul, ← mul_assoc]
  set fi : A1 S := genF (1 : ℂˣ) i
  set fj : A1 S := genF (1 : ℂˣ) j
  have h2 : ((1 : ℂ) + 1) • (fi * fj * fi) = fi * (fj * fi) + fi * (fj * fi) := by
    rw [add_smul, one_smul, mul_assoc]
  rw [h2] at hs
  have hsub : fi * fi * fj - fi * (fj * fi) - (fi * (fj * fi) - fj * fi * fi) =
      (fi * fi * fj + fj * fi * fi) - (fi * (fj * fi) + fi * (fj * fi)) := by abel
  rw [show fi * fj * fi = fi * (fj * fi) from mul_assoc _ _ _, hsub, hs, sub_self]

/-- Iterated raising root vector $E_{a, a+d+1}$ in `DotAlgRing ℂ 1 S`. -/
private def upE : (a d : ℕ) → a + d + 1 < m → A1 S
  | a, 0, h => cheE S ⟨a, by omega⟩
  | a, d + 1, h => ⁅upE a d (by omega), cheE S ⟨a + d + 1, by omega⟩⁆

/-- Iterated lowering root vector $E_{b+d+1, b}$ in `DotAlgRing ℂ 1 S`. -/
private def downF : (b d : ℕ) → b + d + 1 < m → A1 S
  | b, 0, h => cheF S ⟨b, by omega⟩
  | b, d + 1, h => ⁅cheF S ⟨b + d + 1, by omega⟩, downF b d (by omega)⁆

private theorem lie_diagH_upE (j : Fin m) :
    ∀ (d a : ℕ) (h : a + d + 1 < m),
      ⁅diagH S j, upE S a d h⁆ =
        ((if j.val = a then (1 : ℂ) else 0) - if j.val = a + d + 1 then 1 else 0) • upE S a d h
  | 0, a, h => by
    simp only [upE, add_zero, lie_diagH_cheE]
    congr 1; split_ifs <;> first | omega | ring
  | d + 1, a, h => by
    rw [upE]
    rw [leibniz_lie, lie_diagH_upE j d a (by omega), lie_diagH_cheE, smul_lie, lie_smul,
      ← add_smul]
    congr 1; dsimp only; split_ifs <;> first | omega | ring

private theorem lie_diagH_downF (j : Fin m) :
    ∀ (d b : ℕ) (h : b + d + 1 < m),
      ⁅diagH S j, downF S b d h⁆ =
        ((if j.val = b + d + 1 then (1 : ℂ) else 0) - if j.val = b then 1 else 0) • downF S b d h
  | 0, b, h => by
    simp only [downF, add_zero, lie_diagH_cheF]
    congr 1; split_ifs <;> first | omega | ring
  | d + 1, b, h => by
    rw [downF]
    rw [leibniz_lie, lie_diagH_cheF, lie_diagH_downF j d b (by omega), smul_lie, lie_smul,
      ← add_smul]
    congr 1; dsimp only; split_ifs <;> first | omega | ring

private theorem lie_upE_cheE_far :
    ∀ (d a : ℕ) (h : a + d + 1 < m) (i : Fin (m - 1)),
      (i.val + 1 < a ∨ a + d + 1 < i.val) → ⁅upE S a d h, cheE S i⁆ = 0
  | 0, a, h, i, hfar => lie_cheE_cheE_far S (by dsimp only; omega)
  | d + 1, a, h, i, hfar => by
    rw [upE, lie_leibniz]
    have h1 := lie_upE_cheE_far d a (by omega) i (by omega)
    have h2 := lie_cheE_cheE_far S (i := ⟨a + d + 1, by omega⟩) (j := i) (by dsimp only; omega)
    rw [h1, h2, zero_lie, lie_zero, add_zero]

private theorem lie_upE_cheE_left :
    ∀ (d a : ℕ) (h : a + d + 2 < m),
      ⁅upE S (a + 1) d (by omega), cheE S ⟨a, by omega⟩⁆ = -upE S a (d + 1) (by omega)
  | 0, a, h => by
    simp only [upE, add_zero]
    rw [lie_swap S (cheE S ⟨a + 1, _⟩)]
  | d + 1, a, h => by
    rw [upE, lie_leibniz]
    have h1 := lie_upE_cheE_left d a (by omega)
    have h2 : ⁅cheE S ⟨a + 1 + d + 1, by omega⟩, cheE S ⟨a, by omega⟩⁆ = 0 :=
      lie_cheE_cheE_far S (by dsimp only; omega)
    have hidx : (⟨a + 1 + d + 1, by omega⟩ : Fin (m - 1)) = ⟨a + (d + 1) + 1, by omega⟩ := by
      ext; dsimp; omega
    rw [h1, h2, lie_zero, add_zero, neg_lie, hidx]; rfl

private theorem lie_upE_cheE_top :
    ∀ (d a : ℕ) (h : a + d + 1 < m),
      ⁅upE S a d h, cheE S ⟨a + d, by omega⟩⁆ = 0
  | 0, a, h => by simp [upE]
  | 1, a, h => by
    simp only [upE, add_zero]
    rw [lie_swap S ⁅cheE S ⟨a, _⟩, cheE S ⟨a + 1, _⟩⁆, lie_swap S (cheE S ⟨a, _⟩),
      lie_neg, neg_neg]
    exact lie_serre_cheE S (Or.inr rfl)
  | d + 2, a, h => by
    rw [upE]
    have hfar : ⁅upE S a d (by omega), cheE S ⟨a + (d + 2), by omega⟩⁆ = 0 :=
      lie_upE_cheE_far S d a (by omega) ⟨a + (d + 2), by omega⟩ (Or.inr (by dsimp only; omega))
    have hmid : (⟨a + (d + 1) + 1, by omega⟩ : Fin (m - 1)) = ⟨a + (d + 2), by omega⟩ := by
      ext; dsimp; omega
    rw [hmid, upE]
    have hstep : ⁅⁅upE S a d (by omega), cheE S ⟨a + d + 1, by omega⟩⁆,
        cheE S ⟨a + (d + 2), by omega⟩⁆ =
        ⁅upE S a d (by omega),
          ⁅cheE S ⟨a + d + 1, by omega⟩, cheE S ⟨a + (d + 2), by omega⟩⁆⁆ := by
      rw [lie_leibniz, hfar, zero_lie, zero_add]
    rw [hstep, lie_leibniz, hfar, zero_lie, zero_add]
    have hserre : ⁅⁅cheE S ⟨a + d + 1, by omega⟩, cheE S ⟨a + (d + 2), by omega⟩⁆,
        cheE S ⟨a + (d + 2), by omega⟩⁆ = 0 := by
      rw [lie_swap S ⁅cheE S ⟨a + d + 1, _⟩, cheE S ⟨a + (d + 2), _⟩⁆,
        lie_swap S (cheE S ⟨a + d + 1, _⟩), lie_neg, neg_neg]
      exact lie_serre_cheE S (Or.inr (by dsimp only; omega))
    rw [hserre, lie_zero]

private theorem lie_upE_cheE_mid :
    ∀ (d a : ℕ) (h : a + d + 1 < m) (i : Fin (m - 1)),
      a ≤ i.val → i.val < a + d → ⁅upE S a d h, cheE S i⁆ = 0
  | 0, _, _, _, h1, h2 => by omega
  | 1, a, h, i, h1, h2 => by
    have hi : i = ⟨a, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]
    simp only [upE, add_zero]
    rw [lie_swap S ⁅cheE S ⟨a, _⟩, cheE S ⟨a + 1, _⟩⁆, neg_eq_zero]
    exact lie_serre_cheE S (Or.inl rfl)
  | d + 2, a, h, i, h1, h2 => by
    by_cases hlt : i.val < a + d + 1
    · rw [upE, lie_leibniz]
      have ha := lie_upE_cheE_mid (d + 1) a (by omega) i h1 hlt
      have hb : ⁅cheE S ⟨a + (d + 1) + 1, by omega⟩, cheE S i⁆ = 0 :=
        lie_cheE_cheE_far S (Or.inr (by dsimp only; omega))
      rw [ha, hb, zero_lie, lie_zero, add_zero]
    · have hi : i = ⟨a + d + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi]
      set A := upE S a d (by omega)
      set B := cheE S ⟨a + d + 1, by omega⟩
      set C := cheE S ⟨a + (d + 1) + 1, by omega⟩
      have hAC : ⁅A, C⁆ = 0 :=
        lie_upE_cheE_far S d a (by omega) ⟨a + (d + 1) + 1, by omega⟩
          (Or.inr (by dsimp only; omega))
      have hABB : ⁅⁅A, B⁆, B⁆ = 0 := by
        have ht := lie_upE_cheE_top S (d + 1) a (by omega)
        rw [upE] at ht
        exact ht
      have hBCB : ⁅B, ⁅C, B⁆⁆ = 0 := by
        rw [lie_swap S C B, lie_neg, neg_eq_zero]
        exact lie_serre_cheE S (Or.inl (by dsimp only; omega))
      have hstep1 : ⁅⁅⁅A, B⁆, C⁆, B⁆ = ⁅⁅A, B⁆, ⁅C, B⁆⁆ := by
        rw [lie_leibniz, hABB, zero_lie, zero_add]
      have hACB : ⁅A, ⁅C, B⁆⁆ = -⁅⁅A, B⁆, C⁆ := by
        rw [leibniz_lie, hAC, zero_lie, zero_add, lie_swap S C ⁅A, B⁆]
      have hjac : ∀ X Y Z : A1 S, ⁅⁅X, Y⁆, Z⁆ = ⁅X, ⁅Y, Z⁆⁆ - ⁅Y, ⁅X, Z⁆⁆ := fun X Y Z ↦ by
        rw [lie_leibniz, lie_swap S ⁅X, Z⁆ Y, add_comm, sub_eq_add_neg]
      have hstep2 : ⁅⁅A, B⁆, ⁅C, B⁆⁆ = -⁅⁅⁅A, B⁆, C⁆, B⁆ := by
        rw [hjac A B ⁅C, B⁆, hBCB, lie_zero, zero_sub, hACB, lie_neg, neg_neg,
          lie_swap S B ⁅⁅A, B⁆, C⁆]
      have hself : ⁅⁅⁅A, B⁆, C⁆, B⁆ = -⁅⁅⁅A, B⁆, C⁆, B⁆ := hstep1.trans hstep2
      have h2 : (2 : ℂ) • ⁅⁅⁅A, B⁆, C⁆, B⁆ = 0 := by
        rw [two_smul]; nth_rw 2 [hself]; exact add_neg_cancel _
      have h0 : ⁅⁅⁅A, B⁆, C⁆, B⁆ = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [upE, upE]
      exact h0

private theorem lie_upE_cheF_far :
    ∀ (d a : ℕ) (h : a + d + 1 < m) (i : Fin (m - 1)),
      (i.val < a ∨ a + d < i.val) → ⁅upE S a d h, cheF S i⁆ = 0
  | 0, a, h, i, hfar =>
    lie_cheE_cheF_ne S (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
  | d + 1, a, h, i, hfar => by
    rw [upE, lie_leibniz]
    have h1 := lie_upE_cheF_far d a (by omega) i (by omega)
    have h2 := lie_cheE_cheF_ne S (i := ⟨a + d + 1, by omega⟩) (j := i)
      (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
    rw [h1, h2, zero_lie, lie_zero, add_zero]

private theorem lie_upE_cheF_right (d a : ℕ) (h : a + (d + 1) + 1 < m) :
    ⁅upE S a (d + 1) h, cheF S ⟨a + d + 1, by omega⟩⁆ = upE S a d (by omega) := by
  rw [upE, lie_leibniz,
    lie_upE_cheF_far S d a (by omega) ⟨a + d + 1, by omega⟩ (Or.inr (by dsimp only; omega)),
    zero_lie, zero_add, lie_cheE_cheF_same, lie_sub,
    lie_swap S (upE S a d _) (diagH S ⟨a + d + 1, _⟩),
    lie_swap S (upE S a d _) (diagH S ⟨a + d + 1 + 1, _⟩),
    lie_diagH_upE, lie_diagH_upE]
  dsimp only
  have h1 : (if a + d + 1 = a then (1 : ℂ) else 0) -
      (if a + d + 1 = a + d + 1 then 1 else 0) = -1 := by split_ifs <;> first | omega | ring
  have h2 : (if a + d + 1 + 1 = a then (1 : ℂ) else 0) -
      (if a + d + 1 + 1 = a + d + 1 then 1 else 0) = 0 := by split_ifs <;> first | omega | ring
  rw [h1, h2]; simp

private theorem lie_upE_cheF_left :
    ∀ (d a : ℕ) (h : a + (d + 1) + 1 < m),
      ⁅upE S a (d + 1) h, cheF S ⟨a, by omega⟩⁆ = -upE S (a + 1) d (by omega)
  | 0, a, h => by
    simp only [upE, add_zero]
    rw [lie_leibniz, lie_cheE_cheF_same,
      lie_cheE_cheF_ne S (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega),
      lie_zero, add_zero, sub_lie, lie_diagH_cheE, lie_diagH_cheE]
    dsimp only
    have h1 : (if a = a + 1 then (1 : ℂ) else if a = a + 1 + 1 then -1 else 0) = 0 := by
      split_ifs <;> first | omega | rfl
    have h2 : (if a + 1 = a + 1 then (1 : ℂ) else if a + 1 = a + 1 + 1 then -1 else 0) = 1 := by
      split_ifs <;> first | omega | rfl
    rw [h1, h2]; simp
  | d + 1, a, h => by
    rw [upE, lie_leibniz, lie_upE_cheF_left d a (by omega),
      lie_cheE_cheF_ne S (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega),
      lie_zero, add_zero, neg_lie]
    have hidx : (⟨a + (d + 1) + 1, by omega⟩ : Fin (m - 1)) = ⟨a + 1 + d + 1, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx]; rfl

private theorem lie_upE_cheF_mid :
    ∀ (d a : ℕ) (h : a + d + 1 < m) (i : Fin (m - 1)),
      a < i.val → i.val < a + d → ⁅upE S a d h, cheF S i⁆ = 0
  | 0, _, _, _, h1, h2 => by omega
  | 1, _, _, _, h1, h2 => by omega
  | d + 2, a, h, i, h1, h2 => by
    rw [upE, lie_leibniz,
      lie_cheE_cheF_ne S (i := ⟨a + (d + 1) + 1, by omega⟩) (j := i)
        (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega),
      lie_zero, add_zero]
    by_cases hlt : i.val < a + d + 1
    · rw [lie_upE_cheF_mid (d + 1) a (by omega) i h1 hlt, zero_lie]
    · have hi : i = ⟨a + d + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, lie_upE_cheF_right S d a (by omega)]
      exact lie_upE_cheE_far S d a (by omega) ⟨a + (d + 1) + 1, by omega⟩
        (Or.inr (by dsimp only; omega))

private theorem lie_downF_cheF_far :
    ∀ (d b : ℕ) (h : b + d + 1 < m) (i : Fin (m - 1)),
      (i.val + 1 < b ∨ b + d + 1 < i.val) → ⁅downF S b d h, cheF S i⁆ = 0
  | 0, b, h, i, hfar => lie_cheF_cheF_far S (by dsimp only; omega)
  | d + 1, b, h, i, hfar => by
    rw [downF, lie_leibniz]
    have h1 := lie_cheF_cheF_far S (i := ⟨b + d + 1, by omega⟩) (j := i) (by dsimp only; omega)
    have h2 := lie_downF_cheF_far d b (by omega) i (by omega)
    rw [h1, h2, zero_lie, lie_zero, add_zero]

private theorem lie_downF_cheF_left :
    ∀ (d b : ℕ) (h : b + d + 2 < m),
      ⁅downF S (b + 1) d (by omega), cheF S ⟨b, by omega⟩⁆ = downF S b (d + 1) (by omega)
  | 0, b, h => by simp only [downF, add_zero]
  | d + 1, b, h => by
    rw [downF, lie_leibniz]
    have h1 : ⁅cheF S ⟨b + 1 + d + 1, by omega⟩, cheF S ⟨b, by omega⟩⁆ = 0 :=
      lie_cheF_cheF_far S (by dsimp only; omega)
    have h2 := lie_downF_cheF_left d b (by omega)
    have hidx : (⟨b + 1 + d + 1, by omega⟩ : Fin (m - 1)) = ⟨b + (d + 1) + 1, by omega⟩ := by
      ext; dsimp; omega
    rw [h1, h2, zero_lie, zero_add, hidx]; rfl

private theorem lie_downF_cheF_top :
    ∀ (d b : ℕ) (h : b + d + 1 < m),
      ⁅downF S b d h, cheF S ⟨b + d, by omega⟩⁆ = 0
  | 0, b, h => by simp [downF]
  | 1, b, h => by
    simp only [downF, add_zero]
    rw [lie_swap S ⁅cheF S ⟨b + 1, _⟩, cheF S ⟨b, _⟩⁆, neg_eq_zero]
    exact lie_serre_cheF S (Or.inr rfl)
  | d + 2, b, h => by
    rw [downF]
    have hfar : ⁅downF S b d (by omega), cheF S ⟨b + (d + 2), by omega⟩⁆ = 0 :=
      lie_downF_cheF_far S d b (by omega) ⟨b + (d + 2), by omega⟩ (Or.inr (by dsimp only; omega))
    have hmid : (⟨b + (d + 1) + 1, by omega⟩ : Fin (m - 1)) = ⟨b + (d + 2), by omega⟩ := by
      ext; dsimp; omega
    rw [hmid, downF]
    have hstep : ⁅cheF S ⟨b + (d + 2), by omega⟩,
        ⁅cheF S ⟨b + d + 1, by omega⟩, downF S b d (by omega)⁆⁆ =
        ⁅⁅cheF S ⟨b + (d + 2), by omega⟩, cheF S ⟨b + d + 1, by omega⟩⁆,
          downF S b d (by omega)⁆ := by
      rw [leibniz_lie, lie_swap S (cheF S ⟨b + (d + 2), _⟩) (downF S b d _), hfar, neg_zero,
        lie_zero, add_zero]
    rw [hstep, lie_leibniz, hfar, lie_zero, add_zero]
    have hserre : ⁅⁅cheF S ⟨b + (d + 2), by omega⟩, cheF S ⟨b + d + 1, by omega⟩⁆,
        cheF S ⟨b + (d + 2), by omega⟩⁆ = 0 := by
      rw [lie_swap S ⁅cheF S ⟨b + (d + 2), _⟩, cheF S ⟨b + d + 1, _⟩⁆, neg_eq_zero]
      exact lie_serre_cheF S (Or.inr (by dsimp only; omega))
    rw [hserre, zero_lie]

private theorem lie_downF_cheF_mid :
    ∀ (d b : ℕ) (h : b + d + 1 < m) (i : Fin (m - 1)),
      b ≤ i.val → i.val < b + d → ⁅downF S b d h, cheF S i⁆ = 0
  | 0, _, _, _, h1, h2 => by omega
  | 1, b, h, i, h1, h2 => by
    have hi : i = ⟨b, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]
    simp only [downF, add_zero]
    rw [lie_swap S ⁅cheF S ⟨b + 1, _⟩, cheF S ⟨b, _⟩⁆, lie_swap S (cheF S ⟨b + 1, _⟩),
      lie_neg, neg_neg]
    exact lie_serre_cheF S (Or.inl rfl)
  | d + 2, b, h, i, h1, h2 => by
    by_cases hlt : i.val < b + d + 1
    · rw [downF, lie_leibniz]
      have ha : ⁅cheF S ⟨b + (d + 1) + 1, by omega⟩, cheF S i⁆ = 0 :=
        lie_cheF_cheF_far S (Or.inr (by dsimp only; omega))
      have hb := lie_downF_cheF_mid (d + 1) b (by omega) i h1 hlt
      rw [ha, hb, zero_lie, lie_zero, add_zero]
    · have hi : i = ⟨b + d + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi]
      set A := downF S b d (by omega)
      set B := cheF S ⟨b + d + 1, by omega⟩
      set C := cheF S ⟨b + (d + 1) + 1, by omega⟩
      have hAC : ⁅A, C⁆ = 0 :=
        lie_downF_cheF_far S d b (by omega) ⟨b + (d + 1) + 1, by omega⟩
          (Or.inr (by dsimp only; omega))
      have hBAB : ⁅⁅B, A⁆, B⁆ = 0 := by
        have ht := lie_downF_cheF_top S (d + 1) b (by omega)
        rw [downF] at ht
        exact ht
      have hBCB : ⁅B, ⁅C, B⁆⁆ = 0 := by
        rw [lie_swap S C B, lie_neg, neg_eq_zero]
        exact lie_serre_cheF S (Or.inl (by dsimp only; omega))
      have hstep1 : ⁅⁅C, ⁅B, A⁆⁆, B⁆ = ⁅⁅C, B⁆, ⁅B, A⁆⁆ := by
        rw [lie_leibniz, hBAB, lie_zero, add_zero]
      have hCBA : ⁅⁅C, B⁆, A⁆ = ⁅C, ⁅B, A⁆⁆ := by
        rw [lie_leibniz, lie_swap S C A, hAC, neg_zero, zero_lie, zero_add]
      have hstep2 : ⁅⁅C, B⁆, ⁅B, A⁆⁆ = -⁅⁅C, ⁅B, A⁆⁆, B⁆ := by
        rw [leibniz_lie, lie_swap S ⁅C, B⁆ B, hBCB, neg_zero, zero_lie, zero_add,
          hCBA, lie_swap S B ⁅C, ⁅B, A⁆⁆]
      have hself : ⁅⁅C, ⁅B, A⁆⁆, B⁆ = -⁅⁅C, ⁅B, A⁆⁆, B⁆ := hstep1.trans hstep2
      have h2 : (2 : ℂ) • ⁅⁅C, ⁅B, A⁆⁆, B⁆ = 0 := by
        rw [two_smul]; nth_rw 2 [hself]; exact add_neg_cancel _
      have h0 : ⁅⁅C, ⁅B, A⁆⁆, B⁆ = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [downF, downF]
      exact h0

private theorem lie_downF_cheE_far :
    ∀ (d b : ℕ) (h : b + d + 1 < m) (i : Fin (m - 1)),
      (i.val < b ∨ b + d < i.val) → ⁅downF S b d h, cheE S i⁆ = 0
  | 0, b, h, i, hfar => by
    rw [downF, lie_swap S (cheF S _),
      lie_cheE_cheF_ne S (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega),
      neg_zero]
  | d + 1, b, h, i, hfar => by
    rw [downF, lie_leibniz]
    have h1 : ⁅cheF S ⟨b + d + 1, by omega⟩, cheE S i⁆ = 0 := by
      rw [lie_swap S (cheF S _),
        lie_cheE_cheF_ne S (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega),
        neg_zero]
    have h2 := lie_downF_cheE_far d b (by omega) i (by omega)
    rw [h1, h2, zero_lie, lie_zero, add_zero]

private theorem lie_downF_cheE_right (d b : ℕ) (h : b + (d + 1) + 1 < m) :
    ⁅downF S b (d + 1) h, cheE S ⟨b + d + 1, by omega⟩⁆ = -downF S b d (by omega) := by
  rw [downF, lie_leibniz,
    lie_downF_cheE_far S d b (by omega) ⟨b + d + 1, by omega⟩ (Or.inr (by dsimp only; omega)),
    lie_zero, add_zero, lie_swap S (cheF S _), lie_cheE_cheF_same, neg_lie, sub_lie,
    lie_diagH_downF, lie_diagH_downF]
  dsimp only
  have h1 : (if b + d + 1 = b + d + 1 then (1 : ℂ) else 0) -
      (if b + d + 1 = b then 1 else 0) = 1 := by split_ifs <;> first | omega | ring
  have h2 : (if b + d + 1 + 1 = b + d + 1 then (1 : ℂ) else 0) -
      (if b + d + 1 + 1 = b then 1 else 0) = 0 := by split_ifs <;> first | omega | ring
  rw [h1, h2]; simp

private theorem lie_downF_cheE_left :
    ∀ (d b : ℕ) (h : b + (d + 1) + 1 < m),
      ⁅downF S b (d + 1) h, cheE S ⟨b, by omega⟩⁆ = downF S (b + 1) d (by omega)
  | 0, b, h => by
    simp only [downF, add_zero]
    rw [lie_leibniz]
    have h1 : ⁅cheF S ⟨b + 1, by omega⟩, cheE S ⟨b, by omega⟩⁆ = 0 := by
      rw [lie_swap S (cheF S _),
        lie_cheE_cheF_ne S (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega),
        neg_zero]
    rw [h1, zero_lie, zero_add, lie_swap S (cheF S ⟨b, _⟩) (cheE S ⟨b, _⟩),
      lie_cheE_cheF_same, lie_neg, lie_sub,
      lie_swap S (cheF S ⟨b + 1, _⟩) (diagH S ⟨b, _⟩),
      lie_swap S (cheF S ⟨b + 1, _⟩) (diagH S ⟨b + 1, _⟩),
      lie_diagH_cheF, lie_diagH_cheF]
    dsimp only
    have ha : (if b = b + 1 then (-1 : ℂ) else if b = b + 1 + 1 then 1 else 0) = 0 := by
      split_ifs <;> first | omega | rfl
    have hb : (if b + 1 = b + 1 then (-1 : ℂ) else if b + 1 = b + 1 + 1 then 1 else 0) = -1 := by
      split_ifs <;> first | omega | rfl
    rw [ha, hb]; simp
  | d + 1, b, h => by
    rw [downF, lie_leibniz]
    have h1 : ⁅cheF S ⟨b + (d + 1) + 1, by omega⟩, cheE S ⟨b, by omega⟩⁆ = 0 := by
      rw [lie_swap S (cheF S _),
        lie_cheE_cheF_ne S (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega),
        neg_zero]
    rw [h1, zero_lie, zero_add, lie_downF_cheE_left d b (by omega)]
    have hidx : (⟨b + (d + 1) + 1, by omega⟩ : Fin (m - 1)) = ⟨b + 1 + d + 1, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx]; rfl

private theorem lie_downF_cheE_mid :
    ∀ (d b : ℕ) (h : b + d + 1 < m) (i : Fin (m - 1)),
      b < i.val → i.val < b + d → ⁅downF S b d h, cheE S i⁆ = 0
  | 0, _, _, _, h1, h2 => by omega
  | 1, _, _, _, h1, h2 => by omega
  | d + 2, b, h, i, h1, h2 => by
    rw [downF, lie_leibniz]
    have ha : ⁅cheF S ⟨b + (d + 1) + 1, by omega⟩, cheE S i⁆ = 0 := by
      rw [lie_swap S (cheF S _),
        lie_cheE_cheF_ne S (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega),
        neg_zero]
    rw [ha, zero_lie, zero_add]
    by_cases hlt : i.val < b + d + 1
    · rw [lie_downF_cheE_mid (d + 1) b (by omega) i h1 hlt, lie_zero]
    · have hi : i = ⟨b + d + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, lie_downF_cheE_right S d b (by omega), lie_neg, lie_swap S (cheF S _) (downF S b d _),
        lie_downF_cheF_far S d b (by omega) ⟨b + (d + 1) + 1, by omega⟩
          (Or.inr (by dsimp only; omega)),
        neg_zero, neg_zero]

/-- Image of the matrix unit $E_{a, b} \in \mathfrak{gl}_m(\mathbb{C})$ in `DotAlgRing ℂ 1 S`. -/
private def matE (a b : Fin m) : A1 S :=
  if h1 : a.val < b.val then upE S a.val (b.val - a.val - 1) (by omega)
  else if h2 : b.val < a.val then downF S b.val (a.val - b.val - 1) (by omega)
  else diagH S a

private theorem matE_diag (a : Fin m) : matE S a a = diagH S a := by
  simp [matE]

private theorem matE_succ (i : Fin (m - 1)) :
    matE S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ = cheE S i := by
  have h1 : i.val < i.val + 1 := by omega
  simp only [matE, h1, ↓reduceDIte]
  have hsub : i.val + 1 - i.val - 1 = 0 := by omega
  have hup : ∀ (d : ℕ) (hd : d = 0) (hm : i.val + d + 1 < m), upE S i.val d hm = cheE S i := by
    intro d hd hm; subst hd; rfl
  exact hup _ hsub _

private theorem matE_pred (i : Fin (m - 1)) :
    matE S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ = cheF S i := by
  have h1 : ¬ (i.val + 1 < i.val) := by omega
  have h2 : i.val < i.val + 1 := by omega
  simp only [matE, h1, h2, ↓reduceDIte]
  have hsub : i.val + 1 - i.val - 1 = 0 := by omega
  have hdn : ∀ (d : ℕ) (hd : d = 0) (hm : i.val + d + 1 < m), downF S i.val d hm = cheF S i := by
    intro d hd hm; subst hd; rfl
  exact hdn _ hsub _

private theorem matE_up_eq (a d : ℕ) (h : a + d + 1 < m) :
    matE S ⟨a, by omega⟩ ⟨a + d + 1, h⟩ = upE S a d h := by
  have h1 : a < a + d + 1 := by omega
  simp only [matE, h1, ↓reduceDIte]
  have hsub : a + d + 1 - a - 1 = d := by omega
  congr 1

private theorem matE_down_eq (b d : ℕ) (h : b + d + 1 < m) :
    matE S ⟨b + d + 1, h⟩ ⟨b, by omega⟩ = downF S b d h := by
  have h1 : ¬ (b + d + 1 < b) := by omega
  have h2 : b < b + d + 1 := by omega
  simp only [matE, h1, h2, ↓reduceDIte]
  have hsub : b + d + 1 - b - 1 = d := by omega
  congr 1

private theorem matE_of_lt {a b : Fin m} (h : a.val < b.val) :
    matE S a b = upE S a.val (b.val - a.val - 1) (by omega) := by
  simp [matE, h]

private theorem matE_of_gt {a b : Fin m} (h : b.val < a.val) :
    matE S a b = downF S b.val (a.val - b.val - 1) (by omega) := by
  have h1 : ¬ (a.val < b.val) := by omega
  simp [matE, h1, h]

private theorem lie_matE_diagH (a b c : Fin m) :
    ⁅matE S a b, diagH S c⁆ =
      (if b = c then matE S a c else 0) - (if c = a then matE S c b else 0) := by
  rw [lie_swap S (matE S a b) (diagH S c)]
  by_cases h1 : a.val < b.val
  · set d := b.val - a.val - 1
    have hme : matE S a b = upE S a.val d (by omega) := matE_of_lt S h1
    rw [hme, lie_diagH_upE]
    by_cases hbc : b = c
    · subst hbc
      have hne : b ≠ a := fun h ↦ by omega
      rw [ite_eq_left rfl, ite_eq_right hne, sub_zero]
      have hba : ¬ (b.val = a.val) := by omega
      have hbd : b.val = a.val + d + 1 := by omega
      rw [ite_eq_right hba, ite_eq_left hbd, zero_sub, neg_smul, one_smul, neg_neg, hme]
    · by_cases hca : c = a
      · subst hca
        rw [ite_eq_right hbc, ite_eq_left rfl, zero_sub]
        have hne : ¬ (c.val = c.val + d + 1) := by omega
        rw [ite_eq_left rfl, ite_eq_right hne, sub_zero, one_smul, hme]
      · rw [ite_eq_right hbc, ite_eq_right hca, sub_self]
        have hca' : c.val ≠ a.val := fun h ↦ hca (Fin.ext h)
        have hcb' : c.val ≠ a.val + d + 1 := fun h ↦ hbc (Fin.ext (by omega))
        rw [ite_eq_right hca', ite_eq_right hcb', sub_self, zero_smul, neg_zero]
  · by_cases h2 : b.val < a.val
    · set d := a.val - b.val - 1
      have hme : matE S a b = downF S b.val d (by omega) := matE_of_gt S h2
      rw [hme, lie_diagH_downF]
      by_cases hbc : b = c
      · subst hbc
        have hne : b ≠ a := fun h ↦ by omega
        rw [ite_eq_left rfl, ite_eq_right hne, sub_zero]
        have hcb : ¬ (b.val = b.val + d + 1) := by omega
        rw [ite_eq_right hcb, ite_eq_left rfl, zero_sub, neg_smul, one_smul, neg_neg, hme]
      · by_cases hca : c = a
        · subst hca
          rw [ite_eq_right hbc, ite_eq_left rfl, zero_sub]
          have hcd : c.val = b.val + d + 1 := by omega
          have hne : ¬ (c.val = b.val) := by omega
          rw [ite_eq_left hcd, ite_eq_right hne, sub_zero, one_smul, hme]
        · rw [ite_eq_right hbc, ite_eq_right hca, sub_self]
          have hcb' : c.val ≠ b.val := fun h ↦ hbc (Fin.ext h.symm)
          have hca' : c.val ≠ b.val + d + 1 := fun h ↦ hca (Fin.ext (by omega))
          rw [ite_eq_right hca', ite_eq_right hcb', sub_self, zero_smul, neg_zero]
    · have hab : a = b := Fin.ext (by omega)
      subst hab
      rw [matE_diag, lie_diagH_diagH, neg_zero]
      by_cases h : a = c
      · subst h; simp
      · have h' : c ≠ a := Ne.symm h; rw [ite_eq_right h, ite_eq_right h', sub_self]

private theorem lie_matE_cheE (a b : Fin m) (i : Fin (m - 1)) :
    ⁅matE S a b, cheE S i⁆ =
      (if b.val = i.val then matE S a ⟨i.val + 1, by omega⟩ else 0) -
        (if i.val + 1 = a.val then matE S ⟨i.val, by omega⟩ b else 0) := by
  by_cases h1 : a.val < b.val
  · set d := b.val - a.val - 1
    have hme : matE S a b = upE S a.val d (by omega) := matE_of_lt S h1
    rw [hme]
    by_cases hbi : b.val = i.val
    · have hne : ¬ (i.val + 1 = a.val) := by omega
      rw [ite_eq_left hbi, ite_eq_right hne, sub_zero]
      have htgt : matE S a ⟨i.val + 1, by omega⟩ = upE S a.val (d + 1) (by omega) := by
        rw [matE_of_lt S (by dsimp; omega)]; congr 1; dsimp; omega
      rw [htgt, upE]
      congr 2; exact Fin.ext (by dsimp [d]; omega)
    · by_cases hai : i.val + 1 = a.val
      · rw [ite_eq_right hbi, ite_eq_left hai, zero_sub]
        have htgt : matE S ⟨i.val, by omega⟩ b = upE S i.val (d + 1) (by omega) := by
          rw [matE_of_lt S (by dsimp; omega)]; congr 1; dsimp; omega
        rw [htgt]
        convert lie_upE_cheE_left S d i.val (by omega) using 2
        congr 1; omega
      · rw [ite_eq_right hbi, ite_eq_right hai, sub_self]
        by_cases hfar : i.val + 1 < a.val ∨ a.val + d + 1 < i.val
        · exact lie_upE_cheE_far S d a.val (by omega) i hfar
        · by_cases htop : i.val = a.val + d
          · convert lie_upE_cheE_top S d a.val (by omega) using 2
            congr 1; exact Fin.ext (by dsimp; omega)
          · exact lie_upE_cheE_mid S d a.val (by omega) i (by omega) (by omega)
  · by_cases h2 : b.val < a.val
    · set d := a.val - b.val - 1
      have hme : matE S a b = downF S b.val d (by omega) := matE_of_gt S h2
      rw [hme]
      by_cases hbi : b.val = i.val
      · by_cases hd0 : d = 0
        · have hai : i.val + 1 = a.val := by omega
          rw [ite_eq_left hbi, ite_eq_left hai]
          have h1' : matE S a ⟨i.val + 1, by omega⟩ = diagH S ⟨i.val + 1, by omega⟩ := by
            convert matE_diag S ⟨i.val + 1, by omega⟩ using 1
            congr 1; exact Fin.ext (by dsimp; omega)
          have h2' : matE S ⟨i.val, by omega⟩ b = diagH S ⟨i.val, by omega⟩ := by
            convert matE_diag S ⟨i.val, by omega⟩ using 1
            congr 1; exact Fin.ext (by dsimp; omega)
          have hdn0 : downF S b.val d (by omega) = cheF S i := by
            have h0 : downF S b.val d (by omega) = downF S b.val 0 (by omega) := by congr 1
            rw [h0, downF]; congr 1; exact Fin.ext (by dsimp; omega)
          rw [h1', h2', hdn0, lie_swap S (cheF S i), lie_cheE_cheF_same, neg_sub]
        · obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd0
          have hai : ¬ (i.val + 1 = a.val) := by omega
          rw [ite_eq_left hbi, ite_eq_right hai, sub_zero]
          have htgt : matE S a ⟨i.val + 1, by omega⟩ = downF S (b.val + 1) d' (by omega) := by
            rw [matE_of_gt S (by dsimp; omega)]; dsimp only; congr 1 <;> omega
          rw [htgt]
          convert lie_downF_cheE_left S d' b.val (by omega) using 2
          · congr 1
          · congr 1; exact Fin.ext (by dsimp; omega)
      · by_cases hai : i.val + 1 = a.val
        · rw [ite_eq_right hbi, ite_eq_left hai, zero_sub]
          have hd0 : d ≠ 0 := by omega
          obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd0
          have htgt : matE S ⟨i.val, by omega⟩ b = downF S b.val d' (by omega) := by
            rw [matE_of_gt S (by dsimp; omega)]; dsimp only; congr 1; omega
          rw [htgt]
          convert lie_downF_cheE_right S d' b.val (by omega) using 2
          · congr 1
          · congr 1; exact Fin.ext (by dsimp; omega)
        · rw [ite_eq_right hbi, ite_eq_right hai, sub_self]
          by_cases hfar : i.val < b.val ∨ b.val + d < i.val
          · exact lie_downF_cheE_far S d b.val (by omega) i hfar
          · exact lie_downF_cheE_mid S d b.val (by omega) i (by omega) (by omega)
    · have hab : a = b := Fin.ext (by omega)
      subst hab
      rw [matE_diag, lie_diagH_cheE]
      by_cases h1' : a.val = i.val
      · have h2' : ¬ (i.val + 1 = a.val) := by omega
        rw [ite_eq_left h1', ite_eq_left h1', ite_eq_right h2', one_smul, sub_zero]
        convert (matE_succ S i).symm using 1
        congr 1; exact Fin.ext (by dsimp; omega)
      · by_cases h2' : a.val = i.val + 1
        · have h2'' : i.val + 1 = a.val := h2'.symm
          rw [ite_eq_right h1', ite_eq_left h2', ite_eq_right h1', ite_eq_left h2'',
            neg_smul, one_smul, zero_sub]
          congr 1
          convert (matE_succ S i).symm using 1
          congr 1; exact Fin.ext (by dsimp; omega)
        · have h2'' : ¬ (i.val + 1 = a.val) := fun h ↦ h2' h.symm
          rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h1', ite_eq_right h2'',
            zero_smul, sub_self]

private theorem lie_matE_cheF (a b : Fin m) (i : Fin (m - 1)) :
    ⁅matE S a b, cheF S i⁆ =
      (if b.val = i.val + 1 then matE S a ⟨i.val, by omega⟩ else 0) -
        (if i.val = a.val then matE S ⟨i.val + 1, by omega⟩ b else 0) := by
  by_cases h1 : a.val < b.val
  · set d := b.val - a.val - 1
    have hme : matE S a b = upE S a.val d (by omega) := matE_of_lt S h1
    rw [hme]
    by_cases hbi : b.val = i.val + 1
    · by_cases hd0 : d = 0
      · have hai : i.val = a.val := by omega
        rw [ite_eq_left hbi, ite_eq_left hai]
        have h1' : matE S a ⟨i.val, by omega⟩ = diagH S ⟨i.val, by omega⟩ := by
          convert matE_diag S ⟨i.val, by omega⟩ using 1; congr 1; exact Fin.ext (by dsimp; omega)
        have h2' : matE S ⟨i.val + 1, by omega⟩ b = diagH S ⟨i.val + 1, by omega⟩ := by
          convert matE_diag S ⟨i.val + 1, by omega⟩ using 1
          congr 1; exact Fin.ext (by dsimp; omega)
        have hup0 : upE S a.val d (by omega) = cheE S i := by
          have h0 : upE S a.val d (by omega) = upE S a.val 0 (by omega) := by congr 1
          rw [h0, upE]; congr 1; exact Fin.ext (by dsimp; omega)
        rw [h1', h2', hup0, lie_cheE_cheF_same]
      · obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd0
        have hai : ¬ (i.val = a.val) := by omega
        rw [ite_eq_left hbi, ite_eq_right hai, sub_zero]
        have htgt : matE S a ⟨i.val, by omega⟩ = upE S a.val d' (by omega) := by
          rw [matE_of_lt S (by dsimp; omega)]; dsimp only; congr 1; omega
        rw [htgt]
        convert lie_upE_cheF_right S d' a.val (by omega) using 2
        · congr 1
        · congr 1; exact Fin.ext (by dsimp; omega)
    · by_cases hai : i.val = a.val
      · rw [ite_eq_right hbi, ite_eq_left hai, zero_sub]
        have hd0 : d ≠ 0 := by omega
        obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd0
        have htgt : matE S ⟨i.val + 1, by omega⟩ b = upE S (a.val + 1) d' (by omega) := by
          rw [matE_of_lt S (by dsimp; omega)]; dsimp only; congr 1 <;> omega
        rw [htgt]
        convert lie_upE_cheF_left S d' a.val (by omega) using 2
        · congr 1
        · congr 1; exact Fin.ext (by dsimp; omega)
      · rw [ite_eq_right hbi, ite_eq_right hai, sub_self]
        by_cases hfar : i.val < a.val ∨ a.val + d < i.val
        · exact lie_upE_cheF_far S d a.val (by omega) i hfar
        · exact lie_upE_cheF_mid S d a.val (by omega) i (by omega) (by omega)
  · by_cases h2 : b.val < a.val
    · set d := a.val - b.val - 1
      have hme : matE S a b = downF S b.val d (by omega) := matE_of_gt S h2
      rw [hme]
      by_cases hbi : b.val = i.val + 1
      · have hai : ¬ (i.val = a.val) := by omega
        rw [ite_eq_left hbi, ite_eq_right hai, sub_zero]
        have htgt : matE S a ⟨i.val, by omega⟩ = downF S i.val (d + 1) (by omega) := by
          rw [matE_of_gt S (by dsimp; omega)]; dsimp only; congr 1; omega
        rw [htgt]
        convert lie_downF_cheF_left S d i.val (by omega) using 2
        congr 1
      · by_cases hai : i.val = a.val
        · rw [ite_eq_right hbi, ite_eq_left hai, zero_sub]
          have htgt : matE S ⟨i.val + 1, by omega⟩ b = downF S b.val (d + 1) (by omega) := by
            rw [matE_of_gt S (by dsimp; omega)]; dsimp only; congr 1; omega
          rw [htgt, downF, lie_swap S (downF S b.val d _)]
          congr 3; exact Fin.ext (by dsimp [d]; omega)
        · rw [ite_eq_right hbi, ite_eq_right hai, sub_self]
          by_cases hfar : i.val + 1 < b.val ∨ b.val + d + 1 < i.val
          · exact lie_downF_cheF_far S d b.val (by omega) i hfar
          · by_cases htop : i.val = b.val + d
            · convert lie_downF_cheF_top S d b.val (by omega) using 2
              congr 1; exact Fin.ext (by dsimp; omega)
            · exact lie_downF_cheF_mid S d b.val (by omega) i (by omega) (by omega)
    · have hab : a = b := Fin.ext (by omega)
      subst hab
      rw [matE_diag, lie_diagH_cheF]
      by_cases h1' : a.val = i.val + 1
      · have h2' : ¬ (i.val = a.val) := by omega
        have h3' : ¬ (a.val = i.val) := by omega
        rw [ite_eq_right h3', ite_eq_left h1', ite_eq_left h1', ite_eq_right h2',
          one_smul, sub_zero]
        convert (matE_pred S i).symm using 1
        congr 1; exact Fin.ext (by dsimp; omega)
      · by_cases h2' : a.val = i.val
        · have h2'' : i.val = a.val := h2'.symm
          rw [ite_eq_left h2', ite_eq_right h1', ite_eq_left h2'', neg_smul, one_smul, zero_sub]
          congr 1
          convert (matE_pred S i).symm using 1
          congr 1; exact Fin.ext (by dsimp; omega)
        · have h2'' : ¬ (i.val = a.val) := fun h ↦ h2' h.symm
          rw [ite_eq_right h2', ite_eq_right h1', ite_eq_right h1', ite_eq_right h2'',
            zero_smul, sub_self]

private theorem lie_matE_upE (a b : Fin m) :
    ∀ (d c : ℕ) (h : c + d + 1 < m),
      ⁅matE S a b, upE S c d h⁆ =
        (if b.val = c then matE S a ⟨c + d + 1, h⟩ else 0) -
          (if c + d + 1 = a.val then matE S ⟨c, by omega⟩ b else 0)
  | 0, c, h => by
    simpa only [upE, add_zero] using lie_matE_cheE S a b ⟨c, by omega⟩
  | d + 1, c, h => by
    rw [upE, leibniz_lie, lie_matE_upE a b d c (by omega), lie_matE_cheE, sub_lie, lie_sub]
    set idx1 : Fin m := ⟨c + d + 1, by omega⟩
    set idx2 : Fin m := ⟨c + (d + 1) + 1, h⟩
    have hidx2 : (⟨c + d + 1 + 1, by omega⟩ : Fin m) = idx2 := Fin.ext (by dsimp [idx2]; omega)
    have hcond_top : (c + d + 1 + 1 = a.val) ↔ (c + (d + 1) + 1 = a.val) := by omega
    have hleft :
        ⁅if b.val = c then matE S a idx1 else 0, cheE S ⟨c + d + 1, by omega⟩⁆ =
          if b.val = c then
            matE S a idx2 - (if c + (d + 1) + 1 = a.val then matE S idx1 idx1 else 0)
          else 0 := by
      by_cases hbc : b.val = c
      · rw [ite_eq_left hbc, ite_eq_left hbc, lie_matE_cheE]
        dsimp only [idx1]; rw [ite_eq_left rfl, hidx2]; simp only [hcond_top]
      · rw [ite_eq_right hbc, ite_eq_right hbc, zero_lie]
    have hmid1 :
        ⁅if c + d + 1 = a.val then matE S ⟨c, by omega⟩ b else 0, cheE S ⟨c + d + 1, by omega⟩⁆ =
          if c + d + 1 = a.val then
            (if b.val = c + d + 1 then matE S ⟨c, by omega⟩ idx2 else 0)
          else 0 := by
      by_cases ha : c + d + 1 = a.val
      · rw [ite_eq_left ha, ite_eq_left ha, lie_matE_cheE]
        dsimp only; rw [hidx2]
        have hne : ¬ (c + d + 1 + 1 = c) := by omega
        rw [ite_eq_right hne, sub_zero]
      · rw [ite_eq_right ha, ite_eq_right ha, zero_lie]
    have hmid2 :
        ⁅upE S c d (by omega), if b.val = c + d + 1 then matE S a idx2 else 0⁆ =
          if b.val = c + d + 1 then
            (if c + d + 1 = a.val then matE S ⟨c, by omega⟩ idx2 else 0)
          else 0 := by
      by_cases hb : b.val = c + d + 1
      · rw [ite_eq_left hb, ite_eq_left hb, lie_swap S (upE S c d _) (matE S a idx2),
          lie_matE_upE a idx2 d c (by omega), neg_sub]
        dsimp only [idx2]
        have hne : ¬ (c + (d + 1) + 1 = c) := by omega
        rw [ite_eq_right hne, sub_zero]
      · rw [ite_eq_right hb, ite_eq_right hb, lie_zero]
    have hright :
        ⁅upE S c d (by omega), if c + (d + 1) + 1 = a.val then matE S idx1 b else 0⁆ =
          if c + (d + 1) + 1 = a.val then
            matE S ⟨c, by omega⟩ b - (if b.val = c then matE S idx1 idx1 else 0)
          else 0 := by
      by_cases ha : c + (d + 1) + 1 = a.val
      · rw [ite_eq_left ha, ite_eq_left ha, lie_swap S (upE S c d _) (matE S idx1 b),
          lie_matE_upE idx1 b d c (by omega), neg_sub]
        dsimp only [idx1]; rw [ite_eq_left rfl]
      · rw [ite_eq_right ha, ite_eq_right ha, lie_zero]
    simp only [hidx2, hcond_top]
    rw [hleft, hmid1, hmid2, hright]
    split_ifs <;> first | omega | abel

private theorem lie_matE_downF (a b : Fin m) :
    ∀ (d c : ℕ) (h : c + d + 1 < m),
      ⁅matE S a b, downF S c d h⁆ =
        (if b.val = c + d + 1 then matE S a ⟨c, by omega⟩ else 0) -
          (if c = a.val then matE S ⟨c + d + 1, h⟩ b else 0)
  | 0, c, h => by
    simpa only [downF, add_zero] using lie_matE_cheF S a b ⟨c, by omega⟩
  | d + 1, c, h => by
    rw [downF, leibniz_lie, lie_matE_cheF, lie_matE_downF a b d c (by omega), sub_lie, lie_sub]
    set idx1 : Fin m := ⟨c + d + 1, by omega⟩
    set idx2 : Fin m := ⟨c + (d + 1) + 1, h⟩
    have hidx2 : (⟨c + d + 1 + 1, by omega⟩ : Fin m) = idx2 := Fin.ext (by dsimp [idx2]; omega)
    have hcond_b : (b.val = c + d + 1 + 1) ↔ (b.val = c + (d + 1) + 1) := by omega
    have h1 :
        ⁅if b.val = c + (d + 1) + 1 then matE S a idx1 else 0, downF S c d (by omega)⁆ =
          if b.val = c + (d + 1) + 1 then
            matE S a ⟨c, by omega⟩ - (if c = a.val then matE S idx1 idx1 else 0)
          else 0 := by
      by_cases hb : b.val = c + (d + 1) + 1
      · rw [ite_eq_left hb, ite_eq_left hb, lie_matE_downF]
        dsimp only [idx1]; rw [ite_eq_left rfl]
      · rw [ite_eq_right hb, ite_eq_right hb, zero_lie]
    have h2 :
        ⁅if c + d + 1 = a.val then matE S idx2 b else 0, downF S c d (by omega)⁆ =
          if c + d + 1 = a.val then
            (if b.val = c + d + 1 then matE S idx2 ⟨c, by omega⟩ else 0)
          else 0 := by
      by_cases ha : c + d + 1 = a.val
      · rw [ite_eq_left ha, ite_eq_left ha, lie_matE_downF]
        dsimp only [idx2]
        have hne : ¬ (c = c + (d + 1) + 1) := by omega
        rw [ite_eq_right hne, sub_zero]
      · rw [ite_eq_right ha, ite_eq_right ha, zero_lie]
    have h3 :
        ⁅cheF S ⟨c + d + 1, by omega⟩,
          if b.val = c + d + 1 then matE S a ⟨c, by omega⟩ else 0⁆ =
          if b.val = c + d + 1 then
            if c + d + 1 = a.val then matE S idx2 ⟨c, by omega⟩ else 0
          else 0 := by
      by_cases hb : b.val = c + d + 1
      · rw [ite_eq_left hb, ite_eq_left hb, lie_swap S (cheF S _) (matE S a _), lie_matE_cheF,
          neg_sub]
        dsimp only; rw [hidx2]
        have hne : ¬ (c = c + d + 1 + 1) := by omega
        rw [ite_eq_right hne, sub_zero]
      · rw [ite_eq_right hb, ite_eq_right hb, lie_zero]
    have h4 :
        ⁅cheF S ⟨c + d + 1, by omega⟩, if c = a.val then matE S idx1 b else 0⁆ =
          if c = a.val then
            matE S idx2 b - (if b.val = c + (d + 1) + 1 then matE S idx1 idx1 else 0)
          else 0 := by
      by_cases ha : c = a.val
      · rw [ite_eq_left ha, ite_eq_left ha, lie_swap S (cheF S _) (matE S idx1 b), lie_matE_cheF,
          neg_sub]
        dsimp only [idx1]; rw [hidx2, ite_eq_left rfl]; simp only [hcond_b]
      · rw [ite_eq_right ha, ite_eq_right ha, lie_zero]
    simp only [hidx2, hcond_b]
    rw [h1, h2, h3, h4]
    split_ifs <;> first | omega | abel

private theorem lie_matE_matE (a b c d : Fin m) :
    ⁅matE S a b, matE S c d⁆ =
      (if b = c then matE S a d else 0) - (if d = a then matE S c b else 0) := by
  by_cases h1 : c.val < d.val
  · rw [matE_of_lt S h1, lie_matE_upE]
    have hbc : (b.val = c.val) ↔ (b = c) := Fin.ext_iff.symm
    have hda : (c.val + (d.val - c.val - 1) + 1 = a.val) ↔ (d = a) := by
      rw [show c.val + (d.val - c.val - 1) + 1 = d.val from by omega]; exact Fin.ext_iff.symm
    have h1' : (⟨c.val + (d.val - c.val - 1) + 1, by omega⟩ : Fin m) = d :=
      Fin.ext (by dsimp; omega)
    have h2' : (⟨c.val, by omega⟩ : Fin m) = c := rfl
    simp only [hbc, hda, h1', h2']
  · by_cases h2 : d.val < c.val
    · rw [matE_of_gt S h2, lie_matE_downF]
      have hbc : (b.val = d.val + (c.val - d.val - 1) + 1) ↔ (b = c) := by
        rw [show d.val + (c.val - d.val - 1) + 1 = c.val from by omega]; exact Fin.ext_iff.symm
      have hda : (d.val = a.val) ↔ (d = a) := Fin.ext_iff.symm
      have h1' : (⟨d.val + (c.val - d.val - 1) + 1, by omega⟩ : Fin m) = c :=
        Fin.ext (by dsimp; omega)
      have h2' : (⟨d.val, by omega⟩ : Fin m) = d := rfl
      simp only [hbc, hda, h1', h2']
    · have hcd : c = d := Fin.ext (by omega)
      subst hcd
      rw [matE_diag, lie_matE_diagH]

/-- Left-distributivity of the Lie bracket over a finite sum. -/
theorem sum_lie_left {ι A : Type*} [LieRing A] (s : Finset ι) (f : ι → A) (y : A) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, add_lie, ih, Finset.sum_insert ha]

/-- Right-distributivity of the Lie bracket over a finite sum. -/
theorem sum_lie_right {ι A : Type*} [LieRing A] (s : Finset ι) (x : A) (f : ι → A) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, lie_add, ih, Finset.sum_insert ha]

/-- The Lie algebra homomorphism
$\mathfrak{gl}_m(\mathbb{C}) \to \dot{\mathcal{A}}_{\mathbb{C}}(1, S)$ sending
$E_{i,i+1} \mapsto E_i$, $E_{i+1,i} \mapsto F_i$, and
$E_{j,j} \mapsto \sum_\nu \nu_j \mathbf{1}_\nu$. -/
def glToDotAlgOne : Matrix (Fin m) (Fin m) ℂ →ₗ⁅ℂ⁆ DotAlgRing ℂ (1 : ℂˣ) S where
  toFun M := ∑ a : Fin m, ∑ b : Fin m, M a b • matE S a b
  map_add' M N := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]
  map_lie' {M N} := by
    -- Unfold `glToDotAlgOne` on `⁅M, N⁆` and expose the double sums on both sides.
    change (∑ a : Fin m, ∑ b : Fin m, ⁅M, N⁆ a b • matE S a b) =
      ⁅∑ a : Fin m, ∑ b : Fin m, M a b • matE S a b,
       ∑ c : Fin m, ∑ d : Fin m, N c d • matE S c d⁆
    have hrhs :
        ⁅∑ a : Fin m, ∑ b : Fin m, M a b • matE S a b,
         ∑ c : Fin m, ∑ d : Fin m, N c d • matE S c d⁆ =
        ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
          (M a b * N c d) • ((if b = c then matE S a d else 0) -
            (if d = a then matE S c b else 0)) := by
      simp_rw [sum_lie_left, sum_lie_right, smul_lie, lie_smul, smul_smul, lie_matE_matE]
    rw [hrhs]
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, sub_smul, smul_sub,
      Finset.sum_sub_distrib, Finset.sum_smul]
    congr 1
    · have hterm : ∀ a d : Fin m,
          (∑ c : Fin m, (M a c * N c d) • matE S a d) =
          ∑ b : Fin m, ∑ c : Fin m,
            (M a b * N c d) • if b = c then matE S a d else 0 := fun a d ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro b _ hbc; simp [hbc]
        · intro h; exact absurd (Finset.mem_univ c) h
      simp_rw [hterm]
      apply Finset.sum_congr rfl
      intro a _
      have hswap1 : ∀ f : Fin m → Fin m → Fin m → A1 S,
          (∑ d : Fin m, ∑ b : Fin m, ∑ c : Fin m, f b c d) =
          ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, f b c d := fun f ↦ by
        calc (∑ d : Fin m, ∑ b : Fin m, ∑ c : Fin m, f b c d)
            = ∑ b : Fin m, ∑ d : Fin m, ∑ c : Fin m, f b c d := Finset.sum_comm
          _ = ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, f b c d :=
              Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      exact hswap1 fun b c d ↦ (M a b * N c d) • if b = c then matE S a d else 0
    · have hterm : ∀ c b : Fin m,
          (∑ a : Fin m, (N c a * M a b) • matE S c b) =
          ∑ a : Fin m, ∑ d : Fin m,
            (M a b * N c d) • if d = a then matE S c b else 0 := fun c b ↦ by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp [mul_comm]
        · intro d _ hda; simp [hda]
        · intro h; exact absurd (Finset.mem_univ a) h
      simp_rw [hterm]
      have hswap : ∀ f : Fin m → Fin m → Fin m → Fin m → A1 S,
          (∑ c : Fin m, ∑ b : Fin m, ∑ a : Fin m, ∑ d : Fin m, f a b c d) =
          ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, f a b c d := fun f ↦ by
        calc (∑ c : Fin m, ∑ b : Fin m, ∑ a : Fin m, ∑ d : Fin m, f a b c d)
            = ∑ b : Fin m, ∑ c : Fin m, ∑ a : Fin m, ∑ d : Fin m, f a b c d := Finset.sum_comm
          _ = ∑ b : Fin m, ∑ a : Fin m, ∑ c : Fin m, ∑ d : Fin m, f a b c d :=
              Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
          _ = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, f a b c d := Finset.sum_comm
      exact hswap fun a b c d ↦ (M a b * N c d) • if d = a then matE S c b else 0

private theorem glToDotAlgOne_single (a b : Fin m) :
    glToDotAlgOne S (Matrix.single a b 1) = matE S a b := by
  dsimp only [glToDotAlgOne, LieHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [Matrix.single]
    · intro j _ hjb; simp [Matrix.single, Ne.symm hjb]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Matrix.single, Ne.symm hia]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem glToDotAlgOne_single_self (j : Fin m) :
    glToDotAlgOne S (Matrix.single j j 1) = ∑ ν : S, (ν.1 j : ℂ) • idemp (1 : ℂˣ) ν := by
  rw [glToDotAlgOne_single, matE_diag]; rfl

theorem glToDotAlgOne_single_succ (i : Fin (m - 1)) :
    glToDotAlgOne S (Matrix.single ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ 1) =
      genE (1 : ℂˣ) i := by
  rw [glToDotAlgOne_single, matE_succ]; rfl

theorem glToDotAlgOne_single_pred (i : Fin (m - 1)) :
    glToDotAlgOne S (Matrix.single ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ 1) =
      genF (1 : ℂˣ) i := by
  rw [glToDotAlgOne_single, matE_pred]; rfl

/-- For `a < b`, the raising matrix unit `E_{a, b}` maps into the `ℂ`-subalgebra generated by
`genE 1 i`. -/
theorem glToDotAlgOne_single_lt_mem_adjoin_genE {a b : Fin m} (hab : a < b) :
    glToDotAlgOne S (Matrix.single a b 1) ∈
      Algebra.adjoin ℂ (Set.range (genE (R := ℂ) (S := S) (1 : ℂˣ))) := by
  rw [glToDotAlgOne_single, matE_of_lt S hab]
  have hup : ∀ (k : ℕ) (x : ℕ) (hx : x + k + 1 < m),
      upE S x k hx ∈ Algebra.adjoin ℂ (Set.range (genE (R := ℂ) (S := S) (1 : ℂˣ))) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      exact Algebra.subset_adjoin ⟨⟨x, by omega⟩, rfl⟩
    | succ k ih =>
      intro x hx
      rw [upE, Ring.lie_def]
      exact Subalgebra.sub_mem _
        (Subalgebra.mul_mem _ (ih x (by omega))
          (Algebra.subset_adjoin ⟨⟨x + k + 1, by omega⟩, rfl⟩))
        (Subalgebra.mul_mem _
          (Algebra.subset_adjoin ⟨⟨x + k + 1, by omega⟩, rfl⟩)
          (ih x (by omega)))
  exact hup (b.val - a.val - 1) a.val (by omega)

theorem glToDotAlgOne_one {c : ℤ} (hsum : ∀ ν ∈ S, weightSum ν = c) :
    glToDotAlgOne S (1 : Matrix (Fin m) (Fin m) ℂ) = (c : ℂ) • (1 : DotAlgRing ℂ (1 : ℂˣ) S) := by
  have hone : (1 : Matrix (Fin m) (Fin m) ℂ) = ∑ j : Fin m, Matrix.single j j 1 := by
    ext a b
    simp only [Matrix.one_apply, Matrix.sum_apply, Matrix.single]
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hja; simp [hja]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hone, map_sum]
  simp_rw [glToDotAlgOne_single_self]
  rw [Finset.sum_comm]
  have hterm : ∀ ν : S, (∑ j : Fin m, (ν.1 j : ℂ) • idemp (1 : ℂˣ) ν) = (c : ℂ) • idemp 1 ν := by
    intro ν
    rw [← Finset.sum_smul]
    congr 1
    have h := hsum ν.val ν.property
    simp only [weightSum] at h
    exact_mod_cast h
  simp_rw [hterm, ← Finset.smul_sum, sum_idemp]

/-- Lagrange interpolation recovers every weight idempotent from the diagonal Cartan elements, so
the image of `glToDotAlgOne S` generates `DotAlgRing ℂ 1 S` as a $\mathbb{C}$-algebra. -/
theorem adjoin_range_glToDotAlgOne :
    Algebra.adjoin ℂ (Set.range (glToDotAlgOne S)) = ⊤ := by
  classical
  have hidemp : ∀ ν : S, idemp (1 : ℂˣ) ν ∈ Algebra.adjoin ℂ (Set.range (glToDotAlgOne S)) := by
    intro ν
    let term : Fin m → GlWeight m → A1 S := fun j μ ↦
      (((ν.1 j - μ j : ℤ) : ℂ)⁻¹ • (diagH S j - (μ j : ℂ) • 1))
    let factor : Fin m → A1 S := fun j ↦
      ((S.filter (fun μ ↦ μ j ≠ ν.1 j)).toList.map (term j)).prod
    let poly : A1 S := ((List.finRange m).map factor).prod
    have hterm_mem : ∀ (j : Fin m) (μ : GlWeight m),
        term j μ ∈ Algebra.adjoin ℂ (Set.range (glToDotAlgOne S)) := fun j μ ↦ by
      refine Subalgebra.smul_mem _ ?_ _
      refine Subalgebra.sub_mem _ ?_ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
      exact Algebra.subset_adjoin ⟨Matrix.single j j 1, glToDotAlgOne_single_self S j⟩
    have hfactor_mem : ∀ j : Fin m, factor j ∈ Algebra.adjoin ℂ (Set.range (glToDotAlgOne S)) := by
      intro j
      refine Subalgebra.list_prod_mem _ fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨μ, _, rfl⟩
      exact hterm_mem j μ
    have hpoly_mem : poly ∈ Algebra.adjoin ℂ (Set.range (glToDotAlgOne S)) := by
      refine Subalgebra.list_prod_mem _ fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      exact hfactor_mem j
    have hlist_mul : ∀ (j : Fin m) (l : List (GlWeight m)) (η : S),
        (l.map (term j)).prod * idemp (1 : ℂˣ) η =
          (l.map fun μ ↦ (((ν.1 j - μ j : ℤ) : ℂ)⁻¹ * ((η.1 j - μ j : ℤ) : ℂ))).prod •
            idemp 1 η := by
      intro j l η
      induction l with
      | nil => simp
      | cons μ t ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, ih,
          mul_smul_comm]
        dsimp only [term]
        rw [smul_mul_assoc, sub_mul, diagH_mul_idemp, smul_mul_assoc, one_mul, ← sub_smul,
          smul_smul, smul_smul]
        congr 1; push_cast; ring
    have hpoly_list : ∀ (l : List (Fin m)) (η : S),
        (l.map factor).prod * idemp (1 : ℂˣ) η =
          (l.map fun j ↦
            ((S.filter (fun μ ↦ μ j ≠ ν.1 j)).toList.map fun μ ↦
              (((ν.1 j - μ j : ℤ) : ℂ)⁻¹ * ((η.1 j - μ j : ℤ) : ℂ))).prod).prod •
            idemp 1 η := by
      intro l η
      induction l with
      | nil => simp
      | cons j t ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, ih,
          mul_smul_comm, hlist_mul, smul_smul, mul_comm]
    have hpoly_mul : ∀ η : S, poly * idemp (1 : ℂˣ) η = if η = ν then idemp 1 ν else 0 := by
      intro η
      rw [show poly = ((List.finRange m).map factor).prod from rfl, hpoly_list]
      by_cases hη : η = ν
      · subst hη
        rw [ite_eq_left rfl]
        have hone : ((List.finRange m).map fun j ↦
            ((S.filter (fun μ ↦ μ j ≠ η.1 j)).toList.map fun μ ↦
              (((η.1 j - μ j : ℤ) : ℂ)⁻¹ * ((η.1 j - μ j : ℤ) : ℂ))).prod).prod = 1 := by
          refine List.prod_eq_one fun x hx ↦ ?_
          rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
          refine List.prod_eq_one fun y hy ↦ ?_
          rcases List.mem_map.mp hy with ⟨μ, hμ, rfl⟩
          rw [Finset.mem_toList, Finset.mem_filter] at hμ
          have hne : ((η.1 j - μ j : ℤ) : ℂ) ≠ 0 := by
            exact_mod_cast sub_ne_zero.mpr (Ne.symm hμ.right)
          exact inv_mul_cancel₀ hne
        rw [hone, one_smul]
      · rw [ite_eq_right hη]
        have hex : ∃ j : Fin m, η.1 j ≠ ν.1 j := by
          by_contra hall; push Not at hall
          exact hη (Subtype.ext (funext hall))
        rcases hex with ⟨j, hj⟩
        have hzero : ((List.finRange m).map fun k ↦
            ((S.filter (fun μ ↦ μ k ≠ ν.1 k)).toList.map fun μ ↦
              (((ν.1 k - μ k : ℤ) : ℂ)⁻¹ * ((η.1 k - μ k : ℤ) : ℂ))).prod).prod = 0 := by
          refine List.prod_eq_zero (List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩)
          refine List.prod_eq_zero (List.mem_map.mpr ⟨η.val,
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨η.property, hj⟩), ?_⟩)
          simp
        rw [hzero, zero_smul]
    have heq : poly = idemp 1 ν := by
      rw [← mul_one poly, ← sum_idemp, Finset.mul_sum]
      simp_rw [hpoly_mul]
      rw [Finset.sum_eq_single ν]
      · simp
      · intro η _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ ν) h
    rwa [← heq]
  rw [eq_top_iff]; intro x _
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (DotAlgRel (1 : ℂˣ) S) x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  | grade1 g =>
    cases g with
    | idemp ν => exact hidemp ν
    | genE i =>
      exact Algebra.subset_adjoin ⟨Matrix.single ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ 1,
        glToDotAlgOne_single_succ S i⟩
    | genF i =>
      exact Algebra.subset_adjoin ⟨Matrix.single ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ 1,
        glToDotAlgOne_single_pred S i⟩
  | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ (ha trivial) (hb trivial)
  | mul a b ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ (ha trivial) (hb trivial)

end ClassicalLieHom

end Papers.arxiv_1210_6437
