/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.Finiteness.Defs
public import Papers.arxiv_1210_6437.GlWeights
public import Papers.arxiv_1210_6437.QuantumBinomial

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Finite-Weight Algebra $\dot{\mathcal{A}}_R(\mathfrak{gl}_m)/I_S$ by Generators and Relations

The algebra version of Lusztig's idempotent form used in §4.4 of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`), presented over an arbitrary
commutative ring `R` with a unit `u : Rˣ` and restricted to a finite set `S` of weights:
`DotAlgRing R u S`, with

1. the relations and the universal property `DotAlgRing.lift`, base change
   `DotAlgRing.mapRingHom`, and induction and extensionality on the generators
   (`DotAlgRing.induction_on`, `DotAlgRing.algHom_ext`);
2. `DotAlgRing.weightIdemp u ν`, the idempotent $\mathbf{1}_\nu$ for an arbitrary weight $\nu$,
   which is zero unless $\nu \in S$. In terms of it the relations
   $E_i \mathbf{1}_\nu = \mathbf{1}_{\nu + \alpha_i} E_i$ and
   $F_i \mathbf{1}_\nu = \mathbf{1}_{\nu - \alpha_i} F_i$ hold for all $\nu$, and
   `DotAlgRing.liftWeight` is the corresponding form of the universal property;
3. `DotAlgRing.ofWeightFun`, the algebra map $c \mapsto \sum_{\nu \in S} c(\nu) \mathbf{1}_\nu$
   from functions on weights, the elements `DotAlgRing.genK`, `DotAlgRing.genKInv`
   ($K_i^{\pm 1} = \sum_\nu u^{\pm \langle \nu, \alpha_i^\vee \rangle} \mathbf{1}_\nu$) and the
   relations of $U_q(\mathfrak{sl}_m)$ among $E_i$, $F_i$, $K_i^{\pm 1}$;
4. triangular straightening (`DotAlgRing.span_wordF_wordE_idemp_eq_top`) and finiteness
   (`DotAlgRing.moduleFinite`).

Over a field `K` and for a weight block `S`, this algebra is isomorphic to the algebra
`DotAlgOfFinset K q P S` of matrices of morphisms of the category `DotUqGl K q m`
(`dotAlgRingEquivDotAlgOfFinset` in `DotAlgEquivCategory.lean`). The presentation is kept as a
separate definition because the proof of Lemma 4.4.2 specializes the parameter to $1$: it uses
`DotAlgRing R u S` over the localization of $\mathbb{Q}[X]$ at $(X - 1)$ and over $\mathbb{C}$ at
$u = 1$, together with the base change isomorphisms of `DotAlgNakayama.lean`, whereas the category
`DotUqGl K q m`, whose relations involve divided powers, is defined over a field. This is also the
reason the parameter is a unit `u : Rˣ` here and an element `q : K` there.
-/

public noncomputable section

open scoped BigOperators
open Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section DotAlgRingSection

/-- Quantum integer $[a]_u \in R$ for any commutative ring $R$, unit $u \in R^\times$, and
$a \in \mathbb{Z}$, specializing to $a$ at $u = 1$ and to `TauCeti.quantumInteger u a` over a field
with $u - u^{-1} \ne 0$. -/
@[expose] def ringQInt {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) : R :=
  if 0 ≤ a then
    ∑ j ∈ Finset.range a.toNat, ((u ^ ((a.toNat : ℤ) - 1 - 2 * (j : ℤ)) : Rˣ) : R)
  else
    -∑ j ∈ Finset.range (-a).toNat, ((u ^ (((-a).toNat : ℤ) - 1 - 2 * (j : ℤ)) : Rˣ) : R)

/-- $[0]_u = 0$. -/
@[simp]
theorem ringQInt_zero {R : Type*} [CommRing R] (u : Rˣ) : ringQInt u 0 = 0 := by
  simp [ringQInt]

/-- At $u = 1$ the quantum integer $[a]_u$ is the integer $a$. -/
@[simp]
theorem ringQInt_one_unit {R : Type*} [CommRing R] (a : ℤ) :
    ringQInt (1 : Rˣ) a = (a : R) := by
  unfold ringQInt
  split_ifs with h
  · have hc : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg h
    simp only [one_zpow, Units.val_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [← Int.cast_natCast, hc]
  · have hneg : 0 ≤ -a := by omega
    simp only [one_zpow, Units.val_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hc : (((-a).toNat : ℕ) : ℤ) = -a := Int.toNat_of_nonneg hneg
    rw [← Int.cast_natCast, hc, Int.cast_neg, neg_neg]

/-- Quantum integers are compatible with ring homomorphisms. -/
theorem map_ringQInt {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : Rˣ) (a : ℤ) :
    φ (ringQInt u a) = ringQInt (Units.map (φ : R →* S) u) a := by
  unfold ringQInt
  split_ifs
  · rw [map_sum]
    apply Finset.sum_congr rfl; intro j _
    exact congrArg Units.val (map_zpow (Units.map (φ : R →* S)) u _)
  · rw [map_neg, map_sum]; congr 1
    apply Finset.sum_congr rfl; intro j _
    exact congrArg Units.val (map_zpow (Units.map (φ : R →* S)) u _)

private theorem geom_qInt_mul {K : Type*} [Field K] (u : Kˣ) (k : ℕ) :
    (∑ j ∈ Finset.range k, ((u ^ ((k : ℤ) - 1 - 2 * (j : ℤ)) : Kˣ) : K)) *
      ((u : K) - ((u⁻¹ : Kˣ) : K)) = ((u : K) ^ k - ((u⁻¹ : Kˣ) : K) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul]
    have hshift : ∑ j ∈ Finset.range k,
        ((u ^ (((k + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ)) : Kˣ) : K) =
        (u : K) * ∑ j ∈ Finset.range k, ((u ^ ((k : ℤ) - 1 - 2 * (j : ℤ)) : Kˣ) : K) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ← zpow_one_add₀ u.ne_zero]
      congr 1; push_cast; ring
    rw [hshift, mul_assoc, ih]
    have hlast : ((u ^ (((k + 1 : ℕ) : ℤ) - 1 - 2 * (k : ℤ)) : Kˣ) : K) =
        ((u⁻¹ : Kˣ) : K) ^ k := by
      rw [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, ← zpow_natCast,
        inv_zpow, ← zpow_neg]
      congr 1; push_cast; ring
    rw [hlast]
    ring

/-- Over a field with $u - u^{-1} \ne 0$, `ringQInt u a` is the quantum integer
$[a]_u = (u^a - u^{-a}) / (u - u^{-1})$. -/
theorem ringQInt_eq_quantumInteger {K : Type*} [Field K] (u : Kˣ)
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) (a : ℤ) :
    ringQInt u a = TauCeti.quantumInteger (u : K) a := by
  unfold ringQInt
  split_ifs with ha
  · have hmul := geom_qInt_mul u a.toNat
    have hq' : (u : K) - ((u⁻¹ : Kˣ) : K) ≠ 0 := by simpa using hq
    apply mul_right_cancel₀ hq'
    rw [hmul, TauCeti.quantumInteger_def, Units.val_inv_eq_inv_val, div_mul_cancel₀ _ hq]
    have hz : (u : K) ^ a = (u : K) ^ a.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg ha]
    have hzinv : (u : K) ^ (-a) = ((u : K)⁻¹) ^ a.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg ha, inv_zpow, zpow_neg]
    rw [hz, hzinv]
  · have hneg : 0 ≤ -a := by omega
    have hmul := geom_qInt_mul u (-a).toNat
    have hq' : (u : K) - ((u⁻¹ : Kˣ) : K) ≠ 0 := by simpa using hq
    apply mul_right_cancel₀ hq'
    rw [neg_mul, hmul, TauCeti.quantumInteger_def]
    simp only [Units.val_inv_eq_inv_val]
    rw [div_mul_cancel₀ _ hq]
    have hz : (u : K) ^ (-a) = (u : K) ^ (-a).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hneg]
    have hzinv : (u : K) ^ a = ((u : K)⁻¹) ^ (-a).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hneg, inv_zpow, zpow_neg, inv_inv]
    rw [hz, hzinv]; ring

/-- Generators of the finite-weight algebra $\dot{\mathcal{A}}_R(\mathfrak{gl}_m)/I_S$. -/
inductive DotAlgGen (m : ℕ) (S : Finset (GlWeight m)) : Type
  | idemp (ν : S)
  | genE (i : Fin (m - 1))
  | genF (i : Fin (m - 1))
  deriving DecidableEq

/-- Defining relations of the finite-weight algebra $\dot{\mathcal{A}}_R(\mathfrak{gl}_m)/I_S$
over an arbitrary commutative ring `R` and unit `u : Rˣ`. -/
inductive DotAlgRel {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ} (S : Finset (GlWeight m)) :
    FreeAlgebra R (DotAlgGen m S) → FreeAlgebra R (DotAlgGen m S) → Prop
  | idemp_mul (ν ν' : S) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.idemp ν) * FreeAlgebra.ι R (.idemp ν'))
        (if ν = ν' then FreeAlgebra.ι R (.idemp ν) else 0)
  | sum_idemp :
      DotAlgRel u S (∑ ν : S, FreeAlgebra.ι R (.idemp ν)) 1
  | e_mul_idemp (i : Fin (m - 1)) (ν : S) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.idemp ν))
        (if h : ν.val + simpleRoot i ∈ S then
          FreeAlgebra.ι R (.idemp ⟨ν.val + simpleRoot i, h⟩) * FreeAlgebra.ι R (.genE i)
        else 0)
  | idemp_mul_e (i : Fin (m - 1)) (ν : S) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.idemp ν) * FreeAlgebra.ι R (.genE i))
        (if h : ν.val - simpleRoot i ∈ S then
          FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.idemp ⟨ν.val - simpleRoot i, h⟩)
        else 0)
  | f_mul_idemp (i : Fin (m - 1)) (ν : S) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.idemp ν))
        (if h : ν.val - simpleRoot i ∈ S then
          FreeAlgebra.ι R (.idemp ⟨ν.val - simpleRoot i, h⟩) * FreeAlgebra.ι R (.genF i)
        else 0)
  | idemp_mul_f (i : Fin (m - 1)) (ν : S) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.idemp ν) * FreeAlgebra.ι R (.genF i))
        (if h : ν.val + simpleRoot i ∈ S then
          FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.idemp ⟨ν.val + simpleRoot i, h⟩)
        else 0)
  | ef_comm_same (i : Fin (m - 1)) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.genF i) -
          FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.genE i))
        (∑ ν : S, ringQInt u (weightPairing ν.val i) • FreeAlgebra.ι R (.idemp ν))
  | ef_comm_ne {i j : Fin (m - 1)} (hij : i ≠ j) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.genF j))
        (FreeAlgebra.ι R (.genF j) * FreeAlgebra.ι R (.genE i))
  | serre_e {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.genE j) +
          FreeAlgebra.ι R (.genE j) * FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.genE i))
        (((u : R) + ((u⁻¹ : Rˣ) : R)) •
          (FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.genE j) * FreeAlgebra.ι R (.genE i)))
  | serre_f {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.genF j) +
          FreeAlgebra.ι R (.genF j) * FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.genF i))
        (((u : R) + ((u⁻¹ : Rˣ) : R)) •
          (FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.genF j) * FreeAlgebra.ι R (.genF i)))
  | ee_comm {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.genE j))
        (FreeAlgebra.ι R (.genE j) * FreeAlgebra.ι R (.genE i))
  | ff_comm {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.genF j))
        (FreeAlgebra.ι R (.genF j) * FreeAlgebra.ι R (.genF i))

/-- The finite-weight idempotent algebra $\dot{\mathcal{A}}_R(\mathfrak{gl}_m)/I_S$ over an
arbitrary commutative ring `R`. -/
abbrev DotAlgRing (R : Type u) [CommRing R] (u : Rˣ) {m : ℕ}
    (S : Finset (GlWeight m)) : Type u :=
  RingQuot (DotAlgRel (R := R) u S)

namespace DotAlgRing

variable {R : Type u} [CommRing R] {u : Rˣ} {m : ℕ} {S : Finset (GlWeight m)}

/-- Canonical algebra projection `FreeAlgebra R (DotAlgGen m S) →ₐ[R] DotAlgRing R u S`. -/
abbrev mkAlgHom : FreeAlgebra R (DotAlgGen m S) →ₐ[R] DotAlgRing R u S :=
  RingQuot.mkAlgHom R (DotAlgRel (R := R) u S)

/-- Orthogonal weight idempotent $\mathbf{1}_\nu$ in `DotAlgRing R u S`. -/
@[expose] def idemp (u : Rˣ) (ν : S) : DotAlgRing R u S :=
  mkAlgHom (FreeAlgebra.ι R (.idemp ν))

/-- Raising generator $E_i$ in `DotAlgRing R u S`. -/
@[expose] def genE (u : Rˣ) (i : Fin (m - 1)) : DotAlgRing R u S :=
  mkAlgHom (FreeAlgebra.ι R (.genE i))

/-- Lowering generator $F_i$ in `DotAlgRing R u S`. -/
@[expose] def genF (u : Rˣ) (i : Fin (m - 1)) : DotAlgRing R u S :=
  mkAlgHom (FreeAlgebra.ι R (.genF i))

/-- The weight idempotents are orthogonal: $\mathbf{1}_\nu \mathbf{1}_{\nu'} =
\delta_{\nu, \nu'} \mathbf{1}_\nu$. -/
theorem idemp_mul (ν ν' : S) :
    idemp (R := R) u ν * idemp u ν' = if ν = ν' then idemp u ν else 0 := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.idemp_mul (R := R) (u := u) (S := S) ν ν')
  simpa only [idemp, mkAlgHom, map_mul, apply_ite, map_zero] using h

/-- The weight idempotents sum to one: $\sum_{\nu \in S} \mathbf{1}_\nu = 1$. -/
theorem sum_idemp : ∑ ν : S, idemp (R := R) u ν = 1 := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.sum_idemp (R := R) (u := u) (S := S))
  simpa only [idemp, mkAlgHom, map_sum, map_one] using h

/-- $E_i \mathbf{1}_\nu = \mathbf{1}_{\nu + \alpha_i} E_i$, or zero when
$\nu + \alpha_i \notin S$. -/
theorem e_mul_idemp (i : Fin (m - 1)) (ν : S) :
    genE (R := R) u i * idemp u ν =
      if h : ν.val + simpleRoot i ∈ S then
        idemp u ⟨ν.val + simpleRoot i, h⟩ * genE u i
      else 0 := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.e_mul_idemp (R := R) (u := u) (S := S) i ν)
  simpa only [genE, idemp, mkAlgHom, map_mul, apply_dite, map_zero] using h

/-- $\mathbf{1}_\nu E_i = E_i \mathbf{1}_{\nu - \alpha_i}$, or zero when
$\nu - \alpha_i \notin S$. -/
theorem idemp_mul_e (i : Fin (m - 1)) (ν : S) :
    idemp (R := R) u ν * genE u i =
      if h : ν.val - simpleRoot i ∈ S then
        genE u i * idemp u ⟨ν.val - simpleRoot i, h⟩
      else 0 := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.idemp_mul_e (R := R) (u := u) (S := S) i ν)
  simpa only [genE, idemp, mkAlgHom, map_mul, apply_dite, map_zero] using h

/-- $F_i \mathbf{1}_\nu = \mathbf{1}_{\nu - \alpha_i} F_i$, or zero when
$\nu - \alpha_i \notin S$. -/
theorem f_mul_idemp (i : Fin (m - 1)) (ν : S) :
    genF (R := R) u i * idemp u ν =
      if h : ν.val - simpleRoot i ∈ S then
        idemp u ⟨ν.val - simpleRoot i, h⟩ * genF u i
      else 0 := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.f_mul_idemp (R := R) (u := u) (S := S) i ν)
  simpa only [genF, idemp, mkAlgHom, map_mul, apply_dite, map_zero] using h

/-- $\mathbf{1}_\nu F_i = F_i \mathbf{1}_{\nu + \alpha_i}$, or zero when
$\nu + \alpha_i \notin S$. -/
theorem idemp_mul_f (i : Fin (m - 1)) (ν : S) :
    idemp (R := R) u ν * genF u i =
      if h : ν.val + simpleRoot i ∈ S then
        genF u i * idemp u ⟨ν.val + simpleRoot i, h⟩
      else 0 := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.idemp_mul_f (R := R) (u := u) (S := S) i ν)
  simpa only [genF, idemp, mkAlgHom, map_mul, apply_dite, map_zero] using h

/-- $E_i F_i - F_i E_i = \sum_{\nu \in S} [\langle \nu, \alpha_i \rangle]_u \mathbf{1}_\nu$,
the case $r = s = 1$ of Eq. (4.1) of `arXiv:1210.6437v4`. -/
theorem ef_comm_same (i : Fin (m - 1)) :
    genE (R := R) u i * genF u i - genF u i * genE u i =
      ∑ ν : S, ringQInt u (weightPairing ν.val i) • idemp u ν := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.ef_comm_same (R := R) (u := u) (S := S) i)
  simpa only [genE, genF, idemp, mkAlgHom, map_sub, map_mul, map_sum, map_smul] using h

/-- $E_i F_j = F_j E_i$ for $i \ne j$, Eq. (4.2) of `arXiv:1210.6437v4`. -/
theorem ef_comm_ne {i j : Fin (m - 1)} (hij : i ≠ j) :
    genE (R := R) (S := S) u i * genF u j = genF u j * genE u i := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.ef_comm_ne (R := R) (u := u) (S := S) hij)
  simpa only [genE, genF, mkAlgHom, map_mul] using h

/-- The Serre relation $E_i^2 E_j + E_j E_i^2 = [2]_u E_i E_j E_i$ for $|i - j| = 1$, Eq. (4.3)
of `arXiv:1210.6437v4`. -/
theorem serre_e {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    genE (R := R) (S := S) u i * genE u i * genE u j + genE u j * genE u i * genE u i =
      ((u : R) + ((u⁻¹ : Rˣ) : R)) • (genE u i * genE u j * genE u i) := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.serre_e (R := R) (u := u) (S := S) hadj)
  simpa only [genE, mkAlgHom, map_add, map_mul, map_smul] using h

/-- The Serre relation $F_i^2 F_j + F_j F_i^2 = [2]_u F_i F_j F_i$ for $|i - j| = 1$, Eq. (4.3)
of `arXiv:1210.6437v4`. -/
theorem serre_f {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    genF (R := R) (S := S) u i * genF u i * genF u j + genF u j * genF u i * genF u i =
      ((u : R) + ((u⁻¹ : Rˣ) : R)) • (genF u i * genF u j * genF u i) := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.serre_f (R := R) (u := u) (S := S) hadj)
  simpa only [genF, mkAlgHom, map_add, map_mul, map_smul] using h

/-- $E_i E_j = E_j E_i$ for $|i - j| > 1$, Eq. (4.4) of `arXiv:1210.6437v4`. -/
theorem ee_comm {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    genE (R := R) (S := S) u i * genE u j = genE u j * genE u i := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.ee_comm (R := R) (u := u) (S := S) hfar)
  simpa only [genE, mkAlgHom, map_mul] using h

/-- $F_i F_j = F_j F_i$ for $|i - j| > 1$, Eq. (4.4) of `arXiv:1210.6437v4`. -/
theorem ff_comm {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    genF (R := R) (S := S) u i * genF u j = genF u j * genF u i := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.ff_comm (R := R) (u := u) (S := S) hfar)
  simpa only [genF, mkAlgHom, map_mul] using h

/-- $(E_i F_i - F_i E_i) \mathbf{1}_\nu = [\langle \nu, \alpha_i \rangle]_u \mathbf{1}_\nu$. -/
theorem ef_comm_same_idemp (i : Fin (m - 1)) (ν : S) :
    (genE (R := R) u i * genF u i - genF u i * genE u i) * idemp u ν =
      ringQInt u (weightPairing ν.val i) • idemp u ν := by
  rw [ef_comm_same, Finset.sum_mul, Finset.sum_eq_single ν]
  · simp [idemp_mul]
  · intro ν' _ hne; simp [idemp_mul, hne]
  · simp

/-- Universal property of `DotAlgRing R u S`. -/
@[expose] def lift {A : Type*} [Ring A] [Algebra R A]
    (fIdemp : S → A) (fE : Fin (m - 1) → A) (fF : Fin (m - 1) → A)
    (hidemp_mul : ∀ ν ν', fIdemp ν * fIdemp ν' = if ν = ν' then fIdemp ν else 0)
    (hsum_idemp : ∑ ν : S, fIdemp ν = 1)
    (he_idemp : ∀ i ν, fE i * fIdemp ν =
      if h : ν.val + simpleRoot i ∈ S then fIdemp ⟨ν.val + simpleRoot i, h⟩ * fE i else 0)
    (hidemp_e : ∀ i ν, fIdemp ν * fE i =
      if h : ν.val - simpleRoot i ∈ S then fE i * fIdemp ⟨ν.val - simpleRoot i, h⟩ else 0)
    (hf_idemp : ∀ i ν, fF i * fIdemp ν =
      if h : ν.val - simpleRoot i ∈ S then fIdemp ⟨ν.val - simpleRoot i, h⟩ * fF i else 0)
    (hidemp_f : ∀ i ν, fIdemp ν * fF i =
      if h : ν.val + simpleRoot i ∈ S then fF i * fIdemp ⟨ν.val + simpleRoot i, h⟩ else 0)
    (hef_same : ∀ i, fE i * fF i - fF i * fE i =
      ∑ ν : S, ringQInt u (weightPairing ν.val i) • fIdemp ν)
    (hef_ne : ∀ {i j}, i ≠ j → fE i * fF j = fF j * fE i)
    (hserre_e : ∀ {i j}, i.val + 1 = j.val ∨ j.val + 1 = i.val →
      fE i * fE i * fE j + fE j * fE i * fE i =
        ((u : R) + ((u⁻¹ : Rˣ) : R)) • (fE i * fE j * fE i))
    (hserre_f : ∀ {i j}, i.val + 1 = j.val ∨ j.val + 1 = i.val →
      fF i * fF i * fF j + fF j * fF i * fF i =
        ((u : R) + ((u⁻¹ : Rˣ) : R)) • (fF i * fF j * fF i))
    (hee : ∀ {i j}, i.val + 1 < j.val ∨ j.val + 1 < i.val → fE i * fE j = fE j * fE i)
    (hff : ∀ {i j}, i.val + 1 < j.val ∨ j.val + 1 < i.val → fF i * fF j = fF j * fF i) :
    DotAlgRing R u S →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (fun g : DotAlgGen m S ↦ match g with
        | .idemp ν => fIdemp ν
        | .genE i => fE i
        | .genF i => fF i),
      fun a b hrel ↦ by
        cases hrel with
        | idemp_mul ν ν' =>
          simp only [map_mul, FreeAlgebra.lift_ι_apply, hidemp_mul]
          split_ifs <;> simp
        | sum_idemp => simpa [map_sum] using hsum_idemp
        | e_mul_idemp i ν =>
          simp only [map_mul, FreeAlgebra.lift_ι_apply, he_idemp]
          split_ifs <;> simp
        | idemp_mul_e i ν =>
          simp only [map_mul, FreeAlgebra.lift_ι_apply, hidemp_e]
          split_ifs <;> simp
        | f_mul_idemp i ν =>
          simp only [map_mul, FreeAlgebra.lift_ι_apply, hf_idemp]
          split_ifs <;> simp
        | idemp_mul_f i ν =>
          simp only [map_mul, FreeAlgebra.lift_ι_apply, hidemp_f]
          split_ifs <;> simp
        | ef_comm_same i =>
          simp only [map_sub, map_mul, map_sum, map_smul, FreeAlgebra.lift_ι_apply]
          exact hef_same i
        | ef_comm_ne hij => simp [hef_ne hij]
        | serre_e hadj => simp [hserre_e hadj]
        | serre_f hadj => simp [hserre_f hadj]
        | ee_comm hfar => simp [hee hfar]
        | ff_comm hfar => simp [hff hfar]⟩

/-- `lift` sends $\mathbf{1}_\nu$ to the prescribed idempotent. -/
@[simp]
theorem lift_idemp {A : Type*} [Ring A] [Algebra R A]
    (fIdemp : S → A) (fE fF : Fin (m - 1) → A)
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (ν : S) :
    lift (u := u) fIdemp fE fF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (idemp u ν) = fIdemp ν := by
  rw [lift, idemp, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `lift` sends $E_i$ to the prescribed element. -/
@[simp]
theorem lift_genE {A : Type*} [Ring A] [Algebra R A]
    (fIdemp : S → A) (fE fF : Fin (m - 1) → A)
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (i : Fin (m - 1)) :
    lift (u := u) fIdemp fE fF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (genE u i) = fE i := by
  rw [lift, genE, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `lift` sends $F_i$ to the prescribed element. -/
@[simp]
theorem lift_genF {A : Type*} [Ring A] [Algebra R A]
    (fIdemp : S → A) (fE fF : Fin (m - 1) → A)
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (i : Fin (m - 1)) :
    lift (u := u) fIdemp fE fF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (genF u i) = fF i := by
  rw [lift, genF, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Base-change ring homomorphism `DotAlgRing R u S →+* DotAlgRing R' (Units.map φ u) S`. -/
def mapRingHom {R' : Type*} [CommRing R'] (φ : R →+* R') :
    DotAlgRing R u S →+* DotAlgRing R' (Units.map (φ : R →* R') u) S :=
  letI : Algebra R (DotAlgRing R' (Units.map (φ : R →* R') u) S) :=
    Algebra.compHom (DotAlgRing R' (Units.map (φ : R →* R') u) S) φ
  have hsmul : ∀ (r : R) (x : DotAlgRing R' (Units.map (φ : R →* R') u) S),
      r • x = φ r • x := fun r x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  (lift (u := u)
    (idemp (R := R') (S := S) (Units.map (φ : R →* R') u))
    (genE (R := R') (S := S) (Units.map (φ : R →* R') u))
    (genF (R := R') (S := S) (Units.map (φ : R →* R') u))
    idemp_mul sum_idemp e_mul_idemp idemp_mul_e f_mul_idemp idemp_mul_f
    (fun i ↦ by
      rw [ef_comm_same]
      apply Finset.sum_congr rfl; intro ν _
      rw [hsmul, map_ringQInt])
    ef_comm_ne
    (fun hadj ↦ by rw [serre_e hadj, hsmul, map_add]; rfl)
    (fun hadj ↦ by rw [serre_f hadj, hsmul, map_add]; rfl)
    ee_comm ff_comm).toRingHom

/-- Base change sends $\mathbf{1}_\nu$ to $\mathbf{1}_\nu$. -/
@[simp]
theorem mapRingHom_idemp {R' : Type*} [CommRing R'] (φ : R →+* R') (ν : S) :
    mapRingHom (u := u) (S := S) φ (idemp u ν) = idemp (Units.map (φ : R →* R') u) ν := by
  let _ : Algebra R (DotAlgRing R' (Units.map (φ : R →* R') u) S) :=
    Algebra.compHom (DotAlgRing R' (Units.map (φ : R →* R') u) S) φ
  exact lift_idemp ..

/-- Base change sends $E_i$ to $E_i$. -/
@[simp]
theorem mapRingHom_genE {R' : Type*} [CommRing R'] (φ : R →+* R') (i : Fin (m - 1)) :
    mapRingHom (u := u) (S := S) φ (genE u i) = genE (Units.map (φ : R →* R') u) i := by
  let _ : Algebra R (DotAlgRing R' (Units.map (φ : R →* R') u) S) :=
    Algebra.compHom (DotAlgRing R' (Units.map (φ : R →* R') u) S) φ
  exact lift_genE ..

/-- Base change sends $F_i$ to $F_i$. -/
@[simp]
theorem mapRingHom_genF {R' : Type*} [CommRing R'] (φ : R →+* R') (i : Fin (m - 1)) :
    mapRingHom (u := u) (S := S) φ (genF u i) = genF (Units.map (φ : R →* R') u) i := by
  let _ : Algebra R (DotAlgRing R' (Units.map (φ : R →* R') u) S) :=
    Algebra.compHom (DotAlgRing R' (Units.map (φ : R →* R') u) S) φ
  exact lift_genF ..

/-- Base change along `φ` is `φ` on scalars. -/
@[simp]
theorem mapRingHom_algebraMap {R' : Type*} [CommRing R'] (φ : R →+* R') (r : R) :
    mapRingHom (u := u) (S := S) φ (algebraMap R (DotAlgRing R u S) r) =
      algebraMap R' (DotAlgRing R' (Units.map (φ : R →* R') u) S) (φ r) := by
  let _ : Algebra R (DotAlgRing R' (Units.map (φ : R →* R') u) S) :=
    Algebra.compHom (DotAlgRing R' (Units.map (φ : R →* R') u) S) φ
  exact AlgHom.commutes _ r

/-! ### Induction and extensionality on generators -/

section Generators

/-- Induction on `DotAlgRing R u S`: a property holding for scalars and for the generators
$\mathbf{1}_\nu$, $E_i$, $F_i$, and closed under addition and multiplication, holds for every
element. -/
@[elab_as_elim]
theorem induction_on {C : DotAlgRing R u S → Prop} (x : DotAlgRing R u S)
    (algebraMap : ∀ r : R, C (algebraMap R (DotAlgRing R u S) r))
    (idemp : ∀ ν : S, C (idemp u ν)) (genE : ∀ i, C (genE u i)) (genF : ∀ i, C (genF u i))
    (add : ∀ a b, C a → C b → C (a + b)) (mul : ∀ a b, C a → C b → C (a * b)) : C x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (DotAlgRel u S) x
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact algebraMap r
  | grade1 g =>
    cases g with
    | idemp ν => exact idemp ν
    | genE i => exact genE i
    | genF i => exact genF i
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb

/-- Two algebra homomorphisms out of `DotAlgRing R u S` that agree on the generators
$\mathbf{1}_\nu$, $E_i$, $F_i$ are equal. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A] {f g : DotAlgRing R u S →ₐ[R] A}
    (hidemp : ∀ ν : S, f (idemp u ν) = g (idemp u ν))
    (hE : ∀ i, f (genE u i) = g (genE u i)) (hF : ∀ i, f (genF u i) = g (genF u i)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext x
  cases x with
  | idemp ν => exact hidemp ν
  | genE i => exact hE i
  | genF i => exact hF i

/-- An element commuting with the images of the generators $1_\nu$, $E_i$, $F_i$ under an algebra
homomorphism commutes with its whole image. -/
theorem commute_map {A : Type*} [Semiring A] [Algebra R A]
    (ρ : DotAlgRing R u S →ₐ[R] A) (T : A) (hidemp : ∀ ν : S, Commute (ρ (idemp u ν)) T)
    (hE : ∀ i, Commute (ρ (genE u i)) T) (hF : ∀ i, Commute (ρ (genF u i)) T)
    (a : DotAlgRing R u S) : Commute (ρ a) T := by
  induction a using induction_on with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r T
  | idemp ν => exact hidemp ν
  | genE i => exact hE i
  | genF i => exact hF i
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb

end Generators

/-! ### Idempotents indexed by all weights -/

section WeightIdemp

/-- The idempotent $\mathbf{1}_\nu \in \dot{\mathcal{A}}_R(u, S)$ for an arbitrary weight $\nu$;
it is zero unless $\nu \in S$. -/
@[expose] def weightIdemp (u : Rˣ) (ν : GlWeight m) : DotAlgRing R u S :=
  if h : ν ∈ S then idemp u ⟨ν, h⟩ else 0

/-- For $\nu \in S$, `weightIdemp u ν` is the generator `idemp u ν`. -/
theorem weightIdemp_of_mem {ν : GlWeight m} (h : ν ∈ S) :
    weightIdemp (R := R) u ν = idemp u ⟨ν, h⟩ := by
  simp [weightIdemp, h]

/-- For $\nu \notin S$, `weightIdemp u ν` vanishes. -/
theorem weightIdemp_of_notMem {ν : GlWeight m} (h : ν ∉ S) :
    weightIdemp (R := R) (S := S) u ν = 0 := by
  simp [weightIdemp, h]

/-- On a weight of `S`, `weightIdemp` is the generator `idemp`. -/
@[simp] theorem weightIdemp_coe (ν : S) : weightIdemp (R := R) u ν.val = idemp u ν :=
  weightIdemp_of_mem ν.property

/-- The $\mathbf{1}_\nu$ are orthogonal idempotents. -/
theorem weightIdemp_mul_weightIdemp (ν ν' : GlWeight m) :
    weightIdemp (R := R) (S := S) u ν * weightIdemp u ν' =
      if ν = ν' then weightIdemp u ν else 0 := by
  by_cases h : ν ∈ S
  · by_cases h' : ν' ∈ S
    · rw [weightIdemp_of_mem h, weightIdemp_of_mem h', idemp_mul]
      simp only [Subtype.mk.injEq]
    · rw [weightIdemp_of_notMem h', mul_zero]
      split_ifs with heq
      · exact absurd (heq ▸ h) h'
      · rfl
  · rw [weightIdemp_of_notMem h, zero_mul, ite_self]

/-- The $\mathbf{1}_\nu$ for $\nu \in S$ sum to one. -/
theorem sum_weightIdemp : ∑ ν ∈ S, weightIdemp (R := R) (S := S) u ν = 1 := by
  rw [← sum_idemp (u := u), ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun ν _ ↦ weightIdemp_coe ν

/-- $E_i \mathbf{1}_\nu = \mathbf{1}_{\nu + \alpha_i} E_i$ for every weight $\nu$. -/
theorem genE_mul_weightIdemp (i : Fin (m - 1)) (ν : GlWeight m) :
    genE (R := R) (S := S) u i * weightIdemp u ν = weightIdemp u (ν + simpleRoot i) * genE u i := by
  by_cases h : ν ∈ S
  · rw [weightIdemp_of_mem h, e_mul_idemp]
    split_ifs with h'
    · rw [weightIdemp_of_mem h']
    · rw [weightIdemp_of_notMem h', zero_mul]
  · rw [weightIdemp_of_notMem h, mul_zero]
    by_cases h' : ν + simpleRoot i ∈ S
    · rw [weightIdemp_of_mem h', idemp_mul_e]
      simp [h]
    · rw [weightIdemp_of_notMem h', zero_mul]

/-- $F_i \mathbf{1}_\nu = \mathbf{1}_{\nu - \alpha_i} F_i$ for every weight $\nu$. -/
theorem genF_mul_weightIdemp (i : Fin (m - 1)) (ν : GlWeight m) :
    genF (R := R) (S := S) u i * weightIdemp u ν = weightIdemp u (ν - simpleRoot i) * genF u i := by
  by_cases h : ν ∈ S
  · rw [weightIdemp_of_mem h, f_mul_idemp]
    split_ifs with h'
    · rw [weightIdemp_of_mem h']
    · rw [weightIdemp_of_notMem h', zero_mul]
  · rw [weightIdemp_of_notMem h, mul_zero]
    by_cases h' : ν - simpleRoot i ∈ S
    · rw [weightIdemp_of_mem h', idemp_mul_f]
      simp [h]
    · rw [weightIdemp_of_notMem h', zero_mul]

/-- $E_i F_i - F_i E_i = \sum_{\nu \in S} [\langle \nu, \alpha_i^\vee \rangle]_u \mathbf{1}_\nu$. -/
theorem genE_mul_genF_sub (i : Fin (m - 1)) :
    genE (R := R) (S := S) u i * genF u i - genF u i * genE u i =
      ∑ ν ∈ S, ringQInt u (weightPairing ν i) • weightIdemp u ν := by
  rw [ef_comm_same, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [weightIdemp_coe]

/-- $E_i F_i \mathbf{1}_\nu = F_i E_i \mathbf{1}_\nu +
[\langle \nu, \alpha_i \rangle]_u \mathbf{1}_\nu$ for every weight $\nu$: the case $r = s = 1$ of
Eq. (4.1) of `arXiv:1210.6437v4`. -/
theorem genE_mul_genF_mul_weightIdemp (i : Fin (m - 1)) (ν : GlWeight m) :
    genE (S := S) u i * genF u i * weightIdemp u ν =
      genF u i * genE u i * weightIdemp u ν + ringQInt u (weightPairing ν i) • weightIdemp u ν := by
  rw [← sub_eq_iff_eq_add', ← sub_mul, genE_mul_genF_sub, Finset.sum_mul]
  simp only [smul_mul_assoc, weightIdemp_mul_weightIdemp, smul_ite, smul_zero,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [weightIdemp_of_notMem h, smul_zero]

/-- Universal property of `DotAlgRing R u S` in terms of a family of idempotents indexed by all
weights and vanishing outside `S`: the commutation relations with $E_i$ and $F_i$ are then the
unconditional identities $E_i \mathbf{1}_\nu = \mathbf{1}_{\nu + \alpha_i} E_i$ and
$F_i \mathbf{1}_\nu = \mathbf{1}_{\nu - \alpha_i} F_i$. -/
def liftWeight {A : Type*} [Ring A] [Algebra R A]
    (fIdemp : GlWeight m → A) (fE fF : Fin (m - 1) → A)
    (hzero : ∀ ν ∉ S, fIdemp ν = 0)
    (hidemp_mul : ∀ ν ν', fIdemp ν * fIdemp ν' = if ν = ν' then fIdemp ν else 0)
    (hsum_idemp : ∑ ν ∈ S, fIdemp ν = 1)
    (he_idemp : ∀ i ν, fE i * fIdemp ν = fIdemp (ν + simpleRoot i) * fE i)
    (hf_idemp : ∀ i ν, fF i * fIdemp ν = fIdemp (ν - simpleRoot i) * fF i)
    (hef_same : ∀ i, fE i * fF i - fF i * fE i =
      ∑ ν ∈ S, ringQInt u (weightPairing ν i) • fIdemp ν)
    (hef_ne : ∀ {i j}, i ≠ j → fE i * fF j = fF j * fE i)
    (hserre_e : ∀ {i j}, i.val + 1 = j.val ∨ j.val + 1 = i.val →
      fE i * fE i * fE j + fE j * fE i * fE i =
        ((u : R) + ((u⁻¹ : Rˣ) : R)) • (fE i * fE j * fE i))
    (hserre_f : ∀ {i j}, i.val + 1 = j.val ∨ j.val + 1 = i.val →
      fF i * fF i * fF j + fF j * fF i * fF i =
        ((u : R) + ((u⁻¹ : Rˣ) : R)) • (fF i * fF j * fF i))
    (hee : ∀ {i j}, i.val + 1 < j.val ∨ j.val + 1 < i.val → fE i * fE j = fE j * fE i)
    (hff : ∀ {i j}, i.val + 1 < j.val ∨ j.val + 1 < i.val → fF i * fF j = fF j * fF i) :
    DotAlgRing R u S →ₐ[R] A :=
  lift (u := u) (fun ν : S ↦ fIdemp ν.val) fE fF
    (fun ν ν' ↦ by rw [hidemp_mul]; simp only [Subtype.ext_iff])
    (by rw [Finset.sum_coe_sort S fIdemp]; exact hsum_idemp)
    (fun i ν ↦ by
      rw [he_idemp]
      split_ifs with h
      · rfl
      · rw [hzero _ h, zero_mul])
    (fun i ν ↦ by
      have h := he_idemp i (ν.val - simpleRoot i)
      rw [sub_add_cancel] at h
      rw [← h]
      split_ifs with h'
      · rfl
      · rw [hzero _ h', mul_zero])
    (fun i ν ↦ by
      rw [hf_idemp]
      split_ifs with h
      · rfl
      · rw [hzero _ h, zero_mul])
    (fun i ν ↦ by
      have h := hf_idemp i (ν.val + simpleRoot i)
      rw [add_sub_cancel_right] at h
      rw [← h]
      split_ifs with h'
      · rfl
      · rw [hzero _ h', mul_zero])
    (fun i ↦ by
      rw [hef_same, Finset.sum_coe_sort S fun ν ↦ ringQInt u (weightPairing ν i) • fIdemp ν])
    hef_ne hserre_e hserre_f hee hff

variable {A : Type*} [Ring A] [Algebra R A]

/-- `liftWeight` sends $\mathbf{1}_\nu$ to the prescribed idempotent, for every weight $\nu$. -/
@[simp]
theorem liftWeight_weightIdemp (fIdemp : GlWeight m → A) (fE fF : Fin (m - 1) → A)
    (h0 : ∀ ν ∉ S, fIdemp ν = 0) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (ν : GlWeight m) :
    liftWeight (u := u) fIdemp fE fF h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (weightIdemp u ν) =
      fIdemp ν := by
  by_cases h : ν ∈ S
  · rw [weightIdemp_of_mem h, liftWeight, lift_idemp]
  · rw [weightIdemp_of_notMem h, map_zero, h0 ν h]

/-- `liftWeight` sends the generator $\mathbf{1}_\nu$, $\nu \in S$, to the prescribed idempotent. -/
@[simp]
theorem liftWeight_idemp (fIdemp : GlWeight m → A) (fE fF : Fin (m - 1) → A)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (ν : S) :
    liftWeight (u := u) fIdemp fE fF h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (idemp u ν) =
      fIdemp ν.val := by
  rw [liftWeight, lift_idemp]

/-- `liftWeight` sends $E_i$ to the prescribed element. -/
@[simp]
theorem liftWeight_genE (fIdemp : GlWeight m → A) (fE fF : Fin (m - 1) → A)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (i : Fin (m - 1)) :
    liftWeight (u := u) (S := S) fIdemp fE fF h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (genE u i) =
      fE i := by
  rw [liftWeight, lift_genE]

/-- `liftWeight` sends $F_i$ to the prescribed element. -/
@[simp]
theorem liftWeight_genF (fIdemp : GlWeight m → A) (fE fF : Fin (m - 1) → A)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (i : Fin (m - 1)) :
    liftWeight (u := u) (S := S) fIdemp fE fF h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (genF u i) =
      fF i := by
  rw [liftWeight, lift_genF]

end WeightIdemp

/-! ### Functions of the weight in the idempotent algebra -/

section OfWeightFun

/-- The algebra map $c \mapsto \sum_{\nu \in S} c(\nu) \mathbf{1}_\nu$ from functions on weights
to the idempotent algebra `DotAlgRing R u S`. -/
def ofWeightFun (u : Rˣ) : (GlWeight m → R) →ₐ[R] DotAlgRing R u S :=
  AlgHom.ofLinearMap (∑ ν ∈ S, (LinearMap.proj ν).smulRight (weightIdemp u ν))
    (by simp [sum_weightIdemp])
    (fun c d ↦ by
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        Pi.mul_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
        weightIdemp_mul_weightIdemp, smul_ite, smul_zero]
      exact Finset.sum_congr rfl fun ν hν ↦ by simp [hν])

/-- `ofWeightFun u c` is the sum $\sum_{\nu \in S} c(\nu) \mathbf{1}_\nu$. -/
theorem ofWeightFun_apply (c : GlWeight m → R) :
    ofWeightFun (S := S) u c = ∑ ν ∈ S, c ν • weightIdemp u ν := by
  simp [ofWeightFun]

/-- $\bigl(\sum_\mu c(\mu) \mathbf{1}_\mu\bigr) \mathbf{1}_\nu = c(\nu) \mathbf{1}_\nu$. -/
theorem ofWeightFun_mul_weightIdemp (c : GlWeight m → R) (ν : GlWeight m) :
    ofWeightFun (S := S) u c * weightIdemp u ν = c ν • weightIdemp u ν := by
  by_cases hν : ν ∈ S
  · simp [ofWeightFun_apply, Finset.sum_mul, weightIdemp_mul_weightIdemp, hν]
  · rw [weightIdemp_of_notMem hν, mul_zero, smul_zero]

/-- $\mathbf{1}_\nu \bigl(\sum_\mu c(\mu) \mathbf{1}_\mu\bigr) = c(\nu) \mathbf{1}_\nu$. -/
theorem weightIdemp_mul_ofWeightFun (c : GlWeight m → R) (ν : GlWeight m) :
    weightIdemp u ν * ofWeightFun (S := S) u c = c ν • weightIdemp u ν := by
  by_cases hν : ν ∈ S
  · simp [ofWeightFun_apply, Finset.mul_sum, weightIdemp_mul_weightIdemp, hν]
  · rw [weightIdemp_of_notMem hν, zero_mul, smul_zero]

/-- Two elements with the same products with every idempotent $\mathbf{1}_\nu$ are equal. -/
theorem eq_of_mul_weightIdemp_eq {a b : DotAlgRing R u S}
    (h : ∀ ν, a * weightIdemp u ν = b * weightIdemp u ν) : a = b := by
  rw [← mul_one a, ← mul_one b, ← sum_weightIdemp, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ h ν

/-- $E_i \sum_\nu c(\nu) \mathbf{1}_\nu =
\bigl(\sum_\nu c(\nu - \alpha_i) \mathbf{1}_\nu\bigr) E_i$. -/
theorem genE_mul_ofWeightFun (i : Fin (m - 1)) (c : GlWeight m → R) :
    genE (S := S) u i * ofWeightFun u c =
      ofWeightFun u (fun ν ↦ c (ν - simpleRoot i)) * genE u i :=
  eq_of_mul_weightIdemp_eq fun ν ↦ by
    rw [mul_assoc, ofWeightFun_mul_weightIdemp, mul_smul_comm, mul_assoc, genE_mul_weightIdemp,
      ← mul_assoc, ofWeightFun_mul_weightIdemp, smul_mul_assoc, add_sub_cancel_right]

/-- $F_i \sum_\nu c(\nu) \mathbf{1}_\nu =
\bigl(\sum_\nu c(\nu + \alpha_i) \mathbf{1}_\nu\bigr) F_i$. -/
theorem genF_mul_ofWeightFun (i : Fin (m - 1)) (c : GlWeight m → R) :
    genF (S := S) u i * ofWeightFun u c =
      ofWeightFun u (fun ν ↦ c (ν + simpleRoot i)) * genF u i :=
  eq_of_mul_weightIdemp_eq fun ν ↦ by
    rw [mul_assoc, ofWeightFun_mul_weightIdemp, mul_smul_comm, mul_assoc, genF_mul_weightIdemp,
      ← mul_assoc, ofWeightFun_mul_weightIdemp, smul_mul_assoc, sub_add_cancel]

end OfWeightFun

/-! ### The elements $K_i^{\pm 1}$ and the relations of $U_q(\mathfrak{sl}_n)$ -/

section GenK

variable {K : Type u} [Field K] {u : Kˣ} {S : Finset (GlWeight m)}

/-- The element $K_i = \sum_{\nu \in S} u^{\langle \nu, \alpha_i^\vee \rangle} \mathbf{1}_\nu$ of
the idempotent algebra. -/
@[expose] def genK (u : Kˣ) (i : Fin (m - 1)) : DotAlgRing K u S :=
  ofWeightFun u fun ν ↦ (u : K) ^ weightPairing ν i

/-- The element
$K_i^{-1} = \sum_{\nu \in S} u^{-\langle \nu, \alpha_i^\vee \rangle} \mathbf{1}_\nu$ of the
idempotent algebra. -/
@[expose] def genKInv (u : Kˣ) (i : Fin (m - 1)) : DotAlgRing K u S :=
  ofWeightFun u fun ν ↦ (u : K) ^ (-weightPairing ν i)

/-- $K_i K_i^{-1} = 1$. -/
theorem genK_mul_genKInv (i : Fin (m - 1)) : genK (S := S) u i * genKInv u i = 1 := by
  rw [genK, genKInv, ← map_mul, ← map_one (ofWeightFun u)]
  exact congrArg _ (funext fun ν ↦ by simp [zpow_neg, zpow_ne_zero _ u.ne_zero])

/-- $K_i^{-1} K_j^{-1} = K_j^{-1} K_i^{-1}$. -/
theorem genKInv_mul_genKInv_comm (i j : Fin (m - 1)) :
    genKInv (S := S) u i * genKInv u j = genKInv u j * genKInv u i :=
  ((Commute.all _ _).map (ofWeightFun u)).eq

/-- $K_i^{-1} K_i = 1$. -/
theorem genKInv_mul_genK (i : Fin (m - 1)) : genKInv (S := S) u i * genK u i = 1 :=
  (((Commute.all _ _).map (ofWeightFun u)).eq).trans (genK_mul_genKInv i)

/-- $K_i^{-1} F_j = u^{\langle \alpha_j, \alpha_i^\vee \rangle} F_j K_i^{-1}$. -/
theorem genKInv_mul_genF (i j : Fin (m - 1)) :
    genKInv (S := S) u i * genF u j =
      ((u : K) ^ weightPairing (simpleRoot j) i) • (genF u j * genKInv u i) := by
  rw [genKInv, genF_mul_ofWeightFun, ← smul_mul_assoc, ← map_smul]
  congr 2; funext ν
  simp only [Pi.smul_apply, smul_eq_mul, weightPairing_add,
    ← zpow_add₀ u.ne_zero]
  congr 1; ring

/-- $K_i^{-1} E_j = u^{-\langle \alpha_j, \alpha_i^\vee \rangle} E_j K_i^{-1}$. -/
theorem genKInv_mul_genE (i j : Fin (m - 1)) :
    genKInv (S := S) u i * genE u j =
      ((u : K) ^ (-weightPairing (simpleRoot j) i)) • (genE u j * genKInv u i) := by
  rw [genKInv, genE_mul_ofWeightFun, ← smul_mul_assoc, ← map_smul]
  congr 2; funext ν
  simp only [Pi.smul_apply, smul_eq_mul, weightPairing_sub,
    ← zpow_add₀ u.ne_zero]
  congr 1; ring

/-- $F_i E_i - E_i F_i = (K_i^{-1} - K_i) / (u - u^{-1})$. -/
theorem genF_mul_genE_sub (hq : (u : K) - (u : K)⁻¹ ≠ 0) (i : Fin (m - 1)) :
    genF (S := S) u i * genE u i - genE u i * genF u i =
      ((u : K) - (u : K)⁻¹)⁻¹ • (genKInv u i - genK u i) := by
  rw [← neg_sub, genE_mul_genF_sub, genKInv, genK, ← map_sub, ← map_smul, ofWeightFun_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← neg_smul, ringQInt_eq_quantumInteger u hq, quantumInteger_def]
  congr 1
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

end GenK

/-! ### Triangular straightening -/

section Triangular

/-- Word of `genF` generators. -/
def wordF (u : Rˣ) (w : List (Fin (m - 1))) : DotAlgRing R u S :=
  (w.map (genF u)).prod

/-- Word of `genE` generators. -/
def wordE (u : Rˣ) (w : List (Fin (m - 1))) : DotAlgRing R u S :=
  (w.map (genE u)).prod

/-- The empty word in the $F_i$ is $1$. -/
@[simp]
theorem wordF_nil (u : Rˣ) : wordF (R := R) (S := S) u [] = 1 := by simp [wordF]

/-- A word in the $F_i$ is the product of its letters. -/
@[simp]
theorem wordF_cons (u : Rˣ) (i : Fin (m - 1)) (l : List (Fin (m - 1))) :
    wordF (R := R) (S := S) u (i :: l) = genF u i * wordF u l := by simp [wordF]

/-- The empty word in the $E_i$ is $1$. -/
@[simp]
theorem wordE_nil (u : Rˣ) : wordE (R := R) (S := S) u [] = 1 := by simp [wordE]

/-- A word in the $E_i$ is the product of its letters. -/
@[simp]
theorem wordE_cons (u : Rˣ) (i : Fin (m - 1)) (l : List (Fin (m - 1))) :
    wordE (R := R) (S := S) u (i :: l) = genE u i * wordE u l := by simp [wordE]

/-- A word $E_{i_1} \cdots E_{i_k}$ raises weights by $\alpha_{i_1} + \dots + \alpha_{i_k}$. -/
theorem wordE_mul_weightIdemp (w : List (Fin (m - 1))) (ν : GlWeight m) :
    wordE (R := R) (S := S) u w * weightIdemp u ν =
      weightIdemp u (ν + (w.map simpleRoot).sum) * wordE u w := by
  induction w generalizing ν with
  | nil => simp
  | cons i w ih =>
    rw [wordE_cons, mul_assoc, ih, ← mul_assoc, genE_mul_weightIdemp, mul_assoc, List.map_cons,
      List.sum_cons, add_comm (simpleRoot i), add_assoc]

/-- A word $F_{i_1} \cdots F_{i_k}$ lowers weights by $\alpha_{i_1} + \dots + \alpha_{i_k}$. -/
theorem wordF_mul_weightIdemp (w : List (Fin (m - 1))) (ν : GlWeight m) :
    wordF (R := R) (S := S) u w * weightIdemp u ν =
      weightIdemp u (ν - (w.map simpleRoot).sum) * wordF u w := by
  induction w generalizing ν with
  | nil => simp
  | cons i w ih =>
    rw [wordF_cons, mul_assoc, ih, ← mul_assoc, genF_mul_weightIdemp, mul_assoc, List.map_cons,
      List.sum_cons, add_comm (simpleRoot i), sub_add_eq_sub_sub]

/-- $\mathbf{1}_\lambda F_{i_1} \cdots F_{i_k} \mathbf{1}_\mu = 0$ unless
$\lambda = \mu - \alpha_{i_1} - \dots - \alpha_{i_k}$. -/
theorem weightIdemp_mul_wordF_mul_weightIdemp_of_ne {lam μ : GlWeight m}
    (w : List (Fin (m - 1))) (h : lam ≠ μ - (w.map simpleRoot).sum) :
    weightIdemp (R := R) (S := S) u lam * wordF u w * weightIdemp u μ = 0 := by
  rw [mul_assoc, wordF_mul_weightIdemp, ← mul_assoc, weightIdemp_mul_weightIdemp, ite_eq_right h,
    zero_mul]

private theorem exists_weightHeight_sub_le (S : Finset (GlWeight m)) :
    ∃ B : ℕ, ∀ ν ∈ S, ∀ ν' ∈ S, weightHeight ν' - weightHeight ν ≤ B := by
  refine ⟨2 * S.sup fun ν ↦ (weightHeight ν).natAbs, fun ν hν ν' hν' ↦ ?_⟩
  have h : (weightHeight ν).natAbs ≤ _ := Finset.le_sup (f := fun ν ↦ (weightHeight ν).natAbs) hν
  have h' : (weightHeight ν').natAbs ≤ _ :=
    Finset.le_sup (f := fun ν ↦ (weightHeight ν).natAbs) hν'
  omega

variable {B : ℕ}

private theorem wordE_mul_weightIdemp_eq_zero
    (hB : ∀ ν ∈ S, ∀ ν' ∈ S, weightHeight ν' - weightHeight ν ≤ B)
    {w : List (Fin (m - 1))} (hw : B < w.length) (ν : GlWeight m) :
    wordE (R := R) (S := S) u w * weightIdemp u ν = 0 := by
  by_cases hν : ν ∈ S
  · rw [wordE_mul_weightIdemp, weightIdemp_of_notMem, zero_mul]
    intro h
    have := hB ν hν _ h
    rw [weightHeight_add, weightHeight_sum_map_simpleRoot] at this
    omega
  · rw [weightIdemp_of_notMem hν, mul_zero]

private theorem wordF_mul_weightIdemp_eq_zero
    (hB : ∀ ν ∈ S, ∀ ν' ∈ S, weightHeight ν' - weightHeight ν ≤ B)
    {w : List (Fin (m - 1))} (hw : B < w.length) (ν : GlWeight m) :
    wordF (R := R) (S := S) u w * weightIdemp u ν = 0 := by
  by_cases hν : ν ∈ S
  · rw [wordF_mul_weightIdemp, weightIdemp_of_notMem, zero_mul]
    intro h
    have := hB _ h ν hν
    rw [weightHeight_sub, weightHeight_sum_map_simpleRoot] at this
    omega
  · rw [weightIdemp_of_notMem hν, mul_zero]

/-- The monomials $F_{w} E_{w'} \mathbf{1}_\nu$ with both words of length at most `B`. -/
private def boundedMonomials (R : Type u) [CommRing R] (u : Rˣ) (S : Finset (GlWeight m))
    (B : ℕ) : Set (DotAlgRing R u S) :=
  {x | ∃ (wf we : List (Fin (m - 1))) (ν : S),
    wf.length ≤ B ∧ we.length ≤ B ∧ x = wordF u wf * wordE u we * idemp u ν}

/-- Every monomial $F_w E_{w'} \mathbf{1}_\nu$ lies in the span of the bounded ones: it vanishes
when one of the words is longer than the height bound. -/
private theorem wordF_mul_wordE_mul_weightIdemp_mem
    (hB : ∀ ν ∈ S, ∀ ν' ∈ S, weightHeight ν' - weightHeight ν ≤ B)
    (wf we : List (Fin (m - 1))) (ν : GlWeight m) :
    wordF u wf * wordE u we * weightIdemp u ν ∈ Submodule.span R (boundedMonomials R u S B) := by
  by_cases hwe : B < we.length
  · rw [mul_assoc, wordE_mul_weightIdemp_eq_zero hB hwe, mul_zero]
    exact zero_mem _
  by_cases hwf : B < wf.length
  · rw [mul_assoc, wordE_mul_weightIdemp, ← mul_assoc, wordF_mul_weightIdemp_eq_zero hB hwf,
      zero_mul]
    exact zero_mem _
  by_cases hν : ν ∈ S
  · exact Submodule.subset_span
      ⟨wf, we, ⟨ν, hν⟩, not_lt.mp hwf, not_lt.mp hwe, by rw [weightIdemp_of_mem hν]⟩
  · rw [weightIdemp_of_notMem hν, mul_zero]
    exact zero_mem _

/-- To show that left multiplication by `a` preserves the span of a set, it suffices to check
the elements of the set. -/
private theorem mul_mem_span_of_forall {A : Type*} [Semiring A] [Algebra R A] {s : Set A} {a : A}
    (h : ∀ g ∈ s, a * g ∈ Submodule.span R s) {x : A} (hx : x ∈ Submodule.span R s) :
    a * x ∈ Submodule.span R s :=
  (Submodule.span_le.mpr h :
    Submodule.span R s ≤ (Submodule.span R s).comap (LinearMap.mulLeft R a)) hx

private theorem weightIdemp_mul_mem
    (hB : ∀ ν ∈ S, ∀ ν' ∈ S, weightHeight ν' - weightHeight ν ≤ B) (μ : GlWeight m)
    {x : DotAlgRing R u S} (hx : x ∈ Submodule.span R (boundedMonomials R u S B)) :
    weightIdemp u μ * x ∈ Submodule.span R (boundedMonomials R u S B) := by
  refine mul_mem_span_of_forall ?_ hx
  rintro _ ⟨wf, we, ν, -, -, rfl⟩
  have hF := wordF_mul_weightIdemp (R := R) (S := S) (u := u) wf (μ + (wf.map simpleRoot).sum)
  have hE := wordE_mul_weightIdemp (R := R) (S := S) (u := u) we
    (μ + (wf.map simpleRoot).sum - (we.map simpleRoot).sum)
  rw [add_sub_cancel_right] at hF
  rw [sub_add_cancel] at hE
  rw [← mul_assoc, ← mul_assoc, ← hF, mul_assoc (wordF u wf), ← hE, ← mul_assoc, mul_assoc,
    ← weightIdemp_coe, weightIdemp_mul_weightIdemp]
  split_ifs
  · exact wordF_mul_wordE_mul_weightIdemp_mem hB wf we _
  · rw [mul_zero]
    exact zero_mem _

private theorem genF_mul_mem
    (hB : ∀ ν ∈ S, ∀ ν' ∈ S, weightHeight ν' - weightHeight ν ≤ B) (i : Fin (m - 1))
    {x : DotAlgRing R u S} (hx : x ∈ Submodule.span R (boundedMonomials R u S B)) :
    genF u i * x ∈ Submodule.span R (boundedMonomials R u S B) := by
  refine mul_mem_span_of_forall ?_ hx
  rintro _ ⟨wf, we, ν, -, -, rfl⟩
  rw [← mul_assoc, ← mul_assoc, ← wordF_cons, ← weightIdemp_coe]
  exact wordF_mul_wordE_mul_weightIdemp_mem hB (i :: wf) we ν

/-- Moving $E_i$ to the right of a word in the $F_j$ using $E_i F_j = F_j E_i$ for $i \ne j$ and
$E_i F_i = F_i E_i + \sum_\mu [\langle \mu, \alpha_i^\vee \rangle]_u \mathbf{1}_\mu$. -/
private theorem genE_mul_mem
    (hB : ∀ ν ∈ S, ∀ ν' ∈ S, weightHeight ν' - weightHeight ν ≤ B) (i : Fin (m - 1))
    {x : DotAlgRing R u S} (hx : x ∈ Submodule.span R (boundedMonomials R u S B)) :
    genE u i * x ∈ Submodule.span R (boundedMonomials R u S B) := by
  refine mul_mem_span_of_forall ?_ hx
  rintro _ ⟨wf, we, ν, -, -, rfl⟩
  rw [← weightIdemp_coe]
  induction wf with
  | nil =>
    rw [wordF_nil, one_mul, ← mul_assoc, ← wordE_cons, ← one_mul (wordE u (i :: we)), ← wordF_nil]
    exact wordF_mul_wordE_mul_weightIdemp_mem hB [] (i :: we) ν
  | cons j l ih =>
    rw [wordF_cons, mul_assoc (genF u j), mul_assoc (genF u j), ← mul_assoc (genE u i)]
    by_cases hij : i = j
    · subst hij
      rw [← sub_add_cancel (genE u i * genF u i) (genF u i * genE u i), genE_mul_genF_sub,
        add_mul, Finset.sum_mul, mul_assoc (genF u i)]
      refine add_mem (sum_mem fun μ _ ↦ ?_) (genF_mul_mem hB i ih)
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _
        (weightIdemp_mul_mem hB μ (wordF_mul_wordE_mul_weightIdemp_mem hB l we ν))
    · rw [ef_comm_ne hij, mul_assoc]
      exact genF_mul_mem hB j ih

private theorem span_boundedMonomials_eq_top
    (hB : ∀ ν ∈ S, ∀ ν' ∈ S, weightHeight ν' - weightHeight ν ≤ B) :
    Submodule.span R (boundedMonomials R u S B) = ⊤ := by
  have hone : (1 : DotAlgRing R u S) ∈ Submodule.span R (boundedMonomials R u S B) := by
    rw [← sum_weightIdemp (u := u)]
    exact sum_mem fun ν _ ↦ by simpa using wordF_mul_wordE_mul_weightIdemp_mem hB [] [] ν
  have hmul : ∀ x y : DotAlgRing R u S, y ∈ Submodule.span R (boundedMonomials R u S B) →
      x * y ∈ Submodule.span R (boundedMonomials R u S B) := by
    intro x
    induction x using induction_on with
    | algebraMap r => exact fun y hy ↦ by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r hy
    | idemp ν => exact fun y hy ↦ by rw [← weightIdemp_coe]; exact weightIdemp_mul_mem hB ν hy
    | genE i => exact fun y hy ↦ genE_mul_mem hB i hy
    | genF i => exact fun y hy ↦ genF_mul_mem hB i hy
    | add a b ha hb => exact fun y hy ↦ by rw [add_mul]; exact add_mem (ha y hy) (hb y hy)
    | mul a b ha hb => exact fun y hy ↦ by rw [mul_assoc]; exact ha _ (hb y hy)
  exact eq_top_iff.mpr fun x _ ↦ by simpa using hmul x 1 hone

/-- Triangular straightening: `DotAlgRing R u S` is spanned over `R` by products
`wordF u wf * wordE u we * idemp u ν`. -/
theorem span_wordF_wordE_idemp_eq_top (R : Type u) [CommRing R] (u : Rˣ) {m : ℕ}
    (S : Finset (GlWeight m)) :
    Submodule.span R {x : DotAlgRing R u S |
      ∃ (wf we : List (Fin (m - 1))) (ν : S), x = wordF u wf * wordE u we * idemp u ν} = ⊤ := by
  obtain ⟨B, hB⟩ := exists_weightHeight_sub_le S
  refine top_le_iff.mp ((span_boundedMonomials_eq_top (R := R) (u := u) hB).ge.trans
    (Submodule.span_mono ?_))
  rintro y ⟨wf, we, ν, -, -, hy⟩
  exact ⟨wf, we, ν, hy⟩

/-- `DotAlgRing R u S` is a finite `R`-module: it is spanned by the products
`wordF u wf * wordE u we * idemp u ν` with both words of bounded length, since a word longer than
the largest difference of heights of weights of `S` acts by zero. -/
theorem moduleFinite (R : Type u) [CommRing R] (u : Rˣ) {m : ℕ} (S : Finset (GlWeight m)) :
    Module.Finite R (DotAlgRing R u S) := by
  obtain ⟨B, hB⟩ := exists_weightHeight_sub_le S
  refine Module.Finite.of_fg_top ?_
  rw [← span_boundedMonomials_eq_top (R := R) (u := u) hB]
  refine Submodule.fg_span (Set.Finite.subset
    (((List.finite_length_le (Fin (m - 1)) B).prod ((List.finite_length_le (Fin (m - 1)) B).prod
      (Set.finite_univ (α := S)))).image fun p ↦
        wordF u p.fst * wordE u p.snd.fst * idemp u p.snd.snd) ?_)
  rintro _ ⟨wf, we, ν, hwf, hwe, rfl⟩
  exact ⟨(wf, we, ν), ⟨hwf, hwe, Set.mem_univ ν⟩, rfl⟩

end Triangular

end DotAlgRing

end DotAlgRingSection

end Papers.arxiv_1210_6437
