module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav S. Zub, "Orbitron. Part I. Stable
   orbital motion of magnetic dipole in the field of permanent magnets", arXiv:1205.4203 (v1),
   https://arxiv.org/abs/1205.4203. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Orbitron Phase Space, Geometric Invariants, and $SO(2)$ Symmetry

This module defines the 12-dimensional Orbitron phase space
$P = \mathbb{R}^3_x \times \mathbb{R}^3_p \times \mathbb{R}^3_\nu \times \mathbb{R}^3_n$
(`(1)`), the axisymmetric geometric invariants `(6)` (`r`, `e_r`, `c'`, `c''`, `c'''`) and
perpendicular projector `P_⊥^e` (`(7)`), and the isometric $SO(2) \cong \text{Circle}$ rotational
symmetry around $e_z$ (`(18)`) from Stanislav S. Zub, *"Orbitron. Part I. Stable orbital motion of
magnetic dipole in the field of permanent magnets"* (`arXiv:1205.4203v1`).
-/

namespace Papers.arxiv_1205_4203

public section

open PaperLib
open scoped Matrix

/-- The 12-dimensional Orbitron phase space
$P = \mathbb{R}^3_x \times \mathbb{R}^3_p \times \mathbb{R}^3_\nu \times \mathbb{R}^3_n$
of equation `(1)`, modeled canonically as `EuclideanSpace ℝ (Fin 12)`. -/
abbrev PhaseSpace : Type := EuclideanSpace ℝ (Fin 12)

/-- Standard 3D basis vector $\vec{e}_1 = (1, 0, 0)$. -/
@[expose] def e1 : Fin 3 → ℝ := Pi.single 0 1
theorem e1_def : e1 = Pi.single (0 : Fin 3) (1 : ℝ) := rfl
@[simp] theorem e1_apply (i : Fin 3) : e1 i = if i = 0 then 1 else 0 := by
  simp only [e1, Pi.single_apply]

/-- Standard 3D basis vector $\vec{e}_2 = (0, 1, 0)$. -/
@[expose] def e2 : Fin 3 → ℝ := Pi.single 1 1
theorem e2_def : e2 = Pi.single (1 : Fin 3) (1 : ℝ) := rfl
@[simp] theorem e2_apply (i : Fin 3) : e2 i = if i = 1 then 1 else 0 := by
  simp only [e2, Pi.single_apply]

/-- Standard 3D basis vector $\vec{e}_3 = \vec{e}_z = (0, 0, 1)$. -/
@[expose] def e3 : Fin 3 → ℝ := Pi.single 2 1
theorem e3_def : e3 = Pi.single (2 : Fin 3) (1 : ℝ) := rfl
@[simp] theorem e3_apply (i : Fin 3) : e3 i = if i = 2 then 1 else 0 := by
  simp only [e3, Pi.single_apply]

/-- Index embedding for position coordinates $x_i$ ($0 \le i < 3$). -/
@[expose] def xIdx (i : Fin 3) : Fin 12 := ⟨i.1, by omega⟩
theorem xIdx_def (i : Fin 3) : xIdx i = ⟨i.1, by omega⟩ := rfl
@[simp] theorem xIdx_val (i : Fin 3) : (xIdx i).1 = i.1 := rfl
theorem xIdx_apply (i : Fin 3) : xIdx i = ⟨i.1, by omega⟩ := rfl

/-- Index embedding for orbital momentum coordinates $p_i$ ($3 \le 3+i < 6$). -/
@[expose] def pIdx (i : Fin 3) : Fin 12 := ⟨3 + i.1, by omega⟩
theorem pIdx_def (i : Fin 3) : pIdx i = ⟨3 + i.1, by omega⟩ := rfl
@[simp] theorem pIdx_val (i : Fin 3) : (pIdx i).1 = 3 + i.1 := rfl
theorem pIdx_apply (i : Fin 3) : pIdx i = ⟨3 + i.1, by omega⟩ := rfl

/-- Index embedding for dipole axis unit vector coordinates $\nu_i$ ($6 \le 6+i < 9$). -/
@[expose] def nuIdx (i : Fin 3) : Fin 12 := ⟨6 + i.1, by omega⟩
theorem nuIdx_def (i : Fin 3) : nuIdx i = ⟨6 + i.1, by omega⟩ := rfl
@[simp] theorem nuIdx_val (i : Fin 3) : (nuIdx i).1 = 6 + i.1 := rfl
theorem nuIdx_apply (i : Fin 3) : nuIdx i = ⟨6 + i.1, by omega⟩ := rfl

/-- Index embedding for intrinsic angular momentum coordinates $n_i$ ($9 \le 9+i < 12$). -/
@[expose] def nIdx (i : Fin 3) : Fin 12 := ⟨9 + i.1, by omega⟩
theorem nIdx_def (i : Fin 3) : nIdx i = ⟨9 + i.1, by omega⟩ := rfl
@[simp] theorem nIdx_val (i : Fin 3) : (nIdx i).1 = 9 + i.1 := rfl
theorem nIdx_apply (i : Fin 3) : nIdx i = ⟨9 + i.1, by omega⟩ := rfl

/-- Position coordinate block $\vec{x} \in \mathbb{R}^3$ on `Fin 12 → ℝ`. -/
@[expose] def xCoord : (Fin 12 → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toFun u i := u (xIdx i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (xIdx i)
theorem xCoord_def (u : Fin 12 → ℝ) : xCoord u = fun i ↦ u (xIdx i) := rfl
@[simp] theorem xCoord_apply (u : Fin 12 → ℝ) (i : Fin 3) : xCoord u i = u (xIdx i) := rfl

/-- Momentum coordinate block $\vec{p} \in \mathbb{R}^3$ on `Fin 12 → ℝ`. -/
@[expose] def pCoord : (Fin 12 → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toFun u i := u (pIdx i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (pIdx i)
theorem pCoord_def (u : Fin 12 → ℝ) : pCoord u = fun i ↦ u (pIdx i) := rfl
@[simp] theorem pCoord_apply (u : Fin 12 → ℝ) (i : Fin 3) : pCoord u i = u (pIdx i) := rfl

/-- Dipole axis coordinate block $\vec{\nu} \in \mathbb{R}^3$ on `Fin 12 → ℝ`. -/
@[expose] def nuCoord : (Fin 12 → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toFun u i := u (nuIdx i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (nuIdx i)
theorem nuCoord_def (u : Fin 12 → ℝ) : nuCoord u = fun i ↦ u (nuIdx i) := rfl
@[simp] theorem nuCoord_apply (u : Fin 12 → ℝ) (i : Fin 3) : nuCoord u i = u (nuIdx i) := rfl

/-- Spin coordinate block $\vec{n} \in \mathbb{R}^3$ on `Fin 12 → ℝ`. -/
@[expose] def nCoord : (Fin 12 → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toFun u i := u (nIdx i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (nIdx i)
theorem nCoord_def (u : Fin 12 → ℝ) : nCoord u = fun i ↦ u (nIdx i) := rfl
@[simp] theorem nCoord_apply (u : Fin 12 → ℝ) (i : Fin 3) : nCoord u i = u (nIdx i) := rfl

/-- Position vector $\vec{x}(z) \in \mathbb{R}^3$ as a `ContinuousLinearMap` on `PhaseSpace`. -/
@[expose] noncomputable def xVec : PhaseSpace →L[ℝ] (Fin 3 → ℝ) :=
  xCoord.comp (EuclideanSpace.equiv (Fin 12) ℝ).toContinuousLinearMap
theorem xVec_def :
    xVec = xCoord.comp (EuclideanSpace.equiv (Fin 12) ℝ).toContinuousLinearMap := rfl
@[simp] theorem xVec_apply (z : PhaseSpace) (i : Fin 3) : xVec z i = z (xIdx i) := rfl

/-- Orbital momentum $\vec{p}(z) \in \mathbb{R}^3$ as a `ContinuousLinearMap` on `PhaseSpace`. -/
@[expose] noncomputable def pVec : PhaseSpace →L[ℝ] (Fin 3 → ℝ) :=
  pCoord.comp (EuclideanSpace.equiv (Fin 12) ℝ).toContinuousLinearMap
theorem pVec_def :
    pVec = pCoord.comp (EuclideanSpace.equiv (Fin 12) ℝ).toContinuousLinearMap := rfl
@[simp] theorem pVec_apply (z : PhaseSpace) (i : Fin 3) : pVec z i = z (pIdx i) := rfl

/-- Dipole axis vector $\vec{\nu}(z) \in \mathbb{R}^3$ as a `ContinuousLinearMap`
on `PhaseSpace`. -/
@[expose] noncomputable def nuVec : PhaseSpace →L[ℝ] (Fin 3 → ℝ) :=
  nuCoord.comp (EuclideanSpace.equiv (Fin 12) ℝ).toContinuousLinearMap
theorem nuVec_def :
    nuVec = nuCoord.comp (EuclideanSpace.equiv (Fin 12) ℝ).toContinuousLinearMap := rfl
@[simp] theorem nuVec_apply (z : PhaseSpace) (i : Fin 3) : nuVec z i = z (nuIdx i) := rfl

/-- Intrinsic angular momentum $\vec{n}(z) \in \mathbb{R}^3$ as a `ContinuousLinearMap`
on `PhaseSpace`. -/
@[expose] noncomputable def nVec : PhaseSpace →L[ℝ] (Fin 3 → ℝ) :=
  nCoord.comp (EuclideanSpace.equiv (Fin 12) ℝ).toContinuousLinearMap
theorem nVec_def :
    nVec = nCoord.comp (EuclideanSpace.equiv (Fin 12) ℝ).toContinuousLinearMap := rfl
@[simp] theorem nVec_apply (z : PhaseSpace) (i : Fin 3) : nVec z i = z (nIdx i) := rfl

/-- Assemble four 3-vectors $(x, p, \nu, n)$ into `Fin 12 → ℝ`. -/
@[expose] def mkCoord12 (x p nu n : Fin 3 → ℝ) : Fin 12 → ℝ :=
  fun k ↦
    if h0 : k.1 < 3 then x ⟨k.1, h0⟩
    else if h1 : k.1 < 6 then p ⟨k.1 - 3, by omega⟩
    else if h2 : k.1 < 9 then nu ⟨k.1 - 6, by omega⟩
    else n ⟨k.1 - 9, by omega⟩

theorem mkCoord12_def (x p nu n : Fin 3 → ℝ) :
    mkCoord12 x p nu n = fun k ↦
      if h0 : k.1 < 3 then x ⟨k.1, h0⟩
      else if h1 : k.1 < 6 then p ⟨k.1 - 3, by omega⟩
      else if h2 : k.1 < 9 then nu ⟨k.1 - 6, by omega⟩
      else n ⟨k.1 - 9, by omega⟩ := rfl

@[simp] theorem mkCoord12_apply_x (x p nu n : Fin 3 → ℝ) (i : Fin 3) :
    mkCoord12 x p nu n (xIdx i) = x i := by
  simp [mkCoord12, xIdx, i.isLt]

@[simp] theorem mkCoord12_apply_p (x p nu n : Fin 3 → ℝ) (i : Fin 3) :
    mkCoord12 x p nu n (pIdx i) = p i := by
  have hi : ¬ (3 + i.1 < 3) := by omega
  have hi6 : 3 + i.1 < 6 := by omega
  simp [mkCoord12, pIdx, hi, hi6]

@[simp] theorem mkCoord12_apply_nu (x p nu n : Fin 3 → ℝ) (i : Fin 3) :
    mkCoord12 x p nu n (nuIdx i) = nu i := by
  have hi3 : ¬ (6 + i.1 < 3) := by omega
  have hi6 : ¬ (6 + i.1 < 6) := by omega
  have hi9 : 6 + i.1 < 9 := by omega
  simp [mkCoord12, nuIdx, hi3, hi6, hi9]

@[simp] theorem mkCoord12_apply_n (x p nu n : Fin 3 → ℝ) (i : Fin 3) :
    mkCoord12 x p nu n (nIdx i) = n i := by
  have hi3 : ¬ (9 + i.1 < 3) := by omega
  have hi6 : ¬ (9 + i.1 < 6) := by omega
  have hi9 : ¬ (9 + i.1 < 9) := by omega
  simp [mkCoord12, nIdx, hi3, hi6, hi9]

@[simp] theorem xCoord_mkCoord12 (x p nu n : Fin 3 → ℝ) :
    xCoord (mkCoord12 x p nu n) = x := by
  ext i; simp

@[simp] theorem pCoord_mkCoord12 (x p nu n : Fin 3 → ℝ) :
    pCoord (mkCoord12 x p nu n) = p := by
  ext i; simp

@[simp] theorem nuCoord_mkCoord12 (x p nu n : Fin 3 → ℝ) :
    nuCoord (mkCoord12 x p nu n) = nu := by
  ext i; simp

@[simp] theorem nCoord_mkCoord12 (x p nu n : Fin 3 → ℝ) :
    nCoord (mkCoord12 x p nu n) = n := by
  ext i; simp

theorem mkCoord12_eta (u : Fin 12 → ℝ) :
    mkCoord12 (xCoord u) (pCoord u) (nuCoord u) (nCoord u) = u := by
  ext k; fin_cases k <;> rfl

/-- Assemble four 3-vectors $(x, p, \nu, n)$ into `PhaseSpace`. -/
@[expose] noncomputable def mkPhaseSpace (x p nu n : Fin 3 → ℝ) : PhaseSpace :=
  (EuclideanSpace.equiv (Fin 12) ℝ).symm (mkCoord12 x p nu n)

theorem mkPhaseSpace_def (x p nu n : Fin 3 → ℝ) :
    mkPhaseSpace x p nu n = (EuclideanSpace.equiv (Fin 12) ℝ).symm (mkCoord12 x p nu n) := rfl

@[simp] theorem xVec_mkPhaseSpace (x p nu n : Fin 3 → ℝ) :
    xVec (mkPhaseSpace x p nu n) = x := by
  ext i; simp [xVec, mkPhaseSpace]

@[simp] theorem pVec_mkPhaseSpace (x p nu n : Fin 3 → ℝ) :
    pVec (mkPhaseSpace x p nu n) = p := by
  ext i; simp [pVec, mkPhaseSpace]

@[simp] theorem nuVec_mkPhaseSpace (x p nu n : Fin 3 → ℝ) :
    nuVec (mkPhaseSpace x p nu n) = nu := by
  ext i; simp [nuVec, mkPhaseSpace]

@[simp] theorem nVec_mkPhaseSpace (x p nu n : Fin 3 → ℝ) :
    nVec (mkPhaseSpace x p nu n) = n := by
  ext i; simp [nVec, mkPhaseSpace]

theorem mkPhaseSpace_eta (z : PhaseSpace) :
    mkPhaseSpace (xVec z) (pVec z) (nuVec z) (nVec z) = z := by
  apply (EuclideanSpace.equiv (Fin 12) ℝ).injective
  simp only [mkPhaseSpace, ContinuousLinearEquiv.apply_symm_apply]
  ext k
  fin_cases k <;> rfl

@[ext] theorem phaseSpace_ext {z w : PhaseSpace}
    (hx : xVec z = xVec w) (hp : pVec z = pVec w)
    (hnu : nuVec z = nuVec w) (hn : nVec z = nVec w) : z = w := by
  rw [← mkPhaseSpace_eta z, ← mkPhaseSpace_eta w, hx, hp, hnu, hn]

theorem mkPhaseSpace_add (x₁ p₁ ν₁ n₁ x₂ p₂ ν₂ n₂ : Fin 3 → ℝ) :
    mkPhaseSpace (x₁ + x₂) (p₁ + p₂) (ν₁ + ν₂) (n₁ + n₂) =
      mkPhaseSpace x₁ p₁ ν₁ n₁ + mkPhaseSpace x₂ p₂ ν₂ n₂ := by
  apply phaseSpace_ext <;> simp

theorem mkPhaseSpace_smul (c : ℝ) (x p ν n : Fin 3 → ℝ) :
    mkPhaseSpace (c • x) (c • p) (c • ν) (c • n) =
      c • mkPhaseSpace x p ν n := by
  apply phaseSpace_ext <;> simp

theorem mkPhaseSpace_zero : mkPhaseSpace 0 0 0 0 = 0 := by
  apply phaseSpace_ext <;> simp

@[simp] theorem xIdx_ne_pIdx (i j : Fin 3) : xIdx i ≠ pIdx j := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega
@[simp] theorem xIdx_ne_nuIdx (i j : Fin 3) : xIdx i ≠ nuIdx j := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega
@[simp] theorem xIdx_ne_nIdx (i j : Fin 3) : xIdx i ≠ nIdx j := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega
@[simp] theorem pIdx_ne_nuIdx (i j : Fin 3) : pIdx i ≠ nuIdx j := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega
@[simp] theorem pIdx_ne_nIdx (i j : Fin 3) : pIdx i ≠ nIdx j := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega
@[simp] theorem nuIdx_ne_nIdx (i j : Fin 3) : nuIdx i ≠ nIdx j := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega
@[simp] theorem xIdx_inj {i j : Fin 3} : xIdx i = xIdx j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h), congrArg xIdx⟩
@[simp] theorem pIdx_inj {i j : Fin 3} : pIdx i = pIdx j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega), congrArg pIdx⟩
@[simp] theorem nuIdx_inj {i j : Fin 3} : nuIdx i = nuIdx j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega), congrArg nuIdx⟩
@[simp] theorem nIdx_inj {i j : Fin 3} : nIdx i = nIdx j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega), congrArg nIdx⟩

theorem fin12_eq_block_cases (k : Fin 12) :
    (∃ i : Fin 3, k = xIdx i) ∨ (∃ i : Fin 3, k = pIdx i) ∨
      (∃ i : Fin 3, k = nuIdx i) ∨ (∃ i : Fin 3, k = nIdx i) := by
  fin_cases k
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inr (Or.inl ⟨0, rfl⟩)
  · exact Or.inr (Or.inl ⟨1, rfl⟩)
  · exact Or.inr (Or.inl ⟨2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨1, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨0, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨1, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨2, rfl⟩))

theorem sum_fin12_blocks (f : Fin 12 → ℝ) :
    (∑ k : Fin 12, f k) =
      (∑ i : Fin 3, f (xIdx i)) + (∑ i : Fin 3, f (pIdx i)) +
        (∑ i : Fin 3, f (nuIdx i)) + (∑ i : Fin 3, f (nIdx i)) := by
  have h12 : (∑ k : Fin 12, f k) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
    repeat rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_zero]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 +
      (f 9 + (f 10 + (f 11 + 0))))))))))) = _
    ring
  rw [h12, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 =
    (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5) + (f 6 + f 7 + f 8) + (f 9 + f 10 + f 11)
  ring

theorem inner_phaseSpace_eq (z w : PhaseSpace) :
    inner ℝ z w =
      xVec z ⬝ᵥ xVec w + pVec z ⬝ᵥ pVec w + nuVec z ⬝ᵥ nuVec w + nVec z ⬝ᵥ nVec w := by
  rw [PiLp.inner_apply, sum_fin12_blocks]
  simp only [dotProduct, xVec_apply, pVec_apply, nuVec_apply, nVec_apply, RCLike.inner_apply,
    conj_trivial]
  simp only [mul_comm]

theorem norm_sq_phaseSpace_eq (z : PhaseSpace) :
    ‖z‖ ^ 2 =
      xVec z ⬝ᵥ xVec z + pVec z ⬝ᵥ pVec z + nuVec z ⬝ᵥ nuVec z + nVec z ⬝ᵥ nVec z := by
  rw [← real_inner_self_eq_norm_sq, inner_phaseSpace_eq]

/-! ### Axisymmetric geometric invariants `(6)` and perpendicular projector `(7)` -/

/-- Euclidean radial distance $r = |\vec{r}| = \sqrt{\vec{r} \cdot \vec{r}}$. -/
@[expose] noncomputable def rRadius (x : Fin 3 → ℝ) : ℝ := Real.sqrt (x ⬝ᵥ x)
theorem rRadius_def (x : Fin 3 → ℝ) : rRadius x = Real.sqrt (x ⬝ᵥ x) := rfl

theorem rRadius_nonneg (x : Fin 3 → ℝ) : 0 ≤ rRadius x := Real.sqrt_nonneg _

private lemma dotProduct_self_nonneg_fin3 (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma dotProduct_self_pos_iff_fin3 {x : Fin 3 → ℝ} : 0 < x ⬝ᵥ x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (dotProduct_self_nonneg_fin3 x), ne_comm,
    ne_eq, dotProduct_self_eq_zero]

theorem rRadius_sq (x : Fin 3 → ℝ) : rRadius x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (dotProduct_self_nonneg_fin3 x)

theorem rRadius_pos_iff {x : Fin 3 → ℝ} : 0 < rRadius x ↔ x ≠ 0 := by
  rw [rRadius_def, Real.sqrt_pos, dotProduct_self_pos_iff_fin3]

theorem rRadius_ne_zero_iff {x : Fin 3 → ℝ} : rRadius x ≠ 0 ↔ x ≠ 0 := by
  rw [ne_iff_lt_or_gt, rRadius_pos_iff]
  exact ⟨fun h ↦ h.elim (fun hlt ↦ False.elim ((rRadius_nonneg x).not_gt hlt)) id, Or.inr⟩

/-- Unit radial vector $\vec{e}_r = \vec{r} / |\vec{r}|$ (eq. `(6)`). -/
@[expose] noncomputable def radialUnit (x : Fin 3 → ℝ) : Fin 3 → ℝ := (rRadius x)⁻¹ • x
theorem radialUnit_def (x : Fin 3 → ℝ) : radialUnit x = (rRadius x)⁻¹ • x := rfl

theorem radialUnit_dot_self {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    radialUnit x ⬝ᵥ radialUnit x = 1 := by
  have hr : rRadius x ≠ 0 := rRadius_ne_zero_iff.mpr hx
  calc radialUnit x ⬝ᵥ radialUnit x
      = ((rRadius x)⁻¹ * (rRadius x)⁻¹) * (x ⬝ᵥ x) := by
          simp [radialUnit, smul_dotProduct, dotProduct_smul]; ring
    _ = ((rRadius x)⁻¹ * (rRadius x)⁻¹) * (rRadius x ^ 2) := by rw [rRadius_sq]
    _ = 1 := by field_simp [hr]

/-- Invariant $c' = \vec{e}_z \cdot \vec{e}_r = x_3 / r$ (eq. `(6)`). -/
@[expose] noncomputable def invCPrime (x : Fin 3 → ℝ) : ℝ := e3 ⬝ᵥ radialUnit x
theorem invCPrime_def (x : Fin 3 → ℝ) : invCPrime x = e3 ⬝ᵥ radialUnit x := rfl

theorem invCPrime_eq_div (x : Fin 3 → ℝ) : invCPrime x = x 2 / rRadius x := by
  simp [invCPrime, radialUnit, dotProduct, div_eq_inv_mul]

/-- Invariant $c'' = \vec{\nu} \cdot \vec{e}_r$ (eq. `(6)`). -/
@[expose] noncomputable def invCDoublePrime (x ν : Fin 3 → ℝ) : ℝ := ν ⬝ᵥ radialUnit x
theorem invCDoublePrime_def (x ν : Fin 3 → ℝ) :
    invCDoublePrime x ν = ν ⬝ᵥ radialUnit x := rfl

/-- Invariant $c''' = \vec{e}_z \cdot \vec{\nu} = \nu_3$ (eq. `(6)`). -/
@[expose] def invCTriplePrime (ν : Fin 3 → ℝ) : ℝ := e3 ⬝ᵥ ν
theorem invCTriplePrime_def (ν : Fin 3 → ℝ) : invCTriplePrime ν = e3 ⬝ᵥ ν := rfl

theorem invCTriplePrime_eq_apply (ν : Fin 3 → ℝ) : invCTriplePrime ν = ν 2 := by
  simp [invCTriplePrime, dotProduct]

/-- Orthogonal projection $P_\perp^e(v) = v - (v \cdot e) e$ onto the plane perpendicular to a
unit vector $e$ (eq. `(7)`). -/
@[expose] def projPerp (e v : Fin 3 → ℝ) : Fin 3 → ℝ := v - (v ⬝ᵥ e) • e
theorem projPerp_def (e v : Fin 3 → ℝ) : projPerp e v = v - (v ⬝ᵥ e) • e := rfl

theorem projPerp_e3_radialUnit (x : Fin 3 → ℝ) :
    projPerp (radialUnit x) e3 = e3 - invCPrime x • radialUnit x := by
  rw [projPerp_def, invCPrime_def, dotProduct_comm]

theorem projPerp_nu_radialUnit (x ν : Fin 3 → ℝ) :
    projPerp (radialUnit x) ν = ν - invCDoublePrime x ν • radialUnit x := rfl

theorem contDiffAt_dotProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f g : E → Fin m → ℝ} {x : E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y ↦ f y ⬝ᵥ g y) x := by
  have hsum : (fun y ↦ f y ⬝ᵥ g y) = fun y ↦ ∑ i : Fin m, f y i * g y i := rfl
  rw [hsum]
  exact ContDiffAt.sum fun i _ ↦
    ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).contDiffAt.comp x hf).mul
      ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).contDiffAt.comp x hg)

theorem contDiff_dotProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f g : E → Fin m → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun y ↦ f y ⬝ᵥ g y) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_dotProduct hf.contDiffAt hg.contDiffAt

theorem hasFDerivAt_dotProduct_fn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f g : E → Fin m → ℝ} {f' g' : E →L[ℝ] Fin m → ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y ⬝ᵥ g y)
      (∑ i : Fin m, (f x i • (ContinuousLinearMap.proj i ∘L g') +
        g x i • (ContinuousLinearMap.proj i ∘L f'))) x := by
  have hfi : ∀ i : Fin m,
      HasFDerivAt (fun y ↦ f y i) (ContinuousLinearMap.proj i ∘L f') x :=
    hasFDerivAt_pi'.mp hf
  have hgi : ∀ i : Fin m,
      HasFDerivAt (fun y ↦ g y i) (ContinuousLinearMap.proj i ∘L g') x :=
    hasFDerivAt_pi'.mp hg
  have hprod : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasFDerivAt (fun y ↦ f y i * g y i)
        (f x i • (ContinuousLinearMap.proj i ∘L g') +
          g x i • (ContinuousLinearMap.proj i ∘L f')) x :=
    fun i _ ↦ (hfi i).fun_mul (hgi i)
  exact HasFDerivAt.fun_sum hprod

theorem hasFDerivAt_dotProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f g : E → Fin m → ℝ} {f' g' : E →L[ℝ] Fin m → ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y ⬝ᵥ g y)
      (∑ i : Fin m, (f x i • (ContinuousLinearMap.proj i ∘L g') +
        g x i • (ContinuousLinearMap.proj i ∘L f'))) x :=
  hasFDerivAt_dotProduct_fn hf hg

theorem hasFDerivAt_dotProduct_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f g : E → Fin m → ℝ} {f' g' : E →L[ℝ] Fin m → ℝ} {x v : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    fderiv ℝ (fun y ↦ f y ⬝ᵥ g y) x v = f x ⬝ᵥ g' v + f' v ⬝ᵥ g x := by
  rw [(hasFDerivAt_dotProduct_fn hf hg).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct,
    Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

theorem differentiableAt_dotProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f g : E → Fin m → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ f y ⬝ᵥ g y) x :=
  (hasFDerivAt_dotProduct hf.hasFDerivAt hg.hasFDerivAt).differentiableAt

theorem contDiffAt_rRadius {x : Fin 3 → ℝ} (hx : x ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n rRadius x := by
  have hs : ContDiffAt ℝ n (fun y : Fin 3 → ℝ ↦ y ⬝ᵥ y) x :=
    contDiffAt_dotProduct contDiffAt_id contDiffAt_id
  exact hs.sqrt (dotProduct_self_pos_iff_fin3.mpr hx).ne'

theorem contDiffAt_radialUnit {x : Fin 3 → ℝ} (hx : x ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n radialUnit x :=
  ((contDiffAt_rRadius hx n).inv (rRadius_ne_zero_iff.mpr hx)).smul contDiffAt_id

theorem contDiffAt_invCPrime {x : Fin 3 → ℝ} (hx : x ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n invCPrime x :=
  contDiffAt_dotProduct contDiffAt_const (contDiffAt_radialUnit hx n)

theorem contDiffAt_invCDoublePrime {u : Fin 12 → ℝ} (hx : xCoord u ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun y : Fin 12 → ℝ ↦ invCDoublePrime (xCoord y) (nuCoord y)) u :=
  contDiffAt_dotProduct nuCoord.contDiff.contDiffAt
    ((contDiffAt_radialUnit hx n).comp u xCoord.contDiff.contDiffAt)

theorem contDiff_invCTriplePrime (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun y : Fin 12 → ℝ ↦ invCTriplePrime (nuCoord y)) :=
  contDiff_dotProduct contDiff_const nuCoord.contDiff

theorem grad_rRadius {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    Dynamics.grad rRadius x = radialUnit x := by
  have hrpos : 0 < x ⬝ᵥ x := dotProduct_self_pos_iff_fin3.mpr hx
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (x ⬝ᵥ x))) (x ⬝ᵥ x) :=
    Real.hasDerivAt_sqrt hrpos.ne'
  have hfd_self : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y ⬝ᵥ y) x :=
    differentiableAt_dotProduct differentiableAt_id differentiableAt_id
  have hcomp := hsqrt.comp_hasFDerivAt (x := x)
    (f := fun y : Fin 3 → ℝ ↦ y ⬝ᵥ y) hfd_self.hasFDerivAt
  ext i
  rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply,
    show rRadius = Real.sqrt ∘ (fun y : Fin 3 → ℝ ↦ y ⬝ᵥ y) from rfl, hcomp.fderiv]
  simp only [smul_apply, smul_eq_mul]
  have hd := hasFDerivAt_dotProduct_apply (v := Pi.single i (1 : ℝ))
    (hasFDerivAt_id x) (hasFDerivAt_id x)
  change 1 / (2 * Real.sqrt (x ⬝ᵥ x)) * fderiv ℝ (fun y ↦ id y ⬝ᵥ id y) x (Pi.single i 1) =
    radialUnit x i
  rw [hd]
  simp only [ContinuousLinearMap.id_apply, id_eq, dotProduct_single, mul_one,
    dotProduct_comm (Pi.single i (1 : ℝ)), radialUnit_def, Pi.smul_apply, rRadius_def,
    smul_eq_mul]
  have hrne : Real.sqrt (x ⬝ᵥ x) ≠ 0 := Real.sqrt_ne_zero'.mpr hrpos
  field_simp [hrne]; ring

theorem hasFDerivAt_radialUnit {x : Fin 3 → ℝ} (hx : x ≠ 0) (v : Fin 3 → ℝ) :
    fderiv ℝ radialUnit x v =
      (rRadius x)⁻¹ • (v - ((radialUnit x ⬝ᵥ v) • radialUnit x)) := by
  have hdiff_r : DifferentiableAt ℝ rRadius x :=
    (contDiffAt_rRadius hx 1).differentiableAt one_ne_zero
  have hrne : rRadius x ≠ 0 := rRadius_ne_zero_iff.mpr hx
  have hinv : HasFDerivAt (fun y ↦ (rRadius y)⁻¹)
      (ContinuousLinearMap.toSpanSingleton ℝ (-(rRadius x ^ 2)⁻¹) ∘L fderiv ℝ rRadius x) x :=
    (hasFDerivAt_inv hrne).comp x hdiff_r.hasFDerivAt
  have hsmul := hinv.fun_smul (hasFDerivAt_id x)
  have hru_eq : radialUnit = fun y ↦ (rRadius y)⁻¹ • id y := rfl
  rw [hru_eq, hsmul.fderiv]
  have hrf : fderiv ℝ rRadius x v = radialUnit x ⬝ᵥ v := by
    rw [Dynamics.fderiv_apply_eq_dotProduct_grad, grad_rRadius hx]
  ext i
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.id_apply, id_eq, hrf, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, radialUnit_def]
  rw [sq]
  field_simp [hrne]
  ring

theorem partialDeriv_invCPrime {x : Fin 3 → ℝ} (hx : x ≠ 0) (i : Fin 3) :
    Dynamics.partialDeriv i invCPrime x =
      (rRadius x)⁻¹ * projPerp (radialUnit x) e3 i := by
  have hdiff : DifferentiableAt ℝ radialUnit x :=
    (contDiffAt_radialUnit hx 1).differentiableAt one_ne_zero
  rw [Dynamics.partialDeriv_apply, show invCPrime = fun y ↦ e3 ⬝ᵥ radialUnit y from rfl,
    hasFDerivAt_dotProduct_apply (hasFDerivAt_const e3 x) hdiff.hasFDerivAt]
  simp only [zero_apply, zero_dotProduct, add_zero]
  rw [hasFDerivAt_radialUnit hx, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    dotProduct_single, mul_one, smul_eq_mul, dotProduct_single, mul_one,
    projPerp_e3_radialUnit, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, invCPrime_def]
  ring

theorem partialDeriv_invCDoublePrime_x {u : Fin 12 → ℝ} (hx : xCoord u ≠ 0) (i : Fin 3) :
    Dynamics.partialDeriv (xIdx i)
      (fun y : Fin 12 → ℝ ↦ invCDoublePrime (xCoord y) (nuCoord y)) u =
      (rRadius (xCoord u))⁻¹ * projPerp (radialUnit (xCoord u)) (nuCoord u) i := by
  have hru : DifferentiableAt ℝ (radialUnit ∘ xCoord) u :=
    ((contDiffAt_radialUnit hx 1).differentiableAt one_ne_zero).comp u xCoord.differentiableAt
  rw [Dynamics.partialDeriv_apply,
    show (fun y : Fin 12 → ℝ ↦ invCDoublePrime (xCoord y) (nuCoord y)) =
      fun y ↦ nuCoord y ⬝ᵥ (radialUnit ∘ xCoord) y from rfl,
    hasFDerivAt_dotProduct_apply nuCoord.hasFDerivAt hru.hasFDerivAt]
  have hnu_x : nuCoord (Pi.single (xIdx i) (1 : ℝ)) = 0 := by
    ext j
    have hne : nuIdx j ≠ xIdx i := (xIdx_ne_nuIdx i j).symm
    simp [nuCoord_apply, hne]
  have hx_x : xCoord (Pi.single (xIdx i) (1 : ℝ)) = Pi.single i 1 := by
    ext j
    simp only [xCoord_apply, Pi.single_apply, xIdx_inj]
  have hcomp : fderiv ℝ (radialUnit ∘ xCoord) u (Pi.single (xIdx i) 1) =
      fderiv ℝ radialUnit (xCoord u) (Pi.single i 1) := by
    rw [fderiv_comp _ ((contDiffAt_radialUnit hx 1).differentiableAt one_ne_zero)
      xCoord.differentiableAt]
    simp [xCoord.fderiv, hx_x]
  rw [hnu_x, zero_dotProduct, add_zero, hcomp, hasFDerivAt_radialUnit hx, dotProduct_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, dotProduct_single, mul_one,
    smul_eq_mul, projPerp_nu_radialUnit, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    invCDoublePrime_def]
  ring

/-! ### `SO(2)` rotational symmetry around `e_z` (`Circle` action) `(18)` -/

/-- $SO(2)$ rotation around the $z$-axis on $\mathbb{R}^3$ parameterized by `Circle`. -/
@[expose] def rotZ (g : Circle) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(g : ℂ).re * v 0 - (g : ℂ).im * v 1,
    (g : ℂ).im * v 0 + (g : ℂ).re * v 1,
    v 2]

theorem rotZ_def (g : Circle) (v : Fin 3 → ℝ) :
    rotZ g v =
      ![(g : ℂ).re * v 0 - (g : ℂ).im * v 1,
        (g : ℂ).im * v 0 + (g : ℂ).re * v 1,
        v 2] := rfl

@[simp] theorem rotZ_apply_zero (g : Circle) (v : Fin 3 → ℝ) :
    rotZ g v 0 = (g : ℂ).re * v 0 - (g : ℂ).im * v 1 := rfl
@[simp] theorem rotZ_apply_one (g : Circle) (v : Fin 3 → ℝ) :
    rotZ g v 1 = (g : ℂ).im * v 0 + (g : ℂ).re * v 1 := rfl
@[simp] theorem rotZ_apply_two (g : Circle) (v : Fin 3 → ℝ) :
    rotZ g v 2 = v 2 := rfl

@[simp] theorem rotZ_one (v : Fin 3 → ℝ) : rotZ 1 v = v := by
  ext i; fin_cases i <;> simp [rotZ]

theorem rotZ_mul (g₁ g₂ : Circle) (v : Fin 3 → ℝ) :
    rotZ (g₁ * g₂) v = rotZ g₁ (rotZ g₂ v) := by
  ext i
  fin_cases i <;> simp [rotZ, Circle.coe_mul, Complex.mul_re, Complex.mul_im] <;> ring

theorem rotZ_add (g : Circle) (u v : Fin 3 → ℝ) : rotZ g (u + v) = rotZ g u + rotZ g v := by
  ext i; fin_cases i <;> simp [rotZ] <;> ring

theorem rotZ_sub (g : Circle) (u v : Fin 3 → ℝ) : rotZ g (u - v) = rotZ g u - rotZ g v := by
  ext i; fin_cases i <;> simp [rotZ] <;> ring

theorem rotZ_smul (g : Circle) (c : ℝ) (v : Fin 3 → ℝ) : rotZ g (c • v) = c • rotZ g v := by
  ext i; fin_cases i <;> simp [rotZ] <;> ring

theorem rotZ_dotProduct (g : Circle) (u v : Fin 3 → ℝ) :
    rotZ g u ⬝ᵥ rotZ g v = u ⬝ᵥ v := by
  have h1 : (g : ℂ).re ^ 2 + (g : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using g.normSq_coe
  simp only [dotProduct, rotZ, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  calc ((g : ℂ).re * u 0 - (g : ℂ).im * u 1) * ((g : ℂ).re * v 0 - (g : ℂ).im * v 1) +
        ((g : ℂ).im * u 0 + (g : ℂ).re * u 1) * ((g : ℂ).im * v 0 + (g : ℂ).re * v 1) +
        u 2 * v 2
      = ((g : ℂ).re ^ 2 + (g : ℂ).im ^ 2) * (u 0 * v 0 + u 1 * v 1) + u 2 * v 2 := by ring
    _ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by rw [h1, one_mul]

@[simp] theorem rotZ_e3 (g : Circle) : rotZ g e3 = e3 := by
  ext i; fin_cases i <;> simp [rotZ, e3]

theorem rotZ_crossProduct (g : Circle) (u v : Fin 3 → ℝ) :
    rotZ g (u ⨯₃ v) = rotZ g u ⨯₃ rotZ g v := by
  have h1 : (g : ℂ).re ^ 2 + (g : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using g.normSq_coe
  ext i; fin_cases i
  · simp [rotZ, cross_apply]; ring
  · simp [rotZ, cross_apply]; ring
  · simp only [rotZ, cross_apply, Matrix.cons_val_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change u 0 * v 1 - u 1 * v 0 =
      ((g : ℂ).re * u 0 - (g : ℂ).im * u 1) * ((g : ℂ).im * v 0 + (g : ℂ).re * v 1) -
        ((g : ℂ).im * u 0 + (g : ℂ).re * u 1) * ((g : ℂ).re * v 0 - (g : ℂ).im * v 1)
    calc u 0 * v 1 - u 1 * v 0
        = ((g : ℂ).re ^ 2 + (g : ℂ).im ^ 2) * (u 0 * v 1 - u 1 * v 0) := by rw [h1, one_mul]
      _ = _ := by ring

theorem hasDerivAt_rotZ_exp (v : Fin 3 → ℝ) (θ : ℝ) :
    HasDerivAt (fun t ↦ rotZ (Circle.exp t) v) (e3 ⨯₃ rotZ (Circle.exp θ) v) θ := by
  have hre : HasDerivAt (fun t : ℝ ↦ (Circle.exp t : ℂ).re) (-Real.sin θ) θ := by
    have hfun : (fun t : ℝ ↦ (Circle.exp t : ℂ).re) = Real.cos := by
      ext t
      simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
        Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im,
        Complex.I_im, mul_one, sub_zero, add_zero]
    rw [hfun]; exact Real.hasDerivAt_cos θ
  have him : HasDerivAt (fun t : ℝ ↦ (Circle.exp t : ℂ).im) (Real.cos θ) θ := by
    have hfun : (fun t : ℝ ↦ (Circle.exp t : ℂ).im) = Real.sin := by
      ext t
      simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
        Complex.mul_im, Complex.sin_ofReal_re, Complex.I_im, mul_one, Complex.sin_ofReal_im,
        Complex.I_re, mul_zero, add_zero, zero_add]
    rw [hfun]; exact Real.hasDerivAt_sin θ
  have hd0 : HasDerivAt (fun t ↦ rotZ (Circle.exp t) v 0)
      ((e3 ⨯₃ rotZ (Circle.exp θ) v) 0) θ := by
    have h0 := (hre.mul_const (v 0)).sub (him.mul_const (v 1))
    refine h0.congr_deriv ?_
    simp only [cross_apply, rotZ, Circle.coe_exp, Complex.exp_mul_I, Complex.add_re,
      Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
      Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add, e3, Pi.single_apply, Fin.isValue]
    norm_num; ring
  have hd1 : HasDerivAt (fun t ↦ rotZ (Circle.exp t) v 1)
      ((e3 ⨯₃ rotZ (Circle.exp θ) v) 1) θ := by
    have h1 := (him.mul_const (v 0)).add (hre.mul_const (v 1))
    refine h1.congr_deriv ?_
    simp only [cross_apply, rotZ, Circle.coe_exp, Complex.exp_mul_I, Complex.add_re,
      Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
      Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add, e3, Pi.single_apply, Fin.isValue]
    norm_num; ring
  have hd2 : HasDerivAt (fun t ↦ rotZ (Circle.exp t) v 2)
      ((e3 ⨯₃ rotZ (Circle.exp θ) v) 2) θ := by
    simpa [rotZ, cross_apply] using hasDerivAt_const θ (v 2)
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hd0
  · exact hd1
  · exact hd2

/-- Isometric linear `Circle` action on `PhaseSpace` rotating each 3D component `(x, p, ν, n)`
around `e_z`. -/
@[expose] noncomputable def rotZPhase (g : Circle) (z : PhaseSpace) : PhaseSpace :=
  mkPhaseSpace (rotZ g (xVec z)) (rotZ g (pVec z)) (rotZ g (nuVec z)) (rotZ g (nVec z))

theorem rotZPhase_def (g : Circle) (z : PhaseSpace) :
    rotZPhase g z =
      mkPhaseSpace (rotZ g (xVec z)) (rotZ g (pVec z)) (rotZ g (nuVec z)) (rotZ g (nVec z)) :=
  rfl

@[simp] theorem xVec_rotZPhase (g : Circle) (z : PhaseSpace) :
    xVec (rotZPhase g z) = rotZ g (xVec z) := by simp [rotZPhase]

@[simp] theorem pVec_rotZPhase (g : Circle) (z : PhaseSpace) :
    pVec (rotZPhase g z) = rotZ g (pVec z) := by simp [rotZPhase]

@[simp] theorem nuVec_rotZPhase (g : Circle) (z : PhaseSpace) :
    nuVec (rotZPhase g z) = rotZ g (nuVec z) := by simp [rotZPhase]

@[simp] theorem nVec_rotZPhase (g : Circle) (z : PhaseSpace) :
    nVec (rotZPhase g z) = rotZ g (nVec z) := by simp [rotZPhase]

@[simp] theorem rotZPhase_one (z : PhaseSpace) : rotZPhase 1 z = z := by
  apply phaseSpace_ext <;> simp

theorem rotZPhase_mul (g₁ g₂ : Circle) (z : PhaseSpace) :
    rotZPhase (g₁ * g₂) z = rotZPhase g₁ (rotZPhase g₂ z) := by
  apply phaseSpace_ext <;> simp [rotZ_mul]

theorem rotZPhase_add (g : Circle) (z w : PhaseSpace) :
    rotZPhase g (z + w) = rotZPhase g z + rotZPhase g w := by
  apply phaseSpace_ext <;> simp [rotZ_add]

theorem rotZPhase_sub (g : Circle) (z w : PhaseSpace) :
    rotZPhase g (z - w) = rotZPhase g z - rotZPhase g w := by
  apply phaseSpace_ext <;> simp [rotZ_sub]

theorem rotZPhase_smul (g : Circle) (c : ℝ) (z : PhaseSpace) :
    rotZPhase g (c • z) = c • rotZPhase g z := by
  apply phaseSpace_ext <;> simp [rotZ_smul]

theorem norm_rotZPhase (g : Circle) (z : PhaseSpace) : ‖rotZPhase g z‖ = ‖z‖ := by
  have hsq : ‖rotZPhase g z‖ ^ 2 = ‖z‖ ^ 2 := by
    simp only [norm_sq_phaseSpace_eq, xVec_rotZPhase, pVec_rotZPhase, nuVec_rotZPhase,
      nVec_rotZPhase, rotZ_dotProduct]
  nlinarith [norm_nonneg (rotZPhase g z), norm_nonneg z]

theorem dist_rotZPhase (g : Circle) (z w : PhaseSpace) :
    dist (rotZPhase g z) (rotZPhase g w) = dist z w := by
  rw [dist_eq_norm, dist_eq_norm, ← rotZPhase_sub, norm_rotZPhase]

theorem continuous_rotZPhase_uncurry :
    Continuous (fun p : Circle × PhaseSpace ↦ rotZPhase p.1 p.2) := by
  have hmk : (fun p : Circle × PhaseSpace ↦ rotZPhase p.1 p.2) =
      fun p ↦ (EuclideanSpace.equiv (Fin 12) ℝ).symm
        (mkCoord12 (rotZ p.1 (xVec p.2)) (rotZ p.1 (pVec p.2))
          (rotZ p.1 (nuVec p.2)) (rotZ p.1 (nVec p.2))) := rfl
  rw [hmk]
  refine (EuclideanSpace.equiv (Fin 12) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro k
  have hre : Continuous (fun p : Circle × PhaseSpace ↦ (p.1 : ℂ).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
  have him : Continuous (fun p : Circle × PhaseSpace ↦ (p.1 : ℂ).im) :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
  have hx : ∀ i, Continuous (fun p : Circle × PhaseSpace ↦ xVec p.2 i) :=
    fun i ↦ (continuous_apply i).comp (xVec.continuous.comp continuous_snd)
  have hp : ∀ i, Continuous (fun p : Circle × PhaseSpace ↦ pVec p.2 i) :=
    fun i ↦ (continuous_apply i).comp (pVec.continuous.comp continuous_snd)
  have hnu : ∀ i, Continuous (fun p : Circle × PhaseSpace ↦ nuVec p.2 i) :=
    fun i ↦ (continuous_apply i).comp (nuVec.continuous.comp continuous_snd)
  have hn : ∀ i, Continuous (fun p : Circle × PhaseSpace ↦ nVec p.2 i) :=
    fun i ↦ (continuous_apply i).comp (nVec.continuous.comp continuous_snd)
  rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp only [mkCoord12_apply_x]; fin_cases i
    · exact (hre.mul (hx 0)).sub (him.mul (hx 1))
    · exact (him.mul (hx 0)).add (hre.mul (hx 1))
    · exact hx 2
  · simp only [mkCoord12_apply_p]; fin_cases i
    · exact (hre.mul (hp 0)).sub (him.mul (hp 1))
    · exact (him.mul (hp 0)).add (hre.mul (hp 1))
    · exact hp 2
  · simp only [mkCoord12_apply_nu]; fin_cases i
    · exact (hre.mul (hnu 0)).sub (him.mul (hnu 1))
    · exact (him.mul (hnu 0)).add (hre.mul (hnu 1))
    · exact hnu 2
  · simp only [mkCoord12_apply_n]; fin_cases i
    · exact (hre.mul (hn 0)).sub (him.mul (hn 1))
    · exact (him.mul (hn 0)).add (hre.mul (hn 1))
    · exact hn 2

/-- Explicit `Circle` linear isometry equivalence on `PhaseSpace`. -/
noncomputable def rotZPhaseEquiv (g : Circle) : PhaseSpace ≃ₗᵢ[ℝ] PhaseSpace where
  toFun := rotZPhase g
  invFun := rotZPhase g⁻¹
  left_inv z := by rw [← rotZPhase_mul, inv_mul_cancel, rotZPhase_one]
  right_inv z := by rw [← rotZPhase_mul, mul_inv_cancel, rotZPhase_one]
  map_add' := rotZPhase_add g
  map_smul' := rotZPhase_smul g
  norm_map' := norm_rotZPhase g

/-- Explicit `MulAction Circle PhaseSpace` definition (non-instance, avoiding orphan global
instances on `EuclideanSpace ℝ (Fin 12)`). -/
@[expose, instance_reducible] noncomputable def orbitronMulAction :
    MulAction Circle PhaseSpace where
  smul := rotZPhase
  one_smul := rotZPhase_one
  mul_smul := rotZPhase_mul

/-- The $SO(2) \cong \text{Circle}$ orbit through a phase point `z : PhaseSpace`. -/
@[expose] noncomputable def rotOrbit (z : PhaseSpace) : Set PhaseSpace :=
  Set.range (fun g : Circle ↦ rotZPhase g z)
theorem rotOrbit_def (z : PhaseSpace) :
    rotOrbit z = Set.range (fun g : Circle ↦ rotZPhase g z) := rfl

theorem mem_rotOrbit_self (z : PhaseSpace) : z ∈ rotOrbit z := ⟨1, rotZPhase_one z⟩

theorem isCompact_rotOrbit (z : PhaseSpace) : IsCompact (rotOrbit z) :=
  isCompact_range (continuous_rotZPhase_uncurry.comp (continuous_id.prodMk continuous_const))

/-- Infinitesimal generator on `PhaseSpace`:
$\xi_{e_z}(z) = (e_z \times x, e_z \times p, e_z \times \nu, e_z \times n)$ (eq. `(18)`). -/
@[expose] noncomputable def infGenEz (z : PhaseSpace) : PhaseSpace :=
  mkPhaseSpace (e3 ⨯₃ xVec z) (e3 ⨯₃ pVec z) (e3 ⨯₃ nuVec z) (e3 ⨯₃ nVec z)
theorem infGenEz_def (z : PhaseSpace) :
    infGenEz z =
      mkPhaseSpace (e3 ⨯₃ xVec z) (e3 ⨯₃ pVec z) (e3 ⨯₃ nuVec z) (e3 ⨯₃ nVec z) := rfl

/-- Infinitesimal generator of $SO(2)$ rotation around $e_z$ on `Fin 12 → ℝ` (eq. `(18)`). -/
@[expose] def infGenEz12 (u : Fin 12 → ℝ) : Fin 12 → ℝ :=
  mkCoord12 (e3 ⨯₃ xCoord u) (e3 ⨯₃ pCoord u) (e3 ⨯₃ nuCoord u) (e3 ⨯₃ nCoord u)
theorem infGenEz12_def (u : Fin 12 → ℝ) :
    infGenEz12 u =
      mkCoord12 (e3 ⨯₃ xCoord u) (e3 ⨯₃ pCoord u) (e3 ⨯₃ nuCoord u) (e3 ⨯₃ nCoord u) := rfl

theorem hasDerivAt_rotZPhase_exp (z : PhaseSpace) (θ : ℝ) :
    HasDerivAt (fun t ↦ rotZPhase (Circle.exp t) z)
      (infGenEz (rotZPhase (Circle.exp θ) z)) θ := by
  have hmk : (fun t ↦ rotZPhase (Circle.exp t) z) =
      fun t ↦ (EuclideanSpace.equiv (Fin 12) ℝ).symm
        (mkCoord12 (rotZ (Circle.exp t) (xVec z)) (rotZ (Circle.exp t) (pVec z))
          (rotZ (Circle.exp t) (nuVec z)) (rotZ (Circle.exp t) (nVec z))) := rfl
  rw [hmk]
  have hx := hasDerivAt_pi.mp (hasDerivAt_rotZ_exp (xVec z) θ)
  have hp := hasDerivAt_pi.mp (hasDerivAt_rotZ_exp (pVec z) θ)
  have hnu := hasDerivAt_pi.mp (hasDerivAt_rotZ_exp (nuVec z) θ)
  have hn := hasDerivAt_pi.mp (hasDerivAt_rotZ_exp (nVec z) θ)
  have h12 : HasDerivAt
      (fun t ↦ mkCoord12 (rotZ (Circle.exp t) (xVec z)) (rotZ (Circle.exp t) (pVec z))
        (rotZ (Circle.exp t) (nuVec z)) (rotZ (Circle.exp t) (nVec z)))
      (EuclideanSpace.equiv (Fin 12) ℝ (infGenEz (rotZPhase (Circle.exp θ) z))) θ := by
    rw [hasDerivAt_pi]
    intro k
    rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [mkCoord12_apply_x, infGenEz, mkPhaseSpace,
        ContinuousLinearEquiv.apply_symm_apply, xVec_rotZPhase]
      exact hx i
    · simp only [mkCoord12_apply_p, infGenEz, mkPhaseSpace,
        ContinuousLinearEquiv.apply_symm_apply, pVec_rotZPhase]
      exact hp i
    · simp only [mkCoord12_apply_nu, infGenEz, mkPhaseSpace,
        ContinuousLinearEquiv.apply_symm_apply, nuVec_rotZPhase]
      exact hnu i
    · simp only [mkCoord12_apply_n, infGenEz, mkPhaseSpace,
        ContinuousLinearEquiv.apply_symm_apply, nVec_rotZPhase]
      exact hn i
  exact (EuclideanSpace.equiv (Fin 12) ℝ).symm.hasFDerivAt.comp_hasDerivAt θ h12

theorem rRadius_rotZ (g : Circle) (x : Fin 3 → ℝ) : rRadius (rotZ g x) = rRadius x := by
  simp [rRadius, rotZ_dotProduct]

theorem invCPrime_rotZ (g : Circle) (x : Fin 3 → ℝ) : invCPrime (rotZ g x) = invCPrime x := by
  rw [invCPrime_def, invCPrime_def, radialUnit_def, radialUnit_def, rRadius_rotZ,
    dotProduct_smul, dotProduct_smul]
  conv_lhs => enter [2, 1]; rw [← rotZ_e3 g]
  rw [rotZ_dotProduct]

theorem invCDoublePrime_rotZ (g : Circle) (x ν : Fin 3 → ℝ) :
    invCDoublePrime (rotZ g x) (rotZ g ν) = invCDoublePrime x ν := by
  rw [invCDoublePrime_def, invCDoublePrime_def, radialUnit_def, radialUnit_def, rRadius_rotZ,
    dotProduct_smul, dotProduct_smul, rotZ_dotProduct]

theorem invCTriplePrime_rotZ (g : Circle) (ν : Fin 3 → ℝ) :
    invCTriplePrime (rotZ g ν) = invCTriplePrime ν := by
  rw [invCTriplePrime_def, invCTriplePrime_def]
  conv_lhs => enter [1]; rw [← rotZ_e3 g]
  rw [rotZ_dotProduct]

end

end Papers.arxiv_1205_4203
