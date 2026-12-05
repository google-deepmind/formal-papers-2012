module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Borresen, D. Broomhead, "Desynchronizing
   Networks Using Phase Resetting", arXiv:1210.6467 (v1), https://arxiv.org/abs/1210.6467v1.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1210_6467.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Data.Finite.Perm
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_1210_6467.TwoOscillator
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# N-Oscillator Rotating-Frame Reduction, Permutation Intertwining, and Orbit Counting

Formalization of the $N$-oscillator pulse-coupled network dynamics from Section 2 of Borresen and
Broomhead, *"Desynchronizing Networks Using Phase Resetting"* (`arXiv:1210.6467v1`), covering the
difference matrix $M$, permutation intertwining $T(\sigma) M = M P_\sigma$, cyclic group
isomorphism $\langle P_\ast \rangle \simeq \langle T_\ast \rangle$, order-simplex invariance,
$k$-step / $N$-step evolution, three-oscillator sector itinerary, and $(N-1)!$ orbit count.

## Main declarations

- `Papers.arxiv_1210_6467.diffMatrix_mulVec_apply`,
  `Papers.arxiv_1210_6467.diffMatrix_mulVec_eq_zero_iff`
- `Papers.arxiv_1210_6467.permDiffMatrix_mul_diffMatrix`,
  `Papers.arxiv_1210_6467.permDiffMatrix_unique`, `Papers.arxiv_1210_6467.permDiffHom`,
  `Papers.arxiv_1210_6467.permDiffGLHom`, `Papers.arxiv_1210_6467.permDiffMatrix_injective`,
  `Papers.arxiv_1210_6467.orderOf_cyclicShiftPerm`,
  `Papers.arxiv_1210_6467.orderOf_cyclicDiffMatrix`,
  `Papers.arxiv_1210_6467.cyclicPermEquivCyclicDiff`
- `Papers.arxiv_1210_6467.mem_orderedSimplex_iff_exists_ordered_phases`,
  `Papers.arxiv_1210_6467.rotatingStep_mapsTo_orderedSimplex`,
  `Papers.arxiv_1210_6467.kStepDiffMap_card`
- `Papers.arxiv_1210_6467.resetDiffMap_sectorA_subset_sectorB`,
  `Papers.arxiv_1210_6467.secondStep_sectorA_subset_sectorC`,
  `Papers.arxiv_1210_6467.thirdStep_sectorA_subset_sectorA`
- `Papers.arxiv_1210_6467.cyclicShiftPerm_index_eq_factorial`

## Source correspondence (`PLASub.tex`)

- `PLASub.tex:279-285`: `diffMatrix_mulVec_apply`, `diffMatrix_mulVec_const`,
  `diffMatrix_mulVec_add_const`, `diffMatrix_mulVec_eq_zero_iff`
- `PLASub.tex:295-310`: `permDiffMatrix_mul_diffMatrix`, `permDiffMatrix_unique`, `permDiffHom`,
  `permDiffGLHom`, `permDiffMatrix_injective`, `orderOf_cyclicShiftPerm`,
  `orderOf_cyclicDiffMatrix`, `cyclicPermEquivCyclicDiff`
- `PLASub.tex:288-320`: `mem_orderedSimplex_iff_exists_ordered_phases`,
  `resetDiffMap_mulVec_diffMatrix`, `rotatingStep_mulVec_diffMatrix`,
  `rotatingStep_mapsTo_orderedSimplex`, `kStepDiffMap_one`, `kStepDiffMap_card`
- `PLASub.tex:338-352`, `fig:Faces`: `cyclicDiffMatrix_one_eq`,
  `permDiffMatrix_inv_cyclicShiftPerm_one_eq`, `resetDiffMap_sectorA_subset_sectorB`,
  `secondStep_sectorA_subset_sectorC`, `thirdStep_sectorA_subset_sectorA`,
  `rotatingStep_three_sectorA_subset_sectorA`
- `PLASub.tex:359-368`: `cyclicShiftPerm_index_eq_factorial`,
  `card_quotient_cyclicShiftPerm_eq_factorial`

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_1210_6467

open PaperLib

/-! ### 1. Difference matrix $M$ and its right inverse -/

/-- Entrywise evaluation of $M \mathbf{x}$: $(M \mathbf{x})_i = x_0 - x_{i+1}$. -/
theorem diffMatrix_mulVec_apply (n : ℕ) (x : Fin (n + 2) → ℝ) (i : Fin (n + 1)) :
    (diffMatrix n).mulVec x i = x 0 - x i.succ := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ]
  have htail : ∑ j : Fin (n + 1), diffMatrix n i j.succ * x j.succ = -x i.succ := by
    rw [Finset.sum_eq_single i]
    · simp [diffMatrix_apply, Fin.succ_ne_zero]
    · intro j _ hj
      simp [diffMatrix_apply, Fin.succ_ne_zero, Fin.succ_inj.ne.mpr hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [htail, diffMatrix_apply]; simp [sub_eq_add_neg]

/-- All row sums of $M$ vanish: $M (c \mathbf{e}) = \mathbf{0}$. -/
@[simp]
theorem diffMatrix_mulVec_const (n : ℕ) (c : ℝ) :
    (diffMatrix n).mulVec (fun _ ↦ c) = 0 := by
  ext i; rw [diffMatrix_mulVec_apply, Pi.zero_apply, sub_self]

/-- Phase differences are conserved along the uniform diagonal flow $\mathbf{x} \mapsto
\mathbf{x} + c \mathbf{e}$. -/
theorem diffMatrix_mulVec_add_const (n : ℕ) (x : Fin (n + 2) → ℝ) (c : ℝ) :
    (diffMatrix n).mulVec (fun i ↦ x i + c) = (diffMatrix n).mulVec x := by
  ext i; rw [diffMatrix_mulVec_apply, diffMatrix_mulVec_apply]; ring

/-- The kernel of $M$ consists precisely of the synchronized phase configurations. -/
theorem diffMatrix_mulVec_eq_zero_iff (n : ℕ) (x : Fin (n + 2) → ℝ) :
    (diffMatrix n).mulVec x = 0 ↔ Dynamics.IsSynchronized x := by
  refine ⟨fun h u v ↦ ?_, fun h ↦ by
    ext i; rw [diffMatrix_mulVec_apply, Pi.zero_apply, h, sub_self]⟩
  have h0 : ∀ w : Fin (n + 2), x 0 = x w := fun w ↦ by
    rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨i, rfl⟩
    · rfl
    · simpa [diffMatrix_mulVec_apply, sub_eq_zero] using congrFun h i
  exact (h0 u).symm.trans (h0 v)

private def diffRightInv (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ :=
  Matrix.of fun j k ↦ if j = k.succ then -1 else 0

private lemma diffMatrix_mul_diffRightInv (n : ℕ) : diffMatrix n * diffRightInv n = 1 := by
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  have hzero : diffMatrix n i 0 * diffRightInv n 0 k = 0 := by
    simp [diffRightInv, (Fin.succ_ne_zero k).symm]
  have htail :
      ∑ j : Fin (n + 1), diffMatrix n i j.succ * diffRightInv n j.succ k =
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i k := by
    rw [Finset.sum_eq_single k]
    · by_cases hik : i = k
      · subst hik; simp [diffMatrix_apply, diffRightInv, Fin.succ_ne_zero]
      · simp [diffMatrix_apply, diffRightInv, Fin.succ_ne_zero, hik,
          Fin.succ_inj.ne.mpr (Ne.symm hik)]
    · intro j _ hj; simp [diffRightInv, Fin.succ_inj.ne.mpr hj]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hzero, zero_add, htail]

/-! ### 2. Permutation intertwining $T(\sigma) M = M P_\sigma$ and cyclic group isomorphism -/

/-- Intertwining identity $T(\sigma) M = M P_\sigma$ (`PLASub.tex:297-304`): row sums of $M$ are
zero, so the first column of $M P_\sigma$ equals minus the sum of the remaining columns, i.e.,
$T(\sigma) \mathbf{e}$. -/
theorem permDiffMatrix_mul_diffMatrix (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    permDiffMatrix n σ * diffMatrix n = diffMatrix n * σ.permMatrix ℝ := by
  ext i k
  have hrow :
      (diffMatrix n * σ.permMatrix ℝ) i 0 +
        ∑ j : Fin (n + 1), (diffMatrix n * σ.permMatrix ℝ) i j.succ = 0 := by
    rw [← Fin.sum_univ_succ]
    have hperm : (σ.permMatrix ℝ).mulVec (1 : Fin (n + 2) → ℝ) = 1 := by
      rw [Matrix.permMatrix_mulVec]; rfl
    have hmul : (diffMatrix n * σ.permMatrix ℝ).mulVec (1 : Fin (n + 2) → ℝ) i = 0 := by
      rw [← Matrix.mulVec_mulVec, hperm]
      exact congrFun (diffMatrix_mulVec_const n 1) i
    simpa [Matrix.mulVec_apply_eq_sum] using hmul
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · rw [Matrix.mul_apply]
    have hsum :
        ∑ r : Fin (n + 1), permDiffMatrix n σ i r * diffMatrix n r 0 =
          ∑ r : Fin (n + 1), -(diffMatrix n * σ.permMatrix ℝ) i r.succ := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [permDiffMatrix_apply, diffMatrix_apply]
    rw [hsum, Finset.sum_neg_distrib]; linarith
  · rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [permDiffMatrix_apply, diffMatrix_apply, Fin.succ_ne_zero]
    · intro r _ hr
      simp [diffMatrix_apply, Fin.succ_ne_zero, Fin.succ_inj.ne.mpr hr.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Uniqueness of the intertwining matrix $T$: $T M = M P_\sigma$ forces $T = T(\sigma)$. -/
theorem permDiffMatrix_unique (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hT : T * diffMatrix n = diffMatrix n * σ.permMatrix ℝ) :
    T = permDiffMatrix n σ := by
  have h1 : (T * diffMatrix n) * diffRightInv n =
      (permDiffMatrix n σ * diffMatrix n) * diffRightInv n := by
    rw [hT, permDiffMatrix_mul_diffMatrix]
  simpa only [Matrix.mul_assoc, diffMatrix_mul_diffRightInv, Matrix.mul_one] using h1

/-- Identity permutation induces the identity matrix: $T(1) = \mathbf{1}$. -/
@[simp]
theorem permDiffMatrix_one (n : ℕ) : permDiffMatrix n 1 = 1 :=
  (permDiffMatrix_unique n 1 1 (by simp)).symm

/-- Anti-homomorphism property $T(\sigma \tau) = T(\tau) T(\sigma)$ mirroring
$P_{\sigma \tau} = P_\tau P_\sigma$. -/
theorem permDiffMatrix_mul (n : ℕ) (σ τ : Equiv.Perm (Fin (n + 2))) :
    permDiffMatrix n (σ * τ) = permDiffMatrix n τ * permDiffMatrix n σ := by
  refine (permDiffMatrix_unique n (σ * τ) (permDiffMatrix n τ * permDiffMatrix n σ) ?_).symm
  rw [Matrix.mul_assoc, permDiffMatrix_mul_diffMatrix, ← Matrix.mul_assoc,
    permDiffMatrix_mul_diffMatrix, Matrix.mul_assoc, ← Matrix.permMatrix_mul]

/-- Left inverse relation $T(\sigma^{-1}) T(\sigma) = \mathbf{1}$. -/
@[simp]
theorem permDiffMatrix_inv_mul (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    permDiffMatrix n σ⁻¹ * permDiffMatrix n σ = 1 := by
  rw [← permDiffMatrix_mul, mul_inv_cancel, permDiffMatrix_one]

/-- Right inverse relation $T(\sigma) T(\sigma^{-1}) = \mathbf{1}$. -/
@[simp]
theorem permDiffMatrix_mul_inv (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    permDiffMatrix n σ * permDiffMatrix n σ⁻¹ = 1 := by
  rw [← permDiffMatrix_mul, inv_mul_cancel, permDiffMatrix_one]

/-- Every reduced permutation matrix $T(\sigma)$ is a unit in the matrix ring. -/
theorem permDiffMatrix_isUnit (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    IsUnit (permDiffMatrix n σ) :=
  ⟨⟨permDiffMatrix n σ, permDiffMatrix n σ⁻¹,
    permDiffMatrix_mul_inv n σ, permDiffMatrix_inv_mul n σ⟩, rfl⟩

/-- Covariant group homomorphism $S_{n+2} \to \mathrm{GL}_{n+1}(\mathbb{R})$ mapping
$\sigma \mapsto T(\sigma^{-1})$. -/
noncomputable def permDiffGLHom (n : ℕ) :
    Equiv.Perm (Fin (n + 2)) →* Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ where
  toFun σ := (permDiffMatrix_isUnit n σ⁻¹).unit
  map_one' := by ext i j; simp [permDiffMatrix_one]
  map_mul' σ τ := by ext i j; simp [mul_inv_rev, permDiffMatrix_mul]

/-- Underlying matrix of `permDiffGLHom n σ` is `permDiffMatrix n σ⁻¹`. -/
@[simp]
theorem coe_permDiffGLHom (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    ((permDiffGLHom n σ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = permDiffMatrix n σ⁻¹ := by
  rw [permDiffGLHom, MonoidHom.coe_mk, OneHom.coe_mk, IsUnit.unit_spec]

/-- Covariant monoid homomorphism $S_{n+2} \to M_{n+1}(\mathbb{R})$ mapping
$\sigma \mapsto T(\sigma^{-1})$. -/
def permDiffHom (n : ℕ) :
    Equiv.Perm (Fin (n + 2)) →* Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ where
  toFun σ := permDiffMatrix n σ⁻¹
  map_one' := by simp [permDiffMatrix_one]
  map_mul' σ τ := by simp [mul_inv_rev, permDiffMatrix_mul]

/-- Evaluation of `permDiffHom`. -/
@[simp]
theorem permDiffHom_apply (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    permDiffHom n σ = permDiffMatrix n σ⁻¹ := by
  rw [permDiffHom, MonoidHom.coe_mk, OneHom.coe_mk]

private lemma diffMatrix_mul_permMatrix_apply (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    (i : Fin (n + 1)) (k : Fin (n + 2)) :
    (diffMatrix n * σ.permMatrix ℝ) i k =
      (if k = σ 0 then 1 else 0) - if k = σ i.succ then 1 else 0 := by
  rw [PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, id_eq, diffMatrix_apply]
  have h0 : σ.symm k = 0 ↔ k = σ 0 := σ.symm_apply_eq
  have hi : σ.symm k = i.succ ↔ k = σ i.succ := σ.symm_apply_eq
  have hne : σ 0 ≠ σ i.succ := σ.injective.ne (Fin.succ_ne_zero i).symm
  by_cases hk0 : k = σ 0
  · subst hk0; simp [h0.mpr rfl, hne]
  · by_cases hki : k = σ i.succ
    · subst hki; simp [hk0, hi.mpr rfl]
    · simp [hk0, hki, h0, hi]

/-- Faithfulness of the reduced permutation representation: $\sigma \mapsto T(\sigma)$ is
injective on $S_{n+2}$. -/
theorem permDiffMatrix_injective (n : ℕ) : Function.Injective (permDiffMatrix n) := by
  intro σ τ h
  have hmul : diffMatrix n * σ.permMatrix ℝ = diffMatrix n * τ.permMatrix ℝ := by
    rw [← permDiffMatrix_mul_diffMatrix, ← permDiffMatrix_mul_diffMatrix, h]
  ext k
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
  · have h0 := congrFun (congrFun hmul 0) (σ 0)
    rw [diffMatrix_mul_permMatrix_apply, diffMatrix_mul_permMatrix_apply] at h0
    by_contra hne
    have hne' : σ 0 ≠ τ 0 := fun heq ↦ hne (congrArg Fin.val heq)
    have hσne : σ 0 ≠ σ (0 : Fin (n + 1)).succ := σ.injective.ne (Fin.succ_ne_zero 0).symm
    split_ifs at h0 <;> simp_all; linarith
  · have hi := congrFun (congrFun hmul i) (σ i.succ)
    rw [diffMatrix_mul_permMatrix_apply, diffMatrix_mul_permMatrix_apply] at hi
    by_contra hne
    have hne' : σ i.succ ≠ τ i.succ := fun heq ↦ hne (congrArg Fin.val heq)
    have hσne : σ i.succ ≠ σ 0 := σ.injective.ne (Fin.succ_ne_zero i)
    split_ifs at hi <;> simp_all; linarith

/-- Injectivity of `permDiffHom`. -/
theorem permDiffHom_injective (n : ℕ) : Function.Injective (permDiffHom n) := fun _ _ h ↦
  inv_injective (permDiffMatrix_injective n h)

/-- Injectivity of `permDiffGLHom`. -/
theorem permDiffGLHom_injective (n : ℕ) : Function.Injective (permDiffGLHom n) := fun _ _ h ↦
  inv_injective (permDiffMatrix_injective n (congrArg Units.val h))

/-- Exact order of the cyclic shift: $\mathrm{ord}(P_\ast) = n + 2$. -/
@[simp]
theorem orderOf_cyclicShiftPerm (n : ℕ) : orderOf (cyclicShiftPerm n) = n + 2 := by
  rw [cyclicShiftPerm_def]; exact TauCeti.orderOf_finRotate (Nat.succ_ne_zero (n + 1))

/-- Periodicity of the cyclic shift: $P_\ast^{n+2} = 1$. -/
theorem cyclicShiftPerm_pow_card (n : ℕ) : (cyclicShiftPerm n) ^ (n + 2) = 1 := by
  simpa [orderOf_cyclicShiftPerm] using pow_orderOf_eq_one (cyclicShiftPerm n)

/-- Periodicity of the reduced cyclic matrix: $T_\ast^{n+2} = \mathbf{1}$. -/
theorem cyclicDiffMatrix_pow_card (n : ℕ) : (cyclicDiffMatrix n) ^ (n + 2) = 1 := by
  have hpow :
      (cyclicDiffMatrix n) ^ (n + 2) = permDiffHom n ((cyclicShiftPerm n)⁻¹ ^ (n + 2)) := by
    rw [map_pow, permDiffHom_apply, inv_inv, cyclicDiffMatrix_def]
  rw [hpow, inv_pow, cyclicShiftPerm_pow_card, inv_one, map_one]

/-- Exact order of the reduced cyclic matrix: $\mathrm{ord}(T_\ast) = n + 2$. -/
@[simp]
theorem orderOf_cyclicDiffMatrix (n : ℕ) : orderOf (cyclicDiffMatrix n) = n + 2 := by
  have h1 : permDiffHom n (cyclicShiftPerm n)⁻¹ = cyclicDiffMatrix n := by
    rw [permDiffHom_apply, inv_inv, cyclicDiffMatrix_def]
  rw [← h1, orderOf_injective (permDiffHom n) (permDiffHom_injective n), orderOf_inv,
    orderOf_cyclicShiftPerm]

/-- The reduced cyclic matrix $T_\ast$ bundled in $\mathrm{GL}_{n+1}(\mathbb{R})$. -/
noncomputable def cyclicDiffGL (n : ℕ) : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ :=
  permDiffGLHom n (cyclicShiftPerm n)⁻¹

/-- Underlying matrix of `cyclicDiffGL n` is `cyclicDiffMatrix n`. -/
@[simp]
theorem coe_cyclicDiffGL (n : ℕ) :
    (cyclicDiffGL n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = cyclicDiffMatrix n := by
  rw [cyclicDiffGL, coe_permDiffGLHom, inv_inv, cyclicDiffMatrix_def]

/-- Exact order of `cyclicDiffGL n` in $\mathrm{GL}_{n+1}(\mathbb{R})$. -/
@[simp]
theorem orderOf_cyclicDiffGL (n : ℕ) : orderOf (cyclicDiffGL n) = n + 2 := by
  rw [cyclicDiffGL, orderOf_injective (permDiffGLHom n) (permDiffGLHom_injective n),
    orderOf_inv, orderOf_cyclicShiftPerm]

/-- Explicit cyclic group isomorphism $\langle P_\ast \rangle \simeq^* \langle T_\ast \rangle$
inside $\mathrm{GL}_{n+1}(\mathbb{R})$ mapping $\sigma \mapsto T(\sigma)$ (`PLASub.tex:306-310`).
-/
noncomputable def cyclicPermEquivCyclicDiff (n : ℕ) :
    Subgroup.zpowers (cyclicShiftPerm n) ≃* Subgroup.zpowers (cyclicDiffGL n) :=
  let toFun : Subgroup.zpowers (cyclicShiftPerm n) →* Subgroup.zpowers (cyclicDiffGL n) :=
    { toFun := fun σ ↦
        ⟨permDiffGLHom n σ.1⁻¹, by
          obtain ⟨k, hk⟩ := σ.2
          exact ⟨k, by rw [← hk, cyclicDiffGL, ← inv_zpow, map_zpow]⟩⟩
      map_one' := Subtype.ext <| by simp
      map_mul' := fun a b ↦ by
        apply Subtype.ext
        have hcomm : a * b = b * a :=
          (Subgroup.zpowers_isMulCommutative (cyclicShiftPerm n)).1.1 a b
        have hcoe : (↑(a * b) : Equiv.Perm (Fin (n + 2)))⁻¹ = a.1⁻¹ * b.1⁻¹ := by
          have := congrArg (fun g : Subgroup.zpowers (cyclicShiftPerm n) ↦ g.1⁻¹) hcomm
          simpa [Subgroup.coe_mul, mul_inv_rev] using this
        change permDiffGLHom n (↑(a * b))⁻¹ = permDiffGLHom n a.1⁻¹ * permDiffGLHom n b.1⁻¹
        rw [hcoe, map_mul] }
  MulEquiv.ofBijective toFun
    ⟨fun a b hab ↦ Subtype.ext <|
        inv_injective (permDiffGLHom_injective n (Subtype.ext_iff.mp hab)),
      by
        rintro ⟨x, k, rfl⟩
        refine ⟨⟨(cyclicShiftPerm n) ^ k, k, rfl⟩, Subtype.ext ?_⟩
        change permDiffGLHom n ((cyclicShiftPerm n) ^ k)⁻¹ = cyclicDiffGL n ^ k
        rw [cyclicDiffGL, ← inv_zpow, map_zpow]⟩

/-- Matrix evaluation of `cyclicPermEquivCyclicDiff n` on $\sigma \in \langle P_\ast \rangle$
equals $T(\sigma)$. -/
@[simp]
theorem coe_cyclicPermEquivCyclicDiff_apply (n : ℕ)
    (σ : Subgroup.zpowers (cyclicShiftPerm n)) :
    ((cyclicPermEquivCyclicDiff n σ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = permDiffMatrix n σ.1 := by
  change ((permDiffGLHom n σ.1⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = permDiffMatrix n σ.1
  rw [coe_permDiffGLHom, inv_inv]

/-- Inverse power identity for the reduced matrix: $T(P_\ast^{-1})^{n+1} = T_\ast$. -/
theorem permDiffMatrix_inv_cyclicShiftPerm_pow_pred (n : ℕ) :
    (permDiffMatrix n (cyclicShiftPerm n)⁻¹) ^ (n + 1) = cyclicDiffMatrix n := by
  have h1 :
      (permDiffMatrix n (cyclicShiftPerm n)⁻¹) ^ (n + 1) =
        permDiffHom n ((cyclicShiftPerm n) ^ (n + 1)) := by
    rw [map_pow, permDiffHom_apply]
  have h2 : (cyclicShiftPerm n) ^ (n + 1) = (cyclicShiftPerm n)⁻¹ := by
    have h := cyclicShiftPerm_pow_card n; rw [pow_succ] at h
    exact eq_inv_of_mul_eq_one_left h
  rw [h1, h2, permDiffHom_apply, inv_inv, cyclicDiffMatrix_def]

/-! ### 3. Order-simplex invariance and $k$-step / $N$-step discrete evolution -/

private lemma interactionFn_zero_val : interactionFn 0 = 0 := by
  rw [interactionFn_def]; simp

private lemma interactionFn_one_val : interactionFn 1 = 1 := by
  rw [interactionFn_def]
  rw [show 1 + (Real.exp 2 - 1) * (1 : ℝ) = Real.exp 2 by ring,
    show 1 + (Real.exp (-2) - 1) * (1 : ℝ) = Real.exp (-2) by ring,
    Real.log_exp, Real.log_exp]
  norm_num

private lemma strictMonoOn_interactionFn_Icc :
    StrictMonoOn interactionFn (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [interactionFn_def, interactionFn_def]
  have he2 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hem2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpx : 0 < 1 + (Real.exp 2 - 1) * x :=
    by linarith [mul_nonneg (sub_nonneg.mpr he2.le) hx.1]
  have hqy : 0 < 1 + (Real.exp (-2) - 1) * y := by
    have := mul_le_mul_of_nonpos_left hy.2 (sub_nonpos.mpr hem2.le); linarith [Real.exp_pos (-2)]
  have hl1 : Real.log (1 + (Real.exp 2 - 1) * x) < Real.log (1 + (Real.exp 2 - 1) * y) :=
    Real.log_lt_log hpx (by nlinarith)
  have hl2 : Real.log (1 + (Real.exp (-2) - 1) * y) < Real.log (1 + (Real.exp (-2) - 1) * x) :=
    Real.log_lt_log hqy (by nlinarith)
  linarith

/-- Every point $\mathbf{d} \in \Delta_{n+1}$ is strictly increasing with entries in $(0, 1)$. -/
theorem orderedSimplex_strictMono {n : ℕ} {d : Fin (n + 1) → ℝ} (hd : d ∈ orderedSimplex n) :
    StrictMono d := by
  rw [mem_orderedSimplex_iff] at hd; exact Fin.strictMono_iff_lt_succ.mpr hd.2.1

/-- Every coordinate of $\mathbf{d} \in \Delta_{n+1}$ lies in $(0, 1)$. -/
theorem orderedSimplex_mem_Ioo {n : ℕ} {d : Fin (n + 1) → ℝ} (hd : d ∈ orderedSimplex n)
    (k : Fin (n + 1)) : d k ∈ Set.Ioo 0 1 := by
  have hmono : Monotone d := (orderedSimplex_strictMono hd).monotone
  rw [mem_orderedSimplex_iff] at hd
  exact ⟨lt_of_lt_of_le hd.1 (hmono (Fin.zero_le k)),
    lt_of_le_of_lt (hmono (Fin.le_last k)) hd.2.2⟩

/-- When $x_0 = 1$, $M \mathbf{x} \in \Delta_{n+1}$ iff $x_0 > x_1 > \dots > x_{n+1} > 0$. -/
theorem mulVec_diffMatrix_mem_orderedSimplex_iff_of_head_eq_one {n : ℕ}
    {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 1) :
    (diffMatrix n).mulVec x ∈ orderedSimplex n ↔
      (∀ i : Fin (n + 1), x i.castSucc > x i.succ) ∧ x (Fin.last (n + 1)) > 0 := by
  rw [mem_orderedSimplex_iff]; simp only [diffMatrix_mulVec_apply]
  constructor
  · rintro ⟨h0, hstep, hlast⟩
    refine ⟨fun i ↦ ?_, by rw [← Fin.succ_last]; linarith [hx0, hlast]⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simpa [Fin.succ_zero_eq_one] using h0
    · have hj := hstep j; rw [← Fin.succ_castSucc]; linarith
  · rintro ⟨hord, hlast⟩
    refine ⟨by simpa [Fin.succ_zero_eq_one] using hord 0, fun i ↦ ?_,
      by rw [Fin.succ_last]; linarith [hx0, hlast]⟩
    have hi := hord i.succ; rw [← Fin.succ_castSucc] at hi; linarith

/-- A phase-difference vector $\mathbf{d}$ lies in `orderedSimplex n` iff it is realized as
$M \mathbf{x}$ for strictly ordered phases $1 > x_0 > \dots > x_{n+1} > 0$
(`PLASub.tex:288-290`). -/
theorem mem_orderedSimplex_iff_exists_ordered_phases (n : ℕ) (d : Fin (n + 1) → ℝ) :
    d ∈ orderedSimplex n ↔ ∃ x : Fin (n + 2) → ℝ, 1 > x 0 ∧
      (∀ i : Fin (n + 1), x i.castSucc > x i.succ) ∧
        x (Fin.last (n + 1)) > 0 ∧ (diffMatrix n).mulVec x = d := by
  constructor
  · intro hd; rw [mem_orderedSimplex_iff] at hd
    let eps : ℝ := (1 - d (Fin.last n)) / 2
    have heps : 0 < eps := by dsimp only [eps]; linarith [hd.2.2]
    let x : Fin (n + 2) → ℝ := Fin.cons (1 - eps) fun i ↦ (1 - eps) - d i
    refine ⟨x, by simp [x, heps], fun i ↦ ?_, ?_, by ext k; rw [diffMatrix_mulVec_apply]; simp [x]⟩
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp [x, Fin.succ_zero_eq_one, hd.1]
      · rw [← Fin.succ_castSucc]; simp [x, hd.2.1 j]
    · rw [← Fin.succ_last]; change (1 - eps) - d (Fin.last n) > 0
      dsimp only [eps]; linarith [hd.2.2]
  · rintro ⟨x, hx0, hord, hlast, rfl⟩
    rw [mem_orderedSimplex_iff]; simp only [diffMatrix_mulVec_apply]
    refine ⟨by simpa [Fin.succ_zero_eq_one] using hord 0, fun i ↦ ?_,
      by rw [Fin.succ_last]; linarith⟩
    have hi := hord i.succ; rw [← Fin.succ_castSucc] at hi; linarith

/-- On $x_0 = 1$, applying $G$ to $M \mathbf{x}$ resets $x_0 \mapsto 0$ and applies $f$ to
$x_1, \dots, x_{n+1}$. -/
theorem resetDiffMap_mulVec_diffMatrix {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 1) :
    resetDiffMap n ((diffMatrix n).mulVec x) =
      (diffMatrix n).mulVec (fun j ↦ if j = 0 then 0 else interactionFn (x j)) := by
  ext k; rw [resetDiffMap_apply, diffMatrix_mulVec_apply, diffMatrix_mulVec_apply, hx0]
  simp [Fin.succ_ne_zero]

/-- On $x_0 = 1$, $T_\ast \circ G$ lifts via $M$ to resetting $x_0 \mapsto 0$, applying $f$ to
$x_1, \dots, x_{n+1}$, and cyclically shifting by $P_\ast$. -/
theorem rotatingStep_mulVec_diffMatrix {n : ℕ} {x : Fin (n + 2) → ℝ} (hx0 : x 0 = 1) :
    rotatingStep n ((diffMatrix n).mulVec x) = (diffMatrix n).mulVec fun j ↦
      if cyclicShiftPerm n j = 0 then 0 else interactionFn (x (cyclicShiftPerm n j)) := by
  rw [rotatingStep_def, resetDiffMap_mulVec_diffMatrix hx0, Matrix.mulVec_mulVec,
    cyclicDiffMatrix_def, permDiffMatrix_mul_diffMatrix, ← Matrix.mulVec_mulVec,
    Matrix.permMatrix_mulVec]; rfl

private lemma rotatingStep_eq_lift {n : ℕ} (d : Fin (n + 1) → ℝ) :
    let x : Fin (n + 2) → ℝ := Fin.cons 1 fun k ↦ 1 - d k
    rotatingStep n d = (diffMatrix n).mulVec fun j ↦
      if cyclicShiftPerm n j = 0 then 0 else interactionFn (x (cyclicShiftPerm n j)) := by
  intro x
  have hdx : (diffMatrix n).mulVec x = d := by
    ext k; rw [diffMatrix_mulVec_apply]; simp [x]
  conv_lhs => rw [← hdx]
  exact rotatingStep_mulVec_diffMatrix (rfl : x 0 = 1)

/-- Coordinate formula $(T_\ast G(\mathbf{d}))_i = f(1 - d_0) - f(1 - d_{i+1})$ for $i < n$. -/
theorem rotatingStep_apply_castSucc (n : ℕ) (d : Fin (n + 1) → ℝ) (i : Fin n) :
    rotatingStep n d i.castSucc = interactionFn (1 - d 0) - interactionFn (1 - d i.succ) := by
  rw [rotatingStep_eq_lift d, diffMatrix_mulVec_apply]
  have hrot0 : cyclicShiftPerm n 0 = (0 : Fin (n + 1)).succ := by
    rw [cyclicShiftPerm_def, finRotate_apply_zero, Fin.succ_zero_eq_one]
  have hroti : cyclicShiftPerm n i.castSucc.succ = i.succ.succ := by
    rw [cyclicShiftPerm_def, Fin.succ_castSucc, Fin.finRotate_castSucc]
  simp [hrot0, hroti, Fin.succ_ne_zero]

/-- Coordinate formula $(T_\ast G(\mathbf{d}))_n = f(1 - d_0)$ at the last index. -/
theorem rotatingStep_apply_last (n : ℕ) (d : Fin (n + 1) → ℝ) :
    rotatingStep n d (Fin.last n) = interactionFn (1 - d 0) := by
  rw [rotatingStep_eq_lift d, diffMatrix_mulVec_apply]
  have hrot0 : cyclicShiftPerm n 0 = (0 : Fin (n + 1)).succ := by
    rw [cyclicShiftPerm_def, finRotate_apply_zero, Fin.succ_zero_eq_one]
  have hrotlast : cyclicShiftPerm n (Fin.last (n + 1)) = 0 := by
    rw [cyclicShiftPerm_def, finRotate_last]
  simp [hrot0, hrotlast]

/-- The open order simplex $\Delta_{n+1}$ is positively invariant under $T_\ast \circ G$
(`PLASub.tex:291-294`). -/
theorem rotatingStep_mapsTo_orderedSimplex (n : ℕ) :
    Set.MapsTo (rotatingStep n) (orderedSimplex n) (orderedSimplex n) := by
  intro d hd
  have hmem := orderedSimplex_mem_Ioo hd; have hmono : StrictMono d := orderedSimplex_strictMono hd
  have hcomp_Icc : ∀ k : Fin (n + 1), 1 - d k ∈ Set.Icc 0 1 := fun k ↦
    ⟨by linarith [(hmem k).2], by linarith [(hmem k).1]⟩
  have hcomp_strict : ∀ a b : Fin (n + 1), a < b →
      interactionFn (1 - d b) < interactionFn (1 - d a) := fun a b hab ↦
    strictMonoOn_interactionFn_Icc (hcomp_Icc b) (hcomp_Icc a) (by linarith [hmono hab])
  have hf_pos : ∀ k : Fin (n + 1), 0 < interactionFn (1 - d k) := fun k ↦
    lt_of_eq_of_lt interactionFn_zero_val.symm
      (strictMonoOn_interactionFn_Icc ⟨le_rfl, zero_le_one⟩ (hcomp_Icc k)
        (by linarith [(hmem k).2]))
  have hf_lt_one : ∀ k : Fin (n + 1), interactionFn (1 - d k) < 1 := fun k ↦
    lt_of_lt_of_eq (strictMonoOn_interactionFn_Icc (hcomp_Icc k) ⟨zero_le_one, le_rfl⟩
      (by linarith [(hmem k).1])) interactionFn_one_val
  rw [mem_orderedSimplex_iff]
  refine ⟨?_, fun i ↦ ?_, by rw [rotatingStep_apply_last]; exact hf_lt_one 0⟩
  · cases n with
    | zero =>
      change 0 < rotatingStep 0 d (Fin.last 0); rw [rotatingStep_apply_last]; exact hf_pos 0
    | succ m =>
      change 0 < rotatingStep (m + 1) d (0 : Fin (m + 1)).castSucc
      rw [rotatingStep_apply_castSucc]
      linarith [hcomp_strict 0 (0 : Fin (m + 1)).succ (Fin.succ_pos 0)]
  · rw [rotatingStep_apply_castSucc]
    by_cases hilast : i.val + 1 = n
    · have hsucc : i.succ = Fin.last n := Fin.ext hilast
      rw [hsucc, rotatingStep_apply_last]; linarith [hf_pos (Fin.last n)]
    · let j : Fin n := ⟨i.val + 1, Nat.lt_of_le_of_ne i.isLt hilast⟩
      have hsucc : i.succ = j.castSucc := rfl
      rw [hsucc, rotatingStep_apply_castSucc]
      linarith [hcomp_strict j.castSucc j.succ (@Fin.castSucc_lt_succ n j)]

/-- At $k = 1$, the un-relabeled evolution equals the reset map $G$. -/
@[simp]
theorem kStepDiffMap_one (n : ℕ) (d : Fin (n + 1) → ℝ) :
    kStepDiffMap n 1 d = resetDiffMap n d := by rw [kStepDiffMap_def]; simp

/-- Inductive form of `kStepDiffMap` at $k + 1$. -/
theorem kStepDiffMap_succ (n k : ℕ) (d : Fin (n + 1) → ℝ) :
    kStepDiffMap n (k + 1) d = ((permDiffMatrix n (cyclicShiftPerm n)⁻¹) ^ k).mulVec
      (resetDiffMap n ((rotatingStep n)^[k] d)) := by rw [kStepDiffMap_def]; rfl

/-- For $k \ge 1$, $\mathbf{d}(t + k) = T_\ast^{-k} (T_\ast \circ G)^k (\mathbf{d}(t))$. -/
theorem kStepDiffMap_eq_inv_pow_mulVec_iterate {n k : ℕ} (hk : 1 ≤ k) (d : Fin (n + 1) → ℝ) :
    kStepDiffMap n k d =
      ((permDiffMatrix n (cyclicShiftPerm n)⁻¹) ^ k).mulVec ((rotatingStep n)^[k] d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [kStepDiffMap_succ, Function.iterate_succ_apply', rotatingStep_def, pow_succ]
  have hmul : (permDiffMatrix n (cyclicShiftPerm n)⁻¹ ^ m *
        permDiffMatrix n (cyclicShiftPerm n)⁻¹) * cyclicDiffMatrix n =
      permDiffMatrix n (cyclicShiftPerm n)⁻¹ ^ m := by
    rw [Matrix.mul_assoc, cyclicDiffMatrix_def, permDiffMatrix_inv_mul, Matrix.mul_one]
  calc (permDiffMatrix n (cyclicShiftPerm n)⁻¹ ^ m).mulVec (resetDiffMap n ((rotatingStep n)^[m] d))
      = ((permDiffMatrix n (cyclicShiftPerm n)⁻¹ ^ m *
            permDiffMatrix n (cyclicShiftPerm n)⁻¹) * cyclicDiffMatrix n).mulVec
          (resetDiffMap n ((rotatingStep n)^[m] d)) := by rw [hmul]
    _ = (permDiffMatrix n (cyclicShiftPerm n)⁻¹ ^ (m + 1)).mulVec
          ((cyclicDiffMatrix n).mulVec (resetDiffMap n ((rotatingStep n)^[m] d))) := by
        rw [← pow_succ, Matrix.mulVec_mulVec]

/-- Recovering the rotating-frame iterate: $T_\ast^k \mathbf{d}(t + k) =
(T_\ast \circ G)^k (\mathbf{d}(t))$ for $k \ge 1$. -/
theorem cyclicDiffMatrix_pow_mulVec_kStepDiffMap {n k : ℕ} (hk : 1 ≤ k) (d : Fin (n + 1) → ℝ) :
    ((cyclicDiffMatrix n) ^ k).mulVec (kStepDiffMap n k d) = (rotatingStep n)^[k] d := by
  rw [kStepDiffMap_eq_inv_pow_mulVec_iterate hk, Matrix.mulVec_mulVec]
  have hmul : ∀ j : ℕ,
      (cyclicDiffMatrix n) ^ j * (permDiffMatrix n (cyclicShiftPerm n)⁻¹) ^ j = 1 := fun j ↦ by
    induction j with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ, Matrix.mul_assoc (cyclicDiffMatrix n),
        ← Matrix.mul_assoc (cyclicDiffMatrix n ^ m) (permDiffMatrix n (cyclicShiftPerm n)⁻¹ ^ m),
        ih, Matrix.one_mul, cyclicDiffMatrix_def, permDiffMatrix_mul_inv]
  rw [hmul k, Matrix.one_mulVec]

/-- After $N = n + 2$ firings, $\mathbf{d}(t + N) = (T_\ast \circ G)^N(\mathbf{d}(t))$
(`PLASub.tex:316-320`). -/
theorem kStepDiffMap_card (n : ℕ) (d : Fin (n + 1) → ℝ) :
    kStepDiffMap n (n + 2) d = (rotatingStep n)^[n + 2] d := by
  rw [kStepDiffMap_def]
  have hsub : n + 2 - 1 = n + 1 := rfl
  rw [hsub, permDiffMatrix_inv_cyclicShiftPerm_pow_pred, ← rotatingStep_def,
    ← Function.iterate_succ_apply' (rotatingStep n) (n + 1) d]

/-- The ordered simplex $\Delta_{n+1}$ is invariant under the $N$-step return map. -/
theorem kStepDiffMap_card_mapsTo_orderedSimplex (n : ℕ) :
    Set.MapsTo (kStepDiffMap n (n + 2)) (orderedSimplex n) (orderedSimplex n) := by
  intro d hd; rw [kStepDiffMap_card]
  exact (rotatingStep_mapsTo_orderedSimplex n).iterate (n + 2) hd

/-! ### 4. Three-oscillator hexagonal sectors and cyclic itinerary -/

/-- Explicit $2 \times 2$ form of $T_\ast$ for $N = 3$ oscillators. -/
theorem cyclicDiffMatrix_one_eq : cyclicDiffMatrix 1 = Matrix.of ![![(-1 : ℝ), 1], ![-1, 0]] := by
  ext i j
  rw [cyclicDiffMatrix_def, permDiffMatrix_apply, cyclicShiftPerm_def,
    PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, id_eq, diffMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [finRotate_symm_apply]

/-- Explicit $2 \times 2$ form of $T_\ast^{-1} = T(P_\ast^{-1})$ for $N = 3$ oscillators. -/
theorem permDiffMatrix_inv_cyclicShiftPerm_one_eq :
    permDiffMatrix 1 (cyclicShiftPerm 1)⁻¹ = Matrix.of ![![(0 : ℝ), -1], ![1, -1]] := by
  ext i j
  rw [permDiffMatrix_apply, cyclicShiftPerm_def, PEquiv.mul_toMatrix_toPEquiv,
    Matrix.submatrix_apply, id_eq, diffMatrix_apply, Equiv.Perm.inv_def, Equiv.symm_symm]
  fin_cases i <;> fin_cases j <;> simp [finRotate_apply]

/-- For $N = 3$ oscillators ($n = 1$), `orderedSimplex 1` coincides with `sectorA`. -/
@[simp]
theorem orderedSimplex_one_eq_sectorA : orderedSimplex 1 = sectorA := by
  ext d; rw [mem_orderedSimplex_iff, mem_sectorA_iff]
  simp only [Fin.forall_fin_one, Fin.castSucc_zero, Fin.succ_zero_eq_one]; rfl

/-- First-step firing reset maps sector $\mathbf{A}$ into sector $\mathbf{B}$ (`fig:Faces`,
`PLASub.tex:346-348`). -/
theorem resetDiffMap_sectorA_subset_sectorB : Set.MapsTo (resetDiffMap 1) sectorA sectorB := by
  intro d hd; rw [mem_sectorA_iff] at hd
  rw [mem_sectorB_iff, resetDiffMap_apply, resetDiffMap_apply]
  have h10 : 1 - d 0 ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
  have h11 : 1 - d 1 ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
  have hlt01 : interactionFn (1 - d 1) < interactionFn (1 - d 0) :=
    strictMonoOn_interactionFn_Icc h11 h10 (by linarith)
  have hf0 : 0 < interactionFn (1 - d 1) :=
    lt_of_eq_of_lt interactionFn_zero_val.symm
      (strictMonoOn_interactionFn_Icc ⟨le_rfl, zero_le_one⟩ h11 (by linarith))
  have hf1 : interactionFn (1 - d 0) < 1 :=
    lt_of_lt_of_eq (strictMonoOn_interactionFn_Icc h10 ⟨zero_le_one, le_rfl⟩ (by linarith))
      interactionFn_one_val
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Un-relabeling via $T_\ast^{-1}$ maps sector $\mathbf{B}$ into sector $\mathbf{C}$. -/
theorem permDiffMatrix_inv_sectorB_subset_sectorC :
    Set.MapsTo (permDiffMatrix 1 (cyclicShiftPerm 1)⁻¹).mulVec sectorB sectorC := by
  intro b hb; rw [mem_sectorB_iff] at hb
  rw [mem_sectorC_iff, permDiffMatrix_inv_cyclicShiftPerm_one_eq]
  have hv0 : (Matrix.of ![![(0 : ℝ), -1], ![1, -1]]).mulVec b 0 = -b 1 := by
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]; simp
  have hv1 : (Matrix.of ![![(0 : ℝ), -1], ![1, -1]]).mulVec b 1 = b 0 - b 1 := by
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]; simp; ring
  rw [hv0, hv1]; exact ⟨by linarith, by linarith, by linarith⟩

/-- Second un-relabeled step maps sector $\mathbf{A}$ into sector $\mathbf{C}$
(`PLASub.tex:348-349`). -/
theorem secondStep_sectorA_subset_sectorC : Set.MapsTo (kStepDiffMap 1 2) sectorA sectorC := by
  intro d hd; rw [kStepDiffMap_succ, pow_one, Function.iterate_one]
  have hrot : rotatingStep 1 d ∈ sectorA := by
    rw [← orderedSimplex_one_eq_sectorA] at hd ⊢; exact rotatingStep_mapsTo_orderedSimplex 1 hd
  exact permDiffMatrix_inv_sectorB_subset_sectorC (resetDiffMap_sectorA_subset_sectorB hrot)

/-- Three-oscillator invariance of sector $\mathbf{A}$ under $(T_\ast \circ G)^3$
(`PLASub.tex:349-350`). -/
theorem rotatingStep_three_sectorA_subset_sectorA :
    Set.MapsTo ((rotatingStep 1)^[3]) sectorA sectorA := by
  rw [← orderedSimplex_one_eq_sectorA]; exact (rotatingStep_mapsTo_orderedSimplex 1).iterate 3

/-- Third un-relabeled step returns sector $\mathbf{A}$ into sector $\mathbf{A}$
(`PLASub.tex:349-350`). -/
theorem thirdStep_sectorA_subset_sectorA :
    Set.MapsTo (kStepDiffMap 1 3) sectorA sectorA := by
  intro d hd; rw [kStepDiffMap_card]; exact rotatingStep_three_sectorA_subset_sectorA hd

/-- In the three-oscillator system, the rotating step $T_\ast \circ G$ admits a unique fixed point
$d^\ast$ in the interior of sector $\mathbf{A}$ (hence a fixed point of $(T_\ast \circ G)^3$,
corresponding to a periodic orbit visiting $\mathbf{A} \to \mathbf{B} \to \mathbf{C} \to
\mathbf{A}$; `PLASub.tex:353-356`). -/
theorem existsUnique_fixedPt_rotatingStep_three :
    ∃! d : Fin 2 → ℝ, d ∈ sectorA ∧ rotatingStep 1 d = d := by
  let h : ℝ → ℝ := fun u ↦ u + interactionFn u + interactionFn (interactionFn u)
  have hf_cont : ContinuousOn interactionFn (Set.Icc (0 : ℝ) 1) :=
    fun _ hx ↦ (hasDerivAt_interactionFn hx).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) (1 / 2)) := by
    have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right (by norm_num)
    have hf1 : ContinuousOn interactionFn (Set.Icc (0 : ℝ) (1 / 2)) := hf_cont.mono hsub
    have hf2 : ContinuousOn (fun u ↦ interactionFn (interactionFn u)) (Set.Icc (0 : ℝ) (1 / 2)) :=
      hf_cont.comp hf1 (fun u hu ↦ interactionFn_mapsTo_Icc (hsub hu))
    exact (continuousOn_id.add hf1).add hf2
  have hh_mono : StrictMonoOn h (Set.Icc (0 : ℝ) 1) := by
    intro a ha b hb hab
    have hfa : interactionFn a < interactionFn b := strictMonoOn_interactionFn ha hb hab
    have hffa : interactionFn (interactionFn a) < interactionFn (interactionFn b) :=
      strictMonoOn_interactionFn (interactionFn_mapsTo_Icc ha) (interactionFn_mapsTo_Icc hb) hfa
    dsimp only [h]; linarith
  have hh0 : h 0 = 0 := by simp [h]
  have hh_half : h (1 / 2) = 3 / 2 := by
    dsimp only [h]; rw [interactionFn_half, interactionFn_half]; norm_num
  obtain ⟨u, hu_mem, hhu⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hh_cont
    (⟨by linarith [hh0], by linarith [hh_half]⟩ : (1 : ℝ) ∈ Set.Icc (h 0) (h (1 / 2)))
  have hu_pos : 0 < u := by
    rcases eq_or_lt_of_le hu_mem.1 with rfl | hlt
    · linarith [hh0, hhu]
    · exact hlt
  have hu_lt_half : u < 1 / 2 := by
    rcases eq_or_lt_of_le hu_mem.2 with rfl | hlt
    · linarith [hh_half, hhu]
    · exact hlt
  have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu_pos, lt_trans hu_lt_half (by norm_num)⟩
  have hfu_Ioo : interactionFn u ∈ Set.Ioo (0 : ℝ) 1 := interactionFn_mapsTo_Ioo hu_Ioo
  have hffu_Ioo : interactionFn (interactionFn u) ∈ Set.Ioo (0 : ℝ) 1 :=
    interactionFn_mapsTo_Ioo hfu_Ioo
  have hfix_iff : ∀ d : Fin 2 → ℝ, d ∈ sectorA →
      (rotatingStep 1 d = d ↔ d 1 = 1 - interactionFn (d 0) ∧ h (d 0) = 1) := by
    intro d hd
    rw [mem_sectorA_iff] at hd
    have hd0_Icc : d 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hd.1.le, (hd.2.1.trans hd.2.2).le⟩
    have hd1_Icc : d 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨(hd.1.trans hd.2.1).le, hd.2.2.le⟩
    have hr0 : rotatingStep 1 d 0 = interactionFn (1 - d 0) - interactionFn (1 - d 1) := by
      simpa using rotatingStep_apply_castSucc 1 d 0
    have hr1 : rotatingStep 1 d 1 = interactionFn (1 - d 0) := by
      simpa using rotatingStep_apply_last 1 d
    rw [funext_iff, Fin.forall_fin_two, hr0, hr1, interactionFn_one_sub hd0_Icc]
    constructor
    · rintro ⟨h0, h1⟩
      have h1' : d 1 = 1 - interactionFn (d 0) := h1.symm
      refine ⟨h1', ?_⟩
      have hsub : 1 - d 1 = interactionFn (d 0) := by linarith
      rw [hsub] at h0; dsimp only [h]; linarith
    · rintro ⟨h1', hh'⟩
      have hsub : 1 - d 1 = interactionFn (d 0) := by linarith
      rw [hsub]; dsimp only [h] at hh'; exact ⟨by linarith, h1'.symm⟩
  let d₀ : Fin 2 → ℝ := ![u, 1 - interactionFn u]
  have hd₀_mem : d₀ ∈ sectorA := by
    rw [mem_sectorA_iff]
    refine ⟨hu_pos, ?_, by simp [d₀, hfu_Ioo.1]⟩
    simp only [d₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    dsimp only [h] at hhu; linarith [hffu_Ioo.1]
  refine ⟨d₀, ⟨hd₀_mem, (hfix_iff d₀ hd₀_mem).mpr ⟨rfl, hhu⟩⟩, ?_⟩
  rintro d ⟨hd_mem, hd_fix⟩
  obtain ⟨hd1, hhd0⟩ := (hfix_iff d hd_mem).mp hd_fix
  rw [mem_sectorA_iff] at hd_mem
  have hd0_Icc : d 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hd_mem.1.le, (hd_mem.2.1.trans hd_mem.2.2).le⟩
  have hu_eq : d 0 = u :=
    hh_mono.injOn hd0_Icc (Set.Ioo_subset_Icc_self hu_Ioo) (hhd0.trans hhu.symm)
  ext i; fin_cases i
  · exact hu_eq
  · simpa [d₀, hu_eq] using hd1

/-! ### 5. Lagrange's theorem permutation orbit count -/

/-- By Lagrange's theorem, $\langle P_\ast \rangle \le S_{n+2}$ of order $n + 2$ has index
$(n + 1)!$, counting the distinct ordering-based desynchronized orbits (`PLASub.tex:362-366`). -/
theorem cyclicShiftPerm_index_eq_factorial (n : ℕ) :
    (Subgroup.zpowers (cyclicShiftPerm n)).index = Nat.factorial (n + 1) := by
  rw [Subgroup.index_eq_card_div, Nat.card_perm, Nat.card_zpowers, orderOf_cyclicShiftPerm,
    Nat.card_eq_fintype_card, Fintype.card_fin, Nat.factorial_succ,
    Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

/-- Cardinality of the coset space $S_{n+2} / \langle P_\ast \rangle$ is $(n + 1)!$. -/
theorem card_quotient_cyclicShiftPerm_eq_factorial (n : ℕ) :
    Nat.card (Equiv.Perm (Fin (n + 2)) ⧸ Subgroup.zpowers (cyclicShiftPerm n)) =
      Nat.factorial (n + 1) := by
  rw [← Subgroup.index_eq_card, cyclicShiftPerm_index_eq_factorial]

end Papers.arxiv_1210_6467

end
