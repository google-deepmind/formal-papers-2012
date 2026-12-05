module

/- Source paper attribution (adapted work):
   Creators/Authors: Shanwen Hu and Yifeng Xue.
   Title: Completeness of $n$--tuple of projections in $C^*$--algebras.
   Source: https://arxiv.org/abs/1210.4670 (arXiv:1210.4670v1, 2012-10-17).
   Copyright: Copyright (c) 2012 Shanwen Hu and Yifeng Xue, retained under CC BY 3.0.
   License: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
   https://creativecommons.org/licenses/by/3.0/ and
   https://creativecommons.org/licenses/by/3.0/legalcode.
   Disclaimer of warranties: Distributed without warranties (Sections 5--6 of CC BY 3.0).
   Modifications: This Lean 4 module is an AI-generated formalization adapted from the source.
   Non-endorsement: Provided without endorsement by the original authors or arXiv. -/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1210_4670.PositivePencils

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Section 1 (Part II): Equivalent Conditions for Complete $n$-Tuples of Projections

This module formalizes Theorem 1.2, Remark 1.5(1), and Buckholtz's Corollary 1.6 from Section 1 of
Shanwen Hu and Yifeng Xue, *Completeness of $n$--tuple of projections in $C^*$--algebras*
(`arXiv:1210.4670v1`, `main.tex`):

* **Theorem 1.2** (`\label{th1}`, `Papers.arxiv_1210_4670.isComplete_tfae`,
  `Papers.arxiv_1210_4670.isComplete_iff_directSum_range_of_injective`):
  eight-way equivalence for $(P_1, \dots, P_n) \in \mathbf{P}_n(\mathcal{A})$ among completeness in
  $\mathcal{A}$, direct-sum range decomposition $H_\psi = \mathrm{Ran}(\psi(P_1)) \dotplus \cdots
  \dotplus \mathrm{Ran}(\psi(P_n))$ in every or some faithful unital $*$-representation, real
  interval pencil invertibility on $[1 - n, 0)$, complex nonzero pencil invertibility on
  $\mathbb{C} \setminus \{0\}$, $P_i A^{-1} P_i = P_i$, $P_i A^{-1} P_j = 0$ ($i \neq j$), and
  existence of mutually orthogonal idempotents $E_1, \dots, E_n$ summing to $1$ with
  $E_i P_i = E_i$ and $P_i E_i = P_i$.
* **Remark 1.5(1)** (`\label{rem1a}`,
  `Papers.arxiv_1210_4670.exists_finThree_sub_other_isUnit_not_isComplete`,
  `Papers.arxiv_1210_4670.exists_finThree_sub_other_isUnit_not_isComplete_clm`):
  $4$-fold block operator counterexample on $\mathbb{C}^4$ and on $H^{(4)} = \bigoplus_{k=1}^4 H$
  for any nontrivial complex Hilbert space $H$, showing invertibility of
  $P_i - \sum_{j \neq i} P_j$ for $n = 3$ does not imply completeness.
* **Corollary 1.6** (Buckholtz, `Papers.arxiv_1210_4670.directSum_range_finTwo_iff_isUnit_sub`):
  for nontrivial projections $P_1, P_2 \in \mathcal{B}(H)$, $H = \mathrm{Ran}(P_1) \dotplus
  \mathrm{Ran}(P_2)$ holds if and only if $P_1 - P_2$ is invertible in $\mathcal{B}(H)$.

## Main declarations

- `Papers.arxiv_1210_4670.isComplete_tfae`,
  `Papers.arxiv_1210_4670.IsComplete.hasInvertibleSum`,
  `Papers.arxiv_1210_4670.completeProjectionSet_subset_invertibleSumSet`,
  `Papers.arxiv_1210_4670.IsComplete.mul_inv_sum_mul_self`,
  `Papers.arxiv_1210_4670.IsComplete.mul_inv_sum_mul_of_ne`,
  `Papers.arxiv_1210_4670.isComplete_iff_of_injective_starAlgHom`,
  `Papers.arxiv_1210_4670.isComplete_iff_directSum_range_of_injective`
- `Papers.arxiv_1210_4670.exists_finThree_sub_other_isUnit_not_isComplete`,
  `Papers.arxiv_1210_4670.exists_finThree_sub_other_isUnit_not_isComplete_clm`
- `Papers.arxiv_1210_4670.isComplete_iff_directSum_range`,
  `Papers.arxiv_1210_4670.directSum_range_finTwo_iff_isUnit_sub`

## Source correspondence

- `main.tex`:
  - Theorem 1.2 (`\label{th1}`, lines 125–142, 216–296):
    `Papers.arxiv_1210_4670.isComplete_tfae`,
    `Papers.arxiv_1210_4670.isComplete_iff_directSum_range_of_injective`,
    `Papers.arxiv_1210_4670.isComplete_iff_directSum_range`.
  - Remark 1.5(1) (`\label{rem1a}`, lines 297–302):
    `Papers.arxiv_1210_4670.exists_finThree_sub_other_isUnit_not_isComplete`,
    `Papers.arxiv_1210_4670.exists_finThree_sub_other_isUnit_not_isComplete_clm`.
  - Corollary 1.6 (lines 316–326):
    `Papers.arxiv_1210_4670.directSum_range_finTwo_iff_isUnit_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder DirectSum InnerProductSpace

namespace Papers.arxiv_1210_4670

open CStarAlgebra

/-! ### Section 1.1: Theorem 1.2 and Corollaries -/

section MainEquivalence

private lemma isComplete_of_faithful_rep_range_decomp {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hψ : Function.Injective ψ)
    {n : ℕ} {P : Fin n → A} (hP : IsProjectionTuple P)
    (hH : DirectSum.IsInternal (fun i : Fin n ↦ LinearMap.range (ψ (P i) : H →ₗ[ℂ] H))) :
    ∀ i : Fin n, ∀ r ∈ Set.Ico (1 - (n : ℝ)) 0,
      IsUnit ((∑ j ∈ Finset.univ.erase i, P j) + r • P i) := by
  classical
  let V : Fin n → Submodule ℂ H := fun i ↦ LinearMap.range (ψ (P i) : H →ₗ[ℂ] H)
  let E_prod := ∀ i : Fin n, V i
  have hV_closed : ∀ i : Fin n, IsClosed (V i : Set H) := fun i ↦ by
    have hproj : IsStarProjection (ψ (P i)) := (hP.isStarProjection i).map ψ
    have hset : (V i : Set H) = {x : H | ψ (P i) x = x} := by
      ext x
      refine ⟨?_, fun hx ↦ ⟨x, hx⟩⟩
      rintro ⟨y, rfl⟩
      change (ψ (P i) * ψ (P i)) y = ψ (P i) y
      rw [hproj.isIdempotentElem.eq]
    rw [hset]
    exact isClosed_eq (ψ (P i)).continuous continuous_id
  have _ : ∀ i : Fin n, CompleteSpace (V i) := fun i ↦ (hV_closed i).completeSpace_coe
  let sumCLM : E_prod →L[ℂ] H := ∑ i : Fin n, (V i).subtypeL.comp (ContinuousLinearMap.proj i)
  have hsumCLM_apply (w : E_prod) : sumCLM w = ∑ i : Fin n, (w i : H) := by
    simp only [sumCLM, sum_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rfl
  have hsum_bij : Function.Bijective sumCLM := by
    let dfEquiv : (⨁ i : Fin n, V i) ≃ₗ[ℂ] E_prod :=
      DirectSum.linearEquivFunOnFintype ℂ (Fin n) (fun i ↦ V i)
    have hdf_apply (z : ⨁ i : Fin n, V i) (k : Fin n) : dfEquiv z k = z k := rfl
    have hcomp : ∀ z : ⨁ i : Fin n, V i, sumCLM (dfEquiv z) = DirectSum.coeLinearMap V z := by
      intro z
      induction z using DirectSum.induction_on with
      | zero => simp
      | of i u =>
        rw [hsumCLM_apply, DirectSum.coeLinearMap_of, Finset.sum_eq_single i]
        · rw [hdf_apply, DirectSum.of_eq_same]
        · intro j _ hji
          rw [hdf_apply, DirectSum.of_eq_of_ne (β := fun k ↦ V k) i j u hji, Submodule.coe_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
    have hbij_comp : Function.Bijective (sumCLM ∘ dfEquiv) := by
      have heq : (sumCLM : E_prod → H) ∘ dfEquiv = DirectSum.coeLinearMap V := funext hcomp
      rw [heq]; exact hH
    exact ⟨fun w₁ w₂ hw ↦ dfEquiv.symm.injective <| hbij_comp.1 <| by
        simpa [Function.comp_apply] using hw,
      fun y ↦ by
        obtain ⟨z, hz⟩ := hbij_comp.2 y
        exact ⟨dfEquiv z, hz⟩⟩
  have hker_bot : LinearMap.ker (sumCLM : E_prod →ₗ[ℂ] H) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hsum_bij.1
  have hrange_top : LinearMap.range (sumCLM : E_prod →ₗ[ℂ] H) = ⊤ :=
    LinearMap.range_eq_top.mpr hsum_bij.2
  let sumCLE : E_prod ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective sumCLM hker_bot hrange_top
  let F : Fin n → (H →L[ℂ] H) := fun i ↦
    (V i).subtypeL.comp ((ContinuousLinearMap.proj i).comp sumCLE.symm.toContinuousLinearMap)
  have hsumCLE_apply (w : E_prod) : sumCLE w = ∑ i : Fin n, (w i : H) := hsumCLM_apply w
  have hsum_F : ∑ i : Fin n, F i = 1 := by
    ext x
    simp only [sum_apply, one_apply_eq_self, F, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, ContinuousLinearMap.proj_apply]
    change ∑ i : Fin n, ((sumCLE.symm x i : V i) : H) = x
    rw [← hsumCLE_apply (sumCLE.symm x), sumCLE.apply_symm_apply]
  have hFQ_eq (j i : Fin n) : F j * ψ (P i) = if j = i then ψ (P i) else 0 := by
    ext x
    let w : E_prod := Pi.single i ⟨ψ (P i) x, ⟨x, rfl⟩⟩
    have hsum_w : sumCLE w = ψ (P i) x := by
      rw [hsumCLE_apply, Finset.sum_eq_single i]
      · simp [w]
      · intro k _ hki; simp [w, Pi.single_eq_of_ne hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsymm_w : sumCLE.symm (ψ (P i) x) = w := sumCLE.symm_apply_eq.mpr hsum_w.symm
    change (sumCLE.symm (ψ (P i) x) j : H) = (if j = i then ψ (P i) else 0) x
    rw [hsymm_w]
    by_cases hji : j = i
    · subst hji; simp [w]
    · simp [w, hji]
  have hQF_self (i : Fin n) : ψ (P i) * F i = F i := by
    ext x
    obtain ⟨y, hy⟩ : ∃ y : H, ψ (P i) y = F i x := (sumCLE.symm x i).2
    change ψ (P i) (F i x) = F i x
    rw [← hy]
    change (ψ (P i) * ψ (P i)) y = ψ (P i) y
    rw [((hP.isStarProjection i).map ψ).isIdempotentElem.eq]
  intro i r hr
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_lt hr.2)
  let c : Fin n → ℂ := fun j ↦ if j = i then (r : ℂ) else 1
  have hc_ne : ∀ j : Fin n, c j ≠ 0 := fun j ↦ by
    dsimp only [c]; split_ifs; exacts [hr_ne, one_ne_zero]
  let Q_comb : H →L[ℂ] H := ∑ j : Fin n, c j • ψ (P j)
  let G_inv : H →L[ℂ] H := ∑ j : Fin n, (c j)⁻¹ • (star (F j) * F j)
  have hQ_G : Q_comb * G_inv = 1 := by
    dsimp only [Q_comb, G_inv]
    rw [Finset.sum_mul]
    have hterm : ∀ j : Fin n, (c j • ψ (P j)) * ∑ k : Fin n, (c k)⁻¹ • (star (F k) * F k) =
        F j := fun j ↦ by
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · rw [smul_mul_smul_comm, mul_inv_cancel₀ (hc_ne j), one_smul]
        have hQFs : ψ (P j) * star (F j) = ψ (P j) := by
          have hs := congrArg star (hFQ_eq j j)
          simpa [((hP.isStarProjection j).map ψ).isSelfAdjoint.star_eq] using hs
        rw [← mul_assoc, hQFs, hQF_self j]
      · intro k _ hkj
        rw [smul_mul_smul_comm]
        have hQFs0 : ψ (P j) * star (F k) = 0 := by
          have hs := congrArg star (hFQ_eq k j)
          simpa [hkj, ((hP.isStarProjection j).map ψ).isSelfAdjoint.star_eq] using hs
        rw [← mul_assoc, hQFs0, zero_mul, smul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, hsum_F]
  have hG_Q : G_inv * Q_comb = 1 := by
    dsimp only [Q_comb, G_inv]
    rw [Finset.mul_sum]
    have hterm : ∀ j : Fin n, (∑ k : Fin n, (c k)⁻¹ • (star (F k) * F k)) * (c j • ψ (P j)) =
        star (F j) := fun j ↦ by
      rw [Finset.sum_mul, Finset.sum_eq_single j]
      · rw [smul_mul_smul_comm, inv_mul_cancel₀ (hc_ne j), one_smul, mul_assoc, hFQ_eq j j]
        simp only [↓reduceIte]
        have hs := congrArg star (hQF_self j)
        simpa [((hP.isStarProjection j).map ψ).isSelfAdjoint.star_eq] using hs
      · intro k _ hkj
        rw [smul_mul_smul_comm, mul_assoc, hFQ_eq k j]
        simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    have hs := congrArg star hsum_F
    simpa [star_sum] using hs
  have hQ_unit : IsUnit Q_comb := isUnit_iff_exists.mpr ⟨G_inv, hQ_G, hG_Q⟩
  have hmap_eq : ψ ((∑ j ∈ Finset.univ.erase i, P j) + r • P i) = Q_comb := by
    dsimp only [Q_comb, c]
    rw [map_add, map_sum, ← Complex.coe_smul, map_smul,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hj_ne]
  rw [← isUnit_map_starAlgHom_iff ψ hψ, hmap_eq]
  exact hQ_unit

/-- **Theorem 1.2**: for an $n$-tuple of nontrivial projections
$(P_1, \dots, P_n) \in \mathbf{P}_n(\mathcal{A})$ in a unital complex $C^*$-algebra
$\mathcal{A}$ (with `A : Type u`), the following eight statements are equivalent:
1. `(P_1, ..., P_n)` is completeSpace in $\mathcal{A}$ (`IsComplete P`).
2. $H_\psi = \mathrm{Ran}(\psi(P_1)) \dotplus \cdots \dotplus \mathrm{Ran}(\psi(P_n))$ for every
   faithful unital $*$-representation $(\psi, H_\psi)$ of $\mathcal{A}$ in `Type u`.
3. $H_\psi = \mathrm{Ran}(\psi(P_1)) \dotplus \cdots \dotplus \mathrm{Ran}(\psi(P_n))$ for some
   faithful unital $*$-representation $(\psi, H_\psi)$ of $\mathcal{A}$ in `Type u`.
4. $\sum_{j \neq i} P_j + \lambda P_i \in \mathrm{GL}(\mathcal{A})$ for every $i$ and every
   $\lambda \in [1 - n, 0)$.
5. $\lambda (\sum_{j \neq i} P_j) + P_i \in \mathrm{GL}(\mathcal{A})$ for every $i$ and every
   $\lambda \in \mathbb{C} \setminus \{0\}$.
6. $S = \sum_{i=1}^n P_i$ is invertible in $\mathcal{A}$ and $P_i S^{-1} P_i = P_i$ for all $i$.
7. $S = \sum_{i=1}^n P_i$ is invertible in $\mathcal{A}$ and $P_i S^{-1} P_j = 0$ for $i \neq j$.
8. There exists an $n$-tuple of idempotents $(E_1, \dots, E_n)$ in $\mathcal{A}$ such that
   $E_i P_i = E_i$, $P_i E_i = P_i$ for all $i$, $E_i E_j = 0$ for $i \neq j$, and
   $\sum_{i=1}^n E_i = 1$. -/
theorem isComplete_tfae.{u} {A : Type u} [CStarAlgebra A] {n : ℕ} {P : Fin n → A}
    (hP : IsProjectionTuple P) :
    List.TFAE [
      IsComplete P,
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ψ : A →⋆ₐ[ℂ] (H →L[ℂ] H)), Function.Injective ψ →
        DirectSum.IsInternal (fun i : Fin n ↦ LinearMap.range (ψ (P i) : H →ₗ[ℂ] H)),
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (ψ : A →⋆ₐ[ℂ] (H →L[ℂ] H)), Function.Injective ψ ∧
        DirectSum.IsInternal (fun i : Fin n ↦ LinearMap.range (ψ (P i) : H →ₗ[ℂ] H)),
      ∀ (i : Fin n), ∀ r ∈ Set.Ico (1 - (n : ℝ)) 0,
        IsUnit ((∑ j ∈ Finset.univ.erase i, P j) + r • P i),
      ∀ (i : Fin n) (z : ℂ), z ≠ 0 →
        IsUnit (z • (∑ j ∈ Finset.univ.erase i, P j) + P i),
      ∃ u : Aˣ, (u : A) = ∑ i, P i ∧ ∀ i, P i * (↑u⁻¹ : A) * P i = P i,
      ∃ u : Aˣ, (u : A) = ∑ i, P i ∧ ∀ i j, i ≠ j → P i * (↑u⁻¹ : A) * P j = 0,
      ∃ E : Fin n → A,
        (∀ i, IsIdempotentElem (E i)) ∧
        (∀ i, E i * P i = E i ∧ P i * E i = P i) ∧
        (∀ i j, i ≠ j → E i * E j = 0) ∧
        ∑ i, E i = 1] := by
  classical
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have : Nontrivial A := hP.nontrivial
  -- (1) → (6)
  tfae_have 1 → 6 := fun hcomp ↦ by
    have hdecomp := hcomp.2
    obtain ⟨w, hw_sum⟩ := hdecomp.2 (1 : A)
    have hb_ex : ∀ i : Fin n, ∃ b : A, P i * b = (w i : A) := fun i ↦ (w i).2
    choose b hb using hb_ex
    have h1_eq : ∑ i : Fin n, P i * b i = 1 := by
      calc ∑ i : Fin n, P i * b i
          = ∑ i : Fin n, (w i : A) := Finset.sum_congr rfl fun i _ ↦ hb i
        _ = DirectSum.coeAddMonoidHom (fun i ↦ rightIdealSubmodule (P i)) w := by
            have hdecomp_w : ∀ z : ⨁ i : Fin n, rightIdealSubmodule (P i),
                DirectSum.coeAddMonoidHom (fun i ↦ rightIdealSubmodule (P i)) z =
                  ∑ i : Fin n, (z i : A) := fun z ↦ by
              induction z using DirectSum.induction_on with
              | zero => simp
              | of k u =>
                rw [DirectSum.coeAddMonoidHom_of, Finset.sum_eq_single k]
                · rw [DirectSum.of_eq_same]
                · intro j _ hjk
                  rw [DirectSum.of_eq_of_ne (β := fun m ↦ rightIdealSubmodule (P m)) k j u hjk,
                    Submodule.coe_zero]
                · intro hk; exact absurd (Finset.mem_univ k) hk
              | add z₁ z₂ ih₁ ih₂ =>
                rw [map_add, ih₁, ih₂, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ rfl
            exact (hdecomp_w w).symm
        _ = 1 := hw_sum
    obtain ⟨H, _, _, _, ψ, hψ_iso⟩ := exists_unital_isometric_starAlgHom A
    have hψ_inj : Function.Injective ψ := hψ_iso.injective
    let M : ℝ := ∑ i : Fin n, ‖b i‖ + 1
    have hM_pos : 0 < M := by
      dsimp only [M]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (b i)]
    let S : A := ∑ i, P i
    have hψS_unit : IsUnit (ψ S) := by
      let c : ℝ := (n : ℝ)⁻¹ * (M ^ 2)⁻¹
      have hn_pos : 0 < (n : ℝ) := by have := hP.1; positivity
      have hc_pos : 0 < c := by dsimp only [c]; positivity
      have hge : algebraMap ℝ (H →L[ℂ] H) c ≤ ψ S := by
        rw [ContinuousLinearMap.le_def]
        refine ⟨?_, fun x ↦ ?_⟩
        · have hS_sa : IsSelfAdjoint (ψ S) :=
            (isSelfAdjoint_sum Finset.univ fun i _ ↦ (hP.isStarProjection i).isSelfAdjoint).map ψ
          have hc_sa : IsSelfAdjoint (algebraMap ℝ (H →L[ℂ] H) c) := by
            rw [Algebra.algebraMap_eq_smul_one, IsSelfAdjoint, ← Complex.coe_smul, star_smul,
              Complex.star_def, Complex.conj_ofReal, star_one]
          rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
          exact hS_sa.sub hc_sa
        · change 0 ≤ (⟪(ψ S - algebraMap ℝ (H →L[ℂ] H) c) x, x⟫_ℂ).re
          have hre_xx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
            simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x
          rw [sub_apply, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul c (1 : H →L[ℂ] H),
            smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
            Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, hre_xx, sub_nonneg]
          have hx_eq : x = ∑ i : Fin n, ψ (P i) (ψ (b i) x) := by
            have h := congrArg (fun a : A ↦ ψ a x) h1_eq.symm
            simpa [map_sum, map_mul, sum_apply, mul_apply_eq_comp] using h
          have hnorm_le : ‖x‖ ^ 2 ≤ M * ∑ i : Fin n, ‖ψ (P i) x‖ * ‖x‖ := by
            have hre : ‖x‖ ^ 2 = ∑ i : Fin n, (⟪ψ (P i) x, ψ (b i) x⟫_ℂ).re := by
              have h1 : ⟪x, x⟫_ℂ = ∑ i : Fin n, ⟪x, ψ (P i) (ψ (b i) x)⟫_ℂ := by
                nth_rw 2 [hx_eq]
                rw [inner_sum]
              have h2 := congrArg Complex.re h1
              rw [hre_xx, Complex.re_sum] at h2
              rw [h2]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hQi : IsStarProjection (ψ (P i)) := (hP.isStarProjection i).map ψ
              rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
                hQi.isSelfAdjoint.star_eq]
            rw [hre]
            calc ∑ i : Fin n, (⟪ψ (P i) x, ψ (b i) x⟫_ℂ).re
                ≤ ∑ i : Fin n, ‖ψ (P i) x‖ * ‖ψ (b i) x‖ :=
                  Finset.sum_le_sum fun i _ ↦
                    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
              _ ≤ ∑ i : Fin n, ‖ψ (P i) x‖ * (‖b i‖ * ‖x‖) := by
                  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                  have hbi : ‖ψ (b i)‖ = ‖b i‖ :=
                    NonUnitalStarAlgHom.norm_map ψ.toNonUnitalStarAlgHom hψ_inj (b i)
                  exact hbi ▸ (ψ (b i)).le_opNorm x
              _ ≤ ∑ i : Fin n, ‖ψ (P i) x‖ * (M * ‖x‖) := by
                  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)) (norm_nonneg _)
                  dsimp only [M]
                  have hle_sum : ‖b i‖ ≤ ∑ j : Fin n, ‖b j‖ :=
                    Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j)) (Finset.mem_univ i)
                  linarith
              _ = M * ∑ i : Fin n, ‖ψ (P i) x‖ * ‖x‖ := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ by ring
          have hsum_P_re : (⟪ψ S x, x⟫_ℂ).re = ∑ i : Fin n, ‖ψ (P i) x‖ ^ 2 := by
            dsimp only [S]
            rw [map_sum, sum_apply, sum_inner, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hQi : IsStarProjection (ψ (P i)) := (hP.isStarProjection i).map ψ
            calc (⟪ψ (P i) x, x⟫_ℂ).re
                = (⟪ψ (P i) (ψ (P i) x), x⟫_ℂ).re := by
                    have hidem : ψ (P i) (ψ (P i) x) = ψ (P i) x := by
                      change (ψ (P i) * ψ (P i)) x = ψ (P i) x
                      rw [hQi.isIdempotentElem.eq]
                    rw [hidem]
              _ = (⟪ψ (P i) x, ψ (P i) x⟫_ℂ).re := by
                    rw [← ContinuousLinearMap.adjoint_inner_right,
                      ← ContinuousLinearMap.star_eq_adjoint, hQi.isSelfAdjoint.star_eq]
              _ = ‖ψ (P i) x‖ ^ 2 := by
                    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (ψ (P i) x)
          rw [hsum_P_re]
          have hcs : (∑ i : Fin n, ‖ψ (P i) x‖) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖ψ (P i) x‖ ^ 2 := by
            have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
              (f := fun i : Fin n ↦ ‖ψ (P i) x‖)
            simpa using h
          have hnorm_sum : ‖x‖ ≤ M * ∑ i : Fin n, ‖ψ (P i) x‖ := by
            by_cases hx0 : ‖x‖ = 0
            · rw [hx0]; positivity
            · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
              have h1 : ‖x‖ * ‖x‖ ≤ (M * ∑ i : Fin n, ‖ψ (P i) x‖) * ‖x‖ := by
                calc ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq ‖x‖).symm
                  _ ≤ M * ∑ i : Fin n, ‖ψ (P i) x‖ * ‖x‖ := hnorm_le
                  _ = (M * ∑ i : Fin n, ‖ψ (P i) x‖) * ‖x‖ := by rw [← Finset.sum_mul, mul_assoc]
              exact le_of_mul_le_mul_right h1 hx_pos
          have hsq_x : ‖x‖ ^ 2 ≤ M ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖ψ (P i) x‖ ^ 2) := by
            calc ‖x‖ ^ 2 ≤ (M * ∑ i : Fin n, ‖ψ (P i) x‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg x) hnorm_sum 2
              _ = M ^ 2 * (∑ i : Fin n, ‖ψ (P i) x‖) ^ 2 := by ring
              _ ≤ M ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖ψ (P i) x‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hcs (sq_nonneg M)
          calc c * ‖x‖ ^ 2
              ≤ c * (M ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖ψ (P i) x‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left hsq_x hc_pos.le
            _ = ∑ i : Fin n, ‖ψ (P i) x‖ ^ 2 := by
                dsimp only [c]
                field_simp [hn_pos.ne', hM_pos.ne']
      exact isUnit_of_algebraMap_le hc_pos hge
    have hS_unit : IsUnit S := (isUnit_map_starAlgHom_iff ψ hψ_inj).mp hψS_unit
    let u : Aˣ := hS_unit.unit
    have hu_eq : (u : A) = ∑ i, P i := IsUnit.unit_spec hS_unit
    refine ⟨u, hu_eq, fun i ↦ ?_⟩
    have hbij : Function.Bijective (DirectSum.coeAddMonoidHom fun j : Fin n ↦
        rightIdealSubmodule (P j)) := hdecomp
    let elem (j : Fin n) : rightIdealSubmodule (P j) :=
      ⟨P j * (↑u⁻¹ : A) * P i, ⟨(↑u⁻¹ : A) * P i, (mul_assoc _ _ _).symm⟩⟩
    let d₁ : ⨁ j : Fin n, rightIdealSubmodule (P j) :=
      ∑ j : Fin n, DirectSum.of (fun k ↦ rightIdealSubmodule (P k)) j (elem j)
    let d₂ : ⨁ j : Fin n, rightIdealSubmodule (P j) :=
      DirectSum.of (fun k ↦ rightIdealSubmodule (P k)) i ⟨P i, self_mem_rightIdealSubmodule (P i)⟩
    have hcoe_eq : DirectSum.coeAddMonoidHom (fun j ↦ rightIdealSubmodule (P j)) d₁ =
        DirectSum.coeAddMonoidHom (fun j ↦ rightIdealSubmodule (P j)) d₂ := by
      simp only [d₁, d₂, elem, map_sum, DirectSum.coeAddMonoidHom_of]
      calc ∑ j : Fin n, P j * (↑u⁻¹ : A) * P i
          = (∑ j : Fin n, P j) * (↑u⁻¹ : A) * P i := by rw [Finset.sum_mul, Finset.sum_mul]
        _ = (u : A) * (↑u⁻¹ : A) * P i := by rw [← hu_eq]
        _ = P i := by rw [u.mul_inv, one_mul]
    have hd_eq : d₁ = d₂ := hbij.1 hcoe_eq
    have hcomp_i : (d₁ i : A) = (d₂ i : A) := congrArg (fun z ↦ (z i : A)) hd_eq
    have hd₁_i : (d₁ i : A) = P i * (↑u⁻¹ : A) * P i := by
      have heval : ∀ s : Finset (Fin n),
          (∑ j ∈ s, DirectSum.of (fun k ↦ rightIdealSubmodule (P k)) j (elem j)) i =
            if i ∈ s then elem i else 0 := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, DirectSum.add_apply, ih]
          by_cases hia : i = a
          · subst hia; simp [ha, DirectSum.of_eq_same]
          · rw [DirectSum.of_eq_of_ne (β := fun k ↦ rightIdealSubmodule (P k)) a i (elem a) hia]
            simp [hia]
      simpa [d₁, elem] using congrArg Subtype.val (heval Finset.univ)
    have hd₂_i : (d₂ i : A) = P i := by simp [d₂, DirectSum.of_eq_same]
    rwa [hd₁_i, hd₂_i] at hcomp_i
  -- (6) → (7)
  tfae_have 6 → 7 := by
    rintro ⟨u, hu_eq, h6⟩
    refine ⟨u, hu_eq, fun i j hij ↦ ?_⟩
    let B : A := P i
    let C : A := ∑ k ∈ Finset.univ.erase i, P k
    have hB_nn : 0 ≤ B := (hP.isStarProjection i).nonneg
    have hB_ne : B ≠ 0 := hP.ne_zero i
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ (hP.isStarProjection k).nonneg
    have hC_ne : C ≠ 0 := by
      have ⟨k, hk_ne⟩ : ∃ k : Fin n, k ≠ i := by
        by_cases hi0 : i = ⟨0, by have := hP.1; omega⟩
        · exact ⟨⟨1, by have := hP.1; omega⟩, fun h ↦ by
            have hv := congrArg Fin.val (h.trans hi0); simp at hv⟩
        · exact ⟨⟨0, by have := hP.1; omega⟩, Ne.symm hi0⟩
      intro hC0
      have hPk_le : P k ≤ C :=
        Finset.single_le_sum (fun m _ ↦ (hP.isStarProjection m).nonneg)
          (Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩)
      rw [hC0] at hPk_le
      exact hP.ne_zero k (le_antisymm hPk_le (hP.isStarProjection k).nonneg)
    have hBC_sum : (u : A) = B + C := by
      rw [hu_eq]; dsimp only [B, C]
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have htfae := positive_pair_invertible_pencil_tfae hB_nn hB_ne hC_nn hC_ne
    have h2_prop : ∃ v : Aˣ, (v : A) = B + C ∧ B * (↑v⁻¹ : A) * B = B := ⟨u, hBC_sum, h6 i⟩
    have h4_prop : ∃ v : Aˣ, (v : A) = B + C ∧
        ∀ B' C' : A, 0 ≤ B' → B' ≤ B → 0 ≤ C' → C' ≤ C → B' * (↑v⁻¹ : A) * C' = 0 :=
      (htfae.out 2 4).mp h2_prop
    obtain ⟨u', hu'_eq, h4⟩ := h4_prop
    have hu_inv_eq : (↑u⁻¹ : A) = (↑u'⁻¹ : A) := by
      have huu' : u = u' := Units.ext (hBC_sum.trans hu'_eq.symm)
      rw [huu']
    rw [hu_inv_eq]
    have hPj_le : P j ≤ C :=
      Finset.single_le_sum (fun m _ ↦ (hP.isStarProjection m).nonneg)
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    exact h4 B (P j) hB_nn le_rfl (hP.isStarProjection j).nonneg hPj_le
  -- (7) → (8)
  tfae_have 7 → 8 := by
    rintro ⟨u, hu_eq, h7⟩
    have h6 : ∀ i : Fin n, P i * (↑u⁻¹ : A) * P i = P i := fun i ↦ by
      calc P i * (↑u⁻¹ : A) * P i
          = ∑ j : Fin n, P i * (↑u⁻¹ : A) * P j := by
              symm
              rw [Finset.sum_eq_single i]
              · intro j _ hji; exact h7 i j hji.symm
              · intro hi; exact absurd (Finset.mem_univ i) hi
        _ = P i * ((↑u⁻¹ : A) * (u : A)) := by
              rw [← Finset.mul_sum, ← hu_eq, mul_assoc]
        _ = P i := by rw [u.inv_mul, mul_one]
    let E : Fin n → A := fun i ↦ (↑u⁻¹ : A) * P i
    refine ⟨E, fun i ↦ ?_, fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_, ?_⟩
    · rw [IsIdempotentElem]
      dsimp only [E]
      calc ((↑u⁻¹ : A) * P i) * ((↑u⁻¹ : A) * P i)
          = (↑u⁻¹ : A) * (P i * (↑u⁻¹ : A) * P i) := by simp only [mul_assoc]
        _ = (↑u⁻¹ : A) * P i := by rw [h6 i]
    · dsimp only [E]
      rw [mul_assoc, (hP.isStarProjection i).isIdempotentElem.eq]
    · dsimp only [E]
      rw [← mul_assoc, h6 i]
    · dsimp only [E]
      calc ((↑u⁻¹ : A) * P i) * ((↑u⁻¹ : A) * P j)
          = (↑u⁻¹ : A) * (P i * (↑u⁻¹ : A) * P j) := by simp only [mul_assoc]
        _ = 0 := by rw [h7 i j hij, mul_zero]
    · dsimp only [E]
      rw [← Finset.mul_sum, ← hu_eq, u.inv_mul]
  -- (8) → (1)
  tfae_have 8 → 1 := by
    rintro ⟨E, hE_idem, hEP, hE_orth, hE_sum⟩
    let F : Fin n → A := fun i ↦ star (E i)
    refine ⟨hP, isDirectSumDecomposition_of_exists_idempotent ⟨F, fun i ↦ (hE_idem i).star,
      fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_, ?_⟩⟩
    · dsimp only [F]
      have hs := congrArg star (hEP i).2
      rwa [star_mul, (hP.isStarProjection i).isSelfAdjoint.star_eq] at hs
    · dsimp only [F]
      have hs := congrArg star (hEP i).1
      rwa [star_mul, (hP.isStarProjection i).isSelfAdjoint.star_eq] at hs
    · dsimp only [F]
      rw [← star_mul, hE_orth j i hij.symm, star_zero]
    · dsimp only [F]
      rw [← star_sum, hE_sum, star_one]
  -- (8) → (2)
  tfae_have 8 → 2 := by
    rintro ⟨E, hE_idem, hEP, hE_orth, hE_sum⟩ H _ _ _ ψ _
    let F : Fin n → (H →L[ℂ] H) := fun i ↦ ψ (star (E i))
    have hF_idem (i : Fin n) : IsIdempotentElem (F i) := by
      dsimp only [F]
      rw [IsIdempotentElem, ← map_mul, (hE_idem i).star.eq]
    have hF_orth (i j : Fin n) (hij : i ≠ j) : F i * F j = 0 := by
      dsimp only [F]
      rw [← map_mul, ← star_mul, hE_orth j i hij.symm, star_zero, map_zero]
    have hF_sum : ∑ i, F i = 1 := by
      dsimp only [F]
      rw [← map_sum, ← star_sum, hE_sum, star_one, map_one]
    have hrange_eq (i : Fin n) : LinearMap.range (ψ (P i) : H →ₗ[ℂ] H) =
        LinearMap.range (F i : H →ₗ[ℂ] H) := by
      have hFP : F i * ψ (P i) = ψ (P i) := by
        dsimp only [F]
        rw [← map_mul]
        have hs := congrArg star (hEP i).2
        rw [star_mul, (hP.isStarProjection i).isSelfAdjoint.star_eq] at hs
        rw [hs]
      have hPF : ψ (P i) * F i = F i := by
        dsimp only [F]
        rw [← map_mul]
        have hs := congrArg star (hEP i).1
        rw [star_mul, (hP.isStarProjection i).isSelfAdjoint.star_eq] at hs
        rw [hs]
      ext x
      simp only [LinearMap.mem_range]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨ψ (P i) y, by
          change (F i * ψ (P i)) y = x; rw [hFP]; exact hy⟩,
        fun ⟨y, hy⟩ ↦ ⟨F i y, by
          change (ψ (P i) * F i) y = x; rw [hPF]; exact hy⟩⟩
    have hfun_eq : (fun i : Fin n ↦ LinearMap.range (ψ (P i) : H →ₗ[ℂ] H)) =
        (fun i : Fin n ↦ LinearMap.range (F i : H →ₗ[ℂ] H)) := funext hrange_eq
    rw [hfun_eq]
    change Function.Bijective (DirectSum.coeAddMonoidHom fun i : Fin n ↦
      LinearMap.range (F i : H →ₗ[ℂ] H))
    let invFun : H → ⨁ i : Fin n, LinearMap.range (F i : H →ₗ[ℂ] H) := fun x ↦
      ∑ i : Fin n, DirectSum.of (fun j ↦ LinearMap.range (F j : H →ₗ[ℂ] H)) i ⟨F i x, x, rfl⟩
    refine ⟨fun z₁ z₂ hz ↦ ?_, fun x ↦ ⟨invFun x, ?_⟩⟩
    · have hcoe : ∀ z : ⨁ i : Fin n, LinearMap.range (F i : H →ₗ[ℂ] H),
          invFun (DirectSum.coeAddMonoidHom (fun i ↦ LinearMap.range (F i : H →ₗ[ℂ] H)) z) = z := by
        intro z
        induction z using DirectSum.induction_on with
        | zero =>
          simp only [invFun, map_zero]
          exact Finset.sum_eq_zero fun i _ ↦ by
            convert (DirectSum.of (fun j ↦ LinearMap.range (F j : H →ₗ[ℂ] H)) i).map_zero
        | of i u =>
          have hcomp (j : Fin n) : F j (u : H) = if j = i then (u : H) else 0 := by
            obtain ⟨w, hw⟩ := u.2
            by_cases hji : j = i
            · subst hji
              simp only [↓reduceIte, ← hw]
              change (F j * F j) w = F j w
              rw [(hF_idem j).eq]
            · simp only [hji, ↓reduceIte, ← hw]
              change (F j * F i) w = 0
              rw [hF_orth j i hji, zero_apply]
          dsimp only [invFun]
          rw [DirectSum.coeAddMonoidHom_of, Finset.sum_eq_single i]
          · congr 1; apply Subtype.ext; simpa using hcomp i
          · intro j _ hji
            have h0 : (⟨F j (u : H), (u : H), rfl⟩ : LinearMap.range (F j : H →ₗ[ℂ] H)) = 0 :=
              Subtype.ext (by simpa [hji] using hcomp j)
            rw [h0, map_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        | add a b iha ihb =>
          have hadd : ∀ x y : H, invFun (x + y) = invFun x + invFun y := fun x y ↦ by
            dsimp only [invFun]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hm : (⟨F j (x + y), x + y, rfl⟩ : LinearMap.range (F j : H →ₗ[ℂ] H)) =
                ⟨F j x, x, rfl⟩ + ⟨F j y, y, rfl⟩ := Subtype.ext (map_add (F j) x y)
            rw [hm, map_add]
          rw [map_add, hadd, iha, ihb]
      rw [← hcoe z₁, hz, hcoe z₂]
    · dsimp only [invFun]
      rw [map_sum]
      simp only [DirectSum.coeAddMonoidHom_of]
      calc ∑ i : Fin n, F i x = (∑ i : Fin n, F i) x := (sum_apply _ _ _).symm
        _ = x := by rw [hF_sum, one_apply_eq_self]
  -- (2) → (3)
  tfae_have 2 → 3 := fun h2 ↦ by
    obtain ⟨H, instN, instI, instC, ψ, hψ_iso⟩ := exists_unital_isometric_starAlgHom A
    exact ⟨H, instN, instI, instC, ψ, hψ_iso.injective, h2 H ψ hψ_iso.injective⟩
  -- (3) → (4)
  tfae_have 3 → 4 := by
    rintro ⟨H, _, _, _, ψ, hψ_inj, hH⟩
    exact isComplete_of_faithful_rep_range_decomp ψ hψ_inj hP hH
  -- (4) → (5)
  tfae_have 4 → 5 := fun h4 ↦ by
    have hr_neg1 : (-1 : ℝ) ∈ Set.Ico (1 - (n : ℝ)) 0 := by
      refine ⟨?_, by norm_num⟩
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hP.1
      linarith
    let S : A := ∑ j, P j
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (hP.isStarProjection j).nonneg
    have hS_unit : IsUnit S := by
      let i0 : Fin n := ⟨0, by have := hP.1; omega⟩
      let Y : A := ∑ j ∈ Finset.univ.erase i0, P j
      let X : A := Y + (-1 : ℝ) • P i0
      have hX_unit : IsUnit X := h4 i0 (-1) hr_neg1
      have hY_sa : IsSelfAdjoint Y :=
        isSelfAdjoint_sum (Finset.univ.erase i0) fun j _ ↦ (hP.isStarProjection j).isSelfAdjoint
      have hmP_sa : IsSelfAdjoint ((-1 : ℝ) • P i0) := by
        rw [IsSelfAdjoint, ← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
          (hP.isStarProjection i0).isSelfAdjoint.star_eq]
      have hX_sa : IsSelfAdjoint X := hY_sa.add hmP_sa
      have hXX_unit : IsUnit (X * X) := hX_unit.mul hX_unit
      have hXX_nn : 0 ≤ X * X := by
        nth_rw 1 [← hX_sa.star_eq]
        exact star_mul_self_nonneg X
      have hle1 : X * X ≤ (2 : ℝ) • (Y * Y + ((-1 : ℝ) • P i0) * ((-1 : ℝ) • P i0)) :=
        two_mul_add_sq_ge hY_sa hmP_sa
      have hYY_le : Y * Y ≤ ((Finset.univ.erase i0).card : ℝ) • Y :=
        sum_proj_sq_le (Finset.univ.erase i0) (fun j _ ↦ hP.isStarProjection j)
      have hcard_le : ((Finset.univ.erase i0).card : ℝ) ≤ (n : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
        have : 1 ≤ n := by have := hP.1; omega
        rw [Nat.cast_sub this, Nat.cast_one]
      have hn1_pos : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hP.1
        linarith
      have hY_nn : 0 ≤ Y := Finset.sum_nonneg fun j _ ↦ (hP.isStarProjection j).nonneg
      have hP_sq : ((-1 : ℝ) • P i0) * ((-1 : ℝ) • P i0) = P i0 := by
        rw [smul_mul_smul_comm, (hP.isStarProjection i0).isIdempotentElem.eq]; norm_num
      have hXX_le : X * X ≤ (2 * ((n : ℝ) - 1)) • S := by
        calc X * X
            ≤ (2 : ℝ) • (Y * Y + P i0) := by rw [← hP_sq]; exact hle1
          _ ≤ (2 : ℝ) • (((n : ℝ) - 1) • Y + ((n : ℝ) - 1) • P i0) := by
              refine smul_le_smul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
              · exact hYY_le.trans (smul_le_smul_of_nonneg_right hcard_le hY_nn)
              · simpa using smul_le_smul_of_nonneg_right hn1_pos (hP.isStarProjection i0).nonneg
          _ = (2 * ((n : ℝ) - 1)) • S := by
              rw [← smul_add, smul_smul]
              have hYS : Y + P i0 = S := by
                dsimp only [Y, S]
                rw [add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
              rw [hYS]
      have hpos : 0 < (2 * ((n : ℝ) - 1))⁻¹ := by positivity
      have hS_ge : (2 * ((n : ℝ) - 1))⁻¹ • (X * X) ≤ S := by
        have h := smul_le_smul_of_nonneg_left hXX_le hpos.le
        rwa [inv_smul_smul₀ (by positivity)] at h
      exact isUnit_of_ge_smul_pos_unit hXX_nn hXX_unit hpos hS_ge
    have hreal_all : ∀ (i : Fin n) (r : ℝ), r ≠ 0 →
        IsUnit ((∑ j ∈ Finset.univ.erase i, P j) + r • P i) := fun i r hr ↦ by
      rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
      · rcases le_or_gt (1 - (n : ℝ)) r with hr_ge | hr_lt
        · exact h4 i r ⟨hr_ge, hr_neg⟩
        · have hmr : (n : ℝ) - 1 < -r := by linarith
          have hu := isUnit_sum_other_sub_smul_of_hasInvertibleSum ⟨hP, hS_unit⟩ i hmr
          simpa [neg_smul, sub_eq_add_neg] using hu
      · let m : ℝ := min 1 r
        have hm_pos : 0 < m := lt_min zero_lt_one hr_pos
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, P j :=
          Finset.sum_nonneg fun j _ ↦ (hP.isStarProjection j).nonneg
        have hge : m • S ≤ (∑ j ∈ Finset.univ.erase i, P j) + r • P i := by
          have hS_split : S = (∑ j ∈ Finset.univ.erase i, P j) + P i := by
            dsimp only [S]
            rw [add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          rw [hS_split, smul_add]
          refine add_le_add ?_ (smul_le_smul_of_nonneg_right (min_le_right 1 r)
            (hP.isStarProjection i).nonneg)
          simpa only [one_smul] using smul_le_smul_of_nonneg_right (min_le_left 1 r) hsum_nn
        exact isUnit_of_ge_smul_pos_unit hS_nn hS_unit hm_pos hge
    intro i z hz
    let B : A := P i
    let C : A := ∑ j ∈ Finset.univ.erase i, P j
    have hB_nn : 0 ≤ B := (hP.isStarProjection i).nonneg
    have hB_ne : B ≠ 0 := hP.ne_zero i
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ (hP.isStarProjection j).nonneg
    have hC_ne : C ≠ 0 := by
      have ⟨k, hk_ne⟩ : ∃ k : Fin n, k ≠ i := by
        by_cases hi : i = ⟨0, by have := hP.1; omega⟩
        · exact ⟨⟨1, by have := hP.1; omega⟩, fun h ↦ by
            have hv := congrArg Fin.val (h.trans hi); simp at hv⟩
        · exact ⟨⟨0, by have := hP.1; omega⟩, Ne.symm hi⟩
      intro hC0
      have hPk_le : P k ≤ C :=
        Finset.single_le_sum (fun m _ ↦ (hP.isStarProjection m).nonneg)
          (Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩)
      rw [hC0] at hPk_le
      exact hP.ne_zero k (le_antisymm hPk_le (hP.isStarProjection k).nonneg)
    have hBC_real : ∀ r : ℝ, r ≠ 0 → IsUnit (r • B + C) := fun r hr ↦ by
      rw [add_comm]
      exact hreal_all i r hr
    obtain ⟨hBC_unit, Q, hQ, hB_eq, hC_eq⟩ :=
      exists_nontrivialProjection_conj_sqrt_of_forall_real_isUnit hB_nn hB_ne hC_nn hC_ne hBC_real
    have hsqrt_unit : IsUnit (CFC.sqrt (B + C)) := by
      obtain ⟨h1, h2⟩ := sqrt_mul_rpow_neg_half (add_nonneg hB_nn hC_nn) hBC_unit
      exact isUnit_iff_exists.mpr ⟨(B + C) ^ (-(1 / 2 : ℝ)), h1, h2⟩
    let sD : A := CFC.sqrt (B + C)
    have hB_sD : B = sD * Q * sD := hB_eq
    have hC_sD : C = sD * (1 - Q) * sD := hC_eq
    have hcomb_eq : z • C + B = sD * (z • (1 - Q) + Q) * sD := by
      calc z • C + B
          = z • (sD * (1 - Q) * sD) + sD * Q * sD := by rw [← hC_sD, ← hB_sD]
        _ = sD * (z • (1 - Q) + Q) * sD := by
              rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    have hmid_unit : IsUnit (z • (1 - Q) + Q) := by
      have hQ_sq : Q * Q = Q := hQ.1.isIdempotentElem.eq
      have h1Q_sq : (1 - Q) * (1 - Q) = 1 - Q := hQ.1.one_sub.isIdempotentElem.eq
      have hQ1Q : Q * (1 - Q) = 0 := hQ.1.mul_one_sub_self
      have h1QQ : (1 - Q) * Q = 0 := hQ.1.one_sub_mul_self
      refine isUnit_iff_exists.mpr ⟨z⁻¹ • (1 - Q) + Q, ?_, ?_⟩
      · calc (z • (1 - Q) + Q) * (z⁻¹ • (1 - Q) + Q)
            = (z • (1 - Q) + Q) * (z⁻¹ • (1 - Q)) + (z • (1 - Q) + Q) * Q := mul_add _ _ _
          _ = ((z • (1 - Q)) * (z⁻¹ • (1 - Q)) + Q * (z⁻¹ • (1 - Q))) +
              ((z • (1 - Q)) * Q + Q * Q) := by rw [add_mul, add_mul]
          _ = 1 := by
                rw [smul_mul_smul_comm, mul_inv_cancel₀ hz, one_smul, h1Q_sq,
                  mul_smul_comm, hQ1Q, smul_zero, add_zero,
                  smul_mul_assoc, h1QQ, smul_zero, zero_add, hQ_sq, sub_add_cancel]
      · calc (z⁻¹ • (1 - Q) + Q) * (z • (1 - Q) + Q)
            = (z⁻¹ • (1 - Q) + Q) * (z • (1 - Q)) + (z⁻¹ • (1 - Q) + Q) * Q := mul_add _ _ _
          _ = ((z⁻¹ • (1 - Q)) * (z • (1 - Q)) + Q * (z • (1 - Q))) +
              ((z⁻¹ • (1 - Q)) * Q + Q * Q) := by rw [add_mul, add_mul]
          _ = 1 := by
                rw [smul_mul_smul_comm, inv_mul_cancel₀ hz, one_smul, h1Q_sq,
                  mul_smul_comm, hQ1Q, smul_zero, add_zero,
                  smul_mul_assoc, h1QQ, smul_zero, zero_add, hQ_sq, sub_add_cancel]
    rw [hcomb_eq]
    exact (hsqrt_unit.mul hmid_unit).mul hsqrt_unit
  -- (5) → (6)
  tfae_have 5 → 6 := fun h5 ↦ by
    have h1_unit : IsUnit (∑ j, P j) := by
      let i0 : Fin n := ⟨0, by have := hP.1; omega⟩
      have hu := h5 i0 1 one_ne_zero
      rw [one_smul, add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hu
      exact hu
    let u : Aˣ := h1_unit.unit
    have hu_eq : (u : A) = ∑ j, P j := IsUnit.unit_spec h1_unit
    refine ⟨u, hu_eq, fun i ↦ ?_⟩
    let B : A := P i
    let C : A := ∑ j ∈ Finset.univ.erase i, P j
    have hB_nn : 0 ≤ B := (hP.isStarProjection i).nonneg
    have hB_ne : B ≠ 0 := hP.ne_zero i
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ (hP.isStarProjection j).nonneg
    have hC_ne : C ≠ 0 := by
      have ⟨k, hk_ne⟩ : ∃ k : Fin n, k ≠ i := by
        by_cases hi : i = ⟨0, by have := hP.1; omega⟩
        · exact ⟨⟨1, by have := hP.1; omega⟩, fun h ↦ by
            have hv := congrArg Fin.val (h.trans hi); simp at hv⟩
        · exact ⟨⟨0, by have := hP.1; omega⟩, Ne.symm hi⟩
      intro hC0
      have hPk_le : P k ≤ C :=
        Finset.single_le_sum (fun m _ ↦ (hP.isStarProjection m).nonneg)
          (Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩)
      rw [hC0] at hPk_le
      exact hP.ne_zero k (le_antisymm hPk_le (hP.isStarProjection k).nonneg)
    have hreal : ∀ r : ℝ, r ≠ 0 → IsUnit (r • B + C) := fun r hr ↦ by
      have hrc : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hr)
      have hu_c := h5 i ((r⁻¹ : ℝ) : ℂ) hrc
      rw [Complex.coe_smul] at hu_c
      have hscale : r • B + C = r • (r⁻¹ • C + B) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hr, one_smul, add_comm]
      rw [hscale]
      have hr_u : IsUnit (algebraMap ℝ A r) := (isUnit_iff_ne_zero.mpr hr).map (algebraMap ℝ A)
      have hsmul_eq : r • (r⁻¹ • C + B) = algebraMap ℝ A r * (r⁻¹ • C + B) := by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [hsmul_eq]
      exact hr_u.mul hu_c
    have h12 := ((positive_pair_invertible_pencil_tfae hB_nn hB_ne hC_nn hC_ne).out 1 2).mp hreal
    obtain ⟨u', hu'_eq, hBB⟩ := h12
    have hBC_sum : (u : A) = B + C := by
      rw [hu_eq]; dsimp only [B, C]
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hu_eq' : u = u' := Units.ext (hBC_sum.trans hu'_eq.symm)
    rwa [hu_eq']
  tfae_finish

/-- Every completeSpace $n$-tuple of projections has invertible sum:
$\mathbf{PC}_n(\mathcal{A}) \subseteq \mathbf{PI}_n(\mathcal{A})$. -/
theorem IsComplete.hasInvertibleSum {A : Type*} [CStarAlgebra A] {n : ℕ} {P : Fin n → A}
    (hP : IsComplete P) : HasInvertibleSum P := by
  obtain ⟨u, hu_eq, -⟩ := ((isComplete_tfae hP.1).out 1 6).mp hP
  exact ⟨hP.1, hu_eq ▸ u.isUnit⟩

/-- Inclusion $\mathbf{PC}_n(\mathcal{A}) \subseteq \mathbf{PI}_n(\mathcal{A})$. -/
theorem completeProjectionSet_subset_invertibleSumSet (n : ℕ) (A : Type*) [CStarAlgebra A] :
    completeProjectionSet n A ⊆ invertibleSumSet n A :=
  fun _ h ↦ h.hasInvertibleSum

/-- Diagonal compression identity $P_i A^{-1} P_i = P_i$ for completeSpace projection tuples. -/
theorem IsComplete.mul_inv_sum_mul_self {A : Type*} [CStarAlgebra A] {n : ℕ} {P : Fin n → A}
    (hP : IsComplete P) {u : Aˣ} (hu : (u : A) = ∑ i, P i) (i : Fin n) :
    P i * (↑u⁻¹ : A) * P i = P i := by
  obtain ⟨u', hu'_eq, h6⟩ := ((isComplete_tfae hP.1).out 1 6).mp hP
  have heq : u = u' := Units.ext (hu.trans hu'_eq.symm)
  exact heq ▸ h6 i

/-- Off-diagonal annihilation $P_i A^{-1} P_j = 0$ ($i \neq j$) for completeSpace projection
tuples. -/
theorem IsComplete.mul_inv_sum_mul_of_ne {A : Type*} [CStarAlgebra A] {n : ℕ} {P : Fin n → A}
    (hP : IsComplete P) {u : Aˣ} (hu : (u : A) = ∑ i, P i) {i j : Fin n} (hij : i ≠ j) :
    P i * (↑u⁻¹ : A) * P j = 0 := by
  obtain ⟨u', hu'_eq, h7⟩ := ((isComplete_tfae hP.1).out 1 7).mp hP
  have heq : u = u' := Units.ext (hu.trans hu'_eq.symm)
  exact heq ▸ h7 i j hij

end MainEquivalence

/-! ### Section 1.2: Remark 1.5(1), Hilbert-Space Specialization, and Buckholtz's Corollary 1.6 -/

section CounterexampleRemark

/-- **Remark 1.5(1)**: on $H^{(4)} = \mathbb{C}^4$ (modeled as
`CStarMatrix (Fin 4) (Fin 4) ℂ`), the $3$-tuple of nontrivial projections
$P_1 = \mathrm{diag}(1, 1, 0, 0)$, $P_2 = \mathrm{diag}(1, 0, 1, 0)$,
$P_3 = \mathrm{diag}(1, 0, 0, 1)$ satisfies $P_i - \sum_{j \neq i} P_j \in \mathrm{GL}(\mathcal{A})$
for every $i \in \{1, 2, 3\}$, while $P_2 + P_3 - 2 P_1$ is not invertible and $(P_1, P_2, P_3)$
is not completeSpace. -/
theorem exists_finThree_sub_other_isUnit_not_isComplete :
    ∃ P : Fin 3 → CStarMatrix (Fin 4) (Fin 4) ℂ,
      IsProjectionTuple P ∧
      (∀ i : Fin 3, IsUnit (P i - ∑ j ∈ Finset.univ.erase i, P j)) ∧
      ¬ IsUnit (P 1 + P 2 - (2 : ℝ) • P 0) ∧
      ¬ IsComplete P := by
  classical
  let d : Fin 3 → Fin 4 → ℂ
    | 0 => ![1, 1, 0, 0]
    | 1 => ![1, 0, 1, 0]
    | 2 => ![1, 0, 0, 1]
  let P : Fin 3 → CStarMatrix (Fin 4) (Fin 4) ℂ :=
    fun i ↦ CStarMatrix.ofMatrix (Matrix.diagonal (d i))
  have hP_proj : ∀ i : Fin 3, IsStarProjection (P i) := fun i ↦ by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]; apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_mul]
      simp only [P, Equiv.symm_apply_apply, Matrix.diagonal_mul_diagonal]
      congr 1; ext k; fin_cases i <;> fin_cases k <;> simp [d]
    · rw [IsSelfAdjoint]; apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_star]
      ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp [P, d, Matrix.conjTranspose_apply]
  have hP_tuple : IsProjectionTuple P := by
    refine ⟨by norm_num, fun i ↦ ⟨hP_proj i, ?_, ?_⟩⟩
    · intro h0
      have h00 := congr_fun (congr_fun (congrArg CStarMatrix.ofMatrix.symm h0) 0) 0
      fin_cases i <;> simp [P, d] at h00
    · intro h1
      fin_cases i
      · have h := congr_fun (congr_fun (congrArg CStarMatrix.ofMatrix.symm h1) 2) 2
        simp [P, d] at h
      · have h := congr_fun (congr_fun (congrArg CStarMatrix.ofMatrix.symm h1) 1) 1
        simp [P, d] at h
      · have h := congr_fun (congr_fun (congrArg CStarMatrix.ofMatrix.symm h1) 1) 1
        simp [P, d] at h
  have hdiff_unit : ∀ i : Fin 3, IsUnit (P i - ∑ j ∈ Finset.univ.erase i, P j) := fun i ↦ by
    have hsq : (P i - ∑ j ∈ Finset.univ.erase i, P j) *
        (P i - ∑ j ∈ Finset.univ.erase i, P j) = 1 := by
      apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_mul]
      have herase : CStarMatrix.ofMatrix.symm (P i - ∑ j ∈ Finset.univ.erase i, P j) =
          Matrix.diagonal fun k ↦ d i k - ∑ j ∈ Finset.univ.erase i, d j k := by
        fin_cases i
        · change CStarMatrix.ofMatrix.symm (P 0 - ∑ j ∈ Finset.univ.erase 0, P j) =
            Matrix.diagonal fun k ↦ d 0 k - ∑ j ∈ Finset.univ.erase 0, d j k
          have he : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
          simp only [he, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
          ext a b
          change (P 0 - (P 1 + P 2)) a b =
            Matrix.diagonal (fun k ↦ d 0 k - (d 1 k + d 2 k)) a b
          fin_cases a <;> fin_cases b <;> simp [P, d]
        · change CStarMatrix.ofMatrix.symm (P 1 - ∑ j ∈ Finset.univ.erase 1, P j) =
            Matrix.diagonal fun k ↦ d 1 k - ∑ j ∈ Finset.univ.erase 1, d j k
          have he : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
          simp only [he, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
          ext a b
          change (P 1 - (P 0 + P 2)) a b =
            Matrix.diagonal (fun k ↦ d 1 k - (d 0 k + d 2 k)) a b
          fin_cases a <;> fin_cases b <;> simp [P, d]
        · change CStarMatrix.ofMatrix.symm (P 2 - ∑ j ∈ Finset.univ.erase 2, P j) =
            Matrix.diagonal fun k ↦ d 2 k - ∑ j ∈ Finset.univ.erase 2, d j k
          have he : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
          simp only [he, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
          ext a b
          change (P 2 - (P 0 + P 1)) a b =
            Matrix.diagonal (fun k ↦ d 2 k - (d 0 k + d 1 k)) a b
          fin_cases a <;> fin_cases b <;> simp [P, d]
      rw [herase, Matrix.diagonal_mul_diagonal]
      ext a b
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp [d, Fin.sum_univ_three]
    exact isUnit_iff_exists.mpr ⟨_, hsq, hsq⟩
  have hnot_unit : ¬ IsUnit (P 1 + P 2 - (2 : ℝ) • P 0) := by
    rintro ⟨u, hu⟩
    let e₀ : CStarMatrix (Fin 4) (Fin 4) ℂ :=
      CStarMatrix.ofMatrix (Matrix.diagonal ![1, 0, 0, 0])
    have he₀_mul : e₀ * (P 1 + P 2 - (2 : ℝ) • P 0) = 0 := by
      apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_mul]
      have hcomb : CStarMatrix.ofMatrix.symm (P 1 + P 2 - (2 : ℝ) • P 0) =
          Matrix.diagonal ![0, -2, 1, 1] := by
        ext a b
        change (P 1 + P 2 - (2 : ℝ) • P 0) a b = Matrix.diagonal ![0, -2, 1, 1] a b
        (fin_cases a <;> fin_cases b <;> simp [P, d]); norm_num
      rw [hcomb]
      simp only [e₀, Equiv.symm_apply_apply, Matrix.diagonal_mul_diagonal]
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    have he₀_eq : e₀ = 0 := calc
      e₀ = e₀ * ((u : CStarMatrix (Fin 4) (Fin 4) ℂ) * (↑u⁻¹ : CStarMatrix (Fin 4) (Fin 4) ℂ)) := by
          rw [u.mul_inv, mul_one]
      _ = (e₀ * (P 1 + P 2 - (2 : ℝ) • P 0)) * (↑u⁻¹ : CStarMatrix (Fin 4) (Fin 4) ℂ) := by
          rw [← mul_assoc, hu]
      _ = 0 := by rw [he₀_mul, zero_mul]
    have h00 := congr_fun (congr_fun (congrArg CStarMatrix.ofMatrix.symm he₀_eq) 0) 0
    simp [e₀] at h00
  have hnot_comp : ¬ IsComplete P := fun hcomp ↦ by
    have h4 := ((isComplete_tfae hP_tuple).out 1 4).mp hcomp
    have hr : (-2 : ℝ) ∈ Set.Ico (1 - (3 : ℝ)) 0 := by norm_num
    have hu := h4 0 (-2) hr
    have hsum_eq : (∑ j ∈ Finset.univ.erase (0 : Fin 3), P j) + (-2 : ℝ) • P 0 =
        P 1 + P 2 - (2 : ℝ) • P 0 := by
      have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
      rw [herase, Finset.sum_pair (by decide), neg_smul, sub_eq_add_neg]
    exact hnot_unit (hsum_eq ▸ hu)
  exact ⟨P, hP_tuple, hdiff_unit, hnot_unit, hnot_comp⟩

end CounterexampleRemark

section HilbertSpaceSpecialization

/-- Injective unital $*$-algebra homomorphisms between arbitrary unital $C^*$-algebras preserve and
reflect completeness of $n$-tuples of projections across arbitrary universe levels. -/
theorem isComplete_iff_of_injective_starAlgHom.{u, v} {A : Type u} {B : Type v}
    [CStarAlgebra A] [CStarAlgebra B] (ψ : A →⋆ₐ[ℂ] B) (hψ : Function.Injective ψ)
    {n : ℕ} {P : Fin n → A} (hP : IsProjectionTuple P) :
    IsComplete P ↔ IsComplete (fun i ↦ ψ (P i)) := by
  have hψP : IsProjectionTuple (fun i ↦ ψ (P i)) := hP.map ψ hψ
  refine ⟨fun hcomp ↦ ?_, fun hcompB ↦ ?_⟩
  · obtain ⟨E, hE_idem, hEP, hE_orth, hE_sum⟩ := ((isComplete_tfae hP).out 1 8).mp hcomp
    have h8B : ∃ F : Fin n → B,
        (∀ i, IsIdempotentElem (F i)) ∧
        (∀ i, F i * ψ (P i) = F i ∧ ψ (P i) * F i = ψ (P i)) ∧
        (∀ i j, i ≠ j → F i * F j = 0) ∧
        ∑ i, F i = 1 := by
      refine ⟨fun i ↦ ψ (E i), fun i ↦ ?_, fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_, ?_⟩
      · rw [IsIdempotentElem, ← map_mul, (hE_idem i).eq]
      · rw [← map_mul, (hEP i).1]
      · rw [← map_mul, (hEP i).2]
      · rw [← map_mul, hE_orth i j hij, map_zero]
      · rw [← map_sum, hE_sum, map_one]
    exact ((isComplete_tfae hψP).out 8 1).mp h8B
  · have h4B := ((isComplete_tfae hψP).out 1 4).mp hcompB
    refine ((isComplete_tfae hP).out 4 1).mp fun i r hr ↦ ?_
    have huB := h4B i r hr
    have hmap : (∑ j ∈ Finset.univ.erase i, ψ (P j)) + r • ψ (P i) =
        ψ ((∑ j ∈ Finset.univ.erase i, P j) + r • P i) := by
      rw [map_add, map_sum, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]
    rw [hmap] at huB
    exact (isUnit_map_starAlgHom_iff ψ hψ).mp huB

/-- Specialization of **Theorem 1.2** (`\label{th1}`, (1) $\Leftrightarrow$ (2)) to
$\mathcal{A} = \mathcal{B}(H)$: an $n$-tuple of nontrivial projections
$(P_1, \dots, P_n) \in \mathbf{P}_n(\mathcal{B}(H))$ is completeSpace in $\mathcal{B}(H)$ if and
only
if $H = \mathrm{Ran}(P_1) \dotplus \cdots \dotplus \mathrm{Ran}(P_n)$. -/
theorem isComplete_iff_directSum_range {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {P : Fin n → (H →L[ℂ] H)}
    (hP : IsProjectionTuple P) :
    IsComplete P ↔
      DirectSum.IsInternal (fun i : Fin n ↦ LinearMap.range (P i : H →ₗ[ℂ] H)) := by
  refine ⟨fun hcomp ↦ ?_, fun hH ↦ ?_⟩
  · have h2 := ((isComplete_tfae hP).out 1 2).mp hcomp
    exact h2 H (StarAlgHom.id ℂ (H →L[ℂ] H)) Function.injective_id
  · refine ((isComplete_tfae hP).out 3 1).mp ?_
    exact ⟨H, inferInstance, inferInstance, inferInstance,
      StarAlgHom.id ℂ (H →L[ℂ] H), Function.injective_id, hH⟩

/-- Full universe-polymorphic faithful-representation criterion of **Theorem 1.2** (`\label{th1}`,
(1) $\Leftrightarrow$ (2) $\Leftrightarrow$ (3)): for any unital $C^*$-algebra `A : Type u`, any
complex Hilbert space `H : Type v`, and any injective unital $*$-representation
`ψ : A →⋆ₐ[ℂ] (H →L[ℂ] H)`, $(P_1, \dots, P_n) \in \mathbf{P}_n(\mathcal{A})$ is completeSpace in
$\mathcal{A}$ if and only if $H = \mathrm{Ran}(\psi(P_1)) \dotplus \cdots \dotplus
\mathrm{Ran}(\psi(P_n))$. -/
theorem isComplete_iff_directSum_range_of_injective.{u, v} {A : Type u} {H : Type v}
    [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hψ : Function.Injective ψ)
    {n : ℕ} {P : Fin n → A} (hP : IsProjectionTuple P) :
    IsComplete P ↔
      DirectSum.IsInternal (fun i : Fin n ↦ LinearMap.range (ψ (P i) : H →ₗ[ℂ] H)) :=
  (isComplete_iff_of_injective_starAlgHom ψ hψ hP).trans
    (isComplete_iff_directSum_range (hP.map ψ hψ))

/-- **Remark 1.5(1) on general Hilbert spaces**: for every nontrivial complex
Hilbert space $H$, on the $4$-fold Hilbert direct sum $H^{(4)} = \bigoplus_{k=1}^4 H$
(`PiLp 2 (fun _ : Fin 4 ↦ H)`), the $3$-tuple of block projections
$P_1 = I \oplus I \oplus 0 \oplus 0$, $P_2 = I \oplus 0 \oplus I \oplus 0$,
$P_3 = I \oplus 0 \oplus 0 \oplus I$ satisfies $P_i - \sum_{j \neq i} P_j \in
\mathrm{GL}(\mathcal{B}(H^{(4)}))$ for every $i \in \{1, 2, 3\}$, while
$P_2 + P_3 - 2 P_1$ is not invertible and $(P_1, P_2, P_3)$ is not completeSpace in
$\mathcal{B}(H^{(4)})$ (equivalently, the ranges do not form an internal direct sum of $H^{(4)}$).
-/
theorem exists_finThree_sub_other_isUnit_not_isComplete_clm (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    ∃ P : Fin 3 → (PiLp 2 (fun _ : Fin 4 ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin 4 ↦ H)),
      IsProjectionTuple P ∧
      (∀ i : Fin 3, IsUnit (P i - ∑ j ∈ Finset.univ.erase i, P j)) ∧
      ¬ IsUnit (P 1 + P 2 - (2 : ℝ) • P 0) ∧
      ¬ IsComplete P := by
  classical
  let H4 := PiLp 2 (fun _ : Fin 4 ↦ H)
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 ↦ H)
  let diagOp : (Fin 4 → ℂ) → (H4 →L[ℂ] H4) := fun c ↦
    e.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k ↦ c k • PiLp.proj 2 (fun _ : Fin 4 ↦ H) k)
  have hdiag_apply : ∀ (c : Fin 4 → ℂ) (x : H4) (k : Fin 4), (diagOp c x) k = c k • x k :=
    fun _ _ _ ↦ rfl
  let φ : (Fin 4 → ℂ) →⋆ₐ[ℂ] (H4 →L[ℂ] H4) :=
    { toFun := diagOp
      map_one' := ContinuousLinearMap.ext fun x ↦ PiLp.ext fun k ↦ by simp [hdiag_apply]
      map_mul' := fun c₁ c₂ ↦ ContinuousLinearMap.ext fun x ↦ PiLp.ext fun k ↦ by
        simp [hdiag_apply, mul_smul]
      map_zero' := ContinuousLinearMap.ext fun x ↦ PiLp.ext fun k ↦ by simp [hdiag_apply]
      map_add' := fun c₁ c₂ ↦ ContinuousLinearMap.ext fun x ↦ PiLp.ext fun k ↦ by
        rw [add_apply, PiLp.add_apply, hdiag_apply, hdiag_apply, hdiag_apply, Pi.add_apply,
          add_smul]
      commutes' := fun z ↦ ContinuousLinearMap.ext fun x ↦ PiLp.ext fun k ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_apply,
          one_apply_eq_self, PiLp.smul_apply, hdiag_apply]
        simp
      map_star' := fun c ↦ ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        change ∑ k : Fin 4, ⟪(diagOp (star c) x) k, y k⟫_ℂ =
          ∑ k : Fin 4, ⟪x k, (diagOp c y) k⟫_ℂ
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hdiag_apply, hdiag_apply, inner_smul_left, inner_smul_right, Pi.star_apply]
        simp }
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hφ_inj : Function.Injective φ := fun c₁ c₂ hEq ↦ by
    ext k
    have hk := congrArg (fun T : H4 →L[ℂ] H4 ↦ (T (e.symm (Pi.single k v))) k) hEq
    change (diagOp c₁ (e.symm (Pi.single k v))) k = (diagOp c₂ (e.symm (Pi.single k v))) k at hk
    rw [hdiag_apply, hdiag_apply] at hk
    have hv_k : (e.symm (Pi.single k v)) k = v := by simp [e]
    rw [hv_k] at hk
    have hsub : (c₁ k - c₂ k) • v = 0 := by rw [sub_smul, sub_eq_zero]; exact hk
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
  let d : Fin 3 → (Fin 4 → ℂ)
    | 0 => ![1, 1, 0, 0]
    | 1 => ![1, 0, 1, 0]
    | 2 => ![1, 0, 0, 1]
  have hd_proj : IsProjectionTuple d := by
    refine ⟨by norm_num, fun i ↦ ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
    · rw [IsIdempotentElem]; ext k; fin_cases i <;> fin_cases k <;> simp [d]
    · rw [IsSelfAdjoint]; ext k; fin_cases i <;> fin_cases k <;> simp [d]
    · intro h0; have hk := congr_fun h0 0; fin_cases i <;> simp [d] at hk
    · intro h1
      fin_cases i
      · have hk := congr_fun h1 2; simp [d] at hk
      · have hk := congr_fun h1 1; simp [d] at hk
      · have hk := congr_fun h1 1; simp [d] at hk
  have hd_diff_unit : ∀ i : Fin 3, IsUnit (d i - ∑ j ∈ Finset.univ.erase i, d j) := fun i ↦ by
    have hsq : (d i - ∑ j ∈ Finset.univ.erase i, d j) *
        (d i - ∑ j ∈ Finset.univ.erase i, d j) = 1 := by
      fin_cases i
      · change (d 0 - ∑ j ∈ Finset.univ.erase 0, d j) *
          (d 0 - ∑ j ∈ Finset.univ.erase 0, d j) = 1
        have he : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
        rw [he, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
        ext k; fin_cases k <;> simp [d]
      · change (d 1 - ∑ j ∈ Finset.univ.erase 1, d j) *
          (d 1 - ∑ j ∈ Finset.univ.erase 1, d j) = 1
        have he : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
        rw [he, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
        ext k; fin_cases k <;> simp [d]
      · change (d 2 - ∑ j ∈ Finset.univ.erase 2, d j) *
          (d 2 - ∑ j ∈ Finset.univ.erase 2, d j) = 1
        have he : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
        rw [he, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
        ext k; fin_cases k <;> simp [d]
    exact isUnit_iff_exists.mpr ⟨_, hsq, hsq⟩
  have hd_not_unit : ¬ IsUnit (d 1 + d 2 - (2 : ℝ) • d 0) := by
    rintro ⟨u, hu⟩
    have h0 := congr_fun u.mul_inv 0
    rw [hu] at h0
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, d,
      Matrix.cons_val_zero, Complex.real_smul] at h0
    norm_num at h0
  have hd_not_comp : ¬ IsComplete d := fun hcomp ↦ by
    have h4 := ((isComplete_tfae hd_proj).out 1 4).mp hcomp
    have hu := h4 0 (-2) (by norm_num)
    have hsum_eq : (∑ j ∈ Finset.univ.erase (0 : Fin 3), d j) + (-2 : ℝ) • d 0 =
        d 1 + d 2 - (2 : ℝ) • d 0 := by
      have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
      rw [herase, Finset.sum_pair (by decide), neg_smul, sub_eq_add_neg]
    exact hd_not_unit (hsum_eq ▸ hu)
  refine ⟨fun i ↦ φ (d i), hd_proj.map φ hφ_inj, fun i ↦ ?_, ?_, ?_⟩
  · have hmap : φ (d i) - ∑ j ∈ Finset.univ.erase i, φ (d j) =
        φ (d i - ∑ j ∈ Finset.univ.erase i, d j) := by rw [map_sub, map_sum]
    rw [hmap]
    exact (hd_diff_unit i).map φ
  · have hmap : φ (d 1) + φ (d 2) - (2 : ℝ) • φ (d 0) =
        φ (d 1 + d 2 - (2 : ℝ) • d 0) := by
      rw [map_sub, map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]
    rw [hmap, isUnit_map_starAlgHom_iff φ hφ_inj]
    exact hd_not_unit
  · exact fun hc ↦ hd_not_comp ((isComplete_iff_of_injective_starAlgHom φ hφ_inj hd_proj).mpr hc)

/-- **Corollary 1.6** (Buckholtz, `\cite[Theorem 1]{BU}`): for nontrivial projections
$P_1, P_2 \in \mathcal{B}(H)$ on a complex Hilbert space $H$,
$H = \mathrm{Ran}(P_1) \dotplus \mathrm{Ran}(P_2)$ holds if and only if $P_1 - P_2$ is invertible
in $\mathcal{B}(H)$. -/
theorem directSum_range_finTwo_iff_isUnit_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : Fin 2 → (H →L[ℂ] H)}
    (hP : IsProjectionTuple P) :
    DirectSum.IsInternal (fun i : Fin 2 ↦ LinearMap.range (P i : H →ₗ[ℂ] H)) ↔
      IsUnit (P 0 - P 1) := by
  classical
  rw [← isComplete_iff_directSum_range hP]
  refine ⟨fun hcomp ↦ ?_, fun hsub_unit ↦ ?_⟩
  · have h4 := ((isComplete_tfae hP).out 1 4).mp hcomp
    have hr : (-1 : ℝ) ∈ Set.Ico (1 - (2 : ℝ)) 0 := by norm_num
    have hu := h4 1 (-1) hr
    have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [herase, Finset.sum_singleton, neg_one_smul, ← sub_eq_add_neg] at hu
    exact hu
  · have hsum_unit : IsUnit (P 0 + P 1) := by
      have hdiff_sa : IsSelfAdjoint (P 0 - P 1) :=
        (hP.isStarProjection 0).isSelfAdjoint.sub (hP.isStarProjection 1).isSelfAdjoint
      have hsq_nn : 0 ≤ (P 0 - P 1) * (P 0 - P 1) := by
        nth_rw 1 [← hdiff_sa.star_eq]
        exact star_mul_self_nonneg _
      have hsq_unit : IsUnit ((P 0 - P 1) * (P 0 - P 1)) := hsub_unit.mul hsub_unit
      have hle : (P 0 - P 1) * (P 0 - P 1) ≤ (2 : ℝ) • (P 0 + P 1) := by
        have hsum_ident : (2 : ℝ) • (P 0 + P 1) - (P 0 - P 1) * (P 0 - P 1) =
            (P 0 + P 1) * (P 0 + P 1) := by
          have hp0 : P 0 * P 0 = P 0 := (hP.isStarProjection 0).isIdempotentElem.eq
          have hp1 : P 1 * P 1 = P 1 := (hP.isStarProjection 1).isIdempotentElem.eq
          rw [two_smul]
          noncomm_ring [hp0, hp1]
        have hsum_sa : IsSelfAdjoint (P 0 + P 1) :=
          (hP.isStarProjection 0).isSelfAdjoint.add (hP.isStarProjection 1).isSelfAdjoint
        rw [← sub_nonneg, hsum_ident]
        nth_rw 1 [← hsum_sa.star_eq]
        exact star_mul_self_nonneg _
      have hge : (2 : ℝ)⁻¹ • ((P 0 - P 1) * (P 0 - P 1)) ≤ P 0 + P 1 := by
        have h := smul_le_smul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2⁻¹)
        rwa [inv_smul_smul₀ (by norm_num)] at h
      exact isUnit_of_ge_smul_pos_unit hsq_nn hsq_unit (by norm_num) hge
    have hPI : HasInvertibleSum P := ⟨hP, by simpa [Fin.sum_univ_two] using hsum_unit⟩
    refine ((isComplete_tfae hP).out 4 1).mp fun i r hr ↦ ?_
    have hr_ge : -1 ≤ r := by
      have h1 : 1 - ((2 : ℕ) : ℝ) ≤ r := hr.1
      norm_num at h1
      exact h1
    have hr_lt : r < 0 := hr.2
    have herase0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have herase1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rcases eq_or_lt_of_le hr_ge with rfl | hr_gt
    · fin_cases i
      · change IsUnit ((∑ j ∈ Finset.univ.erase (0 : Fin 2), P j) + (-1 : ℝ) • P 0)
        rw [herase0, Finset.sum_singleton, neg_one_smul]
        have hneg : P 1 + -P 0 = -(P 0 - P 1) := by abel
        exact hneg ▸ hsub_unit.neg
      · change IsUnit ((∑ j ∈ Finset.univ.erase (1 : Fin 2), P j) + (-1 : ℝ) • P 1)
        rw [herase1, Finset.sum_singleton, neg_one_smul, ← sub_eq_add_neg]
        exact hsub_unit
    · let s : ℝ := (-r)⁻¹
      have hs_gt1 : (2 : ℝ) - 1 < s := by
        dsimp only [s]
        have hpos : 0 < -r := by linarith
        have hlt1 : -r < 1 := by linarith
        calc (2 : ℝ) - 1 = 1 := by norm_num
          _ < (-r)⁻¹ := one_lt_inv₀ hpos |>.mpr hlt1
      have hr_ne : r ≠ 0 := ne_of_lt hr_lt
      have hrs : r * s = -1 := by
        dsimp only [s]
        have hnr : -r ≠ 0 := neg_ne_zero.mpr hr_ne
        field_simp [hnr]
      have hr_u : IsUnit (algebraMap ℝ (H →L[ℂ] H) r) :=
        (isUnit_iff_ne_zero.mpr hr_ne).map (algebraMap ℝ (H →L[ℂ] H))
      fin_cases i
      · change IsUnit ((∑ j ∈ Finset.univ.erase (0 : Fin 2), P j) + r • P 0)
        have hu1 := isUnit_sum_other_sub_smul_of_hasInvertibleSum hPI 1 hs_gt1
        rw [herase1, Finset.sum_singleton] at hu1
        rw [herase0, Finset.sum_singleton]
        have hscale : P 1 + r • P 0 = algebraMap ℝ (H →L[ℂ] H) r * (P 0 - s • P 1) := by
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul, hrs,
            neg_one_smul, sub_neg_eq_add, add_comm]
        rw [hscale]
        exact hr_u.mul hu1
      · change IsUnit ((∑ j ∈ Finset.univ.erase (1 : Fin 2), P j) + r • P 1)
        have hu0 := isUnit_sum_other_sub_smul_of_hasInvertibleSum hPI 0 hs_gt1
        rw [herase0, Finset.sum_singleton] at hu0
        rw [herase1, Finset.sum_singleton]
        have hscale : P 0 + r • P 1 = algebraMap ℝ (H →L[ℂ] H) r * (P 1 - s • P 0) := by
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul, hrs,
            neg_one_smul, sub_neg_eq_add, add_comm]
        rw [hscale]
        exact hr_u.mul hu0

end HilbertSpaceSpecialization

end Papers.arxiv_1210_4670
