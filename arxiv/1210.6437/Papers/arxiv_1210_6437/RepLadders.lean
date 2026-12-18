/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.Ladders
public import Papers.arxiv_1210_6437.SpiderLaddersSerre

/-!
# Relations between the rungs on tensor products of fundamental representations

The rungs `repTensorRungE` and `repTensorRungF` on tensor products of the fundamental
representations $\bigwedge_q^k \mathbb{C}_q^n$ satisfy the relations of §5.1 of
Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`): the
square switch (2.10), the commutation of $E_{p'}^{(s)}$ with $F_p^{(r)}$ for $p \ne p'$
((5.1), (5.2)), the commutation of distant rungs (relation (4.4) of
$\dot{U}(\mathfrak{gl}_m)$, which the paper's proof of Proposition 5.1.2 attributes to isotopy
invariance of ladders) and the Serre relations (5.5).

Each relation is the image under $\Gamma_n$ of the corresponding relation between the rungs
`spiderTensorRungE` and `spiderTensorRungF` of the spider category. The transfer is
`gammaConj`, the map on morphisms induced by $\Gamma_n$ and the identifications
`gammaSpiderUpTensorIso`; it is zero when a label of the source or the target exceeds $n$, where
the tensor product of fundamental representations is a zero object.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

variable {K : Type u} [Field K] {q : K}

/-- The map on morphisms between tensor products of upward strands induced by $\Gamma_n$ and the
identifications `gammaSpiderUpTensorIso`. It is zero when a label of the source or the target
exceeds $n$. -/
def gammaConj (hq : IsGenericQuantumParameter q) (n : ℕ) {m : ℕ} (k l : Fin m → ℕ) :
    (spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) →ₗ[K]
      (fundTensorObj K q n k ⟶ fundTensorObj K q n l) :=
  if h : (∀ j, k j ≤ n) ∧ ∀ j, l j ≤ n then
    Linear.rightComp K _ (gammaSpiderUpTensorIso hq n l h.right).hom ∘ₗ
      Linear.leftComp K _ (gammaSpiderUpTensorIso hq n k h.left).inv ∘ₗ
      (InducedCategory.homLinearEquiv (R := K)).toLinearMap ∘ₗ (gammaFunctor hq n).mapLinearMap K
  else 0

/-- `gammaConj` when all labels of the source and the target are at most $n$. -/
theorem gammaConj_of_le (hq : IsGenericQuantumParameter q) {n m : ℕ} {k l : Fin m → ℕ}
    (hk : ∀ j, k j ≤ n) (hl : ∀ j, l j ≤ n)
    (f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) :
    gammaConj hq n k l f =
      (gammaSpiderUpTensorIso hq n k hk).inv ≫ ((gammaFunctor hq n).map f).hom ≫
        (gammaSpiderUpTensorIso hq n l hl).hom := by
  simp only [gammaConj, hk, hl, implies_true, and_self, ↓reduceDIte]
  rfl

/-- `gammaConj` is compatible with composition, provided the first morphism vanishes when its
target has a label exceeding $n$. -/
theorem gammaConj_comp (hq : IsGenericQuantumParameter q) {n m : ℕ} {k l l' : Fin m → ℕ}
    (f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l)
    (g : spiderUpTensor K q n l ⟶ spiderUpTensor K q n l')
    (hf : (∀ j, k j ≤ n) → ¬ (∀ j, l j ≤ n) → f = 0) :
    gammaConj hq n k l' (f ≫ g) = gammaConj hq n k l f ≫ gammaConj hq n l l' g := by
  by_cases hk : ∀ j, k j ≤ n
  swap
  · exact (fundTensorObj_isZero (by simpa using hk)).eq_of_src _ _
  by_cases hl' : ∀ j, l' j ≤ n
  swap
  · exact (fundTensorObj_isZero (by simpa using hl')).eq_of_tgt _ _
  by_cases hl : ∀ j, l j ≤ n
  · simp [gammaConj_of_le hq hk hl', gammaConj_of_le hq hk hl, gammaConj_of_le hq hl hl']
  · rw [hf hk hl, Limits.zero_comp, map_zero, map_zero, Limits.zero_comp]

/-- The multi-strand rung $F_p^{(r)}$ of the spider category vanishes when its source has all
labels at most $n$ and its target does not. -/
theorem spiderTensorRungF_eq_zero_of_not_le {n m : ℕ} (p : Fin (m - 1)) (r : ℕ)
    {k l : Fin m → ℕ} (hk : ∀ j, k j ≤ n) (hl : ¬ ∀ j, l j ≤ n) :
    spiderTensorRungF K q n p r k l = 0 := by
  refine spiderTensorRungF_eq_zero p r fun ⟨h, _, h₁, h₂⟩ ↦ hl fun j ↦ ?_
  rw [h, natWeightAddR_apply]
  split_ifs
  · exact (Nat.sub_le _ _).trans h₂
  · exact h₁
  · exact hk j

/-- The multi-strand rung $E_p^{(r)}$ of the spider category vanishes when its source has all
labels at most $n$ and its target does not. -/
theorem spiderTensorRungE_eq_zero_of_not_le {n m : ℕ} (p : Fin (m - 1)) (r : ℕ)
    {k l : Fin m → ℕ} (hk : ∀ j, k j ≤ n) (hl : ¬ ∀ j, l j ≤ n) :
    spiderTensorRungE K q n p r k l = 0 := by
  refine spiderTensorRungE_eq_zero p r fun ⟨h, _, h₁, h₂⟩ ↦ hl fun j ↦ ?_
  rw [h, natWeightSubR_apply]
  split_ifs
  · exact h₂
  · exact (Nat.sub_le _ _).trans h₁
  · exact hk j

/-- $\Gamma_n$ sends the multi-strand rung $F_p^{(r)}$ of the spider category to
`repTensorRungF`, for all source and target labels. -/
theorem gammaConj_spiderTensorRungF (hq : IsGenericQuantumParameter q) (n : ℕ) {m : ℕ}
    (p : Fin (m - 1)) (r : ℕ) (k l : Fin m → ℕ) :
    gammaConj hq n k l (spiderTensorRungF K q n p r k l) =
      repTensorRungF q n p r k l := by
  by_cases hk : ∀ j, k j ≤ n
  swap
  · exact (fundTensorObj_isZero (by simpa using hk)).eq_of_src _ _
  by_cases hl : ∀ j, l j ≤ n
  swap
  · exact (fundTensorObj_isZero (by simpa using hl)).eq_of_tgt _ _
  rw [gammaConj_of_le hq hk hl, gamma_map_spiderTensorRungF]

/-- $\Gamma_n$ sends the multi-strand rung $E_p^{(r)}$ of the spider category to
`repTensorRungE`, for all source and target labels. -/
theorem gammaConj_spiderTensorRungE (hq : IsGenericQuantumParameter q) (n : ℕ) {m : ℕ}
    (p : Fin (m - 1)) (r : ℕ) (k l : Fin m → ℕ) :
    gammaConj hq n k l (spiderTensorRungE K q n p r k l) =
      repTensorRungE q n p r k l := by
  by_cases hk : ∀ j, k j ≤ n
  swap
  · exact (fundTensorObj_isZero (by simpa using hk)).eq_of_src _ _
  by_cases hl : ∀ j, l j ≤ n
  swap
  · exact (fundTensorObj_isZero (by simpa using hl)).eq_of_tgt _ _
  rw [gammaConj_of_le hq hk hl, gamma_map_spiderTensorRungE]

/-- `gammaConj` of a composite beginning with a rung $F_p^{(r)}$. -/
theorem gammaConj_spiderTensorRungF_comp (hq : IsGenericQuantumParameter q) (n : ℕ) {m : ℕ}
    (p : Fin (m - 1)) (r : ℕ) (k l : Fin m → ℕ) {l' : Fin m → ℕ}
    (g : spiderUpTensor K q n l ⟶ spiderUpTensor K q n l') :
    gammaConj hq n k l' (spiderTensorRungF K q n p r k l ≫ g) =
      repTensorRungF q n p r k l ≫ gammaConj hq n l l' g := by
  rw [gammaConj_comp hq _ _ (spiderTensorRungF_eq_zero_of_not_le p r),
    gammaConj_spiderTensorRungF]

/-- `gammaConj` of a composite beginning with a rung $E_p^{(r)}$. -/
theorem gammaConj_spiderTensorRungE_comp (hq : IsGenericQuantumParameter q) (n : ℕ) {m : ℕ}
    (p : Fin (m - 1)) (r : ℕ) (k l : Fin m → ℕ) {l' : Fin m → ℕ}
    (g : spiderUpTensor K q n l ⟶ spiderUpTensor K q n l') :
    gammaConj hq n k l' (spiderTensorRungE K q n p r k l ≫ g) =
      repTensorRungE q n p r k l ≫ gammaConj hq n l l' g := by
  rw [gammaConj_comp hq _ _ (spiderTensorRungE_eq_zero_of_not_le p r),
    gammaConj_spiderTensorRungE]

/-! ### The relations -/

/-- Relation (4.4) of `arXiv:1210.6437v4` for $E$ in $\mathcal{R}ep(\mathrm{SL}_n)$: the rungs
$E_p^{(r)}$ and $E_{p'}^{(s)}$ commute when $|p - p'| > 1$. -/
theorem repTensorRungE_comm_far (hq : IsGenericQuantumParameter q) (n : ℕ) {m : ℕ}
    (p p' : Fin (m - 1)) (hfar : p.val + 1 < p'.val ∨ p'.val + 1 < p.val) (r s : ℕ)
    {k l l' l'' : Fin m → ℕ} (hl : l = natWeightSubR k p' s) (hl' : l' = natWeightSubR k p r)
    (hl'' : l'' = natWeightSubR l p r) :
    repTensorRungE q n p' s k l ≫ repTensorRungE q n p r l l'' =
      repTensorRungE q n p r k l' ≫
        repTensorRungE q n p' s l' l'' := by
  have h := congrArg (gammaConj hq n k l'')
    (spiderTensorRungE_comm_far (K := K) (q := q) (n := n) p p' hfar r s hl hl' hl'')
  simpa only [gammaConj_spiderTensorRungE_comp, gammaConj_spiderTensorRungE] using h

/-- Relation (4.4) of `arXiv:1210.6437v4` for $F$ in $\mathcal{R}ep(\mathrm{SL}_n)$: the rungs
$F_p^{(r)}$ and $F_{p'}^{(s)}$ commute when $|p - p'| > 1$. -/
theorem repTensorRungF_comm_far (hq : IsGenericQuantumParameter q) (n : ℕ) {m : ℕ}
    (p p' : Fin (m - 1)) (hfar : p.val + 1 < p'.val ∨ p'.val + 1 < p.val) (r s : ℕ)
    {k l l' l'' : Fin m → ℕ} (hl : l = natWeightAddR k p' s) (hl' : l' = natWeightAddR k p r)
    (hl'' : l'' = natWeightAddR l p r) :
    repTensorRungF q n p' s k l ≫ repTensorRungF q n p r l l'' =
      repTensorRungF q n p r k l' ≫
        repTensorRungF q n p' s l' l'' := by
  have h := congrArg (gammaConj hq n k l'')
    (spiderTensorRungF_comm_far (K := K) (q := q) (n := n) p p' hfar r s hl hl' hl'')
  simpa only [gammaConj_spiderTensorRungF_comp, gammaConj_spiderTensorRungF] using h

/-- **Eqs. (5.1), (5.2)** of `arXiv:1210.6437v4` and distant isotopy in
$\mathcal{R}ep(\mathrm{SL}_n)$: the rungs $E_{p'}^{(s)}$ and $F_p^{(r)}$ commute for
$p \ne p'$. -/
theorem repTensorRung_comm_EF (hq : IsGenericQuantumParameter q) (n : ℕ) {m : ℕ}
    (p p' : Fin (m - 1)) (hne : p ≠ p') (r s : ℕ) {k l l' l'' : Fin m → ℕ}
    (hsum : p.val + 1 = p'.val →
      r + s ≤ k ⟨p.val + 1, by omega⟩ ∧ k ⟨p.val + 1, by omega⟩ ≤ n)
    (hsum' : p'.val + 1 = p.val → k ⟨p'.val + 1, by omega⟩ + r + s ≤ n)
    (hl : l = natWeightSubR k p' s) (hl' : l' = natWeightAddR k p r)
    (hl'' : l'' = natWeightAddR l p r) :
    repTensorRungE q n p' s k l ≫ repTensorRungF q n p r l l'' =
      repTensorRungF q n p r k l' ≫
        repTensorRungE q n p' s l' l'' := by
  have h := congrArg (gammaConj hq n k l'')
    (spiderTensorRung_comm_EF (K := K) (q := q) (n := n) p p' hne r s hsum hsum' hl hl' hl'')
  simpa only [gammaConj_spiderTensorRungF_comp, gammaConj_spiderTensorRungE_comp,
    gammaConj_spiderTensorRungF, gammaConj_spiderTensorRungE] using h

/-- **Eq. (5.5)** of `arXiv:1210.6437v4` for $F$ in $\mathcal{R}ep(\mathrm{SL}_n)$, in
divided-power form: $F_p F_{p'} F_p = F_{p'} F_p^{(2)} + F_p^{(2)} F_{p'}$ for $|p - p'| = 1$. -/
theorem repTensorRungF_serre (hq : IsGenericQuantumParameter q) (n : ℕ) {m : ℕ}
    (p p' : Fin (m - 1)) (hadj : p.val + 1 = p'.val ∨ p'.val + 1 = p.val)
    {k l₁ l₂ l l₁' l₂' : Fin m → ℕ} (hpos : 1 ≤ k ⟨p.val + 1, by omega⟩)
    (h₁ : l₁ = natWeightAddR k p 1) (h₂ : l₂ = natWeightAddR l₁ p' 1)
    (h : l = natWeightAddR l₂ p 1) (h₁' : l₁' = natWeightAddR k p' 1)
    (h₂' : l₂' = natWeightAddR k p 2) :
    repTensorRungF q n p 1 k l₁ ≫ repTensorRungF q n p' 1 l₁ l₂ ≫
        repTensorRungF q n p 1 l₂ l =
      repTensorRungF q n p' 1 k l₁' ≫
          repTensorRungF q n p 2 l₁' l +
        repTensorRungF q n p 2 k l₂' ≫
          repTensorRungF q n p' 1 l₂' l := by
  have e := congrArg (gammaConj hq n k l)
    (spiderTensorRungF_serre (n := n) p p' hadj hpos h₁ h₂ h h₁' h₂')
  simpa only [map_add, gammaConj_spiderTensorRungF_comp, gammaConj_spiderTensorRungF] using e

/-- **Eq. (5.5)** of `arXiv:1210.6437v4` for $E$ in $\mathcal{R}ep(\mathrm{SL}_n)$, in
divided-power form: $E_p E_{p'} E_p = E_{p'} E_p^{(2)} + E_p^{(2)} E_{p'}$ for $|p - p'| = 1$. -/
theorem repTensorRungE_serre (hq : IsGenericQuantumParameter q) (n : ℕ) {m : ℕ}
    (p p' : Fin (m - 1)) (hadj : p.val + 1 = p'.val ∨ p'.val + 1 = p.val)
    {k l₁ l₂ l l₁' l₂' : Fin m → ℕ} (hpos : 1 ≤ k ⟨p.val, by omega⟩)
    (h₁ : l₁ = natWeightSubR k p 1) (h₂ : l₂ = natWeightSubR l₁ p' 1)
    (h : l = natWeightSubR l₂ p 1) (h₁' : l₁' = natWeightSubR k p' 1)
    (h₂' : l₂' = natWeightSubR k p 2) :
    repTensorRungE q n p 1 k l₁ ≫ repTensorRungE q n p' 1 l₁ l₂ ≫
        repTensorRungE q n p 1 l₂ l =
      repTensorRungE q n p' 1 k l₁' ≫
          repTensorRungE q n p 2 l₁' l +
        repTensorRungE q n p 2 k l₂' ≫
          repTensorRungE q n p' 1 l₂' l := by
  have e := congrArg (gammaConj hq n k l)
    (spiderTensorRungE_serre (n := n) p p' hadj hpos h₁ h₂ h h₁' h₂')
  simpa only [map_add, gammaConj_spiderTensorRungE_comp, gammaConj_spiderTensorRungE] using e

/-- **Eq. (2.10)** of `arXiv:1210.6437v4`, the square switch, in $\mathcal{R}ep(\mathrm{SL}_n)$:
$F_p^{(r)} E_p^{(s)} = \sum_t \begin{bmatrix} k_p - k_{p+1} + r - s \\ t \end{bmatrix}_q
E_p^{(s - t)} F_p^{(r - t)}$ from $\underline{k}$ to the weight $\underline{l}$ with
$l_p = k_p - s + r$ and $l_{p+1} = k_{p+1} + s - r$, when the labels of $\underline{k}$ and
$\underline{l}$ at $p$ and $p + 1$ lie in $[0, n]$. -/
theorem repTensorRung_switch (hq : IsGenericQuantumParameter q) (n : ℕ) {m : ℕ}
    (p : Fin (m - 1)) (r s : ℕ) {k l₁ l : Fin m → ℕ}
    (hkn : k ⟨p.val, by omega⟩ ≤ n) (hkn' : k ⟨p.val + 1, by omega⟩ ≤ n)
    (hln : l ⟨p.val, by omega⟩ ≤ n) (hln' : l ⟨p.val + 1, by omega⟩ ≤ n)
    (hp : l ⟨p.val, by omega⟩ + s = k ⟨p.val, by omega⟩ + r)
    (hp' : l ⟨p.val + 1, by omega⟩ + r = k ⟨p.val + 1, by omega⟩ + s)
    (hj : ∀ j : Fin m, j.val ≠ p.val → j.val ≠ p.val + 1 → l j = k j)
    (hl₁ : l₁ = natWeightSubR k p s) :
    repTensorRungE q n p s k l₁ ≫ repTensorRungF q n p r l₁ l =
      ∑ t ∈ Finset.range (min r s + 1),
        qBinom q ((k ⟨p.val, by omega⟩ : ℤ) - k ⟨p.val + 1, by omega⟩ + r - s) t •
          (repTensorRungF q n p (r - t) k (natWeightAddR k p (r - t)) ≫
            repTensorRungE q n p (s - t) (natWeightAddR k p (r - t)) l) := by
  have e := congrArg (gammaConj hq n k l)
    (spiderTensorRung_switch (n := n) p r s hkn hkn' hln hln' hp hp' hj hl₁)
  simpa only [map_sum, map_smul, gammaConj_spiderTensorRungF_comp,
    gammaConj_spiderTensorRungE_comp, gammaConj_spiderTensorRungF,
    gammaConj_spiderTensorRungE] using e

end Papers.arxiv_1210_6437
