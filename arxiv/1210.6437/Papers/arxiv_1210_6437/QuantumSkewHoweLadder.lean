/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweTensor

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ladder operators on tensor products of fundamental representations

For label tuples $\underline{k}, \underline{l} \in \mathbb{N}^m$ this file constructs the ladder
operators between the tensor products
$\bigwedge_q^{k_0}\mathbb{C}_q^n \otimes \cdots \otimes \bigwedge_q^{k_{m-1}}\mathbb{C}_q^n$ of
fundamental representations of $U_q(\mathfrak{sl}_n)$ (`fundTensorObj`), and identifies them with
the action of $U_q(\mathfrak{gl}_m)$ on weight spaces of the quantum exterior algebra
$\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$, as in section 4.2 of
Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`).

* `fundStrandId`, `fundTensorId`: identities with free source and target labels, zero unless the
  labels agree.
* `fundTensorAdj`: a family of morphisms on two tensor factors placed on the strands $p$, $p + 1$,
  with its functoriality and linearity in the family.
* `repTensorRungF`, `repTensorRungE`: the rungs $F^{(r)}$ and $E^{(r)}$ between the strands $p$
  and $p + 1$, which are zero unless $\underline{l} = \underline{k} \pm r\alpha_p$, with the
  divided power relations `repTensorRungF_comp_repTensorRungF` and
  `repTensorRungE_comp_repTensorRungE` (Eq. (4.5)).
* `fundTensorToQExtNM_repTensorRungF_one`, `fundTensorToQExtNM_repTensorRungE_one`: Lemma 4.2.3,
  the rungs labelled $1$ are the actions of $E_p$ and $F_p$ on weight spaces.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section TensorLadders

variable {K : Type u} [Field K]

/-! ### Identities with free labels -/

variable {q : K}

/-- The identity of $\bigwedge_q^a \mathbb{C}_q^n$ as a morphism to $\bigwedge_q^b \mathbb{C}_q^n$,
which is zero unless $a = b$. -/
def fundStrandId (q : K) (n a b : ℕ) : fundObj K q n a ⟶ fundObj K q n b :=
  if h : a = b then eqToHom (by rw [h]) else 0

/-- `fundStrandId` between equal labels is the identity. -/
@[simp]
theorem fundStrandId_self (n a : ℕ) :
    fundStrandId q n a a = 𝟙 (fundObj K q n a) := by
  simp [fundStrandId]

/-- `fundStrandId` between distinct labels is zero. -/
theorem fundStrandId_eq_zero {n a b : ℕ} (h : a ≠ b) :
    fundStrandId q n a b = 0 := by
  simp [fundStrandId, h]

/-- The identity of $\bigwedge_q^{k_0} \otimes \cdots \otimes \bigwedge_q^{k_{m-1}}$ as a
morphism to $\bigwedge_q^{l_0} \otimes \cdots \otimes \bigwedge_q^{l_{m-1}}$, which is zero unless
$\underline{k} = \underline{l}$. -/
def fundTensorId (q : K) (n : ℕ) :
    ∀ {m : ℕ} (k l : Fin m → ℕ), fundTensorObj K q n k ⟶ fundTensorObj K q n l
  | 0, _, _ => 𝟙 _
  | _ + 1, k, l =>
    fundStrandId q n (k 0) (l 0) ⊗ₘ fundTensorId q n (fun j ↦ k j.succ) (fun j ↦ l j.succ)

/-- `fundTensorId` between equal label tuples is the identity. -/
@[simp]
theorem fundTensorId_self (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ), fundTensorId q n k k = 𝟙 (fundTensorObj K q n k)
  | 0, _ => rfl
  | m + 1, k => by
    rw [fundTensorId, fundStrandId_self, fundTensorId_self n (fun j ↦ k j.succ)]
    exact id_tensorHom_id _ _

/-- A tensor product of morphisms vanishes when one of the factors does. -/
theorem tensorHom_eq_zero {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {A A' B B' : C} {f : A ⟶ A'} {g : B ⟶ B'} (h : f = 0 ∨ g = 0) :
    f ⊗ₘ g = 0 := by
  rcases h with rfl | rfl
  · exact MonoidalPreadditive.zero_tensor _
  · exact MonoidalPreadditive.tensor_zero _

/-- A morphism $f \otimes t$ on $(A \otimes B) \otimes T$, transported to
$A \otimes (B \otimes T)$ along the associators, vanishes when $f$ or $t$ does. -/
theorem associator_conj_eq_zero {C : Type*} [Category* C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] {A B T A' B' T' : C} {f : A ⊗ B ⟶ A' ⊗ B'}
    {t : T ⟶ T'} (h : f = 0 ∨ t = 0) :
    (α_ A B T).inv ≫ (f ⊗ₘ t) ≫ (α_ A' B' T').hom = 0 := by
  rw [tensorHom_eq_zero h, Limits.zero_comp, Limits.comp_zero]

/-- `fundTensorId` between distinct label tuples is zero. -/
theorem fundTensorId_eq_zero (n : ℕ) :
    ∀ {m : ℕ} {k l : Fin m → ℕ}, k ≠ l → fundTensorId q n k l = 0
  | 0, _, _, h => absurd (funext fun j ↦ j.elim0) h
  | m + 1, k, l, h => by
    by_cases h0 : k 0 = l 0
    · have ht : (fun j : Fin m ↦ k j.succ) ≠ fun j ↦ l j.succ := fun ht ↦
        h (funext fun j ↦ Fin.cases h0 (fun i ↦ congrFun ht i) j)
      exact tensorHom_eq_zero (Or.inr (fundTensorId_eq_zero n ht))
    · exact tensorHom_eq_zero (Or.inl (fundStrandId_eq_zero h0))

/-- The identity of a tensor product of fundamental representations with a label exceeding $n$
is zero. -/
theorem id_fundTensorObj_eq_zero {n : ℕ} :
    ∀ {m : ℕ} {k : Fin m → ℕ}, (∃ j, n < k j) → 𝟙 (fundTensorObj K q n k) = 0
  | 0, _, ⟨j, _⟩ => j.elim0
  | m + 1, k, ⟨j, hj⟩ => by
    refine (id_tensorHom_id (fundObj K q n (k 0)) (fundTensorObj K q n fun j ↦ k j.succ)).symm.trans
      (tensorHom_eq_zero ?_)
    induction j using Fin.cases with
    | zero => exact Or.inl (id_fundObj_eq_zero hj)
    | succ i => exact Or.inr (id_fundTensorObj_eq_zero ⟨i, hj⟩)

/-- A tensor product of fundamental representations with a label exceeding $n$ is a zero
object. -/
theorem fundTensorObj_isZero {n m : ℕ} {k : Fin m → ℕ} (h : ∃ j, n < k j) :
    Limits.IsZero (fundTensorObj K q n k) :=
  (Limits.IsZero.iff_id_eq_zero _).mpr (id_fundTensorObj_eq_zero h)

/-- A morphism $f$ on two adjacent strands, given for every choice of source and target labels,
placed on the strands $p$ and $p + 1$ of a tensor product of fundamental representations: the
morphism $\mathrm{id} \otimes f \otimes \mathrm{id} : \bigotimes_j \bigwedge_q^{k_j} \to
\bigotimes_j \bigwedge_q^{l_j}$, which is zero unless $\underline{k}$ and $\underline{l}$ agree
away from the strands $p$ and $p + 1$. -/
def fundTensorAdj (q : K) (n : ℕ)
    (f : ∀ a b a' b' : ℕ, fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b') :
    ∀ {m : ℕ} (_ : Fin (m - 1)) (k l : Fin m → ℕ), fundTensorObj K q n k ⟶ fundTensorObj K q n l
  | 0, p, _, _ => p.elim0
  | 1, p, _, _ => p.elim0
  | _ + 2, ⟨0, _⟩, k, l =>
    (α_ _ _ _).inv ≫
      (f (k 0) (k 1) (l 0) (l 1) ⊗ₘ
        fundTensorId q n (fun j ↦ k j.succ.succ) (fun j ↦ l j.succ.succ)) ≫
      (α_ _ _ _).hom
  | m + 2, ⟨p + 1, hp⟩, k, l =>
    fundStrandId q n (k 0) (l 0) ⊗ₘ
      fundTensorAdj q n f (m := m + 1) ⟨p, by omega⟩ (fun j ↦ k j.succ) (fun j ↦ l j.succ)

/-- A morphism on the strands $0, 1$ is the given morphism on the first two tensor factors. -/
theorem fundTensorAdj_head (n : ℕ)
    (f : ∀ a b a' b' : ℕ, fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b')
    {m : ℕ} (hm : 0 < m + 2 - 1) (k l : Fin (m + 2) → ℕ) :
    fundTensorAdj q n f ⟨0, hm⟩ k l =
      (α_ _ _ _).inv ≫ (f (k 0) (k 1) (l 0) (l 1) ⊗ₘ
        fundTensorId q n (fun j ↦ k j.succ.succ) (fun j ↦ l j.succ.succ)) ≫ (α_ _ _ _).hom := by
  rfl

/-- A morphism on the strands $p + 1, p + 2$ is the morphism on the strands $p, p + 1$ of the
tensor factors after the first. -/
theorem fundTensorAdj_tail (n : ℕ)
    (f : ∀ a b a' b' : ℕ, fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b')
    {m p : ℕ} (hp : p + 1 < m + 2 - 1) (k l : Fin (m + 2) → ℕ) :
    fundTensorAdj q n f ⟨p + 1, hp⟩ k l =
      fundStrandId q n (k 0) (l 0) ⊗ₘ
        fundTensorAdj q n f (m := m + 1) ⟨p, by omega⟩ (fun j ↦ k j.succ) (fun j ↦ l j.succ) := by
  rw [fundTensorAdj]

/-! ### The rungs -/

/-- The rung $F^{(r)}$ between strands $p$ and $p + 1$ of a tensor product of fundamental
representations, moving $r$ from strand $p + 1$ to strand $p$: the morphism
$\mathrm{id} \otimes F^{(r)} \otimes \mathrm{id} : \bigotimes_j \bigwedge_q^{k_j} \to
\bigotimes_j \bigwedge_q^{l_j}$, which is zero unless
$\underline{l} = \underline{k} + r \alpha_p$. -/
@[expose]
def repTensorRungF (q : K) (n : ℕ) {m : ℕ} (p : Fin (m - 1)) (r : ℕ)
    (k l : Fin m → ℕ) : fundTensorObj K q n k ⟶ fundTensorObj K q n l :=
  fundTensorAdj q n (qExtRungF q n r) p k l

/-- The rung $E^{(r)}$ between strands $p$ and $p + 1$ of a tensor product of fundamental
representations, moving $r$ from strand $p$ to strand $p + 1$: the morphism
$\mathrm{id} \otimes E^{(r)} \otimes \mathrm{id} : \bigotimes_j \bigwedge_q^{k_j} \to
\bigotimes_j \bigwedge_q^{l_j}$, which is zero unless
$\underline{l} = \underline{k} - r \alpha_p$. -/
@[expose]
def repTensorRungE (q : K) (n : ℕ) {m : ℕ} (p : Fin (m - 1)) (r : ℕ)
    (k l : Fin m → ℕ) : fundTensorObj K q n k ⟶ fundTensorObj K q n l :=
  fundTensorAdj q n (qExtRungE q n r) p k l

/-- A rung $F^{(r)}$ at position $0$ is `qExtRungF` on the first two strands. -/
theorem repTensorRungF_head (n : ℕ) {m : ℕ} (hm : 0 < m + 2 - 1) (r : ℕ)
    (k l : Fin (m + 2) → ℕ) :
    repTensorRungF q n ⟨0, hm⟩ r k l =
      (α_ _ _ _).inv ≫ (qExtRungF q n r (k 0) (k 1) (l 0) (l 1) ⊗ₘ
        fundTensorId q n (fun j ↦ k j.succ.succ) (fun j ↦ l j.succ.succ)) ≫ (α_ _ _ _).hom :=
  fundTensorAdj_head n _ hm k l

/-- A rung $F^{(r)}$ at position $p + 1$ is the rung at position $p$ on the strands after the
first. -/
theorem repTensorRungF_tail (n : ℕ) {m p : ℕ} (hp : p + 1 < m + 2 - 1) (r : ℕ)
    (k l : Fin (m + 2) → ℕ) :
    repTensorRungF q n ⟨p + 1, hp⟩ r k l =
      fundStrandId q n (k 0) (l 0) ⊗ₘ
        repTensorRungF q n (m := m + 1) ⟨p, by omega⟩ r (fun j ↦ k j.succ) (fun j ↦ l j.succ) :=
  fundTensorAdj_tail n _ hp k l

/-- A rung $E^{(r)}$ at position $0$ is `qExtRungE` on the first two strands. -/
theorem repTensorRungE_head (n : ℕ) {m : ℕ} (hm : 0 < m + 2 - 1) (r : ℕ)
    (k l : Fin (m + 2) → ℕ) :
    repTensorRungE q n ⟨0, hm⟩ r k l =
      (α_ _ _ _).inv ≫ (qExtRungE q n r (k 0) (k 1) (l 0) (l 1) ⊗ₘ
        fundTensorId q n (fun j ↦ k j.succ.succ) (fun j ↦ l j.succ.succ)) ≫ (α_ _ _ _).hom :=
  fundTensorAdj_head n _ hm k l

/-- A rung $E^{(r)}$ at position $p + 1$ is the rung at position $p$ on the strands after the
first. -/
theorem repTensorRungE_tail (n : ℕ) {m p : ℕ} (hp : p + 1 < m + 2 - 1) (r : ℕ)
    (k l : Fin (m + 2) → ℕ) :
    repTensorRungE q n ⟨p + 1, hp⟩ r k l =
      fundStrandId q n (k 0) (l 0) ⊗ₘ
        repTensorRungE q n (m := m + 1) ⟨p, by omega⟩ r (fun j ↦ k j.succ) (fun j ↦ l j.succ) :=
  fundTensorAdj_tail n _ hp k l

/-! ### Composition of identities with free labels -/

/-- Composition of strand identities with free labels. -/
theorem fundStrandId_comp {n a b : ℕ} (c : ℕ) (h : a = b) :
    fundStrandId q n a b ≫ fundStrandId q n b c = fundStrandId q n a c := by
  subst h
  rw [fundStrandId_self, Category.id_comp]

/-- Composition of identities of tensor products with free label tuples. -/
theorem fundTensorId_comp (n : ℕ) {m : ℕ} {k l : Fin m → ℕ} (l' : Fin m → ℕ)
    (h : k = l) :
    fundTensorId q n k l ≫ fundTensorId q n l l' = fundTensorId q n k l' := by
  subst h
  rw [fundTensorId_self, Category.id_comp]

private theorem associator_conj_comp {C : Type*} [Category* C] [MonoidalCategory C]
    {A B T A' B' T' A'' B'' T'' : C} (f : A ⊗ B ⟶ A' ⊗ B') (t : T ⟶ T')
    (f' : A' ⊗ B' ⟶ A'' ⊗ B'') (t' : T' ⟶ T'') :
    ((α_ A B T).inv ≫ (f ⊗ₘ t) ≫ (α_ A' B' T').hom) ≫
        (α_ A' B' T').inv ≫ (f' ⊗ₘ t') ≫ (α_ A'' B'' T'').hom =
      (α_ A B T).inv ≫ ((f ≫ f') ⊗ₘ (t ≫ t')) ≫ (α_ A'' B'' T'').hom := by
  simp

/-- Scalar multiplication pulls out of the left factor of `⊗ₘ` in a monoidal linear category. -/
theorem smul_tensorHom {C : Type*} [Category* C] [Preadditive C] [Linear K C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] {A A' B B' : C} (c : K)
    (f : A ⟶ A') (g : B ⟶ B') : (c • f) ⊗ₘ g = c • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

/-- Scalar multiplication pulls out of the right factor of `⊗ₘ` in a monoidal linear category. -/
theorem tensorHom_smul {C : Type*} [Category* C] [Preadditive C] [Linear K C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] {A A' B B' : C} (c : K)
    (f : A ⟶ A') (g : B ⟶ B') : f ⊗ₘ (c • g) = c • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-! ### Morphisms on two adjacent strands -/

section Adj

variable (n : ℕ)

/-- `fundTensorAdj q n f p k l` depends only on the component of `f` at the labels of the
strands $p, p + 1$ of $\underline{k}$ and $\underline{l}$. -/
theorem fundTensorAdj_congr
    {f g : ∀ a b a' b' : ℕ,
      fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b'} :
    ∀ {m : ℕ} (p : Fin (m - 1)) {k l : Fin m → ℕ},
      f (k ⟨p.val, by omega⟩) (k ⟨p.val + 1, by omega⟩) (l ⟨p.val, by omega⟩)
          (l ⟨p.val + 1, by omega⟩) =
        g (k ⟨p.val, by omega⟩) (k ⟨p.val + 1, by omega⟩) (l ⟨p.val, by omega⟩)
          (l ⟨p.val + 1, by omega⟩) →
      fundTensorAdj q n f p k l = fundTensorAdj q n g p k l
  | 0, p, _, _, _ => p.elim0
  | 1, p, _, _, _ => p.elim0
  | m + 2, ⟨0, _⟩, k, l, h => by
    rw [fundTensorAdj_head, fundTensorAdj_head]
    exact congrArg (fun x ↦ (α_ _ _ _).inv ≫ (x ⊗ₘ fundTensorId q n (fun j : Fin m ↦ k j.succ.succ)
      (fun j ↦ l j.succ.succ)) ≫ (α_ _ _ _).hom) h
  | m + 2, ⟨p + 1, hp⟩, k, l, h => by
    rw [fundTensorAdj_tail, fundTensorAdj_tail]
    exact congrArg (fundStrandId q n (k 0) (l 0) ⊗ₘ ·)
      (fundTensorAdj_congr (m := m + 1) ⟨p, by omega⟩ (k := fun j ↦ k j.succ)
        (l := fun j ↦ l j.succ) h)

/-- Composition of morphisms on the strands $p, p + 1$, through a tuple $\underline{m}$ which
agrees with $\underline{k}$ away from those strands. -/
theorem fundTensorAdj_comp
    (f g : ∀ a b a' b' : ℕ,
      fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b') :
    ∀ {m : ℕ} (p : Fin (m - 1)) {k mid : Fin m → ℕ} (l : Fin m → ℕ),
      (∀ j : Fin m, j.val ≠ p.val → j.val ≠ p.val + 1 → k j = mid j) →
      fundTensorAdj q n f p k mid ≫ fundTensorAdj q n g p mid l =
        fundTensorAdj q n (fun a b a' b' ↦
          f a b (mid ⟨p.val, by omega⟩) (mid ⟨p.val + 1, by omega⟩) ≫
            g (mid ⟨p.val, by omega⟩) (mid ⟨p.val + 1, by omega⟩) a' b') p k l
  | 0, p, _, _, _, _ => p.elim0
  | 1, p, _, _, _, _ => p.elim0
  | m + 2, ⟨0, _⟩, k, mid, l, h => by
    have ht : (fun j : Fin m ↦ k j.succ.succ) = fun j ↦ mid j.succ.succ :=
      funext fun j ↦ h _ (by simp) (by simp)
    rw [fundTensorAdj_head, fundTensorAdj_head, fundTensorAdj_head]
    refine (associator_conj_comp _ _ _ _).trans ?_
    rw [fundTensorId_comp n _ ht]
    rfl
  | m + 2, ⟨p + 1, hp⟩, k, mid, l, h => by
    rw [fundTensorAdj_tail, fundTensorAdj_tail, fundTensorAdj_tail]
    refine (tensorHom_comp_tensorHom _ _ _ _).trans ?_
    exact congrArg₂ (· ⊗ₘ ·) (fundStrandId_comp _ (h 0 (by simp) (by simp)))
      (fundTensorAdj_comp f g (m := m + 1) ⟨p, by omega⟩ _
        (fun j h₁ h₂ ↦ h j.succ (by simpa using h₁) (by simpa using h₂)))

/-- `fundTensorAdj q n f p k l` vanishes when $\underline{k}$ and $\underline{l}$ differ away
from the strands $p, p + 1$. -/
theorem fundTensorAdj_eq_zero_of_ne
    (f : ∀ a b a' b' : ℕ, fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b') :
    ∀ {m : ℕ} (p : Fin (m - 1)) {k l : Fin m → ℕ} (j : Fin m),
      j.val ≠ p.val → j.val ≠ p.val + 1 → k j ≠ l j → fundTensorAdj q n f p k l = 0
  | 0, p, _, _, _, _, _, _ => p.elim0
  | 1, p, _, _, _, _, _, _ => p.elim0
  | m + 2, ⟨0, _⟩, k, l, j, h₀, h₁, h => by
    rw [fundTensorAdj_head]
    refine associator_conj_eq_zero (Or.inr (fundTensorId_eq_zero n fun ht ↦ ?_))
    induction j using Fin.cases with
    | zero => exact h₀ rfl
    | succ j =>
      induction j using Fin.cases with
      | zero => exact h₁ rfl
      | succ i => exact h (congrFun ht i)
  | m + 2, ⟨p + 1, hp⟩, k, l, j, h₀, h₁, h => by
    rw [fundTensorAdj_tail]
    induction j using Fin.cases with
    | zero => exact tensorHom_eq_zero (Or.inl (fundStrandId_eq_zero h))
    | succ i =>
      exact tensorHom_eq_zero (Or.inr (fundTensorAdj_eq_zero_of_ne f (m := m + 1) ⟨p, by omega⟩
        (k := fun j ↦ k j.succ) (l := fun j ↦ l j.succ) i (by simpa using h₀)
        (by simpa using h₁) h))

/-- A family of morphisms that is the identity at equal source and target labels acts by the
identity at equal source and target labels. -/
theorem fundTensorAdj_id
    (f : ∀ a b a' b' : ℕ, fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b')
    (hf : ∀ a b, f a b a b = 𝟙 _) :
    ∀ {m : ℕ} (p : Fin (m - 1)) (k : Fin m → ℕ),
      fundTensorAdj q n f p k k = 𝟙 (fundTensorObj K q n k)
  | 0, p, _ => p.elim0
  | 1, p, _ => p.elim0
  | m + 2, ⟨0, _⟩, k => by
    rw [fundTensorAdj_head, hf, fundTensorId_self, id_tensorHom_id, Category.id_comp]
    exact Iso.inv_hom_id _
  | m + 2, ⟨p + 1, hp⟩, k => by
    rw [fundTensorAdj_tail, fundStrandId_self,
      fundTensorAdj_id f hf (m := m + 1) ⟨p, by omega⟩ (fun j ↦ k j.succ)]
    exact id_tensorHom_id _ _

/-- The zero family acts by zero. -/
theorem fundTensorAdj_zero :
    ∀ {m : ℕ} (p : Fin (m - 1)) (k l : Fin m → ℕ),
      fundTensorAdj q n (fun _ _ _ _ ↦ 0) p k l = 0
  | 0, p, _, _ => p.elim0
  | 1, p, _, _ => p.elim0
  | _ + 2, ⟨0, _⟩, k, l => by
    rw [fundTensorAdj_head]
    exact associator_conj_eq_zero (Or.inl rfl)
  | m + 2, ⟨p + 1, hp⟩, k, l => by
    rw [fundTensorAdj_tail]
    exact tensorHom_eq_zero (Or.inr (fundTensorAdj_zero (m := m + 1) ⟨p, by omega⟩ _ _))

/-- `fundTensorAdj` is additive in the family of morphisms. -/
theorem fundTensorAdj_add
    (f g : ∀ a b a' b' : ℕ,
      fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b') :
    ∀ {m : ℕ} (p : Fin (m - 1)) (k l : Fin m → ℕ),
      fundTensorAdj q n (fun a b a' b' ↦ f a b a' b' + g a b a' b') p k l =
        fundTensorAdj q n f p k l + fundTensorAdj q n g p k l
  | 0, p, _, _ => p.elim0
  | 1, p, _, _ => p.elim0
  | _ + 2, ⟨0, _⟩, k, l => by
    rw [fundTensorAdj_head, fundTensorAdj_head, fundTensorAdj_head, MonoidalPreadditive.add_tensor,
      Preadditive.add_comp, Preadditive.comp_add]
    rfl
  | m + 2, ⟨p + 1, hp⟩, k, l => by
    rw [fundTensorAdj_tail, fundTensorAdj_tail, fundTensorAdj_tail,
      fundTensorAdj_add f g (m := m + 1) ⟨p, by omega⟩, MonoidalPreadditive.tensor_add]
    rfl

/-- `fundTensorAdj` commutes with scalar multiplication of the family of morphisms. -/
theorem fundTensorAdj_smul (c : K)
    (f : ∀ a b a' b' : ℕ, fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b') :
    ∀ {m : ℕ} (p : Fin (m - 1)) (k l : Fin m → ℕ),
      fundTensorAdj q n (fun a b a' b' ↦ c • f a b a' b') p k l =
        c • fundTensorAdj q n f p k l
  | 0, p, _, _ => p.elim0
  | 1, p, _, _ => p.elim0
  | _ + 2, ⟨0, _⟩, k, l => by
    rw [fundTensorAdj_head, fundTensorAdj_head, smul_tensorHom, Linear.smul_comp,
      Linear.comp_smul]
    rfl
  | m + 2, ⟨p + 1, hp⟩, k, l => by
    rw [fundTensorAdj_tail, fundTensorAdj_tail, fundTensorAdj_smul c f (m := m + 1) ⟨p, by omega⟩,
      tensorHom_smul]
    rfl

/-- `fundTensorAdj` commutes with finite sums of families of morphisms. -/
theorem fundTensorAdj_sum {ι : Type*} (s : Finset ι)
    (f : ι → ∀ a b a' b' : ℕ,
      fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b')
    {m : ℕ} (p : Fin (m - 1)) (k l : Fin m → ℕ) :
    fundTensorAdj q n (fun a b a' b' ↦ ∑ x ∈ s, f x a b a' b') p k l =
      ∑ x ∈ s, fundTensorAdj q n (f x) p k l := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using fundTensorAdj_zero n p k l
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [fundTensorAdj_add, ih]

end Adj

/-! ### Relations between rungs at one position -/

/-- The tuple $\underline{l}$ is $\underline{k} + c\,\alpha_p$ if and only if
$l_p = k_p + c$, $l_{p+1} = k_{p+1} - c$ and $\underline{k}$, $\underline{l}$ agree away from
$p$ and $p + 1$. -/
private theorem forall_eq_add_mul_simpleRoot_iff {m : ℕ} (p : Fin (m - 1)) (c : ℤ)
    (k l : Fin m → ℕ) :
    (∀ j, (l j : ℤ) = k j + c * simpleRoot p j) ↔
      ((l ⟨p.val, by omega⟩ : ℤ) = k ⟨p.val, by omega⟩ + c ∧
        (l ⟨p.val + 1, by omega⟩ : ℤ) = k ⟨p.val + 1, by omega⟩ - c) ∧
      ∀ j : Fin m, j.val ≠ p.val → j.val ≠ p.val + 1 → k j = l j := by
  refine ⟨fun h ↦ ⟨⟨?_, ?_⟩, fun j h₀ h₁ ↦ ?_⟩, fun ⟨⟨h₀, h₁⟩, h⟩ j ↦ ?_⟩
  · simpa [simpleRoot] using h ⟨p.val, by omega⟩
  · simpa [simpleRoot, sub_eq_add_neg] using h ⟨p.val + 1, by omega⟩
  · simpa [simpleRoot, h₀, h₁, eq_comm] using h j
  · by_cases e₀ : j.val = p.val
    · obtain rfl : j = ⟨p.val, p.isLt.trans_le (Nat.sub_le m 1)⟩ := Fin.ext e₀
      simpa [simpleRoot] using h₀
    · by_cases e₁ : j.val = p.val + 1
      · obtain rfl : j = ⟨p.val + 1, Nat.add_lt_of_lt_sub p.isLt⟩ := Fin.ext e₁
        simpa [simpleRoot, sub_eq_add_neg] using h₁
      · simp [simpleRoot, e₀, e₁, h j e₀ e₁]

/-- The tuple $\underline{l}$ is $\underline{k} - c\,\alpha_p$ if and only if
$l_p = k_p - c$, $l_{p+1} = k_{p+1} + c$ and $\underline{k}$, $\underline{l}$ agree away from
$p$ and $p + 1$. -/
private theorem forall_eq_sub_mul_simpleRoot_iff {m : ℕ} (p : Fin (m - 1)) (c : ℤ)
    (k l : Fin m → ℕ) :
    (∀ j, (l j : ℤ) = k j - c * simpleRoot p j) ↔
      ((l ⟨p.val, by omega⟩ : ℤ) = k ⟨p.val, by omega⟩ - c ∧
        (l ⟨p.val + 1, by omega⟩ : ℤ) = k ⟨p.val + 1, by omega⟩ + c) ∧
      ∀ j : Fin m, j.val ≠ p.val → j.val ≠ p.val + 1 → k j = l j := by
  simpa only [sub_eq_add_neg, neg_mul, neg_neg] using forall_eq_add_mul_simpleRoot_iff p (-c) k l

/-- The rung $F^{(r)}$ at position $p$ vanishes unless
$\underline{l} = \underline{k} + r \alpha_p$. -/
theorem repTensorRungF_eq_zero (n : ℕ) {m : ℕ} (p : Fin (m - 1)) (r : ℕ)
    {k l : Fin m → ℕ} (h : ¬ ∀ j, (l j : ℤ) = k j + r * simpleRoot p j) :
    repTensorRungF q n p r k l = 0 := by
  rw [forall_eq_add_mul_simpleRoot_iff, not_and_or] at h
  rcases h with h | h
  · exact (fundTensorAdj_congr n p (qExtRungF_eq_zero fun hc ↦ h (by omega))).trans
      (fundTensorAdj_zero n p k l)
  · push Not at h
    obtain ⟨j, h₀, h₁, hj⟩ := h
    exact fundTensorAdj_eq_zero_of_ne n _ p j h₀ h₁ hj

/-- The rung $E^{(r)}$ at position $p$ vanishes unless
$\underline{l} = \underline{k} - r \alpha_p$. -/
theorem repTensorRungE_eq_zero (n : ℕ) {m : ℕ} (p : Fin (m - 1)) (r : ℕ)
    {k l : Fin m → ℕ} (h : ¬ ∀ j, (l j : ℤ) = k j - r * simpleRoot p j) :
    repTensorRungE q n p r k l = 0 := by
  rw [forall_eq_sub_mul_simpleRoot_iff, not_and_or] at h
  rcases h with h | h
  · exact (fundTensorAdj_congr n p (qExtRungE_eq_zero fun hc ↦ h (by omega))).trans
      (fundTensorAdj_zero n p k l)
  · push Not at h
    obtain ⟨j, h₀, h₁, hj⟩ := h
    exact fundTensorAdj_eq_zero_of_ne n _ p j h₀ h₁ hj

/-- The rung $F^{(0)}$ is the identity. -/
theorem repTensorRungF_zero (n : ℕ) {m : ℕ} (p : Fin (m - 1))
    (k : Fin m → ℕ) : repTensorRungF q n p 0 k k = 𝟙 (fundTensorObj K q n k) :=
  fundTensorAdj_id n _ (qExtRungF_zero n) p k

/-- The rung $E^{(0)}$ is the identity. -/
theorem repTensorRungE_zero (n : ℕ) {m : ℕ} (p : Fin (m - 1))
    (k : Fin m → ℕ) : repTensorRungE q n p 0 k k = 𝟙 (fundTensorObj K q n k) :=
  fundTensorAdj_id n _ (qExtRungE_zero n) p k

/-- Eq. (4.5) of `arXiv:1210.6437v4` on tensor products of fundamental representations:
$F_p^{(r)} F_p^{(s)} = \begin{bmatrix} r + s \\ r \end{bmatrix}_q F_p^{(r + s)}$, for all
endpoint labels, where the middle labels are $\underline{k} + s \alpha_p$. -/
theorem repTensorRungF_comp_repTensorRungF (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ} (p : Fin (m - 1))
    (r s : ℕ) {k l : Fin m → ℕ} (l' : Fin m → ℕ)
    (h : ∀ j, (l j : ℤ) = k j + s * simpleRoot p j) :
    repTensorRungF q n p s k l ≫ repTensorRungF q n p r l l' =
      quantumBinomial q (r + s) r • repTensorRungF q n p (r + s) k l' := by
  obtain ⟨⟨h0, h1⟩, hkl⟩ := (forall_eq_add_mul_simpleRoot_iff p s k l).mp h
  rw [repTensorRungF, repTensorRungF, repTensorRungF, ← fundTensorAdj_smul,
    fundTensorAdj_comp n _ _ p l' hkl]
  refine fundTensorAdj_congr n p ?_
  by_cases hl' : l' ⟨p.val + 1, by omega⟩ + r = l ⟨p.val + 1, by omega⟩
  · exact qExtRungF_comp_qExtRungF hq (by omega) hl'
  · rw [qExtRungF_eq_zero (r := r) (fun hc ↦ hl' hc.right),
      qExtRungF_eq_zero (r := r + s) (fun hc ↦ hl' (by omega)), Limits.comp_zero, smul_zero]

/-- Eq. (4.5) of `arXiv:1210.6437v4` on tensor products of fundamental representations:
$E_p^{(r)} E_p^{(s)} = \begin{bmatrix} r + s \\ r \end{bmatrix}_q E_p^{(r + s)}$, for all
endpoint labels, where the middle labels are $\underline{k} - s \alpha_p$. -/
theorem repTensorRungE_comp_repTensorRungE (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ} (p : Fin (m - 1))
    (r s : ℕ) {k l : Fin m → ℕ} (l' : Fin m → ℕ)
    (h : ∀ j, (l j : ℤ) = k j - s * simpleRoot p j) :
    repTensorRungE q n p s k l ≫ repTensorRungE q n p r l l' =
      quantumBinomial q (r + s) r • repTensorRungE q n p (r + s) k l' := by
  obtain ⟨⟨h0, h1⟩, hkl⟩ := (forall_eq_sub_mul_simpleRoot_iff p s k l).mp h
  rw [repTensorRungE, repTensorRungE, repTensorRungE, ← fundTensorAdj_smul,
    fundTensorAdj_comp n _ _ p l' hkl]
  refine fundTensorAdj_congr n p ?_
  by_cases hl' : l' ⟨p.val, by omega⟩ + r = l ⟨p.val, by omega⟩
  · exact qExtRungE_comp_qExtRungE hq hl' (by omega)
  · rw [qExtRungE_eq_zero (s := r) (fun hc ↦ hl' hc.left),
      qExtRungE_eq_zero (s := r + s) (fun hc ↦ hl' (by omega)), Limits.comp_zero, smul_zero]

/-! ### Morphisms on two adjacent strands, on basis vectors -/

/-- A morphism on the first two of three tensor factors, evaluated on a pure tensor. -/
private theorem associator_conj_tmul {q : K} {n : ℕ}
    {A B T A' B' T' : FiniteHopfModuleCat K (UqSl K q n)} (f : A ⊗ B ⟶ A' ⊗ B') (t : T ⟶ T')
    (a : A) (b : B) (x : T) :
    ((α_ A B T).inv ≫ (f ⊗ₘ t) ≫ (α_ A' B' T').hom).hom.hom
        (BialgebraModule.tmul K (UqSl K q n) a
          (BialgebraModule.tmul K (UqSl K q n) b x : ↑(B ⊗ T))) =
      (α_ A' B' T').hom.hom.hom
        (BialgebraModule.tmul K (UqSl K q n)
          (f.hom.hom (BialgebraModule.tmul K (UqSl K q n) a b : ↑(A ⊗ B)))
          (t.hom.hom x)) := by
  rw [FiniteHopfModuleCat.comp_hom_hom_apply, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.associator_inv_tmul]
  exact congrArg _ (FiniteHopfModuleCat.tensorHom_tmul f t _ x)

/-- The strand identity `fundStrandId` between equal labels fixes basis vectors. -/
private theorem fundStrandId_fundVec {n a b : ℕ} (h : a = b)
    (U : Finset (Fin n)) :
    (fundStrandId q n a b).hom.hom (fundVec (q := q) U) = fundVec (q := q) U := by
  subst h
  rw [fundStrandId_self, FiniteHopfModuleCat.id_hom_hom_apply]

/-- The identity `fundTensorId` between equal label tuples fixes basis vectors. -/
private theorem fundTensorId_fundTensorBasis {n m : ℕ} {k l : Fin m → ℕ}
    (h : k = l) (S : Fin m → Finset (Fin n)) :
    (fundTensorId q n k l).hom.hom (fundTensorBasis q n S) = fundTensorBasis q n S := by
  subst h
  rw [fundTensorId_self, FiniteHopfModuleCat.id_hom_hom_apply]

/-- The vector `fundTensorBasis q n S` of a tensor product of fundamental representations is the
pure tensor of the vector of the first factor and the vector of the remaining factors. -/
private theorem fundTensorBasis_eq_tmul {n m : ℕ} {k : Fin (m + 1) → ℕ}
    {S : Fin (m + 1) → Finset (Fin n)} {A : Finset (Fin n)}
    {T : Fin m → Finset (Fin n)} (h0 : A = S 0) (hsucc : ∀ j, T j = S j.succ) :
    (fundTensorBasis q n S : fundTensorObj K q n k) =
      BialgebraModule.tmul K (UqSl K q n) (fundVec (q := q) A) (fundTensorBasis q n T) := by
  subst h0
  obtain rfl : T = fun j ↦ S j.succ := funext hsucc
  rfl

/-- The vector `fundTensorBasis q n S` of a tensor product of at least two fundamental
representations is the pure tensor of the vectors of the first two factors and the vector of the
remaining factors. -/
private theorem fundTensorBasis_eq_tmul_tmul {n m : ℕ} {k : Fin (m + 2) → ℕ}
    {S : Fin (m + 2) → Finset (Fin n)} {A B : Finset (Fin n)}
    {T : Fin m → Finset (Fin n)} (h0 : A = S 0) (h1 : B = S 1) (hT : ∀ j, T j = S j.succ.succ) :
    (fundTensorBasis q n S : fundTensorObj K q n k) =
      BialgebraModule.tmul K (UqSl K q n) (fundVec (q := q) A)
        (BialgebraModule.tmul K (UqSl K q n) (fundVec (q := q) B) (fundTensorBasis q n T) :
          ↑(fundObj K q n (k 1) ⊗ fundTensorObj K q n fun j ↦ k j.succ.succ)) := by
  subst h0 h1
  obtain rfl : T = fun j ↦ S j.succ.succ := funext hT
  rfl

/-- A morphism on the strands $0, 1$, evaluated on a pure tensor. -/
private theorem fundTensorAdj_head_tmul {n : ℕ}
    (f : ∀ a b a' b' : ℕ, fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b')
    {m : ℕ} (hm : 0 < m + 2 - 1) (k l : Fin (m + 2) → ℕ) (a : fundObj K q n (k 0))
    (b : fundObj K q n (k 1)) (x : fundTensorObj K q n fun j ↦ k j.succ.succ)
    {y : ↑(fundObj K q n (l 0) ⊗ fundObj K q n (l 1))}
    (hy : (f (k 0) (k 1) (l 0) (l 1)).hom.hom (BialgebraModule.tmul K (UqSl K q n) a b) = y) :
    (fundTensorAdj q n f ⟨0, hm⟩ k l).hom.hom
        (BialgebraModule.tmul K (UqSl K q n) a (BialgebraModule.tmul K (UqSl K q n) b x :
          ↑(fundObj K q n (k 1) ⊗ fundTensorObj K q n fun j ↦ k j.succ.succ))) =
      (α_ (fundObj K q n (l 0)) (fundObj K q n (l 1))
          (fundTensorObj K q n fun j ↦ l j.succ.succ)).hom.hom.hom
        (BialgebraModule.tmul K (UqSl K q n) y
          ((fundTensorId q n (fun j ↦ k j.succ.succ) fun j ↦ l j.succ.succ).hom.hom x)) := by
  rw [fundTensorAdj_head, ← hy]
  exact associator_conj_tmul _ _ a b x

/-- A morphism on the strands $p + 1, p + 2$, evaluated on a pure tensor. -/
private theorem fundTensorAdj_tail_tmul {n : ℕ}
    (f : ∀ a b a' b' : ℕ, fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b')
    {m p : ℕ} (hp : p + 1 < m + 2 - 1) (k l : Fin (m + 2) → ℕ) (a : fundObj K q n (k 0))
    (x : fundTensorObj K q n fun j ↦ k j.succ) :
    (fundTensorAdj q n f ⟨p + 1, hp⟩ k l).hom.hom (BialgebraModule.tmul K (UqSl K q n) a x) =
      BialgebraModule.tmul K (UqSl K q n) ((fundStrandId q n (k 0) (l 0)).hom.hom a)
        ((fundTensorAdj q n f (m := m + 1) ⟨p, by omega⟩ (fun j ↦ k j.succ)
          fun j ↦ l j.succ).hom.hom x) := by
  rw [fundTensorAdj_tail]
  exact FiniteHopfModuleCat.tensorHom_tmul _ _ a x

/-- Replacing the subsets at the positions $p$ and $p + 1$ of a tuple of subsets by subsets of
cardinalities $l_p$ and $l_{p+1}$ gives a tuple of subsets with cardinalities $\underline{l}$,
when the other subsets have the cardinalities prescribed by $\underline{l}$. -/
private theorem card_update_update {n m : ℕ} (p : Fin (m - 1)) {l : Fin m → ℕ}
    {S : Fin m → Finset (Fin n)}
    (hS : ∀ j : Fin m, j.val ≠ p.val → j.val ≠ p.val + 1 → (S j).card = l j)
    {A B : Finset (Fin n)} (hA : A.card = l ⟨p.val, by omega⟩)
    (hB : B.card = l ⟨p.val + 1, by omega⟩) (j : Fin m) :
    (Function.update (Function.update S ⟨p.val, by omega⟩ A) ⟨p.val + 1, by omega⟩ B j).card =
      l j := by
  simp only [Function.update_apply]
  split_ifs with h₁ h₀
  · rw [hB, h₁]
  · rw [hA, h₀]
  · exact hS j (fun e ↦ h₀ (Fin.ext e)) (fun e ↦ h₁ (Fin.ext e))

/-- Insertion of a vector of $\bigwedge_q^{l_p} \otimes \bigwedge_q^{l_{p+1}}$ at the positions
$p, p + 1$ of the basis tensor $x_{S_0} \otimes \cdots \otimes x_{S_{m-1}}$: the linear map
sending $y$ to $x_{S_0} \otimes \cdots \otimes x_{S_{p-1}} \otimes y \otimes x_{S_{p+2}} \otimes
\cdots \otimes x_{S_{m-1}}$. The subsets $S_p$ and $S_{p+1}$ are not used. -/
private def fundTensorBasisInsert (q : K) (n : ℕ) :
    ∀ {m : ℕ} (p : Fin (m - 1)) {l : Fin m → ℕ} (_ : Fin m → Finset (Fin n)),
      ↑(fundObj K q n (l ⟨p.val, by omega⟩) ⊗ fundObj K q n (l ⟨p.val + 1, by omega⟩)) →ₗ[K]
        fundTensorObj K q n l
  | 0, p, _, _ => p.elim0
  | 1, p, _, _ => p.elim0
  | _ + 2, ⟨0, _⟩, l, S =>
    FiniteHopfModuleCat.linearMap (α_ (fundObj K q n (l 0)) (fundObj K q n (l 1))
        (fundTensorObj K q n fun j ↦ l j.succ.succ)).hom ∘ₗ
      FiniteHopfModuleCat.tmulRight (fundTensorBasis q n fun j ↦ S j.succ.succ)
  | m + 2, ⟨p + 1, _⟩, l, S =>
    FiniteHopfModuleCat.tmulLeft (fundVec (q := q) (S 0)) ∘ₗ
      fundTensorBasisInsert q n (m := m + 1) ⟨p, by omega⟩ (l := fun j ↦ l j.succ)
        fun j ↦ S j.succ

/-- Insertion at the positions $0, 1$ tensors with the basis vector of the remaining factors. -/
private theorem fundTensorBasisInsert_head {n m : ℕ} (hp : 0 < m + 2 - 1)
    {l : Fin (m + 2) → ℕ} (S : Fin (m + 2) → Finset (Fin n))
    (y : ↑(fundObj K q n (l 0) ⊗ fundObj K q n (l 1))) :
    fundTensorBasisInsert q n ⟨0, hp⟩ S y =
      (α_ (fundObj K q n (l 0)) (fundObj K q n (l 1))
          (fundTensorObj K q n fun j ↦ l j.succ.succ)).hom.hom.hom
        (BialgebraModule.tmul K (UqSl K q n) y (fundTensorBasis q n fun j ↦ S j.succ.succ)) := by
  rw [fundTensorBasisInsert]
  exact (FiniteHopfModuleCat.linearMap_apply _ _).trans
    (congrArg _ ((FiniteHopfModuleCat.tmulRight_apply _ _).trans
      (FiniteHopfModuleCat.tmul_def _ _)))

/-- Insertion at the positions $p + 1, p + 2$ is insertion at the positions $p, p + 1$ of the
tensor factors after the first. -/
private theorem fundTensorBasisInsert_tail {n m p : ℕ}
    (hp : p + 1 < m + 2 - 1) {l : Fin (m + 2) → ℕ} (S : Fin (m + 2) → Finset (Fin n))
    (y : ↑(fundObj K q n (l ⟨p + 1, by omega⟩) ⊗ fundObj K q n (l ⟨p + 1 + 1, by omega⟩))) :
    fundTensorBasisInsert q n ⟨p + 1, hp⟩ S y =
      BialgebraModule.tmul K (UqSl K q n) (fundVec (q := q) (S 0))
        (fundTensorBasisInsert q n (m := m + 1) ⟨p, by omega⟩ (l := fun j ↦ l j.succ)
          (fun j ↦ S j.succ) y) := by
  rw [fundTensorBasisInsert]
  exact (FiniteHopfModuleCat.tmulLeft_apply _ _).trans (FiniteHopfModuleCat.tmul_def _ _)

/-- Inserting the pure tensor $x_A \otimes x_B$ at the positions $p, p + 1$ of the tensor
$x_{S_0} \otimes \cdots \otimes x_{S_{m-1}}$ replaces $S_p$ and $S_{p+1}$ by $A$ and $B$. -/
private theorem fundTensorBasisInsert_tmul {n : ℕ} :
    ∀ {m : ℕ} (p : Fin (m - 1)) {l : Fin m → ℕ} (S : Fin m → Finset (Fin n))
      (A B : Finset (Fin n)),
      fundTensorBasisInsert q n p (l := l) S
          (BialgebraModule.tmul K (UqSl K q n) (fundVec (q := q) A) (fundVec (q := q) B)) =
        fundTensorBasis q n
          (Function.update (Function.update S ⟨p.val, by omega⟩ A) ⟨p.val + 1, by omega⟩ B)
  | 0, p, _, _, _, _ => p.elim0
  | 1, p, _, _, _, _ => p.elim0
  | m + 2, ⟨0, hp⟩, l, S, A, B => by
    refine (fundTensorBasisInsert_head hp S _).trans ?_
    refine (FiniteHopfModuleCat.associator_hom_tmul _ _ _).trans ?_
    exact (fundTensorBasis_eq_tmul_tmul (by simp) (by simp) (fun j ↦ by
      simp [Fin.ext_iff])).symm
  | m + 2, ⟨p + 1, hp⟩, l, S, A, B => by
    refine (fundTensorBasisInsert_tail hp S _).trans ?_
    rw [fundTensorBasisInsert_tmul (m := m + 1) ⟨p, by omega⟩ (l := fun j ↦ l j.succ)]
    refine (fundTensorBasis_eq_tmul ?_ (fun j ↦ ?_)).symm
    · simp [Fin.ext_iff]
    · simp [Function.update_apply, Fin.ext_iff]

/-- A morphism `fundTensorAdj` on the strands $p, p + 1$ sends the vector $x_{S_0} \otimes
\cdots \otimes x_{S_{m-1}}$ to the insertion at the positions $p, p + 1$ of the image of
$x_{S_p} \otimes x_{S_{p+1}}$ under the two-strand morphism. -/
private theorem fundTensorAdj_fundTensorBasis {n : ℕ}
    (f : ∀ a b a' b' : ℕ, fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b') :
    ∀ {m : ℕ} (p : Fin (m - 1)) {k l : Fin m → ℕ}
      (_ : ∀ j : Fin m, j.val ≠ p.val → j.val ≠ p.val + 1 → k j = l j)
      (S : Fin m → Finset (Fin n)),
      (fundTensorAdj q n f p k l).hom.hom (fundTensorBasis q n S) =
        fundTensorBasisInsert q n p S
          ((f (k ⟨p.val, by omega⟩) (k ⟨p.val + 1, by omega⟩) _ _).hom.hom
            (BialgebraModule.tmul K (UqSl K q n) (fundVec (q := q) (S ⟨p.val, by omega⟩))
              (fundVec (q := q) (S ⟨p.val + 1, by omega⟩))))
  | 0, p, _, _, _, _ => p.elim0
  | 1, p, _, _, _, _ => p.elim0
  | m + 2, ⟨0, hp⟩, k, l, hkl, S => by
    have ht : (fun j : Fin m ↦ k j.succ.succ) = fun j ↦ l j.succ.succ :=
      funext fun j ↦ hkl _ (by simp) (by simp)
    rw [fundTensorBasis_eq_tmul_tmul (S := S) rfl rfl (fun _ ↦ rfl)]
    refine (fundTensorAdj_head_tmul f hp k l _ _ _ rfl).trans ?_
    rw [fundTensorId_fundTensorBasis ht]
    refine Eq.trans ?_ (fundTensorBasisInsert_head hp (l := l) S _).symm
    rfl
  | m + 2, ⟨p + 1, hp⟩, k, l, hkl, S => by
    rw [fundTensorBasis_eq_tmul (S := S) rfl (fun _ ↦ rfl)]
    refine (fundTensorAdj_tail_tmul f hp k l _ _).trans ?_
    rw [fundStrandId_fundVec (hkl 0 (by simp) (by simp)),
      fundTensorAdj_fundTensorBasis f (m := m + 1) ⟨p, by omega⟩
        (k := fun j ↦ k j.succ) (l := fun j ↦ l j.succ)
        (fun j h₀ h₁ ↦ hkl j.succ (by simpa using h₀) (by simpa using h₁)) (fun j ↦ S j.succ),
      fundTensorBasisInsert_tail hp (l := l) S]
    rfl

/-! ### Lemma 4.2.3: rungs labelled $1$ as the action of $E_p$ and $F_p$ -/

private theorem invCount_erase_singleton_eq_filter_lt {n : ℕ} (T : Finset (Fin n)) (r : Fin n) :
    invCount (T.erase r) {r} = (T.filter (· < r)).card := by
  rw [invCount_singleton_right]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ ↦ ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨⟨hlt.ne, hx⟩, hlt⟩⟩

private theorem invCount_singleton_erase_eq_filter_gt {n : ℕ} (S : Finset (Fin n)) (r : Fin n) :
    invCount {r} (S.erase r) = (S.filter (r < ·)).card := by
  rw [invCount_singleton_left]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ ↦ ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨⟨hlt.ne', hx⟩, hlt⟩⟩

/-- A sum over a finite set `A` of terms that vanish on `B` is a sum over `A \ B`. -/
private theorem sum_attach_dite_mem {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (A B : Finset α) (g : ∀ r : A, r.val ∉ B → M) (f : α → M)
    (hf : ∀ (r : A) (hr : r.val ∉ B), g r hr = f r.val) :
    ∑ r ∈ A.attach, (if h : r.val ∈ B then 0 else g r h) = ∑ r ∈ A \ B, f r := by
  have hterm : ∀ r : A, (if h : r.val ∈ B then 0 else g r h) = if r.val ∈ B then 0 else f r.val :=
    fun r ↦ by split_ifs with h <;> [rfl; exact hf r h]
  rw [sum_congr rfl fun r _ ↦ hterm r, sum_attach A fun r ↦ if r ∈ B then 0 else f r,
    sdiff_eq_filter, sum_filter]
  exact sum_congr rfl fun r _ ↦ by split_ifs <;> rfl

/-- Lemma 4.2.3 (`lem:Eaction`) of `arXiv:1210.6437v4`: under the identification
`fundTensorToQExtNM` of the tensor product of fundamental representations with a weight space of
$\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$, the rung $F_p^{(1)} :
\underline{k} \to \underline{k} + \alpha_p$ is the action `qExtNMLadderE` of $E_p$. -/
theorem fundTensorToQExtNM_repTensorRungF_one {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (p : Fin (m - 1)) {k l : Fin m → ℕ} {K_deg : ℕ}
    (hl : ∀ j, (l j : ℤ) = k j + simpleRoot p j) (hK : (∑ j : Fin m, k j) = K_deg)
    (hK' : (∑ j : Fin m, l j) = K_deg) (v : fundTensorObj K q n k) :
    fundTensorToQExtNM hq l hK' ((repTensorRungF q n p 1 k l).hom.hom v) =
      qExtNMLadderE q p (fundTensorToQExtNM hq k hK v) := by
  refine fundTensor_induction n
    (P := fun v ↦ fundTensorToQExtNM hq l hK'
      ((repTensorRungF q n p 1 k l).hom.hom v) = qExtNMLadderE q p (fundTensorToQExtNM hq k hK v))
    (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx]) (fun S hS ↦ ?_) v
  obtain ⟨⟨h₀, h₁⟩, hkl⟩ :=
    (forall_eq_add_mul_simpleRoot_iff p 1 k l).mp fun j ↦ by rw [hl j, one_mul]
  have hq0 : -q ≠ 0 := neg_ne_zero.mpr (ne_zero_of_sub_inv_ne_zero hq)
  rw [repTensorRungF, fundTensorAdj_fundTensorBasis _ p hkl S, ← FiniteHopfModuleCat.tmul_def,
    qExtRungF_one_fundVec hq (show k ⟨p.val, by omega⟩ + 1 = l ⟨p.val, by omega⟩ by omega)
      (show 1 + l ⟨p.val + 1, by omega⟩ = k ⟨p.val + 1, by omega⟩ by omega)]
  simp only [map_smul, map_sum, FiniteHopfModuleCat.tmul_def, fundTensorBasisInsert_tmul]
  rw [fundTensorToQExtNM_basis hq hK S hS,
    qExtNMLadderE_single q p (p0 := ⟨p.val, by omega⟩) (p1 := ⟨p.val + 1, by omega⟩) rfl rfl]
  refine congrArg₂ (· • ·) ?_ (Eq.symm (sum_attach_dite_mem (S ⟨p.val + 1, by omega⟩)
    (S ⟨p.val, by omega⟩) _ _ fun r hr ↦ ?_))
  · rw [hS, show k ⟨p.val + 1, by omega⟩ + 1 = l ⟨p.val + 1, by omega⟩ + 2 by omega, pow_add,
      neg_one_sq, mul_one]
  · have hr' := r.property
    rw [fundTensorToQExtNM_basis hq hK' _
      (card_update_update p (fun j h₀ h₁ ↦ (hkl j h₀ h₁) ▸ hS j)
        (by rw [card_insert_of_notMem hr, hS]; omega) (by rw [card_erase_of_mem hr', hS]; omega)),
      zpow_add₀ hq0, zpow_natCast, invCount_erase_singleton_eq_filter_lt]

/-- Lemma 4.2.3 (`lem:Eaction`) of `arXiv:1210.6437v4`: under the identification
`fundTensorToQExtNM` of the tensor product of fundamental representations with a weight space of
$\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$, the rung $E_p^{(1)} :
\underline{k} \to \underline{k} - \alpha_p$ is the action `qExtNMLadderF` of $F_p$. -/
theorem fundTensorToQExtNM_repTensorRungE_one {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (p : Fin (m - 1)) {k l : Fin m → ℕ} {K_deg : ℕ}
    (hl : ∀ j, (l j : ℤ) = k j - simpleRoot p j) (hK : (∑ j : Fin m, k j) = K_deg)
    (hK' : (∑ j : Fin m, l j) = K_deg) (v : fundTensorObj K q n k) :
    fundTensorToQExtNM hq l hK' ((repTensorRungE q n p 1 k l).hom.hom v) =
      qExtNMLadderF q p (fundTensorToQExtNM hq k hK v) := by
  refine fundTensor_induction n
    (P := fun v ↦ fundTensorToQExtNM hq l hK'
      ((repTensorRungE q n p 1 k l).hom.hom v) = qExtNMLadderF q p (fundTensorToQExtNM hq k hK v))
    (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx]) (fun S hS ↦ ?_) v
  obtain ⟨⟨h₀, h₁⟩, hkl⟩ :=
    (forall_eq_sub_mul_simpleRoot_iff p 1 k l).mp fun j ↦ by rw [hl j, one_mul]
  have hq0 : -q ≠ 0 := neg_ne_zero.mpr (ne_zero_of_sub_inv_ne_zero hq)
  rw [repTensorRungE, fundTensorAdj_fundTensorBasis _ p hkl S, ← FiniteHopfModuleCat.tmul_def,
    qExtRungE_one_fundVec hq (show l ⟨p.val, by omega⟩ + 1 = k ⟨p.val, by omega⟩ by omega)
      (show 1 + k ⟨p.val + 1, by omega⟩ = l ⟨p.val + 1, by omega⟩ by omega)]
  simp only [map_smul, map_sum, FiniteHopfModuleCat.tmul_def, fundTensorBasisInsert_tmul]
  rw [fundTensorToQExtNM_basis hq hK S hS,
    qExtNMLadderF_single q p (p0 := ⟨p.val, by omega⟩) (p1 := ⟨p.val + 1, by omega⟩) rfl rfl]
  refine congrArg₂ (· • ·) ?_ (Eq.symm (sum_attach_dite_mem (S ⟨p.val, by omega⟩)
    (S ⟨p.val + 1, by omega⟩) _ _ fun r hr ↦ ?_))
  · rw [hS, show k ⟨p.val, by omega⟩ + 1 = l ⟨p.val, by omega⟩ + 2 by omega, pow_add,
      neg_one_sq, mul_one]
  · have hr' := r.property
    rw [fundTensorToQExtNM_basis hq hK' _
      (card_update_update p (fun j h₀ h₁ ↦ (hkl j h₀ h₁) ▸ hS j)
        (by rw [card_erase_of_mem hr', hS]; omega) (by rw [card_insert_of_notMem hr, hS]; omega)),
      zpow_add₀ hq0, zpow_natCast, invCount_singleton_erase_eq_filter_gt]

end TensorLadders

end Papers.arxiv_1210_6437
