/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.Coalgebra.Basic
public import Papers.arxiv_1210_6437.QuantumBinomial
public import Papers.arxiv_1210_6437.UqSlPivotal

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The quantum exterior algebra $\bigwedge_q^\bullet \mathbb{C}_q^n$

Formalizes Section 3.1 (through Lemma 3.1.2 `le:coalg`) of Cautis–Kamnitzer–Morrison, *Webs and
quantum skew Howe duality* (`arXiv:1210.6437v4`):
- The quantum exterior algebra $\bigwedge_q^\bullet \mathbb{C}_q^n$ is the type `QExt K q n`, with
  basis `QExt.basis` of vectors $x_S$ (`QExt.basisVec S`) indexed by the subsets $S$ of
  $\{1, \dots, n\}$. It is a `K`-algebra (`QExt.basisVec_mul_basisVec`).
- **Lemma 3.1.2 (`le:coalg`)**: it is a coassociative coalgebra, the `Coalgebra K (QExt K q n)`
  instance (`QExt.comul_basisVec`, `QExt.counit_basisVec`).
- The action of $U_q(\mathfrak{sl}_n)$ on $\bigwedge_q^\bullet \mathbb{C}_q^n$
  (`QExt.uqSlE_smul_basisVec`, `QExt.uqSlF_smul_basisVec`, `QExt.uqSlK_smul_basisVec`).

The carrier `QExt K q n` is a type synonym of `Finset (Fin n) →₀ K` which is not reducible, so
that its algebra and coalgebra structures do not conflict with those of finitely supported
functions.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

/-! ### The quantum exterior algebra $\bigwedge_q^\bullet \mathbb{C}_q^n$ -/

section QuantumExteriorAlgebra

variable {K : Type*} [Field K]

/-- The quantum exterior algebra $\bigwedge_q^\bullet \mathbb{C}_q^n$ of §3.1: the `K`-vector space
with basis $x_S$ indexed by the subsets $S$ of $\{1, \dots, n\}$, with the product
$x_S x_T = (-q)^{\ell(S, T)} x_{S \cup T}$ for disjoint $S$ and $T$. -/
def QExt (K : Type*) [Field K] (_q : K) (n : ℕ) : Type _ :=
  Finset (Fin n) →₀ K

namespace QExt

variable {q : K} {n : ℕ}

/-- The additive group structure of $\bigwedge_q^\bullet \mathbb{C}_q^n$. -/
instance : AddCommGroup (QExt K q n) :=
  inferInstanceAs (AddCommGroup (Finset (Fin n) →₀ K))

/-- The `K`-vector space structure of $\bigwedge_q^\bullet \mathbb{C}_q^n$. -/
instance : Module K (QExt K q n) :=
  inferInstanceAs (Module K (Finset (Fin n) →₀ K))

/-- $\bigwedge_q^\bullet \mathbb{C}_q^n$ is finite-dimensional. -/
instance : Module.Finite K (QExt K q n) :=
  inferInstanceAs (Module.Finite K (Finset (Fin n) →₀ K))

variable (K q n) in
/-- The basis $\{x_S\}$ of $\bigwedge_q^\bullet \mathbb{C}_q^n$ indexed by the subsets of
$\{1, \dots, n\}$. -/
def basis : Module.Basis (Finset (Fin n)) K (QExt K q n) :=
  .ofRepr (LinearEquiv.refl K (Finset (Fin n) →₀ K))

/-- The basis vector $x_S$ of $\bigwedge_q^\bullet \mathbb{C}_q^n$. -/
def basisVec (S : Finset (Fin n)) : QExt K q n :=
  basis K q n S

@[simp]
theorem basis_apply (S : Finset (Fin n)) : basis K q n S = basisVec S := (rfl)

/-- The linear map with prescribed values on the basis vectors takes those values. -/
theorem constr_basisVec {V : Type*} [AddCommGroup V] [Module K V] (f : Finset (Fin n) → V)
    (S : Finset (Fin n)) : (basis K q n).constr K f (basisVec S) = f S :=
  (basis K q n).constr_basis K f S

/-- Linear maps out of $\bigwedge_q^\bullet \mathbb{C}_q^n$ are determined by their values on the
basis vectors $x_S$. -/
theorem hom_ext {V : Type*} [AddCommGroup V] [Module K V] {φ ψ : QExt K q n →ₗ[K] V}
    (h : ∀ S, φ (basisVec S) = ψ (basisVec S)) : φ = ψ :=
  (basis K q n).ext h

/-- Induction on the vectors of $\bigwedge_q^\bullet \mathbb{C}_q^n$ along the basis $x_S$. -/
theorem induction_on {P : QExt K q n → Prop} (v : QExt K q n) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ (c : K) x, P x → P (c • x))
    (basisVec : ∀ S, P (basisVec S)) : P v := by
  have hv : v ∈ Submodule.span K (Set.range (basis K q n)) := by simp
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨S, rfl⟩ := hx; exact basisVec S
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul c x _ hx => exact smul c x hx

/-! ### The product -/

/-- The quantum wedge product as a bilinear map. -/
private def wedge (q : K) (n : ℕ) : QExt K q n →ₗ[K] QExt K q n →ₗ[K] QExt K q n :=
  (basis K q n).constr K fun S ↦ (basis K q n).constr K fun T ↦
    if Disjoint S T then ((-q) ^ invCount S T) • basisVec (S ∪ T) else 0

private theorem wedge_basisVec (S T : Finset (Fin n)) :
    wedge q n (basisVec S) (basisVec T) =
      if Disjoint S T then ((-q) ^ invCount S T) • basisVec (S ∪ T) else 0 := by
  rw [wedge, constr_basisVec, constr_basisVec]

private theorem wedge_assoc (u v w : QExt K q n) :
    wedge q n (wedge q n u v) w = wedge q n u (wedge q n v w) := by
  induction u using induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]
  | basisVec S =>
  induction v using induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]
  | basisVec T =>
  induction w using induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]
  | basisVec U =>
  rw [wedge_basisVec, wedge_basisVec]
  by_cases hST : Disjoint S T <;> by_cases hTU : Disjoint T U <;> by_cases hSU : Disjoint S U
  · have hST_U : Disjoint (S ∪ T) U := disjoint_union_left.mpr ⟨hSU, hTU⟩
    have hS_TU : Disjoint S (T ∪ U) := disjoint_union_right.mpr ⟨hST, hSU⟩
    simp only [hST, hTU, hST_U, hS_TU, ↓reduceIte, map_smul, LinearMap.smul_apply,
      wedge_basisVec, smul_smul, invCount_union_left hST, invCount_union_right hTU,
      Finset.union_assoc]
    rw [← pow_add, ← pow_add]
    congr 2; omega
  · have hST_U : ¬ Disjoint (S ∪ T) U := fun h ↦ hSU (disjoint_union_left.mp h).left
    have hS_TU : ¬ Disjoint S (T ∪ U) := fun h ↦ hSU (disjoint_union_right.mp h).right
    simp [hST, hTU, hST_U, hS_TU, wedge_basisVec]
  · have hST_U : ¬ Disjoint (S ∪ T) U := fun h ↦ hTU (disjoint_union_left.mp h).right
    simp [hST, hTU, hST_U, wedge_basisVec]
  · have hST_U : ¬ Disjoint (S ∪ T) U := fun h ↦ hTU (disjoint_union_left.mp h).right
    simp [hST, hTU, hST_U, wedge_basisVec]
  · have hS_TU : ¬ Disjoint S (T ∪ U) := fun h ↦ hST (disjoint_union_right.mp h).left
    simp [hST, hTU, hS_TU, wedge_basisVec]
  · have hS_TU : ¬ Disjoint S (T ∪ U) := fun h ↦ hST (disjoint_union_right.mp h).left
    simp [hST, hTU, hS_TU, wedge_basisVec]
  · simp [hST, hTU]
  · simp [hST, hTU]

private theorem basisVec_empty_wedge (v : QExt K q n) : wedge q n (basisVec ∅) v = v := by
  induction v using induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]
  | basisVec S => simp [wedge_basisVec]

private theorem wedge_basisVec_empty (v : QExt K q n) : wedge q n v (basisVec ∅) = v := by
  induction v using induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]
  | basisVec S => simp [wedge_basisVec]

/-- The product of the quantum exterior algebra $\bigwedge_q^\bullet \mathbb{C}_q^n$, written
`x * y`. -/
protected def mul (x y : QExt K q n) : QExt K q n :=
  wedge q n x y

/-- The ring structure of the quantum exterior algebra $\bigwedge_q^\bullet \mathbb{C}_q^n$ (§3.1):
the product is determined by `QExt.basisVec_mul_basisVec` and the unit is $x_\emptyset$. -/
instance : Ring (QExt K q n) where
  __ := (inferInstance : AddCommGroup (QExt K q n))
  mul := QExt.mul
  one := basisVec ∅
  left_distrib x y z := by exact map_add (wedge q n x) y z
  right_distrib x y z := by exact LinearMap.map_add₂ (wedge q n) x y z
  zero_mul x := by exact LinearMap.map_zero₂ (wedge q n) x
  mul_zero x := by exact map_zero (wedge q n x)
  mul_assoc := by exact wedge_assoc
  one_mul := by exact basisVec_empty_wedge
  mul_one := by exact wedge_basisVec_empty

/-- The `K`-algebra structure of the quantum exterior algebra
$\bigwedge_q^\bullet \mathbb{C}_q^n$. -/
instance : Algebra K (QExt K q n) :=
  Algebra.ofModule (fun c x y ↦ by exact LinearMap.map_smul₂ (wedge q n) c x y)
    (fun c x y ↦ by exact map_smul (wedge q n x) c y)

/-- The unit of $\bigwedge_q^\bullet \mathbb{C}_q^n$ is $x_\emptyset$. -/
theorem one_def : (1 : QExt K q n) = basisVec ∅ := (rfl)

/-- $x_S x_T$ is $(-q)^{\ell(S,T)} x_{S \cup T}$ if $S \cap T = \emptyset$, and $0$ otherwise
(§3.1). -/
theorem basisVec_mul_basisVec (S T : Finset (Fin n)) :
    (basisVec S * basisVec T : QExt K q n) =
      if Disjoint S T then ((-q) ^ invCount S T) • basisVec (S ∪ T) else 0 :=
  wedge_basisVec S T

/-- The relation $x_i x_i = 0$ of the quantum exterior algebra (§3.1). -/
theorem basisVec_singleton_mul_self (i : Fin n) :
    (basisVec {i} * basisVec {i} : QExt K q n) = 0 := by
  rw [basisVec_mul_basisVec]; simp

/-- The relation $x_i x_j + q\, x_j x_i = 0$ for $i < j$ of the quantum exterior algebra
(§3.1). -/
theorem basisVec_singleton_mul_add {i j : Fin n} (hij : i < j) :
    (basisVec {i} * basisVec {j} + q • (basisVec {j} * basisVec {i}) : QExt K q n) = 0 := by
  have hd1 : Disjoint ({i} : Finset (Fin n)) {j} := disjoint_singleton.mpr hij.ne
  have hd2 : Disjoint ({j} : Finset (Fin n)) {i} := hd1.symm
  have h1 : invCount ({i} : Finset (Fin n)) {j} = 1 := by
    rw [invCount_singleton_left]; simp [filter_singleton, hij]
  have h2 : invCount ({j} : Finset (Fin n)) {i} = 0 := by
    rw [invCount_singleton_left]; simp [filter_singleton, not_lt.mpr (le_of_lt hij)]
  rw [basisVec_mul_basisVec, basisVec_mul_basisVec]
  simp only [hd1, hd2, ↓reduceIte, h1, h2, Finset.union_comm {j} {i}, pow_one, pow_zero, one_smul]
  rw [← add_smul, neg_add_cancel, zero_smul]

/-! ### The coproduct: Lemma 3.1.2 (`le:coalg`) -/

/-- The coproduct $\Delta = \bigoplus M'_{k,l}$ of $\bigwedge_q^\bullet \mathbb{C}_q^n$ as a linear
map. -/
private def comulLinear (q : K) (n : ℕ) : QExt K q n →ₗ[K] QExt K q n ⊗[K] QExt K q n :=
  (basis K q n).constr K fun S ↦
    ∑ T ∈ S.powerset,
      ((-1 : K) ^ (T.card * (S \ T).card) * (-q) ^ (-(invCount (S \ T) T : ℤ))) •
        (basisVec T ⊗ₜ[K] basisVec (S \ T))

private theorem comulLinear_basisVec (S : Finset (Fin n)) :
    comulLinear q n (basisVec S) =
      ∑ T ∈ S.powerset,
        ((-1 : K) ^ (T.card * (S \ T).card) * (-q) ^ (-(invCount (S \ T) T : ℤ))) •
          (basisVec T ⊗ₜ[K] basisVec (S \ T)) :=
  constr_basisVec _ S

/-- The counit of $\bigwedge_q^\bullet \mathbb{C}_q^n$ as a linear map. -/
private def counitLinear (q : K) (n : ℕ) : QExt K q n →ₗ[K] K :=
  (basis K q n).constr K fun S ↦ if S = ∅ then 1 else 0

private theorem counitLinear_basisVec (S : Finset (Fin n)) :
    counitLinear q n (basisVec S) = if S = ∅ then 1 else 0 :=
  constr_basisVec _ S

/-- Negative powers are multiplicative, also at $0$. -/
private theorem mul_zpow_neg_mul_mul_zpow_neg (x u v : K) (a b : ℕ) :
    u * x ^ (-(a : ℤ)) * (v * x ^ (-(b : ℤ))) = u * v * x ^ (-((a + b : ℕ) : ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast, pow_add, mul_inv]
  ring

private theorem comulLinear_coassoc :
    (TensorProduct.assoc K (QExt K q n) (QExt K q n) (QExt K q n)).toLinearMap ∘ₗ
      TensorProduct.map (comulLinear q n) LinearMap.id ∘ₗ comulLinear q n =
    TensorProduct.map LinearMap.id (comulLinear q n) ∘ₗ comulLinear q n := by
  refine hom_ext fun S ↦ ?_
  have hL : ∀ (r : K) (x : QExt K q n ⊗[K] QExt K q n) (y : QExt K q n),
      (r • x) ⊗ₜ[K] y = r • (x ⊗ₜ[K] y) :=
    fun r x y ↦ (TensorProduct.smul_tmul' r x y).symm
  have hR : ∀ (r : K) (x : QExt K q n) (y : QExt K q n ⊗[K] QExt K q n),
      x ⊗ₜ[K] (r • y) = r • (x ⊗ₜ[K] y) :=
    fun r x y ↦ (TensorProduct.smul_tmul r x y).symm.trans (TensorProduct.smul_tmul' r x y).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    comulLinear_basisVec, map_sum, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, hL, hR,
    TensorProduct.assoc_tmul, smul_sum, smul_smul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun p _ ↦ ⟨p.snd, p.fst \ p.snd⟩)
    (fun p _ ↦ ⟨p.fst ∪ p.snd, p.fst⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨T, A⟩ hp
    simp only [mem_sigma, mem_powerset] at hp ⊢
    exact ⟨hp.right.trans hp.left, sdiff_subset_sdiff hp.left subset_rfl⟩
  · intro ⟨A, B⟩ hp
    simp only [mem_sigma, mem_powerset] at hp ⊢
    exact ⟨union_subset hp.left (hp.right.trans sdiff_subset), subset_union_left⟩
  · intro ⟨T, A⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    exact Sigma.ext (union_sdiff_of_subset hp.right) (heq_of_eq rfl)
  · intro ⟨A, B⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    have hdisj : Disjoint A B := disjoint_sdiff_self_right.mono_right hp.right
    exact Sigma.ext rfl (heq_of_eq (union_sdiff_cancel_left hdisj))
  · intro ⟨T, A⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    obtain ⟨hTS, hAT⟩ := hp
    have hdisj_AB : Disjoint A (T \ A) := disjoint_sdiff_self_right
    have hC_eq : (S \ A) \ (T \ A) = S \ T := sdiff_sdiff_sdiff_cancel_right hAT
    have hSA_eq : S \ A = (T \ A) ∪ (S \ T) := by
      ext x; simp only [mem_sdiff, mem_union]; constructor
      · rintro ⟨hxS, hxA⟩; by_cases hxT : x ∈ T
        · exact Or.inl ⟨hxT, hxA⟩
        · exact Or.inr ⟨hxS, hxT⟩
      · rintro (⟨hxT, hxA⟩ | ⟨hxS, hxT⟩)
        · exact ⟨hTS hxT, hxA⟩
        · exact ⟨hxS, fun hxA ↦ hxT (hAT hxA)⟩
    have hdisj_BC : Disjoint (T \ A) (S \ T) :=
      disjoint_sdiff_self_right.mono_left sdiff_subset
    have hT_eq : T = A ∪ (T \ A) := (union_sdiff_of_subset hAT).symm
    have hcardT : T.card = A.card + (T \ A).card := by
      rw [← card_union_of_disjoint hdisj_AB, ← hT_eq]
    have hcardSA : (S \ A).card = (T \ A).card + (S \ T).card := by
      rw [← card_union_of_disjoint hdisj_BC, ← hSA_eq]
    have hinv1 : invCount (S \ T) T = invCount (S \ T) A + invCount (S \ T) (T \ A) := by
      rw [← invCount_union_right hdisj_AB, ← hT_eq]
    have hinv2 : invCount (S \ A) A = invCount (T \ A) A + invCount (S \ T) A := by
      rw [← invCount_union_left hdisj_BC, ← hSA_eq]
    dsimp only
    rw [hC_eq, mul_zpow_neg_mul_mul_zpow_neg, mul_zpow_neg_mul_mul_zpow_neg, ← pow_add,
      ← pow_add]
    congr 3
    · rw [hcardT, hcardSA]; ring
    · omega

private theorem rTensor_counitLinear_comp_comulLinear :
    LinearMap.rTensor (QExt K q n) (counitLinear q n) ∘ₗ comulLinear q n =
      TensorProduct.mk K K (QExt K q n) 1 := by
  refine hom_ext fun S ↦ ?_
  simp only [LinearMap.comp_apply, comulLinear_basisVec, map_sum, map_smul,
    LinearMap.rTensor_tmul, counitLinear_basisVec, TensorProduct.mk_apply]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro T _ hne; simp [hne]
  · intro hmem; exact absurd (mem_powerset.mpr (empty_subset S)) hmem

private theorem lTensor_counitLinear_comp_comulLinear :
    LinearMap.lTensor (QExt K q n) (counitLinear q n) ∘ₗ comulLinear q n =
      (TensorProduct.mk K (QExt K q n) K).flip 1 := by
  refine hom_ext fun S ↦ ?_
  simp only [LinearMap.comp_apply, comulLinear_basisVec, map_sum, map_smul,
    LinearMap.lTensor_tmul, counitLinear_basisVec, LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T hT hne
    have hsub : T ⊆ S := mem_powerset.mp hT
    have hne' : S \ T ≠ ∅ := by
      intro h; exact hne (Subset.antisymm hsub (sdiff_eq_empty_iff_subset.mp h))
    simp [hne']
  · intro hmem; exact absurd (mem_powerset.mpr Subset.rfl) hmem

/-- **Lemma 3.1.2 (`le:coalg`)**: the coassociative coalgebra structure of
$\bigwedge_q^\bullet \mathbb{C}_q^n$, with coproduct $\Delta = \bigoplus M'_{k,l}$
(`QExt.comul_basisVec`) and counit $x_S \mapsto \delta_{S, \emptyset}$ (`QExt.counit_basisVec`).
It is defined for every `q : K`; at $q = 0$ the negative powers of $-q$ are read with
$0^{-m} = 0$ for $m > 0$, and coassociativity still holds. -/
@[no_expose] instance : Coalgebra K (QExt K q n) where
  comul := comulLinear q n
  counit := counitLinear q n
  coassoc := comulLinear_coassoc
  rTensor_counit_comp_comul := rTensor_counitLinear_comp_comulLinear
  lTensor_counit_comp_comul := lTensor_counitLinear_comp_comulLinear

/-- **Lemma 3.1.2 (`le:coalg`)**: the coproduct of $x_S$ is
$\sum_{T \subseteq S} (-1)^{|T| |S \setminus T|} (-q)^{-\ell(S \setminus T, T)}
x_T \otimes x_{S \setminus T}$, the sum over $k + l = |S|$ of the terms of $M'_{k,l}(x_S)$. -/
theorem comul_basisVec (S : Finset (Fin n)) :
    Coalgebra.comul (R := K) (basisVec S : QExt K q n) =
      ∑ T ∈ S.powerset,
        ((-1 : K) ^ (T.card * (S \ T).card) * (-q) ^ (-(invCount (S \ T) T : ℤ))) •
          (basisVec T ⊗ₜ[K] basisVec (S \ T)) :=
  comulLinear_basisVec S

/-- The counit of $\bigwedge_q^\bullet \mathbb{C}_q^n$ sends $x_S$ to $1$ if $S = \emptyset$ and
to $0$ otherwise. -/
theorem counit_basisVec (S : Finset (Fin n)) :
    Coalgebra.counit (R := K) (basisVec S : QExt K q n) = if S = ∅ then 1 else 0 :=
  counitLinear_basisVec S

end QExt

/-! ### Action of $U_q(\mathfrak{sl}_n)$ on $\bigwedge_q^\bullet \mathbb{C}_q^n$ -/

/-! ### Action of $U_q(\mathfrak{sl}_n)$ on $\bigwedge_q^k \mathbb{C}_q^n$ -/

/-- Swap element `a` for `b` in a subset `S`. -/
def swapElem {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) : Finset (Fin n) :=
  insert b (S.erase a)

/-- Membership in `swapElem S a b`: either $x = b$, or $x \in S$ and $x \ne a$. -/
theorem swapElem_mem_iff {n : ℕ} {S : Finset (Fin n)} {a b x : Fin n} :
    x ∈ swapElem S a b ↔ x = b ∨ (x ≠ a ∧ x ∈ S) := by
  simp [swapElem, mem_insert, mem_erase]

/-- Swapping $a \in S$ for $b \notin S$ preserves the cardinality. -/
theorem card_swapElem {n : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ S) (hb : b ∉ S) : (swapElem S a b).card = S.card := by
  unfold swapElem
  have hnot : b ∉ S.erase a := fun h ↦ hb (mem_of_mem_erase h)
  rw [card_insert_of_notMem hnot, card_erase_of_mem ha]
  have hpos : 0 < S.card := card_pos.mpr ⟨a, ha⟩
  omega

/-- Swapping $a \in S$ for $b \notin S$ and then $b$ for $a$ recovers $S$. -/
theorem swapElem_swapElem {n : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ S) (hb : b ∉ S) : swapElem (swapElem S a b) b a = S := by
  ext x; simp only [swapElem_mem_iff]
  constructor
  · rintro (rfl | ⟨h1, rfl | ⟨_, hx⟩⟩)
    · exact ha
    · exact absurd rfl h1
    · exact hx
  · intro hx; by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr ⟨fun h ↦ hb (h ▸ hx), Or.inr ⟨hxa, hx⟩⟩

/-- Scalar weight of `uqSlK q i` ($K_i$) on `x_S`. -/
@[expose] def qExtKWeight (q : K) {n : ℕ} (i : Fin (n - 1)) (S : Finset (Fin n)) : K :=
  let a : Fin n := ⟨i.val, by omega⟩; let b : Fin n := ⟨i.val + 1, by omega⟩
  if a ∈ S ∧ b ∉ S then q else if b ∈ S ∧ a ∉ S then q⁻¹ else 1

namespace QExt

variable {q : K} {n : ℕ}

/-- The operator of $E_i$ on $\bigwedge_q^\bullet \mathbb{C}_q^n$: $x_S \mapsto
x_{S \setminus \{i + 1\} \cup \{i\}}$ if $i + 1 \in S$ and $i \notin S$, and $0$ otherwise. -/
private def actE (q : K) {n : ℕ} (i : Fin (n - 1)) : Module.End K (QExt K q n) :=
  (basis K q n).constr K fun S ↦
    if (⟨i.val + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S then
      basisVec (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)
    else 0

/-- The operator of $F_i$ on $\bigwedge_q^\bullet \mathbb{C}_q^n$: $x_S \mapsto
x_{S \setminus \{i\} \cup \{i + 1\}}$ if $i \in S$ and $i + 1 \notin S$, and $0$ otherwise. -/
private def actF (q : K) {n : ℕ} (i : Fin (n - 1)) : Module.End K (QExt K q n) :=
  (basis K q n).constr K fun S ↦
    if (⟨i.val, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val + 1, by omega⟩ : Fin n) ∉ S then
      basisVec (swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
    else 0

/-- The operator of $K_i$ on $\bigwedge_q^\bullet \mathbb{C}_q^n$: $x_S \mapsto$
`qExtKWeight q i S` $x_S$. -/
private def actK (q : K) {n : ℕ} (i : Fin (n - 1)) : Module.End K (QExt K q n) :=
  (basis K q n).constr K fun S ↦ qExtKWeight q i S • basisVec S

/-- The operator of $K_i^{-1}$ on $\bigwedge_q^\bullet \mathbb{C}_q^n$. -/
private def actKInv (q : K) {n : ℕ} (i : Fin (n - 1)) : Module.End K (QExt K q n) :=
  (basis K q n).constr K fun S ↦ qExtKWeight q⁻¹ i S • basisVec S

private theorem actE_basisVec (i : Fin (n - 1)) (S : Finset (Fin n)) :
    actE q i (basisVec S) =
      if (⟨i.val + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S then
        basisVec (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)
      else 0 :=
  constr_basisVec _ S

private theorem actF_basisVec (i : Fin (n - 1)) (S : Finset (Fin n)) :
    actF q i (basisVec S) =
      if (⟨i.val, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val + 1, by omega⟩ : Fin n) ∉ S then
        basisVec (swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
      else 0 :=
  constr_basisVec _ S

private theorem actK_basisVec (i : Fin (n - 1)) (S : Finset (Fin n)) :
    actK q i (basisVec S) = qExtKWeight q i S • basisVec S :=
  constr_basisVec _ S

private theorem actKInv_basisVec (i : Fin (n - 1)) (S : Finset (Fin n)) :
    actKInv q i (basisVec S) = qExtKWeight q⁻¹ i S • basisVec S :=
  constr_basisVec _ S

end QExt

private theorem qExtKWeight_mul_inv {q : K} (hq : q ≠ 0) {n : ℕ} (i : Fin (n - 1))
    (S : Finset (Fin n)) : qExtKWeight q i S * qExtKWeight q⁻¹ i S = 1 := by
  unfold qExtKWeight
  by_cases h1 : (⟨i.val, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val + 1, by omega⟩ : Fin n) ∉ S
  · simp [h1, mul_inv_cancel₀ hq]
  · by_cases h2 : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S
    · simp [h2, inv_mul_cancel₀ hq]
    · simp [h1, h2]

/-- The weight of $K_i$ is multiplicative on disjoint unions. -/
theorem qExtKWeight_union {q : K} (hq : q ≠ 0) {n : ℕ} (i : Fin (n - 1))
    {S T : Finset (Fin n)} (hST : Disjoint S T) :
    qExtKWeight q i S * qExtKWeight q i T = qExtKWeight q i (S ∪ T) := by
  unfold qExtKWeight
  set a : Fin n := ⟨i.val, by omega⟩; set b : Fin n := ⟨i.val + 1, by omega⟩
  have hda : a ∈ S → a ∉ T := fun h ↦ Finset.disjoint_left.mp hST h
  have hdb : b ∈ S → b ∉ T := fun h ↦ Finset.disjoint_left.mp hST h
  by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;>
    by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T <;>
    simp_all

private theorem qExtKWeight_swapE {q : K} (hq : q ≠ 0) {n : ℕ} (j i : Fin (n - 1))
    {S : Finset (Fin n)}
    (ha : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S) (hb : (⟨i.val, by omega⟩ : Fin n) ∉ S) :
    qExtKWeight q j (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) =
      q ^ (cartanEntry j i) * qExtKWeight q j S := by
  unfold qExtKWeight
  set S' := swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩
  have hmem : ∀ x : Fin n, x ∈ S' ↔
      x = ⟨i.val, by omega⟩ ∨ (x ≠ ⟨i.val + 1, by omega⟩ ∧ x ∈ S) := fun _ ↦ swapElem_mem_iff
  by_cases hji : j = i
  · subst hji
    rw [cartanEntry_self]
    have h1 : (⟨j.val, by omega⟩ : Fin n) ∈ S' := (hmem _).mpr (Or.inl rfl)
    have h2 : (⟨j.val + 1, by omega⟩ : Fin n) ∉ S' := by
      rw [hmem]; push Not
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, fun h ↦ absurd rfl h⟩
    simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, ha, hb,
      not_true_eq_false, zpow_two]
    field_simp [hq]
  · by_cases h1 : j.val + 1 = i.val
    · rw [cartanEntry_of_adj (Or.inl h1)]
      have hj_lt : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ ∧
          (⟨j.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ :=
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
         fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      have hjp1 : (⟨j.val + 1, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ := Fin.ext h1
      have hm1 : (⟨j.val, by omega⟩ : Fin n) ∈ S' ↔ (⟨j.val, by omega⟩ : Fin n) ∈ S := by
        rw [hmem]; simp [hj_lt.left, hj_lt.right]
      have hm2 : (⟨j.val + 1, by omega⟩ : Fin n) ∈ S' := by
        rw [hjp1]; exact (hmem _).mpr (Or.inl rfl)
      have hm2S : (⟨j.val + 1, by omega⟩ : Fin n) ∉ S := by rwa [hjp1]
      simp only [hm1, hm2, hm2S, not_false_eq_true, not_true_eq_false, and_false, and_true,
        false_and, ↓reduceIte, zpow_neg, zpow_one]
      by_cases hjm : (⟨j.val, by omega⟩ : Fin n) ∈ S <;> simp [hjm, inv_mul_cancel₀ hq]
    · by_cases h2 : i.val + 1 = j.val
      · rw [cartanEntry_of_adj (Or.inr h2)]
        have hjp1_gt : (⟨j.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ ∧
            (⟨j.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ :=
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
           fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        have hj_eq : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := Fin.ext h2.symm
        have hm1 : (⟨j.val, by omega⟩ : Fin n) ∉ S' := by
          rw [hj_eq, hmem]; push Not
          exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, fun h ↦ absurd rfl h⟩
        have hm1S : (⟨j.val, by omega⟩ : Fin n) ∈ S := by rwa [hj_eq]
        have hm2 : (⟨j.val + 1, by omega⟩ : Fin n) ∈ S' ↔ (⟨j.val + 1, by omega⟩ : Fin n) ∈ S := by
          rw [hmem]; simp [hjp1_gt.left, hjp1_gt.right]
        simp only [hm1, hm1S, hm2, not_false_eq_true, not_true_eq_false, and_false, false_and,
          and_true, ↓reduceIte, zpow_neg, zpow_one]
        by_cases hjm : (⟨j.val + 1, by omega⟩ : Fin n) ∈ S <;> simp [hjm, inv_mul_cancel₀ hq]
      · have hdist : j.val + 2 ≤ i.val ∨ i.val + 2 ≤ j.val := by
          have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
          omega
        rw [cartanEntry_of_dist hdist]
        have hdisj1 : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ ∧
            (⟨j.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ :=
          ⟨fun h ↦ hji (Fin.ext (by simpa using congrArg Fin.val h)),
           fun h ↦ h2 (by simpa using (congrArg Fin.val h).symm)⟩
        have hdisj2 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ ∧
            (⟨j.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ :=
          ⟨fun h ↦ h1 (by simpa using congrArg Fin.val h),
           fun h ↦ hji (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))⟩
        have hm1 : (⟨j.val, by omega⟩ : Fin n) ∈ S' ↔ (⟨j.val, by omega⟩ : Fin n) ∈ S := by
          rw [hmem]; simp [hdisj1.left, hdisj1.right]
        have hm2 : (⟨j.val + 1, by omega⟩ : Fin n) ∈ S' ↔ (⟨j.val + 1, by omega⟩ : Fin n) ∈ S := by
          rw [hmem]; simp [hdisj2.left, hdisj2.right]
        simp [hm1, hm2]

private theorem qExtKWeight_swapF {q : K} (hq : q ≠ 0) {n : ℕ} (j i : Fin (n - 1))
    {S : Finset (Fin n)}
    (ha : (⟨i.val, by omega⟩ : Fin n) ∈ S) (hb : (⟨i.val + 1, by omega⟩ : Fin n) ∉ S) :
    qExtKWeight q j (swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) =
      q ^ (-cartanEntry j i) * qExtKWeight q j S := by
  set S' := swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
  have ha' : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S' := swapElem_mem_iff.mpr (Or.inl rfl)
  have hb' : (⟨i.val, by omega⟩ : Fin n) ∉ S' := by
    rw [swapElem_mem_iff]; push Not
    exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, fun h ↦ absurd rfl h⟩
  have h := qExtKWeight_swapE hq j i ha' hb'
  rw [swapElem_swapElem ha hb] at h
  rw [h, ← mul_assoc, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, one_mul]

private theorem swapElem_comm_of_disjoint {n : ℕ} {S : Finset (Fin n)} {a b c d : Fin n}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    swapElem (swapElem S c d) a b = swapElem (swapElem S a b) c d := by
  ext x; simp only [swapElem_mem_iff]
  by_cases hxa : x = a <;> by_cases hxb : x = b <;>
    by_cases hxc : x = c <;> by_cases hxd : x = d <;> simp_all

private theorem qExtActKInv_mul_F {q : K} (hq : q ≠ 0) {n : ℕ} (i j : Fin (n - 1)) :
    QExt.actKInv q i * QExt.actF q j =
      (q ^ cartanEntry i j) • (QExt.actF q j * QExt.actKInv q i) :=
  QExt.hom_ext fun S ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.smul_apply,
      QExt.actKInv_basisVec, QExt.actF_basisVec]
    split_ifs with h
    · rw [map_smul, QExt.actKInv_basisVec, QExt.actF_basisVec]
      simp only [h, smul_smul]; congr 1
      rw [qExtKWeight_swapF (inv_ne_zero hq) i j h.left h.right, inv_zpow', neg_neg]
    · simp [QExt.actF_basisVec, h]

private theorem qExtActKInv_mul_E {q : K} (hq : q ≠ 0) {n : ℕ} (i j : Fin (n - 1)) :
    QExt.actKInv q i * QExt.actE q j =
      (q ^ (-cartanEntry i j)) • (QExt.actE q j * QExt.actKInv q i) :=
  QExt.hom_ext fun S ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.smul_apply,
      QExt.actKInv_basisVec, QExt.actE_basisVec]
    split_ifs with h
    · rw [map_smul, QExt.actKInv_basisVec, QExt.actE_basisVec]
      simp only [h, smul_smul]; congr 1
      rw [qExtKWeight_swapE (inv_ne_zero hq) i j h.left h.right, inv_zpow']
    · simp [QExt.actE_basisVec, h]

private theorem qExtActFE_same {q : K} (hq : q - q⁻¹ ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    QExt.actF q i * QExt.actE q i - QExt.actE q i * QExt.actF q i =
      (q - q⁻¹)⁻¹ • (QExt.actKInv q i - QExt.actK q i) :=
  QExt.hom_ext fun S ↦ by
    simp only [LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
      LinearMap.smul_apply, QExt.actF_basisVec, QExt.actE_basisVec, QExt.actKInv_basisVec,
      QExt.actK_basisVec]
    set a : Fin n := ⟨i.val, by omega⟩; set b : Fin n := ⟨i.val + 1, by omega⟩
    have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [ha, hb, qExtKWeight, a, b]
    · have ha' : a ∉ swapElem S a b := by rw [swapElem_mem_iff]; simp [hab]
      have hb' : b ∈ swapElem S a b := swapElem_mem_iff.mpr (Or.inl rfl)
      have hback : swapElem (swapElem S a b) b a = S := swapElem_swapElem ha hb
      simp only [ha, hb, not_false_eq_true, and_self, false_and, ↓reduceIte,
        QExt.actE_basisVec, ha', hb', map_zero, zero_sub, qExtKWeight, a, b, ← sub_smul, smul_smul]
      rw [hback, show (q - q⁻¹)⁻¹ * (q⁻¹ - q) = -1 by
        rw [← neg_sub q q⁻¹, mul_neg, inv_mul_cancel₀ hq], neg_one_smul]
    · have hb' : b ∉ swapElem S b a := by rw [swapElem_mem_iff]; simp [hab.symm]
      have ha' : a ∈ swapElem S b a := swapElem_mem_iff.mpr (Or.inl rfl)
      have hback : swapElem (swapElem S b a) a b = S := swapElem_swapElem hb ha
      simp only [ha, hb, not_false_eq_true, and_self, false_and, ↓reduceIte,
        QExt.actF_basisVec, ha', hb', map_zero, sub_zero, qExtKWeight, a, b, inv_inv,
        ← sub_smul, smul_smul]
      rw [hback, inv_mul_cancel₀ hq, one_smul]
    · simp [ha, hb, qExtKWeight, a, b]

private theorem qExtActFE_ne {q : K} {n : ℕ} (i j : Fin (n - 1)) (hij : i ≠ j) :
    QExt.actF q i * QExt.actE q j = QExt.actE q j * QExt.actF q i :=
  QExt.hom_ext fun S ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, QExt.actF_basisVec, QExt.actE_basisVec]
    set ai : Fin n := ⟨i.val, by omega⟩; set bi : Fin n := ⟨i.val + 1, by omega⟩
    set aj : Fin n := ⟨j.val, by omega⟩; set bj : Fin n := ⟨j.val + 1, by omega⟩
    have hne_a : ai ≠ aj := fun h ↦ hij (Fin.ext (by simpa [ai, aj] using congrArg Fin.val h))
    have hne_b : bi ≠ bj := fun h ↦ hij (Fin.ext (by
      have := congrArg Fin.val h; dsimp [bi, bj] at this; omega))
    have hne_i : ai ≠ bi := fun h ↦ by have := congrArg Fin.val h; dsimp [ai, bi] at this; omega
    have hne_j : aj ≠ bj := fun h ↦ by have := congrArg Fin.val h; dsimp [aj, bj] at this; omega
    by_cases h1 : bj ∈ S ∧ aj ∉ S <;> by_cases h2 : ai ∈ S ∧ bi ∉ S
    · by_cases hbiaj : bi = aj
      · have hc1 : ¬ (ai ∈ swapElem S bj aj ∧ bi ∉ swapElem S bj aj) := by
          rw [hbiaj]; exact fun hc ↦ hc.right (swapElem_mem_iff.mpr (Or.inl rfl))
        have hc2 : ¬ (bj ∈ swapElem S ai bi ∧ aj ∉ swapElem S ai bi) := by
          rw [← hbiaj]; exact fun hc ↦ hc.right (swapElem_mem_iff.mpr (Or.inl rfl))
        simp [h1, h2, hc1, hc2, QExt.actF_basisVec, QExt.actE_basisVec, ai, bi, aj, bj]
      · by_cases haibj : ai = bj
        · have hc1 : ¬ (ai ∈ swapElem S bj aj ∧ bi ∉ swapElem S bj aj) := by
            rw [haibj]; intro hc
            rcases swapElem_mem_iff.mp hc.left with heq | ⟨hne, _⟩
            · exact hne_j heq.symm
            · exact hne rfl
          have hc2 : ¬ (bj ∈ swapElem S ai bi ∧ aj ∉ swapElem S ai bi) := by
            rw [← haibj]; intro hc
            rcases swapElem_mem_iff.mp hc.left with heq | ⟨hne, _⟩
            · exact hne_i heq
            · exact hne rfl
          simp [h1, h2, hc1, hc2, QExt.actF_basisVec, QExt.actE_basisVec, ai, bi, aj, bj]
        · have hc1 : ai ∈ swapElem S bj aj ∧ bi ∉ swapElem S bj aj := by
            simp [swapElem_mem_iff, h2.left, h2.right, hne_a, hne_b, hbiaj, haibj]
          have hc2 : bj ∈ swapElem S ai bi ∧ aj ∉ swapElem S ai bi := by
            simp [swapElem_mem_iff, h1.left, h1.right, hne_a.symm, hne_b.symm,
              Ne.symm hbiaj, Ne.symm haibj]
          have hset := swapElem_comm_of_disjoint (S := S) haibj hne_a hne_b hbiaj
          simp [h1, h2, QExt.actF_basisVec, QExt.actE_basisVec, hc1, hc2, ai, bi, aj, bj, hset]
    · by_cases hc1 : ai ∈ swapElem S bj aj ∧ bi ∉ swapElem S bj aj
      · exfalso
        by_cases haibj : ai = bj
        · rw [haibj, swapElem_mem_iff] at hc1
          rcases hc1.left with heq | ⟨hne, _⟩
          · exact hne_j heq.symm
          · exact hne rfl
        · have haiS : ai ∈ S := by
            rcases swapElem_mem_iff.mp hc1.left with heq | ⟨_, h⟩
            · exact absurd heq hne_a
            · exact h
          have hbiS : bi ∈ S := by by_contra hbi; exact h2 ⟨haiS, hbi⟩
          exact hc1.right (swapElem_mem_iff.mpr (Or.inr ⟨hne_b, hbiS⟩))
      · simp [h1, h2, hc1, QExt.actF_basisVec, ai, bi, aj, bj]
    · by_cases hc2 : bj ∈ swapElem S ai bi ∧ aj ∉ swapElem S ai bi
      · exfalso
        have hbjS : bj ∈ S := by
          rcases swapElem_mem_iff.mp hc2.left with heq | ⟨_, h⟩
          · exact absurd heq.symm hne_b
          · exact h
        have hajS : aj ∈ S := by by_contra haj; exact h1 ⟨hbjS, haj⟩
        exact hc2.right (swapElem_mem_iff.mpr (Or.inr ⟨hne_a.symm, hajS⟩))
      · simp [h1, h2, hc2, QExt.actE_basisVec, ai, bi, aj, bj]
    · simp [h1, h2, ai, bi, aj, bj]

private theorem qExtActF_far_comm {q : K} {n : ℕ} (i j : Fin (n - 1))
    (hdist : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    QExt.actF q i * QExt.actF q j = QExt.actF q j * QExt.actF q i :=
  QExt.hom_ext fun S ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, QExt.actF_basisVec]
    set ai : Fin n := ⟨i.val, by omega⟩; set bi : Fin n := ⟨i.val + 1, by omega⟩
    set aj : Fin n := ⟨j.val, by omega⟩; set bj : Fin n := ⟨j.val + 1, by omega⟩
    have h1 : ai ≠ aj := fun h ↦ by have := congrArg Fin.val h; dsimp [ai, aj] at this; omega
    have h2 : ai ≠ bj := fun h ↦ by have := congrArg Fin.val h; dsimp [ai, bj] at this; omega
    have h3 : bi ≠ aj := fun h ↦ by have := congrArg Fin.val h; dsimp [bi, aj] at this; omega
    have h4 : bi ≠ bj := fun h ↦ by have := congrArg Fin.val h; dsimp [bi, bj] at this; omega
    by_cases hi : ai ∈ S ∧ bi ∉ S <;> by_cases hj : aj ∈ S ∧ bj ∉ S
    · have hi' : ai ∈ swapElem S aj bj ∧ bi ∉ swapElem S aj bj := by
        simp [swapElem_mem_iff, hi.left, hi.right, h1, h2, h3, h4]
      have hj' : aj ∈ swapElem S ai bi ∧ bj ∉ swapElem S ai bi := by
        simp [swapElem_mem_iff, hj.left, hj.right, h1.symm, h2.symm, h3.symm, h4.symm]
      have hset := swapElem_comm_of_disjoint (S := S) h1 h2 h3 h4
      simp [hi, hj, QExt.actF_basisVec, hi', hj', ai, bi, aj, bj, hset]
    · have hj' : ¬ (aj ∈ swapElem S ai bi ∧ bj ∉ swapElem S ai bi) := by
        simp [swapElem_mem_iff, hj, h1.symm, h2.symm, h3.symm, h4.symm]
      simp [hi, hj, hj', QExt.actF_basisVec, ai, bi, aj, bj]
    · have hi' : ¬ (ai ∈ swapElem S aj bj ∧ bi ∉ swapElem S aj bj) := by
        simp [swapElem_mem_iff, hi, h1, h2, h3, h4]
      simp [hi, hj, hi', QExt.actF_basisVec, ai, bi, aj, bj]
    · simp [hi, hj, ai, bi, aj, bj]

private theorem qExtActE_far_comm {q : K} {n : ℕ} (i j : Fin (n - 1))
    (hdist : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    QExt.actE q i * QExt.actE q j = QExt.actE q j * QExt.actE q i :=
  QExt.hom_ext fun S ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, QExt.actE_basisVec]
    set ai : Fin n := ⟨i.val, by omega⟩; set bi : Fin n := ⟨i.val + 1, by omega⟩
    set aj : Fin n := ⟨j.val, by omega⟩; set bj : Fin n := ⟨j.val + 1, by omega⟩
    have h1 : ai ≠ aj := fun h ↦ by have := congrArg Fin.val h; dsimp [ai, aj] at this; omega
    have h2 : ai ≠ bj := fun h ↦ by have := congrArg Fin.val h; dsimp [ai, bj] at this; omega
    have h3 : bi ≠ aj := fun h ↦ by have := congrArg Fin.val h; dsimp [bi, aj] at this; omega
    have h4 : bi ≠ bj := fun h ↦ by have := congrArg Fin.val h; dsimp [bi, bj] at this; omega
    by_cases hi : bi ∈ S ∧ ai ∉ S <;> by_cases hj : bj ∈ S ∧ aj ∉ S
    · have hi' : bi ∈ swapElem S bj aj ∧ ai ∉ swapElem S bj aj := by
        simp [swapElem_mem_iff, hi.left, hi.right, h1, h2, h3, h4]
      have hj' : bj ∈ swapElem S bi ai ∧ aj ∉ swapElem S bi ai := by
        simp [swapElem_mem_iff, hj.left, hj.right, h1.symm, h2.symm, h3.symm, h4.symm]
      have hset := swapElem_comm_of_disjoint (S := S) h4 h3 h2 h1
      simp [hi, hj, QExt.actE_basisVec, hi', hj', ai, bi, aj, bj, hset]
    · have hj' : ¬ (bj ∈ swapElem S bi ai ∧ aj ∉ swapElem S bi ai) := by
        simp [swapElem_mem_iff, hj, h1.symm, h2.symm, h3.symm, h4.symm]
      simp [hi, hj, hj', QExt.actE_basisVec, ai, bi, aj, bj]
    · have hi' : ¬ (bi ∈ swapElem S bj aj ∧ ai ∉ swapElem S bj aj) := by
        simp [swapElem_mem_iff, hi, h1, h2, h3, h4]
      simp [hi, hj, hi', QExt.actE_basisVec, ai, bi, aj, bj]
    · simp [hi, hj, ai, bi, aj, bj]

private theorem qExtActF_serre {q : K} {n : ℕ} (i j : Fin (n - 1))
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    QExt.actF q i * QExt.actF q i * QExt.actF q j -
      (q + q⁻¹) • (QExt.actF q i * QExt.actF q j * QExt.actF q i) +
      QExt.actF q j * (QExt.actF q i * QExt.actF q i) = 0 := by
  have hsq : QExt.actF q i * QExt.actF q i = 0 := QExt.hom_ext fun T ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply,
      QExt.actF_basisVec]
    split_ifs with h
    · rw [QExt.actF_basisVec]
      have hno : ¬ ((⟨i.val, by omega⟩ : Fin n) ∈
          swapElem T ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ∧
          (⟨i.val + 1, by omega⟩ : Fin n) ∉
          swapElem T ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) :=
        fun hc ↦ hc.right (swapElem_mem_iff.mpr (Or.inl rfl))
      simp [hno]
    · simp
  have htri : QExt.actF q i * QExt.actF q j * QExt.actF q i = 0 := QExt.hom_ext fun S ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply,
      QExt.actF_basisVec]
    split_ifs with h1
    · rw [QExt.actF_basisVec]; split_ifs with h2
      · rw [QExt.actF_basisVec]
        have hno : ¬ ((⟨i.val, by omega⟩ : Fin n) ∈
            swapElem (swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
              ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ ∧
            (⟨i.val + 1, by omega⟩ : Fin n) ∉
            swapElem (swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
              ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩) := by
          intro h3; rcases hadj with hlt | hgt
          · have hni : (⟨i.val, by omega⟩ : Fin n) ∉
                swapElem (swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
                  ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ := by
              rw [swapElem_mem_iff, swapElem_mem_iff]; push Not
              refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                fun _ ↦ ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                  fun h ↦ absurd rfl h⟩⟩
            exact hni h3.left
          · exact h3.right (by
              rw [swapElem_mem_iff, swapElem_mem_iff]
              exact Or.inr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                Or.inl rfl⟩)
        simp [hno]
      · simp
    · simp
  rw [hsq, htri, zero_mul, mul_zero, smul_zero, sub_zero, add_zero]

private theorem qExtActE_serre {q : K} {n : ℕ} (i j : Fin (n - 1))
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    QExt.actE q i * QExt.actE q i * QExt.actE q j -
      (q + q⁻¹) • (QExt.actE q i * QExt.actE q j * QExt.actE q i) +
      QExt.actE q j * (QExt.actE q i * QExt.actE q i) = 0 := by
  have hsq : QExt.actE q i * QExt.actE q i = 0 := QExt.hom_ext fun T ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply,
      QExt.actE_basisVec]
    split_ifs with h
    · rw [QExt.actE_basisVec]
      have hno : ¬ ((⟨i.val + 1, by omega⟩ : Fin n) ∈
          swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ ∧
          (⟨i.val, by omega⟩ : Fin n) ∉
          swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) :=
        fun hc ↦ hc.right (swapElem_mem_iff.mpr (Or.inl rfl))
      simp [hno]
    · simp
  have htri : QExt.actE q i * QExt.actE q j * QExt.actE q i = 0 := QExt.hom_ext fun S ↦ by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply,
      QExt.actE_basisVec]
    split_ifs with h1
    · rw [QExt.actE_basisVec]; split_ifs with h2
      · rw [QExt.actE_basisVec]
        have hno : ¬ ((⟨i.val + 1, by omega⟩ : Fin n) ∈
            swapElem (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)
              ⟨j.val + 1, by omega⟩ ⟨j.val, by omega⟩ ∧
            (⟨i.val, by omega⟩ : Fin n) ∉
            swapElem (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)
              ⟨j.val + 1, by omega⟩ ⟨j.val, by omega⟩) := by
          intro h3; rcases hadj with hlt | hgt
          · exact h3.right (by
              rw [swapElem_mem_iff, swapElem_mem_iff]
              exact Or.inr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                Or.inl rfl⟩)
          · have hnbi : (⟨i.val + 1, by omega⟩ : Fin n) ∉
                swapElem (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)
                  ⟨j.val + 1, by omega⟩ ⟨j.val, by omega⟩ := by
              rw [swapElem_mem_iff, swapElem_mem_iff]; push Not
              refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                fun _ ↦ ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                  fun h ↦ absurd rfl h⟩⟩
            exact hnbi h3.left
        simp [hno]
      · simp
    · simp
  rw [hsq, htri, zero_mul, mul_zero, smul_zero, sub_zero, add_zero]

namespace QExt

variable {q : K} {n : ℕ}

/-- The representation of $U_q(\mathfrak{sl}_n)$ on $\bigwedge_q^\bullet \mathbb{C}_q^n$ for
$q - q^{-1} \ne 0$, in which the generators act by `actE`, `actF`, `actK` and `actKInv`. -/
private def genericAlgHom {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    UqSl K q n →ₐ[K] Module.End K (QExt K q n) :=
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  liftTypeA (actF q) (actE q) (actKInv q) (actK q)
    (fun i ↦ hom_ext fun S ↦ by
      simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.one_eq_id,
        LinearMap.id_apply, actKInv_basisVec, actK_basisVec, map_smul, smul_smul]
      rw [qExtKWeight_mul_inv hq0 i S, one_smul])
    (fun i ↦ hom_ext fun S ↦ by
      simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.one_eq_id,
        LinearMap.id_apply, actKInv_basisVec, actK_basisVec, map_smul, smul_smul]
      rw [mul_comm, qExtKWeight_mul_inv hq0 i S, one_smul])
    (fun i j ↦ hom_ext fun S ↦ by
      simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, actKInv_basisVec,
        map_smul, smul_smul, mul_comm])
    (qExtActKInv_mul_F hq0) (qExtActKInv_mul_E hq0) (qExtActFE_same hq) qExtActFE_ne
    qExtActF_far_comm qExtActE_far_comm qExtActF_serre qExtActE_serre

end QExt

open scoped Classical in
/-- The representation of $U_q(\mathfrak{sl}_n)$ on $\bigwedge_q^\bullet \mathbb{C}_q^n$ (§3.1).
For $q - q^{-1} \ne 0$ the generators act on the basis vectors $x_S$ by the formulas of
`QExt.uqSlE_smul_basisVec`, `QExt.uqSlF_smul_basisVec` and `QExt.uqSlK_smul_basisVec`.

These operators satisfy the relations of `UqSl K q n` only for $q - q^{-1} \ne 0$: at $q = 0$ the
operators of $K_i$ and $K_i^{-1}$ are not inverse to each other, and at $q = \pm 1$ the relation
of `UqSl K q n` reads $[E_i, F_i] = 0$, which fails on $x_S$ for $i \in S$, $i + 1 \notin S$. For
$q - q^{-1} = 0$ the algebra acts instead through its counit (`QExt.smul_eq_counit_smul`), so
that the module is defined for every `q`. -/
def qExtAlgHom (q : K) (n : ℕ) : UqSl K q n →ₐ[K] Module.End K (QExt K q n) :=
  if hq : q - q⁻¹ ≠ 0 then QExt.genericAlgHom hq n
  else (Algebra.ofId K (Module.End K (QExt K q n))).comp (Bialgebra.counitAlgHom K (UqSl K q n))

namespace QExt

variable {q : K} {n : ℕ}

private theorem qExtAlgHom_of_ne (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    qExtAlgHom q n = genericAlgHom hq n := by
  simp [qExtAlgHom, hq]

private theorem qExtAlgHom_of_eq (hq : q - q⁻¹ = 0) (n : ℕ) (a : UqSl K q n) :
    qExtAlgHom q n a = Coalgebra.counit (R := K) a • (1 : Module.End K (QExt K q n)) := by
  simp [qExtAlgHom, hq, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

/-- The action of $U_q(\mathfrak{sl}_n)$ on $\bigwedge_q^\bullet \mathbb{C}_q^n$ (§3.1). -/
instance : Module (UqSl K q n) (QExt K q n) where
  smul a x := qExtAlgHom q n a x
  one_smul x := congrArg (· x) (map_one (qExtAlgHom q n))
  mul_smul a b x := congrArg (· x) (map_mul (qExtAlgHom q n) a b)
  smul_zero a := map_zero (qExtAlgHom q n a)
  smul_add a x y := map_add (qExtAlgHom q n a) x y
  add_smul a b x := congrArg (· x) (map_add (qExtAlgHom q n) a b)
  zero_smul x := congrArg (· x) (map_zero (qExtAlgHom q n))

/-- The action of $U_q(\mathfrak{sl}_n)$ on $\bigwedge_q^\bullet \mathbb{C}_q^n$ is
$K$-linear. -/
instance : IsScalarTower K (UqSl K q n) (QExt K q n) where
  smul_assoc r a x := congrArg (· x) (map_smul (qExtAlgHom q n) r a)

private theorem smul_def (a : UqSl K q n) (x : QExt K q n) : a • x = qExtAlgHom q n a x := rfl

/-- For $q - q^{-1} = 0$ the algebra `UqSl K q n` acts on $\bigwedge_q^\bullet \mathbb{C}_q^n$
through its counit. -/
theorem smul_eq_counit_smul (hq : q - q⁻¹ = 0) (a : UqSl K q n) (x : QExt K q n) :
    a • x = Coalgebra.counit (R := K) a • x :=
  congrArg (· x) (qExtAlgHom_of_eq hq n a)

/-- $E_i x_S = x_{S \setminus \{i+1\} \cup \{i\}}$ if $i + 1 \in S$ and $i \notin S$, else
$0$. -/
theorem uqSlE_smul_basisVec (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (S : Finset (Fin n)) :
    uqSlE q i • (basisVec S : QExt K q n) =
      if (⟨i.val + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S then
        basisVec (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)
      else 0 := by
  rw [smul_def, qExtAlgHom_of_ne hq, genericAlgHom, uqSlE, liftTypeA_f, actE_basisVec]

/-- $F_i x_S = x_{S \setminus \{i\} \cup \{i+1\}}$ if $i \in S$ and $i + 1 \notin S$, else
$0$. -/
theorem uqSlF_smul_basisVec (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (S : Finset (Fin n)) :
    uqSlF q i • (basisVec S : QExt K q n) =
      if (⟨i.val, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val + 1, by omega⟩ : Fin n) ∉ S then
        basisVec (swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
      else 0 := by
  rw [smul_def, qExtAlgHom_of_ne hq, genericAlgHom, uqSlF, liftTypeA_e, actF_basisVec]

/-- $K_i$ acts on $x_S$ by the scalar `qExtKWeight q i S`. -/
theorem uqSlK_smul_basisVec (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (S : Finset (Fin n)) :
    uqSlK q i • (basisVec S : QExt K q n) = qExtKWeight q i S • basisVec S := by
  rw [smul_def, qExtAlgHom_of_ne hq, genericAlgHom, uqSlK, liftTypeA_kInv, actK_basisVec]

/-- $K_i^{-1}$ acts on $x_S$ by the scalar `qExtKWeight q⁻¹ i S`. -/
theorem uqSlKInv_smul_basisVec (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (S : Finset (Fin n)) :
    uqSlKInv q i • (basisVec S : QExt K q n) = qExtKWeight q⁻¹ i S • basisVec S := by
  rw [smul_def, qExtAlgHom_of_ne hq, genericAlgHom, uqSlKInv, liftTypeA_k, actKInv_basisVec]

/-- $K_j^m$ acts on $x_S$ by $q^{m([j \in S] - [j + 1 \in S])}$. -/
private theorem uqSlK_pow_smul_basisVec (hq : q - q⁻¹ ≠ 0) (S : Finset (Fin n)) (j : Fin (n - 1))
    (m : ℕ) :
    uqSlK q j ^ m • basisVec (q := q) S =
      q ^ ((m : ℤ) * ((if (⟨j.val, by omega⟩ : Fin n) ∈ S then 1 else 0) -
        (if (⟨j.val + 1, by omega⟩ : Fin n) ∈ S then 1 else 0))) • basisVec S := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, smul_comm, uqSlK_smul_basisVec hq, smul_smul]
    congr 1
    unfold qExtKWeight
    by_cases ha : (⟨j.val, by omega⟩ : Fin n) ∈ S <;>
      by_cases hb : (⟨j.val + 1, by omega⟩ : Fin n) ∈ S
    · simp [ha, hb]
    · simp only [ha, hb, not_false_eq_true, and_self, ↓reduceIte, sub_zero, mul_one]
      rw [show q ^ (m : ℤ) * q = q ^ (m : ℤ) * q ^ (1 : ℤ) by rw [zpow_one], ← zpow_add₀ hq0]
      push_cast; rfl
    · simp only [ha, hb, not_false_eq_true, and_self, false_and, ↓reduceIte,
        zero_sub, mul_neg, mul_one]
      rw [← zpow_neg_one, ← zpow_add₀ hq0]; congr 1; push_cast; ring
    · simp [ha, hb]

/-- The coefficients of $2\rho = \sum_j j(n - j) \alpha_j$ telescope:
$\langle 2\rho, \varepsilon_r \rangle = n + 1 - 2r$ for $1 \le r \le n$, summed over
$r \in S$. -/
private theorem sum_twoRhoCoeff_mul_indicator_sub (S : Finset (Fin n)) :
    ∑ j : Fin (n - 1), (twoRhoCoeff n j : ℤ) *
        ((if (⟨j.val, by omega⟩ : Fin n) ∈ S then 1 else 0) -
         (if (⟨j.val + 1, by omega⟩ : Fin n) ∈ S then 1 else 0)) =
      ∑ r ∈ S, ((n : ℤ) - 1 - 2 * (r.val : ℤ)) := by
  rw [show ∑ r ∈ S, ((n : ℤ) - 1 - 2 * (r.val : ℤ)) =
    ∑ r : Fin n, if r ∈ S then (n : ℤ) - 1 - 2 * (r.val : ℤ) else 0 by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]]
  cases n with
  | zero => simp
  | succ m =>
    have hcoeff : ∀ r : Fin (m + 1),
        (if h : r.val < m then (twoRhoCoeff (m + 1) ⟨r.val, h⟩ : ℤ) else 0) -
        (if h : 0 < r.val then (twoRhoCoeff (m + 1) ⟨r.val - 1, by omega⟩ : ℤ) else 0) =
          ((m + 1 : ℕ) : ℤ) - 1 - 2 * (r.val : ℤ) := by
      intro r; unfold twoRhoCoeff; split_ifs with hlt hpos
      · simp only [Nat.add_sub_cancel]
        zify [(by omega : r.val ≤ m), (by omega : r.val - 1 ≤ m),
          (by omega : 1 ≤ r.val)]; ring
      · have hr0 : r.val = 0 := by omega
        simp [hr0]
      · have hrm : r.val = m := by omega
        simp only [Nat.add_sub_cancel]
        zify [show r.val - 1 ≤ m by omega, show 1 ≤ r.val by omega]; rw [hrm]; ring
      · have hr0 : r.val = 0 := by omega
        have hrm : m = 0 := by omega
        simp [hr0, hrm]
    simp_rw [mul_sub, sum_sub_distrib]
    have hs1 : ∑ j : Fin (m + 1 - 1), (twoRhoCoeff (m + 1) j : ℤ) *
        (if (⟨j.val, by omega⟩ : Fin (m + 1)) ∈ S then 1 else 0) =
        ∑ r : Fin (m + 1),
          (if h : r.val < m then (twoRhoCoeff (m + 1) ⟨r.val, h⟩ : ℤ) else 0) *
            (if r ∈ S then 1 else 0) := by
      rw [Fin.sum_univ_castSucc]
      have hlast :
          (if h : (Fin.last m).val < m then (twoRhoCoeff (m + 1) ⟨_, h⟩ : ℤ) else 0) = 0 := by
        simp
      rw [hlast, zero_mul, add_zero]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_castSucc, show j.val < m from j.isLt, ↓reduceDIte]; rfl
    have hs2 : ∑ j : Fin (m + 1 - 1), (twoRhoCoeff (m + 1) j : ℤ) *
        (if (⟨j.val + 1, by omega⟩ : Fin (m + 1)) ∈ S then 1 else 0) =
        ∑ r : Fin (m + 1),
          (if h : 0 < r.val then (twoRhoCoeff (m + 1) ⟨r.val - 1, by omega⟩ : ℤ) else 0) *
            (if r ∈ S then 1 else 0) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]; rfl
    rw [hs1, hs2, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← sub_mul, hcoeff r]; split_ifs <;> simp

/-- `ℓ(S, T)` as a sum over `r ∈ T` of the number of `i ∈ S` with `i < r`. -/
private theorem invCount_eq_sum_right (S T : Finset (Fin n)) :
    invCount S T = ∑ r ∈ T, (S.filter fun i ↦ i < r).card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show insert a s = s ∪ {a} by ext x; simp,
      invCount_union_right (disjoint_singleton_right.mpr ha), ih,
      sum_union (disjoint_singleton_right.mpr ha), sum_singleton, invCount_singleton_right]

/-- For a subset $S$ of $\{1, \dots, n\}$,
$\sum_{r \in S} (n + 1 - 2r) = \ell(S, S^c) - \ell(S^c, S) = 2 \ell(S, S^c) - k(n - k)$:
each $r \in S$ contributes the number of elements above it minus the number below it. -/
private theorem sum_sub_two_mul_eq_invCount (S : Finset (Fin n)) :
    ∑ r ∈ S, ((n : ℤ) - 1 - 2 * (r.val : ℤ)) =
      2 * (invCount S (univ \ S) : ℤ) - (S.card : ℤ) * ((n : ℤ) - S.card) := by
  have hsum1 : ∑ r ∈ S, ((n - 1 - r.val : ℕ) : ℤ) =
      (invCount S (univ \ S) : ℤ) + (invCount S S : ℤ) := by
    rw [← Nat.cast_add, ← invCount_union_right disjoint_sdiff_self_left,
      sdiff_union_of_subset (subset_univ _), invCount_eq_sum, Nat.cast_sum]
    refine sum_congr rfl fun r _ ↦ congrArg Nat.cast ?_
    rw [filter_lt_eq_Ioi, Fin.card_Ioi]
  have hsum2 : ∑ r ∈ S, (r.val : ℤ) =
      (invCount (univ \ S) S : ℤ) + (invCount S S : ℤ) := by
    rw [← Nat.cast_add, ← invCount_union_left disjoint_sdiff_self_left,
      sdiff_union_of_subset (subset_univ _), invCount_eq_sum_right, Nat.cast_sum]
    refine sum_congr rfl fun r _ ↦ congrArg Nat.cast ?_
    rw [filter_gt_eq_Iio, Fin.card_Iio]
  have hsub_sum : ∑ r ∈ S, ((n : ℤ) - 1 - 2 * (r.val : ℤ)) =
      (∑ r ∈ S, ((n - 1 - r.val : ℕ) : ℤ)) - ∑ r ∈ S, (r.val : ℤ) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    have hr := r.isLt; omega
  have hkn : S.card ≤ n := (card_le_univ S).trans (by rw [Fintype.card_fin])
  have hswap := congrArg (Nat.cast (R := ℤ))
    (invCount_add_swap (S := S) (T := univ \ S) disjoint_sdiff_self_right)
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hswap
  push_cast [Nat.cast_sub hkn] at hswap
  rw [hsub_sum, hsum1, hsum2]
  linarith

/-- Action of $K_{2\rho}$ on a basis vector $x_S$:
$K_{2\rho} \cdot x_S = q^{2\ell(S, S^c) - |S|(n-|S|)} x_S$. -/
theorem pivotalUnit_smul_basisVec (hq : q - q⁻¹ ≠ 0) (S : Finset (Fin n)) :
    (pivotalUnit q n : UqSl K q n) • basisVec (q := q) S =
      q ^ (2 * (invCount S (univ \ S) : ℤ) - (S.card : ℤ) * ((n : ℤ) - S.card)) • basisVec S := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  have hprod : ∀ L : List (Fin (n - 1)),
      (L.map fun j ↦ uqSlK q j ^ twoRhoCoeff n j).prod • basisVec (q := q) S =
        q ^ (L.map fun j ↦ (twoRhoCoeff n j : ℤ) *
          ((if (⟨j.val, by omega⟩ : Fin n) ∈ S then 1 else 0) -
           (if (⟨j.val + 1, by omega⟩ : Fin n) ∈ S then 1 else 0))).sum • basisVec S := by
    intro L
    induction L with
    | nil => simp
    | cons j L ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, mul_smul, ih, smul_comm,
        uqSlK_pow_smul_basisVec hq, smul_smul, ← zpow_add₀ hq0, add_comm]
  rw [pivotalUnit_val, hprod, ← Fin.sum_univ_def, sum_twoRhoCoeff_mul_indicator_sub,
    sum_sub_two_mul_eq_invCount]

/-- Action of $K_{2\rho}^{-1}$ on a basis vector $x_S$,
used in §3.2 to evaluate the cup in the proof of relation (2.5):
$K_{2\rho}^{-1} \cdot x_S = q^{|S|(n-|S|) - 2\ell(S, S^c)} x_S$. -/
theorem pivotalUnit_inv_smul_basisVec (hq : q - q⁻¹ ≠ 0) (S : Finset (Fin n)) :
    ((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ).val • basisVec (q := q) S =
      q ^ ((S.card : ℤ) * ((n : ℤ) - S.card) - 2 * (invCount S (univ \ S) : ℤ)) • basisVec S := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [← neg_sub, zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ hq0), smul_comm,
    ← pivotalUnit_smul_basisVec hq, ← mul_smul, Units.inv_mul, one_smul]

end QExt

end QuantumExteriorAlgebra

end Papers.arxiv_1210_6437
