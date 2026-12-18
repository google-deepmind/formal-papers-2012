/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumExterior

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The quantum exterior algebra as a module algebra and module coalgebra

The product and the coproduct of the quantum exterior algebra
$\bigwedge_q^\bullet \mathbb{C}_q^n$ are maps of $U_q(\mathfrak{sl}_n)$-modules: this is the
content of **Lemma 3.1.1 (`lem:slnmaps`)** of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`,
§3.1) for the maps $M_{k,l}$ and $M'_{k,l}$, proved once on the whole algebra.
- `QExt.mulHom q n`: the product $\bigwedge_q^\bullet \otimes \bigwedge_q^\bullet \to
  \bigwedge_q^\bullet$ as a map of $U_q(\mathfrak{sl}_n)$-modules.
- `QExt.comulHom q n`: the coproduct $\bigwedge_q^\bullet \to \bigwedge_q^\bullet \otimes
  \bigwedge_q^\bullet$ as a map of $U_q(\mathfrak{sl}_n)$-modules.

The tensor product of modules is `BialgebraModule.Tensor`, on which `UqSl K q n` acts through its
coproduct (3.1): $\Delta(E_i) = E_i \otimes K_i + 1 \otimes E_i$,
$\Delta(F_i) = F_i \otimes 1 + K_i^{-1} \otimes F_i$, $\Delta(K_i) = K_i \otimes K_i$.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

section GeneratingMapsMul

variable {K : Type*} [Field K] {q : K}

/-! ### Shared inversion and extensionality helpers -/

/-- Adjacent swap `i+1 ↦ i` on the left changes `ℓ(S, T)` by `1` if `i+1 ∈ T`, else `0`. -/
theorem invCount_swapElem_adj_left {n : ℕ} (i : Fin (n - 1))
    {S T : Finset (Fin n)}
    (ha : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S) (hb : (⟨i.val, by omega⟩ : Fin n) ∉ S) :
    (invCount (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) T : ℤ) - (invCount S T : ℤ) =
      (if (⟨i.val + 1, by omega⟩ : Fin n) ∈ T then 1 else 0) := by
  set a : Fin n := ⟨i.val + 1, by omega⟩
  set b : Fin n := ⟨i.val, by omega⟩
  have hba : b < a := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)
  have hS : S = S.erase a ∪ {a} := by
    ext x; simp only [mem_union, mem_erase, mem_singleton]; by_cases h : x = a <;> simp [h, ha]
  have hS' : swapElem S a b = S.erase a ∪ {b} := by
    ext x; simp only [swapElem_mem_iff, mem_union, mem_erase, mem_singleton]; tauto
  have hd1 : Disjoint (S.erase a) {a} := by simp
  have hd2 : Disjoint (S.erase a) {b} := by
    rw [disjoint_singleton_right]; exact fun h ↦ hb (mem_of_mem_erase h)
  have h1 := invCount_union_left (T := T) hd2; rw [← hS'] at h1
  have h2 := invCount_union_left (T := T) hd1; rw [← hS] at h2
  rw [h1, h2]
  push_cast
  have hsing : invCount {b} T = invCount {a} T + if a ∈ T then 1 else 0 := by
    rw [invCount_singleton_left, invCount_singleton_left]
    by_cases haT : a ∈ T
    · simp only [haT, ↓reduceIte]
      have hfil : T.filter (fun j ↦ b < j) = insert a (T.filter (fun j ↦ a < j)) := by
        ext x; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hxT, hbx⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · right; refine ⟨hxT, Fin.mk_lt_mk.mpr ?_⟩
            have h1 : b.val < x.val := hbx
            have h2 : x.val ≠ a.val := fun h ↦ hxa (Fin.ext h)
            dsimp [a, b] at h1 h2 ⊢; omega
        · rintro (rfl | ⟨hxT, hax⟩)
          · exact ⟨haT, hba⟩
          · exact ⟨hxT, lt_trans hba hax⟩
      rw [hfil, card_insert_of_notMem]; simp
    · simp only [haT, ↓reduceIte, add_zero]
      congr 1; ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hxT, hbx⟩
        refine ⟨hxT, Fin.mk_lt_mk.mpr ?_⟩
        have hne : x ≠ a := fun h ↦ haT (h ▸ hxT)
        have h1 : b.val < x.val := hbx
        have h2 : x.val ≠ a.val := fun h ↦ hne (Fin.ext h)
        dsimp [a, b] at h1 h2 ⊢; omega
      · rintro ⟨hxT, hax⟩; exact ⟨hxT, lt_trans hba hax⟩
  rw [hsing]; push_cast; ring

/-- Adjacent swap `i+1 ↦ i` on the right changes `ℓ(S, T)` by `-1` if `i ∈ S`, else `0`. -/
theorem invCount_swapElem_adj_right {n : ℕ} (i : Fin (n - 1))
    {S T : Finset (Fin n)}
    (ha : (⟨i.val + 1, by omega⟩ : Fin n) ∈ T) (hb : (⟨i.val, by omega⟩ : Fin n) ∉ T) :
    (invCount S (swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) : ℤ) - (invCount S T : ℤ) =
      -(if (⟨i.val, by omega⟩ : Fin n) ∈ S then 1 else 0) := by
  set a : Fin n := ⟨i.val + 1, by omega⟩
  set b : Fin n := ⟨i.val, by omega⟩
  have hba : b < a := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)
  have hT : T = T.erase a ∪ {a} := by
    ext x; simp only [mem_union, mem_erase, mem_singleton]; by_cases h : x = a <;> simp [h, ha]
  have hT' : swapElem T a b = T.erase a ∪ {b} := by
    ext x; simp only [swapElem_mem_iff, mem_union, mem_erase, mem_singleton]; tauto
  have hd1 : Disjoint (T.erase a) {a} := by simp
  have hd2 : Disjoint (T.erase a) {b} := by
    rw [disjoint_singleton_right]; exact fun h ↦ hb (mem_of_mem_erase h)
  have h1 := invCount_union_right (S := S) hd2; rw [← hT'] at h1
  have h2 := invCount_union_right (S := S) hd1; rw [← hT] at h2
  rw [h1, h2]
  push_cast
  have hsing : invCount S {a} = invCount S {b} + if b ∈ S then 1 else 0 := by
    rw [invCount_singleton_right, invCount_singleton_right]
    by_cases hbS : b ∈ S
    · simp only [hbS, ↓reduceIte]
      have hfil : S.filter (fun j ↦ j < a) = insert b (S.filter (fun j ↦ j < b)) := by
        ext x; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hxS, hxa⟩
          by_cases hxb : x = b
          · exact Or.inl hxb
          · right; refine ⟨hxS, Fin.mk_lt_mk.mpr ?_⟩
            have h1 : x.val < a.val := hxa
            have h2 : x.val ≠ b.val := fun h ↦ hxb (Fin.ext h)
            dsimp [a, b] at h1 h2 ⊢; omega
        · rintro (rfl | ⟨hxS, hxb⟩)
          · exact ⟨hbS, hba⟩
          · exact ⟨hxS, lt_trans hxb hba⟩
      rw [hfil, card_insert_of_notMem]; simp
    · simp only [hbS, ↓reduceIte, add_zero]
      congr 1; ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hxS, hxa⟩
        refine ⟨hxS, Fin.mk_lt_mk.mpr ?_⟩
        have hne : x ≠ b := fun h ↦ hbS (h ▸ hxS)
        have h1 : x.val < a.val := hxa
        have h2 : x.val ≠ b.val := fun h ↦ hne (Fin.ext h)
        dsimp [a, b] at h1 h2 ⊢; omega
      · rintro ⟨hxS, hxb⟩; exact ⟨hxS, lt_trans hxb hba⟩
  rw [hsing]; push_cast; ring

/-- Adjacent swap `i ↦ i+1` on the left changes `ℓ(S, T)` by `-1` if `i+1 ∈ T`, else `0`. -/
theorem invCount_swapElem_adj_F_left {n : ℕ} (i : Fin (n - 1))
    {S T : Finset (Fin n)}
    (ha : (⟨i.val, by omega⟩ : Fin n) ∈ S) (hb : (⟨i.val + 1, by omega⟩ : Fin n) ∉ S) :
    (invCount (swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) T : ℤ) - (invCount S T : ℤ) =
      -(if (⟨i.val + 1, by omega⟩ : Fin n) ∈ T then 1 else 0) := by
  set S' := swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
  have ha' : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S' := swapElem_mem_iff.mpr (Or.inl rfl)
  have hb' : (⟨i.val, by omega⟩ : Fin n) ∉ S' := by
    rw [swapElem_mem_iff]; push Not
    exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, fun h ↦ absurd rfl h⟩
  have h := invCount_swapElem_adj_left i (T := T) ha' hb'
  rw [swapElem_swapElem ha hb] at h; linarith

/-- Adjacent swap `i ↦ i+1` on the right changes `ℓ(S, T)` by `1` if `i ∈ S`, else `0`. -/
theorem invCount_swapElem_adj_F_right {n : ℕ} (i : Fin (n - 1))
    {S T : Finset (Fin n)}
    (ha : (⟨i.val, by omega⟩ : Fin n) ∈ T) (hb : (⟨i.val + 1, by omega⟩ : Fin n) ∉ T) :
    (invCount S (swapElem T ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) : ℤ) - (invCount S T : ℤ) =
      (if (⟨i.val, by omega⟩ : Fin n) ∈ S then 1 else 0) := by
  set T' := swapElem T ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
  have ha' : (⟨i.val + 1, by omega⟩ : Fin n) ∈ T' := swapElem_mem_iff.mpr (Or.inl rfl)
  have hb' : (⟨i.val, by omega⟩ : Fin n) ∉ T' := by
    rw [swapElem_mem_iff]; push Not
    exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, fun h ↦ absurd rfl h⟩
  have h := invCount_swapElem_adj_right i (S := S) ha' hb'
  rw [swapElem_swapElem ha hb] at h; linarith

/-- A `K`-linear map between `UqSl K q n`-modules is `UqSl K q n`-linear if it intertwines
`uqSlE`, `uqSlF`, `uqSlK`, and `uqSlKInv`. -/
theorem uqSl_linear_of_generators {q : K} {n : ℕ}
    {V W : Type*} [AddCommGroup V] [Module K V] [Module (UqSl K q n) V]
    [IsScalarTower K (UqSl K q n) V]
    [AddCommGroup W] [Module K W] [Module (UqSl K q n) W]
    [IsScalarTower K (UqSl K q n) W]
    (φ : V →ₗ[K] W)
    (hE : ∀ i v, φ (uqSlE (n := n) q i • v) = uqSlE (n := n) q i • φ v)
    (hF : ∀ i v, φ (uqSlF (n := n) q i • v) = uqSlF (n := n) q i • φ v)
    (hK : ∀ i v, φ (uqSlK (n := n) q i • v) = uqSlK (n := n) q i • φ v)
    (hKI : ∀ i v, φ (uqSlKInv (n := n) q i • v) = uqSlKInv (n := n) q i • φ v) :
    ∀ (a : UqSl K q n) (v : V), φ (a • v) = a • φ v := by
  intro a
  induction a using PaperLib.DrinfeldJimbo.induction with
  | algebraMap_mem r => intro v; rw [algebraMap_smul, algebraMap_smul, map_smul]
  | e_mem i => exact hF i
  | f_mem i => exact hE i
  | k_mem i => exact hKI i
  | kInv_mem i => exact hK i
  | add_mem hx hy => intro v; rw [add_smul, map_add, hx, hy, add_smul]
  | mul_mem hx hy => intro v; rw [mul_smul, hx, hy, mul_smul]

/-! ### Modules on which a bialgebra acts through its counit -/

section CounitAction

variable (R H : Type*) [CommRing R] [Ring H] [Bialgebra R H]

/-- A module over a bialgebra `H` on which `H` acts through its counit: $h m = \epsilon(h) m$. -/
@[expose] def IsCounitAction (M : Type*) [AddCommGroup M] [Module R M] [Module H M] : Prop :=
  ∀ (h : H) (m : M), h • m = Coalgebra.counit (R := R) h • m

variable {R H} {M N : Type*} [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
  [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N]

omit [IsScalarTower R H M] [IsScalarTower R H N] in
/-- Every linear map between modules with counit action is a module homomorphism. -/
theorem IsCounitAction.map_smul (hM : IsCounitAction R H M)
    (hN : IsCounitAction R H N) (φ : M →ₗ[R] N) (h : H) (m : M) : φ (h • m) = h • φ m := by
  rw [hM, hN, _root_.map_smul]

/-- Counit action is transported along a linear equivalence. -/
theorem IsCounitAction.of_linearEquiv (hN : IsCounitAction R H N) (e : M ≃ₗ[H] N) :
    IsCounitAction R H M := fun h m ↦
  e.injective <| by
    rw [_root_.map_smul, hN]
    exact ((e.restrictScalars R).map_smul _ m).symm

/-- The tensor product of two modules with counit action has counit action. -/
theorem IsCounitAction.tensor (hM : IsCounitAction R H M)
    (hN : IsCounitAction R H N) : IsCounitAction R H (BialgebraModule.Tensor R H M N) := by
  intro h x
  apply (BialgebraModule.tensorEquiv R H M N).injective
  rw [BialgebraModule.tensorEquiv_smul, BialgebraModule.tensorAction_apply, _root_.map_smul]
  let 𝓡 := Coalgebra.Repr.arbitrary R h
  have hε : ∑ i ∈ 𝓡.index, Coalgebra.counit (R := R) (𝓡.left i) *
      Coalgebra.counit (R := R) (𝓡.right i) = Coalgebra.counit (R := R) h := by
    simpa using congrArg (Coalgebra.counit (R := R)) (Coalgebra.sum_counit_smul 𝓡)
  rw [← 𝓡.eq, map_sum, LinearMap.sum_apply, ← hε, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  induction BialgebraModule.tensorEquiv R H M N x using TensorProduct.inductionOn with
  | tmul m n => rw [BialgebraModule.tensorPairAction_tmul, hM, hN, TensorProduct.smul_tmul_smul]
  | add y z hy hz => rw [map_add, hy, hz, smul_add]

/-- The dual of a module with counit action has counit action. -/
theorem IsCounitAction.dual {R H M : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]
    [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M] (hM : IsCounitAction R H M) :
    IsCounitAction R H (BialgebraModule.Dual R H M) := by
  intro h φ
  apply (BialgebraModule.dualEquiv R H M).injective
  ext m
  rw [BialgebraModule.dualEquiv_smul_apply, hM, _root_.map_smul, HopfAlgebra.counit_antipode,
    _root_.map_smul, LinearMap.smul_apply]

/-- The trivial module has counit action. -/
theorem isCounitAction_trivial :
    IsCounitAction R H (BialgebraModule.Trivial R H) := by
  intro h x
  apply (BialgebraModule.trivialEquiv R H).injective
  rw [BialgebraModule.trivialEquiv_smul, _root_.map_smul, smul_eq_mul]

end CounitAction

/-- A `K`-linear map between `UqSl K q n`-modules which have counit action for $q - q^{-1} = 0$
is `UqSl K q n`-linear as soon as it is so for $q - q^{-1} \ne 0$. -/
theorem uqSl_linear_of_ne {n : ℕ}
    {V W : Type*} [AddCommGroup V] [Module K V] [Module (UqSl K q n) V]
    [AddCommGroup W] [Module K W] [Module (UqSl K q n) W] (φ : V →ₗ[K] W)
    (hV : q - q⁻¹ = 0 → IsCounitAction K (UqSl K q n) V)
    (hW : q - q⁻¹ = 0 → IsCounitAction K (UqSl K q n) W)
    (h : q - q⁻¹ ≠ 0 → ∀ (a : UqSl K q n) (v : V), φ (a • v) = a • φ v) :
    ∀ (a : UqSl K q n) (v : V), φ (a • v) = a • φ v := by
  by_cases hq : q - q⁻¹ = 0
  · exact (hV hq).map_smul (hW hq) φ
  · exact h hq

/-- Action of an element with a two-term coproduct on `BialgebraModule.tmul`. -/
theorem smul_tmul_of_comul_add {n : ℕ} {M N : Type*}
    [AddCommGroup M] [Module K M] [Module (UqSl K q n) M] [IsScalarTower K (UqSl K q n) M]
    [AddCommGroup N] [Module K N] [Module (UqSl K q n) N] [IsScalarTower K (UqSl K q n) N]
    {a a₁ b₁ a₂ b₂ : UqSl K q n}
    (h : Coalgebra.comul (R := K) a = a₁ ⊗ₜ[K] b₁ + a₂ ⊗ₜ[K] b₂) (m : M) (w : N) :
    a • BialgebraModule.tmul K (UqSl K q n) m w =
      BialgebraModule.tmul K (UqSl K q n) (a₁ • m) (b₁ • w) +
      BialgebraModule.tmul K (UqSl K q n) (a₂ • m) (b₂ • w) := by
  apply (BialgebraModule.tensorEquiv K (UqSl K q n) M N).injective
  simp [BialgebraModule.tensorAction_apply, h, map_add, BialgebraModule.tensorPairAction_tmul]

/-- Action of an element with a single-term coproduct on `BialgebraModule.tmul`. -/
theorem smul_tmul_of_comul_single {n : ℕ} {M N : Type*}
    [AddCommGroup M] [Module K M] [Module (UqSl K q n) M] [IsScalarTower K (UqSl K q n) M]
    [AddCommGroup N] [Module K N] [Module (UqSl K q n) N] [IsScalarTower K (UqSl K q n) N]
    {a a₁ b₁ : UqSl K q n}
    (h : Coalgebra.comul (R := K) a = a₁ ⊗ₜ[K] b₁) (m : M) (w : N) :
    a • BialgebraModule.tmul K (UqSl K q n) m w =
      BialgebraModule.tmul K (UqSl K q n) (a₁ • m) (b₁ • w) := by
  apply (BialgebraModule.tensorEquiv K (UqSl K q n) M N).injective
  simp [BialgebraModule.tensorAction_apply, h, BialgebraModule.tensorPairAction_tmul]

private theorem rev_mk_succ {n : ℕ} (i : Fin (n - 1)) :
    (⟨i.val + 1, by omega⟩ : Fin n).rev = ⟨i.rev.val, by omega⟩ :=
  Fin.ext (by simp only [Fin.val_rev]; omega)

private theorem rev_mk_castSucc {n : ℕ} (i : Fin (n - 1)) :
    (⟨i.val, by omega⟩ : Fin n).rev = ⟨i.rev.val + 1, by omega⟩ :=
  Fin.ext (by simp only [Fin.val_rev]; omega)

private theorem map_rev_map_rev {n : ℕ} (S : Finset (Fin n)) :
    (S.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = S := by
  ext x; simp

private theorem map_rev_swapElem {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) :
    (swapElem S a b).map Fin.revPerm.toEmbedding =
      swapElem (S.map Fin.revPerm.toEmbedding) a.rev b.rev := by
  ext x
  simp [swapElem_mem_iff, Fin.rev_eq_iff]


/-- Swapping `a ↦ b` on the left preserves disjointness iff swapping on the right does
(when `b ∉ S, T`). -/
theorem swapElem_disjoint_iff {n : ℕ} {S T : Finset (Fin n)} {a b : Fin n}
    (hbS : b ∉ S) (hbT : b ∉ T) :
    Disjoint (swapElem S a b) T ↔ Disjoint S (swapElem T a b) := by
  simp only [Finset.disjoint_left, swapElem_mem_iff]
  constructor
  · intro h x hxS hxT'
    rcases hxT' with rfl | ⟨hxa, hxT⟩
    · exact hbS hxS
    · exact h (Or.inr ⟨hxa, hxS⟩) hxT
  · intro h x hxS' hxT
    rcases hxS' with rfl | ⟨hxa, hxS⟩
    · exact hbT hxT
    · exact h hxS (Or.inr ⟨hxa, hxT⟩)

private theorem swapElem_union_swapElem {n : ℕ} {S T : Finset (Fin n)} {a b : Fin n}
    (haS : a ∈ S) (haT : a ∈ T) : swapElem S a b ∪ T = S ∪ swapElem T a b := by
  ext x; simp only [mem_union, swapElem_mem_iff]
  by_cases hxa : x = a
  · subst hxa; simp [haS, haT]
  · tauto

private theorem swapElem_not_disjoint_of_not_both {n : ℕ} {S T : Finset (Fin n)} {a b : Fin n}
    (hST : ¬ Disjoint S T) (hS : a ∈ S ∧ b ∉ S) (hnot : ¬ ((a ∈ S ∧ b ∉ S) ∧ (a ∈ T ∧ b ∉ T))) :
    ¬ Disjoint (swapElem S a b) T := by
  intro hd
  obtain ⟨x, hxS, hxT⟩ := Finset.not_disjoint_iff.mp hST
  by_cases hxa : x = a
  · subst hxa
    have hbT : b ∈ T := by by_contra hnb; exact hnot ⟨hS, hxT, hnb⟩
    exact Finset.disjoint_left.mp hd (swapElem_mem_iff.mpr (Or.inl rfl)) hbT
  · exact Finset.disjoint_left.mp hd (swapElem_mem_iff.mpr (Or.inr ⟨hxa, hxS⟩)) hxT


namespace QExt

variable {n : ℕ}

/-- For $q - q^{-1} = 0$ the algebra `UqSl K q n` acts on $\bigwedge_q^\bullet \mathbb{C}_q^n$
through its counit. -/
theorem isCounitAction (hq : q - q⁻¹ = 0) (n : ℕ) :
    IsCounitAction K (UqSl K q n) (QExt K q n) :=
  smul_eq_counit_smul hq

/-- A `K`-linear map on $\bigwedge_q^\bullet \mathbb{C}_q^n$ is `a`-equivariant if it is so on
the basis vectors $x_S$. -/
theorem map_smul_of_basisVec {W : Type*} [AddCommGroup W] [Module K W] [Module (UqSl K q n) W]
    [IsScalarTower K (UqSl K q n) W] (φ : QExt K q n →ₗ[K] W) (a : UqSl K q n)
    (h : ∀ S, φ (a • basisVec S) = a • φ (basisVec S)) (v : QExt K q n) :
    φ (a • v) = a • φ v := by
  induction v using induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => rw [smul_comm, map_smul, hx, ← smul_comm, map_smul]
  | basisVec S => exact h S

/-- Induction on the vectors of $\bigwedge_q^\bullet \mathbb{C}_q^n \otimes
\bigwedge_q^\bullet \mathbb{C}_q^n$ along the basis $x_S \otimes x_T$. -/
theorem tensor_induction_on
    {P : BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n) → Prop}
    (v : BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n)) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : K) x, P x → P (c • x))
    (tmul : ∀ S T, P (BialgebraModule.tmul K (UqSl K q n) (basisVec S) (basisVec T))) : P v := by
  let e := BialgebraModule.tensorEquiv K (UqSl K q n) (QExt K q n) (QExt K q n)
  suffices ∀ t : QExt K q n ⊗[K] QExt K q n, P (e.symm t) by simpa using this (e v)
  intro t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | tmul u w =>
    induction u using induction_on with
    | zero => simpa using h0
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add]; exact hadd _ _ hx hy
    | smul c x hx => rw [← TensorProduct.smul_tmul', map_smul]; exact hsmul c _ hx
    | basisVec S =>
      induction w using induction_on with
      | zero => simpa using h0
      | add x y hx hy => rw [TensorProduct.tmul_add, map_add]; exact hadd _ _ hx hy
      | smul c x hx =>
        rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul', map_smul]; exact hsmul c _ hx
      | basisVec T =>
        have h := tmul S T
        rwa [← BialgebraModule.tensorEquiv_symm_tmul] at h

/-- A `K`-linear map on $\bigwedge_q^\bullet \mathbb{C}_q^n \otimes
\bigwedge_q^\bullet \mathbb{C}_q^n$ is `a`-equivariant if it is so on the basis vectors
$x_S \otimes x_T$. -/
theorem map_smul_of_tmul_basisVec {W : Type*} [AddCommGroup W] [Module K W]
    [Module (UqSl K q n) W] [IsScalarTower K (UqSl K q n) W]
    (φ : BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n) →ₗ[K] W)
    (a : UqSl K q n)
    (h : ∀ S T,
      φ (a • BialgebraModule.tmul K (UqSl K q n) (basisVec S) (basisVec T)) =
        a • φ (BialgebraModule.tmul K (UqSl K q n) (basisVec S) (basisVec T)))
    (v : BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n)) :
    φ (a • v) = a • φ v := by
  induction v using tensor_induction_on with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | hsmul c x hx => rw [smul_comm, map_smul, hx, ← smul_comm, map_smul]
  | tmul S T => exact h S T

/-! ### Order reversal

Reversing the order of `Fin n` is a linear involution of $\bigwedge_q^\bullet \mathbb{C}_q^n$ that
exchanges the actions of $E_i$ and $F_{n - 2 - i}$, and of $K_i$ and $K_{n - 2 - i}^{-1}$. By the
coproduct formulas (3.1), on a tensor product the reversal of both factors composed with the flip
of the factors has the same property. Statements about $F_i$ follow from those about $E_i$ by
conjugating with these involutions. -/

/-- The linear involution $x_S \mapsto x_{S^{\mathrm{rev}}}$ of
$\bigwedge_q^\bullet \mathbb{C}_q^n$ reversing the order of the basis of $\mathbb{C}_q^n$. -/
def rev : QExt K q n ≃ₗ[K] QExt K q n :=
  (basis K q n).equiv (basis K q n) Fin.revPerm.finsetCongr

@[simp]
theorem rev_basisVec (S : Finset (Fin n)) :
    rev (basisVec S : QExt K q n) = basisVec (S.map Fin.revPerm.toEmbedding) := by
  simp only [rev, ← basis_apply, Module.Basis.equiv_apply, Equiv.finsetCongr_apply]

@[simp]
theorem rev_rev (v : QExt K q n) : rev (rev v) = v := by
  induction v using induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [map_smul, hx]
  | basisVec S => rw [rev_basisVec, rev_basisVec, map_rev_map_rev]

/-- Order reversal exchanges $E_i$ and $F_{n - 2 - i}$. -/
theorem rev_uqSlE_smul (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (v : QExt K q n) :
    rev (uqSlE q i • v) = uqSlF q i.rev • rev v := by
  induction v using induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | smul c x hx => rw [smul_comm, map_smul, hx, map_smul, smul_comm]
  | basisVec S =>
    rw [rev_basisVec, uqSlE_smul_basisVec hq, uqSlF_smul_basisVec hq]
    have hmem : ((⟨i.rev.val, by omega⟩ : Fin n) ∈ S.map Fin.revPerm.toEmbedding ∧
        (⟨i.rev.val + 1, by omega⟩ : Fin n) ∉ S.map Fin.revPerm.toEmbedding) ↔
        ((⟨i.val + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S) := by
      rw [← rev_mk_succ, ← rev_mk_castSucc]
      simp only [mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev]
    by_cases h : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hmem.mpr h)),
        rev_basisVec, map_rev_swapElem, rev_mk_succ, rev_mk_castSucc]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false (mt hmem.mp h)), map_zero]

/-- Order reversal exchanges $F_i$ and $E_{n - 2 - i}$. -/
theorem rev_uqSlF_smul (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (v : QExt K q n) :
    rev (uqSlF q i • v) = uqSlE q i.rev • rev v := by
  have h := rev_uqSlE_smul hq i.rev (rev v)
  rw [Fin.rev_rev, rev_rev] at h
  rw [← h, rev_rev]

/-- Order reversal exchanges $K_i$ and $K_{n - 2 - i}^{-1}$. -/
theorem rev_uqSlK_smul (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (v : QExt K q n) :
    rev (uqSlK q i • v) = uqSlKInv q i.rev • rev v := by
  induction v using induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | smul c x hx => rw [smul_comm, map_smul, hx, map_smul, smul_comm]
  | basisVec S =>
    rw [rev_basisVec, uqSlK_smul_basisVec hq, uqSlKInv_smul_basisVec hq, map_smul, rev_basisVec]
    congr 1
    simp only [qExtKWeight, ← rev_mk_succ, ← rev_mk_castSucc, mem_map_equiv,
      Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev, inv_inv]
    split_ifs <;> tauto

/-- Order reversal exchanges $K_i^{-1}$ and $K_{n - 2 - i}$. -/
theorem rev_uqSlKInv_smul (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) (v : QExt K q n) :
    rev (uqSlKInv q i • v) = uqSlK q i.rev • rev v := by
  have h := rev_uqSlK_smul hq i.rev (rev v)
  rw [Fin.rev_rev, rev_rev] at h
  rw [← h, rev_rev]

/-- Order reversal on both factors of $\bigwedge_q^\bullet \mathbb{C}_q^n \otimes
\bigwedge_q^\bullet \mathbb{C}_q^n$, composed with the flip of the two factors. -/
def revTensor (q : K) (n : ℕ) :
    BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n) ≃ₗ[K]
      BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n) :=
  BialgebraModule.tensorEquiv K (UqSl K q n) _ _ ≪≫ₗ TensorProduct.comm K _ _ ≪≫ₗ
    TensorProduct.congr rev rev ≪≫ₗ (BialgebraModule.tensorEquiv K (UqSl K q n) _ _).symm

@[simp]
theorem revTensor_tmul (x y : QExt K q n) :
    revTensor q n (BialgebraModule.tmul K (UqSl K q n) x y) =
      BialgebraModule.tmul K (UqSl K q n) (rev y) (rev x) := by
  simp [revTensor]

@[simp]
theorem revTensor_revTensor
    (t : BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n)) :
    revTensor q n (revTensor q n t) = t := by
  induction t using tensor_induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul c x hx => simp only [map_smul, hx]
  | tmul S T => simp [map_rev_map_rev]

/-- The flipped order reversal of the tensor product exchanges $E_i$ and $F_{n - 2 - i}$. -/
theorem revTensor_uqSlE_smul (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1))
    (t : BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n)) :
    revTensor q n (uqSlE q i • t) = uqSlF q i.rev • revTensor q n t := by
  induction t using tensor_induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [smul_add, map_add, hx, hy]
  | hsmul c x hx => rw [smul_comm, map_smul, hx, map_smul, smul_comm]
  | tmul S T =>
    rw [smul_tmul_of_comul_add (comul_uqSlE q i), map_add, revTensor_tmul, revTensor_tmul,
      revTensor_tmul, smul_tmul_of_comul_add (comul_uqSlF q i.rev), rev_uqSlE_smul hq,
      rev_uqSlE_smul hq, rev_uqSlK_smul hq, one_smul, one_smul, add_comm]

/-- The flipped order reversal of the tensor product exchanges $F_i$ and $E_{n - 2 - i}$. -/
theorem revTensor_uqSlF_smul (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1))
    (t : BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n)) :
    revTensor q n (uqSlF q i • t) = uqSlE q i.rev • revTensor q n t := by
  have h := revTensor_uqSlE_smul hq i.rev (revTensor q n t)
  rw [Fin.rev_rev, revTensor_revTensor] at h
  rw [← h, revTensor_revTensor]

/-! ### The product is a map of $U_q(\mathfrak{sl}_n)$-modules -/

/-- The product of $\bigwedge_q^\bullet \mathbb{C}_q^n$ as a linear map on the tensor product of
modules. -/
private def mulKLinear (q : K) (n : ℕ) :
    BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n) →ₗ[K] QExt K q n :=
  LinearMap.mul' K (QExt K q n) ∘ₗ
    (BialgebraModule.tensorEquiv K (UqSl K q n) (QExt K q n) (QExt K q n)).toLinearMap

private theorem mulKLinear_tmul (x y : QExt K q n) :
    mulKLinear q n (BialgebraModule.tmul K (UqSl K q n) x y) = x * y := by
  simp [mulKLinear]

/-- The multiplication intertwines $E_i$ on $x_S \otimes x_T$ for disjoint $S$ and $T$: at most
one of the two terms of $\Delta(E_i) = E_i \otimes K_i + 1 \otimes E_i$ contributes, and it gives
$E_i x_{S \cup T}$. -/
private theorem mulKLinear_smul_uqSlE_of_disjoint (hq : q - q⁻¹ ≠ 0)
    (i : Fin (n - 1)) (S T : Finset (Fin n)) (hST : Disjoint S T) :
    mulKLinear q n
      (uqSlE q i • BialgebraModule.tmul K (UqSl K q n) (basisVec S) (basisVec T)) =
      uqSlE q i • mulKLinear q n
        (BialgebraModule.tmul K (UqSl K q n) (basisVec S) (basisVec T)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [smul_tmul_of_comul_add (comul_uqSlE q i), map_add, mulKLinear_tmul, mulKLinear_tmul,
    mulKLinear_tmul, basisVec_mul_basisVec]
  simp only [one_smul, uqSlE_smul_basisVec hq, uqSlK_smul_basisVec hq]
  set a : Fin n := ⟨i.val + 1, by omega⟩; set b : Fin n := ⟨i.val, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  simp only [hST, ↓reduceIte, smul_comm, uqSlE_smul_basisVec hq]
  by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;>
    by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T
  · exact absurd haT (Finset.disjoint_left.mp hST haS)
  · exact absurd haT (Finset.disjoint_left.mp hST haS)
  · exact absurd hbT (Finset.disjoint_left.mp hST hbS)
  · simp [haS, hbS, haT, hbT, a, b]
  · exact absurd haT (Finset.disjoint_left.mp hST haS)
  · exact absurd haT (Finset.disjoint_left.mp hST haS)
  · have hnd : ¬ Disjoint (swapElem S a b) T := fun hd ↦
      Finset.disjoint_left.mp hd (swapElem_mem_iff.mpr (Or.inl rfl)) hbT
    simp [haS, hbS, haT, hbT, a, b, hnd, basisVec_mul_basisVec]
  · have hd' : Disjoint (swapElem S a b) T := by
      rw [Finset.disjoint_left]; intro x hx hxT
      rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxS⟩
      · exact hbT hxT
      · exact Finset.disjoint_left.mp hST hxS hxT
    have hinv : invCount (swapElem S a b) T = invCount S T := by
      have := invCount_swapElem_adj_left i (T := T) haS hbS
      dsimp only [a, b] at haT ⊢; simp only [haT, ↓reduceIte] at this; omega
    have hkw : qExtKWeight q i T = 1 := by simp [qExtKWeight, a, b, haT, hbT]
    have hu : swapElem S a b ∪ T = swapElem (S ∪ T) a b := by
      ext x; simp only [mem_union, swapElem_mem_iff]
      by_cases hxa : x = a
      · subst hxa; simp [haT, hab]
      · tauto
    simp only [haS, hbS, haT, hbT, not_false_eq_true, and_self, false_and, ↓reduceIte, a, b,
      hkw, one_smul, basisVec_mul_basisVec, hd', mul_zero,
      add_zero, mem_union, or_false, hinv]
    rw [hu]
  · exact absurd hbT (Finset.disjoint_left.mp hST hbS)
  · have hnd : ¬ Disjoint S (swapElem T a b) := fun hd ↦
      Finset.disjoint_left.mp hd hbS (swapElem_mem_iff.mpr (Or.inl rfl))
    simp [haS, hbS, haT, hbT, a, b, hnd, basisVec_mul_basisVec]
  · exact absurd hbT (Finset.disjoint_left.mp hST hbS)
  · simp [haS, hbS, haT, hbT, a, b]
  · simp [haS, hbS, haT, hbT, a, b]
  · have hd' : Disjoint S (swapElem T a b) := by
      rw [Finset.disjoint_left]; intro x hxS hx
      rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxT⟩
      · exact hbS hxS
      · exact Finset.disjoint_left.mp hST hxS hxT
    have hinv : invCount S (swapElem T a b) = invCount S T := by
      have := invCount_swapElem_adj_right i (S := S) haT hbT
      dsimp only [a, b] at hbS ⊢; simp only [hbS, ↓reduceIte] at this; omega
    have hu : S ∪ swapElem T a b = swapElem (S ∪ T) a b := by
      ext x; simp only [mem_union, swapElem_mem_iff]
      by_cases hxa : x = a
      · subst hxa; simp [haS, hab]
      · tauto
    simp only [haS, hbS, haT, hbT, not_false_eq_true, and_self, false_and, ↓reduceIte, a, b,
      basisVec_mul_basisVec, hd', zero_mul, zero_add, mem_union,
      false_or, hinv]
    rw [hu]
  · simp [haS, hbS, haT, hbT, a, b]
  · simp [haS, hbS, haT, hbT, a, b]

/-- The multiplication intertwines $E_i$ on $x_S \otimes x_T$ when $S$ and $T$ meet: the product
$x_S x_T$ vanishes, and the two terms of $\Delta(E_i) = E_i \otimes K_i + 1 \otimes E_i$ either
vanish or cancel. -/
private theorem mulKLinear_smul_uqSlE_of_not_disjoint (hq : q - q⁻¹ ≠ 0)
    (i : Fin (n - 1)) (S T : Finset (Fin n)) (hST : ¬Disjoint S T) :
    mulKLinear q n
      (uqSlE q i • BialgebraModule.tmul K (UqSl K q n) (basisVec S) (basisVec T)) =
      uqSlE q i • mulKLinear q n
        (BialgebraModule.tmul K (UqSl K q n) (basisVec S) (basisVec T)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [smul_tmul_of_comul_add (comul_uqSlE q i), map_add, mulKLinear_tmul, mulKLinear_tmul,
    mulKLinear_tmul, basisVec_mul_basisVec]
  simp only [one_smul, uqSlE_smul_basisVec hq, uqSlK_smul_basisVec hq]
  set a : Fin n := ⟨i.val + 1, by omega⟩; set b : Fin n := ⟨i.val, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  simp only [hST, ↓reduceIte, smul_zero]
  by_cases hcase : (a ∈ S ∧ b ∉ S) ∧ (a ∈ T ∧ b ∉ T)
  · have hiff := swapElem_disjoint_iff (a := a) hcase.left.right hcase.right.right
    by_cases hd1 : Disjoint (swapElem S a b) T
    · have hd2 : Disjoint S (swapElem T a b) := hiff.mp hd1
      have hkw : qExtKWeight q i T = q⁻¹ := by
        simp [qExtKWeight, a, b, hcase.right.left, hcase.right.right]
      have hinv : invCount (swapElem S a b) T =
          invCount S (swapElem T a b) + 1 := by
        have h1 := invCount_swapElem_adj_left i (T := T) hcase.left.left hcase.left.right
        have h2 := invCount_swapElem_adj_right i (S := S)
          hcase.right.left hcase.right.right
        simp only [a, b, ite_eq_left hcase.right.left,
          ite_eq_right hcase.left.right] at h1 h2 ⊢
        omega
      have hu := swapElem_union_swapElem (b := b) hcase.left.left hcase.right.left
      simp only [hcase.left, hcase.right, not_false_eq_true, and_self, ↓reduceIte, a, b, hkw,
        mul_smul_comm, basisVec_mul_basisVec, hd1, hd2, smul_smul,
        hinv, pow_succ']
      rw [hu, ← add_smul]
      have hz : q⁻¹ * (-q * (-q) ^ invCount S (swapElem T a b)) +
          (-q) ^ invCount S (swapElem T a b) = 0 := by field_simp [hq0]; ring
      rw [hz, zero_smul]
    · simp [hcase.left, hcase.right, a, b, basisVec_mul_basisVec, hd1, mt hiff.mpr hd1]
  · split_ifs with hs ht1 ht2
    · exact absurd ⟨hs, ht1⟩ hcase
    · simp [basisVec_mul_basisVec, swapElem_not_disjoint_of_not_both hST hs hcase]
    · have hnd : ¬ Disjoint S (swapElem T a b) := by
        intro hd
        exact swapElem_not_disjoint_of_not_both (fun h ↦ hST h.symm) ht2
          (fun ⟨h1, h2⟩ ↦ hcase ⟨h2, h1⟩) hd.symm
      simp [basisVec_mul_basisVec, hnd]
    · simp

private theorem mulKLinear_smul_uqSlE (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1))
    (S T : Finset (Fin n)) :
    mulKLinear q n
      (uqSlE q i • BialgebraModule.tmul K (UqSl K q n) (basisVec S) (basisVec T)) =
      uqSlE q i • mulKLinear q n
        (BialgebraModule.tmul K (UqSl K q n) (basisVec S) (basisVec T)) := by
  by_cases hST : Disjoint S T
  · exact mulKLinear_smul_uqSlE_of_disjoint hq i S T hST
  · exact mulKLinear_smul_uqSlE_of_not_disjoint hq i S T hST

/-- The product intertwines the flipped order reversal of the tensor product with the order
reversal: $x_{T^{\mathrm{rev}}} x_{S^{\mathrm{rev}}} = (x_S x_T)^{\mathrm{rev}}$. -/
private theorem mulKLinear_revTensor
    (t : BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n)) :
    mulKLinear q n (revTensor q n t) = rev (mulKLinear q n t) := by
  induction t using tensor_induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul c x hx => simp only [map_smul, hx]
  | tmul S T =>
    rw [revTensor_tmul, rev_basisVec, rev_basisVec, mulKLinear_tmul, mulKLinear_tmul,
      basisVec_mul_basisVec, basisVec_mul_basisVec]
    simp only [disjoint_map, invCount_map_rev, ← map_union, disjoint_comm (a := T),
      union_comm T S]
    split_ifs <;> simp

/-- The product commutes with $F_i$: by order reversal this is the statement for
$E_{n - 2 - i}$. -/
private theorem mulKLinear_smul_uqSlF (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1))
    (S T : Finset (Fin n)) :
    mulKLinear q n
      (uqSlF q i • BialgebraModule.tmul K (UqSl K q n) (basisVec S) (basisVec T)) =
      uqSlF q i • mulKLinear q n
        (BialgebraModule.tmul K (UqSl K q n) (basisVec S) (basisVec T)) := by
  apply (rev (K := K) (q := q) (n := n)).injective
  rw [← mulKLinear_revTensor, revTensor_uqSlF_smul hq,
    map_smul_of_tmul_basisVec _ _ (mulKLinear_smul_uqSlE hq i.rev),
    mulKLinear_revTensor, rev_uqSlF_smul hq]

private theorem mulKLinear_smul_uqSlK (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1))
    (S T : Finset (Fin n)) :
    mulKLinear q n
      (uqSlK q i • BialgebraModule.tmul K (UqSl K q n) (basisVec S) (basisVec T)) =
      uqSlK q i • mulKLinear q n
        (BialgebraModule.tmul K (UqSl K q n) (basisVec S) (basisVec T)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [smul_tmul_of_comul_single (comul_uqSlK q i), uqSlK_smul_basisVec hq, uqSlK_smul_basisVec hq,
    mulKLinear_tmul, mulKLinear_tmul, smul_mul_smul_comm, basisVec_mul_basisVec]
  split_ifs with hST
  · rw [smul_comm (uqSlK q i), uqSlK_smul_basisVec hq, smul_smul, smul_smul,
      qExtKWeight_union hq0 i hST, mul_comm]
  · simp

private theorem mulKLinear_smul_uqSlKInv (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1))
    (S T : Finset (Fin n)) :
    mulKLinear q n
      (uqSlKInv q i • BialgebraModule.tmul K (UqSl K q n) (basisVec S) (basisVec T)) =
      uqSlKInv q i • mulKLinear q n
        (BialgebraModule.tmul K (UqSl K q n) (basisVec S) (basisVec T)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [smul_tmul_of_comul_single (comul_uqSlKInv q i), uqSlKInv_smul_basisVec hq,
    uqSlKInv_smul_basisVec hq, mulKLinear_tmul, mulKLinear_tmul, smul_mul_smul_comm,
    basisVec_mul_basisVec]
  split_ifs with hST
  · rw [smul_comm (uqSlKInv q i), uqSlKInv_smul_basisVec hq, smul_smul, smul_smul,
      qExtKWeight_union (inv_ne_zero hq0) i hST, mul_comm]
  · simp

/-- **Lemma 3.1.1 (`lem:slnmaps`)** for the product: the multiplication of the quantum exterior
algebra $\bigwedge_q^\bullet \mathbb{C}_q^n$ is a map of $U_q(\mathfrak{sl}_n)$-modules
$\bigwedge_q^\bullet \otimes \bigwedge_q^\bullet \to \bigwedge_q^\bullet$, that is,
$\bigwedge_q^\bullet \mathbb{C}_q^n$ is a module algebra (`arXiv:1210.6437v4`, §3.1). -/
def mulHom (q : K) (n : ℕ) :
    BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n) →ₗ[UqSl K q n] QExt K q n :=
  let φ := mulKLinear q n
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := uqSl_linear_of_ne φ
      (fun hq ↦ (isCounitAction hq n).tensor (isCounitAction hq n)) (fun hq ↦ isCounitAction hq n)
      fun hq ↦ uqSl_linear_of_generators φ
        (fun i ↦ map_smul_of_tmul_basisVec φ (uqSlE q i) (mulKLinear_smul_uqSlE hq i))
        (fun i ↦ map_smul_of_tmul_basisVec φ (uqSlF q i) (mulKLinear_smul_uqSlF hq i))
        (fun i ↦ map_smul_of_tmul_basisVec φ (uqSlK q i) (mulKLinear_smul_uqSlK hq i))
        (fun i ↦ map_smul_of_tmul_basisVec φ (uqSlKInv q i) (mulKLinear_smul_uqSlKInv hq i)) }

/-- The module map `QExt.mulHom` is the product of $\bigwedge_q^\bullet \mathbb{C}_q^n$. -/
@[simp]
theorem mulHom_tmul (x y : QExt K q n) :
    mulHom q n (BialgebraModule.tmul K (UqSl K q n) x y) = x * y :=
  mulKLinear_tmul x y

/-! ### The coproduct is a map of $U_q(\mathfrak{sl}_n)$-modules -/

/-- The coefficient of $x_T \otimes x_{S \setminus T}$ in the coproduct of $x_S$. -/
private def comulCoeff (q : K) (S T : Finset (Fin n)) : K :=
  (-1 : K) ^ (T.card * (S \ T).card) * (-q) ^ (-(invCount (S \ T) T : ℤ))

/-- The coproduct of $\bigwedge_q^\bullet \mathbb{C}_q^n$ as a linear map to the tensor product of
modules. -/
private def comulKLinear (q : K) (n : ℕ) :
    QExt K q n →ₗ[K] BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n) :=
  (BialgebraModule.tensorEquiv K (UqSl K q n) (QExt K q n) (QExt K q n)).symm.toLinearMap ∘ₗ
    Coalgebra.comul (R := K)

private theorem comulKLinear_basisVec (S : Finset (Fin n)) :
    comulKLinear q n (basisVec S) =
      ∑ T ∈ S.powerset, comulCoeff q S T •
        BialgebraModule.tmul K (UqSl K q n) (basisVec T) (basisVec (S \ T)) := by
  simp [comulKLinear, comul_basisVec, comulCoeff]

private theorem sdiff_swapElem_self {n : ℕ} {S T' : Finset (Fin n)} {a b : Fin n}
    (hab : a ≠ b) (haS : a ∈ S) (hbS : b ∉ S) (hbT' : b ∈ T') :
    swapElem S a b \ T' = S \ swapElem T' b a := by
  ext x; simp only [mem_sdiff, swapElem_mem_iff]
  by_cases hxa : x = a <;> by_cases hxb : x = b
  · exact absurd (hxa.symm.trans hxb) hab
  · subst hxa; simp [hab, haS]
  · subst hxb; simp [hbT', hbS]
  · simp [hxa, hxb]

private theorem sdiff_swapElem_notMem {n : ℕ} {S T' : Finset (Fin n)} {a b : Fin n}
    (hab : a ≠ b) (hbT' : b ∉ T') :
    swapElem S a b \ T' = swapElem (S \ T') a b := by
  ext x; simp only [mem_sdiff, swapElem_mem_iff]
  by_cases hxa : x = a <;> by_cases hxb : x = b
  · exact absurd (hxa.symm.trans hxb) hab
  · subst hxa; simp [hab]
  · subst hxb; simp [hbT']
  · simp [hxa, hxb]

private theorem swapElem_sdiff_swapElem {n : ℕ} {S T : Finset (Fin n)} {a b : Fin n}
    (hab : a ≠ b) (hbS : b ∈ S) (haT : a ∈ T) (hbT : b ∉ T) :
    swapElem (S \ swapElem T a b) a b = S \ T := by
  ext x; simp only [mem_sdiff, swapElem_mem_iff]
  by_cases hxa : x = a <;> by_cases hxb : x = b
  · exact absurd (hxa.symm.trans hxb) hab
  · subst hxa; simp [hab, haT]
  · subst hxb; simp [hbS, hbT]
  · simp [hxa, hxb]


/-- The action of $E_i$ on $x_A \otimes x_B$ through
$\Delta(E_i) = E_i \otimes K_i + 1 \otimes E_i$. -/
private theorem uqSlE_smul_tmul_basisVec (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1))
    (A B : Finset (Fin n)) :
    uqSlE q i • BialgebraModule.tmul K (UqSl K q n) (basisVec A : QExt K q n)
        (basisVec B : QExt K q n) =
      (if (⟨i.val + 1, by omega⟩ : Fin n) ∈ A ∧ (⟨i.val, by omega⟩ : Fin n) ∉ A then
        qExtKWeight q i B • BialgebraModule.tmul K (UqSl K q n)
          (basisVec (swapElem A ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)) (basisVec B)
      else 0) +
      (if (⟨i.val + 1, by omega⟩ : Fin n) ∈ B ∧ (⟨i.val, by omega⟩ : Fin n) ∉ B then
        BialgebraModule.tmul K (UqSl K q n) (basisVec A)
          (basisVec (swapElem B ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩))
      else 0) := by
  rw [smul_tmul_of_comul_add (comul_uqSlE q i), one_smul, uqSlE_smul_basisVec hq,
    uqSlE_smul_basisVec hq, uqSlK_smul_basisVec hq]
  split_ifs <;> simp

/-- The coefficients of the coproduct are unchanged when $i + 1$ is replaced by $i$ in the first
factor. -/
private theorem comulCoeff_swapElem_of_mem (i : Fin (n - 1)) {S T : Finset (Fin n)}
    (hTS : T ⊆ S) (hbS : (⟨i.val, by omega⟩ : Fin n) ∉ S)
    (haT : (⟨i.val + 1, by omega⟩ : Fin n) ∈ T) :
    comulCoeff q (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)
      (swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) = comulCoeff q S T := by
  have hab : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hbT : (⟨i.val, by omega⟩ : Fin n) ∉ T := fun h ↦ hbS (hTS h)
  have hsd : swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ \
      swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ = S \ T := by
    rw [sdiff_swapElem_self hab (hTS haT) hbS (swapElem_mem_iff.mpr (Or.inl rfl)),
      swapElem_swapElem haT hbT]
  have hinv := invCount_swapElem_adj_right i (S := S \ T) haT hbT
  have hb : (⟨i.val, by omega⟩ : Fin n) ∉ S \ T := fun h ↦ hbS (mem_sdiff.mp h).left
  rw [ite_eq_right_of_eq_false _ _ (eq_false hb), neg_zero, sub_eq_zero] at hinv
  rw [comulCoeff, comulCoeff, hsd, card_swapElem haT hbT, hinv]

/-- The coefficients of the coproduct are unchanged when $i + 1$ is replaced by $i$ in the second
factor. -/
private theorem comulCoeff_swapElem_of_notMem (i : Fin (n - 1)) {S T : Finset (Fin n)}
    (hTS : T ⊆ S) (haS : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S)
    (hbS : (⟨i.val, by omega⟩ : Fin n) ∉ S) (haT : (⟨i.val + 1, by omega⟩ : Fin n) ∉ T) :
    comulCoeff q (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) T = comulCoeff q S T := by
  have hab : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hbT : (⟨i.val, by omega⟩ : Fin n) ∉ T := fun h ↦ hbS (hTS h)
  have ha : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S \ T := mem_sdiff.mpr ⟨haS, haT⟩
  have hb : (⟨i.val, by omega⟩ : Fin n) ∉ S \ T := fun h ↦ hbS (mem_sdiff.mp h).left
  have hinv := invCount_swapElem_adj_left i (T := T) ha hb
  rw [ite_eq_right_of_eq_false _ _ (eq_false haT), sub_eq_zero] at hinv
  rw [comulCoeff, comulCoeff, sdiff_swapElem_notMem hab hbT, card_swapElem ha hb, hinv]

private theorem sdiff_swapElem_of_mem {n : ℕ} {S T : Finset (Fin n)} {a b : Fin n}
    (hab : a ≠ b) (haS : a ∈ S) (haT : a ∈ T) (hbT : b ∉ T) :
    S \ swapElem T a b = swapElem (S \ T) b a := by
  ext x; simp only [mem_sdiff, swapElem_mem_iff]
  by_cases hxa : x = a
  · subst hxa; tauto
  · by_cases hxb : x = b
    · subst hxb; tauto
    · tauto

/-- The coefficients of the coproduct of $x_S$ at $T$ and at $T \setminus \{i + 1\} \cup \{i\}$
differ by the factor $-q$, when $i, i + 1 \in S$. -/
private theorem comulCoeff_swapElem_right (hq0 : q ≠ 0) (i : Fin (n - 1)) {S T : Finset (Fin n)}
    (haS : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S) (hbS : (⟨i.val, by omega⟩ : Fin n) ∈ S)
    (haT : (⟨i.val + 1, by omega⟩ : Fin n) ∈ T) (hbT : (⟨i.val, by omega⟩ : Fin n) ∉ T) :
    comulCoeff q S (swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) =
      -q * comulCoeff q S T := by
  have hab : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hb : (⟨i.val, by omega⟩ : Fin n) ∈ S \ T := mem_sdiff.mpr ⟨hbS, hbT⟩
  have ha : (⟨i.val + 1, by omega⟩ : Fin n) ∉ S \ T := fun h ↦ (mem_sdiff.mp h).right haT
  have haT' : (⟨i.val + 1, by omega⟩ : Fin n) ∉
      swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ := fun h ↦ by
    rcases swapElem_mem_iff.mp h with h | h
    · exact hab h
    · exact h.left rfl
  have h1 := invCount_swapElem_adj_F_left i
    (T := swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) hb ha
  have h2 := invCount_swapElem_adj_right i (S := S \ T) haT hbT
  rw [ite_eq_right_of_eq_false _ _ (eq_false haT'), neg_zero, sub_eq_zero] at h1
  rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at h2
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq0
  rw [comulCoeff, comulCoeff, sdiff_swapElem_of_mem hab haS haT hbT, card_swapElem haT hbT,
    card_swapElem hb ha, h1,
    show -(invCount (S \ T) (swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) : ℤ) =
      -(invCount (S \ T) T : ℤ) + 1 by linarith, zpow_add₀ hnq, zpow_one]
  ring

/-- The coproduct of $E_i x_S$ when $E_i x_S \ne 0$, that is when $i + 1 \in S$ and
$i \notin S$. Each term $x_T \otimes x_{S \setminus T}$ of $\Delta(x_S)$ contributes one term of
$(E_i \otimes K_i + 1 \otimes E_i) \Delta(x_S)$: with $E_i$ on the left factor if $i + 1 \in T$,
and on the right factor otherwise. -/
private theorem comulKLinear_smul_uqSlE_of_mem (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1))
    (S : Finset (Fin n))
    (hS : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S) :
    comulKLinear q n (basisVec (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)) =
      ∑ T ∈ S.powerset, comulCoeff q S T • uqSlE q i •
        BialgebraModule.tmul K (UqSl K q n) (basisVec T : QExt K q n)
          (basisVec (S \ T) : QExt K q n) := by
  obtain ⟨haS, hbS⟩ := hS
  have hab : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [comulKLinear_basisVec]
  symm
  refine Finset.sum_bij'
    (fun T _ ↦ if (⟨i.val + 1, by omega⟩ : Fin n) ∈ T then
      swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ else T)
    (fun T' _ ↦ if (⟨i.val, by omega⟩ : Fin n) ∈ T' then
      swapElem T' ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ else T') ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hTS := mem_powerset.mp hT
    refine mem_powerset.mpr fun x hx ↦ ?_
    split_ifs at hx with haT
    · rcases swapElem_mem_iff.mp hx with rfl | ⟨hxa, hxT⟩
      · exact swapElem_mem_iff.mpr (Or.inl rfl)
      · exact swapElem_mem_iff.mpr (Or.inr ⟨hxa, hTS hxT⟩)
    · exact swapElem_mem_iff.mpr (Or.inr ⟨fun h ↦ haT (h ▸ hx), hTS hx⟩)
  · intro T' hT'
    have hTS := mem_powerset.mp hT'
    refine mem_powerset.mpr fun x hx ↦ ?_
    split_ifs at hx with hbT
    · rcases swapElem_mem_iff.mp hx with rfl | ⟨hxb, hxT⟩
      · exact haS
      · exact (swapElem_mem_iff.mp (hTS hxT)).resolve_left hxb |>.right
    · rcases swapElem_mem_iff.mp (hTS hx) with rfl | ⟨_, hxS⟩
      · exact absurd hx hbT
      · exact hxS
  · intro T hT
    have hbT : (⟨i.val, by omega⟩ : Fin n) ∉ T := fun h ↦ hbS (mem_powerset.mp hT h)
    split_ifs with haT hb
    · exact swapElem_swapElem haT hbT
    · exact absurd (swapElem_mem_iff.mpr (Or.inl rfl)) hb
    · rfl
  · intro T' hT'
    have haT : (⟨i.val + 1, by omega⟩ : Fin n) ∉ T' := fun h ↦
      (swapElem_mem_iff.mp (mem_powerset.mp hT' h)).elim hab fun h' ↦ h'.left rfl
    split_ifs with hbT ha
    · exact swapElem_swapElem hbT haT
    · exact absurd (swapElem_mem_iff.mpr (Or.inl rfl)) ha
    · rfl
  · intro T hT
    have hTS := mem_powerset.mp hT
    have hbT : (⟨i.val, by omega⟩ : Fin n) ∉ T := fun h ↦ hbS (hTS h)
    have hbST : (⟨i.val, by omega⟩ : Fin n) ∉ S \ T := fun h ↦ hbS (mem_sdiff.mp h).left
    rw [uqSlE_smul_tmul_basisVec hq]
    by_cases haT : (⟨i.val + 1, by omega⟩ : Fin n) ∈ T
    · have haST : (⟨i.val + 1, by omega⟩ : Fin n) ∉ S \ T := fun h ↦ (mem_sdiff.mp h).right haT
      have hkw : qExtKWeight q i (S \ T) = 1 := by simp [qExtKWeight, haST, hbST]
      simp only [haT, hbT, haST, not_false_eq_true, and_self, false_and, ↓reduceIte, hkw,
        one_smul, add_zero, comulCoeff_swapElem_of_mem i hTS hbS haT,
        sdiff_swapElem_self hab haS hbS (swapElem_mem_iff.mpr (Or.inl rfl)),
        swapElem_swapElem haT hbT]
    · have haST : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S \ T := mem_sdiff.mpr ⟨haS, haT⟩
      simp only [haT, haST, hbST, not_false_eq_true, and_self, false_and, ↓reduceIte, zero_add,
        comulCoeff_swapElem_of_notMem i hTS haS hbS haT, sdiff_swapElem_notMem hab hbT]

/-- When $E_i x_S = 0$, the operator $E_i \otimes K_i + 1 \otimes E_i$ kills $\Delta(x_S)$: if
$i + 1 \notin S$ every term vanishes, and if $i + 1, i \in S$ the terms cancel in pairs
$T \leftrightarrow T \setminus \{i + 1\} \cup \{i\}$. -/
private theorem sum_comulCoeff_smul_uqSlE_eq_zero (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1))
    (S : Finset (Fin n))
    (hS : ¬((⟨i.val + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S)) :
    ∑ T ∈ S.powerset, comulCoeff q S T • uqSlE q i •
      BialgebraModule.tmul K (UqSl K q n) (basisVec T : QExt K q n)
          (basisVec (S \ T) : QExt K q n) = 0 := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  have hab : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  by_cases haS : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S
  swap
  · refine Finset.sum_eq_zero fun T hT ↦ ?_
    have haT : (⟨i.val + 1, by omega⟩ : Fin n) ∉ T := fun h ↦ haS (mem_powerset.mp hT h)
    have haST : (⟨i.val + 1, by omega⟩ : Fin n) ∉ S \ T := fun h ↦ haS (mem_sdiff.mp h).left
    simp [uqSlE_smul_tmul_basisVec hq, haT, haST]
  have hbS : (⟨i.val, by omega⟩ : Fin n) ∈ S := by
    by_contra hbS; exact hS ⟨haS, hbS⟩
  -- The terms at `T` and at `T \ {i + 1} ∪ {i}` cancel.
  have hpair : ∀ T ⊆ S, (⟨i.val + 1, by omega⟩ : Fin n) ∈ T → (⟨i.val, by omega⟩ : Fin n) ∉ T →
      comulCoeff q S T • uqSlE q i •
        BialgebraModule.tmul K (UqSl K q n) (basisVec T : QExt K q n)
          (basisVec (S \ T) : QExt K q n) +
      comulCoeff q S (swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) • uqSlE q i •
        BialgebraModule.tmul K (UqSl K q n)
          (basisVec (swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) : QExt K q n)
          (basisVec (S \ swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) : QExt K q n) =
        0 := by
    intro T hTS haT hbT
    have haT' : (⟨i.val + 1, by omega⟩ : Fin n) ∉
        swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ := fun h ↦
      (swapElem_mem_iff.mp h).elim hab fun h' ↦ h'.left rfl
    have hsd := sdiff_swapElem_of_mem hab haS haT hbT
    have haST : (⟨i.val + 1, by omega⟩ : Fin n) ∉ S \ T := fun h ↦ (mem_sdiff.mp h).right haT
    have hbST : (⟨i.val, by omega⟩ : Fin n) ∈ S \ T := mem_sdiff.mpr ⟨hbS, hbT⟩
    have haST' : (⟨i.val + 1, by omega⟩ : Fin n) ∈
        swapElem (S \ T) ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ :=
      swapElem_mem_iff.mpr (Or.inl rfl)
    have hbST' : (⟨i.val, by omega⟩ : Fin n) ∉
        swapElem (S \ T) ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := fun h ↦
      (swapElem_mem_iff.mp h).elim hab.symm fun h' ↦ h'.left rfl
    have hkw : qExtKWeight q i (S \ T) = q := by simp [qExtKWeight, haST, hbST]
    rw [uqSlE_smul_tmul_basisVec hq, uqSlE_smul_tmul_basisVec hq, hsd,
      comulCoeff_swapElem_right hq0 i haS hbS haT hbT]
    simp only [haT, hbT, haST, haT', haST', hbST', not_false_eq_true, and_self, false_and,
      ↓reduceIte, hkw, add_zero, zero_add, swapElem_swapElem hbST haST, smul_smul]
    rw [← add_smul, mul_comm, neg_mul, add_neg_cancel, zero_smul]
  have hzero : ∀ T ⊆ S, ¬((⟨i.val + 1, by omega⟩ : Fin n) ∈ T ∧ (⟨i.val, by omega⟩ : Fin n) ∉ T) →
      ¬((⟨i.val, by omega⟩ : Fin n) ∈ T ∧ (⟨i.val + 1, by omega⟩ : Fin n) ∉ T) →
      comulCoeff q S T • uqSlE q i •
        BialgebraModule.tmul K (UqSl K q n) (basisVec T : QExt K q n)
          (basisVec (S \ T) : QExt K q n) = 0 := by
    intro T hTS h1 h2
    have h3 : ¬((⟨i.val + 1, by omega⟩ : Fin n) ∈ S \ T ∧
        (⟨i.val, by omega⟩ : Fin n) ∉ S \ T) := by
      simp only [mem_sdiff, haS, hbS, true_and]; tauto
    rw [uqSlE_smul_tmul_basisVec hq, ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false h3), add_zero, smul_zero]
  refine Finset.sum_involution
    (fun T _ ↦
      if (⟨i.val + 1, by omega⟩ : Fin n) ∈ T ∧ (⟨i.val, by omega⟩ : Fin n) ∉ T then
        swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩
      else if (⟨i.val, by omega⟩ : Fin n) ∈ T ∧ (⟨i.val + 1, by omega⟩ : Fin n) ∉ T then
        swapElem T ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
      else T) ?_ ?_ ?_ ?_
  · intro T hT
    have hTS := mem_powerset.mp hT
    split_ifs with h1 h2
    · exact hpair T hTS h1.left h1.right
    · have h := hpair (swapElem T ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
        (fun x hx ↦ (swapElem_mem_iff.mp hx).elim (fun h ↦ h ▸ haS) fun h ↦ hTS h.right)
        (swapElem_mem_iff.mpr (Or.inl rfl))
        (fun h ↦ (swapElem_mem_iff.mp h).elim hab.symm fun h' ↦ h'.left rfl)
      rw [swapElem_swapElem h2.left h2.right] at h
      rw [add_comm]; exact h
    · rw [hzero T hTS h1 h2, add_zero]
  · intro T hT hne
    have hTS := mem_powerset.mp hT
    split_ifs with h1 h2
    · exact fun h ↦ h1.right (h ▸ swapElem_mem_iff.mpr (Or.inl rfl))
    · exact fun h ↦ h2.right (h ▸ swapElem_mem_iff.mpr (Or.inl rfl))
    · exact absurd (hzero T hTS h1 h2) hne
  · intro T hT
    have hTS := mem_powerset.mp hT
    split_ifs with h1 h2
    · exact mem_powerset.mpr fun x hx ↦
        (swapElem_mem_iff.mp hx).elim (fun h ↦ h ▸ hbS) fun h ↦ hTS h.right
    · exact mem_powerset.mpr fun x hx ↦
        (swapElem_mem_iff.mp hx).elim (fun h ↦ h ▸ haS) fun h ↦ hTS h.right
    · exact hT
  · intro T hT
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact absurd (swapElem_mem_iff.mpr (Or.inl rfl)) h2.right
    · exact swapElem_swapElem h1.left h1.right
    · exact absurd ⟨swapElem_mem_iff.mpr (Or.inl rfl),
        fun h ↦ (swapElem_mem_iff.mp h).elim hab fun h' ↦ h'.left rfl⟩ h3
    · exact swapElem_swapElem h4.left h4.right
    · exact absurd (swapElem_mem_iff.mpr (Or.inl rfl)) h6.right
    · exact absurd ⟨swapElem_mem_iff.mpr (Or.inl rfl),
        fun h ↦ (swapElem_mem_iff.mp h).elim hab.symm fun h' ↦ h'.left rfl⟩ h5
    · rfl

private theorem comulKLinear_smul_uqSlE (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1))
    (S : Finset (Fin n)) :
    comulKLinear q n (uqSlE q i • basisVec S) = uqSlE q i • comulKLinear q n (basisVec S) := by
  rw [comulKLinear_basisVec, Finset.smul_sum, uqSlE_smul_basisVec hq]
  simp only [smul_comm (uqSlE q i)]
  split_ifs with hS
  · exact comulKLinear_smul_uqSlE_of_mem hq i S hS
  · rw [map_zero, sum_comulCoeff_smul_uqSlE_eq_zero hq i S hS]


/-- The coproduct intertwines the order reversal with the flipped order reversal of the tensor
product. -/
private theorem revTensor_comulKLinear (v : QExt K q n) :
    revTensor q n (comulKLinear q n v) = comulKLinear q n (rev v) := by
  induction v using induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [map_smul, hx]
  | basisVec S =>
    rw [rev_basisVec, comulKLinear_basisVec, comulKLinear_basisVec, map_sum]
    refine Finset.sum_bij' (fun T _ ↦ (S \ T).map Fin.revPerm.toEmbedding)
      (fun T' _ ↦ (S \ T'.map Fin.revPerm.toEmbedding)) ?_ ?_ ?_ ?_ ?_
    · intro T _
      exact mem_powerset.mpr (map_subset_map.mpr sdiff_subset)
    · intro T' _
      exact mem_powerset.mpr sdiff_subset
    · intro T hT
      rw [map_rev_map_rev, Finset.sdiff_sdiff_eq_self (mem_powerset.mp hT)]
    · intro T' hT'
      have h : T'.map Fin.revPerm.toEmbedding ⊆ S := by
        rw [← map_rev_map_rev S]; exact map_subset_map.mpr (mem_powerset.mp hT')
      rw [← map_rev_map_rev T', map_rev_map_rev (T'.map _), Finset.sdiff_sdiff_eq_self h,
        map_rev_map_rev]
    · intro T hT
      have hTS := mem_powerset.mp hT
      rw [map_smul, revTensor_tmul, rev_basisVec, rev_basisVec, ← map_sdiff,
        Finset.sdiff_sdiff_eq_self hTS, comulCoeff, comulCoeff, ← map_sdiff,
        Finset.sdiff_sdiff_eq_self hTS, invCount_map_rev, card_map, card_map,
        mul_comm (S \ T).card]

/-- The coproduct commutes with $F_i$: by order reversal this is the statement for
$E_{n - 2 - i}$. -/
private theorem comulKLinear_smul_uqSlF (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1))
    (S : Finset (Fin n)) :
    comulKLinear q n (uqSlF q i • basisVec S) = uqSlF q i • comulKLinear q n (basisVec S) := by
  apply (revTensor q n).injective
  rw [revTensor_comulKLinear, rev_uqSlF_smul hq,
    map_smul_of_basisVec _ _ (comulKLinear_smul_uqSlE hq i.rev),
    ← revTensor_comulKLinear, revTensor_uqSlF_smul hq]

private theorem comulKLinear_smul_uqSlK (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1))
    (S : Finset (Fin n)) :
    comulKLinear q n (uqSlK q i • basisVec S) = uqSlK q i • comulKLinear q n (basisVec S) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [uqSlK_smul_basisVec hq, map_smul, comulKLinear_basisVec, smul_sum, smul_sum]
  refine sum_congr rfl fun T hT ↦ ?_
  rw [smul_comm (uqSlK q i), smul_tmul_of_comul_single (comul_uqSlK q i),
    uqSlK_smul_basisVec hq, uqSlK_smul_basisVec hq,
    ← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have hkw := qExtKWeight_union hq0 i (disjoint_sdiff_self_right : Disjoint T (S \ T))
  rw [union_sdiff_of_subset (mem_powerset.mp hT)] at hkw
  rw [← hkw]; ring

private theorem comulKLinear_smul_uqSlKInv (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1))
    (S : Finset (Fin n)) :
    comulKLinear q n (uqSlKInv q i • basisVec S) =
      uqSlKInv q i • comulKLinear q n (basisVec S) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [uqSlKInv_smul_basisVec hq, map_smul, comulKLinear_basisVec, smul_sum, smul_sum]
  refine sum_congr rfl fun T hT ↦ ?_
  rw [smul_comm (uqSlKInv q i), smul_tmul_of_comul_single (comul_uqSlKInv q i),
    uqSlKInv_smul_basisVec hq, uqSlKInv_smul_basisVec hq,
    ← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have hkw := qExtKWeight_union (inv_ne_zero hq0) i
    (disjoint_sdiff_self_right : Disjoint T (S \ T))
  rw [union_sdiff_of_subset (mem_powerset.mp hT)] at hkw
  rw [← hkw]; ring

/-- **Lemma 3.1.1 (`lem:slnmaps`)** for the coproduct: the comultiplication of the quantum
exterior algebra $\bigwedge_q^\bullet \mathbb{C}_q^n$ of Lemma 3.1.2 is a map of
$U_q(\mathfrak{sl}_n)$-modules $\bigwedge_q^\bullet \to \bigwedge_q^\bullet \otimes
\bigwedge_q^\bullet$, that is, $\bigwedge_q^\bullet \mathbb{C}_q^n$ is a module coalgebra
(`arXiv:1210.6437v4`, §3.1). -/
def comulHom (q : K) (n : ℕ) :
    QExt K q n →ₗ[UqSl K q n] BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n) :=
  let φ := comulKLinear q n
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := uqSl_linear_of_ne φ (fun hq ↦ isCounitAction hq n)
      (fun hq ↦ (isCounitAction hq n).tensor (isCounitAction hq n))
      fun hq ↦ uqSl_linear_of_generators φ
        (fun i ↦ map_smul_of_basisVec φ (uqSlE q i) (comulKLinear_smul_uqSlE hq i))
        (fun i ↦ map_smul_of_basisVec φ (uqSlF q i) (comulKLinear_smul_uqSlF hq i))
        (fun i ↦ map_smul_of_basisVec φ (uqSlK q i) (comulKLinear_smul_uqSlK hq i))
        (fun i ↦ map_smul_of_basisVec φ (uqSlKInv q i) (comulKLinear_smul_uqSlKInv hq i)) }

/-- The module map `QExt.comulHom` is the coproduct of $\bigwedge_q^\bullet \mathbb{C}_q^n$. -/
@[simp]
theorem tensorEquiv_comulHom (x : QExt K q n) :
    BialgebraModule.tensorEquiv K (UqSl K q n) (QExt K q n) (QExt K q n) (comulHom q n x) =
      Coalgebra.comul (R := K) x :=
  LinearEquiv.apply_symm_apply _ _

/-- The module map `QExt.comulHom` on the basis vector $x_S$. -/
theorem comulHom_basisVec (S : Finset (Fin n)) :
    comulHom q n (basisVec S) =
      ∑ T ∈ S.powerset,
        ((-1 : K) ^ (T.card * (S \ T).card) * (-q) ^ (-(invCount (S \ T) T : ℤ))) •
          BialgebraModule.tmul K (UqSl K q n) (basisVec T) (basisVec (S \ T)) :=
  comulKLinear_basisVec S

/-- **Lemma 3.1.2 (`le:coalg`)** for module maps: the coproduct `QExt.comulHom` of
$\bigwedge_q^\bullet \mathbb{C}_q^n$ is coassociative,
$\alpha \circ (\Delta \otimes 1) \circ \Delta = (1 \otimes \Delta) \circ \Delta$, for every
`q : K`. -/
theorem comulHom_coassoc (x : QExt K q n) :
    BialgebraModule.assoc K (UqSl K q n) (QExt K q n) (QExt K q n) (QExt K q n)
        (BialgebraModule.tensorMap K (UqSl K q n) (comulHom q n) LinearMap.id (comulHom q n x)) =
      BialgebraModule.tensorMap K (UqSl K q n) LinearMap.id (comulHom q n) (comulHom q n x) := by
  let e := BialgebraModule.tensorEquiv K (UqSl K q n) (QExt K q n) (QExt K q n)
  have h1 : TensorProduct.map e.toLinearMap LinearMap.id ∘ₗ
      TensorProduct.map ((comulHom q n).restrictScalars K)
        ((LinearMap.id : QExt K q n →ₗ[UqSl K q n] QExt K q n).restrictScalars K) =
      (Coalgebra.comul (R := K) (A := QExt K q n)).rTensor (QExt K q n) :=
    TensorProduct.ext' fun a b ↦ by simp [e]
  have h2 : TensorProduct.map
        ((LinearMap.id : QExt K q n →ₗ[UqSl K q n] QExt K q n).restrictScalars K)
        ((comulHom q n).restrictScalars K) =
      TensorProduct.map LinearMap.id e.symm.toLinearMap ∘ₗ
        (Coalgebra.comul (R := K) (A := QExt K q n)).lTensor (QExt K q n) :=
    TensorProduct.ext' fun a b ↦ by simp [e, ← tensorEquiv_comulHom]
  apply (BialgebraModule.tensorEquiv K (UqSl K q n) (QExt K q n)
    (BialgebraModule.Tensor K (UqSl K q n) (QExt K q n) (QExt K q n))).injective
  rw [BialgebraModule.tensorEquiv_assoc, BialgebraModule.tensorEquiv_tensorMap,
    BialgebraModule.tensorEquiv_tensorMap, tensorEquiv_comulHom,
    ← LinearMap.comp_apply (TensorProduct.map e.toLinearMap LinearMap.id), h1, h2,
    LinearMap.comp_apply, Coalgebra.coassoc_apply]

end QExt

end GeneratingMapsMul

end Papers.arxiv_1210_6437
