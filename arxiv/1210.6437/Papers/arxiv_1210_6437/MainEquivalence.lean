/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.Laddering
public import Papers.arxiv_1210_6437.Ladders
public import Papers.arxiv_1210_6437.QuantumSkewHowe

/-!
# Main Equivalence Theorem: $\mathcal{S}p(\mathrm{SL}_n) \simeq \mathcal{R}ep(\mathrm{SL}_n)$

Proves **Main Theorem 3.3.1 (`thm:main`)** of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`, §§3.1, 5.3):

For a field $K$ of characteristic $0$ and a transcendental quantum parameter $q \in K$,
the $K$-linear strong monoidal pivotal functor
$$\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \longrightarrow \mathcal{R}ep(\mathrm{SL}_n)$$
(`gammaFunctor`) is an equivalence of categories (`gammaFunctor_isEquivalence`), and so an
equivalence of pivotal $K$-linear monoidal categories (`spiderEquivRepSLn`).

## Proof Overview

1. **Mod-$n$ central character vanishing** (`hom_fundTensorObj_eq_zero_of_sum_mod_ne`):
   The group-like Cartan element $Z_n = \prod_{j=1}^{n-1} K_j^j \in U_q(\mathfrak{sl}_n)$ acts on
   every basis vector $x_S \in \bigwedge_q^k \mathbb{C}_q^n$ by
   $q^{k - n \cdot \mathbf{1}_{n-1 \in S}}$,
   so on any tensor product $\bigwedge_q^{k_1} \otimes \cdots \otimes \bigwedge_q^{k_m}$ every
   eigenvector has eigenvalue $q^e$ with $e \equiv \sum k_j \pmod n$. Consequently,
   $\mathrm{Hom}_{U_q(\mathfrak{sl}_n)}(\Phi(\underline{k}), \Phi(\underline{l})) = 0$ whenever
   $\sum k_j \not\equiv \sum l_j \pmod n$.
2. **Faithfulness** (`gammaFunctor_faithful`):
   Any $f : X \to Y$ in `Spider` with $\Gamma_n(f) = 0$ is conjugated via the Laddering Theorem
   (`exists_iso_psiFunctor_map_conj`) to $\Psi_M^n(g)$; by Proposition 5.2.2
   (`psiCompGammaIsoPhi`) and faithfulness of $\Phi_M^n$ (`phiTruncFunctor_faithful`), $g = 0$
   and hence $f = 0$.
3. **Fullness** (`gammaFunctor_full`):
   Any $\varphi : \Gamma_n(X) \to \Gamma_n(Y)$ either vanishes
   (when $\sum k_i \not\equiv \sum l_j \pmod n$)
   or after padding with $0$- and $n$-strands (isomorphisms in `Spider`) lifts to equal-sum
   $n$-bounded weights of equal length $M$, where $\Phi_M^n$ is bijective
   (`phiTruncFunctor_map_bijective_of_weightSum_eq`).
4. **Essential surjectivity** (`gammaFunctor_essSurj`):
   Direct structural induction on `IsRepSLnObj`, using that `gammaFunctor` is strong monoidal
   (hence preserves unit, tensors, and right duals) and hits every fundamental representation
   $\bigwedge_q^k \mathbb{C}_q^n$ ($0 < k < n$).
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section MainEquivalence

variable {K : Type u} [Field K]

/-! ### 1. Group-like weight-sum element and mod-$n$ vanishing -/

/-- The group-like Cartan element $Z_n = \prod_{j=1}^{n-1} K_j^j \in U_q(\mathfrak{sl}_n)$, whose
action on $\bigwedge_q^k \mathbb{C}_q^n$ has eigenvalues $q^e$ with $e \equiv k \pmod n$. -/
private def weightSumElem (q : K) (n : ℕ) : UqSl K q n :=
  (List.finRange (n - 1)).foldr (fun j acc ↦ uqSlK q j ^ (j.val + 1) * acc) 1

private theorem weightSumElem_isGroupLike (q : K) (n : ℕ) :
    IsGroupLikeElem K (weightSumElem q n) := by
  unfold weightSumElem
  have hgl_one : IsGroupLikeElem K (1 : UqSl K q n) :=
    ⟨Bialgebra.counit_one, Bialgebra.comul_one⟩
  have hgl_mul : ∀ {x y : UqSl K q n}, IsGroupLikeElem K x → IsGroupLikeElem K y →
      IsGroupLikeElem K (x * y) := fun hx hy ↦
    ⟨by rw [Bialgebra.counit_mul, hx.counit_eq_one, hy.counit_eq_one, mul_one],
     by rw [Bialgebra.comul_mul, hx.comul_eq_tmul_self, hy.comul_eq_tmul_self,
          Algebra.TensorProduct.tmul_mul_tmul]⟩
  have hgl_pow : ∀ {x : UqSl K q n} (m : ℕ), IsGroupLikeElem K x →
      IsGroupLikeElem K (x ^ m) := by
    intro x m hx
    induction m with
    | zero => simpa only [pow_zero] using hgl_one
    | succ m ih => rw [pow_succ]; exact hgl_mul ih hx
  have hfold : ∀ (L : List (Fin (n - 1))),
      IsGroupLikeElem K (L.foldr (fun j acc ↦ uqSlK q j ^ (j.val + 1) * acc) 1) := by
    intro L
    induction L with
    | nil => exact hgl_one
    | cons j L ih =>
      simp only [List.foldr_cons]
      exact hgl_mul (hgl_pow (j.val + 1) ⟨counit_uqSlK q j, comul_uqSlK q j⟩) ih
  exact hfold (List.finRange (n - 1))

private theorem qExtKWeight_eq_zpow {q : K} {n : ℕ} (i : Fin (n - 1))
    (S : Finset (Fin n)) :
    qExtKWeight q i S =
      q ^ ((if (⟨i.val, by omega⟩ : Fin n) ∈ S then (1 : ℤ) else 0) -
        (if (⟨i.val + 1, by omega⟩ : Fin n) ∈ S then (1 : ℤ) else 0)) := by
  unfold qExtKWeight
  by_cases ha : (⟨i.val, by omega⟩ : Fin n) ∈ S <;>
    by_cases hb : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S <;>
    simp [ha, hb]

private theorem sum_weighted_diff {n : ℕ} (a : Fin n → ℤ) :
    ∀ (r : ℕ) (hr : r < n),
      ∑ j : Fin r, ((j.val + 1 : ℕ) : ℤ) * (a ⟨j.val, by omega⟩ - a ⟨j.val + 1, by omega⟩) =
        (∑ j : Fin r, a ⟨j.val, by omega⟩) - (r : ℤ) * a ⟨r, hr⟩
  | 0, _ => by simp
  | r + 1, hr => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_weighted_diff a r (by omega)]
    push_cast
    ring

private theorem weightSumElem_smul_basisVec {q : K} (hq : q - q⁻¹ ≠ 0) {n k : ℕ}
    {S : Finset (Fin n)} (hS : S.card = k) :
    ∃ e : ℤ, e ≡ (k : ℤ) [ZMOD (n : ℤ)] ∧
      weightSumElem q n • (QExtMod.basisVec S : QExtMod K q n k) =
        (q ^ e) • QExtMod.basisVec S := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  have hpow : ∀ (j : Fin (n - 1)) (m : ℕ),
      (uqSlK q j ^ m) • (QExtMod.basisVec S : QExtMod K q n k) =
        (qExtKWeight q j S ^ m) • QExtMod.basisVec S := by
    intro j m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_smul, ih, smul_comm, QExtMod.uqSlK_smul_basisVec hq, smul_smul, pow_succ',
        mul_comm]
  have hfold : ∀ (L : List (Fin (n - 1))),
      L.foldr (fun j acc ↦ uqSlK q j ^ (j.val + 1) * acc) 1 •
          (QExtMod.basisVec S : QExtMod K q n k) =
        (L.map fun j ↦ qExtKWeight q j S ^ (j.val + 1)).prod • QExtMod.basisVec S := by
    intro L
    induction L with
    | nil => simp
    | cons j L ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      rw [mul_smul, ih, smul_comm, hpow j (j.val + 1), smul_smul, mul_comm]
  have hprod_zpow : ∀ (L : List (Fin (n - 1))),
      (L.map fun j ↦ qExtKWeight q j S ^ (j.val + 1)).prod =
        q ^ (L.map fun j ↦ ((j.val + 1 : ℕ) : ℤ) *
          ((if (⟨j.val, by omega⟩ : Fin n) ∈ S then (1 : ℤ) else 0) -
            (if (⟨j.val + 1, by omega⟩ : Fin n) ∈ S then (1 : ℤ) else 0))).sum := by
    intro L
    induction L with
    | nil => simp
    | cons j L ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [ih, qExtKWeight_eq_zpow j S, ← zpow_natCast, ← zpow_mul, mul_comm,
        ← zpow_add₀ hq0]
      congr 1
      ring
  have hact : weightSumElem q n • (QExtMod.basisVec S : QExtMod K q n k) =
      q ^ ((List.finRange (n - 1)).map fun j ↦ ((j.val + 1 : ℕ) : ℤ) *
        ((if (⟨j.val, by omega⟩ : Fin n) ∈ S then (1 : ℤ) else 0) -
          (if (⟨j.val + 1, by omega⟩ : Fin n) ∈ S then (1 : ℤ) else 0))).sum •
        QExtMod.basisVec S := by
    unfold weightSumElem
    rw [hfold, hprod_zpow]
  refine ⟨_, ?_, hact⟩
  by_cases hn : n = 0
  · subst hn
    have hk0 : k = 0 := by
      have hcard := hS
      have hsub : S = ∅ := Finset.eq_empty_of_isEmpty S
      rw [hsub, Finset.card_empty] at hcard
      exact hcard.symm
    subst hk0
    simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let a : Fin n → ℤ := fun x ↦ if x ∈ S then 1 else 0
    have hsum_eq :
        ((List.finRange (n - 1)).map fun j ↦ ((j.val + 1 : ℕ) : ℤ) *
          ((if (⟨j.val, by omega⟩ : Fin n) ∈ S then (1 : ℤ) else 0) -
            (if (⟨j.val + 1, by omega⟩ : Fin n) ∈ S then (1 : ℤ) else 0))).sum =
        ∑ j : Fin (n - 1), ((j.val + 1 : ℕ) : ℤ) *
          (a ⟨j.val, by omega⟩ - a ⟨j.val + 1, by omega⟩) := by
      rw [← Fin.sum_univ_def]
    rw [hsum_eq, sum_weighted_diff a (n - 1) (by omega)]
    have hcard_sum : ∑ j : Fin (n - 1), a ⟨j.val, by omega⟩ + a ⟨n - 1, by omega⟩ =
        (k : ℤ) := by
      have h1 : ∑ x : Fin n, a x = (k : ℤ) := by
        simp only [a, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hS]
      have hsplit : n = (n - 1) + 1 := by omega
      have h2 : ∑ x : Fin n, a x = ∑ x : Fin ((n - 1) + 1), a ⟨x.val, by omega⟩ :=
        Finset.sum_equiv (finCongr hsplit) (by simp) (fun _ _ ↦ rfl)
      rw [← h1, h2, Fin.sum_univ_castSucc]
      rfl
    have hmod_eq :
        (∑ j : Fin (n - 1), a ⟨j.val, by omega⟩) - ((n - 1 : ℕ) : ℤ) * a ⟨n - 1, by omega⟩ =
        (k : ℤ) - (n : ℤ) * a ⟨n - 1, by omega⟩ := by
      have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [hn1]
      linarith
    rw [hmod_eq]
    rw [Int.ModEq, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]

/-- The $K$-linear endomorphism of a $U_q(\mathfrak{sl}_n)$-module given by `weightSumElem q n`. -/
private def weightSumLinMap (q : K) (n : ℕ) (M : FiniteHopfModuleCat K (UqSl K q n)) :
    M →ₗ[K] M where
  toFun v := weightSumElem q n • v
  map_add' x y := smul_add _ x y
  map_smul' c x := smul_comm _ c x

/-- The $K$-submodule of $M$ spanned by eigenvectors of `weightSumElem q n` with eigenvalue $q^e$
for some $e \equiv r \pmod n$. -/
private def weightSumModSpan (q : K) (n : ℕ) (r : ℤ)
    (M : FiniteHopfModuleCat K (UqSl K q n)) : Submodule K M :=
  ⨆ (e : ℤ) (_ : e ≡ r [ZMOD (n : ℤ)]),
    LinearMap.ker (weightSumLinMap q n M - (q ^ e) • LinearMap.id)

private theorem mem_weightSumModSpan_of_eig {q : K} {n : ℕ} {r e : ℤ}
    {M : FiniteHopfModuleCat K (UqSl K q n)} {v : M}
    (he : e ≡ r [ZMOD (n : ℤ)]) (hv : weightSumElem q n • v = (q ^ e) • v) :
    v ∈ weightSumModSpan q n r M := by
  refine Submodule.mem_iSup_of_mem e (Submodule.mem_iSup_of_mem he ?_)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  dsimp only [weightSumLinMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hv, sub_self]

private theorem weightSumModSpan_unit {q : K} (n : ℕ) :
    weightSumModSpan q n 0 (𝟙_ (FiniteHopfModuleCat K (UqSl K q n))) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  refine mem_weightSumModSpan_of_eig (e := 0) (Int.ModEq.refl 0) ?_
  have hc : Coalgebra.counit (R := K) (weightSumElem q n) = 1 :=
    (weightSumElem_isGroupLike q n).counit_eq_one
  apply (BialgebraModule.trivialEquiv K (UqSl K q n)).injective
  rw [BialgebraModule.trivialEquiv_smul, hc, zpow_zero, one_smul, one_mul]

private theorem weightSumModSpan_fundObj {q : K} (hq : q - q⁻¹ ≠ 0) (n k : ℕ) :
    weightSumModSpan q n (k : ℤ) (fundObj K q n k) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hsmulK : ∀ (c : K) (w : QExtMod K q n k),
      (fundObjEquiv q n k).symm (c • w) = c • (fundObjEquiv q n k).symm w := fun c w ↦
    ((fundObjEquiv q n k).restrictScalars K).symm.map_smul c w
  have hmem : ∀ w : QExtMod K q n k,
      (fundObjEquiv q n k).symm w ∈ weightSumModSpan q n (k : ℤ) (fundObj K q n k) :=
    qExtMod_induction
      (by simp)
      (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x hx ↦ by rw [hsmulK]; exact Submodule.smul_mem _ c hx)
      (fun S hS ↦ by
        obtain ⟨e, he, hv⟩ := weightSumElem_smul_basisVec hq (k := k) hS
        refine mem_weightSumModSpan_of_eig he ?_
        have hlin : (fundObjEquiv q n k).symm (weightSumElem q n • QExtMod.basisVec S) =
            weightSumElem q n • (fundObjEquiv q n k).symm (QExtMod.basisVec S) :=
          map_smul _ _ _
        rw [← hlin, hv, hsmulK])
  simpa using hmem (fundObjEquiv q n k v)

private theorem weightSumModSpan_tensor {q : K} (hq : q ≠ 0) {n : ℕ} {r₁ r₂ : ℤ}
    {X Y : FiniteHopfModuleCat K (UqSl K q n)}
    (hX : weightSumModSpan q n r₁ X = ⊤) (hY : weightSumModSpan q n r₂ Y = ⊤) :
    weightSumModSpan q n (r₁ + r₂) (X ⊗ Y) = ⊤ := by
  have hcomul : Coalgebra.comul (R := K) (weightSumElem q n) =
      weightSumElem q n ⊗ₜ[K] weightSumElem q n :=
    (weightSumElem_isGroupLike q n).comul_eq_tmul_self
  let e := BialgebraModule.tensorEquiv K (UqSl K q n) X Y
  have htmul_eq : ∀ (x : X) (y : Y),
      e.symm (x ⊗ₜ[K] y) = BialgebraModule.tmul K (UqSl K q n) x y := fun x y ↦ by
    apply e.injective
    simp [e, BialgebraModule.tensorEquiv_tmul]
  have htmul_smul : ∀ (x : X) (y : Y),
      weightSumElem q n • BialgebraModule.tmul K (UqSl K q n) x y =
        BialgebraModule.tmul K (UqSl K q n) (weightSumElem q n • x) (weightSumElem q n • y) :=
    fun x y ↦ by
      apply e.injective
      simp [e, BialgebraModule.tensorAction_apply, hcomul, BialgebraModule.tensorPairAction_tmul]
  rw [eq_top_iff]
  intro z _
  suffices ∀ t : (X : Type u) ⊗[K] (Y : Type u),
      e.symm t ∈ weightSumModSpan q n (r₁ + r₂) (X ⊗ Y) by
    simpa using this (e z)
  intro t
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | tmul x y =>
    rw [htmul_eq]
    have hx : x ∈ weightSumModSpan q n r₁ X := hX ▸ Submodule.mem_top
    have hy : y ∈ weightSumModSpan q n r₂ Y := hY ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | zero =>
      rw [← htmul_eq, TensorProduct.zero_tmul, map_zero]
      exact Submodule.zero_mem _
    | add x₁ x₂ _ _ h₁ h₂ =>
      rw [← htmul_eq, TensorProduct.add_tmul, map_add, htmul_eq, htmul_eq]
      exact Submodule.add_mem _ h₁ h₂
    | mem e₁ x hx₁ =>
      induction hx₁ using Submodule.iSup_induction' with
      | zero =>
        rw [← htmul_eq, TensorProduct.zero_tmul, map_zero]
        exact Submodule.zero_mem _
      | add x₁ x₂ _ _ h₁ h₂ =>
        rw [← htmul_eq, TensorProduct.add_tmul, map_add, htmul_eq, htmul_eq]
        exact Submodule.add_mem _ h₁ h₂
      | mem he₁ x hx₁ =>
        induction hy using Submodule.iSup_induction' with
        | zero =>
          rw [← htmul_eq, TensorProduct.tmul_zero, map_zero]
          exact Submodule.zero_mem _
        | add y₁ y₂ _ _ h₁ h₂ =>
          rw [← htmul_eq, TensorProduct.tmul_add, map_add, htmul_eq, htmul_eq]
          exact Submodule.add_mem _ h₁ h₂
        | mem e₂ y hy₁ =>
          induction hy₁ using Submodule.iSup_induction' with
          | zero =>
            rw [← htmul_eq, TensorProduct.tmul_zero, map_zero]
            exact Submodule.zero_mem _
          | add y₁ y₂ _ _ h₁ h₂ =>
            rw [← htmul_eq, TensorProduct.tmul_add, map_add, htmul_eq, htmul_eq]
            exact Submodule.add_mem _ h₁ h₂
          | mem he₂ y hy₁ =>
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
              sub_eq_zero] at hx₁ hy₁
            dsimp only [weightSumLinMap, LinearMap.coe_mk, AddHom.coe_mk] at hx₁ hy₁
            refine mem_weightSumModSpan_of_eig (e := e₁ + e₂) (he₁.add he₂) ?_
            rw [htmul_smul, hx₁, hy₁]
            apply e.injective
            -- Align `e` and the `K`-action on `BialgebraModule.Tensor` for `e.map_smul`.
            change e (BialgebraModule.tmul K (UqSl K q n) (q ^ e₁ • x) (q ^ e₂ • y)) =
              e ((q ^ (e₁ + e₂) : K) •
                (BialgebraModule.tmul K (UqSl K q n) x y :
                  BialgebraModule.Tensor K (UqSl K q n) X Y))
            rw [e.map_smul]
            simp only [e, BialgebraModule.tensorEquiv_tmul, ← TensorProduct.smul_tmul',
              TensorProduct.tmul_smul, smul_smul, ← zpow_add₀ hq, add_comm]

private theorem weightSumModSpan_fundTensorObj {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ),
      weightSumModSpan q n (∑ i : Fin m, (k i : ℤ)) (fundTensorObj K q n k) = ⊤
  | 0, k => by
    have h0 : (∑ i : Fin 0, (k i : ℤ)) = 0 := by simp
    rw [h0]
    exact weightSumModSpan_unit (q := q) n
  | m + 1, k => by
    have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
    rw [Fin.sum_univ_succ]
    exact weightSumModSpan_tensor hq0 (weightSumModSpan_fundObj hq n (k 0))
      (weightSumModSpan_fundTensorObj hq n (fun i ↦ k i.succ))

private theorem eq_zero_of_eigenvector_mem_span {V : Type*} [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (μ : K) {S : Finset K} (hμ : μ ∉ S) :
    ∀ {v : V} (_hv : T v = μ • v) {w : K → V} (_hw : ∀ a ∈ S, T (w a) = a • w a),
      v = ∑ a ∈ S, w a → v = 0 := by
  classical
  induction S using Finset.induction with
  | empty => intro v _ w _ heq; simpa using heq
  | @insert b s hbs ih =>
    intro v hv w hw heq
    have hμb : μ ≠ b := fun h ↦ hμ (h ▸ Finset.mem_insert_self b s)
    have hμs : μ ∉ s := fun h ↦ hμ (Finset.mem_insert_of_mem h)
    have hsub : (μ - b) • v = ∑ a ∈ s, (a - b) • w a := by
      have h1 : T v - b • v = (μ - b) • v := by rw [hv, sub_smul]
      rw [← h1, heq, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
        Finset.sum_insert hbs, hw b (Finset.mem_insert_self b s), sub_self, zero_add]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hw a (Finset.mem_insert_of_mem ha), sub_smul]
    have hzero : (μ - b) • v = 0 :=
      ih hμs (v := (μ - b) • v) (by rw [map_smul, hv, smul_comm])
        (w := fun a ↦ (a - b) • w a)
        (fun a ha ↦ by rw [map_smul, hw a (Finset.mem_insert_of_mem ha), smul_comm])
        hsub
    exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hμb)

private theorem eq_zero_of_eigenvector_mem_weightSumModSpan {q : K}
    (hq : IsGenericQuantumParameter q) {n : ℕ} {r e : ℤ}
    (hne : ¬ (e ≡ r [ZMOD (n : ℤ)]))
    {M : FiniteHopfModuleCat K (UqSl K q n)} {v : M}
    (hv : weightSumElem q n • v = (q ^ e) • v)
    (hmem : v ∈ weightSumModSpan q n r M) : v = 0 := by
  classical
  have hmem_fin : ∃ (S : Finset ℤ) (w : ℤ → M),
      (∀ a ∈ S, a ≡ r [ZMOD (n : ℤ)] ∧ weightSumElem q n • w a = (q ^ a) • w a) ∧
      v = ∑ a ∈ S, w a := by
    clear hv
    induction hmem using Submodule.iSup_induction' with
    | zero => exact ⟨∅, fun _ ↦ 0, by simp, by simp⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨S₁, w₁, hw₁, hx₁⟩
      rcases ih₂ with ⟨S₂, w₂, hw₂, hx₂⟩
      refine ⟨S₁ ∪ S₂, fun b ↦ (if b ∈ S₁ then w₁ b else 0) + (if b ∈ S₂ then w₂ b else 0),
        fun b hb ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp hb with h1 | h2
        · by_cases h2' : b ∈ S₂
          · refine ⟨(hw₁ b h1).left, ?_⟩
            simp only [h1, h2', ↓reduceIte, smul_add, (hw₁ b h1).right, (hw₂ b h2').right]
          · refine ⟨(hw₁ b h1).left, ?_⟩
            simp only [h1, h2', ↓reduceIte, add_zero, (hw₁ b h1).right]
        · by_cases h1' : b ∈ S₁
          · refine ⟨(hw₁ b h1').left, ?_⟩
            simp only [h1', h2, ↓reduceIte, smul_add, (hw₁ b h1').right, (hw₂ b h2).right]
          · refine ⟨(hw₂ b h2).left, ?_⟩
            simp only [h1', h2, ↓reduceIte, zero_add, (hw₂ b h2).right]
      · rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
          Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, hx₁, hx₂]
    | mem a x hx =>
      induction hx using Submodule.iSup_induction' with
      | zero => exact ⟨∅, fun _ ↦ 0, by simp, by simp⟩
      | add x₁ x₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨S₁, w₁, hw₁, hx₁⟩
        rcases ih₂ with ⟨S₂, w₂, hw₂, hx₂⟩
        refine ⟨S₁ ∪ S₂, fun b ↦ (if b ∈ S₁ then w₁ b else 0) + (if b ∈ S₂ then w₂ b else 0),
          fun b hb ↦ ?_, ?_⟩
        · rcases Finset.mem_union.mp hb with h1 | h2
          · by_cases h2' : b ∈ S₂
            · refine ⟨(hw₁ b h1).left, ?_⟩
              simp only [h1, h2', ↓reduceIte, smul_add, (hw₁ b h1).right, (hw₂ b h2').right]
            · refine ⟨(hw₁ b h1).left, ?_⟩
              simp only [h1, h2', ↓reduceIte, add_zero, (hw₁ b h1).right]
          · by_cases h1' : b ∈ S₁
            · refine ⟨(hw₁ b h1').left, ?_⟩
              simp only [h1', h2, ↓reduceIte, smul_add, (hw₁ b h1').right, (hw₂ b h2).right]
            · refine ⟨(hw₂ b h2).left, ?_⟩
              simp only [h1', h2, ↓reduceIte, zero_add, (hw₂ b h2).right]
        · rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
            Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, hx₁, hx₂]
      | mem ha x hx' =>
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero] at hx'
        exact ⟨{a}, fun _ ↦ x, fun b hb ↦ by rw [Finset.mem_singleton.mp hb]; exact ⟨ha, hx'⟩,
          by simp⟩
  rcases hmem_fin with ⟨S, w, hw, hv_eq⟩
  have hzpow_inj : Function.Injective (fun a : ℤ ↦ q ^ a) := by
    intro a b hab
    dsimp only at hab
    have hq0 : q ≠ 0 := hq.ne_zero
    by_cases hle : a ≤ b
    · have h1 : q ^ (b - a).toNat = 1 := by
        have hba : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
        rw [← zpow_natCast, hba, zpow_sub₀ hq0, hab, div_self (zpow_ne_zero b hq0)]
      have h0 : (b - a).toNat = 0 := hq.pow_injective (h1.trans (pow_zero q).symm)
      omega
    · have h1 : q ^ (a - b).toNat = 1 := by
        have hab' : ((a - b).toNat : ℤ) = a - b := Int.toNat_of_nonneg (by omega)
        rw [← zpow_natCast, hab', zpow_sub₀ hq0, hab, div_self (zpow_ne_zero b hq0)]
      have h0 : (a - b).toNat = 0 := hq.pow_injective (h1.trans (pow_zero q).symm)
      omega
  have hμ_notin : q ^ e ∉ S.image (fun a : ℤ ↦ q ^ a) := by
    intro h
    rcases Finset.mem_image.mp h with ⟨a, haS, hae⟩
    have hea : e = a := hzpow_inj hae.symm
    exact hne (hea ▸ (hw a haS).left)
  let w' : K → M := fun c ↦ if h : ∃ a ∈ S, q ^ a = c then w (Classical.choose h) else 0
  have hw' : ∀ c ∈ S.image (fun a : ℤ ↦ q ^ a),
      weightSumLinMap q n M (w' c) = c • w' c := by
    intro c hc
    have hex : ∃ a ∈ S, q ^ a = c := Finset.mem_image.mp hc
    simp only [w', hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    dsimp only [weightSumLinMap, LinearMap.coe_mk, AddHom.coe_mk]
    calc weightSumElem q n • w (Classical.choose hex)
        = (q ^ Classical.choose hex) • w (Classical.choose hex) := (hw _ hspec.left).right
      _ = c • w (Classical.choose hex) := by rw [hspec.right]
  have hv_eq' : v = ∑ c ∈ S.image (fun a : ℤ ↦ q ^ a), w' c := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hzpow_inj h)]
    rw [hv_eq]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hex : ∃ a' ∈ S, q ^ a' = q ^ a := ⟨a, ha, rfl⟩
    simp only [w', hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    rw [hzpow_inj hspec.right]
  exact eq_zero_of_eigenvector_mem_span (weightSumLinMap q n M) (q ^ e) hμ_notin hv hw' hv_eq'

/-- **Mod-$n$ vanishing**: for a generic quantum parameter $q$, there are no nonzero
$U_q(\mathfrak{sl}_n)$-module homomorphisms between $\bigwedge_q^{k_1} \otimes \cdots \otimes
\bigwedge_q^{k_{m_1}}$ and $\bigwedge_q^{l_1} \otimes \cdots \otimes \bigwedge_q^{l_{m_2}}$
whenever $\sum k_i \not\equiv \sum l_j \pmod n$. -/
theorem hom_fundTensorObj_eq_zero_of_sum_mod_ne {q : K} (hq : IsGenericQuantumParameter q)
    {n m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ)
    (hne : ¬ ((∑ i : Fin m₁, (k i : ℤ)) ≡ (∑ j : Fin m₂, (l j : ℤ)) [ZMOD (n : ℤ)]))
    (f : fundTensorObj K q n k ⟶ fundTensorObj K q n l) :
    f = 0 := by
  apply FiniteHopfModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  -- Unfold `(0 : _ ⟶ _).hom.hom x` to `0`.
  change f.hom.hom x = 0
  have hx : x ∈ weightSumModSpan q n (∑ i : Fin m₁, (k i : ℤ))
      (fundTensorObj K q n k) := by
    rw [weightSumModSpan_fundTensorObj hq.sub_inv_ne_zero]; exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | zero => exact map_zero _
  | add x₁ x₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
  | mem e x hx₁ =>
    induction hx₁ using Submodule.iSup_induction' with
    | zero => exact map_zero _
    | add x₁ x₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
    | mem he x hx₁ =>
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hx₁
      dsimp only [weightSumLinMap, LinearMap.coe_mk, AddHom.coe_mk] at hx₁
      have hfx_eig : weightSumElem q n • f.hom.hom x = (q ^ e) • f.hom.hom x := by
        rw [← f.hom.hom.map_smul (weightSumElem q n) x, hx₁]
        exact (f.hom.hom.restrictScalars K).map_smul (q ^ e) x
      have hfx_mem : f.hom.hom x ∈ weightSumModSpan q n (∑ j : Fin m₂, (l j : ℤ))
          (fundTensorObj K q n l) := by
        rw [weightSumModSpan_fundTensorObj hq.sub_inv_ne_zero]; exact Submodule.mem_top
      exact eq_zero_of_eigenvector_mem_weightSumModSpan hq (fun h ↦ hne (he.symm.trans h))
        hfx_eig hfx_mem

/-! ### 2. Faithfulness of $\Gamma_n$ -/

/-- **Main Theorem 3.3.1 (`thm:main`, faithfulness)**: for transcendental $q \in K$
in characteristic $0$, the functor $\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \to
\mathcal{R}ep(\mathrm{SL}_n)$ is faithful. -/
theorem gammaFunctor_faithful [CharZero K] {q : K} (hq : Transcendental ℚ q) (n : ℕ) :
    (gammaFunctor (isGenericQuantumParameter_of_transcendental hq) n).Faithful := by
  let hq' := isGenericQuantumParameter_of_transcendental hq
  refine ⟨fun {X Y} {f₁ f₂} hmap ↦ ?_⟩
  have hsub : (gammaFunctor hq' n).map (f₁ - f₂) = 0 := by
    rw [Functor.map_sub, hmap, sub_self]
  obtain ⟨M, A, B, eX, eY, g, hfg⟩ := exists_iso_psiFunctor_map_conj (f₁ - f₂)
  have hzero_psi :
      (psiFunctor K q M n ⋙ gammaFunctor hq' n ⋙ (repSLnProp K q n).ι).map g =
        0 := by
    let F := gammaFunctor hq' n ⋙ (repSLnProp K q n).ι
    have h1 : F.map (f₁ - f₂) = 0 := by
      dsimp only [F, Functor.comp_map]
      rw [hsub]; exact (repSLnProp K q n).ι.map_zero _ _
    rw [hfg, Functor.map_comp, Functor.map_comp] at h1
    have h2 := congrArg (fun u ↦ (F.mapIso eX).inv ≫ u ≫ (F.mapIso eY).hom) h1
    simp only [Functor.mapIso_inv, Functor.mapIso_hom, Category.assoc,
      Limits.comp_zero, Limits.zero_comp] at h2
    have hL : F.map eX.inv ≫ F.map eX.hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    have hR : F.map eY.inv ≫ F.map eY.hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    rw [← Category.assoc (F.map eX.inv), hL, Category.id_comp, hR, Category.comp_id] at h2
    exact h2
  have hphi_zero :
      (phiTruncFunctor hq' M n).map ((dotNBoundedIncl K q M n).map g) = 0 := by
    have hnat := (psiCompGammaIsoPhi hq' M n).hom.naturality g
    rw [hzero_psi, Limits.zero_comp] at hnat
    have h2 := congrArg ((psiCompGammaIsoPhi hq' M n).inv.app A ≫ ·) hnat.symm
    simp only [Iso.inv_hom_id_app_assoc, Limits.comp_zero] at h2
    exact h2
  have hphi_eq :
      (phiTruncFunctor hq' M n).map ((dotNBoundedIncl K q M n).map g) =
        (phiTruncFunctor hq' M n).map (0 : A.obj ⟶ B.obj) := by
    rw [hphi_zero, Functor.map_zero]
  have : (phiTruncFunctor hq' M n).Faithful := phiTruncFunctor_faithful hq M n
  have hg0 : (dotNBoundedIncl K q M n).map g = 0 :=
    (phiTruncFunctor hq' M n).map_injective hphi_eq
  have hg : g = 0 := ObjectProperty.hom_ext _ hg0
  have hf0 : f₁ - f₂ = 0 := by
    rw [hfg, hg, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
  exact sub_eq_zero.mp hf0

/-! ### 3. Fullness of $\Gamma_n$ -/

private theorem exists_ofFn_eq {m m' : ℕ} (h : m = m') (f : Fin m' → ℕ) :
    ∃ g : Fin m → ℕ, List.ofFn g = List.ofFn f := by
  subst h
  exact ⟨f, rfl⟩

private theorem le_of_ofFn_eq {m m' n : ℕ} {g : Fin m → ℕ} {f : Fin m' → ℕ}
    (h : List.ofFn g = List.ofFn f) (hf : ∀ j, f j ≤ n) (i : Fin m) : g i ≤ n := by
  have hmem : g i ∈ List.ofFn f := by
    rw [← h]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hmem
  rw [← hj]
  exact hf j

private theorem sum_eq_of_ofFn_eq {m m' : ℕ} {g : Fin m → ℕ} {f : Fin m' → ℕ}
    (h : List.ofFn g = List.ofFn f) : ∑ i, g i = ∑ j, f j := by
  rw [← List.sum_ofFn, ← List.sum_ofFn, h]

private theorem weightSum_natToGlWeight {m : ℕ} (k : Fin m → ℕ) :
    weightSum (natToGlWeight k) = ∑ i : Fin m, (k i : ℤ) := rfl

private theorem sum_pad0n_int (n a b : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    ∑ i : Fin (m + b + a), (pad0n n a b k i : ℤ) =
      (b : ℤ) * (n : ℤ) + ∑ j : Fin m, (k j : ℤ) := by
  have h := sum_pad0n n a b k
  exact_mod_cast h

/-- **Main Theorem 3.3.1 (`thm:main`, fullness)**: for transcendental $q \in K$
in characteristic $0$, the functor $\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \to
\mathcal{R}ep(\mathrm{SL}_n)$ is full. -/
theorem gammaFunctor_full [CharZero K] {q : K} (hq : Transcendental ℚ q) (n : ℕ) :
    (gammaFunctor (isGenericQuantumParameter_of_transcendental hq) n).Full := by
  let hq' := isGenericQuantumParameter_of_transcendental hq
  refine ⟨fun {X Y} φ ↦ ?_⟩
  let xs := X.as.as.strands
  let ys := Y.as.as.strands
  let ι := (repSLnProp K q n).ι
  let F := gammaFunctor hq' n ⋙ ι
  by_cases hmod : (∑ i : Fin xs.length, (upWeight xs i : ℤ)) ≡
      (∑ j : Fin ys.length, (upWeight ys j : ℤ)) [ZMOD (n : ℤ)]
  · -- Equal weight sum mod `n`: pad with `0`- and `n`-strands to equal length `M` and equal sum!
    have hex_b : ∃ b₁ b₂ : ℕ,
        b₁ * n + ∑ i : Fin xs.length, upWeight xs i =
          b₂ * n + ∑ j : Fin ys.length, upWeight ys j := by
      by_cases hn0 : n = 0
      · subst hn0
        have hx0 : ∑ i : Fin xs.length, upWeight xs i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (upWeight_le xs i)
        have hy0 : ∑ j : Fin ys.length, upWeight ys j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ Nat.le_zero.mp (upWeight_le ys j)
        exact ⟨0, 0, by simp [hx0, hy0]⟩
      · have hdvd : (n : ℤ) ∣
            (∑ j : Fin ys.length, (upWeight ys j : ℤ)) -
              (∑ i : Fin xs.length, (upWeight xs i : ℤ)) :=
          Int.modEq_iff_dvd.mp hmod
        rcases hdvd with ⟨t, ht⟩
        by_cases ht0 : 0 ≤ t
        · refine ⟨t.toNat, 0, ?_⟩
          have ht' : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
          zify
          rw [ht']
          linarith
        · refine ⟨0, (-t).toNat, ?_⟩
          have ht' : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
          zify
          rw [ht']
          linarith
    rcases hex_b with ⟨b₁, b₂, hb_eq⟩
    let a₁ := ys.length + b₂
    let a₂ := xs.length + b₁
    have hM : (xs.length + b₁) + a₁ = (ys.length + b₂) + a₂ := by omega
    let M := (xs.length + b₁) + a₁
    let k' : Fin M → ℕ := pad0n n a₁ b₁ (upWeight xs)
    obtain ⟨l', hl'_eq⟩ := exists_ofFn_eq hM (pad0n n a₂ b₂ (upWeight ys))
    have hk' : IsNBounded n (natToGlWeight k') :=
      isNBounded_natToGlWeight (pad0n_le a₁ b₁ (upWeight_le xs))
    have hl' : IsNBounded n (natToGlWeight l') :=
      isNBounded_natToGlWeight (le_of_ofFn_eq hl'_eq (pad0n_le a₂ b₂ (upWeight_le ys)))
    let A : DotUqGlNBounded K q M n :=
      (ladderToDotNBounded K q M n).obj (LadderCat.ofWeight (natToGlWeight k') hk')
    let B : DotUqGlNBounded K q M n :=
      (ladderToDotNBounded K q M n).obj (LadderCat.ofWeight (natToGlWeight l') hl')
    let eX : X ≅ (psiFunctor K q M n).obj A :=
      spiderUpIso xs ≪≫ (padIso K q n a₁ b₁ (upWeight xs)).symm ≪≫
        (psiFunctorObjIso A).symm
    let eY : Y ≅ (psiFunctor K q M n).obj B :=
      spiderUpIso ys ≪≫ (padIso K q n a₂ b₂ (upWeight ys)).symm ≪≫
        (spiderUpTensorCongr hl'_eq).symm ≪≫
        (psiFunctorObjIso B).symm
    let iA : F.obj ((psiFunctor K q M n).obj A) ≅ (phiTruncFunctor hq' M n).obj A.obj :=
      (psiCompGammaIsoPhi hq' M n).app A
    let iB : F.obj ((psiFunctor K q M n).obj B) ≅ (phiTruncFunctor hq' M n).obj B.obj :=
      (psiCompGammaIsoPhi hq' M n).app B
    let ψ : (phiTruncFunctor hq' M n).obj A.obj ⟶ (phiTruncFunctor hq' M n).obj B.obj :=
      iA.inv ≫ (F.mapIso eX).inv ≫ φ.hom ≫ (F.mapIso eY).hom ≫ iB.hom
    have hsum : weightSum A.weight = weightSum B.weight := by
      -- Unfold `A.weight` and `B.weight` to `natToGlWeight k'` and `natToGlWeight l'`.
      change weightSum (natToGlWeight k') = weightSum (natToGlWeight l')
      rw [weightSum_natToGlWeight, weightSum_natToGlWeight]
      have hl_sum : ∑ i : Fin M, (l' i : ℤ) =
          ∑ i : Fin (ys.length + b₂ + a₂), (pad0n n a₂ b₂ (upWeight ys) i : ℤ) := by
        have h := congrArg (Nat.cast (R := ℤ)) (sum_eq_of_ofFn_eq hl'_eq)
        push_cast at h
        exact h
      rw [hl_sum, sum_pad0n_int, sum_pad0n_int]
      have hcast : ((b₁ * n + ∑ i : Fin xs.length, upWeight xs i : ℕ) : ℤ) =
          ((b₂ * n + ∑ j : Fin ys.length, upWeight ys j : ℕ) : ℤ) :=
        congrArg Nat.cast hb_eq
      push_cast at hcast
      exact hcast
    obtain ⟨g₀, hg₀⟩ :=
      (phiTruncFunctor_map_bijective_of_weightSum_eq hq M n (Or.inl hsum)).right ψ
    let g : A ⟶ B := ObjectProperty.homMk g₀
    refine ⟨eX.hom ≫ (psiFunctor K q M n).map g ≫ eY.inv, ?_⟩
    apply ObjectProperty.hom_ext
    -- Fold `((gammaFunctor hq' n).map _).hom` as `F.map _`.
    change F.map (eX.hom ≫ (psiFunctor K q M n).map g ≫ eY.inv) = φ.hom
    have hnat : (psiFunctor K q M n ⋙ F).map g ≫ iB.hom =
        iA.hom ≫ (phiTruncFunctor hq' M n).map g₀ :=
      (psiCompGammaIsoPhi hq' M n).hom.naturality g
    have hpsi_eq : F.map ((psiFunctor K q M n).map g) =
        (F.mapIso eX).inv ≫ φ.hom ≫ (F.mapIso eY).hom := by
      have h1 : F.map ((psiFunctor K q M n).map g) =
          iA.hom ≫ (phiTruncFunctor hq' M n).map g₀ ≫ iB.inv := by
        have h1' := congrArg (· ≫ iB.inv) hnat
        simpa only [Functor.comp_map, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h1'
      rw [h1, hg₀]
      simp only [ψ, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [Functor.map_comp, Functor.map_comp, hpsi_eq]
    simp only [Functor.mapIso_inv, Functor.mapIso_hom, Category.assoc]
    have hL : F.map eX.hom ≫ F.map eX.inv = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    have hR : F.map eY.hom ≫ F.map eY.inv = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    rw [← Category.assoc (F.map eX.hom), hL, Category.id_comp, hR]
    exact Category.comp_id _
  · -- Weight sums differ mod `n`: `φ = 0` by mod-$n$ central character vanishing!
    refine ⟨0, ?_⟩
    rw [Functor.map_zero]
    apply ObjectProperty.hom_ext
    -- Unfold `(0 : _ ⟶ _).hom` as `(0 : F.obj X ⟶ F.obj Y)`.
    change (0 : F.obj X ⟶ F.obj Y) = φ.hom
    let eX : F.obj X ≅ fundTensorObj K q n (upWeight xs) :=
      F.mapIso (spiderUpIso xs) ≪≫ gammaSpiderUpTensorIso hq' n (upWeight xs) (upWeight_le xs)
    let eY : F.obj Y ≅ fundTensorObj K q n (upWeight ys) :=
      F.mapIso (spiderUpIso ys) ≪≫ gammaSpiderUpTensorIso hq' n (upWeight ys) (upWeight_le ys)
    have hzero : eX.inv ≫ φ.hom ≫ eY.hom = 0 :=
      hom_fundTensorObj_eq_zero_of_sum_mod_ne hq' (upWeight xs) (upWeight ys) hmod _
    have h1 := congrArg (fun u ↦ eX.hom ≫ u ≫ eY.inv) hzero
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
      Limits.comp_zero, Limits.zero_comp] at h1
    exact h1.symm

/-! ### 4. Essential surjectivity of $\Gamma_n$ and Main Theorem 3.3.1 (`thm:main`) -/

private def rightDualIsoOfIso {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] {X Y : C} (e : X ≅ Y) : Xᘁ ≅ Yᘁ where
  hom := e.invᘁ
  inv := e.homᘁ
  hom_inv_id := by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]

/-- **Main Theorem 3.3.1 (`thm:main`, essential surjectivity)**: for any generic quantum parameter
$q$, the functor $\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \to \mathcal{R}ep(\mathrm{SL}_n)$ is
essentially surjective. -/
theorem gammaFunctor_essSurj {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ) :
    (gammaFunctor hq n).EssSurj := by
  refine ⟨fun Y ↦ ?_⟩
  rcases Y with ⟨Yobj, hY⟩
  induction hY with
  | unit =>
    exact ⟨𝟙_ (Spider K q n), ⟨(Functor.Monoidal.εIso (gammaFunctor hq n)).symm⟩⟩
  | fund k hk0 hkn =>
    exact ⟨Spider.strandObj K q n k,
      ⟨(repSLnProp K q n).isoMk (gammaStrandIso hq n k hkn.le)⟩⟩
  | tensor _ _ ihX ihY =>
    rcases ihX with ⟨A, ⟨eA⟩⟩
    rcases ihY with ⟨B, ⟨eB⟩⟩
    exact ⟨A ⊗ B, ⟨(Functor.Monoidal.μIso (gammaFunctor hq n) A B).symm ≪≫ (eA ⊗ᵢ eB)⟩⟩
  | dual _ ihX =>
    rcases ihX with ⟨A, ⟨eA⟩⟩
    let eDual : (gammaFunctor hq n).obj (Aᘁ) ≅ ((gammaFunctor hq n).obj A)ᘁ :=
      Functor.mapRightDualIso (gammaFunctor hq n) A
    exact ⟨Aᘁ, ⟨eDual ≪≫ rightDualIsoOfIso eA⟩⟩

/-- **Theorem 3.3.1 (`thm:main`)** of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`): the
functor $\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \to \mathcal{R}ep(\mathrm{SL}_n)$ is an
equivalence of categories.

Here $K$ is a field of characteristic $0$, the quantum parameter $q \in K$ is transcendental
over $\mathbb{Q}$, and `RepSLn` is the full subcategory of finite-dimensional
$U_q(\mathfrak{sl}_n)$-modules on tensor products of the fundamental representations
$\bigwedge_q^k K^n$ and their duals. The functor `gammaFunctor` is $K$-linear
(`gammaFunctor_linear`), strong monoidal (`gammaFunctorMonoidal`) and pivotal
(`gammaFunctor_isPivotal`) by Theorem 3.2.1, so this is an equivalence of $K$-linear pivotal
monoidal categories; `spiderEquivRepSLn` is the resulting equivalence. -/
theorem gammaFunctor_isEquivalence [CharZero K] {q : K}
    (hq : Transcendental ℚ q) (n : ℕ) :
    (gammaFunctor (isGenericQuantumParameter_of_transcendental hq) n).IsEquivalence :=
  { full := gammaFunctor_full hq n
    faithful := gammaFunctor_faithful hq n
    essSurj := gammaFunctor_essSurj (isGenericQuantumParameter_of_transcendental hq) n }

/-- The equivalence of categories
$$\mathcal{S}p(\mathrm{SL}_n) \simeq \mathcal{R}ep(\mathrm{SL}_n)$$
of Theorem 3.3.1 (`thm:main`), with functor the $K$-linear strong monoidal pivotal functor
`gammaFunctor` (`spiderEquivRepSLn_functor`). -/
def spiderEquivRepSLn [CharZero K] {q : K} (hq : Transcendental ℚ q) (n : ℕ) :
    Spider K q n ≌ RepSLn K q n :=
  haveI := gammaFunctor_isEquivalence hq n
  (gammaFunctor (isGenericQuantumParameter_of_transcendental hq) n).asEquivalence

/-- The functor of the equivalence `spiderEquivRepSLn` is $\Gamma_n$. -/
theorem spiderEquivRepSLn_functor [CharZero K] {q : K}
    (hq : Transcendental ℚ q) (n : ℕ) :
    (spiderEquivRepSLn hq n).functor =
      gammaFunctor (isGenericQuantumParameter_of_transcendental hq) n := by
  unfold spiderEquivRepSLn
  rfl

end MainEquivalence

end Papers.arxiv_1210_6437
