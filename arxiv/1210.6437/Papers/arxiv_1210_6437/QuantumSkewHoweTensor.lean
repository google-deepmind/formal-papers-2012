/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweCentralizer

/-!
# Weight spaces as tensor products: Theorem 4.2.2(4) (`th:qSkewHowe`)

For each tuple $\underline{k}$ with $\sum_j k_j = K$, Theorem 4.2.2(4) of
Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`) identifies
the $\underline{k}$-weight space of $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$, as
a $U_q(\mathfrak{sl}_n)$-module, with
$\bigwedge_q^{k_1}\mathbb{C}_q^n \otimes \cdots \otimes \bigwedge_q^{k_m}\mathbb{C}_q^n$.

* `bzDualE_bzCol`, `bzDualF_bzCol`, `bzDualK_bzCol`, `bzDualKInv_bzCol`: the row operators
  $E_i$, $F_i$, $K_i^{\pm 1}$ of the Berenstein-Zwicknagl algebra on a column monomial, which act
  as $U_q(\mathfrak{sl}_n)$ acts on the basis of $\bigwedge_q^k \mathbb{C}_q^n$.
* `fundTensorObj`, `fundTensorBasis`, `fundTensor_induction`: the tensor product, its standard
  basis, and induction on basis vectors.
* `fundTensorToQExtNM`, `qExtNMToFundTensor`: the inclusion of the tensor product and the
  projection onto it, with their equivariance `fundTensorToQExtNM_smul`,
  `qExtNMToFundTensor_smul` for $U_q(\mathfrak{sl}_n)$. Equivariance of the inclusion is checked
  on the generators $E_i$, $F_i$, $K_i^{\pm 1}$, using their coproducts and the twisted Leibniz
  rules of the row operators.
* `qExtNMWeightSpace`, `qExtTensorWeightEquiv`: the weight space as a submodule and
  Theorem 4.2.2(4).
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section TensorModel

variable {K : Type u} [Field K]

/-! ### The row operators on column monomials -/

private theorem qExtKWeight_singleton (q : K) {n : ℕ} (i : Fin (n - 1)) (a : Fin n) :
    qExtKWeight q i {a} = bzKScale q i a := by
  simp only [qExtKWeight, bzKScale_eq, mem_singleton, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- An algebra map rescaling the generators $z_{a,c}$ of column `c` by `bzKScale r i a` rescales
the column monomial `bzCol q S c` by `qExtKWeight r i S`. -/
private theorem map_bzCol_of_map_bzGen {q r : K} (hr : r ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (c : Fin m) {F : Type*} [FunLike F (BZExtAlg K q n m) (BZExtAlg K q n m)]
    [AlgHomClass F K (BZExtAlg K q n m) (BZExtAlg K q n m)] (φ : F)
    (hφ : ∀ a, φ (bzGen q a c) = bzKScale r i a • bzGen q a c) (S : Finset (Fin n)) :
    φ (bzCol q S c) = qExtKWeight r i S • bzCol q S c := by
  induction S using Finset.induction_on_max with
  | empty => simp [qExtKWeight]
  | insert a S hmax ih =>
    have haS : Disjoint {a} S :=
      Finset.disjoint_singleton_left.mpr fun h ↦ lt_irrefl a (hmax a h)
    rw [bzCol_insert_max q hmax, map_mul, ih, hφ, smul_mul_smul_comm, ← qExtKWeight_singleton,
      qExtKWeight_union hr i haS, Finset.singleton_union]

/-- The row operator $K_i$ multiplies the column monomial `bzCol q S c` by `qExtKWeight q i S`. -/
theorem bzDualK_bzCol (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzDualK q hq i (bzCol q S c) = qExtKWeight q i S • bzCol q S c :=
  map_bzCol_of_map_bzGen hq i c _ (fun a ↦ bzDualK_bzGen q hq i a c) S

/-- The row operator $K_i^{-1}$ multiplies the column monomial `bzCol q S c` by
`qExtKWeight q⁻¹ i S`. -/
theorem bzDualKInv_bzCol (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzDualKInv q hq i (bzCol q S c) = qExtKWeight q⁻¹ i S • bzCol q S c :=
  map_bzCol_of_map_bzGen (inv_ne_zero hq) i c _
    (fun a ↦ (bzDualKInv_bzGen q hq i a c).trans <| by
      simp only [bzKScale_eq]; split_ifs <;> simp) S

private theorem swapElem_insert_self {n : ℕ} {S : Finset (Fin n)} {a : Fin n} (haS : a ∉ S)
    (b : Fin n) : swapElem (insert a S) a b = insert b S := by
  ext y
  by_cases hya : y = a
  · subst hya; simp [swapElem_mem_iff, haS]
  · simp [swapElem_mem_iff, hya]

private theorem swapElem_insert_of_ne {n : ℕ} (S : Finset (Fin n)) {x a b : Fin n} (hxa : x ≠ a)
    (hxb : x ≠ b) : swapElem (insert x S) a b = insert x (swapElem S a b) := by
  ext y
  by_cases hyx : y = x
  · subst hyx; simp [swapElem_mem_iff, hxa, hxb]
  · simp [swapElem_mem_iff, hyx]

/-- Action of `bzDualE` on a single column monomial `bzCol q S c`. -/
theorem bzDualE_bzCol (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzDualE q hq i (bzCol q S c) =
      if (⟨i.val + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S then
        bzCol q (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) c
      else 0 := by
  set a0 : Fin n := ⟨i.val, by omega⟩
  set b0 : Fin n := ⟨i.val + 1, by omega⟩
  have hab : a0 < b0 := Fin.mk_lt_mk.mpr (by omega)
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert x S hmax ih =>
    have hxS : x ∉ S := fun h ↦ lt_irrefl x (hmax x h)
    have hgen : bzDualE q hq i (bzGen q x c) = if x = b0 then bzGen q a0 c else 0 :=
      bzDualE_bzGen q hq i x c
    rw [bzCol_insert_max q hmax, bzDualE_mul, ih, bzDualK_bzCol, hgen]
    by_cases hxb : x = b0
    · subst hxb
      have hbS : b0 ∉ S := hxS
      simp only [hbS, false_and, ↓reduceIte, mul_zero, add_zero, mem_insert, true_or, true_and,
        not_or, hab.ne, not_false_eq_true]
      by_cases haS : a0 ∈ S
      · simp only [haS, not_true_eq_false, ↓reduceIte, mul_smul_comm]
        rw [bzGen_mul_bzCol]
        simp only [haS, ↓reduceIte, smul_zero]
      · simp only [haS, not_false_eq_true, ↓reduceIte, mul_smul_comm]
        have hlt_a0 : ∀ y ∈ S, y < a0 := fun y hy ↦ by
          have hyb : y < b0 := hmax y hy
          have hya : y ≠ a0 := fun h ↦ haS (h ▸ hy)
          rw [Fin.lt_def]; dsimp only [a0]
          have : y.val < i.val + 1 := hyb
          have : y.val ≠ i.val := fun h ↦ hya (Fin.ext h)
          omega
        have hkw : qExtKWeight q i S = 1 := by simp [qExtKWeight, a0, b0, haS, hbS]
        rw [hkw, one_smul, swapElem_insert_self hbS, bzCol_insert_max q hlt_a0]
    · simp only [hxb, ↓reduceIte, zero_mul, zero_add]
      by_cases hcond : b0 ∈ S ∧ a0 ∉ S
      · have hxa : x ≠ a0 := (hab.trans (hmax b0 hcond.left)).ne'
        have hcond' : b0 ∈ insert x S ∧ a0 ∉ insert x S := by simp [hcond, hxa.symm]
        simp only [hcond.left, hcond.right, hcond'.left, hcond'.right, not_false_eq_true,
          and_self, ↓reduceIte]
        have hmax' : ∀ y ∈ swapElem S b0 a0, y < x := fun y hy ↦ by
          rcases swapElem_mem_iff.mp hy with rfl | ⟨_, hyS⟩
          · exact lt_trans hab (hmax b0 hcond.left)
          · exact hmax y hyS
        rw [swapElem_insert_of_ne S hxb hxa, bzCol_insert_max q hmax']
      · have hcond' : ¬ (b0 ∈ insert x S ∧ a0 ∉ insert x S) := fun h ↦
          hcond ⟨(mem_insert.mp h.left).resolve_left (Ne.symm hxb),
            fun haS ↦ h.right (mem_insert_of_mem haS)⟩
        simp only [hcond, hcond', ↓reduceIte, mul_zero]

/-- Action of `bzDualF` on a single column monomial `bzCol q S c`. -/
theorem bzDualF_bzCol (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzDualF q hq i (bzCol q S c) =
      if (⟨i.val, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val + 1, by omega⟩ : Fin n) ∉ S then
        bzCol q (swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) c
      else 0 := by
  set a0 : Fin n := ⟨i.val, by omega⟩
  set b0 : Fin n := ⟨i.val + 1, by omega⟩
  have hab : a0 < b0 := Fin.mk_lt_mk.mpr (by omega)
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert x S hmax ih =>
    have hxS : x ∉ S := fun h ↦ lt_irrefl x (hmax x h)
    have hgen : bzDualF q hq i (bzGen q x c) = if x = a0 then bzGen q b0 c else 0 :=
      bzDualF_bzGen q hq i x c
    rw [bzCol_insert_max q hmax, bzDualF_mul, ih, bzDualKInv_bzGen, hgen]
    obtain rfl | hxa := eq_or_ne x a0
    · have hbS : b0 ∉ S := fun h ↦ lt_asymm hab (hmax b0 h)
      simp only [hxS, false_and, ↓reduceIte, mul_zero, add_zero, mem_insert, true_or, true_and,
        not_or, hab.ne', not_false_eq_true, hbS]
      rw [swapElem_insert_self hxS, bzCol_insert_max q fun y hy ↦ (hmax y hy).trans hab]
    obtain rfl | hxb := eq_or_ne x b0
    · have hmem : b0 ∈ swapElem S a0 b0 := swapElem_mem_iff.mpr (Or.inl rfl)
      simp [hxa, bzGen_mul_bzCol, hmem]
    · have hscale : bzKScale q i x = 1 :=
        bzKScale_other q i x (fun h ↦ hxa (Fin.ext h)) (fun h ↦ hxb (Fin.ext h))
      have hcond : (a0 ∈ insert x S ∧ b0 ∉ insert x S) ↔ (a0 ∈ S ∧ b0 ∉ S) := by
        simp [hxa.symm, hxb.symm]
      simp only [hxa, ↓reduceIte, zero_mul, zero_add, hscale, inv_one, one_smul, hcond,
        swapElem_insert_of_ne S hxa hxb, mul_ite, mul_zero]
      split_ifs with h
      · refine (bzCol_insert_max q (fun y hy ↦ ?_) c).symm
        rcases swapElem_mem_iff.mp hy with rfl | ⟨_, hyS⟩
        · have h1 : i.val < x.val := hmax a0 h.left
          have h2 : x.val ≠ i.val + 1 := fun h' ↦ hxb (Fin.ext h')
          exact Fin.lt_def.mpr (by dsimp only [b0]; omega)
        · exact hmax y hyS
      · rfl

/-! ### Tensor products of fundamental representations -/

/-- Tensor product $\bigwedge_q^{k_0} \mathbb{C}_q^n \otimes \cdots \otimes
\bigwedge_q^{k_{m-1}} \mathbb{C}_q^n$ in `FiniteHopfModuleCat K (UqSl K q n)`. -/
@[expose] def fundTensorObj (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ {m : ℕ}, (Fin m → ℕ) → FiniteHopfModuleCat K (UqSl K q n)
  | 0, _ => 𝟙_ (FiniteHopfModuleCat K (UqSl K q n))
  | _ + 1, k => fundObj K q n (k 0) ⊗ fundTensorObj K q n (fun j ↦ k j.succ)

/-- The vector $x_{S_0} \otimes \cdots \otimes x_{S_{m-1}}$ of `fundTensorObj K q n k`, for a
tuple of subsets `S` of $\{1, \dots, n\}$: a standard basis vector if `(S j).card = k j` for all
`j`, and zero otherwise. -/
@[expose] def fundTensorBasis (q : K) (n : ℕ) :
    ∀ {m : ℕ} {k : Fin m → ℕ} (_ : Fin m → Finset (Fin n)), fundTensorObj K q n k
  | 0, _, _ => (BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1
  | _ + 1, _, S =>
    BialgebraModule.tmul K (UqSl K q n) (fundVec (q := q) (S 0))
      (fundTensorBasis q n fun j ↦ S j.succ)

/-- The vector `fundTensorBasis q n S` of `fundTensorObj K q n k` vanishes when some subset `S j`
does not have `k j` elements. -/
theorem fundTensorBasis_of_card_ne {q : K} {n : ℕ} :
    ∀ {m : ℕ} {k : Fin m → ℕ} {S : Fin m → Finset (Fin n)}, (∃ j, (S j).card ≠ k j) →
      (fundTensorBasis q n S : fundTensorObj K q n k) = 0
  | 0, _, _, ⟨j, _⟩ => j.elim0
  | m + 1, k, S, ⟨j, hj⟩ => by
    rw [fundTensorBasis]
    induction j using Fin.cases with
    | zero => rw [fundVec_of_card_ne hj, BialgebraModule.zero_tmul]; rfl
    | succ j =>
      rw [fundTensorBasis_of_card_ne (k := fun j ↦ k j.succ) ⟨j, hj⟩, BialgebraModule.tmul_zero]
      rfl

private theorem fundObj_smul_fundVec {q : K} {n k : ℕ}
    (a : UqSl K q n) (S : Finset (Fin n)) :
    a • (fundVec S : fundObj K q n k) = (fundObjEquiv q n k).symm (a • QExtMod.basisVec S) := by
  apply (fundObjEquiv q n k).injective
  rw [map_smul, fundObjEquiv_fundVec, LinearEquiv.apply_symm_apply]

private theorem fundObj_induction {q : K} {n k : ℕ}
    {P : fundObj K q n k → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : K) x, P x → P (r • x))
    (hbas : ∀ S : Finset (Fin n), S.card = k → P (fundVec S)) (v : fundObj K q n k) : P v := by
  let eK := (fundObjEquiv q n k).restrictScalars K
  rw [← eK.symm_apply_apply v]
  exact qExtMod_induction (q := q) (P := fun w ↦ P (eK.symm w))
    (by rw [map_zero]; exact h0)
    (fun _ _ hx hy ↦ by rw [map_add]; exact hadd _ _ hx hy)
    (fun r _ hx ↦ by rw [map_smul]; exact hsmul r _ hx)
    (fun S hS ↦ fundVec_eq_symm_basisVec (q := q) S ▸ hbas S hS) (eK v)

/-- Induction on `fundTensorObj K q n k`: a property that holds for the basis vectors
`fundTensorBasis` and is closed under linear combinations holds for every vector. -/
theorem fundTensor_induction {q : K} (n : ℕ) :
    ∀ {m : ℕ} {k : Fin m → ℕ} {P : fundTensorObj K q n k → Prop},
      P 0 → (∀ x y, P x → P y → P (x + y)) → (∀ (c : K) x, P x → P (c • x)) →
      (∀ S : Fin m → Finset (Fin n), (∀ j, (S j).card = k j) → P (fundTensorBasis q n S)) →
      ∀ v, P v
  | 0, _, P, _, _, hsmul, hbas, v => by
    let e0 := BialgebraModule.trivialEquiv K (UqSl K q n)
    have hv : (v : BialgebraModule.Trivial K (UqSl K q n)) = (e0 v) • (e0.symm 1) := by
      apply e0.injective
      rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    exact hv ▸ hsmul (e0 v) (e0.symm 1) (hbas (fun j ↦ j.elim0) (fun j ↦ j.elim0))
  | m + 1, k, P, h0, hadd, hsmul, hbas, v => by
    refine BialgebraModule.Tensor.inductionOn (R := K) (H := UqSl K q n)
      (M := fundObj K q n (k 0)) (N := fundTensorObj K q n fun j ↦ k j.succ) (P := P) v
      (fun a b ↦ ?_) hadd
    refine fundObj_induction
      (P := fun a ↦ P (BialgebraModule.tmul K (UqSl K q n) a b))
      (by rw [BialgebraModule.zero_tmul]; exact h0)
      (fun _ _ hx hy ↦ by rw [BialgebraModule.add_tmul]; exact hadd _ _ hx hy)
      (fun c _ hx ↦ by rw [← BialgebraModule.smul_tmul']; exact hsmul c _ hx)
      (fun S0 hS0 ↦ ?_) a
    refine fundTensor_induction n
      (P := fun b ↦ P (BialgebraModule.tmul K (UqSl K q n) (fundVec S0) b))
      (by rw [BialgebraModule.tmul_zero]; exact h0)
      (fun _ _ hx hy ↦ by rw [BialgebraModule.tmul_add]; exact hadd _ _ hx hy)
      (fun c _ hx ↦ by rw [BialgebraModule.tmul_smul]; exact hsmul c _ hx)
      (fun Srest hrest ↦ ?_) b
    exact hbas (Fin.cons S0 Srest) (Fin.cases hS0 hrest)

/-! ### The inclusion into the Berenstein-Zwicknagl algebra -/

/-- The $K$-linear map from `fundObj K q n k` into `BZExtAlg K q n M` sending the basis vector
`fundVec S` to the column monomial `bzCol q S c`. -/
private def fundColToBZExt (q : K) {n M : ℕ} (k : ℕ) (c : Fin M) :
    fundObj K q n k →ₗ[K] BZExtAlg K q n M :=
  QExtMod.lift (fun S ↦ bzCol q S c) ∘ₗ ((fundObjEquiv q n k).restrictScalars K).toLinearMap

private theorem fundColToBZExt_fundVec {q : K} {n M : ℕ} {k : ℕ}
    (c : Fin M) {S : Finset (Fin n)} (hS : S.card = k) :
    fundColToBZExt q k c (fundVec S) = bzCol q S c := by
  rw [fundColToBZExt, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.restrictScalars_apply, fundObjEquiv_fundVec, QExtMod.lift_basisVec_of_card_eq _ hS]

/-- `fundColToBZExt` intertwines the action of `a` with a linear operator `D` as soon as it does
so on the basis vectors `fundVec S`. -/
private theorem fundColToBZExt_smul_of_fundVec {q : K} {n M k : ℕ}
    (c : Fin M) (a : UqSl K q n) (D : BZExtAlg K q n M →ₗ[K] BZExtAlg K q n M)
    (h : ∀ S : Finset (Fin n), S.card = k →
      fundColToBZExt q k c (a • fundVec S) = D (fundColToBZExt q k c (fundVec S)))
    (v : fundObj K q n k) : fundColToBZExt q k c (a • v) = D (fundColToBZExt q k c v) :=
  fundObj_induction (P := fun v ↦ fundColToBZExt q k c (a • v) = D (fundColToBZExt q k c v))
    (by rw [smul_zero, map_zero, map_zero])
    (fun _ _ hx hy ↦ by rw [smul_add, map_add, map_add, map_add, hx, hy])
    (fun r _ hx ↦ by
      rw [smul_comm a r, (fundColToBZExt q k c).map_smul r, hx,
        (fundColToBZExt q k c).map_smul r, D.map_smul r])
    h v

private theorem fundColToBZExt_uqSlE {q : K} (hq : q - q⁻¹ ≠ 0) {n M : ℕ} {k : ℕ}
    (c : Fin M) (i : Fin (n - 1)) (v : fundObj K q n k) :
    fundColToBZExt q k c (uqSlE q i • v) =
      bzDualE q (ne_zero_of_sub_inv_ne_zero hq) i (fundColToBZExt q k c v) := by
  refine fundColToBZExt_smul_of_fundVec c _ _ (fun S hS ↦ ?_) v
  rw [fundColToBZExt_fundVec c hS, bzDualE_bzCol, fundObj_smul_fundVec,
    QExtMod.uqSlE_smul_basisVec hq]
  by_cases h : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S
  · simp only [h.left, h.right, not_false_eq_true, and_self, ↓reduceIte]
    rw [← fundVec_eq_symm_basisVec,
      fundColToBZExt_fundVec c ((card_swapElem h.left h.right).trans hS)]
  · simp only [h, ↓reduceIte, map_zero]

private theorem fundColToBZExt_uqSlF {q : K} (hq : q - q⁻¹ ≠ 0) {n M : ℕ} {k : ℕ}
    (c : Fin M) (i : Fin (n - 1)) (v : fundObj K q n k) :
    fundColToBZExt q k c (uqSlF q i • v) =
      bzDualF q (ne_zero_of_sub_inv_ne_zero hq) i (fundColToBZExt q k c v) := by
  refine fundColToBZExt_smul_of_fundVec c _ _ (fun S hS ↦ ?_) v
  rw [fundColToBZExt_fundVec c hS, bzDualF_bzCol, fundObj_smul_fundVec,
    QExtMod.uqSlF_smul_basisVec hq]
  by_cases h : (⟨i.val, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val + 1, by omega⟩ : Fin n) ∉ S
  · simp only [h.left, h.right, not_false_eq_true, and_self, ↓reduceIte]
    rw [← fundVec_eq_symm_basisVec,
      fundColToBZExt_fundVec c ((card_swapElem h.left h.right).trans hS)]
  · simp only [h, ↓reduceIte, map_zero]

private theorem fundColToBZExt_uqSlK {q : K} (hq : q - q⁻¹ ≠ 0) {n M : ℕ} {k : ℕ}
    (c : Fin M) (i : Fin (n - 1)) (v : fundObj K q n k) :
    fundColToBZExt q k c (uqSlK q i • v) =
      bzDualK q (ne_zero_of_sub_inv_ne_zero hq) i (fundColToBZExt q k c v) := by
  refine fundColToBZExt_smul_of_fundVec c _
    (bzDualK q (ne_zero_of_sub_inv_ne_zero hq) i).toLinearMap (fun S hS ↦ ?_) v
  rw [AlgEquiv.toLinearMap_apply, fundColToBZExt_fundVec c hS, bzDualK_bzCol,
    fundObj_smul_fundVec, QExtMod.uqSlK_smul_basisVec hq, LinearMapClass.map_smul_of_tower,
    ← fundVec_eq_symm_basisVec, map_smul, fundColToBZExt_fundVec c hS]

private theorem fundColToBZExt_uqSlKInv {q : K} (hq : q - q⁻¹ ≠ 0) {n M : ℕ} {k : ℕ}
    (c : Fin M) (i : Fin (n - 1)) (v : fundObj K q n k) :
    fundColToBZExt q k c (uqSlKInv q i • v) =
      bzDualKInv q (ne_zero_of_sub_inv_ne_zero hq) i (fundColToBZExt q k c v) := by
  refine fundColToBZExt_smul_of_fundVec c _
    (bzDualKInv q (ne_zero_of_sub_inv_ne_zero hq) i).toLinearMap (fun S hS ↦ ?_) v
  rw [AlgEquiv.toLinearMap_apply, fundColToBZExt_fundVec c hS, bzDualKInv_bzCol,
    fundObj_smul_fundVec, QExtMod.uqSlKInv_smul_basisVec hq, LinearMapClass.map_smul_of_tower,
    ← fundVec_eq_symm_basisVec, map_smul, fundColToBZExt_fundVec c hS]

section MulTensor

variable {q : K} {n : ℕ} {V W : Type*}
  [AddCommGroup V] [Module K V] [Module (UqSl K q n) V] [IsScalarTower K (UqSl K q n) V]
  [AddCommGroup W] [Module K W] [Module (UqSl K q n) W] [IsScalarTower K (UqSl K q n) W]
  {B : Type*} [Ring B] [Algebra K B]

/-- The linear map $x \otimes y \mapsto f(x) g(y)$ out of a tensor product of two
$U_q(\mathfrak{sl}_n)$-modules, for linear maps `f`, `g` into an algebra. -/
private def mulTensor (f : V →ₗ[K] B) (g : W →ₗ[K] B) :
    BialgebraModule.Tensor K (UqSl K q n) V W →ₗ[K] B :=
  LinearMap.mul' K B ∘ₗ TensorProduct.map f g ∘ₗ
    (BialgebraModule.tensorEquiv K (UqSl K q n) V W).toLinearMap

private theorem mulTensor_tmul (f : V →ₗ[K] B) (g : W →ₗ[K] B) (x : V) (y : W) :
    mulTensor f g (BialgebraModule.tmul K (UqSl K q n) x y) = f x * g y := by
  simp [mulTensor]

/-- If $\Delta(a) = a_1 \otimes b_1$, and `f`, `g` intertwine $a_1$, $b_1$ with operators $A_1$,
$B_1$ such that $D(xy) = A_1(x) B_1(y)$, then `mulTensor f g` intertwines $a$ with $D$. -/
private theorem mulTensor_smul_of_comul_single {a a₁ b₁ : UqSl K q n}
    (h : Coalgebra.comul (R := K) a = a₁ ⊗ₜ[K] b₁) {f : V →ₗ[K] B} {g : W →ₗ[K] B}
    (D : B →ₗ[K] B) (A₁ B₁ : B → B) (hf : ∀ x, f (a₁ • x) = A₁ (f x))
    (hg : ∀ y, g (b₁ • y) = B₁ (g y)) (hD : ∀ x y, D (x * y) = A₁ x * B₁ y)
    (z : BialgebraModule.Tensor K (UqSl K q n) V W) :
    mulTensor f g (a • z) = D (mulTensor f g z) := by
  induction z using BialgebraModule.Tensor.inductionOn with
  | htmul x y => rw [smul_tmul_of_comul_single h, mulTensor_tmul, mulTensor_tmul, hf, hg, hD]
  | hadd x y hx hy => rw [smul_add, map_add, map_add, map_add, hx, hy]

/-- If $\Delta(a) = a_1 \otimes b_1 + a_2 \otimes b_2$, and `f`, `g` intertwine $a_j$, $b_j$ with
operators $A_j$, $B_j$ such that $D(xy) = A_1(x) B_1(y) + A_2(x) B_2(y)$, then `mulTensor f g`
intertwines $a$ with $D$. -/
private theorem mulTensor_smul_of_comul_add {a a₁ b₁ a₂ b₂ : UqSl K q n}
    (h : Coalgebra.comul (R := K) a = a₁ ⊗ₜ[K] b₁ + a₂ ⊗ₜ[K] b₂) {f : V →ₗ[K] B}
    {g : W →ₗ[K] B} (D : B →ₗ[K] B) (A₁ B₁ A₂ B₂ : B → B)
    (hf₁ : ∀ x, f (a₁ • x) = A₁ (f x)) (hg₁ : ∀ y, g (b₁ • y) = B₁ (g y))
    (hf₂ : ∀ x, f (a₂ • x) = A₂ (f x)) (hg₂ : ∀ y, g (b₂ • y) = B₂ (g y))
    (hD : ∀ x y, D (x * y) = A₁ x * B₁ y + A₂ x * B₂ y)
    (z : BialgebraModule.Tensor K (UqSl K q n) V W) :
    mulTensor f g (a • z) = D (mulTensor f g z) := by
  induction z using BialgebraModule.Tensor.inductionOn with
  | htmul x y =>
    rw [smul_tmul_of_comul_add h, map_add, mulTensor_tmul, mulTensor_tmul, mulTensor_tmul, hf₁,
      hg₁, hf₂, hg₂, hD]
  | hadd x y hx hy => rw [smul_add, map_add, map_add, map_add, hx, hy]

end MulTensor

/-- The $K$-linear map from `fundTensorObj K q n k` into `BZExtAlg K q n M` sending
$x_{S_0} \otimes \cdots \otimes x_{S_{m-1}}$ to the product of the column monomials of the $S_j$
in the columns `offset + j`. -/
private def fundTensorToBZExt (q : K) (n M : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (offset : ℕ) (_ : offset + m ≤ M),
      fundTensorObj K q n k →ₗ[K] BZExtAlg K q n M
  | 0, _, _, _ =>
    LinearMap.smulRight (BialgebraModule.trivialEquiv K (UqSl K q n)).toLinearMap
      (1 : BZExtAlg K q n M)
  | m + 1, k, offset, h =>
    mulTensor (fundColToBZExt q (k 0) ⟨offset, by omega⟩)
      (fundTensorToBZExt q n M (fun j ↦ k j.succ) (offset + 1) (by omega))

private theorem fundTensorToBZExt_zero {q : K} (n M : ℕ) (k : Fin 0 → ℕ)
    (offset : ℕ) (h : offset + 0 ≤ M) (v : fundTensorObj K q n k) :
    fundTensorToBZExt q n M k offset h v =
      BialgebraModule.trivialEquiv K (UqSl K q n) v • (1 : BZExtAlg K q n M) := by
  rfl

private theorem fundTensorToBZExt_zero_smul {q : K} (n M : ℕ)
    (k : Fin 0 → ℕ) (offset : ℕ) (h : offset + 0 ≤ M) (a : UqSl K q n)
    (v : fundTensorObj K q n k) :
    fundTensorToBZExt q n M k offset h (a • v) =
      Coalgebra.counit (R := K) a • fundTensorToBZExt q n M k offset h v := by
  rw [fundTensorToBZExt_zero, fundTensorToBZExt_zero, smul_smul]
  exact congrArg (· • (1 : BZExtAlg K q n M)) (BialgebraModule.trivialEquiv_smul K (UqSl K q n) a v)

private theorem fundTensorToBZExt_succ_tmul {q : K} (n M : ℕ)
    {m : ℕ} (k : Fin (m + 1) → ℕ) (offset : ℕ) (h : offset + (m + 1) ≤ M)
    (a : fundObj K q n (k 0)) (b : fundTensorObj K q n (fun j ↦ k j.succ)) :
    fundTensorToBZExt q n M k offset h (BialgebraModule.tmul K (UqSl K q n) a b) =
      fundColToBZExt q (k 0) ⟨offset, by omega⟩ a *
        fundTensorToBZExt q n M (fun j ↦ k j.succ) (offset + 1) (by omega) b :=
  mulTensor_tmul _ _ a b

private theorem fundTensorToBZExt_basis {q : K} (n M : ℕ) :
    ∀ {m : ℕ} {k : Fin m → ℕ} (offset : ℕ) (h : offset + m ≤ M)
      (S : Fin m → Finset (Fin n)), (∀ j, (S j).card = k j) →
      fundTensorToBZExt q n M k offset h (fundTensorBasis q n S) =
        ((List.finRange m).map fun j ↦ bzCol q (S j) ⟨offset + j.val, by omega⟩).prod
  | 0, _, _, _, _, _ => by
    rw [fundTensorToBZExt_zero, fundTensorBasis, LinearEquiv.apply_symm_apply, one_smul]
    rfl
  | m + 1, k, offset, h, S, hS => by
    rw [fundTensorBasis, fundTensorToBZExt_succ_tmul, fundColToBZExt_fundVec _ (hS 0),
      fundTensorToBZExt_basis n M (offset + 1) (by omega)
        (fun j ↦ S j.succ) (fun j ↦ hS j.succ)]
    simp only [List.finRange_succ, List.map_cons, List.prod_cons, Fin.val_zero, add_zero,
      List.map_map]
    congr 1; congr 1; apply List.map_congr_left; intro j _
    simp only [Function.comp_apply, Fin.val_succ]
    congr 1; exact Fin.ext (by dsimp only; omega)

private theorem fundTensorToBZExt_uqSlK {q : K} (hq : q - q⁻¹ ≠ 0) (n M : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (offset : ℕ) (h : offset + m ≤ M)
      (i : Fin (n - 1)) (v : fundTensorObj K q n k),
      fundTensorToBZExt q n M k offset h (uqSlK q i • v) =
        bzDualK q (ne_zero_of_sub_inv_ne_zero hq) i (fundTensorToBZExt q n M k offset h v)
  | 0, _, _, _, i, v => by
    rw [fundTensorToBZExt_zero_smul, counit_uqSlK, one_smul, fundTensorToBZExt_zero, map_smul,
      map_one]
  | m + 1, k, offset, h, i, v =>
    mulTensor_smul_of_comul_single (comul_uqSlK q i) (bzDualK q _ i).toLinearMap _ _
      (fundColToBZExt_uqSlK hq _ i) (fundTensorToBZExt_uqSlK hq n M _ (offset + 1) (by omega) i)
      (map_mul (bzDualK q _ i)) v

private theorem fundTensorToBZExt_uqSlKInv {q : K} (hq : q - q⁻¹ ≠ 0) (n M : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (offset : ℕ) (h : offset + m ≤ M)
      (i : Fin (n - 1)) (v : fundTensorObj K q n k),
      fundTensorToBZExt q n M k offset h (uqSlKInv q i • v) =
        bzDualKInv q (ne_zero_of_sub_inv_ne_zero hq) i (fundTensorToBZExt q n M k offset h v)
  | 0, _, _, _, i, v => by
    rw [fundTensorToBZExt_zero_smul, counit_uqSlKInv, one_smul, fundTensorToBZExt_zero, map_smul,
      map_one]
  | m + 1, k, offset, h, i, v =>
    mulTensor_smul_of_comul_single (comul_uqSlKInv q i) (bzDualKInv q _ i).toLinearMap _ _
      (fundColToBZExt_uqSlKInv hq _ i)
      (fundTensorToBZExt_uqSlKInv hq n M _ (offset + 1) (by omega) i)
      (map_mul (bzDualKInv q _ i)) v

private theorem fundTensorToBZExt_uqSlE {q : K} (hq : q - q⁻¹ ≠ 0) (n M : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (offset : ℕ) (h : offset + m ≤ M)
      (i : Fin (n - 1)) (v : fundTensorObj K q n k),
      fundTensorToBZExt q n M k offset h (uqSlE q i • v) =
        bzDualE q (ne_zero_of_sub_inv_ne_zero hq) i (fundTensorToBZExt q n M k offset h v)
  | 0, _, _, _, i, v => by
    rw [fundTensorToBZExt_zero_smul, counit_uqSlE, zero_smul, fundTensorToBZExt_zero, map_smul,
      bzDualE_one, smul_zero]
  | m + 1, k, offset, h, i, v =>
    mulTensor_smul_of_comul_add (comul_uqSlE q i) (bzDualE q _ i) _ _ id _
      (fundColToBZExt_uqSlE hq _ i) (fundTensorToBZExt_uqSlK hq n M _ (offset + 1) (by omega) i)
      (fun x ↦ congrArg _ (one_smul _ x))
      (fundTensorToBZExt_uqSlE hq n M _ (offset + 1) (by omega) i) (bzDualE_mul q _ i) v

private theorem fundTensorToBZExt_uqSlF {q : K} (hq : q - q⁻¹ ≠ 0) (n M : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (offset : ℕ) (h : offset + m ≤ M)
      (i : Fin (n - 1)) (v : fundTensorObj K q n k),
      fundTensorToBZExt q n M k offset h (uqSlF q i • v) =
        bzDualF q (ne_zero_of_sub_inv_ne_zero hq) i (fundTensorToBZExt q n M k offset h v)
  | 0, _, _, _, i, v => by
    rw [fundTensorToBZExt_zero_smul, counit_uqSlF, zero_smul, fundTensorToBZExt_zero, map_smul,
      bzDualF_one, smul_zero]
  | m + 1, k, offset, h, i, v =>
    mulTensor_smul_of_comul_add (comul_uqSlF q i) (bzDualF q _ i) _ id _ _
      (fundColToBZExt_uqSlF hq _ i) (fun y ↦ congrArg _ (one_smul _ y))
      (fundColToBZExt_uqSlKInv hq _ i)
      (fundTensorToBZExt_uqSlF hq n M _ (offset + 1) (by omega) i) (bzDualF_mul q _ i) v

/-! ### The inclusion of the tensor product and the projection onto it -/

/-- The $K$-linear inclusion of
$\bigwedge_q^{k_1}\mathbb{C}_q^n \otimes \cdots \otimes \bigwedge_q^{k_m}\mathbb{C}_q^n$ into
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ for $K = \sum_j k_j$, sending
$x_{S_1} \otimes \cdots \otimes x_{S_m}$ to the basis vector of the tuple $(S_1, \dots, S_m)$;
see the proof of Theorem 4.2.2(4) of `arXiv:1210.6437v4`. -/
def fundTensorToQExtNM {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ} (k : Fin m → ℕ)
    {K_deg : ℕ} (_hK : (∑ j : Fin m, k j) = K_deg) :
    fundTensorObj K q n k →ₗ[K] QExtNMDeg K n m K_deg :=
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  let proj : QExtNM K n m →ₗ[K] QExtNMDeg K n m K_deg :=
    Finsupp.lsum K fun S ↦
      if h : (∑ j : Fin m, (S j).card) = K_deg then Finsupp.lsingle ⟨S, h⟩ else 0
  proj ∘ₗ (bzExtAlgEquiv q hq0 n m).toLinearMap ∘ₗ fundTensorToBZExt q n m k 0 (by omega)

/-- `fundTensorToQExtNM` sends the basis vector $x_{S_1} \otimes \cdots \otimes x_{S_m}$ to the
basis vector of $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ indexed by the tuple
$(S_1, \dots, S_m)$. -/
theorem fundTensorToQExtNM_basis {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ} {k : Fin m → ℕ}
    {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg)
    (S : Fin m → Finset (Fin n)) (hS : ∀ j, (S j).card = k j) :
    fundTensorToQExtNM hq k hK (fundTensorBasis q n S) =
      Finsupp.single ⟨S, (Finset.sum_congr rfl fun j _ ↦ hS j).trans hK⟩ 1 := by
  simp only [fundTensorToQExtNM, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [fundTensorToBZExt_basis n m 0 (by omega) S hS]
  have hbt : ((List.finRange m).map fun j ↦ bzCol q (S j) ⟨0 + j.val, by omega⟩).prod =
      bzTuple q S := by
    rw [bzTuple_eq]; congr 1; apply List.map_congr_left; intro j _
    congr 1; exact Fin.ext (zero_add j.val)
  rw [hbt, bzExtAlgEquiv_bzTuple, zTuple_eq]
  have hSsum : (∑ j : Fin m, (S j).card) = K_deg :=
    (Finset.sum_congr rfl fun j _ ↦ hS j).trans hK
  simp only [Finsupp.lsum_single, hSsum, ↓reduceDIte, Finsupp.lsingle_apply]

/-- Under the identification `bzExtAlgDegEquiv` of
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ with the degree `K` part of the
Berenstein-Zwicknagl algebra, `fundTensorToQExtNM` is `fundTensorToBZExt`. -/
private theorem fundTensorToQExtNM_bzExtAlgDegEquiv {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    {k : Fin m → ℕ} {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg) (v : fundTensorObj K q n k) :
    ((bzExtAlgDegEquiv q (ne_zero_of_sub_inv_ne_zero hq) n m K_deg).symm
      (fundTensorToQExtNM hq k hK v)).val =
      fundTensorToBZExt q n m k 0 (by omega) v := by
  refine fundTensor_induction n
    (P := fun v ↦ ((bzExtAlgDegEquiv q (ne_zero_of_sub_inv_ne_zero hq) n m K_deg).symm
      (fundTensorToQExtNM hq k hK v)).val = fundTensorToBZExt q n m k 0 (by omega) v)
    (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx])
    (fun S hS ↦ ?_) v
  rw [fundTensorToQExtNM_basis hq hK S hS, bzExtAlgDegEquiv_symm_single,
    fundTensorToBZExt_basis n m 0 (by omega) S hS, bzTuple_eq]
  congr 1; apply List.map_congr_left; intro j _; congr 1; exact Fin.ext (zero_add j.val).symm

/-! ### Equivariance of the inclusion

The action of $U_q(\mathfrak{sl}_n)$ on $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$
is transported from the row operators of the Berenstein-Zwicknagl algebra; the inclusion
intertwines each generator $E_i$, $F_i$, $K_i^{\pm 1}$ with the corresponding row operator. -/

private theorem bzExtAlgDegEquiv_symm_val_injective (q : K) (hq : q ≠ 0) (n m K_deg : ℕ) :
    Function.Injective fun w : QExtNMDeg K n m K_deg ↦
      ((bzExtAlgDegEquiv q hq n m K_deg).symm w).val :=
  fun _ _ h ↦ (bzExtAlgDegEquiv q hq n m K_deg).symm.injective (Subtype.ext h)

private theorem bzDualK_transpose_symm (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (x : BZExtAlg K q m n) :
    bzDualK q hq i ((bzTransposeEquiv q n m).symm x) =
      (bzTransposeEquiv q n m).symm (bzActK q hq i x) := by
  rw [bzTransposeEquiv_symm, bzDualK_apply, bzActK_apply, bzTransposeEquiv_bzScale]

private theorem bzDualKInv_transpose_symm (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (x : BZExtAlg K q m n) :
    bzDualKInv q hq i ((bzTransposeEquiv q n m).symm x) =
      (bzTransposeEquiv q n m).symm (bzActKInv q hq i x) := by
  rw [bzTransposeEquiv_symm, bzDualKInv_apply, bzActKInv_apply, bzTransposeEquiv_bzScale]

/-- The basis vector of the transposed tuple `S` corresponds to the transpose of the monomial
`bzTuple q S`. -/
private theorem bzExtAlgDegEquiv_symm_transpose_symm_single (q : K) (hq : q ≠ 0)
    (n m K_deg : ℕ) (S : {S : Fin n → Finset (Fin m) // (∑ r : Fin n, (S r).card) = K_deg}) :
    ((bzExtAlgDegEquiv q hq n m K_deg).symm
      ((qExtNMDegTransposeEquiv q hq n m K_deg).symm (Finsupp.single S 1))).val =
      (bzTransposeEquiv q n m).symm (bzTuple q S.val) := by
  have h := congrArg (fun x ↦ ((bzExtAlgDegEquiv q hq m n K_deg).symm x).val)
    (qExtNMDegTransposeEquiv_apply q hq n m K_deg
      ((qExtNMDegTransposeEquiv q hq n m K_deg).symm (Finsupp.single S 1)))
  simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply,
    bzExtAlgDegEquiv_symm_single, bzTransposeDegEquiv_coe] at h
  exact (AlgEquiv.eq_symm_apply _).mpr h.symm

/-- The element $\sum_\eta c(\eta) \mathbf{1}_\eta$ acts on a basis vector by the value of `c` at
its weight. -/
private theorem qExtNMDegDotAlgRep_ofWeightFun_single {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (c : GlWeight m → K)
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    qExtNMDegDotAlgRep hq n m K_deg
        (DotAlgRing.ofWeightFun u c) (Finsupp.single S 1) =
      c (fun j ↦ ((S.val j).card : ℤ)) • Finsupp.single S 1 := by
  rw [DotAlgRing.ofWeightFun_apply, ← Finset.sum_coe_sort]
  simp only [DotAlgRing.weightIdemp_coe, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, qExtNMDegDotAlgRep_idemp, qExtNMWeightProj_single]
  rw [Finset.sum_eq_single ⟨_, qExtNM_weight_mem S⟩]
  · simp
  · intro η _ hne
    have h : ¬ (fun j : Fin m ↦ ((S.val j).card : ℤ)) = η.val := fun h ↦ hne (Subtype.ext h.symm)
    simp [h]
  · simp

/-- A linear operator `D` on the Berenstein-Zwicknagl algebra that multiplies the transpose of
each monomial of degree `K` by the value of `c` at its row weight acts on the degree `K` part as
the element $\sum_\eta c(\eta) \mathbf{1}_\eta$ of the idempotent algebra of $\mathfrak{gl}_n$. -/
private theorem bzExtAlgDegEquiv_symm_dualRep_ofWeightFun {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) (n m K_deg : ℕ)
    (D : BZExtAlg K (u : K) n m →ₗ[K] BZExtAlg K (u : K) n m) (c : GlWeight n → K)
    (hD : ∀ S : {S : Fin n → Finset (Fin m) // (∑ r : Fin n, (S r).card) = K_deg},
      D ((bzTransposeEquiv (u : K) n m).symm (bzTuple (u : K) S.val)) =
        c (fun r ↦ ((S.val r).card : ℤ)) •
          (bzTransposeEquiv (u : K) n m).symm (bzTuple (u : K) S.val))
    (z : QExtNMDeg K n m K_deg) :
    D ((bzExtAlgDegEquiv (u : K) u.ne_zero n m K_deg).symm z).val =
      ((bzExtAlgDegEquiv (u : K) u.ne_zero n m K_deg).symm
        (qExtNMDegDualDotAlgRep hq n m K_deg (DotAlgRing.ofWeightFun u c) z)).val := by
  obtain ⟨y, rfl⟩ := (qExtNMDegTransposeEquiv (u : K) u.ne_zero n m K_deg).symm.surjective z
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | single S r =>
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, Submodule.coe_smul_of_tower]
    rw [bzExtAlgDegEquiv_symm_transpose_symm_single, hD, qExtNMDegDualDotAlgRep_apply,
      LinearEquiv.apply_symm_apply, qExtNMDegDotAlgRep_ofWeightFun_single, map_smul, map_smul,
      Submodule.coe_smul_of_tower, bzExtAlgDegEquiv_symm_transpose_symm_single]

/-- The action of $U_q(\mathfrak{sl}_n)$ through `uqSlToDotAlgRing u` and the action
`qExtNMDegDualDotAlgRep` of the presented algebra at a unit `u`; `qExtNMDegUqSlAlgHom` is its value
at the unit with value `q`. -/
private def uqSlDualRep {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) (n m K_deg : ℕ) :
    UqSl K (u : K) n →ₐ[K] Module.End K (QExtNMDeg K n m K_deg) :=
  (qExtNMDegDualDotAlgRep hq n m K_deg).comp (uqSlToDotAlgRing u hq (nBoundedSumFinset n m K_deg))

section Generators

variable {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) {n m : ℕ} (k : Fin m → ℕ) {K_deg : ℕ}
  (hK : (∑ j : Fin m, k j) = K_deg) (i : Fin (n - 1)) (w : fundTensorObj K (u : K) n k)

private theorem fundTensorToQExtNM_uqSlE :
    fundTensorToQExtNM hq k hK (uqSlE (u : K) i • w) =
      uqSlDualRep hq n m K_deg (uqSlE (u : K) i) (fundTensorToQExtNM hq k hK w) := by
  apply bzExtAlgDegEquiv_symm_val_injective (u : K) u.ne_zero
  dsimp only
  rw [fundTensorToQExtNM_bzExtAlgDegEquiv hq, fundTensorToBZExt_uqSlE hq, uqSlDualRep,
    AlgHom.comp_apply,
    uqSlToDotAlgRing_uqSlE, ← bzExtAlgDegEquiv_bzDualE, fundTensorToQExtNM_bzExtAlgDegEquiv hq]

private theorem fundTensorToQExtNM_uqSlF :
    fundTensorToQExtNM hq k hK (uqSlF (u : K) i • w) =
      uqSlDualRep hq n m K_deg (uqSlF (u : K) i) (fundTensorToQExtNM hq k hK w) := by
  apply bzExtAlgDegEquiv_symm_val_injective (u : K) u.ne_zero
  dsimp only
  rw [fundTensorToQExtNM_bzExtAlgDegEquiv hq, fundTensorToBZExt_uqSlF hq, uqSlDualRep,
    AlgHom.comp_apply,
    uqSlToDotAlgRing_uqSlF, ← bzExtAlgDegEquiv_bzDualF, fundTensorToQExtNM_bzExtAlgDegEquiv hq]

private theorem fundTensorToQExtNM_uqSlK :
    fundTensorToQExtNM hq k hK (uqSlK (u : K) i • w) =
      uqSlDualRep hq n m K_deg (uqSlK (u : K) i) (fundTensorToQExtNM hq k hK w) := by
  apply bzExtAlgDegEquiv_symm_val_injective (u : K) u.ne_zero
  dsimp only
  rw [fundTensorToQExtNM_bzExtAlgDegEquiv hq, fundTensorToBZExt_uqSlK hq, uqSlDualRep,
    AlgHom.comp_apply,
    uqSlToDotAlgRing_uqSlK, DotAlgRing.genK, ← fundTensorToQExtNM_bzExtAlgDegEquiv hq hK]
  refine bzExtAlgDegEquiv_symm_dualRep_ofWeightFun hq n m K_deg
    (bzDualK (u : K) u.ne_zero i).toLinearMap (fun η ↦ (u : K) ^ weightPairing η i)
    (fun S ↦ ?_) _
  rw [AlgEquiv.toLinearMap_apply, bzDualK_transpose_symm, bzActK_bzTuple, map_smul]
  rfl

private theorem fundTensorToQExtNM_uqSlKInv :
    fundTensorToQExtNM hq k hK (uqSlKInv (u : K) i • w) =
      uqSlDualRep hq n m K_deg (uqSlKInv (u : K) i) (fundTensorToQExtNM hq k hK w) := by
  apply bzExtAlgDegEquiv_symm_val_injective (u : K) u.ne_zero
  dsimp only
  rw [fundTensorToQExtNM_bzExtAlgDegEquiv hq, fundTensorToBZExt_uqSlKInv hq, uqSlDualRep,
    AlgHom.comp_apply, uqSlToDotAlgRing_uqSlKInv, DotAlgRing.genKInv,
    ← fundTensorToQExtNM_bzExtAlgDegEquiv hq hK]
  refine bzExtAlgDegEquiv_symm_dualRep_ofWeightFun hq n m K_deg
    (bzDualKInv (u : K) u.ne_zero i).toLinearMap (fun η ↦ (u : K) ^ (-weightPairing η i))
    (fun S ↦ ?_) _
  rw [AlgEquiv.toLinearMap_apply, bzDualKInv_transpose_symm, bzActKInv_bzTuple, map_smul]
  rfl

end Generators

private theorem fundTensorToQExtNM_smul_uqSlDualRep {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    {n m : ℕ} (k : Fin m → ℕ) {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg)
    (a : UqSl K (u : K) n) (v : fundTensorObj K (u : K) n k) :
    fundTensorToQExtNM hq k hK (a • v) =
      uqSlDualRep hq n m K_deg a (fundTensorToQExtNM hq k hK v) := by
  let : Module (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
    Module.compHom _ (uqSlDualRep hq n m K_deg).toRingHom
  have : IsScalarTower K (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
    ⟨fun c x w ↦ congrArg (· w) (map_smul (uqSlDualRep hq n m K_deg) c x)⟩
  exact uqSl_linear_of_generators (fundTensorToQExtNM hq k hK)
    (fundTensorToQExtNM_uqSlE hq k hK) (fundTensorToQExtNM_uqSlF hq k hK)
    (fundTensorToQExtNM_uqSlK hq k hK) (fundTensorToQExtNM_uqSlKInv hq k hK) a v

/-- **Theorem 4.2.2(4), equivariance of the inclusion**: `fundTensorToQExtNM` intertwines the
action of $U_q(\mathfrak{sl}_n)$ on the tensor product of fundamental representations with its
action `qExtNMDegUqSlAlgHom` on $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$. -/
theorem fundTensorToQExtNM_smul {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg)
    (a : UqSl K q n) (v : fundTensorObj K q n k) :
    fundTensorToQExtNM hq k hK (a • v) =
      qExtNMDegUqSlAlgHom q n m K_deg a (fundTensorToQExtNM hq k hK v) := by
  rw [qExtNMDegUqSlAlgHom_of_ne hq]
  exact fundTensorToQExtNM_smul_uqSlDualRep (u := Units.mk0 q (ne_zero_of_sub_inv_ne_zero hq)) hq k
    hK a v

/-- The $K$-linear projection of $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ onto
$\bigwedge_q^{k_1}\mathbb{C}_q^n \otimes \cdots \otimes \bigwedge_q^{k_m}\mathbb{C}_q^n$: the
basis vector of a tuple $(S_1, \dots, S_m)$ goes to $x_{S_1} \otimes \cdots \otimes x_{S_m}$ if
$|S_j| = k_j$ for all $j$, and to zero otherwise. -/
def qExtNMToFundTensor (q : K) {n m : ℕ} (k : Fin m → ℕ)
    {K_deg : ℕ} : QExtNMDeg K n m K_deg →ₗ[K] fundTensorObj K q n k :=
  Finsupp.lsum K fun S ↦ LinearMap.toSpanSingleton K _ (fundTensorBasis q n S.val)

/-- `qExtNMToFundTensor` sends the basis vector of a tuple $(S_1, \dots, S_m)$ to
$x_{S_1} \otimes \cdots \otimes x_{S_m}$ if $|S_j| = k_j$ for all $j$, and to zero otherwise. -/
theorem qExtNMToFundTensor_single {q : K} {n m : ℕ} (k : Fin m → ℕ)
    {K_deg : ℕ} (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    qExtNMToFundTensor q k (Finsupp.single S 1) = fundTensorBasis q n S.val := by
  rw [qExtNMToFundTensor, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]

/-- The projection `qExtNMToFundTensor` is a left inverse of the inclusion
`fundTensorToQExtNM`. -/
theorem qExtNMToFundTensor_comp_fundTensorToQExtNM {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg)
    (v : fundTensorObj K q n k) :
    qExtNMToFundTensor q k (fundTensorToQExtNM hq k hK v) = v := by
  refine fundTensor_induction n
    (P := fun v ↦ qExtNMToFundTensor q k (fundTensorToQExtNM hq k hK v) = v)
    (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx])
    (fun S hS ↦ ?_) v
  rw [fundTensorToQExtNM_basis hq hK S hS, qExtNMToFundTensor_single]

/-- The projection onto the tensor product for $\underline{k}$ kills the image of the inclusion of
the tensor product for a different tuple $\underline{k}'$. -/
private theorem qExtNMToFundTensor_fundTensorToQExtNM_of_ne {q : K} (hq : q - q⁻¹ ≠ 0)
    {n m : ℕ} {k k' : Fin m → ℕ} (hne : k ≠ k') {K_deg : ℕ} (hK' : (∑ j : Fin m, k' j) = K_deg)
    (v : fundTensorObj K q n k') :
    qExtNMToFundTensor q k (fundTensorToQExtNM hq k' hK' v) = 0 := by
  refine fundTensor_induction n
    (P := fun v ↦ qExtNMToFundTensor q k (fundTensorToQExtNM hq k' hK' v) = 0)
    (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx])
    (fun S hS ↦ ?_) v
  have hnot : ∃ j : Fin m, (S j).card ≠ k j := not_forall.mp fun h ↦
    hne (funext fun j ↦ (h j).symm.trans (hS j))
  rw [fundTensorToQExtNM_basis hq hK' S hS, qExtNMToFundTensor_single,
    fundTensorBasis_of_card_ne hnot]

/-- The inclusion `fundTensorToQExtNM` after the projection `qExtNMToFundTensor` is the projection
of $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ onto its $\underline{k}$-weight space;
so the image of the inclusion is that weight space, as in Theorem 4.2.2(4). -/
theorem fundTensorToQExtNM_comp_qExtNMToFundTensor {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg)
    (w : QExtNMDeg K n m K_deg) :
    fundTensorToQExtNM hq k hK (qExtNMToFundTensor q k w) =
      qExtNMWeightProj (fun j : Fin m ↦ (k j : ℤ)) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [ihx, ihy]
  | single S c =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, qExtNMToFundTensor_single,
      qExtNMWeightProj_single]
    by_cases h : ∀ j : Fin m, (S.val j).card = k j
    · simp only [h, ↓reduceIte]
      exact congrArg (c • ·) (fundTensorToQExtNM_basis hq hK S.val h)
    · have hw : (fun j : Fin m ↦ ((S.val j).card : ℤ)) ≠ fun j : Fin m ↦ (k j : ℤ) :=
        fun heq ↦ h fun j ↦ Nat.cast_injective (congrFun heq j)
      simp [fundTensorBasis_of_card_ne (not_forall.mp h), hw]

/-- **Theorem 4.2.2(4), equivariance of the projection**: `qExtNMToFundTensor` intertwines the
action `qExtNMDegUqSlAlgHom` of $U_q(\mathfrak{sl}_n)$ on
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ with its action on the tensor product of
fundamental representations. -/
theorem qExtNMToFundTensor_smul {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg)
    (a : UqSl K q n) (w : QExtNMDeg K n m K_deg) :
    qExtNMToFundTensor q k (qExtNMDegUqSlAlgHom q n m K_deg a w) =
      a • qExtNMToFundTensor q k w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [ihx, ihy]
  | single S c =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, smul_comm a c]
    congr 1
    -- The basis vector of `S` lies in the image of the inclusion for the tuple `j ↦ |S j|`.
    let kS : Fin m → ℕ := fun j ↦ (S.val j).card
    have hKS : (∑ j : Fin m, kS j) = K_deg := S.property
    rw [← fundTensorToQExtNM_basis hq hKS S.val fun _ ↦ rfl, ← fundTensorToQExtNM_smul hq kS hKS]
    by_cases hkk : k = kS
    · subst hkk
      rw [qExtNMToFundTensor_comp_fundTensorToQExtNM,
        qExtNMToFundTensor_comp_fundTensorToQExtNM]
    · rw [qExtNMToFundTensor_fundTensorToQExtNM_of_ne hq hkk,
        qExtNMToFundTensor_fundTensorToQExtNM_of_ne hq hkk, smul_zero]

/-! ### The weight space and Theorem 4.2.2(4) -/

/-- Type synonym for $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ equipped with the
$U_q(\mathfrak{sl}_n)$-module structure given by `qExtNMDegUqSlAlgHom`. -/
@[expose] def QExtNMMod (K : Type u) [Field K] (_q : K) (n m K_deg : ℕ) : Type u :=
  QExtNMDeg K n m K_deg

namespace QExtNMMod

variable {q : K} {n m K_deg : ℕ}

/-- The additive group structure of $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$. -/
instance : AddCommGroup (QExtNMMod K q n m K_deg) :=
  inferInstanceAs (AddCommGroup (QExtNMDeg K n m K_deg))

/-- The $K$-vector space structure of
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$. -/
instance : Module K (QExtNMMod K q n m K_deg) :=
  inferInstanceAs (Module K (QExtNMDeg K n m K_deg))

/-- The action of $U_q(\mathfrak{sl}_n)$ on
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$. -/
instance : Module (UqSl K q n) (QExtNMMod K q n m K_deg) where
  smul a w := qExtNMDegUqSlAlgHom q n m K_deg a w
  one_smul w := congrArg (· w) (map_one (qExtNMDegUqSlAlgHom q n m K_deg))
  mul_smul a b w := congrArg (· w) (map_mul (qExtNMDegUqSlAlgHom q n m K_deg) a b)
  smul_zero a := map_zero (qExtNMDegUqSlAlgHom q n m K_deg a)
  smul_add a x y := map_add (qExtNMDegUqSlAlgHom q n m K_deg a) x y
  add_smul a b w := congrArg (· w) (map_add (qExtNMDegUqSlAlgHom q n m K_deg) a b)
  zero_smul w := congrArg (· w) (map_zero (qExtNMDegUqSlAlgHom q n m K_deg))

/-- An element of $U_q(\mathfrak{sl}_n)$ acts on
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ by `qExtNMDegUqSlAlgHom`. -/
theorem smul_def (a : UqSl K q n) (w : QExtNMMod K q n m K_deg) :
    a • w = qExtNMDegUqSlAlgHom q n m K_deg a w := by rfl

end QExtNMMod

/-- The projection onto the $\underline{k}$-weight space is idempotent. -/
theorem qExtNMWeightProj_idem {n m K_deg : ℕ} (ν : GlWeight m) (z : QExtNMDeg K n m K_deg) :
    qExtNMWeightProj ν (qExtNMWeightProj ν z) = qExtNMWeightProj ν z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [ihx, ihy]
  | single S c =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, qExtNMWeightProj_single]
    by_cases h : (fun j : Fin m ↦ ((S.val j).card : ℤ)) = ν
    · simp only [h, ↓reduceIte, qExtNMWeightProj_single]
    · simp only [h, ↓reduceIte, map_zero]

/-- The action of $U_q(\mathfrak{sl}_n)$ commutes with the projection onto the
$\underline{k}$-weight space, for $\sum_j k_j = K$. -/
theorem qExtNMWeightProj_qExtNMDegUqSlAlgHom {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg)
    (a : UqSl K q n) (w : QExtNMDeg K n m K_deg) :
    qExtNMWeightProj (fun j ↦ (k j : ℤ)) (qExtNMDegUqSlAlgHom q n m K_deg a w) =
      qExtNMDegUqSlAlgHom q n m K_deg a (qExtNMWeightProj (fun j ↦ (k j : ℤ)) w) := by
  rw [← fundTensorToQExtNM_comp_qExtNMToFundTensor hq k hK,
    ← fundTensorToQExtNM_comp_qExtNMToFundTensor hq k hK,
    qExtNMToFundTensor_smul hq k hK, fundTensorToQExtNM_smul hq k hK]

/-- The $\underline{k}$-weight space of $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$,
for $\sum_j k_j = K$: the image of the projection `qExtNMWeightProj`, as a submodule over
$U_q(\mathfrak{sl}_n)$. -/
def qExtNMWeightSpace (K : Type u) [Field K] (q : K) (n : ℕ) {m : ℕ} (k : Fin m → ℕ) {K_deg : ℕ}
    (hK : (∑ j : Fin m, k j) = K_deg) :
    Submodule (UqSl K q n) (QExtNMMod K q n m K_deg) where
  carrier := Set.range (qExtNMWeightProj (K := K) (n := n) (K_deg := K_deg) fun j ↦ (k j : ℤ))
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ x y⟩
  smul_mem' := by
    rintro a _ ⟨w, rfl⟩
    by_cases hq : q - q⁻¹ = 0
    · refine ⟨Coalgebra.counit (R := K) a • w, ?_⟩
      rw [map_smul]
      exact (LinearMap.congr_fun (qExtNMDegUqSlAlgHom_of_eq hq n m K_deg a) _).symm
    · exact ⟨qExtNMDegUqSlAlgHom q n m K_deg a w,
        qExtNMWeightProj_qExtNMDegUqSlAlgHom hq k hK a w⟩

/-- A vector lies in the $\underline{k}$-weight space exactly when the projection
`qExtNMWeightProj` fixes it. -/
theorem mem_qExtNMWeightSpace {q : K} (n : ℕ) {m : ℕ} (k : Fin m → ℕ) {K_deg : ℕ}
    (hK : (∑ j : Fin m, k j) = K_deg) (w : QExtNMMod K q n m K_deg) :
    w ∈ qExtNMWeightSpace K q n k hK ↔ qExtNMWeightProj (fun j ↦ (k j : ℤ)) w = w := by
  refine ⟨?_, fun h ↦ ⟨w, h⟩⟩
  rintro ⟨z, rfl⟩
  exact qExtNMWeightProj_idem _ z

/-- **Theorem 4.2.2(4) (`th:qSkewHowe`, part 4)**: for each tuple $\underline{k}$ with
$\sum_j k_j = K$, the tensor product
$\bigwedge_q^{k_1} \mathbb{C}_q^n \otimes \cdots \otimes \bigwedge_q^{k_m} \mathbb{C}_q^n$ is
isomorphic, as a $U_q(\mathfrak{sl}_n)$-module, to the $\underline{k}$-weight space of
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$. -/
def qExtTensorWeightEquiv {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg) :
    fundTensorObj K q n k ≃ₗ[UqSl K q n] qExtNMWeightSpace K q n k hK where
  toFun v := ⟨fundTensorToQExtNM hq k hK v, ⟨fundTensorToQExtNM hq k hK v, by
    rw [← fundTensorToQExtNM_comp_qExtNMToFundTensor hq k hK,
      qExtNMToFundTensor_comp_fundTensorToQExtNM hq]⟩⟩
  invFun w := qExtNMToFundTensor q k w.val
  left_inv v := qExtNMToFundTensor_comp_fundTensorToQExtNM hq k hK v
  right_inv w := Subtype.ext <|
    (fundTensorToQExtNM_comp_qExtNMToFundTensor hq k hK w.val).trans
      ((mem_qExtNMWeightSpace n k hK w.val).mp w.property)
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' a v := Subtype.ext (fundTensorToQExtNM_smul hq k hK a v)

/-- The isomorphism `qExtTensorWeightEquiv` of Theorem 4.2.2(4) is the inclusion
`fundTensorToQExtNM`. -/
@[simp]
theorem qExtTensorWeightEquiv_apply_val {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg) (v : fundTensorObj K q n k) :
    (qExtTensorWeightEquiv hq k hK v).val = fundTensorToQExtNM hq k hK v := by
  rfl

/-- The inverse of `qExtTensorWeightEquiv` is the projection `qExtNMToFundTensor`. -/
@[simp]
theorem qExtTensorWeightEquiv_symm_apply {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg)
    (w : qExtNMWeightSpace K q n k hK) :
    (qExtTensorWeightEquiv hq k hK).symm w = qExtNMToFundTensor q k w.val := by
  rfl

end TensorModel

end Papers.arxiv_1210_6437
