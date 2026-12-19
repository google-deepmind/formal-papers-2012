/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.BraidingDotComm
public import Papers.arxiv_1210_6437.BraidingRepCat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Braiding Generators under $\Phi_m^n$: the Single-Sum Formula

Compares the braiding generators `braidGenT` of $\dot{U}^n(\mathfrak{gl}_m)$ (`BraidingDotLusztigT`,
`BraidingDotComm`) with operators on tensor products of fundamental representations of
$U_q(\mathfrak{sl}_n)$:

1. The exchange `swapNatWeight` of two adjacent entries of a tuple of labels.
2. The braiding `repTensorBraid` of two adjacent strands, for all pairs of label tuples.
3. The single-sum operator `fundBraidSum` of Corollary 6.2.3 and
   `phiTruncFunctor_map_braidGenT_eq_sum`: $\Phi_m^n$ sends $T_i \mathbf{1}_{\underline{k}}$ to
   `fundBraidSum` on the strands $i, i + 1$, by Lemma 6.1.1 (`le:singlesum`).

This is the first half of the comparison $\Phi_m^n(T_i) = \beta$ behind Theorem 6.2.1: the image
of $T_i$ is the explicit sum of ladders. `BraidingDotStandardBraid` identifies that sum with the
$R$-matrix braiding, and Corollary 6.2.3 is the resulting formula for the crossing.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section DotDiv

open DotUqGlTrunc

variable {K : Type u} [Field K]

/-! ### Exchanging two adjacent labels -/

/-- Structurally recursive adjacent swap on `Fin m → ℕ`, using `finCons` so `fundTensorObj`
reduces definitionally at both `i = 0` and `i = i'.succ`. -/
@[expose]
def swapNatWeight : ∀ {m : ℕ}, (Fin m → ℕ) → Fin (m - 1) → (Fin m → ℕ)
  | 0, _, i => Fin.elim0 i
  | 1, _, i => Fin.elim0 i
  | _ + 2, k, i =>
    match i with
    | ⟨0, _⟩ => finCons (k 1) (finCons (k 0) (fun j ↦ k j.succ.succ))
    | ⟨p + 1, hp⟩ => finCons (k 0) (swapNatWeight (fun j ↦ k j.succ) ⟨p, by omega⟩)

/-- The entries of `swapNatWeight k i`. -/
theorem swapNatWeight_apply :
    ∀ {m : ℕ} (k : Fin m → ℕ) (i : Fin (m - 1)) (j : Fin m),
      swapNatWeight k i j =
        if (j : ℕ) = i.val then k ⟨i.val + 1, by omega⟩
        else if (j : ℕ) = i.val + 1 then k ⟨i.val, by omega⟩
        else k j
  | 0, _, i, _ => Fin.elim0 i
  | 1, _, i, _ => Fin.elim0 i
  | m + 2, k, ⟨0, _⟩, j => by
    refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun j'' ↦ ?_) j') j
    · simp [swapNatWeight, finCons_zero]
    · simp [swapNatWeight]
    · simp [swapNatWeight, finCons_succ]
  | m + 2, k, ⟨p + 1, hp⟩, j => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [swapNatWeight, finCons_zero]
    · simp only [swapNatWeight, finCons_succ]
      rw [swapNatWeight_apply (fun l ↦ k l.succ) ⟨p, by omega⟩ j']
      by_cases h1 : (j' : ℕ) = p
      · simp only [h1, Fin.val_succ, ↓reduceIte]; rfl
      · by_cases h2 : (j' : ℕ) = p + 1
        · simp only [h2, Fin.val_succ, Nat.succ_ne_self, ↓reduceIte]; rfl
        · simp only [h1, h2, Fin.val_succ, Nat.add_right_cancel_iff, ↓reduceIte]

/-- The strand labels of $s_i \underline{k}$ are those of $\underline{k}$ with the entries
$i, i + 1$ exchanged. -/
theorem weightLabel_swapWeight (n : ℕ) {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    weightLabel n (swapWeight i k) = swapNatWeight (weightLabel n k) i := by
  ext j
  rw [swapNatWeight_apply]
  simp only [weightLabel, swapWeight]
  split_ifs <;> rfl

/-- The tensor product of fundamental representations labelled by a tuple in `finCons` form. -/
theorem fundTensorObj_finCons {q : K} (n : ℕ) {m : ℕ} (a : ℕ)
    (t : Fin m → ℕ) :
    fundTensorObj K q n (finCons a t) = fundObj K q n a ⊗ fundTensorObj K q n t := rfl

/-- Exchanging the first two entries of a tuple in `finCons` form. -/
theorem swapNatWeight_cons_zero {m : ℕ} (a b : ℕ) (t : Fin m → ℕ) (h : 0 < m + 2 - 1) :
    swapNatWeight (finCons a (finCons b t)) ⟨0, h⟩ = finCons b (finCons a t) := rfl

/-- Exchanging two entries after the first of a tuple in `finCons` form. -/
theorem swapNatWeight_cons_succ {m : ℕ} (a : ℕ) (t : Fin (m + 1) → ℕ) (p : ℕ)
    (h : p + 1 < m + 2 - 1) :
    swapNatWeight (finCons a t) ⟨p + 1, h⟩ = finCons a (swapNatWeight t ⟨p, by omega⟩) := rfl

/-! ### Morphisms on two adjacent strands of a tuple in `finCons` form -/

section Adj

variable {q : K} (n : ℕ)
  (f : ∀ a b a' b' : ℕ, fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b')

/-- A morphism on the first two strands, as a whiskering. -/
theorem fundTensorAdj_cons_zero {m : ℕ} (a b a' b' : ℕ) (t : Fin m → ℕ) (h : 0 < m + 2 - 1) :
    fundTensorAdj q n f ⟨0, h⟩ (finCons a (finCons b t)) (finCons a' (finCons b' t)) =
      (α_ _ _ _).inv ≫ f a b a' b' ▷ fundTensorObj K q n t ≫ (α_ _ _ _).hom := by
  have e : f a b a' b' ⊗ₘ fundTensorId q n t t = f a b a' b' ▷ fundTensorObj K q n t := by
    rw [fundTensorId_self, tensorHom_id]
  rw [fundTensorAdj_head]
  exact congrArg (fun x ↦ (α_ _ _ _).inv ≫ x ≫ (α_ _ _ _).hom) e

/-- A morphism on two strands after the first is a whiskering of the morphism on the remaining
strands. -/
theorem fundTensorAdj_cons_succ {m : ℕ} (a : ℕ) (t t' : Fin (m + 1) → ℕ) (p : ℕ)
    (h : p + 1 < m + 2 - 1) :
    fundTensorAdj q n f ⟨p + 1, h⟩ (finCons a t) (finCons a t') =
      fundObj K q n a ◁ fundTensorAdj q n f ⟨p, by omega⟩ t t' := by
  rw [fundTensorAdj_tail]
  exact (congrArg (· ⊗ₘ fundTensorAdj q n f ⟨p, by omega⟩ t t')
    (fundStrandId_self n a)).trans (id_tensorHom _ _)

/-- The identity morphism of the empty tensor product. -/
theorem fundTensorId_fin_zero (k l : Fin 0 → ℕ) :
    fundTensorId q n k l = 𝟙 (fundTensorObj K q n k) := by
  obtain rfl := Subsingleton.elim k l
  exact fundTensorId_self n k

/-- `fundTensorAdj` commutes with a case distinction on a proposition independent of the
labels. -/
theorem fundTensorAdj_ite (P : Prop) [Decidable P]
    (g : ∀ a b a' b' : ℕ, fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b')
    {m : ℕ} (p : Fin (m - 1)) (k l : Fin m → ℕ) :
    fundTensorAdj q n (fun a b a' b' ↦ if P then f a b a' b' else g a b a' b') p k l =
      if P then fundTensorAdj q n f p k l else fundTensorAdj q n g p k l := by
  split_ifs <;> rfl

/-- A morphism on the strands $i, i + 1$ which exchanges the two labels vanishes unless
$\underline{l}$ is $\underline{k}$ with the entries $i, i + 1$ exchanged. -/
theorem fundTensorAdj_eq_zero_of_ne_swapNatWeight
    (hf : ∀ a b a' b' : ℕ, ¬ (b = a' ∧ a = b') → f a b a' b' = 0) :
    ∀ {m : ℕ} (i : Fin (m - 1)) {k l : Fin m → ℕ},
      l ≠ swapNatWeight k i → fundTensorAdj q n f i k l = 0
  | 0, i, _, _, _ => i.elim0
  | 1, i, _, _, _ => i.elim0
  | m + 2, ⟨0, _⟩, k, l, h => by
    rw [fundTensorAdj_head]
    by_cases h0 : k 1 = l 0 ∧ k 0 = l 1
    · have ht : (fun j : Fin m ↦ k j.succ.succ) ≠ fun j ↦ l j.succ.succ := fun ht ↦ h <| by
        funext j
        refine Fin.cases h0.left.symm (fun j ↦ Fin.cases h0.right.symm (fun i ↦ ?_) j) j
        exact (congrFun ht i).symm
      exact associator_conj_eq_zero (Or.inr (fundTensorId_eq_zero n ht))
    · exact associator_conj_eq_zero (Or.inl (hf _ _ _ _ h0))
  | m + 2, ⟨p + 1, hp⟩, k, l, h => by
    rw [fundTensorAdj_tail]
    by_cases h0 : k 0 = l 0
    · have ht : (fun j : Fin (m + 1) ↦ l j.succ) ≠
          swapNatWeight (fun j ↦ k j.succ) ⟨p, by omega⟩ := fun ht ↦ h <| by
        funext j
        refine Fin.cases h0.symm (fun i ↦ ?_) j
        exact congrFun ht i
      exact tensorHom_eq_zero
        (Or.inr (fundTensorAdj_eq_zero_of_ne_swapNatWeight hf (m := m + 1) _ ht))
    · exact tensorHom_eq_zero (Or.inl (fundStrandId_eq_zero h0))

/-- The rung $E^{(s)}$ followed by the rung $F^{(r)}$ on the strands $p, p + 1$ of a tensor
product of fundamental representations, through the labels
$\underline{k} - s \alpha_p$. -/
theorem repTensorRungE_comp_repTensorRungF {m : ℕ} (p : Fin (m - 1)) (r s : ℕ)
    {k mid : Fin m → ℕ} (l : Fin m → ℕ) (h : ∀ j, (mid j : ℤ) = k j - s * simpleRoot p j) :
    repTensorRungE q n p s k mid ≫ repTensorRungF q n p r mid l =
      fundTensorAdj q n (fun a b a' b' ↦
        qExtRungE q n s a b (a - s) (b + s) ≫ qExtRungF q n r (a - s) (b + s) a' b') p k l := by
  have h0 := h ⟨p.val, by omega⟩
  have h1 := h ⟨p.val + 1, by omega⟩
  simp only [simpleRoot, ↓reduceIte, Nat.add_eq_left, one_ne_zero, mul_one, mul_neg] at h0 h1
  have e0 : mid ⟨p.val, by omega⟩ = k ⟨p.val, by omega⟩ - s := by omega
  have e1 : mid ⟨p.val + 1, by omega⟩ = k ⟨p.val + 1, by omega⟩ + s := by omega
  rw [repTensorRungE, repTensorRungF, fundTensorAdj_comp n _ _ p l fun j hj hj' ↦ by
    have := h j
    simp only [simpleRoot, hj, hj', ↓reduceIte, mul_zero, sub_zero] at this
    omega]
  refine fundTensorAdj_congr n p ?_
  rw [e0, e1]

end Adj

/-! ### The braiding of adjacent strands with free endpoints -/

/-- The braiding $\bigwedge_q^a \otimes \bigwedge_q^b \to \bigwedge_q^{a'} \otimes
\bigwedge_q^{b'}$ of two fundamental representations with free target labels: `fundBraid` when
$(a', b') = (b, a)$, and zero otherwise. -/
@[expose]
def fundBraidHom {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ) (n a b a' b' : ℕ) :
    fundObj K q n a ⊗ fundObj K q n b ⟶
      fundObj K q n a' ⊗ fundObj K q n b' :=
  (fundBraid hq v n a b).hom ≫
    (fundStrandId q n b a' ⊗ₘ fundStrandId q n a b')

/-- With the labels exchanged, `fundBraidHom` is the braiding `fundBraid`. -/
theorem fundBraidHom_swap {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ) (n a b : ℕ) :
    fundBraidHom hq v n a b b a = (fundBraid hq v n a b).hom := by
  rw [fundBraidHom, fundStrandId_self, fundStrandId_self, MonoidalCategory.id_tensorHom_id,
    Category.comp_id]

/-- `fundBraidHom` vanishes unless the target labels are the source labels exchanged. -/
theorem fundBraidHom_eq_zero {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ) {n a b a' b' : ℕ}
    (h : ¬ (b = a' ∧ a = b')) : fundBraidHom hq v n a b a' b' = 0 := by
  rw [fundBraidHom]
  by_cases h₁ : b = a'
  · rw [fundStrandId_eq_zero (fun h₂ ↦ h ⟨h₁, h₂⟩),
      MonoidalPreadditive.tensor_zero, Limits.comp_zero]
  · rw [fundStrandId_eq_zero h₁, MonoidalPreadditive.zero_tensor,
      Limits.comp_zero]

/-- The braiding $T_i : \underline{k} \to \underline{l}$ of the strands $i, i + 1$ of a tensor
product of fundamental representations (`arXiv:1210.6437v4`, §6.1), for all pairs of label
tuples: `fundBraid` on the strands $i, i + 1$ and the identity on the others. It is zero unless
$\underline{l}$ is $\underline{k}$ with the entries $i, i + 1$ exchanged. -/
@[expose]
def repTensorBraid {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ) {m : ℕ}
    (i : Fin (m - 1)) (k l : Fin m → ℕ) :
    fundTensorObj K q n k ⟶ fundTensorObj K q n l :=
  fundTensorAdj q n (fundBraidHom hq v n) i k l

/-- The braiding of the first two strands, as a whiskering of `fundBraid`. -/
theorem repTensorBraid_cons_zero {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ)
    {m : ℕ} (a b : ℕ) (t : Fin m → ℕ) (h : 0 < m + 2 - 1) :
    repTensorBraid hq v n ⟨0, h⟩ (finCons a (finCons b t)) (finCons b (finCons a t)) =
      (α_ _ _ _).inv ≫ (fundBraid hq v n a b).hom ▷ fundTensorObj K q n t ≫
        (α_ _ _ _).hom := by
  rw [repTensorBraid, fundTensorAdj_cons_zero, fundBraidHom_swap]

/-- The braiding of two strands after the first is a whiskering of the braiding on the remaining
strands. -/
theorem repTensorBraid_cons_succ {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ)
    {m : ℕ} (a : ℕ) (t t' : Fin (m + 1) → ℕ) (p : ℕ) (h : p + 1 < m + 2 - 1) :
    repTensorBraid hq v n ⟨p + 1, h⟩ (finCons a t) (finCons a t') =
      fundObj K q n a ◁ repTensorBraid hq v n ⟨p, by omega⟩ t t' :=
  fundTensorAdj_cons_succ n _ a t t' p h

/-- The braiding $T_i : \underline{k} \to \underline{l}$ vanishes unless $\underline{l}$ is
$\underline{k}$ with the entries $i, i + 1$ exchanged. -/
theorem repTensorBraid_eq_zero {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ)
    {m : ℕ} (i : Fin (m - 1)) {k l : Fin m → ℕ} (h : l ≠ swapNatWeight k i) :
    repTensorBraid hq v n i k l = 0 :=
  fundTensorAdj_eq_zero_of_ne_swapNatWeight n _ (fun _ _ _ _ ↦ fundBraidHom_eq_zero hq v) i h

/-- The braiding $T_i : \underline{k} \to \underline{l}$ is an isomorphism when $\underline{l}$
is $\underline{k}$ with the entries $i, i + 1$ exchanged. -/
theorem isIso_repTensorBraid {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ) :
    ∀ {m : ℕ} (i : Fin (m - 1)) {k l : Fin m → ℕ},
      l = swapNatWeight k i → IsIso (repTensorBraid hq v n i k l)
  | 0, i, _, _, _ => i.elim0
  | 1, i, _, _, _ => i.elim0
  | m + 2, ⟨0, hi⟩, k, l, h => by
    obtain ⟨a, k, rfl⟩ := exists_eq_finCons k
    obtain ⟨b, t, rfl⟩ := exists_eq_finCons k
    rw [swapNatWeight_cons_zero] at h
    subst h
    rw [repTensorBraid_cons_zero]
    exact ((α_ _ _ _).symm ≪≫ whiskerRightIso (fundBraid hq v n a b) _ ≪≫ α_ _ _ _).isIso_hom
  | m + 2, ⟨p + 1, hp⟩, k, l, h => by
    obtain ⟨a, t, rfl⟩ := exists_eq_finCons k
    rw [swapNatWeight_cons_succ] at h
    subst h
    rw [repTensorBraid_cons_succ]
    have := isIso_repTensorBraid hq v n (m := m + 1) ⟨p, by omega⟩ (k := t) rfl
    exact (whiskerLeftIso _ (asIso (repTensorBraid hq v n _ t _))).isIso_hom

/-! ### The single-sum formula -/

/-- The single-sum formula for $\Phi_2^n(T_0 \mathbf{1}_{(k, l)})$ on
$\bigwedge_q^k \otimes \bigwedge_q^l$ (`arXiv:1210.6437v4`, Corollary 6.2.3):
$$(-1)^{k + kl} q^k v^{-kl} \sum_{b = 0}^{k} (-q)^{-b} F^{(l + b - k)} E^{(b)}.$$
When $l + b < k$ the truncated subtraction gives $F^{(0)}$ between different labels and the
summand vanishes. -/
def fundBraidSum (q : K) (v : Kˣ) (n k l : ℕ) :
    fundObj K q n k ⊗ fundObj K q n l ⟶
      fundObj K q n l ⊗ fundObj K q n k :=
  ((-1 : K) ^ (k + k * l) * q ^ k * ((v : K) ^ (k * l))⁻¹) •
    ∑ b ∈ range (k + 1), ((-q) ^ b)⁻¹ •
      (qExtRungE q n b k l (k - b) (l + b) ≫
        qExtRungF q n (l + b - k) (k - b) (l + b) l k)

/-- The defining formula of `fundBraidSum`. -/
theorem fundBraidSum_eq_sum_qExtRung {q : K} (v : Kˣ)
    {n k l : ℕ} :
    fundBraidSum q v n k l =
      ((-1 : K) ^ (k + k * l) * q ^ k * ((v : K) ^ (k * l))⁻¹) •
        ∑ b ∈ range (k + 1), ((-q) ^ b)⁻¹ •
          (qExtRungE q n b k l (k - b) (l + b) ≫
            qExtRungF q n (l + b - k) (k - b) (l + b) l k) := by
  rw [fundBraidSum]

/-- The operator `fundBraidSum` as the double sum over the exponents of $F^{(A)} E^{(B)}$ with
$B - A = k - l$, the form of Lemma 6.1.1 (`le:singlesum`) of `arXiv:1210.6437v4`. -/
theorem fundBraidSum_eq_sum_sum {q : K} (v : Kˣ)
    (n k l : ℕ) :
    fundBraidSum q v n k l =
      ((-1 : K) ^ ((k : ℤ) + (k : ℤ) * (l : ℤ)) *
        q ^ (k : ℤ) * (v : K) ^ (-((k : ℤ) * (l : ℤ)))) •
      ∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1),
        if -(A : ℤ) + (B : ℤ) = (k : ℤ) - (l : ℤ) then
          (-q) ^ (-(B : ℤ)) •
            (qExtRungE q n B k l (k - B) (l + B) ≫
              qExtRungF q n A (k - B) (l + B) l k)
        else 0 := by
  by_cases hk : k ≤ n
  swap
  · refine ((Limits.IsZero.iff_id_eq_zero _).mpr ?_).eq_of_src _ _
    rw [← MonoidalCategory.id_tensorHom_id,
      id_fundObj_eq_zero (show n < k by omega),
      MonoidalPreadditive.zero_tensor]
  by_cases hl : l ≤ n
  swap
  · refine ((Limits.IsZero.iff_id_eq_zero _).mpr ?_).eq_of_src _ _
    rw [← MonoidalCategory.id_tensorHom_id,
      id_fundObj_eq_zero (show n < l by omega),
      MonoidalPreadditive.tensor_zero]
  have hscal : (-1 : K) ^ (k + k * l) * q ^ k * ((v : K) ^ (k * l))⁻¹ =
      (-1 : K) ^ ((k : ℤ) + (k : ℤ) * (l : ℤ)) * q ^ (k : ℤ) *
        (v : K) ^ (-((k : ℤ) * (l : ℤ))) := by
    rw [zpow_neg, zpow_natCast, ← Nat.cast_mul, zpow_natCast, ← Nat.cast_add, zpow_natCast]
  rw [fundBraidSum, hscal]
  congr 1
  symm
  rw [Finset.sum_comm, ← Finset.sum_subset (range_subset_range.mpr (Nat.succ_le_succ hk))
    fun b _ hb ↦ Finset.sum_eq_zero fun a _ ↦ by
      rw [qExtRungE_eq_zero
        (fun h ↦ hb (mem_range.mpr (by omega))), Limits.zero_comp, smul_zero, ite_self]]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbk : b ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hb)
  by_cases h : k ≤ l + b
  · rw [Finset.sum_eq_single (l + b - k)
      (fun a _ ha ↦ ite_eq_right_iff.mpr fun h' ↦ absurd (by omega) ha)
      (fun ha ↦ absurd (mem_range.mpr (by omega)) ha)]
    split_ifs with hc
    · rw [zpow_neg, zpow_natCast]
    · exact absurd (by omega) hc
  · rw [qExtRungF_eq_zero (by omega), Limits.comp_zero, smul_zero]
    exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' (by omega)

/-- The single-sum operator with free target labels: `fundBraidSum` when
$(a', b') = (b, a)$, and zero otherwise. -/
@[expose]
def fundBraidSumHom (q : K) (v : Kˣ)
    (n a b a' b' : ℕ) :
    fundObj K q n a ⊗ fundObj K q n b ⟶
      fundObj K q n a' ⊗ fundObj K q n b' :=
  fundBraidSum q v n a b ≫
    (fundStrandId q n b a' ⊗ₘ fundStrandId q n a b')

/-- With the labels exchanged, `fundBraidSumHom` is `fundBraidSum`. -/
theorem fundBraidSumHom_swap {q : K} (v : Kˣ)
    (n a b : ℕ) : fundBraidSumHom q v n a b b a = fundBraidSum q v n a b := by
  rw [fundBraidSumHom, fundStrandId_self, fundStrandId_self, MonoidalCategory.id_tensorHom_id,
    Category.comp_id]

/-- `fundBraidSumHom` vanishes unless the target labels are the source labels exchanged. -/
theorem fundBraidSumHom_eq_zero {q : K} (v : Kˣ)
    {n a b a' b' : ℕ} (h : ¬ (b = a' ∧ a = b')) : fundBraidSumHom q v n a b a' b' = 0 := by
  rw [fundBraidSumHom]
  by_cases h₁ : b = a'
  · rw [fundStrandId_eq_zero (fun h₂ ↦ h ⟨h₁, h₂⟩),
      MonoidalPreadditive.tensor_zero, Limits.comp_zero]
  · rw [fundStrandId_eq_zero h₁, MonoidalPreadditive.zero_tensor,
      Limits.comp_zero]

/-- $\Phi_m^n$ sends $F_i^{(B)} \mathbf{1}_{\underline{k}}$ followed by $E_i^{(A)}$ to the rung
$E^{(B)}$ followed by the rung $F^{(A)}$ on the strands $i, i + 1$. -/
private theorem phiTruncFunctor_map_divF_comp_divE {q : K}
    (hq : IsGenericQuantumParameter q) {m n : ℕ} (i : Fin (m - 1)) (A B : ℕ)
    {k : GlWeight m} (hk : IsNBounded n k) (l : GlWeight m) :
    (phiTruncFunctor hq m n).map
        (divF i B k (k - B • simpleRoot i) ≫ divE i A (k - B • simpleRoot i) l) =
      fundTensorAdj q n (fun a b a' b' ↦
        qExtRungE q n B a b (a - B) (b + B) ≫
          qExtRungF q n A (a - B) (b + B) a' b') i
        (weightLabel n k) (weightLabel n l) := by
  have hq' := hq.sub_inv_ne_zero
  rw [Functor.map_comp]
  refine (congrArg₂ (· ≫ ·) (phiTruncFunctor_map_divF hq i B k _)
    (phiTruncFunctor_map_divE hq i A _ l)).trans ?_
  by_cases hmid : IsNBounded n (k - B • simpleRoot i)
  · refine repTensorRungE_comp_repTensorRungF n i A B _ fun j ↦ ?_
    -- `weightLabel n k j` is `strandLabel n (k j)` by definition; the `show`s state
    -- `natCast_strandLabel` in terms of `weightLabel` so that it can rewrite.
    rw [show (weightLabel n (k - B • simpleRoot i) j : ℤ) = _ from
        natCast_strandLabel (hmid j).left,
      show (weightLabel n k j : ℤ) = _ from natCast_strandLabel (hk j).left]
    simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  · refine (congrArg (· ≫ _) ((phiObj_isZero hmid).eq_of_tgt _ 0)).trans
      (Limits.zero_comp.trans ?_)
    symm
    refine (fundTensorAdj_congr n (g := fun _ _ _ _ ↦ 0) i ?_).trans
      (fundTensorAdj_zero n i _ _)
    have h0 : (weightLabel n k ⟨i.val, by omega⟩ : ℤ) = k ⟨i.val, by omega⟩ :=
      natCast_strandLabel (hk _).left
    have h1 : (weightLabel n k ⟨i.val + 1, by omega⟩ : ℤ) = k ⟨i.val + 1, by omega⟩ :=
      natCast_strandLabel (hk _).left
    by_cases hB : B ≤ weightLabel n k ⟨i.val, by omega⟩
    · refine comp_eq_zero_of_fundObj_gt _ _ (Or.inr ?_)
      by_contra hle
      refine hmid fun j ↦ ?_
      have hj := hk j
      have hi0 := hk ⟨i.val, by omega⟩
      have hi1 := hk ⟨i.val + 1, by omega⟩
      simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot]
      split_ifs with h₁ h₂
      · rw [show j = ⟨i.val, by omega⟩ from Fin.ext h₁]; omega
      · rw [show j = ⟨i.val + 1, by omega⟩ from Fin.ext h₂]; omega
      · omega
    · rw [qExtRungE_eq_zero (by omega), Limits.zero_comp]

/-- $\Phi_m^n$ sends the braiding generator $T_i \mathbf{1}_{\underline{k}} : \underline{k} \to
\underline{l}$ to the single-sum operator `fundBraidSum` on the strands $i, i + 1$, for all
weights $\underline{k}$ and $\underline{l}$, by Lemma 6.1.1 (`le:singlesum`) of
`arXiv:1210.6437v4`. -/
theorem phiTruncFunctor_map_braidGenT_eq_sum {q : K} (hq : IsGenericQuantumParameter q)
    (v : Kˣ) {m n : ℕ} (i : Fin (m - 1)) (k l : GlWeight m) :
    (phiTruncFunctor hq m n).map (braidGenT v i k l) =
      fundTensorAdj q n (fundBraidSumHom q v n) i (weightLabel n k)
        (weightLabel n l) := by
  have hq' := hq.sub_inv_ne_zero
  by_cases hk : IsNBounded n k
  swap
  · exact (phiObj_isZero hk).eq_of_src _ _
  by_cases hlb : IsNBounded n l
  swap
  · exact (phiObj_isZero hlb).eq_of_tgt _ _
  have hk' := (isNBounded_swapWeight i k).mpr hk
  by_cases hl : l = swapWeight i k
  swap
  · rw [braidGenT_eq_zero v i hl, Functor.map_zero]
    refine (fundTensorAdj_eq_zero_of_ne_swapNatWeight n _
      (fun _ _ _ _ ↦ fundBraidSumHom_eq_zero v) i fun h ↦ hl (funext fun j ↦ ?_)).symm
    have hj : strandLabel n (l j) = strandLabel n (swapWeight i k j) :=
      congrFun (h.trans (weightLabel_swapWeight n i k).symm) j
    exact (natCast_strandLabel (n := n) (hlb j).left).symm.trans
      ((congrArg Nat.cast hj).trans (natCast_strandLabel (hk' j).left))
  subst hl
  have h0 : (weightLabel n k ⟨i.val, by omega⟩ : ℤ) = k ⟨i.val, by omega⟩ :=
    natCast_strandLabel (hk _).left
  have h1 : (weightLabel n k ⟨i.val + 1, by omega⟩ : ℤ) = k ⟨i.val + 1, by omega⟩ :=
    natCast_strandLabel (hk _).left
  have hx : weightLabel n (swapWeight i k) ⟨i.val, by omega⟩ =
      weightLabel n k ⟨i.val + 1, by omega⟩ := by
    simp only [weightLabel, swapWeight_apply_left]
  have hy : weightLabel n (swapWeight i k) ⟨i.val + 1, by omega⟩ =
      weightLabel n k ⟨i.val, by omega⟩ := by
    simp only [weightLabel, swapWeight_apply_right]
  have key : fundTensorAdj q n (fundBraidSumHom q v n) i (weightLabel n k)
        (weightLabel n (swapWeight i k)) =
      fundTensorAdj q n (fun a b a' b' ↦
        ((-1 : K) ^ (k ⟨i.val, by omega⟩ + k ⟨i.val, by omega⟩ * k ⟨i.val + 1, by omega⟩) *
          q ^ (k ⟨i.val, by omega⟩) *
          (v : K) ^ (-(k ⟨i.val, by omega⟩ * k ⟨i.val + 1, by omega⟩))) •
        ∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1),
          if -(A : ℤ) + (B : ℤ) = weightPairing k i then
            (-q) ^ (-(B : ℤ)) •
              (qExtRungE q n B a b (a - B) (b + B) ≫ qExtRungF q n A (a - B) (b + B) a' b')
          else 0) i (weightLabel n k) (weightLabel n (swapWeight i k)) := by
    refine fundTensorAdj_congr n i ?_
    rw [hx, hy, fundBraidSumHom_swap, fundBraidSum_eq_sum_sum, weightPairing, h0, h1]
  rw [key]
  simp only [fundTensorAdj_smul, fundTensorAdj_sum, fundTensorAdj_ite, fundTensorAdj_zero]
  rw [braidGenT_def, lusztigT''_eq_sum_sum_divF_comp_divE hq.ne_zero le_rfl]
  simp only [Functor.map_smul, Functor.map_sum]
  congr 1
  refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
  split_ifs with hAB
  · exact ((phiTruncFunctor hq m n).map_smul _ _).trans
      (congrArg _ (phiTruncFunctor_map_divF_comp_divE hq i A B hk _))
  · exact (phiTruncFunctor hq m n).map_zero _ _

end DotDiv

end Papers.arxiv_1210_6437
