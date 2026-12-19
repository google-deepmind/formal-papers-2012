/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.BraidingDotSingleSum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identification of $\Phi_m^n(T_i \mathbf{1}_{\underline{k}})$ with `fundBraid` (Lemma 6.2.2)

Proves `fundBraidSum_eq_fundBraid` (including Lemma 6.2.2 `le:standardbraid`,
`fundBraidSum_one_one`) and `phiTruncFunctor_map_braidGenT`: for all $m$, all
$i : \mathrm{Fin}(m - 1)$ and all pairs of weights, $\Phi_m^n$ sends
$T_i \mathbf{1}_{\underline{k}}$ to the $R$-matrix braiding `repTensorBraid` of the strands
$i, i + 1$.

This is the statement that $\Phi_m^n$ sends the generators of the braiding of
$\dot{U}^n(\mathfrak{gl}_\bullet)$ to the braiding of $\mathcal{R}ep(\mathrm{SL}_n)$, which is
the content of Theorem 6.2.1 on generators; together with `BraidingDotSingleSum` it gives the
formula of Corollary 6.2.3.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

section DotSum

open DotUqGlTrunc

variable {K : Type u} [Field K]

/-! ### Multiplication and comultiplication with the unit strand -/

private theorem whiskerLeft_rightUnitor_inv_comp {C : Type*} [Category* C] [MonoidalCategory C]
    {A B D : C} (g : A ⊗ B ⟶ D) :
    A ◁ (ρ_ B).inv ≫ (α_ A B (𝟙_ C)).inv ≫ g ▷ 𝟙_ C = g ≫ (ρ_ D).inv := by
  rw [← Category.assoc, ← rightUnitor_tensor_inv, rightUnitor_inv_naturality]

private theorem leftUnitor_inv_whiskerRight_comp {C : Type*} [Category* C] [MonoidalCategory C]
    {A B D : C} (g : A ⊗ B ⟶ D) :
    (λ_ A).inv ▷ B ≫ (α_ (𝟙_ C) A B).hom ≫ 𝟙_ C ◁ g = g ≫ (λ_ D).inv := by
  rw [← Category.assoc, ← leftUnitor_tensor_inv, leftUnitor_inv_naturality]

/-- The rung $F^{(l)}$ out of $\bigwedge_q^0 \otimes \bigwedge_q^l$ is the braiding. -/
theorem qExtRungF_zero_left_eq_fundBraid {q : K} (hq : IsGenericQuantumParameter q)
    (v : Kˣ) (n l : ℕ) :
    qExtRungF q n l 0 l l 0 = (fundBraid hq v n 0 l).hom := by
  rw [fundBraid_zero_left, qExtRungF, qExtSplit_zero_right, qExtMerge_zero_left,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange, reassoc_of% whiskerLeft_rightUnitor_inv_comp, Category.assoc]

/-- The rung $E^{(k)}$ out of $\bigwedge_q^k \otimes \bigwedge_q^0$ is the braiding. -/
theorem qExtRungE_zero_right_eq_fundBraid {q : K} (hq : IsGenericQuantumParameter q)
    (v : Kˣ) (n k : ℕ) :
    qExtRungE q n k k 0 0 k = (fundBraid hq v n k 0).hom := by
  rw [fundBraid_zero_right, qExtRungE, qExtSplit_zero_left, qExtMerge_zero_right,
    comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange,
    reassoc_of% leftUnitor_inv_whiskerRight_comp, Category.assoc]

/-- The rung $F$ of size one into $\bigwedge_q^b \otimes \bigwedge_q^0$ is the
multiplication $\bigwedge_q^a \otimes \bigwedge_q^1 \to \bigwedge_q^b$. -/
private theorem qExtRungF_one_right {q : K} (n a b : ℕ) :
    qExtRungF q n 1 a 1 b 0 =
      qExtMerge q n a 1 b ≫ (ρ_ (fundObj K q n b)).inv ≫
        (fundObj K q n b ◁ (fundObjZeroIso q n).inv) := by
  rw [qExtRungF, qExtSplit_zero_right, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange,
    reassoc_of% whiskerLeft_rightUnitor_inv_comp]

private theorem conj_rightUnitor {q : K} {n : ℕ}
    {A B C D : FiniteHopfModuleCat K (UqSl K q n)} (f : A ⊗ B ⟶ C ⊗ D) :
    (A ◁ (ρ_ B).inv) ≫ (α_ A B (𝟙_ _)).inv ≫ (f ▷ 𝟙_ _) ≫ (α_ C D (𝟙_ _)).hom ≫
        (C ◁ (ρ_ D).hom) = f := by
  rw [← Category.assoc, ← rightUnitor_tensor_inv, ← Category.assoc,
    ← rightUnitor_inv_naturality, Category.assoc, ← rightUnitor_tensor_hom, Iso.inv_hom_id,
    Category.comp_id]

private theorem push_rightUnitor {q : K} {n : ℕ}
    {A B C D : FiniteHopfModuleCat K (UqSl K q n)} (f : A ⊗ B ⟶ C ⊗ D) :
    (A ◁ (ρ_ B).inv) ≫ (α_ A B (𝟙_ _)).inv ≫ (f ▷ 𝟙_ _) ≫ (α_ C D (𝟙_ _)).hom =
      f ≫ (C ◁ (ρ_ D).inv) := by
  rw [← Category.assoc, ← rightUnitor_tensor_inv, ← Category.assoc,
    ← rightUnitor_inv_naturality, Category.assoc, rightUnitor_tensor_inv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem push_right_iso {q : K} {n : ℕ}
    {A B C D E F : FiniteHopfModuleCat K (UqSl K q n)}
    (f : A ⊗ B ⟶ C ⊗ D) (g : E ⟶ F) :
    (A ◁ (B ◁ g)) ≫ (α_ A B F).inv ≫ (f ▷ F) ≫ (α_ C D F).hom =
      ((α_ A B E).inv ≫ (f ▷ E) ≫ (α_ C D E).hom) ≫ (C ◁ (D ◁ g)) := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]
  simp only [Category.assoc]

private theorem cancel_right_iso {q : K} {n : ℕ}
    {A B C D E F : FiniteHopfModuleCat K (UqSl K q n)}
    (f : A ⊗ B ⟶ C ⊗ D) (e : E ≅ F) :
    (A ◁ (B ◁ e.inv)) ≫ (α_ A B E).inv ≫ (f ▷ E) ≫ (α_ C D E).hom ≫ (C ◁ (D ◁ e.hom)) =
      (α_ A B F).inv ≫ (f ▷ F) ≫ (α_ C D F).hom := by
  rw [reassoc_of% push_right_iso f e.inv, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]


/-! ### Base cases -/

/-- Base case $k = 0$: `fundBraidSum 0 l = (fundBraid 0 l).hom`. -/
theorem fundBraidSum_zero_left {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n l : ℕ) :
    fundBraidSum q v n 0 l = (fundBraid hq v n 0 l).hom := by
  rw [← qExtRungF_zero_left_eq_fundBraid hq v n l, fundBraidSum_eq_sum_qExtRung, zero_add,
    Finset.sum_range_one]
  dsimp only [Nat.add_zero, Nat.sub_zero]
  rw [qExtRungE_zero, Category.id_comp]
  simp

/-- Base case $l = 0$: `fundBraidSum k 0 = (fundBraid k 0).hom`. -/
theorem fundBraidSum_zero_right {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n k : ℕ) :
    fundBraidSum q v n k 0 = (fundBraid hq v n k 0).hom := by
  have hq' := hq.sub_inv_ne_zero
  have key : ∀ x y z : ℕ, x = 0 → y = k → z = 0 →
      qExtRungE q n k k 0 x y ≫ qExtRungF q n z x y 0 k = qExtRungE q n k k 0 0 k := by
    rintro _ _ _ rfl rfl rfl
    rw [qExtRungF_zero, Category.comp_id]
  have hu : (-q) ^ k ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hq.ne_zero)
  rw [← qExtRungE_zero_right_eq_fundBraid hq v n k, fundBraidSum_eq_sum_qExtRung,
    Finset.sum_eq_single k
      (fun b hb hbk ↦ by
        have := mem_range.mp hb
        rw [qExtRungF_eq_zero (by omega), Limits.comp_zero, smul_zero])
      (fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_self k)) h),
    key _ _ _ (Nat.sub_self k) (Nat.zero_add k) (by omega), smul_smul, mul_zero, pow_zero,
    inv_one, mul_one, add_zero, ← mul_pow, neg_one_mul, mul_inv_cancel₀ hu, one_smul]

/-- **Lemma 6.2.2 (`le:standardbraid`)**: on $\mathbb{C}_q^n \otimes \mathbb{C}_q^n$ the ladder
sum $q^{1 - 1/n} (1 - q^{-1} F E)$ of the braiding formula (Corollary 6.2.3 at $k = l = 1$) is
the braiding $\beta_{\mathbb{C}_q^n, \mathbb{C}_q^n}$, the normalized $R$-matrix `jimboR`
(`fundBraid_one_one`), which is defined by Jimbo's matrix (`heckeR_tmul_basis`). The content is
the ladder formula `heckeR_eq_smul_id_sub_rungE_comp_rungF` for that matrix. -/
theorem fundBraidSum_one_one {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n : ℕ) :
    fundBraidSum q v n 1 1 = (fundBraid hq v n 1 1).hom := by
  have hu : q ≠ 0 := hq.ne_zero
  rw [fundBraid_one_one, jimboR_def, heckeR_eq_smul_id_sub_rungE_comp_rungF hu,
    fundBraidSum_eq_sum_qExtRung,
    Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, qExtRungE_zero, qExtRungF_zero,
    Category.comp_id, pow_zero, inv_one, one_smul, pow_one, smul_add, smul_smul,
    sub_eq_add_neg]
  rw [smul_neg, ← neg_smul]
  congr 2
  · ring
  · field_simp

/-! ### Three strands -/

/-- A tuple of three labels. -/
private abbrev natTriple (a b c : ℕ) : Fin 3 → ℕ :=
  finCons a (finCons b (finCons c fun j : Fin 0 ↦ j.elim0))

/-- The $\mathfrak{gl}_3$-weight with entries three natural numbers. -/
private def intTriple (a b c : ℕ) : GlWeight 3 :=
  fun j ↦ (natTriple a b c j : ℤ)

@[simp] private theorem intTriple_zero (a b c : ℕ) : intTriple a b c 0 = a := rfl
@[simp] private theorem intTriple_one (a b c : ℕ) : intTriple a b c 1 = b := rfl
@[simp] private theorem intTriple_two (a b c : ℕ) : intTriple a b c 2 = c := rfl

/-- The tensor product of three fundamental representations, without the trailing unit. -/
private def fundTensorThreeIso (q : K) (n a b c : ℕ) :
    fundTensorObj K q n (natTriple a b c) ≅
      fundObj K q n a ⊗ (fundObj K q n b ⊗ fundObj K q n c) :=
  whiskerLeftIso (fundObj K q n a) (whiskerLeftIso (fundObj K q n b) (ρ_ (fundObj K q n c)))

private theorem fundTensorThreeIso_conj_zero {q : K} (n : ℕ)
    (f : ∀ a b a' b' : ℕ, fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b')
    (a b c a' b' : ℕ) :
    (fundTensorThreeIso q n a b c).inv ≫
        fundTensorAdj q n f ⟨0, by omega⟩ (natTriple a b c) (natTriple a' b' c) ≫
        (fundTensorThreeIso q n a' b' c).hom =
      (α_ _ _ _).inv ≫ f a b a' b' ▷ fundObj K q n c ≫ (α_ _ _ _).hom := by
  rw [fundTensorAdj_cons_zero]
  exact cancel_right_iso (f a b a' b') (ρ_ (fundObj K q n c))

private theorem fundTensorThreeIso_conj_one {q : K} (n : ℕ)
    (f : ∀ a b a' b' : ℕ, fundObj K q n a ⊗ fundObj K q n b ⟶ fundObj K q n a' ⊗ fundObj K q n b')
    (a b c b' c' : ℕ) :
    (fundTensorThreeIso q n a b c).inv ≫
        fundTensorAdj q n f ⟨1, by omega⟩ (natTriple a b c) (natTriple a b' c') ≫
        (fundTensorThreeIso q n a b' c').hom =
      fundObj K q n a ◁ f b c b' c' := by
  have key : fundObj K q n a ◁ (fundObj K q n b ◁ (ρ_ (fundObj K q n c)).inv) ≫
      fundObj K q n a ◁ ((α_ _ _ _).inv ≫ f b c b' c' ▷ 𝟙_ _ ≫ (α_ _ _ _).hom) ≫
      fundObj K q n a ◁ (fundObj K q n b' ◁ (ρ_ (fundObj K q n c')).hom) =
      fundObj K q n a ◁ f b c b' c' := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      Category.assoc, Category.assoc, conj_rightUnitor]
  rw [fundTensorAdj_cons_succ, fundTensorAdj_cons_zero]
  exact key

private theorem conj_iso_comp3 {C : Type*} [Category C]
    {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : C}
    (e₀ : A₀ ≅ B₀) (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) (e₃ : A₃ ≅ B₃)
    (f₁ : A₀ ⟶ A₁) (f₂ : A₁ ⟶ A₂) (f₃ : A₂ ⟶ A₃) :
    e₀.inv ≫ (f₁ ≫ f₂ ≫ f₃) ≫ e₃.hom =
      (e₀.inv ≫ f₁ ≫ e₁.hom) ≫ (e₁.inv ≫ f₂ ≫ e₂.hom) ≫ (e₂.inv ≫ f₃ ≫ e₃.hom) := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The image under $\Phi_m^n$ of the relation $T_i T_j E_i \mathbf{1}_{\underline{k}} =
E_j T_i T_j \mathbf{1}_{\underline{k}}$ for $|i - j| = 1$
(`divE_comp_braidGenT_comp_braidGenT`). -/
private theorem repTensorRungF_comp_braidSum_comp_braidSum {q : K}
    (hq : IsGenericQuantumParameter q) (v : Kˣ) {m n : ℕ}
    {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) {k a b c d : GlWeight m}
    (l : GlWeight m) (ha : a = k + simpleRoot i) (hb : b = swapWeight j a)
    (hc : c = swapWeight j k) (hd : d = swapWeight i c) :
    repTensorRungF q n i 1 (weightLabel n k) (weightLabel n a) ≫
        fundTensorAdj q n (fundBraidSumHom q v n) j (weightLabel n a)
          (weightLabel n b) ≫
        fundTensorAdj q n (fundBraidSumHom q v n) i (weightLabel n b)
          (weightLabel n l) =
      fundTensorAdj q n (fundBraidSumHom q v n) j (weightLabel n k)
          (weightLabel n c) ≫
        fundTensorAdj q n (fundBraidSumHom q v n) i (weightLabel n c)
          (weightLabel n d) ≫
        repTensorRungF q n j 1 (weightLabel n d) (weightLabel n l) := by
  have h := congrArg (phiTruncFunctor hq m n).map
    (divE_comp_braidGenT_comp_braidGenT (n := n) hq v hadj l ha hb hc hd)
  simp only [Functor.map_comp, phiTruncFunctor_map_braidGenT_eq_sum] at h
  exact ((congrArg (· ≫ _) (phiTruncFunctor_map_divE hq i 1 k a)).symm.trans h).trans
    (congrArg (fun x ↦ _ ≫ _ ≫ x) (phiTruncFunctor_map_divE hq j 1 d l))

private theorem fundBraidSum_natural_qExtMerge_right_L {q : K}
    (hq : IsGenericQuantumParameter q) (v : Kˣ) (n k l : ℕ) {a : ℕ}
    (ha : l + 1 = a) :
    (fundTensorThreeIso q n k l 1).inv ≫
      (repTensorRungF q n ⟨1, by omega⟩ 1 (natTriple k l 1)
          (natTriple k a 0) ≫
        fundTensorAdj q n (fundBraidSumHom q v n) ⟨0, by omega⟩
          (natTriple k a 0) (natTriple a k 0) ≫
        fundTensorAdj q n (fundBraidSumHom q v n) ⟨1, by omega⟩
          (natTriple a k 0) (natTriple a 0 k)) ≫
      (fundTensorThreeIso q n a 0 k).hom =
    (fundObj K q n k ◁ qExtMerge q n l 1 a) ≫
      fundBraidSum q v n k a ≫
      (fundObj K q n a ◁ ((λ_ (fundObj K q n k)).inv ≫
        ((fundObjZeroIso q n).inv ▷ fundObj K q n k))) := by
  subst ha
  have hq' := hq.sub_inv_ne_zero
  rw [conj_iso_comp3 _ (fundTensorThreeIso q n k (l + 1) 0)
      (fundTensorThreeIso q n (l + 1) k 0) _, repTensorRungF, fundTensorThreeIso_conj_one,
    fundTensorThreeIso_conj_zero, fundTensorThreeIso_conj_one, fundBraidSumHom_swap,
    fundBraidSumHom_swap, qExtRungF_one_right, fundBraidSum_zero_right hq v,
    fundBraid_zero_right]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% cancel_right_iso (fundBraidSum q v n k (l + 1)) (fundObjZeroIso q n)]
  rw [reassoc_of% conj_rightUnitor (fundBraidSum q v n k (l + 1))]

private theorem fundBraidSum_natural_qExtMerge_right_R {q : K}
    (hq : IsGenericQuantumParameter q) (v : Kˣ) (n k l : ℕ) {a : ℕ}
    (ha : l + 1 = a) :
    (fundTensorThreeIso q n k l 1).inv ≫
      (fundTensorAdj q n (fundBraidSumHom q v n) ⟨0, by omega⟩
          (natTriple k l 1) (natTriple l k 1) ≫
        fundTensorAdj q n (fundBraidSumHom q v n) ⟨1, by omega⟩
          (natTriple l k 1) (natTriple l 1 k) ≫
        repTensorRungF q n ⟨0, by omega⟩ 1 (natTriple l 1 k)
          (natTriple a 0 k)) ≫
      (fundTensorThreeIso q n a 0 k).hom =
    ((α_ (fundObj K q n k) (fundObj K q n l)
          (fundObj K q n 1)).inv ≫
      (fundBraidSum q v n k l ▷ fundObj K q n 1) ≫
      (α_ (fundObj K q n l) (fundObj K q n k)
          (fundObj K q n 1)).hom ≫
      (fundObj K q n l ◁ fundBraidSum q v n k 1) ≫
      (α_ (fundObj K q n l) (fundObj K q n 1)
          (fundObj K q n k)).inv ≫
      (qExtMerge q n l 1 a ▷ fundObj K q n k)) ≫
      (fundObj K q n a ◁ ((λ_ (fundObj K q n k)).inv ≫
        ((fundObjZeroIso q n).inv ▷ fundObj K q n k))) := by
  subst ha
  have hq' := hq.sub_inv_ne_zero
  rw [conj_iso_comp3 _ (fundTensorThreeIso q n l k 1) (fundTensorThreeIso q n l 1 k) _,
    repTensorRungF, fundTensorThreeIso_conj_zero, fundTensorThreeIso_conj_one,
    fundTensorThreeIso_conj_zero, fundBraidSumHom_swap, fundBraidSumHom_swap,
    qExtRungF_one_right]
  simp only [comp_whiskerRight, Category.assoc]
  have htri : ((ρ_ (fundObj K q n (l + 1))).inv ▷ fundObj K q n k) ≫
      ((fundObj K q n (l + 1) ◁ (fundObjZeroIso q n).inv) ▷ fundObj K q n k) ≫
      (α_ (fundObj K q n (l + 1)) (fundObj K q n 0) (fundObj K q n k)).hom =
      fundObj K q n (l + 1) ◁ ((λ_ (fundObj K q n k)).inv ≫
        ((fundObjZeroIso q n).inv ▷ fundObj K q n k)) := by
    rw [associator_naturality_middle, MonoidalCategory.whiskerLeft_comp,
      ← Category.assoc, triangle_assoc_comp_right_inv]
  rw [htri]

/-- Three-strand intertwining of `fundBraidSum` with the multiplication on the right, obtained by
applying `phiTruncFunctor hq 3 n` to `divE_comp_braidGenT_comp_braidGenT` with
`i = 1, j = 0` on weight `(k, l, 1)`. -/
private theorem fundBraidSum_natural_qExtMerge_right {q : K}
    (hq : IsGenericQuantumParameter q) (v : Kˣ) (n k l : ℕ) {a : ℕ}
    (ha : l + 1 = a) :
    (fundObj K q n k ◁ qExtMerge q n l 1 a) ≫
        fundBraidSum q v n k a =
      (α_ (fundObj K q n k) (fundObj K q n l)
          (fundObj K q n 1)).inv ≫
        (fundBraidSum q v n k l ▷ fundObj K q n 1) ≫
        (α_ (fundObj K q n l) (fundObj K q n k)
          (fundObj K q n 1)).hom ≫
        (fundObj K q n l ◁ fundBraidSum q v n k 1) ≫
        (α_ (fundObj K q n l) (fundObj K q n 1)
          (fundObj K q n k)).inv ≫
        (qExtMerge q n l 1 a ▷ fundObj K q n k) := by
  subst ha
  have hq' := hq.sub_inv_ne_zero
  have h1 := repTensorRungF_comp_braidSum_comp_braidSum hq v (n := n)
    (i := (⟨1, by omega⟩ : Fin (3 - 1))) (j := ⟨0, by omega⟩) (Or.inr rfl)
    (k := intTriple k l 1) (a := intTriple k (l + 1) 0) (b := intTriple (l + 1) k 0)
    (c := intTriple l k 1) (d := intTriple l 1 k) (intTriple (l + 1) 0 k)
    (by funext j; fin_cases j <;> simp [simpleRoot])
    (by funext j; fin_cases j <;> simp [swapWeight])
    (by funext j; fin_cases j <;> simp [swapWeight])
    (by funext j; fin_cases j <;> simp [swapWeight])
  have h3 := (fundBraidSum_natural_qExtMerge_right_L hq v n k l rfl).symm.trans
    ((congrArg (fun g ↦ (fundTensorThreeIso q n k l 1).inv ≫ g ≫
      (fundTensorThreeIso q n (l + 1) 0 k).hom) h1).trans
      (fundBraidSum_natural_qExtMerge_right_R hq v n k l rfl))
  let e : fundObj K q n (l + 1) ⊗ fundObj K q n k ≅
      fundObj K q n (l + 1) ⊗ (fundObj K q n 0 ⊗ fundObj K q n k) :=
    Iso.refl _ ⊗ᵢ ((λ_ _).symm ≪≫ ((fundObjZeroIso q n).symm ⊗ᵢ Iso.refl _))
  have he_hom : e.hom = fundObj K q n (l + 1) ◁
      ((λ_ (fundObj K q n k)).inv ≫ ((fundObjZeroIso q n).inv ▷ fundObj K q n k)) := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom,
      tensorHom_id]
  rw [← he_hom] at h3
  exact (cancel_mono e.hom).mp ((Category.assoc _ _ _).trans h3)

private theorem fundBraidSum_natural_qExtMerge_left_L {q : K}
    (hq : IsGenericQuantumParameter q) (v : Kˣ) (n k l : ℕ) {a : ℕ}
    (ha : k + 1 = a) :
    (α_ (fundObj K q n k) (fundObj K q n 1)
        (fundObj K q n l)).hom ≫
      (fundTensorThreeIso q n k 1 l).inv ≫
      (repTensorRungF q n ⟨0, by omega⟩ 1 (natTriple k 1 l)
          (natTriple a 0 l) ≫
        fundTensorAdj q n (fundBraidSumHom q v n) ⟨1, by omega⟩
          (natTriple a 0 l) (natTriple a l 0) ≫
        fundTensorAdj q n (fundBraidSumHom q v n) ⟨0, by omega⟩
          (natTriple a l 0) (natTriple l a 0)) ≫
      (fundTensorThreeIso q n l a 0).hom =
    (qExtMerge q n k 1 a ▷ fundObj K q n l) ≫
      fundBraidSum q v n a l ≫
      (ρ_ (fundObj K q n l ⊗ fundObj K q n a)).inv ≫
      (α_ (fundObj K q n l) (fundObj K q n a) (𝟙_ _)).hom ≫
      (fundObj K q n l ◁ (fundObj K q n a ◁
        (fundObjZeroIso q n).inv)) := by
  subst ha
  have hq' := hq.sub_inv_ne_zero
  rw [conj_iso_comp3 _ (fundTensorThreeIso q n (k + 1) 0 l)
      (fundTensorThreeIso q n (k + 1) l 0) _, repTensorRungF, fundTensorThreeIso_conj_zero,
    fundTensorThreeIso_conj_one, fundTensorThreeIso_conj_zero, fundBraidSumHom_swap,
    fundBraidSumHom_swap, qExtRungF_one_right, fundBraidSum_zero_left hq v,
    fundBraid_zero_left]
  simp only [Iso.hom_inv_id_assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  have hmid_cancel :
      ((fundObj K q n (k + 1) ◁ (fundObjZeroIso q n).inv) ▷ fundObj K q n l) ≫
        (α_ (fundObj K q n (k + 1)) (fundObj K q n 0) (fundObj K q n l)).hom ≫
        (fundObj K q n (k + 1) ◁ ((fundObjZeroIso q n).hom ▷ fundObj K q n l)) =
      (α_ (fundObj K q n (k + 1)) (𝟙_ _) (fundObj K q n l)).hom := by
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [reassoc_of% hmid_cancel]
  have htri : ((ρ_ (fundObj K q n (k + 1))).inv ▷ fundObj K q n l) ≫
      (α_ (fundObj K q n (k + 1)) (𝟙_ _) (fundObj K q n l)).hom ≫
      (fundObj K q n (k + 1) ◁ (λ_ (fundObj K q n l)).hom) =
      𝟙 (fundObj K q n (k + 1) ⊗ fundObj K q n l) := by
    rw [triangle_assoc_comp_right_inv_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  rw [reassoc_of% htri]
  rw [push_right_iso (fundBraidSum q v n (k + 1) l) (fundObjZeroIso q n).inv]
  simp only [Category.assoc]
  rw [reassoc_of% push_rightUnitor (fundBraidSum q v n (k + 1) l)]
  congr 2
  rw [rightUnitor_tensor_inv, Category.assoc, Iso.inv_hom_id_assoc]

private theorem fundBraidSum_natural_qExtMerge_left_R {q : K}
    (hq : IsGenericQuantumParameter q) (v : Kˣ) (n k l : ℕ) {a : ℕ}
    (ha : k + 1 = a) :
    (α_ (fundObj K q n k) (fundObj K q n 1)
        (fundObj K q n l)).hom ≫
      (fundTensorThreeIso q n k 1 l).inv ≫
      (fundTensorAdj q n (fundBraidSumHom q v n) ⟨1, by omega⟩
          (natTriple k 1 l) (natTriple k l 1) ≫
        fundTensorAdj q n (fundBraidSumHom q v n) ⟨0, by omega⟩
          (natTriple k l 1) (natTriple l k 1) ≫
        repTensorRungF q n ⟨1, by omega⟩ 1 (natTriple l k 1)
          (natTriple l a 0)) ≫
      (fundTensorThreeIso q n l a 0).hom =
    ((α_ (fundObj K q n k) (fundObj K q n 1)
          (fundObj K q n l)).hom ≫
      (fundObj K q n k ◁ fundBraidSum q v n 1 l) ≫
      (α_ (fundObj K q n k) (fundObj K q n l)
          (fundObj K q n 1)).inv ≫
      (fundBraidSum q v n k l ▷ fundObj K q n 1) ≫
      (α_ (fundObj K q n l) (fundObj K q n k)
          (fundObj K q n 1)).hom ≫
      (fundObj K q n l ◁ qExtMerge q n k 1 a)) ≫
      (ρ_ (fundObj K q n l ⊗ fundObj K q n a)).inv ≫
      (α_ (fundObj K q n l) (fundObj K q n a) (𝟙_ _)).hom ≫
      (fundObj K q n l ◁ (fundObj K q n a ◁
        (fundObjZeroIso q n).inv)) := by
  subst ha
  have hq' := hq.sub_inv_ne_zero
  rw [conj_iso_comp3 _ (fundTensorThreeIso q n k l 1) (fundTensorThreeIso q n l k 1) _,
    repTensorRungF, fundTensorThreeIso_conj_one, fundTensorThreeIso_conj_zero,
    fundTensorThreeIso_conj_one, fundBraidSumHom_swap, fundBraidSumHom_swap,
    qExtRungF_one_right]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  congr 6
  rw [rightUnitor_tensor_inv, Category.assoc, Iso.inv_hom_id_assoc]

/-- Three-strand intertwining of `fundBraidSum` with the multiplication on the left, obtained by
applying `phiTruncFunctor hq 3 n` to `divE_comp_braidGenT_comp_braidGenT` with
`i = 0, j = 1` on weight `(k, 1, l)`. -/
private theorem fundBraidSum_natural_qExtMerge_left {q : K}
    (hq : IsGenericQuantumParameter q) (v : Kˣ) (n k l : ℕ) {a : ℕ}
    (ha : k + 1 = a) :
    (qExtMerge q n k 1 a ▷ fundObj K q n l) ≫
        fundBraidSum q v n a l =
      (α_ (fundObj K q n k) (fundObj K q n 1)
          (fundObj K q n l)).hom ≫
        (fundObj K q n k ◁ fundBraidSum q v n 1 l) ≫
        (α_ (fundObj K q n k) (fundObj K q n l)
          (fundObj K q n 1)).inv ≫
        (fundBraidSum q v n k l ▷ fundObj K q n 1) ≫
        (α_ (fundObj K q n l) (fundObj K q n k)
          (fundObj K q n 1)).hom ≫
        (fundObj K q n l ◁ qExtMerge q n k 1 a) := by
  subst ha
  have hq' := hq.sub_inv_ne_zero
  have h1 := repTensorRungF_comp_braidSum_comp_braidSum hq v (n := n)
    (i := (⟨0, by omega⟩ : Fin (3 - 1))) (j := ⟨1, by omega⟩) (Or.inl rfl)
    (k := intTriple k 1 l) (a := intTriple (k + 1) 0 l) (b := intTriple (k + 1) l 0)
    (c := intTriple k l 1) (d := intTriple l k 1) (intTriple l (k + 1) 0)
    (by funext j; fin_cases j <;> simp [simpleRoot])
    (by funext j; fin_cases j <;> simp [swapWeight])
    (by funext j; fin_cases j <;> simp [swapWeight])
    (by funext j; fin_cases j <;> simp [swapWeight])
  have h3 := (fundBraidSum_natural_qExtMerge_left_L hq v n k l rfl).symm.trans
    ((congrArg (fun g ↦ (α_ (fundObj K q n k) (fundObj K q n 1) (fundObj K q n l)).hom ≫
      (fundTensorThreeIso q n k 1 l).inv ≫ g ≫
      (fundTensorThreeIso q n l (k + 1) 0).hom) h1).trans
      (fundBraidSum_natural_qExtMerge_left_R hq v n k l rfl))
  let e : fundObj K q n l ⊗ fundObj K q n (k + 1) ≅
      fundObj K q n l ⊗ (fundObj K q n (k + 1) ⊗ fundObj K q n 0) :=
    (ρ_ _).symm ≪≫ α_ _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ (Iso.refl _ ⊗ᵢ (fundObjZeroIso q n).symm))
  have he_hom : e.hom = (ρ_ (fundObj K q n l ⊗ fundObj K q n (k + 1))).inv ≫
      (α_ (fundObj K q n l) (fundObj K q n (k + 1)) (𝟙_ _)).hom ≫
      (fundObj K q n l ◁ (fundObj K q n (k + 1) ◁ (fundObjZeroIso q n).inv)) := by
    simp [e, id_tensorHom]
  rw [← he_hom] at h3
  exact (cancel_mono e.hom).mp (by simpa only [Category.assoc] using h3)

/-- Multiplication by a single strand on the right is a split epimorphism, by the parallel bigon
relation; this is its cancellation property after whiskering on the left. -/
private theorem cancel_whiskerLeft_qExtMerge_one {q : K} (hq : IsGenericQuantumParameter q)
    {n l a : ℕ} (ha : l + 1 = a) {A B : FiniteHopfModuleCat K (UqSl K q n)}
    {f g : A ⊗ fundObj K q n a ⟶ B}
    (h : (A ◁ qExtMerge q n l 1 a) ≫ f =
      (A ◁ qExtMerge q n l 1 a) ≫ g) : f = g := by
  let hq' := hq.sub_inv_ne_zero
  have h2 := congrArg ((A ◁ qExtSplit q n a l 1) ≫ ·) h
  simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    qExtSplit_comp_qExtMerge hq' ha, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Category.id_comp] at h2
  have hqb : quantumBinomial q a 1 ≠ 0 := by
    rw [quantumBinomial_one_right hq']
    exact quantumInteger_ne_zero hq (by omega)
  have h3 := congrArg ((quantumBinomial q a 1)⁻¹ • ·) h2
  simpa only [smul_smul, inv_mul_cancel₀ hqb, one_smul] using h3

/-- Multiplication by a single strand on the right is a split epimorphism, by the parallel bigon
relation; this is its cancellation property after whiskering on the right. -/
private theorem cancel_whiskerRight_qExtMerge_one {q : K} (hq : IsGenericQuantumParameter q)
    {n k a : ℕ} (ha : k + 1 = a) {A B : FiniteHopfModuleCat K (UqSl K q n)}
    {f g : fundObj K q n a ⊗ A ⟶ B}
    (h : (qExtMerge q n k 1 a ▷ A) ≫ f =
      (qExtMerge q n k 1 a ▷ A) ≫ g) : f = g := by
  let hq' := hq.sub_inv_ne_zero
  have h2 := congrArg ((qExtSplit q n a k 1 ▷ A) ≫ ·) h
  simp only [← Category.assoc, ← comp_whiskerRight,
    qExtSplit_comp_qExtMerge hq' ha, MonoidalLinear.smul_whiskerRight,
    id_whiskerRight, Linear.smul_comp, Category.id_comp] at h2
  have hqb : quantumBinomial q a 1 ≠ 0 := by
    rw [quantumBinomial_one_right hq']
    exact quantumInteger_ne_zero hq (by omega)
  have h3 := congrArg ((quantumBinomial q a 1)⁻¹ • ·) h2
  simpa only [smul_smul, inv_mul_cancel₀ hqb, one_smul] using h3

/-- Key identity: the single-sum ladder operator `fundBraidSum` equals the Jimbo $R$-matrix
braiding `(fundBraid hq v n k l).hom` (`arXiv:1210.6437v4`, Corollary 6.2.3). -/
theorem fundBraidSum_eq_fundBraid {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n : ℕ) : ∀ k l : ℕ, fundBraidSum q v n k l = (fundBraid hq v n k l).hom := by
  have h1l : ∀ l : ℕ, fundBraidSum q v n 1 l = (fundBraid hq v n 1 l).hom := by
    intro l
    induction l with
    | zero => exact fundBraidSum_zero_right hq v n 1
    | succ l ih =>
      apply cancel_whiskerLeft_qExtMerge_one hq rfl
      have hnat := fundBraid_natural_qExtMerge_right hq v n 1 l 1 (l + 1)
      rw [fundBraidSum_natural_qExtMerge_right hq v n 1 l rfl, hnat, ih,
        fundBraidSum_one_one hq v n]
  intro k
  induction k with
  | zero => exact fundBraidSum_zero_left hq v n
  | succ k ih =>
    intro l
    apply cancel_whiskerRight_qExtMerge_one hq rfl
    have hnat := fundBraid_natural_qExtMerge_left hq v n k 1 (k + 1) l
    rw [fundBraidSum_natural_qExtMerge_left hq v n k l rfl, hnat, ih l, h1l l]

/-- **$\Phi_m^n$ on the braiding generators** (the comparison of braidings in the proof of
Theorem 6.2.1 `th:braiding` of `arXiv:1210.6437v4`): $\Phi_m^n$ sends
$T_i \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$ to the $R$-matrix braiding
`repTensorBraid` of the strands $i, i + 1$, for all weights $\underline{k}$ and
$\underline{l}$. -/
theorem phiTruncFunctor_map_braidGenT {q : K} (hq : IsGenericQuantumParameter q)
    (v : Kˣ) {m n : ℕ} (i : Fin (m - 1)) (k l : GlWeight m) :
    (phiTruncFunctor hq m n).map (braidGenT v i k l) =
      repTensorBraid hq v n i (weightLabel n k) (weightLabel n l) := by
  rw [phiTruncFunctor_map_braidGenT_eq_sum hq, repTensorBraid]
  refine fundTensorAdj_congr n i ?_
  rw [fundBraidSumHom, fundBraidHom, fundBraidSum_eq_fundBraid hq]

end DotSum

end Papers.arxiv_1210_6437
