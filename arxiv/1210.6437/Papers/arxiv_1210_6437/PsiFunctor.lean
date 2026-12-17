/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.LadderCategory
public import Papers.arxiv_1210_6437.SpiderLaddersSerre

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Functor $\Psi_m^n$ (Proposition 5.2.1 `prop:psi`)

Formalizes the first half of §5.2 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe
duality* (`arXiv:1210.6437v4`):

1. **`ladderToSpider`** and **`ladderToSpider_map_eq`**: the $K$-linear functor
   `LadderCat K m n ⥤ Spider K q n` sending $\underline{k}$ to `spiderUpTensor K q n k` and the
   single-rung ladders to the multi-strand rungs `spiderTensorRungF` and `spiderTensorRungE`,
   and the verification that it respects every relation of `LadderRel K q m n`.
2. **`psiFunctor`** (**Proposition 5.2.1 `prop:psi`**): composes `dotNBoundedToLadderQuot`
   (Proposition 5.1.2) with `ladderQuotToSpider` to obtain the $K$-linear functor
   $\Psi_m^n : \dot{U}^n(\mathfrak{gl}_m) \to \mathcal{S}p(\mathrm{SL}_n)$ on $n$-bounded
   weights, together with the left square of diagram (5.6) (`diag:main2`),
   `ladderToDotNBoundedCompPsiFunctorIso`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. Arithmetic Helpers for $n$-Bounded Weights -/

section WeightArith

theorem toNat_le_of_isNBounded {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k)
    (j : Fin m) : (k j).toNat ≤ n := by
  have ⟨h0, hn⟩ := hk j
  omega

theorem toNat_cast_of_isNBounded {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k)
    (j : Fin m) : ((k j).toNat : ℤ) = k j :=
  Int.toNat_of_nonneg (hk j).left

theorem simpleRoot_apply_eq {m : ℕ} (i : Fin (m - 1)) (j : Fin m) :
    simpleRoot i j =
      if j = ⟨i.val, by omega⟩ then (1 : ℤ)
      else if j = ⟨i.val + 1, by omega⟩ then -1
      else 0 := by
  simp only [simpleRoot]
  split_ifs with h1 h2 h3 <;> simp_all [Fin.ext_iff]

theorem add_nsmul_simpleRoot_apply {m : ℕ} (k : GlWeight m) (i : Fin (m - 1)) (r : ℕ)
    (j : Fin m) :
    (k + r • simpleRoot i) j =
      if j = ⟨i.val, by omega⟩ then k j + r
      else if j = ⟨i.val + 1, by omega⟩ then k j - r
      else k j := by
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, simpleRoot_apply_eq]
  split_ifs <;> ring

theorem sub_nsmul_simpleRoot_apply {m : ℕ} (k : GlWeight m) (i : Fin (m - 1)) (r : ℕ)
    (j : Fin m) :
    (k - r • simpleRoot i) j =
      if j = ⟨i.val, by omega⟩ then k j - r
      else if j = ⟨i.val + 1, by omega⟩ then k j + r
      else k j := by
  rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, simpleRoot_apply_eq]
  split_ifs <;> ring

theorem isNBounded_add_nsmul_iff {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k)
    (i : Fin (m - 1)) (r : ℕ) :
    IsNBounded n (k + r • simpleRoot i) ↔
      r ≤ (k ⟨i.val + 1, by omega⟩).toNat ∧ (k ⟨i.val, by omega⟩).toNat + r ≤ n := by
  constructor
  · intro h
    have h0 := h ⟨i.val, by omega⟩
    have h1 := h ⟨i.val + 1, by omega⟩
    rw [add_nsmul_simpleRoot_apply] at h0 h1
    simp only [↓reduceIte, show (⟨i.val + 1, by omega⟩ : Fin m) ≠ ⟨i.val, by omega⟩ by
      intro heq; simp only [Fin.mk.injEq] at heq; omega] at h0 h1
    have := hk ⟨i.val, by omega⟩; have := hk ⟨i.val + 1, by omega⟩
    omega
  · rintro ⟨hr1, hr2⟩ j
    rw [add_nsmul_simpleRoot_apply]
    have hj := hk j
    split_ifs with h1 h2
    · subst h1; omega
    · subst h2; omega
    · exact hj

theorem isNBounded_sub_nsmul_iff {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k)
    (i : Fin (m - 1)) (r : ℕ) :
    IsNBounded n (k - r • simpleRoot i) ↔
      r ≤ (k ⟨i.val, by omega⟩).toNat ∧ (k ⟨i.val + 1, by omega⟩).toNat + r ≤ n := by
  constructor
  · intro h
    have h0 := h ⟨i.val, by omega⟩
    have h1 := h ⟨i.val + 1, by omega⟩
    rw [sub_nsmul_simpleRoot_apply] at h0 h1
    simp only [↓reduceIte, show (⟨i.val + 1, by omega⟩ : Fin m) ≠ ⟨i.val, by omega⟩ by
      intro heq; simp only [Fin.mk.injEq] at heq; omega] at h0 h1
    have := hk ⟨i.val, by omega⟩; have := hk ⟨i.val + 1, by omega⟩
    omega
  · rintro ⟨hr1, hr2⟩ j
    rw [sub_nsmul_simpleRoot_apply]
    have hj := hk j
    split_ifs with h1 h2
    · subst h1; omega
    · subst h2; omega
    · exact hj

theorem weightPairing_eq_toNat_sub {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k)
    (i : Fin (m - 1)) :
    weightPairing k i =
      ((k ⟨i.val, by omega⟩).toNat : ℤ) - ((k ⟨i.val + 1, by omega⟩).toNat : ℤ) := by
  rw [weightPairing, toNat_cast_of_isNBounded hk, toNat_cast_of_isNBounded hk]

theorem dotNBounded_ofWeight_eq (K : Type u) [Field K] (q : K) {m n : ℕ}
    {k l : GlWeight m} (h : k = l) (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (DotUqGlNBounded.ofWeight k hk : DotUqGlNBounded K q m n) =
      DotUqGlNBounded.ofWeight l hl := by
  subst h; rfl

theorem eqToIso_hom_comp_hom {C : Type*} [Category* C] {X Y Z : C}
    (h1 : X = Y) (h2 : Y = Z) :
    (eqToIso h1).hom ≫ (eqToIso h2).hom = (eqToIso (h1.trans h2)).hom := by
  subst h1 h2; simp

end WeightArith

/-! ### 2. The functor `ladderToSpider` and the ladder relations -/

section PsiFunctor

variable {K : Type u}

namespace LadderCat

variable {m n : ℕ}

/-- The labels of an object of `LadderCat K m n`, as natural numbers. -/
abbrev labels (X : LadderCat K m n) : Fin m → ℕ := fun j ↦ (X.weight j).toNat

theorem labels_le (X : LadderCat K m n) (j : Fin m) : X.labels j ≤ n :=
  toNat_le_of_isNBounded X.isNBounded j

theorem labels_eq_natWeightAddR {X Y : LadderCat K m n} {i : Fin (m - 1)} {r : ℕ}
    (h : Y.weight = X.weight + r • simpleRoot i) : Y.labels = natWeightAddR X.labels i r :=
  (congrArg (fun (w : GlWeight m) j ↦ (w j).toNat) h).trans
    (toNat_add_nsmul_simpleRoot X.isNBounded (isNBounded_of_eq h.symm Y.isNBounded))

theorem labels_eq_natWeightSubR {X Y : LadderCat K m n} {i : Fin (m - 1)} {r : ℕ}
    (h : Y.weight = X.weight - r • simpleRoot i) : Y.labels = natWeightSubR X.labels i r :=
  (congrArg (fun (w : GlWeight m) j ↦ (w j).toNat) h).trans
    (toNat_sub_nsmul_simpleRoot X.isNBounded (isNBounded_of_eq h.symm Y.isNBounded))

theorem weight_eq_add_of_labels {X Y : LadderCat K m n} {i : Fin (m - 1)} {r : ℕ}
    (h : Y.labels = natWeightAddR X.labels i r) (hr : r ≤ X.labels ⟨i.val + 1, by omega⟩) :
    Y.weight = X.weight + r • simpleRoot i := by
  have hi : i.val + 1 < m := by omega
  ext j
  have hj := congrFun h j
  have hY := (Y.isNBounded j).left
  have hX := (X.isNBounded j).left
  rw [natWeightAddR_apply] at hj
  rw [add_nsmul_simpleRoot_apply]
  dsimp only [labels] at hj hr
  by_cases h1 : j = ⟨i.val + 1, hi⟩
  · subst h1
    simp only [Fin.ext_iff] at hj ⊢
    split_ifs at hj ⊢ <;> omega
  · by_cases h2 : j = ⟨i.val, Nat.lt_of_succ_lt hi⟩
    · subst h2
      simp only [Fin.ext_iff] at hj ⊢
      split_ifs at hj ⊢ <;> omega
    · simp only [h1, h2, ↓reduceIte] at hj ⊢
      omega

theorem weight_eq_sub_of_labels {X Y : LadderCat K m n} {i : Fin (m - 1)} {r : ℕ}
    (h : Y.labels = natWeightSubR X.labels i r) (hr : r ≤ X.labels ⟨i.val, by omega⟩) :
    Y.weight = X.weight - r • simpleRoot i := by
  have hi : i.val + 1 < m := by omega
  ext j
  have hj := congrFun h j
  have hY := (Y.isNBounded j).left
  have hX := (X.isNBounded j).left
  rw [natWeightSubR_apply] at hj
  rw [sub_nsmul_simpleRoot_apply]
  dsimp only [labels] at hj hr
  by_cases h1 : j = ⟨i.val + 1, hi⟩
  · subst h1
    simp only [Fin.ext_iff] at hj ⊢
    split_ifs at hj ⊢ <;> omega
  · by_cases h2 : j = ⟨i.val, Nat.lt_of_succ_lt hi⟩
    · subst h2
      simp only [Fin.ext_iff] at hj ⊢
      split_ifs at hj ⊢ <;> omega
    · simp only [h1, h2, ↓reduceIte] at hj ⊢
      omega

variable [Field K] {q : K}

/-- The rung $F_i^{(r)}$ between the labels of two objects vanishes unless their labels differ by
$r\alpha_i$. -/
theorem spiderTensorRungF_labels_eq_zero {X Y : LadderCat K m n} (i : Fin (m - 1)) (r : ℕ)
    (h : Y.weight ≠ X.weight + r • simpleRoot i) :
    spiderTensorRungF K q n i r X.labels Y.labels = 0 :=
  spiderTensorRungF_eq_zero i r fun hc ↦ h (weight_eq_add_of_labels hc.left hc.right.left)

/-- The rung $E_i^{(r)}$ between the labels of two objects vanishes unless their labels differ by
$-r\alpha_i$. -/
theorem spiderTensorRungE_labels_eq_zero {X Y : LadderCat K m n} (i : Fin (m - 1)) (r : ℕ)
    (h : Y.weight ≠ X.weight - r • simpleRoot i) :
    spiderTensorRungE K q n i r X.labels Y.labels = 0 :=
  spiderTensorRungE_eq_zero i r fun hc ↦ h (weight_eq_sub_of_labels hc.left hc.right.left)

/-- A composite through an object at $\underline{k} + r\alpha_i$ whose first factor is the rung
$F_i^{(r)}$ is the composite through the tuple of natural numbers `natWeightAddR X.labels i r`.
Both vanish when $\underline{k} + r\alpha_i$ is not $n$-bounded. -/
theorem spiderTensorRungF_comp_of_isAt {X A : LadderCat K m n} (i : Fin (m - 1)) (r : ℕ)
    (hA : A.IsAt (X.weight + r • simpleRoot i)) {Z : Spider K q n}
    (g : ∀ l : Fin m → ℕ, spiderUpTensor K q n l ⟶ Z) :
    spiderTensorRungF K q n i r X.labels A.labels ≫ g A.labels =
      spiderTensorRungF K q n i r X.labels (natWeightAddR X.labels i r) ≫
        g (natWeightAddR X.labels i r) := by
  by_cases h : A.weight = X.weight + r • simpleRoot i
  · rw [labels_eq_natWeightAddR h]
  · rw [spiderTensorRungF_labels_eq_zero i r h, Limits.zero_comp,
      spiderTensorRungF_eq_zero i r fun hc ↦ hA.not_isNBounded h
        ((isNBounded_add_nsmul_iff X.isNBounded i r).mpr ⟨hc.right.left, hc.right.right.left⟩),
      Limits.zero_comp]

/-- A composite through an object at $\underline{k} - r\alpha_i$ whose first factor is the rung
$E_i^{(r)}$ is the composite through the tuple of natural numbers `natWeightSubR X.labels i r`.
Both vanish when $\underline{k} - r\alpha_i$ is not $n$-bounded. -/
theorem spiderTensorRungE_comp_of_isAt {X A : LadderCat K m n} (i : Fin (m - 1)) (r : ℕ)
    (hA : A.IsAt (X.weight - r • simpleRoot i)) {Z : Spider K q n}
    (g : ∀ l : Fin m → ℕ, spiderUpTensor K q n l ⟶ Z) :
    spiderTensorRungE K q n i r X.labels A.labels ≫ g A.labels =
      spiderTensorRungE K q n i r X.labels (natWeightSubR X.labels i r) ≫
        g (natWeightSubR X.labels i r) := by
  by_cases h : A.weight = X.weight - r • simpleRoot i
  · rw [labels_eq_natWeightSubR h]
  · rw [spiderTensorRungE_labels_eq_zero i r h, Limits.zero_comp,
      spiderTensorRungE_eq_zero i r fun hc ↦ hA.not_isNBounded h
        ((isNBounded_sub_nsmul_iff X.isNBounded i r).mpr ⟨hc.right.left, hc.right.right.right⟩),
      Limits.zero_comp]

end LadderCat

variable [Field K] {q : K}

/-- The images in the spider of the generators of `LadderCat K m n` (`arXiv:1210.6437v4`, §5.2):
the object with labels $\underline{k}$ goes to $k_1^+ \otimes \cdots \otimes k_m^+$, and the
single-rung ladders `ladderF i r X Y` and `ladderE i r X Y` go to the multi-strand rungs
`spiderTensorRungF` and `spiderTensorRungE` between the labels of `X` and `Y`. -/
@[expose, simps]
def ladderToSpiderData (K : Type u) [Field K] (q : K) (m n : ℕ) :
    LadderGeneratorData K m n (Spider K q n) where
  obj X := spiderUpTensor K q n X.labels
  mapF i r X Y := spiderTensorRungF K q n i r X.labels Y.labels
  mapE i r X Y := spiderTensorRungE K q n i r X.labels Y.labels

/-- The $K$-linear functor `LadderCat K m n ⥤ Spider K q n` sending single-rung ladders to
multi-strand rungs. -/
@[expose]
def ladderToSpider (K : Type u) [Field K] (q : K) (m n : ℕ) :
    LadderCat K m n ⥤ Spider K q n :=
  (ladderToSpiderData K q m n).functor

instance ladderToSpider_additive (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderToSpider K q m n).Additive :=
  LadderGeneratorData.functor_additive _

instance ladderToSpider_linear (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderToSpider K q m n).Linear K :=
  LadderGeneratorData.functor_linear _

section Relations

variable {m n : ℕ}

open LadderCat

theorem ladderToSpider_map_ladderF (i : Fin (m - 1)) (r : ℕ) (X Y : LadderCat K m n) :
    (ladderToSpider K q m n).map (ladderF i r X Y) =
      spiderTensorRungF K q n i r X.labels Y.labels :=
  LadderGeneratorData.functor_map_ladderF_of_eq_zero _ i r X Y
    (spiderTensorRungF_labels_eq_zero i r)

theorem ladderToSpider_map_ladderE (i : Fin (m - 1)) (r : ℕ) (X Y : LadderCat K m n) :
    (ladderToSpider K q m n).map (ladderE i r X Y) =
      spiderTensorRungE K q n i r X.labels Y.labels :=
  LadderGeneratorData.functor_map_ladderE_of_eq_zero _ i r X Y
    (spiderTensorRungE_labels_eq_zero i r)

private theorem map_comp_eq {X A Y : LadderCat K m n} {f : X ⟶ A} {g : A ⟶ Y}
    {f' : spiderUpTensor K q n X.labels ⟶ spiderUpTensor K q n A.labels}
    {g' : spiderUpTensor K q n A.labels ⟶ spiderUpTensor K q n Y.labels}
    (hf : (ladderToSpider K q m n).map f = f') (hg : (ladderToSpider K q m n).map g = g') :
    (ladderToSpider K q m n).map (f ≫ g) = f' ≫ g' := by
  subst hf hg
  exact Functor.map_comp _ _ _

private theorem map_smul_eq {X Y : LadderCat K m n} (c : K) {f : X ⟶ Y}
    {f' : spiderUpTensor K q n X.labels ⟶ spiderUpTensor K q n Y.labels}
    (hf : (ladderToSpider K q m n).map f = f') :
    (ladderToSpider K q m n).map (c • f) = c • f' := by
  subst hf
  exact Functor.map_smul _ _ _

private theorem map_add_eq {X Y : LadderCat K m n} {f g : X ⟶ Y}
    {f' g' : spiderUpTensor K q n X.labels ⟶ spiderUpTensor K q n Y.labels}
    (hf : (ladderToSpider K q m n).map f = f') (hg : (ladderToSpider K q m n).map g = g') :
    (ladderToSpider K q m n).map (f + g) = f' + g' := by
  subst hf hg
  exact Functor.map_add _

private theorem map_sum_eq {X Y : LadderCat K m n} (S : Finset ℕ) {f : ℕ → (X ⟶ Y)}
    {f' : ℕ → (spiderUpTensor K q n X.labels ⟶ spiderUpTensor K q n Y.labels)}
    (hf : ∀ t, (ladderToSpider K q m n).map (f t) = f' t) :
    (ladderToSpider K q m n).map (∑ t ∈ S, f t) = ∑ t ∈ S, f' t := by
  obtain rfl : f' = fun t ↦ (ladderToSpider K q m n).map (f t) := funext fun t ↦ (hf t).symm
  exact Functor.map_sum _ _ _

omit [Field K] in
/-- The labels of the top of a ladder with a rung $s$ to the right followed by a rung $r$ to the
left between the uprights $i$ and $i + 1$. -/
private theorem switch_labels {X Y : LadderCat K m n} (i : Fin (m - 1)) (r s : ℕ)
    (hY : Y.weight = X.weight - s • simpleRoot i + r • simpleRoot i) :
    Y.labels ⟨i.val, by omega⟩ + s = X.labels ⟨i.val, by omega⟩ + r ∧
      Y.labels ⟨i.val + 1, by omega⟩ + r = X.labels ⟨i.val + 1, by omega⟩ + s ∧
      ∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → Y.labels j = X.labels j := by
  have e : ∀ j, Y.weight j = (X.weight - s • simpleRoot i + r • simpleRoot i) j :=
    fun j ↦ congrFun hY j
  simp only [add_nsmul_simpleRoot_apply, sub_nsmul_simpleRoot_apply, Fin.ext_iff] at e
  have hX := fun j ↦ (X.isNBounded j).left
  have hY' := fun j ↦ (Y.isNBounded j).left
  dsimp only [labels]
  refine ⟨?_, ?_, fun j h1 h2 ↦ ?_⟩
  · have h := e ⟨i.val, by omega⟩
    have := hX ⟨i.val, by omega⟩
    have := hY' ⟨i.val, by omega⟩
    dsimp only at h
    split_ifs at h <;> omega
  · have h := e ⟨i.val + 1, by omega⟩
    have := hX ⟨i.val + 1, by omega⟩
    have := hY' ⟨i.val + 1, by omega⟩
    dsimp only at h
    split_ifs at h <;> omega
  · have h := e j
    have := hX j
    have := hY' j
    split_ifs at h <;> omega

private theorem isNBounded_add_of_add_far {i j : Fin (m - 1)}
    (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) (r s : ℕ) {k : GlWeight m}
    (hk : IsNBounded n k) (hl : IsNBounded n (k + s • simpleRoot j + r • simpleRoot i)) :
    IsNBounded n (k + s • simpleRoot j) := by
  rw [isNBounded_add_nsmul_iff hk j s]
  have h0 := hl ⟨j.val, by omega⟩
  have h1 := hl ⟨j.val + 1, by omega⟩
  simp only [add_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1
  have := toNat_cast_of_isNBounded hk ⟨j.val, by omega⟩
  have := toNat_cast_of_isNBounded hk ⟨j.val + 1, by omega⟩
  split_ifs at h0 h1 <;> omega

private theorem isNBounded_sub_of_sub_far {i j : Fin (m - 1)}
    (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) (r s : ℕ) {k : GlWeight m}
    (hk : IsNBounded n k) (hl : IsNBounded n (k - s • simpleRoot j - r • simpleRoot i)) :
    IsNBounded n (k - s • simpleRoot j) := by
  rw [isNBounded_sub_nsmul_iff hk j s]
  have h0 := hl ⟨j.val, by omega⟩
  have h1 := hl ⟨j.val + 1, by omega⟩
  simp only [sub_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1
  have := toNat_cast_of_isNBounded hk ⟨j.val, by omega⟩
  have := toNat_cast_of_isNBounded hk ⟨j.val + 1, by omega⟩
  split_ifs at h0 h1 <;> omega

private theorem comm_EF_bounds {m n : ℕ} {i j : Fin (m - 1)} (hne : i ≠ j)
    (r s : ℕ) (k : GlWeight m) (hk : IsNBounded n k)
    (hl : IsNBounded n (k - s • simpleRoot j + r • simpleRoot i)) :
    s ≤ (k ⟨j.val, by omega⟩).toNat ∧ (k ⟨j.val + 1, by omega⟩).toNat + s ≤ n ∧
      r ≤ (k ⟨i.val + 1, by omega⟩).toNat ∧ (k ⟨i.val, by omega⟩).toNat + r ≤ n ∧
      (i.val + 1 = j.val → r + s ≤ (k ⟨i.val + 1, by omega⟩).toNat) ∧
      (j.val + 1 = i.val → (k ⟨j.val + 1, by omega⟩).toNat + r + s ≤ n) := by
  have hne_val : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
  have hi0 := hl ⟨i.val, by omega⟩
  have hi1 := hl ⟨i.val + 1, by omega⟩
  have hj0 := hl ⟨j.val, by omega⟩
  have hj1 := hl ⟨j.val + 1, by omega⟩
  rw [add_nsmul_simpleRoot_apply, sub_nsmul_simpleRoot_apply] at hi0 hi1 hj0 hj1
  have hki0 := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
  have hki1 := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
  have hkj0 := toNat_cast_of_isNBounded hk ⟨j.val, by omega⟩
  have hkj1 := toNat_cast_of_isNBounded hk ⟨j.val + 1, by omega⟩
  have e_ii1 : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  have e_jj1 : (⟨j.val, by omega⟩ : Fin m) ≠ ⟨j.val + 1, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  have e_ij : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨j.val, by omega⟩ := by
    intro h; apply hne_val; simpa [Fin.ext_iff] using h
  by_cases c1 : i.val + 1 = j.val
  · have hkv : k ⟨i.val + 1, by omega⟩ = k ⟨j.val, by omega⟩ := congrArg k (Fin.ext c1)
    have e1 : (⟨i.val + 1, by omega⟩ : Fin m) = ⟨j.val, by omega⟩ := Fin.ext c1
    have e2 : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨j.val + 1, by omega⟩ := by
      intro h; simp only [Fin.mk.injEq] at h; omega
    have e3 : (⟨j.val + 1, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := by
      intro h; simp only [Fin.mk.injEq] at h; omega
    simp only [e1, e2, e2.symm, e_jj1.symm, e_ij, e_ij.symm, ↓reduceIte] at hi0 hi1 hj0 hj1
    exact ⟨by omega, by omega, by omega, by omega, fun _ ↦ by omega, fun h ↦ by omega⟩
  · by_cases c2 : j.val + 1 = i.val
    · have hkv : k ⟨j.val + 1, by omega⟩ = k ⟨i.val, by omega⟩ := congrArg k (Fin.ext c2)
      have e1 : (⟨j.val + 1, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ := Fin.ext c2
      have e2 : (⟨j.val, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := by
        intro h; simp only [Fin.mk.injEq] at h; omega
      simp only [e1, e2, e2.symm, e_ii1.symm, e_ij, e_ij.symm, ↓reduceIte] at hi0 hi1 hj0 hj1
      exact ⟨by omega, by omega, by omega, by omega, fun h ↦ by omega, fun _ ↦ by omega⟩
    · have e1 : (⟨i.val + 1, by omega⟩ : Fin m) ≠ ⟨j.val, by omega⟩ := by
        intro h; apply c1; simpa [Fin.ext_iff] using h
      have e2 : (⟨j.val + 1, by omega⟩ : Fin m) ≠ ⟨i.val, by omega⟩ := by
        intro h; apply c2; simpa [Fin.ext_iff] using h
      have e3 : (⟨i.val + 1, by omega⟩ : Fin m) ≠ ⟨j.val + 1, by omega⟩ := by
        intro h; apply hne_val; simp only [Fin.mk.injEq] at h; omega
      simp only [e1, e1.symm, e2, e2.symm, e3, e3.symm, e_ii1.symm, e_jj1.symm,
        e_ij, e_ij.symm, ↓reduceIte] at hi0 hi1 hj0 hj1
      exact ⟨by omega, by omega, by omega, by omega, fun h ↦ absurd h c1, fun h ↦ absurd h c2⟩

/-- The intermediate weights of the left-hand side of the Serre relation for rungs to the left
are $n$-bounded. -/
private theorem serre_F_bounds {m n : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) (hk : IsNBounded n k)
    (hl : IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j + 1 • simpleRoot i)) :
    IsNBounded n (k + 1 • simpleRoot i) ∧ IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j) ∧
      1 ≤ (k ⟨i.val + 1, by omega⟩).toNat := by
  let kn : Fin m → ℕ := fun x ↦ (k x).toNat
  have hkn : ∀ x, kn x ≤ n := toNat_le_of_isNBounded hk
  have hbd : i.val + 1 = j.val →
      kn ⟨i.val, by omega⟩ + 2 ≤ n ∧ 1 ≤ kn ⟨i.val + 1, by omega⟩ ∧
        1 ≤ kn ⟨j.val + 1, by omega⟩ := by
    intro heq
    have h0 := hl ⟨i.val, by omega⟩
    have h1 := hl ⟨i.val + 1, by omega⟩
    have h2 := hl ⟨j.val + 1, by omega⟩
    simp only [add_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1 h2
    have hk0 := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
    have hk1 := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
    have hk2 := toNat_cast_of_isNBounded hk ⟨j.val + 1, by omega⟩
    dsimp only [kn]; split_ifs at h0 h1 h2 <;> omega
  have hbd' : j.val + 1 = i.val →
      kn ⟨j.val, by omega⟩ + 1 ≤ n ∧ kn ⟨i.val, by omega⟩ + 1 ≤ n ∧
        2 ≤ kn ⟨i.val + 1, by omega⟩ := by
    intro heq
    have h0 := hl ⟨j.val, by omega⟩
    have h1 := hl ⟨i.val, by omega⟩
    have h2 := hl ⟨i.val + 1, by omega⟩
    simp only [add_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1 h2
    have hk0 := toNat_cast_of_isNBounded hk ⟨j.val, by omega⟩
    have hk1 := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
    have hk2 := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
    dsimp only [kn]; split_ifs at h0 h1 h2 <;> omega
  have hm1 : IsNBounded n (k + 1 • simpleRoot i) := by
    rw [isNBounded_add_nsmul_iff hk i 1]
    rcases hadj with heq | heq
    · have := hbd heq; dsimp only [kn] at this; omega
    · have := hbd' heq; dsimp only [kn] at this; omega
  have hm2 : IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j) := by
    rw [isNBounded_add_nsmul_iff hm1 j 1]
    have h1 := toNat_add_nsmul_simpleRoot hk hm1
    have h1_apply : ∀ x, ((k + 1 • simpleRoot i) x).toNat = natWeightAddR kn i 1 x :=
      fun x ↦ congrFun h1 x
    rw [h1_apply, h1_apply, natWeightAddR_apply, natWeightAddR_apply]
    rcases hadj with heq | heq
    · have := hbd heq
      have := hkn ⟨i.val + 1, by omega⟩
      have heqk : kn ⟨i.val + 1, by omega⟩ = kn ⟨j.val, by omega⟩ := congrArg kn (Fin.ext heq)
      simp only [Fin.ext_iff]; split_ifs <;> omega
    · have := hbd' heq
      have := hkn ⟨j.val + 1, by omega⟩
      have heqk : kn ⟨j.val + 1, by omega⟩ = kn ⟨i.val, by omega⟩ := congrArg kn (Fin.ext heq)
      simp only [Fin.ext_iff]; split_ifs <;> omega
  refine ⟨hm1, hm2, ?_⟩
  rcases hadj with heq | heq
  · have := hbd heq; dsimp only [kn] at this; omega
  · have := hbd' heq; dsimp only [kn] at this; omega

/-- The intermediate weights of the left-hand side of the Serre relation for rungs to the right
are $n$-bounded. -/
private theorem serre_E_bounds {m n : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) (hk : IsNBounded n k)
    (hl : IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j - 1 • simpleRoot i)) :
    IsNBounded n (k - 1 • simpleRoot i) ∧ IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j) ∧
      1 ≤ (k ⟨i.val, by omega⟩).toNat := by
  let kn : Fin m → ℕ := fun x ↦ (k x).toNat
  have hkn : ∀ x, kn x ≤ n := toNat_le_of_isNBounded hk
  have hbd : i.val + 1 = j.val →
      2 ≤ kn ⟨i.val, by omega⟩ ∧ kn ⟨i.val + 1, by omega⟩ + 1 ≤ n ∧
        kn ⟨j.val + 1, by omega⟩ + 1 ≤ n := by
    intro heq
    have h0 := hl ⟨i.val, by omega⟩
    have h1 := hl ⟨i.val + 1, by omega⟩
    have h2 := hl ⟨j.val + 1, by omega⟩
    simp only [sub_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1 h2
    have hk0 := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
    have hk1 := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
    have hk2 := toNat_cast_of_isNBounded hk ⟨j.val + 1, by omega⟩
    dsimp only [kn]; split_ifs at h0 h1 h2 <;> omega
  have hbd' : j.val + 1 = i.val →
      1 ≤ kn ⟨j.val, by omega⟩ ∧ 1 ≤ kn ⟨i.val, by omega⟩ ∧ kn ⟨i.val + 1, by omega⟩ + 2 ≤ n := by
    intro heq
    have h0 := hl ⟨j.val, by omega⟩
    have h1 := hl ⟨i.val, by omega⟩
    have h2 := hl ⟨i.val + 1, by omega⟩
    simp only [sub_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1 h2
    have hk0 := toNat_cast_of_isNBounded hk ⟨j.val, by omega⟩
    have hk1 := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
    have hk2 := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
    dsimp only [kn]; split_ifs at h0 h1 h2 <;> omega
  have hm1 : IsNBounded n (k - 1 • simpleRoot i) := by
    rw [isNBounded_sub_nsmul_iff hk i 1]
    rcases hadj with heq | heq
    · have := hbd heq; dsimp only [kn] at this; omega
    · have := hbd' heq; dsimp only [kn] at this; omega
  have hm2 : IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j) := by
    rw [isNBounded_sub_nsmul_iff hm1 j 1]
    have h1 := toNat_sub_nsmul_simpleRoot hk hm1
    have h1_apply : ∀ x, ((k - 1 • simpleRoot i) x).toNat = natWeightSubR kn i 1 x :=
      fun x ↦ congrFun h1 x
    rw [h1_apply, h1_apply, natWeightSubR_apply, natWeightSubR_apply]
    rcases hadj with heq | heq
    · have := hbd heq
      have := hkn ⟨i.val + 1, by omega⟩
      have heqk : kn ⟨i.val + 1, by omega⟩ = kn ⟨j.val, by omega⟩ := congrArg kn (Fin.ext heq)
      simp only [Fin.ext_iff]; split_ifs <;> omega
    · have := hbd' heq
      have := hkn ⟨j.val + 1, by omega⟩
      have heqk : kn ⟨j.val + 1, by omega⟩ = kn ⟨i.val, by omega⟩ := congrArg kn (Fin.ext heq)
      simp only [Fin.ext_iff]; split_ifs <;> omega
  refine ⟨hm1, hm2, ?_⟩
  rcases hadj with heq | heq
  · have := hbd heq; dsimp only [kn] at this; omega
  · have := hbd' heq; dsimp only [kn] at this; omega

/-- The functor `ladderToSpider` respects the ladder relations (`arXiv:1210.6437v4`,
Proposition 5.2.1): each of the relations (5.1) to (5.5) holds for the multi-strand rungs in the
spider. -/
theorem ladderToSpider_map_eq {X Y : LadderCat K m n}
    {f g : X ⟶ Y} (h : LadderRel K q m n f g) :
    (ladderToSpider K q m n).map f = (ladderToSpider K q m n).map g := by
  cases h with
  | zero_F i X =>
    rw [ladderToSpider_map_ladderF, CategoryTheory.Functor.map_id]
    exact spiderTensorRungF_zero i _ X.labels_le
  | zero_E i X =>
    rw [ladderToSpider_map_ladderE, CategoryTheory.Functor.map_id]
    exact spiderTensorRungE_zero i _ X.labels_le
  | switch i r s B hA hB hY =>
    obtain ⟨hp, hp', hj⟩ := switch_labels i r s hY
    refine (map_comp_eq (ladderToSpider_map_ladderE i s _ _)
      (ladderToSpider_map_ladderF i r _ _)).trans (((spiderTensorRungE_comp_of_isAt i s hA
        fun l ↦ spiderTensorRungF K q n i r l Y.labels).trans
      (spiderTensorRung_switch i r s (X.labels_le _) (X.labels_le _) (Y.labels_le _)
        (Y.labels_le _) hp hp' hj rfl)).trans (.symm ?_))
    rw [weightPairing_eq_toNat_sub X.isNBounded i]
    exact map_sum_eq _ fun t ↦ (map_smul_eq _ (map_comp_eq
      (ladderToSpider_map_ladderF i (r - t) _ _) (ladderToSpider_map_ladderE i (s - t) _ _))).trans
      (congrArg _ (spiderTensorRungF_comp_of_isAt i (r - t) (hB t)
        fun l ↦ spiderTensorRungE K q n i (s - t) l Y.labels))
  | @comm_EF i j hij r s _ A B _ hA hB hY =>
    obtain ⟨h1, h2, -, -, h5, h6⟩ := comm_EF_bounds hij r s X.weight X.isNBounded
      (isNBounded_of_eq hY.symm Y.isNBounded)
    obtain rfl := hA.eq_ofWeight ((isNBounded_sub_nsmul_iff X.isNBounded j s).mpr ⟨h1, h2⟩)
    exact (map_comp_eq (ladderToSpider_map_ladderE j s _ _)
      (ladderToSpider_map_ladderF i r _ _)).trans (((spiderTensorRung_comm_EF i j hij r s
        (fun h ↦ ⟨h5 h, X.labels_le _⟩) h6 (labels_eq_natWeightSubR rfl) rfl
        (labels_eq_natWeightAddR hY)).trans (spiderTensorRungF_comp_of_isAt i r hB
          fun l ↦ spiderTensorRungE K q n j s l Y.labels).symm).trans
      (map_comp_eq (ladderToSpider_map_ladderF i r _ _)
        (ladderToSpider_map_ladderE j s _ _)).symm)
  | @serre_F i j hadj _ A B C D _ hA hB hC hD hY =>
    rw [← one_nsmul (simpleRoot i)] at hA hB hY
    rw [← one_nsmul (simpleRoot j)] at hB hC hY
    obtain ⟨hw₁, hw₂, hpos⟩ := serre_F_bounds hadj X.weight X.isNBounded
      (isNBounded_of_eq hY.symm Y.isNBounded)
    obtain rfl := hA.eq_ofWeight hw₁
    obtain rfl := hB.eq_ofWeight hw₂
    exact (map_comp_eq (ladderToSpider_map_ladderF i 1 _ _) (map_comp_eq
      (ladderToSpider_map_ladderF j 1 _ _) (ladderToSpider_map_ladderF i 1 _ _))).trans
      (((spiderTensorRungF_serre i j hadj hpos (labels_eq_natWeightAddR rfl)
        (labels_eq_natWeightAddR rfl) (labels_eq_natWeightAddR hY) rfl rfl).trans
        (congrArg₂ (· + ·)
          (spiderTensorRungF_comp_of_isAt j 1 hC
            fun l ↦ spiderTensorRungF K q n i 2 l Y.labels).symm
          (spiderTensorRungF_comp_of_isAt i 2 hD
            fun l ↦ spiderTensorRungF K q n j 1 l Y.labels).symm)).trans
      (map_add_eq
        (map_comp_eq (ladderToSpider_map_ladderF j 1 _ _) (ladderToSpider_map_ladderF i 2 _ _))
        (map_comp_eq (ladderToSpider_map_ladderF i 2 _ _)
          (ladderToSpider_map_ladderF j 1 _ _))).symm)
  | @serre_E i j hadj _ A B C D _ hA hB hC hD hY =>
    rw [← one_nsmul (simpleRoot i)] at hA hB hY
    rw [← one_nsmul (simpleRoot j)] at hB hC hY
    obtain ⟨hw₁, hw₂, hpos⟩ := serre_E_bounds hadj X.weight X.isNBounded
      (isNBounded_of_eq hY.symm Y.isNBounded)
    obtain rfl := hA.eq_ofWeight hw₁
    obtain rfl := hB.eq_ofWeight hw₂
    exact (map_comp_eq (ladderToSpider_map_ladderE i 1 _ _) (map_comp_eq
      (ladderToSpider_map_ladderE j 1 _ _) (ladderToSpider_map_ladderE i 1 _ _))).trans
      (((spiderTensorRungE_serre i j hadj hpos (labels_eq_natWeightSubR rfl)
        (labels_eq_natWeightSubR rfl) (labels_eq_natWeightSubR hY) rfl rfl).trans
        (congrArg₂ (· + ·)
          (spiderTensorRungE_comp_of_isAt j 1 hC
            fun l ↦ spiderTensorRungE K q n i 2 l Y.labels).symm
          (spiderTensorRungE_comp_of_isAt i 2 hD
            fun l ↦ spiderTensorRungE K q n j 1 l Y.labels).symm)).trans
      (map_add_eq
        (map_comp_eq (ladderToSpider_map_ladderE j 1 _ _) (ladderToSpider_map_ladderE i 2 _ _))
        (map_comp_eq (ladderToSpider_map_ladderE i 2 _ _)
          (ladderToSpider_map_ladderE j 1 _ _))).symm)
  | @comm_F i j hfar r s _ A B _ hA hB hY =>
    obtain rfl := hA.eq_ofWeight (isNBounded_add_of_add_far hfar r s X.isNBounded
      (isNBounded_of_eq hY.symm Y.isNBounded))
    exact (map_comp_eq (ladderToSpider_map_ladderF j s _ _)
      (ladderToSpider_map_ladderF i r _ _)).trans (((spiderTensorRungF_comm_far i j hfar r s
        (labels_eq_natWeightAddR rfl) rfl (labels_eq_natWeightAddR hY)).trans
        (spiderTensorRungF_comp_of_isAt i r hB
          fun l ↦ spiderTensorRungF K q n j s l Y.labels).symm).trans
      (map_comp_eq (ladderToSpider_map_ladderF i r _ _)
        (ladderToSpider_map_ladderF j s _ _)).symm)
  | @comm_E i j hfar r s _ A B _ hA hB hY =>
    obtain rfl := hA.eq_ofWeight (isNBounded_sub_of_sub_far hfar r s X.isNBounded
      (isNBounded_of_eq hY.symm Y.isNBounded))
    exact (map_comp_eq (ladderToSpider_map_ladderE j s _ _)
      (ladderToSpider_map_ladderE i r _ _)).trans (((spiderTensorRungE_comm_far i j hfar r s
        (labels_eq_natWeightSubR rfl) rfl (labels_eq_natWeightSubR hY)).trans
        (spiderTensorRungE_comp_of_isAt i r hB
          fun l ↦ spiderTensorRungE K q n j s l Y.labels).symm).trans
      (map_comp_eq (ladderToSpider_map_ladderE i r _ _)
        (ladderToSpider_map_ladderE j s _ _)).symm)
  | div_F i r s hA hY =>
    exact (map_comp_eq (ladderToSpider_map_ladderF i r _ _)
      (ladderToSpider_map_ladderF i s _ _)).trans (((spiderTensorRungF_comp_of_isAt i r hA
        fun l ↦ spiderTensorRungF K q n i s l Y.labels).trans
      (spiderTensorRungF_comp i r s rfl)).trans
      (map_smul_eq _ (ladderToSpider_map_ladderF i (r + s) _ _)).symm)
  | div_E i r s hA hY =>
    exact (map_comp_eq (ladderToSpider_map_ladderE i r _ _)
      (ladderToSpider_map_ladderE i s _ _)).trans (((spiderTensorRungE_comp_of_isAt i r hA
        fun l ↦ spiderTensorRungE K q n i s l Y.labels).trans
      (spiderTensorRungE_comp i r s rfl)).trans
      (map_smul_eq _ (ladderToSpider_map_ladderE i (r + s) _ _)).symm)

end Relations

/-! ### 3. The Functor $\Psi_m^n$ (Proposition 5.2.1 `prop:psi`) -/

/-- Induced $K$-linear functor `LadderQuot K q m n ⥤ Spider K q n`. -/
@[expose]
def ladderQuotToSpider (K : Type u) [Field K] (q : K) (m n : ℕ) :
    LadderQuot K q m n ⥤ Spider K q n :=
  LinearRelQuot.lift (LadderRel K q m n) (ladderToSpider K q m n) fun _ _ _ _ h ↦
    ladderToSpider_map_eq h

instance ladderQuotToSpider_additive (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderQuotToSpider K q m n).Additive := by
  unfold ladderQuotToSpider
  infer_instance

instance ladderQuotToSpider_linear (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderQuotToSpider K q m n).Linear K := by
  unfold ladderQuotToSpider
  infer_instance

/-- **Proposition 5.2.1 (`prop:psi`)** of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`):
there is a well-defined $K$-linear functor
$$\Psi_m^n : \dot{U}^n(\mathfrak{gl}_m) \to \mathcal{S}p(\mathrm{SL}_n)$$
on $n$-bounded weights sending $\underline{k} = (k_1, \ldots, k_m)$ to $k_1^+ \otimes \cdots \otimes
k_m^+$, $E_i^{(r)} \mathbf{1}_{\underline{k}}$ to `spiderTensorRungF`, and
$F_i^{(r)} \mathbf{1}_{\underline{k}}$ to `spiderTensorRungE`. -/
def psiFunctor (K : Type u) [Field K] (q : K) (m n : ℕ) :
    DotUqGlNBounded K q m n ⥤ Spider K q n :=
  dotNBoundedToLadderQuot K q m n ⋙ ladderQuotToSpider K q m n

instance psiFunctor_additive (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (psiFunctor K q m n).Additive := by
  dsimp only [psiFunctor]; infer_instance

instance psiFunctor_linear (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (psiFunctor K q m n).Linear K := by
  dsimp only [psiFunctor]; infer_instance

/-- Left square of diagram (5.6) (`diag:main2`):
`ladderToDotNBounded ⋙ psiFunctor ≅ ladderToSpider`. -/
def ladderToDotNBoundedCompPsiFunctorIso (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderToDotNBounded K q m n ⋙ psiFunctor K q m n) ≅ ladderToSpider K q m n :=
  Functor.isoWhiskerRight (ladderToDotNBoundedCompInverseIso K q m n)
    (ladderQuotToSpider K q m n)

/-- Canonical isomorphism identifying $\Psi_m^n(\underline{k})$ with
$k_1^+ \otimes \cdots \otimes k_m^+$: `(psiFunctor K q m n).obj X` is isomorphic to
`spiderUpTensor K q n (fun j ↦ (X.weight j).toNat)`. -/
def psiFunctorObjIso {m n : ℕ} (X : DotUqGlNBounded K q m n) :
    (psiFunctor K q m n).obj X ≅ spiderUpTensor K q n (fun j ↦ (X.weight j).toNat) :=
  (psiFunctor K q m n).mapIso (eqToIso X.ofWeight_weight.symm) ≪≫
    (ladderToDotNBoundedCompPsiFunctorIso K q m n).app
      (LadderCat.ofWeight X.weight X.isNBounded_weight)

theorem psiFunctor_map_ladderToDot {m n : ℕ} {X Y : LadderCat K m n} (f : X ⟶ Y) :
    (psiFunctorObjIso ((ladderToDotNBounded K q m n).obj X)).inv ≫
      (psiFunctor K q m n).map ((ladderToDotNBounded K q m n).map f) ≫
      (psiFunctorObjIso ((ladderToDotNBounded K q m n).obj Y)).hom =
    (ladderToSpider K q m n).map f := by
  rcases X with ⟨⟨kX, hkX⟩⟩; rcases Y with ⟨⟨kY, hkY⟩⟩
  have hnat := (ladderToDotNBoundedCompPsiFunctorIso K q m n).hom.naturality f
  have hinv := congrArg ((ladderToDotNBoundedCompPsiFunctorIso K q m n).inv.app _ ≫ ·) hnat
  simp only [Functor.comp_map, Iso.inv_hom_id_app_assoc] at hinv
  -- Unfold `psiFunctorObjIso` and reduce the proof-irrelevant `eqToIso` to `eqToIso rfl`.
  change ((psiFunctor K q m n).mapIso (eqToIso rfl) ≪≫
      (ladderToDotNBoundedCompPsiFunctorIso K q m n).app ⟨⟨kX, hkX⟩⟩).inv ≫
    (psiFunctor K q m n).map ((ladderToDotNBounded K q m n).map f) ≫
    ((psiFunctor K q m n).mapIso (eqToIso rfl) ≪≫
      (ladderToDotNBoundedCompPsiFunctorIso K q m n).app ⟨⟨kY, hkY⟩⟩).hom = _
  simp only [Iso.trans_hom, Iso.trans_inv, eqToIso_refl,
    CategoryTheory.Functor.mapIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp,
    Category.comp_id]
  exact hinv

/-- **$\Psi_m^n$ on the generators $E_i^{(r)}$** (`arXiv:1210.6437v4`, Proposition 5.2.1): up to
the identifications `psiFunctorObjIso` of objects, $\Psi_m^n$ sends
$E_i^{(r)} \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$ to the rung
`spiderTensorRungF` moving `r` from strand $i + 1$ to strand $i$. -/
theorem psiFunctor_map_divE {m n : ℕ} (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (psiFunctorObjIso (DotUqGlNBounded.ofWeight k hk)).inv ≫
        (psiFunctor K q m n).map (DotUqGlNBounded.divE i r k l hk hl) ≫
        (psiFunctorObjIso (DotUqGlNBounded.ofWeight l hl)).hom =
      spiderTensorRungF K q n i r (fun j ↦ (k j).toNat) (fun j ↦ (l j).toNat) := by
  have h := psiFunctor_map_ladderToDot (K := K) (q := q)
    (LadderCat.ladderF i r (LadderCat.ofWeight k hk) (LadderCat.ofWeight l hl))
  rw [ladderToDotNBounded_map_ladderF, ladderToSpider_map_ladderF] at h
  exact h

/-- **$\Psi_m^n$ on the generators $F_i^{(r)}$** (`arXiv:1210.6437v4`, Proposition 5.2.1): up to
the identifications `psiFunctorObjIso` of objects, $\Psi_m^n$ sends
$F_i^{(r)} \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$ to the rung
`spiderTensorRungE` moving `r` from strand $i$ to strand $i + 1$. -/
theorem psiFunctor_map_divF {m n : ℕ} (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (psiFunctorObjIso (DotUqGlNBounded.ofWeight k hk)).inv ≫
        (psiFunctor K q m n).map (DotUqGlNBounded.divF i r k l hk hl) ≫
        (psiFunctorObjIso (DotUqGlNBounded.ofWeight l hl)).hom =
      spiderTensorRungE K q n i r (fun j ↦ (k j).toNat) (fun j ↦ (l j).toNat) := by
  have h := psiFunctor_map_ladderToDot (K := K) (q := q)
    (LadderCat.ladderE i r (LadderCat.ofWeight k hk) (LadderCat.ofWeight l hl))
  rw [ladderToDotNBounded_map_ladderE, ladderToSpider_map_ladderE] at h
  exact h

end PsiFunctor

end Papers.arxiv_1210_6437
