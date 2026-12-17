/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotAlgDivided
public import Papers.arxiv_1210_6437.IdempotentUqGl

import Mathlib.Data.Fintype.BigOperators

/-!
# The homomorphism from the presented algebra to the algebra of morphisms

For a generic parameter `u : Kˣ` and a weight block `S = {ν | P ν ∧ weightSum ν = c}`, this file
constructs the $K$-algebra homomorphism
`dotAlgToOfFinset : DotAlgRing K u S →ₐ[K] DotAlgOfFinset K (u : K) P S` from the algebra presented
by generators and relations to the algebra of matrices of morphisms of
$\dot{U}(\mathfrak{gl}_m)$, and proves that it is surjective (`dotAlgToOfFinset_surjective`).

Elements of `DotAlgOfFinset K q P S` are described in two ways.

* `DotAlgOfFinset.single k l f` is the element with the single entry `f : k ⟶ l`. It is defined
  for all pairs of weights and is zero unless both lie in `S`; `single ν ν (𝟙 _)` is the idempotent
  $\mathbf{1}_\nu$, or zero for $\nu \notin S$.
* `DotAlgOfFinset.ofHoms f` has as entries the images of a family `f` of morphisms of
  $\dot{U}(\mathfrak{gl}_m)$ indexed by all pairs of weights. The generators are
  `eDivElem i r = ofHoms (DotUqGl.divE i r)` and `fDivElem i r = ofHoms (DotUqGl.divF i r)`, and a
  product of such elements is the family of composites through the unique intermediate weight
  (`DotAlgOfFinset.ofHoms_mul_ofHoms`).

The relations of `DotAlgRing` then hold in `DotAlgOfFinset` because they are the relations (4.1) to
(4.5) of `arXiv:1210.6437v4` in $\dot{U}(\mathfrak{gl}_m)$.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section Elements

variable {K : Type u} [Field K] {q : K} {m : ℕ} {P : GlWeight m → Prop}
  {S : Finset (GlWeight m)}

/-- In a weight block `S = {ν | P ν ∧ weightSum ν = c}`, a morphism of `DotUqGlSubQuot K q m P`
from a weight in `S` to a weight outside `S` vanishes. -/
theorem dotSubQuot_hom_eq_zero_of_notMem {c : ℤ}
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c) {k l : GlWeight m} (hk : k ∈ S)
    (hl : l ∉ S)
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj k) ⟶
      (toDotSubQuot K q m P).obj (DotUqGl.obj l)) : f = 0 := by
  by_cases hP : P l
  · exact dotSubQuot_hom_eq_zero_of_weightSum_ne P
      (fun h ↦ hl ((hS l).mpr ⟨hP, h ▸ ((hS k).mp hk).right⟩)) f
  · exact dotSubQuot_hom_eq_zero_of_not_right hP f


namespace DotAlgOfFinset

/-! ### Single entries -/

open Classical in
/-- The element of `DotAlgOfFinset K q P S` whose only nonzero entry is `f`, from `k` to `l`.
It is defined for all pairs of weights, and is zero unless both `k` and `l` lie in `S`. -/
def single (k l : GlWeight m)
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj k) ⟶ (toDotSubQuot K q m P).obj (DotUqGl.obj l)) :
    DotAlgOfFinset K q P S :=
  if h : k ∈ S ∧ l ∈ S then
    Pi.single (M := fun p : S × S ↦ (toDotSubQuot K q m P).obj (DotUqGl.obj p.snd.val) ⟶
      (toDotSubQuot K q m P).obj (DotUqGl.obj p.fst.val)) (⟨l, h.right⟩, ⟨k, h.left⟩) f
  else 0

variable {k l : GlWeight m}

/-- The entry of `single k l f` from `k` to `l` is `f`. -/
@[simp]
theorem single_apply_self (hk : k ∈ S) (hl : l ∈ S)
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj k) ⟶ (toDotSubQuot K q m P).obj (DotUqGl.obj l)) :
    (single k l f : DotAlgOfFinset K q P S) (⟨l, hl⟩, ⟨k, hk⟩) = f := by
  simp [single, hk, hl]

/-- The entries of `single k l f` other than the one from `k` to `l` vanish. -/
theorem single_apply_of_ne
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj k) ⟶ (toDotSubQuot K q m P).obj (DotUqGl.obj l))
    {p : S × S} (h : ¬(p.snd.val = k ∧ p.fst.val = l)) :
    (single k l f : DotAlgOfFinset K q P S) p = 0 := by
  by_cases hkl : k ∈ S ∧ l ∈ S
  · simp only [single, hkl, and_self, ↓reduceDIte]
    rw [Pi.single_eq_of_ne]
    rintro rfl
    exact h ⟨rfl, rfl⟩
  · simp only [single, hkl, ↓reduceDIte, zero_apply]

/-- `single k l f` vanishes when the source weight `k` is not in `S`. -/
theorem single_eq_zero_of_notMem
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj k) ⟶ (toDotSubQuot K q m P).obj (DotUqGl.obj l))
    (hk : k ∉ S) : (single k l f : DotAlgOfFinset K q P S) = 0 := by
  simp [single, hk]

/-- `single k l f` vanishes when the target weight `l` is not in `S`. -/
theorem single_eq_zero_of_notMem_right
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj k) ⟶ (toDotSubQuot K q m P).obj (DotUqGl.obj l))
    (hl : l ∉ S) : (single k l f : DotAlgOfFinset K q P S) = 0 := by
  simp [single, hl]

/-- Extensionality for the entries of an element of `DotAlgOfFinset` against `single k l f`. -/
private theorem eq_single_iff (hk : k ∈ S) (hl : l ∈ S) (a : DotAlgOfFinset K q P S)
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj k) ⟶ (toDotSubQuot K q m P).obj (DotUqGl.obj l)) :
    a = single k l f ↔ a (⟨l, hl⟩, ⟨k, hk⟩) = f ∧
      ∀ p : S × S, ¬(p.snd.val = k ∧ p.fst.val = l) → a p = 0 := by
  refine ⟨?_, fun ⟨h, h'⟩ ↦ funext fun p ↦ ?_⟩
  · rintro rfl
    exact ⟨single_apply_self hk hl f, fun p hp ↦ single_apply_of_ne f hp⟩
  · by_cases hp : p.snd.val = k ∧ p.fst.val = l
    · obtain ⟨⟨l', hl'⟩, ⟨k', hk'⟩⟩ := p
      obtain ⟨rfl, rfl⟩ : k' = k ∧ l' = l := hp
      rw [h, single_apply_self]
    · rw [h' p hp, single_apply_of_ne f hp]

/-- The single entry given by the zero morphism is zero. -/
@[simp]
theorem single_zero : (single k l 0 : DotAlgOfFinset K q P S) = 0 := by
  by_cases hkl : k ∈ S ∧ l ∈ S
  · exact ((eq_single_iff hkl.left hkl.right 0 0).mpr ⟨rfl, fun _ _ ↦ rfl⟩).symm
  · simp [single, hkl]

/-- `single k l` is additive. -/
theorem single_add
    (f g : (toDotSubQuot K q m P).obj (DotUqGl.obj k) ⟶
      (toDotSubQuot K q m P).obj (DotUqGl.obj l)) :
    (single k l (f + g) : DotAlgOfFinset K q P S) = single k l f + single k l g := by
  by_cases hkl : k ∈ S ∧ l ∈ S
  · refine ((eq_single_iff hkl.left hkl.right _ _).mpr ⟨?_, fun p hp ↦ ?_⟩).symm
    · rw [add_apply, single_apply_self, single_apply_self]
    · rw [add_apply, single_apply_of_ne f hp, single_apply_of_ne g hp, add_zero]
  · simp [single, hkl]

/-- `single k l` commutes with scalar multiplication. -/
theorem single_smul (c : K)
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj k) ⟶ (toDotSubQuot K q m P).obj (DotUqGl.obj l)) :
    (single k l (c • f) : DotAlgOfFinset K q P S) = c • single k l f := by
  by_cases hkl : k ∈ S ∧ l ∈ S
  · refine ((eq_single_iff hkl.left hkl.right _ _).mpr ⟨?_, fun p hp ↦ ?_⟩).symm
    · rw [smul_apply, single_apply_self]
    · rw [smul_apply, single_apply_of_ne f hp, smul_zero]
  · simp [single, hkl]

/-- Right multiplication by $\mathbf{1}_\nu$, for an arbitrary weight $\nu$, keeps the entries
out of $\nu$: $(a \mathbf{1}_\nu)_{l,k} = \delta_{k,\nu} a_{l,k}$. -/
theorem mul_single_id_apply (a : DotAlgOfFinset K q P S) (ν : GlWeight m) (l k : S) :
    (a * single ν ν (𝟙 _) : DotAlgOfFinset K q P S) (l, k) = if k.val = ν then a (l, k) else 0 := by
  rw [mul_apply]
  split_ifs with hk
  · obtain ⟨k, hkS⟩ := k
    subst hk
    rw [Finset.sum_eq_single ⟨k, hkS⟩ _ (by simp), single_apply_self, Category.id_comp]
    intro μ _ hμ
    rw [single_apply_of_ne _ fun h ↦ hμ (Subtype.ext h.right), Limits.zero_comp]
  · exact Finset.sum_eq_zero fun μ _ ↦ by
      rw [single_apply_of_ne _ fun h ↦ hk h.left, Limits.zero_comp]

/-- Left multiplication by $\mathbf{1}_\nu$, for an arbitrary weight $\nu$, keeps the entries
into $\nu$: $(\mathbf{1}_\nu a)_{l,k} = \delta_{l,\nu} a_{l,k}$. -/
theorem single_id_mul_apply (a : DotAlgOfFinset K q P S) (ν : GlWeight m) (l k : S) :
    (single ν ν (𝟙 _) * a : DotAlgOfFinset K q P S) (l, k) = if l.val = ν then a (l, k) else 0 := by
  rw [mul_apply]
  split_ifs with hl
  · obtain ⟨l, hlS⟩ := l
    subst hl
    rw [Finset.sum_eq_single ⟨l, hlS⟩ _ (by simp), single_apply_self, Category.comp_id]
    intro μ _ hμ
    rw [single_apply_of_ne _ fun h ↦ hμ (Subtype.ext h.left), Limits.comp_zero]
  · exact Finset.sum_eq_zero fun μ _ ↦ by
      rw [single_apply_of_ne _ fun h ↦ hl h.right, Limits.comp_zero]

/-- The idempotent $\mathbf{1}_k$ is the single entry given by the identity of `k`. -/
theorem single_id (hk : k ∈ S) :
    (single k k (𝟙 _) : DotAlgOfFinset K q P S) = idemp ⟨k, hk⟩ := by
  refine ((eq_single_iff hk hk _ _).mpr ⟨by simp [idemp], fun p hp ↦ ?_⟩).symm
  have h : ¬(p.fst = ⟨k, hk⟩ ∧ p.snd = ⟨k, hk⟩) := fun h ↦ hp ⟨by rw [h.right], by rw [h.left]⟩
  simp only [idemp, h, ↓reduceDIte]

/-- Single entries multiply by composition: with `f : k ⟶ l` and `g : l ⟶ n`, the product
`single l n g * single k l f` is `single k n (f ≫ g)`, provided the intermediate weight `l` lies
in `S`. -/
@[simp]
theorem single_mul_single {n : GlWeight m} (hl : l ∈ S)
    (g : (toDotSubQuot K q m P).obj (DotUqGl.obj l) ⟶ (toDotSubQuot K q m P).obj (DotUqGl.obj n))
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj k) ⟶ (toDotSubQuot K q m P).obj (DotUqGl.obj l)) :
    (single l n g * single k l f : DotAlgOfFinset K q P S) = single k n (f ≫ g) := by
  by_cases hk : k ∈ S
  swap
  · rw [single_eq_zero_of_notMem f hk, single_eq_zero_of_notMem _ hk, mul_zero]
  by_cases hn : n ∈ S
  swap
  · rw [single_eq_zero_of_notMem_right g hn, single_eq_zero_of_notMem_right _ hn, zero_mul]
  refine (eq_single_iff hk hn _ _).mpr ⟨?_, fun p hp ↦ ?_⟩
  · rw [mul_apply, Finset.sum_eq_single ⟨l, hl⟩ _ (by simp), single_apply_self, single_apply_self]
    intro ν _ hν
    rw [single_apply_of_ne f fun h ↦ hν (Subtype.ext h.right), Limits.zero_comp]
  · obtain ⟨n', k'⟩ := p
    rw [mul_apply]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    by_cases hk' : k'.val = k
    · rw [single_apply_of_ne g (p := (n', ν)) fun h ↦ hp ⟨hk', h.right⟩, Limits.comp_zero]
    · rw [single_apply_of_ne f fun h ↦ hk' h.left, Limits.zero_comp]

/-- Single entries with different intermediate weights multiply to zero. -/
theorem single_mul_single_of_ne {k l l' n : GlWeight m} (h : l ≠ l')
    (g : (toDotSubQuot K q m P).obj (DotUqGl.obj l') ⟶ (toDotSubQuot K q m P).obj (DotUqGl.obj n))
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj k) ⟶ (toDotSubQuot K q m P).obj (DotUqGl.obj l)) :
    (single l' n g * single k l f : DotAlgOfFinset K q P S) = 0 := by
  funext ⟨n', k'⟩
  rw [mul_apply]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  by_cases hν : ν.val = l
  · rw [single_apply_of_ne g (p := (n', ν)) fun h' ↦ h (hν.symm.trans h'.left),
      Limits.comp_zero]
  · rw [single_apply_of_ne f fun h' ↦ hν h'.right, Limits.zero_comp]

/-- Cutting an element of `DotAlgOfFinset` by idempotents on both sides leaves a single entry:
$\mathbf{1}_l \, a \, \mathbf{1}_k$ is the entry of `a` from `k` to `l`. -/
theorem idemp_mul_mul_idemp (l k : S) (a : DotAlgOfFinset K q P S) :
    idemp l * a * idemp k = single k.val l.val (a (l, k)) := by
  rw [← single_id l.property, ← single_id k.property]
  refine (eq_single_iff k.property l.property _ _).mpr ⟨?_, fun p hp ↦ ?_⟩
  · rw [mul_single_id_apply, single_id_mul_apply]
    simp
  · rw [mul_single_id_apply, single_id_mul_apply]
    split_ifs with hk hl
    · exact absurd ⟨hk, hl⟩ hp
    · rfl
    · rfl

/-- Every element of `DotAlgOfFinset` is the sum of its entries. -/
theorem eq_sum_single (a : DotAlgOfFinset K q P S) :
    a = ∑ l : S, ∑ k : S, single k.val l.val (a (l, k)) := by
  have h : ∀ l k : S, single k.val l.val (a (l, k)) = idemp l * a * idemp k := fun l k ↦
    (idemp_mul_mul_idemp l k a).symm
  simp only [h, ← Finset.mul_sum, ← Finset.sum_mul, sum_idemp, mul_one, one_mul]

/-- The $\mathbf{1}_\nu$, for arbitrary weights $\nu$, are orthogonal idempotents. -/
theorem single_id_mul_single_id (ν ν' : GlWeight m) :
    (single ν ν (𝟙 _) * single ν' ν' (𝟙 _) : DotAlgOfFinset K q P S) =
      if ν = ν' then single ν ν (𝟙 _) else 0 := by
  split_ifs with h
  · subst h
    by_cases hν : ν ∈ S
    · rw [single_mul_single hν, Category.comp_id]
    · rw [single_eq_zero_of_notMem _ hν, mul_zero]
  · exact single_mul_single_of_ne (Ne.symm h) _ _

/-- The $\mathbf{1}_\nu$ for $\nu \in S$ sum to one. -/
theorem sum_single_id : ∑ ν ∈ S, (single ν ν (𝟙 _) : DotAlgOfFinset K q P S) = 1 := by
  rw [← sum_idemp, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun ν _ ↦ single_id ν.property

/-! ### Families of morphisms indexed by all pairs of weights -/

/-- The element of `DotAlgOfFinset K q P S` whose entry from `k` to `l` is the image of
`f k l`, for a family `f` of morphisms of $\dot{U}(\mathfrak{gl}_m)$ indexed by all pairs of
weights. -/
@[expose] def ofHoms (f : ∀ k l : GlWeight m, (DotUqGl.obj k : DotUqGl K q m) ⟶ DotUqGl.obj l) :
    DotAlgOfFinset K q P S :=
  fun p ↦ (toDotSubQuot K q m P).map (f p.snd.val p.fst.val)

/-- The entry of `ofHoms f` from `k` to `l` is the image of `f k l`. -/
theorem ofHoms_apply (f : ∀ k l : GlWeight m, (DotUqGl.obj k : DotUqGl K q m) ⟶ DotUqGl.obj l)
    (l k : S) :
    (ofHoms f : DotAlgOfFinset K q P S) (l, k) = (toDotSubQuot K q m P).map (f k.val l.val) :=
  rfl

/-- $E_i^{(r)}$ is the family of the morphisms $E_i^{(r)} \mathbf{1}_{\underline{k}}$. -/
theorem eDivElem_eq_ofHoms (i : Fin (m - 1)) (r : ℕ) :
    (eDivElem i r : DotAlgOfFinset K q P S) = ofHoms (DotUqGl.divE i r) := rfl

/-- $F_i^{(r)}$ is the family of the morphisms $F_i^{(r)} \mathbf{1}_{\underline{k}}$. -/
theorem fDivElem_eq_ofHoms (i : Fin (m - 1)) (r : ℕ) :
    (fDivElem i r : DotAlgOfFinset K q P S) = ofHoms (DotUqGl.divF i r) := rfl

/-- `ofHoms` is additive. -/
theorem ofHoms_add (f g : ∀ k l : GlWeight m, (DotUqGl.obj k : DotUqGl K q m) ⟶ DotUqGl.obj l) :
    (ofHoms (fun k l ↦ f k l + g k l) : DotAlgOfFinset K q P S) = ofHoms f + ofHoms g := by
  funext p
  exact Functor.map_add _

/-- `ofHoms` is compatible with subtraction. -/
theorem ofHoms_sub (f g : ∀ k l : GlWeight m, (DotUqGl.obj k : DotUqGl K q m) ⟶ DotUqGl.obj l) :
    (ofHoms (fun k l ↦ f k l - g k l) : DotAlgOfFinset K q P S) = ofHoms f - ofHoms g := by
  funext p
  exact Functor.map_sub _

/-- `ofHoms` commutes with scalar multiplication. -/
theorem ofHoms_smul (c : K)
    (f : ∀ k l : GlWeight m, (DotUqGl.obj k : DotUqGl K q m) ⟶ DotUqGl.obj l) :
    (ofHoms (fun k l ↦ c • f k l) : DotAlgOfFinset K q P S) = c • ofHoms f := by
  funext p
  exact Functor.map_smul _ _ _

/-- In a weight block `S = {ν | P ν ∧ weightSum ν = c}`, if `g k ν` vanishes unless `ν = ν₀ k`,
then the product `ofHoms f * ofHoms g` (first `g`, then `f`) is the family of composites through
the intermediate weight `ν₀ k`. -/
theorem ofHoms_mul_ofHoms {c : ℤ} (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
    (f g : ∀ k l : GlWeight m, (DotUqGl.obj k : DotUqGl K q m) ⟶ DotUqGl.obj l)
    (ν₀ : GlWeight m → GlWeight m) (hg : ∀ k ν, ν ≠ ν₀ k → g k ν = 0) :
    (ofHoms f * ofHoms g : DotAlgOfFinset K q P S) =
      ofHoms fun k l ↦ g k (ν₀ k) ≫ f (ν₀ k) l := by
  funext ⟨l, k⟩
  rw [mul_apply, ofHoms_apply, Functor.map_comp]
  by_cases hν : ν₀ k.val ∈ S
  · rw [Finset.sum_eq_single ⟨ν₀ k.val, hν⟩]
    · rfl
    · intro μ _ hμ
      rw [ofHoms_apply, hg k.val μ.val fun h ↦ hμ (Subtype.ext h), Functor.map_zero,
        Limits.zero_comp]
    · simp
  · rw [dotSubQuot_hom_eq_zero_of_notMem hS k.property hν
      ((toDotSubQuot K q m P).map (g k.val (ν₀ k.val))), Limits.zero_comp]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [ofHoms_apply, hg k.val μ.val fun h ↦ hν (h ▸ μ.property), Functor.map_zero,
      Limits.zero_comp]


/-- In a weight block `S = {ν | P ν ∧ weightSum ν = c}`, if `g k ν` vanishes unless `ν = l`, then
multiplying a single entry into `k` by `ofHoms g` composes it with `g k l`. -/
theorem ofHoms_mul_single {c : ℤ} (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
    (g : ∀ k l : GlWeight m, (DotUqGl.obj k : DotUqGl K q m) ⟶ DotUqGl.obj l) (k₀ : GlWeight m)
    (hg : ∀ ν, ν ≠ l → g k ν = 0)
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj k₀) ⟶ (toDotSubQuot K q m P).obj (DotUqGl.obj k)) :
    (ofHoms g * single k₀ k f : DotAlgOfFinset K q P S) =
      single k₀ l (f ≫ (toDotSubQuot K q m P).map (g k l)) := by
  by_cases hk₀ : k₀ ∈ S
  swap
  · rw [single_eq_zero_of_notMem _ hk₀, single_eq_zero_of_notMem _ hk₀, mul_zero]
  by_cases hk : k ∈ S
  swap
  · rw [dotSubQuot_hom_eq_zero_of_notMem hS hk₀ hk f, Limits.zero_comp, single_zero, single_zero,
      mul_zero]
  by_cases hl : l ∈ S
  swap
  · rw [single_eq_zero_of_notMem_right _ hl]
    funext ⟨l', k'⟩
    rw [mul_apply]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    obtain ⟨μ, hμS⟩ := μ
    by_cases hμ : μ = k
    · subst hμ
      rw [ofHoms_apply, hg l'.val fun h ↦ hl (h ▸ l'.property), Functor.map_zero,
        Limits.comp_zero]
    · rw [single_apply_of_ne f fun h ↦ hμ h.right, Limits.zero_comp]
  refine (eq_single_iff hk₀ hl _ _).mpr ⟨?_, fun p hp ↦ ?_⟩
  · rw [mul_apply, Finset.sum_eq_single ⟨k, hk⟩ _ (by simp), single_apply_self, ofHoms_apply]
    intro μ _ hμ
    rw [single_apply_of_ne f fun h ↦ hμ (Subtype.ext h.right), Limits.zero_comp]
  · obtain ⟨l', k'⟩ := p
    rw [mul_apply]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    obtain ⟨μ, hμS⟩ := μ
    by_cases hμ : k'.val = k₀ ∧ μ = k
    · obtain ⟨hk', rfl⟩ := hμ
      rw [ofHoms_apply, hg l'.val fun h ↦ hp ⟨hk', h⟩, Functor.map_zero, Limits.comp_zero]
    · rw [single_apply_of_ne f hμ, Limits.zero_comp]


/-! ### The relations (4.1) to (4.5) among the divided powers -/

/-- The entry of $E_i^{(r)}$ from `k` to `l` vanishes unless $l = k + r\alpha_i$. -/
theorem eDivElem_apply_eq_zero (i : Fin (m - 1)) (r : ℕ) {l k : S}
    (h : l.val ≠ k.val + r • simpleRoot i) :
    (eDivElem i r : DotAlgOfFinset K q P S) (l, k) = 0 := by
  rw [eDivElem_eq_ofHoms, ofHoms_apply, DotUqGl.divE_eq_zero i r h, Functor.map_zero]

/-- The entry of $F_i^{(r)}$ from `k` to `l` vanishes unless $l = k - r\alpha_i$. -/
theorem fDivElem_apply_eq_zero (i : Fin (m - 1)) (r : ℕ) {l k : S}
    (h : l.val ≠ k.val - r • simpleRoot i) :
    (fDivElem i r : DotAlgOfFinset K q P S) (l, k) = 0 := by
  rw [fDivElem_eq_ofHoms, ofHoms_apply, DotUqGl.divF_eq_zero i r h, Functor.map_zero]

/-- $E_i^{(0)} = 1$ in `DotAlgOfFinset`. -/
@[simp]
theorem eDivElem_zero (i : Fin (m - 1)) : (eDivElem i 0 : DotAlgOfFinset K q P S) = 1 := by
  funext ⟨l, k⟩
  rw [one_apply]
  by_cases hlk : l = k
  · subst hlk
    simp [eDivElem_eq_ofHoms, ofHoms_apply]
  · rw [eDivElem_apply_eq_zero i 0 fun h ↦ hlk (Subtype.ext (by simpa using h))]
    simp [hlk]

/-- $F_i^{(0)} = 1$ in `DotAlgOfFinset`. -/
@[simp]
theorem fDivElem_zero (i : Fin (m - 1)) : (fDivElem i 0 : DotAlgOfFinset K q P S) = 1 := by
  funext ⟨l, k⟩
  rw [one_apply]
  by_cases hlk : l = k
  · subst hlk
    simp [fDivElem_eq_ofHoms, ofHoms_apply]
  · rw [fDivElem_apply_eq_zero i 0 fun h ↦ hlk (Subtype.ext (by simpa using h))]
    simp [hlk]


/-- $E_i^{(r)} \mathbf{1}_\nu = \mathbf{1}_{\nu + r\alpha_i} E_i^{(r)}$ for every weight
$\nu$. -/
theorem eDivElem_mul_single_id (i : Fin (m - 1)) (r : ℕ) (ν : GlWeight m) :
    (eDivElem i r * single ν ν (𝟙 _) : DotAlgOfFinset K q P S) =
      single (ν + r • simpleRoot i) (ν + r • simpleRoot i) (𝟙 _) * eDivElem i r := by
  funext ⟨l, k⟩
  rw [mul_single_id_apply, single_id_mul_apply]
  by_cases h : l.val = k.val + r • simpleRoot i
  · simp only [h, add_left_inj]
  · rw [eDivElem_apply_eq_zero i r h, ite_self, ite_self]

/-- $F_i^{(r)} \mathbf{1}_\nu = \mathbf{1}_{\nu - r\alpha_i} F_i^{(r)}$ for every weight
$\nu$. -/
theorem fDivElem_mul_single_id (i : Fin (m - 1)) (r : ℕ) (ν : GlWeight m) :
    (fDivElem i r * single ν ν (𝟙 _) : DotAlgOfFinset K q P S) =
      single (ν - r • simpleRoot i) (ν - r • simpleRoot i) (𝟙 _) * fDivElem i r := by
  funext ⟨l, k⟩
  rw [mul_single_id_apply, single_id_mul_apply]
  by_cases h : l.val = k.val - r • simpleRoot i
  · simp only [h, sub_left_inj]
  · rw [fDivElem_apply_eq_zero i r h, ite_self, ite_self]

variable {c : ℤ} (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
include hS

/-- $E_i^{(s)} E_i^{(r)} = \binom{r + s}{r}_q E_i^{(r + s)}$ in `DotAlgOfFinset`: Eq. (4.5) of
`arXiv:1210.6437v4`. -/
theorem eDivElem_mul_eDivElem (i : Fin (m - 1)) (r s : ℕ) :
    (eDivElem i s * eDivElem i r : DotAlgOfFinset K q P S) =
      qBinom q ((r + s : ℕ) : ℤ) r • eDivElem i (r + s) := by
  simp only [eDivElem_eq_ofHoms]
  rw [ofHoms_mul_ofHoms hS _ _ (· + r • simpleRoot i) fun k ν h ↦ DotUqGl.divE_eq_zero i r h,
    ← ofHoms_smul]
  exact congrArg ofHoms (funext₂ fun k l ↦ DotUqGl.divE_comp_divE i r s l rfl)

/-- $F_i^{(s)} F_i^{(r)} = \binom{r + s}{r}_q F_i^{(r + s)}$ in `DotAlgOfFinset`: Eq. (4.5) of
`arXiv:1210.6437v4`. -/
theorem fDivElem_mul_fDivElem (i : Fin (m - 1)) (r s : ℕ) :
    (fDivElem i s * fDivElem i r : DotAlgOfFinset K q P S) =
      qBinom q ((r + s : ℕ) : ℤ) r • fDivElem i (r + s) := by
  simp only [fDivElem_eq_ofHoms]
  rw [ofHoms_mul_ofHoms hS _ _ (· - r • simpleRoot i) fun k ν h ↦ DotUqGl.divF_eq_zero i r h,
    ← ofHoms_smul]
  exact congrArg ofHoms (funext₂ fun k l ↦ DotUqGl.divF_comp_divF i r s l rfl)

/-- $E_i^{(r)} F_j^{(s)} = F_j^{(s)} E_i^{(r)}$ for $i \ne j$ in `DotAlgOfFinset`: Eq. (4.2) of
`arXiv:1210.6437v4`. -/
theorem eDivElem_mul_fDivElem_of_ne {i j : Fin (m - 1)} (hij : i ≠ j) (r s : ℕ) :
    (eDivElem i r * fDivElem j s : DotAlgOfFinset K q P S) = fDivElem j s * eDivElem i r := by
  simp only [eDivElem_eq_ofHoms, fDivElem_eq_ofHoms]
  rw [ofHoms_mul_ofHoms hS _ _ (· - s • simpleRoot j) fun k ν h ↦ DotUqGl.divF_eq_zero j s h,
    ofHoms_mul_ofHoms hS _ _ (· + r • simpleRoot i) fun k ν h ↦ DotUqGl.divE_eq_zero i r h]
  exact congrArg ofHoms (funext₂ fun k l ↦ DotUqGl.divF_comp_divE_of_ne hij r s l rfl rfl)

/-- $E_i^{(r)} E_j^{(s)} = E_j^{(s)} E_i^{(r)}$ for $|i - j| > 1$ in `DotAlgOfFinset`: Eq. (4.4)
of `arXiv:1210.6437v4`. -/
theorem eDivElem_mul_eDivElem_comm {i j : Fin (m - 1)}
    (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) (r s : ℕ) :
    (eDivElem i r * eDivElem j s : DotAlgOfFinset K q P S) = eDivElem j s * eDivElem i r := by
  simp only [eDivElem_eq_ofHoms]
  rw [ofHoms_mul_ofHoms hS _ _ (· + s • simpleRoot j) fun k ν h ↦ DotUqGl.divE_eq_zero j s h,
    ofHoms_mul_ofHoms hS _ _ (· + r • simpleRoot i) fun k ν h ↦ DotUqGl.divE_eq_zero i r h]
  exact congrArg ofHoms (funext₂ fun k l ↦ DotUqGl.divE_comp_divE_comm hfar r s l rfl rfl)

/-- $F_i^{(r)} F_j^{(s)} = F_j^{(s)} F_i^{(r)}$ for $|i - j| > 1$ in `DotAlgOfFinset`: Eq. (4.4)
of `arXiv:1210.6437v4`. -/
theorem fDivElem_mul_fDivElem_comm {i j : Fin (m - 1)}
    (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) (r s : ℕ) :
    (fDivElem i r * fDivElem j s : DotAlgOfFinset K q P S) = fDivElem j s * fDivElem i r := by
  simp only [fDivElem_eq_ofHoms]
  rw [ofHoms_mul_ofHoms hS _ _ (· - s • simpleRoot j) fun k ν h ↦ DotUqGl.divF_eq_zero j s h,
    ofHoms_mul_ofHoms hS _ _ (· - r • simpleRoot i) fun k ν h ↦ DotUqGl.divF_eq_zero i r h]
  exact congrArg ofHoms (funext₂ fun k l ↦ DotUqGl.divF_comp_divF_comm hfar r s l rfl rfl)

/-- $E_i E_j E_i = E_i^{(2)} E_j + E_j E_i^{(2)}$ for $|i - j| = 1$ in `DotAlgOfFinset`:
Eq. (4.3) of `arXiv:1210.6437v4`. -/
theorem eDivElem_serre {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    (eDivElem i 1 * eDivElem j 1 * eDivElem i 1 : DotAlgOfFinset K q P S) =
      eDivElem i 2 * eDivElem j 1 + eDivElem j 1 * eDivElem i 2 := by
  simp only [eDivElem_eq_ofHoms]
  rw [ofHoms_mul_ofHoms hS _ _ (· + 1 • simpleRoot j) fun k ν h ↦ DotUqGl.divE_eq_zero j 1 h,
    ofHoms_mul_ofHoms hS _ _ (· + 1 • simpleRoot i) fun k ν h ↦ DotUqGl.divE_eq_zero i 1 h,
    ofHoms_mul_ofHoms hS _ _ (· + 1 • simpleRoot j) fun k ν h ↦ DotUqGl.divE_eq_zero j 1 h,
    ofHoms_mul_ofHoms hS _ _ (· + 2 • simpleRoot i) fun k ν h ↦ DotUqGl.divE_eq_zero i 2 h,
    ← ofHoms_add]
  exact congrArg ofHoms (funext₂ fun k l ↦ DotUqGl.divE_serre hadj l (by rw [one_nsmul])
    (by simp only [one_nsmul]) (by rw [one_nsmul]) rfl)

/-- $F_i F_j F_i = F_i^{(2)} F_j + F_j F_i^{(2)}$ for $|i - j| = 1$ in `DotAlgOfFinset`:
Eq. (4.3) of `arXiv:1210.6437v4`. -/
theorem fDivElem_serre {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    (fDivElem i 1 * fDivElem j 1 * fDivElem i 1 : DotAlgOfFinset K q P S) =
      fDivElem i 2 * fDivElem j 1 + fDivElem j 1 * fDivElem i 2 := by
  simp only [fDivElem_eq_ofHoms]
  rw [ofHoms_mul_ofHoms hS _ _ (· - 1 • simpleRoot j) fun k ν h ↦ DotUqGl.divF_eq_zero j 1 h,
    ofHoms_mul_ofHoms hS _ _ (· - 1 • simpleRoot i) fun k ν h ↦ DotUqGl.divF_eq_zero i 1 h,
    ofHoms_mul_ofHoms hS _ _ (· - 1 • simpleRoot j) fun k ν h ↦ DotUqGl.divF_eq_zero j 1 h,
    ofHoms_mul_ofHoms hS _ _ (· - 2 • simpleRoot i) fun k ν h ↦ DotUqGl.divF_eq_zero i 2 h,
    ← ofHoms_add]
  exact congrArg ofHoms (funext₂ fun k l ↦ DotUqGl.divF_serre hadj l (by rw [one_nsmul])
    (by simp only [one_nsmul]) (by rw [one_nsmul]) rfl)

/-- $E_i E_i^{(r)} = [r + 1]_q E_i^{(r + 1)}$ in `DotAlgOfFinset`. -/
theorem eDivElem_one_mul_eDivElem (hq : IsGenericQuantumParameter q) (i : Fin (m - 1)) (r : ℕ) :
    (eDivElem i 1 * eDivElem i r : DotAlgOfFinset K q P S) =
      quantumInteger q ((r + 1 : ℕ) : ℤ) • eDivElem i (r + 1) := by
  rw [eDivElem_mul_eDivElem hS, qBinom_succ_self hq.sub_inv_ne_zero]

/-- $F_i^{(r)} F_i = [r + 1]_q F_i^{(r + 1)}$ in `DotAlgOfFinset`. -/
theorem fDivElem_mul_fDivElem_one (hq : IsGenericQuantumParameter q) (i : Fin (m - 1)) (r : ℕ) :
    (fDivElem i r * fDivElem i 1 : DotAlgOfFinset K q P S) =
      quantumInteger q ((r + 1 : ℕ) : ℤ) • fDivElem i (r + 1) := by
  rw [fDivElem_mul_fDivElem hS, add_comm 1 r, qBinom_one_right hq.sub_inv_ne_zero]

/-- The Serre relation $E_i^2 E_j + E_j E_i^2 = [2]_q E_i E_j E_i$ for $|i - j| = 1$ in
`DotAlgOfFinset`: Eq. (4.3) of `arXiv:1210.6437v4` in terms of the generators. -/
theorem eDivElem_one_serre (hq : IsGenericQuantumParameter q) {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    (eDivElem i 1 * eDivElem i 1 * eDivElem j 1 + eDivElem j 1 * eDivElem i 1 * eDivElem i 1 :
      DotAlgOfFinset K q P S) =
      quantumInteger q 2 • (eDivElem i 1 * eDivElem j 1 * eDivElem i 1) := by
  have h : (eDivElem i 1 * eDivElem i 1 : DotAlgOfFinset K q P S) =
      quantumInteger q 2 • eDivElem i 2 := eDivElem_one_mul_eDivElem hS hq i 1
  rw [h, mul_assoc, h, smul_mul_assoc, mul_smul_comm, ← smul_add, eDivElem_serre hS hadj]

/-- The Serre relation $F_i^2 F_j + F_j F_i^2 = [2]_q F_i F_j F_i$ for $|i - j| = 1$ in
`DotAlgOfFinset`: Eq. (4.3) of `arXiv:1210.6437v4` in terms of the generators. -/
theorem fDivElem_one_serre (hq : IsGenericQuantumParameter q) {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    (fDivElem i 1 * fDivElem i 1 * fDivElem j 1 + fDivElem j 1 * fDivElem i 1 * fDivElem i 1 :
      DotAlgOfFinset K q P S) =
      quantumInteger q 2 • (fDivElem i 1 * fDivElem j 1 * fDivElem i 1) := by
  have h : (fDivElem i 1 * fDivElem i 1 : DotAlgOfFinset K q P S) =
      quantumInteger q 2 • fDivElem i 2 := fDivElem_mul_fDivElem_one hS hq i 1
  rw [h, mul_assoc, h, smul_mul_assoc, mul_smul_comm, ← smul_add, fDivElem_serre hS hadj]

/-- The case $r = s = 1$ of Eq. (4.1) of `arXiv:1210.6437v4` in `DotAlgOfFinset`:
$E_i F_i - F_i E_i = \sum_\nu [\langle \nu, \alpha_i \rangle]_q \mathbf{1}_\nu$. -/
theorem eDivElem_mul_fDivElem_sub (hq : q - q⁻¹ ≠ 0) (i : Fin (m - 1)) :
    (eDivElem i 1 * fDivElem i 1 - fDivElem i 1 * eDivElem i 1 : DotAlgOfFinset K q P S) =
      ∑ ν : S, quantumInteger q (weightPairing ν.val i) • idemp ν := by
  simp only [eDivElem_eq_ofHoms, fDivElem_eq_ofHoms]
  rw [ofHoms_mul_ofHoms hS _ _ (· - 1 • simpleRoot i) fun k ν h ↦ DotUqGl.divF_eq_zero i 1 h,
    ofHoms_mul_ofHoms hS _ _ (· + 1 • simpleRoot i) fun k ν h ↦ DotUqGl.divE_eq_zero i 1 h,
    ← ofHoms_sub]
  funext ⟨l, k⟩
  rw [sum_apply, Finset.sum_eq_single k _ (by simp), smul_apply, ofHoms_apply]
  · by_cases hlk : l = k
    · subst hlk
      rw [DotUqGl.divF_comp_divE_self hq i (k := l.val) (l := l.val - 1 • simpleRoot i)
        (l' := l.val + 1 • simpleRoot i) (by rw [one_nsmul]) (by rw [one_nsmul])]
      simp [idemp]
    · have hl : l.val ≠ k.val := fun h ↦ hlk (Subtype.ext h)
      rw [DotUqGl.divE_eq_zero i 1 (l := l.val) fun h ↦ hl (by rw [h, sub_add_cancel]),
        DotUqGl.divF_eq_zero i 1 (l := l.val) fun h ↦ hl (by rw [h, add_sub_cancel_right])]
      simp [idemp, hlk]
  · intro ν _ hν
    simp [idemp, hν.symm]

end DotAlgOfFinset


end Elements

/-! ### The homomorphism and its surjectivity -/

section Hom

variable {K : Type u} [Field K] {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) {m : ℕ}
  (P : GlWeight m → Prop) (S : Finset (GlWeight m)) (c : ℤ)
  (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)

open DotAlgOfFinset in
/-- The $K$-algebra homomorphism from the presented algebra `DotAlgRing K u S` to the algebra
`DotAlgOfFinset K (u : K) P S` of morphisms of $\dot{U}(\mathfrak{gl}_m)$, for a weight block
`S = {ν | P ν ∧ weightSum ν = c}`. It sends $\mathbf{1}_\nu$, $E_i$ and $F_i$ to the elements of
the same names. -/
def dotAlgToOfFinset : DotAlgRing K u S →ₐ[K] DotAlgOfFinset K (u : K) P S :=
  DotAlgRing.liftWeight (u := u) (fun ν ↦ single ν ν (𝟙 _)) (fun i ↦ eDivElem i 1)
    (fun i ↦ fDivElem i 1) (fun _ hν ↦ single_eq_zero_of_notMem _ hν) single_id_mul_single_id
    sum_single_id
    (fun i ν ↦ by rw [← one_nsmul (simpleRoot i)]; exact eDivElem_mul_single_id i 1 ν)
    (fun i ν ↦ by rw [← one_nsmul (simpleRoot i)]; exact fDivElem_mul_single_id i 1 ν)
    (fun i ↦ by
      rw [eDivElem_mul_fDivElem_sub hS hq.sub_inv_ne_zero, ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun ν _ ↦ by
        rw [ringQInt_eq_quantumInteger u hq.sub_inv_ne_zero, single_id ν.property])
    (fun hij ↦ eDivElem_mul_fDivElem_of_ne hS hij 1 1)
    (fun hadj ↦ by
      rw [Units.val_inv_eq_inv_val, ← quantumInteger_two hq.sub_inv_ne_zero]
      exact eDivElem_one_serre hS hq hadj)
    (fun hadj ↦ by
      rw [Units.val_inv_eq_inv_val, ← quantumInteger_two hq.sub_inv_ne_zero]
      exact fDivElem_one_serre hS hq hadj)
    (fun hfar ↦ eDivElem_mul_eDivElem_comm hS hfar 1 1)
    (fun hfar ↦ fDivElem_mul_fDivElem_comm hS hfar 1 1)

/-- `dotAlgToOfFinset` sends $\mathbf{1}_\nu$ to $\mathbf{1}_\nu$. -/
@[simp]
theorem dotAlgToOfFinset_idemp (ν : S) :
    dotAlgToOfFinset hq P S c hS (DotAlgRing.idemp u ν) = DotAlgOfFinset.idemp ν := by
  rw [dotAlgToOfFinset, DotAlgRing.liftWeight_idemp, DotAlgOfFinset.single_id ν.property]

/-- `dotAlgToOfFinset` sends $E_i$ to $E_i$. -/
@[simp]
theorem dotAlgToOfFinset_genE (i : Fin (m - 1)) :
    dotAlgToOfFinset hq P S c hS (DotAlgRing.genE u i) = DotAlgOfFinset.eDivElem i 1 := by
  rw [dotAlgToOfFinset, DotAlgRing.liftWeight_genE]

/-- `dotAlgToOfFinset` sends $F_i$ to $F_i$. -/
@[simp]
theorem dotAlgToOfFinset_genF (i : Fin (m - 1)) :
    dotAlgToOfFinset hq P S c hS (DotAlgRing.genF u i) = DotAlgOfFinset.fDivElem i 1 := by
  rw [dotAlgToOfFinset, DotAlgRing.liftWeight_genF]

/-- `dotAlgToOfFinset` sends the divided power $E_i^{(r)}$ to $E_i^{(r)}$. -/
theorem dotAlgToOfFinset_eDiv (i : Fin (m - 1)) (r : ℕ) :
    dotAlgToOfFinset hq P S c hS (dotAlgEDiv i r) = DotAlgOfFinset.eDivElem i r := by
  induction r with
  | zero => rw [dotAlgEDiv_zero, map_one, DotAlgOfFinset.eDivElem_zero]
  | succ r ih =>
    apply smul_right_injective _ (quantumInteger_ne_zero hq (r := ((r + 1 : ℕ) : ℤ)) (by omega))
    dsimp only
    rw [← map_smul, ← genE_mul_dotAlgEDiv hq, map_mul, dotAlgToOfFinset_genE, ih,
      DotAlgOfFinset.eDivElem_one_mul_eDivElem hS hq]

/-- `dotAlgToOfFinset` sends the divided power $F_i^{(r)}$ to $F_i^{(r)}$. -/
theorem dotAlgToOfFinset_fDiv (i : Fin (m - 1)) (r : ℕ) :
    dotAlgToOfFinset hq P S c hS (dotAlgFDiv i r) = DotAlgOfFinset.fDivElem i r := by
  induction r with
  | zero => rw [dotAlgFDiv_zero, map_one, DotAlgOfFinset.fDivElem_zero]
  | succ r ih =>
    apply smul_right_injective _ (quantumInteger_ne_zero hq (r := ((r + 1 : ℕ) : ℤ)) (by omega))
    dsimp only
    rw [← map_smul, ← dotAlgFDiv_mul_genF hq, map_mul, dotAlgToOfFinset_genF, ih,
      DotAlgOfFinset.fDivElem_mul_fDivElem_one hS hq]

open DotAlgOfFinset in
/-- Every single entry given by a morphism of $\dot{U}(\mathfrak{gl}_m)$ is in the image of
`dotAlgToOfFinset`: such morphisms are generated by the $E_i^{(r)} \mathbf{1}_{\underline{k}}$ and
$F_i^{(r)} \mathbf{1}_{\underline{k}}$. -/
private theorem single_map_mem_range {X Y : FreeDotUqGl K m} (f : X ⟶ Y) :
    single X.weight Y.weight
        ((toDotSubQuot K (u : K) m P).map ((toDotUqGl K (u : K) m).map f)) ∈
      (dotAlgToOfFinset hq P S c hS).range := by
  induction f using FreeDotUqGl.hom_induction with
  | zero => rw [Functor.map_zero, Functor.map_zero, single_zero]; exact zero_mem _
  | add hf hg => rw [Functor.map_add, Functor.map_add, single_add]; exact add_mem hf hg
  | smul a hf =>
    rw [Functor.map_smul, Functor.map_smul, single_smul]
    exact Subalgebra.smul_mem _ hf a
  | id k =>
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    by_cases hk : k ∈ S
    · rw [single_id hk]
      exact ⟨_, dotAlgToOfFinset_idemp hq P S c hS ⟨k, hk⟩⟩
    · rw [single_eq_zero_of_notMem _ hk]
      exact zero_mem _
  | comp_divE i r k l f hf =>
    rw [Functor.map_comp, Functor.map_comp, DotUqGl.toDotUqGl_map_divE]
    by_cases hl : l = k + r • simpleRoot i
    · rw [← ofHoms_mul_single hS (DotUqGl.divE i r) _
        fun ν hν ↦ DotUqGl.divE_eq_zero i r (hl ▸ hν)]
      exact mul_mem ⟨_, dotAlgToOfFinset_eDiv hq P S c hS i r⟩ hf
    · rw [DotUqGl.divE_eq_zero i r hl, Functor.map_zero, Limits.comp_zero, single_zero]
      exact zero_mem _
  | comp_divF i r k l f hf =>
    rw [Functor.map_comp, Functor.map_comp, DotUqGl.toDotUqGl_map_divF]
    by_cases hl : l = k - r • simpleRoot i
    · rw [← ofHoms_mul_single hS (DotUqGl.divF i r) _
        fun ν hν ↦ DotUqGl.divF_eq_zero i r (hl ▸ hν)]
      exact mul_mem ⟨_, dotAlgToOfFinset_fDiv hq P S c hS i r⟩ hf
    · rw [DotUqGl.divF_eq_zero i r hl, Functor.map_zero, Limits.comp_zero, single_zero]
      exact zero_mem _

open DotAlgOfFinset in
/-- `dotAlgToOfFinset` is surjective: every entry of an element of `DotAlgOfFinset` is the image
of a morphism of $\dot{U}(\mathfrak{gl}_m)$, hence of a linear combination of composites of the
generators. -/
theorem dotAlgToOfFinset_surjective : Function.Surjective (dotAlgToOfFinset hq P S c hS) := by
  intro a
  rw [← AlgHom.mem_range, eq_sum_single a]
  refine sum_mem fun l _ ↦ sum_mem fun k _ ↦ ?_
  obtain ⟨f₁, hf₁⟩ := (toDotSubQuot K (u : K) m P).map_surjective (a (l, k))
  obtain ⟨f₀, rfl⟩ := (toDotUqGl K (u : K) m).map_surjective f₁
  rw [← hf₁]
  exact single_map_mem_range hq P S c hS f₀

end Hom

end Papers.arxiv_1210_6437
