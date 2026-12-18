/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.SpiderSwap
public import Papers.arxiv_1210_6437.SpiderPrepend

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ladder Webs and Padding by $0$- and $n$-Strands

Supporting material for **Theorem 5.3.1 (`thm:laddering`)** of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`, §5.3).

* `IsLadderWeb K q n k l f` says that the morphism `f` between the tensor products of upward
  strands labelled by `k` and `l` is a linear combination of composites of the ladder rungs
  `spiderTensorRungE` and `spiderTensorRungF`. The tuples `k` and `l` may be indexed by
  different (necessarily equal) lengths, so no identification of index types is ever needed.
* `pad0n n a b k` is the tuple `k` with `a` strands labelled $0$ and `b` strands labelled $n$
  put in front, and `padIso` is the isomorphism deleting these strands.
* The isomorphisms moving a $0$- or an $n$-strand past another strand, and the isomorphisms
  comparing the paddings of `k` and of `k` with further strands attached, are ladder webs.
* `IsLadderImage K q n k l f` says that `f` is the image under `ladderToSpider` of a morphism of
  `LadderCat`, and `IsLadderWeb.isLadderImage` shows that every ladder web is such an image.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### Objects isomorphic to the unit -/

section UnitObject

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} (e : A ≅ 𝟙_ C)

/-- Deleting an object isomorphic to the unit from the front of a tensor product is natural. -/
theorem unitElim_naturality {X Y : C} (f : X ⟶ Y) :
    A ◁ f ≫ (e.hom ▷ Y ≫ (λ_ Y).hom) = (e.hom ▷ X ≫ (λ_ X).hom) ≫ f := by
  rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

/-- Deleting an object isomorphic to the unit from the front of a tensor product, as a
conjugation. -/
theorem unitElim_conj {X Y : C} (f : X ⟶ Y) :
    (e.hom ▷ X ≫ (λ_ X).hom) ≫ f ≫ ((λ_ Y).inv ≫ e.inv ▷ Y) = A ◁ f := by
  rw [← Category.assoc, ← unitElim_naturality]
  simp

/-- Deleting an object isomorphic to the unit from the front of a tensor product of two
objects deletes it from the front of the first factor. -/
theorem unitElim_tensor (X Y : C) :
    e.hom ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom = (α_ A X Y).inv ≫ (e.hom ▷ X ≫ (λ_ X).hom) ▷ Y := by
  simp

/-- The isomorphism moving an object isomorphic to the unit past the next tensor factor. -/
@[expose]
def unitHeadSwapIso (X T : C) : A ⊗ (X ⊗ T) ≅ X ⊗ (A ⊗ T) :=
  (α_ A X T).symm ≪≫ whiskerRightIso (unitSwapIso e X) T ≪≫ α_ X A T

/-- Moving an object isomorphic to the unit past the next tensor factor and then deleting it
is deleting it. -/
theorem unitHeadSwapIso_hom_elim (X T : C) :
    (unitHeadSwapIso e X T).hom ≫ X ◁ (e.hom ▷ T ≫ (λ_ T).hom) =
      e.hom ▷ (X ⊗ T) ≫ (λ_ (X ⊗ T)).hom := by
  simp [unitHeadSwapIso, unitSwapIso]

/-- One step of the coherence between moving a strand past objects isomorphic to the unit and
deleting these objects. -/
theorem unitElim_slide_step {X P Q R : C} {τ : P ⟶ X ⊗ Q} {d : Q ⟶ R} {d' : P ⟶ X ⊗ R}
    (h : τ ≫ X ◁ d = d') :
    (A ◁ τ ≫ (unitHeadSwapIso e X Q).hom) ≫ X ◁ ((e.hom ▷ Q ≫ (λ_ Q).hom) ≫ d) =
      (e.hom ▷ P ≫ (λ_ P).hom) ≫ d' := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hnat := unitElim_naturality e τ
  simp only [Category.assoc] at hnat
  have hsw := unitHeadSwapIso_hom_elim e X Q
  simp only [MonoidalCategory.whiskerLeft_comp] at hsw
  rw [← h, reassoc_of% hsw, reassoc_of% hnat]

/-- One step of the coherence between deleting objects isomorphic to the unit and
reassociating a tensor product. -/
theorem unitElim_prepend_step {P Q R X X' Y : C} {ψ : P ⟶ Q} {d : Q ⟶ R} {r : R ⟶ X ⊗ Y}
    {r' : P ⟶ X' ⊗ Y} {d' : X' ⟶ X} (h : ψ ≫ d ≫ r = r' ≫ d' ▷ Y) :
    A ◁ ψ ≫ ((e.hom ▷ Q ≫ (λ_ Q).hom) ≫ d) ≫ r =
      (A ◁ r' ≫ (α_ A X' Y).inv) ≫ ((e.hom ▷ X' ≫ (λ_ X').hom) ≫ d') ▷ Y := by
  calc A ◁ ψ ≫ ((e.hom ▷ Q ≫ (λ_ Q).hom) ≫ d) ≫ r
      = (A ◁ ψ ≫ (e.hom ▷ Q ≫ (λ_ Q).hom)) ≫ d ≫ r := by simp only [Category.assoc]
    _ = (e.hom ▷ P ≫ (λ_ P).hom) ≫ r' ≫ d' ▷ Y := by
      rw [unitElim_naturality, Category.assoc, h]
    _ = (A ◁ r' ≫ (e.hom ▷ (X' ⊗ Y) ≫ (λ_ (X' ⊗ Y)).hom)) ≫ d' ▷ Y := by
      rw [unitElim_naturality]
      simp only [Category.assoc]
    _ = _ := by
      rw [unitElim_tensor]
      simp only [comp_whiskerRight, Category.assoc]

end UnitObject

/-- Combining two coherences of slides with deletions. -/
theorem slide_combine {C : Type*} [Category* C] [MonoidalCategory C] {X P Q S T U V : C}
    (a : P ⟶ Q) {τ₁ : Q ⟶ X ⊗ U} (b : S ≅ X ⊗ U) {τ₂ : S ⟶ X ⊗ T} {d : T ⟶ U} {d₂ : U ⟶ V}
    {e : Q ⟶ X ⊗ V} (h₂ : τ₂ ≫ X ◁ d = b.hom) (h₁ : τ₁ ≫ X ◁ d₂ = e) :
    ((a ≫ τ₁ ≫ b.inv) ≫ τ₂) ≫ X ◁ (d ≫ d₂) = a ≫ e := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h₂, Iso.inv_hom_id_assoc, h₁]

/-- Combining a coherence of a slide with a naturality square. -/
theorem slide_natural_combine {C : Type*} [Category* C] {P Q R S T U : C} {τ : P ⟶ Q}
    {w : Q ⟶ R} {a : Q ⟶ S} {b : S ⟶ T} {a' : R ⟶ T} (c : T ⟶ U) {d : P ⟶ R}
    (h : τ ≫ w = d) (hnat : w ≫ a' = a ≫ b) : τ ≫ a ≫ (b ≫ c) = d ≫ (a' ≫ c) := by
  rw [← h, Category.assoc, reassoc_of% hnat]

/-- Combining two coherences of reassociations with deletions. -/
theorem prepend_combine {C : Type*} [Category* C] [MonoidalCategory C]
    {P Q R S T W X X' X'' Y : C} {ψ₂ : P ⟶ Q} {a : Q ⟶ R} {ψ₁ : R ⟶ S} (b : W ≅ S)
    {d : S ⟶ T} {r : T ⟶ X ⊗ Y} {r₁ : R ⟶ X' ⊗ Y} {d₁ : X' ⟶ X} {r₂ : P ⟶ X'' ⊗ Y}
    {d₂ : X'' ⟶ X'} (h₁ : ψ₁ ≫ d ≫ r = r₁ ≫ d₁ ▷ Y) (h₂ : ψ₂ ≫ a ≫ r₁ = r₂ ≫ d₂ ▷ Y) :
    (ψ₂ ≫ a ≫ ψ₁ ≫ b.inv) ≫ (b.hom ≫ d) ≫ r = r₂ ≫ (d₂ ≫ d₁) ▷ Y := by
  simp only [Category.assoc, comp_whiskerRight, Iso.inv_hom_id_assoc]
  rw [h₁, reassoc_of% h₂]

/-- Reassociating a conjugate of a conjugate. -/
theorem conj_assoc {C : Type*} [Category* C] {A B D E F G : C} (a : A ⟶ B) (b : B ⟶ D)
    (h : D ⟶ E) (c : E ⟶ F) (d : F ⟶ G) :
    a ≫ (b ≫ h ≫ c) ≫ d = (a ≫ b) ≫ h ≫ (c ≫ d) := by
  simp only [Category.assoc]

variable {K : Type u} [Field K] {q : K}

/-! ### Padding by $0$- and $n$-strands -/

/-- Prepend `a` zero-strands on the left of `k`. -/
@[expose] def padZero : ∀ (a : ℕ) {m : ℕ}, (Fin m → ℕ) → (Fin (m + a) → ℕ)
  | 0, _, k => k
  | a + 1, _, k => finCons 0 (padZero a k)

/-- Prepend `b` top (`n`)-strands on the left of `k`. -/
@[expose] def padTop (n : ℕ) : ∀ (b : ℕ) {m : ℕ}, (Fin m → ℕ) → (Fin (m + b) → ℕ)
  | 0, _, k => k
  | b + 1, _, k => finCons n (padTop n b k)

/-- Left-pad `k` with `a` zero-strands followed by `b` `n`-strands (`0^a, n^b, k`). -/
@[expose] def pad0n (n : ℕ) (a b : ℕ) {m : ℕ} (k : Fin m → ℕ) : Fin ((m + b) + a) → ℕ :=
  padZero a (padTop n b k)

/-- Padding by $0$-strands keeps the labels in $[0, n]$. -/
theorem padZero_le {n m : ℕ} :
    ∀ (a : ℕ) {k : Fin m → ℕ}, (∀ i, k i ≤ n) → ∀ i, padZero a k i ≤ n
  | 0, _, hk => hk
  | a + 1, _, hk => fun ⟨i, hi⟩ ↦ by
    cases i with
    | zero => exact Nat.zero_le n
    | succ i' => exact padZero_le a hk ⟨i', Nat.lt_of_succ_lt_succ hi⟩

/-- Padding by $n$-strands keeps the labels in $[0, n]$. -/
theorem padTop_le {n m : ℕ} :
    ∀ (b : ℕ) {k : Fin m → ℕ}, (∀ i, k i ≤ n) → ∀ i, padTop n b k i ≤ n
  | 0, _, hk => hk
  | b + 1, _, hk => fun ⟨i, hi⟩ ↦ by
    cases i with
    | zero => exact le_rfl
    | succ i' => exact padTop_le b hk ⟨i', Nat.lt_of_succ_lt_succ hi⟩

/-- Padding by $0$- and $n$-strands keeps the labels in $[0, n]$. -/
theorem pad0n_le {n m : ℕ} (a b : ℕ) {k : Fin m → ℕ} (hk : ∀ i, k i ≤ n) :
    ∀ i, pad0n n a b k i ≤ n :=
  padZero_le a (padTop_le b hk)

/-- Padding by $0$-strands does not change the sum of the labels. -/
theorem sum_padZero :
    ∀ (a : ℕ) {m : ℕ} (k : Fin m → ℕ), ∑ i : Fin (m + a), padZero a k i = ∑ i : Fin m, k i
  | 0, _, _ => rfl
  | a + 1, m, k => by
    -- Unfold `padZero` and reassociate `Fin (m + (a + 1))` as `Fin ((m + a) + 1)`.
    change ∑ i : Fin ((m + a) + 1), finCons 0 (padZero a k) i = ∑ i : Fin m, k i
    rw [Fin.sum_univ_succ (n := m + a)]
    simp only [finCons_zero, finCons_succ, zero_add]
    exact sum_padZero a k

/-- Padding by `b` strands labelled $n$ adds $bn$ to the sum of the labels. -/
theorem sum_padTop (n : ℕ) :
    ∀ (b : ℕ) {m : ℕ} (k : Fin m → ℕ),
      ∑ i : Fin (m + b), padTop n b k i = b * n + ∑ i : Fin m, k i
  | 0, _, _ => by simp [padTop]
  | b + 1, m, k => by
    -- Unfold `padTop` and reassociate `Fin (m + (b + 1))` as `Fin ((m + b) + 1)`.
    change ∑ i : Fin ((m + b) + 1), finCons n (padTop n b k) i = _
    rw [Fin.sum_univ_succ (n := m + b)]
    simp only [finCons_zero, finCons_succ]
    rw [sum_padTop n b k]; ring

/-- Padding by `a` strands labelled $0$ and `b` strands labelled $n$ adds $bn$ to the sum of
the labels. -/
theorem sum_pad0n (n : ℕ) (a b : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    ∑ i : Fin ((m + b) + a), pad0n n a b k i = b * n + ∑ i : Fin m, k i := by
  rw [pad0n, sum_padZero, sum_padTop]

/-- A tuple has labels in $[0, n]$ if its padding by $0$-strands does. -/
theorem le_of_padZero_le {n m : ℕ} :
    ∀ (a : ℕ) {k : Fin m → ℕ}, (∀ i, padZero a k i ≤ n) → ∀ j, k j ≤ n
  | 0, _, h => h
  | a + 1, _, h => le_of_padZero_le a fun i ↦ h i.succ

/-- A tuple has labels in $[0, n]$ if its padding by $n$-strands does. -/
theorem le_of_padTop_le {n m : ℕ} :
    ∀ (b : ℕ) {k : Fin m → ℕ}, (∀ i, padTop n b k i ≤ n) → ∀ j, k j ≤ n
  | 0, _, h => h
  | b + 1, _, h => le_of_padTop_le b fun i ↦ h i.succ

/-- A tuple has labels in $[0, n]$ if its padding by $0$- and $n$-strands does. -/
theorem le_of_pad0n_le {n m : ℕ} (a b : ℕ) {k : Fin m → ℕ} (h : ∀ i, pad0n n a b k i ≤ n) :
    ∀ j, k j ≤ n :=
  le_of_padTop_le b (le_of_padZero_le a h)

/-- Putting a label in $[0, n]$ in front of a tuple with labels in $[0, n]$ gives such a tuple. -/
theorem finCons_le {n m : ℕ} {a : ℕ} {k : Fin m → ℕ} (ha : a ≤ n) (hk : ∀ j, k j ≤ n) :
    ∀ j, finCons a k j ≤ n := fun ⟨j, hj⟩ ↦ by
  cases j with
  | zero => exact ha
  | succ j' => exact hk ⟨j', Nat.lt_of_succ_lt_succ hj⟩

/-- The isomorphism deleting a leading $0$-strand (`arXiv:1210.6437v4`, §2.1). -/
@[expose]
def elimZeroIso (K : Type u) [Field K] (q : K) (n : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    spiderUpTensor K q n (finCons 0 k) ≅ spiderUpTensor K q n k :=
  whiskerRightIso (Spider.strandZeroIso K q n) (spiderUpTensor K q n k) ≪≫
    λ_ (spiderUpTensor K q n k)

/-- The isomorphism deleting a leading $n$-strand (`arXiv:1210.6437v4`, §2.1). -/
@[expose]
def elimTopIso (K : Type u) [Field K] (q : K) (n : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    spiderUpTensor K q n (finCons n k) ≅ spiderUpTensor K q n k :=
  whiskerRightIso (Spider.strandTopIso K q n) (spiderUpTensor K q n k) ≪≫
    λ_ (spiderUpTensor K q n k)

/-- The isomorphism deleting `a` leading $0$-strands (`arXiv:1210.6437v4`, §2.1). -/
@[expose]
def padZeroIso (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ (a : ℕ) {m : ℕ} (k : Fin m → ℕ),
      spiderUpTensor K q n (padZero a k) ≅ spiderUpTensor K q n k
  | 0, _, k => Iso.refl (spiderUpTensor K q n k)
  | a + 1, _, k => elimZeroIso K q n (padZero a k) ≪≫ padZeroIso K q n a k

/-- The isomorphism deleting `b` leading $n$-strands (`arXiv:1210.6437v4`, §2.1). -/
@[expose]
def padTopIso (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ (b : ℕ) {m : ℕ} (k : Fin m → ℕ),
      spiderUpTensor K q n (padTop n b k) ≅ spiderUpTensor K q n k
  | 0, _, k => Iso.refl (spiderUpTensor K q n k)
  | b + 1, _, k => elimTopIso K q n (padTop n b k) ≪≫ padTopIso K q n b k

/-- The isomorphism deleting `a` leading $0$-strands and `b` leading $n$-strands
(`arXiv:1210.6437v4`, §2.1). -/
@[expose]
def padIso (K : Type u) [Field K] (q : K) (n : ℕ) (a b : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    spiderUpTensor K q n (pad0n n a b k) ≅ spiderUpTensor K q n k :=
  padZeroIso K q n a (padTop n b k) ≪≫ padTopIso K q n b k

/-- Deleting a leading $0$-strand is natural. -/
theorem elimZeroIso_natural {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    (f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) :
    Spider.strandObj K q n 0 ◁ f ≫ (elimZeroIso K q n l).hom = (elimZeroIso K q n k).hom ≫ f :=
  unitElim_naturality (Spider.strandZeroIso K q n) f

/-- Deleting a leading $n$-strand is natural. -/
theorem elimTopIso_natural {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    (f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) :
    Spider.strandObj K q n n ◁ f ≫ (elimTopIso K q n l).hom = (elimTopIso K q n k).hom ≫ f :=
  unitElim_naturality (Spider.strandTopIso K q n) f

/-- Conjugating by the deletion of a leading $0$-strand is tensoring with a $0$-strand. -/
theorem elimZeroIso_conj {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    (f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) :
    (elimZeroIso K q n k).hom ≫ f ≫ (elimZeroIso K q n l).inv = Spider.strandObj K q n 0 ◁ f :=
  unitElim_conj (Spider.strandZeroIso K q n) f

/-- Conjugating by the deletion of a leading $n$-strand is tensoring with an $n$-strand. -/
theorem elimTopIso_conj {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    (f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) :
    (elimTopIso K q n k).hom ≫ f ≫ (elimTopIso K q n l).inv = Spider.strandObj K q n n ◁ f :=
  unitElim_conj (Spider.strandTopIso K q n) f

/-! ### Tuples with the same entries -/

/-- Tuples with the same list of entries have the same length. -/
theorem length_eq_of_ofFn_eq {m m' : ℕ} {k : Fin m → ℕ} {k' : Fin m' → ℕ}
    (h : List.ofFn k = List.ofFn k') : m = m' := by
  simpa using congrArg List.length h

/-- The tensor products of upward strands labelled by two tuples with the same list of
entries are isomorphic. The tuples may be indexed by different (necessarily equal) lengths. -/
def spiderUpTensorCongr {n m m' : ℕ} {k : Fin m → ℕ} {k' : Fin m' → ℕ}
    (h : List.ofFn k = List.ofFn k') : spiderUpTensor K q n k ≅ spiderUpTensor K q n k' :=
  eqToIso (by
    obtain rfl := length_eq_of_ofFn_eq h
    rw [List.ofFn_injective h])

/-- The identification of tuples with the same entries is the canonical morphism between equal
objects. -/
theorem spiderUpTensorCongr_hom_eq {n m m' : ℕ} {k : Fin m → ℕ} {k' : Fin m' → ℕ}
    (h : List.ofFn k = List.ofFn k') (h' : spiderUpTensor K q n k = spiderUpTensor K q n k') :
    (spiderUpTensorCongr (K := K) (q := q) (n := n) h).hom = eqToHom h' := by
  simp [spiderUpTensorCongr]

/-- The identification of a tuple with itself is the identity. -/
@[simp]
theorem spiderUpTensorCongr_refl {n m : ℕ} {k : Fin m → ℕ} (h : List.ofFn k = List.ofFn k) :
    spiderUpTensorCongr (K := K) (q := q) (n := n) h = Iso.refl _ := by
  simp [spiderUpTensorCongr]

/-- The identifications of tuples with the same entries compose. -/
theorem spiderUpTensorCongr_trans {n m m' m'' : ℕ} {k : Fin m → ℕ} {k' : Fin m' → ℕ}
    {k'' : Fin m'' → ℕ} (h : List.ofFn k = List.ofFn k') (h' : List.ofFn k' = List.ofFn k'') :
    spiderUpTensorCongr (K := K) (q := q) (n := n) h ≪≫ spiderUpTensorCongr h' =
      spiderUpTensorCongr (h.trans h') := by
  simp [spiderUpTensorCongr]

/-- The inverse of the identification of tuples with the same entries. -/
theorem spiderUpTensorCongr_symm {n m m' : ℕ} {k : Fin m → ℕ} {k' : Fin m' → ℕ}
    (h : List.ofFn k = List.ofFn k') :
    (spiderUpTensorCongr (K := K) (q := q) (n := n) h).symm = spiderUpTensorCongr h.symm := by
  ext
  simp [spiderUpTensorCongr]

/-! ### Ladder webs -/

/-- A morphism between tensor products of upward strands is a *ladder web* if it is a linear
combination of composites of the ladder rungs $E_p^{(r)}$ and $F_p^{(r)}$ between tuples with
entries in $[0, n]$ (`arXiv:1210.6437v4`, §5.1). -/
inductive IsLadderWeb (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ {M₁ M₂ : ℕ} (k : Fin M₁ → ℕ) (l : Fin M₂ → ℕ),
      (spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) → Prop
  | id {M : ℕ} (k : Fin M → ℕ) (hk : ∀ j, k j ≤ n) : IsLadderWeb K q n k k (𝟙 _)
  | rungE {M : ℕ} (p : Fin (M - 1)) (r : ℕ) (k l : Fin M → ℕ) (hk : ∀ j, k j ≤ n)
      (hl : ∀ j, l j ≤ n) : IsLadderWeb K q n k l (spiderTensorRungE K q n p r k l)
  | rungF {M : ℕ} (p : Fin (M - 1)) (r : ℕ) (k l : Fin M → ℕ) (hk : ∀ j, k j ≤ n)
      (hl : ∀ j, l j ≤ n) : IsLadderWeb K q n k l (spiderTensorRungF K q n p r k l)
  | comp {M₁ M₂ M₃ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ} {t : Fin M₃ → ℕ}
      {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
      {g : spiderUpTensor K q n l ⟶ spiderUpTensor K q n t} :
      IsLadderWeb K q n k l f → IsLadderWeb K q n l t g → IsLadderWeb K q n k t (f ≫ g)
  | zero {M₁ M₂ : ℕ} (k : Fin M₁ → ℕ) (l : Fin M₂ → ℕ) (hM : M₁ = M₂) (hk : ∀ j, k j ≤ n)
      (hl : ∀ j, l j ≤ n) : IsLadderWeb K q n k l 0
  | add {M₁ M₂ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ}
      {f g : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} :
      IsLadderWeb K q n k l f → IsLadderWeb K q n k l g → IsLadderWeb K q n k l (f + g)
  | smul {M₁ M₂ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ} (c : K)
      {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} :
      IsLadderWeb K q n k l f → IsLadderWeb K q n k l (c • f)

namespace IsLadderWeb

variable {n : ℕ}

/-- A morphism equal to a ladder web is a ladder web. -/
theorem of_eq {M₁ M₂ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ}
    {f g : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (h : IsLadderWeb K q n k l f)
    (e : f = g) : IsLadderWeb K q n k l g := by
  subst e
  exact h

/-- The source and the target of a ladder web have the same number of strands. -/
theorem length_eq {M₁ M₂ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (h : IsLadderWeb K q n k l f) :
    M₁ = M₂ := by
  induction h with
  | id | rungE | rungF => rfl
  | zero _ _ hM _ _ => exact hM
  | comp _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add _ _ ih _ => exact ih
  | smul _ _ ih => exact ih

/-- The labels of the source of a ladder web lie in $[0, n]$. -/
theorem le_left {M₁ M₂ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (h : IsLadderWeb K q n k l f) :
    ∀ j, k j ≤ n := by
  induction h with
  | id _ hk | rungE _ _ _ _ hk _ | rungF _ _ _ _ hk _ | zero _ _ _ hk _ => exact hk
  | comp _ _ ih _ => exact ih
  | add _ _ ih _ => exact ih
  | smul _ _ ih => exact ih

/-- The labels of the target of a ladder web lie in $[0, n]$. -/
theorem le_right {M₁ M₂ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (h : IsLadderWeb K q n k l f) :
    ∀ j, l j ≤ n := by
  induction h with
  | id _ hk => exact hk
  | rungE _ _ _ _ _ hl | rungF _ _ _ _ _ hl | zero _ _ _ _ hl => exact hl
  | comp _ _ _ ih => exact ih
  | add _ _ ih _ => exact ih
  | smul _ _ ih => exact ih

/-- Ladder webs are closed under tensoring on the left with an upward strand. -/
theorem whiskerLeft {a : ℕ} (ha : a ≤ n) {M₁ M₂ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (h : IsLadderWeb K q n k l f) :
    IsLadderWeb K q n (finCons a k) (finCons a l) (Spider.strandObj K q n a ◁ f) := by
  induction h with
  | id k hk =>
    exact (IsLadderWeb.id _ (finCons_le ha hk)).of_eq (MonoidalCategory.whiskerLeft_id _ _).symm
  | @rungE M p r k l hk hl =>
    obtain _ | M := M
    · exact p.elim0
    · exact (IsLadderWeb.rungE ⟨p.val + 1, by omega⟩ r _ _ (finCons_le ha hk)
        (finCons_le ha hl)).of_eq (spiderTensorRungE_finCons_succ r a k l p.val (by omega))
  | @rungF M p r k l hk hl =>
    obtain _ | M := M
    · exact p.elim0
    · exact (IsLadderWeb.rungF ⟨p.val + 1, by omega⟩ r _ _ (finCons_le ha hk)
        (finCons_le ha hl)).of_eq (spiderTensorRungF_finCons_succ r a k l p.val (by omega))
  | comp _ _ ih₁ ih₂ =>
    exact (ih₁.comp ih₂).of_eq (MonoidalCategory.whiskerLeft_comp _ _ _).symm
  | zero k l hM hk hl =>
    exact (IsLadderWeb.zero _ _ (congrArg (· + 1) hM) (finCons_le ha hk)
      (finCons_le ha hl)).of_eq (MonoidalPreadditive.whiskerLeft_zero).symm
  | add _ _ ih₁ ih₂ =>
    exact (ih₁.add ih₂).of_eq (MonoidalPreadditive.whiskerLeft_add _ _).symm
  | smul c _ ih =>
    exact (ih.smul c).of_eq (MonoidalLinear.whiskerLeft_smul _ _ _).symm

/-- Ladder webs are closed under tensoring on the right with a tensor product of upward
strands. -/
theorem whiskerRight {m : ℕ} {c : Fin m → ℕ} (hc : ∀ j, c j ≤ n) {M₁ M₂ : ℕ}
    {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ} {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    (h : IsLadderWeb K q n k l f) :
    IsLadderWeb K q n (finPrepend k c) (finPrepend l c)
      ((spiderUpTensorPrependIso K q n k c).hom ≫ f ▷ spiderUpTensor K q n c ≫
        (spiderUpTensorPrependIso K q n l c).inv) := by
  induction h with
  | id k hk => exact (IsLadderWeb.id _ (finPrepend_le hk hc)).of_eq (by simp)
  | rungE p r k l hk hl =>
    refine (IsLadderWeb.rungE ⟨p.val, by omega⟩ r _ _ (finPrepend_le hk hc)
      (finPrepend_le hl hc)).of_eq ?_
    rw [← Category.assoc, ← spiderTensorRungE_finPrepend_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  | rungF p r k l hk hl =>
    refine (IsLadderWeb.rungF ⟨p.val, by omega⟩ r _ _ (finPrepend_le hk hc)
      (finPrepend_le hl hc)).of_eq ?_
    rw [← Category.assoc, ← spiderTensorRungF_finPrepend_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  | comp _ _ ih₁ ih₂ => exact (ih₁.comp ih₂).of_eq (by simp)
  | zero k l hM hk hl =>
    exact (IsLadderWeb.zero _ _ (congrArg (m + ·) hM) (finPrepend_le hk hc)
      (finPrepend_le hl hc)).of_eq (by simp)
  | add _ _ ih₁ ih₂ => exact (ih₁.add ih₂).of_eq (by simp)
  | smul c _ ih => exact (ih.smul c).of_eq (by simp)

/-- The isomorphism between the tensor products labelled by two tuples with the same entries
is a ladder web. -/
theorem congr_hom {m m' : ℕ} {k : Fin m → ℕ} {k' : Fin m' → ℕ}
    (h : List.ofFn k = List.ofFn k') (hk : ∀ j, k j ≤ n) :
    IsLadderWeb K q n k k' (spiderUpTensorCongr h).hom := by
  obtain rfl := length_eq_of_ofFn_eq h
  obtain rfl := List.ofFn_injective h
  exact (IsLadderWeb.id k hk).of_eq (by simp)

private theorem sum_natWeightSubR : ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r : ℕ),
    r ≤ k ⟨p.val, by omega⟩ → ∑ j, natWeightSubR k p r j = ∑ j, k j
  | 0, _, p, _, _ => p.elim0
  | 1, _, p, _, _ => p.elim0
  | m + 2, k, ⟨0, _⟩, r, h => by
    have h0 : r ≤ k 0 := h
    -- Unfold `natWeightSubR` at the first position.
    rw [natWeightSubR_mk_zero]
    simp only [Fin.sum_univ_succ, finCons_zero, finCons_succ, Fin.succ_zero_eq_one]
    omega
  | m + 2, k, ⟨i + 1, hi⟩, r, h => by
    -- Unfold `natWeightSubR` at a later position.
    rw [natWeightSubR_mk_succ]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := k)]
    simp only [finCons_zero, finCons_succ]
    rw [sum_natWeightSubR (fun j ↦ k j.succ) ⟨i, by omega⟩ r h]

private theorem sum_natWeightAddR : ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r : ℕ),
    r ≤ k ⟨p.val + 1, by omega⟩ → ∑ j, natWeightAddR k p r j = ∑ j, k j
  | 0, _, p, _, _ => p.elim0
  | 1, _, p, _, _ => p.elim0
  | m + 2, k, ⟨0, _⟩, r, h => by
    have h0 : r ≤ k 1 := h
    -- Unfold `natWeightAddR` at the first position.
    rw [natWeightAddR_mk_zero]
    simp only [Fin.sum_univ_succ, finCons_zero, finCons_succ, Fin.succ_zero_eq_one]
    omega
  | m + 2, k, ⟨i + 1, hi⟩, r, h => by
    -- Unfold `natWeightAddR` at a later position.
    rw [natWeightAddR_mk_succ]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := k)]
    simp only [finCons_zero, finCons_succ]
    rw [sum_natWeightAddR (fun j ↦ k j.succ) ⟨i, by omega⟩ r h]

/-- A nonzero ladder web preserves the sum of the labels (`arXiv:1210.6437v4`, §5.1). -/
theorem eq_zero_or_sum_eq {M₁ M₂ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (h : IsLadderWeb K q n k l f) :
    f = 0 ∨ ∑ j, k j = ∑ j, l j := by
  induction h with
  | id => exact .inr rfl
  | rungE p r k l hk hl =>
    by_cases hc : l = natWeightSubR k p r ∧ r ≤ k ⟨p.val, by omega⟩ ∧
        k ⟨p.val, by omega⟩ ≤ n ∧ k ⟨p.val + 1, by omega⟩ + r ≤ n
    · obtain ⟨rfl, hr, -, -⟩ := hc
      exact .inr (sum_natWeightSubR k p r hr).symm
    · exact .inl (spiderTensorRungE_eq_zero p r hc)
  | rungF p r k l hk hl =>
    by_cases hc : l = natWeightAddR k p r ∧ r ≤ k ⟨p.val + 1, by omega⟩ ∧
        k ⟨p.val, by omega⟩ + r ≤ n ∧ k ⟨p.val + 1, by omega⟩ ≤ n
    · obtain ⟨rfl, hr, -, -⟩ := hc
      exact .inr (sum_natWeightAddR k p r hr).symm
    · exact .inl (spiderTensorRungF_eq_zero p r hc)
  | comp _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h₁
    · exact .inl Limits.zero_comp
    · rcases ih₂ with rfl | h₂
      · exact .inl Limits.comp_zero
      · exact .inr (h₁.trans h₂)
  | zero => exact .inl rfl
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h₁
    · rcases ih₂ with rfl | h₂
      · exact .inl (add_zero 0)
      · exact .inr h₂
    · exact .inr h₁
  | smul c _ ih =>
    rcases ih with rfl | h
    · exact .inl (smul_zero c)
    · exact .inr h

end IsLadderWeb

/-! ### Images of ladders -/

/-- A morphism `f : k₁⁺ ⊗ ⋯ ⊗ k_M⁺ ⟶ l₁⁺ ⊗ ⋯ ⊗ l_M⁺` of `Spider K q n` *comes from the ladder
category* if it is the image under `ladderToSpider K q M n` of a morphism `E` of
$\mathrm{Lad}_M^n$ from $\underline{k}$ to $\underline{l}$ (`arXiv:1210.6437v4`, §5.2). The
predicate is defined for tuples indexed by arbitrary lengths `M₁` and `M₂`, and holds only when
they agree. -/
inductive IsLadderImage (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ {M₁ M₂ : ℕ} (k : Fin M₁ → ℕ) (l : Fin M₂ → ℕ),
      (spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) → Prop
  | intro {M : ℕ} {k l : Fin M → ℕ} (hk : IsNBounded n (natToGlWeight k))
      (hl : IsNBounded n (natToGlWeight l))
      (E : LadderCat.ofWeight (natToGlWeight k) hk ⟶
        (LadderCat.ofWeight (natToGlWeight l) hl : LadderCat K M n)) :
      IsLadderImage K q n k l ((ladderToSpider K q M n).map E)

/-- A morphism equal to one that comes from the ladder category comes from the ladder
category. -/
theorem IsLadderImage.of_eq {n M₁ M₂ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ}
    {f g : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (h : IsLadderImage K q n k l f)
    (e : f = g) : IsLadderImage K q n k l g := by
  subst e
  exact h

/-- **Ladder webs are images of ladders** (`arXiv:1210.6437v4`, §5.2): every ladder web is the
image under `ladderToSpider` of a morphism of the ladder category. -/
theorem IsLadderWeb.isLadderImage {n M₁ M₂ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (h : IsLadderWeb K q n k l f) :
    IsLadderImage K q n k l f := by
  induction h with
  | id k hk =>
    exact (IsLadderImage.intro (isNBounded_natToGlWeight hk) (isNBounded_natToGlWeight hk)
      (𝟙 _)).of_eq ((ladderToSpider K q _ n).map_id _)
  | rungE p r k l hk hl =>
    exact (IsLadderImage.intro (isNBounded_natToGlWeight hk) (isNBounded_natToGlWeight hl)
      (LadderCat.ladderE p r _ _)).of_eq (ladderToSpider_map_ladderE p r _ _)
  | rungF p r k l hk hl =>
    exact (IsLadderImage.intro (isNBounded_natToGlWeight hk) (isNBounded_natToGlWeight hl)
      (LadderCat.ladderF p r _ _)).of_eq (ladderToSpider_map_ladderF p r _ _)
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨hk, hl, E₁⟩ := ih₁
    obtain ⟨-, ht, E₂⟩ := ih₂
    exact (IsLadderImage.intro hk ht (E₁ ≫ E₂)).of_eq ((ladderToSpider K q _ n).map_comp _ _)
  | zero k l hM hk hl =>
    obtain rfl := hM
    exact (IsLadderImage.intro (isNBounded_natToGlWeight hk) (isNBounded_natToGlWeight hl)
      0).of_eq ((ladderToSpider K q _ n).map_zero _ _)
  | add _ _ ih₁ ih₂ =>
    obtain ⟨hk, hl, E₁⟩ := ih₁
    obtain ⟨-, -, E₂⟩ := ih₂
    exact (IsLadderImage.intro hk hl (E₁ + E₂)).of_eq ((ladderToSpider K q _ n).map_add)
  | smul c _ ih =>
    obtain ⟨hk, hl, E⟩ := ih
    exact (IsLadderImage.intro hk hl (c • E)).of_eq ((ladderToSpider K q _ n).map_smul _ _)

/-! ### Isomorphisms that are ladder webs -/

/-- An isomorphism between tensor products of upward strands both of whose directions are
ladder webs. -/
structure IsLadderIso (K : Type u) [Field K] (q : K) (n : ℕ) {M₁ M₂ : ℕ} (k : Fin M₁ → ℕ)
    (l : Fin M₂ → ℕ) (e : spiderUpTensor K q n k ≅ spiderUpTensor K q n l) : Prop where
  /-- The forward direction is a ladder web. -/
  hom : IsLadderWeb K q n k l e.hom
  /-- The backward direction is a ladder web. -/
  inv : IsLadderWeb K q n l k e.inv

namespace IsLadderIso

variable {n : ℕ}

/-- The identity is an isomorphism that is a ladder web. -/
theorem refl {M : ℕ} {k : Fin M → ℕ} (hk : ∀ j, k j ≤ n) :
    IsLadderIso K q n k k (Iso.refl _) :=
  ⟨.id k hk, .id k hk⟩

/-- The inverse of an isomorphism that is a ladder web is one. -/
theorem symm {M₁ M₂ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ}
    {e : spiderUpTensor K q n k ≅ spiderUpTensor K q n l} (h : IsLadderIso K q n k l e) :
    IsLadderIso K q n l k e.symm :=
  ⟨h.inv, h.hom⟩

/-- Composites of isomorphisms that are ladder webs are such isomorphisms. -/
theorem trans {M₁ M₂ M₃ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ} {t : Fin M₃ → ℕ}
    {e : spiderUpTensor K q n k ≅ spiderUpTensor K q n l}
    {e' : spiderUpTensor K q n l ≅ spiderUpTensor K q n t}
    (h : IsLadderIso K q n k l e) (h' : IsLadderIso K q n l t e') :
    IsLadderIso K q n k t (e ≪≫ e') :=
  ⟨h.hom.comp h'.hom, h'.inv.comp h.inv⟩

/-- Isomorphisms that are ladder webs are closed under tensoring on the left with a strand. -/
theorem whiskerLeft {a : ℕ} (ha : a ≤ n) {M₁ M₂ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ}
    {e : spiderUpTensor K q n k ≅ spiderUpTensor K q n l} (h : IsLadderIso K q n k l e) :
    IsLadderIso K q n (finCons a k) (finCons a l)
      (whiskerLeftIso (Spider.strandObj K q n a) e) :=
  ⟨h.hom.whiskerLeft ha, h.inv.whiskerLeft ha⟩

/-- Conjugating a ladder web by isomorphisms that are ladder webs gives a ladder web. -/
theorem conj {M₁ M₂ M₃ M₄ : ℕ} {k' : Fin M₁ → ℕ} {k : Fin M₂ → ℕ} {l : Fin M₃ → ℕ}
    {l' : Fin M₄ → ℕ} {e₁ : spiderUpTensor K q n k' ≅ spiderUpTensor K q n k}
    {e₂ : spiderUpTensor K q n l' ≅ spiderUpTensor K q n l}
    {g : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    (h₁ : IsLadderIso K q n k' k e₁) (h₂ : IsLadderIso K q n l' l e₂)
    (hg : IsLadderWeb K q n k l g) : IsLadderWeb K q n k' l' (e₁.hom ≫ g ≫ e₂.inv) :=
  h₁.hom.comp (hg.comp h₂.inv)

end IsLadderIso

variable {n : ℕ}

/-- Moving a $0$-strand at the head of a tuple past the next strand is a ladder web
(`arXiv:1210.6437v4`, §5.3). -/
theorem isLadderIso_headSwapZero {x m : ℕ} (hx : x ≤ n) {t : Fin m → ℕ} (ht : ∀ j, t j ≤ n) :
    IsLadderIso K q n (finCons 0 (finCons x t)) (finCons x (finCons 0 t))
      (unitHeadSwapIso (Spider.strandZeroIso K q n) (Spider.strandObj K q n x)
        (spiderUpTensor K q n t)) where
  hom := (IsLadderWeb.rungF ⟨0, by omega⟩ x _ _
      (finCons_le (Nat.zero_le n) (finCons_le hx ht))
      (finCons_le hx (finCons_le (Nat.zero_le n) ht))).of_eq (by
    rw [spiderTensorRungF_finCons_zero, Spider.rungF_zero_left x hx]
    rfl)
  inv := (IsLadderWeb.rungE ⟨0, by omega⟩ x _ _
      (finCons_le hx (finCons_le (Nat.zero_le n) ht))
      (finCons_le (Nat.zero_le n) (finCons_le hx ht))).of_eq (by
    rw [spiderTensorRungE_finCons_zero, Spider.rungE_zero_right x hx]
    simp only [unitHeadSwapIso, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, Category.assoc]
    rfl)

/-- Moving an $n$-strand at the head of a tuple past the next strand is a ladder web
(`arXiv:1210.6437v4`, §5.3). -/
theorem isLadderIso_headSwapTop {x m : ℕ} (hx : x ≤ n)
    {t : Fin m → ℕ} (ht : ∀ j, t j ≤ n) :
    IsLadderIso K q n (finCons n (finCons x t)) (finCons x (finCons n t))
      (unitHeadSwapIso (Spider.strandTopIso K q n) (Spider.strandObj K q n x)
        (spiderUpTensor K q n t)) := by
  have hs : ((-1 : K) ^ (x * (n - x))) * ((-1 : K) ^ (x * (n - x))) = 1 := by
    rw [← mul_pow]
    simp
  constructor
  · refine ((IsLadderWeb.rungE ⟨0, by omega⟩ (n - x) _ _
      (finCons_le le_rfl (finCons_le hx ht))
      (finCons_le hx (finCons_le le_rfl ht))).smul ((-1 : K) ^ (x * (n - x)))).of_eq ?_
    rw [spiderTensorRungE_finCons_zero, Spider.rungE_top_left x hx]
    simp only [unitHeadSwapIso, swapTopLeftIso, Iso.trans_hom, Iso.symm_hom,
      Iso.symm_inv, whiskerRightIso_hom,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
    exact (smul_smul _ _ _).trans ((congrArg (· • _) hs).trans (one_smul _ _))
  · refine ((IsLadderWeb.rungF ⟨0, by omega⟩ (n - x) _ _
      (finCons_le hx (finCons_le le_rfl ht))
      (finCons_le le_rfl (finCons_le hx ht))).smul ((-1 : K) ^ (x * (n - x)))).of_eq ?_
    rw [spiderTensorRungF_finCons_zero, Spider.rungF_top_right x hx]
    simp only [unitHeadSwapIso, swapTopLeftIso, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, whiskerRightIso_inv, Category.assoc,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
    exact (smul_smul _ _ _).trans ((congrArg (· • _) hs).trans (one_smul _ _))

/-- Conjugating a ladder web by the deletion of leading $0$-strands gives a ladder web. -/
theorem IsLadderWeb.padZero_conj (a : ℕ) {M₁ M₂ : ℕ} {s : Fin M₁ → ℕ} {s' : Fin M₂ → ℕ}
    {h : spiderUpTensor K q n s ⟶ spiderUpTensor K q n s'} (hh : IsLadderWeb K q n s s' h) :
    IsLadderWeb K q n (padZero a s) (padZero a s')
      ((padZeroIso K q n a s).hom ≫ h ≫ (padZeroIso K q n a s').inv) := by
  induction a with
  | zero => exact hh.of_eq ((Category.id_comp _).trans (Category.comp_id _)).symm
  | succ a ih =>
    exact (ih.whiskerLeft (Nat.zero_le n)).of_eq
      ((elimZeroIso_conj _).symm.trans (conj_assoc _ _ _ _ _))

/-- Conjugating an isomorphism that is a ladder web by the deletion of leading $0$-strands
gives one. -/
theorem IsLadderIso.padZero_conj (a : ℕ) {M₁ M₂ : ℕ} {s : Fin M₁ → ℕ} {s' : Fin M₂ → ℕ}
    {e : spiderUpTensor K q n s ≅ spiderUpTensor K q n s'} (he : IsLadderIso K q n s s' e) :
    IsLadderIso K q n (padZero a s) (padZero a s')
      (padZeroIso K q n a s ≪≫ e ≪≫ (padZeroIso K q n a s').symm) :=
  ⟨he.hom.padZero_conj a, (he.inv.padZero_conj a).of_eq (Category.assoc _ _ _).symm⟩

/-- **Sliding a strand past $0$-strands** (`arXiv:1210.6437v4`, §5.3): the strand `x` moves in
front of `a` leading $0$-strands by an isomorphism that is a ladder web and is compatible with
deleting the $0$-strands. -/
theorem exists_slideZero (a : ℕ) {x m : ℕ} (hx : x ≤ n) {t : Fin m → ℕ}
    (ht : ∀ j, t j ≤ n) :
    ∃ τ : spiderUpTensor K q n (padZero a (finCons x t)) ≅
        spiderUpTensor K q n (finCons x (padZero a t)),
      IsLadderIso K q n (padZero a (finCons x t)) (finCons x (padZero a t)) τ ∧
        τ.hom ≫ Spider.strandObj K q n x ◁ (padZeroIso K q n a t).hom =
          (padZeroIso K q n a (finCons x t)).hom := by
  induction a with
  | zero =>
    exact ⟨Iso.refl _, .refl (finCons_le hx ht),
      (Category.id_comp _).trans (MonoidalCategory.whiskerLeft_id _ _)⟩
  | succ a ih =>
    obtain ⟨τ, hτ, hcoh⟩ := ih
    exact ⟨whiskerLeftIso (Spider.strandObj K q n 0) τ ≪≫
        unitHeadSwapIso (Spider.strandZeroIso K q n) (Spider.strandObj K q n x)
          (spiderUpTensor K q n (padZero a t)),
      (hτ.whiskerLeft (Nat.zero_le n)).trans (isLadderIso_headSwapZero hx (padZero_le a ht)),
      unitElim_slide_step (Spider.strandZeroIso K q n) hcoh⟩

/-- **Padding by $0$-strands and attaching strands on the right** (`arXiv:1210.6437v4`, §5.3):
padding `k` and then attaching `c` agrees with attaching `c` and then padding, by an
isomorphism that is a ladder web and is compatible with deleting the $0$-strands. -/
theorem exists_padZeroPrepend (a : ℕ) {m m' : ℕ} {k : Fin m → ℕ} {c : Fin m' → ℕ}
    (hk : ∀ j, k j ≤ n) (hc : ∀ j, c j ≤ n) :
    ∃ ψ : spiderUpTensor K q n (finPrepend (padZero a k) c) ≅
        spiderUpTensor K q n (padZero a (finPrepend k c)),
      IsLadderIso K q n (finPrepend (padZero a k) c) (padZero a (finPrepend k c)) ψ ∧
        ψ.hom ≫ (padZeroIso K q n a (finPrepend k c)).hom ≫
            (spiderUpTensorPrependIso K q n k c).hom =
          (spiderUpTensorPrependIso K q n (padZero a k) c).hom ≫
            (padZeroIso K q n a k).hom ▷ spiderUpTensor K q n c := by
  induction a with
  | zero =>
    exact ⟨Iso.refl _, .refl (finPrepend_le hk hc),
      ((Category.id_comp _).trans (Category.id_comp _)).trans
        ((congrArg (_ ≫ ·) (MonoidalCategory.id_whiskerRight _ _)).trans
          (Category.comp_id _)).symm⟩
  | succ a ih =>
    obtain ⟨ψ, hψ, hcoh⟩ := ih
    refine ⟨whiskerLeftIso (Spider.strandObj K q n 0) ψ, hψ.whiskerLeft (Nat.zero_le n), ?_⟩
    have hp : (spiderUpTensorPrependIso K q n (padZero (a + 1) k) c).hom =
        Spider.strandObj K q n 0 ◁ (spiderUpTensorPrependIso K q n (padZero a k) c).hom ≫
          (α_ _ _ _).inv := spiderUpTensorPrependIso_succ_hom _ _
    exact (unitElim_prepend_step (Spider.strandZeroIso K q n) hcoh).trans
      (congrArg (· ≫ _) hp.symm)

/-- Conjugating a ladder web by the deletion of leading $n$-strands gives a ladder web. -/
theorem IsLadderWeb.padTop_conj (a : ℕ) {M₁ M₂ : ℕ} {s : Fin M₁ → ℕ} {s' : Fin M₂ → ℕ}
    {h : spiderUpTensor K q n s ⟶ spiderUpTensor K q n s'} (hh : IsLadderWeb K q n s s' h) :
    IsLadderWeb K q n (padTop n a s) (padTop n a s')
      ((padTopIso K q n a s).hom ≫ h ≫ (padTopIso K q n a s').inv) := by
  induction a with
  | zero => exact hh.of_eq ((Category.id_comp _).trans (Category.comp_id _)).symm
  | succ a ih =>
    exact (ih.whiskerLeft (le_rfl)).of_eq
      ((elimTopIso_conj _).symm.trans (conj_assoc _ _ _ _ _))

/-- Conjugating an isomorphism that is a ladder web by the deletion of leading $n$-strands
gives one. -/
theorem IsLadderIso.padTop_conj (a : ℕ) {M₁ M₂ : ℕ} {s : Fin M₁ → ℕ} {s' : Fin M₂ → ℕ}
    {e : spiderUpTensor K q n s ≅ spiderUpTensor K q n s'} (he : IsLadderIso K q n s s' e) :
    IsLadderIso K q n (padTop n a s) (padTop n a s')
      (padTopIso K q n a s ≪≫ e ≪≫ (padTopIso K q n a s').symm) :=
  ⟨he.hom.padTop_conj a, (he.inv.padTop_conj a).of_eq (Category.assoc _ _ _).symm⟩

/-- **Sliding a strand past $n$-strands** (`arXiv:1210.6437v4`, §5.3): the strand `x` moves in
front of `a` leading $n$-strands by an isomorphism that is a ladder web and is compatible with
deleting the $n$-strands. -/
theorem exists_slideTop (a : ℕ) {x m : ℕ} (hx : x ≤ n)
    {t : Fin m → ℕ} (ht : ∀ j, t j ≤ n) :
    ∃ τ : spiderUpTensor K q n (padTop n a (finCons x t)) ≅
        spiderUpTensor K q n (finCons x (padTop n a t)),
      IsLadderIso K q n (padTop n a (finCons x t)) (finCons x (padTop n a t)) τ ∧
        τ.hom ≫ Spider.strandObj K q n x ◁ (padTopIso K q n a t).hom =
          (padTopIso K q n a (finCons x t)).hom := by
  induction a with
  | zero =>
    exact ⟨Iso.refl _, .refl (finCons_le hx ht),
      (Category.id_comp _).trans (MonoidalCategory.whiskerLeft_id _ _)⟩
  | succ a ih =>
    obtain ⟨τ, hτ, hcoh⟩ := ih
    exact ⟨whiskerLeftIso (Spider.strandObj K q n n) τ ≪≫
        unitHeadSwapIso (Spider.strandTopIso K q n) (Spider.strandObj K q n x)
          (spiderUpTensor K q n (padTop n a t)),
      (hτ.whiskerLeft (le_rfl)).trans (isLadderIso_headSwapTop hx (padTop_le a ht)),
      unitElim_slide_step (Spider.strandTopIso K q n) hcoh⟩

/-- **Padding by $n$-strands and attaching strands on the right** (`arXiv:1210.6437v4`, §5.3):
padding `k` and then attaching `c` agrees with attaching `c` and then padding, by an
isomorphism that is a ladder web and is compatible with deleting the $n$-strands. -/
theorem exists_padTopPrepend (a : ℕ) {m m' : ℕ} {k : Fin m → ℕ} {c : Fin m' → ℕ}
    (hk : ∀ j, k j ≤ n) (hc : ∀ j, c j ≤ n) :
    ∃ ψ : spiderUpTensor K q n (finPrepend (padTop n a k) c) ≅
        spiderUpTensor K q n (padTop n a (finPrepend k c)),
      IsLadderIso K q n (finPrepend (padTop n a k) c) (padTop n a (finPrepend k c)) ψ ∧
        ψ.hom ≫ (padTopIso K q n a (finPrepend k c)).hom ≫
            (spiderUpTensorPrependIso K q n k c).hom =
          (spiderUpTensorPrependIso K q n (padTop n a k) c).hom ≫
            (padTopIso K q n a k).hom ▷ spiderUpTensor K q n c := by
  induction a with
  | zero =>
    exact ⟨Iso.refl _, .refl (finPrepend_le hk hc),
      ((Category.id_comp _).trans (Category.id_comp _)).trans
        ((congrArg (_ ≫ ·) (MonoidalCategory.id_whiskerRight _ _)).trans
          (Category.comp_id _)).symm⟩
  | succ a ih =>
    obtain ⟨ψ, hψ, hcoh⟩ := ih
    refine ⟨whiskerLeftIso (Spider.strandObj K q n n) ψ, hψ.whiskerLeft (le_rfl), ?_⟩
    have hp : (spiderUpTensorPrependIso K q n (padTop n (a + 1) k) c).hom =
        Spider.strandObj K q n n ◁ (spiderUpTensorPrependIso K q n (padTop n a k) c).hom ≫
          (α_ _ _ _).inv := spiderUpTensorPrependIso_succ_hom _ _
    exact (unitElim_prepend_step (Spider.strandTopIso K q n) hcoh).trans
      (congrArg (· ≫ _) hp.symm)

/-- Conjugating a ladder web by the deletion of leading $0$- and $n$-strands gives a ladder
web. -/
theorem IsLadderWeb.pad_conj (a b : ℕ) {M₁ M₂ : ℕ} {s : Fin M₁ → ℕ} {s' : Fin M₂ → ℕ}
    {h : spiderUpTensor K q n s ⟶ spiderUpTensor K q n s'} (hh : IsLadderWeb K q n s s' h) :
    IsLadderWeb K q n (pad0n n a b s) (pad0n n a b s')
      ((padIso K q n a b s).hom ≫ h ≫ (padIso K q n a b s').inv) :=
  ((hh.padTop_conj b).padZero_conj a).of_eq (conj_assoc _ _ _ _ _)

/-- **Sliding a strand past the padding** (`arXiv:1210.6437v4`, §5.3): the strand `x` moves in
front of `a` leading $0$-strands and `b` leading $n$-strands by an isomorphism that is a ladder
web and is compatible with deleting the padding. -/
theorem exists_padSlide (a b : ℕ) {x m : ℕ} (hx : x ≤ n)
    {t : Fin m → ℕ} (ht : ∀ j, t j ≤ n) :
    ∃ τ : spiderUpTensor K q n (pad0n n a b (finCons x t)) ≅
        spiderUpTensor K q n (finCons x (pad0n n a b t)),
      IsLadderIso K q n (pad0n n a b (finCons x t)) (finCons x (pad0n n a b t)) τ ∧
        τ.hom ≫ Spider.strandObj K q n x ◁ (padIso K q n a b t).hom =
          (padIso K q n a b (finCons x t)).hom := by
  obtain ⟨τT, hT, cT⟩ := exists_slideTop (K := K) (q := q) b hx ht
  obtain ⟨τZ, hZ, cZ⟩ := exists_slideZero (K := K) (q := q) a hx (padTop_le b ht)
  exact ⟨(padZeroIso K q n a _ ≪≫ τT ≪≫ (padZeroIso K q n a _).symm) ≪≫ τZ,
    (hT.padZero_conj a).trans hZ, slide_combine _ _ cZ cT⟩

/-- **Adding an $n$-strand to the padding** (`arXiv:1210.6437v4`, §5.3): a further $n$-strand
of the padding can be moved in front of the $0$-strands by an isomorphism that is a ladder web
and is compatible with deleting the padding. -/
theorem exists_padTopSucc (a b : ℕ) {m : ℕ} {k : Fin m → ℕ} (hk : ∀ j, k j ≤ n) :
    ∃ τ : spiderUpTensor K q n (pad0n n a (b + 1) k) ≅
        spiderUpTensor K q n (finCons n (pad0n n a b k)),
      IsLadderIso K q n (pad0n n a (b + 1) k) (finCons n (pad0n n a b k)) τ ∧
        τ.hom ≫ (elimTopIso K q n (pad0n n a b k)).hom ≫ (padIso K q n a b k).hom =
          (padIso K q n a (b + 1) k).hom := by
  obtain ⟨τ, hτ, cτ⟩ := exists_slideZero (K := K) (q := q) a (le_refl n) (padTop_le b hk)
  exact ⟨τ, hτ, slide_natural_combine _ cτ
    (elimTopIso_natural (padZeroIso K q n a (padTop n b k)).hom)⟩

/-- **Padding and attaching strands on the right** (`arXiv:1210.6437v4`, §5.3): padding `k`
and then attaching `c` agrees with attaching `c` and then padding, by an isomorphism that is a
ladder web and is compatible with deleting the padding. -/
theorem exists_padPrepend (a b : ℕ) {m m' : ℕ} {k : Fin m → ℕ} {c : Fin m' → ℕ}
    (hk : ∀ j, k j ≤ n) (hc : ∀ j, c j ≤ n) :
    ∃ ψ : spiderUpTensor K q n (finPrepend (pad0n n a b k) c) ≅
        spiderUpTensor K q n (pad0n n a b (finPrepend k c)),
      IsLadderIso K q n (finPrepend (pad0n n a b k) c) (pad0n n a b (finPrepend k c)) ψ ∧
        ψ.hom ≫ (padIso K q n a b (finPrepend k c)).hom ≫
            (spiderUpTensorPrependIso K q n k c).hom =
          (spiderUpTensorPrependIso K q n (pad0n n a b k) c).hom ≫
            (padIso K q n a b k).hom ▷ spiderUpTensor K q n c := by
  obtain ⟨ψT, hT, cT⟩ := exists_padTopPrepend (K := K) (q := q) b hk hc
  obtain ⟨ψZ, hZ, cZ⟩ := exists_padZeroPrepend (K := K) (q := q) a (padTop_le b hk) hc
  exact ⟨ψZ ≪≫ (padZeroIso K q n a _ ≪≫ ψT ≪≫ (padZeroIso K q n a _).symm),
    hZ.trans (hT.padZero_conj a), prepend_combine _ cT cZ⟩

end Papers.arxiv_1210_6437
