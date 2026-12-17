/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.Ladderable
public import Papers.arxiv_1210_6437.SpiderTagIso

/-!
# The Generating Webs are Ladderable

Part of the proof of **Theorem 5.3.1 (`thm:laddering`)** of Cautis–Kamnitzer–Morrison, *Webs and
quantum skew Howe duality* (`arXiv:1210.6437v4`, §5.3): each of the six generating webs
(`merge`, `split`, the two tags, caps and cups), written in upward normal form by `spiderUpIso`,
is ladderable (`isLadderable_webGen`).

A merge vertex is a rung $E^{(k)}$ that empties its left strand, followed by the deletion of the
resulting $0$-strand; a cap is such a rung into an $n$-strand, followed by the deletion of a
$0$-strand and an $n$-strand. Splits and cups are the mirror images, and tags are identity
strands up to sign.
-/

public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace Papers.arxiv_1210_6437

universe u

section Generic

variable {C : Type*} [Category* C] [MonoidalCategory C]

private theorem merge_whisker_unit {A B Z M : C} (z : Z ≅ 𝟙_ C) (r : A ⊗ B ⟶ Z ⊗ M) :
    ((α_ A B (𝟙_ C)).inv ≫ r ▷ 𝟙_ C ≫ (α_ Z M (𝟙_ C)).hom) ≫
        z.hom ▷ (M ⊗ 𝟙_ C) ≫ (λ_ (M ⊗ 𝟙_ C)).hom =
      (α_ A B (𝟙_ C)).inv ≫ (r ≫ z.hom ▷ M ≫ (λ_ M).hom) ▷ 𝟙_ C := by
  monoidal

private theorem split_whisker_unit {A B Z M : C} (z : Z ≅ 𝟙_ C) (r : Z ⊗ M ⟶ A ⊗ B) :
    (α_ Z M (𝟙_ C)).inv ≫ r ▷ 𝟙_ C ≫ (α_ A B (𝟙_ C)).hom =
      (z.hom ▷ (M ⊗ 𝟙_ C) ≫ (λ_ (M ⊗ 𝟙_ C)).hom) ≫
        ((λ_ M).inv ≫ z.inv ▷ M ≫ r) ▷ 𝟙_ C ≫ (α_ A B (𝟙_ C)).hom := by
  have h' : (z.hom ▷ M ≫ (λ_ M).hom) ≫ (λ_ M).inv ≫ z.inv ▷ M = 𝟙 _ := by
    simp [← comp_whiskerRight]
  calc (α_ Z M (𝟙_ C)).inv ≫ r ▷ 𝟙_ C ≫ (α_ A B (𝟙_ C)).hom
      = Z ◁ (ρ_ M).hom ≫ 𝟙 _ ≫ r ≫ (ρ_ (A ⊗ B)).inv ≫ (α_ A B (𝟙_ C)).hom := by monoidal
    _ = Z ◁ (ρ_ M).hom ≫ ((z.hom ▷ M ≫ (λ_ M).hom) ≫ (λ_ M).inv ≫ z.inv ▷ M) ≫ r ≫
          (ρ_ (A ⊗ B)).inv ≫ (α_ A B (𝟙_ C)).hom := by rw [h']
    _ = _ := by monoidal

private theorem cap_whisker_unit {A B Z N : C} (z : Z ≅ 𝟙_ C) (t : N ≅ 𝟙_ C)
    (r : A ⊗ B ⟶ Z ⊗ N) :
    ((α_ A B (𝟙_ C)).inv ≫ r ▷ 𝟙_ C ≫ (α_ Z N (𝟙_ C)).hom) ≫
        (z.hom ▷ (N ⊗ 𝟙_ C) ≫ (λ_ (N ⊗ 𝟙_ C)).hom) ≫ t.hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom =
      A ◁ (ρ_ B).hom ≫ (r ≫ z.hom ▷ N ≫ (λ_ N).hom) ≫ t.hom := by
  monoidal

private theorem cup_whisker_unit {A B Z N : C} (z : Z ≅ 𝟙_ C) (t : N ≅ 𝟙_ C)
    (r : Z ⊗ N ⟶ A ⊗ B) :
    (α_ Z N (𝟙_ C)).inv ≫ r ▷ 𝟙_ C ≫ (α_ A B (𝟙_ C)).hom =
      ((z.hom ▷ (N ⊗ 𝟙_ C) ≫ (λ_ (N ⊗ 𝟙_ C)).hom) ≫ t.hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫
        (t.inv ≫ (λ_ N).inv ≫ z.inv ▷ N ≫ r) ≫ A ◁ (ρ_ B).inv := by
  have h' : (z.hom ▷ N ≫ (λ_ N).hom ≫ t.hom) ≫ t.inv ≫ (λ_ N).inv ≫ z.inv ▷ N = 𝟙 _ := by
    simp [← comp_whiskerRight]
  calc (α_ Z N (𝟙_ C)).inv ≫ r ▷ 𝟙_ C ≫ (α_ A B (𝟙_ C)).hom
      = Z ◁ (ρ_ N).hom ≫ 𝟙 _ ≫ r ≫ A ◁ (ρ_ B).inv := by monoidal
    _ = Z ◁ (ρ_ N).hom ≫ ((z.hom ▷ N ≫ (λ_ N).hom ≫ t.hom) ≫ t.inv ≫ (λ_ N).inv ≫ z.inv ▷ N) ≫
          r ≫ A ◁ (ρ_ B).inv := by rw [h']
    _ = _ := by monoidal

end Generic

variable {K : Type u} [Field K] {q : K} {n : ℕ}

/-! ### 1. Tuples of upward weights of short lists -/

private theorem upWeight_single (s : Strand n) :
    upWeight [s] = finCons (strandUpWeight s) (upWeight ([] : List (Strand n))) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨i + 1, hi⟩ => exact absurd hi (by simp)

private theorem upWeight_pair (s t : Strand n) :
    upWeight [s, t] = finCons (strandUpWeight s)
      (finCons (strandUpWeight t) (upWeight ([] : List (Strand n)))) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨i + 2, hi⟩ => exact absurd hi (by simp)

/-- Ladderability does not depend on how the tuples of labels are presented. -/
private theorem isLadderable_of_tuple_eq {m₁ m₂ : ℕ} {k k' : Fin m₁ → ℕ} {l l' : Fin m₂ → ℕ}
    (hk : k = k') (hl : l = l') {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    {g f' : spiderUpTensor K q n k' ⟶ spiderUpTensor K q n l'} (e : f' = g) (hfg : f ≍ g)
    (h : IsLadderable K q n k l f) : IsLadderable K q n k' l' f' := by
  subst hk hl e
  exact h.of_eq (eq_of_heq hfg)

/-! ### 2. Vertices, caps and cups as rungs followed by deletions -/

private theorem padIso_one_zero_hom {m : ℕ} (v : Fin m → ℕ) :
    (padIso K q n 1 0 v).hom =
      (Spider.strandZeroIso K q n).hom ▷ spiderUpTensor K q n v ≫
        (λ_ (spiderUpTensor K q n v)).hom :=
  (Category.comp_id _).trans (Category.comp_id _)

private theorem padIso_one_one_hom {m : ℕ} (v : Fin m → ℕ) :
    (padIso K q n 1 1 v).hom =
      ((Spider.strandZeroIso K q n).hom ▷ (Spider.strandObj K q n n ⊗ spiderUpTensor K q n v) ≫
          (λ_ (Spider.strandObj K q n n ⊗ spiderUpTensor K q n v)).hom) ≫
        (Spider.strandTopIso K q n).hom ▷ spiderUpTensor K q n v ≫
          (λ_ (spiderUpTensor K q n v)).hom :=
  congrArg₂ (· ≫ ·) (Category.comp_id _) (Category.comp_id _)

/-- A merge vertex is ladderable (`arXiv:1210.6437v4`, §5.3): it is the rung $E^{(a)}$ emptying
its left strand, followed by the deletion of the $0$-strand. -/
theorem isLadderable_merge {a b m : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hm : m ≤ n) (t : Fin 0 → ℕ) :
    IsLadderable K q n (finCons a (finCons b t)) (finCons m t)
      ((α_ (Spider.strandObj K q n a) (Spider.strandObj K q n b) (𝟙_ (Spider K q n))).inv ≫
        Spider.merge K q n a b m ▷ 𝟙_ (Spider K q n)) := by
  have ht : ∀ j, t j ≤ n := fun j ↦ j.elim0
  refine IsLadderable.of_comp_padIso_inv (a := 1) (b := 0) (fun _ ↦ rfl) ?_
  refine (IsLadderWeb.rungE ⟨0, by omega⟩ a (finCons a (finCons b t))
    (finCons 0 (finCons m t)) (finCons_le ha (finCons_le hb ht))
    (finCons_le (Nat.zero_le n) (finCons_le hm ht))).isLadderable.of_eq ?_
  refine (Iso.eq_comp_inv _).mpr ?_
  exact ((congrArg₂ (· ≫ ·) (spiderTensorRungE_finCons_zero a a b 0 m t (by omega))
    (padIso_one_zero_hom (finCons m t))).trans (merge_whisker_unit _ _)).trans
    (congrArg (fun x ↦ (α_ _ _ _).inv ≫ x ▷ 𝟙_ (Spider K q n)) (Spider.merge_eq_rungE ha).symm)

/-- A split vertex is ladderable (`arXiv:1210.6437v4`, §5.3): it is the insertion of a
$0$-strand followed by the rung $F^{(a)}$ filling it. -/
theorem isLadderable_split {a b m : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hm : m ≤ n) (t : Fin 0 → ℕ) :
    IsLadderable K q n (finCons m t) (finCons a (finCons b t))
      (Spider.split K q n m a b ▷ 𝟙_ (Spider K q n) ≫
        (α_ (Spider.strandObj K q n a) (Spider.strandObj K q n b) (𝟙_ (Spider K q n))).hom) := by
  have ht : ∀ j, t j ≤ n := fun j ↦ j.elim0
  refine IsLadderable.of_padIso_hom_comp (a := 1) (b := 0) (fun _ ↦ rfl) ?_
  refine (IsLadderWeb.rungF ⟨0, by omega⟩ a (finCons 0 (finCons m t))
    (finCons a (finCons b t)) (finCons_le (Nat.zero_le n) (finCons_le hm ht))
    (finCons_le ha (finCons_le hb ht))).isLadderable.of_eq ?_
  exact ((spiderTensorRungF_finCons_zero a 0 m a b t (by omega)).trans
    (split_whisker_unit (Spider.strandZeroIso K q n) _)).trans
    (congrArg₂ (· ≫ ·) (padIso_one_zero_hom (finCons m t)).symm
      (congrArg (fun x ↦ x ▷ 𝟙_ (Spider K q n) ≫ (α_ _ _ _).hom)
        (Spider.split_eq_rungF ha).symm))

/-- A cap is ladderable (`arXiv:1210.6437v4`, §5.3): it is the rung $E^{(a)}$ merging two
strands into an $n$-strand, followed by the deletion of a $0$-strand and an $n$-strand. -/
theorem isLadderable_cap {a b : ℕ} (hn : n ≠ 0) (ha : a ≤ n) (hb : b ≤ n) (t : Fin 0 → ℕ) :
    IsLadderable K q n (finCons a (finCons b t)) t
      (Spider.strandObj K q n a ◁ (ρ_ (Spider.strandObj K q n b)).hom ≫
        Spider.merge K q n a b n ≫ (Spider.strandTopIso K q n).hom) := by
  have ht : ∀ j, t j ≤ n := fun j ↦ j.elim0
  refine IsLadderable.of_comp_padIso_inv (a := 1) (b := 1) (fun h ↦ absurd h hn) ?_
  refine (IsLadderWeb.rungE ⟨0, by omega⟩ a (finCons a (finCons b t))
    (finCons 0 (finCons n t)) (finCons_le ha (finCons_le hb ht))
    (finCons_le (Nat.zero_le n) (finCons_le le_rfl ht))).isLadderable.of_eq ?_
  refine (Iso.eq_comp_inv _).mpr ?_
  exact ((congrArg₂ (· ≫ ·) (spiderTensorRungE_finCons_zero a a b 0 n t (by omega))
    (padIso_one_one_hom t)).trans (cap_whisker_unit _ _ _)).trans
    (congrArg (fun x ↦ Spider.strandObj K q n a ◁ (ρ_ (Spider.strandObj K q n b)).hom ≫
      x ≫ (Spider.strandTopIso K q n).hom) (Spider.merge_eq_rungE ha).symm)

/-- A cup is ladderable (`arXiv:1210.6437v4`, §5.3): it is the insertion of a $0$-strand and an
$n$-strand followed by the rung $F^{(a)}$ splitting the $n$-strand. -/
theorem isLadderable_cup {a b : ℕ} (hn : n ≠ 0) (ha : a ≤ n) (hb : b ≤ n) (t : Fin 0 → ℕ) :
    IsLadderable K q n t (finCons a (finCons b t))
      (((Spider.strandTopIso K q n).inv ≫ Spider.split K q n n a b) ≫
        Spider.strandObj K q n a ◁ (ρ_ (Spider.strandObj K q n b)).inv) := by
  have ht : ∀ j, t j ≤ n := fun j ↦ j.elim0
  refine IsLadderable.of_padIso_hom_comp (a := 1) (b := 1) (fun h ↦ absurd h hn) ?_
  refine (IsLadderWeb.rungF ⟨0, by omega⟩ a (finCons 0 (finCons n t))
    (finCons a (finCons b t)) (finCons_le (Nat.zero_le n) (finCons_le le_rfl ht))
    (finCons_le ha (finCons_le hb ht))).isLadderable.of_eq ?_
  exact ((spiderTensorRungF_finCons_zero a 0 n a b t (by omega)).trans
    (cup_whisker_unit (Spider.strandZeroIso K q n) (Spider.strandTopIso K q n) _)).trans
    (congrArg₂ (· ≫ ·) (padIso_one_one_hom t).symm
      (congrArg (fun x ↦ ((Spider.strandTopIso K q n).inv ≫ x) ≫
        Spider.strandObj K q n a ◁ (ρ_ (Spider.strandObj K q n b)).inv)
        (Spider.split_eq_rungF ha).symm))

/-! ### 3. The six generating webs -/

/-- Each generating web of the spider category, in upward normal form, is ladderable
(`arXiv:1210.6437v4`, proof of Theorem 5.3.1). -/
theorem isLadderable_webGen {xs ys : List (Strand n)} (g : WebGen n xs ys) :
    IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.gen g))) ≫
        (spiderUpIso ys).hom) := by
  cases g with
  | merge k l m h =>
    obtain ⟨k, hk, -⟩ := k
    obtain ⟨l, hl, -⟩ := l
    obtain ⟨m, -, hm⟩ := m
    exact isLadderable_of_tuple_eq (upWeight_pair _ _).symm (upWeight_single _).symm
      (spiderUpIso_conj_merge hk hl hm h) HEq.rfl
      (isLadderable_merge (show k ≤ n by omega) (show l ≤ n by omega) hm.le (upWeight []))
  | split m k l h =>
    obtain ⟨k, hk, -⟩ := k
    obtain ⟨l, hl, -⟩ := l
    obtain ⟨m, -, hm⟩ := m
    exact isLadderable_of_tuple_eq (upWeight_single _).symm (upWeight_pair _ _).symm
      (spiderUpIso_conj_split hk hl hm h) HEq.rfl
      (isLadderable_split (show k ≤ n by omega) (show l ≤ n by omega) hm.le (upWeight []))
  | tagUpL k l h =>
    obtain ⟨k, hk, -⟩ := k
    obtain ⟨l, hl, -⟩ := l
    replace h : k + l = n := h
    obtain rfl : k = n - l := by omega
    exact isLadderable_of_tuple_eq rfl
      ((upWeight_single (Strand.up ⟨n - l, hk, by omega⟩)).trans
        (upWeight_single (Strand.down ⟨l, hl, by omega⟩)).symm)
      ((spiderUpIso_conj_tagUpL hk hl h).trans
        ((congrArg (fun x : Spider.strandObj K q n (n - l) ≅ Spider.strandObj K q n (n - l) ↦
          x.hom ▷ 𝟙_ (Spider K q n)) (Spider.strandObjCongr_rfl (n - l))).trans
          (MonoidalCategory.id_whiskerRight _ _))) HEq.rfl
      (IsLadderable.id (upWeight_le _) :
        IsLadderable K q n (upWeight [Strand.up ⟨n - l, hk, by omega⟩]) _ _)
  | tagDownL k l h =>
    obtain ⟨k, hk, -⟩ := k
    obtain ⟨l, hl, -⟩ := l
    replace h : k + l = n := h
    obtain rfl : l = n - k := by omega
    exact isLadderable_of_tuple_eq rfl
      ((upWeight_single (Strand.down ⟨k, hk, by omega⟩)).trans
        (upWeight_single (Strand.up ⟨n - k, hl, by omega⟩)).symm)
      ((spiderUpIso_conj_tagDownL hk hl h).trans
        (congrArg (((-1 : K) ^ (k * (n - k))) • ·)
          ((congrArg (fun x : Spider.strandObj K q n (n - k) ≅ Spider.strandObj K q n (n - k) ↦
            x.hom ▷ 𝟙_ (Spider K q n)) (Spider.strandObjCongr_rfl (n - k))).trans
            (MonoidalCategory.id_whiskerRight _ _)))) HEq.rfl
      ((IsLadderable.id (upWeight_le _) :
        IsLadderable K q n (upWeight [Strand.down ⟨k, hk, by omega⟩]) _ _).smul _)
  | ev s =>
    obtain ⟨⟨k, hk, hkn⟩, d⟩ := s
    have hn : n ≠ 0 := by omega
    cases d with
    | up =>
      exact isLadderable_of_tuple_eq (upWeight_pair _ _).symm rfl
        (spiderUpIso_conj_ev_up k hk hkn) HEq.rfl
        (isLadderable_cap hn (Nat.sub_le n k) hkn.le (upWeight []))
    | down =>
      exact isLadderable_of_tuple_eq (upWeight_pair _ _).symm rfl
        (spiderUpIso_conj_ev_down k hk hkn) HEq.rfl
        (((isLadderable_cap hn hkn.le (Nat.sub_le n k) (upWeight [])).smul _).of_eq
          (Linear.comp_smul _ _ _ _ _ _).symm)
  | coev s =>
    obtain ⟨⟨k, hk, hkn⟩, d⟩ := s
    have hn : n ≠ 0 := by omega
    cases d with
    | up =>
      exact isLadderable_of_tuple_eq rfl (upWeight_pair _ _).symm
        (spiderUpIso_conj_coev_up k hk hkn) HEq.rfl
        (((isLadderable_cup hn hkn.le (Nat.sub_le n k) (upWeight [])).smul _).of_eq
          (Linear.smul_comp _ _ _ _ _ _).symm)
    | down =>
      exact isLadderable_of_tuple_eq rfl (upWeight_pair _ _).symm
        (spiderUpIso_conj_coev_down k hk hkn) HEq.rfl
        (isLadderable_cup hn (Nat.sub_le n k) hkn.le (upWeight []))

end Papers.arxiv_1210_6437
