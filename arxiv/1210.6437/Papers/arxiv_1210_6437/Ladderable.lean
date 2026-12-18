/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.SpiderPadding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ladderable Webs

Supporting material for **Theorem 5.3.1 (`thm:laddering`)** of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`, §5.3).

A morphism `f` between tensor products of upward strands is *ladderable*
(`IsLadderable K q n k l f`) if it becomes a ladder web (`IsLadderWeb`) after strands labelled
$0$ and $n$ are put in front of its source and its target. Ladderable webs are closed under
linear combinations, composition, and tensor products.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### Conjugation identities -/

section Generic

variable {C : Type*} [Category* C]

/-- Conjugating by identities does nothing. -/
theorem eq_conj_of_eq_id {X Y : C} {a : X ⟶ X} {b : Y ⟶ Y} (ha : a = 𝟙 X) (hb : b = 𝟙 Y)
    (f : X ⟶ Y) : f = a ≫ f ≫ b := by
  subst ha hb
  simp

/-- Conjugating by composite isomorphisms, one factor at a time. -/
theorem conj_of_factor₃ {A B D E A' B' D' E' : C} {τ₁ : A ≅ B} {e₁ : B ≅ D} {p₁ : D ≅ E}
    {P₁ : A ≅ E} {τ₂ : A' ≅ B'} {e₂ : B' ≅ D'} {p₂ : D' ≅ E'} {P₂ : A' ≅ E'}
    (h₁ : τ₁.hom ≫ e₁.hom ≫ p₁.hom = P₁.hom) (h₂ : τ₂.hom ≫ e₂.hom ≫ p₂.hom = P₂.hom)
    {f : E ⟶ E'} {w : B ⟶ B'} (hw : e₁.hom ≫ (p₁.hom ≫ f ≫ p₂.inv) ≫ e₂.inv = w) :
    τ₁.hom ≫ w ≫ τ₂.inv = P₁.hom ≫ f ≫ P₂.inv := by
  obtain rfl : P₁ = τ₁ ≪≫ e₁ ≪≫ p₁ := Iso.ext h₁.symm
  obtain rfl : P₂ = τ₂ ≪≫ e₂ ≪≫ p₂ := Iso.ext h₂.symm
  subst hw
  simp

/-- Conjugating by a composite of four morphisms, one factor at a time. -/
theorem conj_of_factor₂ {A B D E A' B' D' E' : C} {e : A ⟶ B} {a : B ⟶ D} {b : D ⟶ E}
    {f : E ⟶ E'} {c : E' ⟶ D'} {d : D' ⟶ B'} {e' : B' ⟶ A'} {w : A ⟶ A'}
    (hw : e ≫ ((a ≫ b) ≫ f ≫ (c ≫ d)) ≫ e' = w) :
    w = ((e ≫ a) ≫ b) ≫ f ≫ (c ≫ d ≫ e') := by
  subst hw
  simp only [Category.assoc]

variable [MonoidalCategory C]

/-- A morphism is its left whiskering by the unit conjugated by left unitors. -/
theorem eq_leftUnitor_conj {X Y : C} (f : X ⟶ Y) :
    f = (λ_ X).inv ≫ 𝟙_ C ◁ f ≫ (λ_ Y).hom := by
  simp

/-- Conjugating a left whiskering by isomorphisms compatible with the whiskered factor. -/
theorem whiskerLeft_conj_of_factor {X A D E A' D' E' : C} {τ₁ : A ≅ X ⊗ D} {p₁ : D ≅ E}
    {P₁ : A ≅ X ⊗ E} {τ₂ : A' ≅ X ⊗ D'} {p₂ : D' ≅ E'} {P₂ : A' ≅ X ⊗ E'}
    (h₁ : τ₁.hom ≫ X ◁ p₁.hom = P₁.hom) (h₂ : τ₂.hom ≫ X ◁ p₂.hom = P₂.hom) (f : E ⟶ E') :
    τ₁.hom ≫ X ◁ (p₁.hom ≫ f ≫ p₂.inv) ≫ τ₂.inv = P₁.hom ≫ X ◁ f ≫ P₂.inv := by
  obtain rfl : P₁ = τ₁ ≪≫ whiskerLeftIso X p₁ := Iso.ext h₁.symm
  obtain rfl : P₂ = τ₂ ≪≫ whiskerLeftIso X p₂ := Iso.ext h₂.symm
  simp

/-- Conjugating a right whiskering by isomorphisms compatible with the whiskered factor. -/
theorem whiskerRight_conj_of_factor {Y A B D E F A' B' D' E' F' : C} {ψ₁ : A ≅ B}
    {P₁ : B ≅ D} {r₁ : D ≅ E ⊗ Y} {R₁ : A ≅ F ⊗ Y} {p₁ : F ≅ E} {ψ₂ : A' ≅ B'} {P₂ : B' ≅ D'}
    {r₂ : D' ≅ E' ⊗ Y} {R₂ : A' ≅ F' ⊗ Y} {p₂ : F' ≅ E'}
    (h₁ : ψ₁.hom ≫ P₁.hom ≫ r₁.hom = R₁.hom ≫ p₁.hom ▷ Y)
    (h₂ : ψ₂.hom ≫ P₂.hom ≫ r₂.hom = R₂.hom ≫ p₂.hom ▷ Y) (f : E ⟶ E') :
    ψ₁.inv ≫ (R₁.hom ≫ (p₁.hom ≫ f ≫ p₂.inv) ▷ Y ≫ R₂.inv) ≫ ψ₂.hom =
      P₁.hom ≫ (r₁.hom ≫ f ▷ Y ≫ r₂.inv) ≫ P₂.inv := by
  obtain rfl : P₁ = ψ₁.symm ≪≫ R₁ ≪≫ whiskerRightIso p₁ Y ≪≫ r₁.symm := by
    ext
    rw [show P₁.hom = ψ₁.inv ≫ (ψ₁.hom ≫ P₁.hom ≫ r₁.hom) ≫ r₁.inv by simp, h₁]
    simp
  obtain rfl : P₂ = ψ₂.symm ≪≫ R₂ ≪≫ whiskerRightIso p₂ Y ≪≫ r₂.symm := by
    ext
    rw [show P₂.hom = ψ₂.inv ≫ (ψ₂.hom ≫ P₂.hom ≫ r₂.hom) ≫ r₂.inv by simp, h₂]
    simp
  simp

/-- Left whiskering by a tensor product, one factor at a time. -/
theorem whiskerLeft_tensor_conj {A B P Q P' Q' : C} (r : P ⟶ B ⊗ Q) (f : Q ⟶ Q')
    (r' : B ⊗ Q' ⟶ P') :
    (A ◁ r ≫ (α_ A B Q).inv) ≫ (A ⊗ B) ◁ f ≫ ((α_ A B Q').hom ≫ A ◁ r') =
      A ◁ (r ≫ B ◁ f ≫ r') := by
  simp

end Generic

variable {K : Type u} [Field K] {q : K} {n : ℕ}

/-! ### Enlarging the padding -/

/-- Deleting an empty padding is the identity. -/
theorem padIso_zero_zero_hom {m : ℕ} (k : Fin m → ℕ) :
    (padIso K q n 0 0 k).hom = 𝟙 (spiderUpTensor K q n k) :=
  Category.comp_id _

/-- Inserting an empty padding is the identity. -/
theorem padIso_zero_zero_inv {m : ℕ} (k : Fin m → ℕ) :
    (padIso K q n 0 0 k).inv = 𝟙 (spiderUpTensor K q n k) :=
  Category.comp_id _

private theorem padMore_top {m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} {a₁ b₁ a₂ b₂ : ℕ}
    (h : IsLadderWeb K q n (pad0n n a₁ b₁ k) (pad0n n a₂ b₂ l)
      ((padIso K q n a₁ b₁ k).hom ≫ f ≫ (padIso K q n a₂ b₂ l).inv)) :
    ∀ d : ℕ, IsLadderWeb K q n (pad0n n a₁ (b₁ + d) k) (pad0n n a₂ (b₂ + d) l)
      ((padIso K q n a₁ (b₁ + d) k).hom ≫ f ≫ (padIso K q n a₂ (b₂ + d) l).inv)
  | 0 => h
  | d + 1 => by
    have hk := le_of_pad0n_le a₁ b₁ h.le_left
    have hl := le_of_pad0n_le a₂ b₂ h.le_right
    obtain ⟨τ₁, hτ₁, c₁⟩ := exists_padTopSucc (K := K) (q := q) a₁ (b₁ + d) hk
    obtain ⟨τ₂, hτ₂, c₂⟩ := exists_padTopSucc (K := K) (q := q) a₂ (b₂ + d) hl
    exact (hτ₁.conj hτ₂ ((padMore_top h d).whiskerLeft le_rfl)).of_eq
      (conj_of_factor₃ c₁ c₂ (elimTopIso_conj _))

private theorem padMore_zero {m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} {a₁ b₁ a₂ b₂ : ℕ}
    (h : IsLadderWeb K q n (pad0n n a₁ b₁ k) (pad0n n a₂ b₂ l)
      ((padIso K q n a₁ b₁ k).hom ≫ f ≫ (padIso K q n a₂ b₂ l).inv)) :
    ∀ c : ℕ, IsLadderWeb K q n (pad0n n (a₁ + c) b₁ k) (pad0n n (a₂ + c) b₂ l)
      ((padIso K q n (a₁ + c) b₁ k).hom ≫ f ≫ (padIso K q n (a₂ + c) b₂ l).inv)
  | 0 => h
  | c + 1 =>
    ((padMore_zero h c).whiskerLeft (Nat.zero_le n)).of_eq
      (conj_of_factor₂ (elimZeroIso_conj _))

/-- **Enlarging the padding** (`arXiv:1210.6437v4`, §5.3): a web that is a ladder web after
padding its source and target stays one after adding the same number of further $0$-strands
and of further $n$-strands to both paddings. -/
theorem IsLadderWeb.padMore {m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} {a₁ b₁ a₂ b₂ : ℕ}
    (h : IsLadderWeb K q n (pad0n n a₁ b₁ k) (pad0n n a₂ b₂ l)
      ((padIso K q n a₁ b₁ k).hom ≫ f ≫ (padIso K q n a₂ b₂ l).inv))
    (c d : ℕ) {A₁ B₁ A₂ B₂ : ℕ} (hA₁ : A₁ = a₁ + c) (hB₁ : B₁ = b₁ + d) (hA₂ : A₂ = a₂ + c)
    (hB₂ : B₂ = b₂ + d) :
    IsLadderWeb K q n (pad0n n A₁ B₁ k) (pad0n n A₂ B₂ l)
      ((padIso K q n A₁ B₁ k).hom ≫ f ≫ (padIso K q n A₂ B₂ l).inv) := by
  subst hA₁ hB₁ hA₂ hB₂
  exact padMore_zero (padMore_top h d) c

/-! ### Ladderable webs -/

/-- A morphism between tensor products of upward strands is *ladderable* if it becomes a
ladder web after putting `a₁` strands labelled $0$ and `b₁` strands labelled $n$ in front of
its source and `a₂` strands labelled $0$ and `b₂` strands labelled $n$ in front of its target
(`arXiv:1210.6437v4`, §5.3). For $n = 0$ the labels $0$ and $n$ agree and only the first kind
of padding is used. -/
def IsLadderable (K : Type u) [Field K] (q : K) (n : ℕ) {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ)
    (l : Fin m₂ → ℕ) (f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) : Prop :=
  ∃ a₁ b₁ a₂ b₂ : ℕ, (n = 0 → b₁ = 0 ∧ b₂ = 0) ∧
    IsLadderWeb K q n (pad0n n a₁ b₁ k) (pad0n n a₂ b₂ l)
      ((padIso K q n a₁ b₁ k).hom ≫ f ≫ (padIso K q n a₂ b₂ l).inv)

/-- A ladder web is ladderable. -/
theorem IsLadderWeb.isLadderable {m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (h : IsLadderWeb K q n k l f) :
    IsLadderable K q n k l f :=
  ⟨0, 0, 0, 0, fun _ ↦ ⟨rfl, rfl⟩,
    h.of_eq (eq_conj_of_eq_id (padIso_zero_zero_hom k) (padIso_zero_zero_inv l) f)⟩

namespace IsLadderable

/-- A morphism equal to a ladderable web is ladderable. -/
theorem of_eq {m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {f g : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (h : IsLadderable K q n k l f)
    (e : f = g) : IsLadderable K q n k l g := by
  subst e
  exact h

/-- The labels of the source of a ladderable web lie in $[0, n]$. -/
theorem le_left {m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (h : IsLadderable K q n k l f) :
    ∀ j, k j ≤ n := by
  obtain ⟨a₁, b₁, a₂, b₂, -, h⟩ := h
  exact le_of_pad0n_le a₁ b₁ h.le_left

/-- The labels of the target of a ladderable web lie in $[0, n]$. -/
theorem le_right {m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (h : IsLadderable K q n k l f) :
    ∀ j, l j ≤ n := by
  obtain ⟨a₁, b₁, a₂, b₂, -, h⟩ := h
  exact le_of_pad0n_le a₂ b₂ h.le_right

/-- The identity of a tensor product of upward strands with labels in $[0, n]$ is
ladderable. -/
theorem id {m : ℕ} {k : Fin m → ℕ} (hk : ∀ j, k j ≤ n) : IsLadderable K q n k k (𝟙 _) :=
  (IsLadderWeb.id k hk).isLadderable

/-- The zero morphism between tensor products of upward strands with labels in $[0, n]$ is
ladderable. -/
theorem zero {m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ} (hk : ∀ j, k j ≤ n)
    (hl : ∀ j, l j ≤ n) : IsLadderable K q n k l 0 :=
  ⟨m₂, 0, m₁, 0, fun _ ↦ ⟨rfl, rfl⟩,
    (IsLadderWeb.zero _ _ (by omega) (pad0n_le m₂ 0 hk) (pad0n_le m₁ 0 hl)).of_eq (by simp)⟩

/-- Scalar multiples of ladderable webs are ladderable. -/
theorem smul {m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (c : K)
    (h : IsLadderable K q n k l f) : IsLadderable K q n k l (c • f) := by
  obtain ⟨a₁, b₁, a₂, b₂, hn, h⟩ := h
  exact ⟨a₁, b₁, a₂, b₂, hn, (h.smul c).of_eq (by simp)⟩

/-- The negative of a ladderable web is ladderable. -/
theorem neg {m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    (h : IsLadderable K q n k l f) : IsLadderable K q n k l (-f) :=
  (h.smul (-1)).of_eq (by simp)

/-- **Composites of ladderable webs are ladderable** (`arXiv:1210.6437v4`, §5.3). -/
theorem comp {m₁ m₂ m₃ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ} {t : Fin m₃ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    {g : spiderUpTensor K q n l ⟶ spiderUpTensor K q n t}
    (hf : IsLadderable K q n k l f) (hg : IsLadderable K q n l t g) :
    IsLadderable K q n k t (f ≫ g) := by
  obtain ⟨a₁, b₁, a₂, b₂, hn, h⟩ := hf
  obtain ⟨a₂', b₂', a₃, b₃, hn', h'⟩ := hg
  have H := h.padMore (max a₂ a₂' - a₂) (max b₂ b₂' - b₂) rfl rfl
    (A₂ := max a₂ a₂') (B₂ := max b₂ b₂') (by omega) (by omega)
  have H' := h'.padMore (max a₂ a₂' - a₂') (max b₂ b₂' - b₂') (A₁ := max a₂ a₂')
    (B₁ := max b₂ b₂') (by omega) (by omega) rfl rfl
  exact ⟨_, _, _, _, fun h0 ↦ by
    obtain ⟨h1, h2⟩ := hn h0
    obtain ⟨h3, h4⟩ := hn' h0
    omega, (H.comp H').of_eq (by simp)⟩

/-- **Sums of ladderable webs are ladderable** (`arXiv:1210.6437v4`, §5.3). -/
theorem add {m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {f g : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    (hf : IsLadderable K q n k l f) (hg : IsLadderable K q n k l g) :
    IsLadderable K q n k l (f + g) := by
  by_cases hf0 : f = 0
  · exact hg.of_eq (by rw [hf0, zero_add])
  by_cases hg0 : g = 0
  · exact hf.of_eq (by rw [hg0, add_zero])
  obtain ⟨a₁, b₁, a₂, b₂, hn, h⟩ := hf
  obtain ⟨a₁', b₁', a₂', b₂', hn', h'⟩ := hg
  have hlen := h.length_eq
  have hlen' := h'.length_eq
  have hsum : b₁ * n + ∑ j, k j = b₂ * n + ∑ j, l j := by
    rcases h.eq_zero_or_sum_eq with h0 | hs
    · refine absurd ?_ hf0
      rw [← cancel_epi (padIso K q n a₁ b₁ k).hom, ← cancel_mono (padIso K q n a₂ b₂ l).inv]
      simpa using h0
    · rwa [sum_pad0n, sum_pad0n] at hs
  have hsum' : b₁' * n + ∑ j, k j = b₂' * n + ∑ j, l j := by
    rcases h'.eq_zero_or_sum_eq with h0 | hs
    · refine absurd ?_ hg0
      rw [← cancel_epi (padIso K q n a₁' b₁' k).hom, ← cancel_mono (padIso K q n a₂' b₂' l).inv]
      simpa using h0
    · rwa [sum_pad0n, sum_pad0n] at hs
  have hb : b₁ + b₂' = b₁' + b₂ := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · obtain ⟨h1, h2⟩ := hn h0
      obtain ⟨h3, h4⟩ := hn' h0
      omega
    · refine Nat.eq_of_mul_eq_mul_right hpos ?_
      rw [Nat.add_mul, Nat.add_mul]
      omega
  have H := h.padMore (max a₁ a₁' - a₁) (max b₁ b₁' - b₁) (A₁ := max a₁ a₁')
    (B₁ := max b₁ b₁') (by omega) (by omega) rfl rfl
  have H' := h'.padMore (max a₁ a₁' - a₁') (max b₁ b₁' - b₁') (A₁ := max a₁ a₁')
    (B₁ := max b₁ b₁') (A₂ := a₂ + (max a₁ a₁' - a₁)) (B₂ := b₂ + (max b₁ b₁' - b₁))
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨_, _, _, _, fun h0 ↦ by
    obtain ⟨h1, h2⟩ := hn h0
    obtain ⟨h3, h4⟩ := hn' h0
    omega, (H.add H').of_eq (by simp)⟩

/-- **Tensoring a ladderable web on the left with a strand** (`arXiv:1210.6437v4`, §5.3). -/
theorem whiskerLeft {x : ℕ} (hx : x ≤ n) {m₁ m₂ : ℕ}
    {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ} {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    (hf : IsLadderable K q n k l f) :
    IsLadderable K q n (finCons x k) (finCons x l) (Spider.strandObj K q n x ◁ f) := by
  have hk := hf.le_left
  have hl := hf.le_right
  obtain ⟨a₁, b₁, a₂, b₂, hn, h⟩ := hf
  obtain ⟨τ₁, hτ₁, c₁⟩ := exists_padSlide (K := K) (q := q) a₁ b₁ hx hk
  obtain ⟨τ₂, hτ₂, c₂⟩ := exists_padSlide (K := K) (q := q) a₂ b₂ hx hl
  exact ⟨a₁, b₁, a₂, b₂, hn, (hτ₁.conj hτ₂ (h.whiskerLeft hx)).of_eq
    (whiskerLeft_conj_of_factor c₁ c₂ f)⟩

/-- **Tensoring a ladderable web on the right with upward strands** (`arXiv:1210.6437v4`,
§5.3). -/
theorem whiskerRight {m : ℕ} {c : Fin m → ℕ} (hc : ∀ j, c j ≤ n) {m₁ m₂ : ℕ}
    {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ} {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    (hf : IsLadderable K q n k l f) :
    IsLadderable K q n (finPrepend k c) (finPrepend l c)
      ((spiderUpTensorPrependIso K q n k c).hom ≫ f ▷ spiderUpTensor K q n c ≫
        (spiderUpTensorPrependIso K q n l c).inv) := by
  have hk := hf.le_left
  have hl := hf.le_right
  obtain ⟨a₁, b₁, a₂, b₂, hn, h⟩ := hf
  obtain ⟨ψ₁, hψ₁, c₁⟩ := exists_padPrepend (K := K) (q := q) a₁ b₁ hk hc
  obtain ⟨ψ₂, hψ₂, c₂⟩ := exists_padPrepend (K := K) (q := q) a₂ b₂ hl hc
  exact ⟨a₁, b₁, a₂, b₂, hn, (hψ₁.symm.conj hψ₂.symm (h.whiskerRight hc)).of_eq
    (whiskerRight_conj_of_factor c₁ c₂ f)⟩

/-- **Tensoring a ladderable web on the left with upward strands** (`arXiv:1210.6437v4`,
§5.3). -/
theorem whiskerLeft_tensor {m₁ m₂ : ℕ} {k : Fin m₁ → ℕ}
    {l : Fin m₂ → ℕ} {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    (hf : IsLadderable K q n k l f) :
    ∀ {m : ℕ} {c : Fin m → ℕ} (_hc : ∀ j, c j ≤ n),
      IsLadderable K q n (finPrepend c k) (finPrepend c l)
        ((spiderUpTensorPrependIso K q n c k).hom ≫ spiderUpTensor K q n c ◁ f ≫
          (spiderUpTensorPrependIso K q n c l).inv)
  | 0, _, _ => hf.of_eq (eq_leftUnitor_conj f)
  | _ + 1, c, hc =>
    ((whiskerLeft_tensor hf (c := fun j ↦ c j.succ) fun j ↦ hc j.succ).whiskerLeft
      (hc 0)).of_eq ((whiskerLeft_tensor_conj _ f _).symm.trans
        (congrArg₂ (fun a b ↦ a ≫ _ ≫ b) (spiderUpTensorPrependIso_succ_hom c k).symm
          (spiderUpTensorPrependIso_succ_inv c l).symm))

/-- **Tensor products of ladderable webs are ladderable** (`arXiv:1210.6437v4`, §5.3). -/
theorem tensor {m₁ m₂ m₃ m₄ : ℕ} {k₁ : Fin m₁ → ℕ}
    {l₁ : Fin m₂ → ℕ} {k₂ : Fin m₃ → ℕ} {l₂ : Fin m₄ → ℕ}
    {f : spiderUpTensor K q n k₁ ⟶ spiderUpTensor K q n l₁}
    {g : spiderUpTensor K q n k₂ ⟶ spiderUpTensor K q n l₂}
    (hf : IsLadderable K q n k₁ l₁ f) (hg : IsLadderable K q n k₂ l₂ g) :
    IsLadderable K q n (finPrepend k₁ k₂) (finPrepend l₁ l₂)
      ((spiderUpTensorPrependIso K q n k₁ k₂).hom ≫ (f ⊗ₘ g) ≫
        (spiderUpTensorPrependIso K q n l₁ l₂).inv) :=
  ((hf.whiskerRight hg.le_left).comp (hg.whiskerLeft_tensor hf.le_right)).of_eq (by
    simp [tensorHom_def])

end IsLadderable

/-- Deleting the padding is ladderable (`arXiv:1210.6437v4`, §5.3). -/
theorem isLadderable_padIso_hom (a b : ℕ) (hb : n = 0 → b = 0) {m : ℕ} {k : Fin m → ℕ}
    (hk : ∀ j, k j ≤ n) :
    IsLadderable K q n (pad0n n a b k) k (padIso K q n a b k).hom :=
  ⟨0, 0, a, b, fun h0 ↦ ⟨rfl, hb h0⟩, (IsLadderWeb.id _ (pad0n_le a b hk)).of_eq
    ((congrArg₂ (· ≫ ·) (padIso_zero_zero_hom _) (Iso.hom_inv_id _)).trans
      (Category.comp_id _)).symm⟩

/-- Inserting the padding is ladderable (`arXiv:1210.6437v4`, §5.3). -/
theorem isLadderable_padIso_inv (a b : ℕ) (hb : n = 0 → b = 0) {m : ℕ} {k : Fin m → ℕ}
    (hk : ∀ j, k j ≤ n) :
    IsLadderable K q n k (pad0n n a b k) (padIso K q n a b k).inv :=
  ⟨a, b, 0, 0, fun h0 ↦ ⟨hb h0, rfl⟩, (IsLadderWeb.id _ (pad0n_le a b hk)).of_eq
    ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (padIso_zero_zero_inv _)).trans
      (Category.comp_id _))).trans (Iso.hom_inv_id _)).symm⟩

/-- The isomorphism between the tensor products labelled by two tuples with the same entries
is ladderable. -/
theorem isLadderable_congr_hom {m m' : ℕ} {k : Fin m → ℕ} {k' : Fin m' → ℕ}
    (h : List.ofFn k = List.ofFn k') (hk : ∀ j, k j ≤ n) :
    IsLadderable K q n k k' (spiderUpTensorCongr h).hom :=
  (IsLadderWeb.congr_hom h hk).isLadderable

/-- A web is ladderable if it is ladderable after inserting a padding of its target
(`arXiv:1210.6437v4`, §5.3). -/
theorem IsLadderable.of_comp_padIso_inv {m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} {a b : ℕ} (hb : n = 0 → b = 0)
    (hf : IsLadderable K q n k (pad0n n a b l) (f ≫ (padIso K q n a b l).inv)) :
    IsLadderable K q n k l f :=
  (hf.comp (isLadderable_padIso_hom a b hb (le_of_pad0n_le a b hf.le_right))).of_eq (by simp)

/-- A web is ladderable if it is ladderable after deleting a padding of its source
(`arXiv:1210.6437v4`, §5.3). -/
theorem IsLadderable.of_padIso_hom_comp {m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} {a b : ℕ} (hb : n = 0 → b = 0)
    (hf : IsLadderable K q n (pad0n n a b k) l ((padIso K q n a b k).hom ≫ f)) :
    IsLadderable K q n k l f :=
  ((isLadderable_padIso_inv a b hb (le_of_pad0n_le a b hf.le_left)).comp hf).of_eq (by simp)

/-! ### Ladders -/

/-- A morphism `f : k₁⁺ ⊗ ⋯ ⊗ k_{m₁}⁺ ⟶ l₁⁺ ⊗ ⋯ ⊗ l_{m₂}⁺` of `Spider K q n` *is a ladder* if,
after `a₁` strands labelled $0$ and `b₁` strands labelled $n$ are put in front of its source and
`a₂` strands labelled $0$ and `b₂` strands labelled $n$ in front of its target (`padIso`), it is
the image under `ladderToSpider` of a morphism of the ladder category (`IsLadderImage`). This is
the conclusion of Theorem 5.3.1 of `arXiv:1210.6437v4`. -/
@[expose] def IsLadder (K : Type u) [Field K] (q : K) (n : ℕ) {m₁ m₂ : ℕ}
    (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ)
    (f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) : Prop :=
  ∃ a₁ b₁ a₂ b₂ : ℕ, IsLadderImage K q n (pad0n n a₁ b₁ k) (pad0n n a₂ b₂ l)
    ((padIso K q n a₁ b₁ k).hom ≫ f ≫ (padIso K q n a₂ b₂ l).inv)

/-- A ladderable morphism is a ladder (`arXiv:1210.6437v4`, Theorem 5.3.1). -/
theorem IsLadderable.isLadder {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    (hf : IsLadderable K q n k l f) : IsLadder K q n k l f := by
  obtain ⟨a₁, b₁, a₂, b₂, -, h⟩ := hf
  exact ⟨a₁, b₁, a₂, b₂, h.isLadderImage⟩

end Papers.arxiv_1210_6437
