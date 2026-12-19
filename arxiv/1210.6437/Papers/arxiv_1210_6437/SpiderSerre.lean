/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.SpiderLemmas

/-!
# The Quantum Serre Relation in $\mathcal{S}p(\mathrm{SL}_n)$

Proves **Lemma 2.2.1, Eq. (2.13)** (`lem:consequences`, `eq:serre`) of `arXiv:1210.6437v4`, §2.2,
on three upward strands, in divided-power form (`Spider.rungE_serre_010`) and in elementary form
(`Spider.serre_web`, `Spider.serre_web_zero`).

The proof follows the paper: the $I = H$ relation (2.6) along the leftmost upright exposes a
central square, the square switch (2.10) rewrites it as a sum of two terms, and each term is a
composite of two rungs.

The argument only uses the vertices `merge` and `split` and the relations among them, so it is
carried out for `UpwardLadderData` in an arbitrary $K$-linear monoidal category. The mirror image
and the arrow reversal of an `UpwardLadderData` are again `UpwardLadderData` (in the monoidal
opposite and the opposite category), which gives the other three Serre relations in
`SpiderSerreSym.lean` without repeating the diagram chase.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-- A family of objects indexed by labels, with a merge vertex `obj k ⊗ obj l ⟶ obj m` and a
split vertex `obj m ⟶ obj k ⊗ obj l` for all triples of labels. -/
structure LadderVertexData (C : Type*) [Category* C] [MonoidalCategory C] where
  /-- The strand labelled $k$. -/
  obj : ℕ → C
  /-- The merge vertex $k \otimes l \to m$. -/
  merge (k l m : ℕ) : obj k ⊗ obj l ⟶ obj m
  /-- The split vertex $m \to k \otimes l$. -/
  split (m k l : ℕ) : obj m ⟶ obj k ⊗ obj l

namespace LadderVertexData

variable {C : Type*} [Category* C] [MonoidalCategory C] (V : LadderVertexData C)

/-- The rung $E^{(s)} : k \otimes l \to k' \otimes l'$: split $s$ off the left strand and merge
it into the right strand. -/
@[expose]
def rungE (s k l k' l' : ℕ) : V.obj k ⊗ V.obj l ⟶ V.obj k' ⊗ V.obj l' :=
  V.split k k' s ▷ V.obj l ≫ (α_ _ _ _).hom ≫ V.obj k' ◁ V.merge s l l'

/-- The rung $F^{(r)} : k \otimes l \to k' \otimes l'$: split $r$ off the right strand and merge
it into the left strand. -/
@[expose]
def rungF (r k l k' l' : ℕ) : V.obj k ⊗ V.obj l ⟶ V.obj k' ⊗ V.obj l' :=
  V.obj k ◁ V.split l r l' ≫ (α_ _ _ _).inv ≫ V.merge k r k' ▷ V.obj l'

end LadderVertexData

/-- Merge and split vertices in a $K$-linear monoidal category `C` satisfying the relations of
$\mathcal{S}p(\mathrm{SL}_n)$ among upward strands that are used in the proof of the Serre
relation: vertices vanish off their support, a strand labelled $0$ is the unit object, and
relations (2.6) and (2.10) of `arXiv:1210.6437v4` hold. -/
structure UpwardLadderData (K : Type u) [Field K] (q : K) (n : ℕ)
    (C : Type*) [Category* C] [Preadditive C] [Linear K C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]
    extends LadderVertexData C where
  /-- The strand labelled $0$ is the unit object. -/
  zeroIso : obj 0 ≅ 𝟙_ C
  merge_eq_zero {k l m : ℕ} (h : ¬(k + l = m ∧ m ≤ n)) : merge k l m = 0
  split_eq_zero {k l m : ℕ} (h : ¬(k + l = m ∧ m ≤ n)) : split m k l = 0
  merge_zero_left {l : ℕ} (hl : l ≤ n) : merge 0 l l = zeroIso.hom ▷ obj l ≫ (λ_ _).hom
  split_zero_left {l : ℕ} (hl : l ≤ n) : split l 0 l = (λ_ _).inv ≫ zeroIso.inv ▷ obj l
  merge_zero_right {k : ℕ} (hk : k ≤ n) : merge k 0 k = obj k ◁ zeroIso.hom ≫ (ρ_ _).hom
  split_zero_right {k : ℕ} (hk : k ≤ n) : split k k 0 = (ρ_ _).inv ≫ obj k ◁ zeroIso.inv
  /-- Eq. (2.6): merging is associative. -/
  merge_assoc {k l m a b c : ℕ} (ha : k + l = a) (hb : l + m = b) (hc : a + m = c)
      (hcn : c ≤ n) :
    merge k l a ▷ obj m ≫ merge a m c = (α_ _ _ _).hom ≫ obj k ◁ merge l m b ≫ merge k b c
  /-- Arrow reversal of Eq. (2.6): splitting is coassociative. -/
  split_coassoc {k l m a b c : ℕ} (ha : k + l = a) (hb : l + m = b) (hc : a + m = c)
      (hcn : c ≤ n) :
    split c a m ≫ split a k l ▷ obj m = split c k b ≫ obj k ◁ split b l m ≫ (α_ _ _ _).inv
  /-- Eq. (2.10): the square switch. -/
  rungE_comp_rungF {r s k l k₁ l₁ k₂ l₂ : ℕ} (hk : k₁ + s = k) (hl : l + s = l₁)
      (hk₂ : k₁ + r = k₂) (hl₂ : l₂ + r = l₁) (hkn : k ≤ n) (hln : l₁ ≤ n) (hk₂n : k₂ ≤ n) :
    toLadderVertexData.rungE s k l k₁ l₁ ≫ toLadderVertexData.rungF r k₁ l₁ k₂ l₂ =
      ∑ t ∈ Finset.range (min r s + 1), qBinom q ((k : ℤ) - l + r - s) t •
        (toLadderVertexData.rungF (r - t) k l (k + (r - t)) (l - (r - t)) ≫
          toLadderVertexData.rungE (s - t) (k + (r - t)) (l - (r - t)) k₂ l₂)
  /-- Mirror image of Eq. (2.10). -/
  rungF_comp_rungE {r s k l k₁ l₁ k₂ l₂ : ℕ} (hk : k + r = k₁) (hl : l₁ + r = l)
      (hk₂ : k₂ + s = k₁) (hl₂ : l₁ + s = l₂) (hk₁n : k₁ ≤ n) (hln : l ≤ n) (hl₂n : l₂ ≤ n) :
    toLadderVertexData.rungF r k l k₁ l₁ ≫ toLadderVertexData.rungE s k₁ l₁ k₂ l₂ =
      ∑ t ∈ Finset.range (min r s + 1), qBinom q ((l : ℤ) - k + s - r) t •
        (toLadderVertexData.rungE (s - t) k l (k - (s - t)) (l + (s - t)) ≫
          toLadderVertexData.rungF (r - t) (k - (s - t)) (l + (s - t)) k₂ l₂)

section SerreAbstract

variable {K : Type u} [Field K] {q : K} {n : ℕ}
variable {C : Type*} [Category* C] [Preadditive C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem serre_lhs_slide_left
    {A1 A2 O1 B B1 C0 C1 : C}
    (spA2 : A1 ⟶ A2 ⊗ O1) (m1b : O1 ⊗ B ⟶ B1)
    (spb1 : B1 ⟶ B ⊗ O1) (m1c : O1 ⊗ C0 ⟶ C1) :
    ((A1 ◁ m1b) ▷ C0) ≫ (α_ _ _ _).hom ≫ (A1 ◁ (spb1 ▷ C0)) ≫
      (A1 ◁ (α_ _ _ _).hom) ≫ (A1 ◁ (B ◁ m1c)) ≫ (α_ _ _ _).inv ≫
      ((spA2 ▷ B) ▷ C1) =
    ((spA2 ▷ (O1 ⊗ B)) ▷ C0) ≫ (((A2 ⊗ O1) ◁ m1b) ▷ C0) ≫ (α_ _ _ _).hom ≫
      ((A2 ⊗ O1) ◁ (spb1 ▷ C0)) ≫ ((A2 ⊗ O1) ◁ (α_ _ _ _).hom) ≫
      ((A2 ⊗ O1) ◁ (B ◁ m1c)) ≫ (α_ _ _ _).inv := by
  let M : (O1 ⊗ B) ⊗ C0 ⟶ B ⊗ C1 :=
    (m1b ▷ C0) ≫ (spb1 ▷ C0) ≫ (α_ _ _ _).hom ≫ (B ◁ m1c)
  have h1 : (A1 ◁ M) ≫ (α_ _ _ _).inv ≫ ((spA2 ▷ B) ▷ C1) =
      (spA2 ▷ ((O1 ⊗ B) ⊗ C0)) ≫ ((A2 ⊗ O1) ◁ M) ≫ (α_ _ _ _).inv := by
    rw [← associator_inv_naturality_left, ← Category.assoc, whisker_exchange spA2 M,
      Category.assoc]
  have h1' := congrArg ((α_ _ _ _).hom ≫ ·) h1
  rw [associator_naturality_middle_assoc]
  have h1'' : (α_ _ _ _).hom ≫ (A1 ◁ (m1b ▷ C0)) ≫ (A1 ◁ (spb1 ▷ C0)) ≫
      (A1 ◁ (α_ _ _ _).hom) ≫ (A1 ◁ (B ◁ m1c)) ≫ (α_ _ _ _).inv ≫
      ((spA2 ▷ B) ▷ C1) =
      ((spA2 ▷ (O1 ⊗ B)) ▷ C0) ≫ (α_ _ _ _).hom ≫
      ((A2 ⊗ O1) ◁ (m1b ▷ C0)) ≫ ((A2 ⊗ O1) ◁ (spb1 ▷ C0)) ≫
      ((A2 ⊗ O1) ◁ (α_ _ _ _).hom) ≫ ((A2 ⊗ O1) ◁ (B ◁ m1c)) ≫ (α_ _ _ _).inv := by
    rw [associator_naturality_left_assoc]
    simpa only [M, MonoidalCategory.whiskerLeft_comp, Category.assoc] using h1'
  rw [h1'', associator_naturality_middle_assoc]

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem serre_lhs_monoidal_chase
    {A A1 A2 O1 O2 B B1 C0 C1 : C}
    (spA1 : A ⟶ A1 ⊗ O1) (spA2 : A1 ⟶ A2 ⊗ O1) (spA_2 : A ⟶ A2 ⊗ O2)
    (sp11 : O2 ⟶ O1 ⊗ O1) (m1b : O1 ⊗ B ⟶ B1) (spb1 : B1 ⟶ B ⊗ O1) (m1c : O1 ⊗ C0 ⟶ C1)
    (hsp : spA1 ≫ (spA2 ▷ O1) = spA_2 ≫ (A2 ◁ sp11) ≫ (α_ A2 O1 O1).inv) :
    (((spA1 ▷ B) ≫ (α_ _ _ _).hom ≫ (A1 ◁ m1b)) ▷ C0) ≫
      (α_ _ _ _).hom ≫
      (A1 ◁ ((spb1 ▷ C0) ≫ (α_ _ _ _).hom ≫ (B ◁ m1c))) ≫
      (α_ _ _ _).inv ≫
      (((spA2 ▷ B) ≫ (α_ _ _ _).hom ≫ (A2 ◁ m1b)) ▷ C1) =
    ((spA_2 ▷ B) ▷ C0) ≫ ((α_ _ _ _).hom ▷ C0) ≫ (α_ _ _ _).hom ≫
      (A2 ◁ (((sp11 ▷ B) ≫ (α_ _ _ _).hom ≫ (O1 ◁ (m1b ≫ spb1)) ≫
        (α_ _ _ _).inv ≫ (m1b ▷ O1)) ▷ C0)) ≫
      (A2 ◁ (α_ _ _ _).hom) ≫ (A2 ◁ (B1 ◁ m1c)) ≫ (α_ _ _ _).inv := by
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  have hstep1_ext := congrArg (· ≫ (((α_ _ _ _).hom ▷ C1) ≫ ((A2 ◁ m1b) ▷ C1)))
    (serre_lhs_slide_left spA2 m1b spb1 m1c)
  simp only [Category.assoc] at hstep1_ext
  rw [hstep1_ext]
  have hfront : ((spA1 ▷ B) ▷ C0) ≫ ((α_ _ _ _).hom ▷ C0) ≫
      ((spA2 ▷ (O1 ⊗ B)) ▷ C0) =
      ((spA_2 ▷ B) ▷ C0) ≫
      (𝟙 _ ⊗≫ (A2 ◁ ((sp11 ▷ B) ▷ C0)) ⊗≫ 𝟙 (((A2 ⊗ O1) ⊗ (O1 ⊗ B)) ⊗ C0)) := by
    have hmid : (spA1 ▷ B) ≫ (α_ _ _ _).hom ≫ (spA2 ▷ (O1 ⊗ B)) =
        ((spA1 ≫ (spA2 ▷ O1)) ▷ B) ≫ (α_ _ _ _).hom := by
      symm
      rw [MonoidalCategory.comp_whiskerRight, Category.assoc, associator_naturality_left]
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight, hmid, hsp]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    monoidal
  have hfront_ext := congrArg (· ≫
    ((((A2 ⊗ O1) ◁ m1b) ▷ C0) ≫ (α_ _ _ _).hom ≫ ((A2 ⊗ O1) ◁ (spb1 ▷ C0)) ≫
      ((A2 ⊗ O1) ◁ (α_ _ _ _).hom) ≫ ((A2 ⊗ O1) ◁ (B ◁ m1c)) ≫ (α_ _ _ _).inv ≫
      ((α_ _ _ _).hom ▷ C1) ≫ ((A2 ◁ m1b) ▷ C1))) hfront
  simp only [Category.assoc] at hfront_ext
  rw [hfront_ext]
  have hswap : ((A2 ⊗ O1) ◁ (B ◁ m1c)) ≫ (α_ _ _ _).inv ≫
      ((α_ _ _ _).hom ▷ C1) ≫ ((A2 ◁ m1b) ▷ C1) =
      (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ▷ (O1 ⊗ C0)) ≫
      ((A2 ◁ m1b) ▷ (O1 ⊗ C0)) ≫ ((A2 ⊗ B1) ◁ m1c) := by
    rw [associator_inv_naturality_right_assoc]
    congr 1
    simpa only [MonoidalCategory.comp_whiskerRight, Category.assoc] using
      whisker_exchange ((α_ _ _ _).hom ≫ (A2 ◁ m1b)) m1c
  rw [hswap]
  monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem serre_term1_monoidal_chase
    {A A2 O1 O2 B Bm1 Bm12 B1 C0 C1 : C}
    (spA : A ⟶ A2 ⊗ O2) (spB : B ⟶ Bm1 ⊗ O1)
    (m2b : O2 ⊗ Bm1 ⟶ Bm12) (e : Bm12 ⟶ B1) (m1c : O1 ⊗ C0 ⟶ C1) :
    ((spA ▷ B) ▷ C0) ≫ ((α_ _ _ _).hom ▷ C0) ≫ (α_ _ _ _).hom ≫
      (A2 ◁ (((O2 ◁ spB) ≫ (α_ _ _ _).inv ≫ ((m2b ≫ e) ▷ O1)) ▷ C0)) ≫
      (A2 ◁ (α_ _ _ _).hom) ≫ (A2 ◁ (B1 ◁ m1c)) ≫ (α_ _ _ _).inv =
    (α_ _ _ _).hom ≫ (A ◁ ((spB ▷ C0) ≫ (α_ _ _ _).hom ≫ (Bm1 ◁ m1c))) ≫
      (α_ _ _ _).inv ≫
      (((spA ▷ Bm1) ≫ (α_ _ _ _).hom ≫ (A2 ◁ m2b)) ▷ C1) ≫
      ((A2 ◁ e) ▷ C1) := by
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  have hsw1 : ((m2b ▷ O1) ▷ C0) ≫ ((e ▷ O1) ▷ C0) ≫
      (α_ _ _ _).hom ≫ (B1 ◁ m1c) =
      (α_ _ _ _).hom ≫ ((O2 ⊗ Bm1) ◁ m1c) ≫ (m2b ▷ C1) ≫ (e ▷ C1) := by
    rw [← MonoidalCategory.comp_whiskerRight_assoc,
      ← MonoidalCategory.comp_whiskerRight, associator_naturality_left_assoc]
    congr 1
    simpa only [MonoidalCategory.comp_whiskerRight] using (whisker_exchange (m2b ≫ e) m1c).symm
  have hsw1' := congrArg (A2 ◁ ·) hsw1
  simp only [MonoidalCategory.whiskerLeft_comp] at hsw1'
  have hsw1_ext := congrArg (· ≫ (α_ _ _ _).inv) hsw1'
  simp only [Category.assoc] at hsw1_ext
  rw [hsw1_ext]
  have hsw3 : (A2 ◁ ((O2 ⊗ Bm1) ◁ m1c)) ≫ (A2 ◁ (m2b ▷ C1)) ≫
      (A2 ◁ (e ▷ C1)) ≫ (α_ _ _ _).inv =
      (A2 ◁ ((O2 ⊗ Bm1) ◁ m1c)) ≫ (α_ _ _ _).inv ≫
      ((A2 ◁ m2b) ▷ C1) ≫ ((A2 ◁ e) ▷ C1) := by
    rw [associator_inv_naturality_middle, associator_inv_naturality_middle_assoc]
  rw [hsw3]
  have hsw2 : ((spA ▷ B) ▷ C0) ≫ ((α_ _ _ _).hom ▷ C0) ≫ (α_ _ _ _).hom ≫
      (A2 ◁ ((O2 ◁ spB) ▷ C0)) =
      (α_ _ _ _).hom ≫ (A ◁ (spB ▷ C0)) ≫ (α_ _ _ _).inv ≫
      ((spA ▷ (Bm1 ⊗ O1)) ▷ C0) ≫ ((α_ _ _ _).hom ▷ C0) ≫ (α_ _ _ _).hom := by
    have h1 : (α_ _ _ _).hom ≫ (A ◁ (spB ▷ C0)) ≫ (α_ _ _ _).inv ≫
        ((spA ▷ (Bm1 ⊗ O1)) ▷ C0) =
        (α_ _ _ _).hom ≫ (spA ▷ (B ⊗ C0)) ≫ ((A2 ⊗ O2) ◁ (spB ▷ C0)) ≫ (α_ _ _ _).inv := by
      congr 1
      rw [← associator_inv_naturality_left, ← Category.assoc,
        whisker_exchange spA (spB ▷ C0), Category.assoc]
    have h1' := congrArg (· ≫ (((α_ _ _ _).hom ▷ C0) ≫ (α_ _ _ _).hom)) h1
    simp only [Category.assoc] at h1'
    rw [h1']
    monoidal
  have hsw2_ext := congrArg (· ≫
    ((A2 ◁ ((α_ _ _ _).inv ▷ C0)) ≫ (A2 ◁ (α_ _ _ _).hom) ≫
      (A2 ◁ ((O2 ⊗ Bm1) ◁ m1c)) ≫ (α_ _ _ _).inv ≫
      ((A2 ◁ m2b) ▷ C1) ≫ ((A2 ◁ e) ▷ C1))) hsw2
  simp only [Category.assoc] at hsw2_ext
  rw [hsw2_ext]
  have hsw4 : (A ◁ (Bm1 ◁ m1c)) ≫ (α_ _ _ _).inv ≫ ((spA ▷ Bm1) ▷ C1) =
      (α_ _ _ _).inv ≫ ((spA ▷ Bm1) ▷ (O1 ⊗ C0)) ≫ (((A2 ⊗ O2) ⊗ Bm1) ◁ m1c) := by
    rw [associator_inv_naturality_right_assoc]
    congr 1
    exact whisker_exchange (spA ▷ Bm1) m1c
  have hsw4_ext := congrArg (· ≫
    (((α_ _ _ _).hom ▷ C1) ≫ ((A2 ◁ m2b) ▷ C1) ≫ ((A2 ◁ e) ▷ C1))) hsw4
  simp only [Category.assoc] at hsw4_ext
  rw [hsw4_ext]
  monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem serre_term0_monoidal_chase
    {A A2 O1 O2 B B1 B2 C0 C1 : C}
    (spA : A ⟶ A2 ⊗ O2) (m2b : O2 ⊗ B ⟶ B2) (spb : B2 ⟶ B1 ⊗ O1) (m1c : O1 ⊗ C0 ⟶ C1) :
    ((spA ▷ B) ▷ C0) ≫ ((α_ _ _ _).hom ▷ C0) ≫ (α_ _ _ _).hom ≫
      (A2 ◁ ((m2b ≫ spb) ▷ C0)) ≫
      (A2 ◁ (α_ _ _ _).hom) ≫ (A2 ◁ (B1 ◁ m1c)) ≫ (α_ _ _ _).inv =
    (((spA ▷ B) ≫ (α_ _ _ _).hom ≫ (A2 ◁ m2b)) ▷ C0) ≫ (α_ _ _ _).hom ≫
      (A2 ◁ ((spb ▷ C0) ≫ (α_ _ _ _).hom ≫ (B1 ◁ m1c))) ≫ (α_ _ _ _).inv := by
  monoidal

namespace UpwardLadderData

variable (D : UpwardLadderData K q n C)

/-- The rung $E^{(s)}$ vanishes off its support. -/
theorem rungE_eq_zero {s k l k' l' : ℕ} (h : ¬(k' + s = k ∧ l + s = l' ∧ k ≤ n ∧ l' ≤ n)) :
    D.rungE s k l k' l' = 0 := by
  by_cases hs : k' + s = k ∧ k ≤ n
  · rw [LadderVertexData.rungE, D.merge_eq_zero (by omega)]
    simp
  · rw [LadderVertexData.rungE, D.split_eq_zero hs]
    simp

/-- The rung $F^{(r)}$ vanishes off its support. -/
theorem rungF_eq_zero {r k l k' l' : ℕ} (h : ¬(k + r = k' ∧ l' + r = l ∧ k' ≤ n ∧ l ≤ n)) :
    D.rungF r k l k' l' = 0 := by
  by_cases hs : r + l' = l ∧ l ≤ n
  · rw [LadderVertexData.rungF, D.merge_eq_zero (by omega)]
    simp
  · rw [LadderVertexData.rungF, D.split_eq_zero hs]
    simp

/-- The rung $E^{(0)}$ is the identity. -/
theorem rungE_zero {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) : D.rungE 0 k l k l = 𝟙 _ := by
  rw [LadderVertexData.rungE, D.split_zero_right hk, D.merge_zero_left hl]
  simp

/-- The rung $F^{(l)}$ that moves all of the right strand to the left is a merge vertex. -/
theorem rungF_full {k l m : ℕ} (hl : l ≤ n) :
    D.rungF l k l m 0 = D.merge k l m ≫ (ρ_ _).inv ≫ D.obj m ◁ D.zeroIso.inv := by
  rw [LadderVertexData.rungF, D.split_zero_right hl, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange,
    whiskerLeft_rightUnitor_inv, Category.assoc, Iso.hom_inv_id_assoc,
    rightUnitor_inv_naturality_assoc]

/-- The rung $E^{(s)}$ into a right strand labelled $0$ is a split vertex. -/
theorem rungE_right_zero {s k k' : ℕ} (hs : s ≤ n) :
    D.rungE s k 0 k' s = D.obj k ◁ D.zeroIso.hom ≫ (ρ_ _).hom ≫ D.split k k' s := by
  rw [LadderVertexData.rungE, D.merge_zero_right hs, MonoidalCategory.whiskerLeft_comp,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc, whiskerLeft_rightUnitor,
    Iso.hom_inv_id_assoc, rightUnitor_naturality]

/-- The central square of the Serre relation: the two terms of the square switch (2.10) for
$F^{(b)} E^{(1)}$ on $2 \otimes b$. -/
private theorem serre_inner_square {b : ℕ} (h2 : 2 ≤ n) (hbn : b + 1 ≤ n) :
    D.rungE 1 2 b 1 (b + 1) ≫ D.rungF b 1 (b + 1) (b + 1) 1 =
      D.merge 2 b (b + 2) ≫ D.split (b + 2) (b + 1) 1 + D.rungF (b - 1) 2 b (b + 1) 1 := by
  have hcoeff : ((2 : ℕ) : ℤ) - (b : ℤ) + (b : ℤ) - ((1 : ℕ) : ℤ) = 1 := by omega
  have hterm0 : D.rungF b 2 b (2 + b) 0 ≫ D.rungE 1 (2 + b) 0 (b + 1) 1 =
      D.merge 2 b (b + 2) ≫ D.split (b + 2) (b + 1) 1 := by
    rw [Nat.add_comm 2 b, D.rungF_full (by omega), D.rungE_right_zero (by omega)]
    simp
  rw [D.rungE_comp_rungF (r := b) (s := 1) (k := 2) (l := b) rfl rfl (by omega) (by omega)
    h2 hbn hbn, hcoeff]
  obtain rfl | hb := Nat.eq_zero_or_pos b
  · rw [D.rungF_eq_zero (r := 0 - 1) (by omega), add_zero]
    simpa [qBinom_zero_right] using hterm0
  · have h11 : qBinom q 1 1 = 1 := mod_cast qBinom_natCast_self q 1
    rw [Nat.min_eq_right hb, Finset.sum_range_succ, Finset.sum_range_one, qBinom_zero_right,
      h11, one_smul, one_smul, Nat.sub_zero, Nat.sub_zero, Nat.sub_self, hterm0,
      show 2 + (b - 1) = b + 1 by omega, show b - (b - 1) = 1 by omega,
      D.rungE_zero hbn (by omega), Category.comp_id]

/-- **The divided-power Serre relation** on three strands,
$E_0 E_1 E_0 = E_0^{(2)} E_1 + E_1 E_0^{(2)}$, where $E_0$ acts on the first two strands and
$E_1$ on the last two (`arXiv:1210.6437v4`, Lemma 2.2.1, Eq. (2.13)). Each term vanishes unless
its labels are in range. -/
theorem serre_E010 {a b c a₁ a' b₀ b₁ b₂ c' : ℕ}
    (ha₁ : a₁ + 1 = a) (hb₁ : b₁ = b + 1) (hb₂ : b₂ = b + 2) (hb₀ : b₀ = b - 1) :
    D.rungE 1 a b a₁ b₁ ▷ D.obj c ≫ (α_ _ _ _).hom ≫ D.obj a₁ ◁ D.rungE 1 b₁ c b c' ≫
        (α_ _ _ _).inv ≫ D.rungE 1 a₁ b a' b₁ ▷ D.obj c' =
      D.rungE 2 a b a' b₂ ▷ D.obj c ≫ (α_ _ _ _).hom ≫ D.obj a' ◁ D.rungE 1 b₂ c b₁ c' ≫
          (α_ _ _ _).inv +
        (α_ _ _ _).hom ≫ D.obj a ◁ D.rungE 1 b c b₀ c' ≫ (α_ _ _ _).inv ≫
          D.rungE 2 a b₀ a' b₁ ▷ D.obj c' := by
  subst hb₁ hb₂ hb₀
  by_cases hin : a' + 1 = a₁ ∧ a ≤ n ∧ b + 1 ≤ n
  · obtain ⟨ha', han, hbn⟩ := hin
    have hco := D.split_coassoc (k := a') (l := 1) (m := 1) ha' rfl ha₁ han
    refine (serre_lhs_monoidal_chase (D.split a a₁ 1) (D.split a₁ a' 1) (D.split a a' 2)
      (D.split 2 1 1) (D.merge 1 b (b + 1)) (D.split (b + 1) b 1) (D.merge 1 c c') hco).trans ?_
    have hinner : D.split 2 1 1 ▷ D.obj b ≫ (α_ _ _ _).hom ≫
        D.obj 1 ◁ (D.merge 1 b (b + 1) ≫ D.split (b + 1) b 1) ≫ (α_ _ _ _).inv ≫
        D.merge 1 b (b + 1) ▷ D.obj 1 =
        D.rungE 1 2 b 1 (b + 1) ≫ D.rungF b 1 (b + 1) (b + 1) 1 := by
      simp only [LadderVertexData.rungE, LadderVertexData.rungF,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hinner, serre_inner_square D (by omega) hbn, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
      Preadditive.comp_add, Preadditive.comp_add]
    congr 1
    · exact serre_term0_monoidal_chase _ _ _ _
    · have h := serre_term1_monoidal_chase (D.split a a' 2) (D.split b (b - 1) 1)
        (D.merge 2 (b - 1) (b + 1)) (𝟙 _) (D.merge 1 c c')
      simp only [Category.comp_id, MonoidalCategory.whiskerLeft_id,
        MonoidalCategory.id_whiskerRight] at h
      exact h
  · have h2 : D.rungE 2 a b a' (b + 2) = 0 := D.rungE_eq_zero (by omega)
    have h3 : D.rungE 2 a (b - 1) a' (b + 1) = 0 := D.rungE_eq_zero (by omega)
    have h1 : D.rungE 1 a b a₁ (b + 1) = 0 ∨ D.rungE 1 a₁ b a' (b + 1) = 0 := by
      by_cases h : a ≤ n ∧ b + 1 ≤ n
      · exact .inr (D.rungE_eq_zero (by omega))
      · exact .inl (D.rungE_eq_zero (by omega))
    obtain h1 | h1 := h1 <;> simp [h1, h2, h3]

end UpwardLadderData

end SerreAbstract

section SerreWeb

variable {K : Type u} [Field K] {q : K} {n : ℕ}

/-- The upward strands of $\mathcal{S}p(\mathrm{SL}_n)$ with their merge and split vertices. -/
@[expose]
def spiderUpwardData (K : Type u) [Field K] (q : K) (n : ℕ) :
    UpwardLadderData K q n (Spider K q n) where
  obj k := Spider.strandObj K q n k
  merge := Spider.merge K q n
  split := Spider.split K q n
  zeroIso := Spider.strandZeroIso K q n
  merge_eq_zero := Spider.merge_eq_zero
  split_eq_zero := Spider.split_eq_zero
  merge_zero_left := Spider.merge_zero_left
  split_zero_left := Spider.split_zero_left
  merge_zero_right := Spider.merge_zero_right
  split_zero_right := Spider.split_zero_right
  merge_assoc ha hb hc _ := Spider.merge_assoc ha hb hc
  split_coassoc ha hb hc _ := Spider.split_coassoc ha hb hc
  rungE_comp_rungF := Spider.rungE_comp_rungF_of_le
  rungF_comp_rungE := Spider.rungF_comp_rungE_of_le

namespace Spider

/-- **Lemma 2.2.1, Eq. (2.13)** (`lem:consequences`, `eq:serre`) of `arXiv:1210.6437v4` in
divided-power form: on three upward strands $a \otimes b \otimes c$,
$E_0 E_1 E_0 = E_0^{(2)} E_1 + E_1 E_0^{(2)}$, where $E_0$ acts on the first two strands and
$E_1$ on the last two. Each term vanishes unless its labels are in range. -/
theorem rungE_serre_010 {a b c a₁ a' b₀ b₁ b₂ c' : ℕ}
    (ha₁ : a₁ + 1 = a) (hb₁ : b₁ = b + 1) (hb₂ : b₂ = b + 2) (hb₀ : b₀ = b - 1) :
    rungE K q n 1 a b a₁ b₁ ▷ strandObj K q n c ≫ (α_ _ _ _).hom ≫
        strandObj K q n a₁ ◁ rungE K q n 1 b₁ c b c' ≫ (α_ _ _ _).inv ≫
        rungE K q n 1 a₁ b a' b₁ ▷ strandObj K q n c' =
      rungE K q n 2 a b a' b₂ ▷ strandObj K q n c ≫ (α_ _ _ _).hom ≫
          strandObj K q n a' ◁ rungE K q n 1 b₂ c b₁ c' ≫ (α_ _ _ _).inv +
        (α_ _ _ _).hom ≫ strandObj K q n a ◁ rungE K q n 1 b c b₀ c' ≫ (α_ _ _ _).inv ≫
          rungE K q n 2 a b₀ a' b₁ ▷ strandObj K q n c' :=
  (spiderUpwardData K q n).serre_E010 ha₁ hb₁ hb₂ hb₀

/-- **Lemma 2.2.1, Eq. (2.13)** (`lem:consequences`, `eq:serre`) of `arXiv:1210.6437v4`: the
quantum Serre relation $E_0 E_0 E_1 - [2]_q E_0 E_1 E_0 + E_1 E_0 E_0 = 0$ for webs, where $E_0$
is the rung labelled $1$ from the first to the second strand and $E_1$ the rung labelled $1$ from
the second to the third. The three terms are the three ladders of (2.13), read from bottom to
top, from $(a + 2)^+ \otimes (b + 1)^+ \otimes c^+$ to $a^+ \otimes (b + 2)^+ \otimes (c + 1)^+$;
every web vanishes when one of its labels exceeds $n$. The case in which the middle strand at the
bottom is labelled $0$, where the third ladder does not exist, is `Spider.serre_web_zero`. -/
theorem serre_web (hq : q - q⁻¹ ≠ 0) (a b c : ℕ) :
    (rungE K q n 1 (a + 2) (b + 1) (a + 1) (b + 2) ≫ rungE K q n 1 (a + 1) (b + 2) a (b + 3)) ▷
            strandObj K q n c ≫ (α_ _ _ _).hom ≫
          strandObj K q n a ◁ rungE K q n 1 (b + 3) c (b + 2) (c + 1) ≫ (α_ _ _ _).inv -
        quantumInteger q 2 •
          (rungE K q n 1 (a + 2) (b + 1) (a + 1) (b + 2) ▷ strandObj K q n c ≫ (α_ _ _ _).hom ≫
            strandObj K q n (a + 1) ◁ rungE K q n 1 (b + 2) c (b + 1) (c + 1) ≫ (α_ _ _ _).inv ≫
            rungE K q n 1 (a + 1) (b + 1) a (b + 2) ▷ strandObj K q n (c + 1)) +
        (α_ _ _ _).hom ≫ strandObj K q n (a + 2) ◁ rungE K q n 1 (b + 1) c b (c + 1) ≫
          (α_ _ _ _).inv ≫
          (rungE K q n 1 (a + 2) b (a + 1) (b + 1) ≫ rungE K q n 1 (a + 1) (b + 1) a (b + 2)) ▷
            strandObj K q n (c + 1) = 0 := by
  have hq2 : qBinom q ((1 + 1 : ℕ) : ℤ) 1 = quantumInteger q 2 := by
    simpa using qBinom_one_right hq (2 : ℤ)
  rw [rungE_comp_rungE rfl rfl, rungE_comp_rungE rfl rfl, hq2,
    rungE_serre_010 (c' := c + 1) (b₀ := b) rfl rfl rfl rfl]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_add]
  abel

/-- **Lemma 2.2.1, Eq. (2.13)** of `arXiv:1210.6437v4` when the middle strand at the bottom is
labelled $0$: no rung leaves that strand, the third ladder of (2.13) does not exist, and the
relation reads $E_0 E_0 E_1 = [2]_q E_0 E_1 E_0$ from $(a + 2)^+ \otimes 0^+ \otimes c^+$ to
$a^+ \otimes 1^+ \otimes (c + 1)^+$. -/
theorem serre_web_zero (hq : q - q⁻¹ ≠ 0) (a c : ℕ) :
    (rungE K q n 1 (a + 2) 0 (a + 1) 1 ≫ rungE K q n 1 (a + 1) 1 a 2) ▷ strandObj K q n c ≫
        (α_ _ _ _).hom ≫ strandObj K q n a ◁ rungE K q n 1 2 c 1 (c + 1) ≫ (α_ _ _ _).inv =
      quantumInteger q 2 •
        (rungE K q n 1 (a + 2) 0 (a + 1) 1 ▷ strandObj K q n c ≫ (α_ _ _ _).hom ≫
          strandObj K q n (a + 1) ◁ rungE K q n 1 1 c 0 (c + 1) ≫ (α_ _ _ _).inv ≫
          rungE K q n 1 (a + 1) 0 a 1 ▷ strandObj K q n (c + 1)) := by
  have hq2 : qBinom q ((1 + 1 : ℕ) : ℤ) 1 = quantumInteger q 2 := by
    simpa using qBinom_one_right hq (2 : ℤ)
  rw [rungE_comp_rungE rfl rfl, hq2,
    rungE_serre_010 (c' := c + 1) (b₀ := 0) rfl rfl rfl rfl,
    rungE_eq_zero (s := 1) (k := 0) (l := c) (k' := 0) (by omega)]
  simp

end Spider

end SerreWeb

end Papers.arxiv_1210_6437
