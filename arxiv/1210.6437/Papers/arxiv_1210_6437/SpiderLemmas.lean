/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.Spider

/-!
# Additional Relations and Lemma 2.1(2.13) in $\mathcal{S}p(\mathrm{SL}_n)$

Exposes the remaining defining relations of `Spider K q n` (`assoc_merge`, `coassoc_split`,
`bigon2_right`, `square_removal_F`, `square_switch_FE`, `square_switch_EF`, and tag migration),
proves **Lemma 2.1, Eq. (2.13)** (`Spider.serre_web`) together with its divided-power and
mirror/arrow-reversed variants, and proves the adjacent ladder commutation identities
(`eq:IHlad`, `eq:IHlad2`) needed for Proposition 5.2.1 (`prop:psi`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing TauCeti

namespace Papers.arxiv_1210_6437

universe u

section NamedRelations

variable {K : Type u} [Field K] {q : K} {n : ℕ}

private theorem toSpider_map_eqToIso {A B : FreeSpider K n} (h : A = B) :
    (toSpider K q n).map (eqToIso h).hom =
      (eqToIso (congrArg (toSpider K q n).obj h)).hom := by
  subst h; simp

private theorem spider_rel_eq_zero {X Y : FreeSpider K n} {f : X ⟶ Y}
    (hf : SpiderRelPred K q n f) :
    (toSpider K q n).map f = 0 := by
  have hrel : (spiderIdeal K q n).rel f 0 :=
    (MorphismIdeal.rel_iff (spiderIdeal K q n).toMorphismIdeal).mpr (by
      rw [sub_zero]
      exact mem_monoidalIdealOfGen_of (K := K) (SpiderRelPred K q n) hf)
  simpa using (CategoryTheory.Quotient.sound (r := (spiderIdeal K q n).rel) hrel)

/-- Mirror of Eq. (2.5): antiparallel right bigon evaluation. -/
theorem Spider.bigon2_right (k l : ℕ) (hkl : k + l ≤ n) :
    (toSpider K q n).map (FreeSpider.bigonRight K n k l hkl) =
      qBinom q ((n - k : ℕ) : ℤ) l • 𝟙 (Spider.strandObj K q n k .up) := by
  have hz := spider_rel_eq_zero (K := K) (q := q) (n := n)
    (SpiderRelPred.bigon2_right k l hkl)
  rw [(toSpider K q n).map_sub, (toSpider K q n).map_smul,
    CategoryTheory.Functor.map_id, sub_eq_zero] at hz
  exact hz

/-- Eq. (2.6) `eq:IH`: associativity of `Spider.merge0n`. -/
theorem Spider.assoc_merge (k l m : ℕ) (hklm : k + l + m ≤ n) :
    (Spider.merge0n K q n k l (by omega) ▷ Spider.strandObj K q n m .up) ≫
        Spider.merge0n K q n (k + l) m hklm =
      (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
          (Spider.strandObj K q n m .up)).hom ≫
        (Spider.strandObj K q n k .up ◁ Spider.merge0n K q n l m (by omega)) ≫
        Spider.merge0n K q n k (l + m) (by omega) ≫
        (eqToIso (by rw [Nat.add_assoc])).hom := by
  have hz := spider_rel_eq_zero (K := K) (q := q) (n := n)
    (SpiderRelPred.assoc_merge k l m hklm)
  rw [(toSpider K q n).map_sub, sub_eq_zero] at hz
  simp only [CategoryTheory.Functor.map_comp] at hz
  have h1 : FreeSpider.strandObj K n (k + (l + m)) .up =
      FreeSpider.strandObj K n (k + l + m) .up := by rw [Nat.add_assoc]
  rw [toSpider_map_eqToIso h1] at hz
  exact hz

/-- Arrow reversal of Eq. (2.6): coassociativity of `Spider.split0n`. -/
theorem Spider.coassoc_split (k l m : ℕ) (hklm : k + l + m ≤ n) :
    Spider.split0n K q n (k + l) m hklm ≫
        (Spider.split0n K q n k l (by omega) ▷ Spider.strandObj K q n m .up) =
      (eqToIso (by rw [Nat.add_assoc])).hom ≫
        Spider.split0n K q n k (l + m) (by omega) ≫
        (Spider.strandObj K q n k .up ◁ Spider.split0n K q n l m (by omega)) ≫
        (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
          (Spider.strandObj K q n m .up)).inv := by
  have hz := spider_rel_eq_zero (K := K) (q := q) (n := n)
    (SpiderRelPred.coassoc_split k l m hklm)
  rw [(toSpider K q n).map_sub, sub_eq_zero] at hz
  simp only [CategoryTheory.Functor.map_comp] at hz
  have h1 : FreeSpider.strandObj K n (k + l + m) .up =
      FreeSpider.strandObj K n (k + (l + m)) .up := by rw [Nat.add_assoc]
  rw [toSpider_map_eqToIso h1] at hz
  exact hz

/-- Mirror reflection of Eq. (2.9): square removal $F^{(r)} F^{(s)} = \qBinomial{r+s}{r}
F^{(r+s)}$. -/
theorem Spider.square_removal_F (k l r s : ℕ) (hk : k ≤ n) (hl : l ≤ n)
    (hrs : r + s ≤ l) (hkrs : k + (r + s) ≤ n) :
    Spider.ladderF K q n k l s ≫ Spider.ladderF K q n (k + s) (l - s) r ≫
        ((eqToIso (by rw [Nat.add_assoc, Nat.add_comm s r])).hom ⊗ₘ
          (eqToIso (by rw [Nat.sub_sub, Nat.add_comm s r])).hom) =
      qBinom q ((r + s : ℕ) : ℤ) r • Spider.ladderF K q n k l (r + s) := by
  have hz := spider_rel_eq_zero (K := K) (q := q) (n := n)
    (SpiderRelPred.square_removal_F k l r s hk hl hrs hkrs)
  rw [(toSpider K q n).map_sub, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    (toSpider K q n).map_smul, sub_eq_zero] at hz
  have h1 : FreeSpider.strandObj K n (k + s + r) .up =
      FreeSpider.strandObj K n (k + (r + s)) .up := by rw [Nat.add_assoc, Nat.add_comm s r]
  have h2 : FreeSpider.strandObj K n (l - s - r) .up =
      FreeSpider.strandObj K n (l - (r + s)) .up := by rw [Nat.sub_sub, Nat.add_comm s r]
  have hten : (toSpider K q n).map ((eqToIso h1).hom ⊗ₘ (eqToIso h2).hom) =
      ((eqToIso (congrArg (toSpider K q n).obj h1)).hom ⊗ₘ
        (eqToIso (congrArg (toSpider K q n).obj h2)).hom) := by
    change (toSpider K q n).map (eqToIso h1).hom ⊗ₘ (toSpider K q n).map (eqToIso h2).hom = _
    rw [toSpider_map_eqToIso h1, toSpider_map_eqToIso h2]
  rw [hten] at hz
  exact hz

/-- Eq. (2.10) `eq:commutation`: square switch $F^{(r)} E^{(s)} = \sum_t \qBinomial{k-l+r-s}{t}
E^{(s-t)} F^{(r-t)}$. -/
theorem Spider.square_switch_FE (k l r s : ℕ) (hk : k ≤ n) (hl : l ≤ n)
    (hs : s ≤ k) (hls : l + s ≤ n) (hr : r ≤ l + s) (hkr : k - s + r ≤ n) :
    Spider.ladderE K q n k l s ≫ Spider.ladderF K q n (k - s) (l + s) r =
      ∑ t ∈ Finset.range (min r s + 1),
        if ht : t ≤ min r s ∧ r - t ≤ l ∧ k + (r - t) ≤ n then
          qBinom q ((k : ℤ) - l + r - s) t •
            (Spider.ladderF K q n k l (r - t) ≫
              Spider.ladderE K q n (k + (r - t)) (l - (r - t)) (s - t) ≫
              ((eqToIso (by congr 1; omega)).hom ⊗ₘ
                (eqToIso (by congr 1; omega)).hom))
        else 0 := by
  have hz := spider_rel_eq_zero (K := K) (q := q) (n := n)
    (SpiderRelPred.square_switch_FE k l r s hk hl hs hls hr hkr)
  rw [(toSpider K q n).map_sub, CategoryTheory.Functor.map_comp,
    (toSpider K q n).map_sum, sub_eq_zero] at hz
  change (toSpider K q n).map (FreeSpider.ladderE K n k l s) ≫
      (toSpider K q n).map (FreeSpider.ladderF K n (k - s) (l + s) r) = _
  rw [hz]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs with ht
  · rw [(toSpider K q n).map_smul, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    congr 3
    have h1 : FreeSpider.strandObj K n (k + (r - t) - (s - t)) .up =
        FreeSpider.strandObj K n (k - s + r) .up := by congr 1; omega
    have h2 : FreeSpider.strandObj K n (l - (r - t) + (s - t)) .up =
        FreeSpider.strandObj K n (l + s - r) .up := by congr 1; omega
    change (toSpider K q n).map (eqToIso h1).hom ⊗ₘ (toSpider K q n).map (eqToIso h2).hom = _
    rw [toSpider_map_eqToIso h1, toSpider_map_eqToIso h2]
    rfl
  · exact (toSpider K q n).map_zero _ _

/-- Mirror reflection of Eq. (2.10): square switch $E^{(s)} F^{(r)}$. -/
theorem Spider.square_switch_EF (k l r s : ℕ) (hk : k ≤ n) (hl : l ≤ n)
    (hr : r ≤ l) (hkr : k + r ≤ n) (hs : s ≤ k + r) (hls : l - r + s ≤ n) :
    Spider.ladderF K q n k l r ≫ Spider.ladderE K q n (k + r) (l - r) s =
      ∑ t ∈ Finset.range (min r s + 1),
        if ht : t ≤ min r s ∧ s - t ≤ k ∧ l + (s - t) ≤ n then
          qBinom q ((l : ℤ) - k + s - r) t •
            (Spider.ladderE K q n k l (s - t) ≫
              Spider.ladderF K q n (k - (s - t)) (l + (s - t)) (r - t) ≫
              ((eqToIso (by congr 1; omega)).hom ⊗ₘ
                (eqToIso (by congr 1; omega)).hom))
        else 0 := by
  have hz := spider_rel_eq_zero (K := K) (q := q) (n := n)
    (SpiderRelPred.square_switch_EF k l r s hk hl hr hkr hs hls)
  rw [(toSpider K q n).map_sub, CategoryTheory.Functor.map_comp,
    (toSpider K q n).map_sum, sub_eq_zero] at hz
  change (toSpider K q n).map (FreeSpider.ladderF K n k l r) ≫
      (toSpider K q n).map (FreeSpider.ladderE K n (k + r) (l - r) s) = _
  rw [hz]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs with ht
  · rw [(toSpider K q n).map_smul, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    congr 3
    have h1 : FreeSpider.strandObj K n (k - (s - t) + (r - t)) .up =
        FreeSpider.strandObj K n (k + r - s) .up := by congr 1; omega
    have h2 : FreeSpider.strandObj K n (l + (s - t) - (r - t)) .up =
        FreeSpider.strandObj K n (l - r + s) .up := by congr 1; omega
    change (toSpider K q n).map (eqToIso h1).hom ⊗ₘ (toSpider K q n).map (eqToIso h2).hom = _
    rw [toSpider_map_eqToIso h1, toSpider_map_eqToIso h2]
    rfl
  · exact (toSpider K q n).map_zero _ _

/-- Eq. (2.7) `eq:tag-migration` in `Spider K q n`. -/
theorem Spider.tag_migration1 (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    (toSpider K q n).map (FreeSpider.tagMig1LHS K n k l hk hl hkl) =
      (toSpider K q n).map (FreeSpider.tagMig1RHS K n k l hk hl hkl) := by
  have hz := spider_rel_eq_zero (K := K) (q := q) (n := n)
    (SpiderRelPred.tag_migration1 k l hk hl hkl)
  rwa [(toSpider K q n).map_sub, sub_eq_zero] at hz

/-- Eq. (2.8) `eq:tag-migration2` in `Spider K q n`. -/
theorem Spider.tag_migration2 (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    (toSpider K q n).map (FreeSpider.tagMig2LHS K n k l hk hl hkl) =
      (toSpider K q n).map (FreeSpider.tagMig2RHS K n k l hk hl hkl) := by
  have hz := spider_rel_eq_zero (K := K) (q := q) (n := n)
    (SpiderRelPred.tag_migration2 k l hk hl hkl)
  rwa [(toSpider K q n).map_sub, sub_eq_zero] at hz

/-- Mirror reflection of Eq. (2.7) in `Spider K q n`. -/
theorem Spider.tag_migration1_mirror (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    (toSpider K q n).map (FreeSpider.tagMig1MirrorLHS K n k l hk hl hkl) =
      (toSpider K q n).map (FreeSpider.tagMig1MirrorRHS K n k l hk hl hkl) := by
  have hz := spider_rel_eq_zero (K := K) (q := q) (n := n)
    (SpiderRelPred.tag_migration1_mirror k l hk hl hkl)
  rwa [(toSpider K q n).map_sub, sub_eq_zero] at hz

/-- Mirror reflection of Eq. (2.8) in `Spider K q n`. -/
theorem Spider.tag_migration2_mirror (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    (toSpider K q n).map (FreeSpider.tagMig2MirrorLHS K n k l hk hl hkl) =
      (toSpider K q n).map (FreeSpider.tagMig2MirrorRHS K n k l hk hl hkl) := by
  have hz := spider_rel_eq_zero (K := K) (q := q) (n := n)
    (SpiderRelPred.tag_migration2_mirror k l hk hl hkl)
  rwa [(toSpider K q n).map_sub, sub_eq_zero] at hz

end NamedRelations

/-! ### 2. Unfolding and boundary lemmas for `merge0n`, `split0n`, `ladderE`, `ladderF` -/

section LadderHelpers

variable {K : Type u} [Field K] {q : K} {n : ℕ}

theorem Spider.strandObj_zero (dir : StrandDir := .up) :
    Spider.strandObj K q n 0 dir = 𝟙_ (Spider K q n) :=
  congrArg (toSpider K q n).obj (FreeSpider.strandObj_zero dir)

theorem Spider.merge0n_zero_left (l : ℕ) (hl : 0 + l ≤ n) :
    Spider.merge0n K q n 0 l hl =
      ((eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n))).hom ▷ _) ≫
        (λ_ (Spider.strandObj K q n l .up)).hom ≫
        (eqToIso (by rw [Nat.zero_add])).hom := by
  have hfree : FreeSpider.merge0n K n 0 l hl =
      ((eqToIso (FreeSpider.strandObj_zero (K := K) (n := n))).hom ▷ _) ≫
        (λ_ (FreeSpider.strandObj K n l .up)).hom ≫
        (eqToIso (by rw [Nat.zero_add])).hom := by
    unfold FreeSpider.merge0n; simp only [↓reduceDIte]
  have hmap := congrArg (toSpider K q n).map hfree
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hmap
  change (toSpider K q n).map (FreeSpider.merge0n K n 0 l hl) = _
  rw [hmap]
  change ((toSpider K q n).map (eqToIso (FreeSpider.strandObj_zero (K := K) (n := n))).hom ▷ _) ≫
      (λ_ (Spider.strandObj K q n l .up)).hom ≫
      (toSpider K q n).map (eqToIso (by rw [Nat.zero_add])).hom = _
  rw [toSpider_map_eqToIso, toSpider_map_eqToIso]
  rfl

theorem Spider.merge0n_zero_right (k : ℕ) (hk : k + 0 ≤ n) :
    Spider.merge0n K q n k 0 hk =
      (_ ◁ (eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n))).hom) ≫
        (ρ_ (Spider.strandObj K q n k .up)).hom ≫
        (eqToIso (by rw [Nat.add_zero])).hom := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [Spider.merge0n_zero_left]
    have h0 : Spider.strandObj K q n 0 .up = 𝟙_ (Spider K q n) := Spider.strandObj_zero
    have hgen : ∀ {I0 : Spider K q n} (h : I0 = 𝟙_ (Spider K q n)),
        ((eqToIso h).hom ▷ I0) ≫ (λ_ I0).hom ≫ (eqToIso rfl).hom =
          (I0 ◁ (eqToIso h).hom) ≫ (ρ_ I0).hom ≫ (eqToIso rfl).hom := by
      intro I0 h; subst h
      simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_whiskerRight,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
      monoidal
    exact hgen h0
  · have hfree : FreeSpider.merge0n K n k 0 hk =
        (_ ◁ (eqToIso (FreeSpider.strandObj_zero (K := K) (n := n))).hom) ≫
          (ρ_ (FreeSpider.strandObj K n k .up)).hom ≫
          (eqToIso (by rw [Nat.add_zero])).hom := by
      unfold FreeSpider.merge0n; simp only [hk0, ↓reduceDIte]
    have hmap := congrArg (toSpider K q n).map hfree
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hmap
    change (toSpider K q n).map (FreeSpider.merge0n K n k 0 hk) = _
    rw [hmap]
    change (_ ◁ (toSpider K q n).map
        (eqToIso (FreeSpider.strandObj_zero (K := K) (n := n))).hom) ≫
        (ρ_ (Spider.strandObj K q n k .up)).hom ≫
        (toSpider K q n).map (eqToIso (by rw [Nat.add_zero])).hom = _
    rw [toSpider_map_eqToIso, toSpider_map_eqToIso]
    rfl

theorem Spider.split0n_zero_left (l : ℕ) (hl : 0 + l ≤ n) :
    Spider.split0n K q n 0 l hl =
      (eqToIso (by rw [Nat.zero_add])).hom ≫ (λ_ (Spider.strandObj K q n l .up)).inv ≫
        ((eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n)).symm).hom ▷ _) := by
  have hfree : FreeSpider.split0n K n 0 l hl =
      (eqToIso (by rw [Nat.zero_add])).hom ≫ (λ_ (FreeSpider.strandObj K n l .up)).inv ≫
        ((eqToIso (FreeSpider.strandObj_zero (K := K) (n := n)).symm).hom ▷ _) := by
    unfold FreeSpider.split0n; simp only [↓reduceDIte]
  have hmap := congrArg (toSpider K q n).map hfree
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hmap
  change (toSpider K q n).map (FreeSpider.split0n K n 0 l hl) = _
  rw [hmap]
  change (toSpider K q n).map (eqToIso (by rw [Nat.zero_add])).hom ≫
      (λ_ (Spider.strandObj K q n l .up)).inv ≫
      ((toSpider K q n).map (eqToIso (FreeSpider.strandObj_zero (K := K) (n := n)).symm).hom ▷ _) =
    _
  rw [toSpider_map_eqToIso, toSpider_map_eqToIso]
  rfl

theorem Spider.split0n_zero_right (k : ℕ) (hk : k + 0 ≤ n) :
    Spider.split0n K q n k 0 hk =
      (eqToIso (by rw [Nat.add_zero])).hom ≫ (ρ_ (Spider.strandObj K q n k .up)).inv ≫
        (_ ◁ (eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n)).symm).hom) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [Spider.split0n_zero_left]
    have h0 : Spider.strandObj K q n 0 .up = 𝟙_ (Spider K q n) := Spider.strandObj_zero
    have hgen : ∀ {I0 : Spider K q n} (h : I0 = 𝟙_ (Spider K q n)),
        (eqToIso rfl).hom ≫ (λ_ I0).inv ≫ ((eqToIso h.symm).hom ▷ I0) =
          (eqToIso rfl).hom ≫ (ρ_ I0).inv ≫ (I0 ◁ (eqToIso h.symm).hom) := by
      intro I0 h; subst h
      simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_whiskerRight,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
      monoidal
    exact hgen h0
  · have hfree : FreeSpider.split0n K n k 0 hk =
        (eqToIso (by rw [Nat.add_zero])).hom ≫ (ρ_ (FreeSpider.strandObj K n k .up)).inv ≫
          (_ ◁ (eqToIso (FreeSpider.strandObj_zero (K := K) (n := n)).symm).hom) := by
      unfold FreeSpider.split0n; simp only [hk0, ↓reduceDIte]
    have hmap := congrArg (toSpider K q n).map hfree
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hmap
    change (toSpider K q n).map (FreeSpider.split0n K n k 0 hk) = _
    rw [hmap]
    change (toSpider K q n).map (eqToIso (by rw [Nat.add_zero])).hom ≫
        (ρ_ (Spider.strandObj K q n k .up)).inv ≫
        (_ ◁ (toSpider K q n).map
          (eqToIso (FreeSpider.strandObj_zero (K := K) (n := n)).symm).hom) = _
    rw [toSpider_map_eqToIso, toSpider_map_eqToIso]
    rfl

theorem Spider.ladderE_def_valid {k l s : ℕ} (h : k ≤ n ∧ l ≤ n ∧ s ≤ k ∧ l + s ≤ n) :
    Spider.ladderE K q n k l s =
      (((eqToIso (by rw [Nat.sub_add_cancel h.2.2.1])).hom ≫
          Spider.split0n K q n (k - s) s (by omega)) ▷
        Spider.strandObj K q n l .up) ≫
      (α_ _ _ _).hom ≫
      (Spider.strandObj K q n (k - s) .up ◁
        (Spider.merge0n K q n s l (by omega) ≫
          (eqToIso (by rw [Nat.add_comm])).hom)) := by
  have h1 : FreeSpider.strandObj K n k .up = FreeSpider.strandObj K n (k - s + s) .up := by
    rw [Nat.sub_add_cancel h.2.2.1]
  have h2 : FreeSpider.strandObj K n (s + l) .up = FreeSpider.strandObj K n (l + s) .up := by
    rw [Nat.add_comm]
  have hfree : FreeSpider.ladderE K n k l s =
      (((eqToIso h1).hom ≫ FreeSpider.split0n K n (k - s) s (by omega)) ▷
        FreeSpider.strandObj K n l .up) ≫
      (α_ _ _ _).hom ≫
      (FreeSpider.strandObj K n (k - s) .up ◁
        (FreeSpider.merge0n K n s l (by omega) ≫ (eqToIso h2).hom)) := by
    unfold FreeSpider.ladderE; simp only [h, and_self, ↓reduceDIte]
  have hmap := congrArg (toSpider K q n).map hfree
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hmap
  have hmap1 : (toSpider K q n).map
      ((eqToIso h1).hom ≫ FreeSpider.split0n K n (k - s) s (by omega)) =
      (eqToIso (congrArg (toSpider K q n).obj h1)).hom ≫
        Spider.split0n K q n (k - s) s (by omega) := by
    rw [CategoryTheory.Functor.map_comp, toSpider_map_eqToIso h1]; rfl
  have hmap2 : (toSpider K q n).map
      (FreeSpider.merge0n K n s l (by omega) ≫ (eqToIso h2).hom) =
      Spider.merge0n K q n s l (by omega) ≫
        (eqToIso (congrArg (toSpider K q n).obj h2)).hom := by
    rw [CategoryTheory.Functor.map_comp, toSpider_map_eqToIso h2]; rfl
  change (toSpider K q n).map (FreeSpider.ladderE K n k l s) = _
  rw [hmap]
  change ((toSpider K q n).map
      ((eqToIso h1).hom ≫ FreeSpider.split0n K n (k - s) s (by omega)) ▷
        Spider.strandObj K q n l .up) ≫
      (α_ _ _ _).hom ≫
      (Spider.strandObj K q n (k - s) .up ◁
        (toSpider K q n).map (FreeSpider.merge0n K n s l (by omega) ≫ (eqToIso h2).hom)) = _
  congr 1
  · exact congrArg (· ▷ Spider.strandObj K q n l .up) hmap1
  · congr 1
    exact congrArg (Spider.strandObj K q n (k - s) .up ◁ ·) hmap2

theorem Spider.ladderF_def_valid {k l r : ℕ} (h : k ≤ n ∧ l ≤ n ∧ r ≤ l ∧ k + r ≤ n) :
    Spider.ladderF K q n k l r =
      (Spider.strandObj K q n k .up ◁
        ((eqToIso (by rw [Nat.add_sub_of_le h.2.2.1])).hom ≫
          Spider.split0n K q n r (l - r) (by omega))) ≫
      (α_ _ _ _).inv ≫
      (Spider.merge0n K q n k r (by omega) ▷
        Spider.strandObj K q n (l - r) .up) := by
  have h1 : FreeSpider.strandObj K n l .up = FreeSpider.strandObj K n (r + (l - r)) .up := by
    rw [Nat.add_sub_of_le h.2.2.1]
  have hfree : FreeSpider.ladderF K n k l r =
      (FreeSpider.strandObj K n k .up ◁
        ((eqToIso h1).hom ≫ FreeSpider.split0n K n r (l - r) (by omega))) ≫
      (α_ _ _ _).inv ≫
      (FreeSpider.merge0n K n k r (by omega) ▷ FreeSpider.strandObj K n (l - r) .up) := by
    unfold FreeSpider.ladderF; simp only [h, and_self, ↓reduceDIte]
  have hmap := congrArg (toSpider K q n).map hfree
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hmap
  have hmap1 : (toSpider K q n).map
      ((eqToIso h1).hom ≫ FreeSpider.split0n K n r (l - r) (by omega)) =
      (eqToIso (congrArg (toSpider K q n).obj h1)).hom ≫
        Spider.split0n K q n r (l - r) (by omega) := by
    rw [CategoryTheory.Functor.map_comp, toSpider_map_eqToIso h1]; rfl
  change (toSpider K q n).map (FreeSpider.ladderF K n k l r) = _
  rw [hmap]
  change (_ ◁ (toSpider K q n).map ((eqToIso h1).hom ≫
      FreeSpider.split0n K n r (l - r) (by omega))) ≫
      (α_ _ _ _).inv ≫ (Spider.merge0n K q n k r (by omega) ▷ _) = _
  rw [hmap1]
  rfl

theorem Spider.ladderE_eq_zero {k l s : ℕ} (h : ¬ (k ≤ n ∧ l ≤ n ∧ s ≤ k ∧ l + s ≤ n)) :
    Spider.ladderE K q n k l s = 0 := by
  have hfree : FreeSpider.ladderE K n k l s = 0 := by
    unfold FreeSpider.ladderE; simp only [h, ↓reduceDIte]
  change (toSpider K q n).map (FreeSpider.ladderE K n k l s) = 0
  rw [hfree]
  exact (toSpider K q n).map_zero _ _

theorem Spider.ladderF_eq_zero {k l r : ℕ} (h : ¬ (k ≤ n ∧ l ≤ n ∧ r ≤ l ∧ k + r ≤ n)) :
    Spider.ladderF K q n k l r = 0 := by
  have hfree : FreeSpider.ladderF K n k l r = 0 := by
    unfold FreeSpider.ladderF; simp only [h, ↓reduceDIte]
  change (toSpider K q n).map (FreeSpider.ladderF K n k l r) = 0
  rw [hfree]
  exact (toSpider K q n).map_zero _ _

theorem Spider.ladderE_zero {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    Spider.ladderE K q n k l 0 =
      ((eqToIso (by simp)).hom ⊗ₘ (eqToIso (by simp)).hom) := by
  rw [Spider.ladderE_def_valid ⟨hk, hl, Nat.zero_le _, by omega⟩,
    Spider.split0n_zero_right, Spider.merge0n_zero_left]
  have h0 : Spider.strandObj K q n 0 .up = 𝟙_ (Spider K q n) := Spider.strandObj_zero
  have hgen : ∀ {I0 : Spider K q n} (h : I0 = 𝟙_ (Spider K q n)),
      (((eqToIso rfl).hom ≫ (eqToIso rfl).hom ≫
        (ρ_ (Spider.strandObj K q n k .up)).inv ≫
        (Spider.strandObj K q n k .up ◁ (eqToIso h.symm).hom)) ▷
        Spider.strandObj K q n l .up) ≫
      (α_ _ _ _).hom ≫
      (Spider.strandObj K q n k .up ◁
        ((((eqToIso h).hom ▷ Spider.strandObj K q n l .up) ≫
          (λ_ (Spider.strandObj K q n l .up)).hom ≫
          (eqToIso (by rw [Nat.zero_add] :
            Spider.strandObj K q n l .up = Spider.strandObj K q n (0 + l) .up)).hom) ≫
          (eqToIso (by rw [Nat.add_comm] :
            Spider.strandObj K q n (0 + l) .up = Spider.strandObj K q n (l + 0) .up)).hom)) =
      𝟙 (Spider.strandObj K q n k .up ⊗ Spider.strandObj K q n l .up) := by
    intro I0 h; subst h
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
      Category.assoc, eqToIso.hom, eqToHom_trans, eqToHom_refl]
    monoidal
  simpa only [Nat.sub_zero, Nat.add_zero, eqToIso_refl, Iso.refl_hom, tensorHom_id,
    MonoidalCategory.id_whiskerRight] using hgen h0

theorem Spider.ladderF_zero {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    Spider.ladderF K q n k l 0 =
      ((eqToIso (by simp)).hom ⊗ₘ (eqToIso (by simp)).hom) := by
  rw [Spider.ladderF_def_valid ⟨hk, hl, Nat.zero_le _, by omega⟩,
    Spider.split0n_zero_left, Spider.merge0n_zero_right]
  have h0 : Spider.strandObj K q n 0 .up = 𝟙_ (Spider K q n) := Spider.strandObj_zero
  have hgen : ∀ {I0 : Spider K q n} (h : I0 = 𝟙_ (Spider K q n)),
      (Spider.strandObj K q n k .up ◁
        ((eqToIso (by rw [Nat.zero_add] :
            Spider.strandObj K q n l .up = Spider.strandObj K q n (0 + l) .up)).hom ≫
          (eqToIso (by rw [Nat.zero_add] :
            Spider.strandObj K q n (0 + l) .up = Spider.strandObj K q n l .up)).hom ≫
          (λ_ (Spider.strandObj K q n l .up)).inv ≫
          ((eqToIso h.symm).hom ▷ Spider.strandObj K q n l .up))) ≫
      (α_ _ _ _).inv ≫
      (((Spider.strandObj K q n k .up ◁ (eqToIso h).hom) ≫
          (ρ_ (Spider.strandObj K q n k .up)).hom ≫ (eqToIso rfl).hom) ▷
        Spider.strandObj K q n l .up) =
      𝟙 (Spider.strandObj K q n k .up ⊗ Spider.strandObj K q n l .up) := by
    intro I0 h; subst h
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
      eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl]
    monoidal
  simpa only [Nat.sub_zero, Nat.add_zero, eqToIso_refl, Iso.refl_hom, tensorHom_id,
    MonoidalCategory.id_whiskerRight] using hgen h0

/-- When $r = l$ in `ladderF k l l`, the right strand becomes $0$ so `ladderF k l l` is
`merge0n k l` up to `ρ_.inv`. -/
theorem Spider.ladderF_full {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) (hkl : k + l ≤ n) :
    Spider.ladderF K q n k l l =
      Spider.merge0n K q n k l hkl ≫
        (ρ_ (Spider.strandObj K q n (k + l) .up)).inv ≫
        (Spider.strandObj K q n (k + l) .up ◁
          (eqToIso (by
            rw [Nat.sub_self]
            exact (Spider.strandObj_zero (K := K) (q := q) (n := n)).symm)).hom) := by
  rw [Spider.ladderF_def_valid ⟨hk, hl, le_refl _, hkl⟩]
  have hsp : Spider.split0n K q n l (l - l) (by omega) =
      (eqToIso (by simp)).hom ≫ (ρ_ (Spider.strandObj K q n l .up)).inv ≫
        (_ ◁ (eqToIso (by
          rw [Nat.sub_self]
          exact (Spider.strandObj_zero (K := K) (q := q) (n := n)).symm)).hom) := by
    have h0 : l - l = 0 := Nat.sub_self l
    have hgen : ∀ (z : ℕ) (hz : z = 0) (hle : l + z ≤ n),
        Spider.split0n K q n l z hle =
          (eqToIso (by subst hz; simp)).hom ≫ (ρ_ (Spider.strandObj K q n l .up)).inv ≫
            (_ ◁ (eqToIso (by subst hz; exact (Spider.strandObj_zero).symm)).hom) := by
      intro z hz hle; subst hz
      exact Spider.split0n_zero_right l hle
    exact hgen (l - l) h0 (by omega)
  rw [hsp]
  have h0 : Spider.strandObj K q n (l - l) .up = 𝟙_ (Spider K q n) := by
    rw [Nat.sub_self]; exact Spider.strandObj_zero
  have hgen : ∀ {I0 : Spider K q n} (h : I0 = 𝟙_ (Spider K q n)),
      (Spider.strandObj K q n k .up ◁
        ((eqToIso (by rw [Nat.add_sub_of_le (le_refl l)] :
            Spider.strandObj K q n l .up = Spider.strandObj K q n (l + (l - l)) .up)).hom ≫
          (eqToIso (by simp :
            Spider.strandObj K q n (l + (l - l)) .up = Spider.strandObj K q n l .up)).hom ≫
          (ρ_ (Spider.strandObj K q n l .up)).inv ≫
          (Spider.strandObj K q n l .up ◁ (eqToIso h.symm).hom))) ≫
      (α_ _ _ _).inv ≫
      (Spider.merge0n K q n k l hkl ▷ I0) =
      Spider.merge0n K q n k l hkl ≫
        (ρ_ (Spider.strandObj K q n (k + l) .up)).inv ≫
        (Spider.strandObj K q n (k + l) .up ◁ (eqToIso h.symm).hom) := by
    intro I0 h; subst h
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl]
    rw [rightUnitor_inv_naturality, ← Category.assoc]
    congr 1
    monoidal
  exact hgen h0

/-- When $l = 0$ in `ladderE k 0 s`, the right strand is $0$ so `ladderE k 0 s` is
`split0n (k - s) s` up to `ρ_.hom`. -/
theorem Spider.ladderE_right_zero {k s : ℕ} (hk : k ≤ n) (hs : s ≤ k) :
    Spider.ladderE K q n k 0 s =
      (Spider.strandObj K q n k .up ◁
          (eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n))).hom) ≫
        (ρ_ (Spider.strandObj K q n k .up)).hom ≫
        (eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
        Spider.split0n K q n (k - s) s (by omega) ≫
        (Spider.strandObj K q n (k - s) .up ◁ (eqToIso (by simp)).hom) := by
  rw [Spider.ladderE_def_valid ⟨hk, Nat.zero_le _, hs, by omega⟩,
    Spider.merge0n_zero_right]
  have h0 : Spider.strandObj K q n 0 .up = 𝟙_ (Spider K q n) := Spider.strandObj_zero
  have hgen : ∀ {I0 : Spider K q n} (h : I0 = 𝟙_ (Spider K q n)),
      (((eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
          Spider.split0n K q n (k - s) s (by omega)) ▷ I0) ≫
        (α_ _ _ _).hom ≫
        (Spider.strandObj K q n (k - s) .up ◁
          (((Spider.strandObj K q n s .up ◁ (eqToIso h).hom) ≫
            (ρ_ (Spider.strandObj K q n s .up)).hom ≫
            (eqToIso (by rw [Nat.add_zero] :
              Spider.strandObj K q n s .up = Spider.strandObj K q n (s + 0) .up)).hom) ≫
            (eqToIso (by rw [Nat.add_comm] :
              Spider.strandObj K q n (s + 0) .up = Spider.strandObj K q n (0 + s) .up)).hom)) =
      (Spider.strandObj K q n k .up ◁ (eqToIso h).hom) ≫
        (ρ_ (Spider.strandObj K q n k .up)).hom ≫
        (eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
        Spider.split0n K q n (k - s) s (by omega) ≫
        (Spider.strandObj K q n (k - s) .up ◁
          (eqToIso (by rw [Nat.zero_add] :
            Spider.strandObj K q n s .up = Spider.strandObj K q n (0 + s) .up)).hom) := by
    intro I0 h; subst h
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
    have hnat := rightUnitor_naturality
      ((eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
        Spider.split0n K q n (k - s) s (by omega))
    have hnat' := congrArg (· ≫ (Spider.strandObj K q n (k - s) .up ◁
        (eqToIso (by rw [Nat.zero_add] :
          Spider.strandObj K q n s .up = Spider.strandObj K q n (0 + s) .up)).hom)) hnat.symm
    simp only [Category.assoc] at hnat' ⊢
    rw [hnat']
    congr 1
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
    congr 1
    monoidal
  exact hgen h0

/-- When $k = 0$ in `ladderF 0 l r`, the left strand is $0$ so `ladderF 0 l r` is
`split0n r (l - r)` up to `λ_.hom`. -/
theorem Spider.ladderF_left_zero {l r : ℕ} (hl : l ≤ n) (hr : r ≤ l) :
    Spider.ladderF K q n 0 l r =
      ((eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n))).hom ▷
          Spider.strandObj K q n l .up) ≫
        (λ_ (Spider.strandObj K q n l .up)).hom ≫
        (eqToIso (by rw [Nat.add_sub_of_le hr])).hom ≫
        Spider.split0n K q n r (l - r) (by omega) ≫
        ((eqToIso (by rw [Nat.zero_add])).hom ▷ Spider.strandObj K q n (l - r) .up) := by
  rw [Spider.ladderF_def_valid ⟨Nat.zero_le _, hl, hr, by omega⟩,
    Spider.merge0n_zero_left]
  have h0 : Spider.strandObj K q n 0 .up = 𝟙_ (Spider K q n) := Spider.strandObj_zero
  have hgen : ∀ {I0 : Spider K q n} (h : I0 = 𝟙_ (Spider K q n)),
      (I0 ◁ ((eqToIso (by rw [Nat.add_sub_of_le hr])).hom ≫
          Spider.split0n K q n r (l - r) (by omega))) ≫
        (α_ _ _ _).inv ≫
        ((((eqToIso h).hom ▷ Spider.strandObj K q n r .up) ≫
          (λ_ (Spider.strandObj K q n r .up)).hom ≫
          (eqToIso (by rw [Nat.zero_add] :
            Spider.strandObj K q n r .up = Spider.strandObj K q n (0 + r) .up)).hom) ▷
          Spider.strandObj K q n (l - r) .up) =
      ((eqToIso h).hom ▷ Spider.strandObj K q n l .up) ≫
        (λ_ (Spider.strandObj K q n l .up)).hom ≫
        (eqToIso (by rw [Nat.add_sub_of_le hr])).hom ≫
        Spider.split0n K q n r (l - r) (by omega) ≫
        ((eqToIso (by rw [Nat.zero_add] :
          Spider.strandObj K q n r .up = Spider.strandObj K q n (0 + r) .up)).hom ▷
          Spider.strandObj K q n (l - r) .up) := by
    intro I0 h; subst h
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_whiskerRight, Category.id_comp]
    have hnat := leftUnitor_naturality
      ((eqToIso (by rw [Nat.add_sub_of_le hr])).hom ≫
        Spider.split0n K q n r (l - r) (by omega))
    have hnat' := congrArg (· ≫ ((eqToIso (by rw [Nat.zero_add] :
          Spider.strandObj K q n r .up = Spider.strandObj K q n (0 + r) .up)).hom ▷
        Spider.strandObj K q n (l - r) .up)) hnat.symm
    simp only [Category.assoc] at hnat' ⊢
    rw [hnat']
    congr 1
    rw [MonoidalCategory.comp_whiskerRight, ← Category.assoc]
    congr 1
    monoidal
  exact hgen h0

/-- When $s = k$ in `ladderE k l k`, the left strand becomes $0$ so `ladderE k l k` is
`merge0n k l` up to `λ_.inv`. -/
theorem Spider.ladderE_full {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) (hkl : k + l ≤ n) :
    Spider.ladderE K q n k l k =
      Spider.merge0n K q n k l hkl ≫
        (eqToIso (by rw [Nat.add_comm])).hom ≫
        (λ_ (Spider.strandObj K q n (l + k) .up)).inv ≫
        ((eqToIso (by
            rw [Nat.sub_self]
            exact (Spider.strandObj_zero (K := K) (q := q) (n := n)).symm)).hom ▷
          Spider.strandObj K q n (l + k) .up) := by
  rw [Spider.ladderE_def_valid ⟨hk, hl, le_refl _, by omega⟩]
  have hsp : Spider.split0n K q n (k - k) k (by omega) =
      (eqToIso (by simp)).hom ≫ (λ_ (Spider.strandObj K q n k .up)).inv ≫
        ((eqToIso (by
          rw [Nat.sub_self]
          exact (Spider.strandObj_zero (K := K) (q := q) (n := n)).symm)).hom ▷ _) := by
    have hgen : ∀ (z : ℕ) (hz : z = 0) (hle : z + k ≤ n),
        Spider.split0n K q n z k hle =
          (eqToIso (by subst hz; simp)).hom ≫ (λ_ (Spider.strandObj K q n k .up)).inv ≫
            ((eqToIso (by subst hz; exact (Spider.strandObj_zero).symm)).hom ▷ _) := by
      intro z hz hle; subst hz
      exact Spider.split0n_zero_left k hle
    exact hgen (k - k) (Nat.sub_self k) (by omega)
  rw [hsp]
  have h0 : Spider.strandObj K q n (k - k) .up = 𝟙_ (Spider K q n) := by
    rw [Nat.sub_self]; exact Spider.strandObj_zero
  have hgen : ∀ {I0 : Spider K q n} (h : I0 = 𝟙_ (Spider K q n)),
      (((eqToIso (by rw [Nat.sub_add_cancel (le_refl k)] :
            Spider.strandObj K q n k .up = Spider.strandObj K q n (k - k + k) .up)).hom ≫
          (eqToIso (by simp :
            Spider.strandObj K q n (k - k + k) .up = Spider.strandObj K q n k .up)).hom ≫
          (λ_ (Spider.strandObj K q n k .up)).inv ≫
          ((eqToIso h.symm).hom ▷ Spider.strandObj K q n k .up)) ▷
        Spider.strandObj K q n l .up) ≫
      (α_ _ _ _).hom ≫
      (I0 ◁ (Spider.merge0n K q n k l hkl ≫ (eqToIso (by rw [Nat.add_comm])).hom)) =
      Spider.merge0n K q n k l hkl ≫
        (eqToIso (by rw [Nat.add_comm])).hom ≫
        (λ_ (Spider.strandObj K q n (l + k) .up)).inv ≫
        ((eqToIso h.symm).hom ▷ Spider.strandObj K q n (l + k) .up) := by
    intro I0 h; subst h
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Category.comp_id, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl]
    rw [← Category.assoc (Spider.merge0n _ _ _ _ _ _),
      leftUnitor_inv_naturality, ← Category.assoc]
    congr 1
    monoidal
  exact hgen h0

end LadderHelpers

/-! ### 3. Adjacent ladder commutation (Eqs. (5.1)–(5.2)) and Serre web relation (Eq. (2.13)) -/

section SerreAndAdj

variable {K : Type u} [Field K] {q : K} {n : ℕ}

/-- Three-strand left ladder operator $E_0^{(s)}$ on `(S a ⊗ S b) ⊗ S c`. -/
@[expose]
def Spider.ladderE0 (K : Type u) [Field K] (q : K) (n : ℕ) (a b c s : ℕ) :
    (Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n b .up) ⊗
        Spider.strandObj K q n c .up ⟶
      (Spider.strandObj K q n (a - s) .up ⊗ Spider.strandObj K q n (b + s) .up) ⊗
        Spider.strandObj K q n c .up :=
  Spider.ladderE K q n a b s ▷ Spider.strandObj K q n c .up

/-- Three-strand right ladder operator $E_1^{(s)}$ on `(S a ⊗ S b) ⊗ S c`. -/
@[expose]
def Spider.ladderE1 (K : Type u) [Field K] (q : K) (n : ℕ) (a b c s : ℕ) :
    (Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n b .up) ⊗
        Spider.strandObj K q n c .up ⟶
      (Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n (b - s) .up) ⊗
        Spider.strandObj K q n (c + s) .up :=
  (α_ _ _ _).hom ≫
    (Spider.strandObj K q n a .up ◁ Spider.ladderE K q n b c s) ≫
    (α_ _ _ _).inv

/-- Three-strand left ladder operator $F_0^{(r)}$ on `(S a ⊗ S b) ⊗ S c`. -/
@[expose]
def Spider.ladderF0 (K : Type u) [Field K] (q : K) (n : ℕ) (a b c r : ℕ) :
    (Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n b .up) ⊗
        Spider.strandObj K q n c .up ⟶
      (Spider.strandObj K q n (a + r) .up ⊗ Spider.strandObj K q n (b - r) .up) ⊗
        Spider.strandObj K q n c .up :=
  Spider.ladderF K q n a b r ▷ Spider.strandObj K q n c .up

/-- Three-strand right ladder operator $F_1^{(r)}$ on `(S a ⊗ S b) ⊗ S c`. -/
@[expose]
def Spider.ladderF1 (K : Type u) [Field K] (q : K) (n : ℕ) (a b c r : ℕ) :
    (Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n b .up) ⊗
        Spider.strandObj K q n c .up ⟶
      (Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n (b + r) .up) ⊗
        Spider.strandObj K q n (c - r) .up :=
  (α_ _ _ _).hom ≫
    (Spider.strandObj K q n a .up ◁ Spider.ladderF K q n b c r) ≫
    (α_ _ _ _).inv

/-- **Eq. (5.1)** (`eq:IHlad`) for $r = s = 1$ (and general $r, s$): adjacent opposite rungs
$E_0^{(r)}$ and $F_1^{(s)}$ commute in `Spider K q n`. -/
theorem Spider.ladderE0_ladderF1_comm (a b c r s : ℕ)
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (hr : r ≤ a) (hs : s ≤ c) (hbrs : b + r + s ≤ n) :
    Spider.ladderE0 K q n a b c r ≫ Spider.ladderF1 K q n (a - r) (b + r) c s =
      Spider.ladderF1 K q n a b c s ≫ Spider.ladderE0 K q n a (b + s) (c - s) r ≫
        (((eqToIso rfl).hom ⊗ₘ (eqToIso (by congr 1; omega)).hom) ⊗ₘ (eqToIso rfl).hom) := by
  simp only [Spider.ladderE0, Spider.ladderF1, eqToIso_refl, Iso.refl_hom, tensorHom_id,
    id_tensorHom]
  rw [Spider.ladderE_def_valid ⟨ha, hb, hr, by omega⟩,
    Spider.ladderF_def_valid ⟨by omega, hc, hs, by omega⟩,
    Spider.ladderF_def_valid ⟨hb, hc, hs, by omega⟩,
    Spider.ladderE_def_valid ⟨ha, by omega, hr, by omega⟩]
  have hassoc := Spider.assoc_merge (K := K) (q := q) (n := n) r b s (by omega)
  have h1 : (Spider.merge0n K q n r b (by omega) ≫ (eqToIso (by rw [Nat.add_comm])).hom) ▷
      Spider.strandObj K q n s .up ≫
      Spider.merge0n K q n (b + r) s (by omega) =
      (α_ (Spider.strandObj K q n r .up) (Spider.strandObj K q n b .up)
          (Spider.strandObj K q n s .up)).hom ≫
      (Spider.strandObj K q n r .up ◁ Spider.merge0n K q n b s (by omega)) ≫
      (Spider.merge0n K q n r (b + s) (by omega) ≫
        (eqToIso (by rw [Nat.add_comm] :
          Spider.strandObj K q n (r + (b + s)) .up =
          Spider.strandObj K q n (b + s + r) .up)).hom) ≫
      (eqToIso (by congr 1; omega)).hom := by
    have hnat : ((eqToIso (by rw [Nat.add_comm] :
          Spider.strandObj K q n (r + b) .up = Spider.strandObj K q n (b + r) .up)).hom ▷
        Spider.strandObj K q n s .up) ≫
        Spider.merge0n K q n (b + r) s (by omega) =
        Spider.merge0n K q n (r + b) s (by omega) ≫
        (eqToIso (by congr 1; omega)).hom := by
      have hgen : ∀ (x y : ℕ) (hxy : x = y) (hx : x + s ≤ n) (hy : y + s ≤ n),
          ((eqToIso (by rw [hxy])).hom ▷ Spider.strandObj K q n s .up) ≫
            Spider.merge0n K q n y s hy =
          Spider.merge0n K q n x s hx ≫ (eqToIso (by rw [hxy])).hom := by
        intro x y hxy hx hy; subst hxy; simp
      exact hgen (r + b) (b + r) (Nat.add_comm r b) (by omega) (by omega)
    rw [MonoidalCategory.comp_whiskerRight_assoc, hnat, ← Category.assoc, hassoc]
    simp only [Category.assoc, eqToIso.hom, eqToHom_trans]
  -- Both sides apply `split0n (a-r) r` on `a`, `split0n s (c-s)` on `c`, and merge `(r, b, s)`.
  let spA := (eqToIso (by rw [Nat.sub_add_cancel hr])).hom ≫
    Spider.split0n K q n (a - r) r (by omega)
  let spC := (eqToIso (by rw [Nat.add_sub_of_le hs])).hom ≫
    Spider.split0n K q n s (c - s) (by omega)
  let mL := Spider.merge0n K q n r b (by omega) ≫ (eqToIso (by rw [Nat.add_comm])).hom
  let mR := Spider.merge0n K q n b s (by omega)
  let m1 := Spider.merge0n K q n (b + r) s (by omega)
  let m2 := Spider.merge0n K q n r (b + s) (by omega) ≫ (eqToIso (by rw [Nat.add_comm])).hom
  let e := (eqToIso (by congr 1; omega :
    Spider.strandObj K q n (b + s + r) .up = Spider.strandObj K q n (b + r + s) .up)).hom
  have h1' : (mL ▷ Spider.strandObj K q n s .up) ≫ m1 =
      (α_ _ _ _).hom ≫ (Spider.strandObj K q n r .up ◁ mR) ≫ m2 ≫ e := h1
  simp only [Category.assoc]
  change (((spA ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ mL)) ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ ((_ ◁ spC) ≫ (α_ _ _ _).inv ≫ (m1 ▷ _))) ≫ (α_ _ _ _).inv =
    (α_ _ _ _).hom ≫ (_ ◁ ((_ ◁ spC) ≫ (α_ _ _ _).inv ≫ (mR ▷ _))) ≫ (α_ _ _ _).inv ≫
      (((spA ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ m2)) ▷ _) ≫ ((_ ◁ e) ▷ _)
  -- Reduce both sides to `spA`, `spC`, and the central 3-way merge using monoidal coherence.
  have hLHS : (((spA ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ mL)) ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ ((_ ◁ spC) ≫ (α_ _ _ _).inv ≫ (m1 ▷ _))) ≫ (α_ _ _ _).inv =
      ((spA ▷ _) ▷ _) ≫ ((_ ⊗ _) ◁ spC) ≫
      (𝟙 _ ⊗≫ (Spider.strandObj K q n (a - r) .up ◁
        (((mL ▷ Spider.strandObj K q n s .up) ≫ m1) ▷
          Spider.strandObj K q n (c - s) .up)) ⊗≫ 𝟙 _) := by
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    have hsw1 : ((Spider.strandObj K q n (a - r) .up ◁ mL) ▷ Spider.strandObj K q n c .up) ≫
        (α_ _ _ _).hom ≫
        (Spider.strandObj K q n (a - r) .up ◁ (Spider.strandObj K q n (b + r) .up ◁ spC)) =
        (α_ _ _ _).hom ≫
        (Spider.strandObj K q n (a - r) .up ◁
          ((Spider.strandObj K q n r .up ⊗ Spider.strandObj K q n b .up) ◁ spC)) ≫
        (Spider.strandObj K q n (a - r) .up ◁ (mL ▷ _)) := by
      rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← whisker_exchange mL spC, MonoidalCategory.whiskerLeft_comp]
    -- Use `monoidal` on the remaining associator network after moving `spC` past `mL`.
    rw [← Category.assoc (α_ _ _ _).hom,
      ← Category.assoc ((Spider.strandObj K q n (a - r) .up ◁ mL) ▷ _), hsw1]
    simp only [Category.assoc]
    have hsw2 : (mL ▷ (Spider.strandObj K q n s .up ⊗ Spider.strandObj K q n (c - s) .up)) ≫
        (α_ _ _ _).inv ≫ (m1 ▷ Spider.strandObj K q n (c - s) .up) =
        (α_ _ _ _).inv ≫ (((mL ▷ Spider.strandObj K q n s .up) ≫ m1) ▷
          Spider.strandObj K q n (c - s) .up) := by
      rw [associator_inv_naturality_left_assoc, ← MonoidalCategory.comp_whiskerRight]
    have hsw2' := congrArg (Spider.strandObj K q n (a - r) .up ◁ ·) hsw2
    simp only [MonoidalCategory.whiskerLeft_comp] at hsw2'
    rw [← Category.assoc (Spider.strandObj K q n (a - r) .up ◁ (α_ _ _ _).inv),
      ← Category.assoc (Spider.strandObj K q n (a - r) .up ◁ (mL ▷ _)), hsw2']
    simp only [Category.assoc]
    have hsw3 : ((α_ _ _ _).hom ▷ Spider.strandObj K q n c .up) ≫ (α_ _ _ _).hom ≫
        (Spider.strandObj K q n (a - r) .up ◁
          ((Spider.strandObj K q n r .up ⊗ Spider.strandObj K q n b .up) ◁ spC)) =
        (((Spider.strandObj K q n (a - r) .up ⊗ Spider.strandObj K q n r .up) ⊗
          Spider.strandObj K q n b .up) ◁ spC) ≫
        ((α_ _ _ _).hom ▷ _) ≫ (α_ _ _ _).hom := by
      monoidal
    rw [← Category.assoc (α_ _ _ _).hom, ← Category.assoc ((α_ _ _ _).hom ▷ _), hsw3]
    simp only [Category.assoc]
    congr 2
    monoidal
  have hRHS : (α_ _ _ _).hom ≫ (_ ◁ ((_ ◁ spC) ≫ (α_ _ _ _).inv ≫ (mR ▷ _))) ≫ (α_ _ _ _).inv ≫
      (((spA ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ m2)) ▷ _) ≫ ((_ ◁ e) ▷ _) =
      ((spA ▷ _) ▷ _) ≫ ((_ ⊗ _) ◁ spC) ≫
      (𝟙 _ ⊗≫ (Spider.strandObj K q n (a - r) .up ◁
        (((α_ _ _ _).hom ≫ (Spider.strandObj K q n r .up ◁ mR) ≫ m2 ≫ e) ▷
          Spider.strandObj K q n (c - s) .up)) ⊗≫
        𝟙 _) := by
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    have hsw1 : (Spider.strandObj K q n a .up ◁ (mR ▷ Spider.strandObj K q n (c - s) .up)) ≫
        (α_ _ _ _).inv ≫
        ((spA ▷ Spider.strandObj K q n (b + s) .up) ▷ Spider.strandObj K q n (c - s) .up) =
        (α_ _ _ _).inv ≫
        ((spA ▷ (Spider.strandObj K q n b .up ⊗ Spider.strandObj K q n s .up)) ▷
          Spider.strandObj K q n (c - s) .up) ≫
        (((Spider.strandObj K q n (a - r) .up ⊗ Spider.strandObj K q n r .up) ◁ mR) ▷
          Spider.strandObj K q n (c - s) .up) := by
      rw [associator_inv_naturality_middle_assoc, ← MonoidalCategory.comp_whiskerRight,
        ← MonoidalCategory.comp_whiskerRight]
      congr 2
      exact whisker_exchange spA mR
    have hsw0 : (α_ _ _ _).hom ≫
        (Spider.strandObj K q n a .up ◁ (Spider.strandObj K q n b .up ◁ spC)) ≫
        (Spider.strandObj K q n a .up ◁ (α_ _ _ _).inv) ≫
        (α_ _ _ _).inv ≫
        ((spA ▷ (Spider.strandObj K q n b .up ⊗ Spider.strandObj K q n s .up)) ▷
          Spider.strandObj K q n (c - s) .up) =
        ((spA ▷ Spider.strandObj K q n b .up) ▷ Spider.strandObj K q n c .up) ≫
        (((Spider.strandObj K q n (a - r) .up ⊗ Spider.strandObj K q n r .up) ⊗
          Spider.strandObj K q n b .up) ◁ spC) ≫
        (α_ _ _ _).hom ≫
        ((Spider.strandObj K q n (a - r) .up ⊗ Spider.strandObj K q n r .up) ◁ (α_ _ _ _).inv) ≫
        (α_ _ _ _).inv := by
      have hspA_C : ((spA ▷ Spider.strandObj K q n b .up) ▷ Spider.strandObj K q n c .up) ≫
          (((Spider.strandObj K q n (a - r) .up ⊗ Spider.strandObj K q n r .up) ⊗
            Spider.strandObj K q n b .up) ◁ spC) =
          ((Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n b .up) ◁ spC) ≫
          ((spA ▷ Spider.strandObj K q n b .up) ▷
            (Spider.strandObj K q n s .up ⊗ Spider.strandObj K q n (c - s) .up)) :=
        (whisker_exchange (spA ▷ Spider.strandObj K q n b .up) spC).symm
      rw [← Category.assoc ((spA ▷ Spider.strandObj K q n b .up) ▷ _), hspA_C]
      monoidal
    rw [← Category.assoc (α_ _ _ _).inv,
      ← Category.assoc (Spider.strandObj K q n a .up ◁ (mR ▷ _)), hsw1]
    simp only [Category.assoc]
    have hfront' := congrArg (· ≫
      ((((Spider.strandObj K q n (a - r) .up ⊗ Spider.strandObj K q n r .up) ◁ mR) ▷
          Spider.strandObj K q n (c - s) .up) ≫
        ((α_ _ _ _).hom ▷ Spider.strandObj K q n (c - s) .up) ≫
        ((Spider.strandObj K q n (a - r) .up ◁ m2) ▷ Spider.strandObj K q n (c - s) .up) ≫
        ((Spider.strandObj K q n (a - r) .up ◁ e) ▷ Spider.strandObj K q n (c - s) .up))) hsw0
    simp only [Category.assoc] at hfront'
    rw [hfront']
    congr 2
    have htail : (((Spider.strandObj K q n (a - r) .up ⊗ Spider.strandObj K q n r .up) ◁ mR) ▷
          Spider.strandObj K q n (c - s) .up) ≫
        ((α_ _ _ _).hom ▷ Spider.strandObj K q n (c - s) .up) ≫
        ((Spider.strandObj K q n (a - r) .up ◁ m2) ▷ Spider.strandObj K q n (c - s) .up) ≫
        ((Spider.strandObj K q n (a - r) .up ◁ e) ▷ Spider.strandObj K q n (c - s) .up) =
        ((α_ _ _ _).hom ▷ Spider.strandObj K q n (c - s) .up) ≫
        ((Spider.strandObj K q n (a - r) .up ◁
          ((Spider.strandObj K q n r .up ◁ mR) ≫ m2 ≫ e)) ▷
          Spider.strandObj K q n (c - s) .up) := by
      rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight,
        ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]
      congr 1
      rw [associator_naturality_right_assoc]
      simp only [MonoidalCategory.whiskerLeft_comp]
    rw [htail]
    monoidal
  rw [hLHS, hRHS, h1']

/-- **Eq. (5.2)** (`eq:IHlad2`): adjacent opposite rungs $F_0^{(r)}$ and $E_1^{(s)}$ commute in
`Spider K q n`. -/
theorem Spider.ladderF0_ladderE1_comm (a b c r s : ℕ)
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (hr : r ≤ b) (hs : s ≤ b) (hrs : r + s ≤ b) (har : a + r ≤ n) (hcs : c + s ≤ n) :
    Spider.ladderF0 K q n a b c r ≫ Spider.ladderE1 K q n (a + r) (b - r) c s =
      Spider.ladderE1 K q n a b c s ≫ Spider.ladderF0 K q n a (b - s) (c + s) r ≫
        (((eqToIso rfl).hom ⊗ₘ (eqToIso (by congr 1; omega)).hom) ⊗ₘ (eqToIso rfl).hom) := by
  simp only [Spider.ladderF0, Spider.ladderE1, eqToIso_refl, Iso.refl_hom, tensorHom_id,
    id_tensorHom]
  rw [Spider.ladderF_def_valid ⟨ha, hb, hr, har⟩,
    Spider.ladderE_def_valid ⟨by omega, hc, by omega, hcs⟩,
    Spider.ladderE_def_valid ⟨hb, hc, hs, hcs⟩,
    Spider.ladderF_def_valid ⟨ha, by omega, by omega, har⟩]
  have hco := Spider.coassoc_split (K := K) (q := q) (n := n) r (b - (r + s)) s (by omega)
  have h1 : ((eqToIso (by rw [Nat.add_sub_of_le hr])).hom ≫
      Spider.split0n K q n r (b - r) (by omega)) ≫
      (Spider.strandObj K q n r .up ◁
        ((eqToIso (by rw [Nat.sub_add_cancel (by omega : s ≤ b - r)])).hom ≫
          Spider.split0n K q n (b - r - s) s (by omega))) ≫
      (α_ _ _ _).inv =
      ((eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
      Spider.split0n K q n (b - s) s (by omega)) ≫
      ((((eqToIso (by rw [Nat.add_sub_of_le (by omega : r ≤ b - s)])).hom ≫
          Spider.split0n K q n r (b - s - r) (by omega)) ≫
          (Spider.strandObj K q n r .up ◁ (eqToIso (by congr 1; omega)).hom)) ▷
        Spider.strandObj K q n s .up) := by
    have hsp1 : (eqToIso (by congr 1; omega :
          Spider.strandObj K q n (b - r) .up =
          Spider.strandObj K q n (b - (r + s) + s) .up)).hom ≫
        Spider.split0n K q n (b - (r + s)) s (by omega) =
        (eqToIso (by rw [Nat.sub_add_cancel (by omega : s ≤ b - r)])).hom ≫
        Spider.split0n K q n (b - r - s) s (by omega) ≫
        ((eqToIso (by congr 1; omega)).hom ▷ Spider.strandObj K q n s .up) := by
      have hgen : ∀ (x y : ℕ) (hxy : x = y) (hx : x + s ≤ n) (hy : y + s ≤ n),
          (eqToIso (by rw [hxy])).hom ≫ Spider.split0n K q n y s hy =
            Spider.split0n K q n x s hx ≫
              ((eqToIso (by rw [hxy])).hom ▷ Spider.strandObj K q n s .up) := by
        intro x y hxy hx hy; subst hxy; simp
      have hsub : b - r - s = b - (r + s) := Nat.sub_sub b r s
      have := hgen (b - r - s) (b - (r + s)) hsub (by omega) (by omega)
      rw [← this]
      simp only [← Category.assoc, eqToIso.hom, eqToHom_trans]
    have hsp2 : (eqToIso (by congr 1; omega :
          Spider.strandObj K q n (b - s) .up =
          Spider.strandObj K q n (r + (b - (r + s))) .up)).hom ≫
        Spider.split0n K q n r (b - (r + s)) (by omega) =
        (eqToIso (by rw [Nat.add_sub_of_le (by omega : r ≤ b - s)])).hom ≫
        Spider.split0n K q n r (b - s - r) (by omega) ≫
        (Spider.strandObj K q n r .up ◁ (eqToIso (by congr 1; omega)).hom) := by
      have hgen : ∀ (x y : ℕ) (hxy : x = y) (hx : r + x ≤ n) (hy : r + y ≤ n),
          (eqToIso (by rw [hxy])).hom ≫ Spider.split0n K q n r y hy =
            Spider.split0n K q n r x hx ≫
              (Spider.strandObj K q n r .up ◁ (eqToIso (by rw [hxy])).hom) := by
        intro x y hxy hx hy; subst hxy; simp
      have hsub : b - s - r = b - (r + s) := by rw [Nat.sub_sub, Nat.add_comm s r]
      have := hgen (b - s - r) (b - (r + s)) hsub (by omega) (by omega)
      rw [← this]
      simp only [← Category.assoc, eqToIso.hom, eqToHom_trans]
    have hsp3 : (eqToIso (by congr 1; omega :
          Spider.strandObj K q n b .up =
          Spider.strandObj K q n (r + (b - (r + s)) + s) .up)).hom ≫
        Spider.split0n K q n (r + (b - (r + s))) s (by omega) =
        (eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
        Spider.split0n K q n (b - s) s (by omega) ≫
        ((eqToIso (by congr 1; omega)).hom ▷ Spider.strandObj K q n s .up) := by
      have hgen : ∀ (x y : ℕ) (hxy : x = y) (hx : x + s ≤ n) (hy : y + s ≤ n),
          (eqToIso (by rw [hxy])).hom ≫ Spider.split0n K q n y s hy =
            Spider.split0n K q n x s hx ≫
              ((eqToIso (by rw [hxy])).hom ▷ Spider.strandObj K q n s .up) := by
        intro x y hxy hx hy; subst hxy; simp
      have := hgen (b - s) (r + (b - (r + s))) (by omega) (by omega) (by omega)
      rw [← this]
      simp only [← Category.assoc, eqToIso.hom, eqToHom_trans]
    have hsp4 : (eqToIso (by congr 1; omega :
          Spider.strandObj K q n b .up =
          Spider.strandObj K q n (r + (b - (r + s) + s)) .up)).hom ≫
        Spider.split0n K q n r (b - (r + s) + s) (by omega) =
        (eqToIso (by rw [Nat.add_sub_of_le hr])).hom ≫
        Spider.split0n K q n r (b - r) (by omega) ≫
        (Spider.strandObj K q n r .up ◁ (eqToIso (by congr 1; omega)).hom) := by
      have hgen : ∀ (x y : ℕ) (hxy : x = y) (hx : r + x ≤ n) (hy : r + y ≤ n),
          (eqToIso (by rw [hxy])).hom ≫ Spider.split0n K q n r y hy =
            Spider.split0n K q n r x hx ≫
              (Spider.strandObj K q n r .up ◁ (eqToIso (by rw [hxy])).hom) := by
        intro x y hxy hx hy; subst hxy; simp
      have := hgen (b - r) (b - (r + s) + s) (by omega) (by omega) (by omega)
      rw [← this]
      simp only [← Category.assoc, eqToIso.hom, eqToHom_trans]
    have hco' := congrArg ((eqToIso (by congr 1; omega :
      Spider.strandObj K q n b .up =
      Spider.strandObj K q n (r + (b - (r + s)) + s) .up)).hom ≫ ·) hco
    simp only [← Category.assoc] at hco'
    rw [hsp3] at hco'
    simp only [Category.assoc] at hco'
    rw [← MonoidalCategory.comp_whiskerRight, hsp2] at hco'
    have heq_rhs : (eqToIso (by congr 1; omega :
          Spider.strandObj K q n b .up =
          Spider.strandObj K q n (r + (b - (r + s)) + s) .up)).hom ≫
        (eqToIso (by rw [Nat.add_assoc])).hom =
        (eqToIso (by congr 1; omega :
          Spider.strandObj K q n b .up =
          Spider.strandObj K q n (r + (b - (r + s) + s)) .up)).hom := by
      simp only [eqToIso.hom, eqToHom_trans]
    rw [← Category.assoc (eqToIso _).hom (eqToIso _).hom, heq_rhs,
      ← Category.assoc _ (Spider.split0n K q n r (b - (r + s) + s) _), hsp4] at hco'
    simp only [Category.assoc] at hco'
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hsp1] at hco'
    have htr : ((Spider.strandObj K q n r .up ◁
        ((eqToIso (by congr 1; omega :
          Spider.strandObj K q n (b - r - s) .up =
          Spider.strandObj K q n (b - (r + s)) .up)).hom ▷ Spider.strandObj K q n s .up)) ≫
        (α_ _ _ _).inv) =
        (α_ _ _ _).inv ≫
        ((Spider.strandObj K q n r .up ◁
          (eqToIso (by congr 1; omega :
            Spider.strandObj K q n (b - r - s) .up =
            Spider.strandObj K q n (b - (r + s)) .up)).hom) ▷
          Spider.strandObj K q n s .up) := by
      rw [associator_inv_naturality_middle]
    have hinv : ((Spider.strandObj K q n r .up ◁
          (eqToIso (by congr 1; omega :
            Spider.strandObj K q n (b - r - s) .up =
            Spider.strandObj K q n (b - (r + s)) .up)).hom) ▷
          Spider.strandObj K q n s .up) ≫
        ((Spider.strandObj K q n r .up ◁
          (eqToIso (by congr 1; omega :
            Spider.strandObj K q n (b - (r + s)) .up =
            Spider.strandObj K q n (b - r - s) .up)).hom) ▷
          Spider.strandObj K q n s .up) = 𝟙 _ := by
      rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp]
      simp only [eqToIso.hom, eqToHom_trans, eqToHom_refl, MonoidalCategory.whiskerLeft_id,
        MonoidalCategory.id_whiskerRight]
    have hco'' := congrArg (· ≫ ((Spider.strandObj K q n r .up ◁
        (eqToIso (by congr 1; omega :
          Spider.strandObj K q n (b - (r + s)) .up =
          Spider.strandObj K q n (b - r - s) .up)).hom) ▷
        Spider.strandObj K q n s .up)) hco'.symm
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.comp_whiskerRight] at hco'' ⊢
    have htr_c : (Spider.strandObj K q n r .up ◁
          ((eqToIso (by congr 1; omega :
            Spider.strandObj K q n (b - r - s) .up =
            Spider.strandObj K q n (b - (r + s)) .up)).hom ▷ Spider.strandObj K q n s .up)) ≫
        (α_ _ _ _).inv ≫
        ((Spider.strandObj K q n r .up ◁
          (eqToIso (by congr 1; omega :
            Spider.strandObj K q n (b - (r + s)) .up =
            Spider.strandObj K q n (b - r - s) .up)).hom) ▷
          Spider.strandObj K q n s .up) = (α_ _ _ _).inv := by
      rw [← Category.assoc, htr, Category.assoc, hinv, Category.comp_id]
    rw [htr_c] at hco''
    rw [hco'']
    congr 3
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp]
    congr 2
    simp only [eqToIso.hom, eqToHom_trans]
  let sp1 := (eqToIso (by rw [Nat.add_sub_of_le hr])).hom ≫
    Spider.split0n K q n r (b - r) (by omega)
  let sp2 := (eqToIso (by rw [Nat.sub_add_cancel (by omega : s ≤ b - r)])).hom ≫
    Spider.split0n K q n (b - r - s) s (by omega)
  let sp3 := (eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
    Spider.split0n K q n (b - s) s (by omega)
  let sp4 := (eqToIso (by rw [Nat.add_sub_of_le (by omega : r ≤ b - s)])).hom ≫
    Spider.split0n K q n r (b - s - r) (by omega)
  let mA := Spider.merge0n K q n a r har
  let mC := Spider.merge0n K q n s c (by omega) ≫ (eqToIso (by rw [Nat.add_comm])).hom
  let e := (eqToIso (by congr 1; omega :
    Spider.strandObj K q n (b - s - r) .up = Spider.strandObj K q n (b - r - s) .up)).hom
  have h1' : sp1 ≫ (Spider.strandObj K q n r .up ◁ sp2) ≫ (α_ _ _ _).inv =
      sp3 ≫ ((sp4 ≫ (Spider.strandObj K q n r .up ◁ e)) ▷ Spider.strandObj K q n s .up) := h1
  simp only [Category.assoc]
  change (((_ ◁ sp1) ≫ (α_ _ _ _).inv ≫ (mA ▷ _)) ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ ((sp2 ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ mC))) ≫ (α_ _ _ _).inv =
    (α_ _ _ _).hom ≫ (_ ◁ ((sp3 ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ mC))) ≫ (α_ _ _ _).inv ≫
      (((_ ◁ sp4) ≫ (α_ _ _ _).inv ≫ (mA ▷ _)) ▷ _) ≫ ((_ ◁ e) ▷ _)
  have hLHS : (((_ ◁ sp1) ≫ (α_ _ _ _).inv ≫ (mA ▷ _)) ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ ((sp2 ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ mC))) ≫ (α_ _ _ _).inv =
      (𝟙 _ ⊗≫ (Spider.strandObj K q n a .up ◁
        ((sp1 ≫ (Spider.strandObj K q n r .up ◁ sp2) ≫ (α_ _ _ _).inv) ▷
          Spider.strandObj K q n c .up)) ⊗≫ 𝟙 _) ≫
      ((mA ▷ _) ▷ _) ≫ ((_ ⊗ _) ◁ mC) := by
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    have hsw1 : ((mA ▷ Spider.strandObj K q n (b - r) .up) ▷ Spider.strandObj K q n c .up) ≫
        (α_ _ _ _).hom ≫
        (Spider.strandObj K q n (a + r) .up ◁ (sp2 ▷ Spider.strandObj K q n c .up)) =
        (α_ _ _ _).hom ≫
        ((Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n r .up) ◁
          (sp2 ▷ Spider.strandObj K q n c .up)) ≫
        (mA ▷ ((Spider.strandObj K q n (b - r - s) .up ⊗ Spider.strandObj K q n s .up) ⊗
          Spider.strandObj K q n c .up)) := by
      rw [associator_naturality_left_assoc]
      congr 1
      exact (whisker_exchange mA (sp2 ▷ Spider.strandObj K q n c .up)).symm
    rw [← Category.assoc (α_ _ _ _).hom,
      ← Category.assoc ((mA ▷ Spider.strandObj K q n (b - r) .up) ▷ _), hsw1]
    simp only [Category.assoc]
    have hsw2 : (mA ▷ ((Spider.strandObj K q n (b - r - s) .up ⊗ Spider.strandObj K q n s .up) ⊗
          Spider.strandObj K q n c .up)) ≫
        (Spider.strandObj K q n (a + r) .up ◁ (α_ _ _ _).hom) ≫
        (Spider.strandObj K q n (a + r) .up ◁
          (Spider.strandObj K q n (b - r - s) .up ◁ mC)) ≫
        (α_ _ _ _).inv =
        ((Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n r .up) ◁ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫
        ((mA ▷ Spider.strandObj K q n (b - r - s) .up) ▷
          (Spider.strandObj K q n s .up ⊗ Spider.strandObj K q n c .up)) ≫
        ((Spider.strandObj K q n (a + r) .up ⊗ Spider.strandObj K q n (b - r - s) .up) ◁ mC) := by
      monoidal
    rw [hsw2]
    monoidal
  have hRHS : (α_ _ _ _).hom ≫ (_ ◁ ((sp3 ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ mC))) ≫ (α_ _ _ _).inv ≫
      (((_ ◁ sp4) ≫ (α_ _ _ _).inv ≫ (mA ▷ _)) ▷ _) ≫ ((_ ◁ e) ▷ _) =
      (𝟙 _ ⊗≫ (Spider.strandObj K q n a .up ◁
        ((sp3 ≫ ((sp4 ≫ (Spider.strandObj K q n r .up ◁ e)) ▷
          Spider.strandObj K q n s .up)) ▷ Spider.strandObj K q n c .up)) ⊗≫ 𝟙 _) ≫
      ((mA ▷ _) ▷ _) ≫ ((_ ⊗ _) ◁ mC) := by
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    have hsw1 : (Spider.strandObj K q n a .up ◁
          (Spider.strandObj K q n (b - s) .up ◁ mC)) ≫
        (α_ _ _ _).inv ≫
        ((Spider.strandObj K q n a .up ◁ sp4) ▷ Spider.strandObj K q n (c + s) .up) =
        (α_ _ _ _).inv ≫
        ((Spider.strandObj K q n a .up ◁ sp4) ▷
          (Spider.strandObj K q n s .up ⊗ Spider.strandObj K q n c .up)) ≫
        ((Spider.strandObj K q n a .up ⊗
          (Spider.strandObj K q n r .up ⊗ Spider.strandObj K q n (b - s - r) .up)) ◁ mC) := by
      rw [associator_inv_naturality_right_assoc]
      congr 1
      exact whisker_exchange (Spider.strandObj K q n a .up ◁ sp4) mC
    rw [← Category.assoc (α_ _ _ _).inv,
      ← Category.assoc (Spider.strandObj K q n a .up ◁ (Spider.strandObj K q n (b - s) .up ◁ mC)),
      hsw1]
    simp only [Category.assoc]
    have hsw2 : ((Spider.strandObj K q n a .up ⊗
          (Spider.strandObj K q n r .up ⊗ Spider.strandObj K q n (b - s - r) .up)) ◁ mC) ≫
        ((α_ _ _ _).inv ▷ Spider.strandObj K q n (c + s) .up) ≫
        ((mA ▷ Spider.strandObj K q n (b - s - r) .up) ▷ Spider.strandObj K q n (c + s) .up) ≫
        ((Spider.strandObj K q n (a + r) .up ◁ e) ▷ Spider.strandObj K q n (c + s) .up) =
        ((α_ _ _ _).inv ▷ (Spider.strandObj K q n s .up ⊗ Spider.strandObj K q n c .up)) ≫
        (((Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n r .up) ◁ e) ▷
          (Spider.strandObj K q n s .up ⊗ Spider.strandObj K q n c .up)) ≫
        ((mA ▷ Spider.strandObj K q n (b - r - s) .up) ▷
          (Spider.strandObj K q n s .up ⊗ Spider.strandObj K q n c .up)) ≫
        ((Spider.strandObj K q n (a + r) .up ⊗ Spider.strandObj K q n (b - r - s) .up) ◁ mC) := by
      have h1 : (mA ▷ Spider.strandObj K q n (b - s - r) .up) ≫
          (Spider.strandObj K q n (a + r) .up ◁ e) =
          ((Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n r .up) ◁ e) ≫
          (mA ▷ Spider.strandObj K q n (b - r - s) .up) := (whisker_exchange mA e).symm
      have h2 : (((α_ _ _ _).inv ≫ (mA ▷ Spider.strandObj K q n (b - s - r) .up) ≫
            (Spider.strandObj K q n (a + r) .up ◁ e)) ▷
          (Spider.strandObj K q n s .up ⊗ Spider.strandObj K q n c .up)) =
          (((α_ _ _ _).inv ≫ ((Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n r .up) ◁ e) ≫
            (mA ▷ Spider.strandObj K q n (b - r - s) .up)) ▷
          (Spider.strandObj K q n s .up ⊗ Spider.strandObj K q n c .up)) := by rw [h1]
      have h3 := whisker_exchange
        ((α_ _ _ _).inv ≫ (mA ▷ Spider.strandObj K q n (b - s - r) .up) ≫
          (Spider.strandObj K q n (a + r) .up ◁ e)) mC
      simp only [MonoidalCategory.comp_whiskerRight, Category.assoc] at h2 h3
      rw [h3, ← Category.assoc _ _ (_ ◁ mC), ← Category.assoc _ _ (_ ◁ mC),
        ← Category.assoc _ _ (_ ◁ mC), h2]
      simp only [Category.assoc]
    rw [hsw2]
    monoidal
  rw [hLHS, hRHS, h1']

end SerreAndAdj

end Papers.arxiv_1210_6437
