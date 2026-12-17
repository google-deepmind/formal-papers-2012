/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.SpiderSwap
public import Papers.arxiv_1210_6437.SpiderLadders

/-!
# Upward Normal Form of Objects and Generators of the Spider Category

Helper constructions for **Theorem 5.3.1 (`thm:laddering`)** of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`, §5.3).

1. `Spider.tagIso : k⁻ ≅ l⁺` for $k + l = n$, built from the tags and their cancellation
   (Eq. (2.12)), and its extensions `strandToUpIso` and `spiderUpIso` identifying every object of
   `Spider K q n` with an upward tensor product `spiderUpTensor`.
2. The six elementary web generators (`merge`, `split`, `tagUpL`, `tagDownL`, `ev`, `coev`)
   conjugated by `spiderUpIso`, expressed through the vertices `Spider.merge`, `Spider.split`
   with free endpoints.
3. A merge or split vertex as a single ladder rung next to a $0$-strand
   (`Spider.merge_eq_rungE`, `Spider.split_eq_rungF`).
-/

public noncomputable section

open CategoryTheory MonoidalCategory ExactPairing TauCeti

namespace Papers.arxiv_1210_6437

universe u

variable {K : Type u} [Field K] {q : K} {n : ℕ}

/-! ### 1. Vertices as rungs next to a $0$-strand -/

private theorem unit_split_comp_merge {C : Type*} [Category* C] [MonoidalCategory C] {A X Y W : C}
    (e : A ≅ 𝟙_ C) (f : X ⊗ Y ⟶ W) :
    (((λ_ X).inv ≫ e.inv ▷ X) ▷ Y ≫ (α_ A X Y).hom ≫ A ◁ f) ≫ e.hom ▷ W ≫ (λ_ W).hom = f := by
  rw [Category.assoc, Category.assoc, whisker_exchange_assoc, leftUnitor_naturality]
  simp

private theorem unit_split_comp_merge' {C : Type*} [Category* C] [MonoidalCategory C]
    {A X Y W : C} (e : A ≅ 𝟙_ C) (f : W ⟶ X ⊗ Y) :
    (λ_ W).inv ≫ e.inv ▷ W ≫ A ◁ f ≫ (α_ A X Y).inv ≫ (e.hom ▷ X ≫ (λ_ X).hom) ▷ Y = f := by
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  simp

namespace Spider

/-- A merge vertex $k^+ \otimes l^+ \to m^+$ is the rung $E^{(k)}$ emptying the left strand,
followed by deleting the resulting $0$-strand (`arXiv:1210.6437v4`, §5.3). -/
theorem merge_eq_rungE {k l m : ℕ} (hk : k ≤ n) :
    merge K q n k l m =
      rungE K q n k k l 0 m ≫ (strandZeroIso K q n).hom ▷ strandObj K q n m ≫ (λ_ _).hom := by
  rw [rungE_eq, split_zero_left hk]
  exact (unit_split_comp_merge _ _).symm

/-- A split vertex $m^+ \to k^+ \otimes l^+$ is the creation of a $0$-strand followed by the
rung $F^{(k)}$ filling it (`arXiv:1210.6437v4`, §5.3). -/
theorem split_eq_rungF {k l m : ℕ} (hk : k ≤ n) :
    split K q n m k l =
      (λ_ _).inv ≫ (strandZeroIso K q n).inv ▷ strandObj K q n m ≫ rungF K q n k 0 m k l := by
  rw [rungF_eq, merge_zero_left hk]
  exact (unit_split_comp_merge' _ _).symm

end Spider

/-! ### Caps and cups on strands with positive labels -/

section CapsCups

/-- An isomorphism and its mate intertwine the evaluations. -/
private theorem rightAdjointMate_hom_tensorHom_comp_evaluation {C : Type*} [Category* C]
    [MonoidalCategory C] [RightRigidCategory C] {X Y : C} (e : X ≅ Y) :
    (e.symm.rightAdjointMate.hom ⊗ₘ e.hom) ≫ ε_ Y Yᘁ = ε_ X Xᘁ := by
  rw [Iso.rightAdjointMate_hom, Iso.symm_hom, tensorHom_def', Category.assoc,
    rightAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc, e.hom_inv_id, whiskerLeft_id,
    Category.id_comp]

/-- An isomorphism and its mate intertwine the coevaluations. -/
private theorem coevaluation_comp_tensorHom_rightAdjointMate_inv {C : Type*} [Category* C]
    [MonoidalCategory C] [RightRigidCategory C] {X Y : C} (e : X ≅ Y) :
    η_ Y Yᘁ ≫ (e.inv ⊗ₘ e.symm.rightAdjointMate.inv) = η_ X Xᘁ := by
  rw [Iso.rightAdjointMate_inv, Iso.symm_inv, tensorHom_def', ← Category.assoc,
    coevaluation_comp_rightAdjointMate, Category.assoc, ← comp_whiskerRight, e.hom_inv_id,
    id_whiskerRight, Category.comp_id]

private theorem comp_tensorHom_eq {C : Type*} [Category* C] [MonoidalCategory C]
    {A B D X Y : C} (t : A ⟶ B) (d : B ⟶ D) (u : X ⟶ Y) :
    (t ≫ d) ⊗ₘ u = t ▷ X ≫ (d ⊗ₘ u) := by
  simp [tensorHom_def]

private theorem tensorHom_comp_eq {C : Type*} [Category* C] [MonoidalCategory C]
    {A B D X Y : C} (u : X ⟶ Y) (t : A ⟶ B) (d : B ⟶ D) :
    u ⊗ₘ (t ≫ d) = X ◁ t ≫ (u ⊗ₘ d) := by
  simp [tensorHom_def']

private theorem tensorHom_comp_eq' {C : Type*} [Category* C] [MonoidalCategory C]
    {A B D X Y : C} (u : X ⟶ Y) (d : A ⟶ B) (r : B ⟶ D) :
    u ⊗ₘ (d ≫ r) = (u ⊗ₘ d) ≫ Y ◁ r := by
  simp [tensorHom_def]

private theorem comp_tensorHom_eq' {C : Type*} [Category* C] [MonoidalCategory C]
    {A B D X Y : C} (d : A ⟶ B) (r : B ⟶ D) (u : X ⟶ Y) :
    (d ≫ r) ⊗ₘ u = (d ⊗ₘ u) ≫ r ▷ Y := by
  simp [tensorHom_def']

private theorem coevaluation_whiskerLeft_comp_whiskerRight {C : Type*} [Category* C]
    [MonoidalCategory C] [RightRigidCategory C] {X W N : C} (w : (Xᘁ : C) ⟶ W) (r : X ⟶ N) :
    (η_ X Xᘁ ≫ X ◁ w) ≫ r ▷ W = η_ N Nᘁ ≫ N ◁ (rᘁ ≫ w) := by
  rw [Category.assoc, whisker_exchange, MonoidalCategory.whiskerLeft_comp,
    coevaluation_comp_rightAdjointMate_assoc]

/-- A cap on `D ≅ Sᘁ`, precomposed with a morphism `t` into `Sᘁ`, is the cap on the source of
`t` precomposed with the half-turn rotation of `t`. -/
private theorem whiskerLeft_comp_tensorHom_comp_evaluation {C : Type*} [Category* C]
    [MonoidalCategory C] [RigidCategory C] [PivotalCategory C] {S D N : C} (d : (Sᘁ : C) ≅ D)
    (u : S ⟶ Dᘁ) (hu : u = (pivotalIsoApp S).hom ≫ d.invᘁ) (t : N ⟶ Sᘁ) :
    S ◁ t ≫ (u ⊗ₘ d.hom) ≫ ε_ D Dᘁ = ((pivotalIsoApp S).hom ≫ tᘁ) ▷ N ≫ ε_ N Nᘁ := by
  subst hu
  have h := rightAdjointMate_hom_tensorHom_comp_evaluation d
  rw [Iso.rightAdjointMate_hom, Iso.symm_hom] at h
  rw [comp_tensorHom_eq, Category.assoc, h, comp_whiskerRight, Category.assoc,
    rightAdjointMate_comp_evaluation, whisker_exchange_assoc]

/-- A cup on `D ≅ Sᘁ`, postcomposed with a morphism `r` out of `Sᘁ`, is the cup on the target
of `r` postcomposed with the half-turn rotation of `r`. -/
private theorem coevaluation_comp_tensorHom_comp_whiskerRight {C : Type*} [Category* C]
    [MonoidalCategory C] [RigidCategory C] [PivotalCategory C] {S D N : C} (d : (Sᘁ : C) ≅ D)
    (u : Dᘁ ⟶ S) (hu : u = d.homᘁ ≫ (pivotalIsoApp S).inv) (r : Sᘁ ⟶ N) :
    (η_ D Dᘁ ≫ (d.inv ⊗ₘ u)) ≫ r ▷ S = η_ N Nᘁ ≫ N ◁ (rᘁ ≫ (pivotalIsoApp S).inv) := by
  subst hu
  have h := coevaluation_comp_tensorHom_rightAdjointMate_inv d
  rw [Iso.rightAdjointMate_inv, Iso.symm_inv] at h
  rw [tensorHom_comp_eq', ← Category.assoc (η_ _ _), h]
  exact coevaluation_whiskerLeft_comp_whiskerRight _ r

namespace FreeSpider

/-- The cap on the generating object $k^+$ is the cap on the strand $k^+$. -/
theorem evaluation_up (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    ((strandObjDualIsoDown K n k hk hkn).hom ⊗ₘ (strandObjIsoUp K n k hk hkn).hom) ≫
        ε_ (up K n ⟨k, hk, hkn⟩) (up K n ⟨k, hk, hkn⟩)ᘁ =
      ε_ (strandObj K n k) (strandObj K n k)ᘁ :=
  rightAdjointMate_hom_tensorHom_comp_evaluation (strandObjIsoUp K n k hk hkn)

/-- The cup on the generating object $k^+$ is the cup on the strand $k^+$. -/
theorem coevaluation_up (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    η_ (up K n ⟨k, hk, hkn⟩) (up K n ⟨k, hk, hkn⟩)ᘁ ≫
        ((strandObjIsoUp K n k hk hkn).inv ⊗ₘ (strandObjDualIsoDown K n k hk hkn).inv) =
      η_ (strandObj K n k) (strandObj K n k)ᘁ :=
  coevaluation_comp_tensorHom_rightAdjointMate_inv (strandObjIsoUp K n k hk hkn)

/-- The cap on the generating object $k^-$, precomposed with a morphism `t` into the dual of the
strand $k^+$, is the cap on the source of `t` precomposed with the half-turn rotation of `t`. -/
theorem whiskerLeft_comp_evaluation_down (k : ℕ) (hk : 0 < k) (hkn : k < n)
    {N : FreeSpider K n} (t : N ⟶ (strandObj K n k)ᘁ) :
    strandObj K n k ◁ t ≫
        ((strandObjIsoUp K n k hk hkn).hom ⊗ₘ (strandObjDualIsoDown K n k hk hkn).hom) ≫
        ε_ (down K n ⟨k, hk, hkn⟩) (down K n ⟨k, hk, hkn⟩)ᘁ =
      ((pivotalIsoApp (strandObj K n k)).hom ≫ tᘁ) ▷ N ≫ ε_ N Nᘁ := by
  have h : (strandObjIsoUp K n k hk hkn).hom = (pivotalIsoApp (strandObj K n k)).hom ≫
      (strandObjIsoUp K n k hk hkn).homᘁᘁ :=
    (Category.comp_id _).symm.trans
      ((congrArg ((strandObjIsoUp K n k hk hkn).hom ≫ ·) (pivotalIsoApp_up_hom K n _).symm).trans
        (pivotalIsoApp_hom_naturality (strandObjIsoUp K n k hk hkn).hom))
  exact whiskerLeft_comp_tensorHom_comp_evaluation (strandObjDualIsoDown K n k hk hkn) _
    (h.trans (congrArg (_ ≫ ·ᘁ) (strandObjDualIsoDown_inv K n k hk hkn).symm)) t

/-- The cup on the generating object $k^-$, postcomposed with a morphism `r` out of the dual of
the strand $k^+$, is the cup on the target of `r` postcomposed with the half-turn rotation of
`r`. -/
theorem coevaluation_down_comp_whiskerRight (k : ℕ) (hk : 0 < k) (hkn : k < n)
    {N : FreeSpider K n} (r : (strandObj K n k)ᘁ ⟶ N) :
    (η_ (down K n ⟨k, hk, hkn⟩) (down K n ⟨k, hk, hkn⟩)ᘁ ≫
        ((strandObjDualIsoDown K n k hk hkn).inv ⊗ₘ (strandObjIsoUp K n k hk hkn).inv)) ≫
        r ▷ strandObj K n k =
      η_ N Nᘁ ≫ N ◁ (rᘁ ≫ (pivotalIsoApp (strandObj K n k)).inv) := by
  have h : (strandObjIsoUp K n k hk hkn).inv =
      (strandObjIsoUp K n k hk hkn).invᘁᘁ ≫ (pivotalIsoApp (strandObj K n k)).inv :=
    (Category.id_comp _).symm.trans
      ((congrArg (· ≫ (strandObjIsoUp K n k hk hkn).inv) (pivotalIsoApp_up_inv K n _).symm).trans
        (pivotalIsoApp_inv_naturality (strandObjIsoUp K n k hk hkn).inv).symm)
  exact coevaluation_comp_tensorHom_comp_whiskerRight (strandObjDualIsoDown K n k hk hkn) _
    (h.trans (congrArg (·ᘁ ≫ _) (strandObjDualIsoDown_hom K n k hk hkn).symm)) r

end FreeSpider

end CapsCups

/-! ### 3. The tag isomorphism and the upward normal form of objects -/

namespace Spider

variable (K q n) in
/-- Strands with equal labels are isomorphic. -/
@[expose]
def strandObjCongr {k l : ℕ} (h : k = l) : strandObj K q n k ≅ strandObj K q n l :=
  (toSpider K q n).mapIso (FreeSpider.strandObjCongr K n h)

/-- The isomorphism between strands with the same label is the identity. -/
@[simp]
theorem strandObjCongr_rfl (k : ℕ) :
    strandObjCongr K q n (rfl : k = k) = Iso.refl (strandObj K q n k) := by
  ext
  simp only [strandObjCongr, FreeSpider.strandObjCongr, eqToIso_refl, Functor.mapIso_refl,
    Iso.refl_hom]
  rfl

/-- The right tag $k^- \to l^+$ depends on $l$ only through its value. -/
theorem tagDownR_comp_strandObjCongr {k l l' : ℕ} (h : l = l') :
    tagDownR K q n k l ≫ (strandObjCongr K q n h).hom = tagDownR K q n k l' := by
  subst h
  simp

/-- Eq. (2.3) of `arXiv:1210.6437v4`, solved for the right tag $k^- \to l^+$. -/
theorem tagDownR_eq_smul_tagDownL (k l : ℕ) :
    tagDownR K q n k l = ((-1 : K) ^ (k * l)) • tagDownL K q n k l := by
  rw [tagDownL_eq_smul_tagDownR k l, smul_smul, ← mul_pow]
  simp

/-- The isomorphism $k^- \cong l^+$ for $k + l = n$ given by the tags
(`arXiv:1210.6437v4`, Eq. (2.12)). -/
@[expose, simps]
def tagIso {k l : ℕ} (h : k + l = n) : (strandObj K q n k)ᘁ ≅ strandObj K q n l where
  hom := tagDownR K q n k l
  inv := tagUpL K q n l k
  hom_inv_id := tagDownR_comp_tagUpL h
  inv_hom_id := tagUpL_comp_tagDownR (by omega)

end Spider

/-- Upward weight assigned to a single oriented strand: `k⁺ ↦ k`, `k⁻ ↦ n - k`. -/
@[expose] def strandUpWeight {n : ℕ} (s : Strand n) : ℕ :=
  match s.dir with
  | .up => s.label
  | .down => n - s.label

/-- The upward weight of a strand is below $n$. -/
theorem strandUpWeight_lt {n : ℕ} (s : Strand n) : strandUpWeight s < n := by
  obtain ⟨⟨l, hp, hl⟩, d⟩ := s
  cases d <;> simp [strandUpWeight] <;> omega

/-- The upward weight of a strand is at most $n$. -/
theorem strandUpWeight_le {n : ℕ} (s : Strand n) : strandUpWeight s ≤ n :=
  (strandUpWeight_lt s).le

/-- Isomorphism converting any single oriented strand `[s]` to the upward strand
`Spider.strandObj K q n (strandUpWeight s)` (`arXiv:1210.6437v4`, §5.3): the identity for
$k^+$ and the tag $k^- \cong (n - k)^+$ for $k^-$. -/
@[expose]
def strandToUpIso (s : Strand n) :
    (toSpider K q n).obj (FreeSpider.ofList K n [s]) ≅
      Spider.strandObj K q n (strandUpWeight s) :=
  match s with
  | ⟨⟨k, hk, hkn⟩, .up⟩ =>
    (toSpider K q n).mapIso (FreeSpider.strandObjIsoUp K n k hk hkn).symm
  | ⟨⟨k, hk, hkn⟩, .down⟩ =>
    (toSpider K q n).mapIso (FreeSpider.strandObjDualIsoDown K n k hk hkn).symm ≪≫
      Spider.tagIso (Nat.add_sub_cancel' hkn.le)

/-- Upward weight tuple of a list of oriented strands. -/
@[expose] def upWeight {n : ℕ} (xs : List (Strand n)) : Fin xs.length → ℕ :=
  fun i ↦ strandUpWeight (xs.get i)

/-- Every entry of the upward weight tuple is at most $n$. -/
theorem upWeight_le {n : ℕ} (xs : List (Strand n)) (i : Fin xs.length) :
    upWeight xs i ≤ n :=
  strandUpWeight_le _

/-- Canonical isomorphism converting any object `FreeSpider.ofList K n xs` in `Spider K q n` to
`spiderUpTensor K q n (upWeight xs)` (`arXiv:1210.6437v4`, §5.3). -/
def spiderUpIso :
    ∀ (xs : List (Strand n)),
      (toSpider K q n).obj (FreeSpider.ofList K n xs) ≅
        spiderUpTensor K q n (upWeight xs)
  | [] => Iso.refl (𝟙_ (Spider K q n))
  | s :: xs =>
    (strandToUpIso s ⊗ᵢ spiderUpIso xs)

/-- `spiderUpIso` on the empty list is the identity of the unit object. -/
theorem spiderUpIso_nil :
    spiderUpIso (K := K) (n := n) [] = Iso.refl (𝟙_ (Spider K q n)) := by
  rw [spiderUpIso]

/-- `spiderUpIso` on a nonempty list is `strandToUpIso` tensored with `spiderUpIso` of the
tail. -/
theorem spiderUpIso_cons (s : Strand n) (xs : List (Strand n)) :
    spiderUpIso (K := K) (q := q) (s :: xs) = (strandToUpIso s ⊗ᵢ spiderUpIso xs) := by
  conv_lhs => rw [spiderUpIso]

/-! ### 4. Strictness of the unitors and associators on strand lists

`Spider K q n` is a quotient of a strict monoidal category of strand lists, so on objects given
by explicit lists the structural isomorphisms are identities. -/

section Strict

private theorem map_map_id (X : StrictSpider K n) :
    (toSpider K q n).map ((toFreeSpider K n).map (𝟙 X)) = 𝟙 _ :=
  (congrArg (toSpider K q n).map ((toFreeSpider K n).map_id _)).trans ((toSpider K q n).map_id _)

private theorem rightUnitor_single (a : Strand n) :
    ρ_ ((toSpider K q n).obj (FreeSpider.ofList K n [a])) = Iso.refl _ := by
  ext
  -- The right unitor of the strict category of strand lists is an identity.
  change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 (⟨[a]⟩ : StrictSpider K n))) = _
  exact map_map_id _

private theorem rightUnitor_pair (a b : Strand n) :
    ρ_ ((toSpider K q n).obj (FreeSpider.ofList K n [a]) ⊗
      (toSpider K q n).obj (FreeSpider.ofList K n [b])) = Iso.refl _ := by
  ext
  -- The right unitor of the strict category of strand lists is an identity.
  change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 (⟨[a, b]⟩ : StrictSpider K n))) = _
  exact map_map_id _

private theorem associator_pair_unit (a b : Strand n) :
    α_ ((toSpider K q n).obj (FreeSpider.ofList K n [a]))
      ((toSpider K q n).obj (FreeSpider.ofList K n [b])) (𝟙_ (Spider K q n)) = Iso.refl _ := by
  ext
  -- The associator of the strict category of strand lists is an identity.
  change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 (⟨[a, b]⟩ : StrictSpider K n))) = _
  exact map_map_id _

private theorem whiskerRight_unit_eq {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C}
    (g : X ⟶ Y) : g ▷ 𝟙_ C = (ρ_ X).hom ≫ g ≫ (ρ_ Y).inv := by
  rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

private theorem whiskerRight_unit_single (a b : Strand n)
    (g : (toSpider K q n).obj (FreeSpider.ofList K n [a]) ⟶
      (toSpider K q n).obj (FreeSpider.ofList K n [b])) :
    g ▷ 𝟙_ (Spider K q n) = g := by
  rw [whiskerRight_unit_eq, rightUnitor_single a, rightUnitor_single b]
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem associator_inv_comp_whiskerRight_unit (a b c : Strand n)
    (g : (toSpider K q n).obj (FreeSpider.ofList K n [a]) ⊗
        (toSpider K q n).obj (FreeSpider.ofList K n [b]) ⟶
      (toSpider K q n).obj (FreeSpider.ofList K n [c])) :
    (α_ _ _ _).inv ≫ g ▷ 𝟙_ (Spider K q n) = g := by
  rw [whiskerRight_unit_eq, rightUnitor_pair a b, rightUnitor_single c, associator_pair_unit a b]
  exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _))

private theorem whiskerRight_unit_comp_associator_hom (a b c : Strand n)
    (g : (toSpider K q n).obj (FreeSpider.ofList K n [c]) ⟶
      (toSpider K q n).obj (FreeSpider.ofList K n [a]) ⊗
        (toSpider K q n).obj (FreeSpider.ofList K n [b])) :
    g ▷ 𝟙_ (Spider K q n) ≫ (α_ _ _ _).hom = g := by
  rw [whiskerRight_unit_eq, rightUnitor_pair a b, rightUnitor_single c, associator_pair_unit a b]
  exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _))

private theorem whiskerLeft_rightUnitor_hom_comp (a b : Strand n)
    (g : (toSpider K q n).obj (FreeSpider.ofList K n [a]) ⊗
        (toSpider K q n).obj (FreeSpider.ofList K n [b]) ⟶ 𝟙_ (Spider K q n)) :
    (toSpider K q n).obj (FreeSpider.ofList K n [a]) ◁ (ρ_ _).hom ≫ g = g := by
  rw [rightUnitor_single b]
  exact (congrArg (· ≫ g) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp g)

private theorem comp_whiskerLeft_rightUnitor_inv (a b : Strand n)
    (g : 𝟙_ (Spider K q n) ⟶ (toSpider K q n).obj (FreeSpider.ofList K n [a]) ⊗
        (toSpider K q n).obj (FreeSpider.ofList K n [b])) :
    g ≫ (toSpider K q n).obj (FreeSpider.ofList K n [a]) ◁ (ρ_ _).inv = g := by
  rw [rightUnitor_single b]
  exact (congrArg (g ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id g)

private theorem tensorHom_conj_one_one {C : Type*} [Category* C] [MonoidalCategory C]
    {A B A' B' : C} (a : A' ⟶ A) (g : A ⟶ B) (b : B ⟶ B') :
    (a ⊗ₘ 𝟙 (𝟙_ C)) ≫ g ▷ 𝟙_ C ≫ (b ⊗ₘ 𝟙 (𝟙_ C)) = (a ≫ g ≫ b) ▷ 𝟙_ C := by
  simp only [tensorHom_id, comp_whiskerRight]

private theorem tensorHom_conj_two_one {C : Type*} [Category* C] [MonoidalCategory C]
    {A B D A' B' D' : C} (a : A' ⟶ A) (b : B' ⟶ B) (g : A ⊗ B ⟶ D) (d : D ⟶ D') :
    (a ⊗ₘ (b ⊗ₘ 𝟙 (𝟙_ C))) ≫ ((α_ A B _).inv ≫ g ▷ 𝟙_ C) ≫ (d ⊗ₘ 𝟙 (𝟙_ C)) =
      (α_ A' B' _).inv ≫ ((a ⊗ₘ b) ≫ g ≫ d) ▷ 𝟙_ C := by
  rw [Category.assoc, associator_inv_naturality_assoc]
  simp only [tensorHom_id, comp_whiskerRight]

private theorem tensorHom_conj_one_two {C : Type*} [Category* C] [MonoidalCategory C]
    {A B D A' B' D' : C} (d : D' ⟶ D) (g : D ⟶ A ⊗ B) (a : A ⟶ A') (b : B ⟶ B') :
    (d ⊗ₘ 𝟙 (𝟙_ C)) ≫ (g ▷ 𝟙_ C ≫ (α_ A B _).hom) ≫ (a ⊗ₘ (b ⊗ₘ 𝟙 (𝟙_ C))) =
      (d ≫ g ≫ (a ⊗ₘ b)) ▷ 𝟙_ C ≫ (α_ A' B' _).hom := by
  rw [Category.assoc, ← associator_naturality]
  simp only [tensorHom_id, comp_whiskerRight, Category.assoc]

end Strict

/-! ### 5. The web generators in upward normal form -/

/-- The generating merge vertex, conjugated by `strandToUpIso`, is the merge vertex
`Spider.merge` (`arXiv:1210.6437v4`, §2.1). -/
theorem strandToUpIso_conj_merge {k l m : ℕ} (hk : 0 < k)
    (hl : 0 < l) (hm : m < n) (h : k + l = m) :
    ((strandToUpIso (Strand.up ⟨k, hk, by omega⟩)).inv ⊗ₘ
        (strandToUpIso (Strand.up ⟨l, hl, by omega⟩)).inv) ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.merge ⟨k, hk, by omega⟩ ⟨l, hl, by omega⟩
          ⟨m, by omega, hm⟩ h)))) ≫
      (strandToUpIso (Strand.up ⟨m, by omega, hm⟩)).hom = Spider.merge K q n k l m := by
  exact Eq.symm ((congrArg (toSpider K q n).map (FreeSpider.merge_eq_gen hk hl hm h)).trans
    (((toSpider K q n).map_comp _ _).trans
      (congrArg (_ ≫ ·) ((toSpider K q n).map_comp _ _))))

/-- The generating split vertex, conjugated by `strandToUpIso`, is the split vertex
`Spider.split` (`arXiv:1210.6437v4`, §2.1). -/
theorem strandToUpIso_conj_split {k l m : ℕ} (hk : 0 < k)
    (hl : 0 < l) (hm : m < n) (h : k + l = m) :
    (strandToUpIso (Strand.up ⟨m, by omega, hm⟩)).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.split ⟨m, by omega, hm⟩ ⟨k, hk, by omega⟩
          ⟨l, hl, by omega⟩ h)))) ≫
      ((strandToUpIso (Strand.up ⟨k, hk, by omega⟩)).hom ⊗ₘ
        (strandToUpIso (Strand.up ⟨l, hl, by omega⟩)).hom) = Spider.split K q n m k l := by
  exact Eq.symm ((congrArg (toSpider K q n).map (FreeSpider.split_eq_gen hk hl hm h)).trans
    (((toSpider K q n).map_comp _ _).trans
      (congrArg (_ ≫ ·) ((toSpider K q n).map_comp _ _))))

/-- The generating tag $k^+ \to l^-$, conjugated by `strandToUpIso`, is an identity strand
(`arXiv:1210.6437v4`, Eq. (2.12)). -/
theorem strandToUpIso_conj_tagUpL {k l : ℕ} (hk : 0 < k)
    (hl : 0 < l) (h : k + l = n) :
    (strandToUpIso (Strand.up ⟨k, hk, by omega⟩)).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.tagUpL ⟨k, hk, by omega⟩ ⟨l, hl, by omega⟩ h)))) ≫
      (strandToUpIso (Strand.down ⟨l, hl, by omega⟩)).hom =
        (Spider.strandObjCongr K q n (by omega : k = n - l)).hom := by
  have h1 : Spider.tagUpL K q n k l =
      (toSpider K q n).map (FreeSpider.strandObjIsoUp K n k hk (by omega)).hom ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.tagUpL ⟨k, hk, by omega⟩ ⟨l, hl, by omega⟩ h)))) ≫
        (toSpider K q n).map (FreeSpider.strandObjDualIsoDown K n l hl (by omega)).inv := by
    exact (congrArg (toSpider K q n).map (FreeSpider.tagUpL_eq_gen hk hl h)).trans
      (((toSpider K q n).map_comp _ _).trans
        (congrArg (_ ≫ ·) ((toSpider K q n).map_comp _ _)))
  refine Eq.trans (?_ : _ = Spider.tagUpL K q n k l ≫ Spider.tagDownR K q n l (n - l)) ?_
  · refine Eq.trans ?_ (congrArg (· ≫ Spider.tagDownR K q n l (n - l)) h1.symm)
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  · rw [← Spider.tagDownR_comp_strandObjCongr (by omega : k = n - l), ← Category.assoc,
      Spider.tagUpL_comp_tagDownR h, Category.id_comp]

/-- The generating tag $k^- \to l^+$, conjugated by `strandToUpIso`, is $(-1)^{kl}$ times an
identity strand (`arXiv:1210.6437v4`, Eqs. (2.3) and (2.12)). -/
theorem strandToUpIso_conj_tagDownL {k l : ℕ} (hk : 0 < k)
    (hl : 0 < l) (h : k + l = n) :
    (strandToUpIso (Strand.down ⟨k, hk, by omega⟩)).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.tagDownL ⟨k, hk, by omega⟩ ⟨l, hl, by omega⟩ h)))) ≫
      (strandToUpIso (Strand.up ⟨l, hl, by omega⟩)).hom =
        ((-1 : K) ^ (k * l)) • (Spider.strandObjCongr K q n (by omega : n - k = l)).hom := by
  have h1 : Spider.tagDownL K q n k l =
      (toSpider K q n).map (FreeSpider.strandObjDualIsoDown K n k hk (by omega)).hom ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.tagDownL ⟨k, hk, by omega⟩ ⟨l, hl, by omega⟩ h)))) ≫
        (toSpider K q n).map (FreeSpider.strandObjIsoUp K n l hl (by omega)).inv := by
    exact (congrArg (toSpider K q n).map (FreeSpider.tagDownL_eq_gen hk hl h)).trans
      (((toSpider K q n).map_comp _ _).trans
        (congrArg (_ ≫ ·) ((toSpider K q n).map_comp _ _)))
  refine Eq.trans (?_ : _ = Spider.tagUpL K q n (n - k) k ≫ Spider.tagDownL K q n k l) ?_
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h1.symm)
  · rw [Spider.tagDownL_eq_smul_tagDownR k l, Linear.comp_smul,
      ← Spider.tagDownR_comp_strandObjCongr (by omega : n - k = l), ← Category.assoc,
      Spider.tagUpL_comp_tagDownR (by omega), Category.id_comp]

/-- The generating merge vertex in upward normal form (`arXiv:1210.6437v4`, §5.3). -/
theorem spiderUpIso_conj_merge {k l m : ℕ} (hk : 0 < k)
    (hl : 0 < l) (hm : m < n) (h : k + l = m) :
    (spiderUpIso [Strand.up ⟨k, hk, by omega⟩, Strand.up ⟨l, hl, by omega⟩]).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.merge ⟨k, hk, by omega⟩ ⟨l, hl, by omega⟩
          ⟨m, by omega, hm⟩ h)))) ≫
      (spiderUpIso [Strand.up ⟨m, by omega, hm⟩]).hom =
        (α_ (Spider.strandObj K q n k) (Spider.strandObj K q n l) (𝟙_ (Spider K q n))).inv ≫
          Spider.merge K q n k l m ▷ 𝟙_ (Spider K q n) := by
  rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
  refine Eq.trans ?_ (congrArg (fun x ↦ (α_ _ _ _).inv ≫ x ▷ 𝟙_ (Spider K q n))
    (strandToUpIso_conj_merge hk hl hm h))
  refine Eq.trans ?_ (tensorHom_conj_two_one _ _ _ _)
  exact congrArg (fun x ↦ _ ≫ x ≫ _) (associator_inv_comp_whiskerRight_unit _ _ _ _).symm

/-- The generating split vertex in upward normal form (`arXiv:1210.6437v4`, §5.3). -/
theorem spiderUpIso_conj_split {k l m : ℕ} (hk : 0 < k)
    (hl : 0 < l) (hm : m < n) (h : k + l = m) :
    (spiderUpIso [Strand.up ⟨m, by omega, hm⟩]).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.split ⟨m, by omega, hm⟩ ⟨k, hk, by omega⟩
          ⟨l, hl, by omega⟩ h)))) ≫
      (spiderUpIso [Strand.up ⟨k, hk, by omega⟩, Strand.up ⟨l, hl, by omega⟩]).hom =
        Spider.split K q n m k l ▷ 𝟙_ (Spider K q n) ≫
          (α_ (Spider.strandObj K q n k) (Spider.strandObj K q n l) (𝟙_ (Spider K q n))).hom := by
  rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
  refine Eq.trans ?_ (congrArg (fun x ↦ x ▷ 𝟙_ (Spider K q n) ≫ (α_ _ _ _).hom)
    (strandToUpIso_conj_split hk hl hm h))
  refine Eq.trans ?_ (tensorHom_conj_one_two (strandToUpIso (Strand.up ⟨m, by omega, hm⟩)).inv
    ((toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.split ⟨m, by omega, hm⟩ ⟨k, hk, by omega⟩
          ⟨l, hl, by omega⟩ h)))) :
      (toSpider K q n).obj (FreeSpider.ofList K n [Strand.up ⟨m, by omega, hm⟩]) ⟶
        (toSpider K q n).obj (FreeSpider.ofList K n [Strand.up ⟨k, hk, by omega⟩]) ⊗
          (toSpider K q n).obj (FreeSpider.ofList K n [Strand.up ⟨l, hl, by omega⟩]))
    (strandToUpIso (Strand.up ⟨k, hk, by omega⟩)).hom
    (strandToUpIso (Strand.up ⟨l, hl, by omega⟩)).hom)
  exact congrArg (fun x ↦ _ ≫ x ≫ _) (whiskerRight_unit_comp_associator_hom _ _ _ _).symm

/-- The generating tag $k^+ \to l^-$ in upward normal form is an identity strand
(`arXiv:1210.6437v4`, §5.3). -/
theorem spiderUpIso_conj_tagUpL {k l : ℕ} (hk : 0 < k)
    (hl : 0 < l) (h : k + l = n) :
    (spiderUpIso [Strand.up ⟨k, hk, by omega⟩]).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.tagUpL ⟨k, hk, by omega⟩ ⟨l, hl, by omega⟩ h)))) ≫
      (spiderUpIso [Strand.down ⟨l, hl, by omega⟩]).hom =
        (Spider.strandObjCongr K q n (by omega : k = n - l)).hom ▷ 𝟙_ (Spider K q n) := by
  rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
  refine Eq.trans ?_ (congrArg (fun x ↦ x ▷ 𝟙_ (Spider K q n))
    (strandToUpIso_conj_tagUpL hk hl h))
  refine Eq.trans ?_ (tensorHom_conj_one_one _ _ _)
  exact congrArg (fun x ↦ _ ≫ x ≫ _) (whiskerRight_unit_single _ _ _).symm

/-- The generating tag $k^- \to l^+$ in upward normal form is $(-1)^{kl}$ times an identity
strand (`arXiv:1210.6437v4`, §5.3). -/
theorem spiderUpIso_conj_tagDownL {k l : ℕ} (hk : 0 < k)
    (hl : 0 < l) (h : k + l = n) :
    (spiderUpIso [Strand.down ⟨k, hk, by omega⟩]).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.tagDownL ⟨k, hk, by omega⟩ ⟨l, hl, by omega⟩ h)))) ≫
      (spiderUpIso [Strand.up ⟨l, hl, by omega⟩]).hom =
        ((-1 : K) ^ (k * l)) •
          (Spider.strandObjCongr K q n (by omega : n - k = l)).hom ▷ 𝟙_ (Spider K q n) := by
  rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
  refine Eq.trans ?_ ((congrArg (fun x ↦ x ▷ 𝟙_ (Spider K q n))
    (strandToUpIso_conj_tagDownL hk hl h)).trans (MonoidalLinear.smul_whiskerRight _ _ _))
  refine Eq.trans ?_ (tensorHom_conj_one_one _ _ _)
  exact congrArg (fun x ↦ _ ≫ x ≫ _) (whiskerRight_unit_single _ _ _).symm

/-! ### 6. Caps and cups in upward normal form -/

section CapsCups

private theorem exactPairing_coevaluation_unique {C : Type*} [Category* C] [MonoidalCategory C]
    {X Y : C} (e₁ e₂ : ExactPairing X Y) (h : e₁.evaluation' = e₂.evaluation') :
    e₁.coevaluation' = e₂.coevaluation' := by
  have h1 := e₁.evaluation_coevaluation'
  have h2 := e₂.coevaluation_evaluation'
  rw [← h] at h2
  have hmid : e₁.coevaluation' ≫ (X ◁ (ρ_ Y).inv) ≫
      (X ◁ (Y ◁ e₂.coevaluation' ≫ (α_ Y X Y).inv ≫ e₁.evaluation' ▷ Y)) ≫
      (X ◁ (λ_ Y).hom) = e₂.coevaluation' := by
    calc e₁.coevaluation' ≫ (X ◁ (ρ_ Y).inv) ≫
            (X ◁ (Y ◁ e₂.coevaluation' ≫ (α_ Y X Y).inv ≫ e₁.evaluation' ▷ Y)) ≫
            (X ◁ (λ_ Y).hom)
        = (λ_ (𝟙_ C)).inv ≫ (e₁.coevaluation' ▷ 𝟙_ C ≫ (X ⊗ Y) ◁ e₂.coevaluation') ≫
            (α_ X Y (X ⊗ Y)).hom ≫ X ◁ ((α_ Y X Y).inv ≫ e₁.evaluation' ▷ Y) ≫
            (X ◁ (λ_ Y).hom) := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          monoidal
      _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ e₂.coevaluation' ≫ e₁.coevaluation' ▷ (X ⊗ Y)) ≫
            (α_ X Y (X ⊗ Y)).hom ≫ X ◁ ((α_ Y X Y).inv ≫ e₁.evaluation' ▷ Y) ≫
            (X ◁ (λ_ Y).hom) := by
          rw [← MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def']
      _ = e₂.coevaluation' ≫ (λ_ (X ⊗ Y)).inv ≫ (α_ (𝟙_ C) X Y).inv ≫
            ((e₁.coevaluation' ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e₁.evaluation') ▷ Y) ≫
            (ρ_ X).hom ▷ Y := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
          monoidal
      _ = e₂.coevaluation' := by
          rw [h1]; monoidal
  calc e₁.coevaluation'
      = e₁.coevaluation' ≫ (X ◁ (ρ_ Y).inv) ≫ (X ◁ ((ρ_ Y).hom ≫ (λ_ Y).inv)) ≫
          (X ◁ (λ_ Y).hom) := by monoidal
    _ = e₁.coevaluation' ≫ (X ◁ (ρ_ Y).inv) ≫
          (X ◁ (Y ◁ e₂.coevaluation' ≫ (α_ Y X Y).inv ≫ e₁.evaluation' ▷ Y)) ≫
          (X ◁ (λ_ Y).hom) := by rw [← h2]
    _ = e₂.coevaluation' := hmid

private theorem strictSpider_coeval_singleton {n : ℕ} (s : Strand n) :
    η_ (⟨[s]⟩ : StrictSpider K n) ⟨[s]⟩ᘁ = StrictSpider.mkHom (.gen (.coev s)) :=
  exactPairing_coevaluation_unique (X := (⟨[s]⟩ : StrictSpider K n)) (Y := ⟨[s.dual]⟩)
    (StrictSpider.listExactPairing [s]) (StrictSpider.strandExactPairing s)
    (StrictSpider.eval_singleton (K := K) s)

private theorem spider_eval_singleton {n : ℕ} (s : Strand n) :
    (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.gen (.ev s)))) =
      ε_ ((toSpider K q n).obj ((toFreeSpider K n).obj ⟨[s]⟩))
        ((toSpider K q n).obj ((toFreeSpider K n).obj ⟨[s]⟩))ᘁ :=
  ((congrArg (fun f ↦ (toSpider K q n).map ((toFreeSpider K n).map f))
      (StrictSpider.eval_singleton (K := K) s).symm).trans
    (congrArg (toSpider K q n).map
      (MonoidalQuotient.evaluation_rightDual_obj (I := pivotalIdeal K n) ⟨[s]⟩).symm)).trans
    (MonoidalQuotient.evaluation_rightDual_obj (I := spiderIdeal K q n) _).symm

private theorem spider_coeval_singleton {n : ℕ} (s : Strand n) :
    (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.gen (.coev s)))) =
      η_ ((toSpider K q n).obj ((toFreeSpider K n).obj ⟨[s]⟩))
        ((toSpider K q n).obj ((toFreeSpider K n).obj ⟨[s]⟩))ᘁ :=
  ((congrArg (fun f ↦ (toSpider K q n).map ((toFreeSpider K n).map f))
      (strictSpider_coeval_singleton (K := K) s).symm).trans
    (congrArg (toSpider K q n).map
      (MonoidalQuotient.coevaluation_rightDual_obj (I := pivotalIdeal K n) ⟨[s]⟩).symm)).trans
    (MonoidalQuotient.coevaluation_rightDual_obj (I := spiderIdeal K q n) _).symm

private theorem tensorHom_conj_ev {C : Type*} [Category* C] [MonoidalCategory C]
    {A B A' B' : C} (a : A' ⟶ A) (b : B' ⟶ B) (g : A ⊗ B ⟶ 𝟙_ C) :
    (a ⊗ₘ (b ⊗ₘ 𝟙 (𝟙_ C))) ≫ (A ◁ (ρ_ B).hom ≫ g) = A' ◁ (ρ_ B').hom ≫ (a ⊗ₘ b) ≫ g := by
  simp [tensorHom_def]

private theorem tensorHom_conj_coev {C : Type*} [Category* C] [MonoidalCategory C]
    {A B A' B' : C} (g : 𝟙_ C ⟶ A ⊗ B) (a : A ⟶ A') (b : B ⟶ B') :
    (g ≫ A ◁ (ρ_ B).inv) ≫ (a ⊗ₘ (b ⊗ₘ 𝟙 (𝟙_ C))) = g ≫ (a ⊗ₘ b) ≫ A' ◁ (ρ_ B').inv := by
  rw [Category.assoc, tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom, tensorHom_id,
    rightUnitor_inv_naturality]

/-- The cap on $k^+$, conjugated by `strandToUpIso`, is a merge vertex into the deleted strand
$n^+$ (`arXiv:1210.6437v4`, §2.1). -/
theorem strandToUpIso_conj_ev_up (k : ℕ) (hk : 0 < k)
    (hkn : k < n) :
    ((strandToUpIso (Strand.down ⟨k, hk, hkn⟩)).inv ⊗ₘ
        (strandToUpIso (Strand.up ⟨k, hk, hkn⟩)).inv) ≫
      ε_ ((toSpider K q n).obj (FreeSpider.up K n ⟨k, hk, hkn⟩))
        ((toSpider K q n).obj (FreeSpider.up K n ⟨k, hk, hkn⟩))ᘁ =
      Spider.merge K q n (n - k) k n ≫ (Spider.strandTopIso K q n).hom := by
  have E1 : ((toSpider K q n).map (FreeSpider.strandObjDualIsoDown K n k hk hkn).hom ⊗ₘ
        (toSpider K q n).map (FreeSpider.strandObjIsoUp K n k hk hkn).hom) ≫
      ε_ ((toSpider K q n).obj (FreeSpider.up K n ⟨k, hk, hkn⟩))
        ((toSpider K q n).obj (FreeSpider.up K n ⟨k, hk, hkn⟩))ᘁ =
      ε_ (Spider.strandObj K q n k) (Spider.strandObj K q n k)ᘁ :=
    (congrArg (_ ≫ ·) (toSpider_map_evaluation (FreeSpider.up K n ⟨k, hk, hkn⟩)).symm).trans
      ((congrArg (toSpider K q n).map (FreeSpider.evaluation_up k hk hkn)).trans
        (toSpider_map_evaluation (FreeSpider.strandObj K n k)))
  rw [Spider.merge_top (Nat.sub_add_cancel hkn.le), Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, ← E1]
  exact (congrArg (· ≫ _) (comp_tensorHom_eq _ _ _)).trans (Category.assoc _ _ _)

/-- The cap on $k^-$, conjugated by `strandToUpIso`, is $(-1)^{k(n-k)}$ times a merge vertex
into the deleted strand $n^+$ (`arXiv:1210.6437v4`, §2.1 and Eq. (2.3)). -/
theorem strandToUpIso_conj_ev_down (k : ℕ) (hk : 0 < k)
    (hkn : k < n) :
    ((strandToUpIso (Strand.up ⟨k, hk, hkn⟩)).inv ⊗ₘ
        (strandToUpIso (Strand.down ⟨k, hk, hkn⟩)).inv) ≫
      ε_ ((toSpider K q n).obj (FreeSpider.down K n ⟨k, hk, hkn⟩))
        ((toSpider K q n).obj (FreeSpider.down K n ⟨k, hk, hkn⟩))ᘁ =
      ((-1 : K) ^ (k * (n - k))) •
        (Spider.merge K q n k (n - k) n ≫ (Spider.strandTopIso K q n).hom) := by
  have E2 : Spider.strandObj K q n k ◁ Spider.tagUpL K q n (n - k) k ≫
        ((toSpider K q n).map (FreeSpider.strandObjIsoUp K n k hk hkn).hom ⊗ₘ
          (toSpider K q n).map (FreeSpider.strandObjDualIsoDown K n k hk hkn).hom) ≫
        ε_ ((toSpider K q n).obj (FreeSpider.down K n ⟨k, hk, hkn⟩))
          ((toSpider K q n).obj (FreeSpider.down K n ⟨k, hk, hkn⟩))ᘁ =
      Spider.tagUpR K q n k (n - k) ▷ Spider.strandObj K q n (n - k) ≫
        ε_ (Spider.strandObj K q n (n - k)) (Spider.strandObj K q n (n - k))ᘁ := by
    have key : (toSpider K q n).map
          (FreeSpider.strandObj K n k ◁ FreeSpider.tagUpL K n (n - k) k) ≫
        (toSpider K q n).map ((FreeSpider.strandObjIsoUp K n k hk hkn).hom ⊗ₘ
          (FreeSpider.strandObjDualIsoDown K n k hk hkn).hom) ≫
        (toSpider K q n).map
          (ε_ (FreeSpider.down K n ⟨k, hk, hkn⟩) (FreeSpider.down K n ⟨k, hk, hkn⟩)ᘁ) =
        (toSpider K q n).map
            (FreeSpider.tagUpR K n k (n - k) ▷ FreeSpider.strandObj K n (n - k)) ≫
          (toSpider K q n).map
            (ε_ (FreeSpider.strandObj K n (n - k)) (FreeSpider.strandObj K n (n - k))ᘁ) :=
      congrArg (toSpider K q n).map (FreeSpider.whiskerLeft_comp_evaluation_down k hk hkn
        (FreeSpider.tagUpL K n (n - k) k))
    exact (congrArg (fun x ↦
        (toSpider K q n).map (FreeSpider.strandObj K n k ◁ FreeSpider.tagUpL K n (n - k) k) ≫
          (toSpider K q n).map ((FreeSpider.strandObjIsoUp K n k hk hkn).hom ⊗ₘ
            (FreeSpider.strandObjDualIsoDown K n k hk hkn).hom) ≫ x)
        (toSpider_map_evaluation (FreeSpider.down K n ⟨k, hk, hkn⟩)).symm).trans
      (key.trans (congrArg (fun x ↦ (toSpider K q n).map
          (FreeSpider.tagUpR K n k (n - k) ▷ FreeSpider.strandObj K n (n - k)) ≫ x)
        (toSpider_map_evaluation (FreeSpider.strandObj K n (n - k)))))
  rw [Spider.merge_top (Nat.add_sub_cancel' hkn.le), Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Spider.tagUpL_eq_smul_tagUpR k (n - k),
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, smul_smul, ← mul_pow]
  simp only [mul_neg, mul_one, neg_neg, one_pow, one_smul]
  refine Eq.trans ?_ E2
  exact (congrArg (· ≫ _) (tensorHom_comp_eq _ _ _)).trans (Category.assoc _ _ _)

/-- The cup on $k^+$, conjugated by `strandToUpIso`, is $(-1)^{k(n-k)}$ times a split vertex
out of the deleted strand $n^+$ (`arXiv:1210.6437v4`, §2.1 and Eq. (2.3)). -/
theorem strandToUpIso_conj_coev_up (k : ℕ) (hk : 0 < k)
    (hkn : k < n) :
    η_ ((toSpider K q n).obj (FreeSpider.up K n ⟨k, hk, hkn⟩))
        ((toSpider K q n).obj (FreeSpider.up K n ⟨k, hk, hkn⟩))ᘁ ≫
      ((strandToUpIso (Strand.up ⟨k, hk, hkn⟩)).hom ⊗ₘ
        (strandToUpIso (Strand.down ⟨k, hk, hkn⟩)).hom) =
      ((-1 : K) ^ (k * (n - k))) •
        ((Spider.strandTopIso K q n).inv ≫ Spider.split K q n n k (n - k)) := by
  have C1 : η_ ((toSpider K q n).obj (FreeSpider.up K n ⟨k, hk, hkn⟩))
        ((toSpider K q n).obj (FreeSpider.up K n ⟨k, hk, hkn⟩))ᘁ ≫
      ((toSpider K q n).map (FreeSpider.strandObjIsoUp K n k hk hkn).inv ⊗ₘ
        (toSpider K q n).map (FreeSpider.strandObjDualIsoDown K n k hk hkn).inv) =
      η_ (Spider.strandObj K q n k) (Spider.strandObj K q n k)ᘁ :=
    (congrArg (· ≫ _) (toSpider_map_coevaluation (FreeSpider.up K n ⟨k, hk, hkn⟩)).symm).trans
      ((congrArg (toSpider K q n).map (FreeSpider.coevaluation_up k hk hkn)).trans
        (toSpider_map_coevaluation (FreeSpider.strandObj K n k)))
  rw [Spider.split_top (Nat.add_sub_cancel' hkn.le),
    Iso.inv_hom_id_assoc,
    Spider.tagDownL_eq_smul_tagDownR k (n - k),
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, smul_smul, ← mul_pow]
  simp only [mul_neg, mul_one, neg_neg, one_pow, one_smul]
  rw [← C1]
  exact (congrArg (_ ≫ ·) (tensorHom_comp_eq' _ _ _)).trans (Category.assoc _ _ _).symm

/-- The cup on $k^-$, conjugated by `strandToUpIso`, is a split vertex out of the deleted strand
$n^+$ (`arXiv:1210.6437v4`, §2.1). -/
theorem strandToUpIso_conj_coev_down (k : ℕ) (hk : 0 < k)
    (hkn : k < n) :
    η_ ((toSpider K q n).obj (FreeSpider.down K n ⟨k, hk, hkn⟩))
        ((toSpider K q n).obj (FreeSpider.down K n ⟨k, hk, hkn⟩))ᘁ ≫
      ((strandToUpIso (Strand.down ⟨k, hk, hkn⟩)).hom ⊗ₘ
        (strandToUpIso (Strand.up ⟨k, hk, hkn⟩)).hom) =
      (Spider.strandTopIso K q n).inv ≫ Spider.split K q n n (n - k) k := by
  have C2 : (η_ ((toSpider K q n).obj (FreeSpider.down K n ⟨k, hk, hkn⟩))
          ((toSpider K q n).obj (FreeSpider.down K n ⟨k, hk, hkn⟩))ᘁ ≫
        ((toSpider K q n).map (FreeSpider.strandObjDualIsoDown K n k hk hkn).inv ⊗ₘ
          (toSpider K q n).map (FreeSpider.strandObjIsoUp K n k hk hkn).inv)) ≫
        Spider.tagDownL K q n k (n - k) ▷ Spider.strandObj K q n k =
      η_ (Spider.strandObj K q n (n - k)) (Spider.strandObj K q n (n - k))ᘁ ≫
        Spider.strandObj K q n (n - k) ◁ Spider.tagDownR K q n (n - k) k := by
    have key : ((toSpider K q n).map
            (η_ (FreeSpider.down K n ⟨k, hk, hkn⟩) (FreeSpider.down K n ⟨k, hk, hkn⟩)ᘁ) ≫
          (toSpider K q n).map ((FreeSpider.strandObjDualIsoDown K n k hk hkn).inv ⊗ₘ
            (FreeSpider.strandObjIsoUp K n k hk hkn).inv)) ≫
          (toSpider K q n).map (FreeSpider.tagDownL K n k (n - k) ▷ FreeSpider.strandObj K n k) =
        (toSpider K q n).map
            (η_ (FreeSpider.strandObj K n (n - k)) (FreeSpider.strandObj K n (n - k))ᘁ) ≫
          (toSpider K q n).map
            (FreeSpider.strandObj K n (n - k) ◁ FreeSpider.tagDownR K n (n - k) k) :=
      congrArg (toSpider K q n).map (FreeSpider.coevaluation_down_comp_whiskerRight k hk hkn
        (FreeSpider.tagDownL K n k (n - k)))
    exact (congrArg (fun x ↦ (x ≫
          (toSpider K q n).map ((FreeSpider.strandObjDualIsoDown K n k hk hkn).inv ⊗ₘ
            (FreeSpider.strandObjIsoUp K n k hk hkn).inv)) ≫
          (toSpider K q n).map (FreeSpider.tagDownL K n k (n - k) ▷ FreeSpider.strandObj K n k))
        (toSpider_map_coevaluation (FreeSpider.down K n ⟨k, hk, hkn⟩)).symm).trans
      (key.trans (congrArg (fun x ↦ x ≫ (toSpider K q n).map
          (FreeSpider.strandObj K n (n - k) ◁ FreeSpider.tagDownR K n (n - k) k))
        (toSpider_map_coevaluation (FreeSpider.strandObj K n (n - k)))))
  have hsign : Spider.tagDownR K q n k (n - k) =
      ((-1 : K) ^ (k * (n - k))) • Spider.tagDownL K q n k (n - k) :=
    Spider.tagDownR_eq_smul_tagDownL k (n - k)
  rw [Spider.split_top (Nat.sub_add_cancel hkn.le),
    Iso.inv_hom_id_assoc,
    Spider.tagDownL_eq_smul_tagDownR (n - k) k,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← C2, Nat.mul_comm (n - k) k]
  refine ((congrArg (_ ≫ ·) (comp_tensorHom_eq'
    ((toSpider K q n).map (FreeSpider.strandObjDualIsoDown K n k hk hkn).inv)
    (Spider.tagDownR K q n k (n - k))
    ((toSpider K q n).map (FreeSpider.strandObjIsoUp K n k hk hkn).inv))).trans
    (Category.assoc _ _ _).symm).trans ?_
  exact (congrArg (_ ≫ ·) ((congrArg (· ▷ _) hsign).trans
    (MonoidalLinear.smul_whiskerRight _ _ _))).trans (Linear.comp_smul _ _ _ _ _ _)

/-- The cap generator on $k^+$ in upward normal form (`arXiv:1210.6437v4`, §5.3). -/
theorem spiderUpIso_conj_ev_up (k : ℕ) (hk : 0 < k)
    (hkn : k < n) :
    (spiderUpIso [(Strand.up ⟨k, hk, hkn⟩).dual, Strand.up ⟨k, hk, hkn⟩]).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.ev (Strand.up ⟨k, hk, hkn⟩))))) ≫
      (spiderUpIso []).hom =
        Spider.strandObj K q n (n - k) ◁ (ρ_ (Spider.strandObj K q n k)).hom ≫
          Spider.merge K q n (n - k) k n ≫ (Spider.strandTopIso K q n).hom := by
  rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
  refine Eq.trans ?_ (congrArg (fun x ↦ _ ◁ (ρ_ _).hom ≫ x) (strandToUpIso_conj_ev_up k hk hkn))
  refine Eq.trans ?_ (tensorHom_conj_ev _ _ _)
  exact congrArg (fun x ↦ _ ≫ x) ((Category.comp_id _).trans
    ((spider_eval_singleton (Strand.up ⟨k, hk, hkn⟩)).trans
      (whiskerLeft_rightUnitor_hom_comp (Strand.down ⟨k, hk, hkn⟩) _ _).symm))

/-- The cap generator on $k^-$ in upward normal form (`arXiv:1210.6437v4`, §5.3). -/
theorem spiderUpIso_conj_ev_down (k : ℕ) (hk : 0 < k)
    (hkn : k < n) :
    (spiderUpIso [(Strand.down ⟨k, hk, hkn⟩).dual, Strand.down ⟨k, hk, hkn⟩]).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.ev (Strand.down ⟨k, hk, hkn⟩))))) ≫
      (spiderUpIso []).hom =
        Spider.strandObj K q n k ◁ (ρ_ (Spider.strandObj K q n (n - k))).hom ≫
          (((-1 : K) ^ (k * (n - k))) •
            (Spider.merge K q n k (n - k) n ≫ (Spider.strandTopIso K q n).hom)) := by
  rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
  refine Eq.trans ?_ (congrArg (fun x ↦ _ ◁ (ρ_ _).hom ≫ x)
    (strandToUpIso_conj_ev_down k hk hkn))
  refine Eq.trans ?_ (tensorHom_conj_ev _ _ _)
  exact congrArg (fun x ↦ _ ≫ x) ((Category.comp_id _).trans
    ((spider_eval_singleton (Strand.down ⟨k, hk, hkn⟩)).trans
      (whiskerLeft_rightUnitor_hom_comp (Strand.up ⟨k, hk, hkn⟩) _ _).symm))

/-- The cup generator on $k^+$ in upward normal form (`arXiv:1210.6437v4`, §5.3). -/
theorem spiderUpIso_conj_coev_up (k : ℕ) (hk : 0 < k)
    (hkn : k < n) :
    (spiderUpIso []).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.coev (Strand.up ⟨k, hk, hkn⟩))))) ≫
      (spiderUpIso [Strand.up ⟨k, hk, hkn⟩, (Strand.up ⟨k, hk, hkn⟩).dual]).hom =
        (((-1 : K) ^ (k * (n - k))) •
            ((Spider.strandTopIso K q n).inv ≫ Spider.split K q n n k (n - k))) ≫
          Spider.strandObj K q n k ◁ (ρ_ (Spider.strandObj K q n (n - k))).inv := by
  rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
  refine Eq.trans ?_ (congrArg (fun x ↦ x ≫ _ ◁ (ρ_ _).inv)
    (strandToUpIso_conj_coev_up k hk hkn))
  refine Eq.trans ?_ ((tensorHom_conj_coev _ _ _).trans (Category.assoc _ _ _).symm)
  exact (Category.id_comp _).trans (congrArg (fun x ↦ x ≫ _)
    ((spider_coeval_singleton (Strand.up ⟨k, hk, hkn⟩)).trans
      (comp_whiskerLeft_rightUnitor_inv (Strand.up ⟨k, hk, hkn⟩) _ _).symm))

/-- The cup generator on $k^-$ in upward normal form (`arXiv:1210.6437v4`, §5.3). -/
theorem spiderUpIso_conj_coev_down (k : ℕ) (hk : 0 < k)
    (hkn : k < n) :
    (spiderUpIso []).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.coev (Strand.down ⟨k, hk, hkn⟩))))) ≫
      (spiderUpIso [Strand.down ⟨k, hk, hkn⟩, (Strand.down ⟨k, hk, hkn⟩).dual]).hom =
        ((Spider.strandTopIso K q n).inv ≫ Spider.split K q n n (n - k) k) ≫
          Spider.strandObj K q n (n - k) ◁ (ρ_ (Spider.strandObj K q n k)).inv := by
  rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
  refine Eq.trans ?_ (congrArg (fun x ↦ x ≫ _ ◁ (ρ_ _).inv)
    (strandToUpIso_conj_coev_down k hk hkn))
  refine Eq.trans ?_ ((tensorHom_conj_coev _ _ _).trans (Category.assoc _ _ _).symm)
  exact (Category.id_comp _).trans (congrArg (fun x ↦ x ≫ _)
    ((spider_coeval_singleton (Strand.down ⟨k, hk, hkn⟩)).trans
      (comp_whiskerLeft_rightUnitor_inv (Strand.down ⟨k, hk, hkn⟩) _ _).symm))

end CapsCups

end Papers.arxiv_1210_6437
