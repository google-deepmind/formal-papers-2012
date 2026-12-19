/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.SpiderSerre
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Mirror images and arrow reversals of the Serre relation in $\mathcal{S}p(\mathrm{SL}_n)$

The divided-power Serre relation $E_0 E_1 E_0 = E_0^{(2)} E_1 + E_1 E_0^{(2)}$ on three upward
strands (`Spider.rungE_serre_010`, `arXiv:1210.6437v4`, Lemma 2.2.1, Eq. (2.13)) has three
companions, obtained by reversing all arrows, by reflecting in a vertical line, or both:
`Spider.rungF_serre_010`, `Spider.rungF_serre_101` and `Spider.rungE_serre_101`.

They are deduced from the abstract relation `UpwardLadderData.serre_E010`: reversing the arrows of
an `UpwardLadderData` gives an `UpwardLadderData` in the opposite category, in which the rungs
$E$ and $F$ are exchanged, and reflecting it gives one in the monoidal opposite.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Opposite MonoidalOpposite TauCeti

namespace Papers.arxiv_1210_6437

universe u

section OpMop

variable {K : Type u} [Field K]
variable {C : Type*} [Category* C] [Preadditive C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]

private local instance opMonoidalPreadditive : MonoidalPreadditive Cᵒᵖ where
  whiskerLeft_zero := by
    intro _ _ _; exact Quiver.Hom.unop_inj (by simp)
  zero_whiskerRight := by
    intro _ _ _; exact Quiver.Hom.unop_inj (by simp)
  whiskerLeft_add := by
    intro _ _ _ f g; exact Quiver.Hom.unop_inj (by simp)
  add_whiskerRight := by
    intro _ _ _ f g; exact Quiver.Hom.unop_inj (by simp)

private local instance opMonoidalLinear : MonoidalLinear K Cᵒᵖ where
  whiskerLeft_smul := by
    intro _ _ _ c f; exact Quiver.Hom.unop_inj (by simp)
  smul_whiskerRight := by
    intro c _ _ f _; exact Quiver.Hom.unop_inj (by simp)

private local instance mopPreadditive : Preadditive Cᴹᵒᵖ where
  homGroup X Y :=
    { add := fun f g ↦ (f.unmop + g.unmop).mop
      zero := (0 : unmop X ⟶ unmop Y).mop
      neg := fun f ↦ (-f.unmop).mop
      sub := fun f g ↦ (f.unmop - g.unmop).mop
      nsmul := fun n f ↦ (n • f.unmop).mop
      zsmul := fun n f ↦ (n • f.unmop).mop
      add_assoc := fun f g h ↦ Quiver.Hom.unmop_inj (add_assoc f.unmop g.unmop h.unmop)
      zero_add := fun f ↦ Quiver.Hom.unmop_inj (zero_add f.unmop)
      add_zero := fun f ↦ Quiver.Hom.unmop_inj (add_zero f.unmop)
      neg_add_cancel := fun f ↦ Quiver.Hom.unmop_inj (neg_add_cancel f.unmop)
      add_comm := fun f g ↦ Quiver.Hom.unmop_inj (add_comm f.unmop g.unmop)
      sub_eq_add_neg := fun f g ↦ Quiver.Hom.unmop_inj (sub_eq_add_neg f.unmop g.unmop)
      nsmul_zero := fun f ↦ Quiver.Hom.unmop_inj (zero_nsmul f.unmop)
      nsmul_succ := fun n f ↦ Quiver.Hom.unmop_inj (succ_nsmul f.unmop n)
      zsmul_zero' := fun f ↦ Quiver.Hom.unmop_inj (zero_zsmul f.unmop)
      zsmul_succ' := fun n f ↦ Quiver.Hom.unmop_inj (by
        -- Unfold `zsmul` and `+` on `Cᴹᵒᵖ` morphisms via `unmop`.
        change (((n.succ : ℕ) : ℤ) • f.unmop) = ((n : ℤ) • f.unmop) + f.unmop
        rw [Nat.cast_succ, add_zsmul, one_zsmul])
      zsmul_neg' := fun n f ↦ Quiver.Hom.unmop_inj (by
        -- Unfold `zsmul` and `-` on `Cᴹᵒᵖ` morphisms via `unmop`.
        change Int.negSucc n • f.unmop = -(((n.succ : ℕ) : ℤ) • f.unmop)
        rw [negSucc_zsmul, natCast_zsmul]) }
  add_comp _ _ _ f g h := Quiver.Hom.unmop_inj (Preadditive.add_comp _ _ _ f.unmop g.unmop h.unmop)
  comp_add _ _ _ f g h := Quiver.Hom.unmop_inj (Preadditive.comp_add _ _ _ f.unmop g.unmop h.unmop)

private local instance mopLinear : Linear K Cᴹᵒᵖ where
  homModule _ _ :=
    { smul := fun c f ↦ (c • f.unmop).mop
      one_smul := fun f ↦ Quiver.Hom.unmop_inj (one_smul K f.unmop)
      mul_smul := fun a b f ↦ Quiver.Hom.unmop_inj (mul_smul a b f.unmop)
      smul_zero := fun a ↦ Quiver.Hom.unmop_inj (smul_zero a)
      smul_add := fun a f g ↦ Quiver.Hom.unmop_inj (smul_add a f.unmop g.unmop)
      add_smul := fun a b f ↦ Quiver.Hom.unmop_inj (add_smul a b f.unmop)
      zero_smul := fun f ↦ Quiver.Hom.unmop_inj (zero_smul K f.unmop) }
  smul_comp _ _ _ c f g := Quiver.Hom.unmop_inj (Linear.smul_comp _ _ _ c f.unmop g.unmop)
  comp_smul _ _ _ f c g := Quiver.Hom.unmop_inj (Linear.comp_smul _ _ _ f.unmop c g.unmop)

-- `0`, `+` and `•` on `Cᴹᵒᵖ` morphisms are defined through `unmop` by the local instances
-- above, which have no simp lemmas: each `change` unfolds them to the corresponding
-- operations in `C`, where `simp` applies.
private local instance mopMonoidalPreadditive : MonoidalPreadditive Cᴹᵒᵖ where
  whiskerLeft_zero := by
    intro _ _ _; exact Quiver.Hom.unmop_inj (by change (0 : _ ⟶ _) ▷ _ = 0; simp)
  zero_whiskerRight := by
    intro _ _ _; exact Quiver.Hom.unmop_inj (by change _ ◁ (0 : _ ⟶ _) = 0; simp)
  whiskerLeft_add := by
    intro _ _ _ f g
    exact Quiver.Hom.unmop_inj (by change (f.unmop + g.unmop) ▷ _ = f.unmop ▷ _ + g.unmop ▷ _; simp)
  add_whiskerRight := by
    intro _ _ _ f g
    exact Quiver.Hom.unmop_inj (by change _ ◁ (f.unmop + g.unmop) = _ ◁ f.unmop + _ ◁ g.unmop; simp)

-- `0`, `+` and `•` on `Cᴹᵒᵖ` morphisms are defined through `unmop` by the local instances
-- above, which have no simp lemmas: each `change` unfolds them to the corresponding
-- operations in `C`, where `simp` applies.
private local instance mopMonoidalLinear : MonoidalLinear K Cᴹᵒᵖ where
  whiskerLeft_smul := by
    intro _ _ _ c f
    exact Quiver.Hom.unmop_inj (by change (c • f.unmop) ▷ _ = c • (f.unmop ▷ _); simp)
  smul_whiskerRight := by
    intro c _ _ f _
    exact Quiver.Hom.unmop_inj (by change _ ◁ (c • f.unmop) = c • (_ ◁ f.unmop); simp)

omit [Field K] [Linear K C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] in
private theorem unmop_add {X Y : Cᴹᵒᵖ} (f g : X ⟶ Y) : (f + g).unmop = f.unmop + g.unmop := rfl

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] in
private theorem unmop_smul {X Y : Cᴹᵒᵖ} (c : K) (f : X ⟶ Y) : (c • f).unmop = c • f.unmop := rfl

omit [Field K] [Linear K C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] in
private theorem unmop_sum {ι : Type*} {X Y : Cᴹᵒᵖ} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).unmop = ∑ i ∈ s, (f i).unmop :=
  map_sum (AddMonoidHom.mk' (Quiver.Hom.unmop (X := X) (Y := Y)) unmop_add) f s

namespace LadderVertexData

omit [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]

/-- Arrow reversal of vertex data: merges and splits are exchanged. -/
private abbrev op (V : LadderVertexData C) : LadderVertexData Cᵒᵖ where
  obj k := Opposite.op (V.obj k)
  merge k l m := (V.split m k l).op
  split m k l := (V.merge k l m).op

/-- Mirror image of vertex data: the two inputs of a merge, and the two outputs of a split, are
exchanged. -/
private abbrev mop (V : LadderVertexData C) : LadderVertexData Cᴹᵒᵖ where
  obj k := MonoidalOpposite.mop (V.obj k)
  merge k l m := (V.merge l k m).mop
  split m k l := (V.split m l k).mop

variable (V : LadderVertexData C)

private theorem op_rungE (s k l k' l' : ℕ) :
    V.op.rungE s k l k' l' = (V.rungF s k' l' k l).op :=
  Quiver.Hom.unop_inj (by simp [rungE, rungF, op])

private theorem op_rungF (r k l k' l' : ℕ) :
    V.op.rungF r k l k' l' = (V.rungE r k' l' k l).op :=
  Quiver.Hom.unop_inj (by simp [rungE, rungF, op])

private theorem mop_rungE (s k l k' l' : ℕ) :
    V.mop.rungE s k l k' l' = (V.rungF s l k l' k').mop :=
  rfl

private theorem mop_rungF (r k l k' l' : ℕ) :
    V.mop.rungF r k l k' l' = (V.rungE r l k l' k').mop :=
  rfl

end LadderVertexData

namespace UpwardLadderData

variable {q : K} {n : ℕ} (D : UpwardLadderData K q n C)

/-- Arrow reversal of an `UpwardLadderData`, in the opposite category. -/
private abbrev op : UpwardLadderData K q n Cᵒᵖ where
  toLadderVertexData := D.toLadderVertexData.op
  zeroIso := D.zeroIso.op.symm
  merge_eq_zero h := congrArg Quiver.Hom.op (D.split_eq_zero h)
  split_eq_zero h := congrArg Quiver.Hom.op (D.merge_eq_zero h)
  merge_zero_left hl := congrArg Quiver.Hom.op (D.split_zero_left hl)
  split_zero_left hl := congrArg Quiver.Hom.op (D.merge_zero_left hl)
  merge_zero_right hk := congrArg Quiver.Hom.op (D.split_zero_right hk)
  split_zero_right hk := congrArg Quiver.Hom.op (D.merge_zero_right hk)
  merge_assoc ha hb hc hcn := Quiver.Hom.unop_inj (by
    simpa [LadderVertexData.op] using D.split_coassoc ha hb hc hcn)
  split_coassoc ha hb hc hcn := Quiver.Hom.unop_inj (by
    simpa [LadderVertexData.op] using D.merge_assoc ha hb hc hcn)
  rungE_comp_rungF {r s k l k₁ l₁ k₂ l₂} hk hl hk₂ hl₂ hkn hln hk₂n := Quiver.Hom.unop_inj (by
    simp only [LadderVertexData.op_rungE, LadderVertexData.op_rungF, unop_comp,
      Quiver.Hom.unop_op, unop_sum, Linear.unop_smul]
    rw [D.rungE_comp_rungF hk₂ hl₂ hk hl hk₂n hln hkn, Nat.min_comm]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    rw [show (k₂ : ℤ) - l₂ + s - r = (k : ℤ) - l + r - s by omega,
      show k₂ + (s - t) = k + (r - t) by omega, show l₂ - (s - t) = l - (r - t) by omega])
  rungF_comp_rungE {r s k l k₁ l₁ k₂ l₂} hk hl hk₂ hl₂ hk₁n hln hl₂n := Quiver.Hom.unop_inj (by
    simp only [LadderVertexData.op_rungE, LadderVertexData.op_rungF, unop_comp,
      Quiver.Hom.unop_op, unop_sum, Linear.unop_smul]
    rw [D.rungF_comp_rungE hk₂ hl₂ hk hl hk₁n hl₂n hln, Nat.min_comm]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    rw [show (l₂ : ℤ) - k₂ + r - s = (l : ℤ) - k + s - r by omega,
      show k₂ - (r - t) = k - (s - t) by omega, show l₂ + (r - t) = l + (s - t) by omega])

/-- Mirror image of an `UpwardLadderData`, in the monoidal opposite category. -/
private abbrev mop : UpwardLadderData K q n Cᴹᵒᵖ where
  toLadderVertexData := D.toLadderVertexData.mop
  zeroIso := (mopFunctor C).mapIso D.zeroIso
  merge_eq_zero h := congrArg Quiver.Hom.mop (D.merge_eq_zero (by omega))
  split_eq_zero h := congrArg Quiver.Hom.mop (D.split_eq_zero (by omega))
  merge_zero_left hl := congrArg Quiver.Hom.mop (D.merge_zero_right hl)
  split_zero_left hl := congrArg Quiver.Hom.mop (D.split_zero_right hl)
  merge_zero_right hk := congrArg Quiver.Hom.mop (D.merge_zero_left hk)
  split_zero_right hk := congrArg Quiver.Hom.mop (D.split_zero_left hk)
  merge_assoc {k l m a b c} ha hb hc hcn := Quiver.Hom.unmop_inj (by
    simpa using (Iso.eq_inv_comp _).mpr (D.merge_assoc (k := m) (l := l) (m := k)
      (a := b) (b := a) (by omega) (by omega) (by omega) hcn).symm)
  split_coassoc {k l m a b c} ha hb hc hcn := Quiver.Hom.unmop_inj (by
    have h := D.split_coassoc (k := m) (l := l) (m := k) (a := b) (b := a) (by omega) (by omega)
      (by omega) hcn
    simp [reassoc_of% h])
  rungE_comp_rungF {r s k l k₁ l₁ k₂ l₂} hk hl hk₂ hl₂ hkn hln hk₂n := Quiver.Hom.unmop_inj (by
    simp only [LadderVertexData.mop_rungE, LadderVertexData.mop_rungF, unmop_comp,
      Quiver.Hom.unmop_mop, unmop_sum, unmop_smul]
    rw [D.rungF_comp_rungE hl hk hl₂ hk₂ hln hkn hk₂n, Nat.min_comm])
  rungF_comp_rungE {r s k l k₁ l₁ k₂ l₂} hk hl hk₂ hl₂ hk₁n hln hl₂n := Quiver.Hom.unmop_inj (by
    simp only [LadderVertexData.mop_rungE, LadderVertexData.mop_rungF, unmop_comp,
      Quiver.Hom.unmop_mop, unmop_sum, unmop_smul]
    rw [D.rungE_comp_rungF hl hk hl₂ hk₂ hln hk₁n hl₂n, Nat.min_comm])

end UpwardLadderData

/-! ### The four Serre relations on three strands -/

section Serre

variable {q : K} {n : ℕ}

namespace UpwardLadderData

variable (D : UpwardLadderData K q n C)

/-- Arrow reversal of `UpwardLadderData.serre_E010`: $F_0 F_1 F_0 = F_1 F_0^{(2)} + F_0^{(2)} F_1$
on three strands, where $F_0$ acts on the first two strands and $F_1$ on the last two. -/
theorem serre_F010 {a b c a₁ a' b' b₀ b₂ c' : ℕ}
    (ha₁ : a₁ + 1 = a') (hb : b = b' + 1) (hb₂ : b₂ = b' + 2) (hb₀ : b₀ = b' - 1) :
    D.rungF 1 a b a₁ b' ▷ D.obj c ≫ (α_ _ _ _).hom ≫ D.obj a₁ ◁ D.rungF 1 b' c b c' ≫
        (α_ _ _ _).inv ≫ D.rungF 1 a₁ b a' b' ▷ D.obj c' =
      (α_ _ _ _).hom ≫ D.obj a ◁ D.rungF 1 b c b₂ c' ≫ (α_ _ _ _).inv ≫
          D.rungF 2 a b₂ a' b' ▷ D.obj c' +
        D.rungF 2 a b a' b₀ ▷ D.obj c ≫ (α_ _ _ _).hom ≫ D.obj a' ◁ D.rungF 1 b₀ c b' c' ≫
          (α_ _ _ _).inv := by
  have h := congrArg Quiver.Hom.unop
    (D.op.serre_E010 ha₁ hb hb₂ hb₀ (c := c') (a' := a) (c' := c))
  simp only [LadderVertexData.op_rungE, unop_comp, unop_add, unop_whiskerRight,
    unop_whiskerLeft, unop_hom_associator, unop_inv_associator, Quiver.Hom.unop_op,
    Opposite.unop_op, Category.assoc] at h
  exact h

/-- Mirror image of `UpwardLadderData.serre_E010`: $F_1 F_0 F_1 = F_1^{(2)} F_0 + F_0 F_1^{(2)}$
on three strands, where $F_0$ acts on the first two strands and $F_1$ on the last two. -/
theorem serre_F101 {a b c a' b' b₀ b₂ c₁ c' : ℕ}
    (hc₁ : c₁ + 1 = c) (hb' : b' = b + 1) (hb₂ : b₂ = b + 2) (hb₀ : b₀ = b - 1) :
    (α_ _ _ _).hom ≫ D.obj a ◁ D.rungF 1 b c b' c₁ ≫ (α_ _ _ _).inv ≫
        D.rungF 1 a b' a' b ▷ D.obj c₁ ≫ (α_ _ _ _).hom ≫ D.obj a' ◁ D.rungF 1 b c₁ b' c' ≫
        (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ D.obj a ◁ D.rungF 2 b c b₂ c' ≫ (α_ _ _ _).inv ≫
          D.rungF 1 a b₂ a' b' ▷ D.obj c' +
        D.rungF 1 a b a' b₀ ▷ D.obj c ≫ (α_ _ _ _).hom ≫ D.obj a' ◁ D.rungF 2 b₀ c b' c' ≫
          (α_ _ _ _).inv := by
  have h := congrArg Quiver.Hom.unmop
    (D.mop.serre_E010 hc₁ hb' hb₂ hb₀ (c := a) (a' := c') (c' := a'))
  simp only [LadderVertexData.mop_rungE, unmop_comp, unmop_add, unmop_whiskerRight,
    unmop_whiskerLeft, unmop_hom_associator, unmop_inv_associator, Quiver.Hom.unmop_mop,
    MonoidalOpposite.unmop_mop] at h
  rw [← cancel_epi (α_ _ _ _).inv, ← cancel_mono (α_ _ _ _).hom]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    Preadditive.comp_add, Preadditive.add_comp] using h

/-- Mirror image and arrow reversal of `UpwardLadderData.serre_E010`:
$E_1 E_0 E_1 = E_0 E_1^{(2)} + E_1^{(2)} E_0$ on three strands, where $E_0$ acts on the first two
strands and $E_1$ on the last two. -/
theorem serre_E101 {a b c a' b' b₀ b₂ c₁ c' : ℕ}
    (hc₁ : c₁ + 1 = c') (hb : b = b' + 1) (hb₂ : b₂ = b' + 2) (hb₀ : b₀ = b' - 1) :
    (α_ _ _ _).hom ≫ D.obj a ◁ D.rungE 1 b c b' c₁ ≫ (α_ _ _ _).inv ≫
        D.rungE 1 a b' a' b ▷ D.obj c₁ ≫ (α_ _ _ _).hom ≫ D.obj a' ◁ D.rungE 1 b c₁ b' c' ≫
        (α_ _ _ _).inv =
      D.rungE 1 a b a' b₂ ▷ D.obj c ≫ (α_ _ _ _).hom ≫ D.obj a' ◁ D.rungE 2 b₂ c b' c' ≫
          (α_ _ _ _).inv +
        (α_ _ _ _).hom ≫ D.obj a ◁ D.rungE 2 b c b₀ c' ≫ (α_ _ _ _).inv ≫
          D.rungE 1 a b₀ a' b' ▷ D.obj c' := by
  have h := congrArg Quiver.Hom.unop
    (D.op.serre_F101 hc₁ hb hb₂ hb₀ (a := a') (c := c') (a' := a) (c' := c))
  simp only [LadderVertexData.op_rungF, unop_comp, unop_add, unop_whiskerRight,
    unop_whiskerLeft, unop_hom_associator, unop_inv_associator, Quiver.Hom.unop_op,
    Opposite.unop_op, Category.assoc] at h
  exact h

end UpwardLadderData

end Serre

end OpMop

section SpiderSerre

variable {K : Type u} [Field K] {q : K} {n : ℕ}

namespace Spider

/-- Arrow reversal of Eq. (2.13) of `arXiv:1210.6437v4` in divided-power form: on three upward
strands, $F_0 F_1 F_0 = F_1 F_0^{(2)} + F_0^{(2)} F_1$, where $F_0$ acts on the first two strands
and $F_1$ on the last two. -/
theorem rungF_serre_010 {a b c a₁ a' b' b₀ b₂ c' : ℕ}
    (ha₁ : a₁ + 1 = a') (hb : b = b' + 1) (hb₂ : b₂ = b' + 2) (hb₀ : b₀ = b' - 1) :
    rungF K q n 1 a b a₁ b' ▷ strandObj K q n c ≫ (α_ _ _ _).hom ≫
        strandObj K q n a₁ ◁ rungF K q n 1 b' c b c' ≫ (α_ _ _ _).inv ≫
        rungF K q n 1 a₁ b a' b' ▷ strandObj K q n c' =
      (α_ _ _ _).hom ≫ strandObj K q n a ◁ rungF K q n 1 b c b₂ c' ≫ (α_ _ _ _).inv ≫
          rungF K q n 2 a b₂ a' b' ▷ strandObj K q n c' +
        rungF K q n 2 a b a' b₀ ▷ strandObj K q n c ≫ (α_ _ _ _).hom ≫
          strandObj K q n a' ◁ rungF K q n 1 b₀ c b' c' ≫ (α_ _ _ _).inv :=
  (spiderUpwardData K q n).serre_F010 ha₁ hb hb₂ hb₀

/-- Mirror image of Eq. (2.13) of `arXiv:1210.6437v4` in divided-power form: on three upward
strands, $F_1 F_0 F_1 = F_1^{(2)} F_0 + F_0 F_1^{(2)}$, where $F_0$ acts on the first two strands
and $F_1$ on the last two. -/
theorem rungF_serre_101 {a b c a' b' b₀ b₂ c₁ c' : ℕ}
    (hc₁ : c₁ + 1 = c) (hb' : b' = b + 1) (hb₂ : b₂ = b + 2) (hb₀ : b₀ = b - 1) :
    (α_ _ _ _).hom ≫ strandObj K q n a ◁ rungF K q n 1 b c b' c₁ ≫ (α_ _ _ _).inv ≫
        rungF K q n 1 a b' a' b ▷ strandObj K q n c₁ ≫ (α_ _ _ _).hom ≫
        strandObj K q n a' ◁ rungF K q n 1 b c₁ b' c' ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ strandObj K q n a ◁ rungF K q n 2 b c b₂ c' ≫ (α_ _ _ _).inv ≫
          rungF K q n 1 a b₂ a' b' ▷ strandObj K q n c' +
        rungF K q n 1 a b a' b₀ ▷ strandObj K q n c ≫ (α_ _ _ _).hom ≫
          strandObj K q n a' ◁ rungF K q n 2 b₀ c b' c' ≫ (α_ _ _ _).inv :=
  (spiderUpwardData K q n).serre_F101 hc₁ hb' hb₂ hb₀

/-- Mirror image and arrow reversal of Eq. (2.13) of `arXiv:1210.6437v4` in divided-power form:
on three upward strands, $E_1 E_0 E_1 = E_0 E_1^{(2)} + E_1^{(2)} E_0$, where $E_0$ acts on the
first two strands and $E_1$ on the last two. -/
theorem rungE_serre_101 {a b c a' b' b₀ b₂ c₁ c' : ℕ}
    (hc₁ : c₁ + 1 = c') (hb : b = b' + 1) (hb₂ : b₂ = b' + 2) (hb₀ : b₀ = b' - 1) :
    (α_ _ _ _).hom ≫ strandObj K q n a ◁ rungE K q n 1 b c b' c₁ ≫ (α_ _ _ _).inv ≫
        rungE K q n 1 a b' a' b ▷ strandObj K q n c₁ ≫ (α_ _ _ _).hom ≫
        strandObj K q n a' ◁ rungE K q n 1 b c₁ b' c' ≫ (α_ _ _ _).inv =
      rungE K q n 1 a b a' b₂ ▷ strandObj K q n c ≫ (α_ _ _ _).hom ≫
          strandObj K q n a' ◁ rungE K q n 2 b₂ c b' c' ≫ (α_ _ _ _).inv +
        (α_ _ _ _).hom ≫ strandObj K q n a ◁ rungE K q n 2 b c b₀ c' ≫ (α_ _ _ _).inv ≫
          rungE K q n 1 a b₀ a' b' ▷ strandObj K q n c' :=
  (spiderUpwardData K q n).serre_E101 hc₁ hb hb₂ hb₀

end Spider

end SpiderSerre

end Papers.arxiv_1210_6437
