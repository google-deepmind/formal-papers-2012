/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.QuantumExteriorAssoc

/-!
# The functor $\Gamma_n$ on downward strands and tags

For $k \le n$ the functor $\Gamma_n^{\mathrm{free}}$ sends the downward strand $k^-$, the right
dual of $k^+$, to an object identified with $(\bigwedge_q^k \mathbb{C}_q^n)^*$ by
`strandDualIso`. Under this identification and `strandIso` (`arXiv:1210.6437v4`, §3.2):
- `gammaFree_map_tagUpL`: the left tag $k^+ \to l^-$ goes to the duality map `qExtTagUp`;
- `gammaFree_map_tagDownL`: the left tag $k^- \to l^+$ goes to `qExtTagDown`;
- `gammaFree_map_tagUpR`, `gammaFree_map_tagDownR`: the right tags go to $(-1)^{kl}$ times the
  same maps.

The right tags are half-turn rotations of the left tags. Their images are computed from the
fact that $\Gamma_n^{\mathrm{free}}$ is pivotal (`Functor.map_halfTurn_comp_mapRightDualIso_hom`)
and the transposition identity `pivotalIsoApp_hom_comp_qExtTagUp_mate` for the duality map. Relation
(2.3) follows (`gammaFree_map_switch_up`, `gammaFree_map_switch_down`).
-/

public noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

/-! ### Half-turn rotations and pivotal functors -/

section HalfTurn

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [RigidCategory C] [RigidCategory D] [PivotalCategory C] [PivotalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.IsPivotal]

/-- A pivotal functor commutes with the half-turn rotation `φ_X ≫ fᘁ : X ⟶ Yᘁ` of a morphism
`f : Y ⟶ Xᘁ`. -/
theorem Functor.map_halfTurn_comp_mapRightDualIso_hom {X Y : C} (f : Y ⟶ Xᘁ) :
    F.map ((pivotalIsoApp X).hom ≫ fᘁ) ≫ (F.mapRightDualIso Y).hom =
      (pivotalIsoApp (F.obj X)).hom ≫ (F.map f ≫ (F.mapRightDualIso X).hom)ᘁ := by
  rw [F.map_comp, Category.assoc, Functor.mapRightDualIso_hom_naturality,
    Functor.map_pivotalIsoApp_hom_comp_mapRightDualIso_hom_assoc, comp_rightAdjointMate]

/-- A pivotal functor commutes with the half-turn rotation `fᘁ ≫ φ_Y⁻¹ : Xᘁ ⟶ Y` of a morphism
`f : Yᘁ ⟶ X`. -/
theorem Functor.mapRightDualIso_inv_comp_map_halfTurn {X Y : C} (f : Yᘁ ⟶ X) :
    (F.mapRightDualIso X).inv ≫ F.map (fᘁ ≫ (pivotalIsoApp Y).inv) =
      ((F.mapRightDualIso Y).inv ≫ F.map f)ᘁ ≫ (pivotalIsoApp (F.obj Y)).inv := by
  have h := Functor.map_pivotalIsoApp_hom_comp_mapRightDualIso_hom F Y
  have h' : F.map (pivotalIsoApp Y).inv =
      (F.mapRightDualIso Yᘁ).hom ≫ ((F.mapRightDualIso Y).inv)ᘁ ≫
        (pivotalIsoApp (F.obj Y)).inv := by
    rw [← cancel_epi (F.map (pivotalIsoApp Y).hom), ← F.map_comp, Iso.hom_inv_id, F.map_id,
      reassoc_of% h, ← comp_rightAdjointMate_assoc, Iso.inv_hom_id, rightAdjointMate_id,
      Category.id_comp, Iso.hom_inv_id]
  rw [F.map_comp, h', ← Functor.mapRightDualIso_inv_naturality_assoc, Iso.inv_hom_id_assoc,
    comp_rightAdjointMate, Category.assoc]

end HalfTurn

section Tags

variable {K : Type u} [Field K] {q : K}

/-! ### The image of a dual object -/

/-- An identification of $\Gamma_n(X)$ with a module $M$ induces an identification of
$\Gamma_n(X^*)$ with $M^*$, through the comparison $\Gamma_n(X^*) \cong \Gamma_n(X)^*$. -/
@[expose]
def gammaDualIso (q : K) {n : ℕ} {X : FreeSpider K n}
    {M : FiniteHopfModuleCat K (UqSl K q n)} (e : ((gammaFree K q n).obj X).obj ≅ M) :
    ((gammaFree K q n).obj Xᘁ).obj ≅ (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) where
  hom := ((gammaFree K q n).mapRightDualIso X).hom.hom ≫ (e.inv)ᘁ
  inv := (e.hom)ᘁ ≫ ((gammaFree K q n).mapRightDualIso X).inv.hom
  hom_inv_id := by
    rw [Category.assoc, ← comp_rightAdjointMate_assoc, Iso.hom_inv_id, rightAdjointMate_id,
      Category.id_comp]
    exact congrArg (·.hom) ((gammaFree K q n).mapRightDualIso X).hom_inv_id
  inv_hom_id := by
    have h : ((gammaFree K q n).mapRightDualIso X).inv.hom ≫
        ((gammaFree K q n).mapRightDualIso X).hom.hom = 𝟙 _ :=
      congrArg (·.hom) ((gammaFree K q n).mapRightDualIso X).inv_hom_id
    rw [Category.assoc, reassoc_of% h, ← comp_rightAdjointMate, Iso.inv_hom_id,
      rightAdjointMate_id]

/-- The morphism underlying `gammaDualIso`. -/
theorem gammaDualIso_hom {n : ℕ} {X : FreeSpider K n}
    {M : FiniteHopfModuleCat K (UqSl K q n)} (e : ((gammaFree K q n).obj X).obj ≅ M) :
    (gammaDualIso q e).hom = ((gammaFree K q n).mapRightDualIso X).hom.hom ≫ (e.inv)ᘁ :=
  rfl

/-- The inverse of `gammaDualIso`. -/
theorem gammaDualIso_inv {n : ℕ} {X : FreeSpider K n}
    {M : FiniteHopfModuleCat K (UqSl K q n)} (e : ((gammaFree K q n).obj X).obj ≅ M) :
    (gammaDualIso q e).inv = (e.hom)ᘁ ≫ ((gammaFree K q n).mapRightDualIso X).inv.hom :=
  rfl

/-- $\Gamma_n$ on the evaluation $X^* \otimes X \to \mathbf{1}$, under the identifications
`gammaTensorIso` and `gammaDualIso`. -/
theorem gammaFree_map_evaluation_hom {n : ℕ} {X : FreeSpider K n}
    {M : FiniteHopfModuleCat K (UqSl K q n)} (e : ((gammaFree K q n).obj X).obj ≅ M) :
    ((gammaFree K q n).map (ε_ X Xᘁ)).hom =
      (gammaTensorIso q (gammaDualIso q e) e).hom ≫ ε_ M Mᘁ ≫ (ε (gammaFree K q n)).hom := by
  have h := congrArg (·.hom)
    (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := gammaFree K q n) X)
  have hηε : (η (gammaFree K q n)).hom ≫ (ε (gammaFree K q n)).hom = 𝟙 _ :=
    congrArg (·.hom) (Functor.Monoidal.η_ε (gammaFree K q n))
  have h' := congrArg
    (fun f ↦ (δ (gammaFree K q n) Xᘁ X).hom ≫ f ≫ (ε (gammaFree K q n)).hom) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    gammaFree_δ_hom_comp_μ_hom_assoc, hηε, Category.comp_id] at h'
  rw [← h', gammaTensorIso_hom, gammaDualIso_hom, Category.assoc]
  congr 1
  have hc : (e.inv)ᘁ ▷ ((gammaFree K q n).obj X).obj ≫ (e.hom)ᘁ ▷ ((gammaFree K q n).obj X).obj =
      𝟙 _ := by
    rw [← comp_whiskerRight, ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id,
      id_whiskerRight]
  rw [tensorHom_def, comp_whiskerRight, Category.assoc, Category.assoc,
    ← rightAdjointMate_comp_evaluation_assoc, reassoc_of% hc]
  rfl

/-- $\Gamma_n$ on the coevaluation $\mathbf{1} \to X \otimes X^*$, under the identifications
`gammaTensorIso` and `gammaDualIso`. -/
theorem gammaFree_map_coevaluation_hom {n : ℕ} {X : FreeSpider K n}
    {M : FiniteHopfModuleCat K (UqSl K q n)} (e : ((gammaFree K q n).obj X).obj ≅ M) :
    ((gammaFree K q n).map (η_ X Xᘁ)).hom =
      (η (gammaFree K q n)).hom ≫ η_ M Mᘁ ≫ (gammaTensorIso q e (gammaDualIso q e)).inv := by
  have h := congrArg (·.hom)
    (Functor.coevaluation_whiskerLeft_mapRightDualIso_inv (F := gammaFree K q n) X)
  have hηε : (η (gammaFree K q n)).hom ≫ (ε (gammaFree K q n)).hom = 𝟙 _ :=
    congrArg (·.hom) (Functor.Monoidal.η_ε (gammaFree K q n))
  have h' := congrArg
    (fun f ↦ (η (gammaFree K q n)).hom ≫ f ≫ (μ (gammaFree K q n) X Xᘁ).hom) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    gammaFree_δ_hom_comp_μ_hom, reassoc_of% hηε, Category.comp_id] at h'
  rw [← h', gammaTensorIso_inv, gammaDualIso_inv]
  congr 1
  simp only [← Category.assoc]
  congr 1
  rw [tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc,
    coevaluation_comp_rightAdjointMate_assoc, ← whisker_exchange_assoc,
    ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  rfl

/-- The identification of $\Gamma_n(k^-)$ with $(\bigwedge_q^k \mathbb{C}_q^n)^*$ for
$k \le n$. -/
@[expose]
def strandDualIso (q : K) (n k : ℕ) (hk : k ≤ n) :
    ((gammaFree K q n).obj (FreeSpider.strandObj K n k)ᘁ).obj ≅
      (fundObj K q n k)ᘁ :=
  gammaDualIso q (strandIso q n k hk)

/-- `strandDualIso` is the identification `gammaDualIso` induced by `strandIso`. -/
theorem gammaDualIso_strandIso (n k : ℕ) (hk : k ≤ n) :
    gammaDualIso q (strandIso q n k hk) = strandDualIso q n k hk :=
  rfl

/-- The comparison $\Gamma_n(k^-) \cong \Gamma_n(k^+)^*$ in terms of `strandDualIso` and
`strandIso`. -/
theorem gammaFree_mapRightDualIso_strandObj_hom {n k : ℕ} (hk : k ≤ n) :
    ((gammaFree K q n).mapRightDualIso (FreeSpider.strandObj K n k)).hom.hom =
      (strandDualIso q n k hk).hom ≫ ((strandIso q n k hk).hom)ᘁ := by
  rw [strandDualIso, gammaDualIso, Category.assoc, ← comp_rightAdjointMate, Iso.hom_inv_id,
    rightAdjointMate_id]
  exact (Category.comp_id _).symm

/-- The inverse comparison $\Gamma_n(k^+)^* \cong \Gamma_n(k^-)$ in terms of `strandDualIso` and
`strandIso`. -/
theorem gammaFree_mapRightDualIso_strandObj_inv {n k : ℕ} (hk : k ≤ n) :
    ((gammaFree K q n).mapRightDualIso (FreeSpider.strandObj K n k)).inv.hom =
      ((strandIso q n k hk).inv)ᘁ ≫ (strandDualIso q n k hk).inv := by
  rw [strandDualIso, gammaDualIso, ← comp_rightAdjointMate_assoc, Iso.hom_inv_id,
    rightAdjointMate_id]
  exact (Category.id_comp _).symm

/-- The identification `gammaDualIso` is compatible with the image of an isomorphism: the dual
of $\Gamma_n(X) \cong \Gamma_n(Y) \cong M$ is $\Gamma_n(X^*) \cong \Gamma_n(Y^*) \cong M^*$. -/
theorem gammaDualIso_gammaMapIso_trans {n : ℕ} {X Y : FreeSpider K n}
    (e : X ≅ Y) {M : FiniteHopfModuleCat K (UqSl K q n)}
    (eY : ((gammaFree K q n).obj Y).obj ≅ M) :
    gammaDualIso q (gammaMapIso q e ≪≫ eY) =
      gammaMapIso q e.symm.rightAdjointMate ≪≫ gammaDualIso q eY := by
  ext1
  have h := congrArg (·.hom) (Functor.mapRightDualIso_hom_naturality (F := gammaFree K q n) e.inv)
  simp only [ObjectProperty.FullSubcategory.comp_hom, repSLn_rightAdjointMate_hom] at h
  simp only [gammaDualIso_hom, Iso.trans_hom, Iso.trans_inv, gammaMapIso_hom, gammaMapIso_inv,
    Iso.rightAdjointMate_hom, Iso.symm_hom, comp_rightAdjointMate]
  rw [reassoc_of% h]

/-- The dual of the identification of $\Gamma_n$ of a generating object $k^+$ is the
identification of $\Gamma_n$ of the generating object $k^-$. -/
theorem gammaDualIso_gammaUpIso {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    gammaDualIso q (gammaUpIso (K := K) q n k hk hkn) = gammaDownIso q n k hk hkn := by
  ext1
  have h := congrArg (·.hom) (gammaFree_mapRightDualIso_up (K := K) (q := q) hk hkn)
  simp only [ObjectProperty.FullSubcategory.comp_hom, repSLn_rightAdjointMate_hom] at h
  rw [gammaDualIso_hom, h]
  -- The right unitors of `RepSLn` are those of the underlying modules.
  change ((ρ_ (fundObj K q n k)ᘁ).hom ≫ ((ρ_ (fundObj K q n k)).hom)ᘁ) ≫
    ((ρ_ (fundObj K q n k)).inv)ᘁ = (ρ_ (fundObj K q n k)ᘁ).hom
  rw [Category.assoc, ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id,
    Category.comp_id]

/-- For $0 < k < n$, `strandDualIso` is the identification of the downward generating
object. -/
theorem strandDualIso_of_pos_of_lt {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    strandDualIso q n k hkn.le =
      gammaMapIso q (FreeSpider.strandObjDualIsoDown K n k hk hkn) ≪≫
        gammaDownIso q n k hk hkn := by
  rw [strandDualIso, strandIso_of_pos_of_lt hk hkn, gammaDualIso_gammaMapIso_trans,
    gammaDualIso_gammaUpIso]
  rfl

/-- $\Gamma_n$ on the identification of the strand $k^-$ with the generating object, for
$0 < k < n$. -/
theorem gammaFree_map_strandObjDualIsoDown_hom {n k : ℕ} (hk : 0 < k)
    (hkn : k < n) :
    ((gammaFree K q n).map (FreeSpider.strandObjDualIsoDown K n k hk hkn).hom).hom =
      (strandDualIso q n k hkn.le).hom ≫ (gammaDownIso q n k hk hkn).inv := by
  simp [strandDualIso_of_pos_of_lt hk hkn]

/-- $\Gamma_n$ on the inverse identification of the strand $k^-$ with the generating object,
for $0 < k < n$. -/
theorem gammaFree_map_strandObjDualIsoDown_inv {n k : ℕ} (hk : 0 < k)
    (hkn : k < n) :
    ((gammaFree K q n).map (FreeSpider.strandObjDualIsoDown K n k hk hkn).inv).hom =
      (gammaDownIso q n k hk hkn).hom ≫ (strandDualIso q n k hkn.le).inv := by
  simp [strandDualIso_of_pos_of_lt hk hkn]

/-! ### The left tags -/

/-- $\Gamma_n$ sends the left tag $k^+ \to l^-$ to the duality map $D$ of the quantum exterior
algebra (`arXiv:1210.6437v4`, §3.2). -/
theorem gammaFree_map_tagUpL {n k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkn : k ≤ n) (hln : l ≤ n) :
    ((gammaFree K q n).map (FreeSpider.tagUpL K n k l)).hom =
      (strandIso q n k hkn).hom ≫ qExtTagUp q n k l ≫ (strandDualIso q n l hln).inv := by
  by_cases h : k + l = n
  · rw [FreeSpider.tagUpL_eq_gen hk hl h]
    simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom]
    rw [gammaFree_map_strandObjIsoUp_hom hk (by omega), gammaFree_map_tagUpLGen hk hl h,
      gammaFree_map_strandObjDualIsoDown_inv hl (by omega)]
    simp
  · have h0 : FreeSpider.tagUpL K n k l = 0 := by simp [FreeSpider.tagUpL, h]
    rw [h0, Functor.map_zero, qExtTagUp_eq_zero h, Limits.zero_comp, Limits.comp_zero]
    rfl

/-- $\Gamma_n$ sends the left tag $k^- \to l^+$ to the signed inverse $(-1)^{kl} D^{-1}$ of the
duality map of the quantum exterior algebra (`arXiv:1210.6437v4`, §3.2). -/
theorem gammaFree_map_tagDownL {n k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkn : k ≤ n) (hln : l ≤ n) :
    ((gammaFree K q n).map (FreeSpider.tagDownL K n k l)).hom =
      (strandDualIso q n k hkn).hom ≫ qExtTagDown q n k l ≫ (strandIso q n l hln).inv := by
  by_cases h : k + l = n
  · rw [FreeSpider.tagDownL_eq_gen hk hl h]
    simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom]
    rw [gammaFree_map_strandObjDualIsoDown_hom hk (by omega),
      gammaFree_map_tagDownLGen hk hl h, gammaFree_map_strandObjIsoUp_inv hl (by omega)]
    simp
  · have h0 : FreeSpider.tagDownL K n k l = 0 := by simp [FreeSpider.tagDownL, h]
    rw [h0, Functor.map_zero, qExtTagDown_eq_zero h, Limits.zero_comp, Limits.comp_zero]
    rfl

/-! ### Transposition of the duality maps -/

private theorem neg_one_pow_mul_self (m : ℕ) : ((-1 : K) ^ m) * (-1) ^ m = 1 := by
  rw [← mul_pow]
  simp

/-- The duality map followed by the signed inverse duality map is $(-1)^{kl}$. -/
theorem qExtTagUp_comp_qExtTagDown (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (h : k + l = n) :
    qExtTagUp q n k l ≫ qExtTagDown q n l k = ((-1 : K) ^ (k * l)) • 𝟙 _ := by
  rw [qExtTagUp_eq hq h, qExtTagDown_eq hq ((Nat.add_comm l k).trans h), Linear.comp_smul,
    Iso.hom_inv_id, Nat.mul_comm]

/-- The signed inverse duality map followed by the duality map is $(-1)^{kl}$. -/
theorem qExtTagDown_comp_qExtTagUp (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (h : k + l = n) :
    qExtTagDown q n k l ≫ qExtTagUp q n l k = ((-1 : K) ^ (k * l)) • 𝟙 _ := by
  rw [qExtTagDown_eq hq h, qExtTagUp_eq hq ((Nat.add_comm l k).trans h), Linear.smul_comp,
    Iso.inv_hom_id]

/-- The signed inverse duality map $(\bigwedge_q^k)^* \to \bigwedge_q^l$ is, up to the sign
$(-1)^{kl}$, the transpose of $(\bigwedge_q^l)^* \to \bigwedge_q^k$ under the pivotal structure
$K_{2\rho}$. -/
@[reassoc]
theorem qExtTagDown_mate_comp_pivotalIsoApp_inv (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) :
    (qExtTagDown q n l k)ᘁ ≫ (pivotalIsoApp (fundObj K q n l)).inv =
      ((-1 : K) ^ (k * l)) • qExtTagDown q n k l := by
  by_cases h : k + l = n
  · have hU := pivotalIsoApp_hom_comp_qExtTagUp_mate hq n l k
    have h1 := qExtTagUp_comp_qExtTagDown hq (show k + l = n from h)
    have h2 := qExtTagDown_comp_qExtTagUp hq (show k + l = n from h)
    have h3 := qExtTagUp_comp_qExtTagDown hq (show l + k = n by omega)
    have hs := neg_one_pow_mul_self (K := K) (k * l)
    -- Both sides agree after composing with the isomorphism `qExtTagUp q n l k`.
    have key : ((qExtTagDown q n l k)ᘁ ≫ (pivotalIsoApp (fundObj K q n l)).inv) ≫
        qExtTagUp q n l k = (((-1 : K) ^ (k * l)) • qExtTagDown q n k l) ≫
          qExtTagUp q n l k := by
      have hU' : (pivotalIsoApp (fundObj K q n l)).inv ≫ qExtTagUp q n l k =
          ((-1 : K) ^ (k * l)) • (qExtTagUp q n k l)ᘁ := by
        rw [Iso.inv_comp_eq, Linear.comp_smul, hU, smul_smul, Nat.mul_comm l k, hs, one_smul]
      rw [Category.assoc, hU', Linear.comp_smul, ← comp_rightAdjointMate, h1,
        rightAdjointMate_smul, rightAdjointMate_id, smul_smul, hs, one_smul, Linear.smul_comp,
        h2, smul_smul, hs, one_smul]
      rfl
    have key' := congrArg (· ≫ qExtTagDown q n k l) key
    simp only [Category.assoc, h3, Linear.comp_smul, Category.comp_id, Nat.mul_comm l k] at key'
    have key'' := congrArg (((-1 : K) ^ (k * l)) • ·) key'
    simpa only [smul_smul, hs, one_smul] using key''
  · rw [qExtTagDown_eq_zero h, qExtTagDown_eq_zero (show l + k ≠ n by omega),
      rightAdjointMate_zero, Limits.zero_comp, smul_zero]

/-! ### The right tags and Relation (2.3) -/

/-- $\Gamma_n$ sends the right tag $k^+ \to l^-$ to $(-1)^{kl}$ times the duality map $D$ of the
quantum exterior algebra. -/
theorem gammaFree_map_tagUpR (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkn : k ≤ n) (hln : l ≤ n) :
    ((gammaFree K q n).map (FreeSpider.tagUpR K n k l)).hom =
      (strandIso q n k hkn).hom ≫ (((-1 : K) ^ (k * l)) • qExtTagUp q n k l) ≫
        (strandDualIso q n l hln).inv := by
  have h := congrArg (·.hom) (Functor.map_halfTurn_comp_mapRightDualIso_hom (gammaFree K q n)
    (FreeSpider.tagUpL K n l k))
  simp only [ObjectProperty.FullSubcategory.comp_hom, repSLn_rightAdjointMate_hom,
    repSLn_pivotalIsoApp_hom, gammaFree_mapRightDualIso_strandObj_hom hln,
    gammaFree_mapRightDualIso_strandObj_hom hkn, gammaFree_map_tagUpL hl hk hln hkn,
    Category.assoc, Iso.inv_hom_id_assoc] at h
  simp only [comp_rightAdjointMate, Category.assoc] at h
  rw [← pivotalIsoApp_hom_naturality_assoc, pivotalIsoApp_hom_comp_qExtTagUp_mate_assoc hq] at h
  have h' := congrArg (· ≫ ((strandIso q n l hln).inv)ᘁ ≫ (strandDualIso q n l hln).inv) h
  unfold FreeSpider.tagUpR
  simpa only [Category.assoc, ← comp_rightAdjointMate_assoc, Iso.inv_hom_id,
    rightAdjointMate_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id] using h'

/-- $\Gamma_n$ sends the right tag $k^- \to l^+$ to $(-1)^{kl}$ times the signed inverse duality
map of the quantum exterior algebra. -/
theorem gammaFree_map_tagDownR (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkn : k ≤ n) (hln : l ≤ n) :
    ((gammaFree K q n).map (FreeSpider.tagDownR K n k l)).hom =
      (strandDualIso q n k hkn).hom ≫ (((-1 : K) ^ (k * l)) • qExtTagDown q n k l) ≫
        (strandIso q n l hln).inv := by
  have h := congrArg (·.hom) (Functor.mapRightDualIso_inv_comp_map_halfTurn (gammaFree K q n)
    (FreeSpider.tagDownL K n l k))
  simp only [ObjectProperty.FullSubcategory.comp_hom, repSLn_rightAdjointMate_hom,
    repSLn_pivotalIsoApp_inv, gammaFree_mapRightDualIso_strandObj_inv hln,
    gammaFree_mapRightDualIso_strandObj_inv hkn, gammaFree_map_tagDownL hl hk hln hkn,
    Category.assoc, Iso.inv_hom_id_assoc] at h
  simp only [comp_rightAdjointMate, Category.assoc] at h
  rw [pivotalIsoApp_inv_naturality, qExtTagDown_mate_comp_pivotalIsoApp_inv_assoc hq] at h
  have h' := congrArg ((strandDualIso q n k hkn).hom ≫ ((strandIso q n k hkn).hom)ᘁ ≫ ·) h
  unfold FreeSpider.tagDownR
  simpa only [← comp_rightAdjointMate_assoc, Iso.inv_hom_id, rightAdjointMate_id,
    Category.id_comp, Iso.hom_inv_id_assoc] using h'

/-- $\Gamma_n$ respects **Relation (2.3) (`eq:switch`)**: moving the tag on
$k^+ \to l^-$ from the left to the right costs the sign $(-1)^{kl}$. -/
theorem gammaFree_map_switch_up (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (h : k + l = n) :
    (gammaFree K q n).map (FreeSpider.tagUpL K n k l) =
      (gammaFree K q n).map (((-1 : K) ^ (k * l)) • FreeSpider.tagUpR K n k l) := by
  apply ObjectProperty.hom_ext
  rw [Functor.map_smul, gammaFree_map_tagUpL hk hl (by omega) (by omega)]
  refine Eq.trans ?_ (congrArg (((-1 : K) ^ (k * l)) • ·)
    (gammaFree_map_tagUpR hq hk hl (by omega) (by omega))).symm
  simp only [Linear.comp_smul, Linear.smul_comp, smul_smul, neg_one_pow_mul_self, one_smul]

/-- $\Gamma_n$ respects the arrow reversal of **Relation (2.3) (`eq:switch`)**: moving the tag on
$k^- \to l^+$ from the left to the right costs the sign $(-1)^{kl}$. -/
theorem gammaFree_map_switch_down (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (h : k + l = n) :
    (gammaFree K q n).map (FreeSpider.tagDownL K n k l) =
      (gammaFree K q n).map (((-1 : K) ^ (k * l)) • FreeSpider.tagDownR K n k l) := by
  apply ObjectProperty.hom_ext
  rw [Functor.map_smul, gammaFree_map_tagDownL hk hl (by omega) (by omega)]
  refine Eq.trans ?_ (congrArg (((-1 : K) ^ (k * l)) • ·)
    (gammaFree_map_tagDownR hq hk hl (by omega) (by omega))).symm
  simp only [Linear.comp_smul, Linear.smul_comp, smul_smul, neg_one_pow_mul_self, one_smul]

end Tags

end Papers.arxiv_1210_6437
