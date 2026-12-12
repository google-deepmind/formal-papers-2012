/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.StrictSpider

/-!
# The Free Spider Category $\mathcal{FS}p(\mathrm{SL}_n)$

Defines the free $K$-linear strict rigid pivotal category $\mathcal{FS}p(\mathrm{SL}_n)$
(`arXiv:1210.6437v4`, §2.1) as the pivotal quotient of `StrictSpider K n`, together with its
generators (`merge`, `split`, `tagUpL`, `tagDownL`, `tagUpR`, `tagDownR`) and universal property
`FreeSpider.lift` into any $K$-linear rigid pivotal category.
-/

public noncomputable section

open CategoryTheory MonoidalCategory ExactPairing TauCeti

namespace Papers.arxiv_1210_6437

universe u

section StrictSpiderEval

variable {K : Type u} [Field K] {n : ℕ}

/-! ### 3. Universal property of `StrictSpider K n` into a pivotal category -/

section StrictEval

variable {D : Type*} [Category* D] [Preadditive D] [Linear K D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [RigidCategory D] [PivotalCategory D]

/-- Data needed to interpret $\mathcal{FS}p(\mathrm{SL}_n)$ in a $K$-linear rigid pivotal
category `D`: images of the fundamental objects $1^+, \ldots, (n-1)^+$ and the four web
generators. -/
structure FreeSpiderData (K : Type u) (n : ℕ) (D : Type*)
    [Category* D] [MonoidalCategory D] [RigidCategory D] where
  /-- Target object assigned to each upward fundamental strand $k^+$. -/
  obj : (k : ℕ) → 0 < k → k < n → D
  /-- Target morphism assigned to each merge generator $k^+ \otimes l^+ \to (k + l)^+$. -/
  merge : ∀ (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n),
    obj k hk (by omega) ⊗ obj l hl (by omega) ⟶ obj (k + l) (by omega) hkl
  /-- Target morphism assigned to each split generator $(k + l)^+ \to k^+ \otimes l^+$. -/
  split : ∀ (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n),
    obj (k + l) (by omega) hkl ⟶ obj k hk (by omega) ⊗ obj l hl (by omega)
  /-- Target morphism assigned to each upward tag generator $k^+ \to ((n - k)^+)^\vee$. -/
  tagUpL : ∀ (k : ℕ) (hk : 0 < k) (hkn : k < n),
    obj k hk hkn ⟶ (obj (n - k) (by omega) (by omega))ᘁ
  /-- Target morphism assigned to each downward tag generator $(k^+)^\vee \to (n - k)^+$. -/
  tagDownL : ∀ (k : ℕ) (hk : 0 < k) (hkn : k < n),
    (obj k hk hkn)ᘁ ⟶ obj (n - k) (by omega) (by omega)

/-- Object assigned to a single oriented strand. -/
@[expose]
def FreeSpiderData.evalStrand (d : FreeSpiderData K n D) (s : Strand n) : D :=
  match s.dir with
  | .up => d.obj s.label s.hpos s.hlt
  | .down => (d.obj s.label s.hpos s.hlt)ᘁ

/-- Object assigned to a list of oriented strands (right-associated tensor product). -/
@[expose]
def FreeSpiderData.evalList (d : FreeSpiderData K n D) : List (Strand n) → D
  | [] => 𝟙_ D
  | s :: xs => d.evalStrand s ⊗ d.evalList xs

/-- Canonical isomorphism `evalList (xs ++ ys) ≅ evalList xs ⊗ evalList ys`. -/
@[expose]
def FreeSpiderData.appendIso (d : FreeSpiderData K n D) :
    ∀ (xs ys : List (Strand n)), d.evalList (xs ++ ys) ≅ d.evalList xs ⊗ d.evalList ys
  | [], ys => (λ_ (d.evalList ys)).symm
  | s :: xs, ys =>
    (Iso.refl (d.evalStrand s) ⊗ᵢ d.appendIso xs ys) ≪≫
      (α_ (d.evalStrand s) (d.evalList xs) (d.evalList ys)).symm

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_nil_hom (d : FreeSpiderData K n D) (ys : List (Strand n)) :
    (d.appendIso [] ys).hom = (λ_ (d.evalList ys)).inv := rfl

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_nil_inv (d : FreeSpiderData K n D) (ys : List (Strand n)) :
    (d.appendIso [] ys).inv = (λ_ (d.evalList ys)).hom := rfl

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_singleton (d : FreeSpiderData K n D) (s : Strand n)
    (ys : List (Strand n)) :
    (d.appendIso [s] ys).hom =
      d.evalStrand s ◁ (λ_ (d.evalList ys)).inv ≫
        (α_ (d.evalStrand s) (𝟙_ D) (d.evalList ys)).inv := by
  -- Unfold `appendIso [s] ys` from its inductive definition.
  change (Iso.refl (d.evalStrand s) ⊗ᵢ (λ_ (d.evalList ys)).symm).hom ≫
    (α_ (d.evalStrand s) (𝟙_ D) (d.evalList ys)).inv = _
  simp

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_singleton_inv (d : FreeSpiderData K n D) (s : Strand n)
    (ys : List (Strand n)) :
    (d.appendIso [s] ys).inv =
      (α_ (d.evalStrand s) (𝟙_ D) (d.evalList ys)).hom ≫
        d.evalStrand s ◁ (λ_ (d.evalList ys)).hom := by
  -- Unfold `(appendIso [s] ys).inv` from its inductive definition.
  change (α_ (d.evalStrand s) (𝟙_ D) (d.evalList ys)).hom ≫
    (Iso.refl (d.evalStrand s) ⊗ᵢ (λ_ (d.evalList ys)).symm).inv = _
  simp

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_pair_hom (d : FreeSpiderData K n D) (a b : Strand n)
    (ys : List (Strand n)) :
    (d.appendIso [a, b] ys).hom =
      d.evalStrand a ◁ (d.evalStrand b ◁ (λ_ (d.evalList ys)).inv ≫
        (α_ (d.evalStrand b) (𝟙_ D) (d.evalList ys)).inv) ≫
        (α_ (d.evalStrand a) (d.evalStrand b ⊗ 𝟙_ D) (d.evalList ys)).inv := by
  -- Unfold `appendIso [a, b] ys` by one cons step.
  change (Iso.refl (d.evalStrand a) ⊗ᵢ d.appendIso [b] ys).hom ≫
    (α_ (d.evalStrand a) (d.evalList [b]) (d.evalList ys)).inv = _
  rw [tensorIso_hom, Iso.refl_hom, id_tensorHom, appendIso_singleton]
  rfl

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_pair_inv (d : FreeSpiderData K n D) (a b : Strand n)
    (ys : List (Strand n)) :
    (d.appendIso [a, b] ys).inv =
      (α_ (d.evalStrand a) (d.evalStrand b ⊗ 𝟙_ D) (d.evalList ys)).hom ≫
        d.evalStrand a ◁ ((α_ (d.evalStrand b) (𝟙_ D) (d.evalList ys)).hom ≫
          d.evalStrand b ◁ (λ_ (d.evalList ys)).hom) := by
  -- Unfold `(appendIso [a, b] ys).inv` by one cons step.
  change (α_ (d.evalStrand a) (d.evalList [b]) (d.evalList ys)).hom ≫
    (Iso.refl (d.evalStrand a) ⊗ᵢ d.appendIso [b] ys).inv = _
  rw [tensorIso_inv, Iso.refl_inv, id_tensorHom, appendIso_singleton_inv]
  rfl

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem eqToIso_evalList_cons (d : FreeSpiderData K n D) (s : Strand n)
    {xs ys : List (Strand n)} (h : xs = ys) :
    (eqToIso (congrArg d.evalList (congrArg (List.cons s) h))).hom =
      d.evalStrand s ◁ (eqToIso (congrArg d.evalList h)).hom := by
  subst h
  simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.whiskerLeft_id]
  rfl

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_nil_right (d : FreeSpiderData K n D) :
    ∀ xs : List (Strand n),
      (eqToIso (congrArg d.evalList (List.append_nil xs))).hom ≫ (ρ_ (d.evalList xs)).inv =
        (d.appendIso xs []).hom
  | [] => by
    -- Unfold `appendIso [] []` to `(λ_ (𝟙_ D)).symm` and `d.evalList []` to `𝟙_ D`.
    change (eqToIso rfl).hom ≫ (ρ_ (𝟙_ D)).inv = (λ_ (𝟙_ D)).inv
    simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
    monoidal
  | s :: xs => by
    have ih := appendIso_nil_right d xs
    have hcast : (eqToIso (congrArg d.evalList (List.append_nil (s :: xs)))).hom =
        d.evalStrand s ◁ (eqToIso (congrArg d.evalList (List.append_nil xs))).hom :=
      eqToIso_evalList_cons d s (List.append_nil xs)
    rw [hcast]
    -- Unfold `d.evalList (s :: xs)` and `d.appendIso (s :: xs) []` by one cons step.
    change d.evalStrand s ◁ (eqToIso (congrArg d.evalList (List.append_nil xs))).hom ≫
        (ρ_ (d.evalStrand s ⊗ d.evalList xs)).inv =
      (Iso.refl (d.evalStrand s) ⊗ᵢ d.appendIso xs []).hom ≫
        (α_ (d.evalStrand s) (d.evalList xs) (𝟙_ D)).inv
    have hru : (ρ_ (d.evalStrand s ⊗ d.evalList xs)).inv =
        d.evalStrand s ◁ (ρ_ (d.evalList xs)).inv ≫
          (α_ (d.evalStrand s) (d.evalList xs) (𝟙_ D)).inv := by
      monoidal
    rw [hru, ← MonoidalCategory.whiskerLeft_comp_assoc, ih]
    simp only [tensorIso_hom, Iso.refl_hom, id_tensorHom]
    rfl

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_assoc (d : FreeSpiderData K n D) :
    ∀ (xs ys zs : List (Strand n)),
      (eqToIso (congrArg d.evalList (List.append_assoc xs ys zs))).hom ≫
        (d.appendIso xs (ys ++ zs)).hom ≫
        (d.evalList xs ◁ (d.appendIso ys zs).hom) ≫
        (α_ (d.evalList xs) (d.evalList ys) (d.evalList zs)).inv =
      (d.appendIso (xs ++ ys) zs).hom ≫
        ((d.appendIso xs ys).hom ▷ d.evalList zs)
  | [], ys, zs => by
    simp only [List.nil_append, eqToIso_refl, Iso.refl_hom, Category.id_comp,
      FreeSpiderData.appendIso, FreeSpiderData.evalList, Iso.symm_hom]
    rw [← leftUnitor_inv_naturality_assoc, leftUnitor_tensor_inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  | s :: xs, ys, zs => by
    have ih := appendIso_assoc d xs ys zs
    have hcast : (eqToIso (congrArg d.evalList (List.append_assoc (s :: xs) ys zs))).hom =
        d.evalStrand s ◁ (eqToIso (congrArg d.evalList (List.append_assoc xs ys zs))).hom :=
      eqToIso_evalList_cons d s (List.append_assoc xs ys zs)
    rw [hcast]
    simp only [List.cons_append, FreeSpiderData.appendIso, FreeSpiderData.evalList,
      Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom]
    have hih := congrArg (d.evalStrand s ◁ ·) ih
    simp only [MonoidalCategory.whiskerLeft_comp] at hih
    calc
      _ = (d.evalStrand s ◁ (eqToIso _).hom ≫
            d.evalStrand s ◁ (d.appendIso xs (ys ++ zs)).hom ≫
            d.evalStrand s ◁ (d.evalList xs ◁ (d.appendIso ys zs).hom) ≫
            d.evalStrand s ◁ (α_ (d.evalList xs) (d.evalList ys) (d.evalList zs)).inv) ≫
            (α_ (d.evalStrand s) (d.evalList xs ⊗ d.evalList ys) (d.evalList zs)).inv ≫
            ((α_ (d.evalStrand s) (d.evalList xs) (d.evalList ys)).inv ▷ d.evalList zs) := by
          simp only [Category.assoc, pentagon_inv, associator_inv_naturality_right_assoc]
      _ = (d.evalStrand s ◁ (d.appendIso (xs ++ ys) zs).hom ≫
            d.evalStrand s ◁ ((d.appendIso xs ys).hom ▷ d.evalList zs)) ≫
            (α_ (d.evalStrand s) (d.evalList xs ⊗ d.evalList ys) (d.evalList zs)).inv ≫
            ((α_ (d.evalStrand s) (d.evalList xs) (d.evalList ys)).inv ▷ d.evalList zs) := by
          rw [hih]
      _ = _ := by
          simp only [Category.assoc, associator_inv_naturality_middle_assoc,
            MonoidalCategory.comp_whiskerRight]

/-- Exact pairing in `D` between `d.evalStrand s` and `d.evalStrand s.dual`. -/
@[expose, instance_reducible]
def FreeSpiderData.strandPairing (d : FreeSpiderData K n D) (s : Strand n) :
    ExactPairing (d.evalStrand s) (d.evalStrand s.dual) :=
  match s with
  | ⟨k, hk, hkn, .up⟩ => HasRightDual.exact (X := d.obj k hk hkn)
  | ⟨k, hk, hkn, .down⟩ => pivotalExactPairing (d.obj k hk hkn)

/-- Evaluation of a single generator in `D`. -/
@[expose]
def FreeSpiderData.evalGen (d : FreeSpiderData K n D) :
    ∀ {xs ys}, WebGen n xs ys → (d.evalList xs ⟶ d.evalList ys)
  | _, _, .merge k l hk hl hkl =>
    (d.obj k hk (by omega) ◁ (ρ_ (d.obj l hl (by omega))).hom) ≫
      d.merge k l hk hl hkl ≫ (ρ_ (d.obj (k + l) (by omega) hkl)).inv
  | _, _, .split k l hk hl hkl =>
    (ρ_ (d.obj (k + l) (by omega) hkl)).hom ≫
      d.split k l hk hl hkl ≫ (d.obj k hk (by omega) ◁ (ρ_ (d.obj l hl (by omega))).inv)
  | _, _, .tagUpL k hk hkn =>
    (ρ_ (d.obj k hk hkn)).hom ≫ d.tagUpL k hk hkn ≫
      (ρ_ (d.obj (n - k) (by omega) (by omega))ᘁ).inv
  | _, _, .tagDownL k hk hkn =>
    (ρ_ (d.obj k hk hkn)ᘁ).hom ≫ d.tagDownL k hk hkn ≫
      (ρ_ (d.obj (n - k) (by omega) (by omega))).inv
  | _, _, .ev s =>
    letI := d.strandPairing s
    (d.evalStrand s.dual ◁ (ρ_ (d.evalStrand s)).hom) ≫ ε_ (d.evalStrand s) (d.evalStrand s.dual)
  | _, _, .coev s =>
    letI := d.strandPairing s
    η_ (d.evalStrand s) (d.evalStrand s.dual) ≫ (d.evalStrand s ◁ (ρ_ (d.evalStrand s.dual)).inv)

/-- Evaluation of a formal `WebExpr` in `D`. -/
@[expose]
def FreeSpiderData.evalExpr (d : FreeSpiderData K n D) :
    ∀ {xs ys}, WebExpr K n xs ys → (d.evalList xs ⟶ d.evalList ys)
  | _, _, .gen g => d.evalGen g
  | xs, _, .id _ => 𝟙 (d.evalList xs)
  | _, _, .comp f g => d.evalExpr f ≫ d.evalExpr g
  | _, _, .tensor f g =>
    (d.appendIso _ _).hom ≫ (d.evalExpr f ⊗ₘ d.evalExpr g) ≫ (d.appendIso _ _).inv
  | _, _, .zero _ _ => 0
  | _, _, .add f g => d.evalExpr f + d.evalExpr g
  | _, _, .neg f => -d.evalExpr f
  | _, _, .smul c f => c • d.evalExpr f

omit [MonoidalPreadditive D] [MonoidalLinear K D] in
private theorem evalExpr_cast (d : FreeSpiderData K n D)
    {xs xs' ys ys' : List (Strand n)} (hx : xs = xs') (hy : ys = ys')
    (e : WebExpr K n xs ys) :
    d.evalExpr (e.cast hx hy) =
      (eqToIso (congrArg d.evalList hx)).inv ≫ d.evalExpr e ≫
        (eqToIso (congrArg d.evalList hy)).hom := by
  subst hx; subst hy; simp

theorem FreeSpiderData.evalExpr_sound (d : FreeSpiderData K n D)
    {xs ys : List (Strand n)} {e₁ e₂ : WebExpr K n xs ys}
    (h : RigidWebRel K n e₁ e₂) : d.evalExpr e₁ = d.evalExpr e₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | comp_congr _ _ ih1 ih2 => simp [evalExpr, ih1, ih2]
  | tensor_congr _ _ ih1 ih2 => simp [evalExpr, ih1, ih2]
  | add_congr _ _ ih1 ih2 => simp [evalExpr, ih1, ih2]
  | neg_congr _ ih => simp [evalExpr, ih]
  | smul_congr c _ ih => simp [evalExpr, ih]
  | comp_assoc => simp [evalExpr, Category.assoc]
  | id_comp => simp [evalExpr]
  | comp_id => simp [evalExpr]
  | add_assoc => simp [evalExpr, add_assoc]
  | add_comm => simp [evalExpr, add_comm]
  | zero_add => simp [evalExpr]
  | neg_add_cancel => simp [evalExpr]
  | one_smul => simp [evalExpr]
  | mul_smul => simp [evalExpr, mul_smul]
  | smul_add => simp [evalExpr]
  | add_smul => simp [evalExpr, add_smul]
  | zero_smul => simp [evalExpr]
  | smul_zero => simp [evalExpr]
  | comp_add => simp [evalExpr]
  | add_comp => simp [evalExpr]
  | comp_zero => simp [evalExpr]
  | zero_comp => simp [evalExpr]
  | comp_smul => simp [evalExpr]
  | smul_comp => simp [evalExpr]
  | tensor_add => simp [evalExpr, MonoidalPreadditive.tensor_add]
  | add_tensor => simp [evalExpr, MonoidalPreadditive.add_tensor]
  | tensor_zero => simp [evalExpr]
  | zero_tensor => simp [evalExpr]
  | tensor_smul => simp [evalExpr, tensorHom_def]
  | smul_tensor => simp [evalExpr, tensorHom_def]
  | tensor_id => simp [evalExpr]
  | interchange =>
    simp [evalExpr, Category.assoc, ← tensorHom_comp_tensorHom_assoc]
  | @tensor_assoc xs₁ ys₁ xs₂ ys₂ xs₃ ys₃ f g h =>
    rw [evalExpr_cast, evalExpr, evalExpr, evalExpr, evalExpr]
    have hL := appendIso_assoc d xs₁ xs₂ xs₃
    have hR := appendIso_assoc d ys₁ ys₂ ys₃
    have hL' : (eqToIso (congrArg d.evalList (List.append_assoc xs₁ xs₂ xs₃))).inv ≫
        (d.appendIso (xs₁ ++ xs₂) xs₃).hom ≫ ((d.appendIso xs₁ xs₂).hom ▷ d.evalList xs₃) =
        (d.appendIso xs₁ (xs₂ ++ xs₃)).hom ≫ (d.evalList xs₁ ◁ (d.appendIso xs₂ xs₃).hom) ≫
          (α_ _ _ _).inv := by
      rw [Iso.inv_comp_eq]; exact hL.symm
    have hR' : ((d.appendIso ys₁ ys₂).inv ▷ d.evalList ys₃) ≫ (d.appendIso (ys₁ ++ ys₂) ys₃).inv ≫
        (eqToIso (congrArg d.evalList (List.append_assoc ys₁ ys₂ ys₃))).hom =
        (α_ _ _ _).hom ≫ (d.evalList ys₁ ◁ (d.appendIso ys₂ ys₃).inv) ≫
          (d.appendIso ys₁ (ys₂ ++ ys₃)).inv := by
      rw [← cancel_epi ((d.appendIso (ys₁ ++ ys₂) ys₃).hom ≫
          ((d.appendIso ys₁ ys₂).hom ▷ d.evalList ys₃))]
      simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc]
      rw [← Category.assoc _ ((d.appendIso ys₁ ys₂).hom ▷ _), ← hR]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    calc
      _ = ((eqToIso (congrArg d.evalList (List.append_assoc xs₁ xs₂ xs₃))).inv ≫
            (d.appendIso (xs₁ ++ xs₂) xs₃).hom ≫ ((d.appendIso xs₁ xs₂).hom ▷ d.evalList xs₃)) ≫
            ((d.evalExpr f ⊗ₘ d.evalExpr g) ⊗ₘ d.evalExpr h) ≫
            (((d.appendIso ys₁ ys₂).inv ▷ d.evalList ys₃) ≫
              (d.appendIso (ys₁ ++ ys₂) ys₃).inv ≫
              (eqToIso (congrArg d.evalList (List.append_assoc ys₁ ys₂ ys₃))).hom) := by
          simp only [Category.assoc, tensorHom_def, MonoidalCategory.comp_whiskerRight]
          rw [whisker_exchange_assoc (d.appendIso ys₁ ys₂).inv (d.evalExpr h)]
      _ = (d.appendIso xs₁ (xs₂ ++ xs₃)).hom ≫ (d.evalList xs₁ ◁ (d.appendIso xs₂ xs₃).hom) ≫
            ((α_ _ _ _).inv ≫ ((d.evalExpr f ⊗ₘ d.evalExpr g) ⊗ₘ d.evalExpr h) ≫
              (α_ _ _ _).hom) ≫
            (d.evalList ys₁ ◁ (d.appendIso ys₂ ys₃).inv) ≫
            (d.appendIso ys₁ (ys₂ ++ ys₃)).inv := by
          rw [hL', hR']; simp only [Category.assoc]
      _ = _ := by
          rw [associator_naturality, Iso.inv_hom_id_assoc]
          simp only [Category.assoc, tensorHom_def, MonoidalCategory.whiskerLeft_comp]
          rw [← whisker_exchange_assoc (d.evalExpr f) (d.appendIso xs₂ xs₃).hom]
  | tensor_unit_left f =>
    simp [evalExpr, appendIso, evalList]
  | @tensor_unit_right xs₁ ys₁ f =>
    rw [evalExpr_cast, evalExpr, evalExpr]
    have h1 := appendIso_nil_right d xs₁
    have h2 := appendIso_nil_right d ys₁
    have h3 : (d.appendIso ys₁ []).inv ≫
        (eqToIso (congrArg d.evalList (List.append_nil ys₁))).hom =
        (ρ_ (d.evalList ys₁)).hom := by
      apply (cancel_epi (d.appendIso ys₁ []).hom).mp
      rw [Iso.hom_inv_id_assoc]
      have hcomp : ((eqToIso (congrArg d.evalList (List.append_nil ys₁))).hom ≫
          (ρ_ (d.evalList ys₁)).inv) ≫ (ρ_ (d.evalList ys₁)).hom =
          (eqToIso (congrArg d.evalList (List.append_nil ys₁))).hom := by
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (congrArg (· ≫ (ρ_ (d.evalList ys₁)).hom) h2.symm).trans hcomp |>.symm
    have h4 : (eqToIso (congrArg d.evalList (List.append_nil xs₁))).inv ≫
        (d.appendIso xs₁ []).hom = (ρ_ (d.evalList xs₁)).inv := by
      have hcomp : (eqToIso (congrArg d.evalList (List.append_nil xs₁))).inv ≫
          ((eqToIso (congrArg d.evalList (List.append_nil xs₁))).hom ≫
            (ρ_ (d.evalList xs₁)).inv) = (ρ_ (d.evalList xs₁)).inv := by
        rw [Iso.inv_hom_id_assoc]
      exact (congrArg ((eqToIso (congrArg d.evalList (List.append_nil xs₁))).inv ≫ ·)
        h1.symm).trans hcomp
    have hstep1 : (eqToIso (congrArg d.evalList (List.append_nil xs₁))).inv ≫
        ((d.appendIso xs₁ []).hom ≫ (d.evalExpr f ⊗ₘ 𝟙 (d.evalList [])) ≫
          (d.appendIso ys₁ []).inv) ≫
        (eqToIso (congrArg d.evalList (List.append_nil ys₁))).hom =
        ((eqToIso (congrArg d.evalList (List.append_nil xs₁))).inv ≫
          (d.appendIso xs₁ []).hom) ≫ (d.evalExpr f ⊗ₘ 𝟙 (d.evalList [])) ≫
          ((d.appendIso ys₁ []).inv ≫
            (eqToIso (congrArg d.evalList (List.append_nil ys₁))).hom) := by
      simp only [Category.assoc]
    have hstep2 : ((eqToIso (congrArg d.evalList (List.append_nil xs₁))).inv ≫
          (d.appendIso xs₁ []).hom) ≫ (d.evalExpr f ⊗ₘ 𝟙 (d.evalList [])) ≫
          ((d.appendIso ys₁ []).inv ≫
            (eqToIso (congrArg d.evalList (List.append_nil ys₁))).hom) =
        (ρ_ (d.evalList xs₁)).inv ≫ (d.evalExpr f ⊗ₘ 𝟙 (𝟙_ D)) ≫
          (ρ_ (d.evalList ys₁)).hom := by
      calc
        _ = (ρ_ (d.evalList xs₁)).inv ≫ (d.evalExpr f ⊗ₘ 𝟙 (d.evalList [])) ≫
              ((d.appendIso ys₁ []).inv ≫
                (eqToIso (congrArg d.evalList (List.append_nil ys₁))).hom) :=
            congrArg (· ≫ _) h4
        _ = (ρ_ (d.evalList xs₁)).inv ≫ (d.evalExpr f ⊗ₘ 𝟙 (𝟙_ D)) ≫
              (ρ_ (d.evalList ys₁)).hom :=
            congrArg ((ρ_ (d.evalList xs₁)).inv ≫ (d.evalExpr f ⊗ₘ 𝟙 (𝟙_ D)) ≫ ·) h3
    calc
      _ = (ρ_ (d.evalList xs₁)).inv ≫ (d.evalExpr f ⊗ₘ 𝟙 (𝟙_ D)) ≫
            (ρ_ (d.evalList ys₁)).hom := hstep1.trans hstep2
      _ = d.evalExpr f := by
          rw [tensorHom_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  | snake_left s =>
    let := d.strandPairing s
    have hsn := ExactPairing.evaluation_coevaluation (X := d.evalStrand s)
      (Y := d.evalStrand s.dual)
    simp only [evalExpr, evalExpr_cast, appendIso_nil_hom, appendIso_singleton,
      appendIso_singleton_inv, appendIso_pair_inv, eqToIso_refl, Iso.refl_inv,
      Category.id_comp]
    dsimp only [evalGen, evalList]
    calc
      _ = (ρ_ (d.evalStrand s)).hom ≫
            ((λ_ (d.evalStrand s)).inv ≫
              (η_ (d.evalStrand s) (d.evalStrand s.dual) ▷ d.evalStrand s ≫
                (α_ (d.evalStrand s) (d.evalStrand s.dual) (d.evalStrand s)).hom ≫
                d.evalStrand s ◁ ε_ (d.evalStrand s) (d.evalStrand s.dual)) ≫
              (ρ_ (d.evalStrand s)).hom) ≫ (ρ_ (d.evalStrand s)).inv := by
          simp only [tensorHom_def]; monoidal
      _ = 𝟙 _ := by rw [hsn]; simp
  | snake_right s =>
    let := d.strandPairing s
    have hsn := ExactPairing.coevaluation_evaluation (X := d.evalStrand s)
      (Y := d.evalStrand s.dual)
    simp only [evalExpr, evalExpr_cast, appendIso_nil_inv, appendIso_singleton,
      appendIso_singleton_inv, appendIso_pair_hom, eqToIso_refl, Iso.refl_hom,
      Category.comp_id]
    dsimp only [evalGen, evalList]
    calc
      _ = (ρ_ (d.evalStrand s.dual)).hom ≫
            ((ρ_ (d.evalStrand s.dual)).inv ≫
              (d.evalStrand s.dual ◁ η_ (d.evalStrand s) (d.evalStrand s.dual) ≫
                (α_ (d.evalStrand s.dual) (d.evalStrand s) (d.evalStrand s.dual)).inv ≫
                ε_ (d.evalStrand s) (d.evalStrand s.dual) ▷ d.evalStrand s.dual) ≫
              (λ_ (d.evalStrand s.dual)).hom) ≫ (ρ_ (d.evalStrand s.dual)).inv := by
          simp only [tensorHom_def]; monoidal
      _ = 𝟙 _ := by rw [hsn]; simp

/-- The $K$-linear strong monoidal functor `StrictSpider K n ⥤ D` induced by `FreeSpiderData`. -/
@[expose]
def FreeSpiderData.toStrictFunctor (d : FreeSpiderData K n D) : StrictSpider K n ⥤ D where
  obj X := d.evalList X.strands
  map f := Quotient.liftOn f d.evalExpr (fun _ _ h ↦ d.evalExpr_sound h)
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ ↦ rfl

private theorem toStrictFunctor_map_eqToIso (d : FreeSpiderData K n D)
    {X Y : StrictSpider K n} (h : X = Y) :
    d.toStrictFunctor.map (eqToIso h).hom =
      (eqToIso (congrArg d.toStrictFunctor.obj h)).hom := by
  subst h; simp

instance (d : FreeSpiderData K n D) : d.toStrictFunctor.Additive where
  map_add {X Y} {f g} := Quotient.inductionOn₂ f g fun a b ↦ by
    -- Unfold `toStrictFunctor.map` and morphism addition on quotient reps to `d.evalExpr`.
    change d.evalExpr (.add a b) = d.evalExpr a + d.evalExpr b; rfl

instance (d : FreeSpiderData K n D) : d.toStrictFunctor.Linear K where
  map_smul f c := Quotient.inductionOn f fun a ↦ by
    -- Unfold `toStrictFunctor.map` and scalar action on quotient reps to `d.evalExpr`.
    change d.evalExpr (.smul c a) = c • d.evalExpr a; rfl

instance (d : FreeSpiderData K n D) : d.toStrictFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ D)
      μIso X Y := (d.appendIso X.strands Y.strands).symm
      μIso_hom_natural_left f Z := Quotient.inductionOn f fun a ↦ by
        -- Unfold `μIso` (`(d.appendIso _ _).symm`) and `toStrictFunctor.map` on `whiskerRight`.
        change (d.evalExpr a ▷ d.evalList Z.strands) ≫ (d.appendIso _ _).inv =
          (d.appendIso _ _).inv ≫
            ((d.appendIso _ _).hom ≫ (d.evalExpr a ⊗ₘ 𝟙 _) ≫ (d.appendIso _ _).inv)
        simp
      μIso_hom_natural_right Z f := Quotient.inductionOn f fun a ↦ by
        -- Unfold `μIso` (`(d.appendIso _ _).symm`) and `toStrictFunctor.map` on `whiskerLeft`.
        change (d.evalList Z.strands ◁ d.evalExpr a) ≫ (d.appendIso _ _).inv =
          (d.appendIso _ _).inv ≫
            ((d.appendIso _ _).hom ≫ (𝟙 _ ⊗ₘ d.evalExpr a) ≫ (d.appendIso _ _).inv)
        simp
      associativity X Y Z := by
        have h := appendIso_assoc d X.strands Y.strands Z.strands
        have h' : d.toStrictFunctor.map (α_ X Y Z).hom =
            (eqToIso (congrArg d.evalList (List.append_assoc X.strands Y.strands Z.strands))).hom :=
          toStrictFunctor_map_eqToIso d (congrArg StrictSpider.mk (List.append_assoc _ _ _))
        have hgoal : (d.appendIso X.strands Y.strands).inv ▷ d.evalList Z.strands ≫
            (d.appendIso (X.strands ++ Y.strands) Z.strands).inv ≫
            (eqToIso (congrArg d.evalList (List.append_assoc X.strands Y.strands Z.strands))).hom =
          (α_ (d.evalList X.strands) (d.evalList Y.strands) (d.evalList Z.strands)).hom ≫
            d.evalList X.strands ◁ (d.appendIso Y.strands Z.strands).inv ≫
            (d.appendIso X.strands (Y.strands ++ Z.strands)).inv := by
          apply (cancel_epi ((d.appendIso (X.strands ++ Y.strands) Z.strands).hom ≫
              ((d.appendIso X.strands Y.strands).hom ▷ d.evalList Z.strands))).mp
          simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
            MonoidalCategory.id_whiskerRight, Category.id_comp]
          rw [Iso.hom_inv_id_assoc, ← Category.assoc _ ((d.appendIso X.strands Y.strands).hom ▷ _),
            ← h]
          simp only [Category.assoc, Iso.inv_hom_id_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc,
            Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
        -- Unfold `μIso` to `(d.appendIso _ _).inv` to apply `h'` and `hgoal`.
        change (d.appendIso X.strands Y.strands).inv ▷ d.evalList Z.strands ≫
            (d.appendIso (X.strands ++ Y.strands) Z.strands).inv ≫
            d.toStrictFunctor.map (α_ X Y Z).hom = _
        rw [h']
        exact hgoal
      left_unitality X := by
        -- Unfold `εIso` (`Iso.refl`), `μIso` (`λ_`), and `toStrictFunctor.map (λ_ X).hom`.
        change (λ_ (d.evalList X.strands)).hom =
          (𝟙 (𝟙_ D) ▷ d.evalList X.strands) ≫ (λ_ (d.evalList X.strands)).hom ≫
            𝟙 (d.evalList X.strands)
        simp
      right_unitality X := by
        have h := appendIso_nil_right d X.strands
        have h' : d.toStrictFunctor.map (ρ_ X).hom =
            (eqToIso (congrArg d.evalList (List.append_nil X.strands))).hom :=
          toStrictFunctor_map_eqToIso d (congrArg StrictSpider.mk (List.append_nil _))
        have hgoal : (ρ_ (d.evalList X.strands)).hom =
            (d.appendIso X.strands []).inv ≫
              (eqToIso (congrArg d.evalList (List.append_nil X.strands))).hom := by
          apply (cancel_epi (d.appendIso X.strands []).hom).mp
          rw [Iso.hom_inv_id_assoc]
          have hcomp : ((eqToIso (congrArg d.evalList (List.append_nil X.strands))).hom ≫
              (ρ_ (d.evalList X.strands)).inv) ≫ (ρ_ (d.evalList X.strands)).hom =
              (eqToIso (congrArg d.evalList (List.append_nil X.strands))).hom := by
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          exact (congrArg (· ≫ (ρ_ (d.evalList X.strands)).hom) h.symm).trans hcomp
        -- Unfold `εIso` (`Iso.refl`) and `μIso` (`(d.appendIso X.strands []).inv`).
        change (ρ_ (d.evalList X.strands)).hom =
          (d.evalList X.strands ◁ 𝟙 (𝟙_ D)) ≫ (d.appendIso X.strands []).inv ≫
            d.toStrictFunctor.map (ρ_ X).hom
        rw [h', MonoidalCategory.whiskerLeft_id, Category.id_comp]
        exact hgoal }

private theorem toStrictFunctor_mapDoubleRightDualIso_nil (d : FreeSpiderData K n D) :
    (eqToIso (congrArg d.toStrictFunctor.obj
        (StrictSpider.doubleRightDual_eq (⟨[]⟩ : StrictSpider K n)).symm)).hom ≫
      (d.toStrictFunctor.mapDoubleRightDualIso (⟨[]⟩ : StrictSpider K n)).hom =
      (pivotalIsoApp (d.toStrictFunctor.obj (⟨[]⟩ : StrictSpider K n))).hom := by
  -- Unfold `eqToIso rfl` to `𝟙 _` and `d.toStrictFunctor.obj ⟨[]⟩` to `𝟙_ D`.
  change 𝟙 _ ≫ (d.toStrictFunctor.mapDoubleRightDualIso (⟨[]⟩ : StrictSpider K n)).hom =
    (pivotalIsoApp (𝟙_ D)).hom
  rw [Category.id_comp, pivotalIsoApp_unit_hom, doubleRightDualFunctor_ε_eq_rightAdjointMate,
    Functor.mapDoubleRightDualIso_hom]
  set uD := rightDualIso (RightRigidCategory.rightDual (𝟙_ D)).exact exactPairingUnit
  have hδ0 : (@Functor.mapRightDualIso _ _ _ _ _ _ d.toStrictFunctor _
      (⟨[]⟩ : StrictSpider K n) (RightRigidCategory.rightDual (⟨[]⟩ : StrictSpider K n))
      (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩))).hom = uD.inv := by
    apply @ExactPairing.rightHom_ext _ _ _ (d.toStrictFunctor.obj ⟨[]⟩)
      (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩)).rightDual
      (d.toStrictFunctor.obj ⟨[]⟩ᘁ)
      (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩)).exact _ _
    rw [@Functor.mapRightDualIso_hom_whiskerRight_evaluation _ _ _ _ _ _ d.toStrictFunctor _
      (⟨[]⟩ : StrictSpider K n) (RightRigidCategory.rightDual (⟨[]⟩ : StrictSpider K n))
      (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩))]
    have hu := ExactPairing.rightDualIso_hom_whiskerRight_evaluation
      (RightRigidCategory.rightDual (𝟙_ D)).exact exactPairingUnit
    have hu' : uD.inv ▷ (𝟙_ D) ≫
        @ExactPairing.evaluation _ _ _ (𝟙_ D) (RightRigidCategory.rightDual (𝟙_ D)).rightDual
          (RightRigidCategory.rightDual (𝟙_ D)).exact = (λ_ (𝟙_ D)).hom := by
      rw [← hu, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
      exact (unitors_equal (C := D)).symm
    have hid : d.toStrictFunctor.map (𝟙 (𝟙_ (StrictSpider K n))) = 𝟙 (𝟙_ D) :=
      CategoryTheory.Functor.map_id d.toStrictFunctor (𝟙_ (StrictSpider K n))
    -- Unfold `μ`, `ε`, and `StrictSpider` unit evaluation on `⟨[]⟩` to `λ_ (𝟙_ D)`.
    change (λ_ (𝟙_ D)).hom ≫ d.toStrictFunctor.map (𝟙 (𝟙_ (StrictSpider K n))) ≫
      𝟙 (𝟙_ D) = uD.inv ▷ (𝟙_ D) ≫
        @ExactPairing.evaluation _ _ _ (𝟙_ D) (RightRigidCategory.rightDual (𝟙_ D)).rightDual
          (RightRigidCategory.rightDual (𝟙_ D)).exact
    rw [hu', hid]
    -- Identify `d.toStrictFunctor.obj ⟨[]⟩` with `𝟙_ D` after rewriting `hu'` and `hid`.
    change (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D) ≫ 𝟙 (𝟙_ D) = (λ_ (𝟙_ D)).hom
    simp
  have hδ0inv : (@Functor.mapRightDualIso _ _ _ _ _ _ d.toStrictFunctor _
      (⟨[]⟩ : StrictSpider K n) (RightRigidCategory.rightDual (⟨[]⟩ : StrictSpider K n))
      (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩))).inv = uD.hom := by
    apply (cancel_epi (@Functor.mapRightDualIso _ _ _ _ _ _ d.toStrictFunctor _
      (⟨[]⟩ : StrictSpider K n) (RightRigidCategory.rightDual (⟨[]⟩ : StrictSpider K n))
      (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩))).hom).mp
    rw [Iso.hom_inv_id, hδ0]
    exact uD.inv_hom_id.symm
  -- Unfold `mapRightDualIso` and `rightAdjointMate` on `⟨[]⟩` to rewrite with `hδ0, hδ0inv`.
  change (@Functor.mapRightDualIso _ _ _ _ _ _ d.toStrictFunctor _
      (⟨[]⟩ : StrictSpider K n) (RightRigidCategory.rightDual (⟨[]⟩ : StrictSpider K n))
      (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩))).hom ≫
      (@rightAdjointMate _ _ _ _ _ (RightRigidCategory.rightDual _)
        (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩))
        (@Functor.mapRightDualIso _ _ _ _ _ _ d.toStrictFunctor _
          (⟨[]⟩ : StrictSpider K n) (RightRigidCategory.rightDual (⟨[]⟩ : StrictSpider K n))
          (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩))).inv) =
    uD.inv ≫ (@rightAdjointMate _ _ _ _ _ (RightRigidCategory.rightDual _)
      (RightRigidCategory.rightDual (𝟙_ D)) uD.hom)
  rw [hδ0, hδ0inv]
  rfl

private theorem toStrictFunctor_mapRightDualIso_up (d : FreeSpiderData K n D)
    (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    (d.toStrictFunctor.mapRightDualIso ⟨[⟨k, hk, hkn, .up⟩]⟩).hom =
      (ρ_ (d.obj k hk hkn)ᘁ).hom ≫ ((ρ_ (d.obj k hk hkn)).hom)ᘁ := by
  apply ExactPairing.rightHom_ext (X := d.toStrictFunctor.obj ⟨[⟨k, hk, hkn, .up⟩]⟩)
  rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation,
    StrictSpider.eval_singleton (K := K) ⟨k, hk, hkn, .up⟩]
  -- Unfold `μ d.toStrictFunctor`, `d.evalExpr (.gen (.ev _))`, and `ε d.toStrictFunctor`.
  change (d.appendIso [⟨k, hk, hkn, .down⟩] [⟨k, hk, hkn, .up⟩]).inv ≫
    ((d.obj k hk hkn)ᘁ ◁ (ρ_ (d.obj k hk hkn)).hom ≫ ε_ (d.obj k hk hkn)
      (d.obj k hk hkn)ᘁ) ≫ 𝟙 (𝟙_ D) =
    ((ρ_ (d.obj k hk hkn)ᘁ).hom ≫ ((ρ_ (d.obj k hk hkn)).hom)ᘁ) ▷
      (d.obj k hk hkn ⊗ 𝟙_ D) ≫ ε_ _ _
  rw [appendIso_singleton_inv]
  dsimp only [FreeSpiderData.evalList, FreeSpiderData.evalStrand]
  simp only [Category.comp_id, MonoidalCategory.comp_whiskerRight,
    Category.assoc, rightAdjointMate_comp_evaluation]
  monoidal

private theorem toStrictFunctor_mapRightDualIso_down (d : FreeSpiderData K n D)
    (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    (d.toStrictFunctor.mapRightDualIso ⟨[⟨k, hk, hkn, .down⟩]⟩).hom =
      (ρ_ (d.obj k hk hkn)).hom ≫ (pivotalIsoApp (d.obj k hk hkn)).hom ≫
        ((ρ_ (d.obj k hk hkn)ᘁ).hom)ᘁ := by
  apply ExactPairing.rightHom_ext (X := d.toStrictFunctor.obj ⟨[⟨k, hk, hkn, .down⟩]⟩)
  rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation,
    StrictSpider.eval_singleton (K := K) ⟨k, hk, hkn, .down⟩]
  -- Unfold `μ d.toStrictFunctor`, `d.evalExpr (.gen (.ev _))`, and `ε d.toStrictFunctor`.
  change (d.appendIso [⟨k, hk, hkn, .up⟩] [⟨k, hk, hkn, .down⟩]).inv ≫
    ((d.obj k hk hkn ◁ (ρ_ (d.obj k hk hkn)ᘁ).hom) ≫
      @ExactPairing.evaluation _ _ _ (d.obj k hk hkn)ᘁ (d.obj k hk hkn)
        (pivotalExactPairing (d.obj k hk hkn))) ≫ 𝟙 (𝟙_ D) =
    ((ρ_ (d.obj k hk hkn)).hom ≫ (pivotalIsoApp (d.obj k hk hkn)).hom ≫
      ((ρ_ (d.obj k hk hkn)ᘁ).hom)ᘁ) ▷ ((d.obj k hk hkn)ᘁ ⊗ 𝟙_ D) ≫ ε_ _ _
  rw [appendIso_singleton_inv, pivotalExactPairing_evaluation]
  dsimp only [FreeSpiderData.evalList, FreeSpiderData.evalStrand]
  simp only [Category.comp_id, MonoidalCategory.comp_whiskerRight, Category.assoc,
    rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc]
  monoidal

private theorem toStrictFunctor_mapDoubleRightDualIso_single (d : FreeSpiderData K n D)
    (t : Strand n) :
    (eqToIso (congrArg d.toStrictFunctor.obj
        (StrictSpider.doubleRightDual_eq ⟨[t]⟩).symm)).hom ≫
      (d.toStrictFunctor.mapDoubleRightDualIso ⟨[t]⟩).hom =
      (pivotalIsoApp (d.toStrictFunctor.obj ⟨[t]⟩)).hom := by
  rw [Functor.mapDoubleRightDualIso_hom]
  rcases t with ⟨k, hk, hkn, dir⟩
  cases dir with
  | up =>
    have h1 := toStrictFunctor_mapRightDualIso_up d k hk hkn
    have h2 := toStrictFunctor_mapRightDualIso_down d k hk hkn
    have h1inv : (d.toStrictFunctor.mapRightDualIso ⟨[⟨k, hk, hkn, .up⟩]⟩).inv =
        ((ρ_ (d.obj k hk hkn)).inv)ᘁ ≫ (ρ_ (d.obj k hk hkn)ᘁ).inv := by
      apply (cancel_epi (d.toStrictFunctor.mapRightDualIso ⟨[⟨k, hk, hkn, .up⟩]⟩).hom).mp
      rw [Iso.hom_inv_id, h1]
      -- Expose explicit `rightAdjointMate` notation after rewriting `h1`.
      change 𝟙 _ = ((ρ_ (d.obj k hk hkn)ᘁ).hom ≫
          rightAdjointMate (ρ_ (d.obj k hk hkn)).hom) ≫
        rightAdjointMate (ρ_ (d.obj k hk hkn)).inv ≫ (ρ_ (d.obj k hk hkn)ᘁ).inv
      simp [Category.assoc, ← comp_rightAdjointMate_assoc, rightAdjointMate_id]
    -- Unfold `eqToIso rfl` to `𝟙 _` and `d.toStrictFunctor.obj ⟨[k⁺]⟩` to `d.obj _ ⊗ 𝟙_ D`.
    change 𝟙 _ ≫ (d.toStrictFunctor.mapRightDualIso ⟨[⟨k, hk, hkn, .down⟩]⟩).hom ≫
        ((d.toStrictFunctor.mapRightDualIso ⟨[⟨k, hk, hkn, .up⟩]⟩).inv)ᘁ =
      (pivotalIsoApp (d.obj k hk hkn ⊗ 𝟙_ D)).hom
    rw [Category.id_comp, h2, h1inv]
    -- Align the `rightAdjointMate` target after substituting `h2` and `h1inv`.
    change ((ρ_ (d.obj k hk hkn)).hom ≫ (pivotalIsoApp (d.obj k hk hkn)).hom ≫
        ((ρ_ (d.obj k hk hkn)ᘁ).hom)ᘁ) ≫
        (((ρ_ (d.obj k hk hkn)).inv)ᘁ ≫ (ρ_ (d.obj k hk hkn)ᘁ).inv)ᘁ =
      (pivotalIsoApp (d.obj k hk hkn ⊗ 𝟙_ D)).hom
    simp only [comp_rightAdjointMate, Category.assoc]
    have hρ := pivotalIsoApp_hom_naturality (ρ_ (d.obj k hk hkn)).hom
    have hcancel1 : ((ρ_ (d.obj k hk hkn)ᘁ).hom)ᘁ ≫ ((ρ_ (d.obj k hk hkn)ᘁ).inv)ᘁ = 𝟙 _ := by
      rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
    rw [← Category.assoc (((ρ_ (d.obj k hk hkn)ᘁ).hom)ᘁ), hcancel1, Category.id_comp,
      ← Category.assoc ((ρ_ (d.obj k hk hkn)).hom), hρ, Category.assoc,
      ← comp_rightAdjointMate, ← comp_rightAdjointMate,
      Iso.hom_inv_id, rightAdjointMate_id, rightAdjointMate_id, Category.comp_id]
  | down =>
    have h1 := toStrictFunctor_mapRightDualIso_down d k hk hkn
    have h2 := toStrictFunctor_mapRightDualIso_up d k hk hkn
    have h1inv : (d.toStrictFunctor.mapRightDualIso ⟨[⟨k, hk, hkn, .down⟩]⟩).inv =
        ((ρ_ (d.obj k hk hkn)ᘁ).inv)ᘁ ≫ (pivotalIsoApp (d.obj k hk hkn)).inv ≫
          (ρ_ (d.obj k hk hkn)).inv := by
      apply (cancel_epi (d.toStrictFunctor.mapRightDualIso ⟨[⟨k, hk, hkn, .down⟩]⟩).hom).mp
      rw [Iso.hom_inv_id, h1]
      -- Expose explicit `rightAdjointMate` notation after rewriting `h1`.
      change 𝟙 _ = ((ρ_ (d.obj k hk hkn)).hom ≫ (pivotalIsoApp (d.obj k hk hkn)).hom ≫
          rightAdjointMate (ρ_ (d.obj k hk hkn)ᘁ).hom) ≫
        rightAdjointMate (ρ_ (d.obj k hk hkn)ᘁ).inv ≫ (pivotalIsoApp (d.obj k hk hkn)).inv ≫
          (ρ_ (d.obj k hk hkn)).inv
      simp [Category.assoc, ← comp_rightAdjointMate_assoc, rightAdjointMate_id]
    -- Unfold `eqToIso rfl` to `𝟙 _` and `toStrictFunctor.obj ⟨[k⁻]⟩` to `(d.obj _)ᘁ ⊗ 𝟙_ D`.
    change 𝟙 _ ≫ (d.toStrictFunctor.mapRightDualIso ⟨[⟨k, hk, hkn, .up⟩]⟩).hom ≫
        ((d.toStrictFunctor.mapRightDualIso ⟨[⟨k, hk, hkn, .down⟩]⟩).inv)ᘁ =
      (pivotalIsoApp ((d.obj k hk hkn)ᘁ ⊗ 𝟙_ D)).hom
    rw [Category.id_comp, h2, h1inv]
    -- Expose explicit `rightAdjointMate` notation after substituting `h2` and `h1inv`.
    change ((ρ_ (d.obj k hk hkn)ᘁ).hom ≫ rightAdjointMate (ρ_ (d.obj k hk hkn)).hom) ≫
        (rightAdjointMate (ρ_ (d.obj k hk hkn)ᘁ).inv ≫
          (pivotalIsoApp (d.obj k hk hkn)).inv ≫ (ρ_ (d.obj k hk hkn)).inv)ᘁ =
      (pivotalIsoApp ((d.obj k hk hkn)ᘁ ⊗ 𝟙_ D)).hom
    simp only [comp_rightAdjointMate, Category.assoc]
    have hφd : ((pivotalIsoApp (d.obj k hk hkn)).inv)ᘁ =
        (pivotalIsoApp (d.obj k hk hkn)ᘁ).hom := (pivotalIsoApp_rightDual _).symm
    have hρ := pivotalIsoApp_hom_naturality (ρ_ (d.obj k hk hkn)ᘁ).hom
    have hcancel1 : rightAdjointMate (ρ_ (d.obj k hk hkn)).hom ≫
        rightAdjointMate (ρ_ (d.obj k hk hkn)).inv = 𝟙 _ := by
      rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
    rw [← Category.assoc (rightAdjointMate (ρ_ (d.obj k hk hkn)).hom), hcancel1,
      Category.id_comp, hφd, ← Category.assoc ((ρ_ (d.obj k hk hkn)ᘁ).hom), hρ,
      Category.assoc, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
      Iso.hom_inv_id, rightAdjointMate_id, rightAdjointMate_id, Category.comp_id]

private theorem toStrictFunctor_μ_eqToIso (d : FreeSpiderData K n D)
    {A A' B B' : StrictSpider K n} (hA : A = A') (hB : B = B') :
    Functor.LaxMonoidal.μ d.toStrictFunctor A B ≫
        (eqToIso (congrArg d.toStrictFunctor.obj (congrArg₂ (· ⊗ ·) hA hB))).hom =
      ((eqToIso (congrArg d.toStrictFunctor.obj hA)).hom ⊗ₘ
        (eqToIso (congrArg d.toStrictFunctor.obj hB)).hom) ≫
      Functor.LaxMonoidal.μ d.toStrictFunctor A' B' := by
  subst hA; subst hB; simp

private theorem toStrictFunctor_μ_doubleRightDual_eq (d : FreeSpiderData K n D)
    (s : Strand n) (xs : List (Strand n)) :
    Functor.LaxMonoidal.μ d.toStrictFunctor (⟨[s]⟩ : StrictSpider K n) ⟨xs⟩ ≫
        (eqToIso (congrArg d.toStrictFunctor.obj
          (StrictSpider.doubleRightDual_eq (⟨[s]⟩ ⊗ ⟨xs⟩)).symm)).hom =
      ((eqToIso (congrArg d.toStrictFunctor.obj
          (StrictSpider.doubleRightDual_eq (K := K) ⟨[s]⟩).symm)).hom ⊗ₘ
        (eqToIso (congrArg d.toStrictFunctor.obj
          (StrictSpider.doubleRightDual_eq (K := K) ⟨xs⟩).symm)).hom) ≫
      Functor.LaxMonoidal.μ d.toStrictFunctor ((⟨[s]⟩ : StrictSpider K n)ᘁ : StrictSpider K n)ᘁ
        ((⟨xs⟩ : StrictSpider K n)ᘁ : StrictSpider K n)ᘁ ≫
      d.toStrictFunctor.map (Functor.LaxMonoidal.μ (doubleRightDualFunctor
        (StrictSpider K n)) ⟨[s]⟩ ⟨xs⟩) := by
  have hμS := StrictSpider.doubleRightDualFunctor_μ_eq (K := K) ⟨[s]⟩ ⟨xs⟩
  have hm : d.toStrictFunctor.map (Functor.LaxMonoidal.μ (doubleRightDualFunctor
      (StrictSpider K n)) ⟨[s]⟩ ⟨xs⟩) =
      (eqToIso (congrArg d.toStrictFunctor.obj (by
        -- Unfold `(⟨[s]⟩ᘁ)ᘁ ⊗ (⟨xs⟩ᘁ)ᘁ` and `((⟨[s]⟩ ⊗ ⟨xs⟩)ᘁ)ᘁ` to `dualList` strand lists.
        change (⟨dualList (dualList [s]) ++ dualList (dualList xs)⟩ : StrictSpider K n) =
          ⟨dualList (dualList (s :: xs))⟩
        rw [dualList_dualList, dualList_dualList, dualList_dualList]; rfl))).hom := by
    rw [hμS]; exact toStrictFunctor_map_eqToIso d _
  have hmid :
      ((eqToIso (congrArg d.toStrictFunctor.obj
          (StrictSpider.doubleRightDual_eq (K := K) ⟨[s]⟩).symm)).hom ⊗ₘ
        (eqToIso (congrArg d.toStrictFunctor.obj
          (StrictSpider.doubleRightDual_eq (K := K) ⟨xs⟩).symm)).hom) ≫
      Functor.LaxMonoidal.μ d.toStrictFunctor ((⟨[s]⟩ : StrictSpider K n)ᘁ : StrictSpider K n)ᘁ
        ((⟨xs⟩ : StrictSpider K n)ᘁ : StrictSpider K n)ᘁ ≫
      d.toStrictFunctor.map (Functor.LaxMonoidal.μ (doubleRightDualFunctor
        (StrictSpider K n)) ⟨[s]⟩ ⟨xs⟩) =
      (((eqToIso (congrArg d.toStrictFunctor.obj
          (StrictSpider.doubleRightDual_eq (K := K) ⟨[s]⟩).symm)).hom ⊗ₘ
        (eqToIso (congrArg d.toStrictFunctor.obj
          (StrictSpider.doubleRightDual_eq (K := K) ⟨xs⟩).symm)).hom) ≫
      Functor.LaxMonoidal.μ d.toStrictFunctor ((⟨[s]⟩ : StrictSpider K n)ᘁ : StrictSpider K n)ᘁ
        ((⟨xs⟩ : StrictSpider K n)ᘁ : StrictSpider K n)ᘁ) ≫
      (eqToIso (congrArg d.toStrictFunctor.obj (by
        -- Unfold `(⟨[s]⟩ᘁ)ᘁ ⊗ (⟨xs⟩ᘁ)ᘁ` and `((⟨[s]⟩ ⊗ ⟨xs⟩)ᘁ)ᘁ` to `dualList` strand lists.
        change (⟨dualList (dualList [s]) ++ dualList (dualList xs)⟩ : StrictSpider K n) =
          ⟨dualList (dualList (s :: xs))⟩
        rw [dualList_dualList, dualList_dualList, dualList_dualList]; rfl))).hom :=
    (congrArg (_ ≫ Functor.LaxMonoidal.μ d.toStrictFunctor _ _ ≫ ·) hm).trans
      (Category.assoc _ _ _).symm
  rw [hmid, ← toStrictFunctor_μ_eqToIso d
    (StrictSpider.doubleRightDual_eq (K := K) ⟨[s]⟩).symm
    (StrictSpider.doubleRightDual_eq (K := K) ⟨xs⟩).symm, Category.assoc]
  simp only [eqToIso.hom, eqToHom_trans]; rfl

private theorem toStrictFunctor_mapDoubleRightDualIso_cons (d : FreeSpiderData K n D)
    (s : Strand n) (xs : List (Strand n))
    (ih : (eqToIso (congrArg d.toStrictFunctor.obj
        (StrictSpider.doubleRightDual_eq (⟨xs⟩ : StrictSpider K n)).symm)).hom ≫
      (d.toStrictFunctor.mapDoubleRightDualIso (⟨xs⟩ : StrictSpider K n)).hom =
      (pivotalIsoApp (d.toStrictFunctor.obj (⟨xs⟩ : StrictSpider K n))).hom) :
    (eqToIso (congrArg d.toStrictFunctor.obj
        (StrictSpider.doubleRightDual_eq (⟨s :: xs⟩ : StrictSpider K n)).symm)).hom ≫
      (d.toStrictFunctor.mapDoubleRightDualIso (⟨s :: xs⟩ : StrictSpider K n)).hom =
      (pivotalIsoApp (d.toStrictFunctor.obj (⟨s :: xs⟩ : StrictSpider K n))).hom := by
  have hten := mapDoubleRightDualIso_tensor d.toStrictFunctor
    (⟨[s]⟩ : StrictSpider K n) ⟨xs⟩
  have hφ := pivotalIsoApp_tensor_hom (d.toStrictFunctor.obj ⟨[s]⟩) (d.toStrictFunctor.obj ⟨xs⟩)
  have hμnat := pivotalIsoApp_hom_naturality (Functor.LaxMonoidal.μ d.toStrictFunctor
    (⟨[s]⟩ : StrictSpider K n) ⟨xs⟩)
  have hs := toStrictFunctor_mapDoubleRightDualIso_single d s
  have hL2 := toStrictFunctor_μ_doubleRightDual_eq d s xs
  have hA_eq := (StrictSpider.doubleRightDual_eq (K := K) ⟨[s]⟩).symm
  have hB_eq := (StrictSpider.doubleRightDual_eq (K := K) ⟨xs⟩).symm
  -- Rewrite `⟨s :: xs⟩` as `⟨[s]⟩ ⊗ ⟨xs⟩` so `cancel_epi` applies to `μ d.toStrictFunctor`.
  change (eqToIso (congrArg d.toStrictFunctor.obj
        (StrictSpider.doubleRightDual_eq (⟨[s]⟩ ⊗ ⟨xs⟩)).symm)).hom ≫
      (d.toStrictFunctor.mapDoubleRightDualIso (⟨[s]⟩ ⊗ ⟨xs⟩)).hom =
    (pivotalIsoApp (d.toStrictFunctor.obj (⟨[s]⟩ ⊗ ⟨xs⟩))).hom
  apply (cancel_epi (Functor.LaxMonoidal.μ d.toStrictFunctor (⟨[s]⟩ : StrictSpider K n) ⟨xs⟩)).mp
  calc
    Functor.LaxMonoidal.μ d.toStrictFunctor (⟨[s]⟩ : StrictSpider K n) ⟨xs⟩ ≫
        (eqToIso (congrArg d.toStrictFunctor.obj
          (StrictSpider.doubleRightDual_eq (⟨[s]⟩ ⊗ ⟨xs⟩)).symm)).hom ≫
        (d.toStrictFunctor.mapDoubleRightDualIso (⟨[s]⟩ ⊗ ⟨xs⟩)).hom
      = ((eqToIso (congrArg d.toStrictFunctor.obj hA_eq)).hom ⊗ₘ
          (eqToIso (congrArg d.toStrictFunctor.obj hB_eq)).hom) ≫
        Functor.LaxMonoidal.μ d.toStrictFunctor ((⟨[s]⟩ : StrictSpider K n)ᘁ : StrictSpider K n)ᘁ
          ((⟨xs⟩ : StrictSpider K n)ᘁ : StrictSpider K n)ᘁ ≫
        d.toStrictFunctor.map (Functor.LaxMonoidal.μ (doubleRightDualFunctor
          (StrictSpider K n)) ⟨[s]⟩ ⟨xs⟩) ≫
        (d.toStrictFunctor.mapDoubleRightDualIso (⟨[s]⟩ ⊗ ⟨xs⟩)).hom := by
        have h1 := congrArg (· ≫ (d.toStrictFunctor.mapDoubleRightDualIso (⟨[s]⟩ ⊗ ⟨xs⟩)).hom) hL2
        exact (Category.assoc _ _ _).symm.trans
          (h1.trans ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))))
    _ = ((eqToIso (congrArg d.toStrictFunctor.obj hA_eq)).hom ⊗ₘ
          (eqToIso (congrArg d.toStrictFunctor.obj hB_eq)).hom) ≫
        ((d.toStrictFunctor.mapDoubleRightDualIso ⟨[s]⟩).hom ⊗ₘ
          (d.toStrictFunctor.mapDoubleRightDualIso ⟨xs⟩).hom) ≫
        Functor.LaxMonoidal.μ (doubleRightDualFunctor D) (d.toStrictFunctor.obj ⟨[s]⟩)
          (d.toStrictFunctor.obj ⟨xs⟩) ≫
        (Functor.LaxMonoidal.μ d.toStrictFunctor (⟨[s]⟩ : StrictSpider K n) ⟨xs⟩)ᘁᘁ := by
        have hstep2 := (congrArg (Functor.LaxMonoidal.μ d.toStrictFunctor
            ((⟨[s]⟩ : StrictSpider K n)ᘁ : StrictSpider K n)ᘁ
            ((⟨xs⟩ : StrictSpider K n)ᘁ : StrictSpider K n)ᘁ ≫ ·) hten).trans
          (Functor.Monoidal.μ_δ_assoc d.toStrictFunctor
            ((⟨[s]⟩ : StrictSpider K n)ᘁ : StrictSpider K n)ᘁ
            ((⟨xs⟩ : StrictSpider K n)ᘁ : StrictSpider K n)ᘁ _)
        exact congrArg _ hstep2
    _ = ((pivotalIsoApp (d.toStrictFunctor.obj ⟨[s]⟩)).hom ⊗ₘ
          (pivotalIsoApp (d.toStrictFunctor.obj ⟨xs⟩)).hom) ≫
        Functor.LaxMonoidal.μ (doubleRightDualFunctor D) (d.toStrictFunctor.obj ⟨[s]⟩)
          (d.toStrictFunctor.obj ⟨xs⟩) ≫
        (Functor.LaxMonoidal.μ d.toStrictFunctor (⟨[s]⟩ : StrictSpider K n) ⟨xs⟩)ᘁᘁ := by
        have h3 : ((eqToIso (congrArg d.toStrictFunctor.obj hA_eq)).hom ⊗ₘ
              (eqToIso (congrArg d.toStrictFunctor.obj hB_eq)).hom) ≫
            ((d.toStrictFunctor.mapDoubleRightDualIso ⟨[s]⟩).hom ⊗ₘ
              (d.toStrictFunctor.mapDoubleRightDualIso ⟨xs⟩).hom) =
            (pivotalIsoApp (d.toStrictFunctor.obj ⟨[s]⟩)).hom ⊗ₘ
              (pivotalIsoApp (d.toStrictFunctor.obj ⟨xs⟩)).hom := by
          rw [tensorHom_comp_tensorHom, hs, ih]
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h3)
    _ = (pivotalIsoApp (d.toStrictFunctor.obj ⟨[s]⟩ ⊗ d.toStrictFunctor.obj ⟨xs⟩)).hom ≫
        (Functor.LaxMonoidal.μ d.toStrictFunctor (⟨[s]⟩ : StrictSpider K n) ⟨xs⟩)ᘁᘁ := by
        have h4 := congrArg (· ≫ (Functor.LaxMonoidal.μ d.toStrictFunctor
          (⟨[s]⟩ : StrictSpider K n) ⟨xs⟩)ᘁᘁ) hφ.symm
        exact (Category.assoc _ _ _).symm.trans h4
    _ = Functor.LaxMonoidal.μ d.toStrictFunctor (⟨[s]⟩ : StrictSpider K n) ⟨xs⟩ ≫
        (pivotalIsoApp (d.toStrictFunctor.obj (⟨[s]⟩ ⊗ ⟨xs⟩))).hom :=
        hμnat.symm

/-- Key coherence: on `StrictSpider K n`, the bidual comparison of `d.toStrictFunctor` agrees
with the pivotal isomorphism of `D`. -/
theorem FreeSpiderData.toStrictFunctor_mapDoubleRightDualIso
    (d : FreeSpiderData K n D) (X : StrictSpider K n) :
    (eqToIso (congrArg d.toStrictFunctor.obj (StrictSpider.doubleRightDual_eq X).symm)).hom ≫
      (d.toStrictFunctor.mapDoubleRightDualIso X).hom =
      (pivotalIsoApp (d.toStrictFunctor.obj X)).hom := by
  rcases X with ⟨xs⟩
  induction xs with
  | nil => exact toStrictFunctor_mapDoubleRightDualIso_nil d
  | cons s xs ih => exact toStrictFunctor_mapDoubleRightDualIso_cons d s xs ih

/-- Every `fᘁᘁ - f` in `StrictSpider K n` is mapped to `0` by `d.toStrictFunctor`! -/
theorem FreeSpiderData.toStrictFunctor_map_doubleRightDual
    (d : FreeSpiderData K n D) {X Y : StrictSpider K n} (f : X ⟶ Y) :
    d.toStrictFunctor.map
        ((eqToIso (StrictSpider.doubleRightDual_eq X).symm).hom ≫ fᘁᘁ ≫
          (eqToIso (StrictSpider.doubleRightDual_eq Y)).hom - f) = 0 := by
  rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, Functor.map_comp]
  have hnat := Functor.mapDoubleRightDualIso_hom_naturality (F := d.toStrictFunctor) f
  have hnat' : (d.toStrictFunctor.mapDoubleRightDualIso X).inv ≫
      d.toStrictFunctor.map (rightAdjointMate (rightAdjointMate f)) =
      rightAdjointMate (rightAdjointMate (d.toStrictFunctor.map f)) ≫
        (d.toStrictFunctor.mapDoubleRightDualIso Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hX := d.toStrictFunctor_mapDoubleRightDualIso X
  have hY := d.toStrictFunctor_mapDoubleRightDualIso Y
  have hφ := rightAdjointMate_rightAdjointMate (d.toStrictFunctor.map f)
  calc
    d.toStrictFunctor.map (eqToIso (StrictSpider.doubleRightDual_eq X).symm).hom ≫
        d.toStrictFunctor.map (rightAdjointMate (rightAdjointMate f)) ≫
        d.toStrictFunctor.map (eqToIso (StrictSpider.doubleRightDual_eq Y)).hom
      = (pivotalIsoApp (d.toStrictFunctor.obj X)).hom ≫
          rightAdjointMate (rightAdjointMate (d.toStrictFunctor.map f)) ≫
          (pivotalIsoApp (d.toStrictFunctor.obj Y)).inv := by
        rw [← Iso.eq_comp_inv] at hX
        have h1 : d.toStrictFunctor.map (eqToIso (StrictSpider.doubleRightDual_eq X).symm).hom =
            (eqToIso (congrArg d.toStrictFunctor.obj
              (StrictSpider.doubleRightDual_eq X).symm)).hom :=
          toStrictFunctor_map_eqToIso d (StrictSpider.doubleRightDual_eq X).symm
        have h2 : d.toStrictFunctor.map (eqToIso (StrictSpider.doubleRightDual_eq Y)).hom =
            (eqToIso (congrArg d.toStrictFunctor.obj
              (StrictSpider.doubleRightDual_eq Y).symm)).inv := by
          have := toStrictFunctor_map_eqToIso d (StrictSpider.doubleRightDual_eq Y)
          simpa using this
        have hY' : (d.toStrictFunctor.mapDoubleRightDualIso Y).inv ≫
            (eqToIso (congrArg d.toStrictFunctor.obj
              (StrictSpider.doubleRightDual_eq Y).symm)).inv =
            (pivotalIsoApp (d.toStrictFunctor.obj Y)).inv := by
          apply (cancel_mono (pivotalIsoApp (d.toStrictFunctor.obj Y)).hom).mp
          rw [Iso.inv_hom_id, ← hY, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
        rw [h1, h2, hX, Category.assoc, ← Category.assoc _ (d.toStrictFunctor.map _), hnat',
          Category.assoc, hY']
    _ = d.toStrictFunctor.map f := by
        rw [hφ, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          Iso.hom_inv_id_assoc]

end StrictEval


end StrictSpiderEval

/-! ### 4. The Free Spider Category $\mathcal{FS}p(\mathrm{SL}_n)$ (`webs.tex`, §2.1) -/

section FreeSpiderDef

variable (K : Type u) [Field K] (n : ℕ)

/-- Generator predicate for the pivotal tensor ideal on `StrictSpider K n`: identifies every
morphism `f` with its 360°-rotation `fᘁᘁ`. -/
@[expose]
def pivotalRelPred {X Y : StrictSpider K n} (g : X ⟶ Y) : Prop :=
  ∃ f : X ⟶ Y,
    g = (eqToIso (StrictSpider.doubleRightDual_eq X).symm).hom ≫
      rightAdjointMate (rightAdjointMate f) ≫
      (eqToIso (StrictSpider.doubleRightDual_eq Y)).hom - f

/-- The pivotal tensor ideal of `StrictSpider K n`. -/
@[expose]
def pivotalIdeal : TauCeti.MonoidalIdeal (StrictSpider K n) :=
  monoidalIdealOfGen K (pivotalRelPred K n)

/-- **The Free Spider Category $\mathcal{FS}p(\mathrm{SL}_n)$** (`webs.tex`, §2.1): the free
$K$-linear strict rigid pivotal category on oriented strands $\{1^\pm, \ldots, (n - 1)^\pm\}$
and the four elementary web vertices (`merge`, `split`, `tagUpL`, `tagDownL`). -/
abbrev FreeSpider : Type := MonoidalQuotient (pivotalIdeal K n)

/-- Canonical quotient functor `StrictSpider K n ⥤ FreeSpider K n`. -/
abbrev toFreeSpider : StrictSpider K n ⥤ FreeSpider K n :=
  toMonoidalQuotient (pivotalIdeal K n)

/-- Object of `FreeSpider K n` from a list of strands. -/
@[expose] def FreeSpider.ofList (xs : List (Strand n)) : FreeSpider K n :=
  (toFreeSpider K n).obj ⟨xs⟩

/-- Single upward strand $k^+$ in `FreeSpider K n`. -/
@[expose] def FreeSpider.up (k : ℕ) (hk : 0 < k) (hkn : k < n) : FreeSpider K n :=
  FreeSpider.ofList K n [Strand.up k hk hkn]

/-- Single downward strand $k^-$ in `FreeSpider K n`. -/
@[expose] def FreeSpider.down (k : ℕ) (hk : 0 < k) (hkn : k < n) : FreeSpider K n :=
  FreeSpider.ofList K n [Strand.down k hk hkn]

/-- 0/n-strand convention (`webs.tex`, §2.1): strands labelled `0` or `n` are deleted (`𝟙_`). -/
@[expose] def FreeSpider.strandObj (k : ℕ) (dir : StrandDir := .up) : FreeSpider K n :=
  if h : 0 < k ∧ k < n then
    FreeSpider.ofList K n [⟨k, h.left, h.right, dir⟩]
  else 𝟙_ (FreeSpider K n)

/-- Strict double-dual identity in `FreeSpider K n`. -/
theorem FreeSpider.doubleRightDual_eq (X : FreeSpider K n) :
    ((Xᘁ : FreeSpider K n)ᘁ : FreeSpider K n) = X := by
  rcases X with ⟨X⟩
  exact congrArg (toFreeSpider K n).obj (StrictSpider.doubleRightDual_eq X)

/-- Strict pivotal category structure on `FreeSpider K n`. -/
@[instance_reducible]
instance : PivotalCategory (FreeSpider K n) := by
  let Q := toFreeSpider K n
  have hQ_eq : ∀ {A B : StrictSpider K n} (h : A = B),
      Q.map (eqToIso h).hom = (eqToIso (congrArg Q.obj h)).hom := by
    intro A B h; subst h; simp
  have hnat : ∀ {X Y : FreeSpider K n} (f : X ⟶ Y),
      f ≫ (eqToIso (FreeSpider.doubleRightDual_eq K n Y).symm).hom =
        (eqToIso (FreeSpider.doubleRightDual_eq K n X).symm).hom ≫ fᘁᘁ := by
    rintro ⟨X⟩ ⟨Y⟩ f
    obtain ⟨f, rfl⟩ := Q.map_surjective f
    have hmem : (eqToIso (StrictSpider.doubleRightDual_eq X).symm).hom ≫
        rightAdjointMate (rightAdjointMate f) ≫
        (eqToIso (StrictSpider.doubleRightDual_eq Y)).hom - f ∈ (pivotalIdeal K n).hom X Y :=
      mem_monoidalIdealOfGen_of (pivotalRelPred K n) (show ∃ g, _ from ⟨f, rfl⟩)
    have hz : Q.map ((eqToIso (StrictSpider.doubleRightDual_eq X).symm).hom ≫
        rightAdjointMate (rightAdjointMate f) ≫
        (eqToIso (StrictSpider.doubleRightDual_eq Y)).hom - f) = 0 :=
      (MorphismIdeal.quotientFunctor_map_eq_zero_iff (pivotalIdeal K n).toMorphismIdeal).mpr hmem
    rw [Q.map_sub, sub_eq_zero, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      ← MonoidalQuotient.rightAdjointMate_map, ← MonoidalQuotient.rightAdjointMate_map] at hz
    have hX : Q.map (eqToIso (StrictSpider.doubleRightDual_eq X).symm).hom =
        (eqToIso (FreeSpider.doubleRightDual_eq K n (Q.obj X)).symm).hom :=
      hQ_eq (StrictSpider.doubleRightDual_eq X).symm
    have hY : Q.map (eqToIso (StrictSpider.doubleRightDual_eq Y)).hom =
        (eqToIso (FreeSpider.doubleRightDual_eq K n (Q.obj Y)).symm).inv := by
      have := hQ_eq (StrictSpider.doubleRightDual_eq Y)
      simpa using this
    rw [hX, hY] at hz
    calc
      Q.map f ≫ (eqToIso (FreeSpider.doubleRightDual_eq K n (Q.obj Y)).symm).hom
        = ((eqToIso (FreeSpider.doubleRightDual_eq K n (Q.obj X)).symm).hom ≫
            rightAdjointMate (rightAdjointMate (Q.map f)) ≫
            (eqToIso (FreeSpider.doubleRightDual_eq K n (Q.obj Y)).symm).inv) ≫
            (eqToIso (FreeSpider.doubleRightDual_eq K n (Q.obj Y)).symm).hom := by rw [hz]
      _ = (eqToIso (FreeSpider.doubleRightDual_eq K n (Q.obj X)).symm).hom ≫
            rightAdjointMate (rightAdjointMate (Q.map f)) := by
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine
    { pivotalIso := NatIso.ofComponents
        (fun X ↦ eqToIso (FreeSpider.doubleRightDual_eq K n X).symm) hnat
      pivotalIso_isMonoidal := ⟨?_, ?_⟩ }
  · simp only [Functor.LaxMonoidal.id_ε, Category.id_comp,
      doubleRightDualFunctor_ε_eq_rightAdjointMate]
    set uQ := rightDualIso (RightRigidCategory.rightDual (𝟙_ (FreeSpider K n))).exact
      exactPairingUnit
    have hu : uQ.hom = 𝟙 (𝟙_ (FreeSpider K n)) := by
      refine @ExactPairing.rightHom_ext _ _ _ (𝟙_ (FreeSpider K n)) (𝟙_ (FreeSpider K n))
        (RightRigidCategory.rightDual (𝟙_ (FreeSpider K n))).rightDual exactPairingUnit _ _ ?_
      have h1 := ExactPairing.rightDualIso_hom_whiskerRight_evaluation
        (RightRigidCategory.rightDual (𝟙_ (FreeSpider K n))).exact exactPairingUnit
      rw [h1]
      have hev : @ExactPairing.evaluation _ _ _ (𝟙_ (FreeSpider K n))
          (RightRigidCategory.rightDual (𝟙_ (FreeSpider K n))).rightDual
          (RightRigidCategory.rightDual (𝟙_ (FreeSpider K n))).exact =
          Q.map (@ExactPairing.evaluation _ _ _ (𝟙_ (StrictSpider K n))
            (RightRigidCategory.rightDual (𝟙_ (StrictSpider K n))).rightDual
            (RightRigidCategory.rightDual (𝟙_ (StrictSpider K n))).exact) :=
        @MonoidalQuotient.evaluation_rightDual _ _ _ _ _ (pivotalIdeal K n)
          (𝟙_ (FreeSpider K n)) (RightRigidCategory.rightDual (𝟙_ (StrictSpider K n)))
      rw [hev]
      -- Unfold `Q.map` on unit evaluation and `exactPairingUnit.evaluation` on `𝟙_`.
      change Q.map (𝟙 (𝟙_ (StrictSpider K n))) =
        𝟙 (𝟙_ (FreeSpider K n)) ▷ 𝟙_ (FreeSpider K n) ≫ (λ_ (𝟙_ (FreeSpider K n))).hom
      rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
      -- Unfold `(λ_ (𝟙_ (FreeSpider K n))).hom` to `Q.map (𝟙 (𝟙_ (StrictSpider K n)))`.
      change 𝟙 (Q.obj (𝟙_ (StrictSpider K n))) = Q.map (𝟙 (𝟙_ (StrictSpider K n)))
      exact (CategoryTheory.Functor.map_id Q _).symm
    have huinv : uQ.inv = 𝟙 (𝟙_ (FreeSpider K n)) := by
      apply (cancel_mono uQ.hom).mp
      rw [Iso.inv_hom_id, hu]
      exact (Category.id_comp _).symm
    have hmate1 : (@rightAdjointMate _ _ _ _ _ (RightRigidCategory.rightDual _)
        (RightRigidCategory.rightDual (𝟙_ (FreeSpider K n))) uQ.hom) =
        𝟙 (𝟙_ (FreeSpider K n)) := by
      rw [hu]
      exact rightAdjointMate_id
    -- Unfold `NatIso.ofComponents` and `doubleRightDualFunctor_ε` in terms of `uQ`.
    change (eqToIso (FreeSpider.doubleRightDual_eq K n (𝟙_ (FreeSpider K n))).symm).hom =
      uQ.inv ≫ (@rightAdjointMate _ _ _ _ _ (RightRigidCategory.rightDual _)
        (RightRigidCategory.rightDual (𝟙_ (FreeSpider K n))) uQ.hom)
    rw [huinv, hmate1]
    exact (Category.id_comp _).symm
  · rintro ⟨X⟩ ⟨Y⟩
    simp only [Functor.LaxMonoidal.id_μ, Category.id_comp, doubleRightDualFunctor_μ]
    have hrt : ∀ (A B : StrictSpider K n),
        (rightDualTensorIso (Q.obj A) (Q.obj B)).hom = Q.map (rightDualTensorIso A B).hom ∧
        (rightDualTensorIso (Q.obj A) (Q.obj B)).inv = Q.map (rightDualTensorIso A B).inv := by
      intro A B
      have hhom : (rightDualTensorIso (Q.obj A) (Q.obj B)).hom =
          Q.map (rightDualTensorIso A B).hom := by
        refine @ExactPairing.rightHom_ext _ _ _ (Q.obj A ⊗ Q.obj B)
          ((Q.obj B)ᘁ ⊗ (Q.obj A)ᘁ) (Q.obj A ⊗ Q.obj B)ᘁ inferInstance _ _ ?_
        rw [rightDualTensorIso_hom_whiskerRight_evaluation]
        have h2 := congrArg Q.map (rightDualTensorIso_hom_whiskerRight_evaluation A B)
        have hev : ε_ (Q.obj A ⊗ Q.obj B) (Q.obj A ⊗ Q.obj B)ᘁ = Q.map (ε_ (A ⊗ B) (A ⊗ B)ᘁ) :=
          MonoidalQuotient.evaluation_rightDual_obj (I := pivotalIdeal K n) (A ⊗ B)
        have hw : Q.map (rightDualTensorIso A B).hom ▷ (Q.obj A ⊗ Q.obj B) =
            Q.map ((rightDualTensorIso A B).hom ▷ (A ⊗ B)) := rfl
        rw [hev, ← h2, CategoryTheory.Functor.map_comp, hw]
        congr 1
        have htenC : ε_ (A ⊗ B) (Bᘁ ⊗ Aᘁ) =
            (α_ Bᘁ Aᘁ (A ⊗ B)).hom ≫ Bᘁ ◁ (α_ Aᘁ A B).inv ≫
              Bᘁ ◁ (ε_ A Aᘁ ▷ B) ≫ Bᘁ ◁ (λ_ B).hom ≫ ε_ B Bᘁ := by
          rw [ExactPairing.tensor_evaluation]; monoidal
        have htenQ : ε_ (Q.obj A ⊗ Q.obj B) ((Q.obj B)ᘁ ⊗ (Q.obj A)ᘁ) =
            (α_ (Q.obj B)ᘁ (Q.obj A)ᘁ (Q.obj A ⊗ Q.obj B)).hom ≫
            (Q.obj B)ᘁ ◁ (α_ (Q.obj A)ᘁ (Q.obj A) (Q.obj B)).inv ≫
            (Q.obj B)ᘁ ◁ (ε_ (Q.obj A) (Q.obj A)ᘁ ▷ Q.obj B) ≫
            (Q.obj B)ᘁ ◁ (λ_ (Q.obj B)).hom ≫ ε_ (Q.obj B) (Q.obj B)ᘁ := by
          rw [ExactPairing.tensor_evaluation]; monoidal
        rw [htenC, htenQ, MonoidalQuotient.evaluation_rightDual_obj,
          MonoidalQuotient.evaluation_rightDual_obj]
        simp only [CategoryTheory.Functor.map_comp]
        rfl
      refine ⟨hhom, ?_⟩
      apply (cancel_mono (Q.map (rightDualTensorIso A B).hom)).mp
      rw [← hhom, Iso.inv_hom_id, hhom, ← CategoryTheory.Functor.map_comp,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      rfl
    have hμS := StrictSpider.doubleRightDualFunctor_μ_eq (K := K) X Y
    rw [doubleRightDualFunctor_μ] at hμS
    -- Unfold `NatIso.ofComponents` and `doubleRightDualFunctor_μ` on `Q.obj X ⊗ Q.obj Y`.
    change (eqToIso (FreeSpider.doubleRightDual_eq K n (Q.obj X ⊗ Q.obj Y)).symm).hom =
      ((eqToIso (FreeSpider.doubleRightDual_eq K n (Q.obj X)).symm).hom ⊗ₘ
        (eqToIso (FreeSpider.doubleRightDual_eq K n (Q.obj Y)).symm).hom) ≫
      (rightDualTensorIso (Q.obj Yᘁ) (Q.obj Xᘁ)).inv ≫
      rightAdjointMate (rightDualTensorIso (Q.obj X) (Q.obj Y)).hom
    have hS : (Xᘁ : StrictSpider K n)ᘁ ⊗ (Yᘁ : StrictSpider K n)ᘁ =
        ((X ⊗ Y)ᘁ : StrictSpider K n)ᘁ := by
      -- Unfold `Xᘁᘁ ⊗ Yᘁᘁ` and `(X ⊗ Y)ᘁᘁ` to `dualList` strand lists.
      change (⟨dualList (dualList X.strands) ++ dualList (dualList Y.strands)⟩ :
        StrictSpider K n) = ⟨dualList (dualList (X.strands ++ Y.strands))⟩
      rw [dualList_dualList, dualList_dualList, dualList_dualList]
    have hqm : Q.map ((rightDualTensorIso Yᘁ Xᘁ).inv ≫
        rightAdjointMate (rightDualTensorIso X Y).hom) =
        (eqToIso (congrArg Q.obj hS)).hom :=
      (congrArg Q.map hμS).trans (hQ_eq hS)
    rw [(hrt Yᘁ Xᘁ).right, (hrt X Y).left, MonoidalQuotient.rightAdjointMate_map,
      ← CategoryTheory.Functor.map_comp, hqm]
    have htensor_eq : ∀ {A A' B B' : FreeSpider K n} (hA : A = A') (hB : B = B'),
        (eqToIso hA).hom ⊗ₘ (eqToIso hB).hom =
          (eqToIso (congrArg₂ (· ⊗ ·) hA hB)).hom := by
      intro A A' B B' hA hB; subst hA; subst hB; simp
    rw [htensor_eq (FreeSpider.doubleRightDual_eq K n (Q.obj X)).symm
      (FreeSpider.doubleRightDual_eq K n (Q.obj Y)).symm]
    simp only [eqToIso.hom, eqToHom_trans]

/-! ### 5. Generators and universal property of `FreeSpider K n` -/

/-- Merge vertex $k^+ \otimes l^+ \to (k+l)^+$ in `FreeSpider K n`. -/
@[expose]
def FreeSpider.merge {K : Type u} [Field K] {n : ℕ}
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    FreeSpider.up K n k hk (by omega) ⊗ FreeSpider.up K n l hl (by omega) ⟶
      FreeSpider.up K n (k + l) (by omega) hkl :=
  (toFreeSpider K n).map (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))

/-- Split vertex $(k+l)^+ \to k^+ \otimes l^+$ in `FreeSpider K n`. -/
@[expose]
def FreeSpider.split {K : Type u} [Field K] {n : ℕ}
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    FreeSpider.up K n (k + l) (by omega) hkl ⟶
      FreeSpider.up K n k hk (by omega) ⊗ FreeSpider.up K n l hl (by omega) :=
  (toFreeSpider K n).map (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))

/-- Upward-to-downward left tag $k^+ \to (n-k)^-$ in `FreeSpider K n`. -/
@[expose]
def FreeSpider.tagUpL {K : Type u} [Field K] {n : ℕ}
    (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    FreeSpider.up K n k hk hkn ⟶ FreeSpider.down K n (n - k) (by omega) (by omega) :=
  (toFreeSpider K n).map (StrictSpider.mkHom (.gen (.tagUpL k hk hkn)))

/-- Downward-to-upward left tag $k^- \to (n-k)^+$ in `FreeSpider K n`. -/
@[expose]
def FreeSpider.tagDownL {K : Type u} [Field K] {n : ℕ}
    (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    FreeSpider.down K n k hk hkn ⟶ FreeSpider.up K n (n - k) (by omega) (by omega) :=
  (toFreeSpider K n).map (StrictSpider.mkHom (.gen (.tagDownL k hk hkn)))

/-- Upward-to-downward right tag $k^+ \to (n-k)^-$ (180°-rotation of `tagUpL (n - k)`). -/
@[expose]
def FreeSpider.tagUpR {K : Type u} [Field K] {n : ℕ}
    (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    FreeSpider.up K n k hk hkn ⟶ FreeSpider.down K n (n - k) (by omega) (by omega) :=
  (eqToIso (by
    -- Unfold `FreeSpider.up` and `(FreeSpider.down _)ᘁ` to `FreeSpider.ofList` strand lists.
    change FreeSpider.ofList K n [Strand.up k hk hkn] =
      FreeSpider.ofList K n (dualList [Strand.down (n - (n - k)) (by omega) (by omega)])
    simp [dualList, Strand.dual, StrandDir.flip, Strand.up, Strand.down,
      Nat.sub_sub_self hkn.le])).hom ≫
    rightAdjointMate (FreeSpider.tagUpL (K := K) (n := n) (n - k) (by omega) (by omega))

/-- Downward-to-upward right tag $k^- \to (n-k)^+$ (180°-rotation of `tagDownL (n - k)`). -/
@[expose]
def FreeSpider.tagDownR {K : Type u} [Field K] {n : ℕ}
    (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    FreeSpider.down K n k hk hkn ⟶ FreeSpider.up K n (n - k) (by omega) (by omega) :=
  (eqToIso (by
    -- Unfold `FreeSpider.down` and `(FreeSpider.up _)ᘁ` to `FreeSpider.ofList` strand lists.
    change FreeSpider.ofList K n [Strand.down k hk hkn] =
      FreeSpider.ofList K n (dualList [Strand.up (n - (n - k)) (by omega) (by omega)])
    simp [dualList, Strand.dual, StrandDir.flip, Strand.up, Strand.down,
      Nat.sub_sub_self hkn.le])).hom ≫
    rightAdjointMate (FreeSpider.tagDownL (K := K) (n := n) (n - k) (by omega) (by omega))

section FreeSpiderLift

variable {K : Type u} [Field K] {n : ℕ}
  {D : Type*} [Category* D] [Preadditive D] [Linear K D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [RigidCategory D] [PivotalCategory D]

/-- `d.toStrictFunctor` respects the pivotal congruence relation. -/
theorem pivotalIdeal_rel_map_eq (d : FreeSpiderData K n D)
    (X Y : StrictSpider K n) (f₁ f₂ : X ⟶ Y) (h : (pivotalIdeal K n).rel f₁ f₂) :
    d.toStrictFunctor.map f₁ = d.toStrictFunctor.map f₂ := by
  have hmem : f₁ - f₂ ∈ (pivotalIdeal K n).hom X Y :=
    (MorphismIdeal.rel_iff (pivotalIdeal K n).toMorphismIdeal).mp h
  have hz : d.toStrictFunctor.map (f₁ - f₂) = 0 :=
    map_eq_zero_of_mem_monoidalIdealOfGen (pivotalRelPred K n) d.toStrictFunctor
      (fun {_ _ _} ⟨g, hg⟩ ↦ hg ▸ d.toStrictFunctor_map_doubleRightDual g) hmem
  rw [Functor.map_sub, sub_eq_zero] at hz
  exact hz

/-- **Universal property of $\mathcal{FS}p(\mathrm{SL}_n)$**: any `FreeSpiderData K n D` into a
$K$-linear rigid pivotal category `D` extends to a $K$-linear strong monoidal pivotal functor
`FreeSpider K n ⥤ D`. -/
@[expose]
def FreeSpider.lift (d : FreeSpiderData K n D) : FreeSpider K n ⥤ D :=
  CategoryTheory.Quotient.lift (pivotalIdeal K n).rel d.toStrictFunctor
    (pivotalIdeal_rel_map_eq d)

instance FreeSpider.lift_additive (d : FreeSpiderData K n D) : (FreeSpider.lift d).Additive where
  map_add {X Y} {f g} := by
    obtain ⟨f, rfl⟩ := (toFreeSpider K n).map_surjective f
    obtain ⟨g, rfl⟩ := (toFreeSpider K n).map_surjective g
    rw [← (toFreeSpider K n).map_add]
    exact d.toStrictFunctor.map_add

instance FreeSpider.lift_linear (d : FreeSpiderData K n D) : (FreeSpider.lift d).Linear K where
  map_smul {X Y} f c := by
    obtain ⟨f, rfl⟩ := (toFreeSpider K n).map_surjective f
    rw [← (toFreeSpider K n).map_smul]
    exact d.toStrictFunctor.map_smul c f

instance FreeSpider.liftMonoidal (d : FreeSpiderData K n D) : (FreeSpider.lift d).Monoidal :=
  inferInstanceAs
    (CategoryTheory.Quotient.lift (pivotalIdeal K n).rel d.toStrictFunctor
      (pivotalIdeal_rel_map_eq d)).Monoidal

/-- `FreeSpider.lift d` is automatically a pivotal functor. -/
instance FreeSpider.lift_isPivotal (d : FreeSpiderData K n D) : (FreeSpider.lift d).IsPivotal := by
  rw [Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom]
  rintro ⟨X⟩
  have h := d.toStrictFunctor_mapDoubleRightDualIso X
  have hδ : ∀ Z : StrictSpider K n,
      ((FreeSpider.lift d).mapRightDualIso ((toFreeSpider K n).obj Z)).hom =
        (d.toStrictFunctor.mapRightDualIso Z).hom := fun Z ↦ by
    apply ExactPairing.rightHom_ext (X := (FreeSpider.lift d).obj ((toFreeSpider K n).obj Z))
    have hL := Functor.mapRightDualIso_hom_whiskerRight_evaluation
      (F := FreeSpider.lift d) ((toFreeSpider K n).obj Z)
    have hF := Functor.mapRightDualIso_hom_whiskerRight_evaluation
      (F := d.toStrictFunctor) Z
    rw [hL, MonoidalQuotient.evaluation_rightDual_obj]
    exact hF.symm
  have hδinv : ∀ Z : StrictSpider K n,
      ((FreeSpider.lift d).mapRightDualIso ((toFreeSpider K n).obj Z)).inv =
        (d.toStrictFunctor.mapRightDualIso Z).inv := fun Z ↦ by
    apply (cancel_epi ((FreeSpider.lift d).mapRightDualIso ((toFreeSpider K n).obj Z)).hom).mp
    rw [Iso.hom_inv_id, hδ Z]
    exact (d.toStrictFunctor.mapRightDualIso Z).hom_inv_id.symm
  have hκ : ((FreeSpider.lift d).mapDoubleRightDualIso ((toFreeSpider K n).obj X)).hom =
      (d.toStrictFunctor.mapDoubleRightDualIso X).hom := by
    rw [Functor.mapDoubleRightDualIso_hom, Functor.mapDoubleRightDualIso_hom]
    -- Identify `((toFreeSpider K n).obj X)ᘁ` with `(toFreeSpider K n).obj Xᘁ`.
    change ((FreeSpider.lift d).mapRightDualIso ((toFreeSpider K n).obj Xᘁ)).hom ≫
        rightAdjointMate ((FreeSpider.lift d).mapRightDualIso ((toFreeSpider K n).obj X)).inv = _
    rw [hδ Xᘁ, hδinv X]
    rfl
  have hlift_eq : ∀ {A B : FreeSpider K n} (h : A = B),
      (FreeSpider.lift d).map (eqToIso h).hom =
        (eqToIso (congrArg (FreeSpider.lift d).obj h)).hom := by
    intro A B h; subst h; simp
  have hφ : (FreeSpider.lift d).map (pivotalIsoApp ((toFreeSpider K n).obj X)).hom =
      (eqToIso (congrArg d.toStrictFunctor.obj (StrictSpider.doubleRightDual_eq X).symm)).hom := by
    have hp : (pivotalIsoApp ((toFreeSpider K n).obj X)).hom =
        (eqToIso (FreeSpider.doubleRightDual_eq K n ((toFreeSpider K n).obj X)).symm).hom := by
      rw [← pivotalIso_hom_app]
      rfl
    rw [hp, hlift_eq]; rfl
  -- Unfold `FreeSpider.lift d` on `(toFreeSpider K n).obj X` to apply `hφ` and `hκ`.
  change (FreeSpider.lift d).map (pivotalIsoApp ((toFreeSpider K n).obj X)).hom ≫
      ((FreeSpider.lift d).mapDoubleRightDualIso ((toFreeSpider K n).obj X)).hom =
    (pivotalIsoApp (d.toStrictFunctor.obj X)).hom
  rw [hφ, hκ]
  exact h

end FreeSpiderLift

end FreeSpiderDef

end Papers.arxiv_1210_6437
