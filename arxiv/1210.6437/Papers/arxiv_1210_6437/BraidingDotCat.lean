/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.BraidingDotWhisker
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The Category $\dot{U}^n(\mathfrak{gl}_\bullet)$

Formalizes the category $\dot{U}^n(\mathfrak{gl}_\bullet) = \bigoplus_{m \ge 0}
\dot{U}^n(\mathfrak{gl}_m)$ from §6.1 of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`), over an arbitrary field $K$ and
parameter $q \in K$.

- Objects (`DotUqGlBullet K q n`) are $n$-bounded weights $\underline{k} \in \mathbb{Z}^m$ of any
  length $m$.
- A morphism (`DotUqGlBullet.Hom`) is either a morphism of $\dot{U}^n(\mathfrak{gl}_m)$ between
  two weights of the same length $m$ (`Hom.of`), or the unique morphism between two weights of
  different lengths (`Hom.zero`).
- `DotUqGlBullet.divE i r X Y` and `DotUqGlBullet.divF i r X Y` are the generators
  $E_i^{(r)} \mathbf{1}_X, F_i^{(r)} \mathbf{1}_X : X \to Y$, defined for every index
  $i \in \mathbb{N}$ and every pair of objects, and zero unless $X$ and $Y$ have the same length
  $m$, $i + 1 < m$ and $Y = X \pm r \alpha_i$.
- `DotUqGlBullet.naturality_of_generators`: a family of morphisms between two $K$-linear functors
  out of $\dot{U}^n(\mathfrak{gl}_\bullet)$ is natural as soon as it is natural with respect to
  the generators.

- `DotUqGlBullet.isoOfEq h` is the identification of two equal objects. The associator and the
  unitors of the monoidal structure are of this form.

Transport along an equality of lengths occurs only in `DotUqGlBullet.Hom.ofFamily`, which
extends a family of morphisms of the categories $\dot{U}^n(\mathfrak{gl}_m)$ by zero, and in
`DotUqGlBullet.isoOfEq`.

This is the underlying category of the source of the braided monoidal functor $\Phi_\bullet^n$ of
Theorem 6.2.1; its monoidal structure is in `BraidingDotMonoidal` and its braiding in
`BraidingDot`.
-/

public noncomputable section

open CategoryTheory
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

variable {K : Type u} [Field K]

/-- Objects of $\dot{U}^n(\mathfrak{gl}_\bullet) = \bigoplus_{m \ge 0} \dot{U}^n(\mathfrak{gl}_m)$
(`arXiv:1210.6437v4`, §6.1): $n$-bounded weights $\underline{k} = (k_1, \dots, k_m)$ of any
length $m$. -/
structure DotUqGlBullet (K : Type u) [Field K] (q : K) (n : ℕ) where
  /-- The number $m$ of entries of the weight. -/
  len : ℕ
  /-- The weight $\underline{k} \in \mathbb{Z}^m$. -/
  weight : GlWeight len
  isNBounded : IsNBounded n weight

namespace DotUqGlBullet

variable {q : K} {n : ℕ}

/-- Two objects of $\dot{U}^n(\mathfrak{gl}_\bullet)$ are equal if they have the same length and
the same entries. -/
theorem ext_of_apply {X Y : DotUqGlBullet K q n} (hlen : X.len = Y.len)
    (hw : ∀ i, X.weight i = Y.weight (Fin.cast hlen i)) : X = Y := by
  obtain ⟨m, k, hk⟩ := X
  obtain ⟨m', l, hl⟩ := Y
  obtain rfl : m = m' := hlen
  obtain rfl : k = l := funext hw
  rfl

/-- Morphisms of $\dot{U}^n(\mathfrak{gl}_\bullet)$ (`arXiv:1210.6437v4`, §6.1): the morphisms of
$\dot{U}^n(\mathfrak{gl}_m)$ between two weights of the same length $m$, and a single morphism
between two weights of different lengths. -/
inductive Hom : DotUqGlBullet K q n → DotUqGlBullet K q n → Type u
  /-- A morphism of $\dot{U}^n(\mathfrak{gl}_m)$, as a morphism of
  $\dot{U}^n(\mathfrak{gl}_\bullet)$. -/
  | of {m : ℕ} {k l : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l)
      (f : dotTruncObj (K := K) (q := q) m n k ⟶ dotTruncObj m n l) : Hom ⟨m, k, hk⟩ ⟨m, l, hl⟩
  /-- The morphism between two weights of different lengths. -/
  | zero {X Y : DotUqGlBullet K q n} (h : X.len ≠ Y.len) : Hom X Y

namespace Hom

/-- The extension by zero of a family of morphisms $\varphi_{\underline{k}, \underline{l}} :
\underline{k} \to \underline{l}$ of the categories $\dot{U}^n(\mathfrak{gl}_m)$, defined for all
pairs of weights of the same length, to a family of morphisms $X \to Y$ of
$\dot{U}^n(\mathfrak{gl}_\bullet)$ defined for all pairs of objects. This is the only definition
that transports along an equality of lengths. -/
@[expose] def ofFamily
    (φ : ∀ {m : ℕ} (k l : GlWeight m), dotTruncObj (K := K) (q := q) m n k ⟶ dotTruncObj m n l) :
    ∀ X Y : DotUqGlBullet K q n, Hom X Y
  | ⟨m, k, hk⟩, ⟨m', l, hl⟩ =>
    if h : m = m' then
      match m', h, l, hl with
      | _, rfl, l, hl => of hk hl (φ k l)
    else zero h

/-- Between two weights of the same length, the extension by zero `ofFamily φ` is the member of
the family $\varphi$. -/
theorem ofFamily_of
    (φ : ∀ {m : ℕ} (k l : GlWeight m), dotTruncObj (K := K) (q := q) m n k ⟶ dotTruncObj m n l)
    {m : ℕ} {k l : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l) :
    ofFamily φ ⟨m, k, hk⟩ ⟨m, l, hl⟩ = of hk hl (φ k l) := by
  simp [ofFamily]

/-- The zero morphism between two objects of $\dot{U}^n(\mathfrak{gl}_\bullet)$. -/
instance instZero (X Y : DotUqGlBullet K q n) : Zero (Hom X Y) := ⟨ofFamily (fun _ _ ↦ 0) X Y⟩

/-- The zero morphism of $\dot{U}^n(\mathfrak{gl}_m)$ is the zero morphism of
$\dot{U}^n(\mathfrak{gl}_\bullet)$. -/
theorem of_zero {m : ℕ} {k l : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l) :
    of (q := q) hk hl 0 = 0 :=
  (ofFamily_of (fun _ _ ↦ 0) hk hl).symm

/-- The morphism between two weights of different lengths is the zero morphism. -/
theorem zero_eq {X Y : DotUqGlBullet K q n} (h : X.len ≠ Y.len) : zero h = 0 := by
  obtain ⟨m, k, hk⟩ := X
  obtain ⟨m', l, hl⟩ := Y
  exact (dite_eq_right h).symm

/-- A morphism between two objects of different lengths is zero. -/
theorem eq_zero_of_len_ne {X Y : DotUqGlBullet K q n} (h : X.len ≠ Y.len) (f : Hom X Y) :
    f = 0 := by
  cases f with
  | of hk hl f => exact absurd rfl h
  | zero h' => exact zero_eq h'

/-- The underlying morphism of $\dot{U}^n(\mathfrak{gl}_m)$ of a morphism between two weights of
the same length $m$. -/
@[expose] def toTrunc {m : ℕ} {k l : GlWeight m} {hk : IsNBounded n k} {hl : IsNBounded n l} :
    Hom (q := q) ⟨m, k, hk⟩ ⟨m, l, hl⟩ →
      (dotTruncObj (K := K) (q := q) m n k ⟶ dotTruncObj m n l)
  | of _ _ f => f
  | zero _ => 0

/-- The underlying morphism of `of hk hl f` is `f`. -/
@[simp]
theorem toTrunc_of {m : ℕ} {k l : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l)
    (f : dotTruncObj (K := K) (q := q) m n k ⟶ dotTruncObj m n l) :
    (of hk hl f).toTrunc = f :=
  rfl

/-- A morphism between two weights of the same length $m$ is determined by its underlying
morphism of $\dot{U}^n(\mathfrak{gl}_m)$. -/
theorem of_toTrunc {m : ℕ} {k l : GlWeight m} {hk : IsNBounded n k} {hl : IsNBounded n l}
    (f : Hom (q := q) ⟨m, k, hk⟩ ⟨m, l, hl⟩) : of hk hl f.toTrunc = f := by
  cases f with
  | of _ _ f => rfl
  | zero h => exact absurd rfl h

/-- The inclusion of the morphisms of $\dot{U}^n(\mathfrak{gl}_m)$ into the morphisms of
$\dot{U}^n(\mathfrak{gl}_\bullet)$ is injective. -/
theorem of_injective {m : ℕ} {k l : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l) :
    Function.Injective (of (q := q) hk hl) :=
  fun f g h ↦ by simpa only [toTrunc_of] using congrArg toTrunc h

/-- Composition of morphisms of $\dot{U}^n(\mathfrak{gl}_\bullet)$. -/
@[expose] def comp : ∀ {X Y Z : DotUqGlBullet K q n}, Hom X Y → Hom Y Z → Hom X Z
  | _, _, _, of hk _ f, of _ hl g => of hk hl (f ≫ g)
  | _, _, _, of _ _ _, zero _ => 0
  | _, _, _, zero _, _ => 0

/-- Composition with the zero morphism on the left is zero. -/
theorem zero_comp {X Y Z : DotUqGlBullet K q n} (g : Hom Y Z) : comp (0 : Hom X Y) g = 0 := by
  by_cases h : X.len = Y.len
  · obtain ⟨m, k, hk⟩ := X
    obtain ⟨m', l, hl⟩ := Y
    obtain rfl : m = m' := h
    rw [← of_zero hk hl]
    cases g with
    | of _ hp g => exact (congrArg (of hk hp) Limits.zero_comp).trans (of_zero hk hp)
    | zero h' => rfl
  · rw [← zero_eq h]
    cases g <;> rfl

/-- Composition with the zero morphism on the right is zero. -/
theorem comp_zero {X Y Z : DotUqGlBullet K q n} (f : Hom X Y) : comp f (0 : Hom Y Z) = 0 := by
  cases f with
  | zero h => rfl
  | @of m _ _ hk hl f =>
    by_cases h : m = Z.len
    · obtain ⟨m', p, hp⟩ := Z
      obtain rfl : m = m' := h
      rw [← of_zero hl hp]
      exact (congrArg (of hk hp) Limits.comp_zero).trans (of_zero hk hp)
    · rw [← zero_eq (X := ⟨m, _, hl⟩) h]
      rfl

/-- The sum of two morphisms of $\dot{U}^n(\mathfrak{gl}_\bullet)$. -/
@[expose] def add : ∀ {X Y : DotUqGlBullet K q n}, Hom X Y → Hom X Y → Hom X Y
  | _, _, of hk hl f, g => of hk hl (f + g.toTrunc)
  | _, _, zero h, _ => zero h

/-- The negative of a morphism of $\dot{U}^n(\mathfrak{gl}_\bullet)$. -/
@[expose] def neg : ∀ {X Y : DotUqGlBullet K q n}, Hom X Y → Hom X Y
  | _, _, of hk hl f => of hk hl (-f)
  | _, _, zero h => zero h

/-- A scalar multiple of a morphism of $\dot{U}^n(\mathfrak{gl}_\bullet)$. -/
@[expose] def smul (c : K) : ∀ {X Y : DotUqGlBullet K q n}, Hom X Y → Hom X Y
  | _, _, of hk hl f => of hk hl (c • f)
  | _, _, zero h => zero h

/-- Addition of morphisms of $\dot{U}^n(\mathfrak{gl}_\bullet)$. -/
instance instAdd (X Y : DotUqGlBullet K q n) : Add (Hom X Y) := ⟨add⟩

/-- Negation of morphisms of $\dot{U}^n(\mathfrak{gl}_\bullet)$. -/
instance instNeg (X Y : DotUqGlBullet K q n) : Neg (Hom X Y) := ⟨neg⟩

/-- Scalar multiplication of morphisms of $\dot{U}^n(\mathfrak{gl}_\bullet)$. -/
instance instSMul (X Y : DotUqGlBullet K q n) : SMul K (Hom X Y) := ⟨fun c f ↦ smul c f⟩

/-- Every morphism between two weights of the same length comes from
$\dot{U}^n(\mathfrak{gl}_m)$. -/
theorem exists_of {m : ℕ} {k l : GlWeight m} {hk : IsNBounded n k} {hl : IsNBounded n l}
    (f : Hom (q := q) ⟨m, k, hk⟩ ⟨m, l, hl⟩) : ∃ g, f = of hk hl g :=
  ⟨f.toTrunc, (of_toTrunc f).symm⟩

/-- The morphisms between two objects of $\dot{U}^n(\mathfrak{gl}_\bullet)$ form an abelian
group. -/
instance instAddCommGroup (X Y : DotUqGlBullet K q n) : AddCommGroup (Hom X Y) :=
  { AddGroup.ofLeftAxioms (G := Hom X Y)
      (fun a b c ↦ by
        cases a with
        | zero h => rfl
        | of hk hl a =>
          obtain ⟨b, rfl⟩ := exists_of b
          obtain ⟨c, rfl⟩ := exists_of c
          exact congrArg (of hk hl) (add_assoc a b c))
      (fun a ↦ by
        cases a with
        | zero h => rw [← zero_eq h]; rfl
        | of hk hl a => rw [← of_zero hk hl]; exact congrArg (of hk hl) (zero_add a))
      (fun a ↦ by
        cases a with
        | zero h => rw [← zero_eq h]; rfl
        | of hk hl a =>
          rw [← of_zero hk hl]; exact congrArg (of hk hl) (neg_add_cancel a)) with
    add_comm := fun a b ↦ by
      cases a with
      | zero h => rw [eq_zero_of_len_ne h b, ← zero_eq h]
      | of hk hl a =>
        obtain ⟨b, rfl⟩ := exists_of b
        exact congrArg (of hk hl) (add_comm a b) }

/-- The morphisms between two objects of $\dot{U}^n(\mathfrak{gl}_\bullet)$ form a $K$-module. -/
instance instModule (X Y : DotUqGlBullet K q n) : Module K (Hom X Y) where
  one_smul a := by
    cases a with
    | zero h => rfl
    | of hk hl a => exact congrArg (of hk hl) (one_smul K a)
  mul_smul c d a := by
    cases a with
    | zero h => rfl
    | of hk hl a => exact congrArg (of hk hl) (mul_smul c d a)
  smul_zero c := by
    by_cases h : X.len = Y.len
    · obtain ⟨m, k, hk⟩ := X
      obtain ⟨m', l, hl⟩ := Y
      obtain rfl : m = m' := h
      rw [← of_zero hk hl]
      exact congrArg (of hk hl) (smul_zero c)
    · exact eq_zero_of_len_ne h _
  smul_add c a b := by
    cases a with
    | zero h => rfl
    | of hk hl a =>
      obtain ⟨b, rfl⟩ := exists_of b
      exact congrArg (of hk hl) (smul_add c a b)
  add_smul c d a := by
    cases a with
    | zero h => rfl
    | of hk hl a => exact congrArg (of hk hl) (add_smul c d a)
  zero_smul a := by
    cases a with
    | zero h => exact zero_eq h
    | of hk hl a => rw [← of_zero hk hl]; exact congrArg (of hk hl) (zero_smul K a)

/-- Composition is additive in the first morphism. -/
theorem add_comp {X Y Z : DotUqGlBullet K q n} (f f' : Hom X Y) (g : Hom Y Z) :
    comp (f + f') g = comp f g + comp f' g := by
  cases f with
  | zero h =>
    obtain rfl := eq_zero_of_len_ne h f'
    rw [zero_eq h, add_zero, zero_comp, add_zero]
  | of hk hl f =>
    obtain ⟨f', rfl⟩ := exists_of f'
    cases g with
    | zero h => exact (add_zero 0).symm
    | of _ hp g => exact congrArg (of hk hp) (Preadditive.add_comp _ _ _ f f' g)

/-- Composition is additive in the second morphism. -/
theorem comp_add {X Y Z : DotUqGlBullet K q n} (f : Hom X Y) (g g' : Hom Y Z) :
    comp f (g + g') = comp f g + comp f g' := by
  cases g with
  | zero h =>
    obtain rfl := eq_zero_of_len_ne h g'
    rw [zero_eq h, add_zero, comp_zero, add_zero]
  | of hl hp g =>
    obtain ⟨g', rfl⟩ := exists_of g'
    cases f with
    | zero h => exact (add_zero 0).symm
    | of hk _ f => exact congrArg (of hk hp) (Preadditive.comp_add _ _ _ f g g')

/-- Composition is $K$-linear in the first morphism. -/
theorem smul_comp {X Y Z : DotUqGlBullet K q n} (c : K) (f : Hom X Y) (g : Hom Y Z) :
    comp (c • f) g = c • comp f g := by
  cases f with
  | zero h => rw [zero_eq h, smul_zero, zero_comp, smul_zero]
  | of hk hl f =>
    cases g with
    | zero h => exact (smul_zero c).symm
    | of _ hp g => exact congrArg (of hk hp) (Linear.smul_comp _ _ _ c f g)

/-- Composition is $K$-linear in the second morphism. -/
theorem comp_smul {X Y Z : DotUqGlBullet K q n} (f : Hom X Y) (c : K) (g : Hom Y Z) :
    comp f (c • g) = c • comp f g := by
  cases g with
  | zero h => rw [zero_eq h, smul_zero, comp_zero, smul_zero]
  | of hl hp g =>
    cases f with
    | zero h => exact (smul_zero c).symm
    | of hk _ f => exact congrArg (of hk hp) (Linear.comp_smul _ _ _ f c g)

end Hom

/-- The category $\dot{U}^n(\mathfrak{gl}_\bullet)$ (`arXiv:1210.6437v4`, §6.1). -/
instance instCategory (q : K) (n : ℕ) : Category.{u} (DotUqGlBullet K q n) where
  Hom := Hom
  id X := Hom.of X.isNBounded X.isNBounded (𝟙 _)
  comp := Hom.comp
  id_comp f := by
    cases f with
    | zero h => exact Hom.zero_eq h ▸ Hom.comp_zero _
    | of hk hl f => exact congrArg (Hom.of hk hl) (Category.id_comp f)
  comp_id f := by
    cases f with
    | zero h => exact (Hom.zero_eq h).symm
    | of hk hl f => exact congrArg (Hom.of hk hl) (Category.comp_id f)
  assoc f g h := by
    cases f with
    | zero h₁ => exact Hom.zero_comp h
    | of hk hl f =>
      cases g with
      | zero h₂ =>
        have e : (Hom.zero h₂).comp h = 0 := by cases h <;> rfl
        exact (Hom.zero_comp h).trans (e ▸ (Hom.comp_zero _).symm)
      | of _ hp g =>
        cases h with
        | zero h₃ => exact (Hom.comp_zero _).symm
        | of _ hr h => exact congrArg (Hom.of hk hr) (Category.assoc f g h)

/-- The category $\dot{U}^n(\mathfrak{gl}_\bullet)$ is preadditive. -/
instance instPreadditive (q : K) (n : ℕ) : Preadditive (DotUqGlBullet K q n) where
  homGroup X Y := Hom.instAddCommGroup X Y
  add_comp _ _ _ f f' g := Hom.add_comp f f' g
  comp_add _ _ _ f g g' := Hom.comp_add f g g'

/-- The category $\dot{U}^n(\mathfrak{gl}_\bullet)$ is $K$-linear. -/
instance instLinear (q : K) (n : ℕ) : Linear K (DotUqGlBullet K q n) where
  homModule X Y := Hom.instModule X Y
  smul_comp _ _ _ c f g := Hom.smul_comp c f g
  comp_smul _ _ _ f c g := Hom.comp_smul f c g

/-- A morphism of $\dot{U}^n(\mathfrak{gl}_m)$ between $n$-bounded weights, as a morphism of
$\dot{U}^n(\mathfrak{gl}_\bullet)$. -/
abbrev homOf {m : ℕ} {k l : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l)
    (f : dotTruncObj (K := K) (q := q) m n k ⟶ dotTruncObj m n l) :
    (⟨m, k, hk⟩ : DotUqGlBullet K q n) ⟶ ⟨m, l, hl⟩ :=
  Hom.of hk hl f

/-- The inclusion of $\dot{U}^n(\mathfrak{gl}_m)$ into $\dot{U}^n(\mathfrak{gl}_\bullet)$
preserves composition. -/
theorem homOf_comp {m : ℕ} {k l p : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l)
    (hp : IsNBounded n p) (f : dotTruncObj (K := K) (q := q) m n k ⟶ dotTruncObj m n l)
    (g : dotTruncObj m n l ⟶ dotTruncObj m n p) :
    homOf hk hp (f ≫ g) = homOf hk hl f ≫ homOf hl hp g :=
  rfl

/-- The inclusion of $\dot{U}^n(\mathfrak{gl}_m)$ into $\dot{U}^n(\mathfrak{gl}_\bullet)$
preserves identities. -/
theorem homOf_id {m : ℕ} {k : GlWeight m} (hk : IsNBounded n k) :
    homOf hk hk (𝟙 (dotTruncObj (K := K) (q := q) m n k)) = 𝟙 _ :=
  rfl

/-- The inclusion of $\dot{U}^n(\mathfrak{gl}_m)$ into $\dot{U}^n(\mathfrak{gl}_\bullet)$
preserves zero morphisms. -/
theorem homOf_zero {m : ℕ} {k l : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l) :
    homOf (q := q) hk hl 0 = 0 :=
  Hom.of_zero hk hl

/-- The inclusion of $\dot{U}^n(\mathfrak{gl}_m)$ into $\dot{U}^n(\mathfrak{gl}_\bullet)$ is
additive. -/
theorem homOf_add {m : ℕ} {k l : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l)
    (f g : dotTruncObj (K := K) (q := q) m n k ⟶ dotTruncObj m n l) :
    homOf hk hl (f + g) = homOf hk hl f + homOf hk hl g :=
  rfl

/-- The inclusion of $\dot{U}^n(\mathfrak{gl}_m)$ into $\dot{U}^n(\mathfrak{gl}_\bullet)$ is
$K$-linear. -/
theorem homOf_smul {m : ℕ} {k l : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l) (c : K)
    (f : dotTruncObj (K := K) (q := q) m n k ⟶ dotTruncObj m n l) :
    homOf hk hl (c • f) = c • homOf hk hl f :=
  rfl

/-- A morphism between two objects of different lengths is zero. -/
theorem eq_zero_of_len_ne {X Y : DotUqGlBullet K q n} (h : X.len ≠ Y.len) (f : X ⟶ Y) : f = 0 :=
  Hom.eq_zero_of_len_ne h f

/-! ### Identifications of equal objects -/

/-- The identification of two equal objects of $\dot{U}^n(\mathfrak{gl}_\bullet)$: two weights
with the same length and the same entries (`DotUqGlBullet.ext_of_apply`). The associator and the
unitors of $\dot{U}^n(\mathfrak{gl}_\bullet)$ are of this form, since concatenation of weights is
strictly associative and unital (`arXiv:1210.6437v4`, §6.1). -/
def isoOfEq {X Y : DotUqGlBullet K q n} (h : X = Y) : X ≅ Y :=
  eqToIso h

/-- The identification of an object with itself is the identity. -/
@[simp]
theorem isoOfEq_refl (X : DotUqGlBullet K q n) (h : X = X) : isoOfEq h = Iso.refl X := by
  simp [isoOfEq]

/-- The inverse of the identification of $X$ with $Y$ is the identification of $Y$ with $X$. -/
@[simp]
theorem isoOfEq_symm {X Y : DotUqGlBullet K q n} (h : X = Y) :
    (isoOfEq h).symm = isoOfEq h.symm := by
  subst h
  simp

/-- The inverse of the identification of $X$ with $Y$ is the identification of $Y$ with $X$. -/
theorem isoOfEq_inv {X Y : DotUqGlBullet K q n} (h : X = Y) :
    (isoOfEq h).inv = (isoOfEq h.symm).hom :=
  congrArg Iso.hom (isoOfEq_symm h)

/-- Identifications of equal objects compose. -/
@[simp]
theorem isoOfEq_trans {X Y Z : DotUqGlBullet K q n} (h : X = Y) (h' : Y = Z) :
    isoOfEq h ≪≫ isoOfEq h' = isoOfEq (h.trans h') := by
  subst h h'
  simp

/-- Identifications of equal objects compose. -/
@[reassoc (attr := simp)]
theorem isoOfEq_hom_comp_isoOfEq_hom {X Y Z : DotUqGlBullet K q n} (h : X = Y) (h' : Y = Z) :
    (isoOfEq h).hom ≫ (isoOfEq h').hom = (isoOfEq (h.trans h')).hom :=
  congrArg Iso.hom (isoOfEq_trans h h')

/-! ### Generators -/

/-- The generator $E_i^{(r)} \mathbf{1}_X : X \to Y$ of $\dot{U}^n(\mathfrak{gl}_\bullet)$, for
any $i \in \mathbb{N}$ and any pair of objects. It is zero unless $X$ and $Y$ have the same length
$m$, $i + 1 < m$ and $Y = X + r\alpha_i$. -/
def divE (i r : ℕ) (X Y : DotUqGlBullet K q n) : X ⟶ Y :=
  Hom.ofFamily
    (fun {m} k l ↦ if h : i + 1 < m then DotUqGlTrunc.divE ⟨i, by omega⟩ r k l else 0) X Y

/-- The generator $F_i^{(r)} \mathbf{1}_X : X \to Y$ of $\dot{U}^n(\mathfrak{gl}_\bullet)$, for
any $i \in \mathbb{N}$ and any pair of objects. It is zero unless $X$ and $Y$ have the same length
$m$, $i + 1 < m$ and $Y = X - r\alpha_i$. -/
def divF (i r : ℕ) (X Y : DotUqGlBullet K q n) : X ⟶ Y :=
  Hom.ofFamily
    (fun {m} k l ↦ if h : i + 1 < m then DotUqGlTrunc.divF ⟨i, by omega⟩ r k l else 0) X Y

/-- Between two weights of the same length $m$ and for $i + 1 < m$, the generator
$E_i^{(r)} \mathbf{1}_X$ of $\dot{U}^n(\mathfrak{gl}_\bullet)$ is the generator of
$\dot{U}^n(\mathfrak{gl}_m)$. -/
theorem divE_of {i r m : ℕ} (hi : i + 1 < m) {k l : GlWeight m} (hk : IsNBounded n k)
    (hl : IsNBounded n l) :
    divE (q := q) i r ⟨m, k, hk⟩ ⟨m, l, hl⟩ =
      homOf hk hl (DotUqGlTrunc.divE ⟨i, by omega⟩ r k l) := by
  rw [divE, Hom.ofFamily_of, dite_eq_left hi]

/-- Between two weights of the same length $m$ and for $i + 1 < m$, the generator
$F_i^{(r)} \mathbf{1}_X$ of $\dot{U}^n(\mathfrak{gl}_\bullet)$ is the generator of
$\dot{U}^n(\mathfrak{gl}_m)$. -/
theorem divF_of {i r m : ℕ} (hi : i + 1 < m) {k l : GlWeight m} (hk : IsNBounded n k)
    (hl : IsNBounded n l) :
    divF (q := q) i r ⟨m, k, hk⟩ ⟨m, l, hl⟩ =
      homOf hk hl (DotUqGlTrunc.divF ⟨i, by omega⟩ r k l) := by
  rw [divF, Hom.ofFamily_of, dite_eq_left hi]

/-- The generators $E_i^{(r)}$ commute with the identifications of equal objects. -/
theorem divE_comp_isoOfEq_hom (i r : ℕ) {X Y X' Y' : DotUqGlBullet K q n} (hX : X = X')
    (hY : Y = Y') : divE i r X Y ≫ (isoOfEq hY).hom = (isoOfEq hX).hom ≫ divE i r X' Y' := by
  subst hX hY
  simp

/-- The generators $F_i^{(r)}$ commute with the identifications of equal objects. -/
theorem divF_comp_isoOfEq_hom (i r : ℕ) {X Y X' Y' : DotUqGlBullet K q n} (hX : X = X')
    (hY : Y = Y') : divF i r X Y ≫ (isoOfEq hY).hom = (isoOfEq hX).hom ≫ divF i r X' Y' := by
  subst hX hY
  simp

/-- A family of morphisms between two $K$-linear functors out of
$\dot{U}^n(\mathfrak{gl}_\bullet)$ is natural as soon as it is natural with respect to the
generators $E_i^{(r)} \mathbf{1}_X$ and $F_i^{(r)} \mathbf{1}_X$. -/
theorem naturality_of_generators {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (G H : DotUqGlBullet K q n ⥤ D) [G.Additive] [H.Additive] [G.Linear K] [H.Linear K]
    (β : ∀ X, G.obj X ⟶ H.obj X)
    (hE : ∀ (i r : ℕ) (X Y : DotUqGlBullet K q n), i + 1 < X.len →
      G.map (divE i r X Y) ≫ β Y = β X ≫ H.map (divE i r X Y))
    (hF : ∀ (i r : ℕ) (X Y : DotUqGlBullet K q n), i + 1 < X.len →
      G.map (divF i r X Y) ≫ β Y = β X ≫ H.map (divF i r X Y))
    {X Y : DotUqGlBullet K q n} (f : X ⟶ Y) : G.map f ≫ β Y = β X ≫ H.map f := by
  cases f with
  | zero h =>
    rw [Hom.zero_eq h]
    exact (congrArg (· ≫ β Y) (G.map_zero X Y)).trans
      (Limits.zero_comp.trans ((congrArg (β X ≫ ·) (H.map_zero X Y)).trans Limits.comp_zero).symm)
  | @of m k l hk hl f =>
    refine dotTrunc_hom_ind (q := q) (n := n)
      (fun {A B} g ↦ ∀ (hA : IsNBounded n (dotTruncWeight A))
        (hB : IsNBounded n (dotTruncWeight B)),
        G.map (homOf hA hB g) ≫ β _ = β _ ≫ H.map (homOf hA hB g)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ f hk hl
    · intro A B hA hB
      rw [homOf_zero, G.map_zero, H.map_zero, Limits.zero_comp, Limits.comp_zero]
    · intro A B f g hf hg hA hB
      rw [homOf_add, G.map_add, H.map_add, Preadditive.add_comp, Preadditive.comp_add,
        hf hA hB, hg hA hB]
    · intro A B c f hf hA hB
      rw [homOf_smul, G.map_smul, H.map_smul, Linear.smul_comp, Linear.comp_smul, hf hA hB]
    · intro k hA hB
      have e : homOf hA hB (𝟙 (dotTruncObj (K := K) (q := q) m n k)) = 𝟙 _ := homOf_id hA
      rw [e, G.map_id, H.map_id, Category.id_comp, Category.comp_id]
    · intro A B C f g hf hg hA hC
      by_cases hB : IsNBounded n (dotTruncWeight B)
      · rw [homOf_comp hA hB hC, G.map_comp, H.map_comp, Category.assoc, hg hB hC,
          ← Category.assoc, hf hA hB, Category.assoc]
      · obtain rfl : f = 0 := DotUqGlTrunc.hom_eq_zero_of_not_isNBounded_right hB f
        rw [Limits.zero_comp, homOf_zero, G.map_zero, H.map_zero, Limits.zero_comp,
          Limits.comp_zero]
    · intro i r k hA hB
      have h := hE i.val r ⟨m, k, hA⟩ ⟨m, _, hB⟩ (by have := i.isLt; dsimp only; omega)
      rwa [divE_of (by have := i.isLt; omega)] at h
    · intro i r k hA hB
      have h := hF i.val r ⟨m, k, hA⟩ ⟨m, _, hB⟩ (by have := i.isLt; dsimp only; omega)
      rwa [divF_of (by have := i.isLt; omega)] at h

end DotUqGlBullet

end Papers.arxiv_1210_6437
