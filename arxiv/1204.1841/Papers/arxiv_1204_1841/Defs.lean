module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaofei Qi, Jinchuan Hou, "Strong skew
   commutativity preserving maps on von Neumann algebras", arXiv:1204.1841,
   https://arxiv.org/abs/1204.1841, DOI: https://doi.org/10.1016/j.jmaa.2012.07.036. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.Center
public import Mathlib.Algebra.Star.Center
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Algebra.Star.StarProjection

import Mathlib.Tactic.Abel

/-!
# Shared Definitions for Strong Skew Commutativity Preserving Maps

Shared definitions and elementary algebraic API for Qi and Hou's characterization of strong skew
commutativity preserving maps on prime `*`-rings, prime `*`-algebras of the second kind, and von
Neumann algebras (`arXiv:1204.1841`, Sections 1–3).

## Main declarations

* `Papers.arxiv_1204_1841.skewLie`: skew Lie product `a * b - b * star a`.
* `Papers.arxiv_1204_1841.IsStrongSkewCommPreserving`: map preserving `skewLie`.
* `Papers.arxiv_1204_1841.centralSelfAdjoint`: central symmetric locus `Z_S(R)`.
* `Papers.arxiv_1204_1841.IsFirstKindOver`, `Papers.arxiv_1204_1841.IsSecondKindOver`:
  first- and second-kind involutions on a unital `*`-algebra over a field.
* `Papers.arxiv_1204_1841.peirceBlock`: Peirce corner `{x : R | p * x * q = x}` and standard
  Peirce decomposition identities.

## Source correspondence

* `main.tex`:
  * Section 1 (`L53-54`, `L87-91`, `L115-131`): `skewLie`, `IsStrongSkewCommPreserving`,
    `centralSelfAdjoint`, `IsFirstKindOver`, `IsSecondKindOver`.
  * Section 2 (`L250-259`, `L268-269`) and Section 3 (`L576-580`, `L596-597`):
    `peirceBlock`, `peirce_decomp`, `skewLie_proj_triple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1204_1841

section SkewLie

/-- The skew Lie product `[a, b]_* = a * b - b * star a` on a `*`-ring. -/
def skewLie {R : Type*} [Mul R] [Sub R] [Star R] (a b : R) : R :=
  a * b - b * star a

/-- Definitional unfolding of `skewLie`. -/
theorem skewLie_def {R : Type*} [Mul R] [Sub R] [Star R] (a b : R) :
    skewLie a b = a * b - b * star a := by rfl

/-- Pointwise evaluation of `skewLie`. -/
@[simp]
theorem skewLie_apply {R : Type*} [Mul R] [Sub R] [Star R] (a b : R) :
    skewLie a b = a * b - b * star a := by rfl

theorem skewLie_zero_left {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] (b : R) :
    skewLie 0 b = 0 := by
  simp

theorem skewLie_zero_right {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] (a : R) :
    skewLie a 0 = 0 := by
  simp

theorem skewLie_add_left {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] (a₁ a₂ b : R) :
    skewLie (a₁ + a₂) b = skewLie a₁ b + skewLie a₂ b := by
  simp only [skewLie_def, add_mul, star_add, mul_add]
  abel

theorem skewLie_sub_left {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] (a₁ a₂ b : R) :
    skewLie (a₁ - a₂) b = skewLie a₁ b - skewLie a₂ b := by
  simp only [skewLie_def, sub_mul, star_sub, mul_sub]
  abel

theorem skewLie_add_right {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] (a b₁ b₂ : R) :
    skewLie a (b₁ + b₂) = skewLie a b₁ + skewLie a b₂ := by
  simp only [skewLie_def, mul_add, add_mul]
  abel

theorem skewLie_sub_right {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] (a b₁ b₂ : R) :
    skewLie a (b₁ - b₂) = skewLie a b₁ - skewLie a b₂ := by
  simp only [skewLie_def, mul_sub, sub_mul]
  abel

/-- A map `φ : R → R` is **strong skew commutativity preserving** (SSCP) if it preserves the
skew Lie product: `φ a * φ b - φ b * star (φ a) = a * b - b * star a` for all `a, b : R`. -/
def IsStrongSkewCommPreserving {R : Type*} [Mul R] [Sub R] [Star R] (φ : R → R) : Prop :=
  ∀ a b : R, skewLie (φ a) (φ b) = skewLie a b

/-- Definitional unfolding of `IsStrongSkewCommPreserving`. -/
theorem isStrongSkewCommPreserving_def {R : Type*} [Mul R] [Sub R] [Star R] (φ : R → R) :
    IsStrongSkewCommPreserving φ = (∀ a b : R, skewLie (φ a) (φ b) = skewLie a b) := by rfl

@[simp, grind =]
theorem isStrongSkewCommPreserving_iff {R : Type*} [Mul R] [Sub R] [Star R] {φ : R → R} :
    IsStrongSkewCommPreserving φ ↔ ∀ a b : R, skewLie (φ a) (φ b) = skewLie a b := by
  rfl

/-- Triple skew Lie identity `[p, [p, [p, a]_*]_*]_* = [p, a]_*` for any symmetric idempotent
`p` (`IsStarProjection p`). -/
theorem skewLie_proj_triple {R : Type*} [NonUnitalRing R] [StarRing R] {p : R}
    (hp : IsStarProjection p) (a : R) :
    skewLie p (skewLie p (skewLie p a)) = skewLie p a := by
  have hp2 : p * p = p := hp.isIdempotentElem.eq
  have hps : star p = p := hp.isSelfAdjoint.star_eq
  simp only [skewLie_def, hps, mul_sub, sub_mul, ← mul_assoc, hp2]
  simp only [mul_assoc, hp2]
  abel

end SkewLie

section CentralSelfAdjoint

/-- The set `Z_S(R) = {z ∈ Set.center R | IsSelfAdjoint z}` of central symmetric elements. -/
def centralSelfAdjoint (R : Type*) [Mul R] [Star R] : Set R :=
  {z : R | z ∈ Set.center R ∧ IsSelfAdjoint z}

/-- Definitional unfolding of `centralSelfAdjoint`. -/
theorem centralSelfAdjoint_def (R : Type*) [Mul R] [Star R] :
    centralSelfAdjoint R = {z : R | z ∈ Set.center R ∧ IsSelfAdjoint z} := by rfl

@[simp, grind =]
theorem mem_centralSelfAdjoint_iff {R : Type*} [Mul R] [Star R] {z : R} :
    z ∈ centralSelfAdjoint R ↔ z ∈ Set.center R ∧ IsSelfAdjoint z := by
  rfl

theorem mem_centralSelfAdjoint_iff_mem_selfAdjoint {R : Type*} [NonUnitalNonAssocRing R]
    [StarRing R] {z : R} :
    z ∈ centralSelfAdjoint R ↔ z ∈ Set.center R ∧ z ∈ selfAdjoint R := by
  simp only [mem_centralSelfAdjoint_iff, selfAdjoint.mem_iff, IsSelfAdjoint]

theorem zero_mem_centralSelfAdjoint {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] :
    (0 : R) ∈ centralSelfAdjoint R :=
  ⟨Set.zero_mem_center, star_zero R⟩

theorem one_mem_centralSelfAdjoint {R : Type*} [Ring R] [StarRing R] :
    (1 : R) ∈ centralSelfAdjoint R :=
  ⟨Set.one_mem_center, star_one R⟩

theorem add_mem_centralSelfAdjoint {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] {x y : R}
    (hx : x ∈ centralSelfAdjoint R) (hy : y ∈ centralSelfAdjoint R) :
    x + y ∈ centralSelfAdjoint R :=
  ⟨Set.add_mem_center hx.1 hy.1, by
    change star (x + y) = x + y
    rw [star_add, hx.2.star_eq, hy.2.star_eq]⟩

theorem neg_mem_centralSelfAdjoint {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] {x : R}
    (hx : x ∈ centralSelfAdjoint R) :
    -x ∈ centralSelfAdjoint R :=
  ⟨Set.neg_mem_center hx.1, by
    change star (-x) = -x
    rw [star_neg, hx.2.star_eq]⟩

theorem sub_mem_centralSelfAdjoint {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] {x y : R}
    (hx : x ∈ centralSelfAdjoint R) (hy : y ∈ centralSelfAdjoint R) :
    x - y ∈ centralSelfAdjoint R := by
  rw [sub_eq_add_neg]
  exact add_mem_centralSelfAdjoint hx (neg_mem_centralSelfAdjoint hy)

theorem mul_mem_centralSelfAdjoint {R : Type*} [NonUnitalRing R] [StarRing R] {x y : R}
    (hx : x ∈ centralSelfAdjoint R) (hy : y ∈ centralSelfAdjoint R) :
    x * y ∈ centralSelfAdjoint R :=
  ⟨Set.mul_mem_center hx.1 hy.1, by
    change star (x * y) = x * y
    rw [star_mul, hx.2.star_eq, hy.2.star_eq, hx.1.comm y]⟩

/-- An element `z` satisfies `z * x = x * star z` for all `x` iff `z ∈ Z_S(R)` (for unital `R`). -/
theorem mem_centralSelfAdjoint_iff_forall_mul_eq_mul_star {R : Type*} [Monoid R] [Star R]
    {z : R} :
    z ∈ centralSelfAdjoint R ↔ ∀ x : R, z * x = x * star z := by
  refine ⟨fun ⟨hz, hzs⟩ x ↦ ?_, fun h ↦ ?_⟩
  · rw [hzs.star_eq, hz.comm x]
  · have hstar : star z = z := by simpa using (h 1).symm
    have hz : z ∈ Set.center R := Set.mem_center_iff.mpr
      ⟨fun x ↦ by change z * x = x * z; rw [h x, hstar],
        fun _ _ ↦ (mul_assoc _ _ _).symm, fun _ _ ↦ mul_assoc _ _ _⟩
    exact ⟨hz, hstar⟩

/-- Equivalently, `z ∈ Z_S(R)` iff `[z, x]_* = 0` for all `x : R`. -/
theorem mem_centralSelfAdjoint_iff_forall_skewLie_eq_zero {R : Type*} [Ring R] [Star R] {z : R} :
    z ∈ centralSelfAdjoint R ↔ ∀ x : R, skewLie z x = 0 := by
  simp only [mem_centralSelfAdjoint_iff_forall_mul_eq_mul_star, skewLie_def, sub_eq_zero]

end CentralSelfAdjoint

section InvolutionKind

/-- An involution `*` on a unital `*`-algebra `A` over a field `𝔽` is **of the first kind** if
`𝔽 • 1 ⊆ selfAdjoint A`. -/
def IsFirstKindOver (𝔽 A : Type*) [Field 𝔽] [Ring A] [StarRing A] [Algebra 𝔽 A] : Prop :=
  ∀ c : 𝔽, c • (1 : A) ∈ selfAdjoint A

/-- Definitional unfolding of `IsFirstKindOver`. -/
theorem isFirstKindOver_def (𝔽 A : Type*) [Field 𝔽] [Ring A] [StarRing A] [Algebra 𝔽 A] :
    IsFirstKindOver 𝔽 A = (∀ c : 𝔽, c • (1 : A) ∈ selfAdjoint A) := by rfl

@[simp, grind =]
theorem isFirstKindOver_iff {𝔽 A : Type*} [Field 𝔽] [Ring A] [StarRing A] [Algebra 𝔽 A] :
    IsFirstKindOver 𝔽 A ↔ ∀ c : 𝔽, star (c • (1 : A)) = c • (1 : A) := by
  rfl

/-- An involution `*` on a unital `*`-algebra `A` over a field `𝔽` is **of the second kind** if
it is not of the first kind (`∃ c : 𝔽, star (c • 1) ≠ c • 1`). -/
def IsSecondKindOver (𝔽 A : Type*) [Field 𝔽] [Ring A] [StarRing A] [Algebra 𝔽 A] : Prop :=
  ¬ IsFirstKindOver 𝔽 A

/-- Definitional unfolding of `IsSecondKindOver`. -/
theorem isSecondKindOver_def (𝔽 A : Type*) [Field 𝔽] [Ring A] [StarRing A] [Algebra 𝔽 A] :
    IsSecondKindOver 𝔽 A = ¬ IsFirstKindOver 𝔽 A := by rfl

@[simp, grind =]
theorem isSecondKindOver_iff {𝔽 A : Type*} [Field 𝔽] [Ring A] [StarRing A] [Algebra 𝔽 A] :
    IsSecondKindOver 𝔽 A ↔ ∃ c : 𝔽, star (c • (1 : A)) ≠ c • (1 : A) := by
  rw [isSecondKindOver_def, isFirstKindOver_iff]
  push Not
  rfl

/-- Equivalence stated in Section 1: `*` is of the first kind over `𝔽` iff `*` is `𝔽`-linear. -/
theorem isFirstKindOver_iff_forall_star_smul {𝔽 A : Type*} [Field 𝔽] [Ring A] [StarRing A]
    [Algebra 𝔽 A] :
    IsFirstKindOver 𝔽 A ↔ ∀ (c : 𝔽) (a : A), star (c • a) = c • star a := by
  refine ⟨fun h c a ↦ ?_, fun h c ↦ ?_⟩
  · have hc : star (c • (1 : A)) = c • (1 : A) := isFirstKindOver_iff.mp h c
    have h1 : c • a = a * (c • (1 : A)) := by
      calc
        c • a = algebraMap 𝔽 A c * a := Algebra.smul_def c a
        _ = a * algebraMap 𝔽 A c := Algebra.commutes c a
        _ = a * (algebraMap 𝔽 A c * 1) := by rw [mul_one]
        _ = a * (c • (1 : A)) := by rw [← Algebra.smul_def]
    calc
      star (c • a) = star (a * (c • (1 : A))) := by rw [h1]
      _ = star (c • (1 : A)) * star a := star_mul a (c • (1 : A))
      _ = (c • (1 : A)) * star a := by rw [hc]
      _ = c • star a := by rw [smul_mul_assoc, one_mul]
  · rw [selfAdjoint.mem_iff, h c 1, star_one]

/-- In a unital `*`-algebra over a field with second-kind involution, there exists a nonzero
central skew-adjoint element of the form `c • 1 - star (c • 1)`. -/
theorem IsSecondKindOver.exists_mem_center_sub_star_ne_zero {𝔽 A : Type*} [Field 𝔽] [Ring A]
    [StarRing A] [Algebra 𝔽 A] (h : IsSecondKindOver 𝔽 A) :
    ∃ a : A, a - star a ∈ Set.center A ∧ a - star a ≠ 0 := by
  obtain ⟨c, hc⟩ := isSecondKindOver_iff.mp h
  refine ⟨c • (1 : A), ?_, sub_ne_zero.mpr hc.symm⟩
  have hmem : c • (1 : A) ∈ Set.center A := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Set.mem_center_iff.mpr
      ⟨Algebra.commutes c, fun _ _ ↦ (mul_assoc _ _ _).symm, fun _ _ ↦ mul_assoc _ _ _⟩
  have hstar : star (c • (1 : A)) ∈ Set.center A := by
    refine Set.mem_center_iff.mpr
      ⟨fun x ↦ by
        change star (c • (1 : A)) * x = x * star (c • (1 : A))
        calc
          star (c • (1 : A)) * x = star (c • (1 : A)) * star (star x) := by rw [star_star]
          _ = star (star x * (c • (1 : A))) := (star_mul (star x) (c • (1 : A))).symm
          _ = star ((c • (1 : A)) * star x) := by rw [hmem.comm (star x)]
          _ = star (star x) * star (c • (1 : A)) := star_mul (c • (1 : A)) (star x)
          _ = x * star (c • (1 : A)) := by rw [star_star],
        fun _ _ ↦ (mul_assoc _ _ _).symm, fun _ _ ↦ mul_assoc _ _ _⟩
  rw [sub_eq_add_neg]
  exact Set.add_mem_center hmem (Set.neg_mem_center hstar)

end InvolutionKind

section Peirce

/-- Peirce corner `p * R * q = {x : R | p * x * q = x}` associated to idempotents `p, q : R`. -/
def peirceBlock {R : Type*} [Mul R] (p q : R) : Set R :=
  {x : R | p * x * q = x}

/-- Definitional unfolding of `peirceBlock`. -/
theorem peirceBlock_def {R : Type*} [Mul R] (p q : R) :
    peirceBlock p q = {x : R | p * x * q = x} := by rfl

@[simp, grind =]
theorem mem_peirceBlock_iff {R : Type*} [Mul R] {p q x : R} :
    x ∈ peirceBlock p q ↔ p * x * q = x := by
  rfl

theorem mul_mem_peirceBlock {R : Type*} [Semigroup R] {p q : R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (x : R) :
    p * x * q ∈ peirceBlock p q := by
  rw [mem_peirceBlock_iff, mul_assoc, mul_assoc, hq.eq, ← mul_assoc, ← mul_assoc, hp.eq]

theorem peirceBlock_star_mem {R : Type*} [Semigroup R] [StarMul R] {p q x : R}
    (hp : IsSelfAdjoint p) (hq : IsSelfAdjoint q) (hx : x ∈ peirceBlock p q) :
    star x ∈ peirceBlock q p := by
  rw [mem_peirceBlock_iff] at hx ⊢
  calc q * star x * p = star q * star x * star p := by rw [hq.star_eq, hp.star_eq]
    _ = star (p * x * q) := by rw [star_mul, star_mul, mul_assoc]
    _ = star x := by rw [hx]

theorem left_mul_of_mem_peirceBlock {R : Type*} [Semigroup R] {p q x : R}
    (hp : IsIdempotentElem p) (hx : x ∈ peirceBlock p q) : p * x = x := by
  calc p * x = p * (p * x * q) := by rw [hx]
    _ = (p * p) * x * q := by simp only [mul_assoc]
    _ = p * x * q := by rw [hp.eq]
    _ = x := hx

theorem right_mul_of_mem_peirceBlock {R : Type*} [Semigroup R] {p q x : R}
    (hq : IsIdempotentElem q) (hx : x ∈ peirceBlock p q) : x * q = x := by
  calc x * q = (p * x * q) * q := by rw [hx]
    _ = p * x * (q * q) := by simp only [mul_assoc]
    _ = p * x * q := by rw [hq.eq]
    _ = x := hx

theorem peirce_decomp {R : Type*} [Ring R] (p x : R) :
    x = p * x * p + p * x * (1 - p) + (1 - p) * x * p + (1 - p) * x * (1 - p) := by
  simp only [mul_sub, sub_mul, mul_one, one_mul]
  abel

end Peirce

end Papers.arxiv_1204_1841
