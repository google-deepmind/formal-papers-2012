/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Papers.arxiv_1210_6437.BraidingLadderNat
public import Papers.arxiv_1210_6437.MainEquivalence

/-!
# Braided Monoidal Structure on $\mathcal{R}ep(\mathrm{SL}_n)$

This module lifts the Jimbo $R$-matrix braiding `fundTensorBraid` on tensor products of
fundamental $U_q(\mathfrak{sl}_n)$-representations (`BraidingTensor`, `BraidingLadderNat`) to a
full braided monoidal category structure `repSLnBraidedCategory` on
`RepSLn` (`arXiv:1210.6437v4`, §6.2).

## Main Results

- `fundTensorBraid_natural_left`, `fundTensorBraid_natural_right`, `fundTensorBraid_natural`:
  full naturality of `fundTensorBraid` with respect to arbitrary $U_q(\mathfrak{sl}_n)$-module
  homomorphisms between $n$-bounded tensor products of fundamental representations, proved via
  the surjectivity of $\Phi_M^n$ on padded equal-length equal-sum weights (`MainEquivalence`).
- `repSLnBraiding`, `repSLnBraiding_eq_of_iso`, `repSLnBraidedCategory`: the braided monoidal
  category structure on $\mathcal{R}ep(\mathrm{SL}_n)$ for a chosen $n$-th root $v^n = q$.
- `repSLnBraiding_repFundTensor`, `repSLnBraiding_repSLnFund`: explicit formulas on tensor
  products of fundamentals and single fundamental objects.

In the proof of Theorem 6.2.1 this file completes the braided structure on the target category
$\mathcal{R}ep(\mathrm{SL}_n)$ of $\Phi_\bullet^n$. Corollary 6.2.3 computes this braiding on two
fundamental representations (`Braiding`).
-/

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open TauCeti PaperLib.DrinfeldJimbo.TypeA

public noncomputable section

namespace Papers.arxiv_1210_6437

/-! ### Polymorphic coherence helpers -/

section MonoidalRepCatHelpers

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The first hexagon identity is transported along isomorphisms `eX`, `eY`, `eZ`. The braiding
`b` with a tensor product is given on an object `P ≅ B ⊗ D` by the hexagon formula in terms of
`b₁` and `b₂`; if `c₁`, `c₂`, `c` are the conjugates of `b₁`, `b₂`, `b`, they satisfy the first
hexagon identity. -/
private theorem hexagon_forward_of_iso {X Y Z A B D P : C} (eX : X ≅ A) (eY : Y ≅ B)
    (eZ : Z ≅ D) (p : P ≅ B ⊗ D)
    {b₁ : A ⊗ B ⟶ B ⊗ A} {b₂ : A ⊗ D ⟶ D ⊗ A} {b : A ⊗ P ⟶ P ⊗ A}
    {c₁ : X ⊗ Y ⟶ Y ⊗ X} {c₂ : X ⊗ Z ⟶ Z ⊗ X} {c : X ⊗ (Y ⊗ Z) ⟶ (Y ⊗ Z) ⊗ X}
    (h₁ : c₁ = (eX.hom ⊗ₘ eY.hom) ≫ b₁ ≫ (eY.inv ⊗ₘ eX.inv))
    (h₂ : c₂ = (eX.hom ⊗ₘ eZ.hom) ≫ b₂ ≫ (eZ.inv ⊗ₘ eX.inv))
    (h : c = (eX.hom ⊗ₘ ((eY.hom ⊗ₘ eZ.hom) ≫ p.inv)) ≫ b ≫
      ((p.hom ≫ (eY.inv ⊗ₘ eZ.inv)) ⊗ₘ eX.inv))
    (hb : b = A ◁ p.hom ≫ (α_ A B D).inv ≫ b₁ ▷ D ≫ (α_ B A D).hom ≫ B ◁ b₂ ≫
      (α_ B D A).inv ≫ p.inv ▷ A) :
    (α_ X Y Z).hom ≫ c ≫ (α_ Y Z X).hom = c₁ ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ c₂ := by
  have hL : (α_ X Y Z).hom ≫ c ≫ (α_ Y Z X).hom =
      ((eX.hom ⊗ₘ eY.hom) ⊗ₘ eZ.hom) ≫ b₁ ▷ D ≫ (α_ B A D).hom ≫ B ◁ b₂ ≫
        (eY.inv ⊗ₘ (eZ.inv ⊗ₘ eX.inv)) := by
    rw [h, hb,
      show eX.hom ⊗ₘ ((eY.hom ⊗ₘ eZ.hom) ≫ p.inv) =
        (eX.hom ⊗ₘ (eY.hom ⊗ₘ eZ.hom)) ≫ A ◁ p.inv by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id],
      show (p.hom ≫ (eY.inv ⊗ₘ eZ.inv)) ⊗ₘ eX.inv =
        p.hom ▷ A ≫ ((eY.inv ⊗ₘ eZ.inv) ⊗ₘ eX.inv) by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]]
    simp only [Category.assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc]
    rw [← associator_naturality_assoc, Iso.hom_inv_id_assoc, associator_naturality,
      Iso.inv_hom_id_assoc]
  have hc₁ : c₁ ▷ Z = ((eX.hom ⊗ₘ eY.hom) ⊗ₘ eZ.hom) ≫ b₁ ▷ D ≫
      ((eY.inv ⊗ₘ eX.inv) ⊗ₘ eZ.inv) := by
    rw [h₁, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Iso.hom_inv_id]
  have hc₂ : Y ◁ c₂ = (eY.hom ⊗ₘ (eX.hom ⊗ₘ eZ.hom)) ≫ B ◁ b₂ ≫
      (eY.inv ⊗ₘ (eZ.inv ⊗ₘ eX.inv)) := by
    rw [h₂, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Iso.hom_inv_id]
  rw [hL, hc₁, hc₂]
  simp only [Category.assoc, associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]

/-- The second hexagon identity is transported along isomorphisms `eX`, `eY`, `eZ`. The braiding
`b` with a tensor product is given on an object `P ≅ A ⊗ B` by the hexagon formula in terms of
`b₁` and `b₂`; if `c₁`, `c₂`, `c` are the conjugates of `b₁`, `b₂`, `b`, they satisfy the second
hexagon identity. -/
private theorem hexagon_reverse_of_iso {X Y Z A B D P : C} (eX : X ≅ A) (eY : Y ≅ B)
    (eZ : Z ≅ D) (p : P ≅ A ⊗ B)
    {b₁ : B ⊗ D ⟶ D ⊗ B} {b₂ : A ⊗ D ⟶ D ⊗ A} {b : P ⊗ D ⟶ D ⊗ P}
    {c₁ : Y ⊗ Z ⟶ Z ⊗ Y} {c₂ : X ⊗ Z ⟶ Z ⊗ X} {c : (X ⊗ Y) ⊗ Z ⟶ Z ⊗ (X ⊗ Y)}
    (h₁ : c₁ = (eY.hom ⊗ₘ eZ.hom) ≫ b₁ ≫ (eZ.inv ⊗ₘ eY.inv))
    (h₂ : c₂ = (eX.hom ⊗ₘ eZ.hom) ≫ b₂ ≫ (eZ.inv ⊗ₘ eX.inv))
    (h : c = (((eX.hom ⊗ₘ eY.hom) ≫ p.inv) ⊗ₘ eZ.hom) ≫ b ≫
      (eZ.inv ⊗ₘ (p.hom ≫ (eX.inv ⊗ₘ eY.inv))))
    (hb : b = p.hom ▷ D ≫ (α_ A B D).hom ≫ A ◁ b₁ ≫ (α_ A D B).inv ≫ b₂ ▷ B ≫
      (α_ D A B).hom ≫ D ◁ p.inv) :
    (α_ X Y Z).inv ≫ c ≫ (α_ Z X Y).inv = X ◁ c₁ ≫ (α_ X Z Y).inv ≫ c₂ ▷ Y := by
  have hL : (α_ X Y Z).inv ≫ c ≫ (α_ Z X Y).inv =
      (eX.hom ⊗ₘ (eY.hom ⊗ₘ eZ.hom)) ≫ A ◁ b₁ ≫ (α_ A D B).inv ≫ b₂ ▷ B ≫
        ((eZ.inv ⊗ₘ eX.inv) ⊗ₘ eY.inv) := by
    rw [h, hb,
      show ((eX.hom ⊗ₘ eY.hom) ≫ p.inv) ⊗ₘ eZ.hom =
        ((eX.hom ⊗ₘ eY.hom) ⊗ₘ eZ.hom) ≫ p.inv ▷ D by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id],
      show eZ.inv ⊗ₘ (p.hom ≫ (eX.inv ⊗ₘ eY.inv)) =
        D ◁ p.hom ≫ (eZ.inv ⊗ₘ (eX.inv ⊗ₘ eY.inv)) by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]]
    simp only [Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]
    rw [← associator_inv_naturality_assoc, Iso.inv_hom_id_assoc, associator_inv_naturality,
      Iso.hom_inv_id_assoc]
  have hc₁ : X ◁ c₁ = (eX.hom ⊗ₘ (eY.hom ⊗ₘ eZ.hom)) ≫ A ◁ b₁ ≫
      (eX.inv ⊗ₘ (eZ.inv ⊗ₘ eY.inv)) := by
    rw [h₁, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Iso.hom_inv_id]
  have hc₂ : c₂ ▷ Y = ((eX.hom ⊗ₘ eZ.hom) ⊗ₘ eY.hom) ≫ b₂ ▷ B ≫
      ((eZ.inv ⊗ₘ eX.inv) ⊗ₘ eY.inv) := by
    rw [h₂, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Iso.hom_inv_id]
  rw [hL, hc₁, hc₂]
  simp only [Category.assoc, associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]

end MonoidalRepCatHelpers

/-! ### Naturality of `fundTensorBraidRight` and `fundTensorBraidOne` with $\Phi_m^n$ -/

section PhiBraidNaturality

variable {K : Type u} [Field K]

/-- A family of morphisms between two $K$-linear functors out of $\dot{U}^n(\mathfrak{gl}_m)$ is
natural as soon as it is natural with respect to the generators $E_i \mathbf{1}_{\underline{k}}$
and $F_i \mathbf{1}_{\underline{k}}$: the divided powers are nonzero multiples of powers because
$q$ is generic. -/
theorem dotTrunc_naturality_of_generators {q : K} (hq : IsGenericQuantumParameter q)
    {m n : ℕ} {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (G H : DotUqGlTrunc K q m n ⥤ D) [G.Additive] [H.Additive] [G.Linear K] [H.Linear K]
    (β : ∀ X, G.obj X ⟶ H.obj X)
    (hE : ∀ (p : Fin (m - 1)) (k l : GlWeight m),
      G.map ((toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.divE p 1 k l)) ≫ β _ =
        β _ ≫ H.map ((toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.divE p 1 k l)))
    (hF : ∀ (p : Fin (m - 1)) (k l : GlWeight m),
      G.map ((toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.divF p 1 k l)) ≫ β _ =
        β _ ≫ H.map ((toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.divF p 1 k l)))
    {X Y : DotUqGlTrunc K q m n} (g : X ⟶ Y) : G.map g ≫ β Y = β X ≫ H.map g := by
  have hEr : ∀ (p : Fin (m - 1)) (r : ℕ) (k l : GlWeight m),
      G.map ((toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.divE p r k l)) ≫ β _ =
        β _ ≫ H.map ((toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.divE p r k l)) := by
    intro p r
    induction r with
    | zero =>
      intro k l
      by_cases h : l = k + 0 • simpleRoot p
      · obtain rfl : l = k := by simpa using h
        rw [DotUqGl.divE_zero, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      · rw [DotUqGl.divE_eq_zero p 0 h, Functor.map_zero, Functor.map_zero, Functor.map_zero,
          zero_comp, comp_zero]
    | succ r ih =>
      intro k l
      have h : DotUqGl.divE (K := K) (q := q) p (r + 1) k l =
          (qBinom q ((r + 1 : ℕ) : ℤ) r)⁻¹ •
            (DotUqGl.divE p r k (k + r • simpleRoot p) ≫ DotUqGl.divE p 1 _ l) := by
        rw [DotUqGl.divE_comp_divE p r 1 l rfl, smul_smul,
          inv_mul_cancel₀ (qBinom_succ_ne_zero hq r), one_smul]
      rw [h, Functor.map_smul, Functor.map_smul, Functor.map_smul, Linear.smul_comp,
        Linear.comp_smul, Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc,
        hE, ← Category.assoc, ih, Category.assoc]
  have hFr : ∀ (p : Fin (m - 1)) (r : ℕ) (k l : GlWeight m),
      G.map ((toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.divF p r k l)) ≫ β _ =
        β _ ≫ H.map ((toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.divF p r k l)) := by
    intro p r
    induction r with
    | zero =>
      intro k l
      by_cases h : l = k - 0 • simpleRoot p
      · obtain rfl : l = k := by simpa using h
        rw [DotUqGl.divF_zero, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      · rw [DotUqGl.divF_eq_zero p 0 h, Functor.map_zero, Functor.map_zero, Functor.map_zero,
          zero_comp, comp_zero]
    | succ r ih =>
      intro k l
      have h : DotUqGl.divF (K := K) (q := q) p (r + 1) k l =
          (qBinom q ((r + 1 : ℕ) : ℤ) r)⁻¹ •
            (DotUqGl.divF p r k (k - r • simpleRoot p) ≫ DotUqGl.divF p 1 _ l) := by
        rw [DotUqGl.divF_comp_divF p r 1 l rfl, smul_smul,
          inv_mul_cancel₀ (qBinom_succ_ne_zero hq r), one_smul]
      rw [h, Functor.map_smul, Functor.map_smul, Functor.map_smul, Linear.smul_comp,
        Linear.comp_smul, Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc,
        hF, ← Category.assoc, ih, Category.assoc]
  obtain ⟨g₁, rfl⟩ := (toDotSubQuot K q m (IsNBounded n)).map_surjective g
  obtain ⟨g₀, rfl⟩ := (toDotUqGl K q m).map_surjective g₁
  refine FreeDotUqGl.hom_induction
    (P := fun {X Y} f ↦
      G.map ((toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map f)) ≫ β _ =
        β _ ≫ H.map ((toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map f)))
    ?_ ?_ ?_ ?_ ?_ ?_ g₀
  · intro X Y
    simp only [Functor.map_zero, zero_comp, comp_zero]
  · intro X Y f g hf hg
    simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, hf, hg]
  · intro X Y c f hf
    simp only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, hf]
  · intro k
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  · intro X i r k l f hf
    simp only [Functor.map_comp, DotUqGl.toDotUqGl_map_divE, Category.assoc]
    rw [hEr, ← Category.assoc, hf, Category.assoc]
  · intro X i r k l f hf
    simp only [Functor.map_comp, DotUqGl.toDotUqGl_map_divF, Category.assoc]
    rw [hFr, ← Category.assoc, hf, Category.assoc]

variable {q : K}

/-- The braiding of $\Phi_m^n(X)$ past a fundamental representation on the right is natural in
$X \in \dot{U}^n(\mathfrak{gl}_m)$. -/
theorem fundTensorBraidRight_natural_phiTrunc {q : K} (hq : IsGenericQuantumParameter q)
    (v : Kˣ) {m n : ℕ} (c : ℕ) {X Y : DotUqGlTrunc K q m n} (g : X ⟶ Y) :
    ((phiTruncFunctor hq m n).map g ▷ fundObj K q n c) ≫
        (fundTensorBraidRight hq v n (weightLabel n (dotTruncWeight Y)) c).hom =
      (fundTensorBraidRight hq v n (weightLabel n (dotTruncWeight X)) c).hom ≫
        (fundObj K q n c ◁ (phiTruncFunctor hq m n).map g) :=
  dotTrunc_naturality_of_generators hq
    (phiTruncFunctor hq m n ⋙ tensorRight (fundObj K q n c))
    (phiTruncFunctor hq m n ⋙ tensorLeft (fundObj K q n c))
    (fun X ↦ (fundTensorBraidRight hq v n (weightLabel n (dotTruncWeight X)) c).hom)
    (fun p k l ↦ by
      have key :=
        fundTensorBraidRight_natural_repTensorRungF (n := n) hq v p 1
          (weightLabel n k) (weightLabel n l) c
      rw [← phiTruncFunctor_map_divE hq p 1 k l] at key
      exact key)
    (fun p k l ↦ by
      have key :=
        fundTensorBraidRight_natural_repTensorRungE (n := n) hq v p 1
          (weightLabel n k) (weightLabel n l) c
      rw [← phiTruncFunctor_map_divF hq p 1 k l] at key
      exact key) g

/-- The braiding of a fundamental representation past $\Phi_m^n(X)$ on the right is natural in
$X \in \dot{U}^n(\mathfrak{gl}_m)$. -/
theorem fundTensorBraidOne_natural_phiTrunc {q : K} (hq : IsGenericQuantumParameter q)
    (v : Kˣ) {m n : ℕ} (c : ℕ) {X Y : DotUqGlTrunc K q m n} (g : X ⟶ Y) :
    (fundObj K q n c ◁ (phiTruncFunctor hq m n).map g) ≫
        (fundTensorBraidOne hq v n c (weightLabel n (dotTruncWeight Y))).hom =
      (fundTensorBraidOne hq v n c (weightLabel n (dotTruncWeight X))).hom ≫
        ((phiTruncFunctor hq m n).map g ▷ fundObj K q n c) :=
  dotTrunc_naturality_of_generators hq
    (phiTruncFunctor hq m n ⋙ tensorLeft (fundObj K q n c))
    (phiTruncFunctor hq m n ⋙ tensorRight (fundObj K q n c))
    (fun X ↦ (fundTensorBraidOne hq v n c (weightLabel n (dotTruncWeight X))).hom)
    (fun p k l ↦ by
      have key :=
        fundTensorBraidOne_natural_repTensorRungF (n := n) hq v c p 1
          (weightLabel n k) (weightLabel n l)
      rw [← phiTruncFunctor_map_divE hq p 1 k l] at key
      exact key)
    (fun p k l ↦ by
      have key :=
        fundTensorBraidOne_natural_repTensorRungE (n := n) hq v c p 1
          (weightLabel n k) (weightLabel n l)
      rw [← phiTruncFunctor_map_divF hq p 1 k l] at key
      exact key) g


/-! ### Full naturality of `fundTensorBraid` -/

private theorem exists_pad0n_equal_len_sum {n m₁ m₂ : ℕ}
    (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ)
    (hk : ∀ i, k i ≤ n) (hl : ∀ j, l j ≤ n)
    (hmod : (∑ i : Fin m₁, (k i : ℤ)) ≡ (∑ j : Fin m₂, (l j : ℤ)) [ZMOD (n : ℤ)]) :
    ∃ (a₁ b₁ a₂ b₂ : ℕ) (hM : (m₁ + b₁) + a₁ = (m₂ + b₂) + a₂),
      ∑ i : Fin ((m₁ + b₁) + a₁), (pad0n n a₁ b₁ k i : ℤ) =
        ∑ i : Fin ((m₁ + b₁) + a₁), (pad0n n a₂ b₂ l ⟨i.val, hM ▸ i.isLt⟩ : ℤ) := by
  have hex_b : ∃ b₁ b₂ : ℕ, b₁ * n + ∑ i : Fin m₁, k i = b₂ * n + ∑ j : Fin m₂, l j := by
    by_cases hn0 : n = 0
    · subst hn0
      have hx0 : ∑ i : Fin m₁, k i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (hk i)
      have hy0 : ∑ j : Fin m₂, l j = 0 := Finset.sum_eq_zero fun j _ ↦ Nat.le_zero.mp (hl j)
      exact ⟨0, 0, by simp [hx0, hy0]⟩
    · have hdvd : (n : ℤ) ∣ (∑ j : Fin m₂, (l j : ℤ)) - (∑ i : Fin m₁, (k i : ℤ)) :=
        Int.modEq_iff_dvd.mp hmod
      rcases hdvd with ⟨t, ht⟩
      by_cases ht0 : 0 ≤ t
      · refine ⟨t.toNat, 0, ?_⟩
        have ht' : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
        zify; rw [ht']; linarith
      · refine ⟨0, (-t).toNat, ?_⟩
        have ht' : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
        zify; rw [ht']; linarith
  rcases hex_b with ⟨b₁, b₂, hb_eq⟩
  let a₁ := m₂ + b₂
  let a₂ := m₁ + b₁
  have hM : (m₁ + b₁) + a₁ = (m₂ + b₂) + a₂ := by omega
  refine ⟨a₁, b₁, a₂, b₂, hM, ?_⟩
  have hsum_cast : ∑ i : Fin ((m₁ + b₁) + a₁), (pad0n n a₂ b₂ l ⟨i.val, hM ▸ i.isLt⟩ : ℤ) =
      ∑ i : Fin ((m₂ + b₂) + a₂), (pad0n n a₂ b₂ l i : ℤ) :=
    Finset.sum_equiv (finCongr hM) (by simp) (fun _ _ ↦ rfl)
  rw [hsum_cast]
  have h1 : ∑ i : Fin ((m₁ + b₁) + a₁), (pad0n n a₁ b₁ k i : ℤ) =
      ((∑ i : Fin ((m₁ + b₁) + a₁), pad0n n a₁ b₁ k i : ℕ) : ℤ) := by push_cast; rfl
  have h2 : ∑ i : Fin ((m₂ + b₂) + a₂), (pad0n n a₂ b₂ l i : ℤ) =
      ((∑ i : Fin ((m₂ + b₂) + a₂), pad0n n a₂ b₂ l i : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, h2, sum_pad0n, sum_pad0n]
  exact congrArg Nat.cast hb_eq

/-- The identification of two tensor products of fundamental representations with the same
labels $k_i = l_i$, indexed by `Fin m₁` and `Fin m₂` for equal $m_1$ and $m_2$. Every morphism
of representations in §6 that comes from an equality of objects is of this form. -/
def fundTensorCastIso (q : K) (n : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (hkl : ∀ i, k i = l (Fin.cast h i)) :
    fundTensorObj K q n k ≅ fundTensorObj K q n l :=
  eqToIso (fundTensorObj_cast h k l hkl)

/-- The identification of a tensor product of fundamental representations with itself is the
identity. -/
@[simp]
theorem fundTensorCastIso_refl {q : K} (n : ℕ) {m : ℕ} (k : Fin m → ℕ)
    (hkl : ∀ i, k i = k (Fin.cast rfl i)) : fundTensorCastIso q n rfl k k hkl = Iso.refl _ := by
  simp [fundTensorCastIso]

/-- The identification `fundTensorCastIso` of two tensor products with at least one factor is
the tensor product of the identification of the first factors with the identification of the
remaining factors. -/
theorem fundTensorCastIso_succ_hom {q : K} (n : ℕ) {m₁ m₂ : ℕ}
    (h : m₁ + 1 = m₂ + 1) (k : Fin (m₁ + 1) → ℕ) (l : Fin (m₂ + 1) → ℕ)
    (hkl : ∀ i, k i = l (Fin.cast h i)) :
    (fundTensorCastIso q n h k l hkl).hom =
      fundStrandId q n (k 0) (l 0) ⊗ₘ
        (fundTensorCastIso q n (Nat.succ.inj h) (fun j ↦ k j.succ) (fun j ↦ l j.succ)
          fun j ↦ hkl j.succ).hom := by
  obtain rfl : m₁ = m₂ := Nat.succ.inj h
  obtain rfl : k = l := funext hkl
  rw [fundTensorCastIso_refl, fundTensorCastIso_refl, fundStrandId_self]
  exact (id_tensorHom_id _ _).symm

/-- A family of morphisms $\beta_{\underline{k}} : L(V_{\underline{k}}) \to R(V_{\underline{k}})$
between the values of two functors on the tensor products of fundamental representations is
natural with respect to every morphism between $n$-bounded tensor products as soon as it is
natural with respect to the image of $\Phi_M^n$ and to the padding isomorphisms `repPad0nIso`:
after padding both sides to a common length and total weight, every morphism is in the image of
the full functor $\Phi_M^n$. -/
private theorem fundTensorObj_naturality_of_phiTrunc [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {n : ℕ}
    (L R : FiniteHopfModuleCat K (UqSl K q n) ⥤ FiniteHopfModuleCat K (UqSl K q n))
    [L.PreservesZeroMorphisms] [R.PreservesZeroMorphisms]
    (β : ∀ {m : ℕ} (k : Fin m → ℕ),
      L.obj (fundTensorObj K q n k) ⟶
        R.obj (fundTensorObj K q n k))
    (hΦ : ∀ {M : ℕ} {X Y : DotUqGlTrunc K q M n} (g : X ⟶ Y),
      L.map ((phiTruncFunctor (isGenericQuantumParameter_of_transcendental hq) M n).map g) ≫
          β (weightLabel n (dotTruncWeight Y)) =
        β (weightLabel n (dotTruncWeight X)) ≫
          R.map ((phiTruncFunctor (isGenericQuantumParameter_of_transcendental hq) M n).map g))
    (hpad : ∀ (a b : ℕ) {m : ℕ} (k : Fin m → ℕ),
      L.map (repPad0nIso q n a b k).hom ≫ β k =
        β (pad0n n a b k) ≫
          R.map (repPad0nIso q n a b k).hom)
    {m₁ m₂ : ℕ} {k₁ : Fin m₁ → ℕ} {k₂ : Fin m₂ → ℕ}
    (hk₁ : ∀ i, k₁ i ≤ n) (hk₂ : ∀ j, k₂ j ≤ n)
    (f : fundTensorObj K q n k₁ ⟶
      fundTensorObj K q n k₂) :
    L.map f ≫ β k₂ = β k₁ ≫ R.map f := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  have hcast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ)
      (hkl : ∀ i, k i = l (Fin.cast h i)),
      L.map (fundTensorCastIso q n h k l hkl).hom ≫ β l =
        β k ≫ R.map (fundTensorCastIso q n h k l hkl).hom := by
    intro m₁ m₂ h k l hkl
    subst h
    obtain rfl : k = l := funext hkl
    simp
  by_cases hmod : (∑ i : Fin m₁, (k₁ i : ℤ)) ≡ (∑ j : Fin m₂, (k₂ j : ℤ)) [ZMOD (n : ℤ)]
  · rcases exists_pad0n_equal_len_sum k₁ k₂ hk₁ hk₂ hmod with ⟨a₁, b₁, a₂, b₂, hM, hsum_eq⟩
    let M := (m₁ + b₁) + a₁
    let p₁ : Fin M → ℕ := pad0n n a₁ b₁ k₁
    let p₂ : Fin M → ℕ := fun i ↦ pad0n n a₂ b₂ k₂ ⟨i.val, hM ▸ i.isLt⟩
    let X : DotUqGlTrunc K q M n :=
      (toDotSubQuot K q M (IsNBounded n)).obj (DotUqGl.obj (natToGlWeight p₁))
    let Y : DotUqGlTrunc K q M n :=
      (toDotSubQuot K q M (IsNBounded n)).obj (DotUqGl.obj (natToGlWeight p₂))
    let e₁ : fundTensorObj K q n p₁ ≅ fundTensorObj K q n k₁ := repPad0nIso q n a₁ b₁ k₁
    let e₂ : fundTensorObj K q n p₂ ≅ fundTensorObj K q n k₂ :=
      fundTensorCastIso q n hM p₂ (pad0n n a₂ b₂ k₂) (fun _ ↦ rfl) ≪≫
        repPad0nIso q n a₂ b₂ k₂
    have hsum : weightSum (dotTruncWeight X) = weightSum (dotTruncWeight Y) := hsum_eq
    obtain ⟨f', hf'⟩ : ∃ f' : fundTensorObj K q n p₁ ⟶ fundTensorObj K q n p₂,
        f' = e₁.hom ≫ f ≫ e₂.inv := ⟨_, rfl⟩
    have hf : f = e₁.inv ≫ f' ≫ e₂.hom := by
      rw [hf', Category.assoc, Category.assoc, e₂.inv_hom_id, Category.comp_id,
        e₁.inv_hom_id_assoc]
    obtain ⟨g, hg⟩ := (phiTruncFunctor_map_bijective_of_weightSum_eq hq M n (Or.inl hsum)).right f'
    have hnat : L.map f' ≫ β p₂ = β p₁ ≫ R.map f' := by
      rw [← hg]
      exact hΦ g
    have he₁ : L.map e₁.inv ≫ β p₁ = β k₁ ≫ R.map e₁.inv := by
      rw [← cancel_epi (L.map e₁.hom), ← L.map_comp_assoc, e₁.hom_inv_id, L.map_id,
        Category.id_comp, reassoc_of% hpad a₁ b₁ k₁, ← R.map_comp, e₁.hom_inv_id, R.map_id,
        Category.comp_id]
    have he₂ : L.map e₂.hom ≫ β k₂ = β p₂ ≫ R.map e₂.hom := by
      rw [Iso.trans_hom, L.map_comp, Category.assoc, hpad a₂ b₂ k₂, reassoc_of% hcast hM,
        R.map_comp]
    rw [hf, L.map_comp, L.map_comp, Category.assoc, Category.assoc, he₂, reassoc_of% hnat,
      reassoc_of% he₁, R.map_comp, R.map_comp]
  · rw [hom_fundTensorObj_eq_zero_of_sum_mod_ne hqg k₁ k₂ hmod f, L.map_zero, R.map_zero,
      Limits.zero_comp, Limits.comp_zero]

private theorem fundTensorBraidRight_natural_all [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    {m₁ m₂ : ℕ} {k₁ : Fin m₁ → ℕ} {k₂ : Fin m₂ → ℕ}
    (hk₁ : ∀ i, k₁ i ≤ n) (hk₂ : ∀ j, k₂ j ≤ n) (c : ℕ)
    (f : fundTensorObj K q n k₁ ⟶
      fundTensorObj K q n k₂) :
    (f ▷ fundObj K q n c) ≫
      (fundTensorBraidRight (isGenericQuantumParameter_of_transcendental hq) v n k₂ c).hom =
    (fundTensorBraidRight (isGenericQuantumParameter_of_transcendental hq) v n k₁ c).hom ≫
      (fundObj K q n c ◁ f) :=
  fundTensorObj_naturality_of_phiTrunc hq
    (tensorRight (fundObj K q n c))
    (tensorLeft (fundObj K q n c))
    (fun k ↦ (fundTensorBraidRight (isGenericQuantumParameter_of_transcendental hq) v n k c).hom)
    (fun g ↦ fundTensorBraidRight_natural_phiTrunc _ v c g)
    (fun a b _ k ↦ fundTensorBraidRight_natural_repPad0nIso _ hv a b k c) hk₁ hk₂ f

private theorem fundTensorBraidOne_natural_all [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    (c : ℕ) {m₁ m₂ : ℕ} {l₁ : Fin m₁ → ℕ} {l₂ : Fin m₂ → ℕ}
    (hl₁ : ∀ i, l₁ i ≤ n) (hl₂ : ∀ j, l₂ j ≤ n)
    (g : fundTensorObj K q n l₁ ⟶
      fundTensorObj K q n l₂) :
    (fundObj K q n c ◁ g) ≫
      (fundTensorBraidOne (isGenericQuantumParameter_of_transcendental hq) v n c l₂).hom =
    (fundTensorBraidOne (isGenericQuantumParameter_of_transcendental hq) v n c l₁).hom ≫
      (g ▷ fundObj K q n c) :=
  fundTensorObj_naturality_of_phiTrunc hq
    (tensorLeft (fundObj K q n c))
    (tensorRight (fundObj K q n c))
    (fun l ↦ (fundTensorBraidOne (isGenericQuantumParameter_of_transcendental hq) v n c l).hom)
    (fun h ↦ fundTensorBraidOne_natural_phiTrunc _ v c h)
    (fun a b _ l ↦ fundTensorBraidOne_natural_repPad0nIso _ hv c a b l) hl₁ hl₂ g

/-- Full left naturality of `fundTensorBraid` with respect to arbitrary $U_q(\mathfrak{sl}_n)$-
module homomorphisms between $n$-bounded tensor products of fundamental representations. -/
theorem fundTensorBraid_natural_left [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    {m₁ m₂ : ℕ} {k₁ : Fin m₁ → ℕ} {k₂ : Fin m₂ → ℕ}
    (hk₁ : ∀ i, k₁ i ≤ n) (hk₂ : ∀ j, k₂ j ≤ n)
    (f : fundTensorObj K q n k₁ ⟶
      fundTensorObj K q n k₂) :
    ∀ {m₃ : ℕ} (l : Fin m₃ → ℕ),
      (f ▷ fundTensorObj K q n l) ≫
        (fundTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n k₂ l).hom =
      (fundTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n k₁ l).hom ≫
        (fundTensorObj K q n l ◁ f) :=
  fun l ↦ by
    simp only [fundTensorBraid_eq_braid]
    exact (fundTensor K q n).braid_naturality_left _ f
      (fun c ↦ by
        simpa only [fundTensorBraidRight_eq_braidRight] using
          fundTensorBraidRight_natural_all hq hv hk₁ hk₂ c f) l

/-- Full right naturality of `fundTensorBraid` with respect to arbitrary $U_q(\mathfrak{sl}_n)$-
module homomorphisms between $n$-bounded tensor products of fundamental representations. -/
theorem fundTensorBraid_natural_right [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    {m₂ m₃ : ℕ} {l₁ : Fin m₂ → ℕ} {l₂ : Fin m₃ → ℕ}
    (hl₁ : ∀ i, l₁ i ≤ n) (hl₂ : ∀ j, l₂ j ≤ n)
    (g : fundTensorObj K q n l₁ ⟶
      fundTensorObj K q n l₂) :
    ∀ {m₁ : ℕ} (k : Fin m₁ → ℕ),
      (fundTensorObj K q n k ◁ g) ≫
        (fundTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n k l₂).hom =
      (fundTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n k l₁).hom ≫
        (g ▷ fundTensorObj K q n k) :=
  fun k ↦ by
    simp only [fundTensorBraid_eq_braid]
    exact (fundTensor K q n).braid_naturality_right _ g
      (fun c ↦ by
        simpa only [fundTensorBraidOne_eq_braidOne] using
          fundTensorBraidOne_natural_all hq hv c hl₁ hl₂ g) k

/-- Full simultaneous naturality of `fundTensorBraid`. -/
theorem fundTensorBraid_natural [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    {m₁ m₂ p₁ p₂ : ℕ} {k₁ : Fin m₁ → ℕ} {k₂ : Fin m₂ → ℕ}
    {l₁ : Fin p₁ → ℕ} {l₂ : Fin p₂ → ℕ}
    (hk₁ : ∀ i, k₁ i ≤ n) (hk₂ : ∀ i, k₂ i ≤ n)
    (hl₁ : ∀ j, l₁ j ≤ n) (hl₂ : ∀ j, l₂ j ≤ n)
    (f : fundTensorObj K q n k₁ ⟶
      fundTensorObj K q n k₂)
    (g : fundTensorObj K q n l₁ ⟶
      fundTensorObj K q n l₂) :
    (f ⊗ₘ g) ≫
      (fundTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n k₂ l₂).hom =
    (fundTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n k₁ l₁).hom ≫
      (g ⊗ₘ f) := by
  rw [tensorHom_def, Category.assoc, fundTensorBraid_natural_right hq hv hl₁ hl₂ g k₂,
    ← Category.assoc, fundTensorBraid_natural_left hq hv hk₁ hk₂ f l₁, Category.assoc,
    ← tensorHom_def']

end PhiBraidNaturality

/-! ### Braided Monoidal Category Structure on $\mathcal{R}ep(\mathrm{SL}_n)$ -/

section RepSLnBraided

variable {K : Type u} [Field K]

private def repSLnStrands {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ)
    (X : RepSLn K q n) : List (Strand n) :=
  letI := gammaFunctor_essSurj hq n
  ((gammaFunctor hq n).objPreimage X).as.as.strands

private def repSLnToFundTensorIso {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ)
    (X : RepSLn K q n) :
    X.obj ≅ fundTensorObj K q n (upWeight (repSLnStrands hq n X)) :=
  letI := gammaFunctor_essSurj hq n
  let Y := (gammaFunctor hq n).objPreimage X
  let e1 : (gammaFunctor hq n).obj Y ≅ X := (gammaFunctor hq n).objObjPreimageIso X
  let xs := repSLnStrands hq n X
  let e2 : Y ≅ spiderUpTensor K q n (upWeight xs) := spiderUpIso xs
  let e3 : ((gammaFunctor hq n).obj (spiderUpTensor K q n (upWeight xs))).obj ≅
      fundTensorObj K q n (upWeight xs) :=
    gammaSpiderUpTensorIso hq n (upWeight xs) (upWeight_le xs)
  ((repSLnProp K q n).ι.mapIso e1.symm) ≪≫
    ((repSLnProp K q n).ι.mapIso ((gammaFunctor hq n).mapIso e2)) ≪≫ e3

/-- The braiding isomorphism $\beta_{X,Y} : X \otimes Y \xrightarrow{\sim} Y \otimes X$ on
$\mathcal{R}ep(\mathrm{SL}_n)$ induced by the Jimbo $R$-matrix with $v^n = q$. -/
def repSLnBraiding {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ)
    (X Y : RepSLn K q n) : X ⊗ Y ≅ Y ⊗ X :=
  let eX := repSLnToFundTensorIso hq n X
  let eY := repSLnToFundTensorIso hq n Y
  let kX := upWeight (repSLnStrands hq n X)
  let kY := upWeight (repSLnStrands hq n Y)
  (repSLnProp K q n).isoMk
    ((eX ⊗ᵢ eY) ≪≫ fundTensorBraid hq v n kX kY ≪≫ (eY.symm ⊗ᵢ eX.symm))

/-- Independence of `repSLnBraiding` from the choice of `fundTensorObj` presentation: for *any*
isomorphisms `eX : X.obj ≅ fundTensorObj kX` and `eY : Y.obj ≅ fundTensorObj kY` with $n$-bounded
weights, `(repSLnBraiding X Y).hom` conjugates `fundTensorBraid kX kY`. -/
theorem repSLnBraiding_eq_of_iso [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    {X Y : RepSLn K q n}
    {m₁ m₂ : ℕ} {kX : Fin m₁ → ℕ} {kY : Fin m₂ → ℕ}
    (hkX : ∀ i, kX i ≤ n) (hkY : ∀ j, kY j ≤ n)
    (eX : X.obj ≅
      fundTensorObj K q n kX)
    (eY : Y.obj ≅
      fundTensorObj K q n kY) :
    (repSLnBraiding (isGenericQuantumParameter_of_transcendental hq) v n X Y).hom.hom =
      (eX.hom ⊗ₘ eY.hom) ≫
      (fundTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n kX kY).hom ≫
      (eY.inv ⊗ₘ eX.inv) := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let eX₀ := repSLnToFundTensorIso hqg n X
  let eY₀ := repSLnToFundTensorIso hqg n Y
  let kX₀ := upWeight (repSLnStrands hqg n X)
  let kY₀ := upWeight (repSLnStrands hqg n Y)
  have hnat := fundTensorBraid_natural hq hv (upWeight_le _) hkX (upWeight_le _) hkY
    (eX₀.inv ≫ eX.hom) (eY₀.inv ≫ eY.hom)
  have h := congrArg (fun φ ↦ (eX₀.hom ⊗ₘ eY₀.hom) ≫ φ ≫ (eY.inv ⊗ₘ eX.inv)) hnat
  have hL : (eX₀.hom ⊗ₘ eY₀.hom) ≫ ((eX₀.inv ≫ eX.hom) ⊗ₘ (eY₀.inv ≫ eY.hom)) ≫
      (fundTensorBraid hqg v n kX kY).hom ≫ (eY.inv ⊗ₘ eX.inv) =
      (eX.hom ⊗ₘ eY.hom) ≫ (fundTensorBraid hqg v n kX kY).hom ≫ (eY.inv ⊗ₘ eX.inv) := by
    rw [← Category.assoc (eX₀.hom ⊗ₘ eY₀.hom), MonoidalCategory.tensorHom_comp_tensorHom,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  have hR : (eX₀.hom ⊗ₘ eY₀.hom) ≫ (fundTensorBraid hqg v n kX₀ kY₀).hom ≫
      ((eY₀.inv ≫ eY.hom) ⊗ₘ (eX₀.inv ≫ eX.hom)) ≫ (eY.inv ⊗ₘ eX.inv) =
      (eX₀.hom ⊗ₘ eY₀.hom) ≫ (fundTensorBraid hqg v n kX₀ kY₀).hom ≫ (eY₀.inv ⊗ₘ eX₀.inv) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id, Category.comp_id]
  -- Unfold `repSLnBraiding` and `ObjectProperty.isoMk` in terms of `eX₀`, `eY₀`, `kX₀`, `kY₀`.
  change (eX₀.hom ⊗ₘ eY₀.hom) ≫ (fundTensorBraid hqg v n kX₀ kY₀).hom ≫ (eY₀.inv ⊗ₘ eX₀.inv) = _
  rw [← hR, ← hL]
  simpa only [Category.assoc] using h.symm

/-- Naturality of the braiding `repSLnBraiding` in both variables. -/
theorem repSLnBraiding_naturality [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    {X X' Y Y' : RepSLn K q n} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f.hom ⊗ₘ g.hom) ≫
        (repSLnBraiding (isGenericQuantumParameter_of_transcendental hq) v n X' Y').hom.hom =
      (repSLnBraiding (isGenericQuantumParameter_of_transcendental hq) v n X Y).hom.hom ≫
        (g.hom ⊗ₘ f.hom) := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let eX := repSLnToFundTensorIso hqg n X
  let eX' := repSLnToFundTensorIso hqg n X'
  let eY := repSLnToFundTensorIso hqg n Y
  let eY' := repSLnToFundTensorIso hqg n Y'
  have hnat := fundTensorBraid_natural hq hv (upWeight_le _) (upWeight_le _) (upWeight_le _)
    (upWeight_le _) (eX.inv ≫ f.hom ≫ eX'.hom) (eY.inv ≫ g.hom ≫ eY'.hom)
  rw [repSLnBraiding_eq_of_iso hq hv (upWeight_le _) (upWeight_le _) eX eY,
    repSLnBraiding_eq_of_iso hq hv (upWeight_le _) (upWeight_le _) eX' eY']
  have h := congrArg (fun φ ↦ (eX.hom ⊗ₘ eY.hom) ≫ φ ≫ (eY'.inv ⊗ₘ eX'.inv)) hnat
  simpa only [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h

/-- The first hexagon identity for the braiding `repSLnBraiding`, from the hexagon identity
`IteratedTensor.braid_tuplePrepend_right` for tensor products of fundamental representations. -/
theorem repSLnBraiding_hexagon_forward [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    (X Y Z : RepSLn K q n) :
    (α_ X.obj Y.obj Z.obj).hom ≫
        (repSLnBraiding (isGenericQuantumParameter_of_transcendental hq) v n X (Y ⊗ Z)).hom.hom ≫
        (α_ Y.obj Z.obj X.obj).hom =
      ((repSLnBraiding (isGenericQuantumParameter_of_transcendental hq) v n X Y).hom.hom ▷
          Z.obj) ≫ (α_ Y.obj X.obj Z.obj).hom ≫
        (Y.obj ◁ (repSLnBraiding (isGenericQuantumParameter_of_transcendental hq) v n
          X Z).hom.hom) := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  let eX := repSLnToFundTensorIso hqg n X
  let eY := repSLnToFundTensorIso hqg n Y
  let eZ := repSLnToFundTensorIso hqg n Z
  let kX := upWeight (repSLnStrands hqg n X)
  let kY := upWeight (repSLnStrands hqg n Y)
  let kZ := upWeight (repSLnStrands hqg n Z)
  let pYZ := ((fundTensor K q n).prependIso kY kZ).symm
  have hXY := repSLnBraiding_eq_of_iso hq hv (upWeight_le _) (upWeight_le _) eX eY
  have hXZ := repSLnBraiding_eq_of_iso hq hv (upWeight_le _) (upWeight_le _) eX eZ
  let eYZ : (Y ⊗ Z).obj ≅ fundTensorObj K q n (tuplePrepend kY kZ) := (eY ⊗ᵢ eZ) ≪≫ pYZ.symm
  have hXYZ := repSLnBraiding_eq_of_iso hq hv (upWeight_le _)
    (forall_tuplePrepend (P := (· ≤ n)) (upWeight_le _) (upWeight_le _)) eX eYZ
  refine hexagon_forward_of_iso eX eY eZ pYZ hXY hXZ hXYZ ?_
  simp only [fundTensorBraid_eq_braid]
  rw [← cancel_epi (fundTensorObj K q n kX ◁ pYZ.inv)]
  refine ((fundTensor K q n).braid_tuplePrepend_right (fundBraid hqg v n) kX kY kZ).trans ?_
  rw [whiskerLeft_inv_hom_assoc]
  rfl

/-- The second hexagon identity for the braiding `repSLnBraiding`, from the hexagon identity
`IteratedTensor.braid_tuplePrepend_left` for tensor products of fundamental representations. -/
theorem repSLnBraiding_hexagon_reverse [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    (X Y Z : RepSLn K q n) :
    (α_ X.obj Y.obj Z.obj).inv ≫
        (repSLnBraiding (isGenericQuantumParameter_of_transcendental hq) v n (X ⊗ Y) Z).hom.hom ≫
        (α_ Z.obj X.obj Y.obj).inv =
      (X.obj ◁ (repSLnBraiding (isGenericQuantumParameter_of_transcendental hq) v n
          Y Z).hom.hom) ≫ (α_ X.obj Z.obj Y.obj).inv ≫
        ((repSLnBraiding (isGenericQuantumParameter_of_transcendental hq) v n X Z).hom.hom ▷
          Y.obj) := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  let eX := repSLnToFundTensorIso hqg n X
  let eY := repSLnToFundTensorIso hqg n Y
  let eZ := repSLnToFundTensorIso hqg n Z
  let kX := upWeight (repSLnStrands hqg n X)
  let kY := upWeight (repSLnStrands hqg n Y)
  let kZ := upWeight (repSLnStrands hqg n Z)
  let pXY := ((fundTensor K q n).prependIso kX kY).symm
  have hYZ := repSLnBraiding_eq_of_iso hq hv (upWeight_le _) (upWeight_le _) eY eZ
  have hXZ := repSLnBraiding_eq_of_iso hq hv (upWeight_le _) (upWeight_le _) eX eZ
  let eXY : (X ⊗ Y).obj ≅ fundTensorObj K q n (tuplePrepend kX kY) := (eX ⊗ᵢ eY) ≪≫ pXY.symm
  have hXYZ := repSLnBraiding_eq_of_iso hq hv
    (forall_tuplePrepend (P := (· ≤ n)) (upWeight_le _) (upWeight_le _)) (upWeight_le _) eXY eZ
  refine hexagon_reverse_of_iso eX eY eZ pXY hYZ hXZ hXYZ ?_
  simp only [fundTensorBraid_eq_braid]
  rw [← cancel_epi (pXY.inv ▷ fundTensorObj K q n kZ)]
  refine ((fundTensor K q n).braid_tuplePrepend_left (fundBraid hqg v n) kX kY kZ).trans ?_
  rw [inv_hom_whiskerRight_assoc]
  rfl

/-- Braided monoidal category structure on $\mathcal{R}ep(\mathrm{SL}_n)$ given by the
$R$-matrix braiding `repSLnBraiding` with chosen $n$-th root $v^n = q$ (`arXiv:1210.6437v4`,
§6.2). -/
@[instance_reducible]
def repSLnBraidedCategory [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q) :
    BraidedCategory (RepSLn K q n) where
  braiding := repSLnBraiding (isGenericQuantumParameter_of_transcendental hq) v n
  braiding_naturality_right X {Y Z} g := ObjectProperty.hom_ext _ <| by
    have h := repSLnBraiding_naturality hq hv (𝟙 X) g
    rw [show (𝟙 X : X ⟶ X).hom = 𝟙 X.obj from rfl, id_tensorHom, tensorHom_id] at h
    exact h
  braiding_naturality_left {X Y} f Z := ObjectProperty.hom_ext _ <| by
    have h := repSLnBraiding_naturality hq hv f (𝟙 Z)
    rw [show (𝟙 Z : Z ⟶ Z).hom = 𝟙 Z.obj from rfl, id_tensorHom, tensorHom_id] at h
    exact h
  hexagon_forward X Y Z := ObjectProperty.hom_ext _ <| repSLnBraiding_hexagon_forward hq hv X Y Z
  hexagon_reverse X Y Z := ObjectProperty.hom_ext _ <| repSLnBraiding_hexagon_reverse hq hv X Y Z

/-- On `repFundTensor`, the braiding `repSLnBraiding` agrees with `fundTensorBraid` via
`repFundTensorIso`. -/
theorem repSLnBraiding_repFundTensor [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ)
    (hk : ∀ i, k i ≤ n) (hl : ∀ j, l j ≤ n) :
    let hqg := isGenericQuantumParameter_of_transcendental hq
    (repSLnBraiding hqg v n (repFundTensor K q n k) (repFundTensor K q n l)).hom.hom =
      ((repFundTensorIso q n k hk).hom ⊗ₘ (repFundTensorIso q n l hl).hom) ≫
      (fundTensorBraid hqg v n k l).hom ≫
      ((repFundTensorIso q n l hl).inv ⊗ₘ (repFundTensorIso q n k hk).inv) :=
  repSLnBraiding_eq_of_iso hq hv hk hl
    (repFundTensorIso q n k hk)
    (repFundTensorIso q n l hl)

/-- On two single fundamental representations `repSLnFund k` and `repSLnFund l`, `repSLnBraiding`
reduces directly to `fundBraid k l`. -/
theorem repSLnBraiding_repSLnFund [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    {k l : ℕ} (hk0 : 0 < k) (hkn : k < n) (hl0 : 0 < l) (hln : l < n) :
    let hqg := isGenericQuantumParameter_of_transcendental hq
    (repSLnBraiding hqg v n (repSLnFund K q n k hk0 hkn)
        (repSLnFund K q n l hl0 hln)).hom.hom =
      (fundBraid hqg v n k l).hom := by
  intro hqg
  let eK : (repSLnFund K q n k hk0 hkn).obj ≅ fundTensorObj K q n ![k] :=
    (ρ_ (fundObj K q n k)).symm
  let eL : (repSLnFund K q n l hl0 hln).obj ≅ fundTensorObj K q n ![l] :=
    (ρ_ (fundObj K q n l)).symm
  have hk : ∀ i : Fin 1, (![k] : Fin 1 → ℕ) i ≤ n := fun i ↦ by fin_cases i; dsimp; omega
  have hl : ∀ j : Fin 1, (![l] : Fin 1 → ℕ) j ≤ n := fun j ↦ by fin_cases j; dsimp; omega
  have h := repSLnBraiding_eq_of_iso hq hv hk hl eK eL
  rw [h]
  exact fundTensorBraid_single_hom hqg v n k l
/-- The braiding of the braided category `repSLnBraidedCategory` is the $R$-matrix braiding
`repSLnBraiding`. -/
theorem repSLnBraidedCategory_braiding [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    (X Y : RepSLn K q n) :
    letI := repSLnBraidedCategory hq hv
    (β_ X Y) = repSLnBraiding (isGenericQuantumParameter_of_transcendental hq) v n X Y := by rfl
end RepSLnBraided
end Papers.arxiv_1210_6437
