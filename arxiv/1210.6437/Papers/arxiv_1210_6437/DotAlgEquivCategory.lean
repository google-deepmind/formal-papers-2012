/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotAlgForward
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel

/-!
# The presented finite-weight algebra is the algebra of morphisms of $\dot{U}(\mathfrak{gl}_m)$

For a generic parameter `u : Kˣ` and a weight block `S = {ν | P ν ∧ weightSum ν = c}`, the
homomorphism `dotAlgToOfFinset` from the algebra `DotAlgRing K u S` presented by generators and
relations to the algebra `DotAlgOfFinset K (u : K) P S` of matrices of morphisms of the category
$\dot{U}(\mathfrak{gl}_m)$ is an isomorphism (`dotAlgRingEquivDotAlgOfFinset`).

The inverse comes from the universal property of the category. The algebra `A = DotAlgRing K u S`
with its idempotents $\mathbf{1}_\nu$ is the category `BlockCat K u S` whose objects are the
weights and whose morphisms from `k` to `l` are the elements of $\mathbf{1}_l A \mathbf{1}_k$.
The divided powers of `A` satisfy the relations (4.1) to (4.5) of `arXiv:1210.6437v4`
(`DotAlgDivided.lean`), so they define a functor from $\dot{U}(\mathfrak{gl}_m)$ to `BlockCat`,
and summing the images of the entries of a matrix gives the inverse homomorphism.

## Main results

* `dotAlgRingEquivDotAlgOfFinset`: the isomorphism
  `DotAlgRing K u S ≃ₐ[K] DotAlgOfFinset K (u : K) P S`.
* `dotAlgTruncEquivDotAlgQuot`:
  $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K \cong \dot{\mathcal{A}}(\mathfrak{gl}_m)/I_{\lambda(K)}$
  for $0 \le K \le m n$ (`arXiv:1210.6437v4`, §4.4).
* `finiteDimensional_dotAlgQuot`, `finiteDimensional_dotAlgTrunc`: both algebras are
  finite-dimensional.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section BlockCategory

open DotAlgRing

variable {K : Type u} [Field K] {u : Kˣ} {m : ℕ} {S : Finset (GlWeight m)}

/-! ### The subspaces $\mathbf{1}_l A \mathbf{1}_k$ -/

/-- The subspace $\mathbf{1}_l A \mathbf{1}_k$ of `A = DotAlgRing K u S`, for arbitrary weights
`k` and `l`. It is zero unless both lie in `S`. -/
private def blockSubmodule (u : Kˣ) (S : Finset (GlWeight m)) (k l : GlWeight m) :
    Submodule K (DotAlgRing K u S) :=
  LinearMap.eqLocus
    (LinearMap.mulRight K (weightIdemp u k) ∘ₗ LinearMap.mulLeft K (weightIdemp u l)) LinearMap.id

private theorem mem_blockSubmodule {k l : GlWeight m} {a : DotAlgRing K u S} :
    a ∈ blockSubmodule u S k l ↔ weightIdemp u l * a * weightIdemp u k = a :=
  Iff.rfl

private theorem weightIdemp_mul_self (ν : GlWeight m) :
    weightIdemp (R := K) (S := S) u ν * weightIdemp u ν = weightIdemp u ν := by
  simp [weightIdemp_mul_weightIdemp]

private theorem weightIdemp_mul_mul_weightIdemp_mem (k l : GlWeight m) (a : DotAlgRing K u S) :
    weightIdemp u l * a * weightIdemp u k ∈ blockSubmodule u S k l := by
  rw [mem_blockSubmodule, mul_assoc, mul_assoc, weightIdemp_mul_self, ← mul_assoc, ← mul_assoc,
    weightIdemp_mul_self]

private theorem weightIdemp_mul_of_mem {k l : GlWeight m} {a : DotAlgRing K u S}
    (ha : a ∈ blockSubmodule u S k l) : weightIdemp u l * a = a := by
  rw [← mem_blockSubmodule.mp ha, ← mul_assoc, ← mul_assoc, weightIdemp_mul_self]

private theorem mul_weightIdemp_of_mem {k l : GlWeight m} {a : DotAlgRing K u S}
    (ha : a ∈ blockSubmodule u S k l) : a * weightIdemp u k = a := by
  rw [← mem_blockSubmodule.mp ha, mul_assoc, weightIdemp_mul_self]

private theorem mul_mem_blockSubmodule {k l n : GlWeight m} {a b : DotAlgRing K u S}
    (ha : a ∈ blockSubmodule u S l n) (hb : b ∈ blockSubmodule u S k l) :
    a * b ∈ blockSubmodule u S k n := by
  rw [mem_blockSubmodule, ← mul_assoc, weightIdemp_mul_of_mem ha, mul_assoc,
    mul_weightIdemp_of_mem hb]

/-- $\mathbf{1}_n A \mathbf{1}_{l'} \cdot \mathbf{1}_l A \mathbf{1}_k = 0$ for $l \ne l'$. -/
private theorem mul_eq_zero_of_mem_blockSubmodule {k l l' n : GlWeight m} {a b : DotAlgRing K u S}
    (ha : a ∈ blockSubmodule u S l' n) (hb : b ∈ blockSubmodule u S k l) (h : l' ≠ l) :
    a * b = 0 := by
  rw [← mul_weightIdemp_of_mem ha, ← weightIdemp_mul_of_mem hb, mul_assoc,
    ← mul_assoc (weightIdemp u l'), weightIdemp_mul_weightIdemp]
  simp [h]

private theorem eq_zero_of_mem_blockSubmodule {k l : GlWeight m} {a : DotAlgRing K u S}
    (ha : a ∈ blockSubmodule u S k l) (h : ¬(k ∈ S ∧ l ∈ S)) : a = 0 := by
  rw [← mem_blockSubmodule.mp ha]
  rcases not_and_or.mp h with h | h <;> simp [weightIdemp_of_notMem h]

/-! ### The category of blocks of `DotAlgRing` -/

/-- The category whose objects are the weights of $\mathfrak{gl}_m$ and whose morphisms from `k`
to `l` are the elements of $\mathbf{1}_l A \mathbf{1}_k$, for `A = DotAlgRing K u S`. Composition
is multiplication. -/
private structure BlockCat (K : Type u) [Field K] (u : Kˣ) {m : ℕ}
    (S : Finset (GlWeight m)) where
  /-- The weight underlying an object. -/
  weight : GlWeight m

private instance : Category.{u} (BlockCat K u S) where
  Hom X Y := blockSubmodule u S X.weight Y.weight
  id X := ⟨weightIdemp u X.weight, by rw [mem_blockSubmodule, weightIdemp_mul_self,
    weightIdemp_mul_self]⟩
  comp f g := ⟨g.val * f.val, mul_mem_blockSubmodule g.property f.property⟩
  id_comp f := Subtype.ext (mul_weightIdemp_of_mem f.property)
  comp_id f := Subtype.ext (weightIdemp_mul_of_mem f.property)
  assoc f g h := Subtype.ext (mul_assoc h.val g.val f.val).symm

private instance : Preadditive (BlockCat K u S) where
  homGroup X Y := inferInstanceAs (AddCommGroup (blockSubmodule u S X.weight Y.weight))
  add_comp _ _ _ f₁ f₂ g := Subtype.ext (mul_add g.val f₁.val f₂.val)
  comp_add _ _ _ f g₁ g₂ := Subtype.ext (add_mul g₁.val g₂.val f.val)

private instance : Linear K (BlockCat K u S) where
  homModule X Y := inferInstanceAs (Module K (blockSubmodule u S X.weight Y.weight))
  smul_comp _ _ _ c f g := Subtype.ext (mul_smul_comm c g.val f.val)
  comp_smul _ _ _ f c g := Subtype.ext (smul_mul_assoc c g.val f.val)

/-- The element of `DotAlgRing K u S` underlying a morphism of `BlockCat`. -/
private def blockVal (X Y : BlockCat K u S) : (X ⟶ Y) →ₗ[K] DotAlgRing K u S :=
  (blockSubmodule u S X.weight Y.weight).subtype

private theorem blockVal_injective (X Y : BlockCat K u S) : Function.Injective (blockVal X Y) :=
  Subtype.val_injective

private theorem blockVal_mem {X Y : BlockCat K u S} (f : X ⟶ Y) :
    blockVal X Y f ∈ blockSubmodule u S X.weight Y.weight :=
  f.property

private theorem blockVal_id (X : BlockCat K u S) : blockVal X X (𝟙 X) = weightIdemp u X.weight :=
  rfl

private theorem blockVal_comp {X Y Z : BlockCat K u S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    blockVal X Z (f ≫ g) = blockVal Y Z g * blockVal X Y f :=
  rfl

/-- The morphism `X ⟶ Y` of `BlockCat` cut out of `a` by the idempotents of `X` and `Y`:
$\mathbf{1}_Y a \mathbf{1}_X$. -/
private def blockOf (X Y : BlockCat K u S) : DotAlgRing K u S →ₗ[K] (X ⟶ Y) :=
  LinearMap.codRestrict (blockSubmodule u S X.weight Y.weight)
    (LinearMap.mulRight K (weightIdemp u X.weight) ∘ₗ LinearMap.mulLeft K (weightIdemp u Y.weight))
    (weightIdemp_mul_mul_weightIdemp_mem X.weight Y.weight)

private theorem blockVal_blockOf (X Y : BlockCat K u S) (a : DotAlgRing K u S) :
    blockVal X Y (blockOf X Y a) = weightIdemp u Y.weight * a * weightIdemp u X.weight :=
  rfl

private theorem blockOf_one (X : BlockCat K u S) : blockOf X X 1 = 𝟙 X :=
  blockVal_injective X X <| by rw [blockVal_blockOf, mul_one, weightIdemp_mul_self, blockVal_id]

/-- `blockOf X Y a` only depends on $a \mathbf{1}_X$. -/
private theorem blockOf_congr {X Y : BlockCat K u S} {a b : DotAlgRing K u S}
    (h : a * weightIdemp u X.weight = b * weightIdemp u X.weight) : blockOf X Y a = blockOf X Y b :=
  blockVal_injective X Y <| by rw [blockVal_blockOf, blockVal_blockOf, mul_assoc, h, mul_assoc]

/-- If $b \mathbf{1}_X = \mathbf{1}_Y b$, then composing with the block of `b` from `X` to `Y` is
right multiplication by `b`. -/
private theorem blockOf_comp_blockOf {X Y Z : BlockCat K u S} {b : DotAlgRing K u S}
    (hb : b * weightIdemp u X.weight = weightIdemp u Y.weight * b) (a : DotAlgRing K u S) :
    blockOf X Y b ≫ blockOf Y Z a = blockOf X Z (a * b) :=
  blockVal_injective X Z <| by
    have h : weightIdemp u Y.weight * (b * weightIdemp u X.weight) =
        b * weightIdemp u X.weight := by
      rw [hb, ← mul_assoc, weightIdemp_mul_self]
    rw [blockVal_comp, blockVal_blockOf, blockVal_blockOf, blockVal_blockOf]
    simp only [mul_assoc, h]

/-! ### The functor from $\dot{U}(\mathfrak{gl}_m)$ to the category of blocks -/

/-- $[2]_u \ne 0$ for a generic parameter. -/
private theorem units_add_inv_ne_zero (hq : IsGenericQuantumParameter (u : K)) :
    (u : K) + ((u⁻¹ : Kˣ) : K) ≠ 0 := by
  rw [Units.val_inv_eq_inv_val, ← quantumInteger_two hq.sub_inv_ne_zero]
  exact quantumInteger_ne_zero hq (by omega)

/-- The Serre relation (4.3) of `arXiv:1210.6437v4` for the divided powers of $E$ in
`DotAlgRing`. -/
private theorem dotAlgEDiv_serre (hq : IsGenericQuantumParameter (u : K)) {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    dotAlgEDiv (u := u) (S := S) i 1 * dotAlgEDiv j 1 * dotAlgEDiv i 1 =
      dotAlgEDiv i 2 * dotAlgEDiv j 1 + dotAlgEDiv j 1 * dotAlgEDiv i 2 := by
  have h2 : ((u : K) + ((u⁻¹ : Kˣ) : K)) • dotAlgEDiv (S := S) i 2 = genE u i * genE u i := by
    rw [Units.val_inv_eq_inv_val, ← quantumInteger_two hq.sub_inv_ne_zero]
    exact (genE_mul_dotAlgEDiv hq i 1).symm.trans (by rw [dotAlgEDiv_one hq.sub_inv_ne_zero])
  rw [dotAlgEDiv_one hq.sub_inv_ne_zero, dotAlgEDiv_one hq.sub_inv_ne_zero]
  apply smul_right_injective _ (units_add_inv_ne_zero hq)
  dsimp only
  rw [smul_add, ← smul_mul_assoc _ (dotAlgEDiv i 2), ← mul_smul_comm _ _ (dotAlgEDiv i 2), h2,
    ← mul_assoc]
  exact (serre_e hadj).symm

/-- The Serre relation (4.3) of `arXiv:1210.6437v4` for the divided powers of $F$ in
`DotAlgRing`. -/
private theorem dotAlgFDiv_serre (hq : IsGenericQuantumParameter (u : K)) {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    dotAlgFDiv (u := u) (S := S) i 1 * dotAlgFDiv j 1 * dotAlgFDiv i 1 =
      dotAlgFDiv i 2 * dotAlgFDiv j 1 + dotAlgFDiv j 1 * dotAlgFDiv i 2 := by
  have h2 : ((u : K) + ((u⁻¹ : Kˣ) : K)) • dotAlgFDiv (S := S) i 2 = genF u i * genF u i := by
    rw [Units.val_inv_eq_inv_val, ← quantumInteger_two hq.sub_inv_ne_zero]
    exact (dotAlgFDiv_mul_genF hq i 1).symm.trans (by rw [dotAlgFDiv_one hq.sub_inv_ne_zero])
  rw [dotAlgFDiv_one hq.sub_inv_ne_zero, dotAlgFDiv_one hq.sub_inv_ne_zero]
  apply smul_right_injective _ (units_add_inv_ne_zero hq)
  dsimp only
  rw [smul_add, ← smul_mul_assoc _ (dotAlgFDiv i 2), ← mul_smul_comm _ _ (dotAlgFDiv i 2), h2,
    ← mul_assoc]
  exact (serre_f hadj).symm

private theorem sub_nsmul_add_nsmul {t r s : ℕ} (htr : t ≤ r) (hts : t ≤ s) (k α : GlWeight m) :
    k - s • α + r • α = k + (r - t) • α - (s - t) • α := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le htr
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hts
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, add_nsmul, add_nsmul]
  abel

variable (u S) in
/-- The divided powers $E_i^{(r)}$, $F_i^{(r)}$ of `DotAlgRing K u S`, as morphisms of
`BlockCat`. -/
private def blockData : DotGeneratorData m (BlockCat K u S) where
  obj := BlockCat.mk
  mapE i r k l := blockOf ⟨k⟩ ⟨l⟩ (dotAlgEDiv i r)
  mapF i r k l := blockOf ⟨k⟩ ⟨l⟩ (dotAlgFDiv i r)

variable (K u S) in
/-- The image of the weight `k` under the functor induced by `blockData`. -/
private abbrev blockObj (k : GlWeight m) : BlockCat K u S :=
  ((blockData (K := K) u S).freeFunctor K).obj (FreeDotUqGl.ofWeight k)

private theorem blockData_map_divE (i : Fin (m - 1)) (r : ℕ) {k l : GlWeight m}
    (h : l = k + r • simpleRoot i) :
    ((blockData (K := K) u S).freeFunctor K).map (FreeDotUqGl.divE i r k l) =
      blockOf (blockObj K u S k) (blockObj K u S l) (dotAlgEDiv i r) :=
  (blockData (K := K) u S).freeFunctor_map_divE K i r h

private theorem blockData_map_divF (i : Fin (m - 1)) (r : ℕ) {k l : GlWeight m}
    (h : l = k - r • simpleRoot i) :
    ((blockData (K := K) u S).freeFunctor K).map (FreeDotUqGl.divF i r k l) =
      blockOf (blockObj K u S k) (blockObj K u S l) (dotAlgFDiv i r) :=
  (blockData (K := K) u S).freeFunctor_map_divF K i r h

/-- Composing with $E_i^{(r)}$ out of the weight `k` is right multiplication by $E_i^{(r)}$. -/
private theorem blockOf_eDiv_comp (i : Fin (m - 1)) (r : ℕ) {k l : GlWeight m}
    (hl : l = k + r • simpleRoot i) {Z : BlockCat K u S} (a : DotAlgRing K u S) :
    blockOf (blockObj K u S k) (blockObj K u S l) (dotAlgEDiv i r) ≫
        blockOf (blockObj K u S l) Z a =
      blockOf (blockObj K u S k) Z (a * dotAlgEDiv i r) :=
  blockOf_comp_blockOf (hl ▸ dotAlgEDiv_mul_weightIdemp i r k) a

/-- Composing with $F_i^{(r)}$ out of the weight `k` is right multiplication by $F_i^{(r)}$. -/
private theorem blockOf_fDiv_comp (i : Fin (m - 1)) (r : ℕ) {k l : GlWeight m}
    (hl : l = k - r • simpleRoot i) {Z : BlockCat K u S} (a : DotAlgRing K u S) :
    blockOf (blockObj K u S k) (blockObj K u S l) (dotAlgFDiv i r) ≫
        blockOf (blockObj K u S l) Z a =
      blockOf (blockObj K u S k) Z (a * dotAlgFDiv i r) :=
  blockOf_comp_blockOf (hl ▸ dotAlgFDiv_mul_weightIdemp i r k) a

/-- The relations (4.1) to (4.5) of `arXiv:1210.6437v4` hold in `BlockCat`. -/
private theorem blockData_rel (hq : IsGenericQuantumParameter (u : K))
    {X Y : FreeDotUqGl K m} {f g : X ⟶ Y} (hrel : DotRel K (u : K) m f g) :
    ((blockData (K := K) u S).freeFunctor K).map f =
      ((blockData (K := K) u S).freeFunctor K).map g := by
  cases hrel with
  | zero_E i k =>
    rw [blockData_map_divE i 0 (by rw [zero_nsmul, add_zero]), dotAlgEDiv_zero,
      CategoryTheory.Functor.map_id]
    exact blockOf_one _
  | zero_F i k =>
    rw [blockData_map_divF i 0 (by rw [zero_nsmul, sub_zero]), dotAlgFDiv_zero,
      CategoryTheory.Functor.map_id]
    exact blockOf_one _
  | @switch i r s k l n hl hn =>
    have hterm : ∀ t ∈ Finset.range (min r s + 1),
        ((blockData (K := K) u S).freeFunctor K).map
          (qBinom (u : K) (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
            (FreeDotUqGl.divE i (r - t) k (k + (r - t) • simpleRoot i) ≫
              FreeDotUqGl.divF i (s - t) (k + (r - t) • simpleRoot i) n)) =
          blockOf (blockObj K u S k) (blockObj K u S n)
            (qBinom (u : K) (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
              (dotAlgFDiv i (s - t) * dotAlgEDiv i (r - t))) := by
      intro t ht
      have htr : t ≤ r ∧ t ≤ s := by have := Finset.mem_range.mp ht; omega
      have hn' : n = k + (r - t) • simpleRoot i - (s - t) • simpleRoot i := by
        rw [hn, hl]; exact sub_nsmul_add_nsmul htr.left htr.right k _
      rw [Functor.map_smul, Functor.map_comp, blockData_map_divE i (r - t) rfl,
        blockData_map_divF i (s - t) hn', blockOf_eDiv_comp i (r - t) rfl, map_smul]
    rw [Functor.map_comp, blockData_map_divF i s hl, blockData_map_divE i r hn,
      blockOf_fDiv_comp i s hl, Functor.map_sum, Finset.sum_congr rfl hterm, ← map_sum]
    refine blockOf_congr (?_ : _ * weightIdemp u k = _ * weightIdemp u k)
    rw [dotAlgEDiv_mul_dotAlgFDiv_mul_weightIdemp hq, Finset.sum_mul]
    simp only [smul_mul_assoc]
  | @comm_EF i j hij r s k l l' n hl hl' hn =>
    have hn' : n = l' - s • simpleRoot j := by rw [hn, hl, hl']; abel
    rw [Functor.map_comp, Functor.map_comp, blockData_map_divF j s hl, blockData_map_divE i r hn,
      blockData_map_divE i r hl', blockData_map_divF j s hn', blockOf_fDiv_comp j s hl,
      blockOf_eDiv_comp i r hl', dotAlgEDiv_comm_dotAlgFDiv hij r s]
  | @serre_E i j hadj k a b c d n ha hb hn hc hd =>
    have ha' : a = k + 1 • simpleRoot i := by rw [ha, one_nsmul]
    have hb' : b = a + 1 • simpleRoot j := by rw [hb, one_nsmul]
    have hn' : n = b + 1 • simpleRoot i := by rw [hn, one_nsmul]
    have hc' : c = k + 1 • simpleRoot j := by rw [hc, one_nsmul]
    have hcn : n = c + 2 • simpleRoot i := by rw [hn, hb, ha, hc, two_nsmul]; abel
    have hdn : n = d + 1 • simpleRoot j := by rw [hn, hb, ha, hd, two_nsmul, one_nsmul]; abel
    rw [Functor.map_comp, Functor.map_comp, Functor.map_add, Functor.map_comp, Functor.map_comp,
      blockData_map_divE i 1 ha', blockData_map_divE j 1 hb', blockData_map_divE i 1 hn',
      blockData_map_divE j 1 hc', blockData_map_divE i 2 hcn, blockData_map_divE i 2 hd,
      blockData_map_divE j 1 hdn, blockOf_eDiv_comp j 1 hb', blockOf_eDiv_comp i 1 ha',
      blockOf_eDiv_comp j 1 hc', blockOf_eDiv_comp i 2 hd, ← map_add,
      dotAlgEDiv_serre hq hadj]
  | @serre_F i j hadj k a b c d n ha hb hn hc hd =>
    have ha' : a = k - 1 • simpleRoot i := by rw [ha, one_nsmul]
    have hb' : b = a - 1 • simpleRoot j := by rw [hb, one_nsmul]
    have hn' : n = b - 1 • simpleRoot i := by rw [hn, one_nsmul]
    have hc' : c = k - 1 • simpleRoot j := by rw [hc, one_nsmul]
    have hcn : n = c - 2 • simpleRoot i := by rw [hn, hb, ha, hc, two_nsmul]; abel
    have hdn : n = d - 1 • simpleRoot j := by rw [hn, hb, ha, hd, two_nsmul, one_nsmul]; abel
    rw [Functor.map_comp, Functor.map_comp, Functor.map_add, Functor.map_comp, Functor.map_comp,
      blockData_map_divF i 1 ha', blockData_map_divF j 1 hb', blockData_map_divF i 1 hn',
      blockData_map_divF j 1 hc', blockData_map_divF i 2 hcn, blockData_map_divF i 2 hd,
      blockData_map_divF j 1 hdn, blockOf_fDiv_comp j 1 hb', blockOf_fDiv_comp i 1 ha',
      blockOf_fDiv_comp j 1 hc', blockOf_fDiv_comp i 2 hd, ← map_add,
      dotAlgFDiv_serre hq hadj]
  | @comm_E i j hfar r s k l l' n hl hl' hn =>
    have hn' : n = l' + s • simpleRoot j := by rw [hn, hl, hl']; abel
    rw [Functor.map_comp, Functor.map_comp, blockData_map_divE j s hl, blockData_map_divE i r hn,
      blockData_map_divE i r hl', blockData_map_divE j s hn', blockOf_eDiv_comp j s hl,
      blockOf_eDiv_comp i r hl', dotAlgEDiv_comm hfar r s]
  | @comm_F i j hfar r s k l l' n hl hl' hn =>
    have hn' : n = l' - s • simpleRoot j := by rw [hn, hl, hl']; abel
    rw [Functor.map_comp, Functor.map_comp, blockData_map_divF j s hl, blockData_map_divF i r hn,
      blockData_map_divF i r hl', blockData_map_divF j s hn', blockOf_fDiv_comp j s hl,
      blockOf_fDiv_comp i r hl', dotAlgFDiv_comm hfar r s]
  | @div_E i r s k l n hl hn =>
    have hn' : n = k + (r + s) • simpleRoot i := by rw [hn, hl, add_nsmul, add_assoc]
    rw [Functor.map_comp, blockData_map_divE i r hl, blockData_map_divE i s hn,
      blockOf_eDiv_comp i r hl, Functor.map_smul, blockData_map_divE i (r + s) hn',
      ← map_smul, dotAlgEDiv_mul_dotAlgEDiv hq i r s]
  | @div_F i r s k l n hl hn =>
    have hn' : n = k - (r + s) • simpleRoot i := by rw [hn, hl, add_nsmul, sub_sub]
    rw [Functor.map_comp, blockData_map_divF i r hl, blockData_map_divF i s hn,
      blockOf_fDiv_comp i r hl, Functor.map_smul, blockData_map_divF i (r + s) hn',
      ← map_smul, dotAlgFDiv_mul_dotAlgFDiv hq i r s]

variable (P : GlWeight m → Prop)

/-- The functor from the weight-restricted quotient of $\dot{U}(\mathfrak{gl}_m)$ to `BlockCat`
sending $E_i^{(r)} \mathbf{1}_{\underline{k}}$ and $F_i^{(r)} \mathbf{1}_{\underline{k}}$ to the
divided powers of `DotAlgRing K u S`. -/
private def blockFunctor (hq : IsGenericQuantumParameter (u : K)) (hS : ∀ k ∈ S, P k) :
    DotUqGlSubQuot K (u : K) m P ⥤ BlockCat K u S :=
  DotUqGlSubQuot.lift P
    ((blockData (K := K) u S).functor fun _ _ _ _ h ↦ blockData_rel hq h)
    fun k hk ↦ blockVal_injective _ _ <| by
      rw [CategoryTheory.Functor.map_id, blockVal_id, map_zero]
      exact weightIdemp_of_notMem fun h ↦ hk (hS k h)

private instance blockFunctor_additive (hq : IsGenericQuantumParameter (u : K))
    (hS : ∀ k ∈ S, P k) : (blockFunctor P hq hS).Additive := by
  unfold blockFunctor; infer_instance

private instance blockFunctor_linear (hq : IsGenericQuantumParameter (u : K))
    (hS : ∀ k ∈ S, P k) : (blockFunctor P hq hS).Linear K := by
  unfold blockFunctor; infer_instance

variable {P} (hq : IsGenericQuantumParameter (u : K)) (hS : ∀ k ∈ S, P k)

private theorem blockFunctor_obj_weight (k : GlWeight m) :
    ((blockFunctor P hq hS).obj ((toDotSubQuot K (u : K) m P).obj (DotUqGl.obj k))).weight = k :=
  rfl

/-- The functor sends $E_i^{(r)} \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$ to
$\mathbf{1}_l E_i^{(r)} \mathbf{1}_k$, for all weights `k` and `l`. -/
private theorem blockVal_blockFunctor_map_divE (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m) :
    blockVal _ _ ((blockFunctor P hq hS).map
        ((toDotSubQuot K (u : K) m P).map (DotUqGl.divE i r k l))) =
      weightIdemp u l * dotAlgEDiv i r * weightIdemp u k := by
  by_cases h : l = k + r • simpleRoot i
  · exact congrArg Subtype.val
      ((blockData (K := K) u S).functor_map_divE (fun _ _ _ _ h ↦ blockData_rel hq h) i r h)
  · rw [DotUqGl.divE_eq_zero i r h, Functor.map_zero, Functor.map_zero, map_zero, mul_assoc,
      dotAlgEDiv_mul_weightIdemp, ← mul_assoc, weightIdemp_mul_weightIdemp]
    simp only [h, ↓reduceIte, zero_mul]

/-- The functor sends $F_i^{(r)} \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$ to
$\mathbf{1}_l F_i^{(r)} \mathbf{1}_k$, for all weights `k` and `l`. -/
private theorem blockVal_blockFunctor_map_divF (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m) :
    blockVal _ _ ((blockFunctor P hq hS).map
        ((toDotSubQuot K (u : K) m P).map (DotUqGl.divF i r k l))) =
      weightIdemp u l * dotAlgFDiv i r * weightIdemp u k := by
  by_cases h : l = k - r • simpleRoot i
  · exact congrArg Subtype.val
      ((blockData (K := K) u S).functor_map_divF (fun _ _ _ _ h ↦ blockData_rel hq h) i r h)
  · rw [DotUqGl.divF_eq_zero i r h, Functor.map_zero, Functor.map_zero, map_zero, mul_assoc,
      dotAlgFDiv_mul_weightIdemp, ← mul_assoc, weightIdemp_mul_weightIdemp]
    simp only [h, ↓reduceIte, zero_mul]

/-! ### The inverse homomorphism -/

open DotAlgOfFinset

/-- The linear map `DotAlgOfFinset K (u : K) P S →ₗ[K] DotAlgRing K u S` summing the images of
the entries of a matrix under `blockFunctor`. -/
private def ofFinsetToRingLinear : DotAlgOfFinset K (u : K) P S →ₗ[K] DotAlgRing K u S where
  toFun a := ∑ l : S, ∑ k : S, blockVal _ _ ((blockFunctor P hq hS).map (a (l, k)))
  map_add' a b := by simp only [DotAlgOfFinset.add_apply, Functor.map_add, map_add, sum_add_distrib]
  map_smul' c a := by
    simp only [DotAlgOfFinset.smul_apply, Functor.map_smul, map_smul, smul_sum, RingHom.id_apply]

private theorem ofFinsetToRingLinear_apply (a : DotAlgOfFinset K (u : K) P S) :
    ofFinsetToRingLinear hq hS a =
      ∑ l : S, ∑ k : S, blockVal _ _ ((blockFunctor P hq hS).map (a (l, k))) :=
  rfl

/-- The image of a single entry `f : k ⟶ l` is the image of `f` under `blockFunctor`. -/
private theorem ofFinsetToRingLinear_single {k l : GlWeight m}
    (f : (toDotSubQuot K (u : K) m P).obj (DotUqGl.obj k) ⟶
      (toDotSubQuot K (u : K) m P).obj (DotUqGl.obj l)) :
    ofFinsetToRingLinear hq hS (single k l f) = blockVal _ _ ((blockFunctor P hq hS).map f) := by
  by_cases hkl : k ∈ S ∧ l ∈ S
  · rw [ofFinsetToRingLinear_apply, Finset.sum_eq_single ⟨l, hkl.right⟩ _ (by simp),
      Finset.sum_eq_single ⟨k, hkl.left⟩ _ (by simp), single_apply_self]
    · intro k' _ hk'
      rw [single_apply_of_ne f fun h ↦ hk' (Subtype.ext h.left), Functor.map_zero, map_zero]
    · intro l' _ hl'
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      rw [single_apply_of_ne f fun h ↦ hl' (Subtype.ext h.right), Functor.map_zero, map_zero]
  · rw [show blockVal _ _ ((blockFunctor P hq hS).map f) = 0 from
      eq_zero_of_mem_blockSubmodule (blockVal_mem _) hkl]
    rcases not_and_or.mp hkl with h | h
    · rw [single_eq_zero_of_notMem _ h, map_zero]
    · rw [single_eq_zero_of_notMem_right _ h, map_zero]

/-- `ofFinsetToRingLinear` is multiplicative on single entries. -/
private theorem ofFinsetToRingLinear_single_mul_single {k l l' n : GlWeight m} (hl : l ∈ S)
    (g : (toDotSubQuot K (u : K) m P).obj (DotUqGl.obj l') ⟶
      (toDotSubQuot K (u : K) m P).obj (DotUqGl.obj n))
    (f : (toDotSubQuot K (u : K) m P).obj (DotUqGl.obj k) ⟶
      (toDotSubQuot K (u : K) m P).obj (DotUqGl.obj l)) :
    ofFinsetToRingLinear hq hS (single l' n g * single k l f) =
      ofFinsetToRingLinear hq hS (single l' n g) * ofFinsetToRingLinear hq hS (single k l f) := by
  rw [ofFinsetToRingLinear_single, ofFinsetToRingLinear_single]
  by_cases h : l' = l
  · subst h
    rw [single_mul_single hl, ofFinsetToRingLinear_single, Functor.map_comp, blockVal_comp]
  · rw [single_mul_single_of_ne (Ne.symm h), map_zero]
    exact (mul_eq_zero_of_mem_blockSubmodule (blockVal_mem _) (blockVal_mem _) h).symm

private theorem ofFinsetToRingLinear_one : ofFinsetToRingLinear hq hS 1 = 1 := by
  rw [← DotAlgOfFinset.sum_idemp, map_sum, ← DotAlgRing.sum_idemp (u := u)]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← single_id ν.property, ofFinsetToRingLinear_single, CategoryTheory.Functor.map_id,
    blockVal_id, blockFunctor_obj_weight, weightIdemp_coe]

private theorem ofFinsetToRingLinear_mul (a b : DotAlgOfFinset K (u : K) P S) :
    ofFinsetToRingLinear hq hS (a * b) =
      ofFinsetToRingLinear hq hS a * ofFinsetToRingLinear hq hS b := by
  rw [eq_sum_single a, eq_sum_single b]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      ofFinsetToRingLinear_single_mul_single hq hS l.property _ _

/-- The algebra homomorphism `DotAlgOfFinset K (u : K) P S →ₐ[K] DotAlgRing K u S` summing the
images of the entries of a matrix under `blockFunctor`. -/
private def ofFinsetToRing : DotAlgOfFinset K (u : K) P S →ₐ[K] DotAlgRing K u S :=
  AlgHom.ofLinearMap (ofFinsetToRingLinear hq hS) (ofFinsetToRingLinear_one hq hS)
    (ofFinsetToRingLinear_mul hq hS)

private theorem ofFinsetToRing_apply (a : DotAlgOfFinset K (u : K) P S) :
    ofFinsetToRing hq hS a =
      ∑ l : S, ∑ k : S, blockVal _ _ ((blockFunctor P hq hS).map (a (l, k))) :=
  rfl

private theorem sum_weightIdemp_mul_mul_weightIdemp (a : DotAlgRing K u S) :
    ∑ l : S, ∑ k : S, weightIdemp u l.val * a * weightIdemp u k.val = a := by
  simp only [weightIdemp_coe, ← Finset.mul_sum, ← Finset.sum_mul, DotAlgRing.sum_idemp, one_mul,
    mul_one]

private theorem ofFinsetToRing_eDivElem (i : Fin (m - 1)) (r : ℕ) :
    ofFinsetToRing hq hS (eDivElem i r) = dotAlgEDiv i r := by
  simp only [ofFinsetToRing_apply, eDivElem_eq_ofHoms, ofHoms_apply,
    blockVal_blockFunctor_map_divE, sum_weightIdemp_mul_mul_weightIdemp]

private theorem ofFinsetToRing_fDivElem (i : Fin (m - 1)) (r : ℕ) :
    ofFinsetToRing hq hS (fDivElem i r) = dotAlgFDiv i r := by
  simp only [ofFinsetToRing_apply, fDivElem_eq_ofHoms, ofHoms_apply,
    blockVal_blockFunctor_map_divF, sum_weightIdemp_mul_mul_weightIdemp]

end BlockCategory

section Equiv

variable {K : Type u} [Field K] {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) {m : ℕ}
  (P : GlWeight m → Prop) (S : Finset (GlWeight m)) (c : ℤ)
  (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)

/-- `ofFinsetToRing` is a left inverse of `dotAlgToOfFinset`: the composite fixes the generators
$\mathbf{1}_\nu$, $E_i$ and $F_i$ of `DotAlgRing K u S`. -/
private theorem ofFinsetToRing_comp_dotAlgToOfFinset :
    (ofFinsetToRing hq fun k hk ↦ ((hS k).mp hk).left).comp (dotAlgToOfFinset hq P S c hS) =
      AlgHom.id K (DotAlgRing K u S) :=
  DotAlgRing.algHom_ext
    (fun ν ↦ by
      rw [AlgHom.comp_apply, dotAlgToOfFinset_idemp, ← DotAlgOfFinset.single_id ν.property]
      exact (ofFinsetToRingLinear_single hq _ _).trans (by
        rw [CategoryTheory.Functor.map_id, blockVal_id, blockFunctor_obj_weight,
          DotAlgRing.weightIdemp_coe, AlgHom.id_apply]))
    (fun i ↦ by
      rw [AlgHom.comp_apply, dotAlgToOfFinset_genE, ofFinsetToRing_eDivElem,
        dotAlgEDiv_one hq.sub_inv_ne_zero, AlgHom.id_apply])
    (fun i ↦ by
      rw [AlgHom.comp_apply, dotAlgToOfFinset_genF, ofFinsetToRing_fDivElem,
        dotAlgFDiv_one hq.sub_inv_ne_zero, AlgHom.id_apply])

/-- The presented algebra `DotAlgRing K u S` is the algebra `DotAlgOfFinset K (u : K) P S` of
matrices of morphisms of $\dot{U}(\mathfrak{gl}_m)$, for a generic parameter `u` and a weight
block `S = {ν | P ν ∧ weightSum ν = c}`. The isomorphism is `dotAlgToOfFinset`, sending
$\mathbf{1}_\nu$, $E_i$ and $F_i$ to the elements of the same names. -/
def dotAlgRingEquivDotAlgOfFinset : DotAlgRing K u S ≃ₐ[K] DotAlgOfFinset K (u : K) P S :=
  AlgEquiv.ofBijective (dotAlgToOfFinset hq P S c hS)
    ⟨Function.LeftInverse.injective (g := ofFinsetToRing hq fun k hk ↦ ((hS k).mp hk).left)
        (DFunLike.congr_fun (ofFinsetToRing_comp_dotAlgToOfFinset hq P S c hS)),
      dotAlgToOfFinset_surjective hq P S c hS⟩

/-- The isomorphism `dotAlgRingEquivDotAlgOfFinset` is the homomorphism `dotAlgToOfFinset`. -/
@[simp] theorem dotAlgRingEquivDotAlgOfFinset_apply (x : DotAlgRing K u S) :
    dotAlgRingEquivDotAlgOfFinset hq P S c hS x = dotAlgToOfFinset hq P S c hS x := by
  rfl

end Equiv

section Truncation

/-- Canonical $K$-algebra isomorphism
$\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K \cong \dot{\mathcal{A}}(\mathfrak{gl}_m)/I_{\lambda(K)}$
for $0 \le K \le m n$ (`arXiv:1210.6437v4`, §4.4). -/
def dotAlgTruncEquivDotAlgQuot {K : Type u} [Field K] {q : K}
    (hq : IsGenericQuantumParameter q) {m n d : ℕ}
    (hK : d ≤ m * n) :
    DotAlgTrunc K q m n d ≃ₐ[K]
      DotAlgQuot K q (maxWeight m n d) :=
  let u : Kˣ := Units.mk0 q hq.ne_zero
  let e1 : DotAlgRing K u (nBoundedSumFinset m n d) ≃ₐ[K] DotAlgTrunc K q m n d :=
    dotAlgRingEquivDotAlgOfFinset hq (IsNBounded n) (nBoundedSumFinset m n d) (d : ℤ)
      (fun _ ↦ mem_nBoundedSumFinset)
  let e2 : DotAlgRing K u (dominatedFinset (maxWeight m n d)) ≃ₐ[K]
      DotAlgQuot K q (maxWeight m n d) :=
    dotAlgRingEquivDotAlgOfFinset hq (Dominates (maxWeight m n d))
      (dominatedFinset (maxWeight m n d)) (d : ℤ) (fun ν ↦ by
        rw [mem_dominatedFinset]
        exact ⟨fun h ↦ ⟨h, (weightSum_eq_of_dominates h).trans (weightSum_maxWeight hK)⟩,
          fun h ↦ h.left⟩)
  e1.symm.trans
    ((DotAlgRing.equivOfEq u (nBoundedSumFinset_eq_dominatedFinset hK)).trans e2)

/-- $\dot{\mathcal{A}}(\mathfrak{gl}_m)/I_\lambda$ is finite-dimensional over any field with
generic parameter `q`. -/
theorem finiteDimensional_dotAlgQuot {K : Type u} [Field K] {q : K}
    (hq : IsGenericQuantumParameter q) {m : ℕ} (lam : GlWeight m) :
    FiniteDimensional K (DotAlgQuot K q lam) := by
  obtain ⟨u, rfl⟩ : ∃ u : Kˣ, (u : K) = q := ⟨.mk0 q hq.ne_zero, rfl⟩
  have _ : Module.Finite K (DotAlgRing K u (dominatedFinset lam)) :=
    DotAlgRing.moduleFinite K u (dominatedFinset lam)
  let e := dotAlgRingEquivDotAlgOfFinset hq (Dominates lam) (dominatedFinset lam) (weightSum lam)
    (fun ν ↦ by
      rw [mem_dominatedFinset]
      exact ⟨fun h ↦ ⟨h, weightSum_eq_of_dominates h⟩, fun h ↦ h.left⟩)
  exact Module.Finite.equiv e.toLinearEquiv

/-- $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K$ is finite-dimensional over any field with
generic parameter `q`. -/
theorem finiteDimensional_dotAlgTrunc {K : Type u} [Field K] {q : K}
    (hq : IsGenericQuantumParameter q) (m n d : ℕ) :
    FiniteDimensional K (DotAlgTrunc K q m n d) := by
  obtain ⟨u, rfl⟩ : ∃ u : Kˣ, (u : K) = q := ⟨.mk0 q hq.ne_zero, rfl⟩
  have _ : Module.Finite K (DotAlgRing K u (nBoundedSumFinset m n d)) :=
    DotAlgRing.moduleFinite K u (nBoundedSumFinset m n d)
  let e := dotAlgRingEquivDotAlgOfFinset hq (IsNBounded n) (nBoundedSumFinset m n d) (d : ℤ)
    (fun _ ↦ mem_nBoundedSumFinset)
  exact Module.Finite.equiv e.toLinearEquiv

end Truncation

end Papers.arxiv_1210_6437
