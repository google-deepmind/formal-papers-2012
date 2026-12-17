/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.ClassicalLieDotAlg
public import PaperLib.RepresentationTheory.HeckeAlgebra.QuantumSchurAlgebra
public import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.SimpleModule.Basic
import PaperLib.Algebra.Algebra.TypeAHeckeAlgebra.Basic
import PaperLib.RepresentationTheory.AlgebraRepresentation.SchurSplit
import PaperLib.RepresentationTheory.AlgebraRepresentation.SimultaneousDensity
import PaperLib.RepresentationTheory.HeckeAlgebra.TensorSpacePermutation
import TauCeti.Algebra.Lie.GeneralLinear.CompleteReducibility
import TauCeti.Algebra.Lie.GeneralLinear.Existence
import TauCeti.Algebra.Lie.GeneralLinear.HighestWeight
import TauCeti.Algebra.Lie.Matrix.Single

/-!
# The Classical ($q = 1$) Lower Bound from Tensor Space

The second classical input to the proof of Doty's theorem (Lemma 4.4.2 of
Cautis–Kamnitzer–Morrison, `arXiv:1210.6437`), about the tensor space
$(\mathbb{C}^m)^{\otimes r}$, realised as `(Fin r → Fin m) →₀ ℂ`:

1. `finrank_centralizer_jimbo`: the centralizer of the Hecke algebra action `jimbo (Fin m) u` on
   tensor space has the dimension of the quantum Schur algebra, independently of the field and of
   the parameter.
2. `sum_sq_finrank_glIrreducible_le_centralizer_jimbo`: at $q = 1$ this centralizer has dimension
   at least $\sum_\mu (\dim L(\mu))^2$, the sum over dominant weights
   $\mu \in \Lambda(m, r)$. The Lie algebra $\mathfrak{gl}_m(\mathbb{C})$ acts on tensor space by
   derivations commuting with the symmetric group; for each such $\mu$ a column-antisymmetrised
   word is a highest weight vector of weight $\mu$, and the irreducible submodules so obtained are
   pairwise non-isomorphic, so the density theorem applies.
-/

public noncomputable section

open scoped BigOperators Matrix
open Finset

namespace Papers.arxiv_1210_6437

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ### General lemmas -/

section General

/-- A minimal nonzero Lie submodule is an irreducible Lie module. -/
private theorem isIrreducible_of_isAtom {R L M : Type*} [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M]
    {N : LieSubmodule R L M} (hN : IsAtom N) : LieModule.IsIrreducible R L N := by
  have _ : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot R L M).mpr hN.ne_bot
  refine ⟨fun K ↦ ?_⟩
  rcases hN.le_iff.mp (LieSubmodule.map_incl_le (N' := K)) with h | h
  · refine Or.inl (eq_bot_iff.mpr fun x hx ↦ Subtype.ext ?_)
    have hx' := LieSubmodule.mem_map_of_mem (f := N.incl) hx
    rw [h] at hx'
    exact hx'
  · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
    obtain ⟨y, hy, hyx⟩ := (LieSubmodule.mem_map _).mp (h.symm ▸ x.property : x.val ∈ K.map N.incl)
    exact Subtype.ext hyx ▸ hy

variable {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (Matrix (Fin m) (Fin m) ℂ) V]

/-- If $p + q$ is a highest weight vector for $\mathfrak{gl}_m$ with $p$ and $q$ in disjoint Lie
submodules, then $p$ is a highest weight vector of the same weight as soon as it is nonzero. -/
private theorem isGlHighestWeightVector_of_add {μ : Fin m → ℂ}
    {P Q : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) V} (hPQ : Disjoint P Q) {p q : V}
    (hp : p ∈ P) (hq : q ∈ Q) (hp0 : p ≠ 0) (h : TauCeti.IsGlHighestWeightVector μ (p + q)) :
    TauCeti.IsGlHighestWeightVector μ p := by
  have key : ∀ (X : Matrix (Fin m) (Fin m) ℂ) (c : ℂ),
      ⁅X, p + q⁆ = c • (p + q) → ⁅X, p⁆ = c • p := fun X c hX ↦ by
    have hmem : ⁅X, p⁆ - c • p ∈ P ⊓ Q := by
      refine ⟨P.sub_mem (P.lie_mem hp) (P.smul_mem c hp), ?_⟩
      rw [lie_add, smul_add] at hX
      rw [show ⁅X, p⁆ - c • p = c • q - ⁅X, q⁆ by rw [sub_eq_sub_iff_add_eq_add, hX, add_comm]]
      exact Q.sub_mem (Q.smul_mem c hq) (Q.lie_mem hq)
    rw [hPQ.eq_bot] at hmem
    exact sub_eq_zero.mp ((LieSubmodule.mem_bot _).mp hmem)
  refine TauCeti.isGlHighestWeightVector_iff.mpr
    ⟨hp0, fun j ↦ key _ _ (h.lie_single_self_eq_smul j), fun a b hab ↦ ?_⟩
  rw [key _ 0 (by rw [h.lie_single_eq_zero hab, zero_smul]), zero_smul]

/-- In a finite-dimensional completely reducible $\mathfrak{gl}_m(\mathbb{C})$-module, a highest
weight vector of weight $\mu$ gives a minimal nonzero Lie submodule that contains a highest weight
vector of weight $\mu$: take a submodule minimal among those containing such a vector. -/
private theorem exists_isAtom_isGlHighestWeightVector [FiniteDimensional ℂ V]
    [ComplementedLattice (LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) V)] {μ : Fin m → ℂ} {v : V}
    (hv : TauCeti.IsGlHighestWeightVector μ v) :
    ∃ L : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) V, IsAtom L ∧
      ∃ w ∈ L, TauCeti.IsGlHighestWeightVector μ w := by
  obtain ⟨L, ⟨w, hwL, hw⟩, hmin⟩ := wellFounded_lt.has_min
    {L : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) V |
      ∃ w ∈ L, TauCeti.IsGlHighestWeightVector μ w} ⟨⊤, v, trivial, hv⟩
  refine ⟨L, ⟨fun h ↦ hw.ne_zero ?_, fun K hK ↦ ?_⟩, w, hwL, hw⟩
  · rw [h] at hwL
    exact (LieSubmodule.mem_bot _).mp hwL
  obtain ⟨Q, hQ⟩ := exists_isCompl K
  obtain ⟨k, hk, q, hq, rfl⟩ :=
    (LieSubmodule.mem_sup _ _ _).mp (show w ∈ K ⊔ Q by rw [hQ.sup_eq_top]; trivial)
  have hk0 : k = 0 := by
    by_contra hk0
    exact hmin K ⟨k, hk, isGlHighestWeightVector_of_add hQ.disjoint hk hq hk0 hw⟩ hK
  rw [hk0, zero_add] at hw hwL
  have hLQ : L ≤ Q := by
    by_contra hnot
    exact hmin (L ⊓ Q) ⟨q, ⟨hwL, hq⟩, hw⟩
      (lt_of_le_of_ne inf_le_left fun h ↦ hnot (inf_eq_left.mp h))
  exact eq_bot_iff.mpr ((le_inf le_rfl (hK.le.trans hLQ)).trans hQ.inf_eq_bot.le)

end General

section TensorSpaceLowerBound

open scoped HeckeAlgebra
open MulOpposite TauCeti TauCeti.TypeAHeckeAlgebra PaperLib.TypeAHeckeAlgebra HeckeAlgebra

/-- The action of the opposite Hecke algebra on tensor space, transported along `reverseOpEquiv`,
is the Jimbo action. -/
theorem reverseOp_smul_eq_jimbo {F : Type*} [CommRing F] (u : Fˣ) (m r : ℕ)
    (h : TypeAHeckeAlgebra F u r) (v : (Fin r → Fin m) →₀ F) :
    reverseOpEquiv u r h • v = jimbo (Fin m) u h v := by
  -- The opposite Hecke algebra acts through `(reverseOpEquiv u r).symm` by definition.
  change jimbo (Fin m) u ((reverseOpEquiv u r).symm (reverseOpEquiv u r h)) v = jimbo (Fin m) u h v
  rw [AlgEquiv.symm_apply_apply]

/-- For any field `F` and unit `u : Fˣ`, the centralizer of `jimbo (Fin m) u` on
`((Fin r → Fin m) →₀ F)` has the same `F`-dimension as `QuantumSchurAlgebra F u m r`, independent
of `F` and `u`. -/
theorem finrank_centralizer_jimbo (F : Type*) [Field F] (u : Fˣ) (m r : ℕ) :
    Module.finrank F (Subalgebra.centralizer F (Set.range (jimbo (Fin m) u (n := r)))) =
      Nat.card (Σ p : WeakComposition m r × WeakComposition m r, DoubleCosetRep p.fst p.snd) := by
  let e := tensorSpaceEquivDirectSumPermutation F u m r
  let eF := e.restrictScalars F
  let eqv : Subalgebra.centralizer F (Set.range (jimbo (Fin m) u (n := r))) ≃ₗ[F]
      QuantumSchurAlgebra F u m r :=
    { toFun := fun f ↦
        { toFun := fun x ↦ e (f.val (e.symm x))
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun a x ↦ by
            simp only [RingHom.id_apply]
            obtain ⟨h, rfl⟩ := (reverseOpEquiv u r).surjective a
            have hc :=
              (LinearMap.congr_fun (f.property (jimbo (Fin m) u h) ⟨h, rfl⟩) (e.symm x)).symm
            simp only [mul_apply_eq_comp] at hc
            rw [map_smul, reverseOp_smul_eq_jimbo, hc, ← reverseOp_smul_eq_jimbo,
              map_smul] }
      invFun := fun g ↦
        ⟨{ toFun := fun v ↦ e.symm (g (e v))
           map_add' := fun _ _ ↦ by simp
           map_smul' := fun c v ↦ by
             -- View e as its F-linear restriction eF to rewrite F-scalar multiplication
             change eF.symm (g (eF (c • v))) = c • eF.symm (g (eF v))
             rw [map_smul, ← algebraMap_smul (TypeAHeckeAlgebra F u r)ᵐᵒᵖ, map_smul,
               algebraMap_smul, map_smul] }, by
          rw [Subalgebra.mem_centralizer_iff]
          rintro _ ⟨h, rfl⟩
          refine LinearMap.ext fun v ↦ ?_
          simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← reverseOp_smul_eq_jimbo, ← reverseOp_smul_eq_jimbo, map_smul,
            map_smul, map_smul]⟩
      left_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
      right_inv := fun _ ↦ LinearMap.ext fun _ ↦ by simp
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun c f ↦ LinearMap.ext fun x ↦ eF.map_smul c (f.val (eF.symm x)) }
  rw [eqv.finrank_eq]
  exact Module.finrank_eq_nat_card_basis (quantumSchurBasis F u m r)

/-! Classical $\mathfrak{gl}_m(\mathbb{C})$ action on `((Fin r → Fin m) →₀ ℂ)` via derivations. -/

private def slotE {m r : ℕ} (a b : Fin m) (s : Fin r) :
    Module.End ℂ ((Fin r → Fin m) →₀ ℂ) :=
  Finsupp.lsum ℂ fun w ↦ LinearMap.toSpanSingleton ℂ _ <|
    if w s = b then Finsupp.single (Function.update w s a) 1 else 0

private theorem slotE_single {m r : ℕ} (a b : Fin m) (s : Fin r) (w : Fin r → Fin m) :
    slotE a b s (Finsupp.single w 1) =
      if w s = b then Finsupp.single (Function.update w s a) 1 else 0 := by
  simp [slotE]

private def derivE {m r : ℕ} (a b : Fin m) : Module.End ℂ ((Fin r → Fin m) →₀ ℂ) :=
  ∑ s : Fin r, slotE a b s

private theorem derivE_single {m r : ℕ} (a b : Fin m) (w : Fin r → Fin m) :
    derivE a b (Finsupp.single w 1) =
      ∑ s : Fin r, if w s = b then Finsupp.single (Function.update w s a) 1 else 0 := by
  simp [derivE, LinearMap.sum_apply, slotE_single]

/-- Matrix units in the same tensor slot multiply as matrix units. -/
private theorem slotE_mul_slotE_self {m r : ℕ} (a b c d : Fin m) (s : Fin r) :
    slotE a b s * slotE c d s = if b = c then slotE a d s else 0 := by
  apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, slotE_single]
  have hcb : c = b ↔ b = c := eq_comm
  by_cases hd : w s = d <;> by_cases hbc : b = c <;> simp [hd, hbc, hcb, slotE_single]

/-- Matrix units in distinct tensor slots commute. -/
private theorem slotE_mul_slotE_comm {m r : ℕ} (a b c d : Fin m) {s t : Fin r} (hst : s ≠ t) :
    slotE a b s * slotE c d t = slotE c d t * slotE a b s := by
  apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, slotE_single]
  by_cases h1 : w t = d <;> by_cases h2 : w s = b <;>
    simp [h1, h2, slotE_single, Function.update_of_ne hst, Function.update_of_ne hst.symm,
      Function.update_comm hst]

private theorem lie_derivE {m r : ℕ} (a b c d : Fin m) :
    ⁅derivE (r := r) a b, derivE (r := r) c d⁆ =
      (if b = c then derivE a d else 0) - (if d = a then derivE c b else 0) := by
  have hs : ∀ s : Fin r,
      ∑ t : Fin r, (slotE a b s * slotE c d t - slotE c d t * slotE a b s) =
        (if b = c then slotE a d s else 0) - (if d = a then slotE c b s else 0) := fun s ↦ by
    rw [Finset.sum_eq_single s
      (fun t _ hts ↦ by rw [slotE_mul_slotE_comm a b c d hts.symm, sub_self])
      (fun h ↦ absurd (Finset.mem_univ s) h), slotE_mul_slotE_self, slotE_mul_slotE_self]
  simp only [derivE, Ring.lie_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun t s ↦ slotE a b s * slotE c d t)]
  simp only [← Finset.sum_sub_distrib, hs]
  rw [Finset.sum_sub_distrib]
  split_ifs <;> simp

/-- The linear map $\mathfrak{gl}_m(\mathbb{C}) \to \mathrm{End}((\mathbb{C}^m)^{\otimes r})$
sending the matrix unit $E_{ab}$ to `derivE a b`. -/
private def glToTensorLin (m r : ℕ) :
    Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Module.End ℂ ((Fin r → Fin m) →₀ ℂ) where
  toFun M := ∑ a : Fin m, ∑ b : Fin m, M a b • derivE a b
  map_add' M N := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
    Finset.smul_sum, mul_smul]

private theorem glToTensorLin_single {m r : ℕ} (a b : Fin m) :
    glToTensorLin m r (Matrix.single a b 1) = derivE a b := by
  simp [glToTensorLin, Matrix.single_apply, ite_and]

/-- The action of $\mathfrak{gl}_m(\mathbb{C})$ on tensor space by derivations. -/
private def glToTensorEnd (m r : ℕ) :
    Matrix (Fin m) (Fin m) ℂ →ₗ⁅ℂ⁆ Module.End ℂ ((Fin r → Fin m) →₀ ℂ) :=
  { glToTensorLin m r with
    map_lie' := fun {M N} ↦ map_lie_of_forall_single _ (fun a b c d ↦ by
      rw [Matrix.lie_single_single, glToTensorLin_single, glToTensorLin_single, lie_derivE,
        map_sub, apply_ite (glToTensorLin m r), apply_ite (glToTensorLin m r), mul_one, map_zero,
        glToTensorLin_single, glToTensorLin_single]) M N }

private theorem glToTensorEnd_apply {m r : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    glToTensorEnd m r M = ∑ a : Fin m, ∑ b : Fin m, M a b • derivE a b :=
  rfl

private theorem glToTensorEnd_single {m r : ℕ} (a b : Fin m) :
    glToTensorEnd m r (Matrix.single a b 1) = derivE a b :=
  glToTensorLin_single a b

private theorem glToTensorEnd_one (m r : ℕ) :
    glToTensorEnd m r (1 : Matrix (Fin m) (Fin m) ℂ) = (r : ℂ) • 1 := by
  apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
  have hone : (1 : Matrix (Fin m) (Fin m) ℂ) = ∑ j : Fin m, Matrix.single j j 1 :=
    Matrix.sum_single_one.symm
  rw [hone, map_sum]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, one_apply_eq_self]
  simp_rw [glToTensorEnd_single, derivE_single]
  rw [Finset.sum_comm]
  have hterm : ∀ s : Fin r,
      (∑ j : Fin m, if w s = j then Finsupp.single (Function.update w s j) (1 : ℂ) else 0) =
      Finsupp.single w 1 := fun s ↦ by
    rw [Finset.sum_eq_single (w s)]
    · simp [Function.update_eq_self]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ (w s)) h
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

/-- Tensor space as a Lie ring module over $\mathfrak{gl}_m(\mathbb{C})$, through
`glToTensorEnd`. -/
private abbrev tensorLieRingModule (m r : ℕ) :
    LieRingModule (Matrix (Fin m) (Fin m) ℂ) ((Fin r → Fin m) →₀ ℂ) :=
  LieRingModule.compLieHom _ (glToTensorEnd m r)

private theorem tensorLieModule (m r : ℕ) :
    letI := tensorLieRingModule m r
    LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) ((Fin r → Fin m) →₀ ℂ) :=
  LieModule.compLieHom _ (glToTensorEnd m r)

/-- The bracket of the $\mathfrak{gl}_m$-module structure on tensor space is the action of
`glToTensorEnd`. -/
private theorem tensor_lie {m r : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (v : (Fin r → Fin m) →₀ ℂ) :
    letI := tensorLieRingModule m r
    ⁅X, v⁆ = glToTensorEnd m r X v :=
  rfl

private theorem commute_derivE_jimbo_one {m r : ℕ} (a b : Fin m)
    (h : TypeAHeckeAlgebra ℂ (1 : ℂˣ) r) :
    Commute (derivE (r := r) a b) (jimbo (Fin m) (1 : ℂˣ) h) := by
  have hgen : ∀ i : Fin (r - 1),
      Commute (derivE (r := r) a b) (jimbo (Fin m) (1 : ℂˣ) (T (1 : ℂˣ) i)) := by
    intro i
    rw [Commute, SemiconjBy]
    apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
    set j : Fin r := BraidGroup.strand i
    set k : Fin r := BraidGroup.strandSucc i
    have hjimbo : ∀ u : Fin r → Fin m,
        jimbo (Fin m) (1 : ℂˣ) (T (1 : ℂˣ) i) (Finsupp.single u 1) =
          Finsupp.single (u ∘ Equiv.swap j k) 1 := fun u ↦ by
      rw [jimbo_T, KnotTheory.jimboGenerator_single_one]
      simp only [Units.val_one, inv_one, one_smul, sub_self, zero_smul, add_zero]
      split_ifs with heq
      · congr 1; funext x
        have heq' : u j = u k := heq
        by_cases hxj : x = j
        · subst hxj; simp [heq']
        · by_cases hxk : x = k
          · subst hxk; simp [heq']
          · simp [Equiv.swap_apply_of_ne_of_ne hxj hxk]
      · rfl
      · rfl
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, hjimbo,
      derivE_single, map_sum]
    rw [← Equiv.sum_comp (Equiv.swap j k)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hinv : ∀ x, Equiv.swap j k (Equiv.swap j k x) = x := Equiv.swap_apply_self j k
    simp only [Function.comp_apply, hinv]
    split_ifs with hs
    · rw [hjimbo]
      congr 1; funext x
      simp only [Function.comp_apply]
      by_cases hx : x = Equiv.swap j k s
      · subst hx
        rw [Function.update_self, hinv, Function.update_self]
      · have hxs : Equiv.swap j k x ≠ s := by
          intro h; apply hx; rw [← h, hinv]
        rw [Function.update_of_ne hx, Function.update_of_ne hxs]; rfl
    · simp
  obtain ⟨y, rfl⟩ := mkAlgHom_surjective (R := ℂ) (q := (1 : ℂˣ)) (n := r) h
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes]; exact (Algebra.commutes c _).symm
  | grade1 i =>
    rw [mkAlgHom_ι]; exact hgen i
  | add x y hx hy =>
    rw [map_add, map_add]; exact hx.add_right hy
  | mul x y hx hy =>
    rw [map_mul, map_mul]; exact hx.mul_right hy

private theorem glToTensorEnd_mem_centralizer {m r : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    glToTensorEnd m r M ∈
      Subalgebra.centralizer ℂ (Set.range (jimbo (Fin m) (1 : ℂˣ) (n := r))) := by
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨h, rfl⟩
  rw [glToTensorEnd_apply]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [(commute_derivE_jimbo_one a b h).eq]

private def youngColLen {m r : ℕ} (μ : GlWeight m) (k : Fin r) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ k.val < (μ j).toNat).card

private theorem youngColLen_le {m r : ℕ} (μ : GlWeight m) (k : Fin r) :
    youngColLen μ k ≤ m :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

private theorem youngColLen_sum {m r : ℕ} {μ : GlWeight m}
    (hnn : ∀ j, 0 ≤ μ j) (hsum : ∑ j : Fin m, μ j = (r : ℤ)) :
    ∑ k : Fin r, youngColLen μ k = r := by
  have hswap : ∑ k : Fin r, youngColLen μ k =
      ∑ j : Fin m, (Finset.univ.filter fun k : Fin r ↦ k.val < (μ j).toNat).card := by
    simp only [youngColLen, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hcard : ∀ j : Fin m,
      (Finset.univ.filter fun k : Fin r ↦ k.val < (μ j).toNat).card = (μ j).toNat := fun j ↦ by
    refine Fin.card_filter_val_lt.trans (min_eq_right ?_)
    have h1 : μ j ≤ ∑ i : Fin m, μ i :=
      Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)
    omega
  simp_rw [hcard]
  have hZ : ((∑ j : Fin m, (μ j).toNat : ℕ) : ℤ) = (r : ℤ) := by
    rw [Nat.cast_sum]
    calc ∑ j : Fin m, ((μ j).toNat : ℤ) = ∑ j : Fin m, μ j :=
          Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hnn j)
      _ = (r : ℤ) := hsum
  exact_mod_cast hZ

private theorem youngColLen_lt_iff {m r : ℕ} {μ : GlWeight m}
    (hdom : IsDominant μ) (k : Fin r) (j : Fin m) :
    j.val < youngColLen μ k ↔ k.val < (μ j).toNat := by
  let Sk := Finset.univ.filter fun i : Fin m ↦ k.val < (μ i).toNat
  have hfilt : Sk = Finset.univ.filter fun i : Fin m ↦ i.val < youngColLen μ k := by
    have hsub : ∀ i : Fin m, i ∈ Sk → i.val < youngColLen μ k := fun i hi ↦ by
      have hle : (Finset.univ.filter fun a : Fin m ↦ a.val < i.val + 1).card ≤ Sk.card := by
        refine Finset.card_le_card fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
        have hab : a ≤ i := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp ha).right)
        have hdom_le := isDominant_antitone hdom hab
        have hki := (Finset.mem_filter.mp hi).right
        omega
      rw [Fin.card_filter_val_lt, min_eq_right (Nat.succ_le_of_lt i.isLt)] at hle
      exact hle
    exact Finset.eq_of_subset_of_card_le
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub i hi⟩)
      (by rw [Fin.card_filter_val_lt, min_eq_right (youngColLen_le μ k)]; exact le_rfl)
  simpa [Sk] using (Finset.ext_iff.mp hfilt j).symm

private def colAntisymWord {m r : ℕ} {colLen : Fin r → ℕ}
    (hcol_le : ∀ k, colLen k ≤ m)
    (idxEquiv : (Σ k : Fin r, Fin (colLen k)) ≃ Fin r) (s : Fin r) : Fin m :=
  ⟨(idxEquiv.symm s).snd.val, lt_of_lt_of_le (idxEquiv.symm s).snd.isLt (hcol_le _)⟩

private def colAntisymPerm {r : ℕ} {colLen : Fin r → ℕ}
    (idxEquiv : (Σ k : Fin r, Fin (colLen k)) ≃ Fin r)
    (σ : ∀ k : Fin r, Equiv.Perm (Fin (colLen k))) : Equiv.Perm (Fin r) :=
  idxEquiv.symm.trans ((Equiv.sigmaCongrRight σ).trans idxEquiv)

private def colAntisymSign {r : ℕ} {colLen : Fin r → ℕ}
    (σ : ∀ k : Fin r, Equiv.Perm (Fin (colLen k))) : ℂ :=
  ∏ k : Fin r, ((Equiv.Perm.sign (σ k) : ℤ) : ℂ)

private def colAntisymVec {m r : ℕ} {colLen : Fin r → ℕ}
    (hcol_le : ∀ k, colLen k ≤ m)
    (idxEquiv : (Σ k : Fin r, Fin (colLen k)) ≃ Fin r) : (Fin r → Fin m) →₀ ℂ :=
  ∑ σ : ∀ k : Fin r, Equiv.Perm (Fin (colLen k)), colAntisymSign σ •
    Finsupp.single (colAntisymWord hcol_le idxEquiv ∘ colAntisymPerm idxEquiv σ) 1

private theorem colAntisymWord_perm {m r : ℕ} {colLen : Fin r → ℕ}
    (hcol_le : ∀ k, colLen k ≤ m)
    (idxEquiv : (Σ k : Fin r, Fin (colLen k)) ≃ Fin r)
    (σ : ∀ k : Fin r, Equiv.Perm (Fin (colLen k))) (k : Fin r) (i : Fin (colLen k)) :
    (colAntisymWord hcol_le idxEquiv (colAntisymPerm idxEquiv σ (idxEquiv ⟨k, i⟩))).val =
      (σ k i).val := by
  dsimp only [colAntisymWord, colAntisymPerm]
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply,
    Equiv.symm_apply_apply]

private theorem colAntisymVec_ne_zero {m r : ℕ} {colLen : Fin r → ℕ}
    (hcol_le : ∀ k, colLen k ≤ m)
    (idxEquiv : (Σ k : Fin r, Fin (colLen k)) ≃ Fin r) :
    colAntisymVec hcol_le idxEquiv ≠ 0 := by
  classical
  let w₀ := colAntisymWord hcol_le idxEquiv
  intro h0
  have hcoeff : Finsupp.applyAddHom w₀ (colAntisymVec hcol_le idxEquiv) = 0 := by rw [h0]; rfl
  simp only [colAntisymVec, map_sum, Finsupp.applyAddHom_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hcoeff
  rw [Finset.sum_eq_single (1 : ∀ k : Fin r, Equiv.Perm (Fin (colLen k)))] at hcoeff
  · have hp1 : colAntisymPerm idxEquiv 1 = 1 := by ext s; simp [colAntisymPerm]
    have hsign1 : colAntisymSign (colLen := colLen) 1 = 1 :=
      Finset.prod_eq_one fun k _ ↦ by simp
    simp only [hsign1, hp1, Equiv.Perm.coe_one, Function.comp_id, ↓reduceIte, w₀] at hcoeff
    exact one_ne_zero hcoeff
  · intro σ _ hσ
    have hne : colAntisymWord hcol_le idxEquiv ∘ colAntisymPerm idxEquiv σ ≠
        colAntisymWord hcol_le idxEquiv := fun heq ↦ by
      apply hσ; funext k; ext i
      have h1 := congrArg Fin.val (congrFun heq (idxEquiv ⟨k, i⟩))
      simp only [Function.comp_apply, colAntisymWord_perm] at h1
      have h2 : (colAntisymWord hcol_le idxEquiv (idxEquiv ⟨k, i⟩)).val = i.val := by
        dsimp only [colAntisymWord]; rw [Equiv.symm_apply_apply]
      rw [h2] at h1; exact h1
    simp only [w₀, hne, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem colAntisymVec_weight {m r : ℕ} {μ : GlWeight m}
    (hdom : IsDominant μ) (hnn : ∀ j, 0 ≤ μ j) (hsum : ∑ j : Fin m, μ j = (r : ℤ))
    (idxEquiv : (Σ k : Fin r, Fin (youngColLen μ k)) ≃ Fin r) (j : Fin m) :
    glToTensorEnd m r (Matrix.single j j 1) (colAntisymVec (youngColLen_le μ) idxEquiv) =
      (μ j : ℂ) • colAntisymVec (youngColLen_le μ) idxEquiv := by
  classical
  let w₀ := colAntisymWord (youngColLen_le μ) idxEquiv
  rw [glToTensorEnd_single]
  simp only [colAntisymVec, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_comm]; congr 1; rw [derivE_single]
  have hterm : ∀ s : Fin r,
      (if (w₀ ∘ colAntisymPerm idxEquiv σ) s = j then
          Finsupp.single (Function.update (w₀ ∘ colAntisymPerm idxEquiv σ) s j) (1 : ℂ)
        else 0) =
      (if (w₀ ∘ colAntisymPerm idxEquiv σ) s = j then
          Finsupp.single (w₀ ∘ colAntisymPerm idxEquiv σ) 1 else 0) := fun s ↦ by
    split_ifs with hs
    · rw [← hs, Function.update_eq_self]
    · rfl
  simp_rw [w₀] at hterm
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  congr 1
  have hperm : (Finset.univ.filter fun s : Fin r ↦
        (colAntisymWord (youngColLen_le μ) idxEquiv ∘ colAntisymPerm idxEquiv σ) s = j).card =
      (Finset.univ.filter fun p : Σ k : Fin r, Fin (youngColLen μ k) ↦ p.snd.val = j.val).card := by
    refine Finset.card_bij (fun s _ ↦ idxEquiv.symm (colAntisymPerm idxEquiv σ s)) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        colAntisymWord, Fin.ext_iff] at hs ⊢
      exact hs
    · intro _ _ _ _ h
      exact (colAntisymPerm idxEquiv σ).injective (idxEquiv.symm.injective h)
    · intro p hp
      refine ⟨(colAntisymPerm idxEquiv σ).symm (idxEquiv p), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        colAntisymWord, Fin.ext_iff] at hp ⊢
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]; exact hp
  have hcard_p : (Finset.univ.filter fun p : Σ k : Fin r, Fin (youngColLen μ k) ↦
      p.snd.val = j.val).card =
      (Finset.univ.filter fun k : Fin r ↦ k.val < (μ j).toNat).card := by
    refine Finset.card_bij (fun p _ ↦ p.fst) ?_ ?_ ?_
    · intro p hp
      have hlt : j.val < youngColLen μ p.fst := (Finset.mem_filter.mp hp).right ▸ p.snd.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (youngColLen_lt_iff hdom p.fst j).mp hlt⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).right
      have h2 := (Finset.mem_filter.mp hp₂).right
      rcases p₁ with ⟨k₁, i₁⟩; rcases p₂ with ⟨k₂, i₂⟩
      dsimp at heq h1 h2; subst heq; congr 1; exact Fin.ext (h1.trans h2.symm)
    · intro k hk
      have hlt : j.val < youngColLen μ k :=
        (youngColLen_lt_iff hdom k j).mpr (Finset.mem_filter.mp hk).right
      exact ⟨⟨k, ⟨j.val, hlt⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hle : (μ j).toNat ≤ r := by
    have h1 : μ j ≤ ∑ i : Fin m, μ i := Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)
    omega
  rw [hperm, hcard_p, Fin.card_filter_val_lt, min_eq_right hle]
  exact_mod_cast Int.toNat_of_nonneg (hnn j)

/-- Composing the column permutation with the transposition of the entries `a` and `b'` of
column `k` does not change the word obtained by overwriting the position holding `b'` by `a`. -/
private theorem update_colAntisymWord_swap {m r : ℕ} {colLen : Fin r → ℕ}
    (hcol_le : ∀ k, colLen k ≤ m)
    (idxEquiv : (Σ k : Fin r, Fin (colLen k)) ≃ Fin r)
    {a : Fin m} {k : Fin r} (hak : a.val < colLen k) {b' : Fin (colLen k)}
    (hab' : (⟨a.val, hak⟩ : Fin (colLen k)) ≠ b')
    {σ σ' : ∀ k' : Fin r, Equiv.Perm (Fin (colLen k'))}
    (hk : σ' k = Equiv.swap ⟨a.val, hak⟩ b' * σ k) (hne : ∀ k', k' ≠ k → σ' k' = σ k') :
    Function.update (colAntisymWord hcol_le idxEquiv ∘ colAntisymPerm idxEquiv σ')
        (idxEquiv ⟨k, (σ' k).symm b'⟩) a =
      Function.update (colAntisymWord hcol_le idxEquiv ∘ colAntisymPerm idxEquiv σ)
        (idxEquiv ⟨k, (σ k).symm b'⟩) a := by
  set a' : Fin (colLen k) := ⟨a.val, hak⟩
  set w₀ := colAntisymWord hcol_le idxEquiv
  funext s; obtain ⟨⟨k', i⟩, rfl⟩ := idxEquiv.surjective s
  have hsym : (σ' k).symm b' = (σ k).symm a' := by
    rw [hk, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap,
      Equiv.swap_apply_right]
  rw [hsym]
  have hne_same : ∀ {x y : Fin (colLen k)}, x ≠ y → idxEquiv ⟨k, x⟩ ≠ idxEquiv ⟨k, y⟩ :=
    fun hxy h ↦ hxy (eq_of_heq (Sigma.mk.inj_iff.mp (idxEquiv.injective h)).right)
  by_cases hk' : k' = k
  · subst k'
    by_cases hi1 : i = (σ k).symm a'
    · subst hi1
      rw [Function.update_self,
        Function.update_of_ne (hne_same fun h ↦ hab' ((σ k).symm.injective h))]
      exact Fin.ext (by rw [Function.comp_apply, colAntisymWord_perm, Equiv.apply_symm_apply])
    · by_cases hi2 : i = (σ k).symm b'
      · subst hi2
        rw [Function.update_of_ne (hne_same fun h ↦ hab' ((σ k).symm.injective h).symm),
          Function.update_self]
        exact Fin.ext (by
          rw [Function.comp_apply, colAntisymWord_perm, hk, Equiv.Perm.mul_apply,
            Equiv.apply_symm_apply, Equiv.swap_apply_right])
      · rw [Function.update_of_ne (hne_same hi1), Function.update_of_ne (hne_same hi2)]
        apply Fin.ext
        rw [Function.comp_apply, Function.comp_apply, colAntisymWord_perm, colAntisymWord_perm,
          hk, Equiv.Perm.mul_apply]
        have hna : σ k i ≠ a' := fun h ↦ hi1 (by rw [← h, Equiv.symm_apply_apply])
        have hnb : σ k i ≠ b' := fun h ↦ hi2 (by rw [← h, Equiv.symm_apply_apply])
        rw [Equiv.swap_apply_of_ne_of_ne hna hnb]
  · have hne_diff : ∀ x : Fin (colLen k), idxEquiv ⟨k', i⟩ ≠ idxEquiv ⟨k, x⟩ := fun _ h ↦
      hk' (Sigma.mk.inj_iff.mp (idxEquiv.injective h)).left
    rw [Function.update_of_ne (hne_diff _), Function.update_of_ne (hne_diff _)]
    exact Fin.ext (by
      rw [Function.comp_apply, Function.comp_apply, colAntisymWord_perm, colAntisymWord_perm,
        hne k' hk'])

private theorem colAntisymVec_raise_col_zero {m r : ℕ} {colLen : Fin r → ℕ}
    (hcol_le : ∀ k, colLen k ≤ m)
    (idxEquiv : (Σ k : Fin r, Fin (colLen k)) ≃ Fin r)
    {a b : Fin m} (hab : a < b) (k : Fin r) (hbk : b.val < colLen k) :
    (∑ i : Fin (colLen k), ∑ σ : ∀ k' : Fin r, Equiv.Perm (Fin (colLen k')),
      colAntisymSign σ •
        if (colAntisymWord hcol_le idxEquiv ∘ colAntisymPerm idxEquiv σ) (idxEquiv ⟨k, i⟩) = b then
          Finsupp.single (Function.update
            (colAntisymWord hcol_le idxEquiv ∘ colAntisymPerm idxEquiv σ) (idxEquiv ⟨k, i⟩) a)
            (1 : ℂ)
        else 0) = 0 := by
  classical
  let w₀ := colAntisymWord hcol_le idxEquiv
  let G := ∀ k' : Fin r, Equiv.Perm (Fin (colLen k'))
  let a' : Fin (colLen k) := ⟨a.val, lt_trans hab hbk⟩
  let b' : Fin (colLen k) := ⟨b.val, hbk⟩
  have hab' : a' ≠ b' := fun h ↦
    (ne_of_lt hab) (Fin.ext (congrArg (Fin.val : Fin (colLen k) → ℕ) h))
  rw [Finset.sum_comm]
  have hcollapse : ∀ σ : G,
      (∑ i : Fin (colLen k), colAntisymSign σ •
        if (w₀ ∘ colAntisymPerm idxEquiv σ) (idxEquiv ⟨k, i⟩) = b then
          Finsupp.single (Function.update (w₀ ∘ colAntisymPerm idxEquiv σ) (idxEquiv ⟨k, i⟩) a)
            (1 : ℂ)
        else 0) =
      colAntisymSign σ • Finsupp.single
        (Function.update (w₀ ∘ colAntisymPerm idxEquiv σ) (idxEquiv ⟨k, (σ k).symm b'⟩) a) 1 := by
    intro σ
    rw [Finset.sum_eq_single ((σ k).symm b')]
    · have heq : (w₀ ∘ colAntisymPerm idxEquiv σ) (idxEquiv ⟨k, (σ k).symm b'⟩) = b := by
        apply Fin.ext; rw [Function.comp_apply, colAntisymWord_perm, Equiv.apply_symm_apply]
      simp only [heq, ↓reduceIte]
    · intro i _ hi
      have hne : (w₀ ∘ colAntisymPerm idxEquiv σ) (idxEquiv ⟨k, i⟩) ≠ b := fun heq ↦ hi <| by
        have h1 : σ k i = b' := Fin.ext (by
          have := congrArg Fin.val heq; rw [Function.comp_apply, colAntisymWord_perm] at this
          exact this)
        rw [← h1, Equiv.symm_apply_apply]
      simp only [hne, ↓reduceIte, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [w₀] at hcollapse
  simp_rw [hcollapse]
  let τ : G := Function.update (1 : G) k (Equiv.swap a' b')
  have hτ_mul : ∀ σ : G, (τ * σ) k = Equiv.swap a' b' * σ k := fun σ ↦ by simp [G, τ]
  have hτ_ne : ∀ (σ : G) (k' : Fin r), k' ≠ k → (τ * σ) k' = σ k' := fun σ k' hk' ↦ by
    rw [Pi.mul_apply]; have h1 : τ k' = 1 := by dsimp only [τ]; rw [Function.update_of_ne hk']; rfl
    rw [h1, one_mul]
  have hτ_sign : ∀ σ : G, colAntisymSign (τ * σ) = -colAntisymSign σ := fun σ ↦ by
    simp only [colAntisymSign]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hτ_mul, map_mul,
      Equiv.Perm.sign_swap hab', Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul,
      Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul]
    congr 2
    exact Finset.prod_congr rfl fun k' hk' ↦ by rw [hτ_ne σ k' (Finset.ne_of_mem_erase hk')]
  have hτ_word : ∀ σ : G,
      Function.update (w₀ ∘ colAntisymPerm idxEquiv (τ * σ))
        (idxEquiv ⟨k, ((τ * σ) k).symm b'⟩) a =
      Function.update (w₀ ∘ colAntisymPerm idxEquiv σ) (idxEquiv ⟨k, (σ k).symm b'⟩) a := by
    intro σ
    exact update_colAntisymWord_swap hcol_le idxEquiv (lt_trans hab hbk) hab' (hτ_mul σ) (hτ_ne σ)
  set Ssum := ∑ σ : G, colAntisymSign σ • Finsupp.single
    (Function.update (w₀ ∘ colAntisymPerm idxEquiv σ) (idxEquiv ⟨k, (σ k).symm b'⟩) a) (1 : ℂ)
  have hneg : Ssum = -Ssum := by
    calc Ssum = ∑ σ : G, colAntisymSign (τ * σ) • Finsupp.single
          (Function.update (w₀ ∘ colAntisymPerm idxEquiv (τ * σ))
            (idxEquiv ⟨k, ((τ * σ) k).symm b'⟩) a) (1 : ℂ) :=
          (Equiv.sum_comp (Equiv.mulLeft τ) _).symm
      _ = ∑ σ : G, -(colAntisymSign σ • Finsupp.single
          (Function.update (w₀ ∘ colAntisymPerm idxEquiv σ)
            (idxEquiv ⟨k, (σ k).symm b'⟩) a) (1 : ℂ)) :=
          Finset.sum_congr rfl fun σ _ ↦ by rw [hτ_sign, hτ_word, neg_smul]
      _ = -Ssum := by rw [Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) • Ssum = 0 := by
    rw [two_smul]; nth_rw 2 [hneg]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem colAntisymVec_raise {m r : ℕ} {colLen : Fin r → ℕ}
    (hcol_le : ∀ k, colLen k ≤ m)
    (idxEquiv : (Σ k : Fin r, Fin (colLen k)) ≃ Fin r)
    {a b : Fin m} (hab : a < b) :
    glToTensorEnd m r (Matrix.single a b 1) (colAntisymVec hcol_le idxEquiv) = 0 := by
  classical
  rw [glToTensorEnd_single]
  simp only [colAntisymVec, map_sum, map_smul, derivE_single, Finset.smul_sum]
  rw [Finset.sum_comm, ← Equiv.sum_comp idxEquiv, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hbk : b.val < colLen k
  · exact colAntisymVec_raise_col_zero hcol_le idxEquiv hab k hbk
  · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
    have hne : (colAntisymWord hcol_le idxEquiv ∘ colAntisymPerm idxEquiv σ)
        (idxEquiv ⟨k, i⟩) ≠ b := fun heq ↦ by
      have hlt : ((colAntisymWord hcol_le idxEquiv ∘ colAntisymPerm idxEquiv σ)
          (idxEquiv ⟨k, i⟩)).val < colLen k := by
        rw [Function.comp_apply, colAntisymWord_perm]; exact (σ k i).isLt
      rw [heq] at hlt; exact hbk hlt
    simp only [hne, ↓reduceIte, smul_zero]

/-- Explicit column-antisymmetrized highest-weight vector in `((Fin r → Fin m) →₀ ℂ)` for each
dominant nonnegative weight `μ ∈ domNonnegSumFinset m r`. -/
private theorem exists_glHighestWeight_in_tensorSpace {m r : ℕ} {μ : GlWeight m}
    (hμ : μ ∈ domNonnegSumFinset m r) :
    let _ := tensorLieRingModule m r
    ∃ v : (Fin r → Fin m) →₀ ℂ,
      TauCeti.IsGlHighestWeightVector (fun j : Fin m ↦ (μ j : ℂ)) v := by
  rcases mem_domNonnegSumFinset.mp hμ with ⟨hdom, hnn, hsum⟩
  let _ := tensorLieRingModule m r
  have hcard_sigma :
      Fintype.card (Σ k : Fin r, Fin (youngColLen μ k)) = Fintype.card (Fin r) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simpa [Fintype.card_fin] using youngColLen_sum hnn hsum
  let idxEquiv : (Σ k : Fin r, Fin (youngColLen μ k)) ≃ Fin r := Fintype.equivOfCardEq hcard_sigma
  refine ⟨colAntisymVec (youngColLen_le μ) idxEquiv,
    TauCeti.isGlHighestWeightVector_iff.mpr ⟨colAntisymVec_ne_zero _ idxEquiv, fun j ↦ ?_,
      fun a b hab ↦ ?_⟩⟩
  · exact (tensor_lie _ _).trans (colAntisymVec_weight hdom hnn hsum idxEquiv j)
  · exact (tensor_lie _ _).trans (colAntisymVec_raise (youngColLen_le μ) idxEquiv hab)

/-- Action of `A = adjoin ℂ (range (glToTensorEnd m r))` on any `gl_m(ℂ)`-Lie submodule of the
tensor space `((Fin r → Fin m) →₀ ℂ)`. -/
private def lieSubmoduleAction {m r : ℕ}
    (L : letI := tensorLieRingModule m r
         LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) ((Fin r → Fin m) →₀ ℂ)) :
    Algebra.adjoin ℂ (Set.range (glToTensorEnd m r)) →ₐ[ℂ] Module.End ℂ L :=
  let V := (Fin r → Fin m) →₀ ℂ
  let _ := tensorLieRingModule m r
  let stab : Subalgebra ℂ (Module.End ℂ V) :=
    { carrier := {f | ∀ w ∈ L, f w ∈ L}
      mul_mem' := fun hf hg w hw ↦ hf _ (hg w hw)
      one_mem' := fun _ hw ↦ hw
      add_mem' := fun hf hg w hw ↦ L.add_mem (hf w hw) (hg w hw)
      zero_mem' := fun _ _ ↦ L.zero_mem
      algebraMap_mem' := fun c _ hw ↦ L.smul_mem c hw }
  have hle : Algebra.adjoin ℂ (Set.range (glToTensorEnd m r)) ≤ stab := by
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨M, rfl⟩ w hw; exact L.lie_mem hw
  { toFun := fun a ↦
      { toFun := fun x ↦ ⟨a.val x.val, hle a.property x.val x.property⟩
        map_add' := fun x y ↦ Subtype.ext (map_add a.val x.val y.val)
        map_smul' := fun c x ↦ Subtype.ext (map_smul a.val c x.val) }
    map_one' := LinearMap.ext fun _ ↦ Subtype.ext rfl
    map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl
    map_zero' := LinearMap.ext fun _ ↦ Subtype.ext rfl
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl
    commutes' := fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl }

/-- **Classical tensor-space lower bound**:
$\sum_{\mu \in \Lambda_{\mathrm{dom}}(m, r)} (\dim_{\mathbb{C}} L(\mu))^2 \le
  \dim_{\mathbb{C}} Z_{\mathrm{End}((\mathbb{C}^m)^{\otimes r})}(\mathrm{im}(\mathrm{jimbo}_1))$. -/
theorem sum_sq_finrank_glIrreducible_le_centralizer_jimbo (m r : ℕ) :
    ∑ μ ∈ domNonnegSumFinset m r,
      (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 ≤
      Module.finrank ℂ
        (Subalgebra.centralizer ℂ (Set.range (jimbo (Fin m) (1 : ℂˣ) (n := r)))) := by
  classical
  let V := (Fin r → Fin m) →₀ ℂ
  let C := Subalgebra.centralizer ℂ (Set.range (jimbo (Fin m) (1 : ℂˣ) (n := r)))
  let A : Subalgebra ℂ (Module.End ℂ V) := Algebra.adjoin ℂ (Set.range (glToTensorEnd m r))
  have hAC : A ≤ C := by
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨M, rfl⟩; exact glToTensorEnd_mem_centralizer M
  let _ := tensorLieRingModule m r
  have _ := tensorLieModule m r
  have _ : ComplementedLattice (LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) V) :=
    TauCeti.complementedLattice_lieSubmodule_gl_of_forall_one_lie_eq_smul ℂ (Fin m) V
      (c := (r : ℂ)) fun v ↦ by
        rw [tensor_lie, glToTensorEnd_one, LinearMap.smul_apply, one_apply_eq_self]
  have hex : ∀ μ : domNonnegSumFinset m r,
      ∃ L : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) V, IsAtom L ∧
        ∃ w ∈ L, TauCeti.IsGlHighestWeightVector (fun j : Fin m ↦ (μ.val j : ℂ)) w := fun μ ↦ by
    obtain ⟨v, hv⟩ := exists_glHighestWeight_in_tensorSpace μ.property
    exact exists_isAtom_isGlHighestWeightVector hv
  choose L hL_atom w hwL hw using hex
  have hL_irred := fun μ ↦ isIrreducible_of_isAtom (hL_atom μ)
  have hL_equiv : ∀ μ : domNonnegSumFinset m r, Nonempty (L μ ≃ₗ⁅ℂ,Matrix (Fin m) (Fin m) ℂ⁆
      TauCeti.glIrreducible m (fun j : Fin m ↦ (μ.val j : ℂ))) := fun μ ↦
    have _ := hL_irred μ
    TauCeti.nonempty_lieModuleEquiv_glIrreducible (hw μ).isGlDominantIntegral
      (TauCeti.isGlHighestWeightVector_coe_iff (w := ⟨w μ, hwL μ⟩).mp (hw μ))
  let _ : ∀ μ : domNonnegSumFinset m r, Module A (L μ) :=
    fun μ ↦ Module.compHom (L μ) (lieSubmoduleAction (L μ)).toRingHom
  let _ : ∀ μ : domNonnegSumFinset m r, IsScalarTower ℂ A (L μ) := fun μ ↦
    { smul_assoc := fun c a x ↦ Subtype.ext (by
        change (c • a.val) x.val = c • a.val x.val; simp) } -- unfold compHom and Subalgebra smul
  have _ : ∀ μ : domNonnegSumFinset m r, FiniteDimensional ℂ (L μ) := fun μ ↦
    inferInstanceAs (FiniteDimensional ℂ (L μ).toSubmodule)
  have _ : ∀ μ : domNonnegSumFinset m r, IsSimpleModule A (L μ) := fun μ ↦ by
    have _ : Nontrivial (L μ) := (LieSubmodule.nontrivial_iff_ne_bot _ _ _).mpr (hL_atom μ).ne_bot
    have _ : IsSimpleOrder (Submodule A (L μ)) :=
      ⟨fun K ↦ by
        let Klie : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) (L μ) :=
          { toSubmodule := K.restrictScalars ℂ
            lie_mem := fun {M x} hx ↦
              K.smul_mem ⟨glToTensorEnd m r M, Algebra.subset_adjoin ⟨M, rfl⟩⟩ hx }
        rcases IsSimpleOrder.eq_bot_or_eq_top Klie with hbot | htop
        · left; ext x; exact SetLike.ext_iff.mp hbot x
        · right; ext x; exact SetLike.ext_iff.mp htop x⟩
    exact ⟨⟩
  have hL_split : ∀ μ : domNonnegSumFinset m r, Module.IsSchurSplit ℂ A (L μ) := fun _ ↦
    Module.IsSchurSplit.of_isAlgClosed
  have hL_noniso : Pairwise fun μ₁ μ₂ : domNonnegSumFinset m r ↦
      IsEmpty (L μ₁ ≃ₗ[A] L μ₂) := by
    intro μ₁ μ₂ hne
    refine ⟨fun e ↦ hne ?_⟩
    obtain ⟨e₁⟩ := hL_equiv μ₁
    obtain ⟨e₂⟩ := hL_equiv μ₂
    let eLie : L μ₁ ≃ₗ⁅ℂ,Matrix (Fin m) (Fin m) ℂ⁆ L μ₂ :=
      { toFun := e
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv
        map_add' := fun x y ↦ map_add e x y
        map_smul' := fun c x ↦ by
          dsimp only [RingHom.id_apply]
          rw [← algebraMap_smul A c x, ← algebraMap_smul A c (e x), map_smul]
        map_lie' := fun {M x} ↦
          e.map_smul ⟨glToTensorEnd m r M, Algebra.subset_adjoin ⟨M, rfl⟩⟩ x }
    have hdom₁ : TauCeti.IsGlDominantIntegral (fun j : Fin m ↦ (μ₁.val j : ℂ)) :=
      TauCeti.isGlDominantIntegral_intCast
        (isDominant_antitone (mem_domNonnegSumFinset.mp μ₁.property).left)
    have hdom₂ : TauCeti.IsGlDominantIntegral (fun j : Fin m ↦ (μ₂.val j : ℂ)) :=
      TauCeti.isGlDominantIntegral_intCast
        (isDominant_antitone (mem_domNonnegSumFinset.mp μ₂.property).left)
    have heqC := (TauCeti.nonempty_lieModuleEquiv_glIrreducible_iff hdom₁ hdom₂).mp
      ⟨e₁.symm.trans (eLie.trans e₂)⟩
    apply Subtype.ext; funext j
    have hj := congrFun heqC j
    exact_mod_cast hj
  have hsurj := Module.IsSchurSplit.piLsmul_surjective (k := ℂ) (A := A)
    (S := fun μ : domNonnegSumFinset m r ↦ (L μ : Type)) hL_split hL_noniso
  have hle1 := LinearMap.finrank_le_finrank_of_surjective
    (f := (Algebra.piLsmul ℂ A (fun μ : domNonnegSumFinset m r ↦ (L μ : Type))).toLinearMap) hsurj
  -- `hAC : A ≤ C` for subalgebras is `≤` of the underlying submodules by definition; the `show`
  -- states it in that form so that `Submodule.finrank_mono` applies.
  have hle2 : Module.finrank ℂ A ≤ Module.finrank ℂ C :=
    Submodule.finrank_mono (show A.toSubmodule ≤ C.toSubmodule from hAC)
  have hfin_pi : Module.finrank ℂ (∀ μ : domNonnegSumFinset m r, Module.End ℂ (L μ)) =
      ∑ μ ∈ domNonnegSumFinset m r,
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 := by
    rw [Module.finrank_pi_fintype]
    have hterm : ∀ μ : domNonnegSumFinset m r,
        Module.finrank ℂ (Module.End ℂ (L μ)) =
          (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ.val j : ℂ)))) ^ 2 := by
      intro μ
      rw [Module.finrank_linearMap, sq]
      obtain ⟨e⟩ := hL_equiv μ
      rw [e.toLinearEquiv.finrank_eq]
    simp_rw [hterm]
    exact Finset.sum_coe_sort (domNonnegSumFinset m r)
      (fun μ ↦ (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2)
  rw [hfin_pi] at hle1
  exact hle1.trans hle2

end TensorSpaceLowerBound

end Papers.arxiv_1210_6437
