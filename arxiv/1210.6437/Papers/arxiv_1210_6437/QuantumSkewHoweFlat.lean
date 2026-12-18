/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweAlg

import TauCeti.KnotTheory.Jimbo.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Column operators on the model of $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$

The model `QExtNM K n m` of §4.2 of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`) is the tensor
product over the columns $j$ of the quantum exterior algebras $\bigwedge_q^\bullet(K^n)$, with
basis the tuples of subsets of `Fin n`. Following Berenstein–Zwicknagl, this file makes it a
module over `BZExtAlg K q n m` by operators built from two endomorphisms of one column
`Finset (Fin n) →₀ K`:

* `leftInsertCol q i` is left multiplication by $e_i$ in $\bigwedge_q^\bullet(K^n)$. Its pair
  products are `q`-skew (`isSkew_leftInsertCol`): they vanish on the $-q^{-1}$-eigenspace of the
  signed crossing $\sigma$ (`sigmaBZPair`, `isSkew_iff`).
* `crossCol q` is the crossing $K^n \otimes \bigwedge_q^\bullet(K^n) \to
  \bigwedge_q^\bullet(K^n) \otimes K^n$ induced by $\sigma$, as a matrix of endomorphisms:
  $e_i \otimes s \mapsto \sum_l (\mathtt{crossCol}\ q\ i\ l)(s) \otimes e_l$. It is compatible
  with the multiplication of $\bigwedge_q^\bullet(K^n)$ (`crossCol_mul_leftInsertCol`) and
  satisfies the Yang–Baxter equation with $\sigma$ (`isRTT_crossCol`, in the form of the relation
  $R\,T_1 T_2 = T_1 T_2\,R$ of Faddeev–Reshetikhin–Takhtajan).

The operator `colEnd c f` applies an endomorphism `f` to column `c` of the model, and
`leftMulFrom q j p i` crosses $e_i$ past the columns `p, …, j - 1` and multiplies it into
column `j`. These operators satisfy the defining relations of `BZExtAlg K q n m`
(`isSkew_leftMulFrom`, `leftMulFrom_mul_leftMulFrom`), which gives the action used in
`QuantumSkewHoweBasis.lean` to prove Theorem 4.2.2(1).
-/

public noncomputable section

open scoped BigOperators Matrix
open Finset
open Finsupp (linearCombination)

namespace Papers.arxiv_1210_6437

universe u

/-! ### Linear combinations indexed by finitely supported functions

This section is independent of the paper. -/

section General

variable {R α M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Scalars pull out of a linear combination `f.sum fun x d ↦ d • g x`. -/
theorem finsupp_sum_smul (c : R) (f : α →₀ R) (g : α → M) :
    ((c • f).sum fun x d ↦ d • g x) = c • f.sum fun x d ↦ d • g x := by
  simpa only [Finsupp.linearCombination_apply] using
    map_smul (Finsupp.linearCombination R g) c f

/-- A product of rescaled elements of an algebra is the rescaled product. -/
theorem list_prod_map_smul {ι A : Type*} [Semiring A] [Algebra R A] (L : List ι) (c : ι → R)
    (f : ι → A) :
    (L.map fun i ↦ c i • f i).prod = (L.map c).prod • (L.map f).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, ih, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm]

/-- A linear map on finitely supported functions is the linear combination of its values on the
basis vectors. -/
theorem linearMap_eq_linearCombination (φ : (α →₀ R) →ₗ[R] M) (v : α →₀ R) :
    φ v = linearCombination R (fun a ↦ φ (Finsupp.single a 1)) v := by
  refine LinearMap.congr_fun (Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring ?_) v
  simp

/-- A linear combination over a finite type is a sum over the type. -/
theorem linearCombination_eq_sum [Fintype α] (g : α → M) (v : α →₀ R) :
    linearCombination R g v = ∑ a, v a • g a := by
  rw [Finsupp.linearCombination_apply]
  exact Finsupp.sum_fintype v (fun i a ↦ a • g i) fun _ ↦ zero_smul _ _

/-- A linear combination of pointwise sums is the sum of the linear combinations. -/
theorem linearCombination_fun_sum {ι : Type*} (s : Finset ι) (F : ι → α → M) (v : α →₀ R) :
    linearCombination R (fun a ↦ ∑ i ∈ s, F i a) v = ∑ i ∈ s, linearCombination R (F i) v := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_comm

/-- A linear combination of rescaled vectors is the rescaled linear combination. -/
theorem linearCombination_fun_smul (c : R) (F : α → M) (v : α →₀ R) :
    linearCombination R (fun a ↦ c • F a) v = c • linearCombination R F v := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm c]

/-- A linear combination of linear maps is evaluated pointwise. -/
theorem linearCombination_apply_apply {N : Type*} [AddCommMonoid N] [Module R N]
    (F : α → M →ₗ[R] N) (v : α →₀ R) (x : M) :
    linearCombination R F v x = linearCombination R (fun a ↦ F a x) v := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]

/-- Right multiplication distributes over a linear combination. -/
theorem linearCombination_mul {A : Type*} [Semiring A] [Algebra R A] (F : α → A) (v : α →₀ R)
    (b : A) : linearCombination R F v * b = linearCombination R (fun a ↦ F a * b) v := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]

/-- Left multiplication distributes over a linear combination. -/
theorem mul_linearCombination {A : Type*} [Semiring A] [Algebra R A] (F : α → A) (v : α →₀ R)
    (b : A) : b * linearCombination R F v = linearCombination R (fun a ↦ b * F a) v := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]

end General

section SigmaBZ

variable {K : Type u} [Field K]

/-! ### The Yang–Baxter equation for the signed crossing -/

/-- The image of the signed crossing $\sigma(e_i \otimes e_l)$ under a map of basis vectors. -/
private theorem lmapDomain_sigmaBZPair (q : K) {n : ℕ} {β : Type*} (f : Fin n × Fin n → β)
    (i l : Fin n) :
    Finsupp.lmapDomain K K f (sigmaBZPair q i l) =
      if i = l then (-q⁻¹) • Finsupp.single (f (i, i)) 1
      else if i < l then -Finsupp.single (f (l, i)) 1 + (q - q⁻¹) • Finsupp.single (f (i, l)) 1
      else -Finsupp.single (f (l, i)) 1 := by
  rcases lt_trichotomy i l with h | rfl | h
  · simp only [sigmaBZPair_lt q h, h.ne, h, ↓reduceIte, map_add, map_neg, map_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  · simp only [sigmaBZPair_eq, ↓reduceIte, map_smul, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
  · simp only [sigmaBZPair_gt q h, h.ne', h.asymm, ↓reduceIte, map_neg, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]

/-- The crossing $\sigma$ on the first two factors of $K^n \otimes K^n \otimes K^n$. -/
private def sigmaBZ12 (q : K) {n : ℕ} : Module.End K ((Fin n × Fin n × Fin n) →₀ K) :=
  Finsupp.lsum K fun t ↦ LinearMap.toSpanSingleton K _ <|
    Finsupp.lmapDomain K K (fun p : Fin n × Fin n ↦ (p.fst, p.snd, t.snd.snd))
      (sigmaBZPair q t.fst t.snd.fst)

/-- The crossing $\sigma$ on the last two factors of $K^n \otimes K^n \otimes K^n$. -/
private def sigmaBZ23 (q : K) {n : ℕ} : Module.End K ((Fin n × Fin n × Fin n) →₀ K) :=
  Finsupp.lsum K fun t ↦ LinearMap.toSpanSingleton K _ <|
    Finsupp.lmapDomain K K (fun p : Fin n × Fin n ↦ (t.fst, p.fst, p.snd))
      (sigmaBZPair q t.snd.fst t.snd.snd)

private theorem sigmaBZ12_single (q : K) {n : ℕ} (i j k : Fin n) :
    sigmaBZ12 q (Finsupp.single (i, j, k) 1) =
      Finsupp.lmapDomain K K (fun p : Fin n × Fin n ↦ (p.fst, p.snd, k)) (sigmaBZPair q i j) := by
  simp [sigmaBZ12]

private theorem sigmaBZ23_single (q : K) {n : ℕ} (i j k : Fin n) :
    sigmaBZ23 q (Finsupp.single (i, j, k) 1) =
      Finsupp.lmapDomain K K (fun p : Fin n × Fin n ↦ (i, p.fst, p.snd)) (sigmaBZPair q j k) := by
  simp [sigmaBZ23]

/-- A linear map applied to $\sigma_{12}(e_i \otimes e_j \otimes e_k)$ is the contraction of its
values on basis vectors with $\sigma(e_i \otimes e_j)$. -/
private theorem apply_sigmaBZ12 (q : K) {n : ℕ} {N : Type*} [AddCommGroup N] [Module K N]
    (φ : ((Fin n × Fin n × Fin n) →₀ K) →ₗ[K] N) (i j k : Fin n) :
    φ (sigmaBZ12 q (Finsupp.single (i, j, k) 1)) =
      linearCombination K (fun p : Fin n × Fin n ↦ φ (Finsupp.single (p.fst, p.snd, k) 1))
        (sigmaBZPair q i j) := by
  rw [sigmaBZ12_single, Finsupp.lmapDomain_apply, linearMap_eq_linearCombination φ,
    Finsupp.linearCombination_mapDomain]
  rfl

/-- A linear map applied to $\sigma_{23}(e_i \otimes e_j \otimes e_k)$ is the contraction of its
values on basis vectors with $\sigma(e_j \otimes e_k)$. -/
private theorem apply_sigmaBZ23 (q : K) {n : ℕ} {N : Type*} [AddCommGroup N] [Module K N]
    (φ : ((Fin n × Fin n × Fin n) →₀ K) →ₗ[K] N) (i j k : Fin n) :
    φ (sigmaBZ23 q (Finsupp.single (i, j, k) 1)) =
      linearCombination K (fun p : Fin n × Fin n ↦ φ (Finsupp.single (i, p.fst, p.snd) 1))
        (sigmaBZPair q j k) := by
  rw [sigmaBZ23_single, Finsupp.lmapDomain_apply, linearMap_eq_linearCombination φ,
    Finsupp.linearCombination_mapDomain]
  rfl

/-- Words of length three in `Fin n` as triples. -/
private def tripleEquiv (n : ℕ) : (Fin 3 → Fin n) ≃ Fin n × Fin n × Fin n where
  toFun w := (w 0, w 1, w 2)
  invFun t := ![t.fst, t.snd.fst, t.snd.snd]
  left_inv w := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- The inverse $T^{-1} = T + (q^{-1} - q)$ of the Jimbo $R$-matrix
`TauCeti.KnotTheory.jimboGenerator` on the strands `j` and `k` of words of length three,
transported to triples. -/
private def jimboInv (u : Kˣ) {n : ℕ} (j k : Fin 3) :
    Module.End K ((Fin n × Fin n × Fin n) →₀ K) :=
  (Finsupp.domLCongr (tripleEquiv n)).conjAlgEquiv K
    (TauCeti.KnotTheory.jimboGenerator u j k + (((u⁻¹ : Kˣ) : K) - u) • 1)

private theorem jimboInv_single (u : Kˣ) {n : ℕ} (j k : Fin 3) (w : Fin 3 → Fin n) :
    jimboInv u j k (Finsupp.single (w 0, w 1, w 2) 1) =
      if w j = w k then (u : K)⁻¹ • Finsupp.single (w 0, w 1, w 2) 1
      else if w j < w k then
        Finsupp.single (w (Equiv.swap j k 0), w (Equiv.swap j k 1), w (Equiv.swap j k 2)) 1 +
          ((u : K)⁻¹ - u) • Finsupp.single (w 0, w 1, w 2) 1
      else Finsupp.single (w (Equiv.swap j k 0), w (Equiv.swap j k 1), w (Equiv.swap j k 2)) 1 := by
  -- `tripleEquiv n w` is the triple `(w 0, w 1, w 2)` by definition; folding the triples into
  -- `tripleEquiv` lets `simp` cancel it against the `tripleEquiv.symm` in `jimboInv`.
  rw [show (w 0, w 1, w 2) = tripleEquiv n w from rfl,
    show (w (Equiv.swap j k 0), w (Equiv.swap j k 1), w (Equiv.swap j k 2)) =
      tripleEquiv n (w ∘ Equiv.swap j k) from rfl]
  simp only [jimboInv, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Finsupp.domLCongr_symm, Finsupp.domLCongr_single, Equiv.symm_apply_apply,
    LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    TauCeti.KnotTheory.jimboGenerator_single_one, Units.val_inv_eq_inv_val]
  split_ifs
  · rw [← add_smul, map_smul, Finsupp.domLCongr_single]
    congr 1
    ring
  · rw [map_add, map_smul, Finsupp.domLCongr_single, Finsupp.domLCongr_single]
  · rw [add_assoc, ← add_smul, map_add, map_smul, Finsupp.domLCongr_single,
      Finsupp.domLCongr_single]
    simp


/-- In a monoid, the inverses of two elements satisfying the braid relation satisfy the braid
relation. -/
private theorem braid_of_mul_eq_one {M : Type*} [Monoid M] {a b a' b' : M} (ha : a * a' = 1)
    (ha' : a' * a = 1) (hb : b * b' = 1) (hb' : b' * b = 1) (h : a * b * a = b * a * b) :
    a' * b' * a' = b' * a' * b' := by
  have hu : (⟨a, a', ha, ha'⟩ * ⟨b, b', hb, hb'⟩ * ⟨a, a', ha, ha'⟩ : Mˣ) =
      ⟨b, b', hb, hb'⟩ * ⟨a, a', ha, ha'⟩ * ⟨b, b', hb, hb'⟩ := Units.ext h
  simpa [mul_assoc] using congrArg (fun x : Mˣ ↦ ((x⁻¹ : Mˣ) : M)) hu

/-- The crossing on slots `(1, 2)` is minus the inverse of the Jimbo $R$-matrix. -/
private theorem sigmaBZ12_eq_neg_jimboInv (u : Kˣ) {n : ℕ} :
    sigmaBZ12 (u : K) (n := n) = -jimboInv u 0 1 := by
  refine Finsupp.lhom_ext' fun ⟨i, j, k⟩ ↦ LinearMap.ext_ring ?_
  have h : jimboInv u 0 1 (Finsupp.single (i, j, k) 1) =
      if i = j then (u : K)⁻¹ • Finsupp.single (i, j, k) 1
      else if i < j then Finsupp.single (j, i, k) 1 + ((u : K)⁻¹ - u) • Finsupp.single (i, j, k) 1
      else Finsupp.single (j, i, k) 1 := by
    simpa [Equiv.swap_apply_def] using jimboInv_single u 0 1 ![i, j, k]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.neg_apply, h,
    sigmaBZ12_single, lmapDomain_sigmaBZPair]
  split_ifs with h₁ h₂
  · rw [h₁, neg_smul]
  · rw [neg_add, ← neg_smul, neg_sub]
  · rfl

/-- The crossing on slots `(2, 3)` is minus the inverse of the Jimbo $R$-matrix. -/
private theorem sigmaBZ23_eq_neg_jimboInv (u : Kˣ) {n : ℕ} :
    sigmaBZ23 (u : K) (n := n) = -jimboInv u 1 2 := by
  refine Finsupp.lhom_ext' fun ⟨i, j, k⟩ ↦ LinearMap.ext_ring ?_
  have h : jimboInv u 1 2 (Finsupp.single (i, j, k) 1) =
      if j = k then (u : K)⁻¹ • Finsupp.single (i, j, k) 1
      else if j < k then Finsupp.single (i, k, j) 1 + ((u : K)⁻¹ - u) • Finsupp.single (i, j, k) 1
      else Finsupp.single (i, k, j) 1 := by
    simpa [Equiv.swap_apply_def] using jimboInv_single u 1 2 ![i, j, k]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.neg_apply, h,
    sigmaBZ23_single, lmapDomain_sigmaBZPair]
  split_ifs with h₁ h₂
  · rw [h₁, neg_smul]
  · rw [neg_add, ← neg_smul, neg_sub]
  · rfl

/-- Yang–Baxter equation $\sigma_{12} \sigma_{23} \sigma_{12} = \sigma_{23} \sigma_{12} \sigma_{23}$
for the signed Jimbo crossing $\sigma$: it is minus the inverse of the Jimbo $R$-matrix, which
satisfies the braid relation `TauCeti.KnotTheory.jimboGenerator_braid`. -/
private theorem sigmaBZ_ybe (q : K) (hq : q ≠ 0) {n : ℕ} :
    sigmaBZ12 q (n := n) ∘ₗ sigmaBZ23 q ∘ₗ sigmaBZ12 q =
      sigmaBZ23 q ∘ₗ sigmaBZ12 q ∘ₗ sigmaBZ23 q := by
  obtain ⟨u, rfl⟩ : ∃ u : Kˣ, (u : K) = q := ⟨Units.mk0 q hq, rfl⟩
  have h := braid_of_mul_eq_one
    (TauCeti.KnotTheory.jimboGenerator_mul_add (ι := Fin n) u (show (0 : Fin 3) ≠ 1 by decide))
    (TauCeti.KnotTheory.add_mul_jimboGenerator u (by decide))
    (TauCeti.KnotTheory.jimboGenerator_mul_add u (show (1 : Fin 3) ≠ 2 by decide))
    (TauCeti.KnotTheory.add_mul_jimboGenerator u (by decide))
    (TauCeti.KnotTheory.jimboGenerator_braid u (by decide) (by decide) (by decide))
  have h' := congrArg ((Finsupp.domLCongr (tripleEquiv n)).conjAlgEquiv K) h
  simp only [map_mul] at h'
  rw [sigmaBZ12_eq_neg_jimboInv, sigmaBZ23_eq_neg_jimboInv, ← Module.End.mul_eq_comp,
    ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
  simp only [neg_mul, mul_neg, neg_neg, ← mul_assoc]
  exact congrArg Neg.neg h'


/-- The Yang–Baxter equation for $\sigma$, with $\sigma + q^{-1}$ in the outer position. -/
private theorem sigmaBZ_ybe_add (q : K) (hq : q ≠ 0) {n : ℕ} (w : (Fin n × Fin n × Fin n) →₀ K) :
    sigmaBZ12 q (sigmaBZ23 q (sigmaBZ12 q w)) + q⁻¹ • sigmaBZ23 q (sigmaBZ12 q w) =
      sigmaBZ23 q (sigmaBZ12 q (sigmaBZ23 q w + q⁻¹ • w)) := by
  rw [map_add, map_add, map_smul, map_smul]
  exact congrArg (· + _) (LinearMap.congr_fun (sigmaBZ_ybe q hq) w)

end SigmaBZ

/-! ### Skew pairings and the relation $R\,T_1 T_2 = T_1 T_2\,R$ -/

section Skew

variable {K : Type u} [Field K] {n : ℕ} {N : Type*} [AddCommGroup N] [Module K N]

/-- A family `g` indexed by pairs is `q`-skew when $g(a, a) = 0$ and $g(a, b) = -q\, g(b, a)$ for
$a < b$: these are the relations $z_{a,j}^2 = 0$ and $z_{a,j} z_{b,j} = -q\, z_{b,j} z_{a,j}$ of
§4.2 between the generators of one column. Equivalently, `g` as a linear map on
$K^n \otimes K^n$ factors through $\sigma + q^{-1}$ (`isSkew_iff`), that is, through the exterior
square $\bigwedge_q^2(K^n)$. -/
structure IsSkew (q : K) (g : Fin n × Fin n → N) : Prop where
  /-- A `q`-skew family vanishes on the diagonal. -/
  self : ∀ a, g (a, a) = 0
  /-- A `q`-skew family satisfies $g(a, b) = -q\, g(b, a)$ for $a < b$. -/
  of_lt : ∀ a b, a < b → g (a, b) = (-q) • g (b, a)

/-- A family is `q`-skew if and only if it factors through $\sigma + q^{-1}$. -/
theorem isSkew_iff (q : K) (hq : q ≠ 0) (g : Fin n × Fin n → N) :
    IsSkew q g ↔ ∃ h : Fin n × Fin n → N, ∀ p,
      g p = linearCombination K h (sigmaBZPair q p.fst p.snd) + q⁻¹ • h p := by
  constructor
  · intro hg
    refine ⟨fun p ↦ if p.fst < p.snd then q⁻¹ • g p else 0, fun ⟨a, b⟩ ↦ ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp only [sigmaBZPair_lt q hab, map_add, map_neg, map_smul,
        Finsupp.linearCombination_single, one_smul, hab, hab.asymm, ↓reduceIte, neg_zero,
        zero_add, smul_smul, ← add_smul]
      rw [show (q - q⁻¹) * (1 * q⁻¹) + q⁻¹ * q⁻¹ = 1 by field_simp; ring, one_smul]
    · simp [sigmaBZPair_eq, hg.self]
    · simp [sigmaBZPair_gt q hab, hab, hab.asymm, hg.of_lt b a hab, smul_smul, hq]
  · rintro ⟨h, hh⟩
    refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · simp [hh, sigmaBZPair_eq]
    · simp only [hh, sigmaBZPair_lt q hab, sigmaBZPair_gt q hab, map_add, map_neg, map_smul,
        Finsupp.linearCombination_single, one_smul]
      rw [smul_add, smul_neg, neg_smul, neg_neg, neg_smul, smul_smul, mul_inv_cancel₀ hq, one_smul,
        sub_smul]
      abel

end Skew

section RTT

variable {K : Type u} [Field K] {n : ℕ} {B : Type*} [Ring B] [Algebra K B]

/-- The relation $R\,T_1 T_2 = T_1 T_2\,R$ of Faddeev–Reshetikhin–Takhtajan for a matrix `T` with
entries in a `K`-algebra, where $R$ is the signed crossing $\sigma$: for all pairs `p`, `r`,
$\sum_s \sigma(e_p)_s\, T_{s_1 r_1} T_{s_2 r_2} = \sum_s \sigma(e_s)_r\, T_{p_1 s_1} T_{p_2 s_2}$.
For the crossing `e_i ⊗ v ↦ ∑ l, T i l v ⊗ e_l` of a vector past a module, this is the
Yang–Baxter equation: crossing two vectors past the module commutes with crossing them with each
other. -/
def IsRTT (q : K) (T : Matrix (Fin n) (Fin n) B) : Prop :=
  ∀ p r : Fin n × Fin n,
    linearCombination K (fun s : Fin n × Fin n ↦ T s.fst r.fst * T s.snd r.snd)
        (sigmaBZPair q p.fst p.snd) =
      ∑ s : Fin n × Fin n, sigmaBZPair q s.fst s.snd r • (T p.fst s.fst * T p.snd s.snd)

/-- The relation $R\,T_1 T_2 = T_1 T_2\,R$ is preserved by algebra homomorphisms. -/
theorem IsRTT.map {B' : Type*} [Ring B'] [Algebra K B'] {q : K} {T : Matrix (Fin n) (Fin n) B}
    (hT : IsRTT q T) (φ : B →ₐ[K] B') : IsRTT q (T.map φ) := by
  intro p r
  have h := congrArg φ.toLinearMap (hT p r)
  rw [Finsupp.apply_linearCombination] at h
  simpa [Function.comp_def] using h

/-- A `q`-skew family of pair products is mapped to one by an algebra homomorphism. -/
theorem IsSkew.map_mul {B' : Type*} [Ring B'] [Algebra K B'] {q : K} {f : Fin n → B}
    (h : IsSkew q fun s : Fin n × Fin n ↦ f s.fst * f s.snd) (φ : B →ₐ[K] B') :
    IsSkew q fun s : Fin n × Fin n ↦ φ (f s.fst) * φ (f s.snd) :=
  ⟨fun a ↦ by simpa using congrArg φ (h.self a),
    fun a b hab ↦ by simpa using congrArg φ (h.of_lt a b hab)⟩

/-- The matrix $T_1 T_2$ on pairs, with entries $T_{p_1 r_1} T_{p_2 r_2}$. -/
private def pairMat (T : Matrix (Fin n) (Fin n) B) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) B :=
  Matrix.of fun p r ↦ T p.fst r.fst * T p.snd r.snd

/-- The relation $R\,T_1 T_2 = T_1 T_2\,R$ applied to a family indexed by pairs. -/
private theorem IsRTT.pairMat_mulVec {q : K} {T : Matrix (Fin n) (Fin n) B} (hT : IsRTT q T)
    (g : Fin n × Fin n → B) (p : Fin n × Fin n) :
    (pairMat T *ᵥ fun r ↦ linearCombination K g (sigmaBZPair q r.fst r.snd)) p =
      linearCombination K (pairMat T *ᵥ g) (sigmaBZPair q p.fst p.snd) := by
  simp only [Matrix.mulVec, dotProduct, pairMat, Matrix.of_apply, linearCombination_eq_sum,
    Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
  refine Finset.sum_comm.trans (Eq.trans (Finset.sum_congr rfl fun s _ ↦ ?_) Finset.sum_comm)
  have h := congrArg (· * g s) (hT p s)
  simpa only [linearCombination_eq_sum, Finset.sum_mul, smul_mul_assoc] using h.symm

/-- A product of two families transformed by a matrix whose entries commute with the first
family is the transformation by $T_1 T_2$ of the products. -/
private theorem mulVec_mul_mulVec_eq_pairMat {T : Matrix (Fin n) (Fin n) B} {f g : Fin n → B}
    (hf : ∀ i l y, Commute (T i l) (f y)) (y u : Fin n) :
    (T *ᵥ f) y * (T *ᵥ g) u =
      (pairMat T *ᵥ fun r : Fin n × Fin n ↦ f r.fst * g r.snd) (y, u) := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul_sum, pairMat, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc, ← mul_assoc (f a), ← (hf u b a).eq, mul_assoc, mul_assoc]

/-- If `T` satisfies $R\,T_1 T_2 = T_1 T_2\,R$ and commutes with a family `f` whose pair products
are `q`-skew, the pair products of the transformed family `T *ᵥ f` are `q`-skew. -/
theorem IsRTT.isSkew_mulVec {q : K} (hq : q ≠ 0) {T : Matrix (Fin n) (Fin n) B}
    (hT : IsRTT q T) {f : Fin n → B} (hf : ∀ i l y, Commute (T i l) (f y))
    (h : IsSkew q fun s : Fin n × Fin n ↦ f s.fst * f s.snd) :
    IsSkew q fun s : Fin n × Fin n ↦ (T *ᵥ f) s.fst * (T *ᵥ f) s.snd := by
  obtain ⟨J, hJ⟩ := (isSkew_iff q hq _).mp h
  refine (isSkew_iff q hq _).mpr ⟨pairMat T *ᵥ J, fun ⟨a, b⟩ ↦ ?_⟩
  have hfun : (fun r : Fin n × Fin n ↦ f r.fst * f r.snd) =
      (fun r ↦ linearCombination K J (sigmaBZPair q r.fst r.snd)) + q⁻¹ • J := funext hJ
  rw [mulVec_mul_mulVec_eq_pairMat hf, hfun, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, hT.pairMat_mulVec]

/-- If `T` satisfies $R\,T_1 T_2 = T_1 T_2\,R$ and commutes with two families `f`, `g` that are
exchanged by $\sigma$, the transformed families `T *ᵥ f`, `T *ᵥ g` are exchanged by $\sigma$. -/
theorem IsRTT.mulVec_mul_mulVec {q : K} {T : Matrix (Fin n) (Fin n) B} (hT : IsRTT q T)
    {f g : Fin n → B} (hf : ∀ i l y, Commute (T i l) (f y)) (hg : ∀ i l y, Commute (T i l) (g y))
    (h : ∀ y u, f y * g u =
      linearCombination K (fun s : Fin n × Fin n ↦ g s.fst * f s.snd) (sigmaBZPair q y u))
    (y u : Fin n) :
    (T *ᵥ f) y * (T *ᵥ g) u =
      linearCombination K (fun s : Fin n × Fin n ↦ (T *ᵥ g) s.fst * (T *ᵥ f) s.snd)
        (sigmaBZPair q y u) := by
  have hfun : (fun r : Fin n × Fin n ↦ f r.fst * g r.snd) =
      fun r ↦ linearCombination K (fun s : Fin n × Fin n ↦ g s.fst * f s.snd)
        (sigmaBZPair q r.fst r.snd) := funext fun r ↦ h r.fst r.snd
  rw [mulVec_mul_mulVec_eq_pairMat hf, hfun, hT.pairMat_mulVec]
  exact congrArg (fun F ↦ linearCombination K F _)
    (funext fun s ↦ (mulVec_mul_mulVec_eq_pairMat hg s.fst s.snd).symm)

/-- If the entries of a matrix `X` are exchanged with a family `g` by $\sigma$, and `g` commutes
with a family `f`, then the transformed family `X *ᵥ f` is exchanged with `g` by $\sigma$. -/
theorem mulVec_mul_eq_linearCombination {q : K} {X : Matrix (Fin n) (Fin n) B} {f g : Fin n → B}
    (hX : ∀ y z u, X y z * g u =
      linearCombination K (fun s : Fin n × Fin n ↦ g s.fst * X s.snd z) (sigmaBZPair q y u))
    (hfg : ∀ z u, Commute (f z) (g u)) (y u : Fin n) :
    (X *ᵥ f) y * g u =
      linearCombination K (fun s : Fin n × Fin n ↦ g s.fst * (X *ᵥ f) s.snd)
        (sigmaBZPair q y u) := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [linearCombination_fun_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mul_assoc, (hfg z u).eq, ← mul_assoc, hX, linearCombination_mul]
  simp only [mul_assoc]

end RTT

/-! ### Multiplication and crossing operators on one column -/

section Column

variable {K : Type u} [Field K]

/-- Left multiplication by $e_i$ on the quantum exterior algebra $\bigwedge_q^\bullet(K^n)$ of
one column, with basis the subsets of `Fin n`: it sends $e_S$ to `0` if $i \in S$ and to
$(-q)^{\#\{s \in S \mid i < s\}}\, e_{S \cup \{i\}}$ otherwise. -/
def leftInsertCol (q : K) {n : ℕ} (i : Fin n) : Module.End K (Finset (Fin n) →₀ K) :=
  Finsupp.lsum K fun S ↦ LinearMap.toSpanSingleton K _ <|
    if i ∈ S then 0 else Finsupp.single (insert i S) ((-q) ^ (S.filter (i < ·)).card)

/-- The operator `leftInsertCol q i` on a basis vector. -/
theorem leftInsertCol_single (q : K) {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (c : K) :
    leftInsertCol q i (Finsupp.single S c) =
      if i ∈ S then 0 else Finsupp.single (insert i S) (c * (-q) ^ (S.filter (i < ·)).card) := by
  simp only [leftInsertCol, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  split_ifs <;> simp

/-- Multiplying by an element larger than every element of `S` inserts it without a sign. -/
theorem leftInsertCol_single_of_forall_lt (q : K) {n : ℕ} {a : Fin n} {S : Finset (Fin n)}
    (hmax : ∀ x ∈ S, x < a) (c : K) :
    leftInsertCol q a (Finsupp.single S c) = Finsupp.single (insert a S) c := by
  have hnot : a ∉ S := fun h ↦ lt_irrefl a (hmax a h)
  have hfilt : S.filter (a < ·) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun x hx ↦ lt_asymm (hmax x hx)
  simp [leftInsertCol_single, hnot, hfilt]

/-- The relations $e_a e_a = 0$ and $e_a e_b = -q\, e_b e_a$ for $a < b$ of the quantum exterior
algebra of one column. -/
theorem isSkew_leftInsertCol (q : K) {n : ℕ} :
    IsSkew q fun p : Fin n × Fin n ↦ leftInsertCol q p.fst * leftInsertCol q p.snd := by
  refine ⟨fun a ↦ Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_,
    fun a b hab ↦ Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_⟩
  · by_cases ha : a ∈ S <;> simp [leftInsertCol_single, ha]
  · have hf₁ : ((insert b S).filter (a < ·)).card =
        (S.filter (a < ·)).card + if b ∈ S then 0 else 1 := by
      simp only [Finset.filter_insert, hab, ↓reduceIte]
      split_ifs with hb
      · rw [Finset.insert_eq_of_mem (Finset.mem_filter.mpr ⟨hb, hab⟩), add_zero]
      · exact Finset.card_insert_of_notMem fun h ↦ hb (Finset.mem_filter.mp h).left
    have hf₂ : (insert a S).filter (b < ·) = S.filter (b < ·) := by
      simp only [Finset.filter_insert, hab.asymm, ↓reduceIte]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
      simp [leftInsertCol_single, ha, hb, hab.ne, hab.ne', hf₁, hf₂, Finset.insert_comm a b,
        pow_succ, mul_assoc, mul_comm]

/-- The crossing of $e_i$ past the monomial $e_{a_1} \cdots e_{a_k}$ of a word, with the vector
leaving as $e_l$: cross the first letter by $\sigma$, cross the rest of the word, and multiply the
first letter back. -/
private def crossWord (q : K) {n : ℕ} : List (Fin n) → Fin n → Fin n → (Finset (Fin n) →₀ K)
  | [], i, l => if i = l then Finsupp.single ∅ 1 else 0
  | a :: w, i, l =>
    linearCombination K (fun p : Fin n × Fin n ↦ leftInsertCol q p.fst (crossWord q w p.snd l))
      (sigmaBZPair q i a)

/-- The crossing $K^n \otimes \bigwedge_q^\bullet(K^n) \to \bigwedge_q^\bullet(K^n) \otimes K^n$
of a vector past one column, as a matrix of endomorphisms of the column:
$e_i \otimes s \mapsto \sum_l (\mathtt{crossCol}\ q\ i\ l)(s) \otimes e_l$. In `BZExtAlg K q n m`
it expresses $z_{i,j} z_{S,p} = \sum_l z_{(\mathtt{crossCol}\ q\ i\ l)(S), p}\, z_{l,j}$ for
$p < j$ (`bzGen_mul_bzCol_of_lt`). It is defined on $e_S$ by crossing the elements of `S` one at
a time by the signed crossing $\sigma$, starting with the largest. -/
def crossCol (q : K) {n : ℕ} : Matrix (Fin n) (Fin n) (Module.End K (Finset (Fin n) →₀ K)) :=
  Matrix.of fun i l ↦ Finsupp.lsum K fun S ↦
    LinearMap.toSpanSingleton K _ (crossWord q (S.sort (· ≥ ·)) i l)

/-- A vector crosses the empty column unchanged. -/
theorem crossCol_single_empty (q : K) {n : ℕ} (i l : Fin n) (c : K) :
    crossCol q i l (Finsupp.single ∅ c) = if i = l then Finsupp.single ∅ c else 0 := by
  simp only [crossCol, Matrix.of_apply, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
    Finset.sort_empty, crossWord]
  split_ifs <;> simp

/-- Crossing past a column whose largest element is `a`: cross `a` by $\sigma$, cross the rest of
the column, and multiply the first leg back. -/
theorem crossCol_single_insert (q : K) {n : ℕ} {a : Fin n} {S : Finset (Fin n)}
    (hmax : ∀ x ∈ S, x < a) (i l : Fin n) :
    crossCol q i l (Finsupp.single (insert a S) 1) =
      linearCombination K
        (fun p : Fin n × Fin n ↦ leftInsertCol q p.fst (crossCol q p.snd l (Finsupp.single S 1)))
        (sigmaBZPair q i a) := by
  simp only [crossCol, Matrix.of_apply, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
    one_smul]
  rw [Finset.sort_insert (r := (· ≥ ·)) (fun b hb ↦ (hmax b hb).le)
    fun h ↦ lt_irrefl a (hmax a h), crossWord]

/-- If the crossing of a vector past `v` is compatible with multiplication, then the crossing
past the products $e_a e_b v$, computed through that compatibility, is `q`-skew in `(a, b)`: by
the Yang–Baxter equation, the crossing maps the $-q^{-1}$-eigenspace of $\sigma$ on the last two
factors of $K^n \otimes K^n \otimes K^n$ to the one on the first two. -/
private theorem isSkew_crossCol_step (q : K) (hq : q ≠ 0) {n : ℕ} (l : Fin n)
    (v : Finset (Fin n) →₀ K)
    (hv : ∀ i a, crossCol q i l (leftInsertCol q a v) =
      linearCombination K (fun p : Fin n × Fin n ↦ leftInsertCol q p.fst (crossCol q p.snd l v))
        (sigmaBZPair q i a)) (i : Fin n) :
    IsSkew q fun ab : Fin n × Fin n ↦
      linearCombination K (fun p : Fin n × Fin n ↦
        leftInsertCol q p.fst (crossCol q p.snd l (leftInsertCol q ab.snd v)))
        (sigmaBZPair q i ab.fst) := by
  obtain ⟨J, hJ⟩ := (isSkew_iff q hq _).mp (isSkew_leftInsertCol q (n := n))
  let Z : ((Fin n × Fin n × Fin n) →₀ K) →ₗ[K] (Finset (Fin n) →₀ K) :=
    linearCombination K fun t ↦ J (t.fst, t.snd.fst) (crossCol q t.snd.snd l v)
  have hZ : ∀ x y z, leftInsertCol q x (leftInsertCol q y (crossCol q z l v)) =
      (Z ∘ₗ (sigmaBZ12 q + q⁻¹ • LinearMap.id)) (Finsupp.single (x, y, z) 1) := fun x y z ↦ by
    have h := LinearMap.congr_fun (hJ (x, y)) (crossCol q z l v)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
      linearCombination_apply_apply] at h
    simp only [h, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_smul, apply_sigmaBZ12, Z, Finsupp.linearCombination_single,
      one_smul]
  have hG : ∀ a b, linearCombination K (fun p : Fin n × Fin n ↦
        leftInsertCol q p.fst (crossCol q p.snd l (leftInsertCol q b v))) (sigmaBZPair q i a) =
      (Z ∘ₗ (sigmaBZ12 q + q⁻¹ • LinearMap.id) ∘ₗ sigmaBZ23 q)
        (sigmaBZ12 q (Finsupp.single (i, a, b) 1)) := fun a b ↦ by
    rw [apply_sigmaBZ12]
    refine congrArg (fun F ↦ linearCombination K F _) (funext fun p ↦ ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply (f := Z),
      apply_sigmaBZ23, hv, Finsupp.apply_linearCombination]
    exact congrArg (fun F ↦ linearCombination K F _) (funext fun s ↦ hZ _ _ _)
  refine (isSkew_iff q hq _).mpr
    ⟨fun s ↦ Z (sigmaBZ23 q (sigmaBZ12 q (Finsupp.single (i, s.fst, s.snd) 1))), fun ⟨a, b⟩ ↦ ?_⟩
  rw [hG]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [sigmaBZ_ybe_add q hq, map_add, map_add, map_smul, map_smul, map_add, map_smul,
    ← LinearMap.comp_apply (f := Z), ← LinearMap.comp_apply (f := Z ∘ₗ sigmaBZ23 q),
    apply_sigmaBZ23]
  rfl

/-- Crossing past a product $e_a e_S$ with `a` larger than every element of `S`, for a multiple
of the basis vector $e_S$. -/
private theorem crossCol_leftInsertCol_single_of_forall_lt (q : K) {n : ℕ} {a : Fin n}
    {S : Finset (Fin n)} (hmax : ∀ x ∈ S, x < a) (i l : Fin n) (c : K) :
    crossCol q i l (leftInsertCol q a (Finsupp.single S c)) =
      linearCombination K
        (fun p : Fin n × Fin n ↦ leftInsertCol q p.fst (crossCol q p.snd l (Finsupp.single S c)))
        (sigmaBZPair q i a) := by
  rw [← Finsupp.smul_single_one S c]
  simp only [map_smul]
  rw [linearCombination_fun_smul, leftInsertCol_single_of_forall_lt q hmax,
    crossCol_single_insert q hmax]

/-- Compatibility of the crossing with multiplication, on basis vectors. -/
private theorem crossCol_leftInsertCol_single (q : K) (hq : q ≠ 0) {n : ℕ} (l : Fin n)
    (S : Finset (Fin n)) (i a : Fin n) :
    crossCol q i l (leftInsertCol q a (Finsupp.single S 1)) =
      linearCombination K
        (fun p : Fin n × Fin n ↦ leftInsertCol q p.fst (crossCol q p.snd l (Finsupp.single S 1)))
        (sigmaBZPair q i a) := by
  induction S using Finset.induction_on_max generalizing i a with
  | empty => exact crossCol_leftInsertCol_single_of_forall_lt q (by simp) i l 1
  | insert b S hmax ih =>
    have hskew := isSkew_crossCol_step q hq l (Finsupp.single S 1) (fun i a ↦ ih i a) i
    have hb := leftInsertCol_single_of_forall_lt q hmax (1 : K)
    rcases lt_trichotomy a b with hab | rfl | hab
    · obtain ⟨c, hc⟩ : ∃ c, leftInsertCol q a (Finsupp.single S 1) =
          Finsupp.single (insert a S) c := by
        rw [leftInsertCol_single]
        split_ifs
        exacts [⟨0, (Finsupp.single_zero _).symm⟩, ⟨_, rfl⟩]
      have hmax' : ∀ x ∈ insert a S, x < b := fun x hx ↦
        (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hab) (hmax x)
      have hswap := LinearMap.congr_fun ((isSkew_leftInsertCol q).of_lt a b hab)
        (Finsupp.single S 1)
      simp only [mul_apply_eq_comp, LinearMap.smul_apply] at hswap
      have h := hskew.of_lt a b hab
      simp only [hc, ← crossCol_leftInsertCol_single_of_forall_lt q hmax'] at h
      rw [← hb, hswap, map_smul, hc, ← h]
    · have h := hskew.self a
      have hzero := LinearMap.congr_fun ((isSkew_leftInsertCol q).self a) (Finsupp.single S 1)
      simp only [mul_apply_eq_comp, LinearMap.zero_apply] at hzero
      rw [← hb, hzero, map_zero]
      exact h.symm
    · exact crossCol_leftInsertCol_single_of_forall_lt q
        (fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hab) fun h ↦ (hmax x h).trans hab)
        i l 1

/-- The crossing of a vector past a column is compatible with the multiplication of the column:
crossing $e_i$ past $e_a s$ is crossing $e_i \otimes e_a$ by $\sigma$, crossing the second leg
past $s$, and multiplying by the first leg. -/
theorem crossCol_mul_leftInsertCol (q : K) (hq : q ≠ 0) {n : ℕ} (i l a : Fin n) :
    crossCol q i l * leftInsertCol q a =
      linearCombination K (fun p : Fin n × Fin n ↦ leftInsertCol q p.fst * crossCol q p.snd l)
        (sigmaBZPair q i a) := by
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simpa [linearCombination_apply_apply] using crossCol_leftInsertCol_single q hq l S i a

/-- A family `Y` of endomorphisms of a column indexed by pairs behaves like the crossing of two
vectors past the column with respect to multiplication: `Y (i, l)` composed with multiplication
by $e_a$ is the crossing of $e_l$ and then $e_i$ past $e_a$ by $\sigma$, followed by `Y` on the
last two legs and multiplication by the first. -/
private def CrossesMul (q : K) {n : ℕ}
    (Y : Fin n × Fin n → Module.End K (Finset (Fin n) →₀ K)) : Prop :=
  ∀ (p : Fin n × Fin n) (a : Fin n), Y p * leftInsertCol q a =
    linearCombination K (fun t : Fin n × Fin n × Fin n ↦ leftInsertCol q t.fst * Y t.snd)
      (sigmaBZ12 q (sigmaBZ23 q (Finsupp.single (p.fst, p.snd, a) 1)))

/-- Two families crossing multiplication agree as soon as they agree on $e_\emptyset$, because
$\bigwedge_q^\bullet(K^n)$ is generated by $e_\emptyset$ under multiplication. -/
private theorem CrossesMul.ext {q : K} {n : ℕ}
    {Y Y' : Fin n × Fin n → Module.End K (Finset (Fin n) →₀ K)} (hY : CrossesMul q Y)
    (hY' : CrossesMul q Y') (h : ∀ p, Y p (Finsupp.single ∅ 1) = Y' p (Finsupp.single ∅ 1)) :
    Y = Y' := by
  funext p
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  induction S using Finset.induction_on_max generalizing p with
  | empty => exact h p
  | insert a S hmax ih =>
    rw [← leftInsertCol_single_of_forall_lt q hmax, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hY,
      hY', linearCombination_apply_apply, linearCombination_apply_apply]
    simp only [mul_apply_eq_comp, ih]

/-- The pair products of the entries of `crossCol` cross multiplication. -/
private theorem crossesMul_crossCol (q : K) (hq : q ≠ 0) {n : ℕ} (r : Fin n × Fin n) :
    CrossesMul q fun s : Fin n × Fin n ↦ crossCol q s.fst r.fst * crossCol q s.snd r.snd := by
  intro p a
  rw [← LinearMap.comp_apply, apply_sigmaBZ23, mul_assoc, crossCol_mul_leftInsertCol q hq,
    mul_linearCombination]
  refine congrArg (fun F ↦ linearCombination K F _) (funext fun s ↦ ?_)
  rw [LinearMap.comp_apply, apply_sigmaBZ12, ← mul_assoc, crossCol_mul_leftInsertCol q hq,
    linearCombination_mul]
  simp only [Finsupp.linearCombination_single, one_smul, mul_assoc]

/-- Crossing multiplication is preserved by applying $\sigma$ to the two vectors first: this is
the Yang–Baxter equation for $\sigma$. -/
private theorem CrossesMul.sigma {q : K} (hq : q ≠ 0) {n : ℕ}
    {Y : Fin n × Fin n → Module.End K (Finset (Fin n) →₀ K)} (hY : CrossesMul q Y) :
    CrossesMul q fun p ↦ linearCombination K Y (sigmaBZPair q p.fst p.snd) := by
  intro p a
  let Z : ((Fin n × Fin n × Fin n) →₀ K) →ₗ[K] Module.End K (Finset (Fin n) →₀ K) :=
    linearCombination K fun t ↦ leftInsertCol q t.fst * Y t.snd
  have hZ : (linearCombination K fun t : Fin n × Fin n × Fin n ↦
      leftInsertCol q t.fst * linearCombination K Y (sigmaBZPair q t.snd.fst t.snd.snd)) =
      Z ∘ₗ sigmaBZ23 q := by
    refine Finsupp.lhom_ext' fun ⟨i, j, k⟩ ↦ LinearMap.ext_ring ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
      apply_sigmaBZ23]
    simp only [Finsupp.linearCombination_single, one_smul, mul_linearCombination, Z]
  have hybe := LinearMap.congr_fun (sigmaBZ_ybe q hq) (Finsupp.single (p.fst, p.snd, a) 1)
  simp only [LinearMap.comp_apply] at hybe
  rw [hZ, linearCombination_mul, LinearMap.comp_apply, ← hybe, ← LinearMap.comp_apply (f := Z),
    ← LinearMap.comp_apply (f := Z ∘ₗ sigmaBZ12 q), apply_sigmaBZ12]
  exact congrArg (fun F ↦ linearCombination K F _) (funext fun s ↦ hY s a)

/-- Crossing multiplication is preserved by linear combinations. -/
private theorem CrossesMul.sum_smul {q : K} {n : ℕ} {ι : Type*} [Fintype ι] (c : ι → K)
    {Y : ι → Fin n × Fin n → Module.End K (Finset (Fin n) →₀ K)} (hY : ∀ s, CrossesMul q (Y s)) :
    CrossesMul q fun p ↦ ∑ s, c s • Y s p := by
  intro p a
  simp only [Finset.sum_mul, smul_mul_assoc, hY _ p a, Finset.mul_sum, mul_smul_comm]
  rw [linearCombination_fun_sum]
  exact Finset.sum_congr rfl fun s _ ↦ (linearCombination_fun_smul _ _ _).symm

/-- The crossing of a vector past a column satisfies the Yang–Baxter equation with $\sigma$:
crossing two vectors past the column commutes with crossing them with each other. -/
theorem isRTT_crossCol (q : K) (hq : q ≠ 0) {n : ℕ} : IsRTT q (crossCol q (n := n)) := by
  intro p r
  refine congrFun (CrossesMul.ext (CrossesMul.sigma hq (crossesMul_crossCol q hq r))
    (CrossesMul.sum_smul (fun s : Fin n × Fin n ↦ sigmaBZPair q s.fst s.snd r)
      fun s ↦ crossesMul_crossCol q hq s) fun p ↦ ?_) p
  have h : ∀ s t : Fin n × Fin n, (crossCol q s.fst t.fst * crossCol q s.snd t.snd)
      (Finsupp.single ∅ 1) = if s = t then Finsupp.single ∅ 1 else 0 := fun s t ↦ by
    simp only [mul_apply_eq_comp, crossCol_single_empty, Prod.ext_iff]
    split_ifs <;> simp_all [crossCol_single_empty]
  simp [linearCombination_eq_sum, LinearMap.sum_apply, h]

/-- Crossing a vector past a column preserves the number of elements of the column. -/
theorem crossCol_single_mem_supported (q : K) {n : ℕ} (i l : Fin n) (S : Finset (Fin n)) :
    crossCol q i l (Finsupp.single S 1) ∈
      Finsupp.supported K K {T : Finset (Fin n) | T.card = S.card} := by
  induction S using Finset.induction_on_max generalizing i with
  | empty =>
    rw [crossCol_single_empty]
    split_ifs
    exacts [Finsupp.single_mem_supported K _ rfl, zero_mem _]
  | insert a S hmax ih =>
    have hins : ∀ (x : Fin n) (v : Finset (Fin n) →₀ K),
        v ∈ Finsupp.supported K K {T : Finset (Fin n) | T.card = S.card} →
        leftInsertCol q x v ∈
          Finsupp.supported K K {T : Finset (Fin n) | T.card = (insert a S).card} := fun x v hv ↦ by
      rw [Finsupp.supported_eq_span_single] at hv
      refine (Submodule.map_span_le (leftInsertCol q x) _ _).mpr ?_ (Submodule.mem_map_of_mem hv)
      rintro _ ⟨T, hT, rfl⟩
      obtain hT : T.card = S.card := hT
      rw [leftInsertCol_single]
      split_ifs with hx
      · exact zero_mem _
      · refine Finsupp.single_mem_supported K _ (?_ : (insert x T).card = (insert a S).card)
        rw [Finset.card_insert_of_notMem hx, hT,
          Finset.card_insert_of_notMem fun h ↦ lt_irrefl a (hmax a h)]
    rw [crossCol_single_insert q hmax, Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (hins _ _ (ih _))

end Column

/-! ### Operators on the model -/

section Model

variable {K : Type u} [Field K] {n m : ℕ}

/-- The endomorphism of the model acting by `f` on column `c`, before it is known to be
multiplicative. -/
private def colEndAux (c : Fin m) (f : Module.End K (Finset (Fin n) →₀ K)) :
    Module.End K (QExtNM K n m) :=
  Finsupp.lsum K fun S ↦
    Finsupp.lmapDomain K K (Function.update S c) ∘ₗ f ∘ₗ Finsupp.lsingle (S c)

private theorem colEndAux_single (c : Fin m) (f : Module.End K (Finset (Fin n) →₀ K))
    (S : Fin m → Finset (Fin n)) (a : K) :
    colEndAux c f (Finsupp.single S a) =
      (f (Finsupp.single (S c) a)).mapDomain (Function.update S c) := by
  simp [colEndAux]

private theorem colEndAux_mapDomain (c : Fin m) (f : Module.End K (Finset (Fin n) →₀ K))
    (S : Fin m → Finset (Fin n)) (v : Finset (Fin n) →₀ K) :
    colEndAux c f (v.mapDomain (Function.update S c)) =
      (f v).mapDomain (Function.update S c) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [Finsupp.mapDomain_add, hv, hw]
  | single T a => simp [Finsupp.mapDomain_single, colEndAux_single]

/-- The endomorphism `colEnd c f` of the model `QExtNM K n m`, the tensor product of the columns,
acting by `f` on column `c` and by the identity on the other columns. -/
def colEnd (c : Fin m) :
    Module.End K (Finset (Fin n) →₀ K) →ₐ[K] Module.End K (QExtNM K n m) :=
  AlgHom.ofLinearMap
    { toFun := colEndAux c
      map_add' := fun f g ↦ Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring <| by
        simp [colEndAux_single, Finsupp.mapDomain_add]
      map_smul' := fun a f ↦ Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring <| by
        simp [colEndAux_single, Finsupp.mapDomain_smul] }
    (Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring <| by
      simp [colEndAux_single, Finsupp.mapDomain_single])
    fun f g ↦ Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring <| by
      simp [colEndAux_single, colEndAux_mapDomain]

/-- The operator `colEnd c f` on a basis vector: apply `f` to the entry of column `c`. -/
theorem colEnd_single (c : Fin m) (f : Module.End K (Finset (Fin n) →₀ K))
    (S : Fin m → Finset (Fin n)) (a : K) :
    colEnd c f (Finsupp.single S a) =
      (f (Finsupp.single (S c) a)).mapDomain (Function.update S c) :=
  colEndAux_single c f S a

/-- Operators acting on different columns commute. -/
theorem commute_colEnd {c c' : Fin m} (h : c ≠ c') (f g : Module.End K (Finset (Fin n) →₀ K)) :
    Commute (colEnd (m := m) c f) (colEnd c' g) := by
  have hsum : ∀ (c : Fin m) (f : Module.End K (Finset (Fin n) →₀ K)) (S : Fin m → Finset (Fin n)),
      colEnd c f (Finsupp.single S 1) =
        ∑ T, f (Finsupp.single (S c) 1) T • Finsupp.single (Function.update S c T) (1 : K) :=
    fun c f S ↦ by
      rw [colEnd_single, Finsupp.mapDomain, Finsupp.sum_fintype _ _ fun _ ↦ Finsupp.single_zero _]
      simp
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, hsum, map_sum,
    map_smul, Function.update_of_ne h, Function.update_of_ne h.symm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Function.update_comm h, mul_comm]

/-- Left multiplication by the generators $z_{i,j}$, $i \in \mathrm{Fin}\,n$, on the model, on
vectors whose columns before `p` are empty: the vector $e_i$ crosses the columns
`p, p + 1, …, j - 1` by `crossCol` and is then multiplied into column `j` by `leftInsertCol`.
The generator $z_{i,j}$ acts by `leftMulFrom q j 0 i` (`bzLeftAction_bzGen`). -/
def leftMulFrom (q : K) (j : Fin m) (p : ℕ) : Fin n → Module.End K (QExtNM K n m) :=
  if h : p < j.val then
    (crossCol q).map (colEnd ⟨p, h.trans j.isLt⟩) *ᵥ leftMulFrom q j (p + 1)
  else fun i ↦ colEnd j (leftInsertCol q i)
termination_by j.val - p

/-- From a column `p ≥ j` on, `leftMulFrom` is multiplication into column `j`. -/
theorem leftMulFrom_of_le (q : K) (j : Fin m) {p : ℕ} (hp : j.val ≤ p) :
    leftMulFrom (n := n) q j p = fun i ↦ colEnd j (leftInsertCol q i) := by
  rw [leftMulFrom]
  simp only [not_lt.mpr hp, ↓reduceDIte]

/-- At a column `p < j`, `leftMulFrom` crosses column `p` and continues at column `p + 1`. -/
theorem leftMulFrom_of_lt (q : K) (j : Fin m) {p : ℕ} (hp : p < j.val) :
    leftMulFrom (n := n) q j p =
      (crossCol q).map (colEnd ⟨p, hp.trans j.isLt⟩) *ᵥ leftMulFrom q j (p + 1) := by
  rw [leftMulFrom]
  simp only [hp, ↓reduceDIte]

/-- Operators on a column before `p` commute with `leftMulFrom q j p`, for `p ≤ j`. -/
theorem commute_colEnd_leftMulFrom (q : K) (j : Fin m) {p : ℕ} {c : Fin m} (hc : c.val < p)
    (hp : p ≤ j.val) (g : Module.End K (Finset (Fin n) →₀ K)) (i : Fin n) :
    Commute (colEnd c g) (leftMulFrom q j p i) := by
  induction hd : j.val - p generalizing p i with
  | zero =>
    rw [leftMulFrom_of_le q j (by omega)]
    exact commute_colEnd (Fin.ne_of_val_ne (by omega)) _ _
  | succ d ih =>
    have hlt : p < j.val := by omega
    rw [leftMulFrom_of_lt q j hlt]
    exact Commute.sum_right _ _ _ fun z _ ↦
      (commute_colEnd (Fin.ne_of_val_ne hc.ne) _ _).mul_right
        (ih (by omega) (by omega) z (by omega))

/-- The relations $z_{a,j}^2 = 0$ and $z_{a,j} z_{b,j} = -q\, z_{b,j} z_{a,j}$ for $a < b$ of
§4.2 for the operators `leftMulFrom q j p`. -/
theorem isSkew_leftMulFrom (q : K) (hq : q ≠ 0) (j : Fin m) (p : ℕ) :
    IsSkew q fun s : Fin n × Fin n ↦ leftMulFrom q j p s.fst * leftMulFrom q j p s.snd := by
  induction hd : j.val - p generalizing p with
  | zero =>
    rw [leftMulFrom_of_le q j (by omega)]
    exact (isSkew_leftInsertCol q).map_mul (colEnd j)
  | succ d ih =>
    have hlt : p < j.val := by omega
    rw [leftMulFrom_of_lt q j hlt]
    exact ((isRTT_crossCol q hq).map _).isSkew_mulVec hq
      (fun i l y ↦ commute_colEnd_leftMulFrom q j (Nat.lt_succ_self p) hlt _ y)
      (ih (p + 1) (by omega))

/-- The relations of §4.2 between generators of two columns `p < j`, in terms of the signed
crossing, for the operators `leftMulFrom`:
$z_{y,j} z_{u,p} = \sum_{s} \sigma(e_y \otimes e_u)_s\, z_{s_1,p} z_{s_2,j}$. -/
theorem leftMulFrom_mul_leftMulFrom (q : K) (hq : q ≠ 0) {p j : Fin m} (hpj : p < j) (c : ℕ)
    (hc : c ≤ p.val) (y u : Fin n) :
    leftMulFrom q j c y * leftMulFrom q p c u =
      linearCombination K
        (fun s : Fin n × Fin n ↦ leftMulFrom q p c s.fst * leftMulFrom q j c s.snd)
        (sigmaBZPair q y u) := by
  have hpj' : p.val < j.val := hpj
  induction hd : p.val - c generalizing c y u with
  | zero =>
    obtain rfl : c = p.val := by omega
    rw [leftMulFrom_of_lt q j hpj', leftMulFrom_of_le q p le_rfl]
    refine mulVec_mul_eq_linearCombination (fun y z u ↦ ?_)
      (fun z u ↦ (commute_colEnd_leftMulFrom q j (Nat.lt_succ_self p.val) hpj' _ z).symm) y u
    simp only [Matrix.map_apply, ← map_mul, crossCol_mul_leftInsertCol q hq]
    exact Finsupp.apply_linearCombination K (colEnd p).toLinearMap _ _
  | succ d ih =>
    have hlt : c < p.val := by omega
    rw [leftMulFrom_of_lt q j (hlt.trans hpj'), leftMulFrom_of_lt q p hlt]
    exact ((isRTT_crossCol q hq).map _).mulVec_mul_mulVec
      (fun i l y ↦ commute_colEnd_leftMulFrom q j (Nat.lt_succ_self c) (by omega) _ y)
      (fun i l y ↦ commute_colEnd_leftMulFrom q p (Nat.lt_succ_self c) hlt _ y)
      (fun y u ↦ ih (c + 1) hlt y u (by omega)) y u

/-- A vector crosses an empty column of the model unchanged. -/
theorem colEnd_crossCol_single (q : K) {c : Fin m} {T : Fin m → Finset (Fin n)} (hT : T c = ∅)
    (i l : Fin n) :
    colEnd c (crossCol q i l) (Finsupp.single T 1) = if i = l then Finsupp.single T 1 else 0 := by
  rw [colEnd_single, hT, crossCol_single_empty]
  split_ifs
  · rw [Finsupp.mapDomain_single, ← hT, Function.update_eq_self]
  · exact Finsupp.mapDomain_zero

/-- Past empty columns a vector crosses unchanged: if the columns of `T` before `j` are empty,
`leftMulFrom` is multiplication into column `j`. -/
theorem leftMulFrom_single (q : K) (j : Fin m) (p : ℕ) (a : Fin n)
    (T : Fin m → Finset (Fin n)) (hT : ∀ c : Fin m, c < j → T c = ∅) :
    leftMulFrom q j p a (Finsupp.single T 1) =
      colEnd j (leftInsertCol q a) (Finsupp.single T 1) := by
  induction hd : j.val - p generalizing p a with
  | zero => rw [leftMulFrom_of_le q j (by omega)]
  | succ d ih =>
    have hlt : p < j.val := by omega
    have h : ∀ z, colEnd ⟨p, hlt.trans j.isLt⟩ (crossCol q a z)
        (leftMulFrom q j (p + 1) z (Finsupp.single T 1)) =
        if a = z then colEnd j (leftInsertCol q z) (Finsupp.single T 1) else 0 := fun z ↦ by
      rw [← mul_apply_eq_comp, (commute_colEnd_leftMulFrom q j (Nat.lt_succ_self p) hlt _ z).eq,
        mul_apply_eq_comp, colEnd_crossCol_single q (hT _ hlt)]
      split_ifs
      · exact ih (p + 1) z (by omega)
      · exact map_zero _
    rw [leftMulFrom_of_lt q j hlt]
    simp [Matrix.mulVec, dotProduct, LinearMap.sum_apply, h]

end Model

end Papers.arxiv_1210_6437
