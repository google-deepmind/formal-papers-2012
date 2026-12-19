/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweBasis
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The grading of $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$

The relations of §4.2 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality*
(`arXiv:1210.6437v4`) are homogeneous of degree two in the generators $z_{i,j}$, so the presented
algebra `BZExtAlg K q n m` is graded with the generators in degree one, and
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ in Theorem 4.2.2 is its degree $K$ part.
This file identifies that graded piece with the span `BZExtAlgDeg q n m K` of the ordered
monomials `bzTuple q S` with $\sum_j |S_j| = K$, for $q \ne 0$.

- `bzDegreeHom q n m`: the algebra homomorphism $z_{i,j} \mapsto z_{i,j}\, t$ to polynomials in
  $t$, which records the grading.
- `bzGenSpan q n m`: the span of the generators; its $d$-th power is the span of the products of
  $d$ generators.
- `bzExtAlgDeg_eq_bzGenSpan_pow`, `mem_bzExtAlgDeg_iff`: `BZExtAlgDeg q n m d` is the span of the
  products of $d$ generators, and is the set of elements $x$ that `bzDegreeHom` sends to
  $x\, t^d$.
- `iSupIndep_bzExtAlgDeg`, `iSup_bzExtAlgDeg`, `one_mem_bzExtAlgDeg`, `mul_mem_bzExtAlgDeg`,
  `bzExtAlgGradedAlgebra`: the subspaces `BZExtAlgDeg q n m d` form a grading of the algebra.
-/

public noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1210_6437

universe u

variable {K : Type u} [Field K]

/-- The algebra homomorphism $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m) \to
\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)[t]$ with $z_{i,j} \mapsto z_{i,j}\, t$.
It exists because the relations of §4.2 of `arXiv:1210.6437v4` are homogeneous, and it sends a
product of $d$ generators $x$ to $x\, t^d$. -/
def bzDegreeHom (q : K) (n m : ℕ) : BZExtAlg K q n m →ₐ[K] Polynomial (BZExtAlg K q n m) :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun p : Fin n × Fin m ↦
      Polynomial.monomial 1 (bzGen q p.fst p.snd), by
    intro a b hr
    cases hr with
    | sq_zero i j =>
      simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, Polynomial.monomial_mul_monomial,
        bzGen_sq_zero]
    | same_col hil j =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Polynomial.monomial_mul_monomial,
        Polynomial.smul_monomial]
      rw [bzGen_same_col q hil j]
    | same_row i hjp =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Polynomial.monomial_mul_monomial,
        Polynomial.smul_monomial]
      rw [bzGen_same_row q i hjp]
    | lt_lt hil hjp =>
      simp only [map_mul, map_neg, FreeAlgebra.lift_ι_apply, Polynomial.monomial_mul_monomial]
      rw [bzGen_lt_lt q hil hjp, map_neg]
    | lt_gt hil hjp =>
      simp only [map_add, map_neg, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
        Polynomial.monomial_mul_monomial, Polynomial.smul_monomial]
      rw [bzGen_lt_gt q hil hjp, map_add, map_neg]⟩

/-- The homomorphism `bzDegreeHom` sends $z_{i,j}$ to $z_{i,j}\, t$. -/
@[simp] theorem bzDegreeHom_bzGen (q : K) {n m : ℕ} (i : Fin n) (j : Fin m) :
    bzDegreeHom q n m (bzGen q i j) = Polynomial.monomial 1 (bzGen q i j) := by
  simp [bzDegreeHom, bzGen_eq]

/-- The span of the generators $z_{i,j}$ of
$\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$. Its $d$-th power is the span of the
products of $d$ generators. -/
def bzGenSpan (q : K) (n m : ℕ) : Submodule K (BZExtAlg K q n m) :=
  Submodule.span K (Set.range fun ij : Fin n × Fin m ↦ bzGen q ij.fst ij.snd)

/-- The generators lie in their span. -/
theorem bzGen_mem_bzGenSpan (q : K) {n m : ℕ} (i : Fin n) (j : Fin m) :
    bzGen q i j ∈ bzGenSpan (K := K) q n m :=
  Submodule.subset_span ⟨(i, j), rfl⟩

/-- The homomorphism `bzDegreeHom` sends a linear combination $x$ of products of $d$ generators
to $x\, t^d$. -/
theorem bzDegreeHom_of_mem_bzGenSpan_pow (q : K) {n m d : ℕ} {x : BZExtAlg K q n m}
    (hx : x ∈ bzGenSpan q n m ^ d) : bzDegreeHom q n m x = Polynomial.monomial d x := by
  induction d generalizing x with
  | zero =>
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [AlgHom.commutes, Polynomial.monomial_zero_left, Polynomial.algebraMap_apply]
  | succ d ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_)
      (fun a b ha hb ↦ by rw [map_add, ha, hb, map_add])
    have hb' : bzDegreeHom q n m b = Polynomial.monomial 1 b := by
      refine Submodule.span_induction ?_ (by rw [map_zero, map_zero])
        (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, map_add])
        (fun c a _ ha ↦ by rw [map_smul, ha, Polynomial.smul_monomial]) hb
      rintro _ ⟨ij, rfl⟩
      exact bzDegreeHom_bzGen q ij.fst ij.snd
    rw [map_mul, ih ha, hb', Polynomial.monomial_mul_monomial]

/-- A product of elements of the powers $M^{e_i}$ of a submodule $M$ of an algebra lies in the
power of $M$ with exponent the sum of the $e_i$. -/
private theorem list_prod_map_mem_pow_sum {A ι : Type*} [Semiring A] [Algebra K A]
    (M : Submodule K A) (f : ι → A) (e : ι → ℕ) (l : List ι) (h : ∀ i ∈ l, f i ∈ M ^ e i) :
    (l.map f).prod ∈ M ^ (l.map e).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Submodule.mul_mem_mul (h a List.mem_cons_self)
      (ih fun i hi ↦ h i (List.mem_cons_of_mem a hi))

/-- The column monomial $z_{S,j}$ is a product of $|S|$ generators. -/
theorem bzCol_mem_bzGenSpan_pow (q : K) {n m : ℕ} (S : Finset (Fin n)) (j : Fin m) :
    bzCol q S j ∈ bzGenSpan (K := K) q n m ^ S.card := by
  have h := list_prod_map_mem_pow_sum (bzGenSpan (K := K) q n m) (fun i ↦ bzGen q i j)
    (fun _ ↦ 1) (S.sort (· ≥ ·)) fun i _ ↦ by
      rw [pow_one]
      exact bzGen_mem_bzGenSpan q i j
  rwa [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, Finset.length_sort,
    ← bzCol_eq] at h

/-- The ordered monomial $z_{S_1,1} \cdots z_{S_m,m}$ is a product of $\sum_j |S_j|$
generators. -/
theorem bzTuple_mem_bzGenSpan_pow (q : K) {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    bzTuple q S ∈ bzGenSpan (K := K) q n m ^ ∑ j, (S j).card := by
  have h := list_prod_map_mem_pow_sum (bzGenSpan (K := K) q n m) (fun j ↦ bzCol q (S j) j)
    (fun j ↦ (S j).card) (List.finRange m) fun j _ ↦ bzCol_mem_bzGenSpan_pow q (S j) j
  rwa [← bzTuple_eq, ← Fin.sum_univ_def] at h

/-- The span of the ordered monomials of degree $d$ is contained in the span of the products of
$d$ generators. -/
theorem bzExtAlgDeg_le_bzGenSpan_pow (q : K) (n m d : ℕ) :
    BZExtAlgDeg (K := K) q n m d ≤ bzGenSpan q n m ^ d := by
  rw [bzExtAlgDeg_eq, Submodule.span_le]
  rintro _ ⟨⟨S, rfl⟩, rfl⟩
  exact bzTuple_mem_bzGenSpan_pow q S

/-- The coefficient of $t^d$ in the image under `bzDegreeHom` of any element lies in the span of
the ordered monomials of degree $d$. -/
theorem coeff_bzDegreeHom_mem_bzExtAlgDeg {q : K} (hq : q ≠ 0) {n m : ℕ} (d : ℕ)
    (x : BZExtAlg K q n m) : (bzDegreeHom q n m x).coeff d ∈ BZExtAlgDeg q n m d := by
  have hx : x ∈ Submodule.span K (Set.range (bzTuple (K := K) (n := n) (m := m) q)) := by
    rw [span_bzTuple_eq_top q hq]
    trivial
  refine Submodule.span_induction ?_ (by rw [map_zero, Polynomial.coeff_zero]; exact zero_mem _)
    (fun a b _ _ ha hb ↦ by rw [map_add, Polynomial.coeff_add]; exact add_mem ha hb)
    (fun c a _ ha ↦ by
      rw [map_smul, AddMonoidAlgebra.coeff_smul_apply]
      exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨S, rfl⟩
  rw [bzDegreeHom_of_mem_bzGenSpan_pow q (bzTuple_mem_bzGenSpan_pow q S),
    Polynomial.coeff_monomial_apply]
  split_ifs with h
  · exact bzTuple_mem_bzExtAlgDeg q n m d ⟨S, h⟩
  · exact zero_mem _

/-- **Theorem 4.2.2(1)**, identification of the graded piece: for $q \ne 0$ the span
`BZExtAlgDeg q n m d` of the ordered monomials of degree $d$ is the set of elements of degree $d$
for the grading of the presented algebra in which the generators $z_{i,j}$ have degree one, that
is, the elements $x$ that `bzDegreeHom` sends to $x\, t^d$. -/
theorem mem_bzExtAlgDeg_iff {q : K} (hq : q ≠ 0) {n m d : ℕ} {x : BZExtAlg K q n m} :
    x ∈ BZExtAlgDeg q n m d ↔ bzDegreeHom q n m x = Polynomial.monomial d x := by
  refine ⟨fun hx ↦ bzDegreeHom_of_mem_bzGenSpan_pow q (bzExtAlgDeg_le_bzGenSpan_pow q n m d hx),
    fun hx ↦ ?_⟩
  have h := coeff_bzDegreeHom_mem_bzExtAlgDeg hq d x
  rwa [hx, Polynomial.coeff_monomial_same] at h

/-- **Theorem 4.2.2(1)**, identification of the graded piece: for $q \ne 0$ the span
`BZExtAlgDeg q n m d` of the ordered monomials of degree $d$ is the span of all products of $d$
generators $z_{i,j}$, the degree $d$ part
$\bigwedge_q^d(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ of the presented algebra. -/
theorem bzExtAlgDeg_eq_bzGenSpan_pow {q : K} (hq : q ≠ 0) (n m d : ℕ) :
    BZExtAlgDeg (K := K) q n m d = bzGenSpan q n m ^ d :=
  le_antisymm (bzExtAlgDeg_le_bzGenSpan_pow q n m d) fun _ hx ↦
    (mem_bzExtAlgDeg_iff hq).mpr (bzDegreeHom_of_mem_bzGenSpan_pow q hx)

/-- The unit of $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ has degree zero. -/
theorem one_mem_bzExtAlgDeg (q : K) (n m : ℕ) : (1 : BZExtAlg K q n m) ∈ BZExtAlgDeg q n m 0 := by
  have h := bzTuple_mem_bzExtAlgDeg (K := K) q n m 0 ⟨fun _ ↦ ∅, by simp⟩
  rwa [bzTuple_empty] at h

/-- Multiplication in $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ adds
degrees. -/
theorem mul_mem_bzExtAlgDeg {q : K} (hq : q ≠ 0) {n m a b : ℕ} {x y : BZExtAlg K q n m}
    (hx : x ∈ BZExtAlgDeg q n m a) (hy : y ∈ BZExtAlgDeg q n m b) :
    x * y ∈ BZExtAlgDeg q n m (a + b) := by
  rw [bzExtAlgDeg_eq_bzGenSpan_pow hq] at hx hy ⊢
  rw [pow_add]
  exact Submodule.mul_mem_mul hx hy

/-- The graded pieces of $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ span it. -/
theorem iSup_bzExtAlgDeg {q : K} (hq : q ≠ 0) (n m : ℕ) :
    ⨆ d, BZExtAlgDeg (K := K) q n m d = ⊤ := by
  rw [eq_top_iff, ← span_bzTuple_eq_top q hq, Submodule.span_le]
  rintro _ ⟨S, rfl⟩
  exact Submodule.mem_iSup_of_mem _ (bzTuple_mem_bzExtAlgDeg q n m _ ⟨S, rfl⟩)

/-- The graded pieces of $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ are
independent: a sum of elements of distinct degrees vanishes only if each of them does. -/
theorem iSupIndep_bzExtAlgDeg {q : K} (hq : q ≠ 0) (n m : ℕ) :
    iSupIndep fun d ↦ BZExtAlgDeg (K := K) q n m d := by
  refine iSupIndep_of_dfinsupp_lsum_injective _ fun f g hfg ↦ ?_
  have key : ∀ (f : Π₀ d, BZExtAlgDeg (K := K) q n m d) (d : ℕ),
      (bzDegreeHom q n m (DFinsupp.lsum ℕ (fun d ↦ (BZExtAlgDeg q n m d).subtype) f)).coeff d =
        (f d).val := fun f d ↦ by
    induction f using DFinsupp.induction with
    | h0 => rw [map_zero, map_zero, Polynomial.coeff_zero, DFinsupp.zero_apply,
        ZeroMemClass.coe_zero]
    | ha i b f _ _ ih =>
      rw [map_add, map_add, Polynomial.coeff_add, ih, DFinsupp.lsum_single,
        Submodule.subtype_apply, (mem_bzExtAlgDeg_iff hq).mp b.property,
        DFinsupp.add_apply, Submodule.coe_add]
      by_cases h : i = d
      · subst h
        rw [Polynomial.coeff_monomial_same, DFinsupp.single_eq_same]
      · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm h), DFinsupp.single_eq_of_ne (Ne.symm h),
          ZeroMemClass.coe_zero]
  exact DFinsupp.ext fun d ↦ Subtype.ext
    ((key f d).symm.trans ((congrArg (fun x ↦ (bzDegreeHom q n m x).coeff d) hfg).trans (key g d)))

/-- For $q \ne 0$ the subspaces `BZExtAlgDeg q n m d` form a grading of the algebra
$\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ of §4.2 of `arXiv:1210.6437v4`. -/
@[instance_reducible]
def bzExtAlgGradedAlgebra {q : K} (hq : q ≠ 0) (n m : ℕ) :
    GradedAlgebra fun d ↦ BZExtAlgDeg (K := K) q n m d :=
  letI : SetLike.GradedMonoid fun d ↦ BZExtAlgDeg (K := K) q n m d :=
    { one_mem := one_mem_bzExtAlgDeg q n m
      mul_mem := fun _ _ _ _ hx hy ↦ mul_mem_bzExtAlgDeg hq hx hy }
  { toDecomposition := (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_bzExtAlgDeg hq n m) (iSup_bzExtAlgDeg hq n m)).chooseDecomposition }

end Papers.arxiv_1210_6437
