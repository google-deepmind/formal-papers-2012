module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyun Dai, Bican Xia, "Non-Termination Sets
   of Simple Linear Loops", arXiv:1206.0232, https://arxiv.org/abs/1206.0232. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1206_0232.Defs
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Preliminaries: Convexity and Positive-Eigenvalue Necessity (Proposition 1)

Formalization of Proposition 1 (`pro:Tiwari`, `main.tex:107-114`) of Liyun Dai and Bican Xia,
*Non-Termination Sets of Simple Linear Loops* (`arXiv:1206.0232`), citing Tiwari (2004).

## Main results

* `Papers.arxiv_1206_0232.convex_nonTerminationSet`: Proposition 1, Item 3 — `NT(P1)` is convex
  for every general simple linear loop `P1` (`main.tex:112`).
* `Papers.arxiv_1206_0232.convex_homogNT`, `Papers.arxiv_1206_0232.convex_weakHomogNT`:
  convexity of single-guard strict and weak homogeneous non-termination sets.
* `Papers.arxiv_1206_0232.prop1_item2_inhomogeneous_counterexample`: counterexample showing
  that Proposition 1, Item 2 (`main.tex:111`) does not hold literally for general inhomogeneous
  loops `P1` (`while (x > 0) { x := 1 }` has `A = 0` with no positive eigenvalues yet
  `NT = (0, ∞)`).
* `Papers.arxiv_1206_0232.homogNT_eq_empty_of_no_pos_eigenvalue` and
  `Papers.arxiv_1206_0232.nonTerminationSet_homogeneous_eq_empty_of_no_pos_eigenvalue`:
  repaired Proposition 1, Item 2 for homogeneous loops `P2` in every dimension `n : ℕ` (used by
  Algorithm 1, `main.tex:169`).
-/

public section

namespace Papers.arxiv_1206_0232

open Matrix Filter Topology

private lemma step_iterate_convex_combo {m n : ℕ} (L : SimpleLinearLoop m n)
    {a b : ℝ} (hab : a + b = 1) (x y : Fin n → ℝ) (k : ℕ) :
    L.step^[k] (a • x + b • y) = a • L.step^[k] x + b • L.step^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, SimpleLinearLoop.step_eq, SimpleLinearLoop.step_eq, SimpleLinearLoop.step_eq,
      mulVec_add, mulVec_smul, mulVec_smul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * (L.A *ᵥ L.step^[k] x) i + b * (L.A *ᵥ L.step^[k] y) i + L.c i
        = a * (L.A *ᵥ L.step^[k] x) i + b * (L.A *ᵥ L.step^[k] y) i + (a + b) * L.c i := by
          rw [hab, one_mul]
      _ = a * ((L.A *ᵥ L.step^[k] x) i + L.c i) + b * ((L.A *ᵥ L.step^[k] y) i + L.c i) := by
          ring

/-- Proposition 1, Item 3 (`pro:Tiwari`, `main.tex:112`): the non-termination set `NT(P1)` of
every simple linear loop `P1` is convex. -/
theorem convex_nonTerminationSet {m n : ℕ} (L : SimpleLinearLoop m n) :
    Convex ℝ L.nonTerminationSet := by
  intro x hx y hy a b ha hb hab
  rw [SimpleLinearLoop.mem_nonTerminationSet_iff]
  intro k
  rw [step_iterate_convex_combo L hab x y k, SimpleLinearLoop.guard_iff]
  intro i
  have hxk : L.b i < (L.B *ᵥ L.step^[k] x) i :=
    (SimpleLinearLoop.guard_iff L _).mp ((SimpleLinearLoop.mem_nonTerminationSet_iff L x).mp hx k) i
  have hyk : L.b i < (L.B *ᵥ L.step^[k] y) i :=
    (SimpleLinearLoop.guard_iff L _).mp ((SimpleLinearLoop.mem_nonTerminationSet_iff L y).mp hy k) i
  rw [mulVec_add, mulVec_smul, mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1]
    linarith
  · have h1 : a * L.b i < a * (L.B *ᵥ L.step^[k] x) i := mul_lt_mul_of_pos_left hxk ha_pos
    have h2 : b * L.b i ≤ b * (L.B *ᵥ L.step^[k] y) i := mul_le_mul_of_nonneg_left hyk.le hb
    calc L.b i = (a + b) * L.b i := by rw [hab, one_mul]
      _ = a * L.b i + b * L.b i := add_mul a b (L.b i)
      _ < a * (L.B *ᵥ L.step^[k] x) i + b * (L.B *ᵥ L.step^[k] y) i := add_lt_add_of_lt_of_le h1 h2

/-- Convexity of the single-guard strict homogeneous non-termination set `homogNT A B`. -/
theorem convex_homogNT {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ) :
    Convex ℝ (homogNT A B) := by
  rw [← nonTerminationSet_homogeneous_single]
  exact convex_nonTerminationSet _

/-- Convexity of the single-guard non-strict homogeneous non-termination set `weakHomogNT A B`. -/
theorem convex_weakHomogNT {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ) :
    Convex ℝ (weakHomogNT A B) := by
  intro x hx y hy a b ha hb _
  rw [mem_weakHomogNT_iff]
  intro k
  rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha ((mem_weakHomogNT_iff.mp hx) k))
    (mul_nonneg hb ((mem_weakHomogNT_iff.mp hy) k))

/-- Counterexample for Proposition 1, Item 2 (`pro:Tiwari`, `main.tex:111`) on inhomogeneous loops
`P1`: the loop `while (x > 0) { x := 0 * x + 1 }` has update matrix `A = 0` (no positive
eigenvalues), yet `x = 1` lies in `NT(P1)`. -/
theorem prop1_item2_inhomogeneous_counterexample :
    ∃ L : SimpleLinearLoop 1 1, ¬ HasPosRealEigenvalue L.A ∧ L.nonTerminationSet.Nonempty := by
  let L : SimpleLinearLoop 1 1 :=
    { A := 0
      B := 1
      b := 0
      c := fun _ ↦ 1 }
  refine ⟨L, ?_, ⟨fun _ ↦ 1, ?_⟩⟩
  · rw [hasPosRealEigenvalue_iff]
    rintro ⟨lam, hlam, v, hv_ne, hv_eq⟩
    simp only [L, zero_mulVec] at hv_eq
    have hv0 : v = 0 := (smul_eq_zero.mp hv_eq.symm).resolve_left hlam.ne'
    exact hv_ne hv0
  · rw [SimpleLinearLoop.mem_nonTerminationSet_iff]
    intro k
    have hiter : L.step^[k] (fun _ ↦ 1) = fun _ ↦ 1 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, SimpleLinearLoop.step_eq]
        simp [L]
    rw [hiter, SimpleLinearLoop.guard_iff]
    intro i
    simp [L]

/-! ### Exponential-polynomial decomposition and Tiwari's homogeneous theorem -/

private noncomputable def shiftOp : Module.End ℂ (ℕ → ℂ) where
  toFun u k := u (k + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma shiftOp_pow_apply (i : ℕ) (u : ℕ → ℂ) (k : ℕ) :
    (shiftOp ^ i) u k = u (k + i) := by
  induction i generalizing u k with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    change u (k + i + 1) = u (k + (i + 1))
    rw [Nat.add_assoc]

private lemma aeval_shiftOp_apply (p : Polynomial ℂ) (u : ℕ → ℂ) (k : ℕ) :
    Polynomial.aeval shiftOp p u k = ∑ i ∈ p.support, p.coeff i * u (k + i) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, LinearMap.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
    Pi.smul_apply, smul_eq_mul, shiftOp_pow_apply]

private lemma aeval_shiftOp_charpoly_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B x : Fin n → ℝ) :
    Polynomial.aeval shiftOp (A.map (algebraMap ℝ ℂ)).charpoly
      (fun k ↦ ((B ⬝ᵥ ((A ^ k) *ᵥ x) : ℝ) : ℂ)) = 0 := by
  let A_C : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  let B_C : Fin n → ℂ := fun i ↦ (B i : ℂ)
  let x_C : Fin n → ℂ := fun i ↦ (x i : ℂ)
  have hpow : ∀ k : ℕ, ((B ⬝ᵥ ((A ^ k) *ᵥ x) : ℝ) : ℂ) = B_C ⬝ᵥ ((A_C ^ k) *ᵥ x_C) := by
    intro k
    have hmap_pow : A_C ^ k = (A ^ k).map (algebraMap ℝ ℂ) := by
      simpa [A_C] using ((RingHom.mapMatrix (algebraMap ℝ ℂ)).map_pow A k).symm
    rw [hmap_pow]
    simp only [dotProduct, Matrix.mulVec, B_C, x_C, Complex.ofReal_sum, Complex.ofReal_mul,
      Matrix.map_apply, Complex.coe_algebraMap]
  funext k
  rw [aeval_shiftOp_apply, Pi.zero_apply]
  have hch : Polynomial.aeval A_C A_C.charpoly = 0 := Matrix.aeval_self_charpoly A_C
  have hzero : B_C ⬝ᵥ ((Polynomial.aeval A_C A_C.charpoly * A_C ^ k) *ᵥ x_C) = 0 := by
    rw [hch, zero_mul, zero_mulVec, dotProduct_zero]
  rw [← hzero, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  have hmv : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Fin n) (Fin n) ℂ),
      B_C ⬝ᵥ ((∑ i ∈ s, f i) *ᵥ x_C) = ∑ i ∈ s, B_C ⬝ᵥ ((f i) *ᵥ x_C) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, dotProduct_add, ih]
  rw [hmv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hpow (k + i), Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc,
    smul_mulVec, dotProduct_smul, smul_eq_mul, ← pow_add, add_comm i k]

private noncomputable def shiftPolyDiff (lam mu : ℂ) (q : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C lam * q.comp (Polynomial.X + 1) - Polynomial.C mu * q

private lemma shiftPolyDiff_add (lam mu : ℂ) (p q : Polynomial ℂ) :
    shiftPolyDiff lam mu (p + q) = shiftPolyDiff lam mu p + shiftPolyDiff lam mu q := by
  simp only [shiftPolyDiff, Polynomial.add_comp]
  ring

private lemma shiftPolyDiff_sub (lam mu : ℂ) (p q : Polynomial ℂ) :
    shiftPolyDiff lam mu (p - q) = shiftPolyDiff lam mu p - shiftPolyDiff lam mu q := by
  simp only [shiftPolyDiff, Polynomial.sub_comp]
  ring

private lemma shiftPolyDiff_C_mul (lam mu a : ℂ) (q : Polynomial ℂ) :
    shiftPolyDiff lam mu (Polynomial.C a * q) = Polynomial.C a * shiftPolyDiff lam mu q := by
  simp only [shiftPolyDiff, Polynomial.mul_comp, Polynomial.C_comp]
  ring

private lemma shiftPolyDiff_sum {ι : Type*} (lam mu : ℂ) (s : Finset ι) (f : ι → Polynomial ℂ) :
    shiftPolyDiff lam mu (∑ i ∈ s, f i) = ∑ i ∈ s, shiftPolyDiff lam mu (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shiftPolyDiff]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, shiftPolyDiff_add, ih]

private lemma exists_poly_shift_solve_ne {lam mu : ℂ} (hne : lam ≠ mu) :
    ∀ j : ℕ, ∃ q : Polynomial ℂ, shiftPolyDiff lam mu q = Polynomial.X ^ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hsub : lam - mu ≠ 0 := sub_ne_zero.mpr hne
    have hrem : ∀ r ∈ Finset.range j, ∃ q : Polynomial ℂ,
        shiftPolyDiff lam mu q = Polynomial.X ^ r :=
      fun r hr ↦ ih r (Finset.mem_range.mp hr)
    choose qr hqr using hrem
    let q₀ : Polynomial ℂ := Polynomial.C (lam - mu)⁻¹ * Polynomial.X ^ j
    let q : Polynomial ℂ :=
      q₀ - Polynomial.C (lam * (lam - mu)⁻¹) *
        ∑ r ∈ (Finset.range j).attach, Polynomial.C (j.choose r.1 : ℂ) * qr r.1 r.2
    have hq0 : shiftPolyDiff lam mu q₀ =
        Polynomial.C (lam * (lam - mu)⁻¹) * (Polynomial.X + 1) ^ j -
          Polynomial.C (mu * (lam - mu)⁻¹) * Polynomial.X ^ j := by
      simp only [q₀, shiftPolyDiff, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, map_mul]
      ring
    refine ⟨q, ?_⟩
    rw [shiftPolyDiff_sub, hq0, shiftPolyDiff_C_mul, shiftPolyDiff_sum]
    have hsum :
        ∑ r ∈ (Finset.range j).attach,
            shiftPolyDiff lam mu (Polynomial.C (j.choose r.1 : ℂ) * qr r.1 r.2) =
          (Polynomial.X + 1) ^ j - Polynomial.X ^ j := by
      have h1 :
          ∑ r ∈ (Finset.range j).attach,
              shiftPolyDiff lam mu (Polynomial.C (j.choose r.1 : ℂ) * qr r.1 r.2) =
            ∑ r ∈ Finset.range j, Polynomial.X ^ r * (j.choose r : Polynomial ℂ) := by
        rw [← Finset.sum_attach (Finset.range j)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [shiftPolyDiff_C_mul, hqr r.1 r.2]
        simp only [Polynomial.C_eq_natCast, mul_comm]
      rw [h1]
      have hbin := add_pow (Polynomial.X : Polynomial ℂ) 1 j
      rw [Finset.sum_range_succ] at hbin
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at hbin
      exact eq_sub_of_add_eq hbin.symm
    rw [hsum]
    have hcoeff : Polynomial.C (lam * (lam - mu)⁻¹) - Polynomial.C (mu * (lam - mu)⁻¹) = 1 := by
      rw [← map_sub, ← sub_mul, mul_inv_cancel₀ hsub, map_one]
    calc Polynomial.C (lam * (lam - mu)⁻¹) * (Polynomial.X + 1) ^ j -
          Polynomial.C (mu * (lam - mu)⁻¹) * Polynomial.X ^ j -
          Polynomial.C (lam * (lam - mu)⁻¹) * ((Polynomial.X + 1) ^ j - Polynomial.X ^ j)
        = (Polynomial.C (lam * (lam - mu)⁻¹) - Polynomial.C (mu * (lam - mu)⁻¹)) *
            Polynomial.X ^ j := by ring
      _ = Polynomial.X ^ j := by rw [hcoeff, one_mul]

private lemma exists_poly_shift_solve_eq {mu : ℂ} (hmu : mu ≠ 0) :
    ∀ j : ℕ, ∃ q : Polynomial ℂ, shiftPolyDiff mu mu q = Polynomial.X ^ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hdenom : mu * ((j + 1 : ℕ) : ℂ) ≠ 0 := mul_ne_zero hmu hj1
    have hrem : ∀ r ∈ Finset.range j, ∃ q : Polynomial ℂ,
        shiftPolyDiff mu mu q = Polynomial.X ^ r :=
      fun r hr ↦ ih r (Finset.mem_range.mp hr)
    choose qr hqr using hrem
    let q₀ : Polynomial ℂ := Polynomial.C (mu * ((j + 1 : ℕ) : ℂ))⁻¹ * Polynomial.X ^ (j + 1)
    let q : Polynomial ℂ :=
      q₀ - Polynomial.C (((j + 1 : ℕ) : ℂ)⁻¹) *
        ∑ r ∈ (Finset.range j).attach, Polynomial.C ((j + 1).choose r.1 : ℂ) * qr r.1 r.2
    have hq0 : shiftPolyDiff mu mu q₀ =
        Polynomial.C (((j + 1 : ℕ) : ℂ)⁻¹) * ((Polynomial.X + 1) ^ (j + 1) -
          Polynomial.X ^ (j + 1)) := by
      simp only [q₀, shiftPolyDiff, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp]
      have hcancel : mu * (mu * ((j + 1 : ℕ) : ℂ))⁻¹ = ((j + 1 : ℕ) : ℂ)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hmu, one_mul]
      calc Polynomial.C mu * (Polynomial.C (mu * ((j + 1 : ℕ) : ℂ))⁻¹ *
              (Polynomial.X + 1) ^ (j + 1)) -
            Polynomial.C mu * (Polynomial.C (mu * ((j + 1 : ℕ) : ℂ))⁻¹ *
              Polynomial.X ^ (j + 1))
          = Polynomial.C (mu * (mu * ((j + 1 : ℕ) : ℂ))⁻¹) *
              ((Polynomial.X + 1) ^ (j + 1) - Polynomial.X ^ (j + 1)) := by
            rw [map_mul]; ring
        _ = Polynomial.C (((j + 1 : ℕ) : ℂ)⁻¹) *
              ((Polynomial.X + 1) ^ (j + 1) - Polynomial.X ^ (j + 1)) := by
            rw [hcancel]
    refine ⟨q, ?_⟩
    rw [shiftPolyDiff_sub, hq0, shiftPolyDiff_C_mul, shiftPolyDiff_sum]
    have hsum :
        ∑ r ∈ (Finset.range j).attach,
            shiftPolyDiff mu mu (Polynomial.C ((j + 1).choose r.1 : ℂ) * qr r.1 r.2) =
          (Polynomial.X + 1) ^ (j + 1) - Polynomial.X ^ (j + 1) -
            Polynomial.C ((j + 1 : ℕ) : ℂ) * Polynomial.X ^ j := by
      have h1 :
          ∑ r ∈ (Finset.range j).attach,
              shiftPolyDiff mu mu (Polynomial.C ((j + 1).choose r.1 : ℂ) * qr r.1 r.2) =
            ∑ r ∈ Finset.range j, Polynomial.X ^ r * ((j + 1).choose r : Polynomial ℂ) := by
        rw [← Finset.sum_attach (Finset.range j)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [shiftPolyDiff_C_mul, hqr r.1 r.2]
        simp only [Polynomial.C_eq_natCast, mul_comm]
      rw [h1]
      have hbin := add_pow (Polynomial.X : Polynomial ℂ) 1 (j + 1)
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hbin
      simp only [one_pow, mul_one, Nat.choose_self, Nat.choose_succ_self_right,
        Nat.cast_one] at hbin
      have hC : ((j + 1 : ℕ) : Polynomial ℂ) = Polynomial.C ((j + 1 : ℕ) : ℂ) := by
        simp only [Polynomial.C_eq_natCast]
      rw [hC] at hbin
      linear_combination -hbin
    rw [hsum]
    have hinv : Polynomial.C (((j + 1 : ℕ) : ℂ)⁻¹) * Polynomial.C ((j + 1 : ℕ) : ℂ) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hj1, map_one]
    calc Polynomial.C (((j + 1 : ℕ) : ℂ)⁻¹) *
            ((Polynomial.X + 1) ^ (j + 1) - Polynomial.X ^ (j + 1)) -
          Polynomial.C (((j + 1 : ℕ) : ℂ)⁻¹) *
            ((Polynomial.X + 1) ^ (j + 1) - Polynomial.X ^ (j + 1) -
              Polynomial.C ((j + 1 : ℕ) : ℂ) * Polynomial.X ^ j)
        = (Polynomial.C (((j + 1 : ℕ) : ℂ)⁻¹) * Polynomial.C ((j + 1 : ℕ) : ℂ)) *
            Polynomial.X ^ j := by ring
      _ = Polynomial.X ^ j := by rw [hinv, one_mul]

private noncomputable def evalExpPoly (c : (ℂ × ℕ) →₀ ℂ) (k : ℕ) : ℂ :=
  c.sum fun p a ↦ a * (k : ℂ) ^ p.2 * p.1 ^ k

private lemma evalExpPoly_add (c₁ c₂ : (ℂ × ℕ) →₀ ℂ) (k : ℕ) :
    evalExpPoly (c₁ + c₂) k = evalExpPoly c₁ k + evalExpPoly c₂ k := by
  unfold evalExpPoly
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

private lemma evalExpPoly_single (lam : ℂ) (j : ℕ) (a : ℂ) (k : ℕ) :
    evalExpPoly (Finsupp.single (lam, j) a) k = a * (k : ℂ) ^ j * lam ^ k := by
  unfold evalExpPoly
  exact Finsupp.sum_single_index (by simp)

private lemma evalExpPoly_sum {ι : Type*} (s : Finset ι) (f : ι → (ℂ × ℕ) →₀ ℂ) (k : ℕ) :
    evalExpPoly (∑ i ∈ s, f i) k = ∑ i ∈ s, evalExpPoly (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalExpPoly]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalExpPoly_add, ih]

private lemma mem_support_finset_sum {α : Type*} {ι : Type*} {s : Finset ι}
    {f : ι → α →₀ ℂ} {p : α} (hp : p ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, p ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hp
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨i, hi, hpi⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma exp_poly_decomp_of_list_annihilates :
    ∀ (L : List ℂ) (w : ℕ → ℂ),
      Polynomial.aeval shiftOp (L.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod w = 0 →
      ∃ (K : ℕ) (c : (ℂ × ℕ) →₀ ℂ),
        (∀ p ∈ c.support, p.1 ∈ L ∧ p.1 ≠ 0) ∧
        ∀ k : ℕ, K ≤ k → w k = evalExpPoly c k := by
  intro L
  induction L with
  | nil =>
    intro w hw
    simp only [List.map_nil, List.prod_nil, map_one, one_apply_eq_self] at hw
    exact ⟨0, 0, fun _ hp ↦ by simp at hp, fun k _ ↦ by simp [hw, evalExpPoly]⟩
  | cons mu L' ih =>
    intro w hw
    rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp] at hw
    have hcomm :
        Polynomial.aeval shiftOp ((L'.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod)
          (Polynomial.aeval shiftOp (Polynomial.X - Polynomial.C mu) w) = 0 := by
      have hmul := map_mul (Polynomial.aeval shiftOp)
        (L'.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod (Polynomial.X - Polynomial.C mu)
      rw [mul_comm] at hmul
      rw [← mul_apply_eq_comp, ← hmul, map_mul, mul_apply_eq_comp]
      exact hw
    let v : ℕ → ℂ := Polynomial.aeval shiftOp (Polynomial.X - Polynomial.C mu) w
    have hv_eq : ∀ k : ℕ, v k = w (k + 1) - mu * w k := by
      intro k
      change Polynomial.aeval shiftOp (Polynomial.X - Polynomial.C mu) w k = _
      rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply,
        smul_eq_mul]
      rfl
    obtain ⟨K, c, hc_supp, hc_eq⟩ := ih v hcomm
    by_cases hmu : mu = 0
    · -- Case mu = 0: w (k + 1) = v k for all k.
      let shiftTerm (p : ℂ × ℕ) : (ℂ × ℕ) →₀ ℂ :=
        ∑ r ∈ Finset.range (p.2 + 1),
          Finsupp.single (p.1, r) (c p * p.1⁻¹ * (p.2.choose r : ℂ) * (-1 : ℂ) ^ (p.2 - r))
      let c' : (ℂ × ℕ) →₀ ℂ := ∑ p ∈ c.support, shiftTerm p
      refine ⟨K + 1, c', ?_, ?_⟩
      · intro q hq
        obtain ⟨p, hp_mem, hq_st⟩ := mem_support_finset_sum hq
        obtain ⟨r, _, hq_s⟩ := mem_support_finset_sum hq_st
        have hqp := Finset.mem_singleton.mp (Finsupp.support_single_subset hq_s)
        rw [hqp]
        exact ⟨List.mem_cons_of_mem mu (hc_supp p hp_mem).1, (hc_supp p hp_mem).2⟩
      · intro k hk
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
        have hkeq : K + 1 + t = (K + t) + 1 := by omega
        rw [hkeq]
        let m : ℕ := K + t
        have hmK : K ≤ m := Nat.le_add_right K t
        have hwm : w (m + 1) = v m := by
          have h := hv_eq m
          rw [hmu, zero_mul, sub_zero] at h
          exact h.symm
        change w (m + 1) = evalExpPoly c' (m + 1)
        rw [hwm, hc_eq m hmK, evalExpPoly_sum]
        change ∑ p ∈ c.support, c p * (m : ℂ) ^ p.2 * p.1 ^ m =
          ∑ p ∈ c.support, evalExpPoly (shiftTerm p) (m + 1)
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_ne : p.1 ≠ 0 := (hc_supp p hp).2
        rw [evalExpPoly_sum]
        have hbin := add_pow ((m + 1 : ℕ) : ℂ) (-1 : ℂ) p.2
        have hm_eq : ((m + 1 : ℕ) : ℂ) + (-1 : ℂ) = (m : ℂ) := by push_cast; ring
        rw [hm_eq] at hbin
        calc c p * (m : ℂ) ^ p.2 * p.1 ^ m
            = c p * (∑ r ∈ Finset.range (p.2 + 1),
                ((m + 1 : ℕ) : ℂ) ^ r * (-1 : ℂ) ^ (p.2 - r) * (p.2.choose r : ℂ)) *
                (p.1⁻¹ * p.1 ^ (m + 1)) := by
              rw [← hbin, pow_succ']
              field_simp [hp_ne]
          _ = ∑ r ∈ Finset.range (p.2 + 1),
                evalExpPoly (Finsupp.single (p.1, r)
                  (c p * p.1⁻¹ * (p.2.choose r : ℂ) * (-1 : ℂ) ^ (p.2 - r))) (m + 1) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [evalExpPoly_single]
              ring
    · -- Case mu ≠ 0: construct particular polynomial-exponential solution for each term of c.
      have hex_q : ∀ p : ℂ × ℕ,
          ∃ q : Polynomial ℂ, shiftPolyDiff p.1 mu q = Polynomial.X ^ p.2 := by
        intro p
        by_cases hpm : p.1 = mu
        · rw [hpm]
          exact exists_poly_shift_solve_eq hmu p.2
        · exact exists_poly_shift_solve_ne hpm p.2
      choose qp hqp using hex_q
      let polyToExp (p : ℂ × ℕ) : (ℂ × ℕ) →₀ ℂ :=
        ∑ r ∈ (qp p).support, Finsupp.single (p.1, r) (c p * (qp p).coeff r)
      let cp : (ℂ × ℕ) →₀ ℂ := ∑ p ∈ c.support, polyToExp p
      have hcp_eval : ∀ k : ℕ,
          evalExpPoly cp k = ∑ p ∈ c.support, c p * (qp p).eval (k : ℂ) * p.1 ^ k := by
        intro k
        rw [evalExpPoly_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [evalExpPoly_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [evalExpPoly_single]
        ring
      have hcp_step : ∀ k : ℕ, K ≤ k →
          evalExpPoly cp (k + 1) - mu * evalExpPoly cp k = v k := by
        intro k hk
        rw [hcp_eval (k + 1), hcp_eval k, hc_eq k hk]
        unfold evalExpPoly
        rw [Finsupp.sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hqpk := congrArg (Polynomial.eval (k : ℂ)) (hqp p)
        simp only [shiftPolyDiff, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_pow] at hqpk
        have hk1 : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
        rw [hk1, pow_succ]
        calc c p * (qp p).eval ((k : ℂ) + 1) * (p.1 ^ k * p.1) -
              mu * (c p * (qp p).eval (k : ℂ) * p.1 ^ k)
            = c p * (p.1 * (qp p).eval ((k : ℂ) + 1) - mu * (qp p).eval (k : ℂ)) * p.1 ^ k := by
              ring
          _ = c p * (k : ℂ) ^ p.2 * p.1 ^ k := by rw [hqpk]
      let a₀ : ℂ := (w K - evalExpPoly cp K) * (mu ^ K)⁻¹
      let c' : (ℂ × ℕ) →₀ ℂ := cp + Finsupp.single (mu, 0) a₀
      refine ⟨K, c', ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_union.mp (Finsupp.support_add hq) with hq_cp | hq_s
        · obtain ⟨p, hp_mem, hq_pt⟩ := mem_support_finset_sum hq_cp
          obtain ⟨r, _, hq_sin⟩ := mem_support_finset_sum hq_pt
          have hqp_eq := Finset.mem_singleton.mp (Finsupp.support_single_subset hq_sin)
          rw [hqp_eq]
          exact ⟨List.mem_cons_of_mem mu (hc_supp p hp_mem).1, (hc_supp p hp_mem).2⟩
        · have hqm := Finset.mem_singleton.mp (Finsupp.support_single_subset hq_s)
          rw [hqm]
          exact ⟨List.mem_cons_self, hmu⟩
      · intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        have hdiff : ∀ t : ℕ, w (K + t) - evalExpPoly cp (K + t) =
            mu ^ t * (w K - evalExpPoly cp K) := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            have hv1 := hv_eq (K + t)
            have hv2 := hcp_step (K + t) (Nat.le_add_right K t)
            have hstep : w (K + (t + 1)) - evalExpPoly cp (K + (t + 1)) =
                mu * (w (K + t) - evalExpPoly cp (K + t)) := by
              rw [← Nat.add_assoc]
              linear_combination -hv1 - hv2
            rw [hstep, iht, pow_succ']
            ring
        rw [evalExpPoly_add, evalExpPoly_single, pow_zero, mul_one]
        have hmul : a₀ * mu ^ (K + m) = mu ^ m * (w K - evalExpPoly cp K) := by
          simp only [a₀, pow_add]
          calc (w K - evalExpPoly cp K) * (mu ^ K)⁻¹ * (mu ^ K * mu ^ m)
              = (w K - evalExpPoly cp K) * ((mu ^ K)⁻¹ * mu ^ K) * mu ^ m := by ring
            _ = mu ^ m * (w K - evalExpPoly cp K) := by
              rw [inv_mul_cancel₀ (pow_ne_zero K hmu), mul_one, mul_comm]
        rw [hmul, ← hdiff m]
        ring

private lemma tendsto_cesaro_geom_zero {ω : ℂ} (hnorm : ‖ω‖ = 1) (hne : ω ≠ 1) (K₀ : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * ∑ k ∈ Finset.Ico K₀ (K₀ + N), ω ^ k) atTop (𝓝 0) := by
  have hsum_eq : ∀ N : ℕ, ∑ k ∈ Finset.Ico K₀ (K₀ + N), ω ^ k =
      ω ^ K₀ * ((ω ^ N - 1) / (ω - 1)) := by
    intro N
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simp_rw [pow_add]
    rw [← Finset.mul_sum, geom_sum_eq hne]
  have hbound : ∀ N : ℕ, ‖((N : ℂ)⁻¹) * ∑ k ∈ Finset.Ico K₀ (K₀ + N), ω ^ k‖ ≤
      (2 / ‖ω - 1‖) * (N : ℝ)⁻¹ := by
    intro N
    rw [hsum_eq N, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_pow, hnorm, one_pow,
      one_mul, norm_div]
    have hnum : ‖ω ^ N - 1‖ ≤ 2 := by
      calc ‖ω ^ N - 1‖ ≤ ‖ω ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hnorm, one_pow, norm_one]; norm_num
    have hden_pos : 0 < ‖ω - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hdiv_le : ‖ω ^ N - 1‖ / ‖ω - 1‖ ≤ 2 / ‖ω - 1‖ :=
      div_le_div_of_nonneg_right hnum hden_pos.le
    calc (N : ℝ)⁻¹ * (‖ω ^ N - 1‖ / ‖ω - 1‖)
        ≤ (N : ℝ)⁻¹ * (2 / ‖ω - 1‖) := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = (2 / ‖ω - 1‖) * (N : ℝ)⁻¹ := mul_comm _ _
  refine squeeze_zero_norm hbound ?_
  simpa [Function.comp_def] using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 / ‖ω - 1‖)

private lemma tendsto_finset_sum_zero_C {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℂ)
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    simpa using h1.add h2

private lemma exists_pos_real_in_support_of_pos_expPoly
    (c : (ℂ × ℕ) →₀ ℂ) (hc_ne : ∀ p ∈ c.support, p.1 ≠ 0)
    (K : ℕ) (u : ℕ → ℝ) (hu_pos : ∀ k : ℕ, 0 < u k)
    (heq : ∀ k : ℕ, K ≤ k → (u k : ℂ) = evalExpPoly c k) :
    ∃ p ∈ c.support, ∃ r : ℝ, 0 < r ∧ p.1 = (r : ℂ) := by
  classical
  have hsupp : c.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hK := heq K le_rfl
    simp only [evalExpPoly, Finsupp.sum, h, Finset.sum_empty] at hK
    have huK : u K = 0 := Complex.ofReal_eq_zero.mp hK
    exact (hu_pos K).ne' huK
  let R : ℝ := c.support.sup' hsupp fun p ↦ ‖p.1‖
  have hR_pos : 0 < R := by
    obtain ⟨p, hp⟩ := hsupp
    exact lt_of_lt_of_le (norm_pos_iff.mpr (hc_ne p hp))
      (Finset.le_sup' (fun p : ℂ × ℕ ↦ ‖p.1‖) hp)
  let S_R : Finset (ℂ × ℕ) := c.support.filter fun p ↦ ‖p.1‖ = R
  have hS_R : S_R.Nonempty := by
    obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image c.support (fun p ↦ ‖p.1‖) hsupp
    refine ⟨p, Finset.mem_filter.mpr ⟨hp_mem, ?_⟩⟩
    exact le_antisymm (Finset.le_sup' (fun p : ℂ × ℕ ↦ ‖p.1‖) hp_mem)
      (Finset.sup'_le hsupp _ hp_max)
  let d : ℕ := S_R.sup' hS_R fun p ↦ p.2
  let S_top : Finset (ℂ × ℕ) := S_R.filter fun p ↦ p.2 = d
  have hS_top : S_top.Nonempty := by
    obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image S_R (fun p ↦ p.2) hS_R
    refine ⟨p, Finset.mem_filter.mpr ⟨hp_mem, ?_⟩⟩
    exact le_antisymm (Finset.le_sup' (fun p : ℂ × ℕ ↦ p.2) hp_mem)
      (Finset.sup'_le hS_R _ hp_max)
  by_contra hno_pos
  push Not at hno_pos
  have hω_norm : ∀ p ∈ S_top, ‖p.1 / (R : ℂ)‖ = 1 := by
    intro p hp
    have hpR : ‖p.1‖ = R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    rw [norm_div, hpR, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, div_self hR_pos.ne']
  have hω_ne_one : ∀ p ∈ S_top, p.1 / (R : ℂ) ≠ 1 := by
    intro p hp h1
    have hp_supp : p ∈ c.support := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hp_eq : p.1 = (R : ℂ) := by
      have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      rwa [div_eq_one_iff_eq hR0] at h1
    exact hno_pos p hp_supp R hR_pos hp_eq
  let T : ℕ → ℂ := fun k ↦ ∑ p ∈ S_top, c p * (p.1 / (R : ℂ)) ^ k
  -- Step 1: u k / (R ^ k * k ^ d) - T k → 0 as k → ∞.
  have hdiff_lim :
      Tendsto (fun k : ℕ ↦ (u k : ℂ) / ((R : ℂ) ^ k * (k : ℂ) ^ d) - T k) atTop (𝓝 0) := by
    have htail_eq :
        ∀ᶠ k : ℕ in atTop,
          (u k : ℂ) / ((R : ℂ) ^ k * (k : ℂ) ^ d) - T k =
            ∑ p ∈ c.support \ S_top,
              c p * ((k : ℂ) ^ p.2 / (k : ℂ) ^ d) * (p.1 / (R : ℂ)) ^ k := by
      rw [eventually_atTop]
      refine ⟨max K 1, fun k hk ↦ ?_⟩
      have hkK : K ≤ k := le_trans (le_max_left K 1) hk
      have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hk
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      have hden : (R : ℂ) ^ k * (k : ℂ) ^ d ≠ 0 :=
        mul_ne_zero (pow_ne_zero k hR0) (pow_ne_zero d hk0)
      rw [heq k hkK]
      unfold evalExpPoly
      rw [Finsupp.sum]
      have hsub : S_top ⊆ c.support :=
        fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      rw [← Finset.sum_sdiff hsub, add_div]
      have htop_eq :
          (∑ p ∈ S_top, c p * (k : ℂ) ^ p.2 * p.1 ^ k) / ((R : ℂ) ^ k * (k : ℂ) ^ d) = T k := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpd : p.2 = d := (Finset.mem_filter.mp hp).2
        rw [hpd, mul_inv, div_pow]
        have hkd0 : (k : ℂ) ^ d ≠ 0 := pow_ne_zero d hk0
        calc c p * (k : ℂ) ^ d * p.1 ^ k * (((R : ℂ) ^ k)⁻¹ * ((k : ℂ) ^ d)⁻¹)
            = c p * (p.1 ^ k * ((R : ℂ) ^ k)⁻¹) * ((k : ℂ) ^ d * ((k : ℂ) ^ d)⁻¹) := by ring
          _ = c p * (p.1 ^ k / (R : ℂ) ^ k) := by
              rw [mul_inv_cancel₀ hkd0, mul_one, div_eq_mul_inv]
      rw [htop_eq, add_sub_cancel_right, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_inv, div_pow, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [tendsto_congr' htail_eq]
    refine tendsto_finset_sum_zero_C (c.support \ S_top) _ fun p hp ↦ ?_
    have hp_supp : p ∈ c.support := (Finset.mem_sdiff.mp hp).1
    have hp_not_top : p ∉ S_top := (Finset.mem_sdiff.mp hp).2
    have hnorm_le : ‖p.1‖ ≤ R := Finset.le_sup' (fun q : ℂ × ℕ ↦ ‖q.1‖) hp_supp
    rcases eq_or_lt_of_le hnorm_le with hnorm_eq | hnorm_lt
    · -- ‖p.1‖ = R, so p ∈ S_R and p.2 < d
      have hp_SR : p ∈ S_R := Finset.mem_filter.mpr ⟨hp_supp, hnorm_eq⟩
      have hp2_le : p.2 ≤ d := Finset.le_sup' (fun q : ℂ × ℕ ↦ q.2) hp_SR
      have hp2_lt : p.2 < d := lt_of_le_of_ne hp2_le fun heq2 ↦
        hp_not_top (Finset.mem_filter.mpr ⟨hp_SR, heq2⟩)
      have hnorm_tend : Tendsto (fun k : ℕ ↦
          ‖c p * ((k : ℂ) ^ p.2 / (k : ℂ) ^ d) * (p.1 / (R : ℂ)) ^ k‖) atTop (𝓝 0) := by
        have hbd : ∀ᶠ k : ℕ in atTop,
            ‖c p * ((k : ℂ) ^ p.2 / (k : ℂ) ^ d) * (p.1 / (R : ℂ)) ^ k‖ =
              ‖c p‖ * ((k : ℝ)⁻¹) ^ (d - p.2) := by
          rw [eventually_atTop]
          refine ⟨1, fun k hk ↦ ?_⟩
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hω1 : ‖p.1 / (R : ℂ)‖ = 1 := by
            rw [norm_div, hnorm_eq, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
              div_self hR_pos.ne']
          rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_pow, hω1, one_pow, mul_one,
            Complex.norm_natCast, inv_pow]
          have hd_split : (k : ℝ) ^ d = (k : ℝ) ^ p.2 * (k : ℝ) ^ (d - p.2) := by
            rw [← pow_add, Nat.add_sub_of_le hp2_le]
          rw [hd_split, div_mul_eq_div_div, div_self (pow_ne_zero _ hk0), one_div]
        rw [tendsto_congr' hbd]
        have hpos_sub : d - p.2 ≠ 0 := by omega
        have hpow_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ (d - p.2)) atTop (𝓝 0) := by
          have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          simpa [zero_pow hpos_sub] using hinv.pow (d - p.2)
        simpa using hpow_lim.const_mul ‖c p‖
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend
    · -- ‖p.1‖ < R, exponential decay beats k^p.2 / k^d
      have hρ_nonneg : 0 ≤ ‖p.1‖ / R := div_nonneg (norm_nonneg _) hR_pos.le
      have hρ_lt : ‖p.1‖ / R < 1 := (div_lt_one hR_pos).mpr hnorm_lt
      have hbd : ∀ᶠ k : ℕ in atTop,
          ‖c p * ((k : ℂ) ^ p.2 / (k : ℂ) ^ d) * (p.1 / (R : ℂ)) ^ k‖ ≤
            ‖c p‖ * ((k : ℝ) ^ p.2 * (‖p.1‖ / R) ^ k) := by
        rw [eventually_atTop]
        refine ⟨1, fun k hk ↦ ?_⟩
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hkd1 : (1 : ℝ) ≤ (k : ℝ) ^ d := one_le_pow₀ hk1
        rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_pow, norm_div,
          Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
        have hdiv_le : (k : ℝ) ^ p.2 / (k : ℝ) ^ d ≤ (k : ℝ) ^ p.2 :=
          div_le_self (by positivity) hkd1
        rw [← mul_assoc]
        calc ‖c p‖ * ((k : ℝ) ^ p.2 / (k : ℝ) ^ d) * (‖p.1‖ / R) ^ k
            ≤ ‖c p‖ * (k : ℝ) ^ p.2 * (‖p.1‖ / R) ^ k := by
              gcongr
          _ = ‖c p‖ * (k : ℝ) ^ p.2 * (‖p.1‖ / R) ^ k := rfl
      have hlim_rhs : Tendsto (fun k : ℕ ↦ ‖c p‖ * ((k : ℝ) ^ p.2 * (‖p.1‖ / R) ^ k))
          atTop (𝓝 0) := by
        simpa using (tendsto_pow_const_mul_const_pow_of_lt_one p.2 hρ_nonneg hρ_lt).const_mul ‖c p‖
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd hlim_rhs
  -- Step 2: Im(T k) → 0 and for every ε > 0 eventually Re(T k) ≥ -ε.
  have him_lim : Tendsto (fun k : ℕ ↦ (T k).im) atTop (𝓝 0) := by
    have heq_im : ∀ k : ℕ, (T k).im = -(((u k : ℂ) / ((R : ℂ) ^ k * (k : ℂ) ^ d) - T k).im) := by
      intro k
      have hreal : ((u k : ℂ) / ((R : ℂ) ^ k * (k : ℂ) ^ d)).im = 0 := by
        have hcast : (u k : ℂ) / ((R : ℂ) ^ k * (k : ℂ) ^ d) =
            ((u k / (R ^ k * (k : ℝ) ^ d) : ℝ) : ℂ) := by
          push_cast
          rfl
        rw [hcast, Complex.ofReal_im]
      simp [Complex.sub_im, hreal]
    simp_rw [heq_im]
    simpa using (Complex.continuous_im.continuousAt.tendsto.comp hdiff_lim).neg
  -- Step 3: Cesàro mean of Re(T k) → 0 and Cesàro mean of ‖T k‖² → E > 0.
  let E : ℝ := ∑ p ∈ S_top, ‖c p‖ ^ 2
  have hE_pos : 0 < E := by
    obtain ⟨p₀, hp₀⟩ := hS_top
    have hp₀_supp : p₀ ∈ c.support := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).1
    have hcp₀ : c p₀ ≠ 0 := Finsupp.mem_support_iff.mp hp₀_supp
    have hterm : 0 < ‖c p₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hcp₀)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun p _ ↦ sq_nonneg ‖c p‖) hp₀)
  let M : ℝ := (∑ p ∈ S_top, ‖c p‖) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ p ∈ S_top, ‖c p‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hT_le_M : ∀ k : ℕ, ‖T k‖ ≤ M := by
    intro k
    calc ‖T k‖ ≤ ∑ p ∈ S_top, ‖c p * (p.1 / (R : ℂ)) ^ k‖ := norm_sum_le _ _
      _ = ∑ p ∈ S_top, ‖c p‖ := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [norm_mul, norm_pow, hω_norm p hp, one_pow, mul_one]
      _ ≤ M := by linarith
  let ε : ℝ := E / (4 * M)
  have hε_pos : 0 < ε := div_pos hE_pos (by positivity)
  have hre_ev : ∀ᶠ k : ℕ in atTop, -ε ≤ (T k).re := by
    have h1 : Tendsto (fun k : ℕ ↦ ((u k : ℂ) / ((R : ℂ) ^ k * (k : ℂ) ^ d) - T k).re)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hdiff_lim
    have h2 := h1.eventually (gt_mem_nhds hε_pos)
    filter_upwards [h2, eventually_ge_atTop 1] with k hk hk1
    have hreal_nonneg : 0 ≤ ((u k : ℂ) / ((R : ℂ) ^ k * (k : ℂ) ^ d)).re := by
      have hcast : (u k : ℂ) / ((R : ℂ) ^ k * (k : ℂ) ^ d) =
          ((u k / (R ^ k * (k : ℝ) ^ d) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.ofReal_re]
      have hu_k : 0 < u k := hu_pos k
      positivity
    simp only [Complex.sub_re] at hk
    linarith
  have him_sq_ev : ∀ᶠ k : ℕ in atTop, (T k).im ^ 2 ≤ E / 4 := by
    have hsq : Tendsto (fun k : ℕ ↦ (T k).im ^ 2) atTop (𝓝 0) := by
      simpa using him_lim.pow 2
    filter_upwards [hsq.eventually (gt_mem_nhds (show 0 < E / 4 by linarith))] with k hk
    exact hk.le
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hre_ev.and him_sq_ev)
  -- Pointwise inequality for k ≥ K₀: ‖T k‖² ≤ M * (T k).re + 3 * E / 4.
  have hpointwise : ∀ k : ℕ, K₀ ≤ k → ‖T k‖ ^ 2 ≤ M * (T k).re + 3 * E / 4 := by
    intro k hk
    obtain ⟨hre, him2⟩ := hK₀ k hk
    have hnorm_sq : ‖T k‖ ^ 2 = (T k).re ^ 2 + (T k).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have habs_le_M : |(T k).re| ≤ M := (Complex.abs_re_le_norm (T k)).trans (hT_le_M k)
    have habs_le_shift : |(T k).re| ≤ (T k).re + 2 * ε := by
      rw [abs_le]
      constructor <;> linarith
    have hre_sq : (T k).re ^ 2 ≤ M * (T k).re + E / 2 := by
      calc (T k).re ^ 2 = |(T k).re| * |(T k).re| := by rw [← sq, sq_abs]
        _ ≤ M * ((T k).re + 2 * ε) :=
          mul_le_mul habs_le_M habs_le_shift (abs_nonneg _) hM_pos.le
        _ = M * (T k).re + 2 * M * (E / (4 * M)) := by ring
        _ = M * (T k).re + E / 2 := by
          have hM0 : M ≠ 0 := hM_pos.ne'
          field_simp
          ring
    linarith
  -- Cesàro mean of (T k).re tends to 0.
  have hcesaro_re :
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico K₀ (K₀ + N), (T k).re) atTop (𝓝 0) := by
    have hC :
        Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * ∑ k ∈ Finset.Ico K₀ (K₀ + N), T k) atTop (𝓝 0) := by
      have hrew : ∀ N : ℕ,
          ((N : ℂ)⁻¹) * ∑ k ∈ Finset.Ico K₀ (K₀ + N), T k =
            ∑ p ∈ S_top, c p * (((N : ℂ)⁻¹) *
              ∑ k ∈ Finset.Ico K₀ (K₀ + N), (p.1 / (R : ℂ)) ^ k) := by
        intro N
        simp only [T]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.mul_sum]
        ring
      simp_rw [hrew]
      refine tendsto_finset_sum_zero_C S_top _ fun p hp ↦ ?_
      simpa using (tendsto_cesaro_geom_zero (hω_norm p hp) (hω_ne_one p hp) K₀).const_mul (c p)
    have hreC := Complex.continuous_re.continuousAt.tendsto.comp hC
    simp only [Function.comp_def, Complex.zero_re] at hreC
    have hrew_re : ∀ N : ℕ,
        (((N : ℂ)⁻¹) * ∑ k ∈ Finset.Ico K₀ (K₀ + N), T k).re =
          (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico K₀ (K₀ + N), (T k).re := by
      intro N
      have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
    simpa [hrew_re] using hreC
  -- Cesàro mean of ‖T k‖² tends to E.
  have hcesaro_sq :
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico K₀ (K₀ + N), ‖T k‖ ^ 2) atTop (𝓝 E) := by
    have hsq_eq : ∀ k : ℕ, ‖T k‖ ^ 2 =
        E + ∑ p ∈ S_top, ∑ q ∈ S_top.erase p,
          (c p * starRingEnd ℂ (c q) *
            ((p.1 / (R : ℂ)) * starRingEnd ℂ (q.1 / (R : ℂ))) ^ k).re := by
      intro k
      have h1 : ((‖T k‖ ^ 2 : ℝ) : ℂ) = T k * starRingEnd ℂ (T k) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      have h2 : ‖T k‖ ^ 2 = (T k * starRingEnd ℂ (T k)).re := by
        rw [← h1, Complex.ofReal_re]
      rw [h2]
      simp only [T, map_sum, map_mul, map_pow, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_comm]
      have hsplit :
          ∑ p ∈ S_top, ∑ q ∈ S_top,
              (c p * (p.1 / (R : ℂ)) ^ k *
                (starRingEnd ℂ (c q) * starRingEnd ℂ (q.1 / (R : ℂ)) ^ k)).re =
            ∑ p ∈ S_top,
              (‖c p‖ ^ 2 + ∑ q ∈ S_top.erase p,
                (c p * starRingEnd ℂ (c q) *
                  ((p.1 / (R : ℂ)) * starRingEnd ℂ (q.1 / (R : ℂ))) ^ k).re) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [← Finset.add_sum_erase _ _ hp]
        congr 1
        · have hdiag : c p * (p.1 / (R : ℂ)) ^ k *
              (starRingEnd ℂ (c p) * starRingEnd ℂ (p.1 / (R : ℂ)) ^ k) =
              ((‖c p‖ ^ 2 : ℝ) : ℂ) := by
            have hωp : (p.1 / (R : ℂ)) * starRingEnd ℂ (p.1 / (R : ℂ)) = 1 := by
              rw [Complex.mul_conj', hω_norm p hp, Complex.ofReal_one, one_pow]
            calc c p * (p.1 / (R : ℂ)) ^ k *
                  (starRingEnd ℂ (c p) * starRingEnd ℂ (p.1 / (R : ℂ)) ^ k)
                = (c p * starRingEnd ℂ (c p)) *
                    ((p.1 / (R : ℂ)) * starRingEnd ℂ (p.1 / (R : ℂ))) ^ k := by
                  rw [mul_pow]; ring
              _ = ((‖c p‖ ^ 2 : ℝ) : ℂ) := by
                  rw [hωp, one_pow, mul_one, Complex.mul_conj', Complex.ofReal_pow]
          rw [hdiag, Complex.ofReal_re]
        · refine Finset.sum_congr rfl fun q _ ↦ ?_
          congr 1
          rw [mul_pow]
          ring
      rw [hsplit, Finset.sum_add_distrib]
    have hoff_lim :
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico K₀ (K₀ + N),
          ∑ p ∈ S_top, ∑ q ∈ S_top.erase p,
            (c p * starRingEnd ℂ (c q) *
              ((p.1 / (R : ℂ)) * starRingEnd ℂ (q.1 / (R : ℂ))) ^ k).re) atTop (𝓝 0) := by
      have hC :
          Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * ∑ k ∈ Finset.Ico K₀ (K₀ + N),
            ∑ p ∈ S_top, ∑ q ∈ S_top.erase p,
              c p * starRingEnd ℂ (c q) *
                ((p.1 / (R : ℂ)) * starRingEnd ℂ (q.1 / (R : ℂ))) ^ k) atTop (𝓝 0) := by
        have hrew : ∀ N : ℕ,
            ((N : ℂ)⁻¹) * ∑ k ∈ Finset.Ico K₀ (K₀ + N),
              ∑ p ∈ S_top, ∑ q ∈ S_top.erase p,
                c p * starRingEnd ℂ (c q) *
                  ((p.1 / (R : ℂ)) * starRingEnd ℂ (q.1 / (R : ℂ))) ^ k =
              ∑ p ∈ S_top, ∑ q ∈ S_top.erase p,
                (c p * starRingEnd ℂ (c q)) * (((N : ℂ)⁻¹) *
                  ∑ k ∈ Finset.Ico K₀ (K₀ + N),
                    ((p.1 / (R : ℂ)) * starRingEnd ℂ (q.1 / (R : ℂ))) ^ k) := by
          intro N
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← Finset.mul_sum]
          ring
        simp_rw [hrew]
        refine tendsto_finset_sum_zero_C S_top _ fun p hp ↦
          tendsto_finset_sum_zero_C (S_top.erase p) _ fun q hq ↦ ?_
        have hqp_ne : q ≠ p := (Finset.mem_erase.mp hq).1
        have hq_top : q ∈ S_top := (Finset.mem_erase.mp hq).2
        have hprod_norm : ‖(p.1 / (R : ℂ)) * starRingEnd ℂ (q.1 / (R : ℂ))‖ = 1 := by
          rw [norm_mul, Complex.norm_conj, hω_norm p hp, hω_norm q hq_top, mul_one]
        have hprod_ne : (p.1 / (R : ℂ)) * starRingEnd ℂ (q.1 / (R : ℂ)) ≠ 1 := by
          intro h1
          have hmul_q := congrArg (· * (q.1 / (R : ℂ))) h1
          have hqq : starRingEnd ℂ (q.1 / (R : ℂ)) * (q.1 / (R : ℂ)) = 1 := by
            rw [mul_comm, Complex.mul_conj', hω_norm q hq_top, Complex.ofReal_one, one_pow]
          rw [mul_assoc, hqq, mul_one, one_mul] at hmul_q
          have hp1q1 : p.1 = q.1 := by
            have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
            exact (div_left_inj₀ hR0).mp hmul_q
          have hp2q2 : p.2 = q.2 := by
            rw [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq_top).2]
          exact hqp_ne (Prod.ext hp1q1.symm hp2q2.symm)
        simpa using (tendsto_cesaro_geom_zero hprod_norm hprod_ne K₀).const_mul
          (c p * starRingEnd ℂ (c q))
      have hreC := Complex.continuous_re.continuousAt.tendsto.comp hC
      simp only [Function.comp_def, Complex.zero_re] at hreC
      have hrew_re : ∀ N : ℕ,
          (((N : ℂ)⁻¹) * ∑ k ∈ Finset.Ico K₀ (K₀ + N),
            ∑ p ∈ S_top, ∑ q ∈ S_top.erase p,
              c p * starRingEnd ℂ (c q) *
                ((p.1 / (R : ℂ)) * starRingEnd ℂ (q.1 / (R : ℂ))) ^ k).re =
            (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico K₀ (K₀ + N),
              ∑ p ∈ S_top, ∑ q ∈ S_top.erase p,
                (c p * starRingEnd ℂ (c q) *
                  ((p.1 / (R : ℂ)) * starRingEnd ℂ (q.1 / (R : ℂ))) ^ k).re := by
        intro N
        have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Complex.re_sum]
      simpa [hrew_re] using hreC
    have hcongr : ∀ᶠ N : ℕ in atTop,
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico K₀ (K₀ + N), ‖T k‖ ^ 2 =
          E + (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico K₀ (K₀ + N),
            ∑ p ∈ S_top, ∑ q ∈ S_top.erase p,
              (c p * starRingEnd ℂ (c q) *
                ((p.1 / (R : ℂ)) * starRingEnd ℂ (q.1 / (R : ℂ))) ^ k).re := by
      rw [eventually_atTop]
      refine ⟨1, fun N hN ↦ ?_⟩
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp_rw [hsq_eq]
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
        nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
    rw [tendsto_congr' hcongr]
    simpa using hoff_lim.const_add E
  -- Step 4: Compare the Cesàro limits to deduce E ≤ 3 * E / 4, contradicting E > 0.
  have hle_ev : ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico K₀ (K₀ + N), ‖T k‖ ^ 2 ≤
        M * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico K₀ (K₀ + N), (T k).re) + 3 * E / 4 := by
    rw [eventually_atTop]
    refine ⟨1, fun N hN ↦ ?_⟩
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_le :
        ∑ k ∈ Finset.Ico K₀ (K₀ + N), ‖T k‖ ^ 2 ≤
          ∑ k ∈ Finset.Ico K₀ (K₀ + N), (M * (T k).re + 3 * E / 4) :=
      Finset.sum_le_sum fun k hk ↦ hpointwise k (Finset.mem_Ico.mp hk).1
    have hmul_le := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ (N : ℝ)⁻¹ by positivity)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, nsmul_eq_mul, mul_add] at hmul_le
    have h1 : (N : ℝ)⁻¹ * (M * ∑ k ∈ Finset.Ico K₀ (K₀ + N), (T k).re) =
        M * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico K₀ (K₀ + N), (T k).re) := by ring
    have h2 : (N : ℝ)⁻¹ * ((N : ℝ) * (3 * E / 4)) = 3 * E / 4 := by
      rw [← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
    linarith
  have hrhs_lim :
      Tendsto (fun N : ℕ ↦ M * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico K₀ (K₀ + N), (T k).re) + 3 * E / 4)
        atTop (𝓝 (3 * E / 4)) := by
    simpa using (hcesaro_re.const_mul M).add tendsto_const_nhds
  have hE_le : E ≤ 3 * E / 4 := le_of_tendsto_of_tendsto hcesaro_sq hrhs_lim hle_ev
  linarith

private lemma hasEigenvalue_of_isRoot_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (hr : A.charpoly.IsRoot r) : Module.End.HasEigenvalue (Matrix.toLin' A) r := by
  rw [hasEigenvalue_toLin'_iff]
  have hdet : (r • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det = 0 := by
    have hmap : (Polynomial.evalRingHom r).mapMatrix A.charmatrix =
        r • (1 : Matrix (Fin n) (Fin n) ℝ) - A := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix,
        Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      split_ifs <;> simp
    have h1 := RingHom.map_det (Polynomial.evalRingHom r) A.charmatrix
    rw [hmap] at h1
    simpa [Matrix.charpoly, Polynomial.IsRoot] using h1.symm.trans hr
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv_ne, ?_⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv_eq
  exact hv_eq.symm

/-- Repaired Proposition 1, Item 2 (`pro:Tiwari`, `main.tex:111`, used in Algorithm 1 at
`main.tex:169`): for any homogeneous single-guard linear loop `while (B x > 0) { x := A x }` in
any dimension `n : ℕ`, if `A` has no positive real eigenvalue, then `homogNT A B = ∅`. -/
theorem homogNT_eq_empty_of_no_pos_eigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin n → ℝ) (hno : ¬ HasPosRealEigenvalue A) : homogNT A B = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let A_C : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  have hmonic : A_C.charpoly.Monic := Matrix.charpoly_monic A_C
  have hsplits : A_C.charpoly.Splits := IsAlgClosed.splits A_C.charpoly
  have hprod : A_C.charpoly = (A_C.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
      hsplits.natDegree_eq_card_roots.symm).symm
  obtain ⟨L, hL⟩ := Quotient.exists_rep A_C.charpoly.roots
  have hL_prod : A_C.charpoly = (L.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
    rw [hprod, ← hL]
    rfl
  have hann := aeval_shiftOp_charpoly_eq_zero A B x
  rw [hL_prod] at hann
  obtain ⟨K, c, hc_supp, hc_eq⟩ := exp_poly_decomp_of_list_annihilates L _ hann
  obtain ⟨p, hp_mem, r, hr_pos, hp_eq⟩ :=
    exists_pos_real_in_support_of_pos_expPoly c (fun q hq ↦ (hc_supp q hq).2) K
      (fun k ↦ B ⬝ᵥ ((A ^ k) *ᵥ x)) (fun k ↦ (mem_homogNT_iff.mp hx) k) hc_eq
  have hp_in_L : p.1 ∈ L := (hc_supp p hp_mem).1
  have hr_root_C : (r : ℂ) ∈ A_C.charpoly.roots := by
    rw [← hp_eq, ← hL]
    exact hp_in_L
  have hroot_C : A_C.charpoly.IsRoot (r : ℂ) := (Polynomial.mem_roots hmonic.ne_zero).mp hr_root_C
  have hroot_R : A.charpoly.IsRoot r := by
    rw [Polynomial.IsRoot] at hroot_C ⊢
    have hmap : A_C.charpoly = A.charpoly.map (algebraMap ℝ ℂ) := Matrix.charpoly_map A _
    rw [hmap, Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_at_apply] at hroot_C
    exact Complex.ofReal_eq_zero.mp hroot_C
  have heig : HasPosRealEigenvalue A := by
    rw [hasPosRealEigenvalue_iff]
    exact ⟨r, hr_pos,
      (hasEigenvalue_toLin'_iff A r).mp (hasEigenvalue_of_isRoot_charpoly A r hroot_R)⟩
  exact hno heig

/-- Repaired Proposition 1, Item 2 for multi-guard homogeneous loops `P2` with at least one guard
inequality (`m ≥ 1`). -/
theorem nonTerminationSet_homogeneous_eq_empty_of_no_pos_eigenvalue {m n : ℕ} [Nonempty (Fin m)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (hno : ¬ HasPosRealEigenvalue A) :
    (SimpleLinearLoop.homogeneous A B).nonTerminationSet = ∅ := by
  rw [nonTerminationSet_homogeneous_eq_iInter]
  obtain ⟨i₀⟩ := ‹Nonempty (Fin m)›
  refine Set.eq_empty_of_subset_empty ?_
  calc ⋂ i : Fin m, homogNT A (fun j ↦ B i j)
      ⊆ homogNT A (fun j ↦ B i₀ j) := Set.iInter_subset _ i₀
    _ = ∅ := homogNT_eq_empty_of_no_pos_eigenvalue A _ hno

end Papers.arxiv_1206_0232
