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
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import CslibFrontier.Logics.RealArithmetic.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Non-Semialgebraicity of Non-Termination Sets in Three Variables

Formalization of Section 4 (`main.tex:472-607`) of Liyun Dai and Bican Xia,
*Non-Termination Sets of Simple Linear Loops* (`arXiv:1206.0232v1`).

## Main definitions

* `Papers.arxiv_1206_0232.p3A`, `Papers.arxiv_1206_0232.p3B`,
  `Papers.arxiv_1206_0232.p3NT`: the three-variable linear loop `P3` (`main.tex:489-514`).
* `Papers.arxiv_1206_0232.p3Cone`: the invariant open cone `τ` (Lemma 11, `main.tex:520-521`).
* `Papers.arxiv_1206_0232.p3Seq`: the boundary sequence `(1/2^n, -1/3^n, 1/5^n)` (Lemma 14,
  `main.tex:552`).

## Main results

* `Papers.arxiv_1206_0232.lemma31_cone_subset_p3NT`: Lemma 11 (`main.tex:519-527`).
* `Papers.arxiv_1206_0232.lemma32_frontier_subset_p3NT`: Lemma 12 (`main.tex:529-534`).
* `Papers.arxiv_1206_0232.lemma33_mem_frontier_of_mulVec_mem_frontier`: Lemma 13
  (`main.tex:537-548`).
* `Papers.arxiv_1206_0232.lemma34_seq_subset_frontier`: Lemma 14 (`main.tex:550-566`).
* `Papers.arxiv_1206_0232.lemma35_mvPolynomial_eventually_ne_zero`: Lemma 15
  (`main.tex:569-589`).
* `Papers.arxiv_1206_0232.prop3_p3NT_not_isSemialgebraic`: Proposition 3 (`main.tex:487-514`).
* `Papers.arxiv_1206_0232.p3StrictNT_not_isSemialgebraic`: non-semialgebraicity of the strict
  guard variant of `P3`.
* `Papers.arxiv_1206_0232.theorem1_weak_not_semialgebraic` and
  `Papers.arxiv_1206_0232.theorem1_strict_not_semialgebraic`: Theorem 2
  (`main.tex:474-475`).
* `Papers.arxiv_1206_0232.formula_solutionSet_isSemialgebraic` and
  `Papers.arxiv_1206_0232.p3NT_ne_formula_solutionSet`: Remark 1 (`main.tex:477-479`) linking
  `Cslib.Logic.RealArithmetic.Formula` to `TauCeti.IsSemialgebraic`.
-/

public section

namespace Papers.arxiv_1206_0232

open Matrix Filter Topology

/-- The diagonal update matrix `diag(2, 3, 5)` of the three-variable loop `P3`
(`main.tex:497-503`). -/
def p3A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![2, 3, 5]

/-- The guard functional `(1, 2, 1)` of `P3` (`main.tex:489`). -/
def p3B : Fin 3 → ℝ :=
  ![1, 2, 1]

/-- The non-termination set `NT(P3)` of `while (x₁ + 2 x₂ + x₃ ≥ 0) { x := diag(2, 3, 5) x }`
(`main.tex:489-514`). -/
def p3NT : Set (Fin 3 → ℝ) :=
  weakHomogNT p3A p3B

/-- The invariant cone `τ = { (x₁, x₂, x₃) | 9 (x₁² + x₂²) - x₃² < 0 ∧ x₃ > 0 }`
(Lemma 11, `main.tex:520-521`). -/
def p3Cone : Set (Fin 3 → ℝ) :=
  {x | 9 * (x 0 ^ 2 + x 1 ^ 2) - x 2 ^ 2 < 0 ∧ 0 < x 2}

/-- The sequence `p_n = (1 / 2^n, -1 / 3^n, 1 / 5^n)` on `∂NT(P3)` (Lemma 14, `main.tex:552`). -/
noncomputable def p3Seq (n : ℕ) : Fin 3 → ℝ :=
  ![(1 : ℝ) / 2 ^ n, -((1 : ℝ) / 3 ^ n), (1 : ℝ) / 5 ^ n]

private lemma p3A_mulVec (x : Fin 3 → ℝ) :
    p3A *ᵥ x = ![2 * x 0, 3 * x 1, 5 * x 2] := by
  ext i
  fin_cases i <;> simp [p3A, Matrix.mulVec_diagonal]

private lemma p3A_pow (k : ℕ) :
    p3A ^ k = Matrix.diagonal ![(2 : ℝ) ^ k, (3 : ℝ) ^ k, (5 : ℝ) ^ k] := by
  rw [p3A, Matrix.diagonal_pow]
  congr 1
  ext i
  fin_cases i <;> simp

private lemma p3B_dotProduct (x : Fin 3 → ℝ) :
    p3B ⬝ᵥ x = x 0 + 2 * x 1 + x 2 := by
  simp only [p3B, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma p3B_dotProduct_pow_mulVec (k : ℕ) (x : Fin 3 → ℝ) :
    p3B ⬝ᵥ ((p3A ^ k) *ᵥ x) = 2 ^ k * x 0 + 2 * 3 ^ k * x 1 + 5 ^ k * x 2 := by
  rw [p3A_pow, p3B_dotProduct]
  simp only [Matrix.mulVec_diagonal, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Lemma 11 (`main.tex:519-527`): the open cone
`τ = {9(x₁² + x₂²) - x₃² < 0, x₃ > 0}` is contained in `NT(P3)`. -/
theorem lemma31_cone_subset_p3NT : p3Cone ⊆ p3NT := by
  have h_inv : ∀ x ∈ p3Cone, p3A *ᵥ x ∈ p3Cone := by
    rintro x ⟨hquad, hx2⟩
    refine ⟨?_, ?_⟩
    · rw [p3A_mulVec]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    · rw [p3A_mulVec]
      simp only [Fin.isValue, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linarith
  have h_guard : ∀ x ∈ p3Cone, 0 ≤ p3B ⬝ᵥ x := by
    rintro x ⟨hquad, hx2⟩
    rw [p3B_dotProduct]
    have h1 : 3 * |x 0| < x 2 := by
      have hsq : (3 * |x 0|) ^ 2 < x 2 ^ 2 := by
        rw [mul_pow, sq_abs]
        nlinarith [sq_nonneg (x 1)]
      nlinarith [abs_nonneg (x 0)]
    have h2 : 3 * |x 1| < x 2 := by
      have hsq : (3 * |x 1|) ^ 2 < x 2 ^ 2 := by
        rw [mul_pow, sq_abs]
        nlinarith [sq_nonneg (x 0)]
      nlinarith [abs_nonneg (x 1)]
    linarith [neg_abs_le (x 0), neg_abs_le (x 1)]
  intro x hx
  rw [p3NT, mem_weakHomogNT_iff]
  intro k
  have hpow : (p3A ^ k) *ᵥ x ∈ p3Cone := by
    induction k generalizing x with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ, ← mulVec_mulVec]
      exact ih (h_inv x hx)
  exact h_guard _ hpow

/-- `NT(P3)` is a closed subset of `ℝ³` (`main.tex:532`). -/
theorem isClosed_p3NT : IsClosed p3NT := by
  have heq : p3NT = ⋂ k : ℕ, {x : Fin 3 → ℝ | 0 ≤ p3B ⬝ᵥ ((p3A ^ k) *ᵥ x)} := by
    ext x
    simp [p3NT, mem_weakHomogNT_iff]
  rw [heq]
  refine isClosed_iInter fun k ↦ ?_
  have hcont : Continuous (fun x : Fin 3 → ℝ ↦ p3B ⬝ᵥ ((p3A ^ k) *ᵥ x)) := by
    simp_rw [p3B_dotProduct_pow_mulVec]
    fun_prop
  exact isClosed_le continuous_const hcont

/-- Lemma 12 (`main.tex:529-534`): `∂NT(P3) ⊆ NT(P3)`. -/
theorem lemma32_frontier_subset_p3NT : frontier p3NT ⊆ p3NT := by
  intro x hx
  rw [← isClosed_p3NT.closure_eq]
  exact hx.1

/-- Lemma 13 (`main.tex:537-548`): if `x ∈ NT(P3)` and `A x ∈ ∂NT(P3)`, then
`x ∈ ∂NT(P3)`. -/
theorem lemma33_mem_frontier_of_mulVec_mem_frontier {x : Fin 3 → ℝ} (hx : x ∈ p3NT)
    (hAx : p3A *ᵥ x ∈ frontier p3NT) : x ∈ frontier p3NT := by
  refine ⟨subset_closure hx, fun hx_int ↦ hAx.2 ?_⟩
  let f : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) :=
    { toFun := fun y ↦ p3A *ᵥ y
      invFun := fun y ↦ ![y 0 / 2, y 1 / 3, y 2 / 5]
      left_inv := fun y ↦ by
        ext i
        dsimp only
        rw [p3A_mulVec]
        fin_cases i <;> simp
      right_inv := fun y ↦ by
        ext i
        dsimp only
        rw [p3A_mulVec]
        fin_cases i <;> simp <;> ring
      continuous_toFun := by
        have : (fun y : Fin 3 → ℝ ↦ p3A *ᵥ y) =
            fun y i ↦ match i with | 0 => 2 * y 0 | 1 => 3 * y 1 | 2 => 5 * y 2 := by
          funext y i
          rw [p3A_mulVec]
          fin_cases i <;> rfl
        rw [this]
        refine continuous_pi fun i ↦ ?_
        fin_cases i <;> dsimp <;> fun_prop
      continuous_invFun := by
        refine continuous_pi fun i ↦ ?_
        fin_cases i <;> dsimp <;> fun_prop }
  have hsub : f '' interior p3NT ⊆ p3NT := by
    rintro _ ⟨y, hy, rfl⟩
    exact mulVec_mem_weakHomogNT (interior_subset hy)
  have hopen : IsOpen (f '' interior p3NT) :=
    f.isOpenMap _ isOpen_interior
  exact interior_maximal hsub hopen ⟨x, hx_int, rfl⟩

private lemma p3A_mulVec_p3Seq_succ (n : ℕ) : p3A *ᵥ p3Seq (n + 1) = p3Seq n := by
  ext i
  rw [p3A_mulVec]
  fin_cases i <;> simp [p3Seq, pow_succ]

private lemma p3A_pow_mulVec_p3Seq (n : ℕ) : (p3A ^ n) *ᵥ p3Seq n = p3Seq 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mulVec_mulVec, p3A_mulVec_p3Seq_succ, ih]

private lemma two_mul_three_pow_le_five_pow : ∀ k : ℕ, 2 ≤ k → 2 * (3 : ℝ) ^ k ≤ 5 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) k]

private lemma two_mul_two_pow_le_three_pow : ∀ k : ℕ, 2 ≤ k → 2 * (2 : ℝ) ^ k ≤ 3 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]

private lemma p3B_dotProduct_p3Seq_pos (n : ℕ) (hn : 1 ≤ n) : 0 < p3B ⬝ᵥ p3Seq n := by
  rw [p3B_dotProduct]
  simp only [p3Seq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rcases eq_or_lt_of_le hn with rfl | hgt
  · norm_num
  · have h32 : 2 * (2 : ℝ) ^ n ≤ 3 ^ n := two_mul_two_pow_le_three_pow n (by omega)
    have h2pos : (0 : ℝ) < 2 ^ n := by positivity
    have h3pos : (0 : ℝ) < 3 ^ n := by positivity
    have h5pos : (0 : ℝ) < 5 ^ n := by positivity
    have hdiv : 2 / (3 : ℝ) ^ n ≤ 1 / 2 ^ n := by
      rw [div_le_div_iff₀ h3pos h2pos]
      linarith
    have h23 : 2 * -((1 : ℝ) / 3 ^ n) = -(2 / 3 ^ n) := by ring
    have h5inv : (0 : ℝ) < 1 / 5 ^ n := div_pos zero_lt_one h5pos
    linarith

private lemma p3Seq_zero_mem_p3NT : p3Seq 0 ∈ p3NT := by
  rw [p3NT, mem_weakHomogNT_iff]
  intro k
  rw [p3B_dotProduct_pow_mulVec]
  simp only [p3Seq, pow_zero, div_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rcases k with _ | _ | k
  · norm_num
  · norm_num
  · have h2 : (0 : ℝ) < 2 ^ (k + 2) := by positivity
    have h53 : 2 * (3 : ℝ) ^ (k + 2) ≤ 5 ^ (k + 2) :=
      two_mul_three_pow_le_five_pow (k + 2) (by omega)
    linarith

private lemma p3Seq_mem_p3NT : ∀ n : ℕ, p3Seq n ∈ p3NT
  | 0 => p3Seq_zero_mem_p3NT
  | n + 1 => by
    rw [p3NT, mem_weakHomogNT_iff_nonneg_and_mulVec, p3A_mulVec_p3Seq_succ]
    exact ⟨(p3B_dotProduct_p3Seq_pos (n + 1) (Nat.succ_pos n)).le, p3Seq_mem_p3NT n⟩

private lemma p3Seq_zero_mem_frontier : p3Seq 0 ∈ frontier p3NT := by
  refine ⟨subset_closure p3Seq_zero_mem_p3NT, fun h_int ↦ ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h_int
  obtain ⟨r, hr, hball⟩ := h_int
  let y : Fin 3 → ℝ := ![1 - r / 2, -1, 1]
  have hy_ball : y ∈ Metric.ball (p3Seq 0) r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    fin_cases i
    · change |1 - r / 2 - (1 : ℝ) / 2 ^ 0| < r
      rw [pow_zero, div_one, show 1 - r / 2 - 1 = -(r / 2) by ring, abs_neg,
        abs_of_pos (half_pos hr)]
      linarith
    · simp [y, p3Seq, hr]
    · simp [y, p3Seq, hr]
  have hy_nt := hball hy_ball
  have hy0 := dotProduct_nonneg_of_mem_weakHomogNT hy_nt
  rw [p3B_dotProduct] at hy0
  simp only [y, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hy0
  linarith

/-- Lemma 14 (`main.tex:550-566`): the entire sequence
`p_n = (1 / 2^n, -1 / 3^n, 1 / 5^n)` lies in `∂NT(P3)`. -/
theorem lemma34_seq_subset_frontier : ∀ n : ℕ, p3Seq n ∈ frontier p3NT
  | 0 => p3Seq_zero_mem_frontier
  | n + 1 => by
    refine lemma33_mem_frontier_of_mulVec_mem_frontier (p3Seq_mem_p3NT (n + 1)) ?_
    rw [p3A_mulVec_p3Seq_succ]
    exact lemma34_seq_subset_frontier n

private lemma factorization_two_three_five (a b c : ℕ) :
    (2 ^ a * 3 ^ b * 5 ^ c).factorization =
      a • Finsupp.single 2 1 + b • Finsupp.single 3 1 + c • Finsupp.single 5 1 := by
  have h2 : 2 ^ a ≠ 0 := pow_ne_zero a (by norm_num)
  have h3 : 3 ^ b ≠ 0 := pow_ne_zero b (by norm_num)
  have h5 : 5 ^ c ≠ 0 := pow_ne_zero c (by norm_num)
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) h5, Nat.factorization_mul h2 h3,
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
    Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization Nat.prime_three,
    Nat.Prime.factorization Nat.prime_five]

private lemma pow_two_three_five_injective :
    Function.Injective (fun m : Fin 3 →₀ ℕ ↦ 2 ^ m 0 * 3 ^ m 1 * 5 ^ m 2) := by
  intro m₁ m₂ h
  have hfac := congrArg Nat.factorization h
  rw [factorization_two_three_five, factorization_two_three_five] at hfac
  ext i
  fin_cases i
  · have h2 := congrFun (congrArg DFunLike.coe hfac) 2
    simpa [Finsupp.single_apply] using h2
  · have h3 := congrFun (congrArg DFunLike.coe hfac) 3
    simpa [Finsupp.single_apply] using h3
  · have h5 := congrFun (congrArg DFunLike.coe hfac) 5
    simpa [Finsupp.single_apply] using h5

private noncomputable def p3Base (m : Fin 3 →₀ ℕ) : ℝ :=
  ((2 ^ m 0 * 3 ^ m 1 * 5 ^ m 2 : ℕ) : ℝ)⁻¹

private lemma p3Base_pos (m : Fin 3 →₀ ℕ) : 0 < p3Base m := by
  unfold p3Base
  positivity

private lemma p3Base_injective : Function.Injective p3Base := by
  intro m₁ m₂ h
  unfold p3Base at h
  have h1 : ((2 ^ m₁ 0 * 3 ^ m₁ 1 * 5 ^ m₁ 2 : ℕ) : ℝ) =
      ((2 ^ m₂ 0 * 3 ^ m₂ 1 * 5 ^ m₂ 2 : ℕ) : ℝ) := inv_injective h
  exact pow_two_three_five_injective (Nat.cast_injective h1)

private lemma eval_p3Seq_eq_sum (f : MvPolynomial (Fin 3) ℝ) (n : ℕ) :
    MvPolynomial.eval (p3Seq n) f =
      ∑ m ∈ f.support, f.coeff m * (-1 : ℝ) ^ (m 1) * (p3Base m) ^ n := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fin.prod_univ_three]
  simp only [p3Seq, p3Base, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [one_div, one_div, one_div, neg_eq_neg_one_mul, mul_pow, ← inv_pow, ← inv_pow, ← inv_pow,
    ← pow_mul, ← pow_mul, ← pow_mul, mul_comm n (m 0), mul_comm n (m 1), mul_comm n (m 2),
    pow_mul, pow_mul, pow_mul]
  rw [mul_inv, mul_inv, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow, inv_pow, inv_pow, inv_pow]
  ring

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ)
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

/-- Lemma 15 (`main.tex:569-589`): every nonzero polynomial `f ∈ ℝ[x₁, x₂, x₃]`
eventually does not vanish on `(1 / 2^n, -1 / 3^n, 1 / 5^n)`. -/
theorem lemma35_mvPolynomial_eventually_ne_zero (f : MvPolynomial (Fin 3) ℝ) (hf : f ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → MvPolynomial.eval (p3Seq n) f ≠ 0 := by
  classical
  have hsupp : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := Finset.exists_max_image f.support p3Base hsupp
  let t₀ : ℝ := p3Base m₀
  have ht₀ : 0 < t₀ := p3Base_pos m₀
  let c₀ : ℝ := f.coeff m₀ * (-1 : ℝ) ^ (m₀ 1)
  have hc₀ : c₀ ≠ 0 := by
    refine mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₀_mem) ?_
    exact pow_ne_zero _ (by norm_num)
  have htail_lim :
      Tendsto (fun n : ℕ ↦ ∑ m ∈ f.support.erase m₀,
        |f.coeff m * (-1 : ℝ) ^ (m 1)| * (p3Base m / t₀) ^ n) atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero (f.support.erase m₀) _ fun m hm ↦ ?_
    have hne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
    have hmem : m ∈ f.support := (Finset.mem_erase.mp hm).2
    have hlt : p3Base m < t₀ :=
      lt_of_le_of_ne (hm₀_max m hmem) fun heq ↦ hne (p3Base_injective heq)
    have hratio_nonneg : 0 ≤ p3Base m / t₀ := div_nonneg (p3Base_pos m).le ht₀.le
    have hratio_lt : p3Base m / t₀ < 1 := (div_lt_one ht₀).mpr hlt
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt).const_mul
      |f.coeff m * (-1 : ℝ) ^ (m 1)|
  have hev : ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ f.support.erase m₀,
        |f.coeff m * (-1 : ℝ) ^ (m 1)| * (p3Base m / t₀) ^ n < |c₀| :=
    htail_lim.eventually (gt_mem_nhds (abs_pos.mpr hc₀))
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn hzero ↦ ?_⟩
  have hdiv0 : MvPolynomial.eval (p3Seq n) f / t₀ ^ n = 0 := by
    rw [hzero, zero_div]
  rw [eval_p3Seq_eq_sum, div_eq_mul_inv, Finset.sum_mul, ← Finset.add_sum_erase _ _ hm₀_mem]
    at hdiv0
  have hlead : f.coeff m₀ * (-1 : ℝ) ^ (m₀ 1) * t₀ ^ n * (t₀ ^ n)⁻¹ = c₀ := by
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero n ht₀.ne'), mul_one]
  rw [hlead] at hdiv0
  have htail_eq :
      ∑ m ∈ f.support.erase m₀,
          f.coeff m * (-1 : ℝ) ^ (m 1) * p3Base m ^ n * (t₀ ^ n)⁻¹ =
        ∑ m ∈ f.support.erase m₀,
          f.coeff m * (-1 : ℝ) ^ (m 1) * (p3Base m / t₀) ^ n := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, ← div_eq_mul_inv, ← div_pow]
  rw [htail_eq] at hdiv0
  have hneg : c₀ = -(∑ m ∈ f.support.erase m₀,
      f.coeff m * (-1 : ℝ) ^ (m 1) * (p3Base m / t₀) ^ n) := by
    linarith
  have habs_le : |c₀| ≤ ∑ m ∈ f.support.erase m₀,
      |f.coeff m * (-1 : ℝ) ^ (m 1)| * (p3Base m / t₀) ^ n := by
    rw [hneg, abs_neg]
    calc |∑ m ∈ f.support.erase m₀,
            f.coeff m * (-1 : ℝ) ^ (m 1) * (p3Base m / t₀) ^ n|
        ≤ ∑ m ∈ f.support.erase m₀,
            |f.coeff m * (-1 : ℝ) ^ (m 1) * (p3Base m / t₀) ^ n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ f.support.erase m₀,
            |f.coeff m * (-1 : ℝ) ^ (m 1)| * (p3Base m / t₀) ^ n := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg (p3Base_pos m).le ht₀.le) n)]
  exact not_lt_of_ge habs_le (hN n hn.le)

private lemma continuous_mvPolynomial_eval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

/-- The frontier of any semialgebraic subset of `ℝ^d` is contained in the union of the zero loci
of finitely many nonzero polynomials (`main.tex:605`). -/
theorem frontier_subset_zero_set_of_isSemialgebraic {d : ℕ} {s : Set (Fin d → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    ∃ F : Finset (MvPolynomial (Fin d) ℝ),
      (∀ f ∈ F, f ≠ 0) ∧ frontier s ⊆ ⋃ f ∈ F, {x : Fin d → ℝ | MvPolynomial.eval x f = 0} := by
  classical
  obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  let F : Finset (MvPolynomial (Fin d) ℝ) := (Finset.univ.image p).filter (· ≠ 0)
  refine ⟨F, fun f hf ↦ (Finset.mem_filter.mp hf).2, fun x hx ↦ ?_⟩
  by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
  have hconst_i : ∀ i : Fin m, ∃ U : Set (Fin d → ℝ), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, SignType.sign (MvPolynomial.eval y (p i)) =
        SignType.sign (MvPolynomial.eval x (p i)) := by
    intro i
    by_cases hpi : p i = 0
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun _ _ ↦ by simp [hpi]⟩
    · have hmem : p i ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem p (Finset.mem_univ i), hpi⟩
      have hne : MvPolynomial.eval x (p i) ≠ 0 := hnot (p i) hmem
      have hcont := continuous_mvPolynomial_eval (p i)
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · refine ⟨{y | MvPolynomial.eval y (p i) < 0}, isOpen_lt hcont continuous_const, hneg,
          fun y hy ↦ ?_⟩
        rw [sign_neg hneg, sign_neg hy]
      · refine ⟨{y | 0 < MvPolynomial.eval y (p i)}, isOpen_lt continuous_const hcont, hpos,
          fun y hy ↦ ?_⟩
        rw [sign_pos hpos, sign_pos hy]
  choose U hU_open hUx hU_sign using hconst_i
  let V : Set (Fin d → ℝ) := ⋂ i : Fin m, U i
  have hV_open : IsOpen V := isOpen_iInter_of_finite hU_open
  have hxV : x ∈ V := Set.mem_iInter.mpr hUx
  have hV_iff : ∀ y ∈ V,
      (Φ fun i ↦ SignType.sign (MvPolynomial.eval y (p i))) ↔
        (Φ fun i ↦ SignType.sign (MvPolynomial.eval x (p i))) := by
    intro y hy
    have hfun : (fun i ↦ SignType.sign (MvPolynomial.eval y (p i))) =
        (fun i ↦ SignType.sign (MvPolynomial.eval x (p i))) := by
      funext i
      exact hU_sign i y (Set.mem_iInter.mp hy i)
    rw [hfun]
  by_cases hxs : Φ fun i ↦ SignType.sign (MvPolynomial.eval x (p i))
  · have hVsub : V ⊆ {y | Φ fun i ↦ SignType.sign (MvPolynomial.eval y (p i))} :=
      fun y hy ↦ (hV_iff y hy).mpr hxs
    exact hx.2 (interior_maximal hVsub hV_open hxV)
  · have hVdisj : Disjoint V {y | Φ fun i ↦ SignType.sign (MvPolynomial.eval y (p i))} := by
      rw [Set.disjoint_left]
      intro y hyV hys
      exact hxs ((hV_iff y hyV).mp hys)
    have hnot_cl : x ∉ closure {y | Φ fun i ↦ SignType.sign (MvPolynomial.eval y (p i))} := by
      rw [mem_closure_iff]
      push Not
      exact ⟨V, hV_open, hxV, Set.disjoint_iff_inter_eq_empty.mp hVdisj⟩
    exact hnot_cl hx.1

private lemma not_isSemialgebraic_of_p3Seq_subset_frontier {s : Set (Fin 3 → ℝ)}
    (hseq : ∀ n : ℕ, p3Seq n ∈ frontier s) : ¬ TauCeti.IsSemialgebraic s := by
  intro hs
  obtain ⟨F, hF_ne, hfront⟩ := frontier_subset_zero_set_of_isSemialgebraic hs
  have hex : ∀ n : ℕ, ∃ f : F, MvPolynomial.eval (p3Seq n) f.1 = 0 := by
    intro n
    have hmem := hfront (hseq n)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    obtain ⟨f, hf, hval⟩ := hmem
    exact ⟨⟨f, hf⟩, hval⟩
  choose g hg using hex
  obtain ⟨f, hf_inf⟩ := Finite.exists_infinite_fiber g
  obtain ⟨N, hN⟩ := lemma35_mvPolynomial_eventually_ne_zero f.1 (hF_ne f.1 f.2)
  have hf_set : (g ⁻¹' {f}).Infinite := Set.infinite_coe_iff.mp hf_inf
  have hdiff : ((g ⁻¹' {f}) \ Set.Iic N).Nonempty :=
    (hf_set.sdiff (Set.finite_Iic N)).nonempty
  obtain ⟨n, hn_mem, hn_not_le⟩ := hdiff
  have hn_gt : N < n := Nat.lt_of_not_ge hn_not_le
  have hgn : g n = f := Set.mem_singleton_iff.mp hn_mem
  have hval : MvPolynomial.eval (p3Seq n) f.1 = 0 := by
    rw [← hgn]
    exact hg n
  exact hN n hn_gt hval

/-- Proposition 3 (`main.tex:487-514`): the non-termination set `NT(P3)` of the three-variable
homogeneous loop `while (x₁ + 2 x₂ + x₃ ≥ 0) { x := diag(2, 3, 5) x }` is not semialgebraic. -/
theorem prop3_p3NT_not_isSemialgebraic : ¬ TauCeti.IsSemialgebraic p3NT :=
  not_isSemialgebraic_of_p3Seq_subset_frontier lemma34_seq_subset_frontier

/-- The sequence `p3Seq` also lies on the frontier of the strict-guard loop
`while (x₁ + 2 x₂ + x₃ > 0) { x := diag(2, 3, 5) x }`. -/
theorem p3Seq_subset_frontier_strict (n : ℕ) : p3Seq n ∈ frontier (homogNT p3A p3B) := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let y : Fin 3 → ℝ := p3Seq n + ![ε / 2, 0, 0]
    refine ⟨y, ?_, ?_⟩
    · rw [mem_homogNT_iff]
      intro k
      have hnonneg : 0 ≤ p3B ⬝ᵥ ((p3A ^ k) *ᵥ p3Seq n) :=
        (mem_weakHomogNT_iff.mp (p3Seq_mem_p3NT n)) k
      have hpert : p3B ⬝ᵥ ((p3A ^ k) *ᵥ ![ε / 2, 0, 0]) = 2 ^ k * (ε / 2) := by
        rw [p3B_dotProduct_pow_mulVec]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      have hpos : 0 < (2 : ℝ) ^ k * (ε / 2) := by positivity
      rw [mulVec_add, dotProduct_add, hpert]
      linarith
    · rw [dist_pi_lt_iff hε]
      intro i
      fin_cases i
      · change |p3Seq n 0 - (p3Seq n 0 + ε / 2)| < ε
        rw [show p3Seq n 0 - (p3Seq n 0 + ε / 2) = -(ε / 2) by ring, abs_neg,
          abs_of_pos (half_pos hε)]
        linarith
      · change |p3Seq n 1 - (p3Seq n 1 + 0)| < ε
        simp [hε]
      · change |p3Seq n 2 - (p3Seq n 2 + 0)| < ε
        simp [hε]
  · intro h_int
    have hmem : p3Seq n ∈ homogNT p3A p3B := interior_subset h_int
    have hn := (mem_homogNT_iff.mp hmem) n
    rw [p3A_pow_mulVec_p3Seq, p3B_dotProduct] at hn
    simp only [p3Seq, pow_zero, div_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hn
    linarith

/-- The strict-guard variant `while (x₁ + 2 x₂ + x₃ > 0) { x := diag(2, 3, 5) x }` also has a
non-semialgebraic non-termination set. -/
theorem p3StrictNT_not_isSemialgebraic : ¬ TauCeti.IsSemialgebraic (homogNT p3A p3B) :=
  not_isSemialgebraic_of_p3Seq_subset_frontier p3Seq_subset_frontier_strict

/-- Theorem 2 (`main.tex:474-475`, weak-guard form via `P3`): in general, the
non-termination set of a homogeneous linear loop in three variables is not semialgebraic. -/
theorem theorem1_weak_not_semialgebraic :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → ℝ),
      ¬ TauCeti.IsSemialgebraic (weakHomogNT A B) :=
  ⟨p3A, p3B, prop3_p3NT_not_isSemialgebraic⟩

/-- Theorem 2 (`main.tex:474-475`, strict-guard `P1`/`P2` form): in general, the
non-termination set of a simple linear loop `SimpleLinearLoop 1 3` is not semialgebraic. -/
theorem theorem1_strict_not_semialgebraic :
    ∃ L : SimpleLinearLoop 1 3, ¬ TauCeti.IsSemialgebraic L.nonTerminationSet := by
  refine ⟨SimpleLinearLoop.homogeneous p3A (Matrix.of fun (_ : Fin 1) j ↦ p3B j), ?_⟩
  rw [nonTerminationSet_homogeneous_single]
  exact p3StrictNT_not_isSemialgebraic

/-- Remark 1 (`main.tex:477-479`): every quantifier-free polynomial formula in
`Cslib.Logic.RealArithmetic.Formula` defines a semialgebraic set in `TauCeti.IsSemialgebraic`. -/
theorem formula_solutionSet_isSemialgebraic {n : ℕ}
    (φ : Cslib.Logic.RealArithmetic.Formula n) :
    TauCeti.IsSemialgebraic φ.solutionSet := by
  induction φ with
  | false => exact TauCeti.isSemialgebraic_empty
  | eqZero t =>
    have heq : (Cslib.Logic.RealArithmetic.Formula.eqZero t).solutionSet =
        {x : Fin n → ℝ | MvPolynomial.eval x
          (MvPolynomial.map (Int.castRingHom ℝ) t.toPolynomial) = 0} := by
      ext x
      simp only [Cslib.Logic.RealArithmetic.Formula.solutionSet, Set.mem_ofPred_eq,
        MvPolynomial.eval_map, Cslib.Logic.RealArithmetic.Term.eval_toPolynomial]
    rw [heq]
    exact TauCeti.isSemialgebraic_eval_eq_zero _
  | ltZero t =>
    have heq : (Cslib.Logic.RealArithmetic.Formula.ltZero t).solutionSet =
        {x : Fin n → ℝ | MvPolynomial.eval x
          (MvPolynomial.map (Int.castRingHom ℝ) t.toPolynomial) < 0} := by
      ext x
      simp only [Cslib.Logic.RealArithmetic.Formula.solutionSet, Set.mem_ofPred_eq,
        MvPolynomial.eval_map, Cslib.Logic.RealArithmetic.Term.eval_toPolynomial]
    rw [heq]
    exact TauCeti.isSemialgebraic_eval_neg _
  | not p ih => exact ih.compl
  | and p q ihp ihq => exact ihp.inter ihq
  | or p q ihp ihq => exact ihp.union ihq

/-- Corollary of Theorem 2 and Remark 1 (`main.tex:477-479`): `NT(P3)` cannot be described by any
quantifier-free real-arithmetic formula in `Cslib.Logic.RealArithmetic.Formula 3`. -/
theorem p3NT_ne_formula_solutionSet (φ : Cslib.Logic.RealArithmetic.Formula 3) :
    φ.solutionSet ≠ p3NT := fun h ↦
  prop3_p3NT_not_isSemialgebraic (h ▸ formula_solutionSet_isSemialgebraic φ)

/-- The strict-guard non-termination set `homogNT p3A p3B` cannot be described by any formula in
`Cslib.Logic.RealArithmetic.Formula 3`. -/
theorem p3StrictNT_ne_formula_solutionSet (φ : Cslib.Logic.RealArithmetic.Formula 3) :
    φ.solutionSet ≠ homogNT p3A p3B := fun h ↦
  p3StrictNT_not_isSemialgebraic (h ▸ formula_solutionSet_isSemialgebraic φ)

end Papers.arxiv_1206_0232
