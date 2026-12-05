module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Edgar Dobriban, Dustin
   G. Mixon, William F. Sawin, "Certifying the restricted isometry property is hard",
   arXiv:1204.1580 (v2), https://arxiv.org/abs/1204.1580, DOI:
   https://doi.org/10.1109/TIT.2013.2248414. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1204_1580.Defs
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Dyadic Matrix Scaling, Spectral Gram Bounds, and Spark-to-RIP Reduction Equivalence

Formalizes the analytic and spectral core of Section 3 of Bandeira, Dobriban, Mixon, and Sawin,
*Certifying the Restricted Isometry Property is Hard* (`arXiv:1204.1580v2`, lines 118--162):

- **Dyadic scaling (`\label{thm.rip}`, lines 119--120)**: `dyadicScaleExp`, `dyadicScale`
  ($C = 2^c \ge \sqrt{MN}\,P$), `scaledMatrixRat`, and `scaledMatrixReal` ($\Phi = C^{-1} \Psi$).
- **Upper RIP bound (lines 121--129)**: `scaledMatrixReal_vecL2NormSq_mulVec_le`, establishing
  $\|\Phi x\|_2^2 \le MN\|\Phi\|_{\max}^2 \|x\|_2^2 \le \|x\|_2^2 \le (1 + \delta)\|x\|_2^2$ for
  every $x \in \mathbb{R}^N$ and $\delta \ge 0$.
- **Contrapositive (i) (lines 140--141)**: `not_isRestrictedIsometry_of_mem_sparkLanguage`, showing
  that if $\mathrm{Spark}(\Psi) \le K$ and $\delta < 1$, then $\Phi$ fails $(K, \delta)$-RIP.
- **Contrapositive (ii) & spectral lower bound (lines 142--162)**:
  `gram_min_eigenvalue_ge_of_linearIndependent` and
  `scaledMatrixReal_isRestrictedIsometry_of_not_mem_sparkLanguage`, proving that when
  $\mathrm{Spark}(\Psi) > K$, every $K$-column Gram matrix
  $\Psi_{\mathcal{K}}^\top \Psi_{\mathcal{K}}$ is positive definite with integer determinant
  $\ge 1$, maximum eigenvalue $\le K M P^2$, and minimum eigenvalue $\ge (K M P^2)^{-(K-1)}$, so
  $\Phi$ satisfies $(K, \delta)$-RIP for $\delta = 1 - 2^{-5 M N B}$.

## Main declarations

- `Papers.arxiv_1204_1580.dyadicScaleExp`, `Papers.arxiv_1204_1580.dyadicScale`,
  `Papers.arxiv_1204_1580.scaledMatrixRat`, `Papers.arxiv_1204_1580.scaledMatrixReal`
- `Papers.arxiv_1204_1580.scaledMatrixReal_vecL2NormSq_mulVec_le`
- `Papers.arxiv_1204_1580.not_isRestrictedIsometry_of_mem_sparkLanguage`
- `Papers.arxiv_1204_1580.gram_min_eigenvalue_ge_of_linearIndependent`
- `Papers.arxiv_1204_1580.ripDeltaExp`, `Papers.arxiv_1204_1580.ripDeltaRat`,
  `Papers.arxiv_1204_1580.scaledMatrixReal_isRestrictedIsometry_of_not_mem_sparkLanguage`

## Source correspondence

- `rip_np_hard.tex`:
  - `\label{thm.rip}` (`Theorem 4`, Section 3): dyadic scaling `dyadicScale`, upper bound
    `scaledMatrixReal_vecL2NormSq_mulVec_le`, direction (i)
    `not_isRestrictedIsometry_of_mem_sparkLanguage`, direction (ii)
    `gram_min_eigenvalue_ge_of_linearIndependent`, and coarse exponent bound
    `scaledMatrixReal_isRestrictedIsometry_of_not_mem_sparkLanguage`.
-/

@[expose] public section

namespace Papers.arxiv_1204_1580

open PaperLib
open scoped Matrix

/-! ### Section 1: Dyadic Matrix Scaling and Upper RIP Inequality -/

/-- Dyadic scaling exponent `c = ⌈log₂(√(M N) P)⌉` computed via `Nat.clog 2`:
choosing `c = (Nat.clog 2 (max 1 (M * N * P ^ 2)) + 1) / 2` guarantees `2 ^ c ≥ 1` and
`M * N * P ^ 2 ≤ (2 ^ c) ^ 2`. -/
def dyadicScaleExp (M N P : ℕ) : ℕ :=
  (Nat.clog 2 (max 1 (M * N * P ^ 2)) + 1) / 2

/-- Definitional unfolding of `dyadicScaleExp`. -/
lemma dyadicScaleExp_def (M N P : ℕ) :
    dyadicScaleExp M N P = (Nat.clog 2 (max 1 (M * N * P ^ 2)) + 1) / 2 := rfl

/-- Dyadic scaling factor `C = 2 ^ dyadicScaleExp M N P`. -/
def dyadicScale (M N P : ℕ) : ℕ :=
  2 ^ dyadicScaleExp M N P

/-- Definitional unfolding of `dyadicScale`. -/
lemma dyadicScale_def (M N P : ℕ) :
    dyadicScale M N P = 2 ^ dyadicScaleExp M N P := rfl

/-- `dyadicScale M N P` is always strictly positive (`≥ 1`). -/
lemma one_le_dyadicScale (M N P : ℕ) : 1 ≤ dyadicScale M N P :=
  Nat.one_le_two_pow

/-- Core dyadic bound `M * N * P ^ 2 ≤ (dyadicScale M N P) ^ 2` (`√(M N) P ≤ C`). -/
theorem mul_maxEntry_sq_le_dyadicScale_sq (M N P : ℕ) :
    M * N * P ^ 2 ≤ (dyadicScale M N P) ^ 2 := by
  have h1 : M * N * P ^ 2 ≤ max 1 (M * N * P ^ 2) := le_max_right _ _
  have h2 : max 1 (M * N * P ^ 2) ≤ 2 ^ Nat.clog 2 (max 1 (M * N * P ^ 2)) :=
    Nat.le_pow_clog (by decide) _
  have hexp : Nat.clog 2 (max 1 (M * N * P ^ 2)) ≤ 2 * dyadicScaleExp M N P := by
    dsimp [dyadicScaleExp]; omega
  have h3 : 2 ^ Nat.clog 2 (max 1 (M * N * P ^ 2)) ≤ 2 ^ (2 * dyadicScaleExp M N P) :=
    Nat.pow_le_pow_right (by decide) hexp
  have h4 : 2 ^ (2 * dyadicScaleExp M N P) = (dyadicScale M N P) ^ 2 := by
    dsimp [dyadicScale]; rw [pow_mul']
  omega

/-- Upper bound `2 * dyadicScaleExp M N P ≤ M + N + 2 * B + 1` when `P ≤ 2 ^ B`. -/
theorem two_mul_dyadicScaleExp_le (M N : ℕ) {P B : ℕ} (hP : P ≤ 2 ^ B) :
    2 * dyadicScaleExp M N P ≤ M + N + 2 * B + 1 := by
  have hMle : M ≤ 2 ^ M := le_of_lt Nat.lt_two_pow_self
  have hNle : N ≤ 2 ^ N := le_of_lt Nat.lt_two_pow_self
  have hP2 : P ^ 2 ≤ 2 ^ (2 * B) := by
    calc P ^ 2 ≤ (2 ^ B) ^ 2 := Nat.pow_le_pow_left hP 2
      _ = 2 ^ (2 * B) := by rw [← pow_mul, Nat.mul_comm]
  have hprod : M * N * P ^ 2 ≤ 2 ^ (M + N + 2 * B) := by
    calc M * N * P ^ 2 ≤ 2 ^ M * 2 ^ N * 2 ^ (2 * B) :=
          Nat.mul_le_mul (Nat.mul_le_mul hMle hNle) hP2
      _ = 2 ^ (M + N + 2 * B) := by rw [pow_add, pow_add]
  have hmax : max 1 (M * N * P ^ 2) ≤ 2 ^ (M + N + 2 * B) :=
    max_le Nat.one_le_two_pow hprod
  have hclog : Nat.clog 2 (max 1 (M * N * P ^ 2)) ≤ M + N + 2 * B :=
    (Nat.clog_mono_right 2 hmax).trans_eq (Nat.clog_pow 2 _ (by decide))
  dsimp [dyadicScaleExp]
  omega

/-- Scaled rational matrix `Φ = (1 / C) • Ψ` for a `SparkInstance`. -/
def scaledMatrixRat (I : SparkInstance) : Matrix (Fin I.M) (Fin I.N) ℚ :=
  let C := dyadicScale I.M I.N (maxEntryAbs I.Ψ)
  (1 / (C : ℚ)) • (I.Ψ.map (Int.cast : ℤ → ℚ))

/-- Definitional unfolding of `scaledMatrixRat`. -/
lemma scaledMatrixRat_def (I : SparkInstance) :
    scaledMatrixRat I =
      let C := dyadicScale I.M I.N (maxEntryAbs I.Ψ)
      (1 / (C : ℚ)) • (I.Ψ.map (Int.cast : ℤ → ℚ)) := rfl

/-- Scaled real matrix `Φ = (1 / C) • Ψ` for a `SparkInstance`. -/
noncomputable def scaledMatrixReal (I : SparkInstance) : Matrix (Fin I.M) (Fin I.N) ℝ :=
  let C := dyadicScale I.M I.N (maxEntryAbs I.Ψ)
  (1 / (C : ℝ)) • (I.Ψ.map (Int.cast : ℤ → ℝ))

/-- The real cast of `scaledMatrixRat I` equals `scaledMatrixReal I`. -/
lemma scaledMatrixRat_map_ratCast (I : SparkInstance) :
    (scaledMatrixRat I).map (Rat.cast : ℚ → ℝ) = scaledMatrixReal I := by
  ext i j
  simp [scaledMatrixRat, scaledMatrixReal]

/-- Upper RIP bound (lines 121--129 of `rip_np_hard.tex`): for every `x : Fin I.N → ℝ` and every
`δ ≥ 0`, `‖Φ x‖₂² ≤ M N ‖Φ‖_max² ‖x‖₂² ≤ ‖x‖₂² ≤ (1 + δ) ‖x‖₂²`. -/
theorem scaledMatrixReal_vecL2NormSq_mulVec_le (I : SparkInstance) {δ : ℝ} (hδ : 0 ≤ δ)
    (x : Fin I.N → ℝ) :
    Matrix.vecL2NormSq ((scaledMatrixReal I).mulVec x) ≤ (1 + δ) * Matrix.vecL2NormSq x := by
  let P : ℕ := maxEntryAbs I.Ψ
  let C : ℕ := dyadicScale I.M I.N P
  have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (one_le_dyadicScale I.M I.N P)
  have hCsq_pos : (0 : ℝ) < (C : ℝ) ^ 2 := sq_pos_of_pos hCpos
  have hentry : ∀ (i : Fin I.M) (j : Fin I.N),
      ((scaledMatrixReal I) i j) ^ 2 ≤ (P : ℝ) ^ 2 / (C : ℝ) ^ 2 := by
    intro i j
    have habs : |(I.Ψ i j : ℝ)| ≤ (P : ℝ) := by
      have hnat : (I.Ψ i j).natAbs ≤ P := natAbs_le_maxEntryAbs I.Ψ i j
      have hcast : ((I.Ψ i j).natAbs : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr hnat
      rwa [Nat.cast_natAbs, Int.cast_abs] at hcast
    have hsq : ((I.Ψ i j : ℝ)) ^ 2 ≤ (P : ℝ) ^ 2 := by
      nlinarith [abs_nonneg (I.Ψ i j : ℝ), sq_abs (I.Ψ i j : ℝ)]
    have hval : (scaledMatrixReal I) i j = (I.Ψ i j : ℝ) / (C : ℝ) := by
      simp [scaledMatrixReal, P, C, div_eq_inv_mul]
    rw [hval, div_pow]
    exact div_le_div_of_nonneg_right hsq (le_of_lt hCsq_pos)
  have hrow : ∀ i : Fin I.M,
      (((scaledMatrixReal I).mulVec x) i) ^ 2 ≤
        (∑ j : Fin I.N, ((scaledMatrixReal I) i j) ^ 2) * (∑ j : Fin I.N, (x j) ^ 2) := by
    intro i
    simpa only [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ (scaledMatrixReal I) i j) x
  have hsum_rows :
      ∑ i : Fin I.M, (((scaledMatrixReal I).mulVec x) i) ^ 2 ≤
        (∑ i : Fin I.M, ∑ j : Fin I.N, ((scaledMatrixReal I) i j) ^ 2) *
          (∑ j : Fin I.N, (x j) ^ 2) := by
    calc ∑ i : Fin I.M, (((scaledMatrixReal I).mulVec x) i) ^ 2
        ≤ ∑ i : Fin I.M,
            ((∑ j : Fin I.N, ((scaledMatrixReal I) i j) ^ 2) * (∑ j : Fin I.N, (x j) ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : Fin I.M, ∑ j : Fin I.N, ((scaledMatrixReal I) i j) ^ 2) *
            (∑ j : Fin I.N, (x j) ^ 2) := by
          rw [Finset.sum_mul]
  have hfrob :
      ∑ i : Fin I.M, ∑ j : Fin I.N, ((scaledMatrixReal I) i j) ^ 2 ≤ 1 := by
    calc ∑ i : Fin I.M, ∑ j : Fin I.N, ((scaledMatrixReal I) i j) ^ 2
        ≤ ∑ _i : Fin I.M, ∑ _j : Fin I.N, ((P : ℝ) ^ 2 / (C : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (I.M : ℝ) * (I.N : ℝ) * (P : ℝ) ^ 2 / (C : ℝ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc, mul_assoc]
      _ ≤ 1 := by
          rw [div_le_one hCsq_pos]
          have hnat : ((I.M * I.N * P ^ 2 : ℕ) : ℝ) ≤ ((C ^ 2 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (mul_maxEntry_sq_le_dyadicScale_sq I.M I.N P)
          simpa only [Nat.cast_mul, Nat.cast_pow] using hnat
  have hnorm : Matrix.vecL2NormSq ((scaledMatrixReal I).mulVec x) ≤ Matrix.vecL2NormSq x := by
    rw [Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def]
    calc ∑ i : Fin I.M, (((scaledMatrixReal I).mulVec x) i) ^ 2
        ≤ (∑ i : Fin I.M, ∑ j : Fin I.N, ((scaledMatrixReal I) i j) ^ 2) *
            (∑ j : Fin I.N, (x j) ^ 2) := hsum_rows
      _ ≤ 1 * (∑ j : Fin I.N, (x j) ^ 2) :=
          mul_le_mul_of_nonneg_right hfrob (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = ∑ j : Fin I.N, (x j) ^ 2 := one_mul _
  calc Matrix.vecL2NormSq ((scaledMatrixReal I).mulVec x)
      ≤ 1 * Matrix.vecL2NormSq x := by simpa only [one_mul] using hnorm
    _ ≤ (1 + δ) * Matrix.vecL2NormSq x :=
        mul_le_mul_of_nonneg_right (by linarith) (Matrix.vecL2NormSq_nonneg x)

/-! ### Section 2: Contrapositive Direction (i) (`\label{thm.rip}`, lines 140--141) -/

/-- Direction (i) of Theorem 4: if `I ∈ sparkLanguage` (so `Ψ` has `K`
linearly dependent columns) and `δ < 1`, then `scaledMatrixReal I` fails `(K, δ)`-RIP. -/
theorem not_isRestrictedIsometry_of_mem_sparkLanguage {I : SparkInstance}
    (hI : I ∈ sparkLanguage) {δ : ℝ} (hδ1 : δ < 1) :
    ¬ (scaledMatrixReal I).IsRestrictedIsometry I.K δ := by
  classical
  rcases hI with ⟨_, S, hScard, hdep⟩
  rw [Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨g, hsum, j₀, hj₀⟩
  let x : Fin I.N → ℝ := fun j ↦ if hj : j ∈ S then (g ⟨j, hj⟩ : ℝ) else 0
  have hx_sparse : Matrix.IsSparseVec I.K x := by
    refine ⟨S, le_of_eq hScard, fun j hjS ↦ ?_⟩
    simp [x, hjS]
  have hx_ne : x j₀.1 ≠ 0 := by
    simp [x, j₀.2, hj₀]
  have hx_norm_pos : 0 < Matrix.vecL2NormSq x := by
    rw [Matrix.vecL2NormSq_def]
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j₀.1, Finset.mem_univ _, sq_pos_of_ne_zero hx_ne⟩
  have hmul_zero : (scaledMatrixReal I).mulVec x = 0 := by
    ext i
    have hi_rat : ∑ j : S, g j * ((I.Ψ i j.1 : ℚ)) = 0 := by
      have hi := congr_fun hsum i
      simpa only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.map_apply,
        smul_eq_mul, Pi.zero_apply] using hi
    have hi_real : ∑ j : Fin I.N, (I.Ψ i j : ℝ) * x j = 0 := by
      have hsub : ∑ j : Fin I.N, (I.Ψ i j : ℝ) * x j =
          ∑ j ∈ S, (I.Ψ i j : ℝ) * x j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
        simp [x, hjS]
      rw [hsub, ← Finset.sum_coe_sort S fun j ↦ (I.Ψ i j : ℝ) * x j]
      have hcast : (∑ j : S, (I.Ψ i j.1 : ℝ) * x j.1) =
          ((∑ j : S, g j * (I.Ψ i j.1 : ℚ) : ℚ) : ℝ) := by
        simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, x]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [j.2, mul_comm]
      rw [hcast, hi_rat, Rat.cast_zero]
    simp only [scaledMatrixReal, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hi_real, mul_zero, Pi.zero_apply]
  intro hrip
  have hlow := hrip.lower_bound hx_sparse
  rw [hmul_zero, Matrix.vecL2NormSq_zero] at hlow
  nlinarith

/-! ### Section 3: Gram-Matrix Eigenvalue Lower Bound and Direction (ii) -/

/-- Spectral Rayleigh-quotient lower bound for a real Hermitian matrix: if every eigenvalue of
`A` is at least `c`, then `c * vecL2NormSq y ≤ dotProduct y (A.mulVec y)`. -/
private lemma mul_vecL2NormSq_le_dotProduct_mulVec_of_le_eigenvalues
    {S : Type*} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : ∀ k : S, c ≤ hA.eigenvalues k) (y : S → ℝ) :
    c * Matrix.vecL2NormSq y ≤ dotProduct y (A.mulVec y) := by
  let U : Matrix S S ℝ := (hA.eigenvectorUnitary : Matrix S S ℝ)
  let z : S → ℝ := Uᵀ.mulVec y
  have hU_star :
      ((star hA.eigenvectorUnitary : Matrix.unitaryGroup S ℝ) : Matrix S S ℝ) = Uᵀ := by
    rw [Unitary.coe_star]
    rfl
  have hU_ortho : U * Uᵀ = 1 := by
    rw [← hU_star]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU_ortho' : Uᵀ * U = 1 := by
    rw [← hU_star]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hy_eq : y = U.mulVec z := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, hU_ortho, Matrix.one_mulVec]
  have hdiag : Uᵀ * A * U = Matrix.diagonal hA.eigenvalues := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star] at h
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose, RCLike.ofReal_real_eq_id, Function.id_comp] using h
  have hnorm_eq : Matrix.vecL2NormSq y = Matrix.vecL2NormSq z := by
    rw [Matrix.vecL2NormSq_eq_dotProduct, Matrix.vecL2NormSq_eq_dotProduct]
    conv_lhs => rw [hy_eq]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU_ortho',
      Matrix.one_mulVec]
  have hquad : dotProduct y (A.mulVec y) = ∑ k : S, hA.eigenvalues k * (z k) ^ 2 := by
    conv_lhs => rw [hy_eq, dotProduct_comm]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hdiag]
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hnorm_eq, hquad, Matrix.vecL2NormSq_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hc k) (sq_nonneg (z k))

/-- Gram-matrix spectral lower bound (lines 143--158 of `rip_np_hard.tex`): if `S` is a size-`K`
column subset (`1 ≤ K`) whose columns in `Ψ : Matrix (Fin M) (Fin N) ℤ` are linearly independent
over `ℚ`, then for every `y : S → ℝ`,
`vecL2NormSq y ≤ (K * M * P ^ 2) ^ (K - 1) * vecL2NormSq ((Ψ_S).mulVec y)`. -/
theorem gram_min_eigenvalue_ge_of_linearIndependent {M N K : ℕ}
    (Ψ : Matrix (Fin M) (Fin N) ℤ) (hK1 : 1 ≤ K) {S : Finset (Fin N)} (hScard : S.card = K)
    (hli : LinearIndependent ℚ (fun j : S ↦ (Ψ.map (Int.cast : ℤ → ℚ)).col j.1))
    (y : S → ℝ) :
    Matrix.vecL2NormSq y ≤
      (((K : ℝ) * (M : ℝ) * (maxEntryAbs Ψ : ℝ) ^ 2) ^ (K - 1)) *
        Matrix.vecL2NormSq (((Ψ.map (Int.cast : ℤ → ℝ)).submatrix id Subtype.val).mulVec y) := by
  classical
  let P : ℕ := maxEntryAbs Ψ
  let Ψ_S_ℤ : Matrix (Fin M) S ℤ := Ψ.submatrix id Subtype.val
  let Ψ_S_ℚ : Matrix (Fin M) S ℚ := Ψ_S_ℤ.map Int.cast
  let Ψ_S : Matrix (Fin M) S ℝ := Ψ_S_ℤ.map Int.cast
  have hΨ_S_eq : (Ψ.map (Int.cast : ℤ → ℝ)).submatrix id Subtype.val = Ψ_S := by
    ext i j; simp [Ψ_S, Ψ_S_ℤ]
  rw [hΨ_S_eq]
  have hmul_inj_ℚ : Function.Injective Ψ_S_ℚ.mulVec := by
    change Function.Injective Ψ_S_ℚ.mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hv' : ∑ j : S, v j • (Ψ.map (Int.cast : ℤ → ℚ)).col j.1 = 0 := by
      ext i
      have hi := congr_fun hv i
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
        Pi.smul_apply, Matrix.col_apply, Matrix.map_apply, Ψ_S_ℚ, Ψ_S_ℤ, Matrix.submatrix_apply,
        id_eq, smul_eq_mul, mul_comm, Pi.zero_apply] using hi
    exact funext (Fintype.linearIndependent_iff.mp hli v hv')
  obtain ⟨L_lin, hL_inv⟩ := LinearMap.exists_leftInverse_of_injective Ψ_S_ℚ.mulVecLin
    (LinearMap.ker_eq_bot.mpr hmul_inj_ℚ)
  let L_ℚ : Matrix S (Fin M) ℚ := LinearMap.toMatrix' L_lin
  have hL_mat : L_ℚ * Ψ_S_ℚ = 1 := by
    ext j k
    have h1 := congr_fun (LinearMap.congr_fun hL_inv (Pi.single k 1)) j
    have hlin : (∑ i : Fin M, L_lin (Pi.single i 1) j * Ψ_S_ℚ i k) = L_lin (Ψ_S_ℚ.col k) j := by
      have hcol : Ψ_S_ℚ.col k = ∑ i : Fin M, Ψ_S_ℚ i k • Pi.single i (1 : ℚ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hcol, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    simpa only [L_ℚ, LinearMap.toMatrix'_apply, Matrix.mul_apply, hlin, LinearMap.comp_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_single_one, LinearMap.id_apply,
      Pi.single_apply, Matrix.one_apply] using h1
  have hL_real : L_ℚ.map (Rat.cast : ℚ → ℝ) * Ψ_S = 1 := by
    ext j k
    have h1 := congrArg (Rat.cast : ℚ → ℝ) (congr_fun (congr_fun hL_mat j) k)
    simpa only [Matrix.mul_apply, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul,
      Ψ_S_ℚ, Ψ_S, Rat.cast_intCast, Matrix.one_apply, apply_ite Rat.cast,
      Rat.cast_one, Rat.cast_zero] using h1
  have hmul_inj_ℝ : Function.Injective Ψ_S.mulVec := by
    intro v₁ v₂ hv
    have h1 := congrArg ((L_ℚ.map (Rat.cast : ℚ → ℝ)).mulVec) hv
    simpa only [Matrix.mulVec_mulVec, hL_real, Matrix.one_mulVec] using h1
  let G_ℤ : Matrix S S ℤ := Ψ_S_ℤᵀ * Ψ_S_ℤ
  let G : Matrix S S ℝ := Ψ_Sᵀ * Ψ_S
  have hG_cast : G_ℤ.map (Int.cast : ℤ → ℝ) = G := by
    ext a b; simp [G_ℤ, G, Ψ_S, Matrix.mul_apply, Matrix.transpose_apply]
  have hG_herm : G.IsHermitian := by
    simpa only [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self Ψ_S
  have hG_psd : G.PosSemidef := by
    simpa only [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Ψ_S
  have hquad_of : ∀ v : S → ℝ, dotProduct v (G.mulVec v) = Matrix.vecL2NormSq (Ψ_S.mulVec v) := by
    intro v
    conv_rhs =>
      rw [Matrix.vecL2NormSq_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, dotProduct_comm]
  have hG_inj : Function.Injective G.mulVec := by
    intro v₁ v₂ hv
    have hsub : G.mulVec (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    have hdot : dotProduct (v₁ - v₂) (G.mulVec (v₁ - v₂)) = 0 := by
      rw [hsub, dotProduct_zero]
    rw [hquad_of] at hdot
    have hv0 : Ψ_S.mulVec (v₁ - v₂) = 0 := (Matrix.vecL2NormSq_eq_zero_iff).mp hdot
    have hdiff : v₁ - v₂ = 0 := hmul_inj_ℝ (hv0.trans (Matrix.mulVec_zero Ψ_S).symm)
    exact sub_eq_zero.mp hdiff
  have hG_pd : G.PosDef :=
    Matrix.posDef_iff_posSemidef_and_mulVec_injective.mpr ⟨hG_psd, hG_inj⟩
  have hEig_pos : ∀ k : S, 0 < hG_herm.eigenvalues k :=
    hG_herm.posDef_iff_eigenvalues_pos.mp hG_pd
  have hdet_prod : G.det = ∏ k : S, hG_herm.eigenvalues k :=
    hG_herm.det_eq_prod_eigenvalues
  have hdet_ge_one : (1 : ℝ) ≤ G.det := by
    have hdet_pos : 0 < G.det := by
      rw [hdet_prod]
      exact Finset.prod_pos fun k _ ↦ hEig_pos k
    have hdet_eq : G.det = (G_ℤ.det : ℝ) := by
      rw [← hG_cast]
      exact (RingHom.map_det (Int.castRingHom ℝ) G_ℤ).symm
    rw [hdet_eq] at hdet_pos ⊢
    have hdet_int_pos : (0 : ℤ) < G_ℤ.det := Int.cast_pos.mp hdet_pos
    exact_mod_cast (by omega : (1 : ℤ) ≤ G_ℤ.det)
  have hG_entry : ∀ a b : S, ‖G a b‖ ≤ (M : ℝ) * (P : ℝ) ^ 2 := by
    intro a b
    rw [Real.norm_eq_abs]
    have hab : G a b = ∑ i : Fin M, (Ψ i a.1 : ℝ) * (Ψ i b.1 : ℝ) := by
      simp [G, Ψ_S, Ψ_S_ℤ, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hab]
    calc |∑ i : Fin M, (Ψ i a.1 : ℝ) * (Ψ i b.1 : ℝ)|
        ≤ ∑ i : Fin M, |(Ψ i a.1 : ℝ) * (Ψ i b.1 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin M, (P : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          have ha : |(Ψ i a.1 : ℝ)| ≤ (P : ℝ) := by
            have hcast : ((Ψ i a.1).natAbs : ℝ) ≤ (P : ℝ) :=
              Nat.cast_le.mpr (natAbs_le_maxEntryAbs Ψ i a.1)
            rwa [Nat.cast_natAbs, Int.cast_abs] at hcast
          have hb : |(Ψ i b.1 : ℝ)| ≤ (P : ℝ) := by
            have hcast : ((Ψ i b.1).natAbs : ℝ) ≤ (P : ℝ) :=
              Nat.cast_le.mpr (natAbs_le_maxEntryAbs Ψ i b.1)
            rwa [Nat.cast_natAbs, Int.cast_abs] at hcast
          calc |(Ψ i a.1 : ℝ)| * |(Ψ i b.1 : ℝ)|
              ≤ (P : ℝ) * (P : ℝ) := mul_le_mul ha hb (abs_nonneg _) (Nat.cast_nonneg _)
            _ = (P : ℝ) ^ 2 := (sq _).symm
      _ = (M : ℝ) * (P : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hEig_le : ∀ k : S, hG_herm.eigenvalues k ≤ (K : ℝ) * (M : ℝ) * (P : ℝ) ^ 2 := by
    intro k
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card S))
    have hidx : hG_herm.eigenvalues k = hG_herm.eigenvalues₀ (e.symm k) := by
      rw [← hG_herm.eigenvalues_apply_equivOfCardEq (e.symm k), Equiv.apply_symm_apply]
    rw [hidx]
    have habs := hG_herm.abs_eigenvalues₀_le_of_entry_le hG_entry (e.symm k)
    have hcardS : (Fintype.card S : ℝ) = (K : ℝ) := by
      rw [Fintype.card_coe, hScard]
    rw [hcardS, ← mul_assoc] at habs
    exact (le_abs_self _).trans habs
  have hEig_lower : ∀ k₀ : S,
      (1 : ℝ) ≤ hG_herm.eigenvalues k₀ * (((K : ℝ) * (M : ℝ) * (P : ℝ) ^ 2) ^ (K - 1)) := by
    intro k₀
    have hprod_split :
        ∏ k : S, hG_herm.eigenvalues k =
          hG_herm.eigenvalues k₀ * ∏ k ∈ Finset.univ.erase k₀, hG_herm.eigenvalues k :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)).symm
    have herase_card : (Finset.univ.erase k₀).card = K - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_coe, hScard]
    have hprod_le :
        ∏ k ∈ Finset.univ.erase k₀, hG_herm.eigenvalues k ≤
          ((K : ℝ) * (M : ℝ) * (P : ℝ) ^ 2) ^ (K - 1) := by
      have hgen : ∀ s : Finset S,
          ∏ k ∈ s, hG_herm.eigenvalues k ≤ ((K : ℝ) * (M : ℝ) * (P : ℝ) ^ 2) ^ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (hEig_le a) ih
            (Finset.prod_nonneg fun k _ ↦ le_of_lt (hEig_pos k)) (by positivity)
      simpa only [herase_card] using hgen (Finset.univ.erase k₀)
    calc (1 : ℝ) ≤ G.det := hdet_ge_one
      _ = hG_herm.eigenvalues k₀ * ∏ k ∈ Finset.univ.erase k₀, hG_herm.eigenvalues k := by
          rw [hdet_prod, hprod_split]
      _ ≤ hG_herm.eigenvalues k₀ * (((K : ℝ) * (M : ℝ) * (P : ℝ) ^ 2) ^ (K - 1)) :=
          mul_le_mul_of_nonneg_left hprod_le (le_of_lt (hEig_pos k₀))
  let B_const : ℝ := ((K : ℝ) * (M : ℝ) * (P : ℝ) ^ 2) ^ (K - 1)
  have hB_pos : 0 < B_const := by
    have hne : Nonempty S := (Finset.card_pos.mp (by omega : 0 < S.card)).to_subtype
    obtain ⟨k₀⟩ := hne
    have h1 := hEig_lower k₀
    have hk0 := hEig_pos k₀
    nlinarith
  have hrayleigh := mul_vecL2NormSq_le_dotProduct_mulVec_of_le_eigenvalues hG_herm
    (c := 1 / B_const) (fun k ↦ by
      rw [div_le_iff₀ hB_pos]
      exact hEig_lower k) y
  rw [hquad_of y, one_div_mul_eq_div, div_le_iff₀' hB_pos] at hrayleigh
  exact hrayleigh

/-! ### Section 4: Coarse Power-of-Two Bound and Direction (ii) -/

/-- Coarse exponent `5 * M * N * B` for `δ = 1 - 2 ^ (-5 * M * N * B)` in Theorem 4
(`\label{thm.rip}`, line 159). -/
def ripDeltaExp (M N B : ℕ) : ℕ :=
  5 * M * N * B

/-- Definitional unfolding of `ripDeltaExp`. -/
lemma ripDeltaExp_def (M N B : ℕ) :
    ripDeltaExp M N B = 5 * M * N * B := rfl

/-- Rational distortion parameter `δ = 1 - 2 ^ (-5 * M * N * B) ∈ (0, 1)` in Theorem 4
(`\label{thm.rip}`, line 162). -/
def ripDeltaRat (M N B : ℕ) : ℚ :=
  1 - 1 / ((2 ^ ripDeltaExp M N B : ℕ) : ℚ)

/-- Definitional unfolding of `ripDeltaRat`. -/
lemma ripDeltaRat_def (M N B : ℕ) :
    ripDeltaRat M N B = 1 - 1 / ((2 ^ ripDeltaExp M N B : ℕ) : ℚ) := rfl

/-- Coarse power-of-two upper bound (line 159 of `rip_np_hard.tex`):
`C ^ 2 * (K * M * P ^ 2) ^ (K - 1) ≤ 2 ^ (5 * M * N * B)` whenever `1 ≤ K ≤ M`, `K ≤ N`,
`1 ≤ B`, and `P ≤ 2 ^ B`. -/
theorem dyadicScale_sq_mul_gram_bound_le_pow {M N K P B : ℕ}
    (hK1 : 1 ≤ K) (hKM : K ≤ M) (hKN : K ≤ N) (hB : 1 ≤ B) (hP : P ≤ 2 ^ B) :
    dyadicScale M N P ^ 2 * (K * M * P ^ 2) ^ (K - 1) ≤ 2 ^ ripDeltaExp M N B := by
  have hM1 : 1 ≤ M := hK1.trans hKM
  have hN1 : 1 ≤ N := hK1.trans hKN
  have hC_exp := two_mul_dyadicScaleExp_le M N hP
  have hC_sq : dyadicScale M N P ^ 2 ≤ 2 ^ (M + N + 2 * B + 1) := by
    calc dyadicScale M N P ^ 2 = 2 ^ (2 * dyadicScaleExp M N P) := by
          dsimp [dyadicScale]; rw [← pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ (M + N + 2 * B + 1) := Nat.pow_le_pow_right (by decide) hC_exp
  have hKle : K ≤ 2 ^ M := hKM.trans (le_of_lt Nat.lt_two_pow_self)
  have hMle : M ≤ 2 ^ M := le_of_lt Nat.lt_two_pow_self
  have hP2 : P ^ 2 ≤ 2 ^ (2 * B) := by
    calc P ^ 2 ≤ (2 ^ B) ^ 2 := Nat.pow_le_pow_left hP 2
      _ = 2 ^ (2 * B) := by rw [← pow_mul, Nat.mul_comm]
  have hbase : K * M * P ^ 2 ≤ 2 ^ (2 * M + 2 * B) := by
    calc K * M * P ^ 2 ≤ 2 ^ M * 2 ^ M * 2 ^ (2 * B) :=
          Nat.mul_le_mul (Nat.mul_le_mul hKle hMle) hP2
      _ = 2 ^ (M + M + 2 * B) := by rw [← pow_add, ← pow_add]
      _ = 2 ^ (2 * M + 2 * B) := by ring_nf
  have hgram : (K * M * P ^ 2) ^ (K - 1) ≤ 2 ^ ((2 * M + 2 * B) * (K - 1)) := by
    calc (K * M * P ^ 2) ^ (K - 1) ≤ (2 ^ (2 * M + 2 * B)) ^ (K - 1) :=
          Nat.pow_le_pow_left hbase (K - 1)
      _ = 2 ^ ((2 * M + 2 * B) * (K - 1)) := by rw [← pow_mul]
  have hexp_le : M + N + 2 * B + 1 + (2 * M + 2 * B) * (K - 1) ≤ ripDeltaExp M N B := by
    dsimp [ripDeltaExp]
    have hKsub : K - 1 + 1 = K := Nat.sub_add_cancel hK1
    have hMK : M * K ≤ M * N * B := by
      calc M * K ≤ M * N := Nat.mul_le_mul_left M hKN
        _ = M * N * 1 := (mul_one _).symm
        _ ≤ M * N * B := Nat.mul_le_mul_left (M * N) hB
    have hBK : B * K ≤ M * N * B := by
      calc B * K ≤ B * M := Nat.mul_le_mul_left B hKM
        _ = M * B * 1 := by ring
        _ ≤ M * B * N := Nat.mul_le_mul_left (M * B) hN1
        _ = M * N * B := by ring
    have hN_le : N ≤ M * N * B := by
      calc N = 1 * N * 1 := by ring
        _ ≤ M * N * B := Nat.mul_le_mul (Nat.mul_le_mul_right N hM1) hB
    zify [hK1] at *
    nlinarith
  calc dyadicScale M N P ^ 2 * (K * M * P ^ 2) ^ (K - 1)
      ≤ 2 ^ (M + N + 2 * B + 1) * 2 ^ ((2 * M + 2 * B) * (K - 1)) :=
        Nat.mul_le_mul hC_sq hgram
    _ = 2 ^ (M + N + 2 * B + 1 + (2 * M + 2 * B) * (K - 1)) := by rw [← pow_add]
    _ ≤ 2 ^ ripDeltaExp M N B := Nat.pow_le_pow_right (by decide) hexp_le

/-- Direction (ii) of Theorem 4 (`\label{thm.rip}`, lines 142--162): if `1 ≤ I.K`, `I.K ≤ I.N`,
`I ∉ sparkLanguage`, `1 ≤ B`, and `maxEntryAbs I.Ψ ≤ 2 ^ B`, then `scaledMatrixReal I`
satisfies `(I.K, ripDeltaRat I.M I.N B)`-RIP. -/
theorem scaledMatrixReal_isRestrictedIsometry_of_not_mem_sparkLanguage {I : SparkInstance}
    (hK1 : 1 ≤ I.K) (hKN : I.K ≤ I.N) (hnot : I ∉ sparkLanguage) {B : ℕ}
    (hB : 1 ≤ B) (hP : maxEntryAbs I.Ψ ≤ 2 ^ B) :
    (scaledMatrixReal I).IsRestrictedIsometry I.K (ripDeltaRat I.M I.N B : ℝ) := by
  classical
  have hKM : I.K ≤ I.M := by
    by_contra hlt
    have hMN : I.M < I.N := by omega
    have hspark := Matrix.spark_le_card_add_one (I.Ψ.map (Int.cast : ℤ → ℚ))
      (by simpa only [Fintype.card_fin] using hMN)
    have hle : (I.Ψ.map (Int.cast : ℤ → ℚ)).spark ≤ (I.K : ℕ∞) := by
      refine hspark.trans ?_
      rw [Fintype.card_fin]
      exact_mod_cast (by omega : I.M + 1 ≤ I.K)
    exact hnot ((mem_sparkLanguage_iff_spark_le hK1 hKN).mpr hle)
  have hδ_nonneg : 0 ≤ (ripDeltaRat I.M I.N B : ℝ) := by
    have hcast2 :
        (((2 ^ ripDeltaExp I.M I.N B : ℕ) : ℚ) : ℝ) = (2 : ℝ) ^ ripDeltaExp I.M I.N B := by
      norm_cast
    simp only [ripDeltaRat, Rat.cast_sub, Rat.cast_one, Rat.cast_div, hcast2, sub_nonneg]
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
  rw [Matrix.isRestrictedIsometry_iff]
  refine ⟨hδ_nonneg, fun x hx ↦ ⟨?_, scaledMatrixReal_vecL2NormSq_mulVec_le I hδ_nonneg x⟩⟩
  let S₀ : Finset (Fin I.N) := Finset.univ.filter fun j ↦ x j ≠ 0
  have hS₀_card : S₀.card ≤ I.K := by
    rcases hx with ⟨T, hTcard, hT⟩
    refine (Finset.card_le_card fun j hj ↦ ?_).trans hTcard
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hjT
    exact hj (hT j hjT)
  obtain ⟨S, hS₀S, hScard⟩ :=
    Finset.exists_superset_card_eq hS₀_card (by rw [Fintype.card_fin]; exact hKN)
  have hli : LinearIndependent ℚ (fun j : S ↦ (I.Ψ.map (Int.cast : ℤ → ℚ)).col j.1) := by
    by_contra hdep
    exact hnot ⟨hK1, S, hScard, hdep⟩
  let y : S → ℝ := fun j ↦ x j.1
  let P : ℕ := maxEntryAbs I.Ψ
  let C : ℕ := dyadicScale I.M I.N P
  have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (one_le_dyadicScale I.M I.N P)
  have hCsq_pos : (0 : ℝ) < (C : ℝ) ^ 2 := sq_pos_of_pos hCpos
  have hx_norm : Matrix.vecL2NormSq x = Matrix.vecL2NormSq y := by
    rw [Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def]
    have hsub : ∑ j : Fin I.N, (x j) ^ 2 = ∑ j ∈ S, (x j) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
      have hx0 : x j = 0 := by
        by_contra hne
        exact hjS (hS₀S (by simp [S₀, hne]))
      simp [hx0]
    rw [hsub, ← Finset.sum_coe_sort S fun j ↦ (x j) ^ 2]
  have hAx_norm :
      Matrix.vecL2NormSq ((scaledMatrixReal I).mulVec x) =
        (1 / (C : ℝ) ^ 2) *
          Matrix.vecL2NormSq
            (((I.Ψ.map (Int.cast : ℤ → ℝ)).submatrix id Subtype.val).mulVec y) := by
    rw [Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : ((scaledMatrixReal I).mulVec x) i =
        (1 / (C : ℝ)) *
          ((((I.Ψ.map (Int.cast : ℤ → ℝ)).submatrix id Subtype.val).mulVec y) i) := by
      simp only [scaledMatrixReal, P, C, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, y, mul_assoc, ← Finset.mul_sum]
      congr 1
      have hsub : ∑ j : Fin I.N, (I.Ψ i j : ℝ) * x j = ∑ j ∈ S, (I.Ψ i j : ℝ) * x j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
        have hx0 : x j = 0 := by
          by_contra hne
          exact hjS (hS₀S (by simp [S₀, hne]))
        simp [hx0]
      rw [hsub, ← Finset.sum_coe_sort S fun j ↦ (I.Ψ i j : ℝ) * x j]
    rw [hrow, mul_pow, one_div_pow]
  have hgram := gram_min_eigenvalue_ge_of_linearIndependent I.Ψ hK1 hScard hli y
  have hcoarse_nat := dyadicScale_sq_mul_gram_bound_le_pow hK1 hKM hKN hB hP
  have hcoarse_real :
      (C : ℝ) ^ 2 * (((I.K : ℝ) * (I.M : ℝ) * (P : ℝ) ^ 2) ^ (I.K - 1)) ≤
        (2 : ℝ) ^ ripDeltaExp I.M I.N B := by
    have hc : (((C ^ 2 * (I.K * I.M * P ^ 2) ^ (I.K - 1) : ℕ) : ℝ)) ≤
        ((2 ^ ripDeltaExp I.M I.N B : ℕ) : ℝ) := Nat.cast_le.mpr hcoarse_nat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
  have h1sub :
      (1 - (ripDeltaRat I.M I.N B : ℝ)) = 1 / ((2 : ℝ) ^ ripDeltaExp I.M I.N B) := by
    have hcast2 :
        (((2 ^ ripDeltaExp I.M I.N B : ℕ) : ℚ) : ℝ) = (2 : ℝ) ^ ripDeltaExp I.M I.N B := by
      norm_cast
    simp only [ripDeltaRat, Rat.cast_sub, Rat.cast_one, Rat.cast_div, hcast2, sub_sub_cancel]
  rw [h1sub, hx_norm, hAx_norm]
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ ripDeltaExp I.M I.N B := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h2pow_pos, one_mul, one_div_mul_eq_div,
    div_mul_eq_mul_div, le_div_iff₀' hCsq_pos, mul_comm ((C : ℝ) ^ 2)]
  calc Matrix.vecL2NormSq y * (C : ℝ) ^ 2
      ≤ (((I.K : ℝ) * (I.M : ℝ) * (P : ℝ) ^ 2) ^ (I.K - 1)) *
          Matrix.vecL2NormSq
            (((I.Ψ.map (Int.cast : ℤ → ℝ)).submatrix id Subtype.val).mulVec y) *
          (C : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hgram (le_of_lt hCsq_pos)
    _ = ((C : ℝ) ^ 2 * (((I.K : ℝ) * (I.M : ℝ) * (P : ℝ) ^ 2) ^ (I.K - 1))) *
          Matrix.vecL2NormSq
            (((I.Ψ.map (Int.cast : ℤ → ℝ)).submatrix id Subtype.val).mulVec y) := by
        ring
    _ ≤ (2 : ℝ) ^ ripDeltaExp I.M I.N B *
          Matrix.vecL2NormSq
            (((I.Ψ.map (Int.cast : ℤ → ℝ)).submatrix id Subtype.val).mulVec y) :=
        mul_le_mul_of_nonneg_right hcoarse_real (Matrix.vecL2NormSq_nonneg _)
    _ = Matrix.vecL2NormSq
          (((I.Ψ.map (Int.cast : ℤ → ℝ)).submatrix id Subtype.val).mulVec y) *
          (2 : ℝ) ^ ripDeltaExp I.M I.N B :=
        mul_comm _ _

end Papers.arxiv_1204_1580
