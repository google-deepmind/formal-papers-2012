module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasturi Varadarajan, Xin Xiao, "On the
   Sensitivity of Shape Fitting Problems", arXiv:1209.4893, https://arxiv.org/abs/1209.4893.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_1209_4893.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Integer-Grid Geometry, Gram Determinants, and Dyadic Band Bounds

This module provides the geometric and linear-algebraic foundations for Theorem 2(b) and
Theorem 12 of Varadarajan and Xiao, *On the Sensitivity of Shape Fitting Problems*
(`arXiv:1209.4893`, `main.tex:268-270, 669-679`):

1. **Bounded integer coordinates (`HasIntCoordsBounded`)**: points in $\mathbb{Z}^d$ whose
   coordinates have magnitude at most $B$.
2. **Gram-determinant height identity (`det_gramMatrix_cons`) and Hadamard bound
   (`det_gramMatrix_le_prod_norm_sq`)**: $\det G(v, u_0, \dots, u_{s - 1}) =
   \|P_{\mathrm{span}(u)^\perp}(v)\|_2^2 \cdot \det G(u)$ and $\det G(u) \le \prod_i \|u_i\|_2^2$.
3. **Dimension-free integer height lower bound (`infDist_affineSpan_ge_of_intCoords`)**: if
   $q, p_0, \dots, p_r \in \mathbb{Z}^d$ are affinely independent with coordinates in $[-B, B]$
   ($B \ge 1$), then $\mathrm{dist}(q, \mathrm{aff}(p_0, \dots, p_r)) \ge
   (2 B \sqrt{r + 1})^{-r}$, independent of the ambient dimension $d$.
4. **Dimension-free `OPT` lower bound (`opt_lower_bound_of_intCoords`)**: if an optimal
   $(j, k)$-projective shape $F^*$ for $P \subset [-B, B]^d \cap \mathbb{Z}^d$ has positive cost,
   then $\mathrm{OPT}^{1/z} \ge ((j + 2) (2 B \sqrt{j + 2})^{j + 1})^{-1}$, independent of $d$.
5. **Dyadic bucket counting (`card_dyadic_buckets_le_of_no_gap`)**: any finite set of positive
   reals with no $(m + 1)$-element chain of ratios $> K$ occupies at most
   $m (\lceil \log_2 K \rceil + 2)$ dyadic shells $\lfloor \log_2 x \rfloor$.
6. **Cramer dyadic-band bound (`card_dyadic_buckets_le_of_linearMap_intCoords`)**: for any linear
   map $v : \mathbb{R}^m \to E$ into a normed space $E$ and any finite set of integer vectors in
   $[-B, B]^m \cap \mathbb{Z}^m$, the nonzero norms $\|v(x)\|$ occupy at most
   $m (\lceil \log_2 (m \cdot m! \cdot B^m + 2) \rceil + 2)$ dyadic shells.
-/

namespace Papers.arxiv_1209_4893

open scoped InnerProductSpace Matrix

public section

/-! ### Bounded Integer Coordinates -/

section IntCoords

/-- A point `p ∈ ℝ^d` has integer coordinates of magnitude at most `B`. -/
def HasIntCoordsBounded {d : ℕ} (B : ℝ) (p : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d, ∃ m : ℤ, p.ofLp i = (m : ℝ) ∧ |(m : ℝ)| ≤ B

/-- Characterization of `HasIntCoordsBounded`. -/
lemma hasIntCoordsBounded_iff {d : ℕ} {B : ℝ} {p : EuclideanSpace ℝ (Fin d)} :
    HasIntCoordsBounded B p ↔ ∀ i : Fin d, ∃ m : ℤ, p.ofLp i = (m : ℝ) ∧ |(m : ℝ)| ≤ B :=
  Iff.rfl

/-- Monotonicity of `HasIntCoordsBounded` in the bound `B`. -/
lemma HasIntCoordsBounded.mono {d : ℕ} {B₁ B₂ : ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hp : HasIntCoordsBounded B₁ p) (hB : B₁ ≤ B₂) : HasIntCoordsBounded B₂ p := fun i ↦ by
  rcases hp i with ⟨m, hm, hle⟩
  exact ⟨m, hm, hle.trans hB⟩

/-- Difference of two points with integer coordinates bounded by `B` has integer coordinates
bounded by `2 * B`. -/
lemma HasIntCoordsBounded.sub {d : ℕ} {B : ℝ} {p q : EuclideanSpace ℝ (Fin d)}
    (hp : HasIntCoordsBounded B p) (hq : HasIntCoordsBounded B q) :
    HasIntCoordsBounded (2 * B) (p - q) := fun i ↦ by
  rcases hp i with ⟨m₁, hm₁, hle₁⟩
  rcases hq i with ⟨m₂, hm₂, hle₂⟩
  refine ⟨m₁ - m₂, ?_, ?_⟩
  · change p.ofLp i - q.ofLp i = ((m₁ - m₂ : ℤ) : ℝ)
    rw [hm₁, hm₂, Int.cast_sub]
  · rw [Int.cast_sub]
    calc |(m₁ : ℝ) - (m₂ : ℝ)| ≤ |(m₁ : ℝ)| + |(m₂ : ℝ)| := abs_sub _ _
      _ ≤ B + B := add_le_add hle₁ hle₂
      _ = 2 * B := by ring

/-- Norm bound for a point with integer coordinates bounded by `B ≥ 0`:
`‖p‖ ≤ B * Real.sqrt d`. -/
lemma HasIntCoordsBounded.norm_le {d : ℕ} {B : ℝ} (hB : 0 ≤ B) {p : EuclideanSpace ℝ (Fin d)}
    (hp : HasIntCoordsBounded B p) : ‖p‖ ≤ B * Real.sqrt (d : ℝ) := by
  have hsq : ‖p‖ ^ 2 ≤ (B * Real.sqrt (d : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖p.ofLp i‖ ^ 2
        ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rcases hp i with ⟨m, hm, hle⟩
          rw [hm, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = (d : ℝ) * B ^ 2 := by simp
      _ = B ^ 2 * (d : ℝ) := by ring
  nlinarith [norm_nonneg p, mul_nonneg hB (Real.sqrt_nonneg (d : ℝ))]

end IntCoords

/-! ### Gram Determinant Identity and Hadamard Inequality -/

section GramDeterminant

/-- The Gram matrix `G_{i, j} = ⟪u i, u j⟫_ℝ` of a tuple of vectors in `ℝ^d`. -/
noncomputable def gramMatrix {d s : ℕ} (u : Fin s → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j ↦ ⟪u i, u j⟫_ℝ

/-- Formula for entries of `gramMatrix`. -/
lemma gramMatrix_apply {d s : ℕ} (u : Fin s → EuclideanSpace ℝ (Fin d)) (i j : Fin s) :
    gramMatrix u i j = ⟪u i, u j⟫_ℝ := by
  rfl

/-- **Gram-determinant height identity**: prepending `v` to `u` multiplies `det (gramMatrix u)`
by `‖P_{span(u)ᗮ}(v)‖^2`. -/
theorem det_gramMatrix_cons {d s : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (u : Fin s → EuclideanSpace ℝ (Fin d)) :
    (gramMatrix (Fin.cons v u)).det =
      ‖(Submodule.span ℝ (Set.range u))ᗮ.orthogonalProjectionOnto v‖ ^ 2 *
        (gramMatrix u).det := by
  classical
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range u)
  let w : EuclideanSpace ℝ (Fin d) := (S.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin d))
  let q : EuclideanSpace ℝ (Fin d) := (Sᗮ.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin d))
  have hv_decomp : v = w + q :=
    (Submodule.starProjection_add_starProjection_orthogonal (K := S) v).symm
  have hw_mem : w ∈ S := (S.orthogonalProjectionOnto v).2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw_mem
  let L : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
    Matrix.of fun i j ↦
      if i = j then 1 else if i = 0 then Fin.cases 0 (fun l ↦ -c l) j else 0
  have hL_tri : L.BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hi0 : i ≠ 0 := by
      intro h0; subst h0; exact (Fin.zero_le j).not_gt hij
    simp [L, hne, hi0]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hL_tri]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L]
  let z : Fin (s + 1) → EuclideanSpace ℝ (Fin d) := Fin.cons q u
  have hL_vec : ∀ a : Fin (s + 1),
      ∑ r : Fin (s + 1), L a r • (Fin.cons v u) r = z a := by
    intro a
    cases a using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ]
      have h00 : L 0 0 = 1 := by simp [L]
      have h0s : ∀ j : Fin s, L 0 j.succ = -c j := fun j ↦ by
        simp [L, (Fin.succ_ne_zero j).symm]
      simp only [Fin.cons_zero, Fin.cons_succ, h00, one_smul, h0s, neg_smul, Finset.sum_neg_distrib,
        hc, z]
      rw [hv_decomp]
      abel
    | succ i =>
      rw [Finset.sum_eq_single i.succ]
      · have hii : L i.succ i.succ = 1 := by simp [L]
        simp [hii, z]
      · intro r _ hne
        have hr : L i.succ r = 0 := by simp [L, hne.symm, Fin.succ_ne_zero i]
        rw [hr, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
  let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := L * gramMatrix (Fin.cons v u) * Lᵀ
  have hM_det : M.det = (gramMatrix (Fin.cons v u)).det := by
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one]
  have hM_entry : ∀ a b : Fin (s + 1), M a b = ⟪z a, z b⟫_ℝ := fun a b ↦ by
    rw [← hL_vec a, ← hL_vec b, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, gramMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  rw [← hM_det, Matrix.det_succ_row_zero M, Fin.sum_univ_succ]
  have hrest : ∑ j : Fin s, (-1 : ℝ) ^ (j.succ : ℕ) * M 0 j.succ *
      (M.submatrix Fin.succ j.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0j : M 0 j.succ = 0 := by
      rw [hM_entry 0 j.succ]
      simp only [z, Fin.cons_zero, Fin.cons_succ]
      exact Submodule.inner_left_of_mem_orthogonal (K := S) (Submodule.subset_span ⟨j, rfl⟩)
        (Sᗮ.orthogonalProjectionOnto v).2
    rw [h0j, mul_zero, zero_mul]
  rw [hrest, add_zero]
  have hM00 : M 0 0 = ‖q‖ ^ 2 := by
    rw [hM_entry 0 0]
    simp only [z, Fin.cons_zero, real_inner_self_eq_norm_sq]
  have hsub : M.submatrix Fin.succ (0 : Fin (s + 1)).succAbove = gramMatrix u := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hM_entry, z, Fin.cons_succ,
      gramMatrix_apply]
  rw [hM00, hsub, Fin.val_zero, pow_zero, one_mul]
  rfl

/-- Nonnegativity and Hadamard's upper bound for the Gram determinant:
`0 ≤ det (gramMatrix u) ≤ ∏ i, ‖u i‖^2`. -/
theorem det_gramMatrix_nonneg_and_le_prod {d s : ℕ} (u : Fin s → EuclideanSpace ℝ (Fin d)) :
    0 ≤ (gramMatrix u).det ∧ (gramMatrix u).det ≤ ∏ i : Fin s, ‖u i‖ ^ 2 := by
  induction s with
  | zero =>
    have h1 : (gramMatrix u).det = 1 := Matrix.det_isEmpty
    simp [h1]
  | succ m ih =>
    have hcons : Fin.cons (u 0) (u ∘ Fin.succ) = u := Fin.cons_self_tail u
    rw [← hcons, det_gramMatrix_cons]
    obtain ⟨hnn, hle⟩ := ih (u ∘ Fin.succ)
    set S := Submodule.span ℝ (Set.range (u ∘ Fin.succ))
    have hproj_sq : ‖Sᗮ.orthogonalProjectionOnto (u 0)‖ ^ 2 ≤ ‖u 0‖ ^ 2 := by
      have hdecomp : u 0 = (S.orthogonalProjectionOnto (u 0) : EuclideanSpace ℝ (Fin d)) +
          (Sᗮ.orthogonalProjectionOnto (u 0) : EuclideanSpace ℝ (Fin d)) :=
        (Submodule.starProjection_add_starProjection_orthogonal (K := S) (u 0)).symm
      have horth : ⟪(S.orthogonalProjectionOnto (u 0) : EuclideanSpace ℝ (Fin d)),
          (Sᗮ.orthogonalProjectionOnto (u 0) : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (K := S) (S.orthogonalProjectionOnto (u 0)).2
          (Sᗮ.orthogonalProjectionOnto (u 0)).2
      have hsq : ‖u 0‖ ^ 2 = ‖(S.orthogonalProjectionOnto (u 0) : EuclideanSpace ℝ (Fin d))‖ ^ 2 +
          ‖(Sᗮ.orthogonalProjectionOnto (u 0) : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
        conv_lhs => rw [hdecomp]
        rw [norm_add_sq_real, horth, mul_zero, add_zero]
      change ‖(Sᗮ.orthogonalProjectionOnto (u 0) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ ‖u 0‖ ^ 2
      linarith [sq_nonneg ‖(S.orthogonalProjectionOnto (u 0) : EuclideanSpace ℝ (Fin d))‖]
    refine ⟨mul_nonneg (sq_nonneg _) hnn, ?_⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact mul_le_mul hproj_sq hle hnn (sq_nonneg _)

/-- Positive definiteness of the Gram determinant for linearly independent vectors:
`LinearIndependent ℝ u → 0 < det (gramMatrix u)`. -/
theorem det_gramMatrix_pos_of_linearIndependent {d s : ℕ}
    {u : Fin s → EuclideanSpace ℝ (Fin d)} (hu : LinearIndependent ℝ u) :
    0 < (gramMatrix u).det := by
  induction s with
  | zero =>
    have h1 : (gramMatrix u).det = 1 := Matrix.det_isEmpty
    linarith
  | succ m ih =>
    have hcons : Fin.cons (u 0) (u ∘ Fin.succ) = u := Fin.cons_self_tail u
    rw [← hcons, det_gramMatrix_cons]
    have htail : LinearIndependent ℝ (u ∘ Fin.succ) := hu.comp Fin.succ (Fin.succ_injective m)
    have hpos_tail := ih htail
    set S := Submodule.span ℝ (Set.range (u ∘ Fin.succ))
    have hnotmem : u 0 ∉ S := by
      intro hmem
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
      let cf : Fin (m + 1) → ℝ := Fin.cons (-1 : ℝ) c
      have hzero : ∑ i : Fin (m + 1), cf i • u i = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [cf, Fin.cons_zero, Fin.cons_succ, neg_one_smul]
        change -u 0 + ∑ i : Fin m, c i • (u ∘ Fin.succ) i = 0
        rw [hc, neg_add_cancel]
      have hcoeff := Fintype.linearIndependent_iff.mp hu cf hzero 0
      simp [cf] at hcoeff
    have hproj_ne : Sᗮ.orthogonalProjectionOnto (u 0) ≠ 0 := by
      intro h0
      have hdecomp : u 0 = (S.orthogonalProjectionOnto (u 0) : EuclideanSpace ℝ (Fin d)) +
          (Sᗮ.orthogonalProjectionOnto (u 0) : EuclideanSpace ℝ (Fin d)) :=
        (Submodule.starProjection_add_starProjection_orthogonal (K := S) (u 0)).symm
      have hq0 : (Sᗮ.orthogonalProjectionOnto (u 0) : EuclideanSpace ℝ (Fin d)) = 0 := by
        rw [h0]; rfl
      rw [hq0, add_zero] at hdecomp
      exact hnotmem (hdecomp ▸ (S.orthogonalProjectionOnto (u 0)).2)
    have hnorm_pos : 0 < ‖Sᗮ.orthogonalProjectionOnto (u 0)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hproj_ne)
    exact mul_pos hnorm_pos hpos_tail

/-- The Gram determinant of integer vectors is an integer, hence `≥ 1` whenever it is positive. -/
theorem one_le_det_gramMatrix_of_int {d s : ℕ} {u : Fin s → EuclideanSpace ℝ (Fin d)}
    (hu_li : LinearIndependent ℝ u)
    (hu_int : ∀ i l, ∃ m : ℤ, (u i).ofLp l = (m : ℝ)) :
    1 ≤ (gramMatrix u).det := by
  choose c hc using hu_int
  let Gz : Matrix (Fin s) (Fin s) ℤ := Matrix.of fun i j ↦ ∑ l : Fin d, c i l * c j l
  have hcast : Gz.map (Int.castRingHom ℝ) = gramMatrix u := by
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, Gz, Matrix.of_apply, Int.cast_sum,
      Int.cast_mul, gramMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      star_trivial]
    refine Finset.sum_congr rfl fun l _ ↦ by rw [hc i l, hc j l, mul_comm]
  have hdet_eq : (gramMatrix u).det = (Gz.det : ℝ) := by
    rw [← hcast]
    exact (RingHom.map_det (Int.castRingHom ℝ) Gz).symm
  have hpos : (0 : ℝ) < (Gz.det : ℝ) := hdet_eq ▸ det_gramMatrix_pos_of_linearIndependent hu_li
  have hpos_z : (0 : ℤ) < Gz.det := Int.cast_pos.mp hpos
  rw [hdet_eq]
  exact_mod_cast (Int.add_one_le_iff.mpr hpos_z)

end GramDeterminant

/-! ### Dimension-Free Integer Height and `OPT` Lower Bounds -/

section DimensionFreeBounds

/-- Any `s` linearly independent vectors in `ℝ^d` admit `s` distinct coordinates on which the
coordinate projection preserves linear independence. -/
lemma exists_coords_linearIndependent {d s : ℕ} {v : Fin s → EuclideanSpace ℝ (Fin d)}
    (hv : LinearIndependent ℝ v) :
    ∃ coords : Fin s → Fin d, Function.Injective coords ∧
      LinearIndependent ℝ (fun i : Fin s ↦
        (WithLp.toLp 2 (fun t : Fin s ↦ (v i).ofLp (coords t)) : EuclideanSpace ℝ (Fin s))) := by
  classical
  let col (l : Fin d) : EuclideanSpace ℝ (Fin s) := WithLp.toLp 2 fun i ↦ (v i).ofLp l
  let C : Submodule ℝ (EuclideanSpace ℝ (Fin s)) := Submodule.span ℝ (Set.range col)
  have hC_top : C = ⊤ := by
    have hC_orth : Cᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have hsum0 : ∑ i : Fin s, w.ofLp i • v i = 0 := by
        ext l
        have hwl : ⟪w, col l⟫_ℝ = 0 :=
          Submodule.inner_left_of_mem_orthogonal (K := C) (Submodule.subset_span ⟨l, rfl⟩) hw
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hwl
        simp only [dotProduct, star_trivial, col] at hwl
        simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, mul_comm] using hwl
      ext i
      exact Fintype.linearIndependent_iff.mp hv (fun j ↦ w.ofLp j) hsum0 i
    rw [Submodule.eq_top_iff']
    intro x
    have hdecomp : x = (C.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin s)) +
        (Cᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin s)) :=
      (Submodule.starProjection_add_starProjection_orthogonal (K := C) x).symm
    have hq0 : (Cᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin s)) = 0 := by
      have hmem : (Cᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin s)) ∈
          (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin s))) :=
        hC_orth ▸ (Cᗮ.orthogonalProjectionOnto x).2
      exact (Submodule.mem_bot ℝ).mp hmem
    rw [hq0, add_zero] at hdecomp
    exact hdecomp ▸ (C.orthogonalProjectionOnto x).2
  obtain ⟨S, hS_sub, hS_span, hS_li⟩ := exists_linearIndependent ℝ (Set.range col)
  have hS_top : Submodule.span ℝ S = ⊤ := hS_span.trans hC_top
  let bS : Module.Basis S ℝ (EuclideanSpace ℝ (Fin s)) :=
    Module.Basis.mk hS_li (by simpa [Subtype.range_coe_subtype] using hS_top.ge)
  have hS_fin : S.Finite := Set.Finite.subset (Set.finite_range col) hS_sub
  let _ : Fintype S := hS_fin.fintype
  have hS_card : Fintype.card S = s := by
    have h1 := Module.finrank_eq_card_basis bS
    rw [finrank_euclideanSpace_fin] at h1
    exact h1.symm
  let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq hS_card).symm
  have hchoose : ∀ t : Fin s, ∃ l : Fin d, col l = (eS t).1 := fun t ↦ hS_sub (eS t).2
  choose coords hcoords using hchoose
  have hcol_li : LinearIndependent ℝ (fun t : Fin s ↦ col (coords t)) := by
    have heq : (fun t : Fin s ↦ col (coords t)) = fun t : Fin s ↦ (eS t).1 := funext hcoords
    rw [heq]
    exact hS_li.comp eS eS.injective
  have hcoords_inj : Function.Injective coords := by
    intro t₁ t₂ h
    exact hcol_li.injective (congrArg col h)
  let B : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i t ↦ (v i).ofLp (coords t)
  have hB_col_li : LinearIndependent ℝ (fun t : Fin s ↦ Bᵀ t) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hvec : ∑ t : Fin s, a t • col (coords t) = 0 := by
      ext i
      have hi := congrFun ha i
      simpa [B, WithLp.ofLp_sum, WithLp.ofLp_smul, col] using hi
    exact Fintype.linearIndependent_iff.mp hcol_li a hvec
  have hB_unit : IsUnit B := by
    have hBt_unit : IsUnit Bᵀ := Matrix.linearIndependent_row_iff_isUnit.mp hB_col_li
    rw [Matrix.isUnit_iff_isUnit_det] at hBt_unit ⊢
    rwa [Matrix.det_transpose] at hBt_unit
  have hB_row_li : LinearIndependent ℝ (fun i : Fin s ↦ B i) :=
    Matrix.linearIndependent_row_iff_isUnit.mpr hB_unit
  refine ⟨coords, hcoords_inj, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hrow : ∑ i : Fin s, a i • B i = 0 := by
    ext t
    have ht := congrArg (fun x : EuclideanSpace ℝ (Fin s) ↦ x.ofLp t) ha
    simpa [B, WithLp.ofLp_sum, WithLp.ofLp_smul] using ht
  exact Fintype.linearIndependent_iff.mp hB_row_li a hrow

/-- Distance from `q` to `affineSpan ℝ (Set.range p)` equals the norm of the orthogonal
projection of `q - p 0` onto `(span {p i - p 0})ᗮ`. -/
lemma infDist_affineSpan_eq_norm_orthogonalProjection {d r : ℕ}
    (q : EuclideanSpace ℝ (Fin d)) (p : Fin (r + 1) → EuclideanSpace ℝ (Fin d)) :
    Metric.infDist q (affineSpan ℝ (Set.range p) : Set (EuclideanSpace ℝ (Fin d))) =
      ‖(Submodule.span ℝ (Set.range fun i : Fin r ↦ p i.succ - p 0))ᗮ.orthogonalProjectionOnto
        (q - p 0)‖ := by
  let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := affineSpan ℝ (Set.range p)
  have hp0 : p 0 ∈ A := subset_affineSpan ℝ _ ⟨0, rfl⟩
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range fun i : Fin r ↦ p i.succ - p 0)
  have hdir : A.direction = W := by
    rw [direction_affineSpan]
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      have hmem : ∀ idx : Fin (r + 1), p idx - p 0 ∈ W := fun idx ↦ by
        cases idx using Fin.cases with
        | zero => simp [W]
        | succ i => exact Submodule.subset_span ⟨i, rfl⟩
      have hsub : p a -ᵥ p b = (p a - p 0) - (p b - p 0) := by simp [vsub_eq_sub]
      dsimp only
      rw [hsub]
      exact W.sub_mem (hmem a) (hmem b)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact vsub_mem_vectorSpan ℝ ⟨i.succ, rfl⟩ ⟨0, rfl⟩
  set u : EuclideanSpace ℝ (Fin d) :=
    (W.orthogonalProjectionOnto (q - p 0) : EuclideanSpace ℝ (Fin d))
  set v : EuclideanSpace ℝ (Fin d) :=
    (Wᗮ.orthogonalProjectionOnto (q - p 0) : EuclideanSpace ℝ (Fin d))
  have hdecomp : q - p 0 = u + v :=
    (Submodule.starProjection_add_starProjection_orthogonal (K := W) (q - p 0)).symm
  let q₀ : EuclideanSpace ℝ (Fin d) := p 0 + u
  have hq₀_mem : q₀ ∈ (A : Set (EuclideanSpace ℝ (Fin d))) := by
    have hu_dir : u ∈ A.direction := hdir.symm ▸ (W.orthogonalProjectionOnto (q - p 0)).2
    have h1 : u +ᵥ p 0 ∈ A := AffineSubspace.vadd_mem_of_mem_direction hu_dir hp0
    simpa only [q₀, SetLike.mem_coe, vadd_eq_add, add_comm] using h1
  apply le_antisymm
  · calc Metric.infDist q (A : Set (EuclideanSpace ℝ (Fin d)))
        ≤ dist q q₀ := Metric.infDist_le_dist_of_mem hq₀_mem
      _ = ‖q - q₀‖ := dist_eq_norm q q₀
      _ = ‖v‖ := by
          have heq : q - q₀ = v := by
            have h1 : q - q₀ = (q - p 0) - u := by dsimp only [q₀]; abel
            rw [h1, hdecomp]; abel
          rw [heq]
  · have : Nonempty (A : Set (EuclideanSpace ℝ (Fin d))) := ⟨⟨p 0, hp0⟩⟩
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun y ↦ ?_
    have hyW : y.1 - p 0 ∈ W := by
      rw [← hdir]
      simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction y.2 hp0
    have horth : ⟪v, u - (y.1 - p 0)⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal
        (W.sub_mem (W.orthogonalProjectionOnto (q - p 0)).2 hyW)
        (Wᗮ.orthogonalProjectionOnto (q - p 0)).2
    have hqy : q - y.1 = v + (u - (y.1 - p 0)) := by
      have h1 : q - y.1 = (q - p 0) - (y.1 - p 0) := by abel
      rw [h1, hdecomp]; abel
    have hsq : ‖v‖ ^ 2 ≤ ‖q - y.1‖ ^ 2 := by
      rw [hqy, norm_add_sq_real, horth, mul_zero, add_zero]
      linarith [sq_nonneg ‖u - (y.1 - p 0)‖]
    rw [dist_eq_norm]
    change ‖v‖ ≤ ‖q - y.1‖
    nlinarith [norm_nonneg v, norm_nonneg (q - y.1)]

/-- **Dimension-free integer height lower bound**: if `Fin.cons q p` is an affinely independent
`(r + 2)`-tuple of points in `ℝ^d` with integer coordinates in `[-B, B]` (`B ≥ 1`), then
`Metric.infDist q (affineSpan ℝ (Set.range p)) ≥ 1 / (2 * B * Real.sqrt (r + 1)) ^ r`,
completely independent of the ambient dimension `d`. -/
theorem infDist_affineSpan_ge_of_intCoords {d r : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (q : EuclideanSpace ℝ (Fin d)) (p : Fin (r + 1) → EuclideanSpace ℝ (Fin d))
    (haff : AffineIndependent ℝ (Fin.cons q p))
    (hqB : HasIntCoordsBounded B q) (hpB : ∀ i, HasIntCoordsBounded B (p i)) :
    1 / (2 * B * Real.sqrt ((r + 1 : ℕ) : ℝ)) ^ r ≤
      Metric.infDist q (affineSpan ℝ (Set.range p) : Set (EuclideanSpace ℝ (Fin d))) := by
  let v : Fin (r + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.cons (q - p 0) (fun i : Fin r ↦ p i.succ - p 0)
  have hv_li : LinearIndependent ℝ v := by
    have hli_sub :=
      (affineIndependent_iff_linearIndependent_vsub ℝ (Fin.cons q p) (1 : Fin (r + 2))).mp haff
    rw [Fintype.linearIndependent_iff]
    intro a ha
    let gFull : Fin (r + 2) → ℝ := Fin.cons (a 0) (Fin.cons 0 (fun l : Fin r ↦ a l.succ))
    let g : {x : Fin (r + 2) // x ≠ (1 : Fin (r + 2))} → ℝ := fun x ↦ gFull x.1
    let qp : Fin (r + 2) → EuclideanSpace ℝ (Fin d) := Fin.cons q p
    have hg_sum : ∑ x : {x : Fin (r + 2) // x ≠ (1 : Fin (r + 2))},
        g x • (qp x.1 -ᵥ qp (1 : Fin (r + 2))) = 0 := by
      have h1 : qp (1 : Fin (r + 2)) = p 0 := rfl
      have hfull : ∑ x : Fin (r + 2), gFull x • (qp x - p 0) = 0 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [qp, gFull, Fin.cons_zero, Fin.cons_succ, zero_smul, zero_add]
        rw [Fin.sum_univ_succ] at ha
        simpa [v] using ha
      have hsub_eq : ∑ x : {x : Fin (r + 2) // x ≠ (1 : Fin (r + 2))},
          g x • (qp x.1 -ᵥ qp (1 : Fin (r + 2))) =
          ∑ x : Fin (r + 2), gFull x • (qp x - p 0) := by
        simp only [g, vsub_eq_sub, h1]
        rw [← Finset.sum_subtype (Finset.univ.erase (1 : Fin (r + 2)))
          (fun x ↦ by simp [Finset.mem_erase]) (fun x ↦ gFull x • (qp x - p 0))]
        conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fin (r + 2)))]
        have hzero1 : gFull (1 : Fin (r + 2)) = 0 := rfl
        simp only [hzero1, zero_smul, zero_add]
      rw [hsub_eq, hfull]
    have hcoeff := Fintype.linearIndependent_iff.mp hli_sub g hg_sum
    intro i
    cases i using Fin.cases with
    | zero =>
      have h0 := hcoeff ⟨0, by
        intro h
        have hv0 := congrArg Fin.val h
        simp at hv0⟩
      simpa [g, gFull] using h0
    | succ j =>
      have hj := hcoeff ⟨j.succ.succ, by
        intro h
        have hv1 := congrArg Fin.val h
        simp at hv1⟩
      simpa [g, gFull] using hj
  obtain ⟨coords, hcoords_inj, hv_proj_li⟩ := exists_coords_linearIndependent hv_li
  let π : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (r + 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 fun t : Fin (r + 1) ↦ x.ofLp (coords t)
        map_add' := fun x y ↦ by ext t; rfl
        map_smul' := fun c x ↦ by ext t; rfl }
  have hπ_norm : ∀ x : EuclideanSpace ℝ (Fin d), ‖π x‖ ≤ ‖x‖ := fun x ↦ by
    have hsq : ‖π x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have himg : ∑ t : Fin (r + 1), ‖(π x).ofLp t‖ ^ 2 =
          ∑ l ∈ Finset.univ.image coords, ‖x.ofLp l‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hcoords_inj h)]
        rfl
      rw [himg]
      exact Finset.sum_le_univ_sum_of_nonneg fun l ↦ sq_nonneg _
    nlinarith [norm_nonneg (π x), norm_nonneg x]
  have hinf_ge : Metric.infDist (π q)
      (affineSpan ℝ (Set.range (π ∘ p)) : Set (EuclideanSpace ℝ (Fin (r + 1)))) ≤
      Metric.infDist q (affineSpan ℝ (Set.range p) : Set (EuclideanSpace ℝ (Fin d))) := by
    have hne : (affineSpan ℝ (Set.range p) : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
      ⟨p 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩
    have : Nonempty (affineSpan ℝ (Set.range p) : Set (EuclideanSpace ℝ (Fin d))) :=
      ⟨⟨p 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩⟩
    conv_rhs => rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun y ↦ ?_
    have hπy : π y.1 ∈
        (affineSpan ℝ (Set.range (π ∘ p)) : Set (EuclideanSpace ℝ (Fin (r + 1)))) := by
      have hmap := AffineSubspace.mem_map_of_mem (f := π.toAffineMap) y.2
      rw [AffineSubspace.map_span] at hmap
      have himg : (π.toAffineMap '' Set.range p) = Set.range (π ∘ p) := by
        ext z; simp [Function.comp_def]
      rwa [himg] at hmap
    calc Metric.infDist (π q) (affineSpan ℝ (Set.range (π ∘ p)) : Set _)
        ≤ dist (π q) (π y.1) := Metric.infDist_le_dist_of_mem hπy
      _ = ‖π (q - y.1)‖ := by rw [dist_eq_norm, ← map_sub]
      _ ≤ ‖q - y.1‖ := hπ_norm (q - y.1)
      _ = dist q y.1 := (dist_eq_norm q y.1).symm
  have hv_intB : ∀ i : Fin (r + 1), HasIntCoordsBounded (2 * B) (v i) := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact hqB.sub (hpB 0)
    | succ j => exact (hpB j.succ).sub (hpB 0)
  have hπv_intB : ∀ i : Fin (r + 1), HasIntCoordsBounded (2 * B) (π (v i)) := fun i t ↦
    hv_intB i (coords t)
  have hdet_ge1 : 1 ≤ (gramMatrix (fun i ↦ π (v i))).det :=
    one_le_det_gramMatrix_of_int hv_proj_li fun i t ↦ by
      rcases hπv_intB i t with ⟨m, hm, _⟩; exact ⟨m, hm⟩
  have hcons_eq : (fun i ↦ π (v i)) =
      Fin.cons (π q - π (p 0)) (fun i : Fin r ↦ π (p i.succ) - π (p 0)) := by
    ext i t
    cases i using Fin.cases with
    | zero => simp [v, π]
    | succ j => simp [v, π]
  rw [hcons_eq, det_gramMatrix_cons] at hdet_ge1
  have htail_le : (gramMatrix (fun i : Fin r ↦ π (p i.succ) - π (p 0))).det ≤
      ((2 * B * Real.sqrt ((r + 1 : ℕ) : ℝ)) ^ r) ^ 2 := by
    have hhad := (det_gramMatrix_nonneg_and_le_prod (fun i : Fin r ↦ π (p i.succ) - π (p 0))).2
    calc (gramMatrix (fun i : Fin r ↦ π (p i.succ) - π (p 0))).det
        ≤ ∏ i : Fin r, ‖π (p i.succ) - π (p 0)‖ ^ 2 := hhad
      _ ≤ ∏ _i : Fin r, (2 * B * Real.sqrt ((r + 1 : ℕ) : ℝ)) ^ 2 := by
          gcongr with i
          rw [← map_sub]
          exact (hπv_intB i.succ).norm_le (by linarith)
      _ = ((2 * B * Real.sqrt ((r + 1 : ℕ) : ℝ)) ^ 2) ^ r := by simp
      _ = ((2 * B * Real.sqrt ((r + 1 : ℕ) : ℝ)) ^ r) ^ 2 := by
          rw [← pow_mul, ← pow_mul, mul_comm 2 r]
  have hproj_eq :
      ‖(Submodule.span ℝ
        (Set.range fun i : Fin r ↦ π (p i.succ) - π (p 0)))ᗮ.orthogonalProjectionOnto
        (π q - π (p 0))‖ =
      Metric.infDist (π q)
        (affineSpan ℝ (Set.range (π ∘ p)) : Set (EuclideanSpace ℝ (Fin (r + 1)))) :=
    (infDist_affineSpan_eq_norm_orthogonalProjection (π q) (π ∘ p)).symm
  rw [hproj_eq] at hdet_ge1
  have hD_pos : 0 < (2 * B * Real.sqrt ((r + 1 : ℕ) : ℝ)) ^ r := by positivity
  have hprod_ge : 1 ≤
      Metric.infDist (π q) (affineSpan ℝ (Set.range (π ∘ p)) : Set _) ^ 2 *
        ((2 * B * Real.sqrt ((r + 1 : ℕ) : ℝ)) ^ r) ^ 2 :=
    hdet_ge1.trans (mul_le_mul_of_nonneg_left htail_le (sq_nonneg _))
  have h1 : 1 / (2 * B * Real.sqrt ((r + 1 : ℕ) : ℝ)) ^ r ≤
      Metric.infDist (π q) (affineSpan ℝ (Set.range (π ∘ p)) : Set _) := by
    rw [div_le_iff₀ hD_pos]
    have hsq1 : (1 : ℝ) ≤
        (Metric.infDist (π q) (affineSpan ℝ (Set.range (π ∘ p)) : Set _) *
          (2 * B * Real.sqrt ((r + 1 : ℕ) : ℝ)) ^ r) ^ 2 := by
      rw [mul_pow]; exact hprod_ge
    have hnn : 0 ≤ Metric.infDist (π q) (affineSpan ℝ (Set.range (π ∘ p)) : Set _) *
        (2 * B * Real.sqrt ((r + 1 : ℕ) : ℝ)) ^ r :=
      mul_nonneg Metric.infDist_nonneg hD_pos.le
    nlinarith
  exact h1.trans hinf_ge

/-- Extending a subspace `W ⊆ ℝ^d` of dimension `≤ j ≤ d` to a subspace of dimension `j`. -/
private lemma exists_sup_finrank_eq {d j : ℕ} (hjd : j ≤ d)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hW : Module.finrank ℝ W ≤ j) :
    ∃ W' : Submodule ℝ (EuclideanSpace ℝ (Fin d)), W ≤ W' ∧ Module.finrank ℝ W' = j := by
  have hsum : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = d := by
    have h := Submodule.finrank_add_finrank_orthogonal W
    rwa [finrank_euclideanSpace_fin] at h
  let b := stdOrthonormalBasis ℝ Wᗮ
  let m : ℕ := j - Module.finrank ℝ W
  have hm_le : m ≤ Module.finrank ℝ Wᗮ := by omega
  let e : Fin m → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ (b ⟨i.val, lt_of_lt_of_le i.isLt hm_le⟩ : EuclideanSpace ℝ (Fin d))
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range e)
  have he_li : LinearIndependent ℝ e := by
    have h1 := b.toBasis.linearIndependent.comp
      (fun i : Fin m ↦ (⟨i.val, lt_of_lt_of_le i.isLt hm_le⟩ : Fin (Module.finrank ℝ Wᗮ)))
      (fun i₁ i₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    exact h1.map' Wᗮ.subtype Wᗮ.ker_subtype
  have hU_dim : Module.finrank ℝ U = m := by
    rw [finrank_span_eq_card he_li, Fintype.card_fin]
  have hU_le : U ≤ Wᗮ := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b _).2)
  have hdisj : W ⊓ U = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hxW : x ∈ W := hx.1
    have hxO : x ∈ Wᗮ := hU_le hx.2
    have h0 : ⟪x, x⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hxW hxO
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp h0
  refine ⟨W ⊔ U, le_sup_left, ?_⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W U
  rw [hdisj, finrank_bot, add_zero, hU_dim] at hdim
  omega

/-- Any subset `Q ⊆ ℝ^d` (`j ≤ d`) not contained in any affine `j`-flat contains an affinely
independent `(j + 2)`-tuple. -/
private lemma exists_affineIndependent_of_not_subset_flat {d j : ℕ} (hjd : j ≤ d)
    (Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hQ : ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      H.IsKFlat j → ¬ ((Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ (H : Set _))) :
    ∀ m : ℕ, m ≤ j + 2 →
      ∃ a : Fin m → EuclideanSpace ℝ (Fin d),
        (∀ i, a i ∈ Q) ∧ AffineIndependent ℝ a := by
  intro m hm
  induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, affineIndependent_of_subsingleton ℝ _⟩
  | succ t ih =>
    obtain ⟨a, haQ, ha_aff⟩ := ih (by omega)
    cases t with
    | zero =>
      have hQne : Q.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        obtain ⟨W', _, hW'dim⟩ := exists_sup_finrank_eq hjd (⊥ : Submodule ℝ _) (by simp)
        have hflat : (AffineSubspace.mk' (0 : EuclideanSpace ℝ (Fin d)) W').IsKFlat j := by
          rw [AffineSubspace.isKFlat_iff_finrank]
          exact ⟨⟨0, AffineSubspace.self_mem_mk' _ _⟩, by
            rw [AffineSubspace.direction_mk']; exact hW'dim⟩
        exact hQ _ hflat (by simp)
      obtain ⟨q₀, hq₀⟩ := hQne
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      exact ⟨fun _ ↦ q₀, fun _ ↦ hq₀, affineIndependent_of_subsingleton ℝ _⟩
    | succ r =>
      let A := affineSpan ℝ (Set.range a)
      have hA_finrank : Module.finrank ℝ A.direction = r := by
        rw [direction_affineSpan]
        have hli := (affineIndependent_iff_linearIndependent_vsub ℝ a 0).mp ha_aff
        have hspan : vectorSpan ℝ (Set.range a) =
            Submodule.span ℝ (Set.range fun x : {y : Fin (r + 1) // y ≠ 0} ↦ a x.1 -ᵥ a 0) := by
          apply le_antisymm
          · rw [vectorSpan_def, Submodule.span_le]
            rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
            have hmem : ∀ idx : Fin (r + 1), a idx -ᵥ a 0 ∈
                Submodule.span ℝ (Set.range fun x : {y : Fin (r + 1) // y ≠ 0} ↦ a x.1 -ᵥ a 0) := by
              intro idx
              by_cases h0 : idx = 0
              · subst h0; simp
              · exact Submodule.subset_span ⟨⟨idx, h0⟩, rfl⟩
            have hsub : a i -ᵥ a l = (a i -ᵥ a 0) - (a l -ᵥ a 0) := by simp [vsub_eq_sub]
            dsimp only
            rw [hsub]
            exact Submodule.sub_mem _ (hmem i) (hmem l)
          · rw [Submodule.span_le]
            rintro _ ⟨x, rfl⟩
            exact vsub_mem_vectorSpan ℝ ⟨x.1, rfl⟩ ⟨0, rfl⟩
        rw [hspan, finrank_span_eq_card hli]
        simp [Fintype.card_subtype_compl]
      have hex_out : ∃ q ∈ Q, q ∉ A := by
        by_contra hall
        push Not at hall
        obtain ⟨W', hW'le, hW'dim⟩ := exists_sup_finrank_eq hjd A.direction (by omega)
        let H := AffineSubspace.mk' (a 0) W'
        have hHflat : H.IsKFlat j := by
          rw [AffineSubspace.isKFlat_iff_finrank]
          exact ⟨⟨a 0, AffineSubspace.self_mem_mk' _ _⟩,
            by rw [AffineSubspace.direction_mk']; exact hW'dim⟩
        have hQsub : (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ (H : Set _) := by
          intro x hx
          have hxA : x ∈ A := hall x hx
          have hsub : x -ᵥ a 0 ∈ A.direction :=
            AffineSubspace.vsub_mem_direction hxA (subset_affineSpan ℝ _ ⟨0, rfl⟩)
          exact AffineSubspace.mem_mk'.mpr (hW'le hsub)
        exact hQ H hHflat hQsub
      obtain ⟨q, hqQ, hq_notA⟩ := hex_out
      refine ⟨Fin.cons q a, fun i ↦ Fin.cases hqQ haQ i, ?_⟩
      rw [affineIndependent_iff_of_fintype]
      intro w hw_sum hw_comb
      have hw0 : w 0 = 0 := by
        by_contra hne
        let μ : Fin (r + 1) → ℝ := fun i ↦ -(w i.succ / w 0)
        have hμ_sum : ∑ i : Fin (r + 1), μ i = 1 := by
          rw [Fin.sum_univ_succ] at hw_sum
          simp only [μ, Finset.sum_neg_distrib, ← Finset.sum_div]
          have h1 : ∑ i : Fin (r + 1), w i.succ = -w 0 := by linarith
          rw [h1, neg_div, neg_neg, div_self hne]
        have hq_eq : Finset.univ.affineCombination ℝ a μ = q := by
          rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ_sum]
          have hcomb0 : Finset.univ.weightedVSub (Fin.cons q a) w = 0 := hw_comb
          rw [Finset.weightedVSub_eq_linear_combination (s := Finset.univ) hw_sum,
            Fin.sum_univ_succ] at hcomb0
          simp only [Fin.cons_zero, Fin.cons_succ] at hcomb0
          have hscale : ∑ i : Fin (r + 1), μ i • a i =
              -(w 0)⁻¹ • (∑ i : Fin (r + 1), w i.succ • a i) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul]; congr 1; dsimp only [μ]; ring
          rw [hscale]
          have hsum_eq : ∑ i : Fin (r + 1), w i.succ • a i = -(w 0 • q) :=
            eq_neg_of_add_eq_zero_right hcomb0
          rw [hsum_eq, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
        have hq_mem : q ∈ A := by
          rw [← hq_eq]
          exact affineCombination_mem_affineSpan hμ_sum a
        exact hq_notA hq_mem
      have htail_sum : ∑ i : Fin (r + 1), w i.succ = 0 := by
        rw [Fin.sum_univ_succ, hw0, zero_add] at hw_sum; exact hw_sum
      have htail_comb : Finset.univ.weightedVSub a (fun i ↦ w i.succ) = 0 := by
        rw [Finset.weightedVSub_eq_linear_combination (s := Finset.univ) htail_sum]
        rw [Finset.weightedVSub_eq_linear_combination (s := Finset.univ) hw_sum,
          Fin.sum_univ_succ, hw0, zero_smul, zero_add] at hw_comb
        simpa only [Fin.cons_succ] using hw_comb
      have htail0 := (affineIndependent_iff_of_fintype ℝ a).mp ha_aff (fun i ↦ w i.succ)
        htail_sum htail_comb
      intro i
      cases i using Fin.cases with
      | zero => exact hw0
      | succ l => exact htail0 l

/-- **Dimension-free `OPT` lower bound**: if `P ⊂ [-B, B]^d ∩ ℤ^d` (`B ≥ 1`) has an optimal
$(j, k)$-projective shape `Fstar` with strictly positive cost `OPT = prob.setCost P Fstar > 0`,
then
`OPT ^ (1 / z) ≥ 1 / ((j + 2) * (2 * B * Real.sqrt (j + 1)) ^ j)`,
completely independent of the ambient dimension `d`. -/
theorem opt_lower_bound_of_intCoords {d j k : ℕ} (hk : 1 ≤ k) {z B : ℝ} (hz : 0 < z) (hB : 1 ≤ B)
    (P : Finset (EuclideanSpace ℝ (Fin d))) (hP_int : ∀ p ∈ P, HasIntCoordsBounded B p)
    {Fstar : Set (EuclideanSpace ℝ (Fin d))} (hFstar_mem : Fstar ∈ projectiveShapes d j k)
    (hFstar_opt : ∀ F ∈ projectiveShapes d j k,
      (projectiveClusteringProblem d j k hk z hz).setCost P Fstar ≤
        (projectiveClusteringProblem d j k hk z hz).setCost P F)
    (hOPT_pos : 0 < (projectiveClusteringProblem d j k hk z hz).setCost P Fstar) :
    1 / (((j + 2 : ℕ) : ℝ) * (2 * B * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j) ≤
      ((projectiveClusteringProblem d j k hk z hz).setCost P Fstar) ^ (1 / z) := by
  classical
  set prob := projectiveClusteringProblem d j k hk z hz
  rcases mem_projectiveShapes_iff.mp hFstar_mem with ⟨H, hH, hFstar_eq⟩
  have hjd : j ≤ d := by
    have h1 := (AffineSubspace.isKFlat_iff_finrank.mp (hH ⟨0, hk⟩)).2
    have h2 : Module.finrank ℝ (H ⟨0, hk⟩).direction ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
    rw [finrank_euclideanSpace_fin] at h2
    omega
  -- Assign each `p ∈ P` to a closest flat `H (idx p)` in `Fstar`.
  have hidx_ex : ∀ p : EuclideanSpace ℝ (Fin d), ∃ s : Fin k,
      prob.pointShapeDist p Fstar = (Metric.infDist p (H s : Set _)) ^ z := fun p ↦ by
    rw [hFstar_eq, pointShapeDist_projectiveShapes_eq_inf' hk hz p H hH]
    obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
      (fun s : Fin k ↦ (Metric.infDist p (H s : Set (EuclideanSpace ℝ (Fin d)))) ^ z)
    exact ⟨s, hs⟩
  choose idx hidx using hidx_ex
  let Ps (s : Fin k) : Finset (EuclideanSpace ℝ (Fin d)) := P.filter fun p ↦ idx p = s
  -- Some cluster `Ps s₀` cannot lie in any `j`-flat (else replacing `Fstar` gives cost `0`).
  have hex_bad : ∃ s₀ : Fin k, ∀ K : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      K.IsKFlat j → ¬ ((Ps s₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (K : Set _)) := by
    by_contra hall
    push Not at hall
    choose K hK_flat hK_sub using hall
    let F' : Set (EuclideanSpace ℝ (Fin d)) := ⋃ s : Fin k, (K s : Set _)
    have hF'_mem : F' ∈ projectiveShapes d j k := mem_projectiveShapes_iff.mpr ⟨K, hK_flat, rfl⟩
    have hcost0 : prob.setCost P F' = 0 := by
      rw [prob.setCost_eq_sum]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpPs : p ∈ Ps (idx p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
      have hpK : p ∈ (K (idx p) : Set _) := hK_sub (idx p) hpPs
      exact prob.pointShapeDist_eq_zero_of_mem (Set.mem_iUnion.mpr ⟨idx p, hpK⟩)
    have hle := hFstar_opt F' hF'_mem
    linarith
  obtain ⟨s₀, hs₀_bad⟩ := hex_bad
  obtain ⟨a, ha_mem, ha_aff⟩ := exists_affineIndependent_of_not_subset_flat hjd (Ps s₀) hs₀_bad
    (j + 2) le_rfl
  -- Nearest points `b i ∈ H s₀` to `a i`.
  have hb_ex : ∀ i : Fin (j + 2), ∃ b ∈ (H s₀ : Set (EuclideanSpace ℝ (Fin d))),
      dist (a i) b = Metric.infDist (a i) (H s₀ : Set _) := fun i ↦ by
    obtain ⟨b, hbH, _, hbd⟩ := exists_nearest_powEuclideanDist hz (a i) (hH s₀).nonempty
      (AffineSubspace.isClosed_of_finiteDimensional (H s₀))
    exact ⟨b, hbH, hbd⟩
  choose b hbH hbdist using hb_ex
  -- The `j + 1` vectors `b i.succ - b 0 ∈ (H s₀).direction` (`finrank = j`) are linearly dependent.
  have hnot_li : ¬ LinearIndependent ℝ (fun i : Fin (j + 1) ↦
      (⟨b i.succ - b 0, by
        simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hbH i.succ) (hbH 0)⟩ :
        (H s₀).direction)) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, (AffineSubspace.isKFlat_iff_finrank.mp (hH s₀)).2] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨c, hc_sum, i₁, hi₁_ne⟩ := hnot_li
  let μ : Fin (j + 2) → ℝ := Fin.cons (-∑ i : Fin (j + 1), c i) c
  have hμ_sum : ∑ i : Fin (j + 2), μ i = 0 := by
    rw [Fin.sum_univ_succ]; simp [μ]
  have hμ_comb : ∑ i : Fin (j + 2), μ i • b i = 0 := by
    have hvec : ∑ i : Fin (j + 1), c i • (b i.succ - b 0) = 0 := by
      have hsub := congrArg (H s₀).direction.subtype hc_sum
      simpa only [map_sum, map_smul, map_zero, Submodule.coe_subtype] using hsub
    rw [Fin.sum_univ_succ]
    simp only [μ, Fin.cons_zero, Fin.cons_succ]
    have hexpand : ∑ i : Fin (j + 1), c i • (b i.succ - b 0) =
        (∑ i : Fin (j + 1), c i • b i.succ) - (∑ i : Fin (j + 1), c i) • b 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [hexpand, sub_eq_zero] at hvec
    rw [neg_smul, hvec, neg_add_cancel]
  -- Pick `i* : Fin (j + 2)` maximizing `|μ i|`; since `μ i₁.succ = c i₁ ≠ 0`, `|μ i*| > 0`.
  obtain ⟨iStar, _, hiStar_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (j + 2)))
    (fun i ↦ |μ i|) ⟨0, Finset.mem_univ 0⟩
  have hμ_pos : 0 < |μ iStar| :=
    lt_of_lt_of_le (abs_pos.mpr hi₁_ne) (hiStar_max i₁.succ (Finset.mem_univ _))
  have hμ_ne : μ iStar ≠ 0 := abs_pos.mp hμ_pos
  -- Normalized affine weights `w : Fin (j + 1) → ℝ` on `a ∘ iStar.succAbove`.
  let aOther : Fin (j + 1) → EuclideanSpace ℝ (Fin d) := a ∘ iStar.succAbove
  let w : Fin (j + 1) → ℝ := fun l ↦ -(μ (iStar.succAbove l) / μ iStar)
  have hw_abs : ∀ l : Fin (j + 1), |w l| ≤ 1 := fun l ↦ by
    dsimp only [w]
    rw [abs_neg, abs_div, div_le_one hμ_pos]
    exact hiStar_max (iStar.succAbove l) (Finset.mem_univ _)
  have hw_sum : ∑ l : Fin (j + 1), w l = 1 := by
    have hsplit := Fin.sum_univ_succAbove μ iStar
    rw [hμ_sum] at hsplit
    have hrest : ∑ l : Fin (j + 1), μ (iStar.succAbove l) = -μ iStar := by linarith
    simp only [w, Finset.sum_neg_distrib, ← Finset.sum_div, hrest, neg_div, neg_neg, div_self hμ_ne]
  have hb_comb : b iStar = ∑ l : Fin (j + 1), w l • b (iStar.succAbove l) := by
    have hsplit := Fin.sum_univ_succAbove (fun i ↦ μ i • b i) iStar
    rw [hμ_comb] at hsplit
    have hrest : ∑ l : Fin (j + 1), μ (iStar.succAbove l) • b (iStar.succAbove l) =
        -(μ iStar • b iStar) := eq_neg_of_add_eq_zero_right hsplit.symm
    have hscale : ∑ l : Fin (j + 1), w l • b (iStar.succAbove l) =
        -(μ iStar)⁻¹ • ∑ l : Fin (j + 1), μ (iStar.succAbove l) • b (iStar.succAbove l) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [smul_smul]; congr 1; dsimp only [w]; ring
    rw [hscale, hrest, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
  -- `Fin.cons (a iStar) aOther` is affinely independent (permutation of `a`).
  have hcons_aff : AffineIndependent ℝ (Fin.cons (a iStar) aOther) := by
    let emb : Fin (j + 2) ↪ Fin (j + 2) :=
      ⟨Fin.cons iStar iStar.succAbove, fun t₁ t₂ h ↦ by
        cases t₁ using Fin.cases with
        | zero =>
          cases t₂ using Fin.cases with
          | zero => rfl
          | succ l₂ => exact absurd h.symm (Fin.succAbove_ne iStar l₂)
        | succ l₁ =>
          cases t₂ using Fin.cases with
          | zero => exact absurd h (Fin.succAbove_ne iStar l₁)
          | succ l₂ => exact congrArg Fin.succ (Fin.succAbove_right_injective h)⟩
    have heq : Fin.cons (a iStar) aOther = a ∘ emb := by
      ext t
      cases t using Fin.cases with
      | zero => rfl
      | succ l => rfl
    rw [heq]
    exact ha_aff.comp_embedding emb
  have hheight_ge := infDist_affineSpan_ge_of_intCoords hB (a iStar) aOther hcons_aff
    (hP_int _ (Finset.mem_filter.mp (ha_mem iStar)).1)
    (fun l ↦ hP_int _ (Finset.mem_filter.mp (ha_mem (iStar.succAbove l))).1)
  -- Upper bound `infDist (a iStar) (aff aOther) ≤ ∑ i, dist (a i) (b i) ≤ (j + 2) * OPT^(1/z)`.
  have ha_comb_mem : ∑ l : Fin (j + 1), w l • aOther l ∈
      (affineSpan ℝ (Set.range aOther) : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [← Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
    exact affineCombination_mem_affineSpan hw_sum aOther
  have hheight_le : Metric.infDist (a iStar) (affineSpan ℝ (Set.range aOther) : Set _) ≤
      ∑ i : Fin (j + 2), dist (a i) (b i) := by
    calc Metric.infDist (a iStar) (affineSpan ℝ (Set.range aOther) : Set _)
        ≤ dist (a iStar) (∑ l : Fin (j + 1), w l • aOther l) :=
          Metric.infDist_le_dist_of_mem ha_comb_mem
      _ = ‖(a iStar - b iStar) - ∑ l : Fin (j + 1), w l • (a (iStar.succAbove l) -
            b (iStar.succAbove l))‖ := by
          rw [dist_eq_norm, hb_comb]
          congr 1
          simp_rw [smul_sub, Finset.sum_sub_distrib]
          dsimp only [aOther, Function.comp_def]
          abel
      _ ≤ ‖a iStar - b iStar‖ +
            ‖∑ l : Fin (j + 1), w l • (a (iStar.succAbove l) - b (iStar.succAbove l))‖ :=
          norm_sub_le _ _
      _ ≤ dist (a iStar) (b iStar) +
            ∑ l : Fin (j + 1), ‖w l • (a (iStar.succAbove l) - b (iStar.succAbove l))‖ :=
          add_le_add (le_of_eq (dist_eq_norm _ _).symm) (norm_sum_le _ _)
      _ ≤ dist (a iStar) (b iStar) +
            ∑ l : Fin (j + 1), dist (a (iStar.succAbove l)) (b (iStar.succAbove l)) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
          exact mul_le_of_le_one_left dist_nonneg (hw_abs l)
      _ = ∑ i : Fin (j + 2), dist (a i) (b i) :=
          (Fin.sum_univ_succAbove (fun i ↦ dist (a i) (b i)) iStar).symm
  have hdist_le_opt : ∀ i : Fin (j + 2), dist (a i) (b i) ≤ (prob.setCost P Fstar) ^ (1 / z) := by
    intro i
    have haiP : a i ∈ P := (Finset.mem_filter.mp (ha_mem i)).1
    have hidx_i : idx (a i) = s₀ := (Finset.mem_filter.mp (ha_mem i)).2
    have hpow_le : (dist (a i) (b i)) ^ z ≤ prob.setCost P Fstar := by
      rw [hbdist i, ← hidx_i, ← hidx (a i)]
      exact prob.pointShapeDist_le_setCost haiP Fstar
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg z) hpow_le
      (by positivity : 0 ≤ 1 / z)
    rwa [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hz.ne', Real.rpow_one] at h1
  have hsum_le : ∑ i : Fin (j + 2), dist (a i) (b i) ≤
      ((j + 2 : ℕ) : ℝ) * (prob.setCost P Fstar) ^ (1 / z) := by
    calc ∑ i : Fin (j + 2), dist (a i) (b i)
        ≤ ∑ _i : Fin (j + 2), (prob.setCost P Fstar) ^ (1 / z) :=
          Finset.sum_le_sum fun i _ ↦ hdist_le_opt i
      _ = ((j + 2 : ℕ) : ℝ) * (prob.setCost P Fstar) ^ (1 / z) := by simp
  have hchain : 1 / (2 * B * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j ≤
      ((j + 2 : ℕ) : ℝ) * (prob.setCost P Fstar) ^ (1 / z) :=
    hheight_ge.trans (hheight_le.trans hsum_le)
  have hdenom_pos :
      (0 : ℝ) < ((j + 2 : ℕ) : ℝ) * (2 * B * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j := by
    positivity
  rw [div_le_iff₀ hdenom_pos]
  have hpos1 : (0 : ℝ) < (2 * B * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j := by positivity
  have hmul := (div_le_iff₀ hpos1).mp hchain
  linarith

end DimensionFreeBounds

/-! ### Dyadic Bucket Counting and Cramer Dyadic-Band Lemma -/

section DyadicBands

/-- **Dyadic bucket counting**: if a finite set `S : Finset ℝ` of positive reals contains no
strictly increasing `(m + 1)`-chain with consecutive ratios strictly exceeding `K` (`K ≥ 2`),
then the image of `S` under `x ↦ ⌊log_2 x⌋` has cardinality at most `m * (⌈log_2 K⌉₊ + 2)`. -/
theorem card_dyadic_buckets_le_of_no_gap {K : ℝ} (hK : 2 ≤ K) :
    ∀ (m : ℕ) (S : Finset ℝ), (∀ x ∈ S, 0 < x) →
      (¬ ∃ f : Fin (m + 1) → ℝ, (∀ t, f t ∈ S) ∧ ∀ t : Fin m, K * f t.castSucc < f t.succ) →
      (S.image fun x ↦ Int.floor (Real.logb 2 x)).card ≤
        m * (Nat.ceil (Real.logb 2 K) + 2) := by
  classical
  intro m
  induction m with
  | zero =>
    intro S _ hno
    have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact hno ⟨fun _ ↦ x, fun _ ↦ hx, fun t ↦ Fin.elim0 t⟩
    subst hS0
    simp
  | succ r ih =>
    intro S hSpos hno
    by_cases hSne : S.Nonempty
    · let xmin : ℝ := S.min' hSne
      have hxmin_mem : xmin ∈ S := Finset.min'_mem S hSne
      have hxmin_pos : 0 < xmin := hSpos xmin hxmin_mem
      let Slow : Finset ℝ := S.filter fun x ↦ x ≤ K * xmin
      let Shigh : Finset ℝ := S.filter fun x ↦ K * xmin < x
      have hS_eq : S = Slow ∪ Shigh := by
        ext x
        simp only [Slow, Shigh, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hx
          rcases le_or_gt x (K * xmin) with hle | hgt
          · exact Or.inl ⟨hx, hle⟩
          · exact Or.inr ⟨hx, hgt⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hlow_card : (Slow.image fun x ↦ Int.floor (Real.logb 2 x)).card ≤
          Nat.ceil (Real.logb 2 K) + 2 := by
        let k₀ : ℤ := Int.floor (Real.logb 2 xmin)
        let L : ℕ := Nat.ceil (Real.logb 2 K) + 1
        have hsub : (Slow.image fun x ↦ Int.floor (Real.logb 2 x)) ⊆
            Finset.Icc k₀ (k₀ + (L : ℤ)) := by
          intro b hb
          rcases Finset.mem_image.mp hb with ⟨x, hxSlow, rfl⟩
          have hxS : x ∈ S := (Finset.mem_filter.mp hxSlow).1
          have hx_ge : xmin ≤ x := Finset.min'_le S x hxS
          have hx_le : x ≤ K * xmin := (Finset.mem_filter.mp hxSlow).2
          have hlog_ge : Real.logb 2 xmin ≤ Real.logb 2 x :=
            Real.logb_le_logb_of_le (by norm_num) hxmin_pos hx_ge
          have hlog_le : Real.logb 2 x ≤ Real.logb 2 K + Real.logb 2 xmin := by
            rw [← Real.logb_mul (by linarith) hxmin_pos.ne']
            exact Real.logb_le_logb_of_le (by norm_num) (hSpos x hxS) hx_le
          have hKlog_le : Real.logb 2 K ≤ (Nat.ceil (Real.logb 2 K) : ℝ) := Nat.le_ceil _
          have hfloor_lt : Real.logb 2 xmin < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
          rw [Finset.mem_Icc]
          refine ⟨Int.floor_mono hlog_ge, ?_⟩
          have hlt : Real.logb 2 x < ((k₀ + (L : ℤ) + 1 : ℤ) : ℝ) := by
            push_cast [L]
            linarith
          exact Int.le_of_lt_add_one (Int.floor_lt.mpr hlt)
        calc (Slow.image fun x ↦ Int.floor (Real.logb 2 x)).card
            ≤ (Finset.Icc k₀ (k₀ + (L : ℤ))).card := Finset.card_le_card hsub
          _ = Nat.ceil (Real.logb 2 K) + 2 := by
              rw [Int.card_Icc]
              dsimp only [L]
              omega
      have hhigh_no : ¬ ∃ f : Fin (r + 1) → ℝ, (∀ t, f t ∈ Shigh) ∧
          ∀ t : Fin r, K * f t.castSucc < f t.succ := by
        rintro ⟨f, hf_mem, hf_gap⟩
        refine hno ⟨Fin.cons xmin f, fun t ↦ ?_, fun t ↦ ?_⟩
        · cases t using Fin.cases with
          | zero => exact hxmin_mem
          | succ l => exact (Finset.mem_filter.mp (hf_mem l)).1
        · cases t using Fin.cases with
          | zero => exact (Finset.mem_filter.mp (hf_mem 0)).2
          | succ l => exact hf_gap l
      have hhigh_card := ih Shigh (fun x hx ↦ hSpos x (Finset.mem_filter.mp hx).1) hhigh_no
      rw [hS_eq, Finset.image_union]
      have hunion := Finset.card_union_le
        (Slow.image fun x ↦ Int.floor (Real.logb 2 x))
        (Shigh.image fun x ↦ Int.floor (Real.logb 2 x))
      have hmul_eq : (r + 1) * (Nat.ceil (Real.logb 2 K) + 2) =
          (Nat.ceil (Real.logb 2 K) + 2) + r * (Nat.ceil (Real.logb 2 K) + 2) := by ring
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne; simp

/-- Leibniz upper bound on the determinant of an `s × s` matrix with entries bounded by `B`:
`|M.det| ≤ s! * B ^ s`. -/
private lemma abs_det_le_factorial_mul_pow {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) {B : ℝ}
    (hM : ∀ i j, |M i j| ≤ B) :
    |M.det| ≤ (Nat.factorial s : ℝ) * B ^ s := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin s), Equiv.Perm.sign σ • ∏ i : Fin s, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin s), |Equiv.Perm.sign σ • ∏ i : Fin s, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), B ^ s := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        calc ∏ i : Fin s, |M (σ i) i|
            ≤ ∏ _i : Fin s, B := by
              gcongr with i
              exact hM (σ i) i
          _ = B ^ s := by simp
    _ = (Nat.factorial s : ℝ) * B ^ s := by
        simp [Fintype.card_perm, Fintype.card_fin]

/-- **Cramer Dyadic-Band Lemma**: for any linear map `v : (Fin m → ℝ) →ₗ[ℝ] E` into a normed
space `E`, any bound `B ≥ 1`, and any finite set `S` of vectors in `ℝ^m` with integer coordinates
of magnitude at most `B`, the positive norms `{‖v x‖ | x ∈ S, 0 < ‖v x‖}` occupy at most
`m * (⌈log_2 (m * m! * B ^ m + 2)⌉₊ + 2)` dyadic shells `⌊log_2 ‖v x‖⌋`. -/
theorem card_dyadic_buckets_le_of_linearMap_intCoords {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (v : (Fin m → ℝ) →ₗ[ℝ] E) {B : ℝ} (hB : 1 ≤ B)
    (S : Finset (Fin m → ℝ))
    (hS_int : ∀ x ∈ S, ∀ i : Fin m, ∃ c : ℤ, x i = (c : ℝ) ∧ |(c : ℝ)| ≤ B) :
    let vals : Finset ℝ := (S.image fun x ↦ ‖v x‖).filter fun r ↦ 0 < r
    (vals.image fun r ↦ Int.floor (Real.logb 2 r)).card ≤
      m * (Nat.ceil (Real.logb 2 ((m : ℝ) * (Nat.factorial m : ℝ) * B ^ m + 2)) + 2) := by
  classical
  intro vals
  let K : ℝ := (m : ℝ) * (Nat.factorial m : ℝ) * B ^ m + 2
  have hK2 : 2 ≤ K := by
    dsimp only [K]
    have hnn : 0 ≤ (m : ℝ) * (Nat.factorial m : ℝ) * B ^ m := by positivity
    linarith
  refine card_dyadic_buckets_le_of_no_gap hK2 m vals
    (fun r hr ↦ (Finset.mem_filter.mp hr).2) ?_
  rintro ⟨f, hf_mem, hf_gap⟩
  -- Lift each `f t ∈ vals` to a witness `x t ∈ S` with `‖v (x t)‖ = f t`.
  have hx_ex : ∀ t : Fin (m + 1), ∃ x ∈ S, ‖v x‖ = f t := fun t ↦ by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp (hf_mem t)).1 with ⟨x, hxS, hxe⟩
    exact ⟨x, hxS, hxe⟩
  choose x hxS hxv using hx_ex
  -- `x : Fin (m + 1) → (Fin m → ℝ)` is linearly dependent (more vectors than dimension `m`).
  have hdep_univ : ¬ LinearIndependent ℝ x := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at hcard
    omega
  -- Choose a minimal nonempty linearly dependent subset `T ⊆ Fin (m + 1)`.
  let depSets : Finset (Finset (Fin (m + 1))) :=
    Finset.univ.powerset.filter fun T ↦ ¬ LinearIndependent ℝ (fun t : T ↦ x t.1)
  have hdep_ne : depSets.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_⟩⟩
    intro hli
    exact hdep_univ (hli.comp (fun t ↦ ⟨t, Finset.mem_univ t⟩) fun _ _ h ↦ by simpa using h)
  obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image depSets Finset.card hdep_ne
  have hT_dep : ¬ LinearIndependent ℝ (fun t : T ↦ x t.1) := (Finset.mem_filter.mp hT_mem).2
  have hT_ne : T.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    exact hT_dep (linearIndependent_empty_type)
  -- Let `tmax = T.max'` and `T' = T.erase tmax`. By minimality, `x` on `T'` is independent.
  let tmax : Fin (m + 1) := T.max' hT_ne
  have htmax_T : tmax ∈ T := Finset.max'_mem T hT_ne
  let T' : Finset (Fin (m + 1)) := T.erase tmax
  have hT'_li : LinearIndependent ℝ (fun t : T' ↦ x t.1) := by
    by_contra hnot
    have hT'_mem : T' ∈ depSets :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hnot⟩
    have hle := hT_min T' hT'_mem
    have hlt : T'.card < T.card := Finset.card_erase_lt_of_mem htmax_T
    omega
  -- Since `x tmax ≠ 0` (as `0 < ‖v (x tmax)‖`), `T'` must be nonempty (`s = T'.card ≥ 1`).
  have hxtmax_ne : x tmax ≠ 0 := by
    intro h0
    have hpos := (Finset.mem_filter.mp (hf_mem tmax)).2
    rw [← hxv tmax, h0, map_zero, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  let s : ℕ := T'.card
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hT'0 : T' = ∅ := Finset.card_eq_zero.mp (by omega)
    have hTeq : T = {tmax} := by
      ext t
      simp only [Finset.mem_singleton]
      constructor
      · intro ht
        by_contra hne
        have : t ∈ T' := Finset.mem_erase.mpr ⟨hne, ht⟩
        rw [hT'0] at this; exact Finset.notMem_empty _ this
      · rintro rfl; exact htmax_T
    apply hT_dep
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨t, ht⟩
    have ht_eq : t = tmax := by rw [hTeq, Finset.mem_singleton] at ht; exact ht
    have hsum : g ⟨tmax, htmax_T⟩ • x tmax = 0 := by
      have h1 : Finset.univ = ({⟨tmax, htmax_T⟩} : Finset T) := by
        ext ⟨u, hu⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        rw [hTeq, Finset.mem_singleton] at hu; exact hu
      rw [h1, Finset.sum_singleton] at hg
      exact hg
    have hg0 : g ⟨tmax, htmax_T⟩ = 0 := (smul_eq_zero.mp hsum).resolve_right hxtmax_ne
    have hsub : (⟨t, ht⟩ : T) = ⟨tmax, htmax_T⟩ := Subtype.ext ht_eq
    rw [hsub]; exact hg0
  have hs_le_m : s ≤ m := by
    have h1 := hT'_li.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at h1
    exact h1
  -- `x tmax ∈ span {x t | t ∈ T'}` since `T'` is independent and `T` is dependent.
  have hxtmax_span : x tmax ∈ Submodule.span ℝ (Set.range fun t : T' ↦ x t.1) := by
    rw [Fintype.not_linearIndependent_iff] at hT_dep
    obtain ⟨g, hg_sum, ⟨t₀, ht₀⟩, hg0⟩ := hT_dep
    have hsplit_sum : g ⟨tmax, htmax_T⟩ • x tmax +
        ∑ t : T', g ⟨t.1, Finset.mem_of_mem_erase t.2⟩ • x t.1 = 0 := by
      have h1 := Finset.add_sum_erase (s := (Finset.univ : Finset T))
        (f := fun t : T ↦ g t • x t.1) (a := ⟨tmax, htmax_T⟩) (Finset.mem_univ _)
      rw [hg_sum] at h1
      have hbij : ∑ t ∈ (Finset.univ : Finset T).erase ⟨tmax, htmax_T⟩, g t • x t.1 =
          ∑ t : T', g ⟨t.1, Finset.mem_of_mem_erase t.2⟩ • x t.1 := by
        refine Finset.sum_bij (fun t ht ↦ ⟨t.1, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp ht).1 (Subtype.ext h), t.2⟩⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : T' ↦ z.1) h))
          (fun t _ ↦ ⟨⟨t.1, Finset.mem_of_mem_erase t.2⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase t.2 (congrArg Subtype.val h),
              Finset.mem_univ _⟩, Subtype.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [← hbij, h1]
    have hgmax_ne : g ⟨tmax, htmax_T⟩ ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hsplit_sum
      have hall0 := Fintype.linearIndependent_iff.mp hT'_li
        (fun t : T' ↦ g ⟨t.1, Finset.mem_of_mem_erase t.2⟩) hsplit_sum
      by_cases ht0 : t₀ = tmax
      · subst ht0; exact hg0 h0
      · exact hg0 (hall0 ⟨t₀, Finset.mem_erase.mpr ⟨ht0, ht₀⟩⟩)
    let a : T' → ℝ := fun t ↦ -(g ⟨t.1, Finset.mem_of_mem_erase t.2⟩ / g ⟨tmax, htmax_T⟩)
    have ha : ∑ t : T', a t • x t.1 = x tmax := by
      have hscale : ∑ t : T', a t • x t.1 =
          -(g ⟨tmax, htmax_T⟩)⁻¹ • ∑ t : T', g ⟨t.1, Finset.mem_of_mem_erase t.2⟩ • x t.1 := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [smul_smul]; congr 1; dsimp only [a]; ring
      have hneg : ∑ t : T', g ⟨t.1, Finset.mem_of_mem_erase t.2⟩ • x t.1 =
          -(g ⟨tmax, htmax_T⟩ • x tmax) := eq_neg_of_add_eq_zero_right hsplit_sum
      rw [hscale, hneg, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hgmax_ne, one_smul]
    rw [← ha]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  -- Enumerate `T'` by `eT : Fin s ≃ T'` and pick `s` coordinates preserving independence.
  let eT : Fin s ≃ T' := (Fintype.equivFinOfCardEq (Fintype.card_coe T')).symm
  let u : Fin s → EuclideanSpace ℝ (Fin m) := fun i ↦ WithLp.toLp 2 (x (eT i).1)
  have hu_li : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hx_sum : ∑ t : T', a (eT.symm t) • x t.1 = 0 := by
      ext l
      have hl := congrArg (fun y : EuclideanSpace ℝ (Fin m) ↦ y.ofLp l) ha
      rw [← Equiv.sum_comp eT]
      simpa [u, WithLp.ofLp_sum, WithLp.ofLp_smul] using hl
    have := Fintype.linearIndependent_iff.mp hT'_li (fun t ↦ a (eT.symm t)) hx_sum (eT i)
    simpa using this
  obtain ⟨coords, _, hu_proj_li⟩ := exists_coords_linearIndependent hu_li
  -- Form the `s × s` invertible integer matrix `A l i = x (eT i).1 (coords l)`.
  let A : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun l i ↦ x (eT i).1 (coords l)
  have hA_det_ne : A.det ≠ 0 := by
    have hAt_row : LinearIndependent ℝ (fun i : Fin s ↦ Aᵀ i) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have hsum : ∑ i : Fin s, a i •
          (WithLp.toLp 2 (fun l : Fin s ↦ (u i).ofLp (coords l)) :
            EuclideanSpace ℝ (Fin s)) = 0 := by
        ext l
        have hl := congrFun ha l
        simpa [A, u, WithLp.ofLp_sum, WithLp.ofLp_smul] using hl
      exact Fintype.linearIndependent_iff.mp hu_proj_li a hsum
    have hunit : IsUnit Aᵀ := Matrix.linearIndependent_row_iff_isUnit.mp hAt_row
    rw [← Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det Aᵀ |>.mp hunit).ne_zero
  -- `|A.det| ≥ 1` because `A` has integer entries.
  have hA_int : ∀ l i, ∃ c : ℤ, A l i = (c : ℝ) := fun l i ↦ by
    rcases hS_int _ (hxS (eT i).1) (coords l) with ⟨c, hc, _⟩
    exact ⟨c, hc⟩
  have hdet_ge1 : 1 ≤ |A.det| := by
    choose cz hcz using hA_int
    let Az : Matrix (Fin s) (Fin s) ℤ := Matrix.of cz
    have hmap : Az.map (Int.castRingHom ℝ) = A := by ext l i; simpa [Az] using (hcz l i).symm
    have hdet_eq : A.det = (Az.det : ℝ) := by
      rw [← hmap]
      exact (RingHom.map_det (Int.castRingHom ℝ) Az).symm
    have hne_z : Az.det ≠ 0 := fun h0 ↦ hA_det_ne (by rw [hdet_eq, h0, Int.cast_zero])
    have hge_z : (1 : ℤ) ≤ |Az.det| := Int.one_le_abs hne_z
    rw [hdet_eq]
    exact_mod_cast hge_z
  -- Unique coefficients `a : Fin s → ℝ` with `∑ i, a i • x (eT i).1 = x tmax`.
  obtain ⟨a₀, ha₀⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxtmax_span
  let a : Fin s → ℝ := fun i ↦ a₀ (eT i)
  have ha_eq : ∑ i : Fin s, a i • x (eT i).1 = x tmax := by
    rw [← ha₀, ← Equiv.sum_comp eT]
  -- By Cramer's rule, `A.det * a i = (A.updateCol i b).det`, so `|A.det * a i| ≤ s! * B ^ s`.
  let b_vec : Fin s → ℝ := fun l ↦ x tmax (coords l)
  have hAb : A.mulVec a = b_vec := by
    ext l
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, b_vec]
    have hl := congrFun ha_eq (coords l)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hl
  have hcoeff_bd : ∀ i : Fin s, |A.det * a i| ≤ (Nat.factorial m : ℝ) * B ^ m := by
    intro i
    have hcramer : A.det * a i = (A.updateCol i b_vec).det := by
      have h2 : A.adjugate.mulVec (A.mulVec a) = A.det • a := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hAb] at h2
      have h3 := congrFun h2 i
      rw [Pi.smul_apply, smul_eq_mul] at h3
      rw [← h3, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
    rw [hcramer]
    have hM_bd : ∀ l r : Fin s, |A.updateCol i b_vec l r| ≤ B := fun l r ↦ by
      by_cases hr : r = i
      · subst hr
        simp only [Matrix.updateCol_self, b_vec]
        rcases hS_int _ (hxS tmax) (coords l) with ⟨c, hc, hle⟩
        rwa [hc]
      · simp only [Matrix.updateCol_ne hr, A, Matrix.of_apply]
        rcases hS_int _ (hxS (eT r).1) (coords l) with ⟨c, hc, hle⟩
        rwa [hc]
    have hs_bd := abs_det_le_factorial_mul_pow (A.updateCol i b_vec) hM_bd
    have hfac_le : (Nat.factorial s : ℝ) ≤ (Nat.factorial m : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le hs_le_m)
    have hpow_le : B ^ s ≤ B ^ m := pow_le_pow_right₀ hB hs_le_m
    exact hs_bd.trans (mul_le_mul hfac_le hpow_le (pow_nonneg (zero_le_one.trans hB) _)
      (Nat.cast_nonneg _))
  -- Apply `v` to `A.det • x tmax = ∑ i, (A.det * a i) • x (eT i).1` and use `hf_gap`.
  have hv_comb : A.det • v (x tmax) = ∑ i : Fin s, (A.det * a i) • v (x (eT i).1) := by
    rw [← ha_eq, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_smul]
  have hnorm_le : |A.det| * f tmax ≤
      ∑ i : Fin s, ((Nat.factorial m : ℝ) * B ^ m) * f (eT i).1 := by
    calc |A.det| * f tmax
        = ‖A.det • v (x tmax)‖ := by rw [norm_smul, Real.norm_eq_abs, hxv tmax]
      _ = ‖∑ i : Fin s, (A.det * a i) • v (x (eT i).1)‖ := by rw [hv_comb]
      _ ≤ ∑ i : Fin s, ‖(A.det * a i) • v (x (eT i).1)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin s, ((Nat.factorial m : ℝ) * B ^ m) * f (eT i).1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, hxv (eT i).1]
          exact mul_le_mul_of_nonneg_right (hcoeff_bd i)
            (Finset.mem_filter.mp (hf_mem (eT i).1)).2.le
  -- Every `t ∈ T'` has `t < tmax`, hence `K * f t < f tmax`.
  have hgap_all : ∀ t : Fin (m + 1), t < tmax → K * f t < f tmax := by
    have hmono : ∀ a b : Fin (m + 1), a < b → K * f a < f b := by
      intro a b hab
      have hstep : ∀ d : ℕ, ∀ i : Fin (m + 1), (hi : i.val + d + 1 < m + 1) →
          K * f i < f ⟨i.val + d + 1, hi⟩ := by
        intro d
        induction d with
        | zero =>
          intro i hi
          have h1 := hf_gap ⟨i.val, by omega⟩
          exact h1
        | succ d' ihd =>
          intro i hi
          have hmid : i.val + d' + 1 < m + 1 := by omega
          have h1 := ihd i hmid
          have h2 := hf_gap ⟨i.val + d' + 1, by omega⟩
          have hf_pos : 0 < f ⟨i.val + d' + 1, hmid⟩ :=
            (Finset.mem_filter.mp (hf_mem _)).2
          have hlt : f ⟨i.val + d' + 1, hmid⟩ < f ⟨i.val + d' + 1 + 1, hi⟩ := by
            have : f ⟨i.val + d' + 1, hmid⟩ ≤ K * f ⟨i.val + d' + 1, hmid⟩ :=
              le_mul_of_one_le_left hf_pos.le (by linarith)
            exact lt_of_le_of_lt this h2
          exact lt_trans h1 hlt
      have hd : a.val + (b.val - a.val - 1) + 1 = b.val := by omega
      have h := hstep (b.val - a.val - 1) a (by omega)
      have hb_eq : (⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ : Fin (m + 1)) = b :=
        Fin.ext hd
      rwa [hb_eq] at h
    exact fun t ht ↦ hmono t tmax ht
  have hf_tmax_pos : 0 < f tmax := (Finset.mem_filter.mp (hf_mem tmax)).2
  have hK_pos : 0 < K := by linarith
  have hsum_lt : ∑ i : Fin s, ((Nat.factorial m : ℝ) * B ^ m) * f (eT i).1 <
      f tmax := by
    have heach : ∀ i : Fin s, f (eT i).1 < f tmax / K := fun i ↦ by
      have hlt : (eT i).1 < tmax := lt_of_le_of_ne
        (Finset.le_max' T (eT i).1 (Finset.mem_of_mem_erase (eT i).2))
        (Finset.ne_of_mem_erase (eT i).2)
      rw [lt_div_iff₀' hK_pos]
      exact hgap_all (eT i).1 hlt
    have hsum_strict : ∑ i : Fin s, ((Nat.factorial m : ℝ) * B ^ m) * f (eT i).1 <
        ∑ _i : Fin s, ((Nat.factorial m : ℝ) * B ^ m) * (f tmax / K) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
      exact mul_lt_mul_of_pos_left (heach i) (by positivity)
    calc ∑ i : Fin s, ((Nat.factorial m : ℝ) * B ^ m) * f (eT i).1
        < (s : ℝ) * (((Nat.factorial m : ℝ) * B ^ m) * (f tmax / K)) := by
          simpa using hsum_strict
      _ ≤ (m : ℝ) * (((Nat.factorial m : ℝ) * B ^ m) * (f tmax / K)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs_le_m) (by positivity)
      _ = ((m : ℝ) * (Nat.factorial m : ℝ) * B ^ m / K) * f tmax := by ring
      _ ≤ 1 * f tmax := by
          refine mul_le_mul_of_nonneg_right ?_ hf_tmax_pos.le
          rw [div_le_one hK_pos]
          dsimp only [K]; linarith
      _ = f tmax := one_mul _
  have hge_ftmax : f tmax ≤ |A.det| * f tmax := le_mul_of_one_le_left hf_tmax_pos.le hdet_ge1
  linarith

end DyadicBands

end

end Papers.arxiv_1209_4893
