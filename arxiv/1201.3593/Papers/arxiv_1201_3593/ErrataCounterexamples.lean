module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua Zhou, Kenneth Lange, "Path Following in
   the Exact Penalty Method of Convex Programming", arXiv:1201.3593 (v1),
   https://arxiv.org/abs/1201.3593. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1201_3593.ExactPenalty
public import Papers.arxiv_1201_3593.ExamplesDenoising
public import Papers.arxiv_1201_3593.ExamplesDenoisingODE
public import Papers.arxiv_1201_3593.ExamplesPart1
public import Papers.arxiv_1201_3593.ExamplesPart2
public import Papers.arxiv_1201_3593.PathODESpecializations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiling Counterexamples to Source Discrepancies in `arXiv:1201.3593`

Self-contained, machine-checked Lean 4 counterexamples (under standard Lean axioms) on canonical
carriers demonstrating each of the five mathematical discrepancies documented in
`Papers/arxiv-1201.3593/README.md` (`## Formalization Notes`) for Hua Zhou and Kenneth Lange,
*Path Following in the Exact Penalty Method of Convex Programming* (`arXiv:1201.3593v1`):

1. **Proposition 2.2 (lines 198–212)**: coercivity equivalence `E_{ρ₁}` coercive ↔
   `E_{ρ₂}` coercive (`0 < ρ₁ < ρ₂`) fails when `f` is unbounded below (`f(x) = e^{-x} - x`,
   `h₁(x) = x ≤ 0`), even though `f` is strictly convex, Slater's condition holds, and `x* = 0` is
   the unique feasible minimizer (`erratum1_coercivity_counterexample`).
2. **Section 3 (line 353)**: extraneous factor of `ρ` in the null-space reparameterized inactive
   gradient `∇_y [-ρ ∑ g_i(w + Yy) + ...]` compared to `Yᵀ u_{\bar Z}`
   (`erratum2_nullSpace_rho_counterexample`).
3. **Section 4, Example 4.1 (lines 416–419)**: sign reversal on the Region 4
   unit-circle arc ODE (`‖x‖² = 1, x₀ < 0`), verified at `x = (-3/5, 4/5)`, `ω₁ = 0`
   (`erratum3_halfDisk_arc_sign_counterexample`).
4. **Section 4, Example 4.6 (line 628)**: omission of `-ρ d²ν₁(x) 1_{ν₁(X) < 0}` from the
   upper-left saddle block `ε(ρ) Dᵀ D - ω_{Z_I} d²ν₁(x) 1_{ν₁(X) = 0}` in the violated regime
   `ν₁(X) < 0`, verified at `X₀ = diag(-1, 1)` (`erratum4_sdp_line628_hessian_counterexample`).
5. **Section 4, Example 4.7 (Eqs. (23)–(24), lines 707–713)**:
   (a) unconstrained `min_x (f(Bx) + ρ ‖x_-‖₁)` is strictly smaller than `min_u (f(u) + ρ TV₁(u))`
   on a `2 × 2` grid (`erratum5a_tv_reparam_unconstrained_counterexample`);
   (b) `B_{\bar Z}ᵀ d²f B_{\bar Z}` has rank at most `mn` and is singular whenever `|\bar Z| > mn`
   (`erratum5b_lassoReducedHessian_singular_when_Z_empty`).
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped BigOperators Gradient InnerProductSpace Matrix

namespace Papers.arxiv_1201_3593

/-! ### 1. Proposition 2.2 (lines 198–212): Coercivity Equivalence -/

/-- **Counterexample to coercivity equivalence across penalty parameters**:
There exists a smooth strictly convex program `P` on `ℝ` (`f(x) = e^{-x} - x`, `h₁(x) = x ≤ 0`)
satisfying Slater's condition with feasible global minimizer `0`, such that `E_2` is coercive
(`→ +∞` along `cocompact ℝ`) while `E_{1/2}` is not coercive (`E_{1/2}(x) → -∞` as `x → +∞`). -/
theorem erratum1_coercivity_counterexample :
    ∃ (P : ConvProgram ℝ Empty (Fin 1)),
      P.IsConvexProgram ∧
      ContDiff ℝ ⊤ P.obj ∧
      (∀ j, ContDiff ℝ ⊤ (P.ineqCon j)) ∧
      TauCeti.HasSlaterCondition {x : ℝ | ∀ i : Empty, P.eqCon i x = 0} P.ineqCon ∧
      P.IsFeasible 0 ∧ IsMinOn P.obj P.feasibleSet 0 ∧
      Tendsto (P.exactPenalty 2) (cocompact ℝ) atTop ∧
      ¬ Tendsto (P.exactPenalty (1 / 2)) (cocompact ℝ) atTop := by
  rcases exists_convexProgram_coercive_exactPenalty_not_coercive with
    ⟨P, hc1, hc2, hcv, hsl, hf, hm, ht2, hnt⟩
  exact ⟨P, hcv, hc1, hc2, hsl, hf, hm, ht2, hnt⟩

/-! ### 2. Section 3 (line 353): Extraneous `ρ` in Null-Space Reparameterization -/

/-- **Counterexample to the null-space reparameterized inactive gradient formula**:
With `x = w + Y y` on `ℝ²` (`w = (0, 1)`, `Y = !![0; 1]`, `y = ![0]`, `ρ = 2`), `g₀(x) = x₀`
(`g₀(w) = 0`), and `h₀(x) = x₁` (`h₀(w) = 1 > 0`, so `0 ∈ P_I`), the true reduced inactive gradient
is `Yᵀ u_{\bar Z}(w) = ![1]`, whereas the `ρ`-scaled formula `∇_y [ρ h₀(w + Yy)]` equals
`![2] ≠ ![1]`. -/
theorem erratum2_nullSpace_rho_counterexample :
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let Y : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x.ofLp 0
    let h : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x.ofLp 1
    let ρ : ℝ := 2
    let trueRHS : Fin 1 → ℝ := Yᵀ *ᵥ (inactiveGradSumOn (∅ : Finset (Fin 1)) ∅ {0} g h
      (nullSpaceReparam w Y y)).ofLp
    let paperRHS : Fin 1 → ℝ :=
      (gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦
        ρ * h 0 (nullSpaceReparam w Y z)) y).ofLp
    trueRHS = ![1] ∧ paperRHS = ![2] ∧ trueRHS ≠ paperRHS := by
  intro w Y y g h ρ trueRHS paperRHS
  have hxy : nullSpaceReparam w Y y = w := by
    ext i; fin_cases i <;> simp [nullSpaceReparam_apply, w, Y, y]
  have hL0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap) w :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 2)).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).hasFDerivAt
  have hgrad_h0 : (gradient (h 0) w).ofLp = ![0, 1] := by
    have hg : HasGradientAt (h 0) (WithLp.toLp 2 ![0, 1]) w := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hL0.congr_fderiv (ContinuousLinearMap.ext fun d ↦ ?_)
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
      simp [Fin.sum_univ_two]
    rw [hg.gradient]
  have htrue : trueRHS = ![1] := by
    ext j; fin_cases j
    dsimp only [trueRHS]
    rw [hxy, inactiveGradSumOn_def]
    simp [Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hgrad_h0]
  have hdiff_h0 : DifferentiableAt ℝ (h 0) (nullSpaceReparam w Y y) := by
    rw [hxy]; exact hL0.differentiableAt
  have hgrad_comp : (gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦
      h 0 (nullSpaceReparam w Y z)) y).ofLp = ![1] := by
    rw [gradient_comp_nullSpaceReparam w Y hdiff_h0, hxy, hgrad_h0]
    ext j; fin_cases j
    simp [Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpaper : paperRHS = ![2] := by
    have hdiff_c : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦
        h 0 (nullSpaceReparam w Y z)) y :=
      hdiff_h0.comp y (hasFDerivAt_nullSpaceReparam w Y y).differentiableAt
    have hg_smul : gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦
        ρ * h 0 (nullSpaceReparam w Y z)) y =
        ρ • gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ h 0 (nullSpaceReparam w Y z)) y := by
      have hg : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦
          ρ * h 0 (nullSpaceReparam w Y z))
          (ρ • gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ h 0 (nullSpaceReparam w Y z)) y) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        simpa [map_smul] using hdiff_c.hasFDerivAt.const_mul ρ
      exact hg.gradient
    have hg0 : (gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦
        h 0 (nullSpaceReparam w Y z)) y).ofLp 0 = 1 := congrFun hgrad_comp 0
    ext j; fin_cases j
    dsimp only [paperRHS]
    rw [hg_smul, WithLp.ofLp_smul]
    change ρ * (gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦
      h 0 (nullSpaceReparam w Y z)) y).ofLp 0 = 2
    rw [hg0]
    norm_num [ρ]
  refine ⟨htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  intro h_eq
  have h0 := congrFun h_eq 0
  norm_num at h0

/-! ### 3. Example 4.1 (lines 416–419): Arc ODE Sign Reversal -/

/-- **Counterexample to the unit-circle arc ODE sign**:
At the unit-circle arc point `x = (-3/5, 4/5)` (`‖x‖² = 1, x₀ < 0`) with `ω₁ = 0`, the saddle
system `M *ᵥ v = -![-1, 0, 0] = ![1, 0, 0]` (`M = [[1, 0, -3/5], [0, 1, 4/5], [-3/5, 4/5, 0]]`)
has unique solution `v = ![16/25, 12/25, -3/5]`, whereas the negated formula
`![-16/25, -12/25, 3/5]` yields `M *ᵥ paperRHS = ![-1, 0, 0] ≠ ![1, 0, 0]`. -/
theorem erratum3_halfDisk_arc_sign_counterexample :
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, (-3 / 5 : ℝ); 0, 1, 4 / 5; -3 / 5, 4 / 5, 0]
    let trueRHS : Fin 3 → ℝ := ![16 / 25, 12 / 25, -3 / 5]
    let paperRHS : Fin 3 → ℝ := ![-16 / 25, -12 / 25, 3 / 5]
    IsUnit M ∧ M *ᵥ trueRHS = ![1, 0, 0] ∧ M *ᵥ paperRHS = ![-1, 0, 0] ∧
      trueRHS ≠ paperRHS := by
  intro M trueRHS paperRHS
  have hcirc : (-3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 := by norm_num
  have hinv := halfDisk_region4_explicit_matrix_inv (om₀ := 0) (by norm_num) hcirc
  have hM_eq : !![1 + (0 : ℝ), 0, (-3 / 5 : ℝ); 0, 1 + 0, 4 / 5; -3 / 5, 4 / 5, 0] = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hunit : IsUnit M := hM_eq ▸ hinv.1
  have htrue : M *ᵥ trueRHS = ![1, 0, 0] := by
    ext i; fin_cases i <;>
      simp only [M, trueRHS, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      norm_num
  have hpaper : M *ᵥ paperRHS = ![-1, 0, 0] := by
    ext i; fin_cases i <;>
      simp only [M, paperRHS, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      norm_num
  refine ⟨hunit, htrue, hpaper, ?_⟩
  intro h_eq
  have h0 := congrFun h_eq 0
  norm_num [trueRHS, paperRHS] at h0

/-! ### 4. Example 4.6 (line 628): Missing `-ρ d²ν₁(x) 1_{ν₁(X) < 0}` in Regularized SDP ODE -/

/-- **Counterexample to the violated-regime regularized SDP saddle block**:
At a non-degenerate `2 × 2` matrix `X₀` with simple minimum eigenvalue `ν₁(X₀) < 0` and
`(kl, kl)`-entry of `d²(-ν₁)(x₀)` equal to `1`, with `ε₀ = 1`, `ρ₀ = 1`, and `om₀ = 0`, the
repaired upper-left saddle block `sdpRegHessianBlock 1 1 0 x₀` exceeds
`ε₀ Dᵀ D - om₀ d²ν₁(x₀) 1_{ν₁ = 0}` by `1` in its `(kl, kl)`-entry. -/
theorem erratum4_sdp_line628_hessian_counterexample :
    ∃ (x₀ : EuclideanSpace ℝ (LowerTriIndex 2)) (kl : LowerTriIndex 2),
      Matrix.minEigenvalue (symmOfLowerTriVec x₀.ofLp) < 0 ∧
      sdpRegHessianBlock 1 1 0 x₀ kl kl =
        ((1 : ℝ) • ((duplicationMatrix 2)ᵀ * duplicationMatrix 2)) kl kl + 1 := by
  obtain ⟨x₀, _, kl, hmin_neg, _, hhess⟩ := exists_nondegenerate_sdp_line628_hessian_nonzero
  refine ⟨x₀, kl, hmin_neg, ?_⟩
  have hne0 : Matrix.minEigenvalue (symmOfLowerTriVec x₀.ofLp) ≠ 0 := hmin_neg.ne
  rw [sdpRegHessianBlock_def]
  simp only [hmin_neg, ↓reduceIte, hne0, add_zero, one_smul, Matrix.add_apply, hhess]

/-! ### 5. Example 4.7 (Eqs. (23)–(24), lines 707–713) -/

/-- Nonzero signed `4`-cycle vector in `ker(Vᵀ)` on a `2 × 2` image grid. -/
def cycleKernelVec2x2 : TVEdge 2 2 ⊕ Unit → ℝ
  | Sum.inl (Sum.inl ⟨_, 0⟩) => 1
  | Sum.inl (Sum.inr ⟨1, _⟩) => 1
  | Sum.inl (Sum.inl ⟨_, 1⟩) => -1
  | Sum.inl (Sum.inr ⟨0, _⟩) => -1
  | Sum.inr () => 0

private lemma sum_fin2_succ_lt (g : {i : Fin 2 // i.1 + 1 < 2} → ℝ) :
    ∑ x : {i : Fin 2 // i.1 + 1 < 2}, g x = g ⟨0, by decide⟩ := by
  have huniv : (Finset.univ : Finset {i : Fin 2 // i.1 + 1 < 2}) = {⟨0, by decide⟩} := by
    ext ⟨i, hi⟩; fin_cases i <;> simp at hi ⊢
  rw [huniv, Finset.sum_singleton]

private lemma tvAugMatrix_transpose_mulVec_cycleKernelVec2x2 :
    (tvAugMatrix 2 2)ᵀ *ᵥ cycleKernelVec2x2 = 0 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, sum_fin2_succ_lt, Fin.sum_univ_two, tvAugMatrix_def, tvDiffMatrix_def,
      cycleKernelVec2x2, Matrix.of_apply, Pi.zero_apply] <;>
    norm_num

private lemma tvPseudoinv_mulVec_cycleKernelVec2x2 :
    tvPseudoinv 2 2 *ᵥ cycleKernelVec2x2 = 0 := by
  rw [tvPseudoinv_def, ← Matrix.mulVec_mulVec, tvAugMatrix_transpose_mulVec_cycleKernelVec2x2,
    Matrix.mulVec_zero]

/-- Concrete `2 × 2` target image `[[0, 1], [-1, -2]]` with anisotropic TV equal to `6`. -/
def counterexampleImage2x2 : Fin 2 × Fin 2 → ℝ
  | (0, 0) => 0
  | (1, 0) => -1
  | (1, 1) => -2
  | (0, 1) => 1

private lemma anisotropicTV_counterexampleImage2x2 :
    anisotropicTV counterexampleImage2x2 = 6 := by
  simp only [anisotropicTV_def, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_fin2_succ_lt,
    Fin.sum_univ_two, tvDiffMatrix_mulVec_inl, tvDiffMatrix_mulVec_inr, counterexampleImage2x2]
  norm_num

private lemma sum_abs_counterexample_lift :
    let x₀ : TVEdge 2 2 ⊕ Unit → ℝ :=
      tvAugMatrix 2 2 *ᵥ counterexampleImage2x2 + cycleKernelVec2x2
    ∑ e : TVEdge 2 2, |x₀ (Sum.inl e)| = 4 := by
  intro x₀
  simp only [x₀, Pi.add_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_fin2_succ_lt,
    Fin.sum_univ_two, tvAugMatrix_mulVec_inl, tvDiffMatrix_mulVec_inl, tvDiffMatrix_mulVec_inr,
    cycleKernelVec2x2, counterexampleImage2x2]
  norm_num

private lemma denoiseAnisoObj_counterexample_lower_bound (u : Fin 2 × Fin 2 → ℝ) :
    let f : (Fin 2 × Fin 2 → ℝ) → ℝ := fun v ↦
      (1 / 2 : ℝ) * ∑ p : Fin 2 × Fin 2, (v p - counterexampleImage2x2 p) ^ 2
    (13 / 25 : ℝ) ≤ denoiseAnisoObj f (1 / 10) u := by
  intro f
  have htv_tri : (6 : ℝ) ≤ anisotropicTV u +
      2 * ∑ p : Fin 2 × Fin 2, |u p - counterexampleImage2x2 p| := by
    have h10 : (⟨(0 : Fin 2).1 + 1, by decide⟩ : Fin 2) = 1 := rfl
    have htv_u : anisotropicTV u =
        |u (1, 0) - u (0, 0)| + |u (1, 1) - u (0, 1)| +
        |u (0, 1) - u (0, 0)| + |u (1, 1) - u (1, 0)| := by
      simp only [anisotropicTV_def, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_fin2_succ_lt,
        Fin.sum_univ_two, tvDiffMatrix_mulVec_inl, tvDiffMatrix_mulVec_inr, h10]
      ring
    have hsum_d : ∑ p : Fin 2 × Fin 2, |u p - counterexampleImage2x2 p| =
        |u (0, 0) - 0| + |u (0, 1) - 1| + |u (1, 0) - (-1)| + |u (1, 1) - (-2)| := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, counterexampleImage2x2]
      ring
    rw [htv_u, hsum_d]
    have h1 : (1 : ℝ) ≤ |u (1, 0) - u (0, 0)| + |u (1, 0) - (-1)| + |u (0, 0) - 0| := by
      have := abs_add_le (u (1, 0) - u (0, 0)) ((u (0, 0) - 0) - (u (1, 0) - (-1)))
      have hsub : |(u (0, 0) - 0) - (u (1, 0) - (-1))| ≤ |u (0, 0) - 0| + |u (1, 0) - (-1)| :=
        abs_sub _ _
      have heq : |(u (1, 0) - u (0, 0)) + ((u (0, 0) - 0) - (u (1, 0) - (-1)))| = 1 := by
        have : (u (1, 0) - u (0, 0)) + ((u (0, 0) - 0) - (u (1, 0) - (-1))) = -1 := by ring
        rw [this, abs_neg, abs_one]
      linarith
    have h2 : (3 : ℝ) ≤ |u (1, 1) - u (0, 1)| + |u (1, 1) - (-2)| + |u (0, 1) - 1| := by
      have := abs_add_le (u (1, 1) - u (0, 1)) ((u (0, 1) - 1) - (u (1, 1) - (-2)))
      have hsub : |(u (0, 1) - 1) - (u (1, 1) - (-2))| ≤ |u (0, 1) - 1| + |u (1, 1) - (-2)| :=
        abs_sub _ _
      have heq : |(u (1, 1) - u (0, 1)) + ((u (0, 1) - 1) - (u (1, 1) - (-2)))| = 3 := by
        have : (u (1, 1) - u (0, 1)) + ((u (0, 1) - 1) - (u (1, 1) - (-2))) = -3 := by ring
        rw [this, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have h3 : (1 : ℝ) ≤ |u (0, 1) - u (0, 0)| + |u (0, 1) - 1| + |u (0, 0) - 0| := by
      have := abs_add_le (u (0, 1) - u (0, 0)) ((u (0, 0) - 0) - (u (0, 1) - 1))
      have hsub : |(u (0, 0) - 0) - (u (0, 1) - 1)| ≤ |u (0, 0) - 0| + |u (0, 1) - 1| :=
        abs_sub _ _
      have heq : |(u (0, 1) - u (0, 0)) + ((u (0, 0) - 0) - (u (0, 1) - 1))| = 1 := by
        have : (u (0, 1) - u (0, 0)) + ((u (0, 0) - 0) - (u (0, 1) - 1)) = 1 := by ring
        rw [this, abs_one]
      linarith
    have h4 : (1 : ℝ) ≤ |u (1, 1) - u (1, 0)| + |u (1, 1) - (-2)| + |u (1, 0) - (-1)| := by
      have := abs_add_le (u (1, 1) - u (1, 0)) ((u (1, 0) - (-1)) - (u (1, 1) - (-2)))
      have hsub : |(u (1, 0) - (-1)) - (u (1, 1) - (-2))| ≤
          |u (1, 0) - (-1)| + |u (1, 1) - (-2)| := abs_sub _ _
      have heq : |(u (1, 1) - u (1, 0)) + ((u (1, 0) - (-1)) - (u (1, 1) - (-2)))| = 1 := by
        have : (u (1, 1) - u (1, 0)) + ((u (1, 0) - (-1)) - (u (1, 1) - (-2))) = -1 := by ring
        rw [this, abs_neg, abs_one]
      linarith
    linarith
  have hquad : ∀ p : Fin 2 × Fin 2,
      -(1 / 50 : ℝ) ≤ (1 / 2 : ℝ) * (u p - counterexampleImage2x2 p) ^ 2 -
        (1 / 5 : ℝ) * |u p - counterexampleImage2x2 p| := by
    intro p
    have hsq : 0 ≤ (|u p - counterexampleImage2x2 p| - 1 / 5) ^ 2 := sq_nonneg _
    have habs : |u p - counterexampleImage2x2 p| ^ 2 = (u p - counterexampleImage2x2 p) ^ 2 :=
      sq_abs _
    linarith
  have hsum_q : -(4 / 50 : ℝ) ≤ f u - (1 / 5 : ℝ) *
      ∑ p : Fin 2 × Fin 2, |u p - counterexampleImage2x2 p| := by
    dsimp only [f]
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h4 : -(4 / 50 : ℝ) = ∑ _p : Fin 2 × Fin 2, -(1 / 50 : ℝ) := by simp; norm_num
    rw [h4]
    exact Finset.sum_le_sum fun p _ ↦ hquad p
  rw [denoiseAnisoObj_def]
  linarith

/-- **Counterexample to unconstrained TV-Lasso reparameterization**:
On a `2 × 2` grid (`m = n = 2`), for every `ρ > 0` and quadratic ROF data fidelity
`f(u) = (1/2) ∑ p, (u p - counterexampleImage2x2 p)²`, there exists
`x₀ = V u₀ + c ∈ ℝ^{TVEdge 2 2 ⊕ Unit}` outside `range V` such that `B x₀ = u₀` and
`f(B x₀) + ρ ‖x₀_-‖₁ = 4 ρ < 6 ρ = denoiseAnisoObj f ρ u₀`. Moreover, at `ρ = 1 / 10`, for every
global minimizer `u*` of `denoiseAnisoObj f (1 / 10)`, `V u*` does NOT globally minimize the
unconstrained Lasso objective `f(Bx) + (1 / 10) ‖x_-‖₁` over all `x`. -/
theorem erratum5a_tv_reparam_unconstrained_counterexample {ρ : ℝ} (hρ : 0 < ρ) :
    let f : (Fin 2 × Fin 2 → ℝ) → ℝ := fun u ↦
      (1 / 2 : ℝ) * ∑ p : Fin 2 × Fin 2, (u p - counterexampleImage2x2 p) ^ 2
    let x₀ : TVEdge 2 2 ⊕ Unit → ℝ :=
      tvAugMatrix 2 2 *ᵥ counterexampleImage2x2 + cycleKernelVec2x2
    tvPseudoinv 2 2 *ᵥ x₀ = counterexampleImage2x2 ∧
      f (tvPseudoinv 2 2 *ᵥ x₀) + ρ * ∑ e : TVEdge 2 2, |x₀ (Sum.inl e)| <
        denoiseAnisoObj f ρ counterexampleImage2x2 ∧
      ∀ uStar : Fin 2 × Fin 2 → ℝ,
        IsMinOn (denoiseAnisoObj f (1 / 10)) Set.univ uStar →
        ¬ IsMinOn (fun x : TVEdge 2 2 ⊕ Unit → ℝ ↦
            f (tvPseudoinv 2 2 *ᵥ x) + (1 / 10 : ℝ) * ∑ e : TVEdge 2 2, |x (Sum.inl e)|)
          Set.univ (tvAugMatrix 2 2 *ᵥ uStar) := by
  intro f x₀
  have hBx₀ : tvPseudoinv 2 2 *ᵥ x₀ = counterexampleImage2x2 := by
    dsimp only [x₀]
    rw [Matrix.mulVec_add, tvPseudoinv_mulVec_tvAugMatrix (by decide) (by decide),
      tvPseudoinv_mulVec_cycleKernelVec2x2, add_zero]
  have hf0 : f counterexampleImage2x2 = 0 := by simp [f]
  have hlt : f (tvPseudoinv 2 2 *ᵥ x₀) + ρ * ∑ e : TVEdge 2 2, |x₀ (Sum.inl e)| <
      denoiseAnisoObj f ρ counterexampleImage2x2 := by
    rw [hBx₀, denoiseAnisoObj_def, hf0, sum_abs_counterexample_lift,
      anisotropicTV_counterexampleImage2x2]
    linarith
  refine ⟨hBx₀, hlt, fun uStar _ hmin_unconstrained ↦ ?_⟩
  have hle1 : f (tvPseudoinv 2 2 *ᵥ (tvAugMatrix 2 2 *ᵥ uStar)) +
      (1 / 10 : ℝ) * ∑ e : TVEdge 2 2, |(tvAugMatrix 2 2 *ᵥ uStar) (Sum.inl e)| ≤
      f (tvPseudoinv 2 2 *ᵥ x₀) + (1 / 10 : ℝ) * ∑ e : TVEdge 2 2, |x₀ (Sum.inl e)| :=
    hmin_unconstrained (mem_univ x₀)
  have heq_uStar : f (tvPseudoinv 2 2 *ᵥ (tvAugMatrix 2 2 *ᵥ uStar)) +
      (1 / 10 : ℝ) * ∑ e : TVEdge 2 2, |(tvAugMatrix 2 2 *ᵥ uStar) (Sum.inl e)| =
      denoiseAnisoObj f (1 / 10) uStar := by
    rw [tvPseudoinv_mulVec_tvAugMatrix (by decide) (by decide)]
    simp [denoiseAnisoObj_def, anisotropicTV_def]
  have hx₀_val : f (tvPseudoinv 2 2 *ᵥ x₀) +
      (1 / 10 : ℝ) * ∑ e : TVEdge 2 2, |x₀ (Sum.inl e)| = 2 / 5 := by
    rw [hBx₀, hf0, sum_abs_counterexample_lift]; norm_num
  have hlb := denoiseAnisoObj_counterexample_lower_bound uStar
  linarith

/-- **Counterexample to unconditional invertibility of the reduced TV-Lasso Hessian**:
On a `2 × 2` grid (`m = n = 2`), when no edge coordinates are pinned at zero (`Z = ∅`), the free
index set `LassoFreeIdx ∅` has cardinality `5 > 4 = 2 * 2`, so `B_{\bar Z}ᵀ H B_{\bar Z}` is
singular (`¬ IsUnit (lassoReducedHessian H ∅)`) for every `4 × 4` Hessian matrix `H`. -/
theorem erratum5b_lassoReducedHessian_singular_when_Z_empty
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    Fintype.card (LassoFreeIdx (∅ : Finset (TVEdge 2 2))) = 5 ∧
      ¬ IsUnit (lassoReducedHessian H (∅ : Finset (TVEdge 2 2))) := by
  have hcard : Fintype.card (LassoFreeIdx (∅ : Finset (TVEdge 2 2))) = 5 := by
    have heq : Fintype.card (LassoFreeIdx (∅ : Finset (TVEdge 2 2))) =
        Fintype.card (TVEdge 2 2 ⊕ Unit) := by
      refine Fintype.card_congr ⟨fun x ↦ x.val, fun x ↦ ⟨x, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      cases x with
      | inl e => exact Finset.notMem_empty e
      | inr u => trivial
    rw [heq, Fintype.card_sum, card_tvEdge (by decide) (by decide), Fintype.card_unit]
  refine ⟨hcard, fun hunit ↦ ?_⟩
  have hle := card_lassoFreeIdx_le_of_isUnit H (∅ : Finset (TVEdge 2 2)) hunit
  omega

end Papers.arxiv_1201_3593
