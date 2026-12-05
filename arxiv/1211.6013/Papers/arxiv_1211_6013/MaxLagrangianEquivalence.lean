module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehrdad Mahdavi, Tianbao Yang, Rong Jin,
   "Online Stochastic Optimization with Multiple Objectives", arXiv:1211.6013 (v1),
   https://arxiv.org/abs/1211.6013. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1211_6013.Defs
public import PaperLib.Optimization.FirstOrder.ConvexGradient

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Max-Lagrangian Equivalence and Interior KKT Stationarity (Section 4.2)

Equivalence between the multi-multiplier saddle-point problem, the
simplex-augmented Lagrangian saddle-point problem, and the single-multiplier
max-constraint Lagrangian, together with interior KKT stationarity for
Mehrdad Mahdavi, Tianbao Yang, and Rong Jin, *Online Stochastic Optimization with Multiple
Objectives* (`arXiv:1211.6013v1`).

## Main declarations

- `simplex_weighted_sum_le_sup`, `exists_simplex_weighted_sum_eq_sup`: simplex-maximum identities
  for $\max_{i \in [m]} y_i = \max_{\alpha \in \Delta_m} \sum_{i=1}^m \alpha_i y_i$.
- `simplexLagrangian`, `IsSimplexSaddlePoint`: simplex-weighted Lagrangian and saddle point.
- `isSaddlePoint_of_isSimplexSaddlePoint`, `isSimplexSaddlePoint_of_isSaddlePoint`,
  `isSimplexSaddlePoint_iff_isSaddlePoint`, `isMaxSaddlePoint_of_isSimplexSaddlePoint`: exact
  correspondence between `IsSaddlePoint` and `IsSimplexSaddlePoint`.
- `isMaxSaddlePoint_of_isSaddlePoint`, `exists_isSaddlePoint_sum_eq_of_isMaxSaddlePoint`,
  `exists_isSimplexSaddlePoint_of_isMaxSaddlePoint`, `isMaxSaddlePoint_iff_exists_isSaddlePoint`,
  `isMaxSaddlePoint_iff_exists_isSimplexSaddlePoint`, `max_lagrangian_dual_eq_zero_of_strict_feas`:
  full bidirectional equivalence between `IsSaddlePoint`, `IsSimplexSaddlePoint`, and
  `IsMaxSaddlePoint`, and vanishing multipliers under strict feasibility.
- `kkt_grad_eq_zero_of_isSaddlePoint_interior`: interior KKT stationarity
  $\nabla \bar{f}_0(w^*) + \sum_{i=1}^m \lambda_i^* \nabla \bar{f}_i(w^*) = 0$.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open scoped InnerProductSpace RealInnerProductSpace
open PaperLib.Optimization.FirstOrder

public section

namespace Papers.arxiv_1211_6013

/-! ### Simplex Maximum Identity and Proposition 1 -/

section SimplexMaxAndProp1

/-- Every convex combination over `probSimplex m` of `lam * y i` (with `0 ≤ lam`) is bounded
above by `lam * max_i y i`. -/
theorem simplex_weighted_sum_le_sup {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) {alpha : Fin m → ℝ} (halpha : alpha ∈ probSimplex m) :
    ∑ i : Fin m, alpha i * (lam * y i) ≤
      lam * (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ y) := by
  let S := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ y
  rcases halpha with ⟨hnonneg, hsum⟩
  calc ∑ i : Fin m, alpha i * (lam * y i)
      ≤ ∑ i : Fin m, alpha i * (lam * S) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hyi : y i ≤ S := Finset.le_sup' y (Finset.mem_univ i)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyi hlam) (hnonneg i)
    _ = (∑ i : Fin m, alpha i) * (lam * S) := (Finset.sum_mul _ _ _).symm
    _ = lam * S := by rw [hsum, one_mul]

/-- A Dirac vertex of `probSimplex m` attains equality in the simplex-maximum identity. -/
theorem exists_simplex_weighted_sum_eq_sup {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ)
    {lam : ℝ} (_hlam : 0 ≤ lam) :
    ∃ alpha ∈ probSimplex m,
      ∑ i : Fin m, alpha i * (lam * y i) =
        lam * (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ y) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ y
  refine ⟨Pi.single i₀ 1, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · by_cases hi : i = i₀
    · subst hi
      simp
    · simp [hi]
  · simp
  · rw [hi₀, Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i₀))

/-- Complementary slackness and primal feasibility implied by `IsSaddlePoint`: every constraint
satisfies `fbar i wStar ≤ gamma i`, and `lamStar i * (fbar i wStar - gamma i) = 0`. -/
private theorem saddlePoint_feas_and_slack {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ} {R : ℝ}
    {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsSaddlePoint fbar0 fbar gamma R wStar lamStar) :
    (∀ i : Fin m, fbar i wStar ≤ gamma i) ∧
      (∀ i : Fin m, lamStar i * (fbar i wStar - gamma i) = 0) := by
  rcases hsaddle with ⟨_, hlam_nonneg, _, hdual⟩
  have hfeas : ∀ i : Fin m, fbar i wStar ≤ gamma i := by
    intro i
    let lam' : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 fun j ↦ if j = i then lamStar i + 1 else lamStar j
    have hlam' : ∀ j : Fin m, 0 ≤ lam' j := by
      intro j
      change 0 ≤ (if j = i then lamStar i + 1 else lamStar j)
      split_ifs with hj
      · linarith [hlam_nonneg i]
      · exact hlam_nonneg j
    have hle := hdual lam' hlam'
    simp only [expectedLagrangian_def] at hle
    have hsum : ∑ j : Fin m, lam' j * (fbar j wStar - gamma j) ≤
        ∑ j : Fin m, lamStar j * (fbar j wStar - gamma j) := by linarith
    have hdiff : ∑ j ∈ Finset.univ,
        (lam' j * (fbar j wStar - gamma j) - lamStar j * (fbar j wStar - gamma j)) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      linarith
    rw [Finset.sum_eq_single i] at hdiff
    · have hi_val : lam' i = lamStar i + 1 := by
        change (if i = i then lamStar i + 1 else lamStar i) = lamStar i + 1
        simp
      rw [hi_val] at hdiff
      linarith
    · intro j _ hj
      have hj_val : lam' j = lamStar j := by
        change (if j = i then lamStar i + 1 else lamStar j) = lamStar j
        simp [hj]
      rw [hj_val, sub_self]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))
  refine ⟨hfeas, fun i ↦ ?_⟩
  have hnonpos : lamStar i * (fbar i wStar - gamma i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg i) (sub_nonpos.mpr (hfeas i))
  let lam0 : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun j ↦ if j = i then 0 else lamStar j
  have hlam0 : ∀ j : Fin m, 0 ≤ lam0 j := by
    intro j
    change 0 ≤ (if j = i then 0 else lamStar j)
    split_ifs
    · exact le_rfl
    · exact hlam_nonneg j
  have hle0 := hdual lam0 hlam0
  simp only [expectedLagrangian_def] at hle0
  have hdiff0 : ∑ j ∈ Finset.univ,
      (lam0 j * (fbar j wStar - gamma j) - lamStar j * (fbar j wStar - gamma j)) ≤ 0 := by
    rw [Finset.sum_sub_distrib]
    linarith
  rw [Finset.sum_eq_single i] at hdiff0
  · have hi0 : lam0 i = 0 := by
      change (if i = i then 0 else lamStar i) = 0
      simp
    rw [hi0, zero_mul, zero_sub] at hdiff0
    linarith
  · intro j _ hj
    have hj0 : lam0 j = lamStar j := by
      change (if j = i then 0 else lamStar j) = lamStar j
      simp [hj]
    rw [hj0, sub_self]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ i))

/-- Proposition 1 (`\label{prop:1}`, forward direction): if `(wStar, lamStar)` is a saddle point
of the expected Lagrangian, then `(wStar, ∑ i, lamStar i)` is a saddle
point of the max-constraint Lagrangian. -/
theorem isMaxSaddlePoint_of_isSaddlePoint {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    (hm : 0 < m) {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ} {R : ℝ}
    {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsSaddlePoint fbar0 fbar gamma R wStar lamStar) :
    IsMaxSaddlePoint hm fbar0 fbar gamma R wStar (∑ i : Fin m, lamStar i) := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let g : H → ℝ := fun w ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ fbar i w - gamma i
  let lamA : ℝ := ∑ i : Fin m, lamStar i
  obtain ⟨hfeas, hslack⟩ := saddlePoint_feas_and_slack hsaddle
  rcases hsaddle with ⟨hwStar, hlam_nonneg, hprimal, _⟩
  have hlamA_nonneg : 0 ≤ lamA := Finset.sum_nonneg fun i _ ↦ hlam_nonneg i
  have hg_star_nonpos : g wStar ≤ 0 := by
    rw [Finset.sup'_le_iff]
    intro i _
    exact sub_nonpos.mpr (hfeas i)
  have hcomp_max : lamA * g wStar = 0 := by
    rcases eq_or_lt_of_le hlamA_nonneg with hzero | hpos
    · rw [← hzero, zero_mul]
    · obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
      have hlam_i₀ : 0 < lamStar i₀ :=
        lt_of_le_of_ne (hlam_nonneg i₀) (Ne.symm hi₀)
      have hact : fbar i₀ wStar - gamma i₀ = 0 :=
        (mul_eq_zero.mp (hslack i₀)).resolve_left hlam_i₀.ne'
      have hg_ge : 0 ≤ g wStar := by
        rw [← hact]
        exact Finset.le_sup' (fun i ↦ fbar i wStar - gamma i) (Finset.mem_univ i₀)
      have hg_eq : g wStar = 0 := le_antisymm hg_star_nonpos hg_ge
      rw [hg_eq, mul_zero]
  have hsum_slack : ∑ i : Fin m, lamStar i * (fbar i wStar - gamma i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hslack i
  refine ⟨hwStar, hlamA_nonneg, fun w hw ↦ ?_, fun lam hlam ↦ ?_⟩
  · have hpr := hprimal w hw
    simp only [expectedLagrangian_def] at hpr
    have hupper : ∑ i : Fin m, lamStar i * (fbar i w - gamma i) ≤ lamA * g w := by
      calc ∑ i : Fin m, lamStar i * (fbar i w - gamma i)
          ≤ ∑ i : Fin m, lamStar i * g w := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun j ↦ fbar j w - gamma j) (Finset.mem_univ i))
              (hlam_nonneg i)
        _ = lamA * g w := (Finset.sum_mul _ _ _).symm
    linarith
  · have hnonpos : lam * g wStar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam hg_star_nonpos
    linarith

/-- Under strict primal feasibility at `wStar`, any max-Lagrangian dual optimum `lamA` and any
vector dual optimum `lamStar` both vanish, giving `lamA = ∑ i, lamStar i = 0`. -/
theorem max_lagrangian_dual_eq_zero_of_strict_feas {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    (hm : 0 < m) {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ} {R : ℝ}
    {wStar : H} {lamA : ℝ} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hmax : IsMaxSaddlePoint hm fbar0 fbar gamma R wStar lamA)
    (hsaddle : IsSaddlePoint fbar0 fbar gamma R wStar lamStar)
    (hstrict : ∀ i : Fin m, fbar i wStar < gamma i) :
    lamA = 0 ∧ ∑ i : Fin m, lamStar i = 0 := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let g : H → ℝ := fun w ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ fbar i w - gamma i
  obtain ⟨_, hslack⟩ := saddlePoint_feas_and_slack hsaddle
  rcases hmax with ⟨_, hlamA_nonneg, _, hmax_dual⟩
  have hg_neg : g wStar < 0 := by
    rw [Finset.sup'_lt_iff]
    intro i _
    exact sub_neg.mpr (hstrict i)
  have h0 := hmax_dual 0 le_rfl
  have hlamA_zero : lamA = 0 := by
    by_contra hne0
    have hpos : 0 < lamA := lt_of_le_of_ne hlamA_nonneg (Ne.symm hne0)
    have hneg : lamA * g wStar < 0 := mul_neg_of_pos_of_neg hpos hg_neg
    linarith
  have hsum_zero : ∑ i : Fin m, lamStar i = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne_i : fbar i wStar - gamma i ≠ 0 := sub_ne_zero.mpr (hstrict i).ne
    exact (mul_eq_zero.mp (hslack i)).resolve_right hne_i
  exact ⟨hlamA_zero, hsum_zero⟩

/-- Interior KKT stationarity for `IsSaddlePoint`: if `‖wStar‖ < R` and all objective and
constraint functions are differentiable at `wStar`, then
`gradFbar0 wStar + ∑ i, lamStar i • gradFbar i wStar = 0`. -/
theorem kkt_grad_eq_zero_of_isSaddlePoint_interior
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {m : ℕ} {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ}
    {R : ℝ} {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)}
    {gradFbar0 : H → H} {gradFbar : Fin m → H → H}
    (hsaddle : IsSaddlePoint fbar0 fbar gamma R wStar lamStar)
    (hint : ‖wStar‖ < R)
    (hg0 : HasGradientAt fbar0 (gradFbar0 wStar) wStar)
    (hgi : ∀ i : Fin m, HasGradientAt (fbar i) (gradFbar i wStar) wStar) :
    gradFbar0 wStar + ∑ i : Fin m, lamStar i • gradFbar i wStar = 0 := by
  let L_w : H → ℝ := fun w ↦ expectedLagrangian fbar0 fbar gamma w lamStar
  let g_star : H := gradFbar0 wStar + ∑ i : Fin m, lamStar i • gradFbar i wStar
  have hderiv : HasFDerivAt L_w (innerSL ℝ g_star) wStar := by
    have h0 : HasFDerivAt fbar0 (innerSL ℝ (gradFbar0 wStar)) wStar :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mp hg0
    have hsum : HasFDerivAt (fun w ↦ ∑ i : Fin m, lamStar i * (fbar i w - gamma i))
        (∑ i : Fin m, lamStar i • innerSL ℝ (gradFbar i wStar)) wStar := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hi : HasFDerivAt (fun w ↦ fbar i w - gamma i)
          (innerSL ℝ (gradFbar i wStar)) wStar :=
        (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgi i)).sub_const (gamma i)
      have hi_smul : (lamStar i • fun w ↦ fbar i w - gamma i) =
          fun w ↦ lamStar i * (fbar i w - gamma i) := by
        ext w
        simp only [Pi.smul_apply, smul_eq_mul]
      rw [← hi_smul]
      exact hi.const_smul (lamStar i)
    have hadd := h0.add hsum
    have hlin : innerSL ℝ (gradFbar0 wStar) +
        ∑ i : Fin m, lamStar i • innerSL ℝ (gradFbar i wStar) = innerSL ℝ g_star := by
      simp only [g_star, map_add, map_sum, map_smul]
    rwa [hlin] at hadd
  have hlocal : IsLocalMin L_w wStar := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds wStar (sub_pos.mpr hint)) ?_
    intro w hw
    have hw_ball : w ∈ primalBall R := by
      rw [mem_primalBall_iff]
      rw [dist_eq_norm] at hw
      calc ‖w‖ = ‖(w - wStar) + wStar‖ := by abel_nf
        _ ≤ ‖w - wStar‖ + ‖wStar‖ := norm_add_le _ _
        _ ≤ R := by linarith
    exact hsaddle.2.2.1 w hw_ball
  have hzero := hlocal.hasFDerivAt_eq_zero hderiv
  exact innerSL_inj.mp (hzero.trans (map_zero (innerSL ℝ)).symm)

end SimplexMaxAndProp1

/-! ### Simplex-Augmented Lagrangian and Exact Saddle-Point Correspondence -/

section SimplexSaddleEquivalence

/-- The simplex-weighted Lagrangian
$\bar{f}_0(w) + \sum_{i=1}^m p_i \lambda (\bar{f}_i(w) - \gamma_i)$ appearing in the
saddle-point reformulation of `\label{prop:1}`. -/
@[expose] def simplexLagrangian {H : Type*} {m : ℕ} (fbar0 : H → ℝ) (fbar : Fin m → H → ℝ)
    (gamma : Fin m → ℝ) (w : H) (lamA : ℝ) (p : Fin m → ℝ) : ℝ :=
  fbar0 w + ∑ i : Fin m, p i * lamA * (fbar i w - gamma i)

theorem simplexLagrangian_def {H : Type*} {m : ℕ} (fbar0 : H → ℝ) (fbar : Fin m → H → ℝ)
    (gamma : Fin m → ℝ) (w : H) (lamA : ℝ) (p : Fin m → ℝ) :
    simplexLagrangian fbar0 fbar gamma w lamA p =
      fbar0 w + ∑ i : Fin m, p i * lamA * (fbar i w - gamma i) := rfl

/-- A primal-dual saddle point $(w_*, \lambda_a, p_*)$ of the simplex-weighted Lagrangian on
$\mathcal{B} \times \mathbb{R}_+ \times \Delta_m$. -/
@[expose] def IsSimplexSaddlePoint {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    (fbar0 : H → ℝ) (fbar : Fin m → H → ℝ) (gamma : Fin m → ℝ) (R : ℝ)
    (wStar : H) (lamA : ℝ) (pStar : Fin m → ℝ) : Prop :=
  wStar ∈ primalBall R ∧ 0 ≤ lamA ∧ pStar ∈ probSimplex m ∧
    (∀ w ∈ primalBall R,
      simplexLagrangian fbar0 fbar gamma wStar lamA pStar ≤
        simplexLagrangian fbar0 fbar gamma w lamA pStar) ∧
    (∀ (lam : ℝ) (p : Fin m → ℝ), 0 ≤ lam → p ∈ probSimplex m →
      simplexLagrangian fbar0 fbar gamma wStar lam p ≤
        simplexLagrangian fbar0 fbar gamma wStar lamA pStar)

/-- Every simplex-weighted saddle point `(wStar, lamA, pStar)` induces a vector saddle point
`(wStar, lamStar)` with `lamStar i = pStar i * lamA` and `lamA = ∑ i, lamStar i`. -/
theorem isSaddlePoint_of_isSimplexSaddlePoint {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ} {R : ℝ}
    {wStar : H} {lamA : ℝ} {pStar : Fin m → ℝ}
    (hsimp : IsSimplexSaddlePoint fbar0 fbar gamma R wStar lamA pStar) :
    let lamStar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ pStar i * lamA
    IsSaddlePoint fbar0 fbar gamma R wStar lamStar ∧ lamA = ∑ i : Fin m, lamStar i := by
  intro lamStar
  rcases hsimp with ⟨hwStar, hlamA, hpStar, hprimal, hdual⟩
  rcases hpStar with ⟨hp_nonneg, hp_sum⟩
  have hsum : lamA = ∑ i : Fin m, lamStar i := by
    change lamA = ∑ i : Fin m, pStar i * lamA
    rw [← Finset.sum_mul, hp_sum, one_mul]
  have hL_eq : ∀ w : H,
      expectedLagrangian fbar0 fbar gamma w lamStar =
        simplexLagrangian fbar0 fbar gamma w lamA pStar := fun _ ↦ rfl
  refine ⟨⟨hwStar, fun i ↦ mul_nonneg (hp_nonneg i) hlamA, fun w hw ↦ ?_, fun lam hlam ↦ ?_⟩, hsum⟩
  · rw [hL_eq wStar, hL_eq w]
    exact hprimal w hw
  · rw [hL_eq wStar]
    let S : ℝ := ∑ i : Fin m, lam i
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hlam i
    rcases eq_or_lt_of_le hS_nonneg with hS_zero | hS_pos
    · have hlam_zero : ∀ i : Fin m, lam i = 0 := by
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hlam i)).mp hS_zero.symm
        exact fun i ↦ hzero i (Finset.mem_univ i)
      have hLHS : expectedLagrangian fbar0 fbar gamma wStar lam =
          simplexLagrangian fbar0 fbar gamma wStar 0 pStar := by
        simp only [expectedLagrangian_def, simplexLagrangian_def, hlam_zero, zero_mul, mul_zero]
      rw [hLHS]
      exact hdual 0 pStar le_rfl ⟨hp_nonneg, hp_sum⟩
    · let p : Fin m → ℝ := fun i ↦ lam i / S
      have hp_mem : p ∈ probSimplex m := by
        refine ⟨fun i ↦ div_nonneg (hlam i) hS_pos.le, ?_⟩
        change ∑ i : Fin m, lam i / S = 1
        rw [← Finset.sum_div, div_self hS_pos.ne']
      have hLHS : expectedLagrangian fbar0 fbar gamma wStar lam =
          simplexLagrangian fbar0 fbar gamma wStar S p := by
        simp only [expectedLagrangian_def, simplexLagrangian_def]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change lam i * (fbar i wStar - gamma i) = (lam i / S) * S * (fbar i wStar - gamma i)
        rw [div_mul_cancel₀ _ hS_pos.ne']
      rw [hLHS]
      exact hdual S p hS_pos.le hp_mem

/-- Exact equivalence between `IsSimplexSaddlePoint` at `(wStar, lamA, pStar)` and
`IsSaddlePoint` at `(wStar, pStar • lamA)` with `0 ≤ lamA` and `pStar ∈ probSimplex m`. -/
theorem isSimplexSaddlePoint_iff_isSaddlePoint {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ} {R : ℝ}
    {wStar : H} {lamA : ℝ} {pStar : Fin m → ℝ} :
    IsSimplexSaddlePoint fbar0 fbar gamma R wStar lamA pStar ↔
      0 ≤ lamA ∧ pStar ∈ probSimplex m ∧
        IsSaddlePoint fbar0 fbar gamma R wStar (WithLp.toLp 2 fun i ↦ pStar i * lamA) := by
  constructor
  · intro hsimp
    exact ⟨hsimp.2.1, hsimp.2.2.1, (isSaddlePoint_of_isSimplexSaddlePoint hsimp).1⟩
  · rintro ⟨hlamA, hpStar, hwStar, _, hprimal, hdual⟩
    refine ⟨hwStar, hlamA, hpStar, fun w hw ↦ hprimal w hw, fun lam p hlam hp ↦ ?_⟩
    let lam' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ p i * lam
    have hlam' : ∀ i : Fin m, 0 ≤ lam' i := fun i ↦ mul_nonneg (hp.1 i) hlam
    exact hdual lam' hlam'

/-- Every vector saddle point `(wStar, lamStar)` lifts to a simplex-weighted saddle point
`(wStar, ∑ i, lamStar i, pStar)` with `lamStar i = pStar i * ∑ j, lamStar j`. -/
theorem isSimplexSaddlePoint_of_isSaddlePoint {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    (hm : 0 < m) {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ} {R : ℝ}
    {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsSaddlePoint fbar0 fbar gamma R wStar lamStar) :
    ∃ pStar : Fin m → ℝ,
      IsSimplexSaddlePoint fbar0 fbar gamma R wStar (∑ i : Fin m, lamStar i) pStar ∧
        ∀ i : Fin m, lamStar i = pStar i * (∑ j : Fin m, lamStar j) := by
  let S : ℝ := ∑ i : Fin m, lamStar i
  have hlam_nonneg : ∀ i : Fin m, 0 ≤ lamStar i := hsaddle.2.1
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hlam_nonneg i
  rcases eq_or_lt_of_le hS_nonneg with hS_zero | hS_pos
  · have hlam_zero : ∀ i : Fin m, lamStar i = 0 := by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hlam_nonneg i)).mp hS_zero.symm
      exact fun i ↦ hzero i (Finset.mem_univ i)
    let i0 : Fin m := ⟨0, hm⟩
    let pStar : Fin m → ℝ := Pi.single i0 1
    have hpStar : pStar ∈ probSimplex m := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases hi : i = i0
        · subst hi
          simp [pStar]
        · simp [pStar, hi]
      · simp [pStar]
    have hfact : ∀ i : Fin m, lamStar i = pStar i * S := by
      intro i
      rw [hlam_zero i, ← hS_zero, mul_zero]
    have hvec : (WithLp.toLp 2 fun i ↦ pStar i * S) = lamStar := by
      ext i
      exact (hfact i).symm
    refine ⟨pStar, ?_, hfact⟩
    rw [isSimplexSaddlePoint_iff_isSaddlePoint]
    exact ⟨hS_nonneg, hpStar, hvec.symm ▸ hsaddle⟩
  · let pStar : Fin m → ℝ := fun i ↦ lamStar i / S
    have hpStar : pStar ∈ probSimplex m := by
      refine ⟨fun i ↦ div_nonneg (hlam_nonneg i) hS_pos.le, ?_⟩
      change ∑ i : Fin m, lamStar i / S = 1
      rw [← Finset.sum_div, div_self hS_pos.ne']
    have hfact : ∀ i : Fin m, lamStar i = pStar i * S := fun i ↦
      (div_mul_cancel₀ (lamStar i) hS_pos.ne').symm
    have hvec : (WithLp.toLp 2 fun i ↦ pStar i * S) = lamStar := by
      ext i
      exact (hfact i).symm
    refine ⟨pStar, ?_, hfact⟩
    rw [isSimplexSaddlePoint_iff_isSaddlePoint]
    exact ⟨hS_nonneg, hpStar, hvec.symm ▸ hsaddle⟩

/-- Every simplex-weighted saddle point `(wStar, lamA, pStar)` yields a max-constraint saddle
point `(wStar, lamA)`. -/
theorem isMaxSaddlePoint_of_isSimplexSaddlePoint {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    (hm : 0 < m) {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ} {R : ℝ}
    {wStar : H} {lamA : ℝ} {pStar : Fin m → ℝ}
    (hsimp : IsSimplexSaddlePoint fbar0 fbar gamma R wStar lamA pStar) :
    IsMaxSaddlePoint hm fbar0 fbar gamma R wStar lamA := by
  obtain ⟨hsaddle, hsum⟩ := isSaddlePoint_of_isSimplexSaddlePoint hsimp
  rw [hsum]
  exact isMaxSaddlePoint_of_isSaddlePoint hm hsaddle

end SimplexSaddleEquivalence

/-! ### Unconditional Convex Converse via Geometric Hahn-Banach Separation -/

section ConvexConverse

/-- Finite-dimensional basis expansion of a bounded linear functional on
`ℝ × EuclideanSpace ℝ (Fin m)`. -/
private theorem strongDual_prod_euclideanSpace_apply {m : ℕ}
    (φ : StrongDual ℝ (ℝ × EuclideanSpace ℝ (Fin m)))
    (z0 : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    φ (z0, z) = z0 * φ (1, 0) + ∑ i : Fin m, z i * φ (0, EuclideanSpace.single i 1) := by
  have hdecomp :
      (z0, z) = z0 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) +
        ∑ i : Fin m, z i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · ext j
      have hproj :
          (z0 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) +
            ∑ i : Fin m, z i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))).2 j =
            ∑ i : Fin m, z i * EuclideanSpace.single i (1 : ℝ) j := by
        rw [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum]
        change EuclideanSpace.proj j (∑ i : Fin m, z i • EuclideanSpace.single i (1 : ℝ)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [smul_eq_mul]
      rw [hproj, Finset.sum_eq_single j]
      · simp [EuclideanSpace.single]
      · intro i _ hij
        simp [EuclideanSpace.single, Ne.symm hij]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
  calc φ (z0, z)
      = φ (z0 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) +
          ∑ i : Fin m, z i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))) :=
        congrArg φ hdecomp
    _ = z0 * φ (1, 0) + ∑ i : Fin m, z i * φ (0, EuclideanSpace.single i 1) := by
        simp only [map_add, map_sum, map_smul, smul_eq_mul]

/-- Complementary slackness and primal feasibility implied by `IsMaxSaddlePoint`. -/
private theorem maxSaddlePoint_feas_and_comp {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    (hm : 0 < m) {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ} {R : ℝ}
    {wStar : H} {lamA : ℝ}
    (hmax : IsMaxSaddlePoint hm fbar0 fbar gamma R wStar lamA) :
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let g : H → ℝ := fun w ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ fbar i w - gamma i
    (∀ i : Fin m, fbar i wStar - gamma i ≤ 0) ∧ lamA * g wStar = 0 := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let g : H → ℝ := fun w ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ fbar i w - gamma i
  rcases hmax with ⟨_, hlamA_nonneg, _, hdual⟩
  have hplus := hdual (lamA + 1) (by linarith)
  have hg_nonpos : g wStar ≤ 0 := by linarith
  have h0 := hdual 0 le_rfl
  have hcomp_ge : 0 ≤ lamA * g wStar := by linarith
  have hcomp_le : lamA * g wStar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlamA_nonneg hg_nonpos
  refine ⟨fun i ↦ ?_, le_antisymm hcomp_le hcomp_ge⟩
  exact (Finset.le_sup' (fun j ↦ fbar j wStar - gamma j) (Finset.mem_univ i)).trans hg_nonpos

/-- Proposition 1 (`\label{prop:1}`, unconditional convex converse): if `fbar0` and every `fbar i`
are convex on `primalBall R`, then every max-constraint saddle point `(wStar, lamA)` comes from a
vector saddle point `(wStar, lamStar)` with `lamA = ∑ i, lamStar i`. -/
theorem exists_isSaddlePoint_sum_eq_of_isMaxSaddlePoint
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {m : ℕ}
    (hm : 0 < m) {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ} {R : ℝ}
    {wStar : H} {lamA : ℝ}
    (hf0_conv : ConvexOn ℝ (primalBall R) fbar0)
    (hf_conv : ∀ i : Fin m, ConvexOn ℝ (primalBall R) (fbar i))
    (hmax : IsMaxSaddlePoint hm fbar0 fbar gamma R wStar lamA) :
    ∃ lamStar : EuclideanSpace ℝ (Fin m),
      IsSaddlePoint fbar0 fbar gamma R wStar lamStar ∧ lamA = ∑ i : Fin m, lamStar i := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let g : H → ℝ := fun w ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ fbar i w - gamma i
  obtain ⟨hfeas, hcomp⟩ := maxSaddlePoint_feas_and_comp hm hmax
  rcases hmax with ⟨hwStar, hlamA_nonneg, hprimal, _⟩
  let E := ℝ × EuclideanSpace ℝ (Fin m)
  let S : Set E := {p | ∃ w ∈ primalBall R,
    fbar0 w - fbar0 wStar ≤ p.1 ∧ ∀ i : Fin m, fbar i w - gamma i ≤ p.2 i}
  let C : Set E := {p | p.1 + lamA * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ p.2 i) < 0}
  have hC_eq : C = ⋂ i : Fin m, {p : E | p.1 + lamA * p.2 i < 0} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, C]
    constructor
    · intro hp i
      have hle : p.2 i ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ p.2 j :=
        Finset.le_sup' (fun j ↦ p.2 j) (Finset.mem_univ i)
      have hmul := mul_le_mul_of_nonneg_left hle hlamA_nonneg
      linarith
    · intro hp
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin m ↦ p.2 j)
      rw [hi₀]
      exact hp i₀
  have hC_open : IsOpen C := by
    rw [hC_eq]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    have hcont : Continuous (fun p : E ↦ p.1 + lamA * p.2 i) :=
      continuous_fst.add
        (continuous_const.mul ((EuclideanSpace.proj i).continuous.comp continuous_snd))
    exact isOpen_lt hcont continuous_const
  have hC_conv : Convex ℝ C := by
    rw [hC_eq]
    refine convex_iInter fun i p hp q hq a b ha hb hab ↦ ?_
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    have hlin : (a • p + b • q).1 + lamA * (a • p + b • q).2 i =
        a * (p.1 + lamA * p.2 i) + b * (q.1 + lamA * q.2 i) := by
      change (a * p.1 + b * q.1) + lamA * (a * p.2 i + b * q.2 i) = _
      ring
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      linarith
    · have h1 : a * (p.1 + lamA * p.2 i) < 0 := mul_neg_of_pos_of_neg ha_pos hp
      have h2 : b * (q.1 + lamA * q.2 i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hq.le
      linarith
  have hS_conv : Convex ℝ S := by
    rintro p ⟨w₁, hw₁, hp0, hpi⟩ q ⟨w₂, hw₂, hq0, hqi⟩ a b ha hb hab
    refine ⟨a • w₁ + b • w₂, convex_primalBall R hw₁ hw₂ ha hb hab, ?_, fun i ↦ ?_⟩
    · have hf0 := hf0_conv.2 hw₁ hw₂ ha hb hab
      simp only [smul_eq_mul] at hf0
      change fbar0 (a • w₁ + b • w₂) - fbar0 wStar ≤ a * p.1 + b * q.1
      calc fbar0 (a • w₁ + b • w₂) - fbar0 wStar
          ≤ a * fbar0 w₁ + b * fbar0 w₂ - (a + b) * fbar0 wStar := by
            rw [hab, one_mul]
            linarith
        _ = a * (fbar0 w₁ - fbar0 wStar) + b * (fbar0 w₂ - fbar0 wStar) := by ring
        _ ≤ a * p.1 + b * q.1 := by gcongr
    · have hfi := (hf_conv i).2 hw₁ hw₂ ha hb hab
      simp only [smul_eq_mul] at hfi
      change fbar i (a • w₁ + b • w₂) - gamma i ≤ a * p.2 i + b * q.2 i
      calc fbar i (a • w₁ + b • w₂) - gamma i
          ≤ a * fbar i w₁ + b * fbar i w₂ - (a + b) * gamma i := by
            rw [hab, one_mul]
            linarith
        _ = a * (fbar i w₁ - gamma i) + b * (fbar i w₂ - gamma i) := by ring
        _ ≤ a * p.2 i + b * q.2 i :=
          add_le_add (mul_le_mul_of_nonneg_left (hpi i) ha)
            (mul_le_mul_of_nonneg_left (hqi i) hb)
  have hDisj : Disjoint C S := by
    rw [Set.disjoint_left]
    rintro p hp ⟨w, hw, hp0, hpi⟩
    have hg_le : g w ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ p.2 i := by
      rw [Finset.sup'_le_iff]
      intro i _
      exact (hpi i).trans (Finset.le_sup' (fun j ↦ p.2 j) (Finset.mem_univ i))
    have hmul : lamA * g w ≤ lamA * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ p.2 i) :=
      mul_le_mul_of_nonneg_left hg_le hlamA_nonneg
    have hpr := hprimal w hw
    have hp' : p.1 + lamA * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ p.2 i) < 0 := hp
    linarith
  obtain ⟨φ, u, hφC, hφS⟩ := geometric_hahn_banach_open hC_conv hC_open hS_conv hDisj
  let a : ℝ := φ (1, 0)
  let b : Fin m → ℝ := fun i ↦ φ (0, EuclideanSpace.single i 1)
  have hφ_apply : ∀ (z0 : ℝ) (z : EuclideanSpace ℝ (Fin m)),
      φ (z0, z) = z0 * a + ∑ i : Fin m, z i * b i := fun z0 z ↦
    strongDual_prod_euclideanSpace_apply φ z0 z
  have h0S : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) ∈ S :=
    ⟨wStar, hwStar, by simp, fun i ↦ hfeas i⟩
  have hu_le : u ≤ 0 := by
    have h := hφS _ h0S
    have h0eq : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) = (0 : E) := rfl
    rw [h0eq, map_zero] at h
    exact h
  have hneg1C : ((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) ∈ C := by
    rw [hC_eq, Set.mem_iInter]
    intro i
    change (-1 : ℝ) + lamA * (0 : ℝ) < 0
    linarith
  have ha_pos : 0 < a := by
    have h := hφC _ hneg1C
    rw [hφ_apply] at h
    simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h
    linarith
  have hu_eq : u = 0 := by
    by_contra hu_ne
    have hu_lt : u < 0 := lt_of_le_of_ne hu_le hu_ne
    let t : ℝ := (-u) / (2 * a)
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hu_lt) (by positivity)
    have htC : (-t, (0 : EuclideanSpace ℝ (Fin m))) ∈ C := by
      rw [hC_eq, Set.mem_iInter]
      intro i
      change (-t) + lamA * (0 : ℝ) < 0
      linarith
    have h := hφC _ htC
    rw [hφ_apply] at h
    simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h
    have hta : (-t) * a = u / 2 := by
      dsimp only [t]
      field_simp [ha_pos.ne']
    linarith
  have hb_nonneg : ∀ i : Fin m, 0 ≤ b i := by
    intro i
    have hiS : ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) ∈ S := by
      refine ⟨wStar, hwStar, by simp, fun j ↦ ?_⟩
      have hsingle_nonneg : 0 ≤ EuclideanSpace.single i (1 : ℝ) j := by
        by_cases hji : j = i
        · subst hji
          simp [EuclideanSpace.single]
        · simp [EuclideanSpace.single, hji]
      exact (hfeas j).trans hsingle_nonneg
    have h := hφS _ hiS
    rw [hu_eq] at h
    exact h
  let lamStar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ b i / a
  have hlamStar_nonneg : ∀ i : Fin m, 0 ≤ lamStar i := fun i ↦
    div_nonneg (hb_nonneg i) ha_pos.le
  have hsum_lamStar : ∑ i : Fin m, lamStar i = (∑ i : Fin m, b i) / a := by
    change ∑ i : Fin m, b i / a = (∑ i : Fin m, b i) / a
    rw [Finset.sum_div]
  have hsum_le : ∑ i : Fin m, lamStar i ≤ lamA := by
    by_contra hgt
    push Not at hgt
    set eps : ℝ := (∑ i : Fin m, lamStar i - lamA) / 2 with heps_def
    have heps : 0 < eps := by rw [heps_def]; linarith
    let p : E := (-lamA - eps, WithLp.toLp 2 fun _ ↦ (1 : ℝ))
    have hpC : p ∈ C := by
      rw [hC_eq, Set.mem_iInter]
      intro i
      change (-lamA - eps) + lamA * (1 : ℝ) < 0
      linarith
    have h := hφC p hpC
    rw [hu_eq, hφ_apply] at h
    simp only [one_mul] at h
    have hsum_lt : (∑ i : Fin m, b i) / a < lamA + eps := by
      rw [div_lt_iff₀ ha_pos]
      linarith
    rw [← hsum_lamStar] at hsum_lt
    linarith [heps_def]
  have hsum_ge : lamA ≤ ∑ i : Fin m, lamStar i := by
    by_contra hlt
    push Not at hlt
    set eps : ℝ := (lamA - ∑ i : Fin m, lamStar i) / 2 with heps_def
    have heps : 0 < eps := by rw [heps_def]; linarith
    let p : E := (lamA - eps, WithLp.toLp 2 fun _ ↦ (-1 : ℝ))
    have hpC : p ∈ C := by
      rw [hC_eq, Set.mem_iInter]
      intro i
      change (lamA - eps) + lamA * (-1 : ℝ) < 0
      linarith
    have h := hφC p hpC
    rw [hu_eq, hφ_apply] at h
    simp only [neg_mul, one_mul, Finset.sum_neg_distrib] at h
    have hlt_sum : lamA - eps < (∑ i : Fin m, b i) / a := by
      rw [lt_div_iff₀ ha_pos]
      linarith
    rw [← hsum_lamStar] at hlt_sum
    linarith [heps_def]
  have hsum_eq : lamA = ∑ i : Fin m, lamStar i := le_antisymm hsum_ge hsum_le
  have hsum_mul_eq : ∀ w : H,
      ∑ i : Fin m, (fbar i w - gamma i) * b i =
        a * ∑ i : Fin m, lamStar i * (fbar i w - gamma i) := by
    intro w
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (fbar i w - gamma i) * b i = a * ((b i / a) * (fbar i w - gamma i))
    field_simp [ha_pos.ne']
  have hslack_sum : ∑ i : Fin m, lamStar i * (fbar i wStar - gamma i) = 0 := by
    have hle0 : ∑ i : Fin m, lamStar i * (fbar i wStar - gamma i) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlamStar_nonneg i) (hfeas i)
    have hqS : ((0 : ℝ), WithLp.toLp 2 fun i ↦ fbar i wStar - gamma i) ∈ S :=
      ⟨wStar, hwStar, by simp, fun i ↦ le_rfl⟩
    have h := hφS _ hqS
    rw [hu_eq, hφ_apply] at h
    simp only [zero_mul, zero_add] at h
    rw [hsum_mul_eq wStar] at h
    have hge0 : 0 ≤ ∑ i : Fin m, lamStar i * (fbar i wStar - gamma i) :=
      nonneg_of_mul_nonneg_right h ha_pos
    exact le_antisymm hle0 hge0
  have hL_star : expectedLagrangian fbar0 fbar gamma wStar lamStar = fbar0 wStar := by
    simp [expectedLagrangian_def, hslack_sum]
  refine ⟨lamStar, ⟨hwStar, hlamStar_nonneg, fun w hw ↦ ?_, fun lam hlam ↦ ?_⟩, hsum_eq⟩
  · have hqS : (fbar0 w - fbar0 wStar, WithLp.toLp 2 fun i ↦ fbar i w - gamma i) ∈ S :=
      ⟨w, hw, le_rfl, fun i ↦ le_rfl⟩
    have h := hφS _ hqS
    rw [hu_eq, hφ_apply] at h
    rw [hsum_mul_eq w] at h
    have hfac :
        0 ≤ a * ((fbar0 w - fbar0 wStar) + ∑ i : Fin m, lamStar i * (fbar i w - gamma i)) := by
      linarith
    have hpos_sum :
        0 ≤ (fbar0 w - fbar0 wStar) + ∑ i : Fin m, lamStar i * (fbar i w - gamma i) :=
      nonneg_of_mul_nonneg_right hfac ha_pos
    rw [hL_star, expectedLagrangian_def]
    linarith
  · rw [hL_star, expectedLagrangian_def]
    have hle0 : ∑ i : Fin m, lam i * (fbar i wStar - gamma i) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i) (hfeas i)
    linarith

/-- Unconditional convex converse in simplex-weighted form: every max-constraint saddle point
`(wStar, lamA)` lifts to a simplex-weighted saddle point `(wStar, lamA, pStar)`. -/
theorem exists_isSimplexSaddlePoint_of_isMaxSaddlePoint
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {m : ℕ}
    (hm : 0 < m) {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ} {R : ℝ}
    {wStar : H} {lamA : ℝ}
    (hf0_conv : ConvexOn ℝ (primalBall R) fbar0)
    (hf_conv : ∀ i : Fin m, ConvexOn ℝ (primalBall R) (fbar i))
    (hmax : IsMaxSaddlePoint hm fbar0 fbar gamma R wStar lamA) :
    ∃ pStar : Fin m → ℝ, IsSimplexSaddlePoint fbar0 fbar gamma R wStar lamA pStar := by
  obtain ⟨lamStar, hsaddle, hsum⟩ :=
    exists_isSaddlePoint_sum_eq_of_isMaxSaddlePoint hm hf0_conv hf_conv hmax
  obtain ⟨pStar, hsimp, _⟩ := isSimplexSaddlePoint_of_isSaddlePoint hm hsaddle
  exact ⟨pStar, hsum ▸ hsimp⟩

/-- Bidirectional equivalence between `IsMaxSaddlePoint` and `IsSaddlePoint` with matching
multiplier sum under convexity on `primalBall R`. -/
theorem isMaxSaddlePoint_iff_exists_isSaddlePoint
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {m : ℕ}
    (hm : 0 < m) {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ} {R : ℝ}
    {wStar : H} {lamA : ℝ}
    (hf0_conv : ConvexOn ℝ (primalBall R) fbar0)
    (hf_conv : ∀ i : Fin m, ConvexOn ℝ (primalBall R) (fbar i)) :
    IsMaxSaddlePoint hm fbar0 fbar gamma R wStar lamA ↔
      ∃ lamStar : EuclideanSpace ℝ (Fin m),
        IsSaddlePoint fbar0 fbar gamma R wStar lamStar ∧ lamA = ∑ i : Fin m, lamStar i := by
  constructor
  · exact exists_isSaddlePoint_sum_eq_of_isMaxSaddlePoint hm hf0_conv hf_conv
  · rintro ⟨lamStar, hsaddle, rfl⟩
    exact isMaxSaddlePoint_of_isSaddlePoint hm hsaddle

/-- Bidirectional equivalence between `IsMaxSaddlePoint` and `IsSimplexSaddlePoint` under
convexity on `primalBall R`. -/
theorem isMaxSaddlePoint_iff_exists_isSimplexSaddlePoint
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {m : ℕ}
    (hm : 0 < m) {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ} {R : ℝ}
    {wStar : H} {lamA : ℝ}
    (hf0_conv : ConvexOn ℝ (primalBall R) fbar0)
    (hf_conv : ∀ i : Fin m, ConvexOn ℝ (primalBall R) (fbar i)) :
    IsMaxSaddlePoint hm fbar0 fbar gamma R wStar lamA ↔
      ∃ pStar : Fin m → ℝ, IsSimplexSaddlePoint fbar0 fbar gamma R wStar lamA pStar := by
  constructor
  · exact exists_isSimplexSaddlePoint_of_isMaxSaddlePoint hm hf0_conv hf_conv
  · rintro ⟨pStar, hsimp⟩
    exact isMaxSaddlePoint_of_isSimplexSaddlePoint hm hsimp

end ConvexConverse

end Papers.arxiv_1211_6013
