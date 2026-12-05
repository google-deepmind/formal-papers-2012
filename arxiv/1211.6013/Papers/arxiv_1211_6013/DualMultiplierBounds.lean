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

public import Papers.arxiv_1211_6013.MaxLagrangianEquivalence
public import Papers.arxiv_1211_6013.SaddleGapBounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Proposition 1 and Dual Multiplier Upper Bounds (Section 4.2)

Formalization of Proposition 1, Assumption 3, the explicit
dual multiplier upper bound $\sum_{i=1}^m \lambda_i^* \le L / \tau$, and verification of
Assumption 2 from Lipschitz constants for Mehrdad Mahdavi, Tianbao
Yang, and Rong Jin, *Online Stochastic Optimization with Multiple Objectives* (`arXiv:1211.6013v1`).

## Main declarations

- `HasSimplexGradLowerBound`: Assumption 3 bounding $\min_{\alpha \in \Delta_m}
  \|\sum_{i=1}^m \alpha_i \nabla \bar{f}_i(w)\| \ge \tau > 0$.
- `proposition_1_correspondence`: Proposition 1 exact unconditional convex
  correspondence between max-constraint saddle points, vector saddle points with matching sum
  $\lambda_a = \sum_{i=1}^m \lambda_i^*$, and simplex-weighted saddle points.
- `max_lagrangian_dual_eq_sum_of_unique`: uniqueness corollary proving $\lambda_a =
  \sum_{i=1}^m \lambda_i^*$ whenever the optimal max-Lagrangian dual multiplier is unique.
- `max_lagrangian_dual_le_of_isMaxSaddlePoint`, `dual_multiplier_bound`,
  `dual_multiplier_bound_of_isSaddlePoint`: explicit multiplier bounds $\lambda_a \le L / \tau$
  and $\sum_{i=1}^m \lambda_i^* \le L / \tau$ without any uniqueness or isolated-constraint
  assumption.
- `hasBoundedGradients_of_lipschitz`: verification of Assumption 2
  from Lipschitz gradient and constraint bounds.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open scoped InnerProductSpace RealInnerProductSpace
open PaperLib.Optimization.FirstOrder

public section

namespace Papers.arxiv_1211_6013

/-! ### Assumption 3 and Multiplier Upper Bounds -/

section Assumption3AndMultiplierBounds

/-- Assumption 3: uniform positive lower bound `τ > 0` on the norm of every
convex combination of constraint gradients at `w`. -/
@[expose] def HasSimplexGradLowerBound {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {m : ℕ} (gradFbar : Fin m → H → H) (w : H) (tau : ℝ) : Prop :=
  0 < tau ∧ ∀ alpha ∈ probSimplex m, tau ≤ ‖∑ i : Fin m, alpha i • gradFbar i w‖

theorem HasSimplexGradLowerBound_def {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {m : ℕ} (gradFbar : Fin m → H → H) (w : H) (tau : ℝ) :
    HasSimplexGradLowerBound gradFbar w tau ↔
      0 < tau ∧ ∀ alpha ∈ probSimplex m, tau ≤ ‖∑ i : Fin m, alpha i • gradFbar i w‖ :=
  Iff.rfl

/-- Proposition 1 (`\label{prop:1}`, unconditional convex saddle-point correspondence): under
convexity of `fbar0` and every `fbar i` on `primalBall R`, the set of optimal dual multipliers
`lamA` of at `wStar` coincides with both the set of multiplier sums
`∑ i, lamStar i` over vector saddle points `(wStar, lamStar)` of and the set
of multipliers `lamA` of simplex-weighted saddle points `(wStar, lamA, pStar)`, with no uniqueness
or isolated-active-constraint assumption. -/
theorem proposition_1_correspondence
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {m : ℕ} (hm : 0 < m)
    {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ}
    {R : ℝ} {wStar : H} {lamA : ℝ}
    (hf0_conv : ConvexOn ℝ (primalBall R) fbar0)
    (hf_conv : ∀ i : Fin m, ConvexOn ℝ (primalBall R) (fbar i)) :
    (IsMaxSaddlePoint hm fbar0 fbar gamma R wStar lamA ↔
      ∃ lamStar : EuclideanSpace ℝ (Fin m),
        IsSaddlePoint fbar0 fbar gamma R wStar lamStar ∧ lamA = ∑ i : Fin m, lamStar i) ∧
    (IsMaxSaddlePoint hm fbar0 fbar gamma R wStar lamA ↔
      ∃ pStar : Fin m → ℝ, IsSimplexSaddlePoint fbar0 fbar gamma R wStar lamA pStar) :=
  ⟨isMaxSaddlePoint_iff_exists_isSaddlePoint hm hf0_conv hf_conv,
    isMaxSaddlePoint_iff_exists_isSimplexSaddlePoint hm hf0_conv hf_conv⟩

/-- Proposition 1 (`\label{prop:1}`, uniqueness equality): whenever the optimal dual multiplier
`lamA` of the max-constraint Lagrangian at `wStar` is unique, every
vector saddle point `(wStar, lamStar)` of satisfies
`lamA = ∑ i, lamStar i`. Without dual uniqueness, arbitrary pairs `(lamA, lamStar)` need not match
(see `errata_prop1_nonunique_saddle_counterexample`), while the exact unconditional set
correspondence holds via `proposition_1_correspondence`. -/
theorem max_lagrangian_dual_eq_sum_of_unique
    {H : Type*} [NormedAddCommGroup H] {m : ℕ} (hm : 0 < m)
    {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ}
    {R : ℝ} {wStar : H} {lamA : ℝ} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hunique : ∀ lam' : ℝ, IsMaxSaddlePoint hm fbar0 fbar gamma R wStar lam' → lam' = lamA)
    (hsaddle : IsSaddlePoint fbar0 fbar gamma R wStar lamStar) :
    lamA = ∑ i : Fin m, lamStar i :=
  (hunique (∑ i : Fin m, lamStar i) (isMaxSaddlePoint_of_isSaddlePoint hm hsaddle)).symm

private theorem tendsto_right_slope_zero_of_hasFDerivAt {φ : ℝ → ℝ} {L : ℝ →L[ℝ] ℝ}
    (hφ : HasFDerivAt φ L 0) :
    Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (L 1)) := by
  have hiff := hasFDerivAt_iff_tendsto.mp hφ
  have hwithin : Filter.Tendsto (fun t : ℝ ↦ ‖t - 0‖⁻¹ * ‖φ t - φ 0 - L (t - 0)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    hiff.mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds] at hwithin ⊢
  intro eps heps
  refine (hwithin eps heps).and self_mem_nhdsWithin |>.mono fun t ⟨ht_dist, ht_pos⟩ ↦ ?_
  have ht0 : 0 < t := ht_pos
  simp only [sub_zero, Real.norm_eq_abs, abs_of_pos ht0, dist_zero_right] at ht_dist
  have habs_nonneg : 0 ≤ t⁻¹ * |φ t - φ 0 - L t| := by positivity
  rw [abs_of_nonneg habs_nonneg] at ht_dist
  have hLt : L t = t * L 1 := by
    have h1 : t = t • (1 : ℝ) := ((smul_eq_mul t 1).trans (mul_one t)).symm
    conv_lhs => rw [h1]
    rw [map_smul, smul_eq_mul]
  have hdiff : t⁻¹ * (φ t - φ 0) - L 1 = t⁻¹ * (φ t - φ 0 - L t) := by
    rw [hLt]
    field_simp [ht0.ne']
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
  exact ht_dist

/-- Direct dual multiplier bound (`\label{ass:1}`, Section 4.2) for any max-Lagrangian saddle
point `(wStar, lamA)` at an interior point `‖wStar‖ < R`: `lamA ≤ L / tau`. -/
theorem max_lagrangian_dual_le_of_isMaxSaddlePoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {m : ℕ} (hm : 0 < m) {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ}
    {R : ℝ} {wStar : H} {lamA : ℝ}
    {gradFbar0 : H → H} {gradFbar : Fin m → H → H} {tau L : ℝ}
    (hmax : IsMaxSaddlePoint hm fbar0 fbar gamma R wStar lamA)
    (hint : ‖wStar‖ < R)
    (hg0 : HasGradientAt fbar0 (gradFbar0 wStar) wStar)
    (hgi : ∀ i : Fin m, HasGradientAt (fbar i) (gradFbar i wStar) wStar)
    (hass3 : HasSimplexGradLowerBound gradFbar wStar tau)
    (hgrad0_le : ‖gradFbar0 wStar‖ ≤ L) :
    lamA ≤ L / tau := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let g : H → ℝ := fun w ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ fbar i w - gamma i
  let T : (Fin m → ℝ) →ₗ[ℝ] H :=
    { toFun := fun alpha ↦ ∑ i : Fin m, alpha i • gradFbar i wStar
      map_add' := fun a b ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  let C : Set H := T '' probSimplex m
  have hC_ne : C.Nonempty := by
    refine ⟨T (Pi.single ⟨0, hm⟩ 1), Pi.single ⟨0, hm⟩ 1, ⟨fun i ↦ ?_, by simp⟩, rfl⟩
    by_cases hi : i = ⟨0, hm⟩
    · subst hi
      simp
    · simp [hi]
  have hsimp_compact : IsCompact (probSimplex m) := by
    have hclosed : IsClosed (probSimplex m) := by
      let sumLin : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun a ↦ ∑ i : Fin m, a i
          map_add' := fun a b ↦ by simp [Finset.sum_add_distrib]
          map_smul' := fun c a ↦ by simp [Finset.mul_sum] }
      have heq : probSimplex m =
          (⋂ i : Fin m, {a : Fin m → ℝ | 0 ≤ a i}) ∩
            {a : Fin m → ℝ | sumLin a = 1} := by
        ext a
        simp [mem_probSimplex_iff, sumLin]
      rw [heq]
      refine IsClosed.inter
        (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
        (isClosed_eq sumLin.continuous_of_finiteDimensional continuous_const)
    have hbounded : Bornology.IsBounded (probSimplex m) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨1, fun a ha ↦ ?_⟩
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_of_nonneg (ha.1 i), ← ha.2]
      exact Finset.single_le_sum (fun j _ ↦ ha.1 j) (Finset.mem_univ i)
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded
  have hsimp_conv : Convex ℝ (probSimplex m) := by
    intro a ha b hb u v hu hv huv
    refine ⟨fun i ↦ add_nonneg (mul_nonneg hu (ha.1 i)) (mul_nonneg hv (hb.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ha.2, hb.2]
    linarith
  have hT_cont : Continuous T := T.continuous_of_finiteDimensional
  have hC_closed : IsClosed C := (hsimp_compact.image hT_cont).isClosed
  have hC_conv : Convex ℝ C := hsimp_conv.linear_image T
  let u₀ : H := Optimization.metricProj C 0
  have hu₀_mem : u₀ ∈ C := Optimization.metricProj_mem hC_ne hC_closed hC_conv 0
  obtain ⟨alpha₀, halpha₀, hu₀_eq⟩ := hu₀_mem
  have hu₀_norm : tau ≤ ‖u₀‖ := by
    rw [← hu₀_eq]
    exact hass3.2 alpha₀ halpha₀
  have hu₀_pos : 0 < ‖u₀‖ := lt_of_lt_of_le hass3.1 hu₀_norm
  have hu₀_min : ∀ i : Fin m, ‖u₀‖ ^ 2 ≤ ⟪u₀, gradFbar i wStar⟫_ℝ := by
    intro i
    have hgi_mem : gradFbar i wStar ∈ C := by
      refine ⟨Pi.single i 1, ⟨fun j ↦ ?_, by simp⟩, ?_⟩
      · by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]
      · simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [hj]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ i))
    have hproj := Optimization.inner_sub_metricProj_le_zero hC_ne hC_closed hC_conv 0 hgi_mem
    change ⟪0 - u₀, gradFbar i wStar - u₀⟫_ℝ ≤ 0 at hproj
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hproj
    linarith
  let v : H := -u₀
  have hv_dir : 0 ≤ ⟪gradFbar0 wStar, v⟫_ℝ + lamA * (-‖u₀‖ ^ 2) := by
    let lineL : ℝ →L[ℝ] H := (1 : ℝ →L[ℝ] ℝ).smulRight v
    have hline_eq : (fun t : ℝ ↦ wStar + t • v) = fun t : ℝ ↦ wStar + lineL t := by
      ext t
      simp [lineL]
    have hline : HasFDerivAt (fun t : ℝ ↦ wStar + t • v) lineL 0 := by
      rw [hline_eq]
      exact lineL.hasFDerivAt.const_add wStar
    have hg0' : HasFDerivAt fbar0 (innerSL ℝ (gradFbar0 wStar)) (wStar + (0 : ℝ) • v) := by
      simpa using hasGradientAt_iff_hasFDerivAt_innerSL.mp hg0
    have h0_fderiv :
        HasFDerivAt (fun t : ℝ ↦ fbar0 (wStar + t • v))
          ((innerSL ℝ (gradFbar0 wStar)).comp lineL) 0 :=
      hg0'.comp (0 : ℝ) hline
    have hi_fderiv : ∀ i : Fin m,
        HasFDerivAt (fun t : ℝ ↦ fbar i (wStar + t • v) - gamma i)
          ((innerSL ℝ (gradFbar i wStar)).comp lineL) 0 := by
      intro i
      have hgi' : HasFDerivAt (fun w ↦ fbar i w - gamma i)
          (innerSL ℝ (gradFbar i wStar)) (wStar + (0 : ℝ) • v) := by
        simpa using (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgi i)).sub_const (gamma i)
      exact hgi'.comp (0 : ℝ) hline
    have hvi_le : ∀ i : Fin m, ⟪gradFbar i wStar, v⟫_ℝ ≤ -‖u₀‖ ^ 2 := by
      intro i
      simp only [v, inner_neg_right]
      have hcomm : ⟪gradFbar i wStar, u₀⟫_ℝ = ⟪u₀, gradFbar i wStar⟫_ℝ := real_inner_comm _ _
      linarith [hu₀_min i]
    have hv0 : v ≠ 0 := by
      intro h0
      have : u₀ = 0 := neg_eq_zero.mp h0
      rw [this, norm_zero] at hu₀_pos
      exact lt_irrefl 0 hu₀_pos
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let delta : ℝ := (R - ‖wStar‖) / (2 * ‖v‖)
    have hdelta : 0 < delta := div_pos (sub_pos.mpr hint) (by positivity)
    have hball_t : ∀ t : ℝ, 0 < t → t < delta → wStar + t • v ∈ primalBall R := by
      intro t ht0 htd
      rw [mem_primalBall_iff]
      have htv : t * ‖v‖ < (R - ‖wStar‖) / 2 := by
        have := mul_lt_mul_of_pos_right htd hv_pos
        have hcancel : delta * ‖v‖ = (R - ‖wStar‖) / 2 := by
          dsimp [delta]
          field_simp [hv_pos.ne']
        linarith
      calc ‖wStar + t • v‖ ≤ ‖wStar‖ + ‖t • v‖ := norm_add_le _ _
        _ = ‖wStar‖ + t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
        _ ≤ R := by linarith
    suffices heps_bound : ∀ eps > 0,
        0 ≤ ⟪gradFbar0 wStar, v⟫_ℝ + lamA * (-‖u₀‖ ^ 2) + (1 + lamA) * eps by
      by_contra hlt
      push Not at hlt
      set neg_val : ℝ := -(⟪gradFbar0 wStar, v⟫_ℝ + lamA * (-‖u₀‖ ^ 2))
      have hneg_pos : 0 < neg_val := neg_pos.mpr hlt
      have h1lam_pos : 0 < 1 + lamA := by linarith [hmax.2.1]
      set eps : ℝ := neg_val / (2 * (1 + lamA))
      have heps_pos : 0 < eps := div_pos hneg_pos (by positivity)
      have hb := heps_bound eps heps_pos
      have hprod : (1 + lamA) * eps = neg_val / 2 := by
        dsimp only [eps]
        field_simp [h1lam_pos.ne']
      linarith
    intro eps heps
    have hlim0 : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (fbar0 (wStar + t • v) - fbar0 wStar))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪gradFbar0 wStar, v⟫_ℝ) := by
      have hslope := tendsto_right_slope_zero_of_hasFDerivAt h0_fderiv
      simpa [lineL, innerSL_apply_apply] using hslope
    have hev0 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        t⁻¹ * (fbar0 (wStar + t • v) - fbar0 wStar) ≤ ⟪gradFbar0 wStar, v⟫_ℝ + eps :=
      (hlim0.eventually (gt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    have hev_all : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∀ i ∈ (Finset.univ : Finset (Fin m)),
          t⁻¹ * ((fbar i (wStar + t • v) - gamma i) - g wStar) ≤ -‖u₀‖ ^ 2 + eps := by
      rw [Filter.eventually_all_finset]
      intro i _
      by_cases hact : fbar i wStar - gamma i = g wStar
      · have hlim_i : Filter.Tendsto
            (fun t : ℝ ↦ t⁻¹ * ((fbar i (wStar + t • v) - gamma i) - g wStar))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪gradFbar i wStar, v⟫_ℝ) := by
          have hslope := tendsto_right_slope_zero_of_hasFDerivAt (hi_fderiv i)
          simpa [lineL, innerSL_apply_apply, hact] using hslope
        have hlt_i : ⟪gradFbar i wStar, v⟫_ℝ < -‖u₀‖ ^ 2 + eps := by
          linarith [hvi_le i]
        exact (hlim_i.eventually (gt_mem_nhds hlt_i)).mono fun _ h ↦ h.le
      · have hlt_i : fbar i wStar - gamma i < g wStar :=
          lt_of_le_of_ne
            (Finset.le_sup' (fun j ↦ fbar j wStar - gamma j) (Finset.mem_univ i)) hact
        let c : ℝ := g wStar - (fbar i wStar - gamma i)
        have hc : 0 < c := sub_pos.mpr hlt_i
        have hcont_i : ContinuousAt (fun t : ℝ ↦ fbar i (wStar + t • v) - gamma i) 0 := by
          simpa using (hi_fderiv i).continuousAt
        have hev_val : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
            fbar i (wStar + t • v) - gamma i < g wStar - c / 2 := by
          have hlt_0 : (fun t : ℝ ↦ fbar i (wStar + t • v) - gamma i) 0 < g wStar - c / 2 := by
            simp only [zero_smul, add_zero, c]
            linarith
          exact (hcont_i.eventually_lt continuousAt_const hlt_0).filter_mono nhdsWithin_le_nhds
        let b_t : ℝ := (c / 2) / (‖u₀‖ ^ 2 + 1)
        have hb_t : 0 < b_t := div_pos (by positivity) (by positivity)
        have hev_t : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) b_t :=
          Ioo_mem_nhdsGT hb_t
        refine (hev_val.and hev_t).mono fun t ⟨hval, ht0, htb⟩ ↦ ?_
        have hmul_b : t * (‖u₀‖ ^ 2 + 1) < c / 2 := by
          have := mul_lt_mul_of_pos_right htb (by positivity : 0 < ‖u₀‖ ^ 2 + 1)
          have hcancel : b_t * (‖u₀‖ ^ 2 + 1) = c / 2 := by
            dsimp only [b_t]
            field_simp [(by positivity : ‖u₀‖ ^ 2 + 1 ≠ 0)]
          linarith
        have hnum : (fbar i (wStar + t • v) - gamma i) - g wStar ≤ -(t * (‖u₀‖ ^ 2 + 1)) := by
          linarith
        have hinv : t⁻¹ * ((fbar i (wStar + t • v) - gamma i) - g wStar) ≤
            t⁻¹ * (-(t * (‖u₀‖ ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr ht0.le)
        have hsimp : t⁻¹ * (-(t * (‖u₀‖ ^ 2 + 1))) = -(‖u₀‖ ^ 2 + 1) := by
          field_simp [ht0.ne']
        linarith
    have hev_delta : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) delta :=
      Ioo_mem_nhdsGT hdelta
    obtain ⟨t, ⟨ht0, htd⟩, hb0, hbi⟩ := (hev_delta.and (hev0.and hev_all)).exists
    have hball := hball_t t ht0 htd
    have hsaddle_t := hmax.2.2.1 (wStar + t • v) hball
    have hg_diff : g (wStar + t • v) - g wStar ≤ t * (-‖u₀‖ ^ 2 + eps) := by
      dsimp only [g]
      have hsup_le : Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ fbar i (wStar + t • v) - gamma i) ≤
          g wStar + t * (-‖u₀‖ ^ 2 + eps) := by
        rw [Finset.sup'_le_iff]
        intro i hi
        have hi_bound := hbi i hi
        have hmul := mul_le_mul_of_nonneg_left hi_bound ht0.le
        have hcancel : t * (t⁻¹ * ((fbar i (wStar + t • v) - gamma i) - g wStar)) =
            (fbar i (wStar + t • v) - gamma i) - g wStar := by
          field_simp [ht0.ne']
        linarith
      linarith
    have hf0_diff : fbar0 (wStar + t • v) - fbar0 wStar ≤ t * (⟪gradFbar0 wStar, v⟫_ℝ + eps) := by
      have hmul := mul_le_mul_of_nonneg_left hb0 ht0.le
      have hcancel : t * (t⁻¹ * (fbar0 (wStar + t • v) - fbar0 wStar)) =
          fbar0 (wStar + t • v) - fbar0 wStar := by
        field_simp [ht0.ne']
      linarith
    have hlamA_nonneg : 0 ≤ lamA := hmax.2.1
    have hcomb : (fbar0 (wStar + t • v) - fbar0 wStar) + lamA * (g (wStar + t • v) - g wStar) ≤
        t * (⟪gradFbar0 wStar, v⟫_ℝ + lamA * (-‖u₀‖ ^ 2) + (1 + lamA) * eps) := by
      calc (fbar0 (wStar + t • v) - fbar0 wStar) + lamA * (g (wStar + t • v) - g wStar)
          ≤ t * (⟪gradFbar0 wStar, v⟫_ℝ + eps) + lamA * (t * (-‖u₀‖ ^ 2 + eps)) :=
            add_le_add hf0_diff (mul_le_mul_of_nonneg_left hg_diff hlamA_nonneg)
        _ = t * (⟪gradFbar0 wStar, v⟫_ℝ + lamA * (-‖u₀‖ ^ 2) + (1 + lamA) * eps) := by ring
    have hnonneg_t : 0 ≤ t * (⟪gradFbar0 wStar, v⟫_ℝ + lamA * (-‖u₀‖ ^ 2) + (1 + lamA) * eps) := by
      linarith
    exact nonneg_of_mul_nonneg_right hnonneg_t ht0
  have hlam_sq : lamA * ‖u₀‖ ^ 2 ≤ L * ‖u₀‖ := by
    have hinner_neg : ⟪gradFbar0 wStar, v⟫_ℝ = -⟪gradFbar0 wStar, u₀⟫_ℝ := by
      simp only [v, inner_neg_right]
    have hcs : -⟪gradFbar0 wStar, u₀⟫_ℝ ≤ ‖gradFbar0 wStar‖ * ‖u₀‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hL_mul : ‖gradFbar0 wStar‖ * ‖u₀‖ ≤ L * ‖u₀‖ :=
      mul_le_mul_of_nonneg_right hgrad0_le (norm_nonneg _)
    linarith
  have hlam_u0 : lamA * ‖u₀‖ ≤ L := by
    have hmul : (lamA * ‖u₀‖) * ‖u₀‖ ≤ L * ‖u₀‖ := by
      calc (lamA * ‖u₀‖) * ‖u₀‖ = lamA * ‖u₀‖ ^ 2 := by ring
        _ ≤ L * ‖u₀‖ := hlam_sq
    exact le_of_mul_le_mul_right hmul hu₀_pos
  have hlam_tau : lamA * tau ≤ L :=
    (mul_le_mul_of_nonneg_left hu₀_norm hmax.2.1).trans hlam_u0
  exact (le_div_iff₀ hass3.1).mpr hlam_tau

/-- KKT multiplier bound (`\label{ass:1}`, Section 4.2): under Assumption 3,
`‖gradFbar0 wStar‖ ≤ L`, and interior KKT stationarity
`gradFbar0 wStar + ∑ i, lamStar i • gradFbar i wStar = 0`, we have
`∑ i, lamStar i ≤ L / tau` and `lamStar i ≤ L / tau` for every `i`. -/
theorem dual_multiplier_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} {gradFbar0 : H → H} {gradFbar : Fin m → H → H}
    {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)} {tau L : ℝ}
    (hass3 : HasSimplexGradLowerBound gradFbar wStar tau)
    (hL : 0 ≤ L) (hg0 : ‖gradFbar0 wStar‖ ≤ L)
    (hlam_nonneg : ∀ i : Fin m, 0 ≤ lamStar i)
    (hkkt : gradFbar0 wStar + ∑ i : Fin m, lamStar i • gradFbar i wStar = 0) :
    (∑ i : Fin m, lamStar i ≤ L / tau) ∧ (∀ i : Fin m, lamStar i ≤ L / tau) := by
  let S : ℝ := ∑ i : Fin m, lamStar i
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hlam_nonneg i
  have hS_le : S ≤ L / tau := by
    rcases eq_or_lt_of_le hS_nonneg with hzero | hpos
    · rw [← hzero]
      exact div_nonneg hL hass3.1.le
    · let alpha : Fin m → ℝ := fun i ↦ lamStar i / S
      have halpha : alpha ∈ probSimplex m := by
        refine ⟨fun i ↦ div_nonneg (hlam_nonneg i) hpos.le, ?_⟩
        simp only [alpha, ← Finset.sum_div]
        exact div_self hpos.ne'
      have htau := hass3.2 alpha halpha
      have hsum_vec : ∑ i : Fin m, alpha i • gradFbar i wStar =
          S⁻¹ • ∑ i : Fin m, lamStar i • gradFbar i wStar := by
        simp only [alpha, div_eq_inv_mul, mul_smul, Finset.smul_sum]
      have hneg : ∑ i : Fin m, lamStar i • gradFbar i wStar = -gradFbar0 wStar :=
        eq_neg_of_add_eq_zero_right hkkt
      rw [hsum_vec, hneg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        norm_neg] at htau
      have htau_le : tau ≤ L / S := by
        calc tau ≤ S⁻¹ * ‖gradFbar0 wStar‖ := htau
          _ ≤ S⁻¹ * L := mul_le_mul_of_nonneg_left hg0 (inv_nonneg.mpr hpos.le)
          _ = L / S := by rw [div_eq_inv_mul]
      have hmul : tau * S ≤ L := (le_div_iff₀ hpos).mp htau_le
      rw [mul_comm] at hmul
      exact (le_div_iff₀ hass3.1).mpr hmul
  refine ⟨hS_le, fun i ↦ ?_⟩
  calc lamStar i ≤ S := Finset.single_le_sum (fun j _ ↦ hlam_nonneg j) (Finset.mem_univ i)
    _ ≤ L / tau := hS_le

/-- Direct Section 4.2 dual multiplier bound for any interior vector saddle
point `(wStar, lamStar)` of, without any uniqueness or
isolated-active-constraint assumption: `∑ i, lamStar i ≤ L / tau` and
`∀ i, lamStar i ≤ L / tau`. -/
theorem dual_multiplier_bound_of_isSaddlePoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {m : ℕ} {fbar0 : H → ℝ} {fbar : Fin m → H → ℝ} {gamma : Fin m → ℝ}
    {R : ℝ} {wStar : H} {lamStar : EuclideanSpace ℝ (Fin m)}
    {gradFbar0 : H → H} {gradFbar : Fin m → H → H} {tau L : ℝ}
    (hsaddle : IsSaddlePoint fbar0 fbar gamma R wStar lamStar)
    (hint : ‖wStar‖ < R)
    (hg0 : HasGradientAt fbar0 (gradFbar0 wStar) wStar)
    (hgi : ∀ i : Fin m, HasGradientAt (fbar i) (gradFbar i wStar) wStar)
    (hass3 : HasSimplexGradLowerBound gradFbar wStar tau)
    (hgrad0_le : ‖gradFbar0 wStar‖ ≤ L) :
    (∑ i : Fin m, lamStar i ≤ L / tau) ∧ (∀ i : Fin m, lamStar i ≤ L / tau) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hgrad0_le
  have hkkt := kkt_grad_eq_zero_of_isSaddlePoint_interior hsaddle hint hg0 hgi
  exact dual_multiplier_bound hass3 hL hgrad0_le hsaddle.2.1 hkkt

/-- Explicit verification of Assumption 2 (`\label{ass:boundedness}`, Section 4.2): if the
stochastic objective and constraint gradients are bounded by `L` on `primalBall R` and
`|f t i w - gamma i| ≤ B i` on `primalBall R`, then `HasBoundedGradients` holds with
`G = max (L * (1 + ∑ i, lam0 i)) (Real.sqrt (∑ i, (B i) ^ 2))`. -/
theorem hasBoundedGradients_of_lipschitz
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} {grad0 : ℕ → H → H} {grad : ℕ → Fin m → H → H}
    {f : ℕ → Fin m → H → ℝ} {gamma lam0 B : Fin m → ℝ} {R L : ℝ}
    (_hL : 0 ≤ L)
    (hg0 : ∀ (t : ℕ) (w : H), w ∈ primalBall R → ‖grad0 t w‖ ≤ L)
    (hgi : ∀ (t : ℕ) (i : Fin m) (w : H), w ∈ primalBall R → ‖grad t i w‖ ≤ L)
    (hfB : ∀ (t : ℕ) (i : Fin m) (w : H), w ∈ primalBall R → |f t i w - gamma i| ≤ B i)
    (hlam0 : ∀ i : Fin m, 0 ≤ lam0 i)
    (hG : 0 < max (L * (1 + ∑ i : Fin m, lam0 i)) (Real.sqrt (∑ i : Fin m, (B i) ^ 2))) :
    HasBoundedGradients grad0 grad f gamma lam0 R
      (max (L * (1 + ∑ i : Fin m, lam0 i)) (Real.sqrt (∑ i : Fin m, (B i) ^ 2))) := by
  refine ⟨hG, fun t w lam hw hlam ↦ ⟨?_, ?_⟩⟩
  · calc ‖primalGrad (grad0 t) (grad t) w lam‖
        = ‖grad0 t w + ∑ i : Fin m, lam i • grad t i w‖ := rfl
      _ ≤ ‖grad0 t w‖ + ‖∑ i : Fin m, lam i • grad t i w‖ := norm_add_le _ _
      _ ≤ L + ∑ i : Fin m, ‖lam i • grad t i w‖ :=
          add_le_add (hg0 t w hw) (norm_sum_le _ _)
      _ ≤ L + ∑ i : Fin m, lam0 i * L := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (hlam i).1]
          exact mul_le_mul (hlam i).2 (hgi t i w hw) (norm_nonneg _) (hlam0 i)
      _ = L * (1 + ∑ i : Fin m, lam0 i) := by
          rw [← Finset.sum_mul]
          ring
      _ ≤ max (L * (1 + ∑ i : Fin m, lam0 i)) (Real.sqrt (∑ i : Fin m, (B i) ^ 2)) :=
          le_max_left _ _
  · rw [EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ i : Fin m, ‖dualGrad (f t) gamma w i‖ ^ 2)
        ≤ Real.sqrt (∑ i : Fin m, (B i) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          simp only [dualGrad_apply, Real.norm_eq_abs]
          exact sq_le_sq'
            (by linarith [abs_nonneg (f t i w - gamma i), hfB t i w hw]) (hfB t i w hw)
      _ ≤ max (L * (1 + ∑ i : Fin m, lam0 i)) (Real.sqrt (∑ i : Fin m, (B i) ^ 2)) :=
          le_max_right _ _

end Assumption3AndMultiplierBounds

end Papers.arxiv_1211_6013
