module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Fagnani, Sophie M. Fosson, Chiara
   Ravazzi, "A distributed classification/estimation algorithm for sensor networks",
   arXiv:1206.3793 (v1), https://arxiv.org/abs/1206.3793. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1206_3793.SwitchingRegions
public import Papers.arxiv_1206_3793.AlternatingLemma
public import Papers.arxiv_1206_3793.Concentration

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Switching Convergence of IA and Asymptotic Consistency

Formalizes Proposition A.12 (F3), Theorem 4.1 (almost-sure stabilization,
`O(γ^{(t)})` convergence rate, fixed-point and local-maximum characterization), the IA halves of
Corollary 4.3 and Proposition 4.4, and a concrete joint non-vacuity
witness for `arXiv:1206.3793v1`, proved under standard Lean axioms.

## Source correspondence (`IDCAforARXIV.tex`, `arXiv:1206.3793v1`)

* Appendix A, Proposition A.12: `limbo1`.
* Section 4.2, Theorem 4.1 and Remarks: `card_eq_one_ia_converges`,
  `converges_ia_of_isGenericData`, `iaLimitTheta`, `iaLimitOmega`, `teo_convergenza_ae`.
* Section 4.3, Corollary 4.3 and Proposition 4.4 (IA halves):
  `tendsto_iaLimitTheta_ae_and_L2`, `tendsto_expected_hammingDist_iaLimitOmega`.
-/

public section

namespace Papers.arxiv_1206_3793

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Base case `N = 1` (`Fintype.card V = 1`) -/

private lemma card_eq_one_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (hV1 : Fintype.card V = 1) {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V)
    (x : V → ℝ) (i : V) : (P *ᵥ x) i = x i := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hrow := Matrix.sum_row_of_mem_rowStochastic hPs i
  rw [Fintype.sum_subsingleton _ i] at hrow
  simp [Matrix.mulVec, dotProduct, Fintype.sum_subsingleton _ i, hrow]

/-- Convergence of IA on a singleton network (`N = 1`). -/
theorem card_eq_one_ia_converges {V : Type*} [Fintype V] [DecidableEq V]
    (hV1 : Fintype.card V = 1) {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (y : V → ℝ) {α β δ : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hδ : 0 < δ) :
    ∃ (ωIA : V → ℝ) (θIA : ℝ),
      (∀ t : ℕ, omegaHatSeq P γ y α β δ t = ωIA) ∧
      (∀ i : V, ∀ t ≥ 1, thetaHatSeq P γ y α β δ t i = θIA) ∧
      (∀ i : V, Tendsto (fun t : ℕ ↦ thetaHatSeq P γ y α β δ t i) atTop (𝓝 θIA)) ∧
      (∀ i : V, (fun t : ℕ ↦ thetaHatSeq P γ y α β δ t i - θIA) =O[atTop] γ) ∧
      θIA = thetaHat y ωIA ∧ ωIA = omegaHat y α β δ θIA ∧ (∀ j : V, ωIA j = α ∨ ωIA j = β) := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hβ : 0 < β := hα.trans hαβ
  have hmain : ∀ t : ℕ, (∀ i, muSeq P γ y α β δ t i = y i₀ * nuSeq P γ y α β δ t i) ∧
      omegaHatSeq P γ y α β δ t = (fun _ ↦ α) ∧
      (1 ≤ t → ∀ i, 0 < nuSeq P γ y α β δ t i ∧ thetaHatSeq P γ y α β δ t i = y i₀) := by
    intro t
    induction t with
    | zero => exact ⟨fun i ↦ by simp, funext fun i ↦ omegaHatSeq_zero P γ y α β δ i,
        fun h ↦ absurd h (by omega)⟩
    | succ t ih =>
      obtain ⟨ihμ, ihω, _⟩ := ih
      have hμ_s (i : V) : muSeq P γ y α β δ (t + 1) i = y i₀ * nuSeq P γ y α β δ (t + 1) i := by
        rw [muSeq_succ, nuSeq_succ]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, card_eq_one_mulVec hV1 hPs, ihω]
        rw [ihμ i, Subsingleton.elim i i₀]
        ring
      have hν_s (i : V) : 0 < nuSeq P γ y α β δ (t + 1) i :=
        nuSeq_pos hPs hγ.mem_Ioo y hα hαβ δ t i
      have hθ_s (i : V) : thetaHatSeq P γ y α β δ (t + 1) i = y i₀ := by
        rw [thetaHatSeq_def, hμ_s i, mul_div_cancel_right₀ _ (hν_s i).ne']
      have hω_s : omegaHatSeq P γ y α β δ (t + 1) = fun _ ↦ α := funext fun i ↦ by
        rw [omegaHatSeq_succ, hθ_s i, Subsingleton.elim i i₀, sub_self, abs_zero]
        simp only [hδ, ↓reduceIte]
      exact ⟨hμ_s, hω_s, fun _ i ↦ ⟨hν_s i, hθ_s i⟩⟩
  refine ⟨fun _ ↦ α, y i₀, fun t ↦ (hmain t).2.1, fun i t ht ↦ ((hmain t).2.2 ht i).2,
    fun i ↦ tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun t ht ↦
      ((hmain t).2.2 ht i).2.symm),
    fun i ↦ (isBigO_zero γ atTop).congr'
      ((eventually_ge_atTop 1).mono fun t ht ↦ by simp [((hmain t).2.2 ht i).2])
      EventuallyEq.rfl, ?_, funext fun i ↦ ?_, fun _ ↦ Or.inl rfl⟩
  · rw [thetaHat_def, Fintype.sum_subsingleton _ i₀, Fintype.sum_subsingleton _ i₀]
    field_simp [hα.ne']
  · simp [omegaHat_apply, Subsingleton.elim i i₀, hδ]

/-! ### 2. Proposition `limbo1` (Proof of F3) -/

private lemma eventually_notMem_MRegion_all {V : Type*} [Fintype V] [DecidableEq V]
    (hV2 : 2 ≤ Fintype.card V) {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V)
    (hPsym : P.IsSymm) (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ)
    {y : V → ℝ} {α β δ ε : ℝ} (hα : 0 < α) (hαβ : α < β) (hδ : 0 < δ)
    (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤ epsilonZero y α β δ)
    (hfreq : ∀ N : ℕ, ∃ t > N, ∃ ω₁ ω₂ : V → AugLabel,
      thetaHatSeq P γ y α β δ t ∈ LRegion y δ ε ω₁ ω₂) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ ω : V → AugLabel, thetaHatSeq P γ y α β δ t ∉ MRegion y δ ε ω := by
  have hsingle (ω : V → AugLabel) :
      ∃ Tω : ℕ, ∀ t ≥ Tω, thetaHatSeq P γ y α β δ t ∉ MRegion y δ ε ω := by
    by_cases hθ : constVec (thetaHat y (augToScaleVec α β ω)) ∈ thetaRegion y δ ω
    · obtain ⟨t', ht'⟩ := eventually_invariant_MRegion hV2 hPs hPsym hPrim hγ hα hαβ hδ hgen
        hε0 hε hθ
      refine ⟨t', fun t ht hxM ↦ ?_⟩
      have hstay (s : ℕ) (hs : t ≤ s) : thetaHatSeq P γ y α β δ s ∈ MRegion y δ ε ω := by
        induction s, hs using Nat.le_induction with
        | base => exact hxM
        | succ s hle ih => exact ht' s (ht.trans hle) ih
      obtain ⟨s, hs_gt, ω₁, ω₂, hsL⟩ := hfreq t
      exact Set.disjoint_left.mp (MRegion_disjoint_LRegion hV2 hδ hgen hε0 hε ω ω₁ ω₂)
        (hstay s hs_gt.le) hsL
    · obtain ⟨t'', ht''⟩ := eventually_notMem_MRegion hV2 hPs hPsym hPrim hγ hα hαβ hδ hgen
        hε0 hε hθ
      exact ⟨t'' + 1, fun t ht ↦ ht'' t (by omega)⟩
  choose Tω hTω using hsingle
  exact ⟨Finset.univ.sup Tω, fun t ht ω ↦ hTω ω t ((Finset.le_sup (Finset.mem_univ ω)).trans ht)⟩

private lemma eventually_single_LRegion {V : Type*} [Fintype V] [DecidableEq V]
    (hV2 : 2 ≤ Fintype.card V) {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V)
    (hPsym : P.IsSymm) (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ)
    {y : V → ℝ} {α β δ ε : ℝ} (hα : 0 < α) (hαβ : α < β) (hδ : 0 < δ)
    (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤ epsilonZero y α β δ)
    (hfreq : ∀ N : ℕ, ∃ t > N, ∃ ω₁ ω₂ : V → AugLabel,
      thetaHatSeq P γ y α β δ t ∈ LRegion y δ ε ω₁ ω₂) :
    ∃ (t₀ : ℕ) (ω ω' : V → AugLabel),
      1 ≤ t₀ ∧ ∀ t ≥ t₀, thetaHatSeq P γ y α β δ t ∈ LRegion y δ ε ω ω' := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let xs := thetaHatSeq P γ y α β δ
  obtain ⟨T_noM, hnoM⟩ := eventually_notMem_MRegion_all hV2 hPs hPsym hPrim hγ hα hαβ hδ hgen
    hε0 hε hfreq
  obtain ⟨T_tube, htube⟩ := eventually_atTop.mp
    (((tendsto_norm_consensusProjMatrix_thetaHatSeq hPs hPsym hPrim hγ y hα hαβ δ).congr
      fun t ↦ by rw [consensusProjMatrix_mulVec_eq_centerVec]).eventually (gt_mem_nhds hε0))
  obtain ⟨T_step, hstep⟩ := eventually_atTop.mp
    ((tendsto_sampleMean_thetaHatSeq_succ_sub_zero hPs hPsym hPrim hγ y (δ := δ) hα hαβ).eventually
      (Metric.ball_mem_nhds 0 (cTildeVal_pos hδ hgen)))
  obtain ⟨t₀, ht₀_gt, ω, ω', ht₀_mem⟩ := hfreq (max (max T_noM T_tube) (max T_step 1))
  have ht₀_ge : max (max T_noM T_tube) (max T_step 1) ≤ t₀ := ht₀_gt.le
  refine ⟨t₀, ω, ω', (le_max_right T_step 1).trans ((le_max_right _ _).trans ht₀_ge),
    fun t ht ↦ ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact ht₀_mem
  | succ t hle ih =>
    have hxt_tube : xs (t + 1) ∈ consensusTube ε :=
      mem_consensusTube.mpr <| htube (t + 1) ((le_max_right T_noM T_tube).trans
        ((le_max_left _ _).trans (ht₀_ge.trans (by omega))))
    rw [consensusTube_eq_iUnion_MRegion_union_LRegion hV2 hδ hgen hε0 hε] at hxt_tube
    rcases hxt_tube with hxM | hxL
    · exact absurd ((mem_iUnion.mp hxM).choose_spec)
        (hnoM (t + 1) ((le_max_left T_noM T_tube).trans
          ((le_max_left _ _).trans (ht₀_ge.trans (by omega)))) _)
    · obtain ⟨ω₁, h1⟩ := mem_iUnion.mp hxL; obtain ⟨ω₂, hx12⟩ := mem_iUnion.mp h1
      have heq : (ω₁, ω₂) = (ω, ω') := by
        by_contra hne
        have hgap := two_mul_cTildeVal_lt_abs_sampleMean_sub_of_mem_ne_LRegion hV2 hδ hgen hε0 hε
          hne hx12 ih
        have hst := hstep t ((le_max_left T_step 1).trans ((le_max_right _ _).trans
          (ht₀_ge.trans hle)))
        rw [dist_zero_right, Real.norm_eq_abs] at hst
        linarith [cTildeVal_pos hδ hgen]
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hx12

private lemma exists_alternating_times_of_LRegion {V : Type*} [Fintype V] [DecidableEq V]
    (hV2 : 2 ≤ Fintype.card V) {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V)
    (hPsym : P.IsSymm) (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ)
    {y : V → ℝ} {α β δ ε : ℝ} (hα : 0 < α) (hαβ : α < β) (hδ : 0 < δ)
    (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤ epsilonZero y α β δ)
    {t₀ : ℕ} (ht₀1 : 1 ≤ t₀) {ω ω' : V → AugLabel}
    (hstay : ∀ t ≥ t₀, thetaHatSeq P γ y α β δ t ∈ LRegion y δ ε ω ω') :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ t₀ ≤ τ 0 ∧
      (∀ k s, τ (2 * k) ≤ s → s < τ (2 * k + 1) → thetaHatSeq P γ y α β δ s ∈ thetaRegion y δ ω) ∧
      (∀ k s, τ (2 * k + 1) ≤ s → s < τ (2 * k + 2) →
        thetaHatSeq P γ y α β δ s ∈ thetaRegion y δ ω') := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let xs := thetaHatSeq P γ y α β δ
  have hff : IsFutureFollower y δ ω ω' := (mem_LRegion.mp (hstay t₀ le_rfl)).2.1
  have hne : ω ≠ ω' := fun h ↦ by
    have := (isFutureFollower_iff.mp hff).2.2.1; simp [h] at this
  obtain ⟨p₀, _, _, _, _, _, _, _, hIoo, _⟩ := LRegion_threshold_bounds hV2 hδ hgen hε0 hε hff
  set x₀ := criticalThreshold y δ p₀; set h := tubeFactor V * ε
  have hsub (t : ℕ) (ht : t₀ ≤ t) : xs t ∈ thetaRegion y δ ω ∨ xs t ∈ thetaRegion y δ ω' :=
    ((LRegion_subset_and_coord_bounds hV2 hδ hgen hε0 hε hff).1 (hstay t ht)).elim
      (fun h1 ↦ Or.inl (mem_thetaTubeRegion.mp h1).2)
      (fun h2 ↦ Or.inr (mem_thetaTubeRegion.mp h2).2)
  have hno_ev (ν : V → AugLabel) : ¬ ∃ T ≥ t₀, ∀ t ≥ T, xs t ∈ thetaRegion y δ ν := by
    rintro ⟨T, hT, hreg⟩
    have hstab : ∀ t ≥ T + 1, omegaHatSeq P γ y α β δ t = augToScaleVec α β ν := fun t ht ↦ by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (ht₀1.trans (hT.trans (by omega : T ≤ t)))
      exact omegaHatSeq_eq_augToScaleVec_of_mem_thetaRegion P γ y α β δ s
        (hreg (s + 1) (by omega))
    have htend (i : V) : Tendsto (fun t ↦ xs t i) atTop (𝓝 (thetaHat y (augToScaleVec α β ν))) :=
      tendsto_thetaHatSeq_of_eventually_const hPs hPsym hPrim hγ y hα hαβ δ ⟨T + 1, hstab⟩ i
    have hmean_tend : Tendsto (fun t ↦ sampleMean (xs t)) atTop
        (𝓝 (thetaHat y (augToScaleVec α β ν))) := by
      simp_rw [sampleMean_apply, div_eq_inv_mul]
      simpa [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := V)) :
          (Fintype.card V : ℝ) ≠ 0)] using
        (tendsto_finsetSum Finset.univ fun i _ ↦ htend i).const_mul (Fintype.card V : ℝ)⁻¹
    have hm_cl : ∀ t ≥ t₀, sampleMean (xs t) ∈ Set.Icc (x₀ - h) (x₀ + h) := fun t ht ↦
      ⟨(hIoo _ (hstay t ht)).1.le, (hIoo _ (hstay t ht)).2.le⟩
    have hlim_in := isClosed_Icc.mem_of_tendsto hmean_tend
      ((eventually_ge_atTop t₀).mono fun t ht ↦ hm_cl t ht)
    have h1 : 2 * cTildeVal y α β δ ≤ |thetaHat y (augToScaleVec α β ν) - x₀| := by
      have hc_le : 2 * cTildeVal y α β δ ≤ targetThresholdDist y α β δ := by
        rw [cTildeVal_def]
        linarith [min_le_left (targetThresholdDist y α β δ / 2) (criticalGap y δ / 4)]
      exact hc_le.trans (targetThresholdDist_le_thetaHat y α β δ ν p₀)
    have h2 : h < cTildeVal y α β δ / 2 :=
      (mul_lt_of_lt_one_left hε0 (tubeFactor_lt_one hV2)).trans_le
        (hε.trans (by rw [epsilonZero_def]; exact min_le_left _ _))
    have : |thetaHat y (augToScaleVec α β ν) - x₀| ≤ h :=
      abs_le.mpr ⟨by linarith [hlim_in.1], by linarith [hlim_in.2]⟩
    linarith [cTildeVal_pos hδ hgen]
  have h_inf1 (n : ℕ) : ∃ s ≥ n, xs s ∈ thetaRegion y δ ω := by
    by_contra hex; push Not at hex
    exact hno_ev ω' ⟨max t₀ n, le_max_left _ _, fun t ht ↦
      (hsub t ((le_max_left _ _).trans ht)).resolve_left (hex t ((le_max_right _ _).trans ht))⟩
  have h_inf2 (n : ℕ) : ∃ s ≥ n, xs s ∈ thetaRegion y δ ω' := by
    by_contra hex; push Not at hex
    exact hno_ev ω ⟨max t₀ n, le_max_left _ _, fun t ht ↦
      (hsub t ((le_max_left _ _).trans ht)).resolve_right (hex t ((le_max_right _ _).trans ht))⟩
  have hstep1 (m : ℕ) : ∃ s > m, xs s ∉ thetaRegion y δ ω :=
    let ⟨s, hs, hmem⟩ := h_inf2 (m + 1)
    ⟨s, hs, Set.disjoint_right.mp (thetaRegion_disjoint hδ hne) hmem⟩
  have hstep2 (m : ℕ) : ∃ s > m, xs s ∉ thetaRegion y δ ω' :=
    let ⟨s, hs, hmem⟩ := h_inf1 (m + 1)
    ⟨s, hs, Set.disjoint_left.mp (thetaRegion_disjoint hδ hne) hmem⟩
  let τ : ℕ → ℕ := Nat.rec (Nat.find (h_inf1 t₀)) fun n prev ↦
    if Even n then Nat.find (hstep1 prev) else Nat.find (hstep2 prev)
  have hτ_succ (n : ℕ) : τ n < τ (n + 1) := by
    dsimp [τ]; split_ifs
    exacts [(Nat.find_spec (hstep1 _)).1, (Nat.find_spec (hstep2 _)).1]
  have hτ_even_spec (n : ℕ) (hn : Even n) :
      xs (τ (n + 1)) ∉ thetaRegion y δ ω ∧
        ∀ m, m < τ (n + 1) → ¬ (m > τ n ∧ xs m ∉ thetaRegion y δ ω) := by
    dsimp [τ]; split_ifs
    exact ⟨(Nat.find_spec (hstep1 _)).2, fun m hm ↦ Nat.find_min (hstep1 _) hm⟩
  have hτ_odd_spec (n : ℕ) (hn : Odd n) :
      xs (τ (n + 1)) ∉ thetaRegion y δ ω' ∧
        ∀ m, m < τ (n + 1) → ¬ (m > τ n ∧ xs m ∉ thetaRegion y δ ω') := by
    dsimp [τ]; split_ifs with h
    · exact absurd h (Nat.not_even_iff_odd.mpr hn)
    · exact ⟨(Nat.find_spec (hstep2 _)).2, fun m hm ↦ Nat.find_min (hstep2 _) hm⟩
  have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ hτ_succ
  have hτ0_ge : t₀ ≤ τ 0 := (Nat.find_spec (h_inf1 t₀)).1
  have hτ_parity (n : ℕ) :
      (Even n → ∀ s, τ n ≤ s → s < τ (n + 1) → xs s ∈ thetaRegion y δ ω) ∧
      (Odd n → ∀ s, τ n ≤ s → s < τ (n + 1) → xs s ∈ thetaRegion y δ ω') := by
    induction n with
    | zero =>
      refine ⟨fun _ s hs1 hs2 ↦ ?_, fun h ↦ absurd h (by decide)⟩
      rcases eq_or_lt_of_le hs1 with rfl | hlt
      · exact (Nat.find_spec (h_inf1 t₀)).2
      · by_contra hnot
        exact absurd ⟨hlt, hnot⟩ ((hτ_even_spec 0 (by decide)).2 s hs2)
    | succ n _ =>
      have hτn_ge : t₀ ≤ τ (n + 1) := hτ0_ge.trans (hτ_mono.monotone (Nat.zero_le (n + 1)))
      constructor
      · intro he s hs1 hs2
        have ho : Odd n := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp he)
        rcases eq_or_lt_of_le hs1 with rfl | hlt
        · exact (hsub (τ (n + 1)) hτn_ge).resolve_right (hτ_odd_spec n ho).1
        · by_contra hnot
          exact absurd ⟨hlt, hnot⟩ ((hτ_even_spec (n + 1) he).2 s hs2)
      · intro ho s hs1 hs2
        have he : Even n := by
          by_contra hne
          exact Nat.odd_add_one.mp ho (Nat.not_even_iff_odd.mp hne)
        rcases eq_or_lt_of_le hs1 with rfl | hlt
        · exact (hsub (τ (n + 1)) hτn_ge).resolve_left (hτ_even_spec n he).1
        · by_contra hnot
          exact absurd ⟨hlt, hnot⟩ ((hτ_odd_spec (n + 1) ho).2 s hs2)
  exact ⟨τ, hτ_mono, hτ0_ge, fun k s ↦ (hτ_parity (2 * k)).1 ⟨k, by ring⟩ s,
    fun k s ↦ (hτ_parity (2 * k + 1)).2 ⟨k, rfl⟩ s⟩

private lemma limbo1_step_drift {V : Type*} [Fintype V] [DecidableEq V] (hV2 : 2 ≤ Fintype.card V)
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive)
    (hPeigs : ∀ j : V, 0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {y : V → ℝ} {α β δ ε : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε)
    (hε : ε ≤ epsilonZero y α β δ) {t₀ : ℕ} (ht₀1 : 1 ≤ t₀) {ω ω' : V → AugLabel}
    (hstay : ∀ t ≥ t₀, thetaHatSeq P γ y α β δ t ∈ LRegion y δ ε ω ω') {τ : ℕ → ℕ}
    (hτ : StrictMono τ) (hτ0 : t₀ ≤ τ 0)
    (hI' : ∀ k s, τ (2 * k) ≤ s → s < τ (2 * k + 1) →
      thetaHatSeq P γ y α β δ s ∈ thetaRegion y δ ω)
    (hI'' : ∀ k s, τ (2 * k + 1) ≤ s → s < τ (2 * k + 2) →
      thetaHatSeq P γ y α β δ s ∈ thetaRegion y δ ω') :
    ∃ (T : ℕ) (i₀ : V),
      ((ω i₀ = .betaMinus ∧ ω' i₀ = .alpha) ∨ (ω i₀ = .alpha ∧ ω' i₀ = .betaPlus)) ∧
      ∀ t ≥ T, (∃ k : ℕ, τ (2 * k) ≤ t ∧ t < τ (2 * k + 1)) →
        thetaHatSeq P γ y α β δ (t + 1) i₀ < thetaHatSeq P γ y α β δ t i₀ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hβ : 0 < β := hα.trans hαβ
  let xs := thetaHatSeq P γ y α β δ
  let μs := muSeq P γ y α β δ; let νs := nuSeq P γ y α β δ
  have hff : IsFutureFollower y δ ω ω' := (mem_LRegion.mp (hstay t₀ le_rfl)).2.1
  obtain ⟨p₀, hp₀_ne, _, hp₀_cl, _, _, _, _, hIoo, _⟩ :=
    LRegion_threshold_bounds hV2 hδ hgen hε0 hε hff
  obtain ⟨_, i₀, _, hag, hcoord_cases⟩ :=
    LRegion_subset_and_coord_bounds hV2 hδ hgen hε0 hε hff
  set x₀ := criticalThreshold y δ p₀; set cT := cTildeVal y α β δ
  have hcT : 0 < cT := cTildeVal_pos hδ hgen
  have hε_cT : tubeFactor V * ε < cT / 2 :=
    (mul_lt_of_lt_one_left hε0 (tubeFactor_lt_one hV2)).trans_le
      (hε.trans (by rw [epsilonZero_def]; exact min_le_left _ _))
  have hθω_le : thetaHat y (augToScaleVec α β ω) ≤ x₀ - 2 * cT := by
    by_cases hgt : ∀ c ∈ diagSet y δ ω, c < thetaHat y (augToScaleVec α β ω)
    · obtain ⟨t'', ht''⟩ := eventually_notMem_MRegion_and_LRegion_right hV2 hPs hPsym hPrim hγ hα
        hαβ hδ hgen hε0 hε (isFutureFollower_iff.mp hff).1 hgt
      exact absurd (hstay (max t₀ (t'' + 1)) (le_max_left _ _))
        ((ht'' (max t₀ (t'' + 1)) (by omega)).2 ω')
    · push Not at hgt; obtain ⟨c₀, hc₀_mem, hc₀_le⟩ := hgt
      have hc₀_le_x₀ : c₀ ≤ x₀ := closure_minimal (s := diagSet y δ ω') (t := Set.Ici c₀)
        (fun b hb ↦ ((isFutureFollower_iff.mp hff).2.2.2.1 c₀ hc₀_mem b hb).le)
        isClosed_Ici hp₀_cl.2
      have hdist : 2 * cT ≤ |thetaHat y (augToScaleVec α β ω) - x₀| := by
        have hc_le : 2 * cT ≤ targetThresholdDist y α β δ := by
          dsimp [cT]; rw [cTildeVal_def]
          linarith [min_le_left (targetThresholdDist y α β δ / 2) (criticalGap y δ / 4)]
        exact hc_le.trans (targetThresholdDist_le_thetaHat y α β δ ω p₀)
      rw [abs_of_nonpos (by linarith)] at hdist; linarith
  set cν : ℝ := β⁻¹ ^ 2 / 2; have hcν : 0 < cν := half_pos (sq_pos_of_pos (inv_pos.mpr hβ))
  set Y : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ |y j|
  have hY_nn : 0 ≤ Y := (abs_nonneg _).trans
    (Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ i₀))
  set C_R : ℝ := (Y * α⁻¹ ^ 2) / cν; have hCR_nn : 0 ≤ C_R := div_nonneg (by positivity) hcν.le
  set κ : ℝ := (α ^ 2 / β ^ 2) * cT; have hκ : 0 < κ := by positivity
  set η : ℝ := κ * cν / (4 * (1 + C_R)); have hη : 0 < η := by positivity
  let uμ (s : ℕ) (i : V) : ℝ := y i / omegaHatSeq P γ y α β δ s i ^ 2
  let uν (s : ℕ) (i : V) : ℝ := 1 / omegaHatSeq P γ y α β δ s i ^ 2
  set v'ν : ℝ := 1 / (ω i₀).toScale α β ^ 2; set v''ν : ℝ := 1 / (ω' i₀).toScale α β ^ 2
  set v'μ : ℝ := y i₀ * v'ν; set v''μ : ℝ := y i₀ * v''ν
  have hu_other (s : ℕ) (hs : τ 0 ≤ s) (j : V) (hj : j ≠ i₀) :
      omegaHatSeq P γ y α β δ s j = augToScaleVec α β ω j := by
    have hs1 : 1 ≤ s := ht₀1.trans (hτ0.trans hs)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs1
    have hmem := ((LRegion_subset_and_coord_bounds hV2 hδ hgen hε0 hε hff).1
      (hstay (m + 1) (hτ0.trans hs))).imp (fun h ↦ (mem_thetaTubeRegion.mp h).2)
      (fun h ↦ (mem_thetaTubeRegion.mp h).2)
    rcases hmem with hm | hm
    · rw [omegaHatSeq_eq_augToScaleVec_of_mem_thetaRegion P γ y α β δ m hm]
    · rw [omegaHatSeq_eq_augToScaleVec_of_mem_thetaRegion P γ y α β δ m hm,
        augToScaleVec_apply, augToScaleVec_apply, hag j hj]
  have hu_alt {s : ℕ} (hs : τ 0 ≤ s) {ν : V → AugLabel}
      (hreg : xs s ∈ thetaRegion y δ ν) :
      omegaHatSeq P γ y α β δ s i₀ = (ν i₀).toScale α β := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (ht₀1.trans (hτ0.trans hs))
    rw [omegaHatSeq_eq_augToScaleVec_of_mem_thetaRegion P γ y α β δ m hreg, augToScaleVec_apply]
  have hnorm_le (w : ℕ → V → ℝ) (C : ℝ) (hw : ∀ s i, |w s i| ≤ C) (s : ℕ) :
      ‖WithLp.toLp 2 (w s)‖ ≤ (Fintype.card V : ℝ) * C := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
        ((abs_nonneg _).trans (hw s i₀))), EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : V, w s i ^ 2 ≤ ∑ _i : V, C ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (w s i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hw s i) 2
      _ = (Fintype.card V : ℝ) * C ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ((Fintype.card V : ℝ) * C) ^ 2 := by
          calc (Fintype.card V : ℝ) * C ^ 2
            _ = 1 * ((Fintype.card V : ℝ) * C ^ 2) := (one_mul _).symm
            _ ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * C ^ 2) := by
                gcongr; exact_mod_cast (by omega : 1 ≤ Fintype.card V)
            _ = ((Fintype.card V : ℝ) * C) ^ 2 := by ring
  set M : ℝ := (Fintype.card V : ℝ) * (max Y 1 * α⁻¹ ^ 2) + 1
  have hω_sq_ge (s : ℕ) (i : V) : α ^ 2 ≤ omegaHatSeq P γ y α β δ s i ^ 2 := by
    rcases omegaHatSeq_mem P γ y α β δ s i with h | h <;> rw [h]; nlinarith
  have huμ_bd (s : ℕ) : ‖WithLp.toLp 2 (uμ s)‖ ≤ M := (hnorm_le uμ (max Y 1 * α⁻¹ ^ 2)
    (fun t i ↦ by
      dsimp [uμ]; rw [abs_div, abs_pow, sq_abs, div_eq_mul_inv]
      exact mul_le_mul ((Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ i)).trans
        (le_max_left Y 1)) ((inv_anti₀ (sq_pos_of_pos hα) (hω_sq_ge t i)).trans_eq
          (inv_pow α 2).symm) (by positivity) (by positivity)) s).trans
    (by linarith)
  have huν_bd (s : ℕ) : ‖WithLp.toLp 2 (uν s)‖ ≤ M := (hnorm_le uν (max Y 1 * α⁻¹ ^ 2)
    (fun t i ↦ by
      dsimp [uν]; rw [abs_div, abs_one, abs_pow, sq_abs, one_div]
      exact (inv_anti₀ (sq_pos_of_pos hα) (hω_sq_ge t i)).trans
        ((inv_pow α 2).symm.trans_le (le_mul_of_one_le_left (by positivity) (le_max_right Y 1))))
    s).trans (by linarith)
  obtain ⟨k₀, _, ha_bd, hmain⟩ :=
    quellodellenote_of_cutoff hPs hPsym hPrim hPeigs hγ hτ i₀ (by positivity : 0 < M) hη
  have hμ_other (s : ℕ) (hs : τ 0 ≤ s) (j : V) (hj : j ≠ i₀) : uμ (s + 1) j = uμ s j := by
    dsimp [uμ]; rw [hu_other (s + 1) (by omega) j hj, hu_other s hs j hj]
  have hν_other (s : ℕ) (hs : τ 0 ≤ s) (j : V) (hj : j ≠ i₀) : uν (s + 1) j = uν s j := by
    dsimp [uν]; rw [hu_other (s + 1) (by omega) j hj, hu_other s hs j hj]
  obtain ⟨tBar_μ, b_μ, hb_μ, heq_μ⟩ := hmain v'μ v''μ uμ 0 (fun s _ ↦ huμ_bd s) hμ_other
    (fun k s hs1 hs2 ↦ by
      dsimp [uμ, v'μ, v'ν]
      rw [hu_alt (hτ.monotone (Nat.zero_le _) |>.trans hs1) (hI' k s hs1 hs2), div_eq_mul_inv,
        one_div])
    (fun k s hs1 hs2 ↦ by
      dsimp [uμ, v''μ, v''ν]
      rw [hu_alt (hτ.monotone (Nat.zero_le _) |>.trans hs1) (hI'' k s hs1 hs2), div_eq_mul_inv,
        one_div])
  obtain ⟨tBar_ν, b_ν, hb_ν, heq_ν⟩ := hmain v'ν v''ν uν 0 (fun s _ ↦ huν_bd s) hν_other
    (fun k s hs1 hs2 ↦ by
      dsimp [uν, v'ν]; rw [hu_alt (hτ.monotone (Nat.zero_le _) |>.trans hs1) (hI' k s hs1 hs2)])
    (fun k s hs1 hs2 ↦ by
      dsimp [uν, v''ν]; rw [hu_alt (hτ.monotone (Nat.zero_le _) |>.trans hs1) (hI'' k s hs1 hs2)])
  let D (t : ℕ) : ℝ := sampleMean (νs t)
  let r (t : ℕ) : ℝ := sampleMean (μs t) / D t
  let e_i (t : ℕ) : ℝ := xs t i₀ - r t -
    ((Matrix.consensusProjMatrix V *ᵥ μs t) i₀ -
      r t * (Matrix.consensusProjMatrix V *ᵥ νs t) i₀) / D t
  let e_m (t : ℕ) : ℝ := sampleMean (xs t) - r t
  have he_i : e_i =o[atTop] γ := thetaHatSeq_sub_ratio_isLittleO hPs hPsym hPrim hγ y hα hαβ δ i₀
  have he_m : e_m =o[atTop] γ := sampleMean_thetaHatSeq_isLittleO hPs hPsym hPrim hγ y hα hαβ δ
  have hγ_O : (fun t ↦ γ (t + 1)) =O[atTop] γ := IsBigO.of_bound 2 <|
    (hγ.tendsto_ratio.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun t ht ↦ by
      simpa [Real.norm_of_nonneg (hγ.pos _).le] using (div_le_iff₀ (hγ.pos t)).mp ht
  have hev_ν := eventually_half_inv_sq_le_sampleMean_nuSeq hPs hPsym hγ y hα hαβ δ
  have hD_sub : Tendsto (fun t ↦ D (t + 1) - D t) atTop (𝓝 0) := by
    have hmean_bd (t : ℕ) : |sampleMean (fun i ↦ 1 / omegaHatSeq P γ y α β δ t i ^ 2) - D t| ≤
        2 * α⁻¹ ^ 2 := by
      have h1 : |sampleMean (fun i ↦ 1 / omegaHatSeq P γ y α β δ t i ^ 2)| ≤ α⁻¹ ^ 2 := by
        rw [sampleMean_apply, div_eq_inv_mul, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
          inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ α⁻¹ ^ 2) fun i _ ↦ ?_).trans_eq
            (by simp [nsmul_eq_mul]))
        rw [abs_div, abs_one, abs_pow, sq_abs, one_div, inv_pow]
        exact inv_anti₀ (sq_pos_of_pos hα) (hω_sq_ge t i)
      have h2 : |D t| ≤ α⁻¹ ^ 2 := by
        dsimp only [D]
        rw [sampleMean_apply, div_eq_inv_mul, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
          inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ α⁻¹ ^ 2) fun i _ ↦ ?_).trans_eq
            (by simp [nsmul_eq_mul]))
        have hnn : 0 ≤ νs t i := by
          cases t with
          | zero => simp [νs]
          | succ k => exact (nuSeq_pos hPs hγ.mem_Ioo y hα hαβ δ k i).le
        rw [abs_of_nonneg hnn]
        exact nuSeq_le_inv_sq hPs hγ.mem_Ioo y hα hαβ δ t i
      linarith [(abs_sub _ _).trans (add_le_add h1 h2)]
    refine squeeze_zero_norm (fun t ↦ ?_)
      (by simpa using hγ.tendsto_zero.mul_const (2 * α⁻¹ ^ 2))
    have hid : D (t + 1) - D t =
        γ t * ((sampleMean fun i ↦ 1 / omegaHatSeq P γ y α β δ t i ^ 2) - D t) := by
      dsimp only [D]; rw [sampleMean_nuSeq_succ hPs hPsym]; ring
    simp only [Real.norm_eq_abs]
    rw [hid, abs_mul, abs_of_pos (hγ.pos t)]
    exact mul_le_mul_of_nonneg_left (hmean_bd t) (hγ.pos t).le
  have hr_bd : ∀ᶠ t in atTop, |r t| ≤ C_R := hev_ν.mono fun t ht ↦ by
    have hμ_le : |sampleMean (μs t)| ≤ Y * α⁻¹ ^ 2 := by
      rw [sampleMean_apply, div_eq_inv_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
        inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
        abs_muSeq_le hPs hγ.mem_Ioo y hα hαβ δ t i).trans_eq (by simp [Y, nsmul_eq_mul]))
    dsimp [r, C_R]; rw [abs_div, abs_of_pos (hcν.trans_le ht)]
    exact div_le_div₀ (by positivity) hμ_le hcν ht
  have hinv_sub : Tendsto (fun t ↦ (D (t + 1))⁻¹ - (D t)⁻¹) atTop (𝓝 0) := by
    have hbd : ∀ᶠ t in atTop, ‖(D (t + 1))⁻¹ - (D t)⁻¹‖ ≤ (cν ^ 2)⁻¹ * |D (t + 1) - D t| := by
      filter_upwards [hev_ν, (tendsto_add_atTop_nat 1).eventually hev_ν] with t ht0 ht1
      have h0 : 0 < D t := hcν.trans_le ht0; have h1 : 0 < D (t + 1) := hcν.trans_le ht1
      rw [Real.norm_eq_abs, show (D (t + 1))⁻¹ - (D t)⁻¹ = (D t - D (t + 1)) / (D (t + 1) * D t) by
        field_simp [h0.ne', h1.ne'], abs_div, abs_of_pos (mul_pos h1 h0), abs_sub_comm (D t),
        div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (sq_pos_of_pos hcν) (by rw [sq]; exact mul_le_mul ht1 ht0 hcν.le h1.le))
        (abs_nonneg _)
    exact squeeze_zero_norm' hbd (by simpa using hD_sub.abs.const_mul (cν ^ 2)⁻¹)
  have hr_sub : Tendsto (fun t ↦ r (t + 1) - r t) atTop (𝓝 0) := by
    have h1 := tendsto_sampleMean_thetaHatSeq_succ_sub_zero hPs hPsym hPrim hγ y (δ := δ) hα hαβ
    have h2 : Tendsto e_m atTop (𝓝 0) := he_m.trans_tendsto hγ.tendsto_zero
    have h0 := (h1.sub (h2.comp (tendsto_add_atTop_nat 1))).add h2
    rw [sub_zero, add_zero] at h0
    exact h0.congr fun t ↦ by dsimp only [e_m, xs, Function.comp_def]; ring
  have hN₁_O : (fun t ↦ (Matrix.consensusProjMatrix V *ᵥ μs (t + 1)) i₀ -
      r (t + 1) * (Matrix.consensusProjMatrix V *ᵥ νs (t + 1)) i₀) =O[atTop] γ := by
    have hμO := ((consensusProjMatrix_muSeq_isBigO hPs hPsym hPrim hγ y hα hαβ δ).comp_tendsto
      (tendsto_add_atTop_nat 1)).trans hγ_O
    have hνO := ((consensusProjMatrix_nuSeq_isBigO hPs hPsym hPrim hγ y hα hαβ δ).comp_tendsto
      (tendsto_add_atTop_nat 1)).trans hγ_O
    have hrO : (fun t ↦ r (t + 1)) =O[atTop] (fun _ ↦ (1 : ℝ)) := IsBigO.of_bound C_R <|
      ((tendsto_add_atTop_nat 1).eventually hr_bd).mono fun t ht ↦ by simpa using ht
    have hμi : (fun t ↦ (Matrix.consensusProjMatrix V *ᵥ μs (t + 1)) i₀) =O[atTop] γ :=
      (IsBigO.of_norm_le fun t ↦ (Real.norm_eq_abs _).trans_le
        (abs_apply_le_norm_toLp _ i₀)).trans hμO
    have hνi : (fun t ↦ (Matrix.consensusProjMatrix V *ᵥ νs (t + 1)) i₀) =O[atTop] γ :=
      (IsBigO.of_norm_le fun t ↦ (Real.norm_eq_abs _).trans_le
        (abs_apply_le_norm_toLp _ i₀)).trans hνO
    exact hμi.sub (by simpa using hrO.mul hνi)
  have hν_div_O : (fun t ↦ (Matrix.consensusProjMatrix V *ᵥ νs (t + 1)) i₀ / D t) =O[atTop] γ := by
    have hνi : (fun t ↦ (Matrix.consensusProjMatrix V *ᵥ νs (t + 1)) i₀) =O[atTop] γ :=
      (IsBigO.of_norm_le fun t ↦ (Real.norm_eq_abs _).trans_le
        (abs_apply_le_norm_toLp _ i₀)).trans
        (((consensusProjMatrix_nuSeq_isBigO hPs hPsym hPrim hγ y hα hαβ δ).comp_tendsto
          (tendsto_add_atTop_nat 1)).trans hγ_O)
    have hinvO : (fun t ↦ (D t)⁻¹) =O[atTop] (fun _ ↦ (1 : ℝ)) :=
      IsBigO.of_bound cν⁻¹ <| hev_ν.mono fun t ht ↦ by
        rw [Real.norm_eq_abs, norm_one, mul_one, abs_inv, abs_of_pos (hcν.trans_le ht)]
        exact inv_anti₀ hcν ht
    simpa [div_eq_mul_inv] using hνi.mul hinvO
  let rem (t : ℕ) : ℝ := (e_i (t + 1) - e_i t) - (e_m (t + 1) - e_m t) +
    ((Matrix.consensusProjMatrix V *ᵥ μs (t + 1)) i₀ -
      r (t + 1) * (Matrix.consensusProjMatrix V *ᵥ νs (t + 1)) i₀) *
      ((D (t + 1))⁻¹ - (D t)⁻¹) -
    (r (t + 1) - r t) * ((Matrix.consensusProjMatrix V *ᵥ νs (t + 1)) i₀ / D t)
  have hrem_o : rem =o[atTop] γ := by
    have ho1 := (he_i.comp_tendsto (tendsto_add_atTop_nat 1)).trans_isBigO hγ_O |>.sub he_i
    have ho2 := (he_m.comp_tendsto (tendsto_add_atTop_nat 1)).trans_isBigO hγ_O |>.sub he_m
    have ho3 : (fun t ↦ ((Matrix.consensusProjMatrix V *ᵥ μs (t + 1)) i₀ -
        r (t + 1) * (Matrix.consensusProjMatrix V *ᵥ νs (t + 1)) i₀) *
          ((D (t + 1))⁻¹ - (D t)⁻¹)) =o[atTop] γ := by
      simpa using hN₁_O.mul_isLittleO ((isLittleO_one_iff ℝ).mpr hinv_sub)
    have ho4 : (fun t ↦ (r (t + 1) - r t) *
        ((Matrix.consensusProjMatrix V *ᵥ νs (t + 1)) i₀ / D t)) =o[atTop] γ := by
      simpa using ((isLittleO_one_iff ℝ).mpr hr_sub).mul_isBigO hν_div_O
    exact ((ho1.sub ho2).add ho3).sub ho4
  obtain ⟨rSeq, T_c, hr_o, hc_ge, _, hpar⟩ :=
    parallel_mean_step (δ := δ) hPs hPsym hPrim hγ y hα hαβ
  obtain ⟨T_big, hT_big⟩ := eventually_atTop.mp <| (eventually_ge_atTop (max (max t₀ T_c)
    (max tBar_μ tBar_ν))).and <| hev_ν.and <| hr_bd.and <|
    (hr_o.bound (by positivity : 0 < κ / 8)).and <|
    (hrem_o.bound (by positivity : 0 < κ / 8)).and <|
    ((he_m.trans_tendsto hγ.tendsto_zero).eventually (Metric.ball_mem_nhds 0 (by positivity :
      0 < δ / 4)))
  refine ⟨T_big, i₀, ?_, fun t ht ⟨k, hk1, hk2⟩ ↦ ?_⟩
  · rcases hcoord_cases with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    exacts [Or.inl ⟨h1, h2⟩, Or.inr ⟨h1, h2⟩]
  · obtain ⟨ht_ge, hDt, hrt, hr_le, hrem_le, hem_ball⟩ := hT_big t ht
    have ht_t0 : t₀ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht_ge)
    have hDt_pos : 0 < D t := hcν.trans_le hDt
    have hreg : xs t ∈ thetaRegion y δ ω := hI' k t hk1 hk2
    have hstep_par := (hpar t ω (ht₀1.trans ht_t0) hreg).2
    have hμ_step := heq_μ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht_ge))
      ⟨k, hk1, hk2⟩
    have hν_step := heq_ν t ((le_max_right _ _).trans ((le_max_right _ _).trans ht_ge))
      ⟨k, hk1, hk2⟩
    rw [show linearConsensusSeq P γ uμ 0 = μs from
      (muSeq_eq_linearConsensusSeq P γ y α β δ).symm] at hμ_step
    rw [show linearConsensusSeq P γ uν 0 = νs from
      (nuSeq_eq_linearConsensusSeq P γ y α β δ).symm] at hν_step
    have hxs_id : xs (t + 1) i₀ - xs t i₀ = (sampleMean (xs (t + 1)) - sampleMean (xs t)) +
        ((Matrix.consensusProjMatrix V *ᵥ (μs (t + 1) - μs t)) i₀ -
          r t * (Matrix.consensusProjMatrix V *ᵥ (νs (t + 1) - νs t)) i₀) / D t + rem t := by
      have hc1 : (Matrix.consensusProjMatrix V *ᵥ (μs (t + 1) - μs t)) i₀ =
          (Matrix.consensusProjMatrix V *ᵥ μs (t + 1)) i₀ -
            (Matrix.consensusProjMatrix V *ᵥ μs t) i₀ := by
        rw [Matrix.mulVec_sub]; rfl
      have hc2 : (Matrix.consensusProjMatrix V *ᵥ (νs (t + 1) - νs t)) i₀ =
          (Matrix.consensusProjMatrix V *ᵥ νs (t + 1)) i₀ -
            (Matrix.consensusProjMatrix V *ᵥ νs t) i₀ := by
        rw [Matrix.mulVec_sub]; rfl
      dsimp only [rem, e_i, e_m]
      rw [hc1, hc2]
      simp only [div_eq_mul_inv]
      ring
    have hterm_par : parallelStepCoeff P γ y α β δ t * γ t *
        (thetaHat y (augToScaleVec α β ω) - sampleMean (xs t)) ≤ -κ * γ t := by
      have hm_lo := (hIoo _ (hstay t ht_t0)).1
      have hdiff_le : thetaHat y (augToScaleVec α β ω) - sampleMean (xs t) ≤ -cT := by linarith
      have hc_mul := mul_le_mul_of_nonneg_right (hc_ge t) (hγ.pos t).le
      have hneg := mul_le_mul_of_nonpos_right hc_mul (by linarith : (-cT : ℝ) ≤ 0)
      have h2 := mul_le_mul_of_nonneg_left hdiff_le
        (mul_nonneg ((by positivity : 0 ≤ α ^ 2 / β ^ 2).trans (hc_ge t)) (hγ.pos t).le)
      refine h2.trans (hneg.trans_eq ?_); dsimp [κ]; ring
    have hterm_alt : ((Matrix.consensusProjMatrix V *ᵥ (μs (t + 1) - μs t)) i₀ -
        r t * (Matrix.consensusProjMatrix V *ᵥ (νs (t + 1) - νs t)) i₀) / D t ≤ (κ / 4) * γ t := by
      rw [hμ_step, hν_step]
      have hprod_neg : (v'ν - v''ν) * (y i₀ - r t) < 0 := by
        rw [dist_zero_right, Real.norm_eq_abs, abs_lt] at hem_ball
        rcases hcoord_cases with ⟨hω0, hω'0, hL⟩ | ⟨hω0, hω'0, hL⟩
        · have hv_neg : v'ν - v''ν < 0 := by
            dsimp [v'ν, v''ν]; rw [hω0, hω'0, AugLabel.toScale_betaMinus, AugLabel.toScale_alpha]
            exact sub_neg.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos hα) (by nlinarith))
          have hy_pos : 0 < y i₀ - r t := by linarith [(hL _ (hstay t ht_t0)).1, hem_ball.2]
          exact mul_neg_of_neg_of_pos hv_neg hy_pos
        · have hv_pos : 0 < v'ν - v''ν := by
            dsimp [v'ν, v''ν]; rw [hω0, hω'0, AugLabel.toScale_alpha, AugLabel.toScale_betaPlus]
            exact sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos hα) (by nlinarith))
          have hy_neg : y i₀ - r t < 0 := by linarith [(hL _ (hstay t ht_t0)).2.1, hem_ball.1]
          exact mul_neg_of_pos_of_neg hv_pos hy_neg
      have hmain_eq : (alternatingWeight hPsym γ τ i₀ k₀ t * γ t * (v'μ - v''μ) + b_μ t -
          r t * (alternatingWeight hPsym γ τ i₀ k₀ t * γ t * (v'ν - v''ν) + b_ν t)) / D t =
          (alternatingWeight hPsym γ τ i₀ k₀ t * γ t * ((v'ν - v''ν) * (y i₀ - r t))) / D t +
            (b_μ t - r t * b_ν t) / D t := by
        dsimp [v'μ, v''μ]; ring
      have hle0 : (alternatingWeight hPsym γ τ i₀ k₀ t * γ t *
          ((v'ν - v''ν) * (y i₀ - r t))) / D t ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (ha_bd t).1 (hγ.pos t).le) hprod_neg.le) hDt_pos.le
      have hb_le : (b_μ t - r t * b_ν t) / D t ≤ (κ / 4) * γ t := by
        have hnum : |b_μ t - r t * b_ν t| ≤ (1 + C_R) * (η * γ t) :=
          (abs_sub _ _).trans <| by
            rw [abs_mul]; linarith [hb_μ t ((le_max_left _ _).trans ((le_max_right _ _).trans
              ht_ge)), hb_ν t ((le_max_right _ _).trans ((le_max_right _ _).trans ht_ge)),
              mul_le_mul hrt (hb_ν t ((le_max_right _ _).trans ((le_max_right _ _).trans ht_ge)))
                (abs_nonneg _) hCR_nn]
        refine (le_abs_self _).trans ((abs_div _ _).trans_le ?_)
        rw [abs_of_pos hDt_pos]
        refine (div_le_div₀ ((abs_nonneg _).trans hnum) hnum hcν hDt).trans_eq ?_
        dsimp [η]; field_simp [hcν.ne', (by positivity : (1 + C_R) ≠ 0)]
      linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (hγ.pos t).le] at hr_le hrem_le
    have hr1 := (abs_le.mp hr_le).2; have hr2 := (abs_le.mp hrem_le).2
    have hlt_0 : -κ * γ t + (κ / 8) * γ t + (κ / 4) * γ t + (κ / 8) * γ t < 0 := by
      have : -κ * γ t + (κ / 8) * γ t + (κ / 4) * γ t + (κ / 8) * γ t = -(κ / 2) * γ t := by ring
      rw [this]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (half_pos hκ)) (hγ.pos t)
    linarith [hxs_id, hstep_par, hterm_par, hterm_alt, hr1, hr2]

/-- **Proposition `limbo1` (Proof of F3)**: for generic data and `2 ≤ |V|`, the IA iterates
eventually exit the union of all transition layers `⋃ ω ω', LRegion y δ ε ω ω'`. -/
theorem limbo1 {V : Type*} [Fintype V] [DecidableEq V] (hV2 : 2 ≤ Fintype.card V)
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive)
    (hPeigs : ∀ j : V, 0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {y : V → ℝ} {α β δ ε : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε)
    (hε : ε ≤ epsilonZero y α β δ) :
    ∃ t''' : ℕ, ∀ t > t''', ∀ ω ω' : V → AugLabel,
      thetaHatSeq P γ y α β δ t ∉ LRegion y δ ε ω ω' := by
  by_contra hnot; push Not at hnot
  have hfreq : ∀ N : ℕ, ∃ t > N, ∃ ω₁ ω₂ : V → AugLabel,
      thetaHatSeq P γ y α β δ t ∈ LRegion y δ ε ω₁ ω₂ := fun N ↦ by
    obtain ⟨t, ht, ω₁, ω₂, hmem⟩ := hnot N; exact ⟨t, ht, ω₁, ω₂, hmem⟩
  obtain ⟨t₀, ω, ω', ht₀1, hstay⟩ :=
    eventually_single_LRegion hV2 hPs hPsym hPrim hγ hα hαβ hδ hgen hε0 hε hfreq
  obtain ⟨τ, hτ, hτ0, hI', hI''⟩ := exists_alternating_times_of_LRegion hV2 hPs hPsym hPrim hγ hα
    hαβ hδ hgen hε0 hε ht₀1 hstay
  obtain ⟨T, i₀, hcases, hdec⟩ :=
    limbo1_step_drift hV2 hPs hPsym hPrim hPeigs hγ hα hαβ hδ hgen hε0 hε ht₀1 hstay hτ hτ0 hI'
      hI''
  let t : ℕ := τ (2 * T + 1) - 1
  have hlt1 : τ (2 * T) < τ (2 * T + 1) := hτ (by omega)
  have hle_T : T ≤ τ (2 * T) := (by omega : T ≤ 2 * T).trans (hτ.id_le (2 * T))
  have ht_ge : T ≤ t := by omega
  have hlt_dec := hdec t ht_ge ⟨T, by omega, by omega⟩
  have hmem_t : thetaHatSeq P γ y α β δ t ∈ thetaRegion y δ ω := hI' T t (by omega) (by omega)
  have hmem_s : thetaHatSeq P γ y α β δ (t + 1) ∈ thetaRegion y δ ω' := by
    rw [show t + 1 = τ (2 * T + 1) by omega]
    exact hI'' T (τ (2 * T + 1)) le_rfl (hτ (by omega))
  have h1 := mem_thetaRegion.mp hmem_t i₀; have h2 := mem_thetaRegion.mp hmem_s i₀
  rcases hcases with ⟨hω0, hω'0⟩ | ⟨hω0, hω'0⟩
  · simp [hω0, hω'0, abs_lt] at h1 h2; linarith
  · simp [hω0, hω'0, abs_lt] at h1 h2; linarith

/-! ### 3. Deterministic convergence for generic data (`converges_ia_of_isGenericData`) -/

/-- Deterministic convergence of IA for any generic observation vector `y` on a nonempty network,
including `O(γ^{(t)})` convergence rate and fixed-point equations. -/
theorem converges_ia_of_isGenericData {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive)
    (hPeigs : ∀ j : V, 0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {y : V → ℝ} {α β δ : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hδ : 0 < δ) (hgen : IsGenericData y α β δ) :
    ∃ (ωIA : V → ℝ) (θIA : ℝ),
      (∃ t₀ : ℕ, ∀ t ≥ t₀, omegaHatSeq P γ y α β δ t = ωIA) ∧
      (∀ i : V, Tendsto (fun t : ℕ ↦ thetaHatSeq P γ y α β δ t i) atTop (𝓝 θIA)) ∧
      (∀ i : V, (fun t : ℕ ↦ thetaHatSeq P γ y α β δ t i - θIA) =O[atTop] γ) ∧
      θIA = thetaHat y ωIA ∧ ωIA = omegaHat y α β δ θIA ∧ (∀ j : V, ωIA j = α ∨ ωIA j = β) := by
  by_cases hV2 : 2 ≤ Fintype.card V
  · set ε := epsilonZero y α β δ; have hε0 : 0 < ε := epsilonZero_pos hδ hgen
    obtain ⟨t''', ht'''⟩ := limbo1 hV2 hPs hPsym hPrim hPeigs hγ hα hαβ hδ hgen hε0 le_rfl
    have hF3 : ∀ᶠ t : ℕ in atTop, ∀ ω₁ ω₂ : V → AugLabel,
        thetaHatSeq P γ y α β δ t ∉ LRegion y δ ε ω₁ ω₂ :=
      eventually_atTop.mpr ⟨t''' + 1, fun t ht ↦ ht''' t (by omega)⟩
    have hexit (ω : V → AugLabel) : ∃ Tω : ℕ,
        (constVec (thetaHat y (augToScaleVec α β ω)) ∉ thetaRegion y δ ω →
          ∀ t ≥ Tω, thetaHatSeq P γ y α β δ t ∉ thetaTubeRegion y δ ε ω) ∧
        (constVec (thetaHat y (augToScaleVec α β ω)) ∈ thetaRegion y δ ω →
          ∀ t ≥ Tω, thetaHatSeq P γ y α β δ t ∈ MRegion y δ ε ω →
          thetaHatSeq P γ y α β δ (t + 1) ∈ MRegion y δ ε ω) := by
      by_cases hθ : constVec (thetaHat y (augToScaleVec α β ω)) ∈ thetaRegion y δ ω
      · obtain ⟨t', ht'⟩ := eventually_invariant_MRegion hV2 hPs hPsym hPrim hγ hα hαβ hδ hgen
          hε0 le_rfl hθ
        exact ⟨t', fun hn ↦ absurd hθ hn, fun _ ↦ ht'⟩
      · obtain ⟨t'', ht''⟩ := eventually_notMem_thetaTubeRegion_of_notMem_LRegion hV2 hPs hPsym
          hPrim hγ hα hαβ hδ hgen hε0 le_rfl hF3 hθ
        exact ⟨t'' + 1, fun _ t ht ↦ ht'' t (by omega), fun h ↦ absurd h hθ⟩
    choose Tω hTω using hexit
    obtain ⟨t_tube, htube⟩ := eventually_atTop.mp
      (((tendsto_norm_consensusProjMatrix_thetaHatSeq hPs hPsym hPrim hγ y hα hαβ δ).congr
        fun t ↦ by rw [consensusProjMatrix_mulVec_eq_centerVec]).eventually (gt_mem_nhds hε0))
    set T₀ := max (max (t''' + 1) t_tube) (Finset.univ.sup Tω)
    have hT₀_tube : thetaHatSeq P γ y α β δ T₀ ∈ consensusTube ε :=
      mem_consensusTube.mpr (htube T₀ ((le_max_right _ _).trans (le_max_left _ _)))
    have hT₀_mem := mem_thetaRegion_augClassify y δ (thetaHatSeq P γ y α β δ T₀)
    set ω := augClassify y δ (thetaHatSeq P γ y α β δ T₀)
    have hθ_in : constVec (thetaHat y (augToScaleVec α β ω)) ∈ thetaRegion y δ ω := by
      by_contra hnot
      exact (hTω ω).1 hnot T₀ ((Finset.le_sup (Finset.mem_univ ω)).trans (le_max_right _ _))
        (mem_thetaTubeRegion.mpr ⟨hT₀_tube, hT₀_mem⟩)
    have hT₀_M : thetaHatSeq P γ y α β δ T₀ ∈ MRegion y δ ε ω := by
      have hc := hT₀_tube
      rw [consensusTube_eq_iUnion_MRegion_union_LRegion hV2 hδ hgen hε0 le_rfl] at hc
      rcases hc with hM | hL
      · obtain ⟨ν, hxν⟩ := mem_iUnion.mp hM
        rwa [eq_augClassify_of_mem_thetaRegion hδ
          (mem_thetaTubeRegion.mp (mem_MRegion.mp hxν).1).2] at hxν
      · obtain ⟨ω₁, h1⟩ := mem_iUnion.mp hL; obtain ⟨ω₂, hxL⟩ := mem_iUnion.mp h1
        exact absurd hxL (ht''' T₀ (by omega) ω₁ ω₂)
    have hstay_M (t : ℕ) (ht : T₀ ≤ t) : thetaHatSeq P γ y α β δ t ∈ MRegion y δ ε ω := by
      induction t, ht using Nat.le_induction with
      | base => exact hT₀_M
      | succ t hle ih => exact (hTω ω).2 hθ_in t ((Finset.le_sup (Finset.mem_univ ω)).trans
          ((le_max_right _ _).trans hle)) ih
    have hω_stab : ∃ t₀ : ℕ, ∀ t ≥ t₀, omegaHatSeq P γ y α β δ t = augToScaleVec α β ω :=
      ⟨T₀ + 1, fun t ht ↦ by
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ t)
        exact omegaHatSeq_eq_augToScaleVec_of_mem_thetaRegion P γ y α β δ s
          (mem_thetaTubeRegion.mp (mem_MRegion.mp (hstay_M (s + 1) (by omega))).1).2⟩
    refine ⟨augToScaleVec α β ω, thetaHat y (augToScaleVec α β ω), hω_stab,
      tendsto_thetaHatSeq_of_eventually_const hPs hPsym hPrim hγ y hα hαβ δ hω_stab,
      thetaHatSeq_sub_thetaHat_isBigO hPs hPsym hPrim hγ y hα hαβ δ hω_stab, rfl,
      (omegaHat_eq_augToScaleVec_of_mem_thetaRegion y α β δ _
        (constVec_def _ ▸ hθ_in)).symm, augToScaleVec_mem α β ω⟩
  · have hV1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    obtain ⟨ωIA, θIA, hω, _, htend, hO, hθ, hωf, hmem⟩ :=
      card_eq_one_ia_converges hV1 hPs hγ y hα hαβ hδ
    exact ⟨ωIA, θIA, ⟨0, fun t _ ↦ hω t⟩, htend, hO, hθ, hωf, hmem⟩

/-- Any fixed point `θ = θ̂(ω̂(θ))` under generic data is a local maximum of `L_N`. -/
theorem mem_mlLocalMaxSet_of_fixed_of_isGenericData {V : Type*} [Fintype V] [Nonempty V]
    {y : V → ℝ} {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hgen : IsGenericData y α β (thresholdDelta α β p)) {ω : V → ℝ} {θ : ℝ}
    (hθ : θ = thetaHat y ω) (hω : ω = omegaHat y α β (thresholdDelta α β p) θ) :
    θ ∈ mlLocalMaxSet y α β p := by
  set δ := thresholdDelta α β p
  refine mem_mlLocalMaxSet_of_stationary_nonboundary y hα hαβ hp0 hp1
    ((mem_stationaryThetaSet_iff_fixed y hαβ).mpr (by rw [← hω, hθ])) fun i ↦ ?_
  have hω_eq : ω = augToScaleVec α β (augClassify y δ (constVec θ)) := by
    rw [hω]; exact omegaHat_eq_augToScaleVec_of_mem_thetaRegion y α β δ θ
      (constVec_def θ ▸ mem_thetaRegion_augClassify y δ (constVec θ))
  rw [hθ, hω_eq, abs_sub_comm]
  exact hgen.thetaHat_dist_ne (augClassify y δ (constVec θ)) i

/-! ### 4. Almost-sure generic data and Theorem `teo:convergenza` -/

private def singleCoordSlice {V : Type*} [DecidableEq V] (i : V) (x : ℝ)
    (z : {j : V // j ≠ i} → ℝ) (j : V) : ℝ :=
  if h : j = i then x else z ⟨j, h⟩

private lemma ae_pi_null_of_finite_slice {V : Type*} [Fintype V] [DecidableEq V]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] (i : V)
    {S : Set (V → ℝ)} (hS : MeasurableSet S)
    (hfin : ∀ z : {j : V // j ≠ i} → ℝ, {x : ℝ | singleCoordSlice i x z ∈ S}.Finite) :
    Measure.pi (fun _ : V ↦ μ) S = 0 := by
  let eEquiv : (V → ℝ) ≃ ℝ × ({j : V // j ≠ i} → ℝ) :=
    { toFun := fun y ↦ (y i, fun j ↦ y j.1)
      invFun := fun p ↦ singleCoordSlice i p.1 p.2
      left_inv := fun y ↦ funext fun j ↦ by
        dsimp [singleCoordSlice]; split_ifs with h <;> [rw [h]; rfl]
      right_inv := fun ⟨x, z⟩ ↦ Prod.ext (by simp [singleCoordSlice]) (funext fun j ↦ by
        simp [singleCoordSlice, j.2]) }
  have hm1 : Measurable eEquiv :=
    (measurable_pi_apply i).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  have hm2 : Measurable eEquiv.symm := measurable_pi_iff.mpr fun j ↦ by
    dsimp [eEquiv, singleCoordSlice]
    split_ifs with h
    · exact measurable_fst
    · exact (measurable_pi_apply (⟨j, h⟩ : {k : V // k ≠ i})).comp measurable_snd
  let e : (V → ℝ) ≃ᵐ ℝ × ({j : V // j ≠ i} → ℝ) := ⟨eEquiv, hm1, hm2⟩
  have mp_symm : MeasurePreserving e.symm (μ.prod (Measure.pi fun _ : {j : V // j ≠ i} ↦ μ))
      (Measure.pi fun _ : V ↦ μ) := ⟨e.symm.measurable, (Measure.pi_eq fun s hs ↦ by
    have hpre : e.symm ⁻¹' Set.univ.pi s =
        s i ×ˢ Set.univ.pi (fun j : {j : V // j ≠ i} ↦ s j.1) := by
      ext ⟨x, z⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, e,
        eEquiv, MeasurableEquiv.symm_mk]
      constructor
      · intro h
        exact ⟨by simpa [singleCoordSlice] using h i,
          fun j ↦ by simpa [singleCoordSlice, j.2] using h j.1⟩
      · rintro ⟨hx, hz⟩ j
        change singleCoordSlice i x z j ∈ s j
        dsimp only [singleCoordSlice]
        split_ifs with hj
        · exact hj ▸ hx
        · exact hz ⟨j, hj⟩
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
      Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ (fun j : V ↦ μ (s j))
        (Finset.mem_univ i)]
    congr 1
    refine Finset.prod_bij (fun k _ ↦ k.1) (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2,
      Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm⟩
  have mp : MeasurePreserving e (Measure.pi fun _ : V ↦ μ)
      (μ.prod (Measure.pi fun _ : {j : V // j ≠ i} ↦ μ)) := mp_symm.symm
  rw [show S = e ⁻¹' (e.symm ⁻¹' S) from by ext y; simp]
  rw [mp.measure_preimage_equiv (e.symm ⁻¹' S),
    Measure.prod_apply_symm (hS.preimage e.symm.measurable)]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun z ↦ ?_)
  exact (hfin z).measure_zero μ

/-- Generic data holds `Measure.pi`-almost surely under `gaussianMixtureMeasure`. -/
theorem ae_isGenericData_pi {V : Type*} [Fintype V] {α β p θStar δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) :
    ∀ᵐ y ∂Measure.pi (fun _ : V ↦ gaussianMixtureMeasure α β p θStar),
      IsGenericData y α β δ := by
  classical
  set μ := gaussianMixtureMeasure α β p θStar
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  have := nullSingletonClass_gaussianMixtureMeasure (p := p) (θStar := θStar) hα hβ
  let app (k : V) : Continuous (fun y : V → ℝ ↦ y k) := continuous_apply k
  have h1 : ∀ᵐ y ∂Measure.pi (fun _ : V ↦ μ),
      ∀ i j : V, i ≠ j → y i ≠ y j ∧ |y i - y j| ≠ δ ∧ |y i - y j| ≠ 2 * δ := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h ↦ absurd hij h
    · rw [ae_iff]
      have hS : MeasurableSet {y : V → ℝ | ¬ (i ≠ j → y i ≠ y j ∧ |y i - y j| ≠ δ ∧
          |y i - y j| ≠ 2 * δ)} := by
        have hm : IsClosed {y : V → ℝ | y i = y j ∨ |y i - y j| = δ ∨ |y i - y j| = 2 * δ} :=
          (isClosed_eq (app i) (app j)).union <|
            (isClosed_eq (continuous_abs.comp ((app i).sub (app j)))
              (continuous_const (y := δ))).union
            (isClosed_eq (continuous_abs.comp ((app i).sub (app j)))
              (continuous_const (y := 2 * δ)))
        exact hm.measurableSet.congr <| by ext y; simp [hij]; tauto
      refine ae_pi_null_of_finite_slice i hS fun z ↦ ?_
      set a := z ⟨j, Ne.symm hij⟩
      have hsub : {x : ℝ | singleCoordSlice i x z ∈
            {y : V → ℝ | ¬ (i ≠ j → y i ≠ y j ∧ |y i - y j| ≠ δ ∧ |y i - y j| ≠ 2 * δ)}} ⊆
          {a, a + δ, a - δ, a + 2 * δ, a - 2 * δ} := by
        intro x hx
        have hxi : singleCoordSlice i x z i = x := by simp [singleCoordSlice]
        have hxj : singleCoordSlice i x z j = a := by simp [singleCoordSlice, Ne.symm hij, a]
        simp only [Set.mem_ofPred_eq, hxi, hxj, ne_eq, not_forall, not_and, not_not] at hx
        obtain ⟨_, hx⟩ := hx
        rcases eq_or_ne x a with rfl | hne
        · simp
        · rcases eq_or_ne |x - a| δ with heq1 | hne1
          · rcases (abs_eq hδ.le).mp heq1 with h | h
            · have : x = a + δ := by linarith
              simp [this]
            · have : x = a - δ := by linarith
              simp [this]
          · have heq2 := hx hne hne1
            rcases (abs_eq (by positivity : 0 ≤ 2 * δ)).mp heq2 with h | h
            · have : x = a + 2 * δ := by linarith
              simp [this]
            · have : x = a - 2 * δ := by linarith
              simp [this]
      exact Set.Finite.subset (Set.toFinite _) hsub
  have h2 : ∀ᵐ y ∂Measure.pi (fun _ : V ↦ μ),
      ∀ (ω : V → AugLabel) (i : V), |thetaHat y (augToScaleVec α β ω) - y i| ≠ δ := by
    refine ae_all_iff.mpr fun ω ↦ ae_all_iff.mpr fun i ↦ ?_
    set w := augToScaleVec α β ω
    have hw_pos (j : V) : 0 < w j :=
      (augToScaleVec_mem α β ω j).elim (fun h ↦ by dsimp [w]; rw [h]; exact hα)
        (fun h ↦ by dsimp [w]; rw [h]; exact hβ)
    by_cases hV2 : 2 ≤ Fintype.card V
    · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      set W : ℝ := ∑ j : V, 1 / w j ^ 2
      have hW_pos : 0 < W := Finset.sum_pos
        (fun j _ ↦ one_div_pos.mpr (sq_pos_of_pos (hw_pos j))) Finset.univ_nonempty
      set Wrest : ℝ := ∑ k : {j : V // j ≠ i}, 1 / w k.1 ^ 2
      obtain ⟨j₀, hj₀⟩ := exists_ne i
      have hWrest_pos : 0 < Wrest := Finset.sum_pos
        (fun k _ ↦ one_div_pos.mpr (sq_pos_of_pos (hw_pos k.1))) ⟨⟨j₀, hj₀⟩, Finset.mem_univ _⟩
      set c : ℝ := Wrest / W
      have hc_ne : c ≠ 0 := (div_pos hWrest_pos hW_pos).ne'
      have hW_split : W = 1 / w i ^ 2 + Wrest := by
        dsimp [W, Wrest]
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ 1 / w j ^ 2) (Finset.mem_univ i)]
        congr 1; symm
        refine Finset.sum_bij (fun k _ ↦ k.1)
          (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
          (fun k₁ _ k₂ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have hS : MeasurableSet {y : V → ℝ | |thetaHat y w - y i| = δ} := by
        have hcont : Continuous fun y : V → ℝ ↦ thetaHat y w := by
          simp_rw [thetaHat_def]
          exact (continuous_finsetSum Finset.univ fun j _ ↦ (app j).div_const _).div_const _
        exact (isClosed_eq (continuous_abs.comp (hcont.sub (app i)))
          (continuous_const (y := δ))).measurableSet
      rw [ae_iff]
      simp only [ne_eq, not_not]
      refine ae_pi_null_of_finite_slice i hS fun z ↦ ?_
      let R : ℝ := (∑ k : {j : V // j ≠ i}, z k / w k.1 ^ 2) / W
      have hsub : {x : ℝ | singleCoordSlice i x z ∈
            {y : V → ℝ | |thetaHat y w - y i| = δ}} ⊆ {(R + δ) / c, (R - δ) / c} := by
        intro x hx; simp only [Set.mem_ofPred_eq] at hx
        set y := singleCoordSlice i x z
        have hxi : y i = x := by simp [y, singleCoordSlice]
        have hxj (k : V) (hk : k ≠ i) : y k = z ⟨k, hk⟩ := by simp [y, singleCoordSlice, hk]
        have hnum : ∑ j : V, y j / w j ^ 2 = x / w i ^ 2 + R * W := by
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ y j / w j ^ 2) (Finset.mem_univ i), hxi]
          congr 1; dsimp [R]; rw [div_mul_cancel₀ _ hW_pos.ne']; symm
          refine Finset.sum_bij (fun k _ ↦ k.1)
            (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
            (fun k₁ _ k₂ _ h ↦ Subtype.ext h)
            (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
            (fun k _ ↦ by rw [hxj k.1 k.2])
        have hdiff : y i - thetaHat y w = c * x - R := by
          rw [thetaHat_def]; change y i - (∑ j : V, y j / w j ^ 2) / W = c * x - R
          rw [hxi, hnum]; dsimp [c]; rw [hW_split]; field_simp [hW_pos.ne']; ring
        rw [abs_sub_comm, hdiff, abs_eq hδ.le] at hx
        rcases hx with h | h
        · have : x = (R + δ) / c := (eq_div_iff hc_ne).mpr (by linarith)
          simp [this]
        · have : x = (R - δ) / c := (eq_div_iff hc_ne).mpr (by linarith)
          simp [this]
      exact Set.Finite.subset (Set.toFinite _) hsub
    · exact .of_forall fun y ↦ by
        have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hth : thetaHat y w = y i := by
          rw [thetaHat_def, Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i]
          field_simp [(hw_pos i).ne']
        rw [hth, sub_self, abs_zero]
        exact hδ.ne
  filter_upwards [h1, h2] with y hy1 hy2
  exact ⟨hy1, hy2⟩

theorem measurableSet_isGenericData {V : Type*} [Fintype V] (α β δ : ℝ) :
    MeasurableSet {y : V → ℝ | IsGenericData y α β δ} := by
  let app (k : V) : Continuous (fun y : V → ℝ ↦ y k) := continuous_apply k
  have h1 : MeasurableSet {y : V → ℝ |
      ∀ i j : V, i ≠ j → y i ≠ y j ∧ |y i - y j| ≠ δ ∧ |y i - y j| ≠ 2 * δ} := by
    rw [show {y : V → ℝ | ∀ i j : V, i ≠ j → y i ≠ y j ∧ |y i - y j| ≠ δ ∧ |y i - y j| ≠ 2 * δ} =
        ⋂ i : V, ⋂ j : V, ⋂ _hij : i ≠ j, {y : V → ℝ | y i ≠ y j} ∩
          {y : V → ℝ | |y i - y j| ≠ δ} ∩ {y : V → ℝ | |y i - y j| ≠ 2 * δ} by
      ext y; simp [and_assoc]]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact ((isClosed_eq (app i) (app j)).measurableSet.compl.inter
      (isClosed_eq (continuous_abs.comp ((app i).sub (app j)))
        continuous_const).measurableSet.compl).inter
      (isClosed_eq (continuous_abs.comp ((app i).sub (app j)))
        continuous_const).measurableSet.compl
  have h2 : MeasurableSet {y : V → ℝ |
      ∀ (ω : V → AugLabel) (i : V), |thetaHat y (augToScaleVec α β ω) - y i| ≠ δ} := by
    rw [show {y : V → ℝ | ∀ (ω : V → AugLabel) (i : V),
        |thetaHat y (augToScaleVec α β ω) - y i| ≠ δ} =
        ⋂ ω : V → AugLabel, ⋂ i : V,
          {y : V → ℝ | |thetaHat y (augToScaleVec α β ω) - y i| ≠ δ} by ext y; simp]
    refine MeasurableSet.iInter fun ω ↦ MeasurableSet.iInter fun i ↦ ?_
    have hcont : Continuous fun y : V → ℝ ↦ thetaHat y (augToScaleVec α β ω) := by
      simp_rw [thetaHat_def]
      exact (continuous_finsetSum Finset.univ fun j _ ↦ (app j).div_const _).div_const _
    exact (isClosed_eq (continuous_abs.comp (hcont.sub (app i)))
      (continuous_const (y := δ))).measurableSet.compl
  exact (h1.inter h2).congr (by ext y; exact ⟨fun ⟨a, b⟩ ↦ ⟨a, b⟩, fun h ↦ ⟨h.1, h.2⟩⟩)

theorem ae_isGenericData_of_hasLaw {Ω V : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [Fintype V] {y : Ω → V → ℝ} {α β p θStar δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (hLaw : HasLaw y (Measure.pi (fun _ : V ↦ gaussianMixtureMeasure α β p θStar)) μP) :
    ∀ᵐ s ∂μP, IsGenericData (y s) α β δ :=
  (ae_map_iff hLaw.aemeasurable (measurableSet_isGenericData α β δ)).mp
    (hLaw.map_eq.symm ▸ ae_isGenericData_pi hα hβ hδ)

theorem hasLaw_projN_iidMixtureMeasure (N : ℕ) (α β p θStar : ℝ) :
    HasLaw (fun ω : ℕ → ℝ ↦ fun i : Fin N ↦ ω i.1)
      (Measure.pi fun _ : Fin N ↦ gaussianMixtureMeasure α β p θStar)
      (iidMixtureMeasure α β p θStar) := by
  set μ := gaussianMixtureMeasure α β p θStar
  have := isProbabilityMeasure_gaussianMixtureMeasure α β p θStar
  refine ⟨(measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
    (MeasurableSet.univ_pi hs)]
  let eN : {k : ℕ // k ∈ Finset.range N} ≃ Fin N :=
    ⟨fun k ↦ ⟨k.1, Finset.mem_range.mp k.2⟩, fun i ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hpre : (fun ω : ℕ → ℝ ↦ fun i : Fin N ↦ ω i.1) ⁻¹' Set.univ.pi s =
      (Finset.range N).restrict ⁻¹'
        Set.univ.pi (fun k : {k : ℕ // k ∈ Finset.range N} ↦ s (eN k)) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    dsimp [eN, Finset.restrict]
    exact ⟨fun h k ↦ h ⟨k.1, Finset.mem_range.mp k.2⟩, fun h i ↦ h ⟨i.1, Finset.mem_range.mpr i.2⟩⟩
  rw [hpre, ← Measure.map_apply (Finset.measurable_restrict _)
      (MeasurableSet.univ_pi fun _ ↦ hs _), iidMixtureMeasure_def,
    Measure.infinitePi_map_restrict, Measure.pi_pi]
  exact Fintype.prod_equiv eN _ (fun i ↦ μ (s i)) fun _ ↦ rfl

/-! ### Measurability of IA iterates and canonical limit selectors -/

theorem measurable_iaState {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ) (α β δ : ℝ)
    (t : ℕ) :
    (∀ i : V, Measurable fun y : V → ℝ ↦ muSeq P γ y α β δ t i) ∧
    (∀ i : V, Measurable fun y : V → ℝ ↦ nuSeq P γ y α β δ t i) ∧
    (∀ i : V, Measurable fun y : V → ℝ ↦ omegaHatSeq P γ y α β δ t i) := by
  induction t with
  | zero =>
    simp_rw [muSeq_zero, nuSeq_zero, omegaHatSeq_zero]
    exact ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩
  | succ t ih =>
    obtain ⟨ihμ, ihν, ihω⟩ := ih
    have hμ' (i : V) : Measurable fun y : V → ℝ ↦ muSeq P γ y α β δ (t + 1) i := by
      simp_rw [muSeq_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      exact ((Finset.measurable_sum _ fun j _ ↦ (ihμ j).const_mul _).const_mul _).add
        (((measurable_pi_apply i).div ((ihω i).pow_const 2)).const_mul _)
    have hν' (i : V) : Measurable fun y : V → ℝ ↦ nuSeq P γ y α β δ (t + 1) i := by
      simp_rw [nuSeq_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      exact ((Finset.measurable_sum _ fun j _ ↦ (ihν j).const_mul _).const_mul _).add
        ((measurable_const.div ((ihω i).pow_const 2)).const_mul _)
    have hω' (i : V) : Measurable fun y : V → ℝ ↦ omegaHatSeq P γ y α β δ (t + 1) i := by
      simp_rw [omegaHatSeq_succ, thetaHatSeq_def]
      exact Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp
        ((measurable_pi_apply i).sub ((hμ' i).div (hν' i)))) measurable_const)
        measurable_const measurable_const
    exact ⟨hμ', hν', hω'⟩

theorem measurable_thetaHatSeq {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ) (α β δ : ℝ)
    (t : ℕ) (i : V) : Measurable fun y : V → ℝ ↦ thetaHatSeq P γ y α β δ t i := by
  simp_rw [thetaHatSeq_def]
  exact ((measurable_iaState P γ α β δ t).1 i).div ((measurable_iaState P γ α β δ t).2.1 i)

theorem measurable_omegaHatSeq {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ) (α β δ : ℝ)
    (t : ℕ) (i : V) : Measurable fun y : V → ℝ ↦ omegaHatSeq P γ y α β δ t i :=
  (measurable_iaState P γ α β δ t).2.2 i

/-- Canonical measurable selector `θ̂^{IA}` extracted via `EReal.liminf`. -/
noncomputable def iaLimitTheta {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ) (y : V → ℝ)
    (α β δ : ℝ) : ℝ :=
  if hV : 0 < Fintype.card V then
    let _ : Nonempty V := Fintype.card_pos_iff.mp hV
    let i₀ := Classical.arbitrary V
    (Filter.liminf (fun t : ℕ ↦ (thetaHatSeq P γ y α β δ t i₀ : EReal)) atTop).toReal
  else 0

/-- Canonical measurable classification limit `ω̂^{IA} = ω̂(θ̂^{IA})`. -/
noncomputable def iaLimitOmega {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ) (y : V → ℝ)
    (α β δ : ℝ) : V → ℝ :=
  omegaHat y α β δ (iaLimitTheta P γ y α β δ)

theorem iaLimitOmega_def {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ) (y : V → ℝ)
    (α β δ : ℝ) : iaLimitOmega P γ y α β δ = omegaHat y α β δ (iaLimitTheta P γ y α β δ) := by rfl

theorem measurable_iaLimitTheta {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (α β δ : ℝ) : Measurable fun y : V → ℝ ↦ iaLimitTheta P γ y α β δ := by
  unfold iaLimitTheta
  split_ifs with hV
  · let _ : Nonempty V := Fintype.card_pos_iff.mp hV
    exact (Measurable.liminf fun t ↦
      (measurable_thetaHatSeq P γ α β δ t (Classical.arbitrary V)).coe_real_ereal).ereal_toReal
  · exact measurable_const

theorem measurable_iaLimitOmega {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (α β δ : ℝ) : Measurable fun y : V → ℝ ↦ iaLimitOmega P γ y α β δ :=
  measurable_pi_iff.mpr fun i ↦ by
    simp_rw [iaLimitOmega_def, omegaHat_apply]
    exact Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp
      ((measurable_pi_apply i).sub (measurable_iaLimitTheta P γ α β δ))) measurable_const)
      measurable_const measurable_const

theorem iaLimitTheta_eq_of_tendsto {V : Type*} [Fintype V] [Nonempty V] {P : Matrix V V ℝ}
    {γ : ℕ → ℝ} {y : V → ℝ} {α β δ θIA : ℝ}
    (htend : ∀ i : V, Tendsto (fun t : ℕ ↦ thetaHatSeq P γ y α β δ t i) atTop (𝓝 θIA)) :
    iaLimitTheta P γ y α β δ = θIA := by
  unfold iaLimitTheta
  split_ifs with hV
  · have hlim :=
      ((continuous_coe_real_ereal.tendsto θIA).comp (htend (Classical.arbitrary V))).liminf_eq
    dsimp only [Function.comp_def] at hlim
    dsimp only
    rw [hlim, EReal.toReal_coe]
  · exact absurd Fintype.card_pos hV

/-- **Theorem `teo:convergenza`**: almost-sure convergence of `ω̂^{(t)}` and `θ̂^{(t)}` to
`(ω̂^{IA}, θ̂^{IA})`, with `O(γ^{(t)})` convergence rate, fixed-point equations, and local-maximum
inclusion. -/
theorem teo_convergenza_ae {Ω V : Type*} [MeasurableSpace Ω] {μP : Measure Ω} [Fintype V]
    [Nonempty V] [DecidableEq V] {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V)
    (hPsym : P.IsSymm) (hPrim : P.IsPrimitive)
    (hPeigs : ∀ j : V, 0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {α β p : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hp0 : 0 < p) (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ)
    {y : Ω → V → ℝ}
    (hLaw : HasLaw y (Measure.pi (fun _ : V ↦ gaussianMixtureMeasure α β p θStar)) μP) :
    let δ := thresholdDelta α β p
    (∀ᵐ s ∂μP, ∃ t₀ : ℕ, ∀ t ≥ t₀,
      omegaHatSeq P γ (y s) α β δ t = iaLimitOmega P γ (y s) α β δ) ∧
    (∀ᵐ s ∂μP, ∀ i : V, Tendsto (fun t : ℕ ↦ thetaHatSeq P γ (y s) α β δ t i) atTop
      (𝓝 (iaLimitTheta P γ (y s) α β δ))) ∧
    (∀ᵐ s ∂μP, ∀ i : V, (fun t : ℕ ↦ thetaHatSeq P γ (y s) α β δ t i -
      iaLimitTheta P γ (y s) α β δ) =O[atTop] γ) ∧
    (∀ᵐ s ∂μP, iaLimitTheta P γ (y s) α β δ = thetaHat (y s) (iaLimitOmega P γ (y s) α β δ) ∧
      iaLimitOmega P γ (y s) α β δ = omegaHat (y s) α β δ (iaLimitTheta P γ (y s) α β δ) ∧
      iaLimitTheta P γ (y s) α β δ ∈ mlLocalMaxSet (y s) α β p) := by
  intro δ
  have hδ : 0 < δ := thresholdDelta_pos hα hαβ hp_thresh
  have hgen_ae := ae_isGenericData_of_hasLaw hα (hα.trans hαβ) hδ hLaw
  have hall : ∀ᵐ s ∂μP, (∃ t₀ : ℕ, ∀ t ≥ t₀,
        omegaHatSeq P γ (y s) α β δ t = iaLimitOmega P γ (y s) α β δ) ∧
      (∀ i : V, Tendsto (fun t : ℕ ↦ thetaHatSeq P γ (y s) α β δ t i) atTop
        (𝓝 (iaLimitTheta P γ (y s) α β δ))) ∧
      (∀ i : V, (fun t : ℕ ↦ thetaHatSeq P γ (y s) α β δ t i -
        iaLimitTheta P γ (y s) α β δ) =O[atTop] γ) ∧
      (iaLimitTheta P γ (y s) α β δ = thetaHat (y s) (iaLimitOmega P γ (y s) α β δ) ∧
        iaLimitOmega P γ (y s) α β δ = omegaHat (y s) α β δ (iaLimitTheta P γ (y s) α β δ) ∧
        iaLimitTheta P γ (y s) α β δ ∈ mlLocalMaxSet (y s) α β p) := by
    filter_upwards [hgen_ae] with s hgen
    obtain ⟨ωIA, θIA, hω_stab, htend, hO, hθ_eq, hω_eq, _⟩ :=
      converges_ia_of_isGenericData hPs hPsym hPrim hPeigs hγ hα hαβ hδ hgen
    have hθ_lim : iaLimitTheta P γ (y s) α β δ = θIA := iaLimitTheta_eq_of_tendsto htend
    have hω_lim : iaLimitOmega P γ (y s) α β δ = ωIA := by
      rw [iaLimitOmega_def, hθ_lim, ← hω_eq]
    rw [hθ_lim, hω_lim]
    exact ⟨hω_stab, htend, hO, hθ_eq, hω_eq,
      mem_mlLocalMaxSet_of_fixed_of_isGenericData hα hαβ hp0 hp1 hgen hθ_eq hω_eq⟩
  exact ⟨hall.mono fun _ h ↦ h.1, hall.mono fun _ h ↦ h.2.1, hall.mono fun _ h ↦ h.2.2.1,
    hall.mono fun _ h ↦ h.2.2.2⟩

/-! ### 5. Corollary `concentration3`, Proposition `concentration4` (IA halves), and Witness -/

/-- **Corollary `concentration3` (IA half)**: `θ̂_N^{IA} → θ⋆` almost surely and in `L^2`. -/
theorem tendsto_iaLimitTheta_ae_and_L2 {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    {P : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ}
    (hPs : ∀ N ≥ 1, P N ∈ Matrix.rowStochastic ℝ (Fin N))
    (hPsym : ∀ N ≥ 1, (P N).IsSymm) (hPrim : ∀ N ≥ 1, (P N).IsPrimitive)
    (hPeigs : ∀ N (hN : 1 ≤ N) (j : Fin N),
      0 ≤ (Matrix.isHermitian_iff_isSymm.mpr (hPsym N hN)).eigenvalues j)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {α β p : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hp0 : 0 < p) (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ)
    {obs : Ω → ℕ → ℝ} (hLaw : HasLaw obs (iidMixtureMeasure α β p θStar) μP) :
    let δ := thresholdDelta α β p
    let θIA : ℕ → Ω → ℝ := fun N s ↦ iaLimitTheta (P N) γ (fun i : Fin N ↦ obs s i.1) α β δ
    (∀ᵐ s ∂μP, Tendsto (fun N ↦ θIA N s) atTop (𝓝 θStar)) ∧
    (∀ N ≥ 1, Integrable (fun s ↦ (θIA N s - θStar) ^ 2) μP) ∧
    Tendsto (fun N ↦ ∫ s, (θIA N s - θStar) ^ 2 ∂μP) atTop (𝓝 0) := by
  intro δ θIA
  refine tendsto_selector_ae_and_L2 hα hαβ hp0 hp1 hp_thresh θStar hLaw (fun N _ ↦ ?_)
    fun N hN ↦ ?_
  · have hm : Measurable fun ω : ℕ → ℝ ↦ iaLimitTheta (P N) γ (fun i : Fin N ↦ ω i.1) α β δ :=
      (measurable_iaLimitTheta (P N) γ α β δ).comp
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
    exact (hm.comp_aemeasurable hLaw.aemeasurable).aestronglyMeasurable
  · have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    have hproj : HasLaw (fun s (i : Fin N) ↦ obs s i.1)
        (Measure.pi fun _ : Fin N ↦ gaussianMixtureMeasure α β p θStar) μP :=
      (hasLaw_projN_iidMixtureMeasure N α β p θStar).comp hLaw
    exact (teo_convergenza_ae (hPs N hN) (hPsym N hN) (hPrim N hN) (hPeigs N hN) hγ hα hαβ hp0
      hp1 hp_thresh θStar hproj).2.2.2.mono fun _ h ↦ h.2.2

/-- **Proposition `concentration4` (IA half)**:
`(1 / N) E[d_H(ω̂_N^{IA}, ω⋆)] → q(p, α, β)`. -/
theorem tendsto_expected_hammingDist_iaLimitOmega {P : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ}
    (hPs : ∀ N ≥ 1, P N ∈ Matrix.rowStochastic ℝ (Fin N))
    (hPsym : ∀ N ≥ 1, (P N).IsSymm) (hPrim : ∀ N ≥ 1, (P N).IsPrimitive)
    (hPeigs : ∀ N (hN : 1 ≤ N) (j : Fin N),
      0 ≤ (Matrix.isHermitian_iff_isSymm.mpr (hPsym N hN)).eigenvalues j)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {α β p : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hp0 : 0 < p) (hp1 : p < 1) (hp_thresh : 1 < (1 - p) / p * (β / α)) (θStar : ℝ) :
    let δ := thresholdDelta α β p
    let ωIA : ∀ N, (ℕ → ℝ × ℝ) → Fin N → ℝ :=
      fun N s ↦ iaLimitOmega (P N) γ (fun i : Fin N ↦ obsAt s i.1) α β δ
    (∀ N ≥ 1, Integrable (fun s ↦ (hammingDist (ωIA N s) (fun i : Fin N ↦ trueScaleAt s i.1) :
      ℝ)) (jointSensorProductMeasure α β p θStar)) ∧
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∫ s,
      (hammingDist (ωIA N s) (fun i : Fin N ↦ trueScaleAt s i.1) : ℝ)
        ∂jointSensorProductMeasure α β p θStar) atTop (𝓝 (classificationErrorLimit p α β)) := by
  intro δ ωIA
  let θIA : ℕ → (ℕ → ℝ × ℝ) → ℝ :=
    fun N s ↦ iaLimitTheta (P N) γ (fun i : Fin N ↦ obsAt s i.1) α β δ
  have hLaw := hasLaw_obsAt_jointSensorProductMeasure (α := α) (β := β) (θStar := θStar) hp0.le
    hp1.le
  have htend : ∀ᵐ s ∂jointSensorProductMeasure α β p θStar,
      Tendsto (fun N ↦ θIA N s) atTop (𝓝 θStar) :=
    (tendsto_iaLimitTheta_ae_and_L2 hPs hPsym hPrim hPeigs hγ hα hαβ hp0 hp1 hp_thresh θStar
      hLaw).1
  refine tendsto_expected_hammingDist_of_tendsto_ae hα hαβ hp0 hp1 hp_thresh θStar (θEst := θIA)
    (ωEst := ωIA) (fun N _ ↦ ?_) htend (fun N _ ↦ .of_forall fun s ↦
      iaLimitOmega_def (P N) γ (fun i : Fin N ↦ obsAt s i.1) α β δ)
  rw [show θIA N = (fun y : Fin N → ℝ ↦ iaLimitTheta (P N) γ y α β δ) ∘
      fun s (i : Fin N) ↦ (s i.1).2 from
    funext fun s ↦ by dsimp only [θIA]; simp_rw [obsAt_apply]; rfl]
  exact ((measurable_iaLimitTheta (P N) γ α β δ).comp (Measurable.of_eval fun i ↦
    measurable_snd.comp (measurable_pi_apply i.1))).aemeasurable

/-- Concrete joint non-vacuity witness for IA (`α = 1`, `β = 2`, `p = 1/3`, `θ⋆ = 0`,
`γ^{(t)} = (t + 2)^{-1/2}`, and lazy uniform complete-graph stochastic matrices
`P_N = (3/4) I + (1/4) (1/N) 11^T`) simultaneously satisfying `teo_convergenza_ae`,
`tendsto_iaLimitTheta_ae_and_L2`, and `tendsto_expected_hammingDist_iaLimitOmega`. -/
theorem joint_ia_nonvacuity_example :
    ∃ (P : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ) (γ : ℕ → ℝ) (α β p θStar : ℝ),
      0 < α ∧ α < β ∧ 0 < p ∧ p < 1 ∧ 1 < (1 - p) / p * (β / α) ∧
      IsAdmissibleStepSize γ ∧
      (∀ N ≥ 1, P N ∈ Matrix.rowStochastic ℝ (Fin N)) ∧
      (∀ N ≥ 1, (P N).IsSymm) ∧ (∀ N ≥ 1, (P N).IsPrimitive) ∧
      (∀ N, 1 ≤ N → ∀ (hPsym : (P N).IsSymm) (j : Fin N),
        0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j) ∧
      (∀ᵐ s ∂iidMixtureMeasure α β p θStar, Tendsto (fun N ↦
        iaLimitTheta (P N) γ (fun i : Fin N ↦ s i.1) α β (thresholdDelta α β p)) atTop
          (𝓝 θStar)) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∫ s,
        (hammingDist (iaLimitOmega (P N) γ (fun i : Fin N ↦ obsAt s i.1) α β
          (thresholdDelta α β p)) (fun i : Fin N ↦ trueScaleAt s i.1) : ℝ)
          ∂jointSensorProductMeasure α β p θStar)
        atTop (𝓝 (classificationErrorLimit p α β)) := by
  let K (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ ↦ (N : ℝ)⁻¹
  let P (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
    (1 - (1 / 4 : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ) + (1 / 4 : ℝ) • K N
  let γ : ℕ → ℝ := fun t ↦ ((t + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
  have hK_st (N : ℕ) (hN : 1 ≤ N) : K N ∈ Matrix.rowStochastic ℝ (Fin N) := by
    refine Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨fun i j ↦ by dsimp [K]; positivity, fun i ↦ ?_⟩
    simp only [K, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega : N ≠ 0))
  have hK_sym (N : ℕ) : (K N).IsSymm := by ext i j; rfl
  have hK_prim (N : ℕ) (hN : 1 ≤ N) : (K N).IsPrimitive := by
    refine ⟨fun i j ↦ by dsimp [K]; positivity, 1, Nat.one_pos, fun i j ↦ ?_⟩
    rw [pow_one]; dsimp [K]; positivity
  have hlazy (N : ℕ) (hN : 1 ≤ N) :=
    lazyMatrix_isPrimitive_pos_eigs (hK_st N hN) (hK_sym N) (hK_prim N hN)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hPs : ∀ N ≥ 1, P N ∈ Matrix.rowStochastic ℝ (Fin N) := fun N hN ↦ (hlazy N hN).1
  have hPsym : ∀ N ≥ 1, (P N).IsSymm := fun N hN ↦ (hlazy N hN).2.choose
  have hPrim : ∀ N ≥ 1, (P N).IsPrimitive := fun N hN ↦ (hlazy N hN).2.choose_spec.1
  have hPeigs : ∀ N (hN : 1 ≤ N) (j : Fin N),
      0 ≤ (Matrix.isHermitian_iff_isSymm.mpr (hPsym N hN)).eigenvalues j :=
    fun N hN j ↦ ((hlazy N hN).2.choose_spec.2 j).le
  have hγ : IsAdmissibleStepSize γ := isAdmissibleStepSize_rpow_neg (by norm_num) (by norm_num)
  have hp_th : 1 < (1 - 1 / 3 : ℝ) / (1 / 3) * (2 / 1) := by norm_num
  have hc3 := tendsto_iaLimitTheta_ae_and_L2 hPs hPsym hPrim hPeigs hγ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp_th 0 (HasLaw.id (μ := iidMixtureMeasure 1 2 (1 / 3) 0))
  have hc4 := tendsto_expected_hammingDist_iaLimitOmega hPs hPsym hPrim hPeigs hγ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hp_th 0
  refine ⟨P, γ, 1, 2, 1 / 3, 0, by norm_num, by norm_num, by norm_num, by norm_num, hp_th, hγ,
    hPs, hPsym, hPrim, fun N hN hsym' j ↦ ?_, hc3.1, hc4.2⟩
  exact hPeigs N hN j

end Papers.arxiv_1206_3793
