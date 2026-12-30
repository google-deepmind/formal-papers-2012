/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.PattersonSullivanConformal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact Poincaré Ball Model $\overline{\mathbb{H}^3}$ and Continuous Extensions

Provides the compact closed 3-ball compactification $\overline{\mathbb{H}^3} = \mathrm{H3Ball}$
of hyperbolic 3-space $\mathbb{H}^3$ with boundary $\partial \mathbb{H}^3 = S^2 \cong
\mathrm{OnePoint}\ \mathbb{C}$:
- `H3Ball`: the compact closed Euclidean unit ball `{(u, v) : ℂ × ℝ // normSq u + v^2 ≤ 1}`,
- `h3ToBall` & `sphereToBall`: the Cayley embedding $\mathbb{H}^3 \hookrightarrow \mathrm{H3Ball}$
  and stereographic embedding $\mathrm{OnePoint}\ \mathbb{C} \xrightarrow{\sim} \partial
  \mathrm{H3Ball}$,
- `h3BallExtend`: explicit continuous linear, positive, unit- and norm-preserving extension
  $C(\mathrm{OnePoint}\ \mathbb{C}, \mathbb{R}) \to C(\mathrm{H3Ball}, \mathbb{R})$,
- `h3BallPoissonRatio`: continuous rational extension of
  $q \mapsto \cosh d_{\mathbb{H}^3}(q, j) / \cosh d_{\mathbb{H}^3}(q, p)$ to all of
  $\mathrm{H3Ball}$, agreeing with `h3NormPoissonSphere p` on $\partial \mathrm{H3Ball}$, and
- `h3BallAct`: continuous rational extension of the $\mathrm{SL}_2(\mathbb{C})$-action to
  $\mathrm{H3Ball}$, agreeing with `h3Act g` on $\mathbb{H}^3$ and `mobiusSphereAct g` on
  $\partial \mathbb{H}^3$.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Filter Topology Matrix

/-! ### 1. The Compact Closed 3-Ball $\overline{\mathbb{H}^3}$ -/

/-- The closed Euclidean unit 3-ball $\overline{B^3} \subset \mathbb{C} \times \mathbb{R}$,
modeling $\overline{\mathbb{H}^3} = \mathbb{H}^3 \cup \partial \mathbb{H}^3$. -/
abbrev H3Ball : Type :=
  {w : ℂ × ℝ // Complex.normSq w.1 + w.2 ^ 2 ≤ 1}

/-- The squared Euclidean norm $|u|^2 + v^2$ on `H3Ball`. -/
@[expose] def h3BallNormSq (w : H3Ball) : ℝ :=
  Complex.normSq w.val.1 + w.val.2 ^ 2

theorem h3BallNormSq_nonneg (w : H3Ball) : 0 ≤ h3BallNormSq w :=
  add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)

theorem h3BallNormSq_le_one (w : H3Ball) : h3BallNormSq w ≤ 1 := w.property

theorem continuous_h3BallNormSq : Continuous h3BallNormSq :=
  (Complex.continuous_normSq.comp (continuous_fst.comp continuous_subtypeVal)).add
    ((continuous_snd.comp continuous_subtypeVal).pow 2)

instance : CompactSpace H3Ball := by
  have hcl : IsClosed {w : ℂ × ℝ | Complex.normSq w.1 + w.2 ^ 2 ≤ 1} :=
    isClosed_le ((Complex.continuous_normSq.comp continuous_fst).add (continuous_snd.pow 2))
      continuous_const
  have hsub : {w : ℂ × ℝ | Complex.normSq w.1 + w.2 ^ 2 ≤ 1} ⊆
      Metric.closedBall (0 : ℂ × ℝ) 1 := by
    intro w hw
    change Complex.normSq w.1 + w.2 ^ 2 ≤ 1 at hw
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    have h1 : ‖w.1‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm]
      linarith [sq_nonneg w.2]
    have h2 : |w.2| ^ 2 ≤ 1 := by
      rw [sq_abs]
      linarith [Complex.normSq_nonneg w.1]
    rw [Real.norm_eq_abs]
    exact ⟨by nlinarith [norm_nonneg w.1], by nlinarith [abs_nonneg w.2]⟩
  exact isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : ℂ × ℝ) 1).of_isClosed_subset hcl hsub)

/-! ### 2. Cayley Embedding $\mathbb{H}^3 \hookrightarrow \mathrm{H3Ball}$ and Boundary $S^2$ -/

private lemma normSq_two_mul (z : ℂ) : Complex.normSq ((2 : ℂ) * z) = 4 * Complex.normSq z := by
  rw [map_mul]
  have h2 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  rw [h2]

private lemma re_two_mul (z : ℂ) : ((2 : ℂ) * z).re = 2 * z.re := by
  simp [Complex.mul_re]

private lemma cayley_normSq_identity (z : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    let D : ℝ := Complex.normSq z + (r + 1) ^ 2
    0 < D ∧
    Complex.normSq ((2 : ℂ) * z / (D : ℂ)) +
      ((Complex.normSq z + r ^ 2 - 1) / D) ^ 2 = 1 - 4 * r / D := by
  intro D
  have hD_pos : 0 < D := by
    dsimp only [D]; nlinarith [Complex.normSq_nonneg z]
  refine ⟨hD_pos, ?_⟩
  rw [map_div₀, normSq_two_mul, Complex.normSq_ofReal]
  have hD_ne : D ≠ 0 := hD_pos.ne'
  dsimp only [D] at hD_ne ⊢
  field_simp [hD_ne]
  ring

/-- Cayley embedding $\Phi : \mathbb{H}^3 \hookrightarrow \mathrm{H3Ball}$ sending `h3Basepoint`
to `(0, 0)`. -/
noncomputable def h3ToBall (p : H3Point) : H3Ball :=
  let D : ℝ := Complex.normSq p.z + (p.r + 1) ^ 2
  ⟨((2 : ℂ) * p.z / (D : ℂ), (Complex.normSq p.z + p.r ^ 2 - 1) / D), by
    obtain ⟨hD_pos, hid⟩ := cayley_normSq_identity p.z p.r p.hr.le
    rw [hid]
    have : 0 < 4 * p.r / D := div_pos (by linarith [p.hr]) hD_pos
    linarith⟩

theorem one_sub_h3BallNormSq_h3ToBall (p : H3Point) :
    1 - h3BallNormSq (h3ToBall p) = 2 / (Real.cosh (h3Dist p h3Basepoint) + 1) := by
  rw [h3CoshDist_eq_cosh_h3Dist]
  dsimp only [h3BallNormSq, h3ToBall, h3CoshDist, h3Basepoint]
  obtain ⟨hD_pos, hid⟩ := cayley_normSq_identity p.z p.r p.hr.le
  rw [hid]
  simp only [sub_zero, mul_one]
  have hr_ne : p.r ≠ 0 := p.hr.ne'
  have hD_ne : Complex.normSq p.z + (p.r + 1) ^ 2 ≠ 0 := hD_pos.ne'
  have hden_eq : 1 + (Complex.normSq p.z + (p.r - 1) ^ 2) / (2 * p.r) + 1 =
      (Complex.normSq p.z + (p.r + 1) ^ 2) / (2 * p.r) := by
    field_simp [hr_ne]; ring
  rw [hden_eq]
  field_simp [hr_ne, hD_ne]
  ring

theorem one_sub_h3BallNormSq_h3ToBall_le (p : H3Point) :
    1 - h3BallNormSq (h3ToBall p) ≤ 4 * Real.exp (-h3Dist p h3Basepoint) := by
  rw [one_sub_h3BallNormSq_h3ToBall]
  set d := h3Dist p h3Basepoint
  have hcosh_ge : Real.exp d / 2 ≤ Real.cosh d + 1 := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-d)]
  have hexp_pos : 0 < Real.exp d := Real.exp_pos d
  calc 2 / (Real.cosh d + 1)
      ≤ 2 / (Real.exp d / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hcosh_ge
    _ = 4 * Real.exp (-d) := by rw [Real.exp_neg]; field_simp [hexp_pos.ne']; ring

/-- Stereographic embedding $\partial \mathbb{H}^3 = \mathrm{OnePoint}\ \mathbb{C}
\hookrightarrow \mathrm{H3Ball}$ onto the unit sphere $S^2$. -/
noncomputable def sphereToBall : OnePoint ℂ → H3Ball
  | OnePoint.infty => ⟨(0, 1), by simp⟩
  | OnePoint.some ξ =>
      ⟨((2 : ℂ) * ξ / ((Complex.normSq ξ + 1 : ℝ) : ℂ),
        (Complex.normSq ξ - 1) / (Complex.normSq ξ + 1)), by
        have h := (cayley_normSq_identity ξ 0 le_rfl).2
        simp only [zero_add, sq, mul_zero, add_zero, zero_div, sub_zero] at h
        simpa [sq] using h.le⟩

theorem h3BallNormSq_sphereToBall (x : OnePoint ℂ) :
    h3BallNormSq (sphereToBall x) = 1 := by
  cases x with
  | infty => simp [h3BallNormSq, sphereToBall]
  | coe ξ =>
    dsimp only [h3BallNormSq, sphereToBall]
    have h := (cayley_normSq_identity ξ 0 le_rfl).2
    simp only [zero_add, sq, mul_zero, add_zero, zero_div, sub_zero] at h
    simpa [sq] using h

theorem exists_sphereToBall_of_normSq_eq_one (w : H3Ball) (hw : h3BallNormSq w = 1) :
    ∃ x : OnePoint ℂ, sphereToBall x = w := by
  by_cases hv : w.val.2 = 1
  · refine ⟨OnePoint.infty, Subtype.ext (Prod.ext ?_ hv.symm)⟩
    have hns : Complex.normSq w.val.1 = 0 := by
      dsimp only [h3BallNormSq] at hw; rw [hv] at hw; linarith
    exact (Complex.normSq_eq_zero.mp hns).symm
  · have hv_lt : w.val.2 < 1 := by
      have : w.val.2 ^ 2 ≤ 1 := by
        dsimp only [h3BallNormSq] at hw; linarith [Complex.normSq_nonneg w.val.1]
      have hle : w.val.2 ≤ 1 := by nlinarith
      exact lt_of_le_of_ne hle hv
    have h1v_pos : 0 < 1 - w.val.2 := sub_pos.mpr hv_lt
    let ξ : ℂ := w.val.1 / ((1 - w.val.2 : ℝ) : ℂ)
    refine ⟨OnePoint.some ξ, Subtype.ext (Prod.ext ?_ ?_)⟩
    · have hns_ξ : Complex.normSq ξ + 1 = 2 / (1 - w.val.2) := by
        dsimp only [ξ]
        rw [map_div₀, Complex.normSq_ofReal]
        have hns_u : Complex.normSq w.val.1 = 1 - w.val.2 ^ 2 := by
          dsimp only [h3BallNormSq] at hw; linarith
        rw [hns_u]
        field_simp [h1v_pos.ne']
        ring
      dsimp only [sphereToBall]
      rw [hns_ξ]
      dsimp only [ξ]
      have h1v_ne : (1 : ℂ) - (w.val.2 : ℂ) ≠ 0 := by
        have : ((1 - w.val.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1v_pos.ne'
        simpa using this
      push_cast
      field_simp [h1v_ne]
    · have hns_ξ : Complex.normSq ξ + 1 = 2 / (1 - w.val.2) := by
        dsimp only [ξ]
        rw [map_div₀, Complex.normSq_ofReal]
        have hns_u : Complex.normSq w.val.1 = 1 - w.val.2 ^ 2 := by
          dsimp only [h3BallNormSq] at hw; linarith
        rw [hns_u]
        field_simp [h1v_pos.ne']
        ring
      dsimp only [sphereToBall]
      have hsub : Complex.normSq ξ - 1 = 2 / (1 - w.val.2) - 2 := by linarith
      rw [hns_ξ, hsub]
      field_simp [h1v_pos.ne']
      ring

/-! ### 3. Explicit Continuous Linear Extension $C(\partial \mathbb{H}^3, \mathbb{R}) \to
C(\mathrm{H3Ball}, \mathbb{R})$ -/

private noncomputable def ballDirToSphere (w : H3Ball) : OnePoint ℂ :=
  let ρ := Real.sqrt (h3BallNormSq w)
  if w.val.2 = ρ then OnePoint.infty
  else OnePoint.some (w.val.1 / ((ρ - w.val.2 : ℝ) : ℂ))

private lemma ballDirToSphere_sphereToBall (x : OnePoint ℂ) :
    ballDirToSphere (sphereToBall x) = x := by
  cases x with
  | infty =>
    simp [ballDirToSphere, sphereToBall, h3BallNormSq]
  | coe ξ =>
    dsimp only [ballDirToSphere]
    rw [h3BallNormSq_sphereToBall, Real.sqrt_one]
    have hden_pos : 0 < Complex.normSq ξ + 1 := by linarith [Complex.normSq_nonneg ξ]
    have hv_lt : (sphereToBall (OnePoint.some ξ)).val.2 < 1 := by
      dsimp only [sphereToBall]
      rw [div_lt_one hden_pos]; linarith
    have hne : (sphereToBall (OnePoint.some ξ)).val.2 ≠ 1 := hv_lt.ne
    simp only [hne, ↓reduceIte]
    congr 1
    dsimp only [sphereToBall]
    have h1v : 1 - (Complex.normSq ξ - 1) / (Complex.normSq ξ + 1) =
        2 / (Complex.normSq ξ + 1) := by field_simp [hden_pos.ne']; ring
    rw [h1v]
    have hden_ne : ((Complex.normSq ξ : ℝ) : ℂ) + 1 ≠ 0 := by
      have : ((Complex.normSq ξ + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
      simpa using this
    push_cast
    field_simp [hden_ne]

private lemma ballDirToSphere_continuousAt {w : H3Ball} (hw : h3BallNormSq w ≠ 0) :
    ContinuousAt ballDirToSphere w := by
  have hρ_pos : 0 < Real.sqrt (h3BallNormSq w) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (h3BallNormSq_nonneg w) hw.symm)
  have hρ_cont : Continuous (fun z : H3Ball ↦ Real.sqrt (h3BallNormSq z)) :=
    continuous_h3BallNormSq.sqrt
  have hv_cont : Continuous (fun z : H3Ball ↦ z.val.2) :=
    continuous_snd.comp continuous_subtypeVal
  have hu_cont : Continuous (fun z : H3Ball ↦ z.val.1) :=
    continuous_fst.comp continuous_subtypeVal
  by_cases htop : w.val.2 = Real.sqrt (h3BallNormSq w)
  · -- At the north pole ray `w.1.2 = ρ > 0`, `ballDirToSphere z → ∞`
    rw [ContinuousAt, show ballDirToSphere w = OnePoint.infty by simp [ballDirToSphere, htop]]
    rw [OnePoint.nhds_infty_eq, Filter.tendsto_iff_forall_eventually_mem]
    intro s hs
    rw [Filter.mem_sup] at hs
    have hinf : OnePoint.infty ∈ s := hs.2
    have hcoc : OnePoint.some ⁻¹' s ∈ cocompact ℂ := by
      rw [← coclosedCompact_eq_cocompact]; exact hs.1
    rcases Filter.mem_cocompact.mp hcoc with ⟨K, hK_comp, hK_sub⟩
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
    let M : ℝ := max R 0 + 1
    have hM_pos : 0 < M := by positivity
    -- Neighborhood where `ρ(z) > ρ(w)/2` and `ρ(z) - v(z) < (ρ(w)/2) / (M^2 + 1)`
    have hopen1 : ∀ᶠ z in 𝓝 w, Real.sqrt (h3BallNormSq w) / 2 < Real.sqrt (h3BallNormSq z) :=
      (hρ_cont.continuousAt.tendsto).eventually (Ioi_mem_nhds (half_lt_self hρ_pos))
    have hopen2 : ∀ᶠ z in 𝓝 w,
        Real.sqrt (h3BallNormSq z) - z.val.2 <
          (Real.sqrt (h3BallNormSq w) / 2) / (M ^ 2 + 1) := by
      have hsub_cont : ContinuousAt (fun z : H3Ball ↦ Real.sqrt (h3BallNormSq z) - z.val.2) w :=
        hρ_cont.continuousAt.sub hv_cont.continuousAt
      have hval0 : Real.sqrt (h3BallNormSq w) - w.val.2 = 0 := by linarith
      have hpos : 0 < (Real.sqrt (h3BallNormSq w) / 2) / (M ^ 2 + 1) := by positivity
      exact hsub_cont.tendsto.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hopen1, hopen2] with z hz1 hz2
    dsimp only [ballDirToSphere]
    split_ifs with hzv
    · exact hinf
    · refine hK_sub (fun hmem ↦ ?_)
      have hle_R : ‖z.val.1 / ((Real.sqrt (h3BallNormSq z) - z.val.2 : ℝ) : ℂ)‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have hle_M : ‖z.val.1 / ((Real.sqrt (h3BallNormSq z) - z.val.2 : ℝ) : ℂ)‖ < M := by
        have : R ≤ max R 0 := le_max_left R 0
        linarith
      have hρz_sq : Real.sqrt (h3BallNormSq z) ^ 2 = Complex.normSq z.val.1 + z.val.2 ^ 2 :=
        Real.sq_sqrt (h3BallNormSq_nonneg z)
      have hv_le_ρ : z.val.2 ≤ Real.sqrt (h3BallNormSq z) := by
        have hsq : z.val.2 ^ 2 ≤ Real.sqrt (h3BallNormSq z) ^ 2 := by
          rw [hρz_sq]; linarith [Complex.normSq_nonneg z.val.1]
        nlinarith [Real.sqrt_nonneg (h3BallNormSq z)]
      have hdiff_pos : 0 < Real.sqrt (h3BallNormSq z) - z.val.2 :=
        sub_pos.mpr (lt_of_le_of_ne hv_le_ρ hzv)
      have hnorm_sq : ‖z.val.1 / ((Real.sqrt (h3BallNormSq z) - z.val.2 : ℝ) : ℂ)‖ ^ 2 =
          (Real.sqrt (h3BallNormSq z) + z.val.2) / (Real.sqrt (h3BallNormSq z) - z.val.2) := by
        rw [Complex.sq_norm, map_div₀, Complex.normSq_ofReal]
        have hu_sq : Complex.normSq z.val.1 =
            Real.sqrt (h3BallNormSq z) ^ 2 - z.val.2 ^ 2 := by linarith
        rw [hu_sq]
        field_simp [hdiff_pos.ne']
        ring
      have hlt_M2 : (Real.sqrt (h3BallNormSq z) + z.val.2) /
          (Real.sqrt (h3BallNormSq z) - z.val.2) < M ^ 2 := by
        rw [← hnorm_sq]
        exact pow_lt_pow_left₀ hle_M (norm_nonneg _) (by norm_num)
      have hsum_gt : Real.sqrt (h3BallNormSq w) / 2 < Real.sqrt (h3BallNormSq z) + z.val.2 := by
        have h1 : (Real.sqrt (h3BallNormSq w) / 2) / (M ^ 2 + 1) <
            Real.sqrt (h3BallNormSq w) / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          have : 0 < M ^ 2 := sq_pos_of_pos hM_pos
          nlinarith
        linarith
      have hquot_gt : M ^ 2 + 1 < (Real.sqrt (h3BallNormSq z) + z.val.2) /
          (Real.sqrt (h3BallNormSq z) - z.val.2) := by
        rw [lt_div_iff₀ hdiff_pos]
        have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < M ^ 2 + 1)).mp hz2
        linarith
      linarith
  · -- Away from the north pole ray: `ρ(w) - w.1.2 > 0`, quotient is continuous
    have hv_le_ρ : w.val.2 ≤ Real.sqrt (h3BallNormSq w) := by
      have hsq : w.val.2 ^ 2 ≤ Real.sqrt (h3BallNormSq w) ^ 2 := by
        rw [Real.sq_sqrt (h3BallNormSq_nonneg w)]
        dsimp only [h3BallNormSq]; linarith [Complex.normSq_nonneg w.val.1]
      nlinarith [Real.sqrt_nonneg (h3BallNormSq w)]
    have hdiff_pos : 0 < Real.sqrt (h3BallNormSq w) - w.val.2 :=
      sub_pos.mpr (lt_of_le_of_ne hv_le_ρ htop)
    have hopen : ∀ᶠ z in 𝓝 w, 0 < Real.sqrt (h3BallNormSq z) - z.val.2 :=
      (hρ_cont.continuousAt.sub hv_cont.continuousAt).tendsto.eventually (Ioi_mem_nhds hdiff_pos)
    have hcont_q : ContinuousAt
        (fun z : H3Ball ↦ z.val.1 / ((Real.sqrt (h3BallNormSq z) - z.val.2 : ℝ) : ℂ)) w :=
      hu_cont.continuousAt.div
        (Complex.continuous_ofReal.continuousAt.comp
          (hρ_cont.continuousAt.sub hv_cont.continuousAt))
        (Complex.ofReal_ne_zero.mpr hdiff_pos.ne')
    refine (OnePoint.continuous_coe.continuousAt.comp hcont_q).congr ?_
    filter_upwards [hopen] with z hz
    simp [ballDirToSphere, (sub_pos.mp hz).ne]

/-- Explicit continuous linear extension $E : C(\mathrm{OnePoint}\ \mathbb{C}, \mathbb{R})
\to C(\mathrm{H3Ball}, \mathbb{R})$ via radial interpolation from the origin to $S^2$. -/
noncomputable def h3BallExtend (f : C(OnePoint ℂ, ℝ)) : C(H3Ball, ℝ) where
  toFun w :=
    let ρ := Real.sqrt (h3BallNormSq w)
    if h3BallNormSq w = 0 then f OnePoint.infty
    else ρ * f (ballDirToSphere w) + (1 - ρ) * f OnePoint.infty
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro w
    have hρ_cont : Continuous (fun z : H3Ball ↦ Real.sqrt (h3BallNormSq z)) :=
      continuous_h3BallNormSq.sqrt
    by_cases hw : h3BallNormSq w = 0
    · -- At the origin `w = 0`, `|E(f)(z) - f(∞)| ≤ 2 * ‖f‖ * ρ(z) → 0`
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hρ_zero : Real.sqrt (h3BallNormSq w) = 0 := by rw [hw, Real.sqrt_zero]
      have hopen : ∀ᶠ z in 𝓝 w, Real.sqrt (h3BallNormSq z) < ε / (2 * ‖f‖ + 1) := by
        refine hρ_cont.continuousAt.tendsto.eventually (Iio_mem_nhds ?_)
        rw [hρ_zero]; positivity
      filter_upwards [hopen] with z hz
      simp only [hw, ↓reduceIte, Real.dist_eq]
      split_ifs
      · simpa using hε
      · have hdiff : Real.sqrt (h3BallNormSq z) * f (ballDirToSphere z) +
            (1 - Real.sqrt (h3BallNormSq z)) * f OnePoint.infty - f OnePoint.infty =
            Real.sqrt (h3BallNormSq z) * (f (ballDirToSphere z) - f OnePoint.infty) := by ring
        rw [hdiff, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hf_bd : |f (ballDirToSphere z) - f OnePoint.infty| ≤ 2 * ‖f‖ := by
          have h1 : |f (ballDirToSphere z)| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f _
          have h2 : |f OnePoint.infty| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f _
          linarith [abs_sub (f (ballDirToSphere z)) (f OnePoint.infty)]
        calc Real.sqrt (h3BallNormSq z) * |f (ballDirToSphere z) - f OnePoint.infty|
            ≤ Real.sqrt (h3BallNormSq z) * (2 * ‖f‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
          _ < (ε / (2 * ‖f‖ + 1)) * (2 * ‖f‖ + 1) :=
              mul_lt_mul_of_pos_right hz (by positivity)
          _ = ε := div_mul_cancel₀ ε (by positivity)
    · -- Away from the origin, `h3BallNormSq z > 0` on a neighborhood of `w`
      have hpos : 0 < h3BallNormSq w := lt_of_le_of_ne (h3BallNormSq_nonneg w) (Ne.symm hw)
      have hopen : ∀ᶠ z in 𝓝 w, h3BallNormSq z ≠ 0 := by
        filter_upwards [continuous_h3BallNormSq.continuousAt.tendsto.eventually
          (Ioi_mem_nhds hpos)] with z hz using hz.ne'
      have hcont : ContinuousAt
          (fun z : H3Ball ↦ Real.sqrt (h3BallNormSq z) * f (ballDirToSphere z) +
            (1 - Real.sqrt (h3BallNormSq z)) * f OnePoint.infty) w :=
        (hρ_cont.continuousAt.mul (f.continuous.continuousAt.comp
          (ballDirToSphere_continuousAt hw))).add
          ((continuousAt_const.sub hρ_cont.continuousAt).mul continuousAt_const)
      refine hcont.congr ?_
      filter_upwards [hopen] with z hz
      simp [hz]

theorem h3BallExtend_sphereToBall (f : C(OnePoint ℂ, ℝ)) (x : OnePoint ℂ) :
    h3BallExtend f (sphereToBall x) = f x := by
  dsimp only [h3BallExtend, ContinuousMap.coe_mk]
  rw [h3BallNormSq_sphereToBall]
  simp only [one_ne_zero, ↓reduceIte, Real.sqrt_one, ballDirToSphere_sphereToBall]
  ring

theorem h3BallExtend_add (f g : C(OnePoint ℂ, ℝ)) :
    h3BallExtend (f + g) = h3BallExtend f + h3BallExtend g := by
  ext w
  simp only [h3BallExtend, add_apply, ContinuousMap.coe_mk]
  split_ifs <;> ring

theorem h3BallExtend_smul (c : ℝ) (f : C(OnePoint ℂ, ℝ)) :
    h3BallExtend (c • f) = c • h3BallExtend f := by
  ext w
  simp only [h3BallExtend, smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
  split_ifs <;> ring

theorem h3BallExtend_one : h3BallExtend (1 : C(OnePoint ℂ, ℝ)) = 1 := by
  ext w
  change (if h3BallNormSq w = 0 then (1 : ℝ)
    else Real.sqrt (h3BallNormSq w) * 1 + (1 - Real.sqrt (h3BallNormSq w)) * 1) = 1
  split_ifs <;> ring

theorem h3BallExtend_nonneg (f : C(OnePoint ℂ, ℝ)) (hf : ∀ x, 0 ≤ f x) (w : H3Ball) :
    0 ≤ h3BallExtend f w := by
  dsimp only [h3BallExtend, ContinuousMap.coe_mk]
  split_ifs
  · exact hf _
  · have hρ_nn : 0 ≤ Real.sqrt (h3BallNormSq w) := Real.sqrt_nonneg _
    have hρ_le1 : Real.sqrt (h3BallNormSq w) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (h3BallNormSq_le_one w)
    exact add_nonneg (mul_nonneg hρ_nn (hf _)) (mul_nonneg (by linarith) (hf _))

theorem h3BallExtend_norm_le (f : C(OnePoint ℂ, ℝ)) : ‖h3BallExtend f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]
  intro w
  dsimp only [h3BallExtend, ContinuousMap.coe_mk]
  split_ifs
  · exact ContinuousMap.norm_coe_le_norm f _
  · have hρ_nn : 0 ≤ Real.sqrt (h3BallNormSq w) := Real.sqrt_nonneg _
    have hρ_le1 : Real.sqrt (h3BallNormSq w) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (h3BallNormSq_le_one w)
    have h1 : |f (ballDirToSphere w)| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f _
    have h2 : |f OnePoint.infty| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f _
    rw [Real.norm_eq_abs]
    calc |Real.sqrt (h3BallNormSq w) * f (ballDirToSphere w) +
            (1 - Real.sqrt (h3BallNormSq w)) * f OnePoint.infty|
        ≤ |Real.sqrt (h3BallNormSq w) * f (ballDirToSphere w)| +
            |(1 - Real.sqrt (h3BallNormSq w)) * f OnePoint.infty| := abs_add_le _ _
      _ = Real.sqrt (h3BallNormSq w) * |f (ballDirToSphere w)| +
            (1 - Real.sqrt (h3BallNormSq w)) * |f OnePoint.infty| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hρ_nn,
              abs_of_nonneg (show 0 ≤ 1 - Real.sqrt (h3BallNormSq w) by linarith)]
      _ ≤ Real.sqrt (h3BallNormSq w) * ‖f‖ + (1 - Real.sqrt (h3BallNormSq w)) * ‖f‖ := by gcongr
      _ = ‖f‖ := by ring

/-! ### 4. Continuous Rational Extension of $\cosh d(q, j) / \cosh d(q, p)$ to `H3Ball` -/

private def h3BallPoissonDen (p : H3Point) (w : H3Ball) : ℝ :=
  2 * (1 + h3BallNormSq w) - 4 * (w.val.1 * starRingEnd ℂ p.z).re +
    (Complex.normSq p.z + p.r ^ 2 - 1) * (Complex.normSq w.val.1 + (1 - w.val.2) ^ 2)

private lemma h3BallPoissonDen_pos (p : H3Point) (w : H3Ball) : 0 < h3BallPoissonDen p w := by
  by_cases hv : w.val.2 = 1
  · have hu : w.val.1 = 0 := by
      have hns : Complex.normSq w.val.1 = 0 := by
        have := w.property; rw [hv] at this; linarith [Complex.normSq_nonneg w.val.1]
      exact Complex.normSq_eq_zero.mp hns
    dsimp only [h3BallPoissonDen, h3BallNormSq]
    rw [hu, hv]; norm_num
  · have hN_pos : 0 < Complex.normSq w.val.1 + (1 - w.val.2) ^ 2 := by
      have : w.val.2 ≠ 1 := hv
      have hsq : 0 < (1 - w.val.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm this))
      linarith [Complex.normSq_nonneg w.val.1]
    set N := Complex.normSq w.val.1 + (1 - w.val.2) ^ 2
    let z : ℂ := (2 : ℂ) * w.val.1 / (N : ℂ)
    let r : ℝ := (1 - h3BallNormSq w) / N
    have hident : h3BallPoissonDen p w = N * (Complex.normSq (z - p.z) + r ^ 2 + p.r ^ 2) := by
      have h1 : Complex.normSq (z - p.z) =
          Complex.normSq z - 2 * (z * starRingEnd ℂ p.z).re + Complex.normSq p.z := by
        rw [Complex.normSq_sub]; ring
      have h2 : Complex.normSq z + r ^ 2 = (Complex.normSq w.val.1 + (1 + w.val.2) ^ 2) / N := by
        dsimp only [z, r, h3BallNormSq]
        rw [map_div₀, normSq_two_mul, Complex.normSq_ofReal]
        dsimp only [N] at hN_pos ⊢
        field_simp [hN_pos.ne']
        ring
      have h3 : (z * starRingEnd ℂ p.z).re = 2 * (w.val.1 * starRingEnd ℂ p.z).re / N := by
        dsimp only [z]
        rw [div_mul_eq_mul_div, mul_assoc, Complex.div_ofReal_re, re_two_mul]
      rw [h1, show Complex.normSq z - 2 * (z * starRingEnd ℂ p.z).re + Complex.normSq p.z +
          r ^ 2 + p.r ^ 2 = (Complex.normSq z + r ^ 2) - 2 * (z * starRingEnd ℂ p.z).re +
          Complex.normSq p.z + p.r ^ 2 by ring, h2, h3]
      dsimp only [h3BallPoissonDen, h3BallNormSq, N] at hN_pos ⊢
      field_simp [hN_pos.ne']
      ring
    rw [hident]
    have hpos2 : 0 < Complex.normSq (z - p.z) + r ^ 2 + p.r ^ 2 := by
      linarith [Complex.normSq_nonneg (z - p.z), sq_nonneg r, sq_pos_of_pos p.hr]
    exact mul_pos hN_pos hpos2

/-- Continuous rational extension of $q \mapsto \cosh d_{\mathbb{H}^3}(q, j) /
\cosh d_{\mathbb{H}^3}(q, p)$ to all of `H3Ball`. -/
noncomputable def h3BallPoissonRatio (p : H3Point) : C(H3Ball, ℝ) where
  toFun w := 2 * p.r * (1 + h3BallNormSq w) / h3BallPoissonDen p w
  continuous_toFun := by
    refine Continuous.div (continuous_const.mul (continuous_const.add continuous_h3BallNormSq))
      ?_ fun w ↦ (h3BallPoissonDen_pos p w).ne'
    unfold h3BallPoissonDen
    have hre : Continuous (fun w : H3Ball ↦ (w.val.1 * starRingEnd ℂ p.z).re) :=
      Complex.continuous_re.comp ((continuous_fst.comp continuous_subtypeVal).mul continuous_const)
    have hN : Continuous (fun w : H3Ball ↦ Complex.normSq w.val.1 + (1 - w.val.2) ^ 2) :=
      (Complex.continuous_normSq.comp (continuous_fst.comp continuous_subtypeVal)).add
        ((continuous_const.sub (continuous_snd.comp continuous_subtypeVal)).pow 2)
    exact ((continuous_const.mul (continuous_const.add continuous_h3BallNormSq)).sub
      (continuous_const.mul hre)).add (continuous_const.mul hN)

theorem h3BallPoissonRatio_pos (p : H3Point) (w : H3Ball) : 0 < h3BallPoissonRatio p w :=
  div_pos (mul_pos (by linarith [p.hr]) (by linarith [h3BallNormSq_nonneg w]))
    (h3BallPoissonDen_pos p w)

/-- Continuous $\delta$-th power of `h3BallPoissonRatio p` on `H3Ball`. -/
@[expose] noncomputable def h3BallPoissonRatioRpow (p : H3Point) (s : ℝ) : C(H3Ball, ℝ) where
  toFun w := (h3BallPoissonRatio p w) ^ s
  continuous_toFun :=
    (h3BallPoissonRatio p).continuous.rpow continuous_const fun w ↦
      Or.inl (h3BallPoissonRatio_pos p w).ne'

theorem h3BallPoissonRatio_h3ToBall (p q : H3Point) :
    h3BallPoissonRatio p (h3ToBall q) =
      Real.cosh (h3Dist q h3Basepoint) / Real.cosh (h3Dist q p) := by
  rw [h3CoshDist_eq_cosh_h3Dist, h3CoshDist_eq_cosh_h3Dist]
  change 2 * p.r * (1 + h3BallNormSq (h3ToBall q)) / h3BallPoissonDen p (h3ToBall q) =
    h3CoshDist q h3Basepoint / h3CoshDist q p
  dsimp only [h3BallPoissonDen, h3BallNormSq, h3ToBall, h3CoshDist, h3Basepoint]
  set D := Complex.normSq q.z + (q.r + 1) ^ 2
  obtain ⟨hD_pos, hid⟩ := cayley_normSq_identity q.z q.r q.hr.le
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hre_q : ((2 : ℂ) * q.z / (D : ℂ) * starRingEnd ℂ p.z).re =
      2 * (q.z * starRingEnd ℂ p.z).re / D := by
    rw [div_mul_eq_mul_div, mul_assoc, Complex.div_ofReal_re, re_two_mul]
  have hns_sub : Complex.normSq (q.z - p.z) =
      Complex.normSq q.z - 2 * (q.z * starRingEnd ℂ p.z).re + Complex.normSq p.z := by
    rw [Complex.normSq_sub]; ring
  have hN_eq : Complex.normSq ((2 : ℂ) * q.z / (D : ℂ)) +
      (1 - (Complex.normSq q.z + q.r ^ 2 - 1) / D) ^ 2 = 4 / D := by
    rw [map_div₀, normSq_two_mul, Complex.normSq_ofReal]
    dsimp only [D] at hD_ne ⊢
    field_simp [hD_ne]; ring
  have hden_ball_eq : 2 * (1 + (1 - 4 * q.r / D)) -
        4 * (2 * (q.z * starRingEnd ℂ p.z).re / D) +
        (Complex.normSq p.z + p.r ^ 2 - 1) * (4 / D) =
      4 * (Complex.normSq (q.z - p.z) + q.r ^ 2 + p.r ^ 2) / D := by
    rw [hns_sub]; dsimp only [D] at hD_ne ⊢; field_simp [hD_ne]; ring
  have hqr_ne : q.r ≠ 0 := q.hr.ne'
  have hpr_ne : p.r ≠ 0 := p.hr.ne'
  have hcosh_p : 1 + (Complex.normSq (q.z - p.z) + (q.r - p.r) ^ 2) / (2 * q.r * p.r) =
      (Complex.normSq (q.z - p.z) + q.r ^ 2 + p.r ^ 2) / (2 * q.r * p.r) := by
    field_simp [hqr_ne, hpr_ne]; ring
  have hcosh_j : 1 + (Complex.normSq q.z + (q.r - 1) ^ 2) / (2 * q.r) =
      (Complex.normSq q.z + q.r ^ 2 + 1) / (2 * q.r) := by
    field_simp [hqr_ne]; ring
  have hqp_pos : 0 < Complex.normSq (q.z - p.z) + q.r ^ 2 + p.r ^ 2 := by
    linarith [Complex.normSq_nonneg (q.z - p.z), sq_pos_of_pos q.hr, sq_pos_of_pos p.hr]
  rw [hre_q, hN_eq, hid]
  simp only [sub_zero, mul_one]
  rw [hden_ball_eq, hcosh_p, hcosh_j]
  dsimp only [D] at hD_ne ⊢
  field_simp [hD_ne, hqr_ne, hpr_ne, hqp_pos.ne']
  ring

theorem h3BallPoissonRatio_sphereToBall (p : H3Point) (x : OnePoint ℂ) :
    h3BallPoissonRatio p (sphereToBall x) = h3NormPoissonSphere p x := by
  cases x with
  | infty =>
    change 2 * p.r * (1 + h3BallNormSq (sphereToBall OnePoint.infty)) /
      h3BallPoissonDen p (sphereToBall OnePoint.infty) = p.r
    dsimp only [h3BallPoissonDen, h3BallNormSq, sphereToBall]
    simp only [map_zero, zero_mul, Complex.zero_re, sub_self, one_pow, zero_add,
      sub_zero, mul_zero]
    ring
  | coe ξ =>
    change 2 * p.r * (1 + h3BallNormSq (sphereToBall (OnePoint.some ξ))) /
      h3BallPoissonDen p (sphereToBall (OnePoint.some ξ)) = h3NormPoissonKernel p ξ
    dsimp only [h3BallPoissonDen, h3BallNormSq, sphereToBall, h3NormPoissonKernel,
      h3PoissonKernel, h3Basepoint]
    set D := Complex.normSq ξ + 1
    have hD_pos : 0 < D := by dsimp only [D]; linarith [Complex.normSq_nonneg ξ]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hnormSq_eq : Complex.normSq ((2 : ℂ) * ξ / (D : ℂ)) +
        ((Complex.normSq ξ - 1) / D) ^ 2 = 1 := by
      have h := (cayley_normSq_identity ξ 0 le_rfl).2
      simp only [zero_add, sq, mul_zero, add_zero, zero_div, sub_zero] at h
      simpa [D, sq] using h
    have hN_eq : Complex.normSq ((2 : ℂ) * ξ / (D : ℂ)) +
        (1 - (Complex.normSq ξ - 1) / D) ^ 2 = 4 / D := by
      rw [map_div₀, normSq_two_mul, Complex.normSq_ofReal]
      dsimp only [D] at hD_ne ⊢
      field_simp [hD_ne]; ring
    have hre_ξ : ((2 : ℂ) * ξ / (D : ℂ) * starRingEnd ℂ p.z).re =
        2 * (ξ * starRingEnd ℂ p.z).re / D := by
      rw [div_mul_eq_mul_div, mul_assoc, Complex.div_ofReal_re, re_two_mul]
    have hns_sub : ‖p.z - ξ‖ ^ 2 =
        Complex.normSq ξ - 2 * (ξ * starRingEnd ℂ p.z).re + Complex.normSq p.z := by
      rw [Complex.sq_norm, Complex.normSq_sub]
      have : (p.z * starRingEnd ℂ ξ).re = (ξ * starRingEnd ℂ p.z).re := by
        have := Complex.conj_re (p.z * starRingEnd ℂ ξ)
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at this
        rw [← this, mul_comm]
      linarith
    have hden_ball_pos : 0 < h3BallPoissonDen p (sphereToBall (OnePoint.some ξ)) :=
      h3BallPoissonDen_pos p _
    dsimp only [h3BallPoissonDen, h3BallNormSq, sphereToBall] at hden_ball_pos
    rw [hnormSq_eq, hN_eq, hre_ξ] at hden_ball_pos ⊢
    rw [hns_sub]
    simp only [zero_sub, norm_neg, Complex.sq_norm, one_pow]
    have hden_p : 0 < Complex.normSq ξ - 2 * (ξ * starRingEnd ℂ p.z).re +
        Complex.normSq p.z + p.r ^ 2 := by
      rw [← hns_sub]; linarith [sq_nonneg ‖p.z - ξ‖, sq_pos_of_pos p.hr]
    have hden_p_eq : 2 * (1 + 1) - 4 * (2 * (ξ * starRingEnd ℂ p.z).re / D) +
        (Complex.normSq p.z + p.r ^ 2 - 1) * (4 / D) =
        4 * (Complex.normSq ξ - 2 * (ξ * starRingEnd ℂ p.z).re +
          Complex.normSq p.z + p.r ^ 2) / D := by
      dsimp only [D] at hD_ne ⊢; field_simp [hD_ne]; ring
    rw [hden_p_eq]
    dsimp only [D] at hD_ne ⊢
    field_simp [hD_ne, hden_p.ne']
    ring

/-! ### 5. Continuous Rational Extension of the $\mathrm{SL}_2(\mathbb{C})$-Action to `H3Ball` -/

private def h3BallActA (g : SpecialLinearGroup (Fin 2) ℂ) (w : H3Ball) : ℝ :=
  let N := Complex.normSq w.val.1 + (1 - w.val.2) ^ 2
  let Np := Complex.normSq w.val.1 + (1 + w.val.2) ^ 2
  Complex.normSq (g.val 0 0) * Np + 4 * (g.val 0 0 * starRingEnd ℂ (g.val 0 1) * w.val.1).re +
    Complex.normSq (g.val 0 1) * N

private def h3BallActC (g : SpecialLinearGroup (Fin 2) ℂ) (w : H3Ball) : ℝ :=
  let N := Complex.normSq w.val.1 + (1 - w.val.2) ^ 2
  let Np := Complex.normSq w.val.1 + (1 + w.val.2) ^ 2
  Complex.normSq (g.val 1 0) * Np + 4 * (g.val 1 0 * starRingEnd ℂ (g.val 1 1) * w.val.1).re +
    Complex.normSq (g.val 1 1) * N

private def h3BallActB (g : SpecialLinearGroup (Fin 2) ℂ) (w : H3Ball) : ℂ :=
  let N : ℂ := ((Complex.normSq w.val.1 + (1 - w.val.2) ^ 2 : ℝ) : ℂ)
  let Np : ℂ := ((Complex.normSq w.val.1 + (1 + w.val.2) ^ 2 : ℝ) : ℂ)
  2 * (g.val 0 0 * starRingEnd ℂ (g.val 1 0) * Np +
    2 * (g.val 0 0 * starRingEnd ℂ (g.val 1 1) * w.val.1 +
      g.val 0 1 * starRingEnd ℂ (g.val 1 0) * starRingEnd ℂ w.val.1) +
    g.val 0 1 * starRingEnd ℂ (g.val 1 1) * N)

private def h3BallActD (g : SpecialLinearGroup (Fin 2) ℂ) (w : H3Ball) : ℝ :=
  h3BallActA g w + h3BallActC g w + 2 * (1 - h3BallNormSq w)

private lemma h3BallAct_quad_ident (a b : ℂ) (w : H3Ball) :
    let N : ℝ := Complex.normSq w.val.1 + (1 - w.val.2) ^ 2
    let Np : ℝ := Complex.normSq w.val.1 + (1 + w.val.2) ^ 2
    Complex.normSq a * Np + 4 * (a * starRingEnd ℂ b * w.val.1).re + Complex.normSq b * N =
      if w.val.2 = 1 then 4 * Complex.normSq a
      else N * (Complex.normSq (a * ((2 : ℂ) * w.val.1 / (N : ℂ)) + b) +
        Complex.normSq a * ((1 - h3BallNormSq w) / N) ^ 2) := by
  intro N Np
  split_ifs with hv
  · have hu : w.val.1 = 0 := by
      have hns : Complex.normSq w.val.1 = 0 := by
        have := w.property; rw [hv] at this; linarith [Complex.normSq_nonneg w.val.1]
      exact Complex.normSq_eq_zero.mp hns
    dsimp only [N, Np]
    rw [hu, hv]; simp; ring
  · have hN_pos : 0 < N := by
      dsimp only [N]
      have : 0 < (1 - w.val.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hv))
      linarith [Complex.normSq_nonneg w.val.1]
    have hN_ne : N ≠ 0 := hN_pos.ne'
    have hns_add : Complex.normSq (a * ((2 : ℂ) * w.val.1 / (N : ℂ)) + b) =
        Complex.normSq a * (4 * Complex.normSq w.val.1 / N ^ 2) +
          4 * (a * starRingEnd ℂ b * w.val.1).re / N + Complex.normSq b := by
      rw [Complex.normSq_add, map_mul, map_div₀, normSq_two_mul, Complex.normSq_ofReal]
      have hre : (a * ((2 : ℂ) * w.val.1 / (N : ℂ)) * starRingEnd ℂ b).re =
          2 * (a * starRingEnd ℂ b * w.val.1).re / N := by
        have heq : a * ((2 : ℂ) * w.val.1 / (N : ℂ)) * starRingEnd ℂ b =
            (2 : ℂ) * (a * starRingEnd ℂ b * w.val.1) / (N : ℂ) := by ring
        rw [heq, Complex.div_ofReal_re, re_two_mul]
      rw [hre]; ring
    rw [hns_add]
    dsimp only [N, Np, h3BallNormSq] at hN_ne ⊢
    field_simp [hN_ne]
    ring

private lemma h3BallActD_pos (g : SpecialLinearGroup (Fin 2) ℂ) (w : H3Ball) :
    0 < h3BallActD g w := by
  dsimp only [h3BallActD, h3BallActA, h3BallActC]
  rw [h3BallAct_quad_ident (g.val 0 0) (g.val 0 1) w,
    h3BallAct_quad_ident (g.val 1 0) (g.val 1 1) w]
  have h1r : 0 ≤ 2 * (1 - h3BallNormSq w) := by linarith [h3BallNormSq_le_one w]
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    have := g.property; rw [Matrix.det_fin_two] at this; exact this
  split_ifs with hv
  · have hpos : 0 < Complex.normSq (g.val 0 0) + Complex.normSq (g.val 1 0) := by
      by_cases ha : g.val 0 0 = 0
      · have hc : g.val 1 0 ≠ 0 := by
          intro hc0; rw [ha, hc0] at hdet; norm_num at hdet
        linarith [Complex.normSq_nonneg (g.val 0 0), Complex.normSq_pos.mpr hc]
      · linarith [Complex.normSq_pos.mpr ha, Complex.normSq_nonneg (g.val 1 0)]
    linarith
  · set N := Complex.normSq w.val.1 + (1 - w.val.2) ^ 2
    have hN_pos : 0 < N := by
      have : 0 < (1 - w.val.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hv))
      linarith [Complex.normSq_nonneg w.val.1]
    set z : ℂ := (2 : ℂ) * w.val.1 / (N : ℂ)
    have hnot_both : g.val 0 0 * z + g.val 0 1 ≠ 0 ∨ g.val 1 0 * z + g.val 1 1 ≠ 0 := by
      by_contra h
      push Not at h
      have h1 : g.val 1 1 * (g.val 0 0 * z + g.val 0 1) -
          g.val 0 1 * (g.val 1 0 * z + g.val 1 1) = 0 := by
        rw [h.1, h.2]; ring
      have h2 : g.val 0 0 * (g.val 1 0 * z + g.val 1 1) -
          g.val 1 0 * (g.val 0 0 * z + g.val 0 1) = 0 := by
        rw [h.1, h.2]; ring
      have h3 : (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) * z = 0 := by linear_combination h1
      have h4 : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 0 := by linear_combination h2
      rw [hdet] at h4; norm_num at h4
    have hsum_pos : 0 < Complex.normSq (g.val 0 0 * z + g.val 0 1) +
        Complex.normSq (g.val 1 0 * z + g.val 1 1) := by
      rcases hnot_both with h1 | h2
      · linarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg (g.val 1 0 * z + g.val 1 1)]
      · linarith [Complex.normSq_nonneg (g.val 0 0 * z + g.val 0 1), Complex.normSq_pos.mpr h2]
    have hnonneg1 : 0 ≤ Complex.normSq (g.val 0 0) * ((1 - h3BallNormSq w) / N) ^ 2 :=
      mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
    have hnonneg2 : 0 ≤ Complex.normSq (g.val 1 0) * ((1 - h3BallNormSq w) / N) ^ 2 :=
      mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
    have hprod : 0 < N * (Complex.normSq (g.val 0 0 * z + g.val 0 1) +
        Complex.normSq (g.val 0 0) * ((1 - h3BallNormSq w) / N) ^ 2) +
        N * (Complex.normSq (g.val 1 0 * z + g.val 1 1) +
        Complex.normSq (g.val 1 0) * ((1 - h3BallNormSq w) / N) ^ 2) := by
      nlinarith
    linarith

private lemma complex_lagrange_ball (a b c d u : ℂ) (v : ℝ) (hdet : a * d - b * c = 1) :
    let N : ℝ := Complex.normSq u + (1 - v) ^ 2
    let Np : ℝ := Complex.normSq u + (1 + v) ^ 2
    let A : ℝ := Complex.normSq a * Np + 4 * (a * starRingEnd ℂ b * u).re + Complex.normSq b * N
    let C : ℝ := Complex.normSq c * Np + 4 * (c * starRingEnd ℂ d * u).re + Complex.normSq d * N
    let B : ℂ := 2 * (a * starRingEnd ℂ c * (Np : ℂ) +
      2 * (a * starRingEnd ℂ d * u + b * starRingEnd ℂ c * starRingEnd ℂ u) +
      b * starRingEnd ℂ d * (N : ℂ))
    4 * A * C - Complex.normSq B = 4 * (1 - (Complex.normSq u + v ^ 2)) ^ 2 := by
  intro N Np A C B
  apply Complex.ofReal_injective
  have hdet' : starRingEnd ℂ a * starRingEnd ℂ d - starRingEnd ℂ b * starRingEnd ℂ c = 1 := by
    have := congr_arg (starRingEnd ℂ) hdet
    simpa only [map_sub, map_mul, map_one] using this
  have hre : ∀ z : ℂ, (2 : ℂ) * (z.re : ℂ) = z + starRingEnd ℂ z := fun z ↦ by
    rw [Complex.add_conj]; push_cast; ring
  have hA : (A : ℂ) = a * starRingEnd ℂ a * (Np : ℂ) +
      2 * (a * starRingEnd ℂ b * u + starRingEnd ℂ a * b * starRingEnd ℂ u) +
      b * starRingEnd ℂ b * (N : ℂ) := by
    dsimp only [A]
    push_cast
    rw [← Complex.mul_conj a, ← Complex.mul_conj b]
    have h1 := hre (a * starRingEnd ℂ b * u)
    have h2 : starRingEnd ℂ (a * starRingEnd ℂ b * u) = starRingEnd ℂ a * b * starRingEnd ℂ u := by
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [h2] at h1
    linear_combination 2 * h1
  have hC : (C : ℂ) = c * starRingEnd ℂ c * (Np : ℂ) +
      2 * (c * starRingEnd ℂ d * u + starRingEnd ℂ c * d * starRingEnd ℂ u) +
      d * starRingEnd ℂ d * (N : ℂ) := by
    dsimp only [C]
    push_cast
    rw [← Complex.mul_conj c, ← Complex.mul_conj d]
    have h1 := hre (c * starRingEnd ℂ d * u)
    have h2 : starRingEnd ℂ (c * starRingEnd ℂ d * u) = starRingEnd ℂ c * d * starRingEnd ℂ u := by
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [h2] at h1
    linear_combination 2 * h1
  have hBconj : starRingEnd ℂ B = 2 * (starRingEnd ℂ a * c * (Np : ℂ) +
      2 * (starRingEnd ℂ a * d * starRingEnd ℂ u + starRingEnd ℂ b * c * u) +
      starRingEnd ℂ b * d * (N : ℂ)) := by
    dsimp only [B]
    simp only [map_mul, map_add, map_ofNat, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hN : (N : ℂ) = u * starRingEnd ℂ u + (1 - (v : ℂ)) ^ 2 := by
    dsimp only [N]; push_cast; rw [← Complex.mul_conj u]
  have hNp : (Np : ℂ) = u * starRingEnd ℂ u + (1 + (v : ℂ)) ^ 2 := by
    dsimp only [Np]; push_cast; rw [← Complex.mul_conj u]
  push_cast
  rw [← Complex.mul_conj B, ← Complex.mul_conj u, hA, hC, hBconj]
  dsimp only [B]
  rw [hN, hNp]
  have hprod : (a * d - b * c) * (starRingEnd ℂ a * starRingEnd ℂ d -
      starRingEnd ℂ b * starRingEnd ℂ c) = 1 := by rw [hdet, hdet', mul_one]
  linear_combination 4 * (1 - (u * starRingEnd ℂ u + (v : ℂ) ^ 2)) ^ 2 * hprod

private lemma h3BallAct_normSq_le_one (g : SpecialLinearGroup (Fin 2) ℂ) (w : H3Ball) :
    Complex.normSq (h3BallActB g w / (h3BallActD g w : ℂ)) +
      ((h3BallActA g w - h3BallActC g w) / h3BallActD g w) ^ 2 ≤ 1 := by
  have hD_pos : 0 < h3BallActD g w := h3BallActD_pos g w
  rw [map_div₀, Complex.normSq_ofReal]
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    have := g.property; rw [Matrix.det_fin_two] at this; exact this
  have hlagrange : 4 * h3BallActA g w * h3BallActC g w - Complex.normSq (h3BallActB g w) =
      4 * (1 - h3BallNormSq w) ^ 2 :=
    complex_lagrange_ball (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) w.val.1 w.val.2 hdet
  have hAC_nn : 0 ≤ h3BallActA g w + h3BallActC g w := by
    dsimp only [h3BallActA, h3BallActC]
    rw [h3BallAct_quad_ident (g.val 0 0) (g.val 0 1) w,
      h3BallAct_quad_ident (g.val 1 0) (g.val 1 1) w]
    split_ifs
    · linarith [Complex.normSq_nonneg (g.val 0 0), Complex.normSq_nonneg (g.val 1 0)]
    · have hN_nn : 0 ≤ Complex.normSq w.val.1 + (1 - w.val.2) ^ 2 := by
        linarith [Complex.normSq_nonneg w.val.1, sq_nonneg (1 - w.val.2)]
      have h1 : 0 ≤ Complex.normSq (g.val 0 0 * ((2 : ℂ) * w.val.1 /
          ((Complex.normSq w.val.1 + (1 - w.val.2) ^ 2 : ℝ) : ℂ)) + g.val 0 1) +
          Complex.normSq (g.val 0 0) * ((1 - h3BallNormSq w) /
            (Complex.normSq w.val.1 + (1 - w.val.2) ^ 2)) ^ 2 :=
        add_nonneg (Complex.normSq_nonneg _) (mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))
      have h2 : 0 ≤ Complex.normSq (g.val 1 0 * ((2 : ℂ) * w.val.1 /
          ((Complex.normSq w.val.1 + (1 - w.val.2) ^ 2 : ℝ) : ℂ)) + g.val 1 1) +
          Complex.normSq (g.val 1 0) * ((1 - h3BallNormSq w) /
            (Complex.normSq w.val.1 + (1 - w.val.2) ^ 2)) ^ 2 :=
        add_nonneg (Complex.normSq_nonneg _) (mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))
      nlinarith
  have h1R : 0 ≤ 1 - h3BallNormSq w := by linarith [h3BallNormSq_le_one w]
  have hkey : Complex.normSq (h3BallActB g w) + (h3BallActA g w - h3BallActC g w) ^ 2 ≤
      h3BallActD g w ^ 2 := by
    dsimp only [h3BallActD]
    nlinarith [hlagrange, hAC_nn, h1R]
  have hD2_pos : 0 < h3BallActD g w ^ 2 := sq_pos_of_pos hD_pos
  rw [← sq, div_pow, ← add_div, div_le_one hD2_pos]
  exact hkey

/-- Continuous extension of the $\mathrm{SL}_2(\mathbb{C})$-action to the compact closed 3-ball
`H3Ball`. -/
noncomputable def h3BallAct (g : SpecialLinearGroup (Fin 2) ℂ) : C(H3Ball, H3Ball) where
  toFun w := ⟨(h3BallActB g w / (h3BallActD g w : ℂ),
    (h3BallActA g w - h3BallActC g w) / h3BallActD g w), h3BallAct_normSq_le_one g w⟩
  continuous_toFun := by
    have hu_cont : Continuous (fun w : H3Ball ↦ w.val.1) :=
      continuous_fst.comp continuous_subtypeVal
    have hv_cont : Continuous (fun w : H3Ball ↦ w.val.2) :=
      continuous_snd.comp continuous_subtypeVal
    have hN_cont : Continuous (fun w : H3Ball ↦ Complex.normSq w.val.1 + (1 - w.val.2) ^ 2) :=
      (Complex.continuous_normSq.comp hu_cont).add ((continuous_const.sub hv_cont).pow 2)
    have hNp_cont : Continuous (fun w : H3Ball ↦ Complex.normSq w.val.1 + (1 + w.val.2) ^ 2) :=
      (Complex.continuous_normSq.comp hu_cont).add ((continuous_const.add hv_cont).pow 2)
    have hA_cont : Continuous (h3BallActA g) :=
      ((continuous_const.mul hNp_cont).add
        (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul hu_cont)))).add
        (continuous_const.mul hN_cont)
    have hC_cont : Continuous (h3BallActC g) :=
      ((continuous_const.mul hNp_cont).add
        (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul hu_cont)))).add
        (continuous_const.mul hN_cont)
    have hB_cont : Continuous (h3BallActB g) := by
      unfold h3BallActB
      refine continuous_const.mul (((continuous_const.mul
        (Complex.continuous_ofReal.comp hNp_cont)).add
        (continuous_const.mul ((continuous_const.mul hu_cont).add
          (continuous_const.mul (Complex.continuous_conj.comp hu_cont))))).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hN_cont)))
    have hD_cont : Continuous (h3BallActD g) :=
      (hA_cont.add hC_cont).add
        (continuous_const.mul (continuous_const.sub continuous_h3BallNormSq))
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact hB_cont.div (Complex.continuous_ofReal.comp hD_cont) fun w ↦
        Complex.ofReal_ne_zero.mpr (h3BallActD_pos g w).ne'
    · exact (hA_cont.sub hC_cont).div hD_cont fun w ↦ (h3BallActD_pos g w).ne'

theorem h3BallAct_h3ToBall (g : SpecialLinearGroup (Fin 2) ℂ) (p : H3Point) :
    h3BallAct g (h3ToBall p) = h3ToBall (h3Act g p) := by
  apply Subtype.ext
  set D := Complex.normSq p.z + (p.r + 1) ^ 2
  obtain ⟨hD_pos, hid⟩ := cayley_normSq_identity p.z p.r p.hr.le
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hN_eq : Complex.normSq ((h3ToBall p).val.1) + (1 - (h3ToBall p).val.2) ^ 2 = 4 / D := by
    dsimp only [h3ToBall]
    rw [map_div₀, normSq_two_mul, Complex.normSq_ofReal]
    dsimp only [D] at hD_ne ⊢; field_simp [hD_ne]; ring
  have hNp_eq : Complex.normSq ((h3ToBall p).val.1) + (1 + (h3ToBall p).val.2) ^ 2 =
      4 * (Complex.normSq p.z + p.r ^ 2) / D := by
    dsimp only [h3ToBall]
    rw [map_div₀, normSq_two_mul, Complex.normSq_ofReal]
    dsimp only [D] at hD_ne ⊢; field_simp [hD_ne]; ring
  have h1R_eq : 1 - h3BallNormSq (h3ToBall p) = 4 * p.r / D := by
    dsimp only [h3BallNormSq, h3ToBall]; rw [hid]; ring
  -- Evaluate A, C, B, D at `h3ToBall p` in terms of `p.z, p.r`
  have hA_eq : h3BallActA g (h3ToBall p) =
      4 * (Complex.normSq (g.val 0 0 * p.z + g.val 0 1) +
        Complex.normSq (g.val 0 0) * p.r ^ 2) / D := by
    dsimp only [h3BallActA]
    rw [hN_eq, hNp_eq]
    dsimp only [h3ToBall]
    have hre : (g.val 0 0 * starRingEnd ℂ (g.val 0 1) * ((2 : ℂ) * p.z / (D : ℂ))).re =
        2 * (g.val 0 0 * p.z * starRingEnd ℂ (g.val 0 1)).re / D := by
      have : g.val 0 0 * starRingEnd ℂ (g.val 0 1) * ((2 : ℂ) * p.z / (D : ℂ)) =
          (2 : ℂ) * (g.val 0 0 * p.z * starRingEnd ℂ (g.val 0 1)) / (D : ℂ) := by ring
      rw [this, Complex.div_ofReal_re, re_two_mul]
    rw [hre, Complex.normSq_add, map_mul]
    field_simp [hD_ne]; ring
  have hC_eq : h3BallActC g (h3ToBall p) =
      4 * (Complex.normSq (g.val 1 0 * p.z + g.val 1 1) +
        Complex.normSq (g.val 1 0) * p.r ^ 2) / D := by
    dsimp only [h3BallActC]
    rw [hN_eq, hNp_eq]
    dsimp only [h3ToBall]
    have hre : (g.val 1 0 * starRingEnd ℂ (g.val 1 1) * ((2 : ℂ) * p.z / (D : ℂ))).re =
        2 * (g.val 1 0 * p.z * starRingEnd ℂ (g.val 1 1)).re / D := by
      have : g.val 1 0 * starRingEnd ℂ (g.val 1 1) * ((2 : ℂ) * p.z / (D : ℂ)) =
          (2 : ℂ) * (g.val 1 0 * p.z * starRingEnd ℂ (g.val 1 1)) / (D : ℂ) := by ring
      rw [this, Complex.div_ofReal_re, re_two_mul]
    rw [hre, Complex.normSq_add, map_mul]
    field_simp [hD_ne]; ring
  have hB_eq : h3BallActB g (h3ToBall p) =
      8 * ((g.val 0 0 * p.z + g.val 0 1) * starRingEnd ℂ (g.val 1 0 * p.z + g.val 1 1) +
        g.val 0 0 * starRingEnd ℂ (g.val 1 0) * ((p.r : ℂ) ^ 2)) / (D : ℂ) := by
    dsimp only [h3BallActB]
    rw [hN_eq, hNp_eq]
    dsimp only [h3ToBall]
    have hD_c : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_ne
    have hconj_z : starRingEnd ℂ ((2 : ℂ) * p.z / (D : ℂ)) =
        (2 : ℂ) * starRingEnd ℂ p.z / (D : ℂ) := by
      simp [map_ofNat]
    have hns_c : ((Complex.normSq p.z : ℝ) : ℂ) = p.z * starRingEnd ℂ p.z := by
      rw [Complex.mul_conj]
    rw [hconj_z]
    push_cast
    rw [hns_c]
    dsimp only [D] at hD_c ⊢; push_cast at hD_c ⊢; rw [hns_c] at hD_c ⊢
    field_simp [hD_c]
    simp only [map_add, map_mul]
    ring
  -- Compare with `h3ToBall (h3Act g p)` using the denominator `M = h3Denom g p`
  set M := h3Denom g p
  have hM_pos : 0 < M := h3Denom_pos g p
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hM_def : M = Complex.normSq (g.val 1 0 * p.z + g.val 1 1) +
      Complex.normSq (g.val 1 0) * p.r ^ 2 :=
    rfl
  have hact_normSq : Complex.normSq (h3Act g p).z + (h3Act g p).r ^ 2 =
      (Complex.normSq (g.val 0 0 * p.z + g.val 0 1) +
        Complex.normSq (g.val 0 0) * p.r ^ 2) / M := by
    have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
      have := g.property; rw [Matrix.det_fin_two] at this; exact this
    dsimp only [h3Act]
    rw [map_div₀, Complex.normSq_ofReal]
    have hnum : Complex.normSq ((g.val 0 0 * p.z + g.val 0 1) *
          starRingEnd ℂ (g.val 1 0 * p.z + g.val 1 1) +
          g.val 0 0 * starRingEnd ℂ (g.val 1 0) * (p.r ^ 2 : ℂ)) + p.r ^ 2 =
        (Complex.normSq (g.val 0 0 * p.z + g.val 0 1) +
          Complex.normSq (g.val 0 0) * p.r ^ 2) * M := by
      have hdet_re : (g.val 0 0).re * (g.val 1 1).re - (g.val 0 0).im * (g.val 1 1).im -
          ((g.val 0 1).re * (g.val 1 0).re - (g.val 0 1).im * (g.val 1 0).im) = 1 := by
        have := congr_arg Complex.re hdet; simpa using this
      have hdet_im : (g.val 0 0).re * (g.val 1 1).im + (g.val 0 0).im * (g.val 1 1).re -
          ((g.val 0 1).re * (g.val 1 0).im + (g.val 0 1).im * (g.val 1 0).re) = 0 := by
        have := congr_arg Complex.im hdet; simpa using this
      have h1 : ((g.val 0 0).re * (g.val 1 1).re - (g.val 0 0).im * (g.val 1 1).im -
          ((g.val 0 1).re * (g.val 1 0).re - (g.val 0 1).im * (g.val 1 0).im)) ^ 2 +
          ((g.val 0 0).re * (g.val 1 1).im + (g.val 0 0).im * (g.val 1 1).re -
          ((g.val 0 1).re * (g.val 1 0).im + (g.val 0 1).im * (g.val 1 0).re)) ^ 2 = 1 := by
        rw [hdet_re, hdet_im]; norm_num
      rw [hM_def]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        sq]
      linear_combination -p.r * p.r * h1
    change _ / (M * M) + (p.r / M) ^ 2 = _
    rw [← sq, div_pow, ← add_div, hnum]
    field_simp [hM_ne]
  have hD_act : h3BallActD g (h3ToBall p) =
      4 * M * (Complex.normSq (h3Act g p).z + ((h3Act g p).r + 1) ^ 2) / D := by
    dsimp only [h3BallActD]
    rw [hA_eq, hC_eq, h1R_eq, ← hM_def]
    have hrew : Complex.normSq (h3Act g p).z + ((h3Act g p).r + 1) ^ 2 =
        (Complex.normSq (h3Act g p).z + (h3Act g p).r ^ 2) + 2 * (h3Act g p).r + 1 := by ring
    rw [hrew, hact_normSq]
    have hr_eq : (h3Act g p).r = p.r / M := rfl
    rw [hr_eq]
    field_simp [hD_ne, hM_ne]; ring
  have hD_rhs_pos : 0 < Complex.normSq (h3Act g p).z + ((h3Act g p).r + 1) ^ 2 :=
    (cayley_normSq_identity _ _ (h3Act g p).hr.le).1
  apply Prod.ext
  · change h3BallActB g (h3ToBall p) / (h3BallActD g (h3ToBall p) : ℂ) =
      (2 : ℂ) * (h3Act g p).z / ((Complex.normSq (h3Act g p).z + ((h3Act g p).r + 1) ^ 2 : ℝ) : ℂ)
    rw [hB_eq, hD_act]
    have hD_c : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_ne
    have hM_c : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_ne
    have hDr_c : ((Complex.normSq (h3Act g p).z + ((h3Act g p).r + 1) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hD_rhs_pos.ne'
    have hz_eq : (h3Act g p).z =
        ((g.val 0 0 * p.z + g.val 0 1) * starRingEnd ℂ (g.val 1 0 * p.z + g.val 1 1) +
          g.val 0 0 * starRingEnd ℂ (g.val 1 0) * ((p.r : ℂ) ^ 2)) / (M : ℂ) := rfl
    rw [hz_eq]
    push_cast
    field_simp [hD_c, hM_c, hDr_c]
    ring
  · change (h3BallActA g (h3ToBall p) - h3BallActC g (h3ToBall p)) / h3BallActD g (h3ToBall p) =
      (Complex.normSq (h3Act g p).z + (h3Act g p).r ^ 2 - 1) /
        (Complex.normSq (h3Act g p).z + ((h3Act g p).r + 1) ^ 2)
    rw [hA_eq, hC_eq, hD_act, ← hM_def]
    have hsub : Complex.normSq (h3Act g p).z + (h3Act g p).r ^ 2 - 1 =
        (Complex.normSq (g.val 0 0 * p.z + g.val 0 1) + Complex.normSq (g.val 0 0) * p.r ^ 2 - M) /
          M := by
      rw [hact_normSq]; field_simp [hM_ne]
    rw [hsub]
    field_simp [hD_ne, hM_ne, hD_rhs_pos.ne']

theorem h3BallAct_sphereToBall (g : SpecialLinearGroup (Fin 2) ℂ) (x : OnePoint ℂ) :
    h3BallAct g (sphereToBall x) = sphereToBall (mobiusSphereAct g x) := by
  -- Both sides are continuous on `OnePoint ℂ` and agree on `OnePoint.some ξ` with `c ξ + d ≠ 0`
  -- Prove directly by cases on `x` (algebraic!)
  apply Subtype.ext
  cases x with
  | infty =>
    have hN : Complex.normSq (sphereToBall OnePoint.infty).val.1 +
        (1 - (sphereToBall OnePoint.infty).val.2) ^ 2 = 0 := by simp [sphereToBall]
    have hNp : Complex.normSq (sphereToBall OnePoint.infty).val.1 +
        (1 + (sphereToBall OnePoint.infty).val.2) ^ 2 = 4 := by norm_num [sphereToBall]
    have hA : h3BallActA g (sphereToBall OnePoint.infty) = 4 * Complex.normSq (g.val 0 0) := by
      dsimp only [h3BallActA]; rw [hN, hNp]; simp [sphereToBall]; ring
    have hC : h3BallActC g (sphereToBall OnePoint.infty) = 4 * Complex.normSq (g.val 1 0) := by
      dsimp only [h3BallActC]; rw [hN, hNp]; simp [sphereToBall]; ring
    have hB : h3BallActB g (sphereToBall OnePoint.infty) =
        8 * (g.val 0 0 * starRingEnd ℂ (g.val 1 0)) := by
      dsimp only [h3BallActB]; rw [hN, hNp]; simp [sphereToBall]; ring
    have hD : h3BallActD g (sphereToBall OnePoint.infty) =
        4 * (Complex.normSq (g.val 0 0) + Complex.normSq (g.val 1 0)) := by
      dsimp only [h3BallActD]; rw [hA, hC, h3BallNormSq_sphereToBall]; ring
    dsimp only [mobiusSphereAct]
    split_ifs with hc
    · have ha_ne : g.val 0 0 ≠ 0 := by
        intro ha0; have := g.property; rw [Matrix.det_fin_two, ha0, hc] at this; norm_num at this
      have ha_pos : 0 < Complex.normSq (g.val 0 0) := Complex.normSq_pos.mpr ha_ne
      dsimp only [h3BallAct, ContinuousMap.coe_mk]
      rw [hA, hC, hB, hD, hc]
      dsimp only [sphereToBall]
      simp only [map_zero, mul_zero, add_zero, sub_zero, zero_div]
      exact Prod.ext rfl (div_self (by positivity))
    · have hc_pos : 0 < Complex.normSq (g.val 1 0) := Complex.normSq_pos.mpr hc
      have hden_pos : 0 < Complex.normSq (g.val 0 0) + Complex.normSq (g.val 1 0) := by
        linarith [Complex.normSq_nonneg (g.val 0 0)]
      dsimp only [h3BallAct, ContinuousMap.coe_mk]
      rw [hA, hC, hB, hD]
      dsimp only [sphereToBall]
      rw [map_div₀]
      apply Prod.ext
      · have h1 : (g.val 0 0 / g.val 1 0 : ℂ) =
            g.val 0 0 * starRingEnd ℂ (g.val 1 0) / ((Complex.normSq (g.val 1 0) : ℝ) : ℂ) := by
          rw [← Complex.mul_conj]; field_simp [hc]
        rw [h1]
        have hc_c : ((Complex.normSq (g.val 1 0) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hc_pos.ne'
        have hden_c : ((Complex.normSq (g.val 0 0) + Complex.normSq (g.val 1 0) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hden_pos.ne'
        have hsum_eq : Complex.normSq (g.val 0 0) / Complex.normSq (g.val 1 0) + 1 =
            (Complex.normSq (g.val 0 0) + Complex.normSq (g.val 1 0)) /
              Complex.normSq (g.val 1 0) := by
          field_simp [hc_pos.ne']
        rw [hsum_eq]
        push_cast
        field_simp [hc_c, hden_c]
        ring
      · field_simp [hc_pos.ne', hden_pos.ne']
  | coe ξ =>
    set D := Complex.normSq ξ + 1
    have hD_pos : 0 < D := by dsimp only [D]; linarith [Complex.normSq_nonneg ξ]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hN : Complex.normSq (sphereToBall (OnePoint.some ξ)).val.1 +
        (1 - (sphereToBall (OnePoint.some ξ)).val.2) ^ 2 = 4 / D := by
      dsimp only [sphereToBall]
      rw [map_div₀, normSq_two_mul, Complex.normSq_ofReal]
      dsimp only [D] at hD_ne ⊢; field_simp [hD_ne]; ring
    have hNp : Complex.normSq (sphereToBall (OnePoint.some ξ)).val.1 +
        (1 + (sphereToBall (OnePoint.some ξ)).val.2) ^ 2 = 4 * Complex.normSq ξ / D := by
      dsimp only [sphereToBall]
      rw [map_div₀, normSq_two_mul, Complex.normSq_ofReal]
      dsimp only [D] at hD_ne ⊢; field_simp [hD_ne]; ring
    have hA : h3BallActA g (sphereToBall (OnePoint.some ξ)) =
        4 * Complex.normSq (g.val 0 0 * ξ + g.val 0 1) / D := by
      dsimp only [h3BallActA]; rw [hN, hNp]; dsimp only [sphereToBall]
      have hre : (g.val 0 0 * starRingEnd ℂ (g.val 0 1) * ((2 : ℂ) * ξ / (D : ℂ))).re =
          2 * (g.val 0 0 * ξ * starRingEnd ℂ (g.val 0 1)).re / D := by
        have : g.val 0 0 * starRingEnd ℂ (g.val 0 1) * ((2 : ℂ) * ξ / (D : ℂ)) =
            (2 : ℂ) * (g.val 0 0 * ξ * starRingEnd ℂ (g.val 0 1)) / (D : ℂ) := by ring
        rw [this, Complex.div_ofReal_re, re_two_mul]
      rw [hre, Complex.normSq_add, map_mul]; field_simp [hD_ne]; ring
    have hC : h3BallActC g (sphereToBall (OnePoint.some ξ)) =
        4 * Complex.normSq (g.val 1 0 * ξ + g.val 1 1) / D := by
      dsimp only [h3BallActC]; rw [hN, hNp]; dsimp only [sphereToBall]
      have hre : (g.val 1 0 * starRingEnd ℂ (g.val 1 1) * ((2 : ℂ) * ξ / (D : ℂ))).re =
          2 * (g.val 1 0 * ξ * starRingEnd ℂ (g.val 1 1)).re / D := by
        have : g.val 1 0 * starRingEnd ℂ (g.val 1 1) * ((2 : ℂ) * ξ / (D : ℂ)) =
            (2 : ℂ) * (g.val 1 0 * ξ * starRingEnd ℂ (g.val 1 1)) / (D : ℂ) := by ring
        rw [this, Complex.div_ofReal_re, re_two_mul]
      rw [hre, Complex.normSq_add, map_mul]; field_simp [hD_ne]; ring
    have hB : h3BallActB g (sphereToBall (OnePoint.some ξ)) =
        8 * ((g.val 0 0 * ξ + g.val 0 1) * starRingEnd ℂ (g.val 1 0 * ξ + g.val 1 1)) /
          (D : ℂ) := by
      dsimp only [h3BallActB]; rw [hN, hNp]; dsimp only [sphereToBall]
      have hD_c : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_ne
      have hconj_ξ : starRingEnd ℂ ((2 : ℂ) * ξ / (D : ℂ)) =
          (2 : ℂ) * starRingEnd ℂ ξ / (D : ℂ) := by simp [map_ofNat]
      have hns_c : ((Complex.normSq ξ : ℝ) : ℂ) = ξ * starRingEnd ℂ ξ := by rw [Complex.mul_conj]
      rw [hconj_ξ]; push_cast; rw [hns_c]
      dsimp only [D] at hD_c ⊢; push_cast at hD_c ⊢; rw [hns_c] at hD_c ⊢
      field_simp [hD_c]; simp only [map_add, map_mul]; ring
    have hD_act : h3BallActD g (sphereToBall (OnePoint.some ξ)) =
        4 * (Complex.normSq (g.val 0 0 * ξ + g.val 0 1) +
          Complex.normSq (g.val 1 0 * ξ + g.val 1 1)) / D := by
      dsimp only [h3BallActD]; rw [hA, hC, h3BallNormSq_sphereToBall]; ring
    dsimp only [mobiusSphereAct]
    split_ifs with hden0
    · have hnum_ne : g.val 0 0 * ξ + g.val 0 1 ≠ 0 := by
        intro hnum0
        have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
          have := g.property; rw [Matrix.det_fin_two] at this; exact this
        have : g.val 0 0 * (g.val 1 0 * ξ + g.val 1 1) -
            g.val 1 0 * (g.val 0 0 * ξ + g.val 0 1) = 0 := by
          rw [hden0, hnum0]; ring
        have : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 0 := by linear_combination this
        rw [hdet] at this; norm_num at this
      have hnum_pos : 0 < Complex.normSq (g.val 0 0 * ξ + g.val 0 1) :=
        Complex.normSq_pos.mpr hnum_ne
      dsimp only [h3BallAct, ContinuousMap.coe_mk]
      rw [hA, hC, hB, hD_act, hden0]
      dsimp only [sphereToBall]
      simp only [map_zero, mul_zero, zero_div, add_zero, sub_zero]
      exact Prod.ext rfl (div_self (by positivity))
    · set α : ℂ := g.val 0 0 * ξ + g.val 0 1
      set β : ℂ := g.val 1 0 * ξ + g.val 1 1
      have hden_pos : 0 < Complex.normSq β := Complex.normSq_pos.mpr hden0
      have hsum_pos : 0 < Complex.normSq α + Complex.normSq β := by
        linarith [Complex.normSq_nonneg α]
      dsimp only [h3BallAct, mobiusAct, ContinuousMap.coe_mk]
      rw [hA, hC, hB, hD_act]
      dsimp only [sphereToBall]
      rw [map_div₀]
      have hsum_eq : Complex.normSq α / Complex.normSq β + 1 =
          (Complex.normSq α + Complex.normSq β) / Complex.normSq β := by
        field_simp [hden_pos.ne']
      have hsub_eq : Complex.normSq α / Complex.normSq β - 1 =
          (Complex.normSq α - Complex.normSq β) / Complex.normSq β := by
        field_simp [hden_pos.ne']
      apply Prod.ext
      · have h1 : α / β = α * starRingEnd ℂ β / ((Complex.normSq β : ℝ) : ℂ) := by
          rw [← Complex.mul_conj]; field_simp [hden0]
        rw [h1, hsum_eq]
        have hD_c : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_ne
        have hden_c : ((Complex.normSq β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
        have hsum_c : ((Complex.normSq α + Complex.normSq β : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hsum_pos.ne'
        push_cast
        field_simp [hD_c, hden_c, hsum_c]
        ring
      · rw [hsum_eq, hsub_eq]
        field_simp [hD_ne, hden_pos.ne', hsum_pos.ne']

end Papers.arxiv_1205_4416
