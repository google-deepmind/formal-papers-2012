module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ning Xu, "Integral-type operators from Hardy
space to Bloch space on the upper half-plane", arXiv:1212.1526, https://arxiv.org/abs/1212.1526.
Original paper copyright (c) 2012 the author, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_1212_1526.Defs

/-!
# Boundedness of Integral-Type Operators for `arXiv:1212.1526`

Formalizes the boundedness characterizations of the Volterra-type integral operators $J_g$ and $I_g$
acting from the Hardy space $H^2(\Pi_+)$ (`Complex.HalfPlaneHardyTwoSpace`) to the Bloch space
$B_\infty(\Pi_+)$ (`Complex.HalfPlaneBlochSpace`) on the open upper half-plane
$\Pi_+ = \{z \in \mathbb{C} : 0 < \mathrm{Im}\, z\}$ (`UpperHalfPlane.upperHalfPlaneSet`):

* For $J_g f(z) = \int_{z_0}^z f(\zeta) g'(\zeta)\,\mathrm{d}\zeta$, boundedness of
  $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ is equivalent to finiteness of the weighted derivative
  supremum $M_1(g) = \sup_{z \in \Pi_+} (\mathrm{Im}\, z)^{1/2} \|g'(z)\|$
  (`Complex.uhpVolterraJWeightNorm`), with explicit two-sided operator norm estimates
  $\|J_g\| \asymp M_1(g)$ and a concrete non-degenerate witness $g(z) = \exp(i z)$.
* For $I_g f(z) = \int_{z_0}^z f'(\zeta) g(\zeta)\,\mathrm{d}\zeta$, boundedness of
  $I_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ is equivalent to finiteness of the weighted symbol
  supremum $M_2(g) = \sup_{z \in \Pi_+} \|g(z)\| / (\mathrm{Im}\, z)^{1/2}$
  (`Complex.uhpVolterraIWeightNorm`), which by boundary-vanishing Schwarz reflection rigidity is
  further equivalent to $g$ vanishing identically on $\Pi_+$.

## Main declarations

* `Papers.arxiv_1212_1526.theorem1a`,
  `Papers.arxiv_1212_1526.theorem1a_metricallyBounded`: boundedness and metric-boundedness
  characterization of $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ for $g \in H^\infty(\Pi_+)$ via
  `uhpVolterraJWeightNorm g < ⊤`.
* `Papers.arxiv_1212_1526.theorem1a_opNorm_bounds`,
  `Papers.arxiv_1212_1526.theorem1a_exists_clm_opNorm_bounds`: quantitative two-sided operator
  norm estimates for $J_g$ and unique existence of its representing continuous linear map.
* `Papers.arxiv_1212_1526.theorem1a_general`: boundedness characterization of $J_g$ for
  arbitrary holomorphic symbols $g \in H(\Pi_+)$.
* `Papers.arxiv_1212_1526.theorem1a_nonvacuous_witness`: joint non-vacuity and non-triviality
  witness $g(z) = \exp(i z)$ with nonzero action on `halfPlaneShiftFun 0`.
* `Papers.arxiv_1212_1526.theorem1b`,
  `Papers.arxiv_1212_1526.theorem1b_metricallyBounded`: boundedness and metric-boundedness
  characterization of $I_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ for $g \in H^\infty(\Pi_+)$ via
  `uhpVolterraIWeightNorm g < ⊤`.
* `Papers.arxiv_1212_1526.theorem1b_eq_zero`: equivalence between boundedness of $I_g$ and
  identical vanishing of $g$ on $\Pi_+$.
* `Papers.arxiv_1212_1526.theorem1b_general`: boundedness characterization of $I_g$ for
  arbitrary holomorphic symbols $g \in H(\Pi_+)$.
* `Papers.arxiv_1212_1526.theorem1b_nonvacuous_witness`: joint inhabitation witness $g = 0$ for
  the hypotheses and equivalence of `theorem1b`.

## Source correspondence

* `main.tex` lines 118--150 (Theorem 1(a) and proof):
  `theorem1a`, `theorem1a_metricallyBounded`, `theorem1a_opNorm_bounds`,
  `theorem1a_exists_clm_opNorm_bounds`, `theorem1a_general`, `theorem1a_nonvacuous_witness`.
* `main.tex` lines 118, 125--128, 151--167 (Theorem 1(b) and proof):
  `theorem1b`, `theorem1b_metricallyBounded`, `theorem1b_eq_zero`, `theorem1b_general`,
  `theorem1b_nonvacuous_witness`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology Complex
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1212_1526

/-! ### Boundedness of $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ -/

section VolterraJ

/-- For any basepoint $z_0 \in \Pi_+$ and any holomorphic symbol $g \in H(\Pi_+)$, the integral-type
operator $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ is bounded if and only if
$M_1(g) = \sup_{z \in \Pi_+} (\mathrm{Im}\, z)^{1/2} \|g'(z)\| < \infty$. -/
theorem theorem1a_general {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet) :
    IsBoundedHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f) ↔
      uhpVolterraJWeightNorm g < ⊤ :=
  isBoundedHardyToBloch_uhpVolterraJ_iff hz₀ hg

/-- For any basepoint $z_0 \in \Pi_+$ and any bounded holomorphic symbol $g \in H^\infty(\Pi_+)$,
the integral-type operator $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ is bounded if and only if
$M_1(g) = \sup_{z \in \Pi_+} (\mathrm{Im}\, z)^{1/2} \|g'(z)\| < \infty$. -/
theorem theorem1a {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) :
    IsBoundedHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f) ↔
      uhpVolterraJWeightNorm g < ⊤ :=
  theorem1a_general hz₀ hg.differentiableOn

/-- Metric-boundedness formulation of the boundedness criterion for $J_g$ on
$H^2(\Pi_+) \to B_\infty(\Pi_+)$ via `IsMetricallyBounded` when $g \in H^\infty(\Pi_+)$. -/
theorem theorem1a_metricallyBounded {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g : ℂ → ℂ} (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) :
    (∃ L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace,
      (∀ f : HalfPlaneHardyTwoSpace,
        Set.EqOn (L f) (uhpVolterraJ z₀ g f) UpperHalfPlane.upperHalfPlaneSet) ∧
        IsMetricallyBounded (L : HalfPlaneHardyTwoSpace → HalfPlaneBlochSpace)) ↔
      uhpVolterraJWeightNorm g < ⊤ := by
  rw [← isBoundedHardyToBloch_iff_exists_metricallyBounded
    (fun f₁ f₂ _ hz ↦
      uhpVolterraJ_add hz₀ hg.differentiableOn f₁.differentiableOn f₂.differentiableOn hz)
    (fun c f z _ ↦ uhpVolterraJ_smul z₀ g c f z)]
  exact theorem1a hz₀ hg

/-- Quantitative two-sided operator norm estimates
$$(2 \sqrt{2 \pi})^{-1} M_1(g) \le \|L\| \le
  \frac{2}{\sqrt{\pi}} \left(1 + \frac{\|i - z_0\|}{\min(1, \mathrm{Im}\, z_0)}\right) M_1(g)$$
for any continuous linear operator $L : H^2(\Pi_+) \to B_\infty(\Pi_+)$ representing $J_g$ on
$\Pi_+$ when $g \in H^\infty(\Pi_+)$ and $M_1(g) < \infty$. -/
theorem theorem1a_opNorm_bounds {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g)
    (hg_wt : uhpVolterraJWeightNorm g < ⊤)
    (L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace)
    (hL : ∀ f : HalfPlaneHardyTwoSpace,
      Set.EqOn (L f) (uhpVolterraJ z₀ g f) UpperHalfPlane.upperHalfPlaneSet) :
    (1 / (2 * Real.sqrt (2 * Real.pi))) * (uhpVolterraJWeightNorm g).toReal ≤ ‖L‖ ∧
      ‖L‖ ≤ (2 / Real.sqrt Real.pi) * (1 + ‖Complex.I - z₀‖ / min 1 z₀.im) *
        (uhpVolterraJWeightNorm g).toReal :=
  uhpVolterraJ_opNorm_bounds hz₀ hg.differentiableOn hg_wt L hL

/-- When $z_0 \in \Pi_+$, $g \in H^\infty(\Pi_+)$, and $M_1(g) < \infty$, there exists a unique
continuous linear operator $L : H^2(\Pi_+) \to B_\infty(\Pi_+)$ agreeing with $J_g$ on $\Pi_+$, and
its operator norm satisfies the two-sided bounds of `theorem1a_opNorm_bounds`. -/
theorem theorem1a_exists_clm_opNorm_bounds {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g : ℂ → ℂ} (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g)
    (hg_wt : uhpVolterraJWeightNorm g < ⊤) :
    ∃! L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace,
      (∀ f : HalfPlaneHardyTwoSpace,
        Set.EqOn (L f) (uhpVolterraJ z₀ g f) UpperHalfPlane.upperHalfPlaneSet) ∧
      (1 / (2 * Real.sqrt (2 * Real.pi))) * (uhpVolterraJWeightNorm g).toReal ≤ ‖L‖ ∧
      ‖L‖ ≤ (2 / Real.sqrt Real.pi) * (1 + ‖Complex.I - z₀‖ / min 1 z₀.im) *
        (uhpVolterraJWeightNorm g).toReal := by
  obtain ⟨L, hL⟩ := (isBoundedHardyToBloch_uhpVolterraJ_iff_exists_clm hz₀
    hg.differentiableOn).mp ((theorem1a hz₀ hg).mpr hg_wt)
  refine ⟨L, ⟨hL, theorem1a_opNorm_bounds hz₀ hg hg_wt L hL⟩, ?_⟩
  rintro L' ⟨hL', -⟩
  ext1 f
  exact HalfPlaneBlochSpace.ext_on_uhp fun z hz ↦ (hL' f hz).trans (hL f hz).symm

/-- Explicit non-degenerate witness for boundedness of $J_g$: $i \in \Pi_+$, and the oscillatory
symbol $g(z) = \exp(i z)$ belongs to $H^\infty(\Pi_+)$, has finite weighted derivative norm
$M_1(g) < \infty$, induces a bounded operator $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ for every
basepoint $z_0 \in \Pi_+$, and maps `halfPlaneShiftFun 0` to a function with nonzero Bloch norm that
does not vanish identically on $\Pi_+$. -/
theorem theorem1a_nonvacuous_witness :
    Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet ∧
      IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet (fun z : ℂ ↦ exp (I * z)) ∧
      uhpVolterraJWeightNorm (fun z : ℂ ↦ exp (I * z)) < ⊤ ∧
      ∀ {z₀ : ℂ}, z₀ ∈ UpperHalfPlane.upperHalfPlaneSet →
        IsBoundedHardyToBloch
          (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ (fun z : ℂ ↦ exp (I * z)) f) ∧
        halfPlaneBlochENorm
          (uhpVolterraJ z₀ (fun z : ℂ ↦ exp (I * z)) (halfPlaneShiftFun 0)) ≠ 0 ∧
        ¬ Set.EqOn (uhpVolterraJ z₀ (fun z : ℂ ↦ exp (I * z)) (halfPlaneShiftFun 0)) 0
          UpperHalfPlane.upperHalfPlaneSet := by
  refine ⟨show 0 < Complex.I.im by simp, isBoundedHolomorphicOn_exp_I_mul,
    uhpVolterraJWeightNorm_exp_I_mul_lt_top, fun {z₀} hz₀ ↦ ?_⟩
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (2 * Real.exp 1)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hne : halfPlaneBlochENorm
      (uhpVolterraJ z₀ (fun z : ℂ ↦ exp (I * z)) (halfPlaneShiftFun 0)) ≠ 0 :=
    (hpos.trans_le (le_halfPlaneBlochENorm_uhpVolterraJ_exp_I_mul_shiftFun hz₀ 0)).ne'
  refine ⟨isBoundedHardyToBloch_uhpVolterraJ_exp_I_mul hz₀, hne, fun h0 ↦ hne ?_⟩
  rw [halfPlaneBlochENorm_congr_on_uhp h0, halfPlaneBlochENorm_zero]

end VolterraJ

/-! ### Boundedness of $I_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ -/

section VolterraI

/-- For any basepoint $z_0 \in \Pi_+$ and any holomorphic symbol $g \in H(\Pi_+)$, the companion
integral-type operator $I_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ is bounded if and only if
$M_2(g) = \sup_{z \in \Pi_+} \|g(z)\| / (\mathrm{Im}\, z)^{1/2} < \infty$. -/
theorem theorem1b_general {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet) :
    IsBoundedHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f) ↔
      uhpVolterraIWeightNorm g < ⊤ :=
  isBoundedHardyToBloch_uhpVolterraI_iff_weightNorm hz₀ hg

/-- For any basepoint $z_0 \in \Pi_+$ and any bounded holomorphic symbol $g \in H^\infty(\Pi_+)$,
the integral-type operator $I_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ is bounded if and only if
$M_2(g) = \sup_{z \in \Pi_+} \|g(z)\| / (\mathrm{Im}\, z)^{1/2} < \infty$. -/
theorem theorem1b {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) :
    IsBoundedHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f) ↔
      uhpVolterraIWeightNorm g < ⊤ :=
  theorem1b_general hz₀ hg.differentiableOn

/-- Metric-boundedness formulation of the boundedness criterion for $I_g$ on
$H^2(\Pi_+) \to B_\infty(\Pi_+)$ via `IsMetricallyBounded` when $g \in H^\infty(\Pi_+)$. -/
theorem theorem1b_metricallyBounded {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g : ℂ → ℂ} (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) :
    (∃ L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace,
      (∀ f : HalfPlaneHardyTwoSpace,
        Set.EqOn (L f) (uhpVolterraI z₀ g f) UpperHalfPlane.upperHalfPlaneSet) ∧
        IsMetricallyBounded (L : HalfPlaneHardyTwoSpace → HalfPlaneBlochSpace)) ↔
      uhpVolterraIWeightNorm g < ⊤ := by
  rw [← isBoundedHardyToBloch_iff_exists_metricallyBounded
    (fun f₁ f₂ _ hz ↦
      uhpVolterraI_add hz₀ hg.differentiableOn f₁.differentiableOn f₂.differentiableOn hz)
    (fun c f z _ ↦ uhpVolterraI_smul z₀ g c f z)]
  exact theorem1b hz₀ hg

/-- Boundary-rigidity characterization for $I_g$: for any basepoint $z_0 \in \Pi_+$ and any
$g \in H^\infty(\Pi_+)$, $I_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ is bounded if and only if $g$
vanishes identically on $\Pi_+$. -/
theorem theorem1b_eq_zero {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) :
    IsBoundedHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f) ↔
      Set.EqOn g 0 UpperHalfPlane.upperHalfPlaneSet :=
  isBoundedHardyToBloch_uhpVolterraI_iff hz₀ hg.differentiableOn

/-- Joint inhabitation witness for boundedness of $I_g$: $i \in \Pi_+$, and the zero symbol
$g = 0$ belongs to $H^\infty(\Pi_+)$, satisfies $M_2(0) < \infty$, and induces a bounded operator
$I_0 : H^2(\Pi_+) \to B_\infty(\Pi_+)$ for every basepoint $z_0 \in \Pi_+$. -/
theorem theorem1b_nonvacuous_witness :
    Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet ∧
      IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet (0 : ℂ → ℂ) ∧
      uhpVolterraIWeightNorm (0 : ℂ → ℂ) < ⊤ ∧
      ∀ {z₀ : ℂ}, z₀ ∈ UpperHalfPlane.upperHalfPlaneSet →
        IsBoundedHardyToBloch
          (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ (0 : ℂ → ℂ) f) := by
  have hg0 : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet (0 : ℂ → ℂ) :=
    isBoundedHolomorphicOn_zero UpperHalfPlane.upperHalfPlaneSet
  have hwt0 : uhpVolterraIWeightNorm (0 : ℂ → ℂ) < ⊤ := by
    rw [uhpVolterraIWeightNorm_zero]
    exact ENNReal.zero_lt_top
  exact ⟨show 0 < Complex.I.im by simp, hg0, hwt0,
    fun {z₀} hz₀ ↦ (theorem1b hz₀ hg0).mpr hwt0⟩

end VolterraI

end Papers.arxiv_1212_1526
