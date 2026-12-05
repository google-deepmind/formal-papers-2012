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
# Auxiliary Results for `arXiv:1212.1526`

Formalizes Section 2 ("Auxiliary results") of Ning Xu, *Integral-type operators from Hardy space to
Bloch space on the upper half-plane* (`arXiv:1212.1526`, 2012-12-06), together with the canonical
reproducing-derivative test kernel family on the upper half-plane $\Pi_+$ used in Section 3 and a
joint intended-domain non-vacuity witness.

## Main declarations

* `Papers.arxiv_1212_1526.lemma1_J`,
  `Papers.arxiv_1212_1526.lemma1_J_metricallyCompact`: sequential compactness characterization
  for $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ when $g \in H^\infty(\Pi_+)$, both directly in terms
  of `Complex.IsCompactHardyToBloch` and via `Papers.arxiv_1212_1526.IsMetricallyCompact` on a
  representing continuous linear operator.
* `Papers.arxiv_1212_1526.lemma1_I`,
  `Papers.arxiv_1212_1526.lemma1_I_metricallyCompact`: sequential compactness characterization
  for $I_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ when $g \in H^\infty(\Pi_+)$, in both operator and
  metric-compactness forms.
* `Papers.arxiv_1212_1526.lemma2`, `Papers.arxiv_1212_1526.lemma2_abs_re`: horizontal-strip
  decay $\lim_{z \to \infty,\, z \in \Gamma_{a,b}} f(z) = 0$ on
  $\Gamma_{a,b} = \{z \in \Pi_+ : a \le \mathrm{Im}\, z \le b\}$ ($0 < a < b$) for
  $f \in H^2(\Pi_+)$, in both cobounded-filter and explicit $|\mathrm{Re}\, z| > M$ forms.
* `Papers.arxiv_1212_1526.lemma3`: uniform Cauchy growth bound
  $|f^{(n)}(z)| \le C \|f\|_{H^2(\Pi_+)} / (\mathrm{Im}\, z)^{n + 1/2}$ for $n \le 2$ and
  $f \in H^2(\Pi_+)$.
* `Papers.arxiv_1212_1526.testFun_properties`: summary API for the reproducing-derivative test
  kernel $f_w(z) = (\mathrm{Im}\, w)^{3/2} / (\sqrt{\pi} (z - \overline{w})^2)$ packaging its
  formula on $\Pi_+$, exact norm $1 / \sqrt{2}$, self-evaluation norms of $f_w$ and $f_w'$ at $w$,
  uniform norm boundedness, and locally uniform convergence to $0$ on $\Pi_+$.
* `Papers.arxiv_1212_1526.auxiliary_nonvacuous_witness`: joint witness instantiating the
  auxiliary theorems on `Complex.halfPlaneShiftFun 0` ($z \mapsto (z + i)^{-1} \in H^2(\Pi_+)$)
  and the bounded holomorphic symbol $g(z) = (z + i)^{-1} \in H^\infty(\Pi_+)$.

## Source correspondence

* `main.tex` lines 97--101 (Lemma 1):
  `Papers.arxiv_1212_1526.lemma1_J`, `Papers.arxiv_1212_1526.lemma1_J_metricallyCompact`,
  `Papers.arxiv_1212_1526.lemma1_I`, `Papers.arxiv_1212_1526.lemma1_I_metricallyCompact`.
* `main.tex` lines 103--107 (Lemma 2):
  `Papers.arxiv_1212_1526.lemma2`, `Papers.arxiv_1212_1526.lemma2_abs_re`. The unused
  parameter $0 < p < \infty$ in line 103 (carried over from the general $H^p(\Pi_+)$ statement in
  reference [14] when specialized to $f \in H^2(\Pi_+)$) is omitted to avoid an unused binder.
* `main.tex` lines 109--112 (Lemma 3, eq. (3)):
  `Papers.arxiv_1212_1526.lemma3`.
* `main.tex` lines 139--145 (eq. (6)) and lines 188--192 (eq. (9)):
  `Papers.arxiv_1212_1526.testFun_properties`. Direct horizontal-line integration yields
  $\|f_w\|_{H^2(\Pi_+)}^2 = 1 / 2$, so $\|f_w\|_{H^2(\Pi_+)} = 1 / \sqrt{2}$ (rather than $1$ as
  stated in line 144).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology Complex
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1212_1526

section CompactnessCriteria

/-- Sequential compactness characterization for the Volterra-type operator $J_g$ with bounded
holomorphic symbol $g \in H^\infty(\Pi_+)$: $J_g$ acts compactly from $H^2(\Pi_+)$ into
$B_\infty(\Pi_+)$ if and only if $\|J_g f_n\|_{B_\infty(\Pi_+)} \to 0$ for every norm-bounded
sequence $(f_n)_{n \in \mathbb{N}}$ in $H^2(\Pi_+)$ converging locally uniformly to $0$ on
$\Pi_+$. -/
theorem lemma1_J {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) :
    IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f) ↔
      ∀ f : ℕ → HalfPlaneHardyTwoSpace, Bornology.IsBounded (Set.range f) →
        TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop
          UpperHalfPlane.upperHalfPlaneSet →
        Tendsto (fun n ↦ halfPlaneBlochENorm (uhpVolterraJ z₀ g (f n))) atTop (𝓝 0) :=
  isCompactHardyToBloch_uhpVolterraJ_iff_tendsto_zero hz₀ hg.differentiableOn

/-- Metric-compactness form of the sequential compactness characterization for a continuous linear
operator $L : H^2(\Pi_+) \to B_\infty(\Pi_+)$ representing $J_g$ on $\Pi_+$ when
$g \in H^\infty(\Pi_+)$. -/
theorem lemma1_J_metricallyCompact {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g : ℂ → ℂ} (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g)
    (L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace)
    (hL : ∀ f : HalfPlaneHardyTwoSpace,
      Set.EqOn (L f) (uhpVolterraJ z₀ g f) UpperHalfPlane.upperHalfPlaneSet) :
    IsMetricallyCompact (L : HalfPlaneHardyTwoSpace → HalfPlaneBlochSpace) ↔
      ∀ f : ℕ → HalfPlaneHardyTwoSpace, Bornology.IsBounded (Set.range f) →
        TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop
          UpperHalfPlane.upperHalfPlaneSet →
        Tendsto (fun n ↦ ‖L (f n)‖) atTop (𝓝 0) :=
  (isMetricallyCompact_iff_isCompactOperator
    (L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace)).trans
    (isCompactOperator_uhpVolterraJ_clm_iff_tendsto_zero hz₀ hg.differentiableOn L hL)

/-- Sequential compactness characterization for the Volterra-type operator $I_g$ with bounded
holomorphic symbol $g \in H^\infty(\Pi_+)$: $I_g$ acts compactly from $H^2(\Pi_+)$ into
$B_\infty(\Pi_+)$ if and only if $\|I_g f_n\|_{B_\infty(\Pi_+)} \to 0$ for every norm-bounded
sequence $(f_n)_{n \in \mathbb{N}}$ in $H^2(\Pi_+)$ converging locally uniformly to $0$ on
$\Pi_+$. -/
theorem lemma1_I {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) :
    IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f) ↔
      ∀ f : ℕ → HalfPlaneHardyTwoSpace, Bornology.IsBounded (Set.range f) →
        TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop
          UpperHalfPlane.upperHalfPlaneSet →
        Tendsto (fun n ↦ halfPlaneBlochENorm (uhpVolterraI z₀ g (f n))) atTop (𝓝 0) :=
  isCompactHardyToBloch_uhpVolterraI_iff_tendsto_zero hz₀ hg.differentiableOn

/-- Metric-compactness form of the sequential compactness characterization for a continuous linear
operator $L : H^2(\Pi_+) \to B_\infty(\Pi_+)$ representing $I_g$ on $\Pi_+$ when
$g \in H^\infty(\Pi_+)$. -/
theorem lemma1_I_metricallyCompact {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g : ℂ → ℂ} (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g)
    (L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace)
    (hL : ∀ f : HalfPlaneHardyTwoSpace,
      Set.EqOn (L f) (uhpVolterraI z₀ g f) UpperHalfPlane.upperHalfPlaneSet) :
    IsMetricallyCompact (L : HalfPlaneHardyTwoSpace → HalfPlaneBlochSpace) ↔
      ∀ f : ℕ → HalfPlaneHardyTwoSpace, Bornology.IsBounded (Set.range f) →
        TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop
          UpperHalfPlane.upperHalfPlaneSet →
        Tendsto (fun n ↦ ‖L (f n)‖) atTop (𝓝 0) :=
  (isMetricallyCompact_iff_isCompactOperator
    (L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace)).trans
    (isCompactOperator_uhpVolterraI_clm_iff_tendsto_zero hz₀ hg.differentiableOn L hL)

end CompactnessCriteria

section StripDecayAndDerivativeBounds

/-- Horizontal-strip decay at infinity for $f \in H^2(\Pi_+)$: for $0 < a < b$, $f(z) \to 0$ as
$|z| \to \infty$ within the closed horizontal strip
$\Gamma_{a,b} = \{z \in \Pi_+ : a \le \mathrm{Im}\, z \le b\}$. (The redundant parameter
$0 < p < \infty$ in the source statement is omitted since $f \in H^2(\Pi_+)$.) -/
theorem lemma2 {a b : ℝ} (ha : 0 < a) (hab : a < b) (f : HalfPlaneHardyTwoSpace) :
    Tendsto f (Bornology.cobounded ℂ ⊓
      Filter.principal {z : ℂ | z ∈ UpperHalfPlane.upperHalfPlaneSet ∧ a ≤ z.im ∧ z.im ≤ b})
      (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases f.exists_norm_lt_of_abs_re_gt ha (b := b) hε with ⟨M, -, hM⟩
  refine Filter.mem_of_superset (Filter.inter_mem_inf
    ((Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem (i := M + b) trivial)
    (Filter.mem_principal_self _)) fun z hz ↦ ?_
  rcases hz with ⟨hz_out, -, hza, hzb⟩
  rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz_out
  have him_abs : |z.im| ≤ b :=
    abs_le.mpr ⟨(neg_nonpos.mpr (ha.trans hab).le).trans (ha.le.trans hza), hzb⟩
  have hnorm_le : ‖z‖ ≤ |z.re| + |z.im| := by
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im z]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
  have hre_gt : M < |z.re| :=
    lt_of_add_lt_add_right (hz_out.trans_le (hnorm_le.trans (add_le_add_right him_abs |z.re|)))
  simpa [dist_zero_right] using hM z hza hzb hre_gt

/-- Quantitative $|\mathrm{Re}\, z|$-threshold form of horizontal-strip decay for
$f \in H^2(\Pi_+)$ on $a \le \mathrm{Im}\, z \le b$ ($0 < a < b$): for every $\varepsilon > 0$
there exists $M > 0$ such that $\|f(z)\| < \varepsilon$ whenever $a \le \mathrm{Im}\, z \le b$ and
$|\mathrm{Re}\, z| > M$. -/
theorem lemma2_abs_re {a b : ℝ} (ha : 0 < a) (hab : a < b) (f : HalfPlaneHardyTwoSpace) :
    ∀ ε > 0, ∃ M > 0, ∀ z : ℂ, a ≤ z.im → z.im ≤ b → M < |z.re| → ‖f z‖ < ε := by
  intro ε hε
  rcases Filter.mem_inf_iff.mp ((Metric.tendsto_nhds.mp (lemma2 ha hab f)) ε hε) with
    ⟨s, hs_cob, t, ht_prin, hsub⟩
  rcases (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.mp hs_cob with ⟨R, -, hR⟩
  refine ⟨max R 0 + 1, lt_of_le_of_lt (le_max_right R 0) (lt_add_one (max R 0)),
    fun z hza hzb hzre ↦ ?_⟩
  have hz_norm : R < ‖z‖ :=
    ((le_max_left R 0).trans_lt (lt_add_one (max R 0))).trans (hzre.trans_le (abs_re_le_norm z))
  have hz_mem : z ∈ s ∩ t :=
    ⟨hR (by simpa [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hz_norm),
      ht_prin ⟨ha.trans_le hza, hza, hzb⟩⟩
  rw [← hsub] at hz_mem
  simpa [dist_zero_right] using hz_mem

/-- Uniform Cauchy growth bound for derivatives of order $n \le 2$ on $H^2(\Pi_+)$: there exists an
absolute constant $C > 0$ such that for every $f \in H^2(\Pi_+)$, every $z \in \Pi_+$, and every
$n \le 2$, $\|f^{(n)}(z)\| \le C \|f\|_{H^2(\Pi_+)} / (\mathrm{Im}\, z)^{n + 1/2}$. -/
theorem lemma3 :
    ∃ C > 0, ∀ (f : HalfPlaneHardyTwoSpace) {z : ℂ},
      z ∈ UpperHalfPlane.upperHalfPlaneSet → ∀ n ≤ 2,
        ‖iteratedDeriv n f z‖ ≤ C * ‖f‖ / z.im ^ ((n : ℝ) + 1 / 2) :=
  HalfPlaneHardyTwoSpace.exists_uniform_deriv_bound_le_two

end StripDecayAndDerivativeBounds

section TestKernelsAndWitness

/-- Summary API for the reproducing-derivative test kernel
$f_w(z) = (\mathrm{Im}\, w)^{3/2} / (\sqrt{\pi} (z - \overline{w})^2)$ (`Complex.halfPlaneTestFun`)
associated to $w \in \Pi_+$: packages its pointwise formula on $\Pi_+$, its exact $H^2(\Pi_+)$ norm
$1 / \sqrt{2}$, its self-evaluation and derivative self-evaluation norms at $w$, and for any
sequence $(u_n)_{n \in \mathbb{N}}$ in $\Pi_+$ the uniform $H^2(\Pi_+)$ norm boundedness and locally
uniform convergence of $f_{u_n}$ to $0$ on $\Pi_+$ whenever $\mathrm{Im}\, u_n \to 0$ or
$\|u_n\| \to \infty$. -/
theorem testFun_properties (w : UpperHalfPlane) :
    (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      halfPlaneTestFun w z =
        ((w.im ^ (3 / 2 : ℝ) / Real.sqrt Real.pi : ℝ) : ℂ) /
          (z - starRingEnd ℂ (w : ℂ)) ^ 2) ∧
    ‖halfPlaneTestFun w‖ = 1 / Real.sqrt 2 ∧
    ‖halfPlaneTestFun w (w : ℂ)‖ =
      1 / (4 * Real.sqrt Real.pi * w.im ^ (1 / 2 : ℝ)) ∧
    ‖deriv (halfPlaneTestFun w) (w : ℂ)‖ =
      1 / (4 * Real.sqrt Real.pi * w.im ^ (3 / 2 : ℝ)) ∧
    (∀ u : ℕ → UpperHalfPlane,
      Bornology.IsBounded (Set.range fun n ↦ halfPlaneTestFun (u n)) ∧
        (Tendsto (fun n ↦ (u n).im) atTop (𝓝 0) →
          TendstoLocallyUniformlyOn (fun n z ↦ halfPlaneTestFun (u n) z) 0 atTop
            UpperHalfPlane.upperHalfPlaneSet) ∧
        (Tendsto (fun n ↦ ‖(u n : ℂ)‖) atTop atTop →
          TendstoLocallyUniformlyOn (fun n z ↦ halfPlaneTestFun (u n) z) 0 atTop
            UpperHalfPlane.upperHalfPlaneSet)) := by
  refine ⟨fun z hz ↦ (halfPlaneTestFun_apply w hz).trans (halfPlaneTestKernel_def (w : ℂ) z),
    norm_halfPlaneTestFun w, halfPlaneTestFun_self_norm w, deriv_halfPlaneTestFun_self_norm w,
    fun u ↦ ⟨(Metric.isBounded_iff_subset_closedBall (0 : HalfPlaneHardyTwoSpace)).mpr
      ⟨1 / Real.sqrt 2, ?_⟩, tendstoLocallyUniformlyOn_halfPlaneTestFun_zero_of_im,
      tendstoLocallyUniformlyOn_halfPlaneTestFun_zero_of_norm⟩⟩
  rintro f ⟨n, rfl⟩
  rw [mem_closedBall, dist_zero_right, norm_halfPlaneTestFun]

/-- Joint non-vacuity witness for the auxiliary theorems on $\Pi_+$ instantiated on
`Complex.halfPlaneShiftFun 0` ($f_0(z) = (z + i)^{-1} \in H^2(\Pi_+)$) and the bounded holomorphic
symbol $g_0(z) = (z + i)^{-1} \in H^\infty(\Pi_+)$ with basepoint $z_0 = i \in \Pi_+$. -/
theorem auxiliary_nonvacuous_witness :
    halfPlaneShiftFun 0 ≠ 0 ∧
      ‖halfPlaneShiftFun 0‖ = Real.sqrt Real.pi ∧
      halfPlaneShiftFun 0 Complex.I = (2 * Complex.I)⁻¹ ∧
      IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet
        (fun z : ℂ ↦ (z + Complex.I)⁻¹) ∧
      IsCompactHardyToBloch
        (fun f : HalfPlaneHardyTwoSpace ↦
          uhpVolterraJ Complex.I (fun z : ℂ ↦ (z + Complex.I)⁻¹) f) ∧
      halfPlaneBlochENorm
        (uhpVolterraJ Complex.I (fun z : ℂ ↦ (z + Complex.I)⁻¹) (halfPlaneShiftFun 0)) ≠ 0 ∧
      Tendsto
        (fun n ↦ halfPlaneBlochENorm
          (uhpVolterraJ Complex.I (fun z : ℂ ↦ (z + Complex.I)⁻¹) (halfPlaneShiftFun n)))
        atTop (𝓝 0) ∧
      Tendsto (halfPlaneShiftFun 0) (Bornology.cobounded ℂ ⊓
        Filter.principal {z : ℂ | z ∈ UpperHalfPlane.upperHalfPlaneSet ∧
          (1 : ℝ) ≤ z.im ∧ z.im ≤ 2}) (𝓝 0) ∧
      ∃ C > 0, ∀ n ≤ 2,
        ‖iteratedDeriv n (halfPlaneShiftFun 0) Complex.I‖ ≤ C * Real.sqrt Real.pi := by
  have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < Complex.I.im; simp
  have hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet
      (fun z : ℂ ↦ (z + Complex.I)⁻¹) := isBoundedHolomorphicOn_inv_add_I
  have hcomp : IsCompactHardyToBloch
      (fun f : HalfPlaneHardyTwoSpace ↦
        uhpVolterraJ Complex.I (fun z : ℂ ↦ (z + Complex.I)⁻¹) f) :=
    isCompactHardyToBloch_uhpVolterraJ_inv_add_I hI
  have hne : halfPlaneShiftFun 0 ≠ 0 := fun h0 ↦ by
    have hnorm := congrArg norm h0
    rw [norm_halfPlaneShiftFun, norm_zero] at hnorm
    exact (Real.sqrt_pos.mpr Real.pi_pos).ne' hnorm
  have hval : halfPlaneShiftFun 0 Complex.I = (2 * Complex.I)⁻¹ := by
    simpa using halfPlaneShiftFun_apply_self 0
  have hbdd_shift : Bornology.IsBounded (Set.range halfPlaneShiftFun) :=
    (Metric.isBounded_iff_subset_closedBall (0 : HalfPlaneHardyTwoSpace)).mpr
      ⟨Real.sqrt Real.pi, fun f hf ↦ by
        rcases hf with ⟨n, rfl⟩
        rw [mem_closedBall, dist_zero_right, norm_halfPlaneShiftFun]⟩
  have hseq : Tendsto
      (fun n ↦ halfPlaneBlochENorm
        (uhpVolterraJ Complex.I (fun z : ℂ ↦ (z + Complex.I)⁻¹) (halfPlaneShiftFun n)))
      atTop (𝓝 0) :=
    (lemma1_J hI hg).mp hcomp halfPlaneShiftFun hbdd_shift
      tendstoLocallyUniformlyOn_halfPlaneShiftFun_zero
  obtain ⟨C, hC, hderiv⟩ := lemma3
  refine ⟨hne, norm_halfPlaneShiftFun 0, hval, hg, hcomp,
    halfPlaneBlochENorm_uhpVolterraJ_inv_add_I_shiftFun_ne_zero hI, hseq,
    lemma2 zero_lt_one one_lt_two (halfPlaneShiftFun 0), C, hC, fun n hn ↦ ?_⟩
  have hb := hderiv (halfPlaneShiftFun 0) hI n hn
  simpa [norm_halfPlaneShiftFun] using hb

end TestKernelsAndWitness

end Papers.arxiv_1212_1526
