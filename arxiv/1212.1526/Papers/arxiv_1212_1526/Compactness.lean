module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ning Xu, "Integral-type operators from Hardy
space to Bloch space on the upper half-plane", arXiv:1212.1526, https://arxiv.org/abs/1212.1526.
Original paper copyright (c) 2012 the author, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_1212_1526.Auxiliary
public import Papers.arxiv_1212_1526.Boundedness
public import Papers.arxiv_1212_1526.ErrataCounterexamples

/-!
# Compactness Characterizations and Repaired Criteria for `arXiv:1212.1526`

Formalizes the compactness results of Ning Xu, *Integral-type operators from Hardy space to Bloch
space on the upper half-plane* (`arXiv:1212.1526`, 2012-12-06), covering Theorems 2(a), 2(b),
the sharp repaired version of Theorem 3(a), Theorem 3(b), and joint intended-domain witnesses:

* **Theorem 2(a) and 2(b)** (`main.tex` lines 168--179): compactness of $J_g$ (respectively $I_g$)
  from $H^2(\Pi_+)$ to $B_\infty(\Pi_+)$ implies the small-imaginary boundary vanishing conditions
  $\lim_{r \to 0} \sup_{\mathrm{Im}\, z < r} (\mathrm{Im}\, z)^{1/2} |g'(z)| = 0$ and
  $\lim_{r \to 0} \sup_{\mathrm{Im}\, z < r} |g(z)| / (\mathrm{Im}\, z)^{1/2} = 0$.
* **Repaired Theorem 3(a)** (`main.tex` lines 214--221; counterexample in
  `ErrataCounterexamples.lean`): $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ is compact if and only if
  both the small-imaginary vanishing condition near $\mathbb{R}$ and the large-modulus vanishing
  condition $\lim_{R \to \infty} \sup_{\|z\| > R,\, z \in \Pi_+} (\mathrm{Im}\, z)^{1/2} |g'(z)|
  = 0$ hold, witnessed non-trivially by $g(z) = (z + i)^{-1}$.
* **Theorem 3(b)** (`main.tex` lines 214--216, 223--226): the boundary-vanishing condition
  $\lim_{r \to 0} \sup_{\mathrm{Im}\, z < r} |g(z)| / (\mathrm{Im}\, z)^{1/2} = 0$ forces
  $g \equiv 0$ on $\Pi_+$, making $I_g = 0$ compact.

## Main declarations

* `Papers.arxiv_1212_1526.theorem2a_general`, `Papers.arxiv_1212_1526.theorem2a`,
  `Papers.arxiv_1212_1526.theorem2a_nhdsWithin`,
  `Papers.arxiv_1212_1526.theorem2a_metricallyCompact`: necessary boundary vanishing for
  compactness of $J_g$.
* `Papers.arxiv_1212_1526.theorem2b_general`, `Papers.arxiv_1212_1526.theorem2b`,
  `Papers.arxiv_1212_1526.theorem2b_nhdsWithin`,
  `Papers.arxiv_1212_1526.theorem2b_metricallyCompact`: necessary boundary vanishing for
  compactness of $I_g$.
* `Papers.arxiv_1212_1526.theorem3a_repaired_general`,
  `Papers.arxiv_1212_1526.theorem3a_repaired`,
  `Papers.arxiv_1212_1526.theorem3a_repaired_nhdsWithin`,
  `Papers.arxiv_1212_1526.theorem3a_repaired_metricallyCompact`: sharp repaired compactness
  characterization for $J_g$.
* `Papers.arxiv_1212_1526.theorem3a_repaired_nonvacuous_witness`: non-degenerate compact symbol
  $g(z) = (z + i)^{-1} \in H^\infty(\Pi_+)$ satisfying every hypothesis and generating a nonzero
  compact operator $J_g$.
* `Papers.arxiv_1212_1526.theorem3b_general`, `Papers.arxiv_1212_1526.theorem3b`,
  `Papers.arxiv_1212_1526.theorem3b_iff`,
  `Papers.arxiv_1212_1526.theorem3b_metricallyCompact`,
  `Papers.arxiv_1212_1526.theorem3b_nonvacuous_witness`: compactness characterization for $I_g$.

## Source correspondence

* `main.tex` lines 168--212 (Theorem 2(a)--(b) and proofs):
  `theorem2a`, `theorem2a_nhdsWithin`, `theorem2a_metricallyCompact`, `theorem2a_general`,
  `theorem2b`, `theorem2b_nhdsWithin`, `theorem2b_metricallyCompact`, `theorem2b_general`.
* `main.tex` lines 214--221 (Theorem 3(a), repaired):
  `theorem3a_repaired`, `theorem3a_repaired_nhdsWithin`, `theorem3a_repaired_metricallyCompact`,
  `theorem3a_repaired_general`, `theorem3a_repaired_nonvacuous_witness`.
* `main.tex` lines 214--216, 223--226 (Theorem 3(b)):
  `theorem3b`, `theorem3b_iff`, `theorem3b_metricallyCompact`, `theorem3b_general`,
  `theorem3b_nonvacuous_witness`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology Complex
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1212_1526

private lemma uhpVolterraISmallImSup_eq_zero_of_nonpos (g : ℂ → ℂ) {r : ℝ} (hr : r ≤ 0) :
    uhpVolterraISmallImSup g r = 0 :=
  le_antisymm (uhpVolterraISmallImSup_le_iff.mpr fun _ h1 h2 ↦ False.elim (by linarith)) bot_le

/-- Equivalence between `𝓝 0` and `𝓝[>] 0` vanishing of `uhpVolterraISmallImSup g` (reflecting
the empty-supremum convention in `main.tex` line 179). -/
theorem tendsto_uhpVolterraISmallImSup_nhds_zero_iff (g : ℂ → ℂ) :
    Tendsto (uhpVolterraISmallImSup g) (𝓝 0) (𝓝 0) ↔
      Tendsto (uhpVolterraISmallImSup g) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun h ↦ h.mono_left nhdsWithin_le_nhds, fun h ↦ ?_⟩
  rw [ENNReal.nhds_zero_basis.tendsto_right_iff] at h ⊢
  intro a ha
  obtain ⟨δ, hδ, hIoo⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' one_pos).mp (h a ha)
  filter_upwards [Iio_mem_nhds hδ] with r hr
  rcases le_or_gt r 0 with hr0 | hr0
  · rw [uhpVolterraISmallImSup_eq_zero_of_nonpos g hr0]
    exact ha
  · exact hIoo ⟨hr0, hr⟩

/-! ### Necessary Compactness Conditions (Theorem 2) -/

section Theorem2

/-- Necessary boundary-vanishing condition for compactness of $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$
for arbitrary holomorphic symbols $g \in H(\Pi_+)$. -/
theorem theorem2a_general {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hcomp : IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f)) :
    Tendsto (uhpVolterraJSmallImSup g) (𝓝 0) (𝓝 0) :=
  tendsto_uhpVolterraJSmallImSup_of_isCompact hz₀ hg hcomp

/-- **Theorem 2(a)** (`main.tex` lines 168--173, 179): if $z_0 \in \Pi_+$,
$g \in H^\infty(\Pi_+)$, and $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ is compact, then
$\lim_{r \to 0} \sup_{\mathrm{Im}\, z < r,\, z \in \Pi_+} (\mathrm{Im}\, z)^{1/2} |g'(z)| = 0$. -/
theorem theorem2a {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g)
    (hcomp : IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f)) :
    Tendsto (uhpVolterraJSmallImSup g) (𝓝 0) (𝓝 0) :=
  theorem2a_general hz₀ hg.differentiableOn hcomp

/-- Right-hand limit (`r → 0⁺`) form of Theorem 2(a). -/
theorem theorem2a_nhdsWithin {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g)
    (hcomp : IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f)) :
    Tendsto (uhpVolterraJSmallImSup g) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_uhpVolterraJSmallImSup_nhds_zero_iff g).mp (theorem2a hz₀ hg hcomp)

/-- Metric-compactness form of Theorem 2(a) for a linear operator representing $J_g$ on $\Pi_+$. -/
theorem theorem2a_metricallyCompact {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g : ℂ → ℂ} (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g)
    (L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace)
    (hL : ∀ f : HalfPlaneHardyTwoSpace,
      Set.EqOn (L f) (uhpVolterraJ z₀ g f) UpperHalfPlane.upperHalfPlaneSet)
    (hcomp : IsMetricallyCompact (L : HalfPlaneHardyTwoSpace → HalfPlaneBlochSpace)) :
    Tendsto (uhpVolterraJSmallImSup g) (𝓝 0) (𝓝 0) :=
  theorem2a hz₀ hg (isCompactHardyToBloch_iff_exists_metricallyCompact.mpr ⟨L, hL, hcomp⟩)

/-- Necessary boundary-vanishing condition for compactness of $I_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$
for arbitrary holomorphic symbols $g \in H(\Pi_+)$. -/
theorem theorem2b_general {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hcomp : IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f)) :
    Tendsto (uhpVolterraISmallImSup g) (𝓝 0) (𝓝 0) :=
  (tendsto_uhpVolterraISmallImSup_nhds_zero_iff g).mpr
    ((isCompactHardyToBloch_uhpVolterraI_tfae hz₀ hg).out 1 3 |>.mp hcomp)

/-- **Theorem 2(b)** (`main.tex` lines 168, 175--179): if $z_0 \in \Pi_+$,
$g \in H^\infty(\Pi_+)$, and $I_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ is compact, then
$\lim_{r \to 0} \sup_{\mathrm{Im}\, z < r,\, z \in \Pi_+} |g(z)| / (\mathrm{Im}\, z)^{1/2} = 0$. -/
theorem theorem2b {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g)
    (hcomp : IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f)) :
    Tendsto (uhpVolterraISmallImSup g) (𝓝 0) (𝓝 0) :=
  theorem2b_general hz₀ hg.differentiableOn hcomp

/-- Right-hand limit (`r → 0⁺`) form of Theorem 2(b). -/
theorem theorem2b_nhdsWithin {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g)
    (hcomp : IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f)) :
    Tendsto (uhpVolterraISmallImSup g) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_uhpVolterraISmallImSup_nhds_zero_iff g).mp (theorem2b hz₀ hg hcomp)

/-- Metric-compactness form of Theorem 2(b) for a linear operator representing $I_g$ on $\Pi_+$. -/
theorem theorem2b_metricallyCompact {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g : ℂ → ℂ} (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g)
    (L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace)
    (hL : ∀ f : HalfPlaneHardyTwoSpace,
      Set.EqOn (L f) (uhpVolterraI z₀ g f) UpperHalfPlane.upperHalfPlaneSet)
    (hcomp : IsMetricallyCompact (L : HalfPlaneHardyTwoSpace → HalfPlaneBlochSpace)) :
    Tendsto (uhpVolterraISmallImSup g) (𝓝 0) (𝓝 0) :=
  theorem2b hz₀ hg (isCompactHardyToBloch_iff_exists_metricallyCompact.mpr ⟨L, hL, hcomp⟩)

end Theorem2

/-! ### Repaired Compactness Characterization for $J_g$ and Theorem 3(b) -/

section Theorem3

/-- Sharp compactness characterization for $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ over arbitrary
holomorphic symbols $g \in H(\Pi_+)$: $J_g$ is compact if and only if both
$\lim_{r \to 0} \sup_{\mathrm{Im}\, z < r} (\mathrm{Im}\, z)^{1/2} |g'(z)| = 0$ and
$\lim_{R \to \infty} \sup_{\|z\| > R} (\mathrm{Im}\, z)^{1/2} |g'(z)| = 0$. -/
theorem theorem3a_repaired_general {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet) :
    IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f) ↔
      Tendsto (uhpVolterraJSmallImSup g) (𝓝 0) (𝓝 0) ∧
        Tendsto (uhpVolterraJLargeNormSup g) atTop (𝓝 0) :=
  isCompactHardyToBloch_uhpVolterraJ_iff hz₀ hg

/-- **Repaired Theorem 3(a)** (repairing `main.tex` lines 214--221; see `ErrataCounterexamples.lean`
for the counterexample $g(z) = \exp(i z)$ when decay at infinity is omitted): for $z_0 \in \Pi_+$
and $g \in H^\infty(\Pi_+)$, $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ is compact if and only if both
the small-imaginary condition near $\mathbb{R}$ and the large-modulus decay condition at $\infty$
hold. (Note that boundedness of $J_g$ and $g \in B_\infty(\Pi_+)$ follow automatically from these
hypotheses.) -/
theorem theorem3a_repaired {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) :
    IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f) ↔
      Tendsto (uhpVolterraJSmallImSup g) (𝓝 0) (𝓝 0) ∧
        Tendsto (uhpVolterraJLargeNormSup g) atTop (𝓝 0) :=
  theorem3a_repaired_general hz₀ hg.differentiableOn

/-- Right-hand limit (`r → 0⁺`) form of the repaired compactness characterization for $J_g$. -/
theorem theorem3a_repaired_nhdsWithin {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g : ℂ → ℂ} (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) :
    IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f) ↔
      Tendsto (uhpVolterraJSmallImSup g) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (uhpVolterraJLargeNormSup g) atTop (𝓝 0) :=
  isCompactHardyToBloch_uhpVolterraJ_iff_nhdsWithin hz₀ hg.differentiableOn

/-- Metric-compactness form of the repaired compactness characterization for $J_g$ when
$g \in H^\infty(\Pi_+)$. -/
theorem theorem3a_repaired_metricallyCompact {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g : ℂ → ℂ} (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) :
    (∃ L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace,
      (∀ f : HalfPlaneHardyTwoSpace,
        Set.EqOn (L f) (uhpVolterraJ z₀ g f) UpperHalfPlane.upperHalfPlaneSet) ∧
        IsMetricallyCompact (L : HalfPlaneHardyTwoSpace → HalfPlaneBlochSpace)) ↔
      Tendsto (uhpVolterraJSmallImSup g) (𝓝 0) (𝓝 0) ∧
        Tendsto (uhpVolterraJLargeNormSup g) atTop (𝓝 0) :=
  isCompactHardyToBloch_iff_exists_metricallyCompact.symm.trans (theorem3a_repaired hz₀ hg)

/-- Joint non-vacuity and nontriviality witness for the repaired Theorem 3(a): the rational symbol
$g(z) = (z + i)^{-1}$ belongs to $H^\infty(\Pi_+)$ and $B_\infty(\Pi_+)$, induces a bounded and
compact operator $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ for every $z_0 \in \Pi_+$, satisfies both
the small-imaginary and large-modulus vanishing conditions, and acts nontrivially on
`halfPlaneShiftFun 0`. -/
theorem theorem3a_repaired_nonvacuous_witness :
    Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet ∧
      IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet (fun z : ℂ ↦ (z + Complex.I)⁻¹) ∧
      IsBlochUHP (fun z : ℂ ↦ (z + Complex.I)⁻¹) ∧
      Tendsto (uhpVolterraJSmallImSup (fun z : ℂ ↦ (z + Complex.I)⁻¹)) (𝓝 0) (𝓝 0) ∧
      Tendsto (uhpVolterraJLargeNormSup (fun z : ℂ ↦ (z + Complex.I)⁻¹)) atTop (𝓝 0) ∧
      ∀ {z₀ : ℂ}, z₀ ∈ UpperHalfPlane.upperHalfPlaneSet →
        IsBoundedHardyToBloch
          (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ (fun z : ℂ ↦ (z + Complex.I)⁻¹) f) ∧
        IsCompactHardyToBloch
          (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ (fun z : ℂ ↦ (z + Complex.I)⁻¹) f) ∧
        halfPlaneBlochENorm
          (uhpVolterraJ z₀ (fun z : ℂ ↦ (z + Complex.I)⁻¹) (halfPlaneShiftFun 0)) ≠ 0 ∧
        ¬ Set.EqOn (uhpVolterraJ z₀ (fun z : ℂ ↦ (z + Complex.I)⁻¹) (halfPlaneShiftFun 0)) 0
          UpperHalfPlane.upperHalfPlaneSet := by
  refine ⟨show 0 < Complex.I.im by simp, isBoundedHolomorphicOn_inv_add_I,
    isBoundedHolomorphicOn_inv_add_I.isBlochUHP, tendsto_uhpVolterraJSmallImSup_inv_add_I,
    tendsto_uhpVolterraJLargeNormSup_inv_add_I, fun {z₀} hz₀ ↦ ?_⟩
  have hcomp := isCompactHardyToBloch_uhpVolterraJ_inv_add_I hz₀
  exact ⟨hcomp.isBoundedHardyToBloch, hcomp,
    halfPlaneBlochENorm_uhpVolterraJ_inv_add_I_shiftFun_ne_zero hz₀,
    not_eqOn_zero_uhpVolterraJ_inv_add_I_shiftFun hz₀⟩

/-- Compactness characterization for $I_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ over arbitrary
holomorphic symbols $g \in H(\Pi_+)$: the boundary-vanishing condition forces $g \equiv 0$ on
$\Pi_+$, hence compactness of $I_g$. -/
theorem theorem3b_general {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hlim : Tendsto (uhpVolterraISmallImSup g) (𝓝 0) (𝓝 0)) :
    IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f) :=
  (isCompactHardyToBloch_uhpVolterraI_tfae hz₀ hg).out 3 1 |>.mp
    ((tendsto_uhpVolterraISmallImSup_nhds_zero_iff g).mp hlim)

/-- **Theorem 3(b)** (`main.tex` lines 214--216, 223--226): for $z_0 \in \Pi_+$ and
$g \in H^\infty(\Pi_+)$, if
$\lim_{r \to 0} \sup_{\mathrm{Im}\, z < r,\, z \in \Pi_+} |g(z)| / (\mathrm{Im}\, z)^{1/2} = 0$,
then $I_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ is compact (and in fact $g \equiv 0$ on $\Pi_+$). -/
theorem theorem3b {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g)
    (hlim : Tendsto (uhpVolterraISmallImSup g) (𝓝 0) (𝓝 0)) :
    IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f) :=
  theorem3b_general hz₀ hg.differentiableOn hlim

/-- Full equivalence for compactness of $I_g$ when $g \in H^\infty(\Pi_+)$: compactness of $I_g$,
the small-imaginary condition, and identical vanishing of $g$ on $\Pi_+$ are equivalent. -/
theorem theorem3b_iff {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) :
    IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f) ↔
      Tendsto (uhpVolterraISmallImSup g) (𝓝 0) (𝓝 0) :=
  ⟨theorem2b hz₀ hg, theorem3b hz₀ hg⟩

/-- Metric-compactness form of Theorem 3(b) when $g \in H^\infty(\Pi_+)$. -/
theorem theorem3b_metricallyCompact {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g : ℂ → ℂ} (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g)
    (hlim : Tendsto (uhpVolterraISmallImSup g) (𝓝 0) (𝓝 0)) :
    ∃ L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace,
      (∀ f : HalfPlaneHardyTwoSpace,
        Set.EqOn (L f) (uhpVolterraI z₀ g f) UpperHalfPlane.upperHalfPlaneSet) ∧
        IsMetricallyCompact (L : HalfPlaneHardyTwoSpace → HalfPlaneBlochSpace) :=
  isCompactHardyToBloch_iff_exists_metricallyCompact.mp (theorem3b hz₀ hg hlim)

/-- Joint non-vacuity witness for Theorem 3(b): $g = 0$ satisfies every stated assumption of
Theorem 3(b) ($g \in H^\infty(\Pi_+)$, $J_g$ bounded, $g \in B_\infty(\Pi_+)$, and boundary
vanishing of $M_2$) as well as compactness of $I_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$. -/
theorem theorem3b_nonvacuous_witness :
    Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet ∧
      IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet (0 : ℂ → ℂ) ∧
      IsBlochUHP (0 : ℂ → ℂ) ∧
      Tendsto (uhpVolterraISmallImSup (0 : ℂ → ℂ)) (𝓝 0) (𝓝 0) ∧
      ∀ {z₀ : ℂ}, z₀ ∈ UpperHalfPlane.upperHalfPlaneSet →
        IsBoundedHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ (0 : ℂ → ℂ) f) ∧
        IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ (0 : ℂ → ℂ) f) := by
  have hg0 : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet (0 : ℂ → ℂ) :=
    isBoundedHolomorphicOn_zero UpperHalfPlane.upperHalfPlaneSet
  have hlim0 : Tendsto (uhpVolterraISmallImSup (0 : ℂ → ℂ)) (𝓝 0) (𝓝 0) :=
    (tendsto_uhpVolterraISmallImSup_nhds_zero_iff 0).mpr
      ((isCompactHardyToBloch_uhpVolterraI_tfae (show 0 < Complex.I.im by simp)
        hg0.differentiableOn).out 4 3 |>.mp fun _ _ ↦ rfl)
  refine ⟨show 0 < Complex.I.im by simp, hg0, isBlochUHP_zero, hlim0, fun {z₀} hz₀ ↦ ?_⟩
  have hJ0 : IsBoundedHardyToBloch
      (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ (0 : ℂ → ℂ) f) := by
    refine (isBoundedHardyToBloch_uhpVolterraJ_iff hz₀ hg0.differentiableOn).mpr ?_
    have hzero : uhpVolterraJWeightNorm (0 : ℂ → ℂ) = 0 := uhpVolterraJWeightNorm_zero
    rw [hzero]
    exact ENNReal.zero_lt_top
  exact ⟨hJ0, theorem3b hz₀ hg0 hlim0⟩

end Theorem3

end Papers.arxiv_1212_1526
