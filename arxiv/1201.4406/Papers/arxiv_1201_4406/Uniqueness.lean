module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, Ernie G. Kalnins,
   "Fundamental solution of the Laplacian in the hyperboloid model of hyperbolic geometry",
   arXiv:1201.4406 (v1), https://arxiv.org/abs/1201.4406. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Wave.HyperbolicMean
public import Papers.arxiv_1201_4406.HyperboloidGeometry
import PaperLib.Geometry.Riemannian.DomainPoisson
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_1201_4406.FundamentalSolution
import Papers.arxiv_1201_4406.HarmonicExtension
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Uniqueness of Fundamental Solution in Terms of Decay at Infinity

Section 4 (`\label{Uniquenessoffundamentalsolutionintermsofdecayatinfinity}`) of Howard S. Cohl
and Ernie G. Kalnins, *"Fundamental solution of the Laplacian in the hyperboloid model of
hyperbolic geometry"* (`arXiv:1201.4406v1`). All declarations in this module are proved under
standard Lean axioms.

## Main declarations

* `TendstoZeroAtInfDist`, `tendstoZeroAtInfDist_iff_cocompact`,
  `isSmoothFundamentalSolution_add_const_ne`: decay-at-infinity condition along geodesic distance,
  equivalence with the `cocompact` filter on `HyperboloidModel d R hR`, and non-uniqueness without
  decay (`H + c` remains a smooth fundamental solution).
* `hypSphericalMean_eq_of_laplaceBeltrami_eq_zero`,
  `hyperboloidSphericalMean_eq_of_laplaceBeltrami_eq_zero`: hyperbolic spherical mean value
  theorem for local `C²` harmonic functions on `HypSpace m` and `HyperboloidModel d R hR`.
* `eq_const_of_isPreconnected_of_isMaxOn_harmonic`,
  `eq_const_of_isPreconnected_of_isMinOn_harmonic`,
  `sSup_sInf_closure_eq_frontier_of_harmonic`,
  `eq_zero_of_laplaceBeltrami_eq_zero_of_tendstoZeroAtInfDist`: strong interior maximum and
  minimum principles, bounded-domain boundary extremum `sSup`/`sInf` theorem, and global
  compact-exhaustion vanishing theorem on `HyperboloidModel d R hR` (`1 ≤ d`).
* `exists_contMDiff_harmonic_extension_of_distributional`: local elliptic regularity / smooth
  harmonic extension across an isolated point singularity (`1 ≤ d`).
* `smoothFundamentalSolution_unique_of_tendsto_zero`: uniqueness of smooth fundamental solutions
  vanishing at infinity (`1 ≤ d`, `0 < R`).
* `not_exists_fundamentalSolution_tendstoZeroAtInfDist_dim_one`,
  `not_exists_smoothFundamentalSolution_tendstoZeroAtInfDist_dim_one`: non-existence of a
  vanishing-at-infinity fundamental solution in dimension `d = 1`.

## Source correspondence

* `arXiv:1201.4406v1` Section 4
  (`\label{Uniquenessoffundamentalsolutionintermsofdecayatinfinity}`):
  * Non-uniqueness by adding harmonic constants: `IsSmoothFundamentalSolution.add_const`,
    `isSmoothFundamentalSolution_add_const_ne`.
  * `\label{limitequationunique}`: `TendstoZeroAtInfDist`, `tendstoZeroAtInfDist_iff_cocompact`.
  * `\label{limitequationunique2}`, compact exhaustion and strong maximum/minimum principle:
    `eq_const_of_isPreconnected_of_isMaxOn_harmonic`, `sSup_sInf_closure_eq_frontier_of_harmonic`,
    `eq_zero_of_laplaceBeltrami_eq_zero_of_tendstoZeroAtInfDist`.
  * Local elliptic regularity across the pole:
    `exists_contMDiff_harmonic_extension_of_distributional`.
  * `\label{propuniquelaplace}`: `smoothFundamentalSolution_unique_of_tendsto_zero`.

## Formalization notes

* Dimension `d = 1` in `\label{propuniquelaplace}` (`fundhypA_arXiv.tex`, lines 1224–1240):
  uniqueness holds for all `1 ≤ d` vacuously at `d = 1`, because on the one-dimensional
  hyperboloid `H_R^1` (isometric to `ℝ`, parabolic) no distributional fundamental solution decays
  to `0` at infinity (`not_exists_fundamentalSolution_tendstoZeroAtInfDist_dim_one`).
-/

public section
open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open Real (sqrt cosh sinh arcosh arsinh)
open WithMetric (toWithMetric ofWithMetric ofWithMetric_injective ofWithMetric_toWithMetric)
open scoped ContDiff InnerProductSpace Laplacian Manifold Real
noncomputable section

namespace Papers.arxiv_1201_4406

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Sph(" d ")" => sphere (0 : EuclideanSpace ℝ (Fin d)) 1
local notation "HypM(" d ", " R ", " hR ")" => HyperboloidModel d R hR
local notation "μHyp(" m ")" => riemannianVolume (𝓡 (m + 1)) (HypSpace m)
local notation "μH(" d ", " R ", " hR ")" => riemannianVolume (𝓡 d) (HyperboloidModel d R hR)

/-! ### Part 1: Decay at Infinity, `cocompact` Equivalence, and Non-Uniqueness Without Decay -/

section DecayAndNonUniqueness

/-- Decay-at-infinity condition along geodesic distance `d(x, x') → ∞` on
`HyperboloidModel d R hR`. -/
def TendstoZeroAtInfDist {d : ℕ} {R : ℝ} (hR : 0 < R) (x' : HypM(d, R, hR))
    (f : HypM(d, R, hR) → ℝ) : Prop :=
  Tendsto f (Filter.comap (fun x ↦ hyperboloidDist hR x x') atTop) (𝓝 0)

/-- Characterization of `TendstoZeroAtInfDist`. -/
@[simp] theorem tendstoZeroAtInfDist_iff {d : ℕ} {R : ℝ} (hR : 0 < R) (x' : HypM(d, R, hR))
    (f : HypM(d, R, hR) → ℝ) : TendstoZeroAtInfDist hR x' f ↔
      Tendsto f (Filter.comap (fun x ↦ hyperboloidDist hR x x') atTop) (𝓝 0) := Iff.rfl

/-- Epsilon-ball characterization of `TendstoZeroAtInfDist`. -/
theorem tendstoZeroAtInfDist_iff_forall_lt {d : ℕ} {R : ℝ} (hR : 0 < R) (x' : HypM(d, R, hR))
    (f : HypM(d, R, hR) → ℝ) : TendstoZeroAtInfDist hR x' f ↔
      ∀ ε > 0, ∃ B : ℝ, ∀ x, B ≤ hyperboloidDist hR x x' → |f x| < ε := by
  rw [tendstoZeroAtInfDist_iff, Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ ?_
  simp only [Real.dist_eq, sub_zero, eventually_comap, eventually_atTop]
  exact ⟨fun ⟨B, hB⟩ ↦ ⟨B, fun x hx ↦ hB (hyperboloidDist hR x x') hx x rfl⟩,
    fun ⟨B, hB⟩ ↦ ⟨B, fun b hb x hbx ↦ hB x (hbx ▸ hb)⟩⟩

/-- Difference of two functions decaying to `0` at infinity decays to `0` at infinity. -/
theorem TendstoZeroAtInfDist.sub {d : ℕ} {R : ℝ} {hR : 0 < R} {x' : HypM(d, R, hR)}
    {f g : HypM(d, R, hR) → ℝ} (hf : TendstoZeroAtInfDist hR x' f)
    (hg : TendstoZeroAtInfDist hR x' g) : TendstoZeroAtInfDist hR x' (fun x ↦ f x - g x) := by
  rw [tendstoZeroAtInfDist_iff]; simpa only [sub_self] using Filter.Tendsto.sub hf hg

/-- Modifying a function at the single point `x'` preserves `TendstoZeroAtInfDist`. -/
theorem TendstoZeroAtInfDist.congr_ne {d : ℕ} {R : ℝ} {hR : 0 < R} {x' : HypM(d, R, hR)}
    {f g : HypM(d, R, hR) → ℝ} (hf : TendstoZeroAtInfDist hR x' f)
    (hfg : ∀ x ≠ x', g x = f x) : TendstoZeroAtInfDist hR x' g := by
  refine hf.congr' ?_
  change ∀ᶠ x in Filter.comap (fun x ↦ hyperboloidDist hR x x') atTop, f x = g x
  rw [eventually_comap, eventually_atTop]
  exact ⟨1, fun b hb x hbx ↦
    (hfg x fun h ↦ by have : (1 : ℝ) ≤ 0 := hb.trans (hbx ▸ by simp [h]); linarith).symm⟩

/-- Closed geodesic balls `{x | hyperboloidDist hR x x' ≤ B}` are compact in
`HyperboloidModel d R hR`. -/
theorem isCompact_closedBall_hyperboloidDist {d : ℕ} {R : ℝ} (hR : 0 < R)
    (x' : HypM(d, R, hR)) (B : ℝ) :
    IsCompact {x : HypM(d, R, hR) | hyperboloidDist hR x x' ≤ B} := by
  set B' := Real.sinh ((B + hyperboloidDist hR (hyperboloidOrigin d R hR) x') / R)
  have hsub : {x : HypM(d, R, hR) | hyperboloidDist hR x x' ≤ B} ⊆
      (WithMetric.homeomorph (hyperboloidRiemannianMetric d R hR)).symm ''
        closedBall (0 : Euc(d)) B' := by
    intro x hx
    refine ⟨x.ofWithMetric, mem_closedBall_zero_iff.mpr ?_, by
      rw [WithMetric.coe_homeomorph_symm, WithMetric.toWithMetric_ofWithMetric]⟩
    have htri := hyperboloidDist_triangle hR (hyperboloidOrigin d R hR) x' x
    rw [hyperboloidDist_origin_right, hyperboloidDist_comm hR x' x] at htri
    have hxB : hyperboloidDist hR x x' ≤ B := hx
    rw [← Real.sinh_arsinh ‖x.ofWithMetric‖]
    exact Real.sinh_le_sinh.mpr (by rw [le_div_iff₀ hR, mul_comm]; linarith)
  have hcomp : IsCompact ((WithMetric.homeomorph (hyperboloidRiemannianMetric d R hR)).symm ''
      closedBall (0 : Euc(d)) B') :=
    (isCompact_closedBall (0 : Euc(d)) B').image
      (WithMetric.homeomorph (hyperboloidRiemannianMetric d R hR)).symm.continuous
  have hdist_cont : Continuous (fun x : HypM(d, R, hR) ↦ hyperboloidDist hR x x') := by
    simp_rw [hyperboloidDist_comm hR _ x']; exact continuous_hyperboloidDist_right hR x'
  exact hcomp.of_isClosed_subset (isClosed_le hdist_cont continuous_const) hsub

/-- The `hyperboloidDist hR · x'` infinity filter equals `Filter.cocompact`. -/
theorem comap_hyperboloidDist_eq_cocompact {d : ℕ} {R : ℝ} (hR : 0 < R)
    (x' : HypM(d, R, hR)) :
    Filter.comap (fun x ↦ hyperboloidDist hR x x') atTop =
      Filter.cocompact HypM(d, R, hR) := by
  refine le_antisymm ?_ ?_
  · intro s hs
    obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
    rw [Filter.mem_comap]
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨Set.univ, Filter.univ_mem, fun _ _ ↦ hKs (by simp)⟩
    · have hcont : Continuous (fun x ↦ hyperboloidDist hR x x') := by
        simpa only [hyperboloidDist_comm] using continuous_hyperboloidDist_right hR x'
      obtain ⟨y, _, hy⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
      refine ⟨Ici (hyperboloidDist hR y x' + 1), Ici_mem_atTop _, fun x hx ↦ hKs fun hxK ↦ ?_⟩
      have hxy : hyperboloidDist hR x x' ≤ hyperboloidDist hR y x' := hy hxK
      simp only [mem_preimage, mem_Ici] at hx; linarith
  · intro s hs
    obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp hs
    obtain ⟨B, hB⟩ := Filter.mem_atTop_sets.mp ht
    exact Filter.mem_cocompact.mpr
      ⟨{x : HypM(d, R, hR) | hyperboloidDist hR x x' ≤ B},
        isCompact_closedBall_hyperboloidDist hR x' B, fun x hx ↦ hts (hB _ (not_le.mp hx).le)⟩

/-- Decay of `f` as `hyperboloidDist hR x x' → ∞` is equivalent to `Tendsto f cocompact (𝓝 0)`. -/
theorem tendstoZeroAtInfDist_iff_cocompact {d : ℕ} {R : ℝ} (hR : 0 < R)
    (x' : HypM(d, R, hR)) (f : HypM(d, R, hR) → ℝ) :
    TendstoZeroAtInfDist hR x' f ↔
      Tendsto f (Filter.cocompact HypM(d, R, hR)) (𝓝 0) := by
  rw [tendstoZeroAtInfDist_iff, comap_hyperboloidDist_eq_cocompact]

private lemma riemannianVolume_hypSpace_singleton (m : ℕ) (y₀ : HypSpace m) :
    μHyp(m) {y₀} = 0 := by
  have hemb : MeasurableEmbedding (WithMetric.ofWithMetric : HypSpace m → Euc(m + 1)) := by
    simpa only [WithMetric.coe_homeomorph] using
      (WithMetric.homeomorph (hypMetric m)).measurableEmbedding
  have h1 : μHyp(m) {y₀} = (Measure.map WithMetric.ofWithMetric μHyp(m)) {y₀.ofWithMetric} := by
    rw [hemb.map_apply]; congr 1; ext z; simp [WithMetric.ofWithMetric_injective.eq_iff]
  rw [h1, map_ofWithMetric_riemannianVolume_hypSpace]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton y₀.ofWithMetric)

private lemma riemannianVolume_hyperboloidModel_singleton {d : ℕ} (hd : 1 ≤ d) {R : ℝ}
    (hR : 0 < R) (x' : HypM(d, R, hR)) : μH(d, R, hR) {x'} = 0 := by
  have hemb : MeasurableEmbedding (toHypSpace hd hR) := by
    simpa using (toHypSpace hd hR).toHomeomorph.measurableEmbedding
  have h1 : μH(d, R, hR) {x'} =
      (Measure.map (toHypSpace hd hR) μH(d, R, hR)) {toHypSpace hd hR x'} := by
    rw [hemb.map_apply]; congr 1; ext z; simp
  rw [h1, riemannianVolume_hyperboloidModel_eq, smul_apply,
    riemannianVolume_hypSpace_singleton, smul_zero]

/-- Adding any real constant `c` to a smooth fundamental solution yields another smooth
fundamental solution. -/
theorem IsSmoothFundamentalSolution.add_const {d : ℕ} {R : ℝ} {hR : 0 < R}
    {H : HyperboloidOffDiag d R hR → ℝ} (hH : IsSmoothFundamentalSolution hR H) (c : ℝ) :
    IsSmoothFundamentalSolution hR (fun p ↦ H p + c) := by
  rw [isSmoothFundamentalSolution_iff] at hH ⊢
  refine ⟨?_, fun x' ↦ ?_⟩
  · have hcont : ContMDiffOn ((𝓡 d).prod (𝓡 d)) 𝓘(ℝ) ∞
        (fun q ↦ extendByZeroDiagProd H q + c) {p | p.1 ≠ p.2} := hH.1.add contMDiffOn_const
    refine hcont.congr fun q hq ↦ ?_
    rw [extendByZeroDiagProd_mk, extendByZeroDiag_of_ne _ hq,
      extendByZeroDiagProd_mk, extendByZeroDiag_of_ne _ hq]
  · by_cases hd : 1 ≤ d
    · have hae : extendByZeroDiag (fun p ↦ H p + c) x' =ᵐ[μH(d, R, hR)]
          fun x ↦ extendByZeroDiag H x' x + c := by
        have hnull : ({x'} : Set (HypM(d, R, hR)))ᶜ ∈ ae μH(d, R, hR) := by
          rw [mem_ae_iff, compl_compl]; exact riemannianVolume_hyperboloidModel_singleton hd hR x'
        filter_upwards [hnull] with x hx; simp [extendByZeroDiag_of_ne _ hx]
      have hadd := isFundamentalSolutionAt_iff.mp
        ((hH.2 x').add_harmonic contMDiff_const (fun x ↦ laplaceBeltrami_const _ c x))
      refine isFundamentalSolutionAt_iff.mpr ⟨hadd.1.congr hae.symm, fun φ hφ hφc ↦ ?_⟩
      rw [← hadd.2 φ hφ hφc]
      refine integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
    · obtain rfl : d = 0 := by omega
      have heq : extendByZeroDiag (fun p ↦ H p + c) x' = extendByZeroDiag H x' := by
        funext x; obtain rfl : x = x' := ofWithMetric_injective (Subsingleton.elim _ _); simp
      rw [heq]; exact hH.2 x'

/-- Without decay at infinity, smooth fundamental solutions on `HyperboloidModel d R hR`
(`1 ≤ d`) are non-unique: shifting by `c ≠ 0` produces a distinct smooth fundamental solution. -/
theorem isSmoothFundamentalSolution_add_const_ne {d : ℕ} (hd : 1 ≤ d) {R : ℝ} {hR : 0 < R}
    {H : HyperboloidOffDiag d R hR → ℝ} (hH : IsSmoothFundamentalSolution hR H)
    {c : ℝ} (hc : c ≠ 0) :
    IsSmoothFundamentalSolution hR (fun p ↦ H p + c) ∧ (fun p ↦ H p + c) ≠ H := by
  refine ⟨hH.add_const c, fun heq ↦ hc ?_⟩
  let x₀ := hyperboloidOrigin d R hR
  let x₁ : HypM(d, R, hR) := toWithMetric _ (EuclideanSpace.single ⟨0, hd⟩ 1)
  have hne : x₁ ≠ x₀ := fun h ↦ by
    have h0 := congrArg (fun x : HypM(d, R, hR) ↦ x.ofWithMetric ⟨0, hd⟩) h
    simp [x₀, x₁] at h0
  have hpt := congrFun heq ⟨(x₁, x₀), hne⟩; linarith

end DecayAndNonUniqueness

/-! ### Part 2: Hyperbolic Spherical Mean Value Theorem, Maximum Principles, and Exhaustion -/

section MeanValueAndMaxPrinciple

private lemma noncompactSpace_hyperboloidModel {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    NoncompactSpace HypM(d, R, hR) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial Euc(d) := inferInstance
  have : NoncompactSpace Euc(d) := inferInstance
  exact (WithMetric.homeomorph
    (hyperboloidRiemannianMetric d R hR)).symm.isClosedEmbedding.noncompactSpace

private lemma frontier_nonempty_of_isOpen_of_isCompact_closure {d : ℕ} (hd : 1 ≤ d) {R : ℝ}
    (hR : 0 < R) {Ω : Set (HypM(d, R, hR))} (hΩne : Ω.Nonempty) (hΩopen : IsOpen Ω)
    (hΩbd : IsCompact (closure Ω)) : (frontier Ω).Nonempty := by
  by_contra hfr; rw [not_nonempty_iff_eq_empty] at hfr
  have hclopen : IsClopen Ω :=
    ⟨isClosed_of_closure_subset fun x hx ↦ by
      by_contra hxΩ
      have hmem : x ∈ frontier Ω := ⟨hx, by rwa [hΩopen.interior_eq]⟩
      rw [hfr] at hmem; exact hmem, hΩopen⟩
  rcases isClopen_iff.mp hclopen with hΩe | hΩu
  · exact hΩne.ne_empty hΩe
  · exact (noncompactSpace_hyperboloidModel hd hR).noncompact_univ
      (by simpa only [hΩu, closure_univ] using hΩbd)

/-- **Hyperbolic spherical mean value theorem** on `HypSpace m`: if `u` is `C²` and harmonic on
the open geodesic ball `{y | hypDist p y < B}`, then `hypSphericalMean u r p = u p` for
all `r ∈ Icc 0 r₀` (`0 ≤ r₀ < B`). -/
theorem hypSphericalMean_eq_of_laplaceBeltrami_eq_zero {m : ℕ} {p : HypSpace m} {B r₀ : ℝ}
    (hr₀0 : 0 ≤ r₀) (hr₀B : r₀ < B) {u : HypSpace m → ℝ}
    (hu : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ) 2 u {y | hypDist p y < B})
    (hharm : ∀ y, hypDist p y < B → laplaceBeltrami (𝓡 (m + 1)) u y = 0) :
    ∀ r ∈ Icc 0 r₀, hypSphericalMean u r p = u p := by
  rcases eq_or_lt_of_le hr₀0 with rfl | hr₀
  · intro r hr
    obtain rfl : r = 0 := by simpa using hr
    exact hypSphericalMean_zero_radius u p
  set r₁ := (r₀ + B) / 2; set r₂ := (r₁ + B) / 2
  have hr₁ : r₀ < r₁ := by dsimp [r₁]; linarith
  have hr₁₂ : r₁ < r₂ := by dsimp [r₂, r₁]; linarith
  have hr₂B : r₂ < B := by dsimp [r₂, r₁]; linarith
  let b : ContDiffBump (0 : ℝ) := ⟨r₁, r₂, by dsimp [r₁]; linarith, hr₁₂⟩
  let ũ : HypSpace m → ℝ := fun y ↦ b (hypDist p y) * u y
  have hχ : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ (fun y ↦ b (hypDist p y)) := fun y ↦ by
    by_cases hy : hypDist p y < r₁
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage (continuous_hypDist_right p)).mem_nhds hy]
        with z (hz : hypDist p z < r₁)
      exact b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
        (by rw [Real.norm_of_nonneg (hypDist_nonneg p z)]; exact hz.le))
    · exact b.contDiff.contDiffAt.contMDiffAt.comp y
        (contMDiffAt_hypDist_right (fun h ↦ hy (by simpa [h] using b.rIn_pos)))
  have hũ : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 ũ := fun y ↦ by
    by_cases hy : hypDist p y < B
    · exact (hχ.of_le (by simp)).contMDiffAt.mul
        (hu.contMDiffAt ((isOpen_Iio.preimage (continuous_hypDist_right p)).mem_nhds hy))
    · have hy2 : r₂ < hypDist p y := lt_of_lt_of_le hr₂B (not_lt.mp hy)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage (continuous_hypDist_right p)).mem_nhds hy2]
        with z (hz : r₂ < hypDist p z)
      have hz0 : b (hypDist p z) = 0 := b.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hypDist_nonneg p z)]; exact hz.le)
      simp [ũ, hz0]
  have hũ_harm : ∀ y, hypDist p y < r₁ → laplaceBeltrami (𝓡 (m + 1)) ũ y = 0 := fun y hy ↦ by
    have hev : ũ =ᶠ[𝓝 y] u := by
      filter_upwards [(isOpen_Iio.preimage (continuous_hypDist_right p)).mem_nhds hy]
        with z (hz : hypDist p z < r₁)
      have hone : b (hypDist p z) = 1 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
        (by rw [Real.norm_of_nonneg (hypDist_nonneg p z)]; exact hz.le))
      simp [ũ, hone]
    rw [laplaceBeltrami_congr_of_eventuallyEq hev hũ.contMDiffAt
      (hu.contMDiffAt ((isOpen_Iio.preimage (continuous_hypDist_right p)).mem_nhds
        (hy.trans (hr₁₂.trans hr₂B)))), hharm y (hy.trans (hr₁₂.trans hr₂B))]
  set M : ℝ → ℝ := fun s ↦ hypSphericalMean ũ s p
  set g : ℝ → ℝ := fun s ↦ Real.sinh s ^ m * deriv M s
  have hM_deriv : ∀ s, HasDerivAt M (hypRadialDerivMean ũ s p) s := fun s ↦
    hasDerivAt_hypSphericalMean (hũ.of_le (by simp)) s p
  have hg_deriv : ∀ s ∈ Icc 0 r₀, HasDerivAt g 0 s := fun s hs ↦ by
    have h0 : hypSphericalMean (laplaceBeltrami (𝓡 (m + 1)) ũ) s p = 0 := by
      simp only [hypSphericalMean_def]
      have hpt : ∀ θ : LorentzGroup.HypSphere m,
          laplaceBeltrami (𝓡 (m + 1)) ũ
            (LorentzGroup.boostTo p.ofWithMetric • toWithMetric (hypMetric m)
              (Real.sinh s • (θ : Euc(m + 1)))) = 0 := fun θ ↦ by
        refine hũ_harm _ ?_
        rw [← hypPolarOrigin_def, ← hypPolarAt_def, hypDist_hypPolarAt hs.1]
        exact hs.2.trans_lt hr₁
      simp [hpt]
    simpa only [h0, mul_zero] using hasDerivAt_sinh_pow_mul_deriv_hypSphericalMean hũ p s
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_sinh_pow_mul_deriv_hypSphericalMean hũ p s).continuousAt
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs ↦ (hg_deriv s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hg_deriv s (Ioo_subset_Icc_self hs)).deriv)
  have hc_clos : EqOn g (fun _ ↦ c) (Icc 0 r₀) := by
    rw [← closure_Ioo hr₀.ne]; exact Set.EqOn.closure hc hg_cont continuous_const
  have hg0 : g 0 = 0 := by
    rcases m with _ | m'
    · dsimp [g, M]
      rw [pow_zero, one_mul, deriv_hypSphericalMean_zero (hM_deriv 0).differentiableAt]
    · simp [g]
  have hc0 : c = 0 := (hc_clos ⟨le_rfl, hr₀.le⟩).symm.trans hg0
  have hM0 : ∀ s ∈ Ioo 0 r₀, deriv M s = 0 := fun s hs ↦
    ((hc_clos (Ioo_subset_Icc_self hs)).trans hc0 |> mul_eq_zero.mp).resolve_left
      (pow_ne_zero m (Real.sinh_pos_iff.mpr hs.1).ne')
  obtain ⟨cM, hcM⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s _ ↦ (hM_deriv s).differentiableAt.differentiableWithinAt) hM0
  have hM_cont : Continuous M :=
    (contMDiff_hypSphericalMean hũ).continuous.comp (continuous_id.prodMk continuous_const)
  have hcM_clos : EqOn M (fun _ ↦ cM) (Icc 0 r₀) := by
    rw [← closure_Ioo hr₀.ne]; exact Set.EqOn.closure hcM hM_cont continuous_const
  have hũp : ũ p = u p := by
    have hone : b (hypDist p p) = 1 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
      (by rw [hypDist_self, norm_zero]; exact b.rIn_pos.le))
    rw [hypDist_self] at hone; simp [ũ, hone]
  intro r hr
  have hMr : M r = u p :=
    (hcM_clos hr).trans ((hcM_clos ⟨le_rfl, hr₀.le⟩).symm.trans
      ((hypSphericalMean_zero_radius ũ p).trans hũp))
  rw [← hMr]; simp only [M, hypSphericalMean_def]; congr 1; funext θ
  have hone : b (hypDist p (hypPolarAt p r θ)) = 1 := by
    rw [hypDist_hypPolarAt hr.1]
    exact b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
      (by rw [Real.norm_of_nonneg hr.1]; exact hr.2.trans hr₁.le))
  rw [← hypPolarOrigin_def, ← hypPolarAt_def]; simp [ũ, hone]

private lemma measurePreserving_coordSphereHomeomorph (d : ℕ) (hd : 1 ≤ d) :
    MeasurePreserving (coordSphereHomeomorph d hd) (volume : Measure (Euc(d))).toSphere
      (volume : Measure (Euc((d - 1) + 1))).toSphere := by
  refine ⟨(coordSphereHomeomorph d hd).measurable, ?_⟩
  have h1 := (coordFinEquiv d hd).map_toSphere (volume : Measure (Euc(d)))
  have h2 : (volume : Measure (Euc(d))).map (coordFinEquiv d hd) = volume :=
    (coordFinEquiv d hd).measurePreserving.map_eq
  have hfun : ⇑(coordSphereHomeomorph d hd) =
      Subtype.map (coordFinEquiv d hd) (fun x hx ↦ by simpa using hx) := by
    funext u; exact Subtype.ext (coe_coordSphereHomeomorph d hd u)
  exact h2 ▸ hfun ▸ h1

/-- **Hyperbolic spherical mean value theorem** on `HyperboloidModel d R hR` (`1 ≤ d`). -/
theorem hyperboloidSphericalMean_eq_of_laplaceBeltrami_eq_zero {d : ℕ} (hd : 1 ≤ d) {R : ℝ}
    (hR : 0 < R) {p : HypM(d, R, hR)} {B r₀ : ℝ} (hr₀0 : 0 ≤ r₀) (hr₀B : r₀ < B)
    {u : HypM(d, R, hR) → ℝ}
    (hu : ContMDiffOn (𝓡 d) 𝓘(ℝ) 2 u {y | hyperboloidDist hR p y < B})
    (hharm : ∀ y, hyperboloidDist hR p y < B → laplaceBeltrami (𝓡 d) u y = 0) :
    ∀ r ∈ Icc 0 r₀,
      ⨍ θ : Sph(d), u (hyperboloidPolarAt hd hR p (r / R) θ)
        ∂(volume : Measure (Euc(d))).toSphere = u p := by
  let p' := toHypSpace hd hR p
  let u' : HypSpace (d - 1) → ℝ := u ∘ (toHypSpace hd hR).symm
  have himg : (toHypSpace hd hR).symm ⁻¹' {y | hyperboloidDist hR p y < B} =
      {z | hypDist p' z < B / R} := by
    ext z; simp [p', hyperboloidDist_eq_mul_hypDist hR hd, mul_comm R, ← lt_div_iff₀ hR]
  have hu' : ContMDiffOn (𝓡 ((d - 1) + 1)) 𝓘(ℝ) 2 u' {z | hypDist p' z < B / R} := by
    rw [← himg]
    exact hu.comp ((toHypSpace hd hR).symm.contMDiff.contMDiffOn.of_le (by simp)) fun _ h ↦ h
  have hharm' : ∀ z, hypDist p' z < B / R → laplaceBeltrami (𝓡 ((d - 1) + 1)) u' z = 0 := by
    intro z hz
    have hdz : hyperboloidDist hR p ((toHypSpace hd hR).symm z) < B := by
      rw [hyperboloidDist_eq_mul_hypDist hR hd, (toHypSpace hd hR).apply_symm_apply]
      exact (lt_div_iff₀' hR).mp hz
    have hlap := laplaceBeltrami_hyperboloidModel_at hd hR
      (hu.contMDiffAt ((isOpen_Iio.preimage (continuous_hyperboloidDist_right hR p)).mem_nhds hdz))
    rw [hharm _ hdz, (toHypSpace hd hR).apply_symm_apply] at hlap
    exact (mul_eq_zero.mp hlap.symm).resolve_left (pow_ne_zero 2 (inv_ne_zero hR.ne'))
  have hmean := hypSphericalMean_eq_of_laplaceBeltrami_eq_zero
    (div_nonneg hr₀0 hR.le) (div_lt_div_of_pos_right hr₀B hR) hu' hharm'
  intro r hr
  have hmv := hmean (r / R) ⟨div_nonneg hr.1 hR.le, div_le_div_of_nonneg_right hr.2 hR.le⟩
  have hmp := measurePreserving_coordSphereHomeomorph d hd
  have hmass : (volume : Measure (Euc(d))).toSphere.real univ =
      (volume : Measure (Euc((d - 1) + 1))).toSphere.real univ := by
    rw [measureReal_def, measureReal_def, ← hmp.map_eq,
      Measure.map_apply hmp.measurable MeasurableSet.univ, preimage_univ]
  have hint : ∫ θ : Sph(d), u (hyperboloidPolarAt hd hR p (r / R) θ)
        ∂(volume : Measure (Euc(d))).toSphere =
      ∫ θ : Sph((d - 1) + 1), u' (hypPolarAt p' (r / R) θ)
        ∂(volume : Measure (Euc((d - 1) + 1))).toSphere := by
    simpa only [hyperboloidPolarAt_def, u', p', Function.comp_apply] using
      hmp.integral_comp (coordSphereHomeomorph d hd).measurableEmbedding
        (fun θ ↦ u ((toHypSpace hd hR).symm (hypPolarAt p' (r / R) θ)))
  rw [average_eq, hmass, hint, smul_eq_mul]
  simpa only [hypSphericalMean_def, average_eq, smul_eq_mul, ← hypPolarOrigin_def,
    ← hypPolarAt_def, u', p', Function.comp_apply, (toHypSpace hd hR).symm_apply_apply] using hmv

/-- **Strong interior maximum principle** on `HyperboloidModel d R hR` (`1 ≤ d`): a `C²` harmonic
function on a connected open set `Ω` that attains a maximum on `Ω` is constant on `Ω`. -/
theorem eq_const_of_isPreconnected_of_isMaxOn_harmonic {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    {Ω : Set (HypM(d, R, hR))} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {u : HypM(d, R, hR) → ℝ} (hu : ContMDiffOn (𝓡 d) 𝓘(ℝ) 2 u Ω)
    (hharm : ∀ x ∈ Ω, laplaceBeltrami (𝓡 d) u x = 0) {x₀ : HypM(d, R, hR)} (hx₀ : x₀ ∈ Ω)
    (hmax : IsMaxOn u Ω x₀) : ∀ x ∈ Ω, u x = u x₀ :=
  eq_const_of_isPreconnected_of_le_of_laplaceBeltrami_nonneg
    (by rw [finrank_euclideanSpace_fin]; exact hd) hΩ hconn hu (fun x hx ↦ hmax hx)
    (fun x hx ↦ (hharm x hx).ge) ⟨x₀, hx₀, rfl⟩

/-- **Strong interior minimum principle** on `HyperboloidModel d R hR` (`1 ≤ d`): a `C²` harmonic
function on a connected open set `Ω` that attains a minimum on `Ω` is constant on `Ω`. -/
theorem eq_const_of_isPreconnected_of_isMinOn_harmonic {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    {Ω : Set (HypM(d, R, hR))} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {u : HypM(d, R, hR) → ℝ} (hu : ContMDiffOn (𝓡 d) 𝓘(ℝ) 2 u Ω)
    (hharm : ∀ x ∈ Ω, laplaceBeltrami (𝓡 d) u x = 0) {x₀ : HypM(d, R, hR)} (hx₀ : x₀ ∈ Ω)
    (hmin : IsMinOn u Ω x₀) : ∀ x ∈ Ω, u x = u x₀ := by
  have hdim : 1 ≤ Module.finrank ℝ Euc(d) := by rw [finrank_euclideanSpace_fin]; exact hd
  have hzero := eq_zero_of_isPreconnected_of_nonneg_of_laplaceBeltrami_le hdim hΩ hconn
    (hu.sub contMDiffOn_const) (fun x hx ↦ sub_nonneg.mpr (hmin hx)) (fun x hx ↦ by
      rw [laplaceBeltrami_sub_at hdim (hu.contMDiffAt (hΩ.mem_nhds hx)) contMDiffAt_const,
        laplaceBeltrami_const, sub_zero, hharm x hx]) ⟨x₀, hx₀, sub_self _⟩
  exact fun x hx ↦ eq_of_sub_eq_zero (hzero x hx)

/-- Boundedness of `WithMetric.ofWithMetric '' Ω` in `ℝᵈ` implies compactness of `closure Ω`. -/
theorem isCompact_closure_of_isBounded_image {d : ℕ} {R : ℝ} {hR : 0 < R}
    {Ω : Set (HypM(d, R, hR))} (hbd : Bornology.IsBounded (ofWithMetric '' Ω)) :
    IsCompact (closure Ω) := by
  obtain ⟨B, hB⟩ := hbd.subset_closedBall (0 : Euc(d))
  have hK : IsCompact ((WithMetric.homeomorph (hyperboloidRiemannianMetric d R hR)).symm ''
      closedBall (0 : Euc(d)) B) :=
    (isCompact_closedBall (0 : Euc(d)) B).image
      (WithMetric.homeomorph (hyperboloidRiemannianMetric d R hR)).symm.continuous
  have hsub : Ω ⊆ (WithMetric.homeomorph (hyperboloidRiemannianMetric d R hR)).symm ''
      closedBall (0 : Euc(d)) B := fun x hx ↦
    ⟨x.ofWithMetric, hB ⟨x, hx, rfl⟩, by
      rw [WithMetric.coe_homeomorph_symm, WithMetric.toWithMetric_ofWithMetric]⟩
  exact hK.of_isClosed_subset isClosed_closure (hK.isClosed.closure_subset_iff.mpr hsub)

/-- **Bounded-domain boundary maximum and minimum principle** on `HyperboloidModel d R hR`
(`1 ≤ d`): for any nonempty bounded open domain `Ω` and `u` continuous on `closure Ω`, `C²` on `Ω`,
and harmonic on `Ω`, both `sSup` and `sInf` on `closure Ω` coincide with those on `frontier Ω`. -/
theorem sSup_sInf_closure_eq_frontier_of_harmonic {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    {Ω : Set (HypM(d, R, hR))} (hΩne : Ω.Nonempty) (hΩopen : IsOpen Ω)
    (hΩbd : IsCompact (closure Ω)) {u : HypM(d, R, hR) → ℝ} (hcont : ContinuousOn u (closure Ω))
    (hu : ContMDiffOn (𝓡 d) 𝓘(ℝ) 2 u Ω) (hharm : ∀ x ∈ Ω, laplaceBeltrami (𝓡 d) u x = 0) :
    sSup (u '' closure Ω) = sSup (u '' frontier Ω) ∧
      sInf (u '' closure Ω) = sInf (u '' frontier Ω) := by
  have hdim : 1 ≤ Module.finrank ℝ Euc(d) := by rw [finrank_euclideanSpace_fin]; exact hd
  have hnc : NoncompactSpace HypM(d, R, hR) := noncompactSpace_hyperboloidModel hd hR
  have hcomp : ∀ x ∈ interior Ω, ¬ connectedComponent x ⊆ interior Ω := fun x _ hsub ↦
    hnc.noncompact_univ <| hΩbd.of_isClosed_subset isClosed_univ <|
      ((isPreconnected_univ.subset_connectedComponent (mem_univ x)).trans hsub).trans
        (interior_subset.trans subset_closure)
  have hfr_ne := frontier_nonempty_of_isOpen_of_isCompact_closure hd hR hΩne hΩopen hΩbd
  have hbdy_img : IsCompact (u '' frontier Ω) :=
    (hΩbd.of_isClosed_subset isClosed_frontier frontier_subset_closure).image_of_continuousOn
      (hcont.mono frontier_subset_closure)
  have hcl_img : IsCompact (u '' closure Ω) := hΩbd.image_of_continuousOn hcont
  set M := sSup (u '' frontier Ω); set m := sInf (u '' frontier Ω)
  have hle_M : ∀ x ∈ closure Ω, u x ≤ M := fun x hx ↦ by
    have hnonpos := nonpos_of_laplaceBeltrami_nonneg_of_frontier_nonpos_closure hdim hΩbd hcomp
      (f := fun y ↦ u y - M) (hcont.sub continuousOn_const)
      (by rw [hΩopen.interior_eq]; exact hu.sub contMDiffOn_const)
      (fun y hy ↦ by
        rw [hΩopen.interior_eq] at hy
        rw [laplaceBeltrami_sub_at hdim (hu.contMDiffAt (hΩopen.mem_nhds hy)) contMDiffAt_const,
          laplaceBeltrami_const, sub_zero, hharm y hy])
      (fun y hy ↦ sub_nonpos.mpr (le_csSup hbdy_img.bddAbove ⟨y, hy, rfl⟩)) x hx
    linarith
  have hm_le : ∀ x ∈ closure Ω, m ≤ u x := fun x hx ↦ by
    have hnonpos := nonpos_of_laplaceBeltrami_nonneg_of_frontier_nonpos_closure hdim hΩbd hcomp
      (f := fun y ↦ m - u y) (continuousOn_const.sub hcont)
      (by rw [hΩopen.interior_eq]; exact contMDiffOn_const.sub hu)
      (fun y hy ↦ by
        rw [hΩopen.interior_eq] at hy
        rw [laplaceBeltrami_sub_at hdim contMDiffAt_const (hu.contMDiffAt (hΩopen.mem_nhds hy)),
          laplaceBeltrami_const, zero_sub, hharm y hy, neg_zero])
      (fun y hy ↦ sub_nonpos.mpr (csInf_le hbdy_img.bddBelow ⟨y, hy, rfl⟩)) x hx
    linarith
  refine ⟨le_antisymm (csSup_le ((hΩne.mono subset_closure).image u) fun _ ⟨x, hx, hy⟩ ↦
        hy ▸ hle_M x hx)
      (csSup_le_csSup hcl_img.bddAbove (hfr_ne.image u) (image_mono frontier_subset_closure)),
    le_antisymm (csInf_le_csInf hcl_img.bddBelow (hfr_ne.image u)
        (image_mono frontier_subset_closure))
      (le_csInf ((hΩne.mono subset_closure).image u) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hm_le x hx)⟩

/-- **Compact-exhaustion global vanishing theorem** on `HyperboloidModel d R hR` (`1 ≤ d`):
any `C²` harmonic function decaying to `0` at infinity vanishes identically. -/
theorem eq_zero_of_laplaceBeltrami_eq_zero_of_tendstoZeroAtInfDist {d : ℕ} (hd : 1 ≤ d) {R : ℝ}
    (hR : 0 < R) (x' : HypM(d, R, hR)) {ĥ : HypM(d, R, hR) → ℝ}
    (hĥ : ContMDiff (𝓡 d) 𝓘(ℝ) 2 ĥ) (hharm : ∀ x, laplaceBeltrami (𝓡 d) ĥ x = 0)
    (hdec : TendstoZeroAtInfDist hR x' ĥ) : ∀ x, ĥ x = 0 := by
  intro x; by_contra hne
  set ε : ℝ := |ĥ x| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr hne)
  obtain ⟨B, hB⟩ := (tendstoZeroAtInfDist_iff_forall_lt hR x' ĥ).mp hdec ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (max (hyperboloidDist hR x x') B)
  let Ω : Set (HypM(d, R, hR)) := {y | hyperboloidDist hR y x' < (k + 1 : ℝ)}
  have hdist_cont : Continuous (fun y : HypM(d, R, hR) ↦ hyperboloidDist hR y x') := by
    simp_rw [hyperboloidDist_comm hR _ x']; exact continuous_hyperboloidDist_right hR x'
  have hΩopen : IsOpen Ω := isOpen_Iio.preimage hdist_cont
  have hxΩ : x ∈ Ω := (le_max_left _ _).trans_lt (hk.trans (lt_add_one (k : ℝ)))
  have hx'Ω : x' ∈ Ω := by
    change hyperboloidDist hR x' x' < (k + 1 : ℝ)
    rw [hyperboloidDist_self]; positivity
  have hΩbd : IsCompact (closure Ω) :=
    (isCompact_closedBall_hyperboloidDist hR x' (k + 1)).of_isClosed_subset isClosed_closure
      ((isClosed_le hdist_cont continuous_const).closure_subset_iff.mpr
        fun y (hy : hyperboloidDist hR y x' < (k + 1 : ℝ)) ↦ hy.le)
  have ⟨hsSup, hsInf⟩ := sSup_sInf_closure_eq_frontier_of_harmonic hd hR ⟨x', hx'Ω⟩ hΩopen hΩbd
    hĥ.continuous.continuousOn hĥ.contMDiffOn fun y _ ↦ hharm y
  have hfr_ne := frontier_nonempty_of_isOpen_of_isCompact_closure hd hR ⟨x', hx'Ω⟩ hΩopen hΩbd
  have hbdy_le : ∀ y ∈ frontier Ω, |ĥ y| ≤ ε := fun y hy ↦ (hB y <|
    ((le_max_right _ _).trans_lt hk).le.trans <| (le_add_of_nonneg_right zero_le_one).trans <|
      by_contra fun hlt ↦ hy.2 (by rw [hΩopen.interior_eq]; exact not_le.mp hlt)).le
  have hcl_img : IsCompact (ĥ '' closure Ω) := hΩbd.image_of_continuousOn hĥ.continuous.continuousOn
  have hx_le : ĥ x ≤ ε := (le_csSup hcl_img.bddAbove ⟨x, subset_closure hxΩ, rfl⟩).trans
    (hsSup.symm ▸ csSup_le (hfr_ne.image ĥ) fun _ ⟨y, hy, h⟩ ↦ h ▸ (abs_le.mp (hbdy_le y hy)).2)
  have hle_x : -ε ≤ ĥ x := (le_csInf (hfr_ne.image ĥ)
    fun _ ⟨y, hy, h⟩ ↦ h ▸ (abs_le.mp (hbdy_le y hy)).1).trans
      (hsInf ▸ csInf_le hcl_img.bddBelow ⟨x, subset_closure hxΩ, rfl⟩)
  have habs : |ĥ x| ≤ |ĥ x| / 2 := abs_le.mpr ⟨hle_x, hx_le⟩
  linarith [abs_pos.mpr hne]

end MeanValueAndMaxPrinciple

/-! ### Part 3: Local Elliptic Regularity / Smooth Harmonic Extension Across a Point -/

section HarmonicExtension

/-- **Local elliptic regularity on `HyperboloidModel d R hR` (`1 ≤ d`):** any function `h`
that is `C^∞` on `H_R^d \ {x'}`, locally integrable on `H_R^d`, and distributionally harmonic
everywhere on `H_R^d` admits a global `C^∞` harmonic extension `ĥ : H_R^d → ℝ` agreeing with
`h` away from `x'`. -/
theorem exists_contMDiff_harmonic_extension_of_distributional {d : ℕ} (hd : 1 ≤ d) {R : ℝ}
    (hR : 0 < R) (x' : HypM(d, R, hR)) {h : HypM(d, R, hR) → ℝ}
    (hh : ContMDiffOn (𝓡 d) 𝓘(ℝ) ∞ h {x | x ≠ x'})
    (hh_loc : LocallyIntegrable h μH(d, R, hR))
    (hh_dist : ∀ φ : HypM(d, R, hR) → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      ∫ x, laplaceBeltrami (𝓡 d) φ x * h x ∂μH(d, R, hR) = 0) :
    ∃ ĥ : HypM(d, R, hR) → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ ĥ ∧
      (∀ x, laplaceBeltrami (𝓡 d) ĥ x = 0) ∧ (∀ x ≠ x', ĥ x = h x) := by
  let Φ := toHypSpace hd hR
  let y₀ : HypSpace (d - 1) := Φ x'
  let w : HypSpace (d - 1) → ℝ := h ∘ Φ.symm
  have hw : ContMDiffOn (𝓡 ((d - 1) + 1)) 𝓘(ℝ) ∞ w {y | y ≠ y₀} := by
    refine hh.comp Φ.symm.contMDiff.contMDiffOn fun y (hy : y ≠ y₀) heq ↦ hy ?_
    exact (Φ.apply_symm_apply y).symm.trans (congrArg Φ heq)
  have hw_loc : LocallyIntegrable w μHyp(d - 1) :=
    (locallyIntegrable_hyperboloidModel_iff_hypSpace hd hR h).mp hh_loc
  have hw_dist : ∀ ψ : HypSpace (d - 1) → ℝ, ContMDiff (𝓡 ((d - 1) + 1)) 𝓘(ℝ) ∞ ψ →
      HasCompactSupport ψ →
      ∫ y, laplaceBeltrami (𝓡 ((d - 1) + 1)) ψ y * w y ∂μHyp(d - 1) = 0 := fun ψ hψ hψc ↦ by
    let φ : HypM(d, R, hR) → ℝ := ψ ∘ Φ
    have hφ : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ := hψ.comp Φ.contMDiff
    have hφc : HasCompactSupport φ := hψc.comp_homeomorph Φ.toHomeomorph
    have h0 := hh_dist φ hφ hφc
    rw [integral_hyperboloidModel_eq_hypSpace hd hR] at h0
    have heq : (fun y ↦ laplaceBeltrami (𝓡 d) φ (Φ.symm y) * h (Φ.symm y)) = fun y ↦
        R⁻¹ ^ 2 * (laplaceBeltrami (𝓡 ((d - 1) + 1)) ψ y * w y) := funext fun y ↦ by
      have hlap := laplaceBeltrami_hyperboloidModel_eq hd hR (hφ.of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
        (Φ.symm y)
      have hcomp : φ ∘ Φ.symm = ψ := funext fun z ↦ by simp [φ, Φ.apply_symm_apply]
      rw [hlap, Φ.apply_symm_apply, hcomp]; dsimp [w]; ring
    rw [heq, integral_const_mul] at h0
    have hRd : R ^ d ≠ 0 := pow_ne_zero d hR.ne'
    have hRinv : R⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hR.ne')
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hRd)).resolve_left hRinv
  obtain ⟨wExt, hw_cd, hw_harm, hw_eq⟩ :=
    exists_contMDiff_harmonic_extension_hypSpace y₀ hw hw_loc hw_dist
  refine ⟨wExt ∘ Φ, hw_cd.comp Φ.contMDiff, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hlap := laplaceBeltrami_hyperboloidModel_eq hd hR
      ((hw_cd.comp Φ.contMDiff).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)) x
    have hcomp : (wExt ∘ Φ) ∘ Φ.symm = wExt := funext fun z ↦ by simp [Φ.apply_symm_apply]
    rw [hlap, hcomp, hw_harm, mul_zero]
  · change wExt (Φ x) = h x
    rw [hw_eq (Φ x) (Φ.injective.ne hx)]
    change h (Φ.symm (Φ x)) = h x
    rw [Φ.symm_apply_apply]

/-- **Uniqueness of vanishing fundamental solutions** (Section 4, `\label{propuniquelaplace}`):
for all `1 ≤ d` and `0 < R`, any two smooth fundamental solutions on `H_R^d` satisfying
`TendstoZeroAtInfDist` coincide everywhere on `HyperboloidOffDiag d R hR`. (At `d = 1` this holds
vacuously by `not_exists_smoothFundamentalSolution_tendstoZeroAtInfDist_dim_one`; for `2 ≤ d`,
`hyperboloidGreenKernel` witnesses existence.) -/
theorem smoothFundamentalSolution_unique_of_tendsto_zero {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    {H₁ H₂ : HyperboloidOffDiag d R hR → ℝ}
    (hH₁ : IsSmoothFundamentalSolution hR H₁) (hH₂ : IsSmoothFundamentalSolution hR H₂)
    (hd₁ : ∀ x', TendstoZeroAtInfDist hR x' (extendByZeroDiag H₁ x'))
    (hd₂ : ∀ x', TendstoZeroAtInfDist hR x' (extendByZeroDiag H₂ x')) :
    H₁ = H₂ := by
  ext ⟨⟨x, x'⟩, hne⟩
  let h : HypM(d, R, hR) → ℝ := fun z ↦ extendByZeroDiag H₁ x' z - extendByZeroDiag H₂ x' z
  have hh_sm : ContMDiffOn (𝓡 d) 𝓘(ℝ) ∞ h {z | z ≠ x'} := by
    have hp : ContMDiffOn (𝓡 d) ((𝓡 d).prod (𝓡 d)) ∞
        (fun z : HypM(d, R, hR) ↦ (z, x')) {z | z ≠ x'} :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    have hm : ∀ z ∈ ({z : HypM(d, R, hR) | z ≠ x'} : Set _),
        (z, x') ∈ {p : HypM(d, R, hR) × HypM(d, R, hR) | p.1 ≠ p.2} := fun _ hz ↦ hz
    refine (((isSmoothFundamentalSolution_iff.mp hH₁).1.comp hp hm).sub
      ((isSmoothFundamentalSolution_iff.mp hH₂).1.comp hp hm)).congr fun z _ ↦ ?_
    simp [h]
  have hh_loc : LocallyIntegrable h μH(d, R, hR) :=
    (isFundamentalSolutionAt_iff.mp ((isSmoothFundamentalSolution_iff.mp hH₁).2 x')).1.sub
      (isFundamentalSolutionAt_iff.mp ((isSmoothFundamentalSolution_iff.mp hH₂).2 x')).1
  have hh_dist : ∀ φ : HypM(d, R, hR) → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      ∫ z, laplaceBeltrami (𝓡 d) φ z * h z ∂μH(d, R, hR) = 0 := fun φ hφ hφc ↦
    ((isSmoothFundamentalSolution_iff.mp hH₁).2 x').integral_laplaceBeltrami_mul_sub_eq_zero
      ((isSmoothFundamentalSolution_iff.mp hH₂).2 x') hφ hφc
  obtain ⟨ĥ, hĥ_cd, hĥ_harm, hĥ_eq⟩ :=
    exists_contMDiff_harmonic_extension_of_distributional hd hR x' hh_sm hh_loc hh_dist
  have h0 := eq_zero_of_laplaceBeltrami_eq_zero_of_tendstoZeroAtInfDist hd hR x'
    (hĥ_cd.of_le (by simp)) hĥ_harm (((hd₁ x').sub (hd₂ x')).congr_ne hĥ_eq) x
  have hx_eq := hĥ_eq x hne
  dsimp only [h] at hx_eq
  rw [extendByZeroDiag_of_ne _ hne, extendByZeroDiag_of_ne _ hne] at hx_eq
  linarith

end HarmonicExtension

/-! ### Part 4: Dimension `d = 1` Parabolicity Non-Existence -/

section DimOneNonExistence

private def euc1Iso : ℝ ≃ₗᵢ[ℝ] Euc(1) where
  toFun a := EuclideanSpace.single 0 a
  invFun v := v 0
  map_add' a b := by ext i; fin_cases i; simp
  map_smul' c a := by ext i; fin_cases i; simp
  left_inv a := by simp
  right_inv v := by ext i; fin_cases i; simp
  norm_map' a := by
    change ‖EuclideanSpace.single (0 : Fin 1) a‖ = ‖a‖
    rw [PiLp.norm_single]

private def arcToHyp (s : ℝ) : HypSpace 0 :=
  toWithMetric (hypMetric 0) (euc1Iso (Real.sinh s))

private def hypToArc (y : HypSpace 0) : ℝ := Real.arsinh (euc1Iso.symm y.ofWithMetric)

private lemma hypToArc_arcToHyp (s : ℝ) : hypToArc (arcToHyp s) = s := by
  simp [hypToArc, arcToHyp, Real.arsinh_sinh]

private lemma arcToHyp_hypToArc (y : HypSpace 0) : arcToHyp (hypToArc y) = y :=
  ofWithMetric_injective (by simp [arcToHyp, hypToArc, Real.sinh_arsinh])

private def arcToHypHomeo : ℝ ≃ₜ HypSpace 0 where
  toFun := arcToHyp
  invFun := hypToArc
  left_inv := hypToArc_arcToHyp
  right_inv := arcToHyp_hypToArc
  continuous_toFun := WithMetric.continuous_toWithMetric.comp
    (euc1Iso.continuous.comp Real.continuous_sinh)
  continuous_invFun := Real.continuous_arsinh.comp
    (euc1Iso.symm.continuous.comp WithMetric.continuous_ofWithMetric)

private lemma contMDiff_arcToHyp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ arcToHyp :=
  WithMetric.contMDiff_toWithMetric.comp
    (euc1Iso.toContinuousLinearEquiv.contDiff.comp Real.contDiff_sinh).contMDiff

private lemma contMDiff_hypToArc : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ hypToArc :=
  (Real.contDiff_arsinh.comp euc1Iso.symm.toContinuousLinearEquiv.contDiff).contMDiff.comp
    WithMetric.contMDiff_ofWithMetric

private def arcToHypDiffeo : Diffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ (HypSpace 0) ∞ where
  toEquiv := arcToHypHomeo.toEquiv
  contMDiff_toFun := contMDiff_arcToHyp
  contMDiff_invFun := contMDiff_hypToArc

private def arcToHypIso : RiemannianIsometry 𝓘(ℝ, ℝ) (𝓡 1) ℝ (HypSpace 0) where
  toDiffeomorph := arcToHypDiffeo
  inner_mfderiv' s u v := by
    let u₀ : ℝ := u
    let v₀ : ℝ := v
    let φ : ℝ → Euc(1) := ⇑euc1Iso ∘ Real.sinh
    have hφ : HasFDerivAt φ ((1 : ℝ →L[ℝ] ℝ).smulRight (euc1Iso (Real.cosh s))) s :=
      (euc1Iso.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        s (Real.hasDerivAt_sinh s)).hasFDerivAt
    have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (toWithMetric (hypMetric 0) ∘ φ) s =
        (mfderiv (𝓡 1) (𝓡 1) (toWithMetric (hypMetric 0)) (φ s)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) φ s) :=
      mfderiv_comp s ((WithMetric.contMDiff_toWithMetric (k := 1)).mdifferentiable one_ne_zero _)
        hφ.differentiableAt.mdifferentiableAt
    have hmf_φ : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) φ s =
        (1 : ℝ →L[ℝ] ℝ).smulRight (euc1Iso (Real.cosh s)) := by
      rw [mfderiv_eq_fderiv]; exact hφ.fderiv
    have hvec : ∀ w : TangentSpace 𝓘(ℝ, ℝ) s,
        (mfderiv (𝓡 1) (𝓡 1) ofWithMetric ((toWithMetric (hypMetric 0) ∘ φ) s)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (toWithMetric (hypMetric 0) ∘ φ) s w) : Euc(1)) =
          (show ℝ from w) • euc1Iso (Real.cosh s) := fun w ↦ by
      rw [WithMetric.mfderiv_ofWithMetric_apply]
      change (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (toWithMetric (hypMetric 0) ∘ φ) s w : Euc(1)) = _
      rw [hcomp, ContinuousLinearMap.comp_apply, WithMetric.mfderiv_toWithMetric_apply, hmf_φ]
      rfl
    have hcoe : (⇑arcToHypDiffeo : ℝ → HypSpace 0) = toWithMetric (hypMetric 0) ∘ φ := rfl
    rw [show ⟪u, v⟫_ℝ = u₀ * v₀ by change v₀ * u₀ = u₀ * v₀; ring]
    change inner ℝ (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (⇑arcToHypDiffeo) s u)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (⇑arcToHypDiffeo) s v) = u₀ * v₀
    rw [hcoe, WithMetric.inner_def]
    change (hypMetric 0).inner (φ s)
      (mfderiv (𝓡 1) (𝓡 1) ofWithMetric ((toWithMetric (hypMetric 0) ∘ φ) s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (toWithMetric (hypMetric 0) ∘ φ) s u))
      (mfderiv (𝓡 1) (𝓡 1) ofWithMetric ((toWithMetric (hypMetric 0) ∘ φ) s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (toWithMetric (hypMetric 0) ∘ φ) s v)) = u₀ * v₀
    refine (congrArg₂ (fun a b : Euc(1) ↦ (hypMetric 0).inner (φ s) a b)
      (hvec u) (hvec v)).trans ?_
    rw [hypMetric_inner]
    have hnorm : ‖φ s‖ ^ 2 = Real.sinh s ^ 2 := by simp [φ, sq_abs]
    have hin1 : ∀ a b : ℝ, ⟪a • euc1Iso (Real.cosh s), b • euc1Iso (Real.cosh s)⟫_ℝ =
        a * b * Real.cosh s ^ 2 := fun a b ↦ by
      rw [inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map]; simp [sq]; ring
    have hin2 : ∀ a : ℝ, ⟪φ s, a • euc1Iso (Real.cosh s)⟫_ℝ = a * Real.sinh s * Real.cosh s :=
      fun a ↦ by
        rw [inner_smul_right]; dsimp [φ]
        rw [LinearIsometryEquiv.inner_map_map]; simp; ring
    change ⟪u₀ • euc1Iso (Real.cosh s), v₀ • euc1Iso (Real.cosh s)⟫_ℝ -
      ⟪φ s, u₀ • euc1Iso (Real.cosh s)⟫_ℝ * ⟪φ s, v₀ • euc1Iso (Real.cosh s)⟫_ℝ /
        (1 + ‖φ s‖ ^ 2) = u₀ * v₀
    rw [hin1, hin2, hin2, hnorm, show 1 + Real.sinh s ^ 2 = Real.cosh s ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq s]]
    have hpos : (Real.cosh s) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos s).ne'
    field_simp [hpos]
    linear_combination u₀ * v₀ * Real.cosh_sq_sub_sinh_sq s

private lemma integral_hypSpace_zero_eq_arc (f : HypSpace 0 → ℝ) :
    ∫ y, f y ∂μHyp(0) = ∫ s : ℝ, f (arcToHyp s) := by
  have hemb : MeasurableEmbedding (WithMetric.ofWithMetric : HypSpace 0 → Euc(1)) := by
    simpa only [WithMetric.coe_homeomorph] using
      (WithMetric.homeomorph (hypMetric 0)).measurableEmbedding
  have h1 : ∫ y, f y ∂μHyp(0) =
      ∫ v : Euc(1), f (toWithMetric (hypMetric 0) v) ∂Measure.map ofWithMetric μHyp(0) := by
    rw [hemb.integral_map]
  have hm : Measurable fun v : Euc(1) ↦ ENNReal.ofReal (hypTime v)⁻¹ :=
    Measurable.ennreal_ofReal
      (contDiff_hypTime.continuous.inv₀ fun v ↦ (hypTime_pos v).ne').measurable
  rw [h1, map_ofWithMetric_riemannianVolume_hypSpace,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← euc1Iso.measurePreserving.integral_comp euc1Iso.toHomeomorph.measurableEmbedding]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (f := Real.sinh) (f' := Real.cosh) (fun s _ ↦ (Real.hasDerivAt_sinh s).hasDerivWithinAt)
    Real.sinh_injective.injOn (fun t : ℝ ↦
      (ENNReal.ofReal (hypTime (euc1Iso t))⁻¹).toReal • f (toWithMetric (hypMetric 0) (euc1Iso t)))
  have hsurj : Real.sinh '' (univ : Set ℝ) = univ :=
    Set.ext fun t ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨Real.arsinh t, trivial, Real.sinh_arsinh t⟩⟩
  rw [hsurj, Measure.restrict_univ] at hchg
  refine hchg.trans (integral_congr_ae (Eventually.of_forall fun s ↦ ?_))
  have htime : hypTime (euc1Iso (Real.sinh s)) = Real.cosh s := by
    rw [hypTime_def, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs, ← Real.cosh_sq',
      Real.sqrt_sq (Real.cosh_pos s).le]
  dsimp only
  rw [htime, abs_of_pos (Real.cosh_pos s),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.cosh_pos s).le), smul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (Real.cosh_pos s).ne', one_mul]
  rfl

private lemma laplaceBeltrami_arcToHyp_comp {ψ : HypSpace 0 → ℝ}
    (hψ : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ ψ) (s : ℝ) :
    laplaceBeltrami (𝓡 1) ψ (arcToHyp s) = deriv (deriv (ψ ∘ arcToHyp)) s := by
  have hiso := arcToHypIso.laplaceBeltrami_comp (x := s)
    ((hψ.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contMDiffAt)
  have hcoe : ⇑arcToHypIso = arcToHyp := rfl
  rw [hcoe] at hiso
  have hcd : ContDiff ℝ 2 (ψ ∘ arcToHyp) :=
    contMDiff_iff_contDiff.mp ((hψ.comp contMDiff_arcToHyp).of_le (by simp))
  rw [← hiso, laplaceBeltrami_eq_laplacian hcd s,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real,
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]

private lemma ae_affine_of_integral_deriv_deriv_mul_eq_zero {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrable f volume)
    (hf_dist : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ t : ℝ, deriv (deriv φ) t * f t = 0) :
    ∃ a b : ℝ, f =ᵐ[volume] fun t ↦ a * t + b := by
  let b₀ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb₀_supp : ∀ {t : ℝ}, 1 ≤ |t| → b₀ t = 0 := fun ht ↦
    b₀.zero_of_le_dist (by simpa [Real.dist_eq] using ht)
  have hI₀_pos : 0 < ∫ t in (-2 : ℝ)..2, b₀ t :=
    intervalIntegral.integral_pos (by norm_num) b₀.continuous.continuousOn
      (fun t _ ↦ b₀.nonneg' t)
      ⟨0, ⟨by norm_num, by norm_num⟩,
        by rw [b₀.one_of_mem_closedBall (by simp; norm_num)]; norm_num⟩
  let I₀ : ℝ := ∫ t : ℝ, b₀ t
  have hI₀_eq : I₀ = ∫ t in (-2 : ℝ)..2, b₀ t := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h | h
      · exact hb₀_supp (by rw [abs_of_nonpos (by linarith)]; linarith)
      · exact hb₀_supp (by rw [abs_of_pos (by linarith)]; linarith)).symm
  have hI₀_ne : I₀ ≠ 0 := (hI₀_eq ▸ hI₀_pos).ne'
  let ψ₀ : ℝ → ℝ := fun t ↦ I₀⁻¹ * b₀ t
  have hψ₀_cd : ContDiff ℝ ∞ ψ₀ := contDiff_const.mul b₀.contDiff
  have hψ₀_hc : HasCompactSupport ψ₀ := b₀.hasCompactSupport.comp_left (mul_zero I₀⁻¹)
  have hψ₀_supp : ∀ {t : ℝ}, 1 ≤ |t| → ψ₀ t = 0 := fun ht ↦ by simp [ψ₀, hb₀_supp ht]
  have hψ₀_int : ∫ t : ℝ, ψ₀ t = 1 := by
    change ∫ t : ℝ, I₀⁻¹ * b₀ t = 1; rw [integral_const_mul, inv_mul_cancel₀ hI₀_ne]
  let ψ₁ : ℝ → ℝ := fun t ↦ -deriv ψ₀ t
  have hψ₁_cd : ContDiff ℝ ∞ ψ₁ := (contDiff_infty_iff_deriv.mp hψ₀_cd).2.neg
  have hψ₁_supp : ∀ {t : ℝ}, 1 < |t| → ψ₁ t = 0 := fun {t} ht ↦ by
    have hev : ψ₀ =ᶠ[𝓝 t] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s
        (hs : 1 < |s|)
      exact hψ₀_supp hs.le
    simp [ψ₁, hev.deriv_eq]
  have hψ₁_hc : HasCompactSupport ψ₁ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ₁) <| closure_minimal (fun t ht ↦ by
      have hle : |t| ≤ 1 := by_contra fun hgt ↦ ht (hψ₁_supp (not_le.mp hgt))
      exact abs_le.mp hle) isClosed_Icc
  have hψ₀_d : ∀ t, HasDerivAt ψ₀ (deriv ψ₀ t) t := fun t ↦
    (hψ₀_cd.differentiable (by simp) t).hasDerivAt
  have hψ₁_int : ∫ t : ℝ, ψ₁ t = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-2 : ℝ) 2) fun t ht ↦ by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h | h
      · exact hψ₁_supp (by rw [abs_of_nonpos (by linarith)]; linarith)
      · exact hψ₁_supp (by rw [abs_of_pos (by linarith)]; linarith)]
    rw [← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    have hd : ∀ t ∈ uIcc (-2 : ℝ) 2, HasDerivAt (fun s ↦ -ψ₀ s) (ψ₁ t) t := fun t _ ↦
      (hψ₀_d t).neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hψ₁_cd.continuous.intervalIntegrable (-2) 2)]
    rw [hψ₀_supp (by norm_num), hψ₀_supp (by norm_num)]; simp
  have hψ₁_mom : ∫ t : ℝ, t * ψ₁ t = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-2 : ℝ) 2) fun t ht ↦ by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
      have hgt : 1 < |t| := by
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [hψ₁_supp hgt]]
    rw [← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ -s * ψ₀ s) (f' := fun s ↦ -ψ₀ s + s * ψ₁ s) (a := -2) (b := 2)
      (fun t _ ↦ by
        have h := ((hasDerivAt_id' t).neg.mul (hψ₀_d t))
        refine h.congr_deriv ?_; simp [ψ₁])
      ((hψ₀_cd.continuous.neg.add (continuous_id.mul hψ₁_cd.continuous)).intervalIntegrable _ _)
    rw [hψ₀_supp (by norm_num), hψ₀_supp (by norm_num)] at hsum
    have hint_ψ₀ : ∫ t in (-2 : ℝ)..2, ψ₀ t = 1 := by
      rw [← hψ₀_int, intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h
        · exact hψ₀_supp (by rw [abs_of_nonpos (by linarith)]; linarith)
        · exact hψ₀_supp (by rw [abs_of_pos (by linarith)]; linarith)
    have hsplit : (∫ y in (-2 : ℝ)..2, -ψ₀ y + y * ψ₁ y) =
        (∫ y in (-2 : ℝ)..2, -ψ₀ y) + ∫ y in (-2 : ℝ)..2, y * ψ₁ y :=
      intervalIntegral.integral_add (f := fun y ↦ -ψ₀ y) (g := fun y ↦ y * ψ₁ y)
        (hψ₀_cd.continuous.neg.intervalIntegrable (-2) 2)
        ((continuous_id.mul hψ₁_cd.continuous).intervalIntegrable (-2) 2)
    rw [hsplit, intervalIntegral.integral_neg, hint_ψ₀] at hsum
    linarith
  let m₁ : ℝ := ∫ t : ℝ, t * ψ₀ t
  let a : ℝ := ∫ t : ℝ, ψ₁ t * f t
  let b : ℝ := (∫ t : ℝ, ψ₀ t * f t) - m₁ * a
  refine ⟨a, b, ?_⟩
  have hae : ∀ᵐ t ∂volume, t ∈ (univ : Set ℝ) → (f - fun t : ℝ ↦ a * t + b) t = 0 := by
    refine isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (LocallyIntegrable.locallyIntegrableOn (hf_loc.sub
        (show Continuous (fun t : ℝ ↦ a * t + b) by fun_prop).locallyIntegrable) univ)
      fun η hη hηc _ ↦ ?_
    let c₀ : ℝ := ∫ t : ℝ, η t
    let c₁ : ℝ := ∫ t : ℝ, t * η t
    let d₁ : ℝ := c₁ - c₀ * m₁
    let η' : ℝ → ℝ := fun t ↦ η t - c₀ * ψ₀ t - d₁ * ψ₁ t
    have hη'_cd : ContDiff ℝ ∞ η' :=
      (hη.sub (contDiff_const.mul hψ₀_cd)).sub (contDiff_const.mul hψ₁_cd)
    obtain ⟨Rη, hRη⟩ := hηc.isBounded.subset_closedBall (0 : ℝ)
    let M : ℝ := max Rη 1 + 1
    have hM1 : 1 < M := by linarith [le_max_right Rη 1]
    have hM_supp : ∀ {t : ℝ}, M ≤ |t| → η t = 0 ∧ ψ₀ t = 0 ∧ ψ₁ t = 0 ∧ η' t = 0 :=
      fun {t} ht ↦ by
        have hη0 : η t = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
          have hle : |t| ≤ Rη := by simpa [Real.dist_0_eq_abs] using mem_closedBall.mp (hRη h)
          linarith [le_max_left Rη 1]
        have h1lt : 1 < |t| := hM1.trans_le ht
        have h0 := hψ₀_supp h1lt.le
        have h1 := hψ₁_supp h1lt
        exact ⟨hη0, h0, h1, by simp [η', hη0, h0, h1]⟩
    have hψ₀_int_f : Integrable (fun t ↦ ψ₀ t * f t) :=
      hf_loc.integrable_smul_left_of_hasCompactSupport hψ₀_cd.continuous hψ₀_hc
    have hψ₁_int_f : Integrable (fun t ↦ ψ₁ t * f t) :=
      hf_loc.integrable_smul_left_of_hasCompactSupport hψ₁_cd.continuous hψ₁_hc
    have hη_int_f : Integrable (fun t ↦ η t * f t) :=
      hf_loc.integrable_smul_left_of_hasCompactSupport hη.continuous hηc
    have hη_int_1 : Integrable η := hη.continuous.integrable_of_hasCompactSupport hηc
    have hη_int_t : Integrable (fun t : ℝ ↦ t * η t) :=
      (continuous_id.mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left
    have hψ₀_int_1 : Integrable ψ₀ := hψ₀_cd.continuous.integrable_of_hasCompactSupport hψ₀_hc
    have hψ₀_int_t : Integrable (fun t : ℝ ↦ t * ψ₀ t) :=
      (continuous_id.mul hψ₀_cd.continuous).integrable_of_hasCompactSupport hψ₀_hc.mul_left
    have hψ₁_int_1 : Integrable ψ₁ := hψ₁_cd.continuous.integrable_of_hasCompactSupport hψ₁_hc
    have hψ₁_int_t : Integrable (fun t : ℝ ↦ t * ψ₁ t) :=
      (continuous_id.mul hψ₁_cd.continuous).integrable_of_hasCompactSupport hψ₁_hc.mul_left
    have hη'_int : ∫ t : ℝ, η' t = 0 := by
      change ∫ t : ℝ, (η t - c₀ * ψ₀ t - d₁ * ψ₁ t) = 0
      rw [integral_sub (f := fun t ↦ η t - c₀ * ψ₀ t) (g := fun t ↦ d₁ * ψ₁ t)
          (hη_int_1.sub (hψ₀_int_1.const_mul c₀)) (hψ₁_int_1.const_mul d₁),
        integral_sub (f := η) (g := fun t ↦ c₀ * ψ₀ t)
          hη_int_1 (hψ₀_int_1.const_mul c₀),
        integral_const_mul (r := c₀) (f := ψ₀),
        integral_const_mul (r := d₁) (f := ψ₁), hψ₀_int, hψ₁_int]
      dsimp [c₀]; ring
    have hη'_mom : ∫ t : ℝ, t * η' t = 0 := by
      have heq : (fun t : ℝ ↦ t * η' t) =
          fun t ↦ t * η t - c₀ * (t * ψ₀ t) - d₁ * (t * ψ₁ t) := funext fun t ↦ by dsimp [η']; ring
      rw [heq,
        integral_sub (f := fun t ↦ t * η t - c₀ * (t * ψ₀ t)) (g := fun t ↦ d₁ * (t * ψ₁ t))
          (hη_int_t.sub (hψ₀_int_t.const_mul c₀)) (hψ₁_int_t.const_mul d₁),
        integral_sub (f := fun t ↦ t * η t) (g := fun t ↦ c₀ * (t * ψ₀ t))
          hη_int_t (hψ₀_int_t.const_mul c₀),
        integral_const_mul (r := c₀) (f := fun t ↦ t * ψ₀ t),
        integral_const_mul (r := d₁) (f := fun t ↦ t * ψ₁ t), hψ₁_mom]
      dsimp [c₁, d₁, m₁]; ring
    let φ₁ : ℝ → ℝ := fun t ↦ ∫ u in (-M)..t, η' u
    let φ : ℝ → ℝ := fun t ↦ ∫ u in (-M)..t, φ₁ u
    have hφ₁_d : ∀ t, HasDerivAt φ₁ (η' t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hη'_cd.continuous.intervalIntegrable (-M) t)
        (hη'_cd.continuous.stronglyMeasurableAtFilter _ _) hη'_cd.continuous.continuousAt
    have hφ₁_cd : ContDiff ℝ ∞ φ₁ := contDiff_infty_iff_deriv.mpr
      ⟨fun t ↦ (hφ₁_d t).differentiableAt,
        by simpa only [show deriv φ₁ = η' from funext fun t ↦ (hφ₁_d t).deriv] using hη'_cd⟩
    have hφ_d : ∀ t, HasDerivAt φ (φ₁ t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hφ₁_cd.continuous.intervalIntegrable (-M) t)
        (hφ₁_cd.continuous.stronglyMeasurableAtFilter _ _) hφ₁_cd.continuous.continuousAt
    have hφ_cd : ContDiff ℝ ∞ φ := contDiff_infty_iff_deriv.mpr
      ⟨fun t ↦ (hφ_d t).differentiableAt,
        by simpa only [show deriv φ = φ₁ from funext fun t ↦ (hφ_d t).deriv] using hφ₁_cd⟩
    have hη'_Icc : ∫ u in (-M)..M, η' u = 0 := by
      rw [← hη'_int, intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h
        · exact (hM_supp (by rw [abs_of_nonpos (by linarith)]; linarith)).2.2.2
        · exact (hM_supp (by rw [abs_of_pos (by linarith)]; linarith)).2.2.2
    have hη'_tIcc : ∫ u in (-M)..M, u * η' u = 0 := by
      rw [← hη'_mom, intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
        have hM : M ≤ |t| := by
          rcases ht with h | h
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [(hM_supp hM).2.2.2]
    have hφ₁_le : ∀ {t : ℝ}, t ≤ -M → φ₁ t = 0 := fun {t} ht ↦ by
      dsimp [φ₁]; rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
      refine neg_eq_zero.mpr (setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_)
      have hM : M ≤ |u| := by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]
      exact (hM_supp hM).2.2.2
    have hφ₁_ge : ∀ {t : ℝ}, M ≤ t → φ₁ t = 0 := fun {t} ht ↦ by
      dsimp [φ₁]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hη'_cd.continuous.intervalIntegrable (-M) M) (hη'_cd.continuous.intervalIntegrable M t),
        hη'_Icc, zero_add, intervalIntegral.integral_of_le ht]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
        (hM_supp (by rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.1])).2.2.2
    have hφ₁_Icc : ∫ u in (-M)..M, φ₁ u = 0 := by
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ (u - M) * φ₁ u) (f' := fun u ↦ φ₁ u + (u - M) * η' u) (a := -M) (b := M)
        (fun u _ ↦ by
          have h := ((hasDerivAt_id' u).sub_const M).mul (hφ₁_d u)
          exact h.congr_deriv (by simp))
        ((hφ₁_cd.continuous.add ((continuous_id.sub continuous_const).mul
          hη'_cd.continuous)).intervalIntegrable _ _)
      rw [hφ₁_le le_rfl, sub_self, zero_mul, mul_zero, sub_zero] at hsub
      have h1 : (∫ u in (-M)..M, φ₁ u + (u - M) * η' u) =
          (∫ u in (-M)..M, φ₁ u) +
            ((∫ u in (-M)..M, u * η' u) - M * ∫ u in (-M)..M, η' u) := by
        have hi1 : IntervalIntegrable (fun u ↦ u * η' u) volume (-M) M :=
          (continuous_id.mul hη'_cd.continuous).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun u ↦ M * η' u) volume (-M) M :=
          (continuous_const.mul hη'_cd.continuous).intervalIntegrable _ _
        have heq : (fun u : ℝ ↦ φ₁ u + (u - M) * η' u) =
            fun u ↦ φ₁ u + (u * η' u - M * η' u) := funext fun _ ↦ by ring
        rw [heq, intervalIntegral.integral_add (f := φ₁) (g := fun u ↦ u * η' u - M * η' u)
            (hφ₁_cd.continuous.intervalIntegrable (-M) M) (hi1.sub hi2),
          intervalIntegral.integral_sub (f := fun u ↦ u * η' u) (g := fun u ↦ M * η' u) hi1 hi2,
          intervalIntegral.integral_const_mul]
      rw [h1, hη'_Icc, hη'_tIcc] at hsub
      linarith
    have hφ_hc : HasCompactSupport φ :=
      (isCompact_Icc (a := -M) (b := M)).of_isClosed_subset (isClosed_tsupport φ) <|
        closure_minimal (fun t ht ↦ by
        by_contra hnot
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        apply ht
        rcases hnot with hlt | hgt
        · dsimp [φ]; rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hlt.le]
          exact neg_eq_zero.mpr (setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
            hφ₁_le (by linarith [hu.2]))
        · dsimp [φ]
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hφ₁_cd.continuous.intervalIntegrable (-M) M)
            (hφ₁_cd.continuous.intervalIntegrable M t),
            hφ₁_Icc, zero_add, intervalIntegral.integral_of_le hgt.le]
          exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hφ₁_ge hu.1.le) isClosed_Icc
    have hdist := hf_dist φ hφ_cd hφ_hc
    have hd2 : deriv (deriv φ) = η' := by
      have hd1 : deriv φ = φ₁ := funext fun t ↦ (hφ_d t).deriv
      rw [hd1]; exact funext fun t ↦ (hφ₁_d t).deriv
    rw [hd2] at hdist
    have hsplit_int : ∫ t : ℝ, η' t * f t =
        (∫ t : ℝ, η t * f t) - c₀ * (∫ t : ℝ, ψ₀ t * f t) - d₁ * (∫ t : ℝ, ψ₁ t * f t) := by
      have hsplit_f : (fun t : ℝ ↦ η' t * f t) =
          fun t ↦ η t * f t - c₀ * (ψ₀ t * f t) - d₁ * (ψ₁ t * f t) := funext fun t ↦ by
        dsimp [η']; ring
      rw [hsplit_f,
        integral_sub (f := fun t ↦ η t * f t - c₀ * (ψ₀ t * f t))
          (g := fun t ↦ d₁ * (ψ₁ t * f t))
          (hη_int_f.sub (hψ₀_int_f.const_mul c₀)) (hψ₁_int_f.const_mul d₁),
        integral_sub (f := fun t ↦ η t * f t) (g := fun t ↦ c₀ * (ψ₀ t * f t))
          hη_int_f (hψ₀_int_f.const_mul c₀),
        integral_const_mul, integral_const_mul]
    rw [hsplit_int] at hdist
    have hlin_int : ∫ t : ℝ, η t * (a * t + b) = c₁ * a + c₀ * b := by
      have heq : (fun t : ℝ ↦ η t * (a * t + b)) = fun t ↦ a * (t * η t) + b * η t :=
        funext fun _ ↦ by ring
      rw [heq, integral_add (hη_int_t.const_mul a) (hη_int_1.const_mul b),
        integral_const_mul, integral_const_mul]
      change a * c₁ + b * c₀ = c₁ * a + c₀ * b
      ring
    have hsub_int : ∫ t : ℝ, η t • (f t - (a * t + b)) = 0 := by
      have heq : (fun t : ℝ ↦ η t • (f t - (a * t + b))) =
          fun t ↦ η t * f t - η t * (a * t + b) := funext fun _ ↦ by simp [smul_eq_mul]; ring
      have hη_lin : Integrable (fun t : ℝ ↦ η t * (a * t + b)) :=
        ((hη_int_t.const_mul a).add (hη_int_1.const_mul b)).congr
          (Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)
      rw [heq, integral_sub (f := fun t ↦ η t * f t) (g := fun t ↦ η t * (a * t + b))
        hη_int_f hη_lin, hlin_int]
      change (∫ t, η t * f t) - (c₁ * a + c₀ * b) = 0
      dsimp [a, b, d₁] at hdist ⊢; linarith
    simpa only [Pi.sub_apply] using hsub_int
  exact hae.mono fun _ h ↦ sub_eq_zero.mp (h trivial)

/-- **Dimension `d = 1` parabolicity non-existence**: for `0 < R` and any pole `x' : H_R^1`, no
distributional fundamental solution `u` at `x'` satisfies `TendstoZeroAtInfDist`. -/
theorem not_exists_fundamentalSolution_tendstoZeroAtInfDist_dim_one {R : ℝ} (hR : 0 < R)
    (x' : HypM(1, R, hR)) :
    ¬ ∃ u : HypM(1, R, hR) → ℝ,
      IsFundamentalSolutionAt hR x' u ∧ TendstoZeroAtInfDist hR x' u := by
  rintro ⟨u, hu_fs, hu_dec⟩
  let Φ := toHypSpace (le_refl 1) hR
  let y₀ : HypSpace 0 := Φ x'
  let s₀ : ℝ := hypToArc y₀
  let v : HypSpace 0 → ℝ := fun y ↦ u (Φ.symm y)
  have hu_hy := (isFundamentalSolutionAt_iff_hypSpace (le_refl 1) hR x' u).mp hu_fs
  let g₀ : HypSpace 0 → ℝ := fun y ↦ -(R / 2 : ℝ) * |hypToArc y - s₀|
  let f : ℝ → ℝ := fun s ↦ v (arcToHyp s) - g₀ (arcToHyp s)
  have hg₀_cont : Continuous g₀ :=
    continuous_const.mul ((arcToHypHomeo.symm.continuous.sub continuous_const).abs)
  have hmp : Measure.map (⇑arcToHypHomeo) (volume : Measure ℝ) = μHyp(0) := by
    ext s hs
    have hemb : MeasurableEmbedding (WithMetric.ofWithMetric : HypSpace 0 → Euc(1)) := by
      simpa only [WithMetric.coe_homeomorph] using
        (WithMetric.homeomorph (hypMetric 0)).measurableEmbedding
    have hpre : ofWithMetric ⁻¹' (ofWithMetric '' s) = s :=
      preimage_image_eq s ofWithMetric_injective
    have hs_euc : MeasurableSet (ofWithMetric '' s) :=
      hemb.measurableSet_image.mpr hs
    have hs_t : MeasurableSet (euc1Iso ⁻¹' (ofWithMetric '' s)) :=
      euc1Iso.continuous.measurable hs_euc
    have hs_r : MeasurableSet (arcToHypHomeo ⁻¹' s) :=
      arcToHypHomeo.continuous.measurable hs
    have himg : euc1Iso ⁻¹' (ofWithMetric '' s) = Real.sinh '' (arcToHypHomeo ⁻¹' s) := by
      ext t; constructor
      · rintro ⟨y, hy, hy_eq⟩
        refine ⟨Real.arsinh t, ?_, Real.sinh_arsinh t⟩
        change arcToHyp (Real.arsinh t) ∈ s
        have : arcToHyp (Real.arsinh t) = y := ofWithMetric_injective (by
          simpa [arcToHyp, Real.sinh_arsinh] using hy_eq.symm)
        exact this ▸ hy
      · rintro ⟨r, hr, rfl⟩
        exact ⟨arcToHyp r, hr, by simp [arcToHyp]⟩
    have hm_dens : Measurable fun v : Euc(1) ↦ ENNReal.ofReal (hypTime v)⁻¹ :=
      Measurable.ennreal_ofReal
        (contDiff_hypTime.continuous.inv₀ fun z ↦ (hypTime_pos z).ne').measurable
    rw [Measure.map_apply arcToHypHomeo.continuous.measurable hs]
    symm
    calc μHyp(0) s = μHyp(0) (ofWithMetric ⁻¹' (ofWithMetric '' s)) := by rw [hpre]
      _ = (Measure.map ofWithMetric μHyp(0)) (ofWithMetric '' s) := (hemb.map_apply _ _).symm
      _ = ∫⁻ z in ofWithMetric '' s, ENNReal.ofReal (hypTime z)⁻¹ ∂volume := by
          rw [map_ofWithMetric_riemannianVolume_hypSpace, withDensity_apply _ hs_euc]
      _ = ∫⁻ t in euc1Iso ⁻¹' (ofWithMetric '' s),
            ENNReal.ofReal (hypTime (euc1Iso t))⁻¹ ∂volume := by
          exact (euc1Iso.measurePreserving.setLIntegral_comp_preimage_emb
            euc1Iso.toHomeomorph.measurableEmbedding
            (fun z ↦ ENNReal.ofReal (hypTime z)⁻¹) (ofWithMetric '' s)).symm
      _ = ∫⁻ r in arcToHypHomeo ⁻¹' s,
            ENNReal.ofReal |Real.cosh r| * ENNReal.ofReal (hypTime (euc1Iso (Real.sinh r)))⁻¹
              ∂volume := by
          rw [himg]
          exact lintegral_image_eq_lintegral_abs_deriv_mul hs_r
            (fun r _ ↦ (Real.hasDerivAt_sinh r).hasDerivWithinAt) Real.sinh_injective.injOn
            (fun t ↦ ENNReal.ofReal (hypTime (euc1Iso t))⁻¹)
      _ = ∫⁻ r in arcToHypHomeo ⁻¹' s, 1 ∂volume := by
          refine setLIntegral_congr_fun hs_r fun r _ ↦ ?_
          have htime : hypTime (euc1Iso (Real.sinh r)) = Real.cosh r := by
            rw [hypTime_def, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs,
              ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos r).le]
          rw [htime, abs_of_pos (Real.cosh_pos r),
            ← ENNReal.ofReal_mul (Real.cosh_pos r).le,
            mul_inv_cancel₀ (Real.cosh_pos r).ne', ENNReal.ofReal_one]
      _ = volume (arcToHypHomeo ⁻¹' s) := by simp
  have hv_loc : LocallyIntegrable (fun s ↦ v (arcToHyp s)) volume :=
    (locallyIntegrable_map_homeomorph arcToHypHomeo (f := v) (μ := volume)).mp
      (by rw [hmp]; exact hu_hy.1)
  have hf_loc : LocallyIntegrable f volume :=
    hv_loc.sub (hg₀_cont.comp arcToHypHomeo.continuous).locallyIntegrable
  have hf_dist : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ s : ℝ, deriv (deriv φ) s * f s = 0 := fun φ hφ hφc ↦ by
    let ψ : HypSpace 0 → ℝ := φ ∘ hypToArc
    have hψ : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ ψ := hφ.contMDiff.comp contMDiff_hypToArc
    have hψc : HasCompactSupport ψ := hφc.comp_homeomorph arcToHypHomeo.symm
    have hψ_comp : ψ ∘ arcToHyp = φ := funext fun s ↦ by simp [ψ, hypToArc_arcToHyp]
    have hv_int_eq : ∫ y, (-laplaceBeltrami (𝓡 1) ψ y) * v y ∂μHyp(0) = R * ψ y₀ := by
      have h1 := hu_hy.2 ψ hψ hψc
      rw [pow_one] at h1
      have h2 := congrArg (R * ·) h1
      rw [← mul_assoc, show R * (R * R⁻¹ ^ 2) = 1 by field_simp [hR.ne'], one_mul] at h2
      exact h2
    have hg₀_int_eq : ∫ y, (-laplaceBeltrami (𝓡 1) ψ y) * g₀ y ∂μHyp(0) = R * ψ y₀ := by
      rw [integral_hypSpace_zero_eq_arc]
      have heq : (fun s : ℝ ↦ (-laplaceBeltrami (𝓡 1) ψ (arcToHyp s)) * g₀ (arcToHyp s)) =
          fun s ↦ R * ((-deriv (deriv φ) s) * (-(1 / 2 : ℝ) * |s - s₀|)) := funext fun s ↦ by
        rw [laplaceBeltrami_arcToHyp_comp hψ s, hψ_comp]
        simp [g₀, hypToArc_arcToHyp]; ring
      rw [heq, integral_const_mul]; congr 1
      let φE : Euc(1) → ℝ := φ ∘ euc1Iso.symm
      have hφE : ContDiff ℝ ∞ φE := hφ.comp euc1Iso.symm.contDiff
      have hφEc : HasCompactSupport φE := hφc.comp_homeomorph euc1Iso.symm.toHomeomorph
      have h_euc := ((isEuclideanFundamentalSolutionAt_iff 1 (euc1Iso s₀)
        (euclideanGreenAt 1 (euc1Iso s₀))).mp
          (isEuclideanFundamentalSolutionAt_euclideanGreenAt (le_refl 1) (euc1Iso s₀))).2
        φE hφE hφEc
      have hφE_s₀ : φE (euc1Iso s₀) = ψ y₀ := by simp [φE, ψ, s₀]
      rw [← hφE_s₀, ← h_euc,
        ← euc1Iso.measurePreserving.integral_comp euc1Iso.toHomeomorph.measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      have hΔ : Δ φE (euc1Iso s) = deriv (deriv φ) s := by
        have hcomp : φE ∘ euc1Iso = φ := funext fun t ↦ by simp [φE]
        have h1 : Δ φE (euc1Iso s) = Δ (φE ∘ euc1Iso) s :=
          (congrFun (laplacian_comp_linearIsometryEquiv_right euc1Iso φE) s).symm
        rw [h1, hcomp, InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
          iteratedDeriv_succ, iteratedDeriv_zero]
      have hG : euclideanGreenAt 1 (euc1Iso s₀) (euc1Iso s) = -(1 / 2 : ℝ) * |s - s₀| := by
        rw [euclideanGreenAt_one_eq, ← map_sub, euc1Iso.norm_map, Real.norm_eq_abs]
      dsimp only
      rw [hΔ, hG]
    have hΔ_cont : Continuous (fun y ↦ -laplaceBeltrami (𝓡 1) ψ y) :=
      (continuous_laplaceBeltrami (hψ.of_le (by simp))).neg
    have hΔ_hc : HasCompactSupport (fun y ↦ -laplaceBeltrami (𝓡 1) ψ y) :=
      (hψc.laplaceBeltrami (𝓡 1)).neg
    have hint_v : Integrable (fun y ↦ (-laplaceBeltrami (𝓡 1) ψ y) * v y) μHyp(0) :=
      hu_hy.1.integrable_smul_left_of_hasCompactSupport hΔ_cont hΔ_hc
    have hint_g : Integrable (fun y ↦ (-laplaceBeltrami (𝓡 1) ψ y) * g₀ y) μHyp(0) :=
      hg₀_cont.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hΔ_cont hΔ_hc
    have hdiff := integral_sub hint_v hint_g
    rw [hv_int_eq, hg₀_int_eq, sub_self] at hdiff
    have hneg : ∫ y, laplaceBeltrami (𝓡 1) ψ y * (v y - g₀ y) ∂μHyp(0) = 0 := by
      have heq : (fun y ↦ laplaceBeltrami (𝓡 1) ψ y * (v y - g₀ y)) =
          fun y ↦ -((-laplaceBeltrami (𝓡 1) ψ y) * v y -
            (-laplaceBeltrami (𝓡 1) ψ y) * g₀ y) := funext fun _ ↦ by ring
      rw [heq, integral_neg, hdiff, neg_zero]
    rw [integral_hypSpace_zero_eq_arc] at hneg
    simp_rw [laplaceBeltrami_arcToHyp_comp hψ, hψ_comp] at hneg
    exact hneg
  obtain ⟨a, b, hae⟩ := ae_affine_of_integral_deriv_deriv_mul_eq_zero hf_loc hf_dist
  obtain ⟨B, hB⟩ := (tendstoZeroAtInfDist_iff_forall_lt hR x' u).mp hu_dec 1 zero_lt_one
  have hdist_arc : ∀ s : ℝ, hyperboloidDist hR (Φ.symm (arcToHyp s)) x' = R * |s - s₀| := fun s ↦ by
    rw [hyperboloidDist_eq_mul_hypDist hR (le_refl 1), Φ.apply_symm_apply]
    congr 1
    change hypDist (arcToHyp s) y₀ = |s - s₀|
    have hy₀ : y₀ = arcToHyp s₀ := (arcToHyp_hypToArc y₀).symm
    rw [hy₀]
    refine Real.cosh_injOn (hypDist_nonneg _ _) (abs_nonneg _) ?_
    rw [cosh_hypDist_eq]
    have htime : ∀ t : ℝ, hypTime (euc1Iso (Real.sinh t)) = Real.cosh t := fun t ↦ by
      rw [hypTime_def, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs, ← Real.cosh_sq',
        Real.sqrt_sq (Real.cosh_pos t).le]
    have hsh_in : ⟪euc1Iso (Real.sinh s), euc1Iso (Real.sinh s₀)⟫_ℝ =
        Real.sinh s * Real.sinh s₀ := by
      rw [LinearIsometryEquiv.inner_map_map]; exact mul_comm _ _
    change hypTime (euc1Iso (Real.sinh s)) * hypTime (euc1Iso (Real.sinh s₀)) -
        ⟪euc1Iso (Real.sinh s), euc1Iso (Real.sinh s₀)⟫_ℝ = Real.cosh |s - s₀|
    rw [htime s, htime s₀, hsh_in, Real.cosh_abs, Real.cosh_sub]
  let K : ℝ := max (|B| / R + 1) (4 * (1 + |a * s₀ + b|) / R + 1)
  have hK_pos : 0 < K := by positivity
  have hBK : B ≤ R * K := by
    have h1 : |B| / R < K := by
      have : |B| / R < |B| / R + 1 := lt_add_one _
      exact this.trans_le (le_max_left _ _)
    have h2 : |B| < R * K := (div_lt_iff₀' hR).mp h1
    exact (le_abs_self B).trans h2.le
  have hRK : 1 + |a * s₀ + b| < (R / 4) * K := by
    have h1 : 4 * (1 + |a * s₀ + b|) / R < K := by
      have : 4 * (1 + |a * s₀ + b|) / R < 4 * (1 + |a * s₀ + b|) / R + 1 := lt_add_one _
      exact this.trans_le (le_max_right _ _)
    have h2 : 4 * (1 + |a * s₀ + b|) < R * K := (div_lt_iff₀' hR).mp h1
    linarith
  have hae_null : volume {t : ℝ | f t ≠ a * t + b} = 0 := ae_iff.mp hae
  have hs₁_ex : ∃ s₁ > s₀ + K, f s₁ = a * s₁ + b := by
    by_contra hnone; push Not at hnone
    have hsub : Ioi (s₀ + K) ⊆ {t : ℝ | f t ≠ a * t + b} := fun t ht ↦ hnone t ht
    have h0 := measure_mono_null hsub hae_null
    rw [Real.volume_Ioi] at h0; exact ENNReal.top_ne_zero h0
  obtain ⟨s₁, hs₁_gt, hs₁_ae⟩ := hs₁_ex
  have hs₂_ex : ∃ s₂ < s₀ - K, f s₂ = a * s₂ + b := by
    by_contra hnone; push Not at hnone
    have hsub : Iio (s₀ - K) ⊆ {t : ℝ | f t ≠ a * t + b} := fun t ht ↦ hnone t ht
    have h0 := measure_mono_null hsub hae_null
    rw [Real.volume_Iio] at h0; exact ENNReal.top_ne_zero h0
  obtain ⟨s₂, hs₂_lt, hs₂_ae⟩ := hs₂_ex
  have hs₁_dist : B ≤ hyperboloidDist hR (Φ.symm (arcToHyp s₁)) x' := by
    rw [hdist_arc, abs_of_pos (by linarith)]
    exact hBK.trans (mul_le_mul_of_nonneg_left (by linarith) hR.le)
  have hs₂_dist : B ≤ hyperboloidDist hR (Φ.symm (arcToHyp s₂)) x' := by
    rw [hdist_arc, abs_of_neg (by linarith), neg_sub]
    exact hBK.trans (mul_le_mul_of_nonneg_left (by linarith) hR.le)
  have hu₁ : |u (Φ.symm (arcToHyp s₁))| < 1 := hB _ hs₁_dist
  have hu₂ : |u (Φ.symm (arcToHyp s₂))| < 1 := hB _ hs₂_dist
  have hv₁ : u (Φ.symm (arcToHyp s₁)) = -(R / 2) * (s₁ - s₀) + a * s₁ + b := by
    have h1 : u (Φ.symm (arcToHyp s₁)) + R / 2 * |s₁ - s₀| = a * s₁ + b := by
      simpa [f, v, g₀, hypToArc_arcToHyp] using hs₁_ae
    rw [abs_of_pos (by linarith)] at h1; linarith
  have hv₂ : u (Φ.symm (arcToHyp s₂)) = -(R / 2) * (s₀ - s₂) + a * s₂ + b := by
    have h2 : u (Φ.symm (arcToHyp s₂)) + R / 2 * |s₂ - s₀| = a * s₂ + b := by
      simpa [f, v, g₀, hypToArc_arcToHyp] using hs₂_ae
    rw [abs_of_neg (by linarith), neg_sub] at h2; linarith
  have ha_gt : R / 4 < a := by
    by_contra hle; push Not at hle
    have hlow : (R / 4) * K < (R / 2 - a) * (s₁ - s₀) := by nlinarith
    have hup : (R / 2 - a) * (s₁ - s₀) < 1 + (a * s₀ + b) := by
      have : -1 < u (Φ.symm (arcToHyp s₁)) := (abs_lt.mp hu₁).1
      linarith
    linarith [le_abs_self (a * s₀ + b)]
  have ha_lt : a < -R / 4 := by
    by_contra hle; push Not at hle
    have hlow : (R / 4) * K < (R / 2 + a) * (s₀ - s₂) := by nlinarith
    have hup : (R / 2 + a) * (s₀ - s₂) < 1 + (a * s₀ + b) := by
      have : -1 < u (Φ.symm (arcToHyp s₂)) := (abs_lt.mp hu₂).1
      linarith
    linarith [le_abs_self (a * s₀ + b)]
  linarith

/-- **Dimension `d = 1` Proposition 4.1 disproof**: no smooth off-diagonal fundamental solution on
`H_R^1` satisfies the vanishing-at-infinity condition (`fundhypA_arXiv.tex`, lines 1224–1240). -/
theorem not_exists_smoothFundamentalSolution_tendstoZeroAtInfDist_dim_one {R : ℝ} (hR : 0 < R) :
    ¬ ∃ H : HyperboloidOffDiag 1 R hR → ℝ,
      IsSmoothFundamentalSolution hR H ∧
        ∀ x' : HypM(1, R, hR), TendstoZeroAtInfDist hR x' (extendByZeroDiag H x') := by
  rintro ⟨H, hH, hdec⟩
  let x₀ : HypM(1, R, hR) := hyperboloidOrigin 1 R hR
  exact not_exists_fundamentalSolution_tendstoZeroAtInfDist_dim_one hR x₀
    ⟨extendByZeroDiag H x₀, (isSmoothFundamentalSolution_iff.mp hH).2 x₀, hdec x₀⟩

end DimOneNonExistence

end Papers.arxiv_1201_4406
end
