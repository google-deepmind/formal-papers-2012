module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, Ernie G. Kalnins,
   "Fundamental solution of the Laplacian in the hyperboloid model of hyperbolic geometry",
   arXiv:1201.4406 (v1), https://arxiv.org/abs/1201.4406. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.PolarCalculus
public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Hyperboloid Model Geometry, Polar Coordinates, and the Laplace–Beltrami Operator

Section 2 and distributional fundamental-solution setup of Howard S. Cohl and Ernie G. Kalnins,
*"Fundamental solution of the Laplacian in the hyperboloid model of hyperbolic geometry"*
(`arXiv:1201.4406v1`). All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `minkowskiBilinearForm`, `hyperboloidVariety`, `sq_le_minkowskiBilinearForm`,
  `one_le_minkowskiBilinearForm_div_sq`: Minkowski bilinear form `[x, y]` and upper sheet
  `H_R^d = {x | 0 < x₀ ∧ [x, x] = R²}` in `ℝ × ℝᵈ`.
* `hyperboloidRiemannianMetric`, `HyperboloidModel`, `toRescaledHypSpace`, `toHypSpace`,
  `toHypSpaceIso`, `hyperboloidToAmbient`, `hyperboloidToUnit`,
  `hasConstantSectionalCurvature_hyperboloidModel`,
  `hasConstantSectionalCurvature_hypersphereOfRadius`: smooth Riemannian manifold structure of
  `H_R^d`, constant sectional curvatures `-1 / R²` and `1 / R²`, and ambient embedding.
* `hyperboloidDist`, `unitGeodesicDist`, `standardSphereCoord`, `inner_standardSphereCoord`,
  `standardGeodesicPolar`, `geodesicPolarOrigin`, `hyperboloidPolarAt`: global geodesic
  distance `d(x, x') = R arcosh([x, x'] / R²)`, unit projection `ρ`, and polar coordinates.
* `riemannianVolume_hyperboloidModel_eq`, `integral_hyperboloidModel_eq_polar`,
  `laplaceBeltrami_hyperboloidModel_at`, `laplaceBeltrami_hyperboloidPolarAt`,
  `laplaceBeltrami_radial_hyperboloidModel`: volume scaling, polar integration, and polar
  Laplace–Beltrami formulas on `H_R^d`.
* `IsFundamentalSolutionAt`, `HyperboloidOffDiag`, `extendByZeroDiag`, `extendByZeroDiagProd`,
  `IsSmoothFundamentalSolution`: distributional and off-diagonal smooth fundamental solutions.
* `paperHyperbolicBoost`, `repairedHyperbolicBoost`, `paperBoostPlane_counterexample`,
  `repairedBoostPlane_spec`, `hyperboloidDist_unrooted_denom_counterexample`,
  `hyperboloidDist_sqrt_denom_eq`: Section 2 discrepancy counterexamples and sharp repairs.

## Source correspondence

* `arXiv:1201.4406v1` Section 2 (`\label{Thehyperboloidmodelofhyperbolicgeometry}`):
  * `\label{standardhyp}`: `standardSphereCoord`, `standardGeodesicPolar`.
  * `\label{cosgamma}`, `\label{dhyperboloid}`, `\label{rhodefn}`: `hyperboloidDist`,
    `unitGeodesicDist`, `hyperboloidDist_sqrt_denom_eq`.
  * `\label{laplacebeltrami}`, `\label{metric}`, `\label{Kronecker}`:
    `hyperboloidRiemannianMetric`, `laplaceBeltrami_hyperboloidModel_at`.
  * `\label{globalgeodistgeodesic}`, `\label{prodform}`: `hyperboloidDist_geodesicPolarOrigin`,
    `inner_standardSphereCoord`.
  * `\label{stanhypmetric}`, `\label{genhyplap}`: `laplaceBeltrami_hyperboloidPolarAt`,
    `laplaceBeltrami_radial_hyperboloidModel`.
* `arXiv:1201.4406v1` Section 3 (`\label{FunSolLapHd}`, `\label{eucsphmeasureinv}`):
  `riemannianVolume_hyperboloidModel_eq`, `integral_hyperboloidModel_eq_polar`,
  `IsFundamentalSolutionAt`, `IsSmoothFundamentalSolution`.

## Formalization notes

* Section 2 boost sign (`fundhypA_arXiv.tex`, lines 339–347): the stated hyperbolic rotation
  maps `(cosh α, sinh α, 0, …)` to `(1, -2 sinh α cosh α, 0, …)` instead of `(1, 0, …)`
  (`paperBoostPlane_counterexample`); negating the first term in `x₁'` gives a proper `SO(d, 1)`
  boost (`repairedBoostPlane_spec`).
* Section 2 distance denominators (`\label{cosgamma}`, `\label{dhyperboloid}`): the intermediate
  expressions `(x, y) / ((x, x)(y, y))` and `[x, y] / ([x, x][y, y])` omit the square root in
  the denominator (`hyperboloidDist_unrooted_denom_counterexample`), which holds after taking
  the square root (`hyperboloidDist_sqrt_denom_eq`).
-/

public section
open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open Real (sqrt cosh sinh arcosh arsinh sin cos)
open WithMetric (toWithMetric ofWithMetric ofWithMetric_injective ofWithMetric_toWithMetric)
open scoped ContDiff InnerProductSpace Manifold Real
noncomputable section

namespace Papers.arxiv_1201_4406

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Sph(" d ")" => sphere (0 : EuclideanSpace ℝ (Fin d)) 1
local notation "TS(" m ")" => fun x : EuclideanSpace ℝ (Fin m) ↦ TangentSpace (𝓡 m) x
local notation "μHyp(" m ")" => riemannianVolume (𝓡 (m + 1)) (HypSpace m)
local notation "gHypR(" m ", " R ", " hR ")" =>
  ContMDiffRiemannianMetric.rescale (hypMetric m) (fun _ ↦ R ^ 2) contMDiff_const
    (fun _ ↦ sq_pos_of_pos hR)

/-! ### Part 1: Minkowski Space, Minkowski Bilinear Form, and `R`-Radius Hyperboloid Set -/

/-- The symmetric Minkowski bilinear form `[x, y] = x₀ y₀ - ∑ᵢ₌₁ᵈ xᵢ yᵢ` on `ℝ × ℝᵈ`. -/
def minkowskiBilinearForm (d : ℕ) (x y : ℝ × Euc(d)) : ℝ := -lorentzForm x y
/-- Coordinate formula for the Minkowski bilinear form `[x, y]`. -/
theorem minkowskiBilinearForm_def (d : ℕ) (x y : ℝ × Euc(d)) :
    minkowskiBilinearForm d x y = x.1 * y.1 - ⟪x.2, y.2⟫_ℝ := by
  rw [minkowskiBilinearForm, lorentzForm_apply, neg_sub]
/-- Evaluation of `minkowskiBilinearForm` on ordered pairs. -/
@[simp] theorem minkowskiBilinearForm_mk (d : ℕ) (t s : ℝ) (u v : Euc(d)) :
    minkowskiBilinearForm d (t, u) (s, v) = t * s - ⟪u, v⟫_ℝ := minkowskiBilinearForm_def d _ _
/-- Symmetry of the Minkowski bilinear form. -/
theorem minkowskiBilinearForm_comm (d : ℕ) (x y : ℝ × Euc(d)) :
    minkowskiBilinearForm d x y = minkowskiBilinearForm d y x := by
  rw [minkowskiBilinearForm, minkowskiBilinearForm, lorentzForm_comm]
/-- Self-pairing `[x, x]` equals the Minkowski squared norm. -/
@[simp] theorem minkowskiBilinearForm_self (d : ℕ) (x : ℝ × Euc(d)) :
    minkowskiBilinearForm d x x = minkowskiNormSq x := by
  rw [minkowskiBilinearForm, lorentzForm_self, neg_neg]
/-- Nondegeneracy of the Minkowski bilinear form on `ℝ × ℝᵈ`. -/
theorem minkowskiBilinearForm_eq_zero_of_forall {d : ℕ} {x : ℝ × Euc(d)}
    (hx : ∀ y, minkowskiBilinearForm d x y = 0) : x = 0 := by
  have h0 := hx (x.1, -x.2)
  simp only [minkowskiBilinearForm_def, inner_neg_right, real_inner_self_eq_norm_sq,
    sub_neg_eq_add, ← sq] at h0
  exact Prod.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg x.1, sq_nonneg ‖x.2‖]))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg x.1, sq_nonneg ‖x.2‖])))
/-- For `1 ≤ d`, the Minkowski bilinear form fails to be positive semidefinite. -/
theorem exists_minkowskiBilinearForm_self_neg {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : ℝ × Euc(d), v ≠ 0 ∧ minkowskiBilinearForm d v v < 0 := by
  let e₀ : Fin d := ⟨0, hd⟩
  refine ⟨(0, EuclideanSpace.single e₀ 1), fun h ↦ ?_, by simp [minkowskiNormSq_def]⟩
  have h2 : (EuclideanSpace.single e₀ (1 : ℝ)) e₀ = 0 := by
    simpa using congrArg (fun p : ℝ × Euc(d) ↦ p.2 e₀) h
  simp at h2

/-- The upper sheet `S⁺` of the two-sheeted `R`-radius hyperboloid
`{x | 0 < x₀ ∧ [x, x] = R²}`. -/
def hyperboloidVariety (d : ℕ) (R : ℝ) : Set (ℝ × Euc(d)) :=
  {x | 0 < x.1 ∧ minkowskiNormSq x = R ^ 2}
/-- Membership characterization for `hyperboloidVariety`. -/
@[simp] theorem mem_hyperboloidVariety {d : ℕ} {R : ℝ} {x : ℝ × Euc(d)} :
    x ∈ hyperboloidVariety d R ↔ 0 < x.1 ∧ minkowskiNormSq x = R ^ 2 := Iff.rfl
/-- At unit radius `R = 1`, `hyperboloidVariety d 1` coincides with `hyperboloid (Euc(d))`. -/
@[simp] theorem hyperboloidVariety_one_eq (d : ℕ) :
    hyperboloidVariety d 1 = hyperboloid (Euc(d)) := by ext x; simp [hyperboloidVariety]
/-- Every point of the positive-radius hyperboloid `S⁺` lies strictly inside the future cone. -/
theorem hyperboloidVariety_subset_futureCone {d : ℕ} {R : ℝ} (hR : 0 < R) :
    hyperboloidVariety d R ⊆ futureCone (Euc(d)) := fun _ ⟨hx1, hsq⟩ ↦ by
  rw [mem_futureCone]; rw [minkowskiNormSq_def] at hsq
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hx1.le two_ne_zero).1
    (by nlinarith [sq_pos_of_pos hR])
/-- Reverse Cauchy–Schwarz inequality `[x, y] ≥ R²` for `x, y ∈ hyperboloidVariety d R`. -/
theorem sq_le_minkowskiBilinearForm {d : ℕ} {R : ℝ} {x y : ℝ × Euc(d)}
    (hx : x ∈ hyperboloidVariety d R) (hy : y ∈ hyperboloidVariety d R) :
    R ^ 2 ≤ minkowskiBilinearForm d x y := by
  rw [minkowskiBilinearForm_def]
  have hx_sq : x.1 ^ 2 = R ^ 2 + ‖x.2‖ ^ 2 := by
    have := hx.2; rw [minkowskiNormSq_def] at this; linarith
  have hy_sq : y.1 ^ 2 = R ^ 2 + ‖y.2‖ ^ 2 := by
    have := hy.2; rw [minkowskiNormSq_def] at this; linarith
  have hsq : (R ^ 2 + ‖x.2‖ * ‖y.2‖) ^ 2 ≤ (x.1 * y.1) ^ 2 := by
    rw [mul_pow, hx_sq, hy_sq]; nlinarith [sq_nonneg (‖x.2‖ - ‖y.2‖), sq_nonneg R]
  have hp : R ^ 2 + ‖x.2‖ * ‖y.2‖ ≤ x.1 * y.1 := by
    nlinarith [mul_pos hx.1 hy.1, norm_nonneg x.2, norm_nonneg y.2, sq_nonneg R]
  linarith [real_inner_le_norm x.2 y.2]
/-- Normalized Minkowski pairing `[x, y] / R² ≥ 1` on `hyperboloidVariety d R` (`0 < R`). -/
theorem one_le_minkowskiBilinearForm_div_sq {d : ℕ} {R : ℝ} (hR : 0 < R) {x y : ℝ × Euc(d)}
    (hx : x ∈ hyperboloidVariety d R) (hy : y ∈ hyperboloidVariety d R) :
    1 ≤ minkowskiBilinearForm d x y / R ^ 2 :=
  (one_le_div (sq_pos_of_pos hR)).2 (sq_le_minkowskiBilinearForm hx hy)

/-! ### Part 2: Smooth `d`-Dimensional Riemannian Manifold `HyperboloidModel d R hR` -/

/-- Canonical linear isometry equivalence `ℝᵈ ≃ₗᵢ[ℝ] ℝ^{(d - 1) + 1}` for `1 ≤ d`. -/
def coordFinEquiv (d : ℕ) (hd : 1 ≤ d) : Euc(d) ≃ₗᵢ[ℝ] Euc((d - 1) + 1) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.sub_add_cancel hd)).symm
/-- Smooth diffeomorphism `ℝᵈ ≃ₘ^∞ ℝ^{(d - 1) + 1}` induced by `coordFinEquiv d hd`. -/
def coordDiffeomorph (d : ℕ) (hd : 1 ≤ d) : Euc(d) ≃ₘ^∞⟮𝓡 d, 𝓡 ((d - 1) + 1)⟯ Euc((d - 1) + 1) :=
  (coordFinEquiv d hd).toContinuousLinearEquiv.toDiffeomorph
/-- Evaluation of `coordDiffeomorph d hd` as `coordFinEquiv d hd`. -/
@[simp] theorem coe_coordDiffeomorph (d : ℕ) (hd : 1 ≤ d) :
    ⇑(coordDiffeomorph d hd) = coordFinEquiv d hd := (rfl)
/-- Evaluation of `(coordDiffeomorph d hd).symm` as `(coordFinEquiv d hd).symm`. -/
@[simp] theorem coe_coordDiffeomorph_symm (d : ℕ) (hd : 1 ≤ d) :
    ⇑(coordDiffeomorph d hd).symm = (coordFinEquiv d hd).symm := (rfl)
private lemma mfderiv_coordDiffeomorph (d : ℕ) (hd : 1 ≤ d) (x : Euc(d)) :
    mfderiv (𝓡 d) (𝓡 ((d - 1) + 1)) (coordDiffeomorph d hd) x =
      (coordFinEquiv d hd).toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [mfderiv_eq_fderiv, coe_coordDiffeomorph]
  exact (coordFinEquiv d hd).toContinuousLinearEquiv.hasFDerivAt.fderiv

/-- The smooth Riemannian metric of `H_R^d` in spatial graph coordinates on `ℝᵈ`. -/
def hyperboloidRiemannianMetric (d : ℕ) (R : ℝ) (hR : 0 < R) :
    ContMDiffRiemannianMetric (𝓡 d) ∞ (Euc(d)) TS(d) :=
  if hd : 1 ≤ d then
    gHypR(d - 1, R, hR).pullback (coordDiffeomorph d hd) (coordDiffeomorph d hd).contMDiff
      (fun x ↦ ((coordDiffeomorph d hd).isInvertible_mfderiv (by simp) (x := x)).bijective.1)
  else
    (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := 𝓡 d) (n := ∞)
      (F := Euc(d)) (V := TS(d))).rescale (fun _ ↦ R ^ 2) contMDiff_const
        (fun _ ↦ sq_pos_of_pos hR)
local notation "HMet(" d ", " R ", " hR ")" => hyperboloidRiemannianMetric d R hR

/-- Coordinate inner product formula for `hyperboloidRiemannianMetric`. -/
theorem hyperboloidRiemannianMetric_inner (d : ℕ) {R : ℝ} (hR : 0 < R) (x : Euc(d))
    (u v : TangentSpace (𝓡 d) x) : HMet(d, R, hR).inner x u v =
      R ^ 2 * (⟪(u : Euc(d)), (v : Euc(d))⟫_ℝ - ⟪x, (u : Euc(d))⟫_ℝ * ⟪x, (v : Euc(d))⟫_ℝ /
        (1 + ‖x‖ ^ 2)) := by
  unfold hyperboloidRiemannianMetric; split_ifs with hd
  · refine (ContMDiffRiemannianMetric.pullback_inner _ _ _ _ x u v).trans ?_
    rw [ContMDiffRiemannianMetric.rescale_inner, mfderiv_coordDiffeomorph d hd x,
      coe_coordDiffeomorph]
    erw [hypMetric_inner]
    let u' : Euc(d) := u; let v' : Euc(d) := v
    change R ^ 2 * (⟪coordFinEquiv d hd u', coordFinEquiv d hd v'⟫_ℝ -
      ⟪coordFinEquiv d hd x, coordFinEquiv d hd u'⟫_ℝ *
        ⟪coordFinEquiv d hd x, coordFinEquiv d hd v'⟫_ℝ / (1 + ‖coordFinEquiv d hd x‖ ^ 2)) =
      R ^ 2 * (⟪u', v'⟫_ℝ - ⟪x, u'⟫_ℝ * ⟪x, v'⟫_ℝ / (1 + ‖x‖ ^ 2))
    simp only [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map]
  · obtain rfl : d = 0 := by omega
    have : Subsingleton (TangentSpace (𝓡 0) x) := inferInstanceAs (Subsingleton (Euc(0)))
    rcases Subsingleton.elim u 0 with rfl; rcases Subsingleton.elim v 0 with rfl
    change _ = R ^ 2 * (⟪(0 : Euc(0)), 0⟫_ℝ - ⟪x, 0⟫_ℝ * ⟪x, 0⟫_ℝ / (1 + ‖x‖ ^ 2)); simp

/-- The smooth `d`-dimensional `R`-radius hyperboloid Riemannian manifold `H_R^d`. -/
abbrev HyperboloidModel (d : ℕ) (R : ℝ) (hR : 0 < R) := WithMetric HMet(d, R, hR)
local notation "HypM(" d ", " R ", " hR ")" => HyperboloidModel d R hR
local notation "μH(" d ", " R ", " hR ")" => riemannianVolume (𝓡 d) (HyperboloidModel d R hR)

section TopologyInstances
variable (d : ℕ) (R : ℝ) (hR : 0 < R)
/-- `HyperboloidModel d R hR` is a `T3Space`. -/
instance instT3SpaceHyperboloidModel : T3Space HypM(d, R, hR) :=
  (WithMetric.homeomorph HMet(d, R, hR)).symm.t3Space
/-- `HyperboloidModel d R hR` is second-countable. -/
instance instSecondCountableHyperboloidModel : SecondCountableTopology HypM(d, R, hR) :=
  (WithMetric.homeomorph HMet(d, R, hR)).isInducing.secondCountableTopology
/-- `HyperboloidModel d R hR` is `σ`-compact. -/
instance instSigmaCompactSpaceHyperboloidModel : SigmaCompactSpace HypM(d, R, hR) :=
  (WithMetric.homeomorph HMet(d, R, hR)).isClosedEmbedding.sigmaCompactSpace
/-- `HyperboloidModel d R hR` is contractible. -/
instance instContractibleSpaceHyperboloidModel : ContractibleSpace HypM(d, R, hR) :=
  (WithMetric.homeomorph HMet(d, R, hR)).contractibleSpace
/-- `HyperboloidModel d R hR` is connected. -/
instance instConnectedSpaceHyperboloidModel : ConnectedSpace HypM(d, R, hR) :=
  (WithMetric.homeomorph HMet(d, R, hR)).connectedSpace_iff.mpr inferInstance
/-- `HyperboloidModel d R hR` is simply connected. -/
instance instSimplyConnectedSpaceHyperboloidModel : SimplyConnectedSpace HypM(d, R, hR) :=
  SimplyConnectedSpace.ofContractible HypM(d, R, hR)
end TopologyInstances

private lemma inner_mfderiv_coord_withMetric {d : ℕ} (hd : 1 ≤ d)
    (g₁ : ContMDiffRiemannianMetric (𝓡 d) ∞ (Euc(d)) TS(d))
    (g₂ : ContMDiffRiemannianMetric (𝓡 ((d - 1) + 1)) ∞ (Euc((d - 1) + 1)) TS((d - 1) + 1))
    (hinner : ∀ (y : Euc(d)) (a b : TangentSpace (𝓡 d) y),
      g₂.inner (coordDiffeomorph d hd y)
        (mfderiv (𝓡 d) (𝓡 ((d - 1) + 1)) (coordDiffeomorph d hd) y a)
        (mfderiv (𝓡 d) (𝓡 ((d - 1) + 1)) (coordDiffeomorph d hd) y b) = g₁.inner y a b)
    (x : WithMetric g₁) (u v : TangentSpace (𝓡 d) x) :
    let Φ := (WithMetric.diffeomorph g₁ ∞).trans
      ((coordDiffeomorph d hd).trans (WithMetric.diffeomorph g₂ ∞).symm)
    inner ℝ (mfderiv (𝓡 d) (𝓡 ((d - 1) + 1)) Φ x u) (mfderiv (𝓡 d) (𝓡 ((d - 1) + 1)) Φ x v) =
      inner ℝ u v := by
  intro Φ
  have hΦ : ofWithMetric ∘ ⇑Φ = ⇑(coordDiffeomorph d hd) ∘ ofWithMetric := by
    funext y; simp [Φ, Diffeomorph.coe_trans]
  have hΦx : (Φ x).ofWithMetric = coordDiffeomorph d hd x.ofWithMetric := congrFun hΦ x
  have hmf : (mfderiv (𝓡 ((d - 1) + 1)) (𝓡 ((d - 1) + 1)) ofWithMetric (Φ x)).comp
      (mfderiv (𝓡 d) (𝓡 ((d - 1) + 1)) Φ x) =
      (mfderiv (𝓡 d) (𝓡 ((d - 1) + 1)) (coordDiffeomorph d hd) x.ofWithMetric).comp
        (mfderiv (𝓡 d) (𝓡 d) ofWithMetric x) := by
    rw [← mfderiv_comp x
        ((WithMetric.contMDiff_ofWithMetric (k := 1)).mdifferentiable one_ne_zero _)
        ((Φ.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).mdifferentiable one_ne_zero _),
      hΦ, mfderiv_comp x (((coordDiffeomorph d hd).contMDiff.of_le
        (by simp : (1 : ℕ∞ω) ≤ ∞)).mdifferentiable one_ne_zero _)
        ((WithMetric.contMDiff_ofWithMetric (k := 1)).mdifferentiable one_ne_zero _)]
  have hgoal : ∀ (y₁ y₂ : Euc((d - 1) + 1)) (hy : y₁ = y₂)
      (f : TangentSpace (𝓡 d) x →L[ℝ] TangentSpace (𝓡 ((d - 1) + 1)) y₁)
      (g : TangentSpace (𝓡 d) x.ofWithMetric →L[ℝ] TangentSpace (𝓡 ((d - 1) + 1)) y₂),
      (∀ w : TangentSpace (𝓡 d) x, f w ≍ g ((mfderiv (𝓡 d) (𝓡 d) ofWithMetric x) w)) →
      g₂.inner y₁ (f u) (f v) = g₂.inner y₂
        (g ((mfderiv (𝓡 d) (𝓡 d) ofWithMetric x) u))
        (g ((mfderiv (𝓡 d) (𝓡 d) ofWithMetric x) v)) := by
    rintro y _ rfl f g hfg; rw [eq_of_heq (hfg u), eq_of_heq (hfg v)]
  rw [WithMetric.inner_def (x := Φ x), WithMetric.inner_def (x := x)]
  refine (hgoal (Φ x).ofWithMetric (coordDiffeomorph d hd x.ofWithMetric) hΦx
    ((mfderiv (𝓡 ((d - 1) + 1)) (𝓡 ((d - 1) + 1)) ofWithMetric (Φ x)).comp
      (mfderiv (𝓡 d) (𝓡 ((d - 1) + 1)) Φ x))
    (mfderiv (𝓡 d) (𝓡 ((d - 1) + 1)) (coordDiffeomorph d hd) x.ofWithMetric)
    fun w ↦ heq_of_eq (DFunLike.congr_fun hmf w)).trans (hinner x.ofWithMetric _ _)

section ModelEquiv
variable {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
/-- Canonical Riemannian isometry from `HyperboloidModel d R hR` to rescaled
`HypSpace (d - 1)`. -/
def toRescaledHypSpace :
    RiemannianIsometry (𝓡 d) (𝓡 ((d - 1) + 1)) HypM(d, R, hR)
      (WithMetric gHypR(d - 1, R, hR)) where
  toDiffeomorph := (WithMetric.diffeomorph HMet(d, R, hR) ∞).trans
    ((coordDiffeomorph d hd).trans (WithMetric.diffeomorph gHypR(d - 1, R, hR) ∞).symm)
  inner_mfderiv' := inner_mfderiv_coord_withMetric hd _ _ fun y a b ↦ by
    have hp : HMet(d, R, hR).inner y a b =
        gHypR(d - 1, R, hR).inner (coordDiffeomorph d hd y)
          (mfderiv (𝓡 d) (𝓡 ((d - 1) + 1)) (coordDiffeomorph d hd) y a)
          (mfderiv (𝓡 d) (𝓡 ((d - 1) + 1)) (coordDiffeomorph d hd) y b) := by
      unfold hyperboloidRiemannianMetric
      rw [dite_eq_left hd]
      exact ContMDiffRiemannianMetric.pullback_inner _ _ _ _ y a b
    exact hp.symm
/-- Underlying coordinate expression for `toRescaledHypSpace`. -/
@[simp] theorem ofWithMetric_toRescaledHypSpace (x : HypM(d, R, hR)) :
    (toRescaledHypSpace hd hR x).ofWithMetric = coordFinEquiv d hd x.ofWithMetric := by
  rw [← RiemannianIsometry.coe_toDiffeomorph, toRescaledHypSpace]
  simp only [Diffeomorph.coe_trans, Function.comp_apply, WithMetric.coe_diffeomorph,
    WithMetric.coe_diffeomorph_symm, coe_coordDiffeomorph, ofWithMetric_toWithMetric]
/-- Smooth coordinate diffeomorphism from `HyperboloidModel d R hR` onto `HypSpace (d - 1)`. -/
def toHypSpace : HypM(d, R, hR) ≃ₘ^∞⟮𝓡 d, 𝓡 ((d - 1) + 1)⟯ HypSpace (d - 1) :=
  (WithMetric.diffeomorph HMet(d, R, hR) ∞).trans
    ((coordDiffeomorph d hd).trans (WithMetric.diffeomorph (hypMetric (d - 1)) ∞).symm)
/-- Underlying coordinate expression for `toHypSpace`. -/
@[simp] theorem ofWithMetric_toHypSpace (x : HypM(d, R, hR)) :
    (toHypSpace hd hR x).ofWithMetric = coordFinEquiv d hd x.ofWithMetric := by
  simp only [toHypSpace, Diffeomorph.coe_trans, Function.comp_apply, WithMetric.coe_diffeomorph,
    WithMetric.coe_diffeomorph_symm, coe_coordDiffeomorph, ofWithMetric_toWithMetric]
/-- Underlying coordinate expression for `(toHypSpace hd hR).symm`. -/
@[simp] theorem ofWithMetric_toHypSpace_symm (y : HypSpace (d - 1)) :
    ((toHypSpace hd hR).symm y).ofWithMetric = (coordFinEquiv d hd).symm y.ofWithMetric := by
  apply (coordFinEquiv d hd).injective
  rw [← ofWithMetric_toHypSpace hd hR, (toHypSpace hd hR).apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]
end ModelEquiv

/-- At unit radius `R = 1`, `toHypSpace hd zero_lt_one` upgrades to a smooth Riemannian
isometry. -/
def toHypSpaceIso {d : ℕ} (hd : 1 ≤ d) :
    RiemannianIsometry (𝓡 d) (𝓡 ((d - 1) + 1)) HypM(d, 1, zero_lt_one) (HypSpace (d - 1)) where
  toDiffeomorph := toHypSpace hd zero_lt_one
  inner_mfderiv' := inner_mfderiv_coord_withMetric hd _ _ fun y a b ↦ by
    have hp : HMet(d, 1, zero_lt_one).inner y a b =
        gHypR(d - 1, 1, zero_lt_one).inner (coordDiffeomorph d hd y)
          (mfderiv (𝓡 d) (𝓡 ((d - 1) + 1)) (coordDiffeomorph d hd) y a)
          (mfderiv (𝓡 d) (𝓡 ((d - 1) + 1)) (coordDiffeomorph d hd) y b) := by
      unfold hyperboloidRiemannianMetric
      rw [dite_eq_left hd]
      exact ContMDiffRiemannianMetric.pullback_inner _ _ _ _ y a b
    rw [ContMDiffRiemannianMetric.rescale_inner, one_pow, one_mul] at hp
    exact hp.symm
/-- Coercion of `toHypSpaceIso hd` to a function agrees with `toHypSpace hd zero_lt_one`. -/
@[simp] theorem coe_toHypSpaceIso {d : ℕ} (hd : 1 ≤ d) :
    ⇑(toHypSpaceIso hd) = ⇑(toHypSpace hd zero_lt_one) :=
  (RiemannianIsometry.coe_toDiffeomorph (toHypSpaceIso hd)).symm

/-- The origin of `HyperboloidModel d R hR`, corresponding to `(R, 0)` in Minkowski space. -/
def hyperboloidOrigin (d : ℕ) (R : ℝ) (hR : 0 < R) : HypM(d, R, hR) :=
  toWithMetric HMet(d, R, hR) 0
/-- Coordinate value of `hyperboloidOrigin` is `0`. -/
@[simp] theorem ofWithMetric_hyperboloidOrigin (d : ℕ) (R : ℝ) (hR : 0 < R) :
    (hyperboloidOrigin d R hR).ofWithMetric = 0 := (rfl)
/-- `toHypSpace` maps `hyperboloidOrigin` to `hypOrigin`. -/
@[simp] theorem toHypSpace_origin {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    toHypSpace hd hR (hyperboloidOrigin d R hR) = hypOrigin (d - 1) :=
  ofWithMetric_injective (by simp)
/-- `(toHypSpace hd hR).symm` maps `hypOrigin` to `hyperboloidOrigin`. -/
@[simp] theorem toHypSpace_symm_origin {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    (toHypSpace hd hR).symm (hypOrigin (d - 1)) = hyperboloidOrigin d R hR :=
  ofWithMetric_injective (by simp)

section AmbientAPI
variable {d : ℕ} {R : ℝ} (hR : 0 < R)
/-- Ambient embedding `x ↦ (R √(1 + ‖x‖²), R • x)` of `HyperboloidModel d R hR` into `ℝ × ℝᵈ`. -/
def hyperboloidToAmbient (x : HypM(d, R, hR)) : ℝ × Euc(d) :=
  (R * sqrt (1 + ‖x.ofWithMetric‖ ^ 2), R • x.ofWithMetric)
/-- Coordinate definition of `hyperboloidToAmbient`. -/
theorem hyperboloidToAmbient_def (x : HypM(d, R, hR)) :
    hyperboloidToAmbient hR x = (R * sqrt (1 + ‖x.ofWithMetric‖ ^ 2), R • x.ofWithMetric) := (rfl)
/-- Time component of `hyperboloidToAmbient`. -/
@[simp] theorem hyperboloidToAmbient_fst (x : HypM(d, R, hR)) :
    (hyperboloidToAmbient hR x).1 = R * sqrt (1 + ‖x.ofWithMetric‖ ^ 2) := (rfl)
/-- Spatial component of `hyperboloidToAmbient`. -/
@[simp] theorem hyperboloidToAmbient_snd (x : HypM(d, R, hR)) :
    (hyperboloidToAmbient hR x).2 = R • x.ofWithMetric := (rfl)
/-- Image of `hyperboloidOrigin` under `hyperboloidToAmbient` is `(R, 0)`. -/
@[simp] theorem hyperboloidToAmbient_origin (n : ℕ) :
    hyperboloidToAmbient hR (hyperboloidOrigin n R hR) = (R, 0) := by simp [hyperboloidToAmbient]
/-- Every point of `HyperboloidModel d R hR` maps into `hyperboloidVariety d R`. -/
theorem hyperboloidToAmbient_mem (x : HypM(d, R, hR)) :
    hyperboloidToAmbient hR x ∈ hyperboloidVariety d R := by
  rw [mem_hyperboloidVariety, minkowskiNormSq_def, hyperboloidToAmbient_fst,
    hyperboloidToAmbient_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity)]
  exact ⟨mul_pos hR (Real.sqrt_pos.mpr (by positivity)), by ring⟩
/-- Injectivity of the ambient embedding `hyperboloidToAmbient`. -/
theorem hyperboloidToAmbient_injective : Function.Injective (hyperboloidToAmbient (d := d) hR) :=
  fun _ _ hxy ↦ ofWithMetric_injective (smul_right_injective _ hR.ne' (congrArg Prod.snd hxy))
/-- Equality characterization under `hyperboloidToAmbient`. -/
@[simp] theorem hyperboloidToAmbient_inj {x y : HypM(d, R, hR)} :
    hyperboloidToAmbient hR x = hyperboloidToAmbient hR y ↔ x = y :=
  (hyperboloidToAmbient_injective hR).eq_iff
/-- The range of `hyperboloidToAmbient` is the upper hyperboloid sheet
`hyperboloidVariety d R`. -/
@[simp] theorem range_hyperboloidToAmbient :
    Set.range (hyperboloidToAmbient (d := d) hR) = hyperboloidVariety d R := by
  ext p; refine ⟨by rintro ⟨x, rfl⟩; exact hyperboloidToAmbient_mem hR x, fun ⟨hp1, hpsq⟩ ↦ ?_⟩
  refine ⟨toWithMetric _ (R⁻¹ • p.2), Prod.ext ?_ (by simp [smul_smul, hR.ne'])⟩
  rw [hyperboloidToAmbient_fst, ofWithMetric_toWithMetric, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR), mul_pow]; rw [minkowskiNormSq_def] at hpsq
  have hid : R ^ 2 * (1 + R⁻¹ ^ 2 * ‖p.2‖ ^ 2) = p.1 ^ 2 := by field_simp [hR.ne']; linarith
  rw [← Real.sqrt_sq hp1.le, ← hid, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
/-- Projection `x ↦ x̂` from `HyperboloidModel d R hR` to `HyperboloidModel d 1 zero_lt_one`. -/
def hyperboloidToUnit (x : HypM(d, R, hR)) : HypM(d, 1, zero_lt_one) :=
  toWithMetric HMet(d, 1, zero_lt_one) x.ofWithMetric
/-- Coordinate value of `hyperboloidToUnit` agrees with `x.ofWithMetric`. -/
@[simp] theorem ofWithMetric_hyperboloidToUnit (x : HypM(d, R, hR)) :
    (hyperboloidToUnit hR x).ofWithMetric = x.ofWithMetric := (rfl)
/-- `hyperboloidToUnit` maps `hyperboloidOrigin` to the unit-radius origin. -/
@[simp] theorem hyperboloidToUnit_origin (n : ℕ) :
    hyperboloidToUnit hR (hyperboloidOrigin n R hR) = hyperboloidOrigin n 1 zero_lt_one := (rfl)
/-- Scaling equivariance `x̂ = x / R` in ambient Minkowski coordinates. -/
theorem hyperboloidToAmbient_toUnit (x : HypM(d, R, hR)) :
    hyperboloidToAmbient zero_lt_one (hyperboloidToUnit hR x) = R⁻¹ • hyperboloidToAmbient hR x :=
  Prod.ext (by simp [hyperboloidToAmbient, inv_mul_cancel_left₀ hR.ne'])
    (by simp [hyperboloidToAmbient, inv_smul_smul₀ hR.ne'])
end AmbientAPI

private def toWithMetricIsom {m : ℕ} (g : ContMDiffRiemannianMetric (𝓡 m) ∞ (Euc(m)) TS(m)) :
    let _ : RiemannianBundle TS(m) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc(m)) TS(m) :=
      Bundle.instIsContMDiffRiemannianBundle g
    RiemannianIsometry (𝓡 m) (𝓡 m) (WithMetric g) (Euc(m)) := by
  let _ : RiemannianBundle TS(m) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc(m)) TS(m) :=
    Bundle.instIsContMDiffRiemannianBundle g
  exact { toDiffeomorph := WithMetric.diffeomorph g ∞
          inner_mfderiv' := fun x u v ↦ by
            rw [WithMetric.coe_diffeomorph]; exact (WithMetric.inner_def x u v).symm }

private lemma hasConstantSectionalCurvature_withMetric_iff {m : ℕ}
    (g : ContMDiffRiemannianMetric (𝓡 m) ∞ (Euc(m)) TS(m)) [T2Space (WithMetric g)] (k : ℝ) :
    (CovariantDerivative.leviCivitaConnection (𝓡 m)
      (WithMetric g)).HasConstantSectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 m)) k ↔
      (let _ : RiemannianBundle TS(m) := ⟨g.toRiemannianMetric⟩
       (CovariantDerivative.leviCivitaConnection (𝓡 m) Euc(m)).HasConstantSectionalCurvature
         (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 m)) k) := by
  let _ : RiemannianBundle TS(m) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc(m)) TS(m) :=
    Bundle.instIsContMDiffRiemannianBundle g
  exact ((toWithMetricIsom g).hasConstantSectionalCurvature_iff k).symm

/-- `HyperboloidModel d R hR` has constant sectional curvature `-1 / R²` for `1 ≤ d`. -/
theorem hasConstantSectionalCurvature_hyperboloidModel {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    (CovariantDerivative.leviCivitaConnection (𝓡 d)
      HypM(d, R, hR)).HasConstantSectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 d)) (-1 / R ^ 2) := by
  rcases d with _ | m; · omega
  have : T2Space (WithMetric gHypR(m + 1 - 1, R, hR)) := (WithMetric.homeomorph _).symm.t2Space
  have : T2Space (WithMetric gHypR(m, R, hR)) := (WithMetric.homeomorph _).symm.t2Space
  exact ((toRescaledHypSpace hd hR).hasConstantSectionalCurvature_iff (-1 / R ^ 2)).1 <|
    (hasConstantSectionalCurvature_withMetric_iff gHypR(m, R, hR) (-1 / R ^ 2)).2 <|
      ((hypMetric m).hasConstantSectionalCurvature_leviCivitaConnection_rescale_const_iff
        (sq_pos_of_pos hR) (-1 / R ^ 2)).2 <| by
        rw [show R ^ 2 * (-1 / R ^ 2) = -1 by field_simp [hR.ne']]
        exact (hasConstantSectionalCurvature_withMetric_iff (hypMetric m) (-1)).1
          (hypSpace_hasConstantSectionalCurvature m)

/-- The `d`-dimensional `R`-radius hypersphere has constant sectional curvature `1 / R²`. -/
theorem hasConstantSectionalCurvature_hypersphereOfRadius (d : ℕ) {R : ℝ} (hR : 0 < R) :
    let _ : Fact (Module.finrank ℝ (Euc(d + 1)) = d + 1) := ⟨finrank_euclideanSpace_fin⟩
    let _ : RiemannianBundle (fun x : Sph(d + 1) ↦ TangentSpace (𝓡 d) x) :=
      ⟨(sphereRoundMetricOfRadius R hR).toRiemannianMetric⟩
    (CovariantDerivative.leviCivitaConnection (𝓡 d) Sph(d + 1)).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 d)) (1 / R ^ 2) := by
  let _ : Fact (Module.finrank ℝ (Euc(d + 1)) = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  simpa only [one_div] using
    hasConstantSectionalCurvature_sphereRoundMetricOfRadius (E := Euc(d + 1)) (n := d) hR

/-! ### Part 3: Global Geodesic Distance `d(x, x')` and Unit Projection `ρ(x̂, x̂')` -/

section Distance
variable {d : ℕ} {R : ℝ} (hR : 0 < R)
/-- Global geodesic distance `d(x, y) = R arcosh ([x, y] / R²)` on `HyperboloidModel d R hR`. -/
def hyperboloidDist (x y : HypM(d, R, hR)) : ℝ :=
  R * arcosh (minkowskiBilinearForm d (hyperboloidToAmbient hR x) (hyperboloidToAmbient hR y) /
    R ^ 2)
/-- Unfolding lemma for `hyperboloidDist`. -/
theorem hyperboloidDist_def (x y : HypM(d, R, hR)) : hyperboloidDist hR x y =
    R * arcosh (minkowskiBilinearForm d (hyperboloidToAmbient hR x) (hyperboloidToAmbient hR y) /
      R ^ 2) := (rfl)
private def spatialPairing (n : ℕ) (q : Euc(n) × Euc(n)) : ℝ :=
  sqrt (1 + ‖q.1‖ ^ 2) * sqrt (1 + ‖q.2‖ ^ 2) - ⟪q.1, q.2⟫_ℝ
private lemma spatialPairing_eq (x y : HypM(d, R, hR)) :
    minkowskiBilinearForm d (hyperboloidToAmbient hR x) (hyperboloidToAmbient hR y) / R ^ 2 =
      spatialPairing d (x.ofWithMetric, y.ofWithMetric) := by
  rw [minkowskiBilinearForm_def, hyperboloidToAmbient_fst, hyperboloidToAmbient_fst,
    hyperboloidToAmbient_snd, hyperboloidToAmbient_snd, inner_smul_left, inner_smul_right,
    conj_trivial, spatialPairing]; field_simp [hR.ne']
/-- Spatial-coordinate `arcosh` formula for `hyperboloidDist`. -/
theorem hyperboloidDist_eq_arcosh (x y : HypM(d, R, hR)) : hyperboloidDist hR x y =
    R * arcosh (sqrt (1 + ‖x.ofWithMetric‖ ^ 2) * sqrt (1 + ‖y.ofWithMetric‖ ^ 2) -
      ⟪x.ofWithMetric, y.ofWithMetric⟫_ℝ) := by
  rw [hyperboloidDist_def, spatialPairing_eq hR]; rfl
/-- Logarithmic form `R * log(q + √(q² - 1))` of `hyperboloidDist`. -/
theorem hyperboloidDist_eq_log (x y : HypM(d, R, hR)) :
    let q := minkowskiBilinearForm d (hyperboloidToAmbient hR x) (hyperboloidToAmbient hR y) /
      R ^ 2
    hyperboloidDist hR x y = R * Real.log (q + sqrt (q ^ 2 - 1)) := by
  dsimp only; rw [hyperboloidDist_def, Real.arcosh]
/-- Nonnegativity of `hyperboloidDist`. -/
theorem hyperboloidDist_nonneg (x y : HypM(d, R, hR)) : 0 ≤ hyperboloidDist hR x y :=
  mul_nonneg hR.le (Real.arcosh_nonneg (one_le_minkowskiBilinearForm_div_sq hR
    (hyperboloidToAmbient_mem hR x) (hyperboloidToAmbient_mem hR y)))
/-- Hyperbolic cosine identity `cosh (d(x, y) / R) = [x, y] / R²`. -/
theorem cosh_hyperboloidDist_div (x y : HypM(d, R, hR)) : cosh (hyperboloidDist hR x y / R) =
    minkowskiBilinearForm d (hyperboloidToAmbient hR x) (hyperboloidToAmbient hR y) / R ^ 2 := by
  rw [hyperboloidDist_def, mul_div_cancel_left₀ _ hR.ne', Real.cosh_arcosh
    (one_le_minkowskiBilinearForm_div_sq hR (hyperboloidToAmbient_mem hR x)
      (hyperboloidToAmbient_mem hR y))]
/-- Scaling relation between `hyperboloidDist` and `hypDist` on `HypSpace (d - 1)`. -/
theorem hyperboloidDist_eq_mul_hypDist (hd : 1 ≤ d) (x y : HypM(d, R, hR)) :
    hyperboloidDist hR x y = R * hypDist (toHypSpace hd hR x) (toHypSpace hd hR y) := by
  suffices h : hyperboloidDist hR x y / R = hypDist (toHypSpace hd hR x) (toHypSpace hd hR y) by
    rw [← h, mul_div_cancel₀ _ hR.ne']
  refine Real.cosh_injOn (div_nonneg (hyperboloidDist_nonneg hR x y) hR.le)
    (hypDist_nonneg _ _) ?_
  rw [cosh_hyperboloidDist_div, spatialPairing_eq hR, spatialPairing, cosh_hypDist_eq,
    ofWithMetric_toHypSpace, ofWithMetric_toHypSpace, hypTime_def, hypTime_def,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map]
/-- Self-distance vanishes on `HyperboloidModel d R hR`. -/
@[simp] theorem hyperboloidDist_self (x : HypM(d, R, hR)) : hyperboloidDist hR x x = 0 := by
  rw [hyperboloidDist_def, minkowskiBilinearForm_self, (hyperboloidToAmbient_mem hR x).2,
    div_self (sq_pos_of_pos hR).ne', Real.arcosh_zero, mul_zero]
/-- Symmetry of `hyperboloidDist`. -/
theorem hyperboloidDist_comm (x y : HypM(d, R, hR)) :
    hyperboloidDist hR x y = hyperboloidDist hR y x := by
  rw [hyperboloidDist_def, hyperboloidDist_def, minkowskiBilinearForm_comm]
private lemma eq_of_zero_dim (x y : HypM(0, R, hR)) : x = y :=
  ofWithMetric_injective (Subsingleton.elim _ _)
/-- Triangle inequality for `hyperboloidDist`. -/
theorem hyperboloidDist_triangle (x y z : HypM(d, R, hR)) :
    hyperboloidDist hR x z ≤ hyperboloidDist hR x y + hyperboloidDist hR y z := by
  by_cases hd : 1 ≤ d
  · simp only [hyperboloidDist_eq_mul_hypDist hR hd, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hypDist_triangle _ _ _) hR.le
  · obtain rfl : d = 0 := by omega
    rw [eq_of_zero_dim hR x y, eq_of_zero_dim hR y z]; simp
/-- Definiteness of `hyperboloidDist`. -/
@[simp] theorem hyperboloidDist_eq_zero {x y : HypM(d, R, hR)} :
    hyperboloidDist hR x y = 0 ↔ x = y := by
  by_cases hd : 1 ≤ d
  · rw [hyperboloidDist_eq_mul_hypDist hR hd, mul_eq_zero, or_iff_right hR.ne', hypDist_eq_zero]
    exact ⟨fun h ↦ (toHypSpace hd hR).injective h, congrArg _⟩
  · obtain rfl : d = 0 := by omega
    rw [eq_of_zero_dim hR x y]; simp
/-- Positivity of `hyperboloidDist` on distinct points. -/
@[simp] theorem hyperboloidDist_pos_iff {x y : HypM(d, R, hR)} :
    0 < hyperboloidDist hR x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne, and_iff_right (hyperboloidDist_nonneg hR x y), ne_comm, ne_eq,
    hyperboloidDist_eq_zero hR]
/-- Geodesic distance from `hyperboloidOrigin` is `R * arsinh ‖x‖`. -/
theorem hyperboloidDist_origin_right (x : HypM(d, R, hR)) :
    hyperboloidDist hR (hyperboloidOrigin d R hR) x = R * arsinh ‖x.ofWithMetric‖ := by
  rw [hyperboloidDist_eq_arcosh, ofWithMetric_hyperboloidOrigin, norm_zero, sq, mul_zero,
    add_zero, Real.sqrt_one, one_mul, inner_zero_left, sub_zero, ← Real.cosh_arsinh,
    Real.arcosh_cosh (Real.arsinh_nonneg_iff.mpr (norm_nonneg _))]
private lemma contDiff_spatialPairing (n : ℕ) : ContDiff ℝ ∞ (spatialPairing n) := by
  have ht : ContDiff ℝ ∞ (fun v : Euc(n) ↦ sqrt (1 + ‖v‖ ^ 2)) :=
    (contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt fun _ ↦ by positivity
  exact ((ht.comp contDiff_fst).mul (ht.comp contDiff_snd)).sub
    isBoundedBilinearMap_inner.contDiff
/-- Joint continuity of `hyperboloidDist` on
`HyperboloidModel d R hR × HyperboloidModel d R hR`. -/
theorem continuous_hyperboloidDist :
    Continuous (fun p : HypM(d, R, hR) × HypM(d, R, hR) ↦ hyperboloidDist hR p.1 p.2) := by
  have harg : Continuous (fun p : HypM(d, R, hR) × HypM(d, R, hR) ↦
      spatialPairing d (p.1.ofWithMetric, p.2.ofWithMetric)) :=
    (contDiff_spatialPairing d).continuous.comp
      ((WithMetric.continuous_ofWithMetric.comp continuous_fst).prodMk
        (WithMetric.continuous_ofWithMetric.comp continuous_snd))
  refine ((continuous_const (y := R)).mul (Real.continuousOn_arcosh.comp_continuous harg
    fun p ↦ ?_)).congr fun p ↦ ?_
  · rw [Set.mem_Ici, ← spatialPairing_eq hR]
    exact one_le_minkowskiBilinearForm_div_sq hR (hyperboloidToAmbient_mem hR p.1)
      (hyperboloidToAmbient_mem hR p.2)
  · simp only [Pi.mul_apply, Function.comp_apply, hyperboloidDist_def, spatialPairing_eq hR]
/-- Continuity of `hyperboloidDist hR x₀`. -/
theorem continuous_hyperboloidDist_right (x₀ : HypM(d, R, hR)) :
    Continuous (hyperboloidDist hR x₀) := by
  have hf : Continuous (fun x : HypM(d, R, hR) ↦ (x₀, x)) :=
    continuous_const.prodMk continuous_id'
  have hc := (continuous_hyperboloidDist hR).comp hf
  exact hc
/-- Smoothness of `hyperboloidDist` away from the diagonal. -/
theorem contMDiffOn_hyperboloidDist_offDiag :
    ContMDiffOn ((𝓡 d).prod (𝓡 d)) 𝓘(ℝ) ∞
      (fun p : HypM(d, R, hR) × HypM(d, R, hR) ↦ hyperboloidDist hR p.1 p.2) {p | p.1 ≠ p.2} :=
  fun p hp ↦ ContMDiffAt.contMDiffWithinAt <| by
    have hgt : 1 < spatialPairing d (p.1.ofWithMetric, p.2.ofWithMetric) := by
      rw [← spatialPairing_eq hR, ← cosh_hyperboloidDist_div]
      exact Real.one_lt_cosh.mpr (div_pos ((hyperboloidDist_pos_iff hR).mpr hp) hR).ne'
    have hm : ContMDiff ((𝓡 d).prod (𝓡 d)) 𝓘(ℝ) ∞ (fun q : HypM(d, R, hR) × HypM(d, R, hR) ↦
        spatialPairing d (q.1.ofWithMetric, q.2.ofWithMetric)) :=
      (contDiff_spatialPairing d).contMDiff.comp
        ((WithMetric.contMDiff_ofWithMetric.comp contMDiff_fst).prodMk_space
          (WithMetric.contMDiff_ofWithMetric.comp contMDiff_snd))
    exact ((contMDiffAt_const (c := R)).mul ((Real.contDiffAt_arcosh hgt).contMDiffAt.comp p
      hm.contMDiffAt)).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, hyperboloidDist_def, spatialPairing_eq hR])
/-- Smoothness of `hyperboloidDist hR x₀` away from `x₀`. -/
theorem contMDiffAt_hyperboloidDist_right {x₀ x : HypM(d, R, hR)} (hx : x ≠ x₀) :
    ContMDiffAt (𝓡 d) 𝓘(ℝ) ∞ (hyperboloidDist hR x₀) x := by
  have hp : (x₀, x) ∈ {p : HypM(d, R, hR) × HypM(d, R, hR) | p.1 ≠ p.2} := hx.symm
  have hf : ContMDiffAt (𝓡 d) ((𝓡 d).prod (𝓡 d)) ∞ (fun y : HypM(d, R, hR) ↦ (x₀, y)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact ((contMDiffOn_hyperboloidDist_offDiag hR (x₀, x) hp).contMDiffAt
    ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hp)).comp x hf
end Distance

/-- Unit-hyperboloid geodesic distance `ρ(x̂, ŷ)` on `HyperboloidModel d 1 zero_lt_one`. -/
def unitGeodesicDist {d : ℕ} (x y : HypM(d, 1, zero_lt_one)) : ℝ :=
  hyperboloidDist (d := d) zero_lt_one x y
/-- Unfolding lemma for `unitGeodesicDist`. -/
theorem unitGeodesicDist_def {d : ℕ} (x y : HypM(d, 1, zero_lt_one)) :
    unitGeodesicDist x y = hyperboloidDist (d := d) zero_lt_one x y := (rfl)
/-- Projection identity `ρ(x̂, ŷ) = d(x, y) / R`. -/
@[simp] theorem unitGeodesicDist_toUnit {d : ℕ} {R : ℝ} (hR : 0 < R) (x y : HypM(d, R, hR)) :
    unitGeodesicDist (hyperboloidToUnit hR x) (hyperboloidToUnit hR y) =
      hyperboloidDist hR x y / R := by
  rw [unitGeodesicDist_def, hyperboloidDist_eq_arcosh, hyperboloidDist_eq_arcosh,
    ofWithMetric_hyperboloidToUnit, ofWithMetric_hyperboloidToUnit, one_mul,
    mul_div_cancel_left₀ _ hR.ne']
/-- Minkowski bilinear formula `ρ(x, y) = arcosh [x, y]` on the unit hyperboloid. -/
theorem unitGeodesicDist_eq_arcosh_minkowskiBilinearForm {d : ℕ} (x y : HypM(d, 1, zero_lt_one)) :
    unitGeodesicDist x y = arcosh (minkowskiBilinearForm d
      (hyperboloidToAmbient zero_lt_one x) (hyperboloidToAmbient zero_lt_one y)) := by
  simp [unitGeodesicDist_def, hyperboloidDist_def]

/-! ### Part 4: Standard Geodesic Polar Coordinates and Separation Angle -/

/-- Standard hyperspherical direction vector in `ℝᵈ` parametrized by `(θ, φ)`. -/
def standardSphereCoord (d : ℕ) (θ : Fin (d - 2) → ℝ) (φ : ℝ) : Euc(d) :=
  WithLp.toLp 2 fun k : Fin d ↦
    if hk : k.1 < d - 2 then (∏ j : Fin (d - 2) with j.1 < k.1, sin (θ j)) * cos (θ ⟨k.1, hk⟩)
    else if k.1 = d - 2 then (∏ j : Fin (d - 2), sin (θ j)) * cos φ
    else (∏ j : Fin (d - 2), sin (θ j)) * sin φ
/-- Componentwise evaluation of `standardSphereCoord`. -/
theorem standardSphereCoord_apply (d : ℕ) (θ : Fin (d - 2) → ℝ) (φ : ℝ) (k : Fin d) :
    standardSphereCoord d θ φ k =
      if hk : k.1 < d - 2 then (∏ j : Fin (d - 2) with j.1 < k.1, sin (θ j)) * cos (θ ⟨k.1, hk⟩)
      else if k.1 = d - 2 then (∏ j : Fin (d - 2), sin (θ j)) * cos φ
      else (∏ j : Fin (d - 2), sin (θ j)) * sin φ := (rfl)
/-- Separation-angle product formula for two points in standard hyperspherical coordinates. -/
theorem inner_standardSphereCoord {d : ℕ} (hd : 2 ≤ d) (θ θ' : Fin (d - 2) → ℝ) (φ φ' : ℝ) :
    ⟪standardSphereCoord d θ φ, standardSphereCoord d θ' φ'⟫_ℝ =
      cos (φ - φ') * (∏ i : Fin (d - 2), sin (θ i) * sin (θ' i)) +
        ∑ i : Fin (d - 2), cos (θ i) * cos (θ' i) *
          ∏ j : Fin (d - 2) with j < i, sin (θ j) * sin (θ' j) := by
  let m := d - 2
  let term : ℕ → ℝ := fun n ↦
    standardSphereCoord d θ φ (if h : n < d then ⟨n, h⟩ else ⟨0, by omega⟩) *
      standardSphereCoord d θ' φ' (if h : n < d then ⟨n, h⟩ else ⟨0, by omega⟩)
  have hsum : ⟪standardSphereCoord d θ φ, standardSphereCoord d θ' φ'⟫_ℝ =
      (∑ n ∈ Finset.range m, term n) + term m + term (m + 1) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    have h1 : (∑ k : Fin d, (standardSphereCoord d θ φ).ofLp k *
        (standardSphereCoord d θ' φ').ofLp k) = ∑ k : Fin d, term k.1 :=
      Finset.sum_congr rfl fun k _ ↦ by simp only [term, k.2, ↓reduceDIte]
    rw [h1, Fin.sum_univ_eq_sum_range term d, show d = m + 2 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ]
  have hlt : ∑ n ∈ Finset.range m, term n = ∑ i : Fin m, cos (θ i) * cos (θ' i) *
      ∏ j : Fin m with j < i, sin (θ j) * sin (θ' j) := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hid : i.1 < d := by omega
    have him : i.1 < d - 2 := i.2
    simp only [term, hid, ↓reduceDIte, standardSphereCoord_apply, him]
    rw [show (Finset.univ.filter fun j : Fin (d - 2) ↦ j.1 < i.1) = Finset.univ.filter (· < i)
      from rfl, show (⟨i.1, him⟩ : Fin (d - 2)) = i from rfl, Finset.prod_mul_distrib]; ring
  have hm0 : term m = (∏ j : Fin m, sin (θ j) * sin (θ' j)) * (cos φ * cos φ') := by
    have hmd : m < d := by omega
    have h1 : ¬ m < d - 2 := by omega
    simp only [term, hmd, ↓reduceDIte, standardSphereCoord_apply, h1, m, ↓reduceIte,
      Finset.prod_mul_distrib]; ring
  have hm1 : term (m + 1) = (∏ j : Fin m, sin (θ j) * sin (θ' j)) * (sin φ * sin φ') := by
    have hmd : m + 1 < d := by omega
    have h1 : ¬ (m + 1) < d - 2 := by omega
    have h2 : m + 1 ≠ d - 2 := by omega
    simp only [term, hmd, ↓reduceDIte, standardSphereCoord_apply, h1, h2, ↓reduceIte,
      Finset.prod_mul_distrib, m]; ring
  rw [hsum, hlt, hm0, hm1, Real.cos_sub]; ring

private lemma prod_sin_sq_add_sum_cos_sq (m : ℕ) (θ : Fin m → ℝ) :
    (∏ i : Fin m, sin (θ i) * sin (θ i)) + (∑ i : Fin m, cos (θ i) * cos (θ i) *
      ∏ j : Fin m with j < i, sin (θ j) * sin (θ j)) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast : (∏ j : Fin (m + 1) with j < Fin.last m, sin (θ j) * sin (θ j)) =
        ∏ j : Fin m, sin (θ j.castSucc) * sin (θ j.castSucc) := by
      simp [Finset.prod_filter, Fin.prod_univ_castSucc, Fin.castSucc_lt_last]
    have hcast : ∀ i : Fin m, (∏ j : Fin (m + 1) with j < i.castSucc, sin (θ j) * sin (θ j)) =
        ∏ j : Fin m with j < i, sin (θ j.castSucc) * sin (θ j.castSucc) := fun i ↦ by
      simp [Finset.prod_filter, Fin.prod_univ_castSucc, Fin.castSucc_lt_castSucc_iff,
        not_lt_of_ge (Fin.le_last i.castSucc)]
    rw [hlast]; simp_rw [hcast]
    have htrig : sin (θ (Fin.last m)) * sin (θ (Fin.last m)) +
        cos (θ (Fin.last m)) * cos (θ (Fin.last m)) = 1 := by
      simpa [sq] using Real.sin_sq_add_cos_sq (θ (Fin.last m))
    linear_combination (∏ i : Fin m, sin (θ i.castSucc) * sin (θ i.castSucc)) * htrig +
      ih (fun i ↦ θ i.castSucc)

/-- Every standard hyperspherical vector has Euclidean norm `1` (`2 ≤ d`). -/
@[simp] theorem norm_standardSphereCoord {d : ℕ} (hd : 2 ≤ d) (θ : Fin (d - 2) → ℝ) (φ : ℝ) :
    ‖standardSphereCoord d θ φ‖ = 1 := by
  have hsq : ‖standardSphereCoord d θ φ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_standardSphereCoord hd, sub_self, Real.cos_zero,
      one_mul]; exact prod_sin_sq_add_sum_cos_sq (d - 2) θ
  nlinarith [norm_nonneg (standardSphereCoord d θ φ)]
/-- Every standard hyperspherical vector lies on the unit sphere `S^{d-1}` (`2 ≤ d`). -/
theorem standardSphereCoord_mem_sphere {d : ℕ} (hd : 2 ≤ d) (θ : Fin (d - 2) → ℝ) (φ : ℝ) :
    standardSphereCoord d θ φ ∈ Sph(d) := by
  rw [mem_sphere_zero_iff_norm, norm_standardSphereCoord hd]

/-- Standard geodesic polar parametrization of `HyperboloidModel d R hR` (`2 ≤ d`). -/
def standardGeodesicPolar (d : ℕ) {R : ℝ} (hR : 0 < R) (r : ℝ) (θ : Fin (d - 2) → ℝ) (φ : ℝ) :
    HypM(d, R, hR) := toWithMetric HMet(d, R, hR) (sinh r • standardSphereCoord d θ φ)
/-- Coordinate expression of `standardGeodesicPolar`. -/
@[simp] theorem ofWithMetric_standardGeodesicPolar (d : ℕ) {R : ℝ} (hR : 0 < R) (r : ℝ)
    (θ : Fin (d - 2) → ℝ) (φ : ℝ) :
    (standardGeodesicPolar d hR r θ φ).ofWithMetric = sinh r • standardSphereCoord d θ φ := (rfl)
/-- At `r = 0`, `standardGeodesicPolar` evaluates to `hyperboloidOrigin`. -/
@[simp] theorem standardGeodesicPolar_zero (d : ℕ) {R : ℝ} (hR : 0 < R) (θ : Fin (d - 2) → ℝ)
    (φ : ℝ) : standardGeodesicPolar d hR 0 θ φ = hyperboloidOrigin d R hR :=
  ofWithMetric_injective (by simp)
/-- Ambient Minkowski coordinates of `standardGeodesicPolar` (`2 ≤ d`). -/
theorem hyperboloidToAmbient_standardGeodesicPolar {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    (r : ℝ) (θ : Fin (d - 2) → ℝ) (φ : ℝ) :
    hyperboloidToAmbient hR (standardGeodesicPolar d hR r θ φ) =
      (R * cosh r, (R * sinh r) • standardSphereCoord d θ φ) :=
  Prod.ext (by rw [hyperboloidToAmbient_fst, ofWithMetric_standardGeodesicPolar, norm_smul,
      Real.norm_eq_abs, norm_standardSphereCoord hd, mul_one, sq_abs, ← Real.cosh_sq',
      Real.sqrt_sq (Real.cosh_pos r).le])
    (by rw [hyperboloidToAmbient_snd, ofWithMetric_standardGeodesicPolar, smul_smul])

section PolarOrigin
variable {d : ℕ} {R : ℝ} (hR : 0 < R)
/-- Geodesic polar parametrization centered at `hyperboloidOrigin d R hR` for `u ∈ S^{d-1}`. -/
def geodesicPolarOrigin (r : ℝ) (u : Sph(d)) : HypM(d, R, hR) :=
  toWithMetric HMet(d, R, hR) (sinh r • (u : Euc(d)))
/-- Coordinate expression of `geodesicPolarOrigin`. -/
@[simp] theorem ofWithMetric_geodesicPolarOrigin (r : ℝ) (u : Sph(d)) :
    (geodesicPolarOrigin hR r u).ofWithMetric = sinh r • (u : Euc(d)) := (rfl)
/-- At `r = 0`, `geodesicPolarOrigin` equals `hyperboloidOrigin`. -/
@[simp] theorem geodesicPolarOrigin_zero (u : Sph(d)) :
    geodesicPolarOrigin hR 0 u = hyperboloidOrigin d R hR := ofWithMetric_injective (by simp)
/-- Geodesic distance between two points in geodesic polar coordinates. -/
theorem hyperboloidDist_geodesicPolarOrigin (r r' : ℝ) (u u' : Sph(d)) :
    hyperboloidDist hR (geodesicPolarOrigin hR r u) (geodesicPolarOrigin hR r' u') =
      R * arcosh (cosh r * cosh r' - sinh r * sinh r' * ⟪(u : Euc(d)), u'⟫_ℝ) := by
  rw [hyperboloidDist_eq_arcosh, ofWithMetric_geodesicPolarOrigin,
    ofWithMetric_geodesicPolarOrigin]
  have ht : ∀ (s : ℝ) (v : Sph(d)), sqrt (1 + ‖sinh s • (v : Euc(d))‖ ^ 2) = cosh s :=
    fun s v ↦ by
    rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere v, mul_one, sq_abs, ← Real.cosh_sq',
      Real.sqrt_sq (Real.cosh_pos s).le]
  rw [ht r u, ht r' u', inner_smul_left, inner_smul_right, conj_trivial]; ring_nf
/-- Distance from `hyperboloidOrigin` to `geodesicPolarOrigin hR r u` is `R * r` for `0 ≤ r`. -/
@[simp] theorem hyperboloidDist_origin_geodesicPolarOrigin {r : ℝ} (hr : 0 ≤ r) (u : Sph(d)) :
    hyperboloidDist hR (hyperboloidOrigin d R hR) (geodesicPolarOrigin hR r u) = R * r := by
  rw [← geodesicPolarOrigin_zero hR u, hyperboloidDist_geodesicPolarOrigin, Real.cosh_zero,
    Real.sinh_zero, one_mul, zero_mul, zero_mul, sub_zero, Real.arcosh_cosh hr]
end PolarOrigin

/-! ### Part 5: Volume Scaling, Laplace–Beltrami Scaling, and Polar Calculus on `H_R^d` -/

/-- Homeomorphism of unit spheres `S^{d-1} ⊂ ℝᵈ` and `S^{d-1} ⊂ ℝ^{(d-1)+1}` (`1 ≤ d`). -/
def coordSphereHomeomorph (d : ℕ) (hd : 1 ≤ d) : Sph(d) ≃ₜ Sph((d - 1) + 1) where
  toFun u := ⟨coordFinEquiv d hd u.1, by simp⟩
  invFun v := ⟨(coordFinEquiv d hd).symm v.1, by simp⟩
  left_inv u := Subtype.ext ((coordFinEquiv d hd).symm_apply_apply u.1)
  right_inv v := Subtype.ext ((coordFinEquiv d hd).apply_symm_apply v.1)
  continuous_toFun := ((coordFinEquiv d hd).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((coordFinEquiv d hd).symm.continuous.comp continuous_subtype_val).subtype_mk _
/-- Evaluation of `coordSphereHomeomorph` on the ambient sphere vector. -/
@[simp] theorem coe_coordSphereHomeomorph (d : ℕ) (hd : 1 ≤ d) (u : Sph(d)) :
    ((coordSphereHomeomorph d hd u : Sph((d - 1) + 1)) : Euc((d - 1) + 1)) =
      coordFinEquiv d hd u.1 := (rfl)
/-- Evaluation of `(coordSphereHomeomorph d hd).symm` on the ambient sphere vector. -/
@[simp] theorem coe_coordSphereHomeomorph_symm (d : ℕ) (hd : 1 ≤ d) (v : Sph((d - 1) + 1)) :
    (((coordSphereHomeomorph d hd).symm v : Sph(d)) : Euc(d)) = (coordFinEquiv d hd).symm v.1 :=
  (rfl)
private lemma measurePreserving_coordSphereHomeomorph (d : ℕ) (hd : 1 ≤ d) :
    MeasurePreserving (coordSphereHomeomorph d hd) (volume : Measure (Euc(d))).toSphere
      (volume : Measure (Euc((d - 1) + 1))).toSphere := by
  refine ⟨(coordSphereHomeomorph d hd).measurable, ?_⟩
  have h1 := (coordFinEquiv d hd).map_toSphere (volume : Measure (Euc(d)))
  have h2 : (volume : Measure (Euc(d))).map (coordFinEquiv d hd) = volume :=
    (coordFinEquiv d hd).measurePreserving.map_eq
  exact h2 ▸ (show ⇑(coordSphereHomeomorph d hd) =
    Subtype.map (coordFinEquiv d hd) (fun x hx ↦ by simpa using hx) from rfl) ▸ h1

section PolarAndScaling
variable {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
/-- Geodesic polar parametrization of `HyperboloidModel d R hR` centered at any `x₀` (`1 ≤ d`). -/
def hyperboloidPolarAt (x₀ : HypM(d, R, hR)) (r : ℝ) (u : Sph(d)) : HypM(d, R, hR) :=
  (toHypSpace hd hR).symm (hypPolarAt (toHypSpace hd hR x₀) r (coordSphereHomeomorph d hd u))
/-- Unfolding lemma for `hyperboloidPolarAt`. -/
theorem hyperboloidPolarAt_def (x₀ : HypM(d, R, hR)) (r : ℝ) (u : Sph(d)) :
    hyperboloidPolarAt hd hR x₀ r u =
      (toHypSpace hd hR).symm
        (hypPolarAt (toHypSpace hd hR x₀) r (coordSphereHomeomorph d hd u)) :=
  (rfl)
/-- At `r = 0`, `hyperboloidPolarAt` equals the pole `x₀`. -/
@[simp] theorem hyperboloidPolarAt_zero (x₀ : HypM(d, R, hR)) (u : Sph(d)) :
    hyperboloidPolarAt hd hR x₀ 0 u = x₀ := by simp [hyperboloidPolarAt]
/-- Centered at `hyperboloidOrigin`, `hyperboloidPolarAt` agrees with `geodesicPolarOrigin`. -/
@[simp] theorem hyperboloidPolarAt_origin (r : ℝ) (u : Sph(d)) :
    hyperboloidPolarAt hd hR (hyperboloidOrigin d R hR) r u = geodesicPolarOrigin hR r u :=
  ofWithMetric_injective (by simp [hyperboloidPolarAt, hypPolarOrigin_def])
/-- Distance from `x₀` to `hyperboloidPolarAt hd hR x₀ r u` is `R * r` for `0 ≤ r`. -/
@[simp] theorem hyperboloidDist_hyperboloidPolarAt {r : ℝ} (hr : 0 ≤ r) (x₀ : HypM(d, R, hR))
    (u : Sph(d)) : hyperboloidDist hR x₀ (hyperboloidPolarAt hd hR x₀ r u) = R * r := by
  rw [hyperboloidDist_eq_mul_hypDist hR hd, hyperboloidPolarAt,
    (toHypSpace hd hR).apply_symm_apply, hypDist_hypPolarAt hr]
/-- Pushforward of the Riemannian volume measure of `HyperboloidModel d R hR` to `HypSpace`. -/
theorem riemannianVolume_hyperboloidModel_eq :
    Measure.map (toHypSpace hd hR) μH(d, R, hR) = ENNReal.ofReal (R ^ d) • μHyp(d - 1) := by
  rcases d with _ | m; · omega
  let ι : WithMetric gHypR((m + 1) - 1, R, hR) → HypSpace ((m + 1) - 1) :=
    fun y ↦ toWithMetric (hypMetric ((m + 1) - 1)) y.ofWithMetric
  let j : HypSpace ((m + 1) - 1) → WithMetric gHypR((m + 1) - 1, R, hR) :=
    fun x ↦ { ofWithMetric := x.ofWithMetric }
  have hι : Measurable ι :=
    (WithMetric.continuous_toWithMetric.comp WithMetric.continuous_ofWithMetric).measurable
  have hj : Measurable j :=
    (WithMetric.continuous_toWithMetric.comp WithMetric.continuous_ofWithMetric).measurable
  have hm : Measurable (toRescaledHypSpace hd hR) :=
    (toRescaledHypSpace hd hR).toDiffeomorph.continuous.measurable
  have hcomp : ⇑(toHypSpace hd hR) = ι ∘ ⇑(toRescaledHypSpace hd hR) := by
    funext x; apply ofWithMetric_injective
    dsimp only [Function.comp_apply, ι]
    rw [ofWithMetric_toWithMetric, ofWithMetric_toHypSpace, ofWithMetric_toRescaledHypSpace]
  rw [hcomp, ← Measure.map_map hι hm,
    (RiemannianIsometry.measurePreserving_riemannianVolume (toRescaledHypSpace hd hR)).map_eq,
    WithMetric.riemannianVolume_rescale, withDensity_const, Measure.map_smul _ hj.aemeasurable]
  change Measure.map ι (ENNReal.ofReal ((R ^ 2) ^
      ((Module.finrank ℝ (Euc(((m + 1) - 1) + 1)) : ℝ) / 2)) •
      Measure.map j μHyp((m + 1) - 1)) = ENNReal.ofReal (R ^ (m + 1)) • μHyp((m + 1) - 1)
  rw [Measure.map_smul _ hι.aemeasurable, Measure.map_map hι hj,
    show ι ∘ j = id from rfl, Measure.map_id,
    show (R ^ 2) ^ ((Module.finrank ℝ (Euc(((m + 1) - 1) + 1)) : ℝ) / 2) = R ^ (m + 1) from by
      rw [finrank_euclideanSpace_fin, show ((m + 1) - 1) + 1 = m + 1 by omega,
        ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le,
        show ((2 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / 2) = ((m + 1 : ℕ) : ℝ) by ring,
        Real.rpow_natCast]]
/-- Change-of-variables formula for integrals over `HyperboloidModel d R hR` to `HypSpace`. -/
theorem integral_hyperboloidModel_eq_hypSpace (f : HypM(d, R, hR) → ℝ) :
    ∫ x, f x ∂μH(d, R, hR) = R ^ d * ∫ y, f ((toHypSpace hd hR).symm y) ∂μHyp(d - 1) := by
  have hemb : MeasurableEmbedding (toHypSpace hd hR) := by
    simpa using (toHypSpace hd hR).toHomeomorph.measurableEmbedding
  have hrew : ∫ x, f x ∂μH(d, R, hR) =
      ∫ y, f ((toHypSpace hd hR).symm y) ∂Measure.map (toHypSpace hd hR) μH(d, R, hR) := by
    rw [hemb.integral_map]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
  rw [hrew, riemannianVolume_hyperboloidModel_eq hd hR, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le d)]
/-- Equivalence of integrability on `HyperboloidModel d R hR` and `HypSpace (d - 1)`. -/
theorem integrable_hyperboloidModel_iff_hypSpace (f : HypM(d, R, hR) → ℝ) :
    Integrable f μH(d, R, hR) ↔
      Integrable (fun y ↦ f ((toHypSpace hd hR).symm y)) μHyp(d - 1) := by
  have hemb : MeasurableEmbedding (toHypSpace hd hR) := by
    simpa using (toHypSpace hd hR).toHomeomorph.measurableEmbedding
  have h1 : Integrable (fun y ↦ f ((toHypSpace hd hR).symm y))
      (Measure.map (toHypSpace hd hR) μH(d, R, hR)) ↔ Integrable f μH(d, R, hR) := by
    rw [hemb.integrable_map_iff]; exact integrable_congr (Eventually.of_forall fun x ↦ by simp)
  rw [← h1, riemannianVolume_hyperboloidModel_eq hd hR,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr (pow_pos hR d)).ne' ENNReal.ofReal_ne_top]
/-- Equivalence of local integrability on `HyperboloidModel d R hR` and `HypSpace (d - 1)`. -/
theorem locallyIntegrable_hyperboloidModel_iff_hypSpace (f : HypM(d, R, hR) → ℝ) :
    LocallyIntegrable f μH(d, R, hR) ↔
      LocallyIntegrable (fun y ↦ f ((toHypSpace hd hR).symm y)) μHyp(d - 1) := by
  have hmap := locallyIntegrable_map_homeomorph (toHypSpace hd hR).toHomeomorph
    (f := fun y ↦ f ((toHypSpace hd hR).symm y)) (μ := μH(d, R, hR))
  rw [Diffeomorph.coe_toHomeomorph, riemannianVolume_hyperboloidModel_eq hd hR,
    show ((fun y ↦ f ((toHypSpace hd hR).symm y)) ∘ ⇑(toHypSpace hd hR)) = f from
      funext fun x ↦ by simp] at hmap
  refine hmap.symm.trans (forall_congr' fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    by simp only [IntegrableOn, Measure.restrict_smul,
      integrable_smul_measure (ENNReal.ofReal_pos.mpr (pow_pos hR d)).ne' ENNReal.ofReal_ne_top])
/-- Polar integration formula
`∫_{H_R^d} f dvol_g = R^d ∫_0^∞ (∫_{S^{d-1}} f dω) sinh^{d-1} r dr`. -/
theorem integral_hyperboloidModel_eq_polar (x₀ : HypM(d, R, hR)) {f : HypM(d, R, hR) → ℝ}
    (hf : Integrable f μH(d, R, hR)) :
    ∫ x, f x ∂μH(d, R, hR) = R ^ d * ∫ r in Ioi (0 : ℝ),
      (∫ u : Sph(d), f (hyperboloidPolarAt hd hR x₀ r u) ∂(volume : Measure (Euc(d))).toSphere) *
        sinh r ^ (d - 1) := by
  rw [integral_hyperboloidModel_eq_hypSpace hd hR f, integral_hypSpace_eq_polar
    (toHypSpace hd hR x₀) ((integrable_hyperboloidModel_iff_hypSpace hd hR f).1 hf)]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ congrArg (· * _) ?_; symm
  simpa only [hyperboloidPolarAt_def] using
    (measurePreserving_coordSphereHomeomorph d hd).integral_comp
      (coordSphereHomeomorph d hd).measurableEmbedding
      (fun θ ↦ f ((toHypSpace hd hR).symm (hypPolarAt (toHypSpace hd hR x₀) r θ)))
end PolarAndScaling

private lemma laplaceBeltrami_withMetric {m : ℕ}
    (g : ContMDiffRiemannianMetric (𝓡 m) ∞ (Euc(m)) TS(m))
    {v : Euc(m) → ℝ} {z : Euc(m)} (hv : ContMDiffAt (𝓡 m) 𝓘(ℝ) 2 v z) :
    laplaceBeltrami (𝓡 m) (v ∘ ofWithMetric) (toWithMetric g z) =
      (let _ : RiemannianBundle TS(m) := ⟨g.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle (𝓡 m) 1 (Euc(m)) TS(m) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        laplaceBeltrami (𝓡 m) v z) := by
  let _ : RiemannianBundle TS(m) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc(m)) TS(m) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContMDiffRiemannianBundle (𝓡 m) 1 (Euc(m)) TS(m) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hz : toWithMetricIsom g (toWithMetric g z) = z := by
    rw [← RiemannianIsometry.coe_toDiffeomorph, toWithMetricIsom, WithMetric.coe_diffeomorph,
      ofWithMetric_toWithMetric]
  have hcomp : v ∘ ofWithMetric = v ∘ ⇑(toWithMetricIsom g) := by
    funext y; rw [Function.comp_apply, Function.comp_apply,
      ← RiemannianIsometry.coe_toDiffeomorph, toWithMetricIsom, WithMetric.coe_diffeomorph]
  rw [hcomp, (toWithMetricIsom g).laplaceBeltrami_comp (x := toWithMetric g z) (hz.symm ▸ hv), hz]

private lemma laplaceBeltrami_withMetric_const_rescale {m : ℕ}
    (g : ContMDiffRiemannianMetric (𝓡 m) ∞ (Euc(m)) TS(m))
    {c : ℝ} (hc : 0 < c) {v : Euc(m) → ℝ} {z : Euc(m)}
    (hv : ContMDiffAt (𝓡 m) 𝓘(ℝ) 2 v z) :
    laplaceBeltrami (𝓡 m) (v ∘ ofWithMetric)
      (toWithMetric (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)) z) =
      c⁻¹ * laplaceBeltrami (𝓡 m) (v ∘ ofWithMetric) (toWithMetric g z) := by
  rw [laplaceBeltrami_withMetric (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)) hv,
    laplaceBeltrami_withMetric g hv]
  have h1 := g.laplaceBeltrami_rescale (by simp : (1 : ℕ∞ω) ≤ ∞) contMDiff_const (fun _ ↦ hc) hv
  let _ : RiemannianBundle TS(m) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 m) 1 (Euc(m)) TS(m) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  simpa [mgradient_const] using h1

section LaplaceScaling
variable {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
/-- Pointwise scaling of the Laplace–Beltrami operator between `HyperboloidModel d R hR` and
`HypSpace (d - 1)`. -/
theorem laplaceBeltrami_hyperboloidModel_at {u : HypM(d, R, hR) → ℝ} {x : HypM(d, R, hR)}
    (hu : ContMDiffAt (𝓡 d) 𝓘(ℝ) 2 u x) : laplaceBeltrami (𝓡 d) u x =
      R⁻¹ ^ 2 * laplaceBeltrami (𝓡 ((d - 1) + 1)) (u ∘ (toHypSpace hd hR).symm)
        (toHypSpace hd hR x) := by
  let z₀ := coordFinEquiv d hd x.ofWithMetric
  let v : Euc((d - 1) + 1) → ℝ :=
    (u ∘ ⇑(toHypSpace hd hR).symm) ∘ toWithMetric (hypMetric (d - 1))
  have hx' : (toHypSpace hd hR).symm (toWithMetric (hypMetric (d - 1)) z₀) = x :=
    ofWithMetric_injective (by simp [z₀])
  have hu_symm : ContMDiffAt (𝓡 ((d - 1) + 1)) 𝓘(ℝ) 2 (u ∘ ⇑(toHypSpace hd hR).symm)
      (toWithMetric (hypMetric (d - 1)) z₀) :=
    ContMDiffAt.comp (toWithMetric (hypMetric (d - 1)) z₀) (hx'.symm ▸ hu)
      (((toHypSpace hd hR).symm.contMDiff.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contMDiffAt)
  have hv : ContMDiffAt (𝓡 ((d - 1) + 1)) 𝓘(ℝ) 2 v z₀ :=
    hu_symm.comp z₀ (WithMetric.contMDiff_toWithMetric (I := 𝓡 ((d - 1) + 1))
      (g := hypMetric (d - 1)) (k := 2)).contMDiffAt
  have hu_eq : u = (v ∘ ofWithMetric) ∘ toRescaledHypSpace hd hR := by
    funext z; congr 1; exact (ofWithMetric_injective (by simp)).symm
  have hvR : ContMDiffAt (𝓡 ((d - 1) + 1)) 𝓘(ℝ) 2 (v ∘ ofWithMetric)
      (toRescaledHypSpace hd hR x) :=
    ContMDiffAt.comp (toRescaledHypSpace hd hR x) (by simpa [z₀] using hv)
      (WithMetric.contMDiff_ofWithMetric (I := 𝓡 ((d - 1) + 1))
        (g := gHypR(d - 1, R, hR)) (k := 2)).contMDiffAt
  have h1 := (toRescaledHypSpace hd hR).laplaceBeltrami_comp (x := x) hvR
  rw [← hu_eq] at h1
  have hA : toRescaledHypSpace hd hR x = toWithMetric gHypR(d - 1, R, hR) z₀ :=
    ofWithMetric_injective (by simp [z₀])
  have hB : v ∘ ofWithMetric = u ∘ ⇑(toHypSpace hd hR).symm := funext fun _ ↦ by simp [v]
  have hC : toHypSpace hd hR x = toWithMetric (hypMetric (d - 1)) z₀ :=
    ofWithMetric_injective (by simp [z₀])
  rw [h1, hA, hC, laplaceBeltrami_withMetric_const_rescale (hypMetric (d - 1))
    (sq_pos_of_pos hR) hv, inv_pow]
  congr 2
/-- Global scaling of the Laplace–Beltrami operator for `C²` functions on `H_R^d`. -/
theorem laplaceBeltrami_hyperboloidModel_eq {u : HypM(d, R, hR) → ℝ}
    (hu : ContMDiff (𝓡 d) 𝓘(ℝ) 2 u) (x : HypM(d, R, hR)) :
    laplaceBeltrami (𝓡 d) u x = R⁻¹ ^ 2 * laplaceBeltrami (𝓡 ((d - 1) + 1))
      (u ∘ (toHypSpace hd hR).symm) (toHypSpace hd hR x) :=
  laplaceBeltrami_hyperboloidModel_at hd hR hu.contMDiffAt
/-- Geodesic polar decomposition of the Laplace–Beltrami operator on `HyperboloidModel d R hR`. -/
theorem laplaceBeltrami_hyperboloidPolarAt {x₀ : HypM(d, R, hR)} {u : HypM(d, R, hR) → ℝ}
    {r : ℝ} (hr : 0 < r) (θ : Sph((d - 1) + 1))
    (hu : ContMDiffAt (𝓡 d) 𝓘(ℝ) 2 u
      (hyperboloidPolarAt hd hR x₀ r ((coordSphereHomeomorph d hd).symm θ))) :
    let s := (coordSphereHomeomorph d hd).symm
    laplaceBeltrami (𝓡 d) u (hyperboloidPolarAt hd hR x₀ r (s θ)) =
      R⁻¹ ^ 2 * (deriv (deriv (fun t ↦ u (hyperboloidPolarAt hd hR x₀ t (s θ)))) r +
        ((d - 1 : ℕ) : ℝ) * (cosh r / sinh r) *
          deriv (fun t ↦ u (hyperboloidPolarAt hd hR x₀ t (s θ))) r +
        (sinh r)⁻¹ ^ 2 * laplaceBeltrami (𝓡 (d - 1))
          (fun q ↦ u (hyperboloidPolarAt hd hR x₀ r (s q))) θ) := by
  intro s
  let _ : Fact (Module.finrank ℝ (Euc((d - 1) + 1)) = (d - 1) + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [laplaceBeltrami_hyperboloidModel_at hd hR hu]
  have hp : toHypSpace hd hR (hyperboloidPolarAt hd hR x₀ r (s θ)) =
      hypPolarAt (toHypSpace hd hR x₀) r θ := by simp [hyperboloidPolarAt, s]
  have hu' : ContMDiffAt (𝓡 ((d - 1) + 1)) 𝓘(ℝ) 2 (u ∘ (toHypSpace hd hR).symm)
      (hypPolarAt (toHypSpace hd hR x₀) r θ) := by
    rw [← hp]
    exact ContMDiffAt.comp _ (((toHypSpace hd hR).symm_apply_apply _).symm ▸ hu)
      (((toHypSpace hd hR).symm.contMDiff.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contMDiffAt)
  rw [hp, laplaceBeltrami_hypPolarAt hr θ hu']
  simp only [Function.comp_apply, hyperboloidPolarAt_def, s, Homeomorph.apply_symm_apply]
/-- Radial Laplace–Beltrami formula for functions of `hyperboloidDist hR x₀ z / R`. -/
theorem laplaceBeltrami_radial_hyperboloidModel (x₀ : HypM(d, R, hR)) {x : HypM(d, R, hR)}
    (hx : x ≠ x₀) {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g (hyperboloidDist hR x₀ x / R)) :
    laplaceBeltrami (𝓡 d) (fun z ↦ g (hyperboloidDist hR x₀ z / R)) x =
      R⁻¹ ^ 2 * (deriv (deriv g) (hyperboloidDist hR x₀ x / R) + ((d - 1 : ℕ) : ℝ) *
        (cosh (hyperboloidDist hR x₀ x / R) / sinh (hyperboloidDist hR x₀ x / R)) *
        deriv g (hyperboloidDist hR x₀ x / R)) := by
  by_cases hd : 1 ≤ d
  · let _ : Fact (Module.finrank ℝ (Euc((d - 1) + 1)) = (d - 1) + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    set r := hyperboloidDist hR x₀ x / R
    have hr : 0 < r := div_pos ((hyperboloidDist_pos_iff hR).mpr hx.symm) hR
    set y₀ := toHypSpace hd hR x₀; set y := toHypSpace hd hR x
    have hy : y ≠ y₀ := (toHypSpace hd hR).injective.ne hx
    have hr_eq : r = hypDist y₀ y := by
      simp [r, y₀, y, hyperboloidDist_eq_mul_hypDist hR hd, mul_div_cancel_left₀ _ hR.ne']
    have hu : ContMDiffAt (𝓡 d) 𝓘(ℝ) 2 (fun z ↦ g (hyperboloidDist hR x₀ z / R)) x :=
      hg.contMDiffAt.comp x (((contMDiffAt_hyperboloidDist_right hR hx).div_const R).of_le
        (by simp : (2 : ℕ∞ω) ≤ ∞))
    rw [laplaceBeltrami_hyperboloidModel_at hd hR hu,
      show ((fun z ↦ g (hyperboloidDist hR x₀ z / R)) ∘ (toHypSpace hd hR).symm) =
        fun w ↦ g (hypDist y₀ w) from funext fun w ↦ by
          simp [y₀, hyperboloidDist_eq_mul_hypDist hR hd, mul_div_cancel_left₀ _ hR.ne']]
    set θ := hypPolarDir y₀ y
    have hpol : hypPolarAt y₀ r θ = toHypSpace hd hR x :=
      hr_eq ▸ hypPolarAt_hypDist_hypPolarDir hy
    have hw_md : ContMDiffAt (𝓡 ((d - 1) + 1)) 𝓘(ℝ) 2 (fun w ↦ g (hypDist y₀ w))
        (hypPolarAt y₀ r θ) := hpol.symm ▸ (hr_eq ▸ hg).contMDiffAt.comp y
          ((contMDiffAt_hypDist_right hy).of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
    rw [← hpol, laplaceBeltrami_hypPolarAt hr θ hw_md]
    have hev : (fun t ↦ g (hypDist y₀ (hypPolarAt y₀ t θ))) =ᶠ[𝓝 r] g := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with t (ht : 0 < t); rw [hypDist_hypPolarAt ht.le]
    rw [hev.deriv_eq, (hev.deriv).deriv_eq,
      show (fun q ↦ g (hypDist y₀ (hypPolarAt y₀ r q))) = fun _ ↦ g r from
        funext fun _ ↦ by rw [hypDist_hypPolarAt hr.le],
      laplaceBeltrami_const, mul_zero, add_zero]
  · obtain rfl : d = 0 := by omega
    exact absurd (eq_of_zero_dim hR x x₀) hx
end LaplaceScaling

/-! ### Part 6: Distributional Fundamental Solution and Off-Diagonal Kernel API -/

/-- `u : H_R^d → ℝ` is a distributional fundamental solution of `-Δ` centered at `x' ∈ H_R^d`. -/
def IsFundamentalSolutionAt {d : ℕ} {R : ℝ} (hR : 0 < R) (x' : HypM(d, R, hR))
    (u : HypM(d, R, hR) → ℝ) : Prop :=
  LocallyIntegrable u μH(d, R, hR) ∧ ∀ φ : HypM(d, R, hR) → ℝ,
    ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      ∫ x, (-laplaceBeltrami (𝓡 d) φ x) * u x ∂μH(d, R, hR) = φ x'
/-- Off-diagonal domain `(H_R^d × H_R^d) \ {(x, x) : x ∈ H_R^d}`. -/
abbrev HyperboloidOffDiag (d : ℕ) (R : ℝ) (hR : 0 < R) :=
  {p : HypM(d, R, hR) × HypM(d, R, hR) // p.1 ≠ p.2}

section FundamentalSolutionAPI
variable {d : ℕ} {R : ℝ} {hR : 0 < R}
/-- Characterization of `IsFundamentalSolutionAt hR x' u`. -/
@[simp] theorem isFundamentalSolutionAt_iff {x' : HypM(d, R, hR)} {u : HypM(d, R, hR) → ℝ} :
    IsFundamentalSolutionAt hR x' u ↔ LocallyIntegrable u μH(d, R, hR) ∧ ∀ φ : HypM(d, R, hR) → ℝ,
      ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        ∫ x, (-laplaceBeltrami (𝓡 d) φ x) * u x ∂μH(d, R, hR) = φ x' := Iff.rfl
private lemma integrable_neg_laplaceBeltrami_mul {u φ : HypM(d, R, hR) → ℝ}
    (hu : LocallyIntegrable u μH(d, R, hR)) (hφ : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ)
    (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ (-laplaceBeltrami (𝓡 d) φ x) * u x) μH(d, R, hR) := by
  let _ : IsManifold (𝓡 d) ((1 : ℕ∞ω) + 1) HypM(d, R, hR) := inferInstance
  have hc : ContMDiff (𝓡 d) 𝓘(ℝ) 0 (laplaceBeltrami (𝓡 d) φ) := by
    rw [show laplaceBeltrami (𝓡 d) φ = divergence (𝓡 d) (mgradient (𝓡 d) φ) from
      funext fun _ ↦ laplaceBeltrami_def ..]
    exact contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
      (by simpa using contMDiff_mgradient (n := 1) (hφ.of_le (by simp : (1 + 1 : ℕ∞ω) ≤ ∞)))
  exact hu.integrable_smul_left_of_hasCompactSupport hc.continuous.neg
    (hφc.laplaceBeltrami (𝓡 d)).neg
/-- Adding a smooth harmonic function to a fundamental solution yields a fundamental solution. -/
theorem IsFundamentalSolutionAt.add_harmonic {x' : HypM(d, R, hR)} {u h : HypM(d, R, hR) → ℝ}
    (hu : IsFundamentalSolutionAt hR x' u) (hh : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ h)
    (hharm : ∀ x, laplaceBeltrami (𝓡 d) h x = 0) :
    IsFundamentalSolutionAt hR x' (fun x ↦ u x + h x) := by
  refine ⟨hu.1.add hh.continuous.locallyIntegrable, fun φ hφ hφc ↦ ?_⟩
  have hgreen := integral_mul_laplaceBeltrami_right_eq_left
    (hφ.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)) hφc (hh.of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
  have hh0 : ∫ x, (-laplaceBeltrami (𝓡 d) φ x) * h x ∂μH(d, R, hR) = 0 := by
    simp_rw [neg_mul, integral_neg, ← hgreen, hharm, mul_zero, integral_zero, neg_zero]
  simp_rw [mul_add]; rw [integral_add (integrable_neg_laplaceBeltrami_mul hu.1 hφ hφc)
    (integrable_neg_laplaceBeltrami_mul hh.continuous.locallyIntegrable hφ hφc),
    hu.2 φ hφ hφc, hh0, add_zero]
/-- The difference of two fundamental solutions at `x'` is distributionally harmonic. -/
theorem IsFundamentalSolutionAt.integral_laplaceBeltrami_mul_sub_eq_zero {x' : HypM(d, R, hR)}
    {u v : HypM(d, R, hR) → ℝ} (hu : IsFundamentalSolutionAt hR x' u)
    (hv : IsFundamentalSolutionAt hR x' v) {φ : HypM(d, R, hR) → ℝ}
    (hφ : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, laplaceBeltrami (𝓡 d) φ x * (u x - v x) ∂μH(d, R, hR) = 0 := by
  have hsub := integral_sub (integrable_neg_laplaceBeltrami_mul hu.1 hφ hφc)
    (integrable_neg_laplaceBeltrami_mul hv.1 hφ hφc)
  rw [hu.2 φ hφ hφc, hv.2 φ hφ hφc, sub_self] at hsub
  rw [show (fun x ↦ laplaceBeltrami (𝓡 d) φ x * (u x - v x)) =
      fun x ↦ -((-laplaceBeltrami (𝓡 d) φ x) * u x - (-laplaceBeltrami (𝓡 d) φ x) * v x) from
      funext fun _ ↦ by ring, integral_neg, hsub, neg_zero]
/-- Slice zero-extension `x ↦ H(x, x')` (with value `0` on the diagonal `x = x'`). -/
def extendByZeroDiag (H : HyperboloidOffDiag d R hR → ℝ) (x' x : HypM(d, R, hR)) : ℝ :=
  @dite ℝ (x ≠ x') (Classical.dec _) (fun h ↦ H ⟨(x, x'), h⟩) (fun _ ↦ 0)
/-- Diagonal value of `extendByZeroDiag H x'` is `0`. -/
@[simp] theorem extendByZeroDiag_self (H : HyperboloidOffDiag d R hR → ℝ) (x' : HypM(d, R, hR)) :
    extendByZeroDiag H x' x' = 0 := by simp [extendByZeroDiag]
/-- Off-diagonal evaluation of `extendByZeroDiag H x'`. -/
theorem extendByZeroDiag_of_ne (H : HyperboloidOffDiag d R hR → ℝ) {x' x : HypM(d, R, hR)}
    (hx : x ≠ x') : extendByZeroDiag H x' x = H ⟨(x, x'), hx⟩ := by simp [extendByZeroDiag, hx]
/-- Two-variable zero-extension of an off-diagonal kernel `H : HyperboloidOffDiag d R hR → ℝ`. -/
def extendByZeroDiagProd (H : HyperboloidOffDiag d R hR → ℝ)
    (p : HypM(d, R, hR) × HypM(d, R, hR)) : ℝ := extendByZeroDiag H p.2 p.1
/-- Curried evaluation of `extendByZeroDiagProd`. -/
@[simp] theorem extendByZeroDiagProd_mk (H : HyperboloidOffDiag d R hR → ℝ)
    (x x' : HypM(d, R, hR)) : extendByZeroDiagProd H (x, x') = extendByZeroDiag H x' x := (rfl)
/-- Off-diagonal smoothness of `extendByZeroDiagProd H` via an ambient extension `H_ext`. -/
@[simp] theorem contMDiffOn_extendByZeroDiagProd_iff (H : HyperboloidOffDiag d R hR → ℝ) :
    ContMDiffOn ((𝓡 d).prod (𝓡 d)) 𝓘(ℝ) ∞ (extendByZeroDiagProd H) {p | p.1 ≠ p.2} ↔
      ∃ H_ext : HypM(d, R, hR) × HypM(d, R, hR) → ℝ,
        ContMDiffOn ((𝓡 d).prod (𝓡 d)) 𝓘(ℝ) ∞ H_ext {p | p.1 ≠ p.2} ∧
          ∀ p : HyperboloidOffDiag d R hR, H p = H_ext p.1 :=
  ⟨fun h ↦ ⟨extendByZeroDiagProd H, h, fun ⟨_, hp⟩ ↦ (extendByZeroDiag_of_ne H hp).symm⟩,
    fun ⟨_, hsm, heq⟩ ↦ hsm.congr fun p hp ↦ (extendByZeroDiag_of_ne H hp).trans (heq ⟨p, hp⟩)⟩
end FundamentalSolutionAPI

/-- Transport of `IsFundamentalSolutionAt` along `toHypSpace hd hR` to `HypSpace (d - 1)`. -/
theorem isFundamentalSolutionAt_iff_hypSpace {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (x' : HypM(d, R, hR)) (u : HypM(d, R, hR) → ℝ) :
    IsFundamentalSolutionAt hR x' u ↔
      LocallyIntegrable (fun y ↦ u ((toHypSpace hd hR).symm y)) μHyp(d - 1) ∧
        ∀ ψ : HypSpace (d - 1) → ℝ, ContMDiff (𝓡 ((d - 1) + 1)) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
          R ^ d * R⁻¹ ^ 2 * ∫ y, (-laplaceBeltrami (𝓡 ((d - 1) + 1)) ψ y) *
            u ((toHypSpace hd hR).symm y) ∂μHyp(d - 1) = ψ (toHypSpace hd hR x') := by
  rw [isFundamentalSolutionAt_iff, locallyIntegrable_hyperboloidModel_iff_hypSpace hd hR]
  have hint : ∀ φ : HypM(d, R, hR) → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ φ →
      ∫ x, (-laplaceBeltrami (𝓡 d) φ x) * u x ∂μH(d, R, hR) = R ^ d * R⁻¹ ^ 2 *
        ∫ y, (-laplaceBeltrami (𝓡 ((d - 1) + 1)) (φ ∘ (toHypSpace hd hR).symm) y) *
          u ((toHypSpace hd hR).symm y) ∂μHyp(d - 1) := fun φ hφ ↦ by
    rw [integral_hyperboloidModel_eq_hypSpace hd hR]
    have hlap : ∀ y, (-laplaceBeltrami (𝓡 d) φ ((toHypSpace hd hR).symm y)) *
        u ((toHypSpace hd hR).symm y) = R⁻¹ ^ 2 *
          ((-laplaceBeltrami (𝓡 ((d - 1) + 1)) (φ ∘ (toHypSpace hd hR).symm) y) *
            u ((toHypSpace hd hR).symm y)) := fun y ↦ by
      rw [laplaceBeltrami_hyperboloidModel_eq hd hR (hφ.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)),
        (toHypSpace hd hR).apply_symm_apply]; ring
    simp_rw [hlap, integral_const_mul, ← mul_assoc]
  refine and_congr_right' ⟨fun h ψ hψ hψc ↦ ?_, fun h φ hφ hφc ↦ ?_⟩
  · have h1 := h (ψ ∘ toHypSpace hd hR) (hψ.comp (toHypSpace hd hR).contMDiff)
      (hψc.comp_homeomorph (toHypSpace hd hR).toHomeomorph)
    rw [hint _ (hψ.comp (toHypSpace hd hR).contMDiff),
      show (ψ ∘ toHypSpace hd hR) ∘ (toHypSpace hd hR).symm = ψ from funext fun _ ↦ by simp] at h1
    exact h1
  · rw [hint φ hφ]
    simpa using h (φ ∘ (toHypSpace hd hR).symm) (hφ.comp (toHypSpace hd hR).symm.contMDiff)
      (hφc.comp_homeomorph (toHypSpace hd hR).symm.toHomeomorph)

/-- `H` is a smooth off-diagonal fundamental solution of `-Δ` on `HyperboloidModel d R hR`. -/
def IsSmoothFundamentalSolution {d : ℕ} {R : ℝ} (hR : 0 < R)
    (H : HyperboloidOffDiag d R hR → ℝ) : Prop :=
  ContMDiffOn ((𝓡 d).prod (𝓡 d)) 𝓘(ℝ) ∞ (extendByZeroDiagProd H) {p | p.1 ≠ p.2} ∧
    ∀ x' : HypM(d, R, hR), IsFundamentalSolutionAt hR x' (extendByZeroDiag H x')
/-- Characterization of `IsSmoothFundamentalSolution hR H`. -/
@[simp] theorem isSmoothFundamentalSolution_iff {d : ℕ} {R : ℝ} {hR : 0 < R}
    {H : HyperboloidOffDiag d R hR → ℝ} : IsSmoothFundamentalSolution hR H ↔
      ContMDiffOn ((𝓡 d).prod (𝓡 d)) 𝓘(ℝ) ∞ (extendByZeroDiagProd H) {p | p.1 ≠ p.2} ∧
        ∀ x' : HypM(d, R, hR), IsFundamentalSolutionAt hR x' (extendByZeroDiag H x') := Iff.rfl

/-! ### Part 7: Section 2 Discrepancy Counterexamples and Sharp Repairs -/

/-- The boost map `(x₀, x₁) ↦ (-x₁ sinh α + x₀ cosh α, -x₁ cosh α - x₀ sinh α)` on `ℝ × ℝᵈ`. -/
def paperHyperbolicBoost {d : ℕ} (hd : 1 ≤ d) (α : ℝ) (x : ℝ × Euc(d)) : ℝ × Euc(d) :=
  (-x.2 ⟨0, hd⟩ * sinh α + x.1 * cosh α, WithLp.toLp 2 fun i : Fin d ↦
    if i = ⟨0, hd⟩ then -x.2 ⟨0, hd⟩ * cosh α - x.1 * sinh α else x.2 i)
/-- The proper Lorentz boost `(x₀, x₁) ↦ (-x₁ sinh α + x₀ cosh α, x₁ cosh α - x₀ sinh α)`. -/
def repairedHyperbolicBoost {d : ℕ} (hd : 1 ≤ d) (α : ℝ) (x : ℝ × Euc(d)) : ℝ × Euc(d) :=
  (-x.2 ⟨0, hd⟩ * sinh α + x.1 * cosh α, WithLp.toLp 2 fun i : Fin d ↦
    if i = ⟨0, hd⟩ then x.2 ⟨0, hd⟩ * cosh α - x.1 * sinh α else x.2 i)

/-- Counterexample showing `paperHyperbolicBoost` fails to send `(cosh 1, sinh 1, 0, …)` to the
origin `(1, 0, …)`. -/
theorem paperBoostPlane_counterexample {d : ℕ} (hd : 1 ≤ d) :
    let e₀ : Fin d := ⟨0, hd⟩
    let p : ℝ × Euc(d) := (cosh 1, sinh 1 • EuclideanSpace.single e₀ 1)
    p ∈ hyperboloidVariety d 1 ∧
      paperHyperbolicBoost hd 1 p = (1, (-2 * sinh 1 * cosh 1) • EuclideanSpace.single e₀ 1) ∧
      paperHyperbolicBoost hd 1 p ≠
        hyperboloidToAmbient zero_lt_one (hyperboloidOrigin d 1 zero_lt_one) := by
  intro e₀ p; have hch := Real.cosh_sq_sub_sinh_sq 1
  have he1 : (EuclideanSpace.single e₀ (1 : ℝ)) e₀ = 1 := by simp
  have hn1 : ‖EuclideanSpace.single e₀ (1 : ℝ)‖ = 1 := by simp
  refine ⟨⟨Real.cosh_pos 1, ?_⟩, Prod.ext ?_ ?_, fun heq ↦ ?_⟩
  · rw [minkowskiNormSq_def, norm_smul, Real.norm_eq_abs, hn1, mul_one, sq_abs, one_pow]
    exact hch
  · change -(sinh 1 * (EuclideanSpace.single e₀ (1 : ℝ)) e₀) * sinh 1 + cosh 1 * cosh 1 = 1
    rw [he1]; linarith
  · ext i; by_cases hi : i = e₀
    · subst hi; simp [paperHyperbolicBoost, p, e₀]; ring
    · simp [paperHyperbolicBoost, p, e₀, hi]
  · have h2 := congrArg (fun q : ℝ × Euc(d) ↦ q.2 e₀) heq
    change -(sinh 1 * (EuclideanSpace.single e₀ (1 : ℝ)) e₀) * cosh 1 - cosh 1 * sinh 1 =
      (hyperboloidToAmbient zero_lt_one (hyperboloidOrigin d 1 zero_lt_one)).2 e₀ at h2
    rw [he1, hyperboloidToAmbient_origin] at h2; simp only [PiLp.zero_apply] at h2
    nlinarith [Real.sinh_pos_iff.mpr zero_lt_one, Real.cosh_pos 1]

/-- `repairedHyperbolicBoost` preserves the Minkowski bilinear form, has unit determinant in the
`(x₀, x₁)` plane, and maps `(cosh α, sinh α, 0, …)` to the origin `(1, 0, …)`. -/
theorem repairedBoostPlane_spec {d : ℕ} (hd : 1 ≤ d) (α : ℝ) :
    let e₀ : Fin d := ⟨0, hd⟩
    (∀ x y : ℝ × Euc(d),
      minkowskiBilinearForm d (repairedHyperbolicBoost hd α x) (repairedHyperbolicBoost hd α y) =
        minkowskiBilinearForm d x y) ∧
    (Matrix.of ![![cosh α, -sinh α], ![-sinh α, cosh α]]).det = 1 ∧
    repairedHyperbolicBoost hd α (cosh α, sinh α • EuclideanSpace.single e₀ 1) =
      hyperboloidToAmbient zero_lt_one (hyperboloidOrigin d 1 zero_lt_one) := by
  intro e₀; have hch := Real.cosh_sq_sub_sinh_sq α
  have he1 : (EuclideanSpace.single e₀ (1 : ℝ)) e₀ = 1 := by simp
  refine ⟨fun x y ↦ ?_, by rw [Matrix.det_fin_two]; simpa [sq] using hch, Prod.ext ?_ ?_⟩
  · rw [minkowskiBilinearForm_def, minkowskiBilinearForm_def]
    have hsplit : ∀ u v : Euc(d), ⟪u, v⟫_ℝ = u e₀ * v e₀ + ∑ i : Fin d with i ≠ e₀, u i * v i :=
      fun u v ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), ← Finset.filter_ne']
    rw [hsplit (repairedHyperbolicBoost hd α x).2 (repairedHyperbolicBoost hd α y).2,
      hsplit x.2 y.2, show (∑ i : Fin d with i ≠ e₀,
        (repairedHyperbolicBoost hd α x).2 i * (repairedHyperbolicBoost hd α y).2 i) =
        ∑ i : Fin d with i ≠ e₀, x.2 i * y.2 i from Finset.sum_congr rfl fun i hi ↦ by
          simp [repairedHyperbolicBoost, e₀, (Finset.mem_filter.mp hi).2]]
    simp only [repairedHyperbolicBoost, e₀, PiLp.toLp_apply, ↓reduceIte]
    linear_combination (x.1 * y.1 - x.2 e₀ * y.2 e₀) * hch
  · rw [hyperboloidToAmbient_origin]
    change -(sinh α * (EuclideanSpace.single e₀ (1 : ℝ)) e₀) * sinh α + cosh α * cosh α = 1
    rw [he1]; linarith
  · ext i; by_cases hi : i = e₀
    · subst hi; simp [repairedHyperbolicBoost, e₀]; ring
    · simp [repairedHyperbolicBoost, e₀, hi]

/-- Counterexample at `R = 2` showing unrooted denominators `⟪v, v⟫²` and `[u, u]²` disagree with
`R²` in both hyperspherical and hyperboloid distance expressions. -/
theorem hyperboloidDist_unrooted_denom_counterexample :
    let u := hyperboloidToAmbient (d := 2) two_pos (hyperboloidOrigin 2 2 two_pos)
    let v : Euc(3) := (2 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1
    u ∈ hyperboloidVariety 2 2 ∧
      minkowskiBilinearForm 2 u u / (minkowskiBilinearForm 2 u u * minkowskiBilinearForm 2 u u) =
        1 / 4 ∧
      minkowskiBilinearForm 2 u u / (minkowskiBilinearForm 2 u u * minkowskiBilinearForm 2 u u) ≠
        minkowskiBilinearForm 2 u u / (2 : ℝ) ^ 2 ∧
      v ∈ sphere (0 : Euc(3)) 2 ∧ ⟪v, v⟫_ℝ / (⟪v, v⟫_ℝ * ⟪v, v⟫_ℝ) = 1 / 4 ∧
      ⟪v, v⟫_ℝ / (⟪v, v⟫_ℝ * ⟪v, v⟫_ℝ) ≠ ⟪v, v⟫_ℝ / (2 : ℝ) ^ 2 := by
  intro u v
  have hu : minkowskiBilinearForm 2 u u = 4 := by simp [u, minkowskiNormSq_def]; norm_num
  have hv_norm : ‖v‖ = 2 := by rw [norm_smul]; simp
  have hv_in : ⟪v, v⟫_ℝ = 4 := by rw [real_inner_self_eq_norm_sq, hv_norm]; norm_num
  refine ⟨hyperboloidToAmbient_mem two_pos _, by rw [hu]; norm_num, by rw [hu]; norm_num,
    mem_sphere_zero_iff_norm.mpr hv_norm, by rw [hv_in]; norm_num, by rw [hv_in]; norm_num⟩

/-- Sharp denominator identity with square roots for both hyperboloid and hypersphere
distances. -/
theorem hyperboloidDist_sqrt_denom_eq {d : ℕ} {R : ℝ} (hR : 0 < R)
    {u v : ℝ × Euc(d)} (hu : u ∈ hyperboloidVariety d R) (hv : v ∈ hyperboloidVariety d R)
    {p q : Euc(d + 1)} (hp : p ∈ sphere (0 : Euc(d + 1)) R) (hq : q ∈ sphere (0 : Euc(d + 1)) R) :
    minkowskiBilinearForm d u v /
        sqrt (minkowskiBilinearForm d u u * minkowskiBilinearForm d v v) =
      minkowskiBilinearForm d u v / R ^ 2 ∧
    ⟪p, q⟫_ℝ / sqrt (⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ) = ⟪p, q⟫_ℝ / R ^ 2 := by
  rw [minkowskiBilinearForm_self, minkowskiBilinearForm_self, hu.2, hv.2,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hp,
    mem_sphere_zero_iff_norm.mp hq, ← sq (R ^ 2), Real.sqrt_sq (sq_pos_of_pos hR).le]
  exact ⟨rfl, rfl⟩

end Papers.arxiv_1201_4406
end
