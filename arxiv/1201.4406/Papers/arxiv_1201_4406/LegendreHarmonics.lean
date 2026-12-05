module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, Ernie G. Kalnins,
   "Fundamental solution of the Laplacian in the hyperboloid model of hyperbolic geometry",
   arXiv:1201.4406 (v1), https://arxiv.org/abs/1201.4406. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.AssociatedLegendre
public import PaperLib.Geometry.Hyperbolic.SphericalHarmonic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_1201_4406.HyperboloidGeometry
public import Papers.arxiv_1201_4406.RadialIntegral
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Geometry.Riemannian.IsometryLaplacian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic

/-!
# Hyperspherical Harmonics, Separation of Variables, and Legendre Representations

Sections 3.1–3.2 of Howard S. Cohl and Ernie G. Kalnins, *"Fundamental solution of the Laplacian
in the hyperboloid model of hyperbolic geometry"* (`arXiv:1201.4406v1`). All declarations in this
module are proved under standard Lean axioms.

## Main declarations

* `hypersphericalHarmonic`, `continuous_hypersphericalHarmonic`,
  `contMDiff_hypersphericalHarmonic`, `laplaceBeltrami_hypersphericalHarmonic`,
  `integral_hypersphericalHarmonic_mul`: orthonormal hyperspherical harmonics and eigenvalues.
* `finrank_sphericalHarmonicToSphereLpSubmodule_two_zero`,
  `finrank_sphericalHarmonicToSphereLpSubmodule_two_of_one_le`,
  `finrank_sphericalHarmonicToSphereLpSubmodule_of_three_le`,
  `natCast_finrank_sphericalHarmonicToSphereLpSubmodule_of_three_le`: degeneracy formulas.
* `SatisfiesRadialHarmonicODE`, `hyperboloidPolarDir`, `separatedHarmonic`,
  `laplaceBeltrami_separatedHarmonic_eq_zero`, `radialHarmonicPPlus`, `radialHarmonicPMinus`,
  `radialHarmonicQPlus`, `radialHarmonicQMinus`, `radialHarmonicQMinus_ne_zero`: radial harmonic
  ODE, separation of variables, and four smooth associated Legendre radial harmonic families.
* `ordinaryHypergeometric_self_right`, `ordinaryHypergeometric_contiguous_diff`,
  `ordinaryHypergeometric_contiguous_step`, `hasDerivAt_gaussHypergeometric_antideriv`,
  `radialIntegral_eq_gaussHypergeometric_cosh`, `radialIntegral_eq_gaussHypergeometric_euler`:
  Gauss `₂F₁` antiderivative, contiguous relations, and both `₂F₁` representations.
* `gaussHypergeometric_cosh_eq_associatedLegendreQ`, `radialIntegral_eq_associatedLegendreQ`,
  `radialIntegral_eq_mul_radialHarmonicQPlus`: Gamma duplication and `Q_{d/2-1}^{d/2-1}` bridge.
* `associatedLegendreQ_zero_zero_cosh`..`associatedLegendreQ_five_halves`,
  `associatedLegendreQ_two_two_paper_counterexample`,
  `associatedLegendreQ_five_halves_paper_counterexample`: explicit `d ∈ {2..7}` evaluations and
  `d = 6, 7` discrepancy counterexamples and sharp repairs.

## Source correspondence

* Section 3.1 (`\label{SepVarStaHyp}`): `hypersphericalHarmonic`,
  `laplaceBeltrami_hypersphericalHarmonic`, `integral_hypersphericalHarmonic_mul`, degeneracy,
  `SatisfiesRadialHarmonicODE`, `separatedHarmonic`, and the four Legendre families.
* Section 3.2 (`\label{FunSolLapHd}`, `\label{antiderivativecos2r}`, `\label{Idthetagausscos}`,
  `\label{duplicationformulagamma}`, `\label{repgausshypintermsoftheonewewant}`,
  `\label{thmh1d}`): hypergeometric antiderivative, `₂F₁` and `Q_{d/2-1}^{d/2-1}` representations
  of `radialIntegral`, and explicit `d ∈ {2..7}` evaluations.

## Formalization notes

* Section 3.1 (`fundhypA_arXiv.tex`, lines 616–621): the fourth radial harmonic family is written
  as `(sinh r)^{1 - d/2} Q_{d/2-1}^{-(d/2-1+l)}(cosh r)`. Under the unregularized definition
  `Q_ν^μ = e^{i π μ} Γ(ν + μ + 1) 𝐐_ν^μ`, the parameter `ν + μ + 1 = 1 - l ∈ -ℕ₀` hits a Gamma pole
  for every `l ≥ 1`; `radialHarmonicQMinus` therefore uses Olver's regularized function
  `Complex.olverLegendreQ` (`𝐐_{d/2-1}^{-(d/2-1+l)}`), which satisfies the same radial ODE and is
  strictly nonzero for all `1 ≤ d`, `l : ℕ`, `0 < r` (`radialHarmonicQMinus_ne_zero`).
* Section 3.2 (`fundhypA_arXiv.tex`, lines 1153–1154, `d = 6`): the paper writes
  `- 2 cosh ρ / sinh⁴ ρ` instead of `+ 2 cosh ρ / sinh⁴ ρ` in `sinh⁻² ρ Q_2^2(cosh ρ)`
  (`associatedLegendreQ_two_two_paper_counterexample`, repair `associatedLegendreQ_two_two`).
* Section 3.2 (`fundhypA_arXiv.tex`, lines 1156–1157, `d = 7`): the paper writes `1 / 15` instead
  of `1 / 5` for the coefficient of `coth⁵ ρ` in `sinh⁻⁵/² ρ Q_{5/2}^{5/2}(cosh ρ)`
  (`associatedLegendreQ_five_halves_paper_counterexample`,
  repair `associatedLegendreQ_five_halves`).
-/

public section
open Bundle Filter Finset Manifold MeasureTheory Metric Set Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open Complex (I exp Gamma associatedLegendreP associatedLegendreQ olverLegendreQ)
open Real (cosh sinh coth sqrt pi log)
open scoped ContDiff Nat Topology
noncomputable section

namespace Papers.arxiv_1201_4406

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Sph(" d ")" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
local notation "HypM(" d ", " R ", " hR ")" => HyperboloidModel d R hR

/-! ### Part 1: Hyperspherical Harmonics on `S^{d-1}` and Degeneracy -/

private lemma finrank_euc_fact {d : ℕ} (hd : 1 ≤ d) :
    Fact (Module.finrank ℝ Euc(d) = (d - 1) + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]; omega⟩

/-- Orthonormal hyperspherical harmonic on `S^{d-1} ⊂ ℝᵈ` transported from
`TauCeti.Mostow.sphereHarmonicBasis (d - 1)` along `coordSphereHomeomorph d hd`. -/
def hypersphericalHarmonic {d : ℕ} (hd : 1 ≤ d) (idx : SphereHarmonicIdx (d - 1)) : Sph(d) → ℝ :=
  fun u ↦ sphereHarmonicBasis (d - 1) idx (coordSphereHomeomorph d hd u)
/-- Unapplied definitional equality for `hypersphericalHarmonic`. -/
theorem hypersphericalHarmonic_def {d : ℕ} (hd : 1 ≤ d) (idx : SphereHarmonicIdx (d - 1)) :
    hypersphericalHarmonic hd idx =
      fun u ↦ sphereHarmonicBasis (d - 1) idx (coordSphereHomeomorph d hd u) := (rfl)
/-- Evaluation formula for `hypersphericalHarmonic`. -/
@[simp] theorem hypersphericalHarmonic_apply {d : ℕ} (hd : 1 ≤ d)
    (idx : SphereHarmonicIdx (d - 1)) (u : Sph(d)) :
    hypersphericalHarmonic hd idx u =
      sphereHarmonicBasis (d - 1) idx (coordSphereHomeomorph d hd u) := (rfl)
/-- Continuity of `hypersphericalHarmonic hd idx` on `S^{d-1}`. -/
theorem continuous_hypersphericalHarmonic {d : ℕ} (hd : 1 ≤ d) (idx : SphereHarmonicIdx (d - 1)) :
    Continuous (hypersphericalHarmonic hd idx) :=
  (sphereHarmonicBasis (d - 1) idx).continuous.comp (coordSphereHomeomorph d hd).continuous

private def coordSphereIsom {d : ℕ} (hd : 1 ≤ d) [Fact (Module.finrank ℝ Euc(d) = (d - 1) + 1)] :
    let _ := finrank_euclideanSpace_fin_succ_fact (d - 1)
    TauCeti.RiemannianIsometry (𝓡 (d - 1)) (𝓡 (d - 1)) Sph(d) Sph((d - 1) + 1) :=
  let _ := finrank_euclideanSpace_fin_succ_fact (d - 1)
  (coordFinEquiv d hd).unitSphereRiemannianIsometry

private lemma coordSphereHomeomorph_eq_isom {d : ℕ} (hd : 1 ≤ d)
    [Fact (Module.finrank ℝ Euc(d) = (d - 1) + 1)] (u : Sph(d)) :
    let _ := finrank_euclideanSpace_fin_succ_fact (d - 1)
    coordSphereHomeomorph d hd u = coordSphereIsom hd u := by
  intro _; apply Subtype.ext; rw [coe_coordSphereHomeomorph]
  exact ((coordFinEquiv d hd).coe_unitSphereRiemannianIsometry_apply u).symm

/-- Smoothness (`C^∞`) of `hypersphericalHarmonic hd idx` on `S^{d-1}`. -/
theorem contMDiff_hypersphericalHarmonic {d : ℕ} (hd : 1 ≤ d) (idx : SphereHarmonicIdx (d - 1)) :
    let _ : Fact (Module.finrank ℝ Euc(d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) ∞ (hypersphericalHarmonic hd idx) := by
  intro _; let _ := finrank_euclideanSpace_fin_succ_fact (d - 1)
  rw [show hypersphericalHarmonic hd idx =
      (sphereHarmonicBasis (d - 1) idx : _ → ℝ) ∘ ⇑(coordSphereIsom hd) from
    funext fun u ↦ by rw [hypersphericalHarmonic_apply, coordSphereHomeomorph_eq_isom hd u]; rfl]
  exact (contMDiff_sphereHarmonicBasis (d - 1) idx).comp
    (coordSphereIsom hd).toDiffeomorph.contMDiff

/-- Spherical Laplace–Beltrami eigenvalue equation `Δ_{S^{d-1}} Y_l^K = -l (l + d - 2) Y_l^K`. -/
theorem laplaceBeltrami_hypersphericalHarmonic {d : ℕ} (hd : 1 ≤ d)
    (idx : SphereHarmonicIdx (d - 1)) (u : Sph(d)) :
    let _ : Fact (Module.finrank ℝ Euc(d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    laplaceBeltrami (𝓡 (d - 1)) (hypersphericalHarmonic hd idx) u =
      -((idx.1 : ℝ) * ((idx.1 : ℝ) + (d : ℝ) - 2)) * hypersphericalHarmonic hd idx u := by
  intro _; let _ := finrank_euclideanSpace_fin_succ_fact (d - 1)
  have hcomp : hypersphericalHarmonic hd idx =
      (sphereHarmonicBasis (d - 1) idx : _ → ℝ) ∘ ⇑(coordSphereIsom hd) :=
    funext fun q ↦ by rw [hypersphericalHarmonic_apply, coordSphereHomeomorph_eq_isom hd q]; rfl
  conv_lhs => rw [hcomp]
  rw [(coordSphereIsom hd).laplaceBeltrami_comp
      ((contMDiff_sphereHarmonicBasis (d - 1) idx).of_le (by simp)).contMDiffAt,
    laplaceBeltrami_sphereHarmonicBasis, sphereEigenvalue_def,
    show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by rw [Nat.cast_sub hd]; norm_num,
    ← coordSphereHomeomorph_eq_isom hd u, ← hypersphericalHarmonic_apply]; ring

/-- `L²(volume.toSphere)` orthonormality of `hypersphericalHarmonic hd`. -/
theorem integral_hypersphericalHarmonic_mul {d : ℕ} (hd : 1 ≤ d)
    (i j : SphereHarmonicIdx (d - 1)) :
    ∫ u : Sph(d), hypersphericalHarmonic hd i u * hypersphericalHarmonic hd j u
      ∂(volume : Measure Euc(d)).toSphere = if i = j then 1 else 0 := by
  have hsub : ⇑(coordSphereHomeomorph d hd) =
      Subtype.map (coordFinEquiv d hd) (fun x hx ↦ by simpa using hx) :=
    funext fun u ↦ Subtype.ext (by simp)
  have hmp : MeasurePreserving (coordSphereHomeomorph d hd)
      (volume : Measure Euc(d)).toSphere (volume : Measure Euc((d - 1) + 1)).toSphere :=
    ⟨(coordSphereHomeomorph d hd).measurable, (coordFinEquiv d hd).measurePreserving.map_eq ▸
      hsub ▸ (coordFinEquiv d hd).map_toSphere (volume : Measure Euc(d))⟩
  have hcomp : (∫ θ : Sph((d - 1) + 1), sphereHarmonicBasis (d - 1) i θ *
      sphereHarmonicBasis (d - 1) j θ ∂(volume : Measure Euc((d - 1) + 1)).toSphere) =
      ∫ u : Sph(d), hypersphericalHarmonic hd i u * hypersphericalHarmonic hd j u
        ∂(volume : Measure Euc(d)).toSphere := by
    rw [← hmp.map_eq, (coordSphereHomeomorph d hd).measurableEmbedding.integral_map]; rfl
  exact hcomp.symm.trans (integral_sphereHarmonicBasis_mul (d - 1) i j)

/-- On `S¹ ⊂ ℝ²`, degree-`0` spherical harmonics form a `1`-dimensional space. -/
theorem finrank_sphericalHarmonicToSphereLpSubmodule_two_zero :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 2) 0) = 1 :=
  finrank_sphericalHarmonicToSphereLpSubmodule_zero 1
/-- On `S¹ ⊂ ℝ²`, spherical harmonics of any degree `l ≥ 1` form a `2`-dimensional space. -/
theorem finrank_sphericalHarmonicToSphereLpSubmodule_two_of_one_le {l : ℕ} (hl : 1 ≤ l) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 2) l) = 2 := by
  rcases eq_or_lt_of_le hl with rfl | hl2
  · exact finrank_sphericalHarmonicToSphereLpSubmodule_one 1
  · rw [finrank_sphericalHarmonicToSphereLpSubmodule_of_two_le 1 hl2, Nat.add_comm 1 l,
      Nat.choose_succ_self_right, show l + 1 - 2 = l - 1 by omega,
      show l - 1 = (l - 2) + 1 by omega, Nat.choose_succ_self_right]; omega

private lemma finrank_sphericalHarmonic_mul_eq {d : ℕ} (hd : 3 ≤ d) (l : ℕ) :
    (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) l) : ℤ) *
        ((l.factorial * (d - 2).factorial : ℕ) : ℤ) =
      ((2 * l + d - 2 : ℕ) : ℤ) * ((d - 3 + l).factorial : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ d)
  have hm2 : 2 ≤ m := by omega
  rcases l with _ | _ | k
  · rw [finrank_sphericalHarmonicToSphereLpSubmodule_zero, Nat.factorial_zero, mul_zero, zero_add,
      one_mul, show m + 1 - 2 = m - 1 by omega, show m + 1 - 3 + 0 = m - 2 by omega,
      show m - 1 = (m - 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  · rw [finrank_sphericalHarmonicToSphereLpSubmodule_one, Nat.factorial_one, one_mul,
      show 2 * 1 + (m + 1) - 2 = m + 1 by omega, show m + 1 - 2 = m - 1 by omega,
      show m + 1 - 3 + 1 = m - 1 by omega]
  · rw [finrank_sphericalHarmonicToSphereLpSubmodule_of_two_le m (by omega),
      show m + (k + 2) - 2 = m + k by omega, show m + (k + 2) = m + k + 2 by omega,
      show k + 2 - 2 = k by omega, show m + 1 - 2 = m - 1 by omega,
      show m + 1 - 3 + (k + 2) = m + k by omega,
      show 2 * (k + 2) + (m + 1) - 2 = 2 * (k + 2) + m - 1 by omega]
    have hle : (m + k).choose k ≤ (m + k + 2).choose (k + 2) := by
      calc (m + k).choose k ≤ (m + k + 1).choose (k + 1) := by
            rw [Nat.choose_succ_succ]; exact Nat.le_add_right _ _
        _ ≤ (m + k + 2).choose (k + 2) := by rw [Nat.choose_succ_succ]; exact Nat.le_add_right _ _
    have hc1 := congrArg (Nat.cast : ℕ → ℤ)
      (Nat.choose_mul_factorial_mul_factorial (by omega : k + 2 ≤ m + k + 2))
    have hc2 := congrArg (Nat.cast : ℕ → ℤ)
      (Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m + k))
    rw [show m + k + 2 - (k + 2) = m by omega] at hc1; rw [show m + k - k = m by omega] at hc2
    have hm_fac : (m.factorial : ℤ) = (m : ℤ) * ((m - 1).factorial : ℤ) := by
      rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hk_fac : ((k + 2).factorial : ℤ) =
        ((k : ℤ) + 2) * ((k : ℤ) + 1) * (k.factorial : ℤ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hn_fac : ((m + k + 2).factorial : ℤ) =
        ((m : ℤ) + k + 2) * ((m : ℤ) + k + 1) * ((m + k).factorial : ℤ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [Nat.cast_sub hle, show ((2 * (k + 2) + m - 1 : ℕ) : ℤ) =
      2 * ((k : ℤ) + 2) + (m : ℤ) - 1 by zify [show 1 ≤ 2 * (k + 2) + m by omega]]
    push_cast at hc1 hc2 ⊢
    have hmul : (((m + k + 2).choose (k + 2) : ℤ) - ((m + k).choose k : ℤ)) *
        ((k + 2).factorial : ℤ) * (m.factorial : ℤ) =
        (2 * ((k : ℤ) + 2) + (m : ℤ) - 1) * ((m + k).factorial : ℤ) * (m : ℤ) := by
      calc (((m + k + 2).choose (k + 2) : ℤ) - ((m + k).choose k : ℤ)) *
            ((k + 2).factorial : ℤ) * (m.factorial : ℤ)
          = (((m + k + 2).choose (k + 2) : ℤ) * ((k + 2).factorial : ℤ) * (m.factorial : ℤ)) -
              ((k : ℤ) + 2) * ((k : ℤ) + 1) *
                (((m + k).choose k : ℤ) * (k.factorial : ℤ) * (m.factorial : ℤ)) := by
            rw [hk_fac]; ring
        _ = (2 * ((k : ℤ) + 2) + (m : ℤ) - 1) * ((m + k).factorial : ℤ) * (m : ℤ) := by
            rw [hc1, hc2, hn_fac]; ring
    rw [hm_fac] at hmul
    exact mul_right_cancel₀ (by positivity : (m : ℤ) ≠ 0) (by linear_combination hmul)

/-- Degeneracy formula for degree-`l` spherical harmonics on `S^{d-1}` (`3 ≤ d`) in `ℕ`. -/
theorem finrank_sphericalHarmonicToSphereLpSubmodule_of_three_le {d : ℕ} (hd : 3 ≤ d) (l : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) l) =
      (2 * l + d - 2) * (d - 3 + l).factorial / (l.factorial * (d - 2).factorial) :=
  Nat.eq_div_of_mul_eq_left (Nat.mul_pos l.factorial_pos (Nat.factorial_pos _)).ne'
    (by exact_mod_cast finrank_sphericalHarmonic_mul_eq hd l)

/-- Real-valued degeneracy formula for degree-`l` spherical harmonics on `S^{d-1}` (`3 ≤ d`). -/
theorem natCast_finrank_sphericalHarmonicToSphereLpSubmodule_of_three_le {d : ℕ} (hd : 3 ≤ d)
    (l : ℕ) :
    ((Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) l) : ℕ) : ℝ) =
      (2 * (l : ℝ) + (d : ℝ) - 2) * ((d - 3 + l).factorial : ℝ) /
        ((l.factorial : ℝ) * ((d - 2).factorial : ℝ)) := by
  have hden_ne : (l.factorial : ℝ) * ((d - 2).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr l.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hreal := congrArg (Int.cast : ℤ → ℝ) (finrank_sphericalHarmonic_mul_eq hd l)
  push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * l + d)] at hreal
  exact (eq_div_iff hden_ne).mpr (by linear_combination hreal)

/-! ### Part 2: Radial Harmonic ODE, Separation of Variables, and Four Legendre Families -/

/-- Radial harmonic ODE `u''(r) + (d - 1) coth r · u'(r) - (l (l + d - 2) / sinh² r) u(r) = 0` on
`(0, ∞)`. -/
def SatisfiesRadialHarmonicODE (d l : ℕ) (u : ℝ → ℂ) : Prop :=
  ∀ r > 0, deriv (deriv u) r + ((d - 1 : ℕ) : ℂ) * (coth r : ℂ) * deriv u r -
    ((l : ℂ) * ((l : ℂ) + (d : ℂ) - 2) / ((sinh r : ℂ) ^ 2)) * u r = 0
/-- Characterization of `SatisfiesRadialHarmonicODE`. -/
@[simp] theorem satisfiesRadialHarmonicODE_iff (d l : ℕ) (u : ℝ → ℂ) :
    SatisfiesRadialHarmonicODE d l u ↔ ∀ r > 0,
      deriv (deriv u) r + ((d - 1 : ℕ) : ℂ) * (coth r : ℂ) * deriv u r -
        ((l : ℂ) * ((l : ℂ) + (d : ℂ) - 2) / ((sinh r : ℂ) ^ 2)) * u r = 0 := Iff.rfl

/-- Equivalence between complex `SatisfiesRadialHarmonicODE` and the real radial harmonic ODE for
`C²` real functions on `(0, ∞)`. -/
theorem satisfiesRadialHarmonicODE_ofReal_iff {d l : ℕ} {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Set.Ioi 0)) :
    SatisfiesRadialHarmonicODE d l (fun r ↦ (v r : ℂ)) ↔ ∀ r > 0,
      deriv (deriv v) r + ((d - 1 : ℕ) : ℝ) * coth r * deriv v r -
        ((l : ℝ) * ((l : ℝ) + (d : ℝ) - 2) / sinh r ^ 2) * v r = 0 := by
  have hd1 : ∀ t > (0 : ℝ), deriv (fun s ↦ (v s : ℂ)) t = ((deriv v t : ℝ) : ℂ) := fun t ht ↦
    (((hv t ht).contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt
      (by norm_num)).hasDerivAt.ofReal_comp.deriv
  have hd2 : ∀ r > (0 : ℝ),
      deriv (deriv (fun s ↦ (v s : ℂ))) r = ((deriv (deriv v) r : ℝ) : ℂ) := fun r hr ↦ by
    have hev : deriv (fun s ↦ (v s : ℂ)) =ᶠ[𝓝 r] fun s ↦ ((deriv v s : ℝ) : ℂ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun t ht ↦ hd1 t ht
    have hv' := (((hv r hr).contDiffAt (isOpen_Ioi.mem_nhds hr)).derivWithin
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
    rw [hev.deriv_eq, hv'.hasDerivAt.ofReal_comp.deriv]
  refine forall₂_congr fun r hr ↦ ?_
  rw [hd1 r hr, hd2 r hr, show ((deriv (deriv v) r : ℝ) : ℂ) + ((d - 1 : ℕ) : ℂ) *
      (coth r : ℂ) * ((deriv v r : ℝ) : ℂ) - ((l : ℂ) * ((l : ℂ) + (d : ℂ) - 2) /
      ((sinh r : ℂ) ^ 2)) * (v r : ℂ) = (((deriv (deriv v) r + ((d - 1 : ℕ) : ℝ) *
      coth r * deriv v r - ((l : ℝ) * ((l : ℝ) + (d : ℝ) - 2) / sinh r ^ 2) *
      v r : ℝ)) : ℂ) by push_cast; rfl, Complex.ofReal_eq_zero]

/-- Unit-sphere direction of `x` viewed from pole `x₀` in `HyperboloidModel d R hR` (`1 ≤ d`). -/
def hyperboloidPolarDir {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (x₀ x : HypM(d, R, hR)) : Sph(d) :=
  (coordSphereHomeomorph d hd).symm (hypPolarDir (toHypSpace hd hR x₀) (toHypSpace hd hR x))
/-- Unapplied definitional equality for `hyperboloidPolarDir`. -/
theorem hyperboloidPolarDir_def {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (x₀ x : HypM(d, R, hR)) : hyperboloidPolarDir hd hR x₀ x = (coordSphereHomeomorph d hd).symm
      (hypPolarDir (toHypSpace hd hR x₀) (toHypSpace hd hR x)) := (rfl)
/-- Angular coordinate recovery at `hyperboloidPolarAt hd hR x₀ r u` for `r > 0`. -/
@[simp] theorem hyperboloidPolarDir_hyperboloidPolarAt {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (x₀ : HypM(d, R, hR)) {r : ℝ} (hr : 0 < r) (u : Sph(d)) :
    hyperboloidPolarDir hd hR x₀ (hyperboloidPolarAt hd hR x₀ r u) = u := by
  rw [hyperboloidPolarDir_def, hyperboloidPolarAt_def, (toHypSpace hd hR).apply_symm_apply,
    ((hypPolarAt_eq_iff hr).mp rfl).2.symm, Homeomorph.symm_apply_apply]

/-- Separated-variable harmonic `v(d(x₀, x) / R) · Y_l^K(u(x₀, x))` on `HyperboloidModel d R hR`. -/
def separatedHarmonic {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (x₀ : HypM(d, R, hR))
    (v : ℝ → ℝ) (idx : SphereHarmonicIdx (d - 1)) (x : HypM(d, R, hR)) : ℝ :=
  v (hyperboloidDist hR x₀ x / R) * hypersphericalHarmonic hd idx (hyperboloidPolarDir hd hR x₀ x)
/-- Unapplied definitional equality for `separatedHarmonic`. -/
theorem separatedHarmonic_def {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (x₀ : HypM(d, R, hR))
    (v : ℝ → ℝ) (idx : SphereHarmonicIdx (d - 1)) : separatedHarmonic hd hR x₀ v idx = fun x ↦
      v (hyperboloidDist hR x₀ x / R) *
        hypersphericalHarmonic hd idx (hyperboloidPolarDir hd hR x₀ x) := (rfl)
/-- Evaluation formula for `separatedHarmonic`. -/
@[simp] theorem separatedHarmonic_apply {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (x₀ : HypM(d, R, hR)) (v : ℝ → ℝ) (idx : SphereHarmonicIdx (d - 1)) (x : HypM(d, R, hR)) :
    separatedHarmonic hd hR x₀ v idx x = v (hyperboloidDist hR x₀ x / R) *
      hypersphericalHarmonic hd idx (hyperboloidPolarDir hd hR x₀ x) := (rfl)

private lemma contMDiffAt_hypPolarDir {m : ℕ} {y₀ y : HypSpace m} (hy : y ≠ y₀) :
    let _ := finrank_euclideanSpace_fin_succ_fact m
    ContMDiffAt (𝓡 (m + 1)) (𝓡 m) ∞ (hypPolarDir y₀) y := by
  intro _; let z : HypSpace m → Euc(m + 1) := fun w ↦ ((hypCenterIsom y₀).symm w).ofWithMetric
  have hz_cd : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, Euc(m + 1)) ∞ z :=
    WithMetric.contMDiff_ofWithMetric.comp (hypCenterIsom y₀).symm.toDiffeomorph.contMDiff
  have hz_ne : z y ≠ 0 := fun h0 ↦ hy <| by
    have := congrArg (hypCenterIsom y₀)
      (WithMetric.ofWithMetric_injective (by simpa [z] using h0) :
        (hypCenterIsom y₀).symm y = hypOrigin m)
    rwa [(hypCenterIsom y₀).apply_symm_apply, hypCenterIsom_hypOrigin_apply] at this
  let U : TopologicalSpace.Opens Euc(m + 1) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hnorm_cd : ContMDiff 𝓘(ℝ, Euc(m + 1)) (𝓡 m) ∞ (fun q : U ↦
      (⟨NormedSpace.normalize (q : Euc(m + 1)), mem_sphere_zero_iff_norm.mpr
        (NormedSpace.norm_normalize_eq_one_iff.mpr q.2)⟩ : Sph(m + 1))) :=
    TauCeti.contMDiff_normalize_sphere
  have hopen_z := isOpen_ne_fun hz_cd.continuous (continuous_const (y := (0 : Euc(m + 1))))
  let g : HypSpace m → U := fun w ↦ if h : z w ≠ 0 then ⟨z w, h⟩ else ⟨z y, hz_ne⟩
  have hg_cd : ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ, Euc(m + 1)) ∞ g y :=
    (ContMDiffAt.subtypeVal_comp_iff U g y).mp <| (hz_cd y).congr_of_eventuallyEq <| by
      filter_upwards [hopen_z.mem_nhds hz_ne] with w (hw : z w ≠ 0); simp [g, hw]
  refine ((hnorm_cd (g y)).comp y hg_cd).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hy, hopen_z.mem_nhds hz_ne] with w
    (hw : w ≠ y₀) (hzw : z w ≠ 0)
  have hgw : (g w : U).1 = ((LorentzGroup.boostTo y₀.ofWithMetric)⁻¹ • w).ofWithMetric := by
    change (if h : z w ≠ 0 then (⟨z w, h⟩ : U) else ⟨z y, hz_ne⟩).1 = _; split_ifs; simp [z]
  apply Subtype.ext; change (hypPolarDir y₀ w : Euc(m + 1)) = NormedSpace.normalize (g w : U).1
  rw [hypPolarDir_of_ne hw, hgw, NormedSpace.normalize]

/-- **Separation of variables on `HyperboloidModel d R hR`**: if `v : ℝ → ℝ` is `C²` on `(0, ∞)`
and solves the real radial harmonic ODE for `(d, idx.1)`, then `separatedHarmonic` is harmonic on
`H_R^d \ {x₀}`. -/
theorem laplaceBeltrami_separatedHarmonic_eq_zero {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (x₀ : HypM(d, R, hR)) {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Set.Ioi 0))
    (idx : SphereHarmonicIdx (d - 1))
    (hode : ∀ r > 0, deriv (deriv v) r + ((d - 1 : ℕ) : ℝ) * coth r * deriv v r -
      ((idx.1 : ℝ) * ((idx.1 : ℝ) + (d : ℝ) - 2) / sinh r ^ 2) * v r = 0)
    {r : ℝ} (hr : 0 < r) (u : Sph(d)) :
    laplaceBeltrami (𝓡 d) (separatedHarmonic hd hR x₀ v idx)
      (hyperboloidPolarAt hd hR x₀ r u) = 0 := by
  let _ := finrank_euc_fact hd; let _ := finrank_euclideanSpace_fin_succ_fact (d - 1)
  let p := hyperboloidPolarAt hd hR x₀ r u
  have hp_dist : hyperboloidDist hR x₀ p / R = r := by
    rw [hyperboloidDist_hyperboloidPolarAt hd hR hr.le x₀ u, mul_div_cancel_left₀ _ hR.ne']
  have hp_ne : p ≠ x₀ := by
    rw [← hyperboloidDist_pos_iff hR, hyperboloidDist_comm,
      hyperboloidDist_hyperboloidPolarAt hd hR hr.le x₀ u]; exact mul_pos hR hr
  have hv_cd : ContMDiffAt (𝓡 d) 𝓘(ℝ) 2 (fun x ↦ v (hyperboloidDist hR x₀ x / R)) p :=
    ((hv (hyperboloidDist hR x₀ p / R) (hp_dist ▸ hr)).contDiffAt
      (isOpen_Ioi.mem_nhds (hp_dist ▸ hr))).contMDiffAt.comp p
      (((contMDiffAt_hyperboloidDist_right hR hp_ne).div_const R).of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
  have hang_cd : ContMDiffAt (𝓡 d) 𝓘(ℝ) 2
      (fun x ↦ hypersphericalHarmonic hd idx (hyperboloidPolarDir hd hR x₀ x)) p := by
    rw [show (fun x ↦ hypersphericalHarmonic hd idx (hyperboloidPolarDir hd hR x₀ x)) = fun x ↦
        sphereHarmonicBasis (d - 1) idx (hypPolarDir (toHypSpace hd hR x₀) (toHypSpace hd hR x))
      from funext fun x ↦ by
        rw [hypersphericalHarmonic_apply, hyperboloidPolarDir_def, Homeomorph.apply_symm_apply]]
    exact (((contMDiff_sphereHarmonicBasis (d - 1) idx _).comp _
      (contMDiffAt_hypPolarDir ((toHypSpace hd hR).injective.ne hp_ne))).comp p
      (toHypSpace hd hR).contMDiff.contMDiffAt).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  let θ := coordSphereHomeomorph d hd u
  have hp_symm : p = hyperboloidPolarAt hd hR x₀ r ((coordSphereHomeomorph d hd).symm θ) := by
    simp [p, θ]
  conv_lhs => rw [show hyperboloidPolarAt hd hR x₀ r u =
    hyperboloidPolarAt hd hR x₀ r ((coordSphereHomeomorph d hd).symm θ) by simp [θ]]
  rw [laplaceBeltrami_hyperboloidPolarAt hd hR hr θ (hp_symm ▸ hv_cd.mul hang_cd)]
  have hev_t : (fun t ↦ separatedHarmonic hd hR x₀ v idx
      (hyperboloidPolarAt hd hR x₀ t ((coordSphereHomeomorph d hd).symm θ))) =ᶠ[𝓝 r]
      fun t ↦ v t * hypersphericalHarmonic hd idx u := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t (ht : 0 < t)
    rw [Homeomorph.symm_apply_apply, separatedHarmonic_apply,
      hyperboloidDist_hyperboloidPolarAt hd hR ht.le x₀ u, mul_div_cancel_left₀ _ hR.ne',
      hyperboloidPolarDir_hyperboloidPolarAt hd hR x₀ ht u]
  have hderiv1 : deriv (fun t ↦ separatedHarmonic hd hR x₀ v idx
      (hyperboloidPolarAt hd hR x₀ t ((coordSphereHomeomorph d hd).symm θ))) r =
      deriv v r * hypersphericalHarmonic hd idx u := by rw [hev_t.deriv_eq, deriv_mul_const_field]
  have hev' : deriv (fun t ↦ separatedHarmonic hd hR x₀ v idx
      (hyperboloidPolarAt hd hR x₀ t ((coordSphereHomeomorph d hd).symm θ))) =ᶠ[𝓝 r]
      fun t ↦ deriv v t * hypersphericalHarmonic hd idx u :=
    hev_t.deriv.mono fun t ht ↦ ht.trans (deriv_mul_const_field _)
  have hderiv2 : deriv (deriv (fun t ↦ separatedHarmonic hd hR x₀ v idx
      (hyperboloidPolarAt hd hR x₀ t ((coordSphereHomeomorph d hd).symm θ)))) r =
      deriv (deriv v) r * hypersphericalHarmonic hd idx u := by
    rw [hev'.deriv_eq, deriv_mul_const_field]
  have hang_fn : (fun q ↦ separatedHarmonic hd hR x₀ v idx
      (hyperboloidPolarAt hd hR x₀ r ((coordSphereHomeomorph d hd).symm q))) =
      v r • (sphereHarmonicBasis (d - 1) idx : _ → ℝ) := funext fun q ↦ by
    rw [separatedHarmonic_apply, hyperboloidDist_hyperboloidPolarAt hd hR hr.le x₀ _,
      mul_div_cancel_left₀ _ hR.ne', hyperboloidPolarDir_hyperboloidPolarAt hd hR x₀ hr _,
      hypersphericalHarmonic_apply, Homeomorph.apply_symm_apply]; rfl
  have hang_lap : laplaceBeltrami (𝓡 (d - 1))
      (fun q ↦ separatedHarmonic hd hR x₀ v idx
        (hyperboloidPolarAt hd hR x₀ r ((coordSphereHomeomorph d hd).symm q))) θ =
      v r * (-((idx.1 : ℝ) * ((idx.1 : ℝ) + (d : ℝ) - 2)) *
        hypersphericalHarmonic hd idx u) := by
    rw [hang_fn, laplaceBeltrami_smul (I := 𝓡 (d - 1)) _
        ((contMDiff_sphereHarmonicBasis (d - 1) idx).of_le (by simp)) θ,
      laplaceBeltrami_sphereHarmonicBasis, sphereEigenvalue_def,
      show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by rw [Nat.cast_sub hd]; norm_num,
      ← hypersphericalHarmonic_apply hd idx u]; ring
  rw [hderiv1, hderiv2, hang_lap, ← Real.coth_def]
  have hfac : deriv (deriv v) r * hypersphericalHarmonic hd idx u +
      ((d - 1 : ℕ) : ℝ) * coth r * (deriv v r * hypersphericalHarmonic hd idx u) +
      (sinh r)⁻¹ ^ 2 * (v r * (-((idx.1 : ℝ) * ((idx.1 : ℝ) + (d : ℝ) - 2)) *
        hypersphericalHarmonic hd idx u)) = hypersphericalHarmonic hd idx u *
        (deriv (deriv v) r + ((d - 1 : ℕ) : ℝ) * coth r * deriv v r -
          ((idx.1 : ℝ) * ((idx.1 : ℝ) + (d : ℝ) - 2) / sinh r ^ 2) * v r) := by
    field_simp [(Real.sinh_pos_iff.mpr hr).ne']; ring
  rw [hfac, hode r hr, mul_zero, mul_zero]

/-- Radial harmonic solution `(sinh r)^{1 - d/2} P_{d/2 - 1}^{d/2 - 1 + l}(cosh r)`. -/
def radialHarmonicPPlus (d l : ℕ) (r : ℝ) : ℂ :=
  ((sinh r : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ *
    associatedLegendreP ((d : ℂ) / 2 - 1) ((d : ℂ) / 2 - 1 + l) (cosh r)
/-- Unapplied definitional equality for `radialHarmonicPPlus`. -/
theorem radialHarmonicPPlus_def (d l : ℕ) :
    radialHarmonicPPlus d l = fun r ↦ ((sinh r : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ *
      associatedLegendreP ((d : ℂ) / 2 - 1) ((d : ℂ) / 2 - 1 + l) (cosh r) := (rfl)
/-- Evaluation formula for `radialHarmonicPPlus`. -/
@[simp] theorem radialHarmonicPPlus_apply (d l : ℕ) (r : ℝ) :
    radialHarmonicPPlus d l r = ((sinh r : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ *
      associatedLegendreP ((d : ℂ) / 2 - 1) ((d : ℂ) / 2 - 1 + l) (cosh r) := (rfl)

/-- Radial harmonic solution `(sinh r)^{1 - d/2} P_{d/2 - 1}^{-(d/2 - 1 + l)}(cosh r)`. -/
def radialHarmonicPMinus (d l : ℕ) (r : ℝ) : ℂ :=
  ((sinh r : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ *
    associatedLegendreP ((d : ℂ) / 2 - 1) (-((d : ℂ) / 2 - 1 + l)) (cosh r)
/-- Unapplied definitional equality for `radialHarmonicPMinus`. -/
theorem radialHarmonicPMinus_def (d l : ℕ) :
    radialHarmonicPMinus d l = fun r ↦ ((sinh r : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ *
      associatedLegendreP ((d : ℂ) / 2 - 1) (-((d : ℂ) / 2 - 1 + l)) (cosh r) := (rfl)
/-- Evaluation formula for `radialHarmonicPMinus`. -/
@[simp] theorem radialHarmonicPMinus_apply (d l : ℕ) (r : ℝ) :
    radialHarmonicPMinus d l r = ((sinh r : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ *
      associatedLegendreP ((d : ℂ) / 2 - 1) (-((d : ℂ) / 2 - 1 + l)) (cosh r) := (rfl)

/-- Radial harmonic solution `(sinh r)^{1 - d/2} Q_{d/2 - 1}^{d/2 - 1 + l}(cosh r)`. -/
def radialHarmonicQPlus (d l : ℕ) (r : ℝ) : ℂ :=
  ((sinh r : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ *
    associatedLegendreQ ((d : ℂ) / 2 - 1) ((d : ℂ) / 2 - 1 + l) (cosh r)
/-- Unapplied definitional equality for `radialHarmonicQPlus`. -/
theorem radialHarmonicQPlus_def (d l : ℕ) :
    radialHarmonicQPlus d l = fun r ↦ ((sinh r : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ *
      associatedLegendreQ ((d : ℂ) / 2 - 1) ((d : ℂ) / 2 - 1 + l) (cosh r) := (rfl)
/-- Evaluation formula for `radialHarmonicQPlus`. -/
@[simp] theorem radialHarmonicQPlus_apply (d l : ℕ) (r : ℝ) :
    radialHarmonicQPlus d l r = ((sinh r : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ *
      associatedLegendreQ ((d : ℂ) / 2 - 1) ((d : ℂ) / 2 - 1 + l) (cosh r) := (rfl)

/-- Regularized radial harmonic solution `(sinh r)^{1 - d/2} 𝐐_{d/2 - 1}^{-(d/2 - 1 + l)}(cosh r)`
using Olver's regularized associated Legendre function `Complex.olverLegendreQ`, avoiding the Gamma
pole of `Q_ν^μ` at `ν + μ + 1 = 1 - l ∈ -ℕ₀` for `l ≥ 1`. -/
def radialHarmonicQMinus (d l : ℕ) (r : ℝ) : ℂ :=
  ((sinh r : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ *
    olverLegendreQ ((d : ℂ) / 2 - 1) (-((d : ℂ) / 2 - 1 + l)) (cosh r)
/-- Unapplied definitional equality for `radialHarmonicQMinus`. -/
theorem radialHarmonicQMinus_def (d l : ℕ) :
    radialHarmonicQMinus d l = fun r ↦ ((sinh r : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ *
      olverLegendreQ ((d : ℂ) / 2 - 1) (-((d : ℂ) / 2 - 1 + l)) (cosh r) := (rfl)
/-- Evaluation formula for `radialHarmonicQMinus`. -/
@[simp] theorem radialHarmonicQMinus_apply (d l : ℕ) (r : ℝ) :
    radialHarmonicQMinus d l r = ((sinh r : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ *
      olverLegendreQ ((d : ℂ) / 2 - 1) (-((d : ℂ) / 2 - 1 + l)) (cosh r) := (rfl)

private lemma contDiffOn_inv_sinh_cpow_mul {W : ℝ → ℂ} (α : ℂ)
    (hW : ContDiffOn ℝ ∞ W (Set.Ioi 1)) :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ ((sinh r : ℂ) ^ α)⁻¹ * W (cosh r)) (Set.Ioi 0) := by
  have hsh : ContDiff ℝ ∞ (fun r : ℝ ↦ (sinh r : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_sinh
  have hpow : ContDiffOn ℝ ∞ (fun r : ℝ ↦ ((sinh r : ℂ) ^ α)⁻¹) (Set.Ioi 0) :=
    fun r (hr : 0 < r) ↦ ContDiffAt.contDiffWithinAt <| by
      have hsh_pos := Real.sinh_pos_iff.mpr hr
      have hslit : (sinh r : ℂ) ∈ Complex.slitPlane :=
        Or.inl (by rw [Complex.ofReal_re]; exact hsh_pos)
      have hcpow : ContDiffAt ℝ ∞ (fun z : ℂ ↦ z ^ α) (sinh r : ℂ) :=
        ((analyticAt_id.cpow analyticAt_const hslit).contDiffAt (n := ∞)).restrict_scalars ℝ
      exact (ContDiffAt.comp (g := fun z : ℂ ↦ z ^ α) r hcpow (hsh.contDiffAt (x := r))).inv
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hsh_pos.ne')))
  exact hpow.mul (hW.comp Real.contDiff_cosh.contDiffOn fun r hr ↦ Real.one_lt_cosh.mpr hr.ne')

/-- `radialHarmonicPPlus d l` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_radialHarmonicPPlus (d l : ℕ) :
    ContDiffOn ℝ ∞ (radialHarmonicPPlus d l) (Set.Ioi 0) :=
  radialHarmonicPPlus_def d l ▸
    contDiffOn_inv_sinh_cpow_mul _ (Complex.contDiffOn_associatedLegendreP_ofReal _ _)
/-- `radialHarmonicPMinus d l` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_radialHarmonicPMinus (d l : ℕ) :
    ContDiffOn ℝ ∞ (radialHarmonicPMinus d l) (Set.Ioi 0) :=
  radialHarmonicPMinus_def d l ▸
    contDiffOn_inv_sinh_cpow_mul _ (Complex.contDiffOn_associatedLegendreP_ofReal _ _)
/-- `radialHarmonicQPlus d l` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_radialHarmonicQPlus (d l : ℕ) :
    ContDiffOn ℝ ∞ (radialHarmonicQPlus d l) (Set.Ioi 0) :=
  radialHarmonicQPlus_def d l ▸
    contDiffOn_inv_sinh_cpow_mul _ (Complex.contDiffOn_associatedLegendreQ_ofReal _ _)
/-- `radialHarmonicQMinus d l` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_radialHarmonicQMinus (d l : ℕ) :
    ContDiffOn ℝ ∞ (radialHarmonicQMinus d l) (Set.Ioi 0) :=
  radialHarmonicQMinus_def d l ▸
    contDiffOn_inv_sinh_cpow_mul _ (Complex.contDiffOn_olverLegendreQ_ofReal _ _)

private lemma satisfiesRadialHarmonicODE_of_legendre_ode {d l : ℕ} (hd : 1 ≤ d) {W : ℝ → ℂ}
    (hW : ContDiffOn ℝ ∞ W (Set.Ioi 1)) (μ : ℂ) (hμ : μ ^ 2 = ((d : ℂ) / 2 - 1 + (l : ℂ)) ^ 2)
    (hode : ∀ {x : ℝ}, 1 < x → ((x : ℂ) ^ 2 - 1) * deriv (deriv W) x + 2 * (x : ℂ) * deriv W x -
      (((d : ℂ) / 2 - 1) * ((d : ℂ) / 2) + μ ^ 2 / ((x : ℂ) ^ 2 - 1)) * W x = 0) :
    SatisfiesRadialHarmonicODE d l
      (fun r ↦ ((sinh r : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ * W (cosh r)) := by
  let α : ℂ := 1 - (d : ℂ) / 2; let P : ℝ → ℂ := fun t ↦ (sinh t : ℂ) ^ α
  let u : ℝ → ℂ := fun r ↦ ((sinh r : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ * W (cosh r)
  have hu_eq : ∀ t > (0 : ℝ), u t = P t * W (cosh t) := fun t _ ↦ by
    dsimp only [u, P, α]; rw [show 1 - (d : ℂ) / 2 = -((d : ℂ) / 2 - 1) by ring, Complex.cpow_neg]
  have hP_d : ∀ t > (0 : ℝ), HasDerivAt P (α * (coth t : ℂ) * P t) t := fun t ht ↦ by
    have hsh_pos := Real.sinh_pos_iff.mpr ht
    have hsh_c : (sinh t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh_pos.ne'
    have hslit : (sinh t : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by rw [Complex.ofReal_re]; exact hsh_pos)
    refine (((hasDerivAt_id (sinh t : ℂ)).cpow_const hslit (c := α)).scomp t
      (Real.hasDerivAt_sinh t).ofReal_comp).congr_deriv ?_
    dsimp only [Function.comp_def, id_eq, P]
    rw [smul_eq_mul, Complex.cpow_sub _ _ hsh_c, Complex.cpow_one, Real.coth_def,
      Complex.ofReal_div]
    field_simp [hsh_c]
  have hW_d1 : ∀ t > (0 : ℝ), HasDerivAt (fun τ ↦ W (cosh τ))
      ((sinh t : ℂ) * deriv W (cosh t)) t := fun t ht ↦ by
    have hch := Real.one_lt_cosh.mpr ht.ne'
    have hWt := ((hW (cosh t) hch).contDiffAt
      (isOpen_Ioi.mem_nhds hch)).differentiableAt (by simp) |>.hasDerivAt
    exact (hWt.scomp t (Real.hasDerivAt_cosh t)).congr_deriv (by rw [Complex.real_smul, mul_comm])
  have hu_d1 : ∀ t > (0 : ℝ), HasDerivAt u (P t * (α * (coth t : ℂ) * W (cosh t) +
      (sinh t : ℂ) * deriv W (cosh t))) t := fun t ht ↦
    (((hP_d t ht).mul (hW_d1 t ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun τ hτ ↦ hu_eq τ hτ)).congr_deriv
      (by ring)
  intro r hr
  have hch : 1 < cosh r := Real.one_lt_cosh.mpr hr.ne'
  have hsh_c : (sinh r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hr).ne'
  have hev_d1 : deriv u =ᶠ[𝓝 r] fun t ↦ P t * (α * (coth t : ℂ) * W (cosh t) +
      (sinh t : ℂ) * deriv W (cosh t)) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun t ht ↦ (hu_d1 t ht).deriv
  have hW_cd : ContDiffAt ℝ 2 W (cosh r) :=
    ((hW (cosh r) hch).contDiffAt (isOpen_Ioi.mem_nhds hch)).of_le (by simp)
  have hW'_d : HasDerivAt (fun τ ↦ deriv W (cosh τ))
      ((sinh r : ℂ) * deriv (deriv W) (cosh r)) r :=
    (((hW_cd.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
      one_ne_zero).hasDerivAt.scomp r (Real.hasDerivAt_cosh r)).congr_deriv
      (by rw [Complex.real_smul, mul_comm])
  have hcoth_d : HasDerivAt (fun τ ↦ (coth τ : ℂ)) (-((sinh r : ℂ) ^ 2)⁻¹) r :=
    ((Real.hasDerivAt_coth hr.ne').ofReal_comp).congr_deriv (by push_cast; ring)
  have hd2 := ((hP_d r hr).mul (((hcoth_d.const_mul α).mul (hW_d1 r hr)).add
    ((Real.hasDerivAt_sinh r).ofReal_comp.mul hW'_d))).congr_of_eventuallyEq hev_d1
  change deriv (deriv u) r + _ - _ * u r = 0
  rw [(hu_d1 r hr).deriv, hd2.deriv, hu_eq r hr]; dsimp only [Pi.add_apply, Pi.mul_apply]
  have hch_sq : (cosh r : ℂ) ^ 2 = (sinh r : ℂ) ^ 2 + 1 := by
    exact_mod_cast show cosh r ^ 2 = sinh r ^ 2 + 1 by linarith [Real.cosh_sq_sub_sinh_sq r]
  have hode_r := hode hch
  rw [show (cosh r : ℂ) ^ 2 - 1 = (sinh r : ℂ) ^ 2 by linear_combination hch_sq, hμ] at hode_r
  have hode_mul : (sinh r : ℂ) ^ 2 * ((sinh r : ℂ) ^ 2 * deriv (deriv W) (cosh r) +
      2 * (cosh r : ℂ) * deriv W (cosh r)) - (((d : ℂ) / 2 - 1) * ((d : ℂ) / 2) * (sinh r : ℂ) ^ 2 +
        ((d : ℂ) / 2 - 1 + (l : ℂ)) ^ 2) * W (cosh r) = 0 := by
    have hm := congrArg (fun z : ℂ ↦ (sinh r : ℂ) ^ 2 * z) hode_r
    rw [mul_zero] at hm; rw [← hm]; field_simp [hsh_c]
  rw [show ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 by rw [Nat.cast_sub hd]; norm_num,
    Real.coth_def, Complex.ofReal_div]
  field_simp [hsh_c]
  linear_combination P r * hode_mul + P r * α * (α + (d : ℂ) - 1) * W (cosh r) * hch_sq

/-- `radialHarmonicPPlus d l` satisfies `SatisfiesRadialHarmonicODE d l` for `1 ≤ d`. -/
theorem satisfiesRadialHarmonicODE_radialHarmonicPPlus {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    SatisfiesRadialHarmonicODE d l (radialHarmonicPPlus d l) :=
  radialHarmonicPPlus_def d l ▸ satisfiesRadialHarmonicODE_of_legendre_ode hd
    (Complex.contDiffOn_associatedLegendreP_ofReal _ _) ((d : ℂ) / 2 - 1 + l) rfl
    fun {x} hx ↦ by simpa [show ((d : ℂ) / 2 - 1) + 1 = (d : ℂ) / 2 by ring] using
      Complex.associatedLegendreP_ofReal_ode ((d : ℂ) / 2 - 1) ((d : ℂ) / 2 - 1 + l) hx
/-- `radialHarmonicPMinus d l` satisfies `SatisfiesRadialHarmonicODE d l` for `1 ≤ d`. -/
theorem satisfiesRadialHarmonicODE_radialHarmonicPMinus {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    SatisfiesRadialHarmonicODE d l (radialHarmonicPMinus d l) :=
  radialHarmonicPMinus_def d l ▸ satisfiesRadialHarmonicODE_of_legendre_ode hd
    (Complex.contDiffOn_associatedLegendreP_ofReal _ _) (-((d : ℂ) / 2 - 1 + l)) (by ring)
    fun {x} hx ↦ by simpa [show ((d : ℂ) / 2 - 1) + 1 = (d : ℂ) / 2 by ring] using
      Complex.associatedLegendreP_ofReal_ode ((d : ℂ) / 2 - 1) (-((d : ℂ) / 2 - 1 + l)) hx
/-- `radialHarmonicQPlus d l` satisfies `SatisfiesRadialHarmonicODE d l` for `1 ≤ d`. -/
theorem satisfiesRadialHarmonicODE_radialHarmonicQPlus {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    SatisfiesRadialHarmonicODE d l (radialHarmonicQPlus d l) :=
  radialHarmonicQPlus_def d l ▸ satisfiesRadialHarmonicODE_of_legendre_ode hd
    (Complex.contDiffOn_associatedLegendreQ_ofReal _ _) ((d : ℂ) / 2 - 1 + l) rfl
    fun {x} hx ↦ by simpa [show ((d : ℂ) / 2 - 1) + 1 = (d : ℂ) / 2 by ring] using
      Complex.associatedLegendreQ_ofReal_ode ((d : ℂ) / 2 - 1) ((d : ℂ) / 2 - 1 + l) hx
/-- `radialHarmonicQMinus d l` satisfies `SatisfiesRadialHarmonicODE d l` for `1 ≤ d`. -/
theorem satisfiesRadialHarmonicODE_radialHarmonicQMinus {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    SatisfiesRadialHarmonicODE d l (radialHarmonicQMinus d l) :=
  radialHarmonicQMinus_def d l ▸ satisfiesRadialHarmonicODE_of_legendre_ode hd
    (Complex.contDiffOn_olverLegendreQ_ofReal _ _) (-((d : ℂ) / 2 - 1 + l)) (by ring)
    fun {x} hx ↦ by simpa [show ((d : ℂ) / 2 - 1) + 1 = (d : ℂ) / 2 by ring] using
      Complex.olverLegendreQ_ofReal_ode ((d : ℂ) / 2 - 1) (-((d : ℂ) / 2 - 1 + l)) hx

private lemma ascPochhammer_eval_ofReal (n : ℕ) (x : ℝ) :
    (ascPochhammer ℂ n).eval (x : ℂ) = (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

/-- `radialHarmonicQMinus d l r` is strictly nonzero for every `1 ≤ d`, `l : ℕ`, and `0 < r`,
confirming that the regularized family is a genuine non-trivial solution of the radial ODE for
every spherical harmonic degree `l ≥ 0`. -/
theorem radialHarmonicQMinus_ne_zero {d : ℕ} (hd : 1 ≤ d) (l : ℕ) {r : ℝ} (hr : 0 < r) :
    radialHarmonicQMinus d l r ≠ 0 := by
  rw [radialHarmonicQMinus_apply, Complex.olverLegendreQ_def]
  have hsh_pos : 0 < sinh r := Real.sinh_pos_iff.mpr hr
  have hsh_c : (sinh r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh_pos.ne'
  have hch_gt : 1 < cosh r := Real.one_lt_cosh.mpr hr.ne'
  have hch_pos : 0 < cosh r := zero_lt_one.trans hch_gt
  have hch_c : (cosh r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hch_pos.ne'
  have hch2_sub : (cosh r : ℂ) ^ 2 - 1 = (sinh r : ℂ) ^ 2 := by
    exact_mod_cast show cosh r ^ 2 - 1 = sinh r ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq r]
  have hinv_sh : ((sinh r : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hsh_c))
  have hpref : (Real.sqrt Real.pi : ℂ) * ((cosh r : ℂ) ^ 2 - 1) ^ (-((d : ℂ) / 2 - 1 + l) / 2) /
      ((2 : ℂ) ^ ((d : ℂ) / 2 - 1 + 1) *
        (cosh r : ℂ) ^ ((d : ℂ) / 2 - 1 + -((d : ℂ) / 2 - 1 + l) + 1)) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (by rw [hch2_sub]; exact pow_ne_zero 2 hsh_c))))
      (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl hch_c)))
  refine mul_ne_zero hinv_sh (mul_ne_zero hpref ?_)
  set a₀ : ℝ := (2 - (l : ℝ)) / 2
  set b₀ : ℝ := (1 - (l : ℝ)) / 2
  set c₀ : ℝ := ((d : ℝ) + 1) / 2
  set w₀ : ℝ := 1 / cosh r ^ 2
  have ha : ((d : ℂ) / 2 - 1 + -((d : ℂ) / 2 - 1 + (l : ℂ)) + 2) / 2 = (a₀ : ℂ) := by
    simp only [a₀]; push_cast; ring
  have hb : ((d : ℂ) / 2 - 1 + -((d : ℂ) / 2 - 1 + (l : ℂ)) + 1) / 2 = (b₀ : ℂ) := by
    simp only [b₀]; push_cast; ring
  have hc : (d : ℂ) / 2 - 1 + 3 / 2 = (c₀ : ℂ) := by
    simp only [c₀]; push_cast; ring
  have hw : 1 / (cosh r : ℂ) ^ 2 = (w₀ : ℂ) := by
    simp only [w₀]; push_cast; rfl
  rw [ha, hb, hc, hw, Complex.regularizedGaussHGFun_eq_tsum]
  have hw₀_pos : 0 < w₀ := div_pos one_pos (sq_pos_of_pos hch_pos)
  have hw₀_lt : w₀ < 1 := (div_lt_one (sq_pos_of_pos hch_pos)).mpr (by nlinarith)
  have hw_norm : ‖(w₀ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hw₀_pos.le]; exact hw₀_lt
  let f : ℕ → ℝ := fun n ↦
    (ascPochhammer ℝ n).eval a₀ * (ascPochhammer ℝ n).eval b₀ /
      ((n ! : ℝ) * Real.Gamma (c₀ + n)) * w₀ ^ n
  have hterm : ∀ n : ℕ,
      (ascPochhammer ℂ n).eval (a₀ : ℂ) * (ascPochhammer ℂ n).eval (b₀ : ℂ) /
        ((n ! : ℂ) * Gamma ((c₀ : ℂ) + n)) * (w₀ : ℂ) ^ n = (f n : ℂ) := fun n ↦ by
    rw [ascPochhammer_eval_ofReal, ascPochhammer_eval_ofReal,
      show (c₀ : ℂ) + (n : ℂ) = ((c₀ + (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal]
    simp only [f]; push_cast; rfl
  simp_rw [hterm]
  have hf_sum : Summable f := Complex.summable_ofReal.mp <| by
    have hs := Complex.summable_regularizedGaussHGFun (a₀ : ℂ) (b₀ : ℂ) (c₀ : ℂ) hw_norm
    simpa only [hterm] using hs
  have hpoch_nonneg : ∀ n : ℕ, 0 ≤ (ascPochhammer ℝ n).eval a₀ * (ascPochhammer ℝ n).eval b₀ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      have hfac : 0 ≤ (a₀ + (k : ℝ)) * (b₀ + (k : ℝ)) := by
        let m : ℤ := 2 * (k : ℤ) + 1 - (l : ℤ)
        have hm : (0 : ℤ) ≤ m * (m + 1) := by
          rcases le_or_gt 0 m with h | h <;> nlinarith
        have hmr : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hm
        have heq : (a₀ + (k : ℝ)) * (b₀ + (k : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 4 := by
          simp only [a₀, b₀, m]; push_cast; ring
        rw [heq]
        positivity
      nlinarith
  have hc₀_pos : ∀ n : ℕ, 0 < c₀ + (n : ℝ) := fun n ↦ by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simp only [c₀]; positivity
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦
    mul_nonneg
      (div_nonneg (hpoch_nonneg n)
        (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
          (Real.Gamma_pos_of_pos (hc₀_pos n))).le)
      (pow_nonneg hw₀_pos.le n)
  have hf0_pos : 0 < f 0 := by
    simp only [f, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one,
      Nat.cast_zero, add_zero, one_mul, pow_zero, mul_one]
    exact div_pos one_pos (Real.Gamma_pos_of_pos (by simpa using hc₀_pos 0))
  have htsum_pos : 0 < ∑' n : ℕ, f n :=
    lt_of_lt_of_le hf0_pos (hf_sum.le_tsum 0 fun k _ ↦ hf_nonneg k)
  rw [← Complex.ofReal_tsum]
  exact Complex.ofReal_ne_zero.mpr htsum_pos.ne'

/-! ### Part 3: Gauss Hypergeometric Identities, Antiderivative, and `₂F₁` Representations -/

private lemma ordinaryHypergeometric_zero_right_real (a c x : ℝ) :
    ordinaryHypergeometric a 0 c x = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]; dsimp only; rw [tsum_eq_single 0 (fun n hn ↦ ?_)]; · simp
  have h0 : (ascPochhammer ℝ n).eval 0 = 0 := by
    simpa using ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) (Nat.pos_of_ne_zero hn)
  simp [h0]

/-- Binomial specialization `₂F₁(a, b; b; x) = (1 - x) ^ (-a)` on `|x| < 1` when `b + n ≠ 0`. -/
theorem ordinaryHypergeometric_self_right (a : ℝ) {b x : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0)
    (hx : |x| < 1) : ordinaryHypergeometric a b b x = (1 - x) ^ (-a) := by
  rw [Real.ordinaryHypergeometric_euler_transform a b hb hx, sub_self,
    ordinaryHypergeometric_zero_right_real, mul_one, show b - a - b = -a by ring]

private lemma eval_ascPochhammer_succ_left_rclike {𝕂 : Type*} [Field 𝕂] (n : ℕ) (a : 𝕂) :
    (ascPochhammer 𝕂 (n + 1)).eval a = a * (ascPochhammer 𝕂 n).eval (a + 1) := by
  have h1 : (Polynomial.X + 1 : Polynomial 𝕂) =
      (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ 𝕂) := by simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
    ascPochhammer_eval_comp]; simp

/-- Gauss contiguous relation
`z · ₂F₁(a + 1, b + 1; c + 1; z) = (c / (a - b)) (₂F₁(a, b + 1; c; z) - ₂F₁(a + 1, b; c; z))`. -/
theorem ordinaryHypergeometric_contiguous_diff {𝕂 : Type*} [RCLike 𝕂] {a b c z : 𝕂}
    (hab : a ≠ b) (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    z * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z =
      c / (a - b) * (ordinaryHypergeometric a (b + 1) c z -
        ordinaryHypergeometric (a + 1) b c z) := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hc1 : ∀ n : ℕ, c + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, add_comm (1 : 𝕂)] using hc (n + 1)
  have hLHS : HasSum (fun n : ℕ ↦ if n = 0 then (0 : 𝕂) else
      ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) (n - 1) * z ^ n)
      (z * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    exact ((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hz).mul_left z).congr_fun
      fun m ↦ by rw [pow_succ]; ring
  have hRHS := ((hasSum_ordinaryHypergeometric a (b + 1) c hz).sub
    (hasSum_ordinaryHypergeometric (a + 1) b c hz)).mul_left (c / (a - b))
  refine hLHS.unique (hRHS.congr_fun fun n ↦ ?_)
  rcases n with _ | m
  · simp [ordinaryHypergeometricCoefficient]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      ordinaryHypergeometricCoefficient]
    have hcm_ne : (ascPochhammer 𝕂 m).eval (c + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
      exact hc1 k (by linear_combination hk)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      eval_ascPochhammer_succ_left_rclike m c, eval_ascPochhammer_succ_left_rclike m a,
      eval_ascPochhammer_succ_left_rclike m b, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    field_simp [hc0, hab_ne, hcm_ne, show (m : 𝕂) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero m,
      Nat.cast_ne_zero (R := 𝕂).mpr m.factorial_ne_zero]; ring

/-- Gauss contiguous relation
`₂F₁(a, b + 1; c; z) = ((b - a) / b) ₂F₁(a, b; c; z) + (a / b) ₂F₁(a + 1, b; c; z)`. -/
theorem ordinaryHypergeometric_contiguous_step {𝕂 : Type*} [RCLike 𝕂] {a b c z : 𝕂}
    (hb : b ≠ 0) (hz : ‖z‖ < 1) :
    ordinaryHypergeometric a (b + 1) c z =
      (b - a) / b * ordinaryHypergeometric a b c z +
        a / b * ordinaryHypergeometric (a + 1) b c z := by
  have hLHS := hasSum_ordinaryHypergeometric a (b + 1) c hz
  have hRHS := ((hasSum_ordinaryHypergeometric a b c hz).mul_left ((b - a) / b)).add
    ((hasSum_ordinaryHypergeometric (a + 1) b c hz).mul_left (a / b))
  refine hLHS.unique (hRHS.congr_fun fun n ↦ ?_); simp only [ordinaryHypergeometricCoefficient]
  have ha : a * (ascPochhammer 𝕂 n).eval (a + 1) = (ascPochhammer 𝕂 n).eval a * (a + n) := by
    rw [← eval_ascPochhammer_succ_left_rclike, ascPochhammer_succ_eval]
  have hb_eq : b * (ascPochhammer 𝕂 n).eval (b + 1) = (ascPochhammer 𝕂 n).eval b * (b + n) := by
    rw [← eval_ascPochhammer_succ_left_rclike, ascPochhammer_succ_eval]
  have hmul : b * ((ascPochhammer 𝕂 n).eval a * (ascPochhammer 𝕂 n).eval (b + 1)) =
      (b - a) * (ascPochhammer 𝕂 n).eval a * (ascPochhammer 𝕂 n).eval b +
        a * ((ascPochhammer 𝕂 n).eval (a + 1) * (ascPochhammer 𝕂 n).eval b) := by
    linear_combination (ascPochhammer 𝕂 n).eval a * hb_eq - (ascPochhammer 𝕂 n).eval b * ha
  field_simp [hb]; linear_combination hmul * (z ^ n / ((n ! : 𝕂) * (ascPochhammer 𝕂 n).eval c))

/-- Indefinite antiderivative identity for `(sinh ρ ^ (d - 1))⁻¹` (`2 ≤ d`, `0 < ρ`). -/
theorem hasDerivAt_gaussHypergeometric_antideriv {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun t ↦ -(((d - 1 : ℕ) : ℝ) * cosh t ^ (d - 1))⁻¹ *
        ordinaryHypergeometric (((d : ℝ) - 1) / 2) ((d : ℝ) / 2) (((d : ℝ) + 1) / 2)
          ((cosh t ^ 2)⁻¹))
      ((sinh ρ ^ (d - 1))⁻¹) ρ := by
  let a : ℝ := ((d : ℝ) - 1) / 2; let b : ℝ := (d : ℝ) / 2; let c : ℝ := ((d : ℝ) + 1) / 2
  let z : ℝ := (cosh ρ ^ 2)⁻¹
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_pos : 0 < cosh ρ := Real.cosh_pos ρ
  have hch_gt1 : 1 < cosh ρ := Real.one_lt_cosh.mpr hρ.ne'
  have hsh_pos : 0 < sinh ρ := Real.sinh_pos_iff.mpr hρ
  have hzt : |z| < 1 := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hch_pos 2))]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hz_norm : ‖z‖ < 1 := by simpa [Real.norm_eq_abs] using hzt
  have hc_pos : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by dsimp [c]; positivity
  have hpre_d : HasDerivAt (fun t ↦ -(((d - 1 : ℕ) : ℝ) * cosh t ^ (d - 1))⁻¹)
      (sinh ρ / cosh ρ ^ d) ρ := by
    have hinv := (((Real.hasDerivAt_cosh ρ).pow (d - 1)).const_mul ((d - 1 : ℕ) : ℝ)).inv
      (mul_ne_zero hd1_ne (pow_ne_zero _ hch_pos.ne'))
    refine (hinv.neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [Pi.pow_apply]
    rw [show cosh ρ ^ d = cosh ρ ^ (d - 1) * cosh ρ by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ],
      show cosh ρ ^ (d - 1) = cosh ρ ^ (d - 2) * cosh ρ by
        conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ],
      show d - 1 - 1 = d - 2 by omega]
    field_simp [hd1_ne, hch_pos.ne']
  have hz_d : HasDerivAt (fun t ↦ (cosh t ^ 2)⁻¹) (-2 * sinh ρ / cosh ρ ^ 3) ρ :=
    (((Real.hasDerivAt_cosh ρ).pow 2).inv (pow_ne_zero 2 hch_pos.ne')).congr_deriv
      (by simp only [Pi.pow_apply]; field_simp [hch_pos.ne']; ring)
  refine (hpre_d.mul ((hasDerivAt_ordinaryHypergeometric a b hc_pos hz_norm).comp ρ
    hz_d)).congr_deriv ?_
  have hcont1 := ordinaryHypergeometric_contiguous_diff (a := a) (b := b) (c := c) (z := z)
    (by dsimp [a, b]; linarith) hc_pos hz_norm
  have hcont2 := ordinaryHypergeometric_contiguous_step (a := a) (b := b) (c := c) (z := z)
    (by dsimp [b]; positivity) hz_norm
  have hbin : ordinaryHypergeometric (a + 1) b c z = (1 - z) ^ (-b) := by
    rw [show a + 1 = c by dsimp [a, c]; ring, ordinaryHypergeometric_symm]
    exact ordinaryHypergeometric_self_right b hc_pos hzt
  have h1sub : 1 - z = (sinh ρ / cosh ρ) ^ 2 := by
    dsimp [z]; rw [div_pow]; field_simp [hch_pos.ne']; linarith [Real.cosh_sq_sub_sinh_sq ρ]
  have hrpow : (1 - z) ^ (-b) = (cosh ρ / sinh ρ) ^ d := by
    have hdiv := div_pos hsh_pos hch_pos
    rw [h1sub, show ((sinh ρ / cosh ρ) ^ 2 : ℝ) = (sinh ρ / cosh ρ) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul hdiv.le, show (2 : ℝ) * -b = -(d : ℝ) by dsimp [b]; ring,
      Real.rpow_neg hdiv.le, ← Real.inv_rpow hdiv.le, inv_div, Real.rpow_natCast]
  have hab_c : -(((d - 1 : ℕ) : ℝ) * cosh ρ ^ (d - 1))⁻¹ * (a * b / c) *
      (-2 * sinh ρ / cosh ρ ^ 3) =
      (sinh ρ / cosh ρ ^ d) * ((d : ℝ) / ((d : ℝ) + 1) * z) := by
    have hpow_d : cosh ρ ^ d = cosh ρ ^ (d - 1) * cosh ρ := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    have hdc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; norm_num
    dsimp only [a, b, c, z]; rw [hdc, hpow_d]
    field_simp [show (d : ℝ) - 1 ≠ 0 from hdc ▸ hd1_ne, show (d : ℝ) + 1 ≠ 0 by positivity,
      hch_pos.ne']
  have hcomb : ordinaryHypergeometric a b c z + (d : ℝ) / ((d : ℝ) + 1) *
      (z * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z) =
      ordinaryHypergeometric (a + 1) b c z := by
    rw [hcont1, hcont2, show c / (a - b) = -((d : ℝ) + 1) by dsimp [a, b, c]; field_simp; ring,
      show (b - a) / b = 1 / (d : ℝ) by dsimp [a, b]; field_simp; ring,
      show a / b = ((d : ℝ) - 1) / (d : ℝ) by dsimp [a, b]; field_simp]
    field_simp [show (d : ℝ) + 1 ≠ 0 by positivity, hd_pos.ne']; ring
  calc sinh ρ / cosh ρ ^ d * ordinaryHypergeometric a b c z +
        -(((d - 1 : ℕ) : ℝ) * cosh ρ ^ (d - 1))⁻¹ *
          (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z *
            (-2 * sinh ρ / cosh ρ ^ 3))
      = (sinh ρ / cosh ρ ^ d) * (ordinaryHypergeometric a b c z +
          (d : ℝ) / ((d : ℝ) + 1) * (z * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z)) := by
        linear_combination ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z * hab_c
    _ = (sinh ρ / cosh ρ ^ d) * (cosh ρ / sinh ρ) ^ d := by rw [hcomb, hbin, hrpow]
    _ = (sinh ρ ^ (d - 1))⁻¹ := by
        rw [div_pow, show sinh ρ ^ d = sinh ρ * sinh ρ ^ (d - 1) by
          conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]]
        field_simp [hch_pos.ne', hsh_pos.ne']

/-- First Gauss `₂F₁` representation of `radialIntegral d ρ` for `2 ≤ d` and `0 < ρ`. -/
theorem radialIntegral_eq_gaussHypergeometric_cosh {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    radialIntegral d ρ = (((d - 1 : ℕ) : ℝ) * cosh ρ ^ (d - 1))⁻¹ *
      ordinaryHypergeometric (((d : ℝ) - 1) / 2) ((d : ℝ) / 2) (((d : ℝ) + 1) / 2)
        ((cosh ρ ^ 2)⁻¹) := by
  let G : ℝ → ℝ := fun t ↦ (((d - 1 : ℕ) : ℝ) * cosh t ^ (d - 1))⁻¹ *
    ordinaryHypergeometric (((d : ℝ) - 1) / 2) ((d : ℝ) / 2) (((d : ℝ) + 1) / 2) ((cosh t ^ 2)⁻¹)
  refine radialIntegral_eq_of_hasDerivAt_of_tendsto (d := d) (F := G) (fun x hx ↦ ?_) ?_ hρ
  · exact ((hasDerivAt_gaussHypergeometric_antideriv hd hx).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp [G]; ring)).congr_deriv (by ring)
  · have hpre : Tendsto (fun t ↦ (((d - 1 : ℕ) : ℝ) * cosh t ^ (d - 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp <| ((tendsto_pow_atTop (by omega : d - 1 ≠ 0)).comp
        Real.tendsto_cosh_atTop).const_mul_atTop (Nat.cast_pos.mpr (by omega))
    have hz0 : Tendsto (fun t ↦ (cosh t ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp Real.tendsto_cosh_atTop)
    have hcont := (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ
      (((d : ℝ) - 1) / 2) ((d : ℝ) / 2) (((d : ℝ) + 1) / 2) 0
      (Metric.mem_ball_self zero_lt_one)).continuousAt
    simpa [G, Function.comp_def, ordinaryHypergeometric_zero] using
      hpre.mul (hcont.tendsto.comp hz0)

/-- Second Gauss `₂F₁` representation of `radialIntegral d ρ` via Euler's transformation
(`2 ≤ d`, `0 < ρ`). -/
theorem radialIntegral_eq_gaussHypergeometric_euler {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    radialIntegral d ρ = (((d - 1 : ℕ) : ℝ) * cosh ρ * sinh ρ ^ (d - 2))⁻¹ *
      ordinaryHypergeometric (1 / 2 : ℝ) 1 (((d : ℝ) + 1) / 2) ((cosh ρ ^ 2)⁻¹) := by
  have hch_pos : 0 < cosh ρ := Real.cosh_pos ρ
  have hch_gt1 : 1 < cosh ρ := Real.one_lt_cosh.mpr hρ.ne'
  have hsh_pos : 0 < sinh ρ := Real.sinh_pos_iff.mpr hρ
  have hz_lt1 : |(cosh ρ ^ 2)⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hch_pos 2))]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  rw [radialIntegral_eq_gaussHypergeometric_cosh hd hρ,
    Real.ordinaryHypergeometric_euler_transform _ _ (fun n ↦ by positivity) hz_lt1,
    show (((d : ℝ) + 1) / 2 - ((d : ℝ) - 1) / 2 - (d : ℝ) / 2) = -(((d - 2 : ℕ) : ℝ) / 2) by
      rw [Nat.cast_sub hd]; norm_num; ring,
    show (((d : ℝ) + 1) / 2 - ((d : ℝ) - 1) / 2) = 1 by ring,
    show (((d : ℝ) + 1) / 2 - (d : ℝ) / 2) = 1 / 2 by ring,
    ordinaryHypergeometric_symm (1 : ℝ) (1 / 2 : ℝ)]
  have h1sub : 1 - (cosh ρ ^ 2)⁻¹ = (sinh ρ / cosh ρ) ^ 2 := by
    rw [div_pow]; field_simp [hch_pos.ne']; linarith [Real.cosh_sq_sub_sinh_sq ρ]
  have hrpow : (1 - (cosh ρ ^ 2)⁻¹) ^ (-(((d - 2 : ℕ) : ℝ) / 2)) =
      cosh ρ ^ (d - 2) / sinh ρ ^ (d - 2) := by
    have hdiv := div_pos hsh_pos hch_pos
    rw [h1sub, show (sinh ρ / cosh ρ) ^ 2 = (sinh ρ / cosh ρ) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul hdiv.le,
      show (2 : ℝ) * -(((d - 2 : ℕ) : ℝ) / 2) = -((d - 2 : ℕ) : ℝ) by ring,
      Real.rpow_neg hdiv.le, ← Real.inv_rpow hdiv.le, inv_div, Real.rpow_natCast, div_pow]
  rw [hrpow, show cosh ρ ^ (d - 1) = cosh ρ * cosh ρ ^ (d - 2) by
    conv_lhs => rw [show d - 1 = 1 + (d - 2) by omega, pow_add, pow_one]]
  field_simp [Nat.cast_ne_zero.mpr (by omega : d - 1 ≠ 0), hch_pos.ne',
    pow_ne_zero (d - 2) hch_pos.ne', pow_ne_zero (d - 2) hsh_pos.ne']

/-! ### Part 4: Associated Legendre Representation and Gamma Duplication -/

private lemma ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  have hpoch : ∀ r : ℝ, Complex.ofReal ((ascPochhammer ℝ n).eval r) =
      (ascPochhammer ℂ n).eval (r : ℂ) := fun r ↦ by
    change Complex.ofRealHom (Polynomial.eval r (ascPochhammer ℝ n)) = _
    rw [← Polynomial.eval_map_apply, ascPochhammer_map]; rfl
  simp only [smul_eq_mul]; push_cast; rw [hpoch a, hpoch b, hpoch c]

/-- Bridge relating `₂F₁((d - 1)/2, d/2; (d + 1)/2; cosh⁻² ρ)` to
`associatedLegendreQ (d/2 - 1) (d/2 - 1) (cosh ρ)` (`2 ≤ d`, `0 < ρ`). -/
theorem gaussHypergeometric_cosh_eq_associatedLegendreQ {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ordinaryHypergeometric (((d : ℂ) - 1) / 2) ((d : ℂ) / 2) (((d : ℂ) + 1) / 2)
        (1 / (cosh ρ : ℂ) ^ 2) =
      ((2 : ℂ) ^ ((d : ℂ) / 2) * Gamma (((d : ℂ) + 1) / 2) * (cosh ρ : ℂ) ^ (d - 1)) /
        ((sqrt Real.pi : ℂ) * exp (I * Real.pi * ((d : ℂ) / 2 - 1)) *
          ((d - 2).factorial : ℂ) * (sinh ρ : ℂ) ^ ((d : ℂ) / 2 - 1)) *
      associatedLegendreQ ((d : ℂ) / 2 - 1) ((d : ℂ) / 2 - 1) (cosh ρ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hν : ∀ n : ℕ, ((d : ℂ) / 2 - 1) + (3 / 2 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    rw [show ((d : ℂ) / 2 - 1) + (3 / 2 : ℂ) + n =
      ((((d : ℝ) / 2 + 1 / 2 + n : ℝ)) : ℂ) by push_cast; ring,
      Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hQ := Complex.associatedLegendreQ_eq_ordinaryHypergeometric_symm
    ((d : ℂ) / 2 - 1) hν (cosh ρ : ℂ)
  rw [show (((d : ℂ) / 2 - 1) + ((d : ℂ) / 2 - 1) + 1) / 2 = ((d : ℂ) - 1) / 2 by ring,
    show (((d : ℂ) / 2 - 1) + ((d : ℂ) / 2 - 1) + 2) / 2 = (d : ℂ) / 2 by ring,
    show ((d : ℂ) / 2 - 1) + 3 / 2 = ((d : ℂ) + 1) / 2 by ring,
    show ((d : ℂ) / 2 - 1) + 1 = (d : ℂ) / 2 by ring,
    show ((d : ℂ) / 2 - 1) + ((d : ℂ) / 2 - 1) + 1 = ((d - 2 : ℕ) : ℂ) + 1 by
      rw [Nat.cast_sub hd]; norm_num; ring,
    Complex.Gamma_nat_eq_factorial] at hQ
  have hsh_pos : 0 < sinh ρ := Real.sinh_pos_iff.mpr hρ
  have hsinh_cpow : ((cosh ρ : ℂ) ^ 2 - 1) ^ (((d : ℂ) / 2 - 1) / 2) =
      (sinh ρ : ℂ) ^ ((d : ℂ) / 2 - 1) := by
    have hpyth : (cosh ρ : ℂ) ^ 2 - 1 = (((sinh ρ ^ 2 : ℝ) : ℂ)) := by
      exact_mod_cast show cosh ρ ^ 2 - 1 = sinh ρ ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq ρ]
    rw [hpyth, show ((d : ℂ) / 2 - 1) / 2 = ((((d : ℝ) / 2 - 1) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (sq_nonneg _), show (sinh ρ ^ 2 : ℝ) = sinh ρ ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul hsh_pos.le,
      show (2 : ℝ) * (((d : ℝ) / 2 - 1) / 2) = (d : ℝ) / 2 - 1 by ring,
      Complex.ofReal_cpow hsh_pos.le]; push_cast; rfl
  have hcosh_cpow : (cosh ρ : ℂ) ^ (((d - 2 : ℕ) : ℂ) + 1) = (cosh ρ : ℂ) ^ (d - 1) := by
    rw [show (((d - 2 : ℕ) : ℂ) + 1) = ((d - 1 : ℕ) : ℂ) by
      rw [Nat.cast_sub hd, Nat.cast_sub (by omega : 1 ≤ d)]; norm_num; ring, Complex.cpow_natCast]
  rw [hsinh_cpow, hcosh_cpow] at hQ
  set sh := (sinh ρ : ℂ) ^ ((d : ℂ) / 2 - 1)
  have hpi_ne : (sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp_ne : exp (I * Real.pi * ((d : ℂ) / 2 - 1)) ≠ 0 := Complex.exp_ne_zero _
  have hfac_ne : ((d - 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsh_ne : sh ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hsh_pos.ne'))
  have h2_ne : (2 : ℂ) ^ ((d : ℂ) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hG_ne : Gamma (((d : ℂ) + 1) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos <| by
    rw [show ((d : ℂ) + 1) / 2 = ((((d : ℝ) + 1) / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]; positivity
  have hch_ne : (cosh ρ : ℂ) ^ (d - 1) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Real.cosh_pos ρ).ne')
  rw [hQ]; field_simp [hpi_ne, hexp_ne, hfac_ne, hsh_ne, h2_ne, hG_ne, hch_ne]

/-- Associated Legendre representation of `radialIntegral d ρ` for `2 ≤ d` and `0 < ρ`. -/
theorem radialIntegral_eq_associatedLegendreQ {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    (radialIntegral d ρ : ℂ) =
      exp (-I * Real.pi * ((d : ℂ) / 2 - 1)) /
        ((2 : ℂ) ^ ((d : ℂ) / 2 - 1) * Gamma ((d : ℂ) / 2) * (sinh ρ : ℂ) ^ ((d : ℂ) / 2 - 1)) *
      associatedLegendreQ ((d : ℂ) / 2 - 1) ((d : ℂ) / 2 - 1) (cosh ρ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hreal := congrArg Complex.ofReal (radialIntegral_eq_gaussHypergeometric_cosh hd hρ)
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow,
    ofReal_ordinaryHypergeometric, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_ofNat] at hreal
  rw [show ((cosh ρ : ℂ) ^ 2)⁻¹ = 1 / (cosh ρ : ℂ) ^ 2 by rw [one_div],
    gaussHypergeometric_cosh_eq_associatedLegendreQ hd hρ] at hreal
  rw [hreal]
  have hdup := Complex.Gamma_mul_Gamma_add_half ((d : ℂ) / 2)
  rw [show (2 : ℂ) * ((d : ℂ) / 2) = ((d - 1 : ℕ) : ℂ) + 1 by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring,
    Complex.Gamma_nat_eq_factorial, show (d : ℂ) / 2 + 1 / 2 = ((d : ℂ) + 1) / 2 by ring,
    show 1 - (((d - 1 : ℕ) : ℂ) + 1) = 1 - (d : ℂ) by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring] at hdup
  have hfac_rel : ((d - 1).factorial : ℂ) = ((d - 1 : ℕ) : ℂ) * ((d - 2).factorial : ℂ) := by
    rw [show d - 1 = (d - 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have h2_rel : (2 : ℂ) ^ ((d : ℂ) / 2) * (2 : ℂ) ^ (1 - (d : ℂ)) =
      ((2 : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ := by
    rw [← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_neg]; congr 1; ring
  have hexp_rel : (exp (I * Real.pi * ((d : ℂ) / 2 - 1)))⁻¹ =
      exp (-I * Real.pi * ((d : ℂ) / 2 - 1)) := by
    rw [← Complex.exp_neg]; congr 1; ring
  set sh := (sinh ρ : ℂ) ^ ((d : ℂ) / 2 - 1)
  have hpi_ne : (sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp_ne : exp (I * Real.pi * ((d : ℂ) / 2 - 1)) ≠ 0 := Complex.exp_ne_zero _
  have hfac_ne : ((d - 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd1_ne : ((d - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (cosh ρ : ℂ) ^ (d - 1) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Real.cosh_pos ρ).ne')
  have hsh_ne : sh ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (Real.sinh_pos_iff.mpr hρ).ne'))
  have h2m_ne : (2 : ℂ) ^ ((d : ℂ) / 2 - 1) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hGd_ne : Gamma ((d : ℂ) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos <| by
    rw [show (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]; positivity
  rw [← mul_assoc]; congr 1; rw [← hexp_rel]
  calc (((d - 1 : ℕ) : ℂ) * (cosh ρ : ℂ) ^ (d - 1))⁻¹ *
        (((2 : ℂ) ^ ((d : ℂ) / 2) * Gamma (((d : ℂ) + 1) / 2) * (cosh ρ : ℂ) ^ (d - 1)) /
          ((sqrt Real.pi : ℂ) * exp (I * Real.pi * ((d : ℂ) / 2 - 1)) *
            ((d - 2).factorial : ℂ) * sh))
      = (2 : ℂ) ^ ((d : ℂ) / 2) * (Gamma ((d : ℂ) / 2) * Gamma (((d : ℂ) + 1) / 2)) /
          ((sqrt Real.pi : ℂ) * exp (I * Real.pi * ((d : ℂ) / 2 - 1)) *
            ((d - 1).factorial : ℂ) * Gamma ((d : ℂ) / 2) * sh) := by
        rw [hfac_rel]; field_simp [hd1_ne, hch_ne, hpi_ne, hexp_ne, hfac_ne, hsh_ne, hGd_ne]
    _ = ((2 : ℂ) ^ ((d : ℂ) / 2) * (2 : ℂ) ^ (1 - (d : ℂ))) *
          (exp (I * Real.pi * ((d : ℂ) / 2 - 1)))⁻¹ / (Gamma ((d : ℂ) / 2) * sh) := by
        have hfac1_ne : ((d - 1).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hdup]; field_simp [hpi_ne, hexp_ne, hGd_ne, hsh_ne, hfac1_ne]
    _ = (exp (I * Real.pi * ((d : ℂ) / 2 - 1)))⁻¹ /
          ((2 : ℂ) ^ ((d : ℂ) / 2 - 1) * Gamma ((d : ℂ) / 2) * sh) := by
        rw [h2_rel]; field_simp [h2m_ne, hexp_ne, hGd_ne, hsh_ne]

/-- Direct expression of `radialIntegral d ρ` in terms of `radialHarmonicQPlus d 0 ρ` (`2 ≤ d`,
`0 < ρ`). -/
theorem radialIntegral_eq_mul_radialHarmonicQPlus {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    (radialIntegral d ρ : ℂ) =
      exp (-I * Real.pi * ((d : ℂ) / 2 - 1)) /
        ((2 : ℂ) ^ ((d : ℂ) / 2 - 1) * Gamma ((d : ℂ) / 2)) * radialHarmonicQPlus d 0 ρ := by
  rw [radialIntegral_eq_associatedLegendreQ hd hρ, radialHarmonicQPlus_apply, Nat.cast_zero,
    add_zero]; ring

/-! ### Part 5: Explicit Evaluations for `d ∈ {2..7}` and `d = 6, 7` Discrepancy Counterexamples -/

private lemma radialHarmonicQPlus_zero_eq_mul_radialIntegral {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ((sinh ρ : ℂ) ^ ((d : ℂ) / 2 - 1))⁻¹ *
        associatedLegendreQ ((d : ℂ) / 2 - 1) ((d : ℂ) / 2 - 1) (cosh ρ) =
      exp (I * Real.pi * ((d : ℂ) / 2 - 1)) * (2 : ℂ) ^ ((d : ℂ) / 2 - 1) *
        Gamma ((d : ℂ) / 2) * (radialIntegral d ρ : ℂ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h := radialIntegral_eq_associatedLegendreQ hd hρ
  set Q := associatedLegendreQ ((d : ℂ) / 2 - 1) ((d : ℂ) / 2 - 1) (cosh ρ)
  set sh := (sinh ρ : ℂ) ^ ((d : ℂ) / 2 - 1)
  set p2 := (2 : ℂ) ^ ((d : ℂ) / 2 - 1)
  set ep := exp (I * Real.pi * ((d : ℂ) / 2 - 1))
  set em := exp (-I * Real.pi * ((d : ℂ) / 2 - 1))
  have h2_ne : p2 ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hG_ne : Gamma ((d : ℂ) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos <| by
    rw [show (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]; positivity
  have hsh_ne : sh ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (Real.sinh_pos_iff.mpr hρ).ne'))
  have hexp : ep * em = 1 := by
    rw [← Complex.exp_add,
      show I * Real.pi * ((d : ℂ) / 2 - 1) + (-I * Real.pi * ((d : ℂ) / 2 - 1)) = 0 by ring,
      Complex.exp_zero]
  rw [h]; field_simp [h2_ne, hG_ne, hsh_ne]; linear_combination Q * hexp.symm

private lemma cpow_two_half_mul_sqrt_pi :
    (2 : ℂ) ^ (1 / 2 : ℂ) * (sqrt Real.pi : ℂ) = 2 * (sqrt (Real.pi / 2) : ℂ) := by
  have h2 : (2 : ℂ) ^ (1 / 2 : ℂ) = (sqrt 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow zero_le_two]; congr 1; norm_num
  rw [h2, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]; congr 1
  rw [Real.sqrt_div Real.pi_pos.le]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  rw [Real.sq_sqrt zero_le_two]

private lemma exp_I_pi_mul_nat_add_half (k : ℕ) :
    exp (I * Real.pi * ((k : ℂ) + 1 / 2)) = (-1 : ℂ) ^ k * I := by
  rw [mul_add, Complex.exp_add, show I * Real.pi * (k : ℂ) = k * (Real.pi * I) by ring,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    show I * Real.pi * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]; simp

private lemma gamma_one_half : Gamma (1 / 2 : ℂ) = (sqrt Real.pi : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
    Real.Gamma_one_half_eq]

/-- Explicit evaluation `Q_0^0(cosh ρ) = log (coth (ρ / 2))` (`d = 2`, `0 < ρ`). -/
theorem associatedLegendreQ_zero_zero_cosh {ρ : ℝ} (hρ : 0 < ρ) :
    associatedLegendreQ 0 0 (cosh ρ) = log (coth (ρ / 2)) := by
  have h := radialHarmonicQPlus_zero_eq_mul_radialIntegral (d := 2) (by decide) hρ
  rw [show ((2 : ℕ) : ℂ) / 2 - 1 = 0 by norm_num, show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num,
    Complex.cpow_zero, inv_one, one_mul, mul_zero, Complex.exp_zero, Complex.Gamma_one,
    radialIntegral_two hρ] at h
  simpa using h

/-- Explicit evaluation `(sinh ρ)⁻¹/² Q_{1/2}^{1/2}(cosh ρ) = i √(π / 2) (coth ρ - 1)`
(`d = 3`, `0 < ρ`). -/
theorem associatedLegendreQ_one_half {ρ : ℝ} (hρ : 0 < ρ) :
    ((sinh ρ : ℂ) ^ (1 / 2 : ℂ))⁻¹ * associatedLegendreQ (1 / 2) (1 / 2) (cosh ρ) =
      I * sqrt (Real.pi / 2) * (coth ρ - 1) := by
  have h := radialHarmonicQPlus_zero_eq_mul_radialIntegral (d := 3) (by decide) hρ
  rw [show ((3 : ℕ) : ℂ) / 2 - 1 = 1 / 2 by norm_num,
    show ((3 : ℕ) : ℂ) / 2 = 3 / 2 by norm_num] at h
  have hexp : exp (I * Real.pi * (1 / 2 : ℂ)) = I := by
    rw [show (1 / 2 : ℂ) = ((0 : ℕ) : ℂ) + 1 / 2 by norm_num, exp_I_pi_mul_nat_add_half]; simp
  have hG : Gamma (3 / 2 : ℂ) = (1 / 2 : ℂ) * (sqrt Real.pi : ℂ) := by
    rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
      gamma_one_half]
  rw [h, hexp, hG, radialIntegral_three hρ]; push_cast
  linear_combination (I * ((coth ρ : ℂ) - 1) / 2) * cpow_two_half_mul_sqrt_pi

/-- Explicit evaluation `(sinh ρ)⁻¹ Q_1^1(cosh ρ) = log (coth (ρ / 2)) - cosh ρ / sinh² ρ`
(`d = 4`, `0 < ρ`). -/
theorem associatedLegendreQ_one_one {ρ : ℝ} (hρ : 0 < ρ) :
    ((sinh ρ : ℂ))⁻¹ * associatedLegendreQ 1 1 (cosh ρ) =
      log (coth (ρ / 2)) - cosh ρ / sinh ρ ^ 2 := by
  have h := radialHarmonicQPlus_zero_eq_mul_radialIntegral (d := 4) (by decide) hρ
  rw [show ((4 : ℕ) : ℂ) / 2 - 1 = 1 by norm_num, show ((4 : ℕ) : ℂ) / 2 = 2 by norm_num,
    Complex.cpow_one, Complex.cpow_one, mul_one, show I * Real.pi = Real.pi * I by ring,
    Complex.exp_pi_mul_I, show (2 : ℂ) = (1 : ℕ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial,
    radialIntegral_four hρ] at h
  rw [h]; push_cast; ring

/-- Explicit evaluation
`(sinh ρ)⁻³/² Q_{3/2}^{3/2}(cosh ρ) = 3 i √(π / 2) (-(1/3) coth³ ρ + coth ρ - 2/3)`
(`d = 5`, `0 < ρ`). -/
theorem associatedLegendreQ_three_halves {ρ : ℝ} (hρ : 0 < ρ) :
    ((sinh ρ : ℂ) ^ (3 / 2 : ℂ))⁻¹ * associatedLegendreQ (3 / 2) (3 / 2) (cosh ρ) =
      3 * I * sqrt (Real.pi / 2) * (-(1 / 3 : ℝ) * coth ρ ^ 3 + coth ρ - 2 / 3) := by
  have h := radialHarmonicQPlus_zero_eq_mul_radialIntegral (d := 5) (by decide) hρ
  rw [show ((5 : ℕ) : ℂ) / 2 - 1 = 3 / 2 by norm_num,
    show ((5 : ℕ) : ℂ) / 2 = 5 / 2 by norm_num] at h
  have hexp : exp (I * Real.pi * (3 / 2 : ℂ)) = -I := by
    rw [show (3 / 2 : ℂ) = ((1 : ℕ) : ℂ) + 1 / 2 by norm_num, exp_I_pi_mul_nat_add_half]; simp
  have hG : Gamma (5 / 2 : ℂ) = (3 / 4 : ℂ) * (sqrt Real.pi : ℂ) := by
    rw [show (5 / 2 : ℂ) = (3 / 2 : ℂ) + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
      show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
      gamma_one_half]; ring
  have h2pow : (2 : ℂ) ^ (3 / 2 : ℂ) = 2 * (2 : ℂ) ^ (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = 1 + 1 / 2 by norm_num, Complex.cpow_add _ _ two_ne_zero,
      Complex.cpow_one]
  rw [h, hexp, hG, h2pow, radialIntegral_five hρ]; push_cast
  linear_combination (-3 / 2 * I * ((1 / 3 : ℂ) * ((coth ρ : ℂ) ^ 3 - 1) -
    ((coth ρ : ℂ) - 1))) * cpow_two_half_mul_sqrt_pi

/-- Sharp repaired explicit evaluation for `d = 6` (`0 < ρ`):
`(sinh ρ)⁻² Q_2^2(cosh ρ) = 3 log (coth (ρ / 2)) + 2 cosh ρ / sinh⁴ ρ - 3 cosh ρ / sinh² ρ`. -/
theorem associatedLegendreQ_two_two {ρ : ℝ} (hρ : 0 < ρ) :
    ((sinh ρ : ℂ) ^ 2)⁻¹ * associatedLegendreQ 2 2 (cosh ρ) =
      ((3 * log (coth (ρ / 2)) + 2 * cosh ρ / sinh ρ ^ 4 - 3 * cosh ρ / sinh ρ ^ 2 : ℝ) : ℂ) := by
  have h := radialHarmonicQPlus_zero_eq_mul_radialIntegral (d := 6) (by decide) hρ
  rw [show ((6 : ℕ) : ℂ) / 2 - 1 = 2 by norm_num, show ((6 : ℕ) : ℂ) / 2 = 3 by norm_num,
    show I * Real.pi * (2 : ℂ) = (2 : ℕ) * (Real.pi * I) by push_cast; ring, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I, Complex.cpow_ofNat, Complex.cpow_ofNat,
    show (3 : ℂ) = (2 : ℕ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial,
    radialIntegral_six hρ] at h
  rw [h]; push_cast; ring

/-- Counterexample at `ρ = 1` disproving the paper's `d = 6` formula (erroneous minus sign on
`2 cosh ρ / sinh⁴ ρ`). -/
theorem associatedLegendreQ_two_two_paper_counterexample :
    ((sinh 1 : ℂ) ^ 2)⁻¹ * associatedLegendreQ 2 2 (cosh 1) ≠
      ((3 * log (coth (1 / 2)) - 2 * cosh 1 / sinh 1 ^ 4 - 3 * cosh 1 / sinh 1 ^ 2 : ℝ) : ℂ) := by
  rw [associatedLegendreQ_two_two zero_lt_one]; intro heq
  have hreal := Complex.ofReal_injective heq
  have hpos := div_pos (Real.cosh_pos 1) (pow_pos (Real.sinh_pos_iff.mpr zero_lt_one) 4)
  linarith [show 2 * cosh 1 / sinh 1 ^ 4 = 2 * (cosh 1 / sinh 1 ^ 4) by ring]

/-- Sharp repaired explicit evaluation for `d = 7` (`0 < ρ`):
`(sinh ρ)⁻⁵/² Q_{5/2}^{5/2}(cosh ρ) =
15 i √(π / 2) ((1/5) coth⁵ ρ - (2/3) coth³ ρ + coth ρ - 8/15)`. -/
theorem associatedLegendreQ_five_halves {ρ : ℝ} (hρ : 0 < ρ) :
    ((sinh ρ : ℂ) ^ (5 / 2 : ℂ))⁻¹ * associatedLegendreQ (5 / 2) (5 / 2) (cosh ρ) =
      15 * I * sqrt (Real.pi / 2) *
        (((1 / 5 : ℝ) * coth ρ ^ 5 - (2 / 3 : ℝ) * coth ρ ^ 3 + coth ρ - 8 / 15 : ℝ) : ℂ) := by
  have h := radialHarmonicQPlus_zero_eq_mul_radialIntegral (d := 7) (by decide) hρ
  rw [show ((7 : ℕ) : ℂ) / 2 - 1 = 5 / 2 by norm_num,
    show ((7 : ℕ) : ℂ) / 2 = 7 / 2 by norm_num] at h
  have hexp : exp (I * Real.pi * (5 / 2 : ℂ)) = I := by
    rw [show (5 / 2 : ℂ) = ((2 : ℕ) : ℂ) + 1 / 2 by norm_num, exp_I_pi_mul_nat_add_half]; simp
  have hG : Gamma (7 / 2 : ℂ) = (15 / 8 : ℂ) * (sqrt Real.pi : ℂ) := by
    rw [show (7 / 2 : ℂ) = (5 / 2 : ℂ) + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
      show (5 / 2 : ℂ) = (3 / 2 : ℂ) + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
      show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
      gamma_one_half]; ring
  have h2pow : (2 : ℂ) ^ (5 / 2 : ℂ) = 4 * (2 : ℂ) ^ (1 / 2 : ℂ) := by
    rw [show (5 / 2 : ℂ) = 2 + 1 / 2 by norm_num, Complex.cpow_add _ _ two_ne_zero]; norm_num
  rw [h, hexp, hG, h2pow, radialIntegral_seven hρ]; push_cast
  linear_combination (15 / 2 * I * ((1 / 5 : ℂ) * ((coth ρ : ℂ) ^ 5 - 1) -
    2 / 3 * ((coth ρ : ℂ) ^ 3 - 1) + (coth ρ : ℂ) - 1)) * cpow_two_half_mul_sqrt_pi

/-- Counterexample at `ρ = 1` disproving the paper's `d = 7` formula (erroneous leading
coefficient `1 / 15` instead of `1 / 5` on `coth⁵ ρ`). -/
theorem associatedLegendreQ_five_halves_paper_counterexample :
    ((sinh 1 : ℂ) ^ (5 / 2 : ℂ))⁻¹ * associatedLegendreQ (5 / 2) (5 / 2) (cosh 1) ≠
      15 * I * sqrt (Real.pi / 2) *
        (((1 / 15 : ℝ) * coth 1 ^ 5 - (2 / 3 : ℝ) * coth 1 ^ 3 + coth 1 - 8 / 15 : ℝ) : ℂ) := by
  rw [associatedLegendreQ_five_halves zero_lt_one]; intro heq
  have him := congrArg Complex.im heq
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero] at him
  rw [show Complex.re 15 = 15 by norm_num] at him
  have hpi : 0 < sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (half_pos Real.pi_pos)
  nlinarith [pow_pos (Real.coth_pos_of_pos zero_lt_one) 5]

end Papers.arxiv_1201_4406
end
