module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Askour, "Phase deformed magnetic Berezin
   transforms on $\mathbb{C}^{n}$: A formula representing phase deformed magnetic Berezin
   transforms as functions of the magnetic Laplacian on $\mathbb{C}^{n}$", arXiv:1210.7734 (v1),
   https://arxiv.org/abs/1210.7734. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1210_7734.BihomogeneousHarmonics

import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.Basic
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Polar Orthogonality, `[AIZ:00]` Eigenspace Basis Characterization, and RKHS Berezin Bridge

Completes Section 1 (eqs. (1.1)–(1.2) ↔ eq. (1.6)) and Section 2 (`[AIZ:00]` Proposition part (ii)
and eq. (2.5)) of N. Askour, *A formula representing phase deformed magnetic Berezin transforms as
functions of the magnetic Laplacian on $\mathbb{C}^n$* (`arXiv:1210.7734v1`) under standard Lean
axioms:

1. Polar $L^2(\mathbb{C}^n, d\gamma_n)$ inner-product and orthogonality formulas for
   `bargmannRadialHarmonicLp` via `TauCeti.integral_eq_integral_toSphere_integral_Ioi` and
   Laguerre $L^2$ norms, plus counterexamples to literal eq. (2.5) at `(1, 0, 2, 0)` and
   `(n, 0, 0, 0)`.
2. Algebraic polynomial-span completeness of radial-harmonic modes inside $A_m^2(\mathbb{C}^n)$,
   the orthonormal basis `bargmannRadialHarmonicHilbertBasis`, and the `[AIZ:00]` iff + Parseval
   characterization `aiz_generalizedBargmann_characterization`.
3. RKHS Berezin–Toeplitz bridge `rkhsBerezinSymbol_rkhsToeplitz_generalizedBargmann` identifying
   eqs. (1.1)–(1.2) on $A_m^2(\mathbb{C}^n)$ with `magneticBerezinTransform n m`.

## Source correspondence

* `arXiv:1210.7734v1`, Section 1, eqs. (1.1)–(1.2), (1.6) (`main.tex` lines 35–47, 70):
  `rkhsBerezinSymbol_rkhsToeplitz_generalizedBargmann`.
* `arXiv:1210.7734v1`, Section 2, `[AIZ:00]` Proposition & eq. (2.5) (`main.tex` lines 142–175):
  `inner_bargmannRadialHarmonicLp_eq_zero_of_ne`, `inner_bargmannRadialHarmonicLp_same`,
  `bargmannRadialWeightLiteral`, `BargmannBidegreeIndex`, `biharmonicSphereOrthonormalBasis`,
  `biharmonicSphereBasisFun`, `bargmannRadialHarmonicHilbertBasis`,
  `mem_generalizedBargmannSubmodule_iff_hasSum_biharmonic`,
  `norm_sq_eq_tsum_bargmannRadialWeight_of_hasSum`, `aiz_generalizedBargmann_characterization`.

## Formalization notes

* Eq. (2.5) (`main.tex` line 173) writes $\Gamma(m + p + q)$ in the denominator in place of
  $\Gamma(m + p + n)$, giving `2 ≠ 1` at `(1, 0, 2, 0)` and a `Γ(0)` pole at `(n, 0, 0, 0)`
  (`bargmannRadialWeightLiteral_one_zero_two_zero`,
  `bargmannRadialWeightLiteral_zero_zero_zero`).
-/

public section

namespace Papers.arxiv_1210_7734

open MeasureTheory Complex Polynomial InnerProductSpace Filter Metric
open scoped ENNReal NNReal ContDiff RealInnerProductSpace ComplexInnerProductSpace Topology
  MvPolynomial

/-! ### 1. Polar $L^2(\mathbb{C}^n, d\gamma_n)$ Orthogonality and Eq. (2.5) Radial Weights -/

section PolarOrthogonality

private lemma finrank_real_complexEuclidean (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
    Complex.finrank_real_complex, finrank_euclideanSpace_fin]

private lemma radial_normSq_factor_integral {n : ℕ} [NeZero n] (m p q : ℕ) (hqm : q ≤ m) :
    (∫ r in Set.Ioi (0 : ℝ),
        r ^ (2 * n - 1) * Real.exp (-r ^ 2) *
          (((((m - q).factorial : ℝ) * Real.Gamma (n + p + q) / Real.Gamma (m + p + n)) *
            (Polynomial.genLaguerre ℝ ((n + p + q - 1 : ℕ) : ℝ) (m - q)).eval (r ^ 2) *
            r ^ (p + q)) ^ 2)) =
      bargmannRadialWeight n m p q := by
  let d : ℕ := n + p + q - 1
  let k : ℕ := m - q
  let c : ℝ := (k.factorial : ℝ) * Real.Gamma (n + p + q) / Real.Gamma (m + p + n)
  let f : ℝ → ℝ := fun s ↦ s ^ (d : ℝ) * Real.exp (-s) *
    ((Polynomial.genLaguerre ℝ (d : ℝ) k).eval s) ^ 2
  have hn1 : 1 ≤ n := NeZero.one_le
  have hd1 : d + 1 = n + p + q := by omega
  have hdk1 : d + k + 1 = m + p + n := by omega
  have hexp_pow : 2 * d + 1 = (2 * n - 1) + 2 * (p + q) := by omega
  have himg : (fun y : ℝ ↦ y ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨y, hy, hyu⟩ ↦ hyu ▸ sq_pos_of_pos hy,
      fun hu ↦ ⟨√u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩⟩
  have hmono : MonotoneOn (fun y : ℝ ↦ y ^ 2) (Set.Ioi (0 : ℝ)) :=
    fun _ ha _ _ hab ↦ pow_le_pow_left₀ (Set.mem_Ioi.mp ha).le hab 2
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * y) (Set.Ioi 0) y :=
    fun y _ ↦ by simpa using (hasDerivAt_pow 2 y).hasDerivWithinAt
  have hsub := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    hderiv hmono f
  rw [himg] at hsub
  have hcongr_lhs :
      (∫ r in Set.Ioi (0 : ℝ),
        r ^ (2 * n - 1) * Real.exp (-r ^ 2) *
          (c * (Polynomial.genLaguerre ℝ (d : ℝ) k).eval (r ^ 2) * r ^ (p + q)) ^ 2) =
      (c ^ 2 / 2) * ∫ r in Set.Ioi (0 : ℝ), (2 * r) • f (r ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    dsimp only [f]
    rw [smul_eq_mul, Real.rpow_natCast, ← pow_mul r 2 d, mul_pow, mul_pow,
      ← pow_mul r (p + q) 2, mul_comm (p + q) 2]
    calc r ^ (2 * n - 1) * Real.exp (-r ^ 2) *
          (c ^ 2 * (Polynomial.genLaguerre ℝ (d : ℝ) k).eval (r ^ 2) ^ 2 * r ^ (2 * (p + q)))
        = (c ^ 2 / 2) * (2 * (r ^ (2 * n - 1) * r ^ (2 * (p + q))) * Real.exp (-r ^ 2) *
            (Polynomial.genLaguerre ℝ (d : ℝ) k).eval (r ^ 2) ^ 2) := by ring
      _ = (c ^ 2 / 2) * (2 * r ^ (2 * d + 1) * Real.exp (-r ^ 2) *
            (Polynomial.genLaguerre ℝ (d : ℝ) k).eval (r ^ 2) ^ 2) := by
          rw [← pow_add, hexp_pow]
      _ = (c ^ 2 / 2) * ((2 * r) * (r ^ (2 * d) * Real.exp (-r ^ 2) *
            (Polynomial.genLaguerre ℝ (d : ℝ) k).eval (r ^ 2) ^ 2)) := by
          rw [pow_succ']; ring
  have hlag : (∫ s in Set.Ioi (0 : ℝ), f s) =
      Real.Gamma (m + p + n) / (k.factorial : ℝ) := by
    have h1 : (∫ s in Set.Ioi (0 : ℝ), f s) =
        ∫ s in Set.Ioi (0 : ℝ), (Polynomial.genLaguerre ℝ (d : ℝ) k).eval s *
          (Polynomial.genLaguerre ℝ (d : ℝ) k).eval s * (s ^ (d : ℝ) * Real.exp (-s)) :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by dsimp [f]; ring
    rw [h1, Polynomial.integral_genLaguerre_mul (by linarith [Nat.cast_nonneg (α := ℝ) d] :
      -1 < (d : ℝ)) k k, ite_eq_left rfl, show (d : ℝ) + (k : ℝ) + 1 = (m : ℝ) + p + n by
        exact_mod_cast hdk1]
  have hGn : Real.Gamma (n + p + q) = ((p + q + n - 1).factorial : ℝ) := by
    rw [show (n : ℝ) + p + q = (d : ℝ) + 1 by exact_mod_cast hd1.symm,
      Real.Gamma_nat_eq_factorial, show d = p + q + n - 1 by omega]
  have hG1 : 0 < Real.Gamma (n + p + q) :=
    Real.Gamma_pos_of_pos (by exact_mod_cast (by omega : 0 < n + p + q))
  have hG2 : 0 < Real.Gamma (m + p + n) :=
    Real.Gamma_pos_of_pos (by exact_mod_cast (by omega : 0 < m + p + n))
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [hcongr_lhs, ← hsub, hlag, bargmannRadialWeight_def, ← hGn]
  dsimp only [c, k]
  field_simp [hG1.ne', hG2.ne', hk_ne]

private lemma inner_bargmannRadialHarmonicLp_factor {n : ℕ} [NeZero n] (m p₁ q₁ p₂ q₂ : ℕ)
    (hq₁ : q₁ ≤ m) (hq₂ : q₂ ≤ m)
    (h₁ : MvPolynomial.biharmonicSphereSubmodule n p₁ q₁)
    (h₂ : MvPolynomial.biharmonicSphereSubmodule n p₂ q₂) :
    let c₁ : ℝ := ((m - q₁).factorial : ℝ) * Real.Gamma (n + p₁ + q₁) / Real.Gamma (m + p₁ + n)
    let c₂ : ℝ := ((m - q₂).factorial : ℝ) * Real.Gamma (n + p₂ + q₂) / Real.Gamma (m + p₂ + n)
    let R : ℝ := ∫ r in Set.Ioi (0 : ℝ),
      r ^ (2 * n - 1) * Real.exp (-r ^ 2) *
        (c₁ * (Polynomial.genLaguerre ℝ ((n + p₁ + q₁ - 1 : ℕ) : ℝ) (m - q₁)).eval (r ^ 2) *
          r ^ (p₁ + q₁)) *
        (c₂ * (Polynomial.genLaguerre ℝ ((n + p₂ + q₂ - 1 : ℕ) : ℝ) (m - q₂)).eval (r ^ 2) *
          r ^ (p₂ + q₂))
    ⟪bargmannRadialHarmonicLp n m p₁ q₁ hq₁ h₁,
      bargmannRadialHarmonicLp n m p₂ q₂ hq₂ h₂⟫_ℂ =
      (R : ℂ) * ∫ u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        star (h₁.1 u) * h₂.1 u ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere := by
  dsimp only
  let c₁ : ℝ := ((m - q₁).factorial : ℝ) * Real.Gamma (n + p₁ + q₁) / Real.Gamma (m + p₁ + n)
  let c₂ : ℝ := ((m - q₂).factorial : ℝ) * Real.Gamma (n + p₂ + q₂) / Real.Gamma (m + p₂ + n)
  let radial : ℝ → ℝ := fun r ↦
    r ^ (2 * n - 1) * Real.exp (-r ^ 2) *
      (c₁ * (Polynomial.genLaguerre ℝ ((n + p₁ + q₁ - 1 : ℕ) : ℝ) (m - q₁)).eval (r ^ 2) *
        r ^ (p₁ + q₁)) *
      (c₂ * (Polynomial.genLaguerre ℝ ((n + p₂ + q₂ - 1 : ℕ) : ℝ) (m - q₂)).eval (r ^ 2) *
        r ^ (p₂ + q₂))
  have hint_g : Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖z‖ ^ 2) •
      (starRingEnd ℂ (bargmannRadialHarmonicMode m p₁ q₁ h₁ z) *
        bargmannRadialHarmonicMode m p₂ q₂ h₂ z)) volume := by
    rw [← integrable_complexGaussianMeasure_iff]
    exact (Complex.conjCLE.toContinuousLinearMap.comp_memLp'
      (memLp_bargmannRadialHarmonicMode m p₁ q₁ hq₁ h₁)).integrable_mul
      (memLp_bargmannRadialHarmonicMode m p₂ q₂ hq₂ h₂)
  have hL2 : ⟪bargmannRadialHarmonicLp n m p₁ q₁ hq₁ h₁,
      bargmannRadialHarmonicLp n m p₂ q₂ hq₂ h₂⟫_ℂ =
      ∫ z : EuclideanSpace ℂ (Fin n), Real.exp (-‖z‖ ^ 2) •
        (starRingEnd ℂ (bargmannRadialHarmonicMode m p₁ q₁ h₁ z) *
          bargmannRadialHarmonicMode m p₂ q₂ h₂ z) := by
    rw [L2.inner_def, ← integral_complexGaussianMeasure]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bargmannRadialHarmonicLp (n := n) hq₁ h₁,
      coeFn_bargmannRadialHarmonicLp (n := n) hq₂ h₂] with z hz₁ hz₂
    rw [hz₁, hz₂, RCLike.inner_apply, mul_comm]
  rw [hL2, TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_g,
    finrank_real_complexEuclidean]
  have hinner_u : ∀ u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (∫ r in Set.Ioi (0 : ℝ),
        r ^ (2 * n - 1) • (Real.exp (-‖r • (u : EuclideanSpace ℂ (Fin n))‖ ^ 2) •
          (starRingEnd ℂ (bargmannRadialHarmonicMode m p₁ q₁ h₁ (r • u.1)) *
            bargmannRadialHarmonicMode m p₂ q₂ h₂ (r • u.1)))) =
      ((∫ r in Set.Ioi (0 : ℝ), radial r : ℝ) : ℂ) * (star (h₁.1 u) * h₂.1 u) := fun u ↦ by
    have hcongr : Set.EqOn
        (fun r : ℝ ↦ r ^ (2 * n - 1) •
          (Real.exp (-‖r • (u : EuclideanSpace ℂ (Fin n))‖ ^ 2) •
            (starRingEnd ℂ (bargmannRadialHarmonicMode m p₁ q₁ h₁ (r • u.1)) *
              bargmannRadialHarmonicMode m p₂ q₂ h₂ (r • u.1))))
        (fun r : ℝ ↦ ((radial r : ℝ) : ℂ) * (star (h₁.1 u) * h₂.1 u)) (Set.Ioi 0) := by
      intro r _
      dsimp only
      have hnorm : ‖r • (u : EuclideanSpace ℂ (Fin n))‖ ^ 2 = r ^ 2 := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, sq_abs]
      rw [hnorm, bargmannRadialHarmonicMode_smul_sphere, bargmannRadialHarmonicMode_smul_sphere,
        kummerM_neg_add_eq_genLaguerre m p₁ q₁ hq₁ (r ^ 2),
        kummerM_neg_add_eq_genLaguerre m p₂ q₂ hq₂ (r ^ 2)]
      simp only [Complex.real_smul, Complex.ofReal_pow, map_mul, map_pow, Complex.conj_ofReal,
        radial, c₁, c₂]
      rw [show (m : ℝ) + p₁ + n = n + p₁ + m by ring,
        show (m : ℝ) + p₂ + n = n + m + p₂ by ring]
      push_cast
      rw [← Complex.star_def, mul_comm 2 n]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const,
      integral_complex_ofReal]
  simp_rw [hinner_u]
  rw [integral_const_mul]

/-- Polar $L^2(\mathbb{C}^n, d\gamma_n)$ orthogonality of radial-harmonic modes of distinct
bihomogeneous degrees `(p₁, q₁) ≠ (p₂, q₂)`. -/
theorem inner_bargmannRadialHarmonicLp_eq_zero_of_ne {n : ℕ} [NeZero n]
    (m p₁ q₁ p₂ q₂ : ℕ) (hq₁ : q₁ ≤ m) (hq₂ : q₂ ≤ m)
    (h₁ : MvPolynomial.biharmonicSphereSubmodule n p₁ q₁)
    (h₂ : MvPolynomial.biharmonicSphereSubmodule n p₂ q₂)
    (hne : (p₁, q₁) ≠ (p₂, q₂)) :
    ⟪bargmannRadialHarmonicLp n m p₁ q₁ hq₁ h₁,
      bargmannRadialHarmonicLp n m p₂ q₂ hq₂ h₂⟫_ℂ = 0 := by
  rw [inner_bargmannRadialHarmonicLp_factor m p₁ q₁ p₂ q₂ hq₁ hq₂ h₁ h₂]
  rcases h₁.2 with ⟨P₁, hP₁, hP₁e⟩
  rcases h₂.2 with ⟨P₂, hP₂, hP₂e⟩
  have hsph : (∫ u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      star (h₁.1 u) * h₂.1 u ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere) = 0 := by
    have heq : (fun u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ star (h₁.1 u) * h₂.1 u) =
        fun u ↦ star (MvPolynomial.complexSphereEval n P₁ u) *
          MvPolynomial.complexSphereEval n P₂ u := by
      ext u; rw [← hP₁e, ← hP₂e]; rfl
    rw [heq]
    exact MvPolynomial.integral_star_complexSphereEval_mul_toSphere_eq_zero_of_ne hP₁ hP₂ hne
  rw [hsph, mul_zero]

/-- Polar $L^2(\mathbb{C}^n, d\gamma_n)$ inner product of two radial-harmonic modes of the same
bidegree `(p, q)` with `q ≤ m`, giving the exact weight `bargmannRadialWeight n m p q`. -/
theorem inner_bargmannRadialHarmonicLp_same {n : ℕ} [NeZero n] (m p q : ℕ) (hqm : q ≤ m)
    (h₁ h₂ : MvPolynomial.biharmonicSphereSubmodule n p q) :
    ⟪bargmannRadialHarmonicLp n m p q hqm h₁,
      bargmannRadialHarmonicLp n m p q hqm h₂⟫_ℂ =
      (bargmannRadialWeight n m p q : ℂ) *
        ⟪ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere ℂ h₁.1,
          ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere ℂ
            h₂.1⟫_ℂ := by
  rw [inner_bargmannRadialHarmonicLp_factor m p q p q hqm hqm h₁ h₂]
  have hrad : (∫ r in Set.Ioi (0 : ℝ),
      r ^ (2 * n - 1) * Real.exp (-r ^ 2) *
        (((m - q).factorial : ℝ) * Real.Gamma (n + p + q) / Real.Gamma (m + p + n) *
          (Polynomial.genLaguerre ℝ ((n + p + q - 1 : ℕ) : ℝ) (m - q)).eval (r ^ 2) *
          r ^ (p + q)) *
        (((m - q).factorial : ℝ) * Real.Gamma (n + p + q) / Real.Gamma (m + p + n) *
          (Polynomial.genLaguerre ℝ ((n + p + q - 1 : ℕ) : ℝ) (m - q)).eval (r ^ 2) *
          r ^ (p + q))) = bargmannRadialWeight n m p q := by
    simpa only [← sq, mul_assoc] using radial_normSq_factor_integral (n := n) m p q hqm
  have hsph : ⟪ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere ℂ h₁.1,
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere ℂ h₂.1⟫_ℂ =
      ∫ u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        star (h₁.1 u) * h₂.1 u ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere h₁.1,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere h₂.1] with u hu₁ hu₂
    rw [hu₁, hu₂, RCLike.inner_apply, Complex.star_def, mul_comm]
  rw [hrad, hsph]

/-- Literal eq. (2.5) radial weight $\gamma_{\mathrm{lit}}(n, m; p, q) =
\frac{(m-q)!(p+q+n-1)!}{2}\frac{\Gamma(n+p+q)}{\Gamma(m+p+q)}$ from `arXiv:1210.7734v1`
(`main.tex` line 173). -/
noncomputable def bargmannRadialWeightLiteral (n m p q : ℕ) : ℝ :=
  (((m - q).factorial : ℝ) * ((p + q + n - 1).factorial : ℝ) / 2) *
    (Real.Gamma (n + p + q) / Real.Gamma (m + p + q))

theorem bargmannRadialWeightLiteral_def (n m p q : ℕ) :
    bargmannRadialWeightLiteral n m p q =
      (((m - q).factorial : ℝ) * ((p + q + n - 1).factorial : ℝ) / 2) *
        (Real.Gamma (n + p + q) / Real.Gamma (m + p + q)) := by
  rfl

/-- Counterexample for literal eq. (2.5) at `(n, m, p, q) = (1, 0, 2, 0)`: actual weight
is `1`, whereas literal eq. (2.5) evaluates to `2`, contradicting the $L^2(d\gamma_1)$ squared
norm of a unit spherical harmonic in $H(2, 0)$. -/
theorem bargmannRadialWeightLiteral_one_zero_two_zero :
    bargmannRadialWeight 1 0 2 0 = 1 ∧
      bargmannRadialWeightLiteral 1 0 2 0 = 2 ∧
      bargmannRadialWeight 1 0 2 0 ≠ bargmannRadialWeightLiteral 1 0 2 0 := by
  have h1 : bargmannRadialWeight 1 0 2 0 = 1 := by
    rw [bargmannRadialWeight_def]
    norm_num [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  have h2 : bargmannRadialWeightLiteral 1 0 2 0 = 2 := by
    rw [bargmannRadialWeightLiteral_def]
    norm_num [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num,
      show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Counterexample for literal eq. (2.5) at `(n, m, p, q) = (n, 0, 0, 0)`: literal
eq. (2.5) has `Γ(0) = 0` in its denominator and evaluates to `0`, whereas the actual
$L^2(d\gamma_n)$ radial weight is `(n - 1)! / 2 > 0`. -/
theorem bargmannRadialWeightLiteral_zero_zero_zero (n : ℕ) [NeZero n] :
    bargmannRadialWeightLiteral n 0 0 0 = 0 ∧
      bargmannRadialWeight n 0 0 0 = ((n - 1).factorial : ℝ) / 2 ∧
      0 < bargmannRadialWeight n 0 0 0 := by
  have hlit : bargmannRadialWeightLiteral n 0 0 0 = 0 := by
    rw [bargmannRadialWeightLiteral_def]
    simp [Real.Gamma_zero]
  have hact : bargmannRadialWeight n 0 0 0 = ((n - 1).factorial : ℝ) / 2 := by
    rw [bargmannRadialWeight_def]
    have hG : Real.Gamma (n : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n))).ne'
    simp [hG]
  exact ⟨hlit, hact, bargmannRadialWeight_pos 0 0 0⟩

end PolarOrthogonality

/-! ### 2. Completeness, Orthonormal Basis, and `[AIZ:00]` Characterization -/

section AIZCharacterization

private lemma poly_eq_sum_genLaguerre (α : ℝ) : ∀ (d : ℕ) (R : ℝ[X]), R.natDegree ≤ d →
    ∃ a : ℕ → ℝ, R = ∑ r ∈ Finset.range (d + 1),
      Polynomial.C (a r) * Polynomial.genLaguerre ℝ α r
  | 0, R, hR => by
    refine ⟨fun _ ↦ R.coeff 0, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton, Polynomial.genLaguerre_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_le_zero hR
  | d + 1, R, hR => by
    let lc : ℝ := (Polynomial.genLaguerre ℝ α (d + 1)).leadingCoeff
    have hlc : lc ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.genLaguerre_ne_zero ℝ α (d + 1))
    let c : ℝ := R.coeff (d + 1) / lc
    let R' : ℝ[X] := R - Polynomial.C c * Polynomial.genLaguerre ℝ α (d + 1)
    have hdeg' : R'.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
      · have hnd : (Polynomial.genLaguerre ℝ α (d + 1)).natDegree = d + 1 :=
          Polynomial.natDegree_genLaguerre ℝ α (d + 1)
        have hl : (Polynomial.genLaguerre ℝ α (d + 1)).coeff (d + 1) = lc := by
          dsimp only [lc]; rw [Polynomial.leadingCoeff, hnd]
        rw [hl, div_mul_cancel₀ _ hlc, sub_self]
      · have hR0 : R.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hL0 : (Polynomial.genLaguerre ℝ α (d + 1)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by
            rw [Polynomial.natDegree_genLaguerre]; omega)
        rw [hR0, hL0, mul_zero, sub_zero]
    obtain ⟨a', ha'⟩ := poly_eq_sum_genLaguerre α d R' hdeg'
    refine ⟨fun r ↦ if r = d + 1 then c else a' r, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [ite_eq_left rfl, show R = R' +
        Polynomial.C c * Polynomial.genLaguerre ℝ α (d + 1) by dsimp only [R']; ring, ha']
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hne : r ≠ d + 1 := by have := Finset.mem_range.mp hr; omega
    rw [ite_eq_right hne]

private lemma memLp_one_add_norm_sq_pow' {n : ℕ} [NeZero n] (D : ℕ) :
    MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ (1 + ‖z‖ ^ 2) ^ D) 2
      (complexGaussianMeasure n) := by
  rw [memLp_two_complexGaussianMeasure_iff]
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  have hint : Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦
      Real.exp (-‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ (2 * D)) volume := by
    rw [integrable_radial_norm_sq_iff (h := fun s ↦ Real.exp (-s) * (1 + s) ^ (2 * D))]
    have hn : -1 < (n : ℝ) - 1 := by linarith [(Nat.cast_pos (α := ℝ)).mpr (NeZero.pos n)]
    refine (Polynomial.integrableOn_poly_mul_laguerreWeight hn
      ((1 + (Polynomial.X : ℝ[X])) ^ (2 * D))).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    ring
  refine hint.congr (Eventually.of_forall fun z ↦ ?_)
  have hexp : (Real.exp (-‖z‖ ^ 2 / 2)) ^ 2 = Real.exp (-‖z‖ ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp only [smul_eq_mul, mul_pow, hexp, ← pow_mul, mul_comm D 2]

private lemma continuous_and_bound_evalComplexConj {n : ℕ}
    (Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦ MvPolynomial.evalComplexConj z Q) ∧
      ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ z : EuclideanSpace ℂ (Fin n),
        ‖MvPolynomial.evalComplexConj z Q‖ ≤ C * (1 + ‖z‖ ^ 2) ^ D := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨continuous_const.congr fun _ ↦ (by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]),
      ‖c‖, 0, norm_nonneg _, fun z ↦ by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; simp⟩
  | add A B hA hB =>
    obtain ⟨hcA, CA, DA, hCA, hbdA⟩ := hA
    obtain ⟨hcB, CB, DB, hCB, hbdB⟩ := hB
    refine ⟨(hcA.add hcB).congr (fun z ↦ (map_add _ A B).symm),
      CA + CB, max DA DB, by positivity, fun z ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
    have hDA : (1 + ‖z‖ ^ 2) ^ DA ≤ (1 + ‖z‖ ^ 2) ^ max DA DB :=
      pow_le_pow_right₀ h1 (le_max_left _ _)
    have hDB : (1 + ‖z‖ ^ 2) ^ DB ≤ (1 + ‖z‖ ^ 2) ^ max DA DB :=
      pow_le_pow_right₀ h1 (le_max_right _ _)
    rw [map_add]
    calc ‖MvPolynomial.evalComplexConj z A + MvPolynomial.evalComplexConj z B‖
        ≤ ‖MvPolynomial.evalComplexConj z A‖ + ‖MvPolynomial.evalComplexConj z B‖ :=
          norm_add_le _ _
      _ ≤ CA * (1 + ‖z‖ ^ 2) ^ DA + CB * (1 + ‖z‖ ^ 2) ^ DB := add_le_add (hbdA z) (hbdB z)
      _ ≤ CA * (1 + ‖z‖ ^ 2) ^ max DA DB + CB * (1 + ‖z‖ ^ 2) ^ max DA DB := by gcongr
      _ = (CA + CB) * (1 + ‖z‖ ^ 2) ^ max DA DB := by ring
  | mul_X A s hA =>
    obtain ⟨hcA, CA, DA, hCA, hbdA⟩ := hA
    have hcX : Continuous fun z : EuclideanSpace ℂ (Fin n) ↦
        MvPolynomial.evalComplexConj z (MvPolynomial.X s) := by
      cases s with
      | inl r =>
        exact (EuclideanSpace.proj r).continuous.congr fun z ↦
          (MvPolynomial.evalComplexConj_X_inl z r).symm
      | inr r =>
        exact (continuous_star.comp (EuclideanSpace.proj r).continuous).congr fun z ↦
          (MvPolynomial.evalComplexConj_X_inr z r).symm
    refine ⟨(hcA.mul hcX).congr (fun z ↦ (map_mul _ A _).symm),
      CA, DA + 1, hCA, fun z ↦ ?_⟩
    have hX_le : ‖MvPolynomial.evalComplexConj z (MvPolynomial.X s)‖ ≤ 1 + ‖z‖ ^ 2 := by
      have hz : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
      cases s with
      | inl r =>
        rw [MvPolynomial.evalComplexConj_X_inl]
        exact (PiLp.norm_apply_le z r).trans hz
      | inr r =>
        rw [MvPolynomial.evalComplexConj_X_inr, norm_star]
        exact (PiLp.norm_apply_le z r).trans hz
    rw [map_mul, norm_mul]
    calc ‖MvPolynomial.evalComplexConj z A‖ * ‖MvPolynomial.evalComplexConj z (MvPolynomial.X s)‖
        ≤ (CA * (1 + ‖z‖ ^ 2) ^ DA) * (1 + ‖z‖ ^ 2) :=
          mul_le_mul (hbdA z) hX_le (norm_nonneg _) (by positivity)
      _ = CA * (1 + ‖z‖ ^ 2) ^ (DA + 1) := by rw [pow_succ]; ring

private lemma memLp_evalComplexConj' {n : ℕ} [NeZero n] (Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ MvPolynomial.evalComplexConj z Q) 2
      (complexGaussianMeasure n) := by
  obtain ⟨hc, C, D, hC, hbd⟩ := continuous_and_bound_evalComplexConj Q
  exact ((memLp_one_add_norm_sq_pow' D).const_mul C).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by
      simpa [Real.norm_of_nonneg (show 0 ≤ C * (1 + ‖z‖ ^ 2) ^ D by positivity)] using hbd z)

private noncomputable def evalComplexConjLp' (n : ℕ) [NeZero n] :
    MvPolynomial (Fin n ⊕ Fin n) ℂ →ₗ[ℂ] Lp ℂ 2 (complexGaussianMeasure n) where
  toFun Q := (memLp_evalComplexConj' Q).toLp (fun z ↦ MvPolynomial.evalComplexConj z Q)
  map_add' A B := by
    apply Lp.ext
    filter_upwards [(memLp_evalComplexConj' (A + B)).coeFn_toLp,
      Lp.coeFn_add ((memLp_evalComplexConj' A).toLp _) ((memLp_evalComplexConj' B).toLp _),
      (memLp_evalComplexConj' A).coeFn_toLp, (memLp_evalComplexConj' B).coeFn_toLp] with
        z h1 h3 hA hB
    rw [h1, h3, Pi.add_apply, hA, hB, map_add]
  map_smul' c A := by
    apply Lp.ext
    filter_upwards [(memLp_evalComplexConj' (c • A)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_evalComplexConj' A).toLp _),
      (memLp_evalComplexConj' A).coeFn_toLp] with z h1 h2 hA
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, hA, smul_eq_mul, map_smul, smul_eq_mul]

private noncomputable def complexHermiteMvPoly {n : ℕ} (α β : Fin n → ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∏ j : Fin n,
    MvPolynomial.C
        (((Real.sqrt (Real.pi * ((α j).factorial : ℝ) * ((β j).factorial : ℝ)) : ℝ) : ℂ)⁻¹) *
      ∑ r ∈ Finset.range (min (α j) (β j) + 1),
        MvPolynomial.C ((-1 : ℂ) ^ r * (r.factorial : ℂ) * ((α j).choose r : ℂ) *
          ((β j).choose r : ℂ)) *
          MvPolynomial.X (Sum.inl j) ^ (α j - r) *
          MvPolynomial.X (Sum.inr j) ^ (β j - r)

private lemma evalComplexConj_complexHermiteMvPoly {n : ℕ} (α β : Fin n → ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    MvPolynomial.evalComplexConj z (complexHermiteMvPoly α β) = complexHermiteFun α β z := by
  rw [complexHermiteMvPoly, complexHermiteFun_apply, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, map_sum, complexHermiteFun1D_apply, div_eq_inv_mul]
  congr 1
  rw [complexHermite1D_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, map_pow,
    map_pow, MvPolynomial.evalComplexConj_X_inl, MvPolynomial.evalComplexConj_X_inr,
    Complex.star_def]

private lemma generalizedBargmannSubmodule_orthogonal_of_ne {n m₁ m₂ : ℕ} (hne : m₁ ≠ m₂)
    {f : Lp ℂ 2 (complexGaussianMeasure n)} {g : Lp ℂ 2 (complexGaussianMeasure n)}
    (hf : f ∈ generalizedBargmannSubmodule n (m₁ : ℂ))
    (hg : g ∈ generalizedBargmannSubmodule n (m₂ : ℂ)) :
    ⟪f, g⟫_ℂ = 0 := by
  rw [mem_generalizedBargmannSubmodule_nat_iff_inner_eq_zero] at hf hg
  have hhas : HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
      ⟪f, complexHermiteHilbertBasis n p⟫_ℂ * ⟪complexHermiteHilbertBasis n p, g⟫_ℂ)
      ⟪f, g⟫_ℂ := by
    have hr := (complexHermiteHilbertBasis n).hasSum_repr g
    have hm := hr.map (innerSL ℂ f).toLinearMap (innerSL ℂ f).continuous
    refine hm.congr_fun fun p ↦ ?_
    rw [Function.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_smul_right,
      HilbertBasis.repr_apply_apply, mul_comm]
  have hzero : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      ⟪f, complexHermiteHilbertBasis n p⟫_ℂ * ⟪complexHermiteHilbertBasis n p, g⟫_ℂ = 0 :=
    fun p ↦ by
      by_cases hp : ∑ j : Fin n, p.2 j = m₁
      · have hne2 : ∑ j : Fin n, p.2 j ≠ m₂ := hp ▸ hne
        rw [hg p hne2, mul_zero]
      · rw [← inner_conj_symm, hf p hp, map_zero, zero_mul]
  simpa [hzero] using hhas.tsum_eq.symm

private lemma orthogonal_bargmannRadialHarmonicLp_eq_bot {n : ℕ} [NeZero n] (m : ℕ)
    {f : Lp ℂ 2 (complexGaussianMeasure n)}
    (hf : f ∈ generalizedBargmannSubmodule n (m : ℂ))
    (horth : ∀ (p q : ℕ) (hqm : q ≤ m) (h : MvPolynomial.biharmonicSphereSubmodule n p q),
      ⟪bargmannRadialHarmonicLp n m p q hqm h, f⟫_ℂ = 0) :
    f = 0 := by
  let S : Submodule ℂ (Lp ℂ 2 (complexGaussianMeasure n)) :=
    Submodule.span ℂ {v | ∃ (m' p q : ℕ) (hq : q ≤ m')
      (h : MvPolynomial.biharmonicSphereSubmodule n p q),
      bargmannRadialHarmonicLp n m' p q hq h = v}
  have hf_orth_S : ∀ v ∈ S, ⟪v, f⟫_ℂ = 0 := by
    intro v hv
    refine Submodule.span_induction (fun _ ⟨m', p, q, hq, h, hEq⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hv
    rw [← hEq]
    by_cases hmm : m' = m
    · subst hmm; exact horth p q hq h
    · exact generalizedBargmannSubmodule_orthogonal_of_ne hmm
        (bargmannRadialHarmonicLp_mem_generalizedBargmannSubmodule m' p q hq h) hf
  have hnorm_mem : ∀ (p q s : ℕ) (H : MvPolynomial (Fin n ⊕ Fin n) ℂ),
      H ∈ MvPolynomial.biharmonicSubmodule n p q →
      evalComplexConjLp' n (MvPolynomial.normSqPoly n ^ s * H) ∈ S := by
    intro p q s H hH
    let d : ℕ := n + p + q - 1
    obtain ⟨a, ha⟩ := poly_eq_sum_genLaguerre (d : ℝ) s (Polynomial.X ^ s)
      (by simp)
    let h : MvPolynomial.biharmonicSphereSubmodule n p q :=
      biharmonicPolyEquivSphere n p q ⟨H, hH⟩
    have hH_eq : ((biharmonicPolyEquivSphere n p q).symm h).1 = H :=
      congrArg Subtype.val ((biharmonicPolyEquivSphere n p q).symm_apply_apply ⟨H, hH⟩)
    have hcoeff_pos : ∀ r : ℕ, 0 < (((q + r - q).factorial : ℝ) *
        Real.Gamma (n + p + q) / Real.Gamma (q + r + p + n)) := fun r ↦ by
      have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      positivity
    have heq_lp : evalComplexConjLp' n (MvPolynomial.normSqPoly n ^ s * H) =
        ∑ r ∈ Finset.range (s + 1),
          ((a r / (((q + r - q).factorial : ℝ) * Real.Gamma (n + p + q) /
            Real.Gamma (q + r + p + n)) : ℝ) : ℂ) •
            bargmannRadialHarmonicLp n (q + r) p q (Nat.le_add_right q r) h := by
      apply Lp.ext
      have hsum_ae := Lp.coeFn_fun_finsetSum (Finset.range (s + 1)) fun r ↦
        ((a r / (((q + r - q).factorial : ℝ) * Real.Gamma (n + p + q) /
          Real.Gamma (q + r + p + n)) : ℝ) : ℂ) •
          bargmannRadialHarmonicLp n (q + r) p q (Nat.le_add_right q r) h
      have hsmul_ae : ∀ᵐ z ∂complexGaussianMeasure n, ∀ r ∈ Finset.range (s + 1),
          (((((a r / (((q + r - q).factorial : ℝ) * Real.Gamma (n + p + q) /
              Real.Gamma (q + r + p + n)) : ℝ) : ℂ) •
            bargmannRadialHarmonicLp n (q + r) p q (Nat.le_add_right q r) h :
            Lp ℂ 2 (complexGaussianMeasure n)) : EuclideanSpace ℂ (Fin n) → ℂ) z) =
            ((a r / (((q + r - q).factorial : ℝ) * Real.Gamma (n + p + q) /
              Real.Gamma (q + r + p + n)) : ℝ) : ℂ) *
              bargmannRadialHarmonicMode (q + r) p q h z := by
        rw [Finset.eventually_all]
        intro r _
        filter_upwards [Lp.coeFn_smul ((a r / (((q + r - q).factorial : ℝ) *
            Real.Gamma (n + p + q) / Real.Gamma (q + r + p + n)) : ℝ) : ℂ)
            (bargmannRadialHarmonicLp n (q + r) p q (Nat.le_add_right q r) h),
          coeFn_bargmannRadialHarmonicLp (n := n) (Nat.le_add_right q r) h] with z hz1 hz2
        rw [hz1, Pi.smul_apply, smul_eq_mul, hz2]
      filter_upwards [(memLp_evalComplexConj' _).coeFn_toLp, hsum_ae, hsmul_ae] with
          z hz_l hz_sum hz_smul
      have hz_l' : ((memLp_evalComplexConj' _).toLp _ : _ → ℂ) z =
          MvPolynomial.evalComplexConj z (MvPolynomial.normSqPoly n ^ s * H) := hz_l
      rw [evalComplexConjLp', LinearMap.coe_mk, AddHom.coe_mk]
      rw [hz_l', hz_sum, Finset.sum_congr rfl fun r hr ↦ hz_smul r hr]
      rw [map_mul, map_pow, MvPolynomial.evalComplexConj_normSqPoly,
        ← Complex.ofReal_pow, ← Complex.ofReal_pow]
      have hX := congrArg (Polynomial.eval (‖z‖ ^ 2)) ha
      simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C] at hX
      rw [hX, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [bargmannRadialHarmonicMode_def]; dsimp only
      rw [kummerM_neg_add_eq_genLaguerre (q + r) p q (Nat.le_add_right q r) (‖z‖ ^ 2),
        Nat.cast_add q r, radialHarmonicExtension_def, hH_eq]
      have hcr : (((r.factorial : ℝ) * Real.Gamma (n + p + q) /
          Real.Gamma (q + r + p + n)) : ℝ) ≠ 0 := by
        simpa [show q + r - q = r by omega] using (hcoeff_pos r).ne'
      dsimp only
      rw [show q + r - q = r by omega,
        ← mul_assoc _ _ (MvPolynomial.evalComplexConj z H),
        ← mul_assoc ((a r / _ : ℝ) : ℂ), ← Complex.ofReal_mul (a r / _),
        div_mul_cancel₀ _ hcr, ← Complex.ofReal_mul]
    rw [heq_lp]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨q + r, p, q, Nat.le_add_right q r, h, rfl⟩
  have hbihom_mem : ∀ (j k : ℕ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ),
      P ∈ MvPolynomial.bihomogeneousSubmodule n j k → evalComplexConjLp' n P ∈ S := by
    intro j k P hP
    rw [MvPolynomial.bihomogeneousSubmodule_eq_biSup_biharmonicSubmodule] at hP
    refine Submodule.iSup_induction _ (motive := fun Q ↦ evalComplexConjLp' n Q ∈ S) hP
      (fun s P' hP' ↦ ?_)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    refine Submodule.iSup_induction _ (motive := fun Q ↦ evalComplexConjLp' n Q ∈ S) hP'
      (fun _ P'' hP'' ↦ ?_)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    rcases Submodule.mem_map.mp hP'' with ⟨H, hH, rfl⟩
    rw [LinearMap.mulLeft_apply]
    exact hnorm_mem (j - s) (k - s) s H hH
  have hpoly_mem : ∀ Q : MvPolynomial (Fin n ⊕ Fin n) ℂ, evalComplexConjLp' n Q ∈ S := by
    intro Q
    rw [Q.as_sum, map_sum]
    refine Submodule.sum_mem _ fun s _ ↦
      hbihom_mem (MvPolynomial.holoDeg s) (MvPolynomial.antiHoloDeg s) _ ?_
    exact MvPolynomial.mem_bihomogeneousSubmodule_iff.mpr
      (MvPolynomial.isBihomogeneous_monomial s (Q.coeff s))
  apply (complexHermiteHilbertBasis n).repr.injective
  ext ⟨α, β⟩
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
  have he_eq : complexHermiteHilbertBasis n (α, β) =
      evalComplexConjLp' n (complexHermiteMvPoly α β) := by
    rw [complexHermiteHilbertBasis_eq_toLp α β]
    apply Lp.ext
    filter_upwards [(memLp_complexHermiteFun α β).coeFn_toLp,
      (memLp_evalComplexConj' (complexHermiteMvPoly α β)).coeFn_toLp] with z hz1 hz2
    change ((memLp_complexHermiteFun α β).toLp (complexHermiteFun α β) : _ → ℂ) z =
      ((memLp_evalComplexConj' (complexHermiteMvPoly α β)).toLp _ : _ → ℂ) z
    rw [hz1, hz2, evalComplexConj_complexHermiteMvPoly]
  rw [he_eq]
  exact hf_orth_S _ (hpoly_mem (complexHermiteMvPoly α β))

/-- Index set $\Xi_{n, m} = \{(p, q, j) : p \in \mathbb{N}, 0 \le q \le m,
0 \le j < d(n, p, q)\}$ for the `[AIZ:00]` radial-harmonic orthonormal basis of
$A_m^2(\mathbb{C}^n)$. -/
abbrev BargmannBidegreeIndex (n m : ℕ) : Type :=
  Σ (p : ℕ) (q : Fin (m + 1)), Fin (follandBiharmonicDim n p q)

/-- Orthonormal basis $\{h_{p,q}^j\}_{1 \le j \le d(n,p,q)}$ of `biharmonicSphereLpSubmodule n p q`
indexed by `Fin (follandBiharmonicDim n p q)`. -/
noncomputable def biharmonicSphereOrthonormalBasis (n p q : ℕ) [NeZero n] :
    OrthonormalBasis (Fin (follandBiharmonicDim n p q)) ℂ
      (biharmonicSphereLpSubmodule n p q) :=
  (stdOrthonormalBasis ℂ (biharmonicSphereLpSubmodule n p q)).reindex
    (finCongr ((finrank_biharmonicSphereLpSubmodule n p q).trans
      (finrank_biharmonicSphereSubmodule_eq_follandBiharmonicDim p q)))

/-- Continuous spherical harmonic representative $h_{p,q}^j \in H(p, q)$ of the $j$-th
orthonormal basis vector of `biharmonicSphereLpSubmodule n p q`. -/
noncomputable def biharmonicSphereBasisFun (n p q : ℕ) [NeZero n]
    (j : Fin (follandBiharmonicDim n p q)) : MvPolynomial.biharmonicSphereSubmodule n p q :=
  (biharmonicSphereEquivLp n p q).symm (biharmonicSphereOrthonormalBasis n p q j)

theorem toLp_biharmonicSphereBasisFun_eq {n p q : ℕ} [NeZero n]
    (j : Fin (follandBiharmonicDim n p q)) :
    ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere ℂ
        (biharmonicSphereBasisFun n p q j).1 =
      (biharmonicSphereOrthonormalBasis n p q j :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere) :=
  toLp_coe_biharmonicSphereEquivLp_symm (biharmonicSphereOrthonormalBasis n p q j)

private noncomputable def bargmannRadialHarmonicUnitVec {n : ℕ} [NeZero n] (m : ℕ)
    (idx : BargmannBidegreeIndex n m) : generalizedBargmannSubmodule n (m : ℂ) :=
  ⟨((Real.sqrt (bargmannRadialWeight n m idx.1 idx.2.1))⁻¹ : ℂ) •
      bargmannRadialHarmonicLp n m idx.1 idx.2.1 (Nat.lt_succ_iff.mp idx.2.1.2)
        (biharmonicSphereBasisFun n idx.1 idx.2.1 idx.2.2),
    Submodule.smul_mem _ _ (bargmannRadialHarmonicLp_mem_generalizedBargmannSubmodule m idx.1
      idx.2.1 (Nat.lt_succ_iff.mp idx.2.1.2) _)⟩

private lemma orthonormal_bargmannRadialHarmonicUnitVec {n : ℕ} [NeZero n] (m : ℕ) :
    Orthonormal ℂ (bargmannRadialHarmonicUnitVec (n := n) m) := by
  classical
  rw [orthonormal_iff_ite]
  intro i₁ i₂
  rcases i₁ with ⟨p₁, q₁, j₁⟩
  rcases i₂ with ⟨p₂, q₂, j₂⟩
  change ⟪((Real.sqrt (bargmannRadialWeight n m p₁ q₁))⁻¹ : ℂ) •
      bargmannRadialHarmonicLp n m p₁ q₁ (Nat.lt_succ_iff.mp q₁.2)
        (biharmonicSphereBasisFun n p₁ q₁ j₁),
    ((Real.sqrt (bargmannRadialWeight n m p₂ q₂))⁻¹ : ℂ) •
      bargmannRadialHarmonicLp n m p₂ q₂ (Nat.lt_succ_iff.mp q₂.2)
        (biharmonicSphereBasisFun n p₂ q₂ j₂)⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
  by_cases hpq : (p₁, (q₁ : ℕ)) = (p₂, (q₂ : ℕ))
  · have hp : p₁ = p₂ := congrArg Prod.fst hpq
    have hq : (q₁ : ℕ) = (q₂ : ℕ) := congrArg Prod.snd hpq
    subst hp
    obtain rfl : q₁ = q₂ := Fin.ext hq
    rw [inner_bargmannRadialHarmonicLp_same m p₁ q₁ (Nat.lt_succ_iff.mp q₁.2)]
    simp_rw [toLp_biharmonicSphereBasisFun_eq]
    have hnorm_on := orthonormal_iff_ite.mp
      (biharmonicSphereOrthonormalBasis n p₁ q₁).orthonormal j₁ j₂
    rw [← Submodule.coe_inner, hnorm_on]
    have hwpos := bargmannRadialWeight_pos (n := n) m p₁ q₁
    have hsq : ((Real.sqrt (bargmannRadialWeight n m p₁ q₁) : ℂ)⁻¹) *
        ((Real.sqrt (bargmannRadialWeight n m p₁ q₁) : ℂ)⁻¹) *
        (bargmannRadialWeight n m p₁ q₁ : ℂ) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← mul_inv, Real.mul_self_sqrt hwpos.le, inv_mul_cancel₀ hwpos.ne', Complex.ofReal_one]
    by_cases hj : j₁ = j₂
    · subst hj; simp only [↓reduceIte, mul_one]; rw [← mul_assoc, hsq]
    · have hne : (⟨p₁, q₁, j₁⟩ : BargmannBidegreeIndex n m) ≠ ⟨p₁, q₁, j₂⟩ := by
        intro h; apply hj
        rcases Sigma.ext_iff.mp h with ⟨_, h2⟩
        rw [heq_iff_eq] at h2
        exact eq_of_heq (Sigma.ext_iff.mp h2).2
      simp [hj, hne]
  · rw [inner_bargmannRadialHarmonicLp_eq_zero_of_ne m p₁ q₁ p₂ q₂ _ _ _ _ hpq,
      mul_zero, mul_zero]
    have hne : (⟨p₁, q₁, j₁⟩ : BargmannBidegreeIndex n m) ≠ ⟨p₂, q₂, j₂⟩ := by
      intro h; apply hpq
      have h1 : p₁ = p₂ := congrArg (fun x : BargmannBidegreeIndex n m ↦ x.1) h
      subst h1
      have h2 : q₁ = q₂ := congrArg (fun x : BargmannBidegreeIndex n m ↦ x.2.1) h
      simp [h2]
    rw [ite_eq_right hne]

private lemma radialHarmonicExtension_sum {n p q : ℕ} [NeZero n] {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (b : ι → MvPolynomial.biharmonicSphereSubmodule n p q)
    (z : EuclideanSpace ℂ (Fin n)) :
    radialHarmonicExtension (∑ j ∈ s, c j • b j) z =
      ∑ j ∈ s, c j * radialHarmonicExtension (b j) z := by
  simp only [radialHarmonicExtension_def, map_sum, map_smul, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, smul_eq_mul]

private lemma bargmannRadialHarmonicLp_sum_eq {n : ℕ} [NeZero n] (m p q : ℕ) (hqm : q ≤ m)
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (b : ι → MvPolynomial.biharmonicSphereSubmodule n p q)
    {h : MvPolynomial.biharmonicSphereSubmodule n p q} (hsum : ∑ j, c j • b j = h) :
    bargmannRadialHarmonicLp n m p q hqm h =
      ∑ j, c j • bargmannRadialHarmonicLp n m p q hqm (b j) := by
  apply Lp.ext
  have hsum_ae := Lp.coeFn_fun_finsetSum Finset.univ fun j ↦
    c j • bargmannRadialHarmonicLp n m p q hqm (b j)
  have hsmul_ae : ∀ᵐ z ∂complexGaussianMeasure n, ∀ j : ι,
      ((c j • bargmannRadialHarmonicLp n m p q hqm (b j) :
        Lp ℂ 2 (complexGaussianMeasure n)) : EuclideanSpace ℂ (Fin n) → ℂ) z =
        c j * bargmannRadialHarmonicMode m p q (b j) z := by
    rw [ae_all_iff]; intro j
    filter_upwards [Lp.coeFn_smul (c j) (bargmannRadialHarmonicLp n m p q hqm (b j)),
      coeFn_bargmannRadialHarmonicLp (n := n) hqm (b j)] with z hz1 hz2
    rw [hz1, Pi.smul_apply, smul_eq_mul, hz2]
  filter_upwards [coeFn_bargmannRadialHarmonicLp (n := n) hqm h, hsum_ae, hsmul_ae]
    with z hzl hzs hzm
  rw [hzl, hzs, Finset.sum_congr rfl fun j _ ↦ hzm j]
  simp only [bargmannRadialHarmonicMode_def]
  rw [← hsum, radialHarmonicExtension_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

private lemma biharmonicSphereBasisFun_sum_repr {n p q : ℕ} [NeZero n]
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) :
    let h_lp : biharmonicSphereLpSubmodule n p q :=
      ⟨ContinuousMap.toLp 2 _ ℂ h.1, mem_biharmonicSphereLpSubmodule_iff.mpr ⟨h.1, h.2, rfl⟩⟩
    ∑ j : Fin (follandBiharmonicDim n p q),
      (biharmonicSphereOrthonormalBasis n p q).repr h_lp j •
        biharmonicSphereBasisFun n p q j = h := by
  intro h_lp
  apply Subtype.ext
  have hre := congrArg Subtype.val ((biharmonicSphereOrthonormalBasis n p q).sum_repr' h_lp)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hre ⊢
  have hcoe : (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere ℂ)
      (∑ j, (biharmonicSphereOrthonormalBasis n p q).repr h_lp j •
        (biharmonicSphereBasisFun n p q j).1) = h_lp.1 := by
    rw [map_sum]
    simp_rw [map_smul, toLp_biharmonicSphereBasisFun_eq]
    simpa only [OrthonormalBasis.repr_apply_apply] using hre
  exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) _ hcoe

/-- Complete orthonormal Hilbert basis of the generalized Bargmann eigenspace
$A_m^2(\mathbb{C}^n)$ given by the normalized radial-harmonic modes
$\gamma(n, m; p, q)^{-1/2} \, {}_1F_1(-m+q; n+p+q; \|z\|^2) P_{h_{p,q}^j}(z, \overline{z})$. -/
noncomputable def bargmannRadialHarmonicHilbertBasis (n m : ℕ) [NeZero n] :
    HilbertBasis (BargmannBidegreeIndex n m) ℂ (generalizedBargmannSubmodule n (m : ℂ)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_bargmannRadialHarmonicUnitVec m) <| by
    rw [Submodule.eq_bot_iff]
    intro f hf
    apply Subtype.ext
    refine orthogonal_bargmannRadialHarmonicLp_eq_bot m f.2 fun p q hqm h ↦ ?_
    let q' : Fin (m + 1) := ⟨q, Nat.lt_succ_of_le hqm⟩
    let h_lp : biharmonicSphereLpSubmodule n p q :=
      ⟨ContinuousMap.toLp 2 _ ℂ h.1, mem_biharmonicSphereLpSubmodule_iff.mpr ⟨h.1, h.2, rfl⟩⟩
    have hmode_sum : bargmannRadialHarmonicLp n m p q hqm h =
        ∑ j : Fin (follandBiharmonicDim n p q),
          (biharmonicSphereOrthonormalBasis n p q).repr h_lp j •
            bargmannRadialHarmonicLp n m p q hqm (biharmonicSphereBasisFun n p q j) :=
      bargmannRadialHarmonicLp_sum_eq m p q hqm _ _ (biharmonicSphereBasisFun_sum_repr h)
    rw [hmode_sum, sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_left]
    have hj_orth := (Submodule.mem_orthogonal _ _).mp hf
      (bargmannRadialHarmonicUnitVec m ⟨p, q', j⟩)
      (Submodule.subset_span ⟨⟨p, q', j⟩, rfl⟩)
    change ⟪(((Real.sqrt (bargmannRadialWeight n m p q))⁻¹ : ℂ) •
        bargmannRadialHarmonicLp n m p q hqm (biharmonicSphereBasisFun n p q j)), f.1⟫_ℂ = 0
      at hj_orth
    rw [inner_smul_left, map_inv₀, Complex.conj_ofReal] at hj_orth
    have hinv : ((Real.sqrt (bargmannRadialWeight n m p q) : ℝ) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (bargmannRadialWeight_pos m p q)).ne')
    have h0 := (mul_eq_zero.mp hj_orth).resolve_left hinv
    rw [h0, mul_zero]

/-- `[AIZ:00]` Proposition part (ii) (`main.tex` lines 145–175): $f \in A_m^2(\mathbb{C}^n)$
if and only if $f$ has an $L^2(\mathbb{C}^n, d\gamma_n)$-convergent radial-harmonic expansion
with $\sum_{(p,q,j)} \gamma(n, m; p, q) |a_{p,q,j}|^2 < \infty$. -/
theorem mem_generalizedBargmannSubmodule_iff_hasSum_biharmonic {n : ℕ} [NeZero n] (m : ℕ)
    (f : Lp ℂ 2 (complexGaussianMeasure n)) :
    f ∈ generalizedBargmannSubmodule n (m : ℂ) ↔
      ∃ a : BargmannBidegreeIndex n m → ℂ,
        (Summable fun idx ↦ bargmannRadialWeight n m idx.1 idx.2.1 * ‖a idx‖ ^ 2) ∧
        HasSum (fun idx ↦ a idx •
          bargmannRadialHarmonicLp n m idx.1 idx.2.1 (Nat.lt_succ_iff.mp idx.2.1.2)
            (biharmonicSphereBasisFun n idx.1 idx.2.1 idx.2.2)) f := by
  constructor
  · intro hf
    let b := bargmannRadialHarmonicHilbertBasis n m
    let a : BargmannBidegreeIndex n m → ℂ := fun idx ↦
      b.repr ⟨f, hf⟩ idx / ((Real.sqrt (bargmannRadialWeight n m idx.1 idx.2.1) : ℝ) : ℂ)
    refine ⟨a, ?_, ?_⟩
    · have hsum : Summable fun idx ↦ ‖b.repr ⟨f, hf⟩ idx‖ ^ 2 := by
        have hmem := (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by norm_num)).mp
          (lp.memℓp (b.repr ⟨f, hf⟩))
        simpa [Real.rpow_two] using hmem
      refine hsum.congr fun idx ↦ ?_
      have hw := bargmannRadialWeight_pos (n := n) m idx.1 idx.2.1
      rw [show a idx = _ from rfl, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hw.le]
      field_simp [hw.ne']
    · have hhas := (b.hasSum_repr ⟨f, hf⟩).map
        (generalizedBargmannSubmodule n (m : ℂ)).subtypeL
        (generalizedBargmannSubmodule n (m : ℂ)).subtypeL.continuous
      refine hhas.congr_fun fun idx ↦ ?_
      have hb_eq : ((b idx : generalizedBargmannSubmodule n (m : ℂ)) :
          Lp ℂ 2 (complexGaussianMeasure n)) =
          (bargmannRadialHarmonicUnitVec m idx : Lp ℂ 2 (complexGaussianMeasure n)) := by
        dsimp only [b]
        rw [bargmannRadialHarmonicHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
      rw [Function.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
        Submodule.coe_smul_of_tower, hb_eq]
      dsimp only [a, bargmannRadialHarmonicUnitVec]
      rw [div_eq_mul_inv, mul_smul]
  · rintro ⟨a, -, hhas⟩
    exact (isClosed_generalizedBargmannSubmodule n (m : ℂ)).mem_of_tendsto hhas
      (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun idx _ ↦
        Submodule.smul_mem _ _ (bargmannRadialHarmonicLp_mem_generalizedBargmannSubmodule m
          idx.1 idx.2.1 (Nat.lt_succ_iff.mp idx.2.1.2) _))

/-- Parseval norm identity (`main.tex` eq. (2.4)) for any radial-harmonic expansion in
$A_m^2(\mathbb{C}^n)$. -/
theorem norm_sq_eq_tsum_bargmannRadialWeight_of_hasSum {n : ℕ} [NeZero n] (m : ℕ)
    {f : Lp ℂ 2 (complexGaussianMeasure n)} {a : BargmannBidegreeIndex n m → ℂ}
    (hhas : HasSum (fun idx ↦ a idx •
      bargmannRadialHarmonicLp n m idx.1 idx.2.1 (Nat.lt_succ_iff.mp idx.2.1.2)
        (biharmonicSphereBasisFun n idx.1 idx.2.1 idx.2.2)) f) :
    ‖f‖ ^ 2 = ∑' idx : BargmannBidegreeIndex n m,
      bargmannRadialWeight n m idx.1 idx.2.1 * ‖a idx‖ ^ 2 := by
  have hf : f ∈ generalizedBargmannSubmodule n (m : ℂ) :=
    (isClosed_generalizedBargmannSubmodule n (m : ℂ)).mem_of_tendsto hhas
      (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (bargmannRadialHarmonicLp_mem_generalizedBargmannSubmodule m i.1 i.2.1
          (Nat.lt_succ_iff.mp i.2.1.2) _))
  have hcoeff : ∀ idx : BargmannBidegreeIndex n m,
      a idx * (Real.sqrt (bargmannRadialWeight n m idx.1 idx.2.1) : ℂ) =
        (bargmannRadialHarmonicHilbertBasis n m).repr ⟨f, hf⟩ idx := fun idx ↦ by
    have hw := bargmannRadialWeight_pos (n := n) m idx.1 idx.2.1
    let v : Lp ℂ 2 (complexGaussianMeasure n) :=
      bargmannRadialHarmonicLp n m idx.1 idx.2.1 (Nat.lt_succ_iff.mp idx.2.1.2)
        (biharmonicSphereBasisFun n idx.1 idx.2.1 idx.2.2)
    have hmap := hhas.map (innerSL ℂ v).toLinearMap (innerSL ℂ v).continuous
    have hsingle : ∀ idx' : BargmannBidegreeIndex n m,
        ⟪v, a idx' • bargmannRadialHarmonicLp n m idx'.1 idx'.2.1
          (Nat.lt_succ_iff.mp idx'.2.1.2)
          (biharmonicSphereBasisFun n idx'.1 idx'.2.1 idx'.2.2)⟫_ℂ =
          if idx' = idx then a idx * (bargmannRadialWeight n m idx.1 idx.2.1 : ℂ)
          else 0 := fun idx' ↦ by
      rw [inner_smul_right]
      by_cases heq : idx' = idx
      · subst heq
        rw [ite_eq_left rfl, inner_bargmannRadialHarmonicLp_same,
          toLp_biharmonicSphereBasisFun_eq]
        have hon := orthonormal_iff_ite.mp
          (biharmonicSphereOrthonormalBasis n idx'.1 idx'.2.1).orthonormal idx'.2.2 idx'.2.2
        change a idx' * ((bargmannRadialWeight n m idx'.1 idx'.2.1 : ℂ) *
          ⟪biharmonicSphereOrthonormalBasis n idx'.1 idx'.2.1 idx'.2.2,
            biharmonicSphereOrthonormalBasis n idx'.1 idx'.2.1 idx'.2.2⟫_ℂ) = _
        rw [hon, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right heq]
        rcases idx with ⟨p₁, q₁, j₁⟩
        rcases idx' with ⟨p₂, q₂, j₂⟩
        by_cases hpq : (p₁, (q₁ : ℕ)) = (p₂, (q₂ : ℕ))
        · have hp : p₁ = p₂ := congrArg Prod.fst hpq
          have hq : (q₁ : ℕ) = (q₂ : ℕ) := congrArg Prod.snd hpq
          subst hp; obtain rfl : q₁ = q₂ := Fin.ext hq
          have hj : j₁ ≠ j₂ := fun h ↦ heq (by subst h; rfl)
          dsimp only [v]
          simp_rw [inner_bargmannRadialHarmonicLp_same, toLp_biharmonicSphereBasisFun_eq]
          have hon := orthonormal_iff_ite.mp
            (biharmonicSphereOrthonormalBasis n p₁ q₁).orthonormal j₁ j₂
          rw [← Submodule.coe_inner, hon, ite_eq_right hj, mul_zero, mul_zero]
        · rw [inner_bargmannRadialHarmonicLp_eq_zero_of_ne _ _ _ _ _ _ _ _ _ hpq, mul_zero]
    have hv_eq : ⟪v, f⟫_ℂ = a idx * (bargmannRadialWeight n m idx.1 idx.2.1 : ℂ) := by
      have he := hmap.tsum_eq
      simp only [Function.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at he
      rw [← he, tsum_congr hsingle, tsum_ite_eq]
    rw [HilbertBasis.repr_apply_apply]
    have hb_eq : ((bargmannRadialHarmonicHilbertBasis n m idx :
        generalizedBargmannSubmodule n (m : ℂ)) : Lp ℂ 2 (complexGaussianMeasure n)) =
        ((Real.sqrt (bargmannRadialWeight n m idx.1 idx.2.1))⁻¹ : ℂ) • v := by
      rw [bargmannRadialHarmonicHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
      rfl
    change _ = ⟪((bargmannRadialHarmonicHilbertBasis n m idx :
        generalizedBargmannSubmodule n (m : ℂ)) : Lp ℂ 2 (complexGaussianMeasure n)), f⟫_ℂ
    rw [hb_eq, inner_smul_left, map_inv₀, Complex.conj_ofReal, hv_eq, ← mul_assoc,
      mul_comm (Real.sqrt _ : ℂ)⁻¹ _, mul_assoc]
    congr 1
    have hsne : (Real.sqrt (bargmannRadialWeight n m idx.1 idx.2.1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw).ne'
    field_simp [hsne]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hw.le]
  have hhas_sq : HasSum (fun idx : BargmannBidegreeIndex n m ↦
      ‖(bargmannRadialHarmonicHilbertBasis n m).repr ⟨f, hf⟩ idx‖ ^ 2) (‖f‖ ^ 2) := by
    have h := ((bargmannRadialHarmonicHilbertBasis n m).hasSum_inner_mul_inner ⟨f, hf⟩
      ⟨f, hf⟩).map Complex.reCLM.toLinearMap Complex.reCLM.continuous
    have hnorm : Complex.reCLM (⟪(⟨f, hf⟩ : generalizedBargmannSubmodule n (m : ℂ)),
        ⟨f, hf⟩⟫_ℂ) = ‖f‖ ^ 2 := by
      rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re]
      rfl
    rw [← hnorm]
    refine h.congr_fun fun idx ↦ ?_
    rw [HilbertBasis.repr_apply_apply, Function.comp_apply, ContinuousLinearMap.coe_coe,
      Complex.reCLM_apply,
      ← inner_conj_symm ⟨f, hf⟩ ((bargmannRadialHarmonicHilbertBasis n m) idx),
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hhas_sq.tsum_eq]
  refine tsum_congr fun idx ↦ ?_
  have hw := bargmannRadialWeight_pos (n := n) m idx.1 idx.2.1
  rw [← hcoeff idx, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hw.le, mul_comm]

/-- Full `[AIZ:00]` Proposition (`main.tex` lines 142–175):
(i) for $\tau \notin \mathbb{N}$, $A_\tau^2(\mathbb{C}^n) = \{0\}$;
(ii) for $\tau = m \in \mathbb{N}$, $f \in A_m^2(\mathbb{C}^n)$ iff $f$ expands in the radial
hypergeometric–harmonic series (eqs. (2.3)–(2.4)) with finite weighted $\ell^2$-norm matching
$\|f\|^2$. -/
theorem aiz_generalizedBargmann_characterization {n : ℕ} [NeZero n] :
    (∀ τ : ℂ, (∀ m : ℕ, τ ≠ (m : ℂ)) → generalizedBargmannSubmodule n τ = ⊥) ∧
      (∀ (m : ℕ) (f : Lp ℂ 2 (complexGaussianMeasure n)),
        f ∈ generalizedBargmannSubmodule n (m : ℂ) ↔
          ∃ a : BargmannBidegreeIndex n m → ℂ,
            (Summable fun idx ↦ bargmannRadialWeight n m idx.1 idx.2.1 * ‖a idx‖ ^ 2) ∧
            HasSum (fun idx ↦ a idx •
              bargmannRadialHarmonicLp n m idx.1 idx.2.1 (Nat.lt_succ_iff.mp idx.2.1.2)
                (biharmonicSphereBasisFun n idx.1 idx.2.1 idx.2.2)) f ∧
            ‖f‖ ^ 2 = ∑' idx : BargmannBidegreeIndex n m,
              bargmannRadialWeight n m idx.1 idx.2.1 * ‖a idx‖ ^ 2) := by
  refine ⟨fun _ hτ ↦ generalizedBargmannSubmodule_eq_bot_of_not_nat n hτ, fun m f ↦ ?_⟩
  constructor
  · intro hf
    obtain ⟨a, hsumm, hhas⟩ :=
      (mem_generalizedBargmannSubmodule_iff_hasSum_biharmonic m f).mp hf
    exact ⟨a, hsumm, hhas, norm_sq_eq_tsum_bargmannRadialWeight_of_hasSum m hhas⟩
  · rintro ⟨a, hsumm, hhas, -⟩
    exact (mem_generalizedBargmannSubmodule_iff_hasSum_biharmonic m f).mpr ⟨a, hsumm, hhas⟩

end AIZCharacterization

/-! ### 3. RKHS Berezin–Toeplitz Bridge (Eqs. (1.1)–(1.2) ↔ Eq. (1.6)) -/

section RKHSBridge

/-- Equivalence of the abstract RKHS Berezin transform `rkhsBerezinSymbol (rkhsToeplitz ... φ)`
(eqs. (1.1)–(1.2)) on `generalizedBargmannSubmodule n (m : ℂ)` with `magneticBerezinTransform n m`
(eq. (1.6)) for every $\varphi \in L^\infty(\mathbb{C}^n, d\gamma_n)$. -/
theorem rkhsBerezinSymbol_rkhsToeplitz_generalizedBargmann {n : ℕ} [NeZero n] (m : ℕ)
    (φ : Lp ℂ ∞ (complexGaussianMeasure n)) (z : EuclideanSpace ℂ (Fin n)) :
    let : RKHS ℂ (generalizedBargmannSubmodule n (m : ℂ)) (EuclideanSpace ℂ (Fin n)) ℂ :=
      generalizedBargmannRKHS n m
    rkhsBerezinSymbol
        (rkhsToeplitz (generalizedBargmannSubmodule n (m : ℂ)).subtypeₗᵢ φ) z =
      magneticBerezinTransform n m (φ : EuclideanSpace ℂ (Fin n) → ℂ) z := by
  dsimp only
  let : RKHS ℂ (generalizedBargmannSubmodule n (m : ℂ)) (EuclideanSpace ℂ (Fin n)) ℂ :=
    generalizedBargmannRKHS n m
  have hker_ae : ∀ x : EuclideanSpace ℂ (Fin n),
      (((generalizedBargmannSubmodule n (m : ℂ)).subtypeₗᵢ
        (RKHS.kerFun (generalizedBargmannSubmodule n (m : ℂ)) x 1) :
        Lp ℂ 2 (complexGaussianMeasure n)) : EuclideanSpace ℂ (Fin n) → ℂ)
        =ᵐ[complexGaussianMeasure n]
        (RKHS.kerFun (generalizedBargmannSubmodule n (m : ℂ)) x 1 :
          EuclideanSpace ℂ (Fin n) → ℂ) := fun x ↦ by
    have hval : (RKHS.kerFun (generalizedBargmannSubmodule n (m : ℂ)) x 1 :
        EuclideanSpace ℂ (Fin n) → ℂ) = fun w ↦ generalizedBargmannKernel n m w x := by
      ext w
      rw [RKHS.kerFun_apply, rkhs_kernel_generalizedBargmannRKHS]
    rw [hval]
    change (((RKHS.kerFun (generalizedBargmannSubmodule n (m : ℂ)) x 1 :
        generalizedBargmannSubmodule n (m : ℂ)) : Lp ℂ 2 (complexGaussianMeasure n)) :
        EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n] _
    rw [kerFun_generalizedBargmannRKHS]
    exact coeFn_bargmannKernelFunLp m x
  rw [rkhsBerezinSymbol_rkhsToeplitz_kernel _ φ z hker_ae,
    magneticBerezinTransform_eq_kernel_integral]
  simp_rw [rkhs_kernel_generalizedBargmannRKHS]
  have hne : generalizedBargmannKernel n m z z ≠ 0 :=
    generalizedBargmannKernel_self_ne_zero m z
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  field_simp [hne]

end RKHSBridge

end Papers.arxiv_1210_7734
