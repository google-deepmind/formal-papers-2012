module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Soranzo, Emanuela Epure,
   "Practical Explicitly Invertible Approximation to 4 Decimals of Normal Cumulative
   Distribution Function Modifying Winitzki's Approximation of erf", arXiv:1211.6403,
   https://arxiv.org/abs/1211.6403. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1211_6403.Defs
public import Papers.arxiv_1211_6403.Invertibility
import Papers.arxiv_1211_6403.ErrorCertificates
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Main Theorems of Soranzo–Epure (2012)

Consolidates all main results of Soranzo–Epure (`arXiv:1211.6403`) on canonical
`Mathlib`/`TauCeti`/`PaperLib` carriers, combining the explicit biquadratic inverse theory
with kernel-verified interval error certificates:
- Exact CDF/erf definitions and symmetry identities (`normalCdf_characterization`).
- Uniform error bounds, explicit quadratic-root inversion, and asymptotes for `phi127`,
  `phi735`, and `erf147`, including the removable singularity limit at `0⁺` for `erf147`.
- Main approximation theorem `phiSimple_main_theorem` with
  full-line symmetric extension `phiSimpleSym`, `OrderIso` bijection `ℝ ≃o (0, 1)`, and
  domain-sharpness witness showing relative error exceeds `4.53e-5` on the negative tail.
- Quantitative comparisons `phiSimple_vs_phi127_comparison` and `phiSimple_vs_phi735_comparison`
  establishing the ~36% absolute-error and ~28% relative-error reductions via supremum error
  enclosures and overcoming the 4-decimal threshold `5e-5`.
- Corresponding negative comparison `erfSimple_comparison_theorem` for `erfSimple`, plus the
  trivial `Φ(x) ≈ 1` tail theorem on `[7, ∞)` (`trivial_one_tail_theorem`).

## Main declarations

- `Papers.arxiv_1211_6403.supAbsErrOn`, `Papers.arxiv_1211_6403.supRelErrOn`,
  `Papers.arxiv_1211_6403.supErfAbsErrOn`, `Papers.arxiv_1211_6403.supErfRelErrOn`:
  supremum uniform absolute and relative errors on a domain `s : Set ℝ`.
- `Papers.arxiv_1211_6403.biquadExponent_eq_iff`,
  `Papers.arxiv_1211_6403.phi127Inv_eq`, `Papers.arxiv_1211_6403.phi735Inv_eq`,
  `Papers.arxiv_1211_6403.erf147Inv_eq`, `Papers.arxiv_1211_6403.erfSimpleInv_eq`:
  biquadratic quadratic-equation equivalence and explicit inverse formulas.
- `Papers.arxiv_1211_6403.normalCdf_characterization`: defining integral and reflection laws.
- `Papers.arxiv_1211_6403.phi127_main_theorem`, `Papers.arxiv_1211_6403.phi735_main_theorem`,
  `Papers.arxiv_1211_6403.erf147_main_theorem`,
  `Papers.arxiv_1211_6403.phiSimple_main_theorem`: main approximation and invertibility theorems.
- `Papers.arxiv_1211_6403.phiSimple_vs_phi127_comparison`,
  `Papers.arxiv_1211_6403.phiSimple_vs_phi735_comparison`,
  `Papers.arxiv_1211_6403.erfSimple_comparison_theorem`,
  `Papers.arxiv_1211_6403.trivial_one_tail_theorem`: comparison, 3-decimal `erfSimple`, and
  `x ≥ 7` tail theorems.

## Source correspondence

From `WiniArxSecondSent.tex` (`arXiv:1211.6403`):
- `\label{normalCDF}`: `normalCdf_characterization`, `biquadCdfSym_sub_standardNormalCdf_abs`.
- `\label{eq:Wini1.2735457}`: `phi127Inv_eq`, `phi127_main_theorem`.
- `\label{eq:Wini735}`: `phi735Inv_eq`, `phi735_main_theorem`.
- `\label{eq:Wini147}`: `erf147Inv_eq`, `tendsto_erf147_relErr_zero`, `erf147_main_theorem`.
- `\label{eq:ourPhiSimple}` & Abstract: `phiSimple_main_theorem`,
  `not_phiSimpleSym_rel_error_neg_fifty`, `phiSimple_vs_phi127_comparison`,
  `phiSimple_vs_phi735_comparison`.
- `erfSimple` remarks & `x ≥ 7` remark: `erfSimpleInv_eq`, `erfSimple_comparison_theorem`,
  `trivial_one_tail_theorem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1211_6403

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

/-! ### Supremum Error Functionals -/

/-- Uniform absolute error `sup_{x ∈ s} |f x - Φ(x)|` of an approximation `f` to
`standardNormalCdf` on `s : Set ℝ`. -/
@[expose] noncomputable def supAbsErrOn (f : ℝ → ℝ) (s : Set ℝ) : ℝ :=
  sSup ((fun x ↦ |f x - standardNormalCdf x|) '' s)

/-- Uniform relative error `sup_{x ∈ s} |f x - Φ(x)| / |Φ(x)|` of an approximation `f` to
`standardNormalCdf` on `s : Set ℝ`. -/
@[expose] noncomputable def supRelErrOn (f : ℝ → ℝ) (s : Set ℝ) : ℝ :=
  sSup ((fun x ↦ |f x - standardNormalCdf x| / |standardNormalCdf x|) '' s)

/-- Uniform absolute error `sup_{x ∈ s} |g x - erf(x)|` of an approximation `g` to
`TauCeti.Real.erf` on `s : Set ℝ`. -/
@[expose] noncomputable def supErfAbsErrOn (g : ℝ → ℝ) (s : Set ℝ) : ℝ :=
  sSup ((fun x ↦ |g x - TauCeti.Real.erf x|) '' s)

/-- Uniform relative error `sup_{x ∈ s} |g x - erf(x)| / |erf(x)|` of an approximation `g` to
`TauCeti.Real.erf` on `s : Set ℝ`. -/
@[expose] noncomputable def supErfRelErrOn (g : ℝ → ℝ) (s : Set ℝ) : ℝ :=
  sSup ((fun x ↦ |g x - TauCeti.Real.erf x| / |TauCeti.Real.erf x|) '' s)

/-- Defining formula for `supAbsErrOn`. -/
theorem supAbsErrOn_def (f : ℝ → ℝ) (s : Set ℝ) :
    supAbsErrOn f s = sSup ((fun x ↦ |f x - standardNormalCdf x|) '' s) := rfl

/-- Defining formula for `supRelErrOn`. -/
theorem supRelErrOn_def (f : ℝ → ℝ) (s : Set ℝ) :
    supRelErrOn f s =
      sSup ((fun x ↦ |f x - standardNormalCdf x| / |standardNormalCdf x|) '' s) := rfl

/-- Defining formula for `supErfAbsErrOn`. -/
theorem supErfAbsErrOn_def (g : ℝ → ℝ) (s : Set ℝ) :
    supErfAbsErrOn g s = sSup ((fun x ↦ |g x - TauCeti.Real.erf x|) '' s) := rfl

/-- Defining formula for `supErfRelErrOn`. -/
theorem supErfRelErrOn_def (g : ℝ → ℝ) (s : Set ℝ) :
    supErfRelErrOn g s =
      sSup ((fun x ↦ |g x - TauCeti.Real.erf x| / |TauCeti.Real.erf x|) '' s) := rfl

private lemma bddAbove_of_forall_le {φ : ℝ → ℝ} {s : Set ℝ} {M : ℝ}
    (hM : ∀ x ∈ s, φ x ≤ M) : BddAbove (φ '' s) :=
  ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩

/-- Upper bound for `supAbsErrOn` from a uniform pointwise bound on nonempty `s`. -/
theorem supAbsErrOn_le {f : ℝ → ℝ} {s : Set ℝ} {M : ℝ} (hs : s.Nonempty)
    (hM : ∀ x ∈ s, |f x - standardNormalCdf x| ≤ M) : supAbsErrOn f s ≤ M :=
  csSup_le (hs.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- Pointwise lower bound for `supAbsErrOn` under a uniform upper bound on `s`. -/
theorem le_supAbsErrOn {f : ℝ → ℝ} {s : Set ℝ} {M x : ℝ} (hx : x ∈ s)
    (hM : ∀ y ∈ s, |f y - standardNormalCdf y| ≤ M) :
    |f x - standardNormalCdf x| ≤ supAbsErrOn f s :=
  le_csSup (bddAbove_of_forall_le hM) ⟨x, hx, rfl⟩

/-- Upper bound for `supRelErrOn` from a uniform pointwise bound on nonempty `s`. -/
theorem supRelErrOn_le {f : ℝ → ℝ} {s : Set ℝ} {M : ℝ} (hs : s.Nonempty)
    (hM : ∀ x ∈ s, |f x - standardNormalCdf x| / |standardNormalCdf x| ≤ M) :
    supRelErrOn f s ≤ M :=
  csSup_le (hs.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- Pointwise lower bound for `supRelErrOn` under a uniform upper bound on `s`. -/
theorem le_supRelErrOn {f : ℝ → ℝ} {s : Set ℝ} {M x : ℝ} (hx : x ∈ s)
    (hM : ∀ y ∈ s, |f y - standardNormalCdf y| / |standardNormalCdf y| ≤ M) :
    |f x - standardNormalCdf x| / |standardNormalCdf x| ≤ supRelErrOn f s :=
  le_csSup (bddAbove_of_forall_le hM) ⟨x, hx, rfl⟩

/-- Upper bound for `supErfAbsErrOn` from a uniform pointwise bound on nonempty `s`. -/
theorem supErfAbsErrOn_le {g : ℝ → ℝ} {s : Set ℝ} {M : ℝ} (hs : s.Nonempty)
    (hM : ∀ x ∈ s, |g x - TauCeti.Real.erf x| ≤ M) : supErfAbsErrOn g s ≤ M :=
  csSup_le (hs.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- Pointwise lower bound for `supErfAbsErrOn` under a uniform upper bound on `s`. -/
theorem le_supErfAbsErrOn {g : ℝ → ℝ} {s : Set ℝ} {M x : ℝ} (hx : x ∈ s)
    (hM : ∀ y ∈ s, |g y - TauCeti.Real.erf y| ≤ M) :
    |g x - TauCeti.Real.erf x| ≤ supErfAbsErrOn g s :=
  le_csSup (bddAbove_of_forall_le hM) ⟨x, hx, rfl⟩

/-- Upper bound for `supErfRelErrOn` from a uniform pointwise bound on nonempty `s`. -/
theorem supErfRelErrOn_le {g : ℝ → ℝ} {s : Set ℝ} {M : ℝ} (hs : s.Nonempty)
    (hM : ∀ x ∈ s, |g x - TauCeti.Real.erf x| / |TauCeti.Real.erf x| ≤ M) :
    supErfRelErrOn g s ≤ M :=
  csSup_le (hs.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- Pointwise lower bound for `supErfRelErrOn` under a uniform upper bound on `s`. -/
theorem le_supErfRelErrOn {g : ℝ → ℝ} {s : Set ℝ} {M x : ℝ} (hx : x ∈ s)
    (hM : ∀ y ∈ s, |g y - TauCeti.Real.erf y| / |TauCeti.Real.erf y| ≤ M) :
    |g x - TauCeti.Real.erf x| / |TauCeti.Real.erf x| ≤ supErfRelErrOn g s :=
  le_csSup (bddAbove_of_forall_le hM) ⟨x, hx, rfl⟩

/-! ### Explicit Biquadratic Inverse Identities and Coupling Formulas -/

/-- Quadratic-equation characterization of the biquadratic exponent `biquadExponent c x = v`:
after substituting $s = x^2$, solving for $x$ requires only a quadratic equation (not cubic or
quartic). -/
theorem biquadExponent_eq_iff (c : BiquadCoeffs) [IsAdmissibleBiquad c] {x v : ℝ} :
    biquadExponent c x = v ↔
      (c.a2 - c.b2 * v) * (x ^ 2) ^ 2 - (c.b1 * v - c.a1) * x ^ 2 - c.b0 * v = 0 := by
  have hden := biquadDen_pos c (sq_nonneg x)
  rw [biquadExponent_def, div_eq_iff hden.ne', biquadNum_def, biquadDen_def]
  constructor <;> intro h <;> linarith

/-- Explicit closed-form inverse formula for `phi127Inv p` solving a quadratic equation in
$s = x^2$ with `b₂ = 0.0002580`. -/
theorem phi127Inv_eq (p : ℝ) :
    phi127Inv p =
      let v := -Real.log (1 - (2 * p - 1) ^ 2)
      let A := 0.0743968 - 0.0002580 * v
      let B := 0.1480931 * v - 1.2735457
      let C := 2 * v
      Real.sqrt ((B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)) := by
  simp only [phi127Inv_def, biquadCdfApproxInv_def, biquadErfApproxInv_def, biquadExponentInv_def,
    coeffsPhi127_def]

/-- Explicit closed-form inverse formula for `phi735Inv p` solving a quadratic equation in
$s = x^2$ with `b₂ = 0`. -/
theorem phi735Inv_eq (p : ℝ) :
    phi735Inv p =
      let v := -Real.log (1 - (2 * p - 1) ^ 2)
      let B := 0.147 * v - 4 / Real.pi
      Real.sqrt ((B + Real.sqrt (B ^ 2 + 4 * 0.0735 * (2 * v))) / (2 * 0.0735)) := by
  simp only [phi735Inv_def, biquadCdfApproxInv_def, biquadErfApproxInv_def, biquadExponentInv_def,
    coeffsPhi735_def, zero_mul, sub_zero]

/-- Explicit closed-form inverse formula for `erf147Inv y` solving a quadratic equation in
$s = x^2$ with `b₂ = 0`. -/
theorem erf147Inv_eq (y : ℝ) :
    erf147Inv y =
      let v := -Real.log (1 - y ^ 2)
      let B := 0.147 * v - 4 / Real.pi
      Real.sqrt ((B + Real.sqrt (B ^ 2 + 4 * 0.147 * v)) / (2 * 0.147)) := by
  simp only [erf147Inv_def, biquadErfApproxInv_def, biquadExponentInv_def, coeffsErf147_def,
    zero_mul, sub_zero, one_mul]

/-- Explicit closed-form inverse formula for `erfSimpleInv y` solving a quadratic equation in
$s = x^2$ with `b₂ = 0`. -/
theorem erfSimpleInv_eq (y : ℝ) :
    erfSimpleInv y =
      let v := -Real.log (1 - y ^ 2)
      let B := 2 * v - 17
      Real.sqrt ((B + Real.sqrt (B ^ 2 + 8 * (13.347 * v))) / 4) := by
  simp only [erfSimpleInv_def, biquadErfApproxInv_def, biquadExponentInv_def, coeffsErfSimple_def,
    zero_mul, sub_zero]
  norm_num

/-- Link between `erf147 x` and `biquadErfApprox coeffsPhi735 (x * √2)`. -/
theorem erf147_eq_biquadErfApprox_phi735 (x : ℝ) :
    erf147 x = biquadErfApprox coeffsPhi735 (x * Real.sqrt 2) := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have h := phi735_eq_erf147 (x * Real.sqrt 2)
  rw [mul_div_cancel_right₀ x hs2, phi735_def, biquadCdfApprox_eq_erf] at h
  linarith

/-- Link between `erfSimple x` and `biquadErfApprox coeffsPhiSimple (x * √2)`. -/
theorem erfSimple_eq_biquadErfApprox_phiSimple (x : ℝ) :
    erfSimple x = biquadErfApprox coeffsPhiSimple (x * Real.sqrt 2) := by
  have h := erfSimple_eq_phiSimple x
  rw [phiSimple_def, biquadCdfApprox_eq_erf] at h
  linarith

/-- Exact scaling relation `|erf147 x - erf x| = 2 |phi735 (x√2) - Φ(x√2)|`. -/
theorem erf147_abs_sub_eq (x : ℝ) :
    |erf147 x - TauCeti.Real.erf x| =
      2 * |phi735 (x * Real.sqrt 2) - standardNormalCdf (x * Real.sqrt 2)| := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hp := phi735_eq_erf147 (x * Real.sqrt 2)
  rw [mul_div_cancel_right₀ x hs2] at hp
  rw [erf_eq_standardNormalCdf,
    show erf147 x = 2 * phi735 (x * Real.sqrt 2) - 1 by linarith,
    show 2 * phi735 (x * Real.sqrt 2) - 1 - (2 * standardNormalCdf (x * Real.sqrt 2) - 1) =
      2 * (phi735 (x * Real.sqrt 2) - standardNormalCdf (x * Real.sqrt 2)) by ring,
    abs_mul, abs_of_pos two_pos]

/-- Exact scaling relation `|erfSimple x - erf x| = 2 |phiSimple (x√2) - Φ(x√2)|`. -/
theorem erfSimple_abs_sub_eq (x : ℝ) :
    |erfSimple x - TauCeti.Real.erf x| =
      2 * |phiSimple (x * Real.sqrt 2) - standardNormalCdf (x * Real.sqrt 2)| := by
  rw [erfSimple_eq_phiSimple, erf_eq_standardNormalCdf,
    show 2 * phiSimple (x * Real.sqrt 2) - 1 - (2 * standardNormalCdf (x * Real.sqrt 2) - 1) =
      2 * (phiSimple (x * Real.sqrt 2) - standardNormalCdf (x * Real.sqrt 2)) by ring,
    abs_mul, abs_of_pos two_pos]

/-- Symmetry reduction identity on `ℝ`: the absolute error of `biquadCdfSym c x` equals the
absolute error of `biquadCdfApprox c |x|`. -/
theorem biquadCdfSym_sub_standardNormalCdf_abs (c : BiquadCoeffs) (x : ℝ) :
    |biquadCdfSym c x - standardNormalCdf x| =
      |biquadCdfApprox c (|x|) - standardNormalCdf (|x|)| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [biquadCdfSym_of_nonneg c hx, abs_of_nonneg hx]
  · rw [biquadCdfSym_of_neg c hx, abs_of_neg hx,
      show standardNormalCdf x = 1 - standardNormalCdf (-x) by
        rw [← standardNormalCdf_neg, neg_neg],
      show 1 - biquadCdfApprox c (-x) - (1 - standardNormalCdf (-x)) =
        -(biquadCdfApprox c (-x) - standardNormalCdf (-x)) by ring,
      abs_neg]

/-! ### Normal CDF Characterization and Removable-Singularity Limit for `erf147` -/

/-- Exact defining properties of `Φ` and `erf`: integral representation,
`erf(x) = 2Φ(x√2) - 1`, `Φ(x) = 1/2 + 1/2 erf(x/√2)`, and reflection `Φ(-x) = 1 - Φ(x)`. -/
theorem normalCdf_characterization :
    (∀ x : ℝ, standardNormalCdf x =
      ∫ t in Set.Iic x, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) ∧
    (∀ x : ℝ, TauCeti.Real.erf x = 2 * standardNormalCdf (x * Real.sqrt 2) - 1) ∧
    (∀ x : ℝ, standardNormalCdf x = 1 / 2 + 1 / 2 * TauCeti.Real.erf (x / Real.sqrt 2)) ∧
    (∀ x : ℝ, standardNormalCdf (-x) = 1 - standardNormalCdf x) :=
  ⟨standardNormalCdf_eq_integral_explicit, erf_eq_standardNormalCdf, standardNormalCdf_eq_erf,
   standardNormalCdf_neg⟩

private lemma tendsto_one_sub_exp_neg_div_nhdsNE_zero :
    Tendsto (fun w : ℝ ↦ (1 - Real.exp (-w)) / w) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun w : ℝ ↦ 1 - Real.exp (-w)) 1 0 := by
    have he : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
    simpa using he.const_sub 1
  have hslope := hd.tendsto_slope_zero
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp [smul_eq_mul, inv_mul_eq_div]

/-- Removable singularity at `0⁺`: the relative error of `erf147` tends to `0` as `x → 0⁺`,
showing why the uniform bound `1.28e-4` extends continuously to `x = 0`. -/
theorem tendsto_erf147_relErr_zero :
    Tendsto
      (fun x : ℝ ↦ |erf147 x - TauCeti.Real.erf x| / |TauCeti.Real.erf x|)
      (𝓝[>] 0) (𝓝 0) := by
  have hsqrt4pi : Real.sqrt (4 / Real.pi) = 2 / Real.sqrt Real.pi := by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h2pi_pos : 0 < 2 / Real.sqrt Real.pi := by positivity
  have herf_slope : Tendsto (fun x : ℝ ↦ TauCeti.Real.erf x / x) (𝓝[>] 0)
      (𝓝 (2 / Real.sqrt Real.pi)) := by
    have hd : HasDerivAt TauCeti.Real.erf (2 / Real.sqrt Real.pi) 0 := by
      simpa using TauCeti.Real.hasDerivAt_erf 0
    have hle : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono (0 : ℝ) fun _ (hx : 0 < _) ↦ hx.ne'
    have hslope := hd.tendsto_slope_zero.mono_left hle
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [smul_eq_mul, inv_mul_eq_div]
  have hR_lim : Tendsto (fun x : ℝ ↦ biquadRatio coeffsErf147 (x ^ 2)) (𝓝[>] 0)
      (𝓝 (4 / Real.pi)) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ biquadRatio coeffsErf147 (x ^ 2)) 0 := by
      simp only [biquadRatio_def, biquadDen_def, coeffsErf147_def]
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have hval : biquadRatio coeffsErf147 ((0 : ℝ) ^ 2) = 4 / Real.pi := by
      simp [biquadRatio_def, biquadDen_def, coeffsErf147_def]
    exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hw_lim : Tendsto (fun x : ℝ ↦ biquadExponent coeffsErf147 x) (𝓝[>] 0) (𝓝 0) := by
    have ht := ((continuous_biquadExponent coeffsErf147).continuousAt (x := 0)).tendsto
    rw [biquadExponent_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hw_ne : ∀ᶠ x in 𝓝[>] (0 : ℝ), biquadExponent coeffsErf147 x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (biquadExponent_pos coeffsErf147 hx.ne').ne'
  have hE_lim :
      Tendsto (fun x : ℝ ↦
        (1 - Real.exp (-biquadExponent coeffsErf147 x)) / biquadExponent coeffsErf147 x)
        (𝓝[>] 0) (𝓝 1) :=
    tendsto_one_sub_exp_neg_div_nhdsNE_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_lim hw_ne)
  have hprod_lim :
      Tendsto (fun x : ℝ ↦
        biquadRatio coeffsErf147 (x ^ 2) *
          ((1 - Real.exp (-biquadExponent coeffsErf147 x)) / biquadExponent coeffsErf147 x))
        (𝓝[>] 0) (𝓝 (4 / Real.pi * 1)) :=
    hR_lim.mul hE_lim
  rw [mul_one] at hprod_lim
  have herf147_slope :
      Tendsto (fun x : ℝ ↦ erf147 x / x) (𝓝[>] 0) (𝓝 (2 / Real.sqrt Real.pi)) := by
    have hsqrt_lim :
        Tendsto (fun x : ℝ ↦ Real.sqrt (biquadRatio coeffsErf147 (x ^ 2) *
          ((1 - Real.exp (-biquadExponent coeffsErf147 x)) / biquadExponent coeffsErf147 x)))
          (𝓝[>] 0) (𝓝 (2 / Real.sqrt Real.pi)) :=
      hsqrt4pi ▸ (Real.continuous_sqrt.tendsto (4 / Real.pi)).comp hprod_lim
    refine hsqrt_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hwpos : 0 < biquadExponent coeffsErf147 x := biquadExponent_pos coeffsErf147 hx.ne'
    have hsqarg : biquadSqrtArg coeffsErf147 x =
        x ^ 2 * (biquadRatio coeffsErf147 (x ^ 2) *
          ((1 - Real.exp (-biquadExponent coeffsErf147 x)) / biquadExponent coeffsErf147 x)) := by
      rw [biquadSqrtArg_def, ← mul_assoc, ← biquadExponent_eq_sq_mul_ratio,
        mul_div_cancel₀ _ hwpos.ne']
    rw [erf147_def, biquadErfApprox_eq_sqrt, hsqarg, Real.sqrt_mul (sq_nonneg x),
      Real.sqrt_sq hx.le, mul_div_cancel_left₀ _ hx.ne']
  have hratio_lim :
      Tendsto (fun x : ℝ ↦ (erf147 x / x - TauCeti.Real.erf x / x) / (TauCeti.Real.erf x / x))
        (𝓝[>] 0) (𝓝 ((2 / Real.sqrt Real.pi - 2 / Real.sqrt Real.pi) /
          (2 / Real.sqrt Real.pi))) :=
    (herf147_slope.sub herf_slope).div herf_slope h2pi_pos.ne'
  rw [sub_self, zero_div] at hratio_lim
  have habs_lim :
      Tendsto (fun x : ℝ ↦ |erf147 x / x - TauCeti.Real.erf x / x| /
          |TauCeti.Real.erf x / x|)
        (𝓝[>] 0) (𝓝 0) := by
    simpa [abs_div, abs_zero] using hratio_lim.abs
  refine habs_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [← sub_div, abs_div, abs_div, abs_of_pos hx, div_div_div_cancel_right₀ hx.ne']

/-! ### Main Theorems for Each Approximation Family -/

/-- **Soranzo–Epure (2012) `phi127` theorem**:
formula equivalence, uniform absolute error `< 1.14e-5` and relative error `< 1.78e-5` on `[0, ∞)`,
explicit biquadratic inverse round-trip on `[1/2, biquadCdfUpper coeffsPhi127) ↔ [0, ∞)`, and
strict sub-unit range upper endpoint `biquadCdfUpper coeffsPhi127 < 1`. -/
theorem phi127_main_theorem :
    (∀ x : ℝ, phi127 x = 1 / 2 + 1 / 2 * Real.sqrt
      (1 - Real.exp ((-1.2735457 * x ^ 2 - 0.0743968 * x ^ 4) /
        (2 + 0.1480931 * x ^ 2 + 0.0002580 * x ^ 4)))) ∧
    (∀ {x : ℝ}, 0 ≤ x →
      |phi127 x - standardNormalCdf x| < 1.14e-5 ∧
      |phi127 x - standardNormalCdf x| / |standardNormalCdf x| < 1.78e-5) ∧
    ((∀ p ∈ Set.Ico (1 / 2 : ℝ) (biquadCdfUpper coeffsPhi127), phi127 (phi127Inv p) = p) ∧
      (∀ x ≥ (0 : ℝ), phi127Inv (phi127 x) = x)) ∧
    biquadCdfUpper coeffsPhi127 < 1 := by
  refine ⟨phi127_eq, fun {x} hx ↦ ?_, phi127_inv_roundtrip, ?_⟩
  · have h := phi127_cert_bounds hx
    rw [abs_of_pos (standardNormalCdf_pos x)]
    exact h
  · rw [biquadCdfUpper_def, biquadErfUpper_def, coeffsPhi127_def]
    have hne : (0.0002580 : ℝ) ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hexp_pos : 0 < Real.exp (-(0.0743968 / 0.0002580)) := Real.exp_pos _
    have hsqrt_lt : Real.sqrt (1 - Real.exp (-(0.0743968 / 0.0002580))) < 1 :=
      (Real.sqrt_lt' one_pos).mpr (by linarith)
    linarith

/-- **Winitzki-derived `phi735` theorem**:
formula equivalence, derivation from `erf147`, uniform absolute error `< 6.21e-5` and relative
error `< 6.30e-5` on `[0, ∞)`, and explicit biquadratic inverse round-trip on `[1/2, 1) ↔ [0, ∞)`.
-/
theorem phi735_main_theorem :
    (∀ x : ℝ, phi735 x = 1 / 2 + 1 / 2 * Real.sqrt
      (1 - Real.exp (-(x ^ 2 * (4 / Real.pi + 0.0735 * x ^ 2)) /
        (2 * (1 + 0.0735 * x ^ 2))))) ∧
    (∀ x : ℝ, phi735 x = 1 / 2 + 1 / 2 * erf147 (x / Real.sqrt 2)) ∧
    (∀ {x : ℝ}, 0 ≤ x →
      |phi735 x - standardNormalCdf x| < 6.21e-5 ∧
      |phi735 x - standardNormalCdf x| / |standardNormalCdf x| < 6.30e-5) ∧
    ((∀ p ∈ Set.Ico (1 / 2 : ℝ) 1, phi735 (phi735Inv p) = p) ∧
      (∀ x ≥ (0 : ℝ), phi735Inv (phi735 x) = x)) := by
  refine ⟨phi735_eq, phi735_eq_erf147, fun {x} hx ↦ ?_, phi735_inv_roundtrip⟩
  · have h := phi735_cert_bounds hx
    rw [abs_of_pos (standardNormalCdf_pos x)]
    exact ⟨h.1, h.2.1⟩

/-- **Winitzki `erf147` theorem**:
formula equivalence, uniform absolute error `< 1.25e-4` on `[0, ∞)`, uniform relative error
`< 1.28e-4` on `(0, ∞)` (with limit `0` as `x → 0⁺`), and explicit inverse round-trip on
`[0, 1) ↔ [0, ∞)`. -/
theorem erf147_main_theorem :
    (∀ x : ℝ, erf147 x = Real.sqrt
      (1 - Real.exp (-x ^ 2 * ((4 / Real.pi + 0.147 * x ^ 2) / (1 + 0.147 * x ^ 2))))) ∧
    (∀ {x : ℝ}, 0 ≤ x → |erf147 x - TauCeti.Real.erf x| < 1.25e-4) ∧
    (∀ {x : ℝ}, 0 < x →
      |erf147 x - TauCeti.Real.erf x| / |TauCeti.Real.erf x| < 1.28e-4) ∧
    Tendsto
      (fun x : ℝ ↦ |erf147 x - TauCeti.Real.erf x| / |TauCeti.Real.erf x|)
      (𝓝[>] 0) (𝓝 0) ∧
    ((∀ y ∈ Set.Ico (0 : ℝ) 1, erf147 (erf147Inv y) = y) ∧
      (∀ x ≥ (0 : ℝ), erf147Inv (erf147 x) = x)) := by
  refine ⟨erf147_eq, fun {x} hx ↦ ?_, fun {x} hx ↦ ?_, tendsto_erf147_relErr_zero,
    erf147_inv_roundtrip⟩
  · have h := (phi735_cert_bounds (mul_nonneg hx (Real.sqrt_nonneg 2))).1
    rw [erf147_abs_sub_eq]
    linarith
  · have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have h := (phi735_cert_bounds (mul_nonneg hx.le hs2_pos.le)).2.2 (mul_pos hx hs2_pos)
    rw [mul_div_cancel_right₀ x hs2_pos.ne', ← erf147_eq_biquadErfApprox_phi735] at h
    rwa [abs_of_pos (TauCeti.Real.erf_pos hx)]

/-- **Main paper approximation theorem (`\label{eq:ourPhiSimple}` & Abstract)**:
explicit formula, uniform absolute error `< 4.00e-5` on `[0, ∞)` (and symmetrically on `ℝ` via
`phiSimpleSym`), uniform relative error `< 4.53e-5` on `[0, ∞)`, 4-decimal precision (`< 5e-5`),
explicit quadratic-root inverse formula `phiSimpleInv`, and exact `OrderIso` round-trips on
`[1/2, 1) ↔ [0, ∞)` and `(0, 1) ↔ ℝ`. -/
theorem phiSimple_main_theorem :
    (∀ x : ℝ, phiSimple x = 1 / 2 + 1 / 2 * Real.sqrt
      (1 - Real.exp (-x ^ 2 * ((17 + x ^ 2) / (26.694 + 2 * x ^ 2))))) ∧
    (∀ {x : ℝ}, 0 ≤ x →
      |phiSimple x - standardNormalCdf x| < 4.00e-5 ∧
      |phiSimple x - standardNormalCdf x| / |standardNormalCdf x| < 4.53e-5) ∧
    (∀ x : ℝ, |phiSimpleSym x - standardNormalCdf x| < 4.00e-5) ∧
    ((∀ p ∈ Set.Ico (1 / 2 : ℝ) 1, phiSimple (phiSimpleInv p) = p) ∧
      (∀ x ≥ (0 : ℝ), phiSimpleInv (phiSimple x) = x)) ∧
    ((∀ p ∈ Set.Ioo (0 : ℝ) 1, phiSimpleSym (phiSimpleSymInv p) = p) ∧
      (∀ x : ℝ, phiSimpleSymInv (phiSimpleSym x) = x)) := by
  refine ⟨phiSimple_eq, fun {x} hx ↦ ?_, fun x ↦ ?_, phiSimple_inv_roundtrip,
    phiSimpleSym_inv_roundtrip⟩
  · have h := phiSimple_cert_bounds hx
    rw [abs_of_pos (standardNormalCdf_pos x)]
    exact ⟨h.1, h.2.1⟩
  · rw [phiSimpleSym_def, biquadCdfSym_sub_standardNormalCdf_abs]
    exact (phiSimple_cert_bounds (abs_nonneg x)).1

/-- Negative-tail sharpness witness for relative error: the `< 4.53e-5` relative-error bound of
`phiSimpleSym` does not extend to all negative `x`, failing at `x = -50`. -/
theorem not_phiSimpleSym_rel_error_neg_fifty :
    4.53e-5 < |phiSimpleSym (-50) - standardNormalCdf (-50)| / |standardNormalCdf (-50)| := by
  have hQ_pos : 0 < gaussianQ 50 := gaussianQ_pos 50
  have hPhi_eq : standardNormalCdf (-50) = gaussianQ 50 := by
    rw [standardNormalCdf_neg, ProbabilityTheory.gaussianQ_eq_one_sub_cdf, standardNormalCdf_def]
  have hsym_eq : phiSimpleSym (-50) = 1 - phiSimple 50 := by
    rw [phiSimpleSym_def, biquadCdfSym_of_neg coeffsPhiSimple (by norm_num), neg_neg,
      phiSimple_def]
  have hu_lt : biquadExponent coeffsPhiSimple 50 < 1250 + 1.83 := by
    rw [biquadExponent_def, biquadNum_def, biquadDen_def, coeffsPhiSimple_def]
    norm_num
  have hexp_quarter : 0.08 ≤ Real.exp (-1.83) := by
    have h1 : (0.5425 : ℝ) ≤ Real.exp (-0.4575) := by
      linarith [Real.add_one_le_exp (-0.4575)]
    have hpow : (0.5425 : ℝ) ^ 4 ≤ (Real.exp (-0.4575)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h1 4
    have hexp_pow : (Real.exp (-0.4575)) ^ 4 = Real.exp (-1.83) := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith [show (0.08 : ℝ) ≤ 0.5425 ^ 4 by norm_num]
  have hexp_lb : 0.08 * Real.exp (-1250) ≤ Real.exp (-biquadExponent coeffsPhiSimple 50) := by
    have hle : Real.exp (-(1250 + 1.83)) ≤ Real.exp (-biquadExponent coeffsPhiSimple 50) :=
      Real.exp_le_exp.mpr (neg_le_neg hu_lt.le)
    have hsplit : Real.exp (-(1250 + 1.83)) = Real.exp (-1.83) * Real.exp (-1250) := by
      rw [neg_add, add_comm (-1250 : ℝ) (-1.83), Real.exp_add]
    calc
      0.08 * Real.exp (-1250) ≤ Real.exp (-1.83) * Real.exp (-1250) :=
        mul_le_mul_of_nonneg_right hexp_quarter (Real.exp_pos _).le
      _ = Real.exp (-(1250 + 1.83)) := hsplit.symm
      _ ≤ Real.exp (-biquadExponent coeffsPhiSimple 50) := hle
  have h1mphi_ge : 0.02 * Real.exp (-1250) ≤ 1 - phiSimple 50 := by
    set w := biquadSqrtArg coeffsPhiSimple 50
    have hw_nn : 0 ≤ w := biquadSqrtArg_nonneg coeffsPhiSimple 50
    have hw_lt : w < 1 := biquadSqrtArg_lt_one coeffsPhiSimple 50
    have hsqrt_lt : Real.sqrt w ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩)
    have hsum_le : 1 + Real.sqrt w ≤ 2 := by linarith
    have hmul :
        (1 - Real.sqrt w) * (1 + Real.sqrt w) = Real.exp (-biquadExponent coeffsPhiSimple 50) := by
      have hsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw_nn
      have hw_def : w = 1 - Real.exp (-biquadExponent coeffsPhiSimple 50) :=
        biquadSqrtArg_def coeffsPhiSimple 50
      linarith [show (1 - Real.sqrt w) * (1 + Real.sqrt w) = 1 - Real.sqrt w ^ 2 by ring]
    have hsum_pos : 0 < 1 + Real.sqrt w := by positivity
    have h1m_ge : Real.exp (-biquadExponent coeffsPhiSimple 50) / 2 ≤ 1 - Real.sqrt w := by
      rw [← hmul]
      have hdiv : (1 - Real.sqrt w) * (1 + Real.sqrt w) / 2 ≤
          (1 - Real.sqrt w) * (1 + Real.sqrt w) / (1 + Real.sqrt w) := by
        have h1m_nn : 0 ≤ 1 - Real.sqrt w := by linarith
        exact div_le_div_of_nonneg_left (mul_nonneg h1m_nn hsum_pos.le) hsum_pos hsum_le
      rwa [mul_div_cancel_right₀ _ hsum_pos.ne'] at hdiv
    have hphi_eq : 1 - phiSimple 50 = (1 - Real.sqrt w) / 2 := by
      rw [phiSimple_def, biquadCdfApprox_eq_erf, biquadErfApprox_eq_sqrt]
      dsimp only [w]
      ring
    rw [hphi_eq]
    linarith
  have hQ_ub : gaussianQ 50 < 0.01 * Real.exp (-1250) := by
    have hg := mul_gaussianQ_lt_gaussianPDFReal 50
    have hpdf : gaussianPDFReal 0 1 50 = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1250) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      norm_num
    have hsqrt_gt : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
      rw [Real.lt_sqrt zero_le_two]
      linarith [Real.pi_gt_three]
    have hinv_lt : (Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 :=
      inv_lt_of_inv_lt₀ (one_div_pos.mpr two_pos) (by simpa using hsqrt_gt)
    have hpdf_lt : gaussianPDFReal 0 1 50 < 1 / 2 * Real.exp (-1250) := by
      rw [hpdf]
      exact mul_lt_mul_of_pos_right hinv_lt (Real.exp_pos _)
    linarith
  have hgt : 2 * gaussianQ 50 < 1 - phiSimple 50 := by linarith
  have habs_num : gaussianQ 50 < |phiSimpleSym (-50) - gaussianQ 50| := by
    rw [hsym_eq]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  rw [hPhi_eq, abs_of_pos hQ_pos]
  have h1 : (1 : ℝ) < |phiSimpleSym (-50) - gaussianQ 50| / gaussianQ 50 :=
    (one_lt_div hQ_pos).mpr habs_num
  linarith

/-! ### Comparison Theorems Between `phiSimple`, `phi127`, `phi735`, `erfSimple`, and `erf147` -/

/-- Comparison between `phiSimple` and `phi127`:
`phiSimple` is algebraically simpler (`b₂ = 0`, exact `[1/2, 1)`/`(0, 1)` image vs `b₂ > 0`
strictly below `1`), and though less precise than `phi127` (`supAbsErrOn phi127 <
supAbsErrOn phiSimple` and `supRelErrOn phi127 < supRelErrOn phiSimple`), still achieves 4-decimal
precision (`< 5e-5`). -/
theorem phiSimple_vs_phi127_comparison :
    (coeffsPhiSimple.b2 = 0 ∧ 0 < coeffsPhi127.b2) ∧
    (biquadCdfUpper coeffsPhiSimple = 1 ∧ biquadCdfUpper coeffsPhi127 < 1) ∧
    (supAbsErrOn phi127 (Set.Ici 0) ≤ 1.14e-5 ∧
      1.14e-5 < supAbsErrOn phiSimple (Set.Ici 0) ∧
      supAbsErrOn phiSimple (Set.Ici 0) ≤ 4.00e-5) ∧
    (supRelErrOn phi127 (Set.Ici 0) ≤ 1.78e-5 ∧
      1.78e-5 < supRelErrOn phiSimple (Set.Ici 0) ∧
      supRelErrOn phiSimple (Set.Ici 0) ≤ 4.53e-5) ∧
    (supAbsErrOn phiSimple (Set.Ici 0) < 5e-5 ∧ supRelErrOn phiSimple (Set.Ici 0) < 5e-5) := by
  have hne : (Set.Ici (0 : ℝ)).Nonempty := ⟨0, le_rfl⟩
  have h127_abs_ub : supAbsErrOn phi127 (Set.Ici 0) ≤ 1.14e-5 :=
    supAbsErrOn_le hne fun x hx ↦ (phi127_cert_bounds hx).1.le
  have h127_rel_ub : supRelErrOn phi127 (Set.Ici 0) ≤ 1.78e-5 :=
    supRelErrOn_le hne fun x hx ↦ by
      rw [abs_of_pos (standardNormalCdf_pos x)]
      exact (phi127_cert_bounds hx).2.le
  have hs_abs_ub : supAbsErrOn phiSimple (Set.Ici 0) ≤ 4.00e-5 :=
    supAbsErrOn_le hne fun x hx ↦ (phiSimple_cert_bounds hx).1.le
  have hs_rel_ub : supRelErrOn phiSimple (Set.Ici 0) ≤ 4.53e-5 :=
    supRelErrOn_le hne fun x hx ↦ by
      rw [abs_of_pos (standardNormalCdf_pos x)]
      exact (phiSimple_cert_bounds hx).2.1.le
  have hs_abs_lb : (3.996e-5 : ℝ) < supAbsErrOn phiSimple (Set.Ici 0) :=
    phiSimple_point_abs_23098.trans_le
      (le_supAbsErrOn (x := 2.3098) (by norm_num) fun y hy ↦ (phiSimple_cert_bounds hy).1.le)
  have hs_rel_lb : (4.520e-5 : ℝ) < supRelErrOn phiSimple (Set.Ici 0) := by
    have hpt : 4.520e-5 <
        |phiSimple 1.1566 - standardNormalCdf 1.1566| / |standardNormalCdf 1.1566| := by
      rw [abs_of_pos (standardNormalCdf_pos 1.1566)]
      exact phiSimple_point_rel_11566
    exact hpt.trans_le (le_supRelErrOn (s := Set.Ici 0)
      (Set.mem_Ici.mpr (by norm_num)) fun y hy ↦ by
        rw [abs_of_pos (standardNormalCdf_pos y)]
        exact (phiSimple_cert_bounds hy).2.1.le)
  refine ⟨⟨rfl, by norm_num [coeffsPhi127_def]⟩,
    ⟨biquadCdfUpper_coeffsPhiSimple, phi127_main_theorem.2.2.2⟩,
    ⟨h127_abs_ub, by linarith, hs_abs_ub⟩,
    ⟨h127_rel_ub, by linarith, hs_rel_ub⟩,
    ⟨by linarith, by linarith⟩⟩

/-- Comparison between `phiSimple` and `phi735`:
both share `b₂ = 0`, while `phiSimple` reduces the supremum absolute error by ~36%
(specifically in `(0.355, 0.365)`) and the supremum relative error by ~28% (specifically in
`(0.279, 0.283)`), crossing below the 4-decimal threshold `5e-5` exceeded by `phi735`. -/
theorem phiSimple_vs_phi735_comparison :
    (coeffsPhiSimple.b2 = 0 ∧ coeffsPhi735.b2 = 0) ∧
    (0.355 < 1 - supAbsErrOn phiSimple (Set.Ici 0) / supAbsErrOn phi735 (Set.Ici 0) ∧
      1 - supAbsErrOn phiSimple (Set.Ici 0) / supAbsErrOn phi735 (Set.Ici 0) < 0.365) ∧
    (0.279 < 1 - supRelErrOn phiSimple (Set.Ici 0) / supRelErrOn phi735 (Set.Ici 0) ∧
      1 - supRelErrOn phiSimple (Set.Ici 0) / supRelErrOn phi735 (Set.Ici 0) < 0.283) ∧
    (supAbsErrOn phiSimple (Set.Ici 0) < 5e-5 ∧ 5e-5 < supAbsErrOn phi735 (Set.Ici 0)) ∧
    (supRelErrOn phiSimple (Set.Ici 0) < 5e-5 ∧ 5e-5 < supRelErrOn phi735 (Set.Ici 0)) := by
  have hne : (Set.Ici (0 : ℝ)).Nonempty := ⟨0, le_rfl⟩
  have hs_abs_ub : supAbsErrOn phiSimple (Set.Ici 0) ≤ 4.00e-5 :=
    supAbsErrOn_le hne fun x hx ↦ (phiSimple_cert_bounds hx).1.le
  have hs_abs_lb : (3.996e-5 : ℝ) < supAbsErrOn phiSimple (Set.Ici 0) :=
    phiSimple_point_abs_23098.trans_le
      (le_supAbsErrOn (x := 2.3098) (by norm_num) fun y hy ↦ (phiSimple_cert_bounds hy).1.le)
  have h7_abs_ub : supAbsErrOn phi735 (Set.Ici 0) ≤ 6.21e-5 :=
    supAbsErrOn_le hne fun x hx ↦ (phi735_cert_bounds hx).1.le
  have h7_abs_lb : (6.202e-5 : ℝ) < supAbsErrOn phi735 (Set.Ici 0) :=
    phi735_point_abs_22050.trans_le
      (le_supAbsErrOn (x := 2.2050) (by norm_num) fun y hy ↦ (phi735_cert_bounds hy).1.le)
  have hs_rel_ub : supRelErrOn phiSimple (Set.Ici 0) ≤ 4.53e-5 :=
    supRelErrOn_le hne fun x hx ↦ by
      rw [abs_of_pos (standardNormalCdf_pos x)]
      exact (phiSimple_cert_bounds hx).2.1.le
  have hs_rel_lb : (4.520e-5 : ℝ) < supRelErrOn phiSimple (Set.Ici 0) := by
    have hpt : 4.520e-5 <
        |phiSimple 1.1566 - standardNormalCdf 1.1566| / |standardNormalCdf 1.1566| := by
      rw [abs_of_pos (standardNormalCdf_pos 1.1566)]
      exact phiSimple_point_rel_11566
    exact hpt.trans_le (le_supRelErrOn (s := Set.Ici 0)
      (Set.mem_Ici.mpr (by norm_num)) fun y hy ↦ by
        rw [abs_of_pos (standardNormalCdf_pos y)]
        exact (phiSimple_cert_bounds hy).2.1.le)
  have h7_rel_ub : supRelErrOn phi735 (Set.Ici 0) ≤ 6.30e-5 :=
    supRelErrOn_le hne fun x hx ↦ by
      rw [abs_of_pos (standardNormalCdf_pos x)]
      exact (phi735_cert_bounds hx).2.1.le
  have h7_rel_lb : (6.289e-5 : ℝ) < supRelErrOn phi735 (Set.Ici 0) := by
    have hpt : 6.289e-5 <
        |phi735 2.1963 - standardNormalCdf 2.1963| / |standardNormalCdf 2.1963| := by
      rw [abs_of_pos (standardNormalCdf_pos 2.1963)]
      exact phi735_point_rel_21963
    exact hpt.trans_le (le_supRelErrOn (s := Set.Ici 0)
      (Set.mem_Ici.mpr (by norm_num)) fun y hy ↦ by
        rw [abs_of_pos (standardNormalCdf_pos y)]
        exact (phi735_cert_bounds hy).2.1.le)
  have h7_abs_pos : 0 < supAbsErrOn phi735 (Set.Ici 0) := by linarith
  have h7_rel_pos : 0 < supRelErrOn phi735 (Set.Ici 0) := by linarith
  have h_abs_ratio_ub :
      supAbsErrOn phiSimple (Set.Ici 0) / supAbsErrOn phi735 (Set.Ici 0) < 0.645 := by
    rw [div_lt_iff₀ h7_abs_pos]
    nlinarith
  have h_abs_ratio_lb :
      0.635 < supAbsErrOn phiSimple (Set.Ici 0) / supAbsErrOn phi735 (Set.Ici 0) := by
    rw [lt_div_iff₀ h7_abs_pos]
    nlinarith
  have h_rel_ratio_ub :
      supRelErrOn phiSimple (Set.Ici 0) / supRelErrOn phi735 (Set.Ici 0) < 0.721 := by
    rw [div_lt_iff₀ h7_rel_pos]
    nlinarith
  have h_rel_ratio_lb :
      0.717 < supRelErrOn phiSimple (Set.Ici 0) / supRelErrOn phi735 (Set.Ici 0) := by
    rw [lt_div_iff₀ h7_rel_pos]
    nlinarith
  refine ⟨⟨rfl, rfl⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Comparison for the induced error-function approximation `erfSimple`** (lines 186–188):
`erfSimple` reduces the supremum absolute error by ~36% relative to `erf147`
(`∈ (0.355, 0.365)`), yet stays strictly above `5e-5` (only 3-decimal precision `< 5e-4`,
bounded above by `8.00e-5` with witness `> 7.992e-5`), and has relative error `< 1.79e-4` on
`(0, ∞)` with a witness `> 1.70e-4`, strictly exceeding `erf147`'s `1.28e-4` bound. -/
theorem erfSimple_comparison_theorem :
    (∀ {x : ℝ}, 0 ≤ x → |erfSimple x - TauCeti.Real.erf x| < 8.00e-5) ∧
    (0.355 < 1 - supErfAbsErrOn erfSimple (Set.Ici 0) / supErfAbsErrOn erf147 (Set.Ici 0) ∧
      1 - supErfAbsErrOn erfSimple (Set.Ici 0) / supErfAbsErrOn erf147 (Set.Ici 0) < 0.365) ∧
    (5e-5 < supErfAbsErrOn erfSimple (Set.Ici 0) ∧
      supErfAbsErrOn erfSimple (Set.Ici 0) ≤ 8.00e-5 ∧
      supErfAbsErrOn erfSimple (Set.Ici 0) < 5e-4) ∧
    (∀ {x : ℝ}, 0 < x →
      |erfSimple x - TauCeti.Real.erf x| / |TauCeti.Real.erf x| < 1.79e-4) ∧
    (1.28e-4 < supErfRelErrOn erfSimple (Set.Ioi 0) ∧
      1.70e-4 < supErfRelErrOn erfSimple (Set.Ioi 0) ∧
      supErfRelErrOn erfSimple (Set.Ioi 0) ≤ 1.79e-4) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hne_ici : (Set.Ici (0 : ℝ)).Nonempty := ⟨0, le_rfl⟩
  have hne_ioi : (Set.Ioi (0 : ℝ)).Nonempty := ⟨1, zero_lt_one⟩
  have h_abs_bnd : ∀ {x : ℝ}, 0 ≤ x → |erfSimple x - TauCeti.Real.erf x| < 8.00e-5 := by
    intro x hx
    rw [erfSimple_abs_sub_eq]
    linarith [(phiSimple_cert_bounds (mul_nonneg hx hs2_pos.le)).1]
  have h_rel_bnd : ∀ {x : ℝ}, 0 < x →
      |erfSimple x - TauCeti.Real.erf x| / |TauCeti.Real.erf x| < 1.79e-4 := by
    intro x hx
    have h := (phiSimple_cert_bounds (mul_nonneg hx.le hs2_pos.le)).2.2 (mul_pos hx hs2_pos)
    rw [mul_div_cancel_right₀ x hs2_pos.ne', ← erfSimple_eq_biquadErfApprox_phiSimple] at h
    rwa [abs_of_pos (TauCeti.Real.erf_pos hx)]
  have h_abs_147 : ∀ {x : ℝ}, 0 ≤ x → |erf147 x - TauCeti.Real.erf x| ≤ 1.242e-4 := by
    intro x hx
    rw [erf147_abs_sub_eq]
    linarith [(phi735_cert_bounds (mul_nonneg hx hs2_pos.le)).1]
  have hs_abs_ub : supErfAbsErrOn erfSimple (Set.Ici 0) ≤ 8.00e-5 :=
    supErfAbsErrOn_le hne_ici fun x hx ↦ (h_abs_bnd hx).le
  have hs_abs_lb : (7.992e-5 : ℝ) < supErfAbsErrOn erfSimple (Set.Ici 0) := by
    have hpt : 7.992e-5 <
        |erfSimple (2.3098 / Real.sqrt 2) - TauCeti.Real.erf (2.3098 / Real.sqrt 2)| := by
      rw [erfSimple_abs_sub_eq, div_mul_cancel₀ _ hs2_pos.ne']
      linarith [phiSimple_point_abs_23098]
    exact hpt.trans_le (le_supErfAbsErrOn (x := 2.3098 / Real.sqrt 2)
      (Set.mem_Ici.mpr (by positivity)) fun y hy ↦ (h_abs_bnd hy).le)
  have h147_abs_ub : supErfAbsErrOn erf147 (Set.Ici 0) ≤ 1.242e-4 :=
    supErfAbsErrOn_le hne_ici fun x hx ↦ h_abs_147 hx
  have h147_abs_lb : (1.2404e-4 : ℝ) < supErfAbsErrOn erf147 (Set.Ici 0) := by
    have hpt : 1.2404e-4 <
        |erf147 (2.2050 / Real.sqrt 2) - TauCeti.Real.erf (2.2050 / Real.sqrt 2)| := by
      rw [erf147_abs_sub_eq, div_mul_cancel₀ _ hs2_pos.ne']
      linarith [phi735_point_abs_22050]
    exact hpt.trans_le (le_supErfAbsErrOn (x := 2.2050 / Real.sqrt 2)
      (Set.mem_Ici.mpr (by positivity)) fun y hy ↦ h_abs_147 hy)
  have h147_pos : 0 < supErfAbsErrOn erf147 (Set.Ici 0) := by linarith
  have h_abs_ratio_ub :
      supErfAbsErrOn erfSimple (Set.Ici 0) / supErfAbsErrOn erf147 (Set.Ici 0) < 0.645 := by
    rw [div_lt_iff₀ h147_pos]
    nlinarith
  have h_abs_ratio_lb :
      0.635 < supErfAbsErrOn erfSimple (Set.Ici 0) / supErfAbsErrOn erf147 (Set.Ici 0) := by
    rw [lt_div_iff₀ h147_pos]
    nlinarith
  have hs_rel_ub : supErfRelErrOn erfSimple (Set.Ioi 0) ≤ 1.79e-4 :=
    supErfRelErrOn_le hne_ioi fun x hx ↦ (h_rel_bnd hx).le
  have hs_rel_lb : (1.70e-4 : ℝ) < supErfRelErrOn erfSimple (Set.Ioi 0) := by
    have hx0 : (0 : ℝ) < 0.07 / Real.sqrt 2 := by positivity
    have hpt : 1.70e-4 <
        |erfSimple (0.07 / Real.sqrt 2) - TauCeti.Real.erf (0.07 / Real.sqrt 2)| /
          |TauCeti.Real.erf (0.07 / Real.sqrt 2)| := by
      have h0 := phiSimple_point_erfRel_007
      rw [← div_mul_cancel₀ (0.07 : ℝ) hs2_pos.ne', ← erfSimple_eq_biquadErfApprox_phiSimple,
        div_mul_cancel₀ _ hs2_pos.ne'] at h0
      rwa [abs_of_pos (TauCeti.Real.erf_pos hx0)]
    exact hpt.trans_le (le_supErfRelErrOn (s := Set.Ioi 0) hx0 fun y hy ↦ (h_rel_bnd hy).le)
  refine ⟨@h_abs_bnd, ⟨by linarith, by linarith⟩, ⟨by linarith, hs_abs_ub, by linarith⟩,
    @h_rel_bnd, ⟨by linarith, hs_rel_lb, hs_rel_ub⟩⟩

/-- **Trivial tail approximation for $x \ge 7$** (line 191):
for all $x \ge 7$, approximating $\Phi(x) \simeq 1$ has both absolute and relative error less than
$10^{-8}$, well below the $4.00 \cdot 10^{-5}$ and $4.53 \cdot 10^{-5}$ thresholds. -/
theorem trivial_one_tail_theorem {x : ℝ} (hx : 7 ≤ x) :
    |1 - standardNormalCdf x| < 1.0e-8 ∧
    |1 - standardNormalCdf x| < 4.00e-5 ∧
    |1 - standardNormalCdf x| / |standardNormalCdf x| < 1.0e-8 ∧
    |1 - standardNormalCdf x| / |standardNormalCdf x| < 4.53e-5 := by
  have h := trivial_one_tail_cert hx
  rw [abs_of_pos (standardNormalCdf_pos x)]
  exact ⟨h.1, by linarith [h.1], h.2, by linarith [h.2]⟩

end Papers.arxiv_1211_6403

end
