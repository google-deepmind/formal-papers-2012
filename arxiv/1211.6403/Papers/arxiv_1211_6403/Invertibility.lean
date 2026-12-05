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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Explicit Invertibility, Ranges, and Order Isomorphisms

Proves strict monotonicity on `[0, ∞)` (and on `ℝ` for the odd/symmetric full-line extensions),
continuity, exact asymptotic limits and ranges (distinguishing `[1/2, biquadCdfUpper c)` when
`b₂ > 0` from `[1/2, 1)` when `b₂ = 0`), closed-form biquadratic inverse round-trips
`biquadCdfApproxInv` / `biquadErfApproxInv` / `biquadCdfSymInv` / `biquadErfSymInv`, and
bundled `Equiv` / `OrderIso` maps for the general family `IsAdmissibleBiquad` and the paper's
five concrete parameterizations (`phi127`, `phi735`, `erf147`, `phiSimple`, `erfSimple`).

## Main declarations

- `Papers.arxiv_1211_6403.strictMonoOn_biquadExponent_Ici`,
  `Papers.arxiv_1211_6403.strictMonoOn_biquadErfApprox_Ici`,
  `Papers.arxiv_1211_6403.strictMonoOn_biquadCdfApprox_Ici`: strict monotonicity on `[0, ∞)`.
- `Papers.arxiv_1211_6403.strictMono_biquadCdfSym`,
  `Papers.arxiv_1211_6403.strictMono_biquadErfSym`: strict monotonicity of the symmetric and odd
  full-line extensions on `ℝ`.
- `Papers.arxiv_1211_6403.continuous_biquadCdfApprox`,
  `Papers.arxiv_1211_6403.continuous_biquadCdfSym`: global continuity on `ℝ`.
- `Papers.arxiv_1211_6403.tendsto_biquadExponent_atTop_of_b2_zero`,
  `Papers.arxiv_1211_6403.tendsto_biquadExponent_atTop_of_b2_pos`,
  `Papers.arxiv_1211_6403.tendsto_biquadCdfApprox_atTop`: exact limits as `x → +∞`
  distinguishing the finite asymptote `b₂ > 0` (`phi127`) from `1` (`b₂ = 0`).
- `Papers.arxiv_1211_6403.biquadExponent_biquadExponentInv`,
  `Papers.arxiv_1211_6403.biquadExponentInv_biquadExponent`,
  `Papers.arxiv_1211_6403.biquadCdfApprox_biquadCdfApproxInv`,
  `Papers.arxiv_1211_6403.biquadCdfApproxInv_biquadCdfApprox`,
  `Papers.arxiv_1211_6403.biquadCdfSym_biquadCdfSymInv`,
  `Papers.arxiv_1211_6403.biquadCdfSymInv_biquadCdfSym`: closed-form biquadratic inverse
  round-trips.
- `Papers.arxiv_1211_6403.biquadCdfSymOrderIso`,
  `Papers.arxiv_1211_6403.phiSimpleSymOrderIso`: bundled `OrderIso` maps between `ℝ` and the
  exact image interval, plus explicit inverse formulas for `phiSimple`, `phi127`, `phi735`,
  `erf147`, and `erfSimple`.

## Source correspondence

From `WiniArxSecondSent.tex` (`arXiv:1211.6403`):
- Abstract & Introduction (lines 53–55, 80, 100, 118, 153): explicit biquadratic invertibility
  without solving cubic or quartic equations (`biquadCdfApprox_biquadCdfApproxInv`,
  `biquadCdfSymOrderIso`, `phiSimpleSymOrderIso`, `phiSimple_inv_roundtrip`,
  `phi127_inv_roundtrip`, `phi735_inv_roundtrip`, `erf147_inv_roundtrip`,
  `erfSimple_inv_roundtrip`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1211_6403

open Filter Set Real
open scoped Topology

section RangeAndMonotonicity

variable (c : BiquadCoeffs) [IsAdmissibleBiquad c]

private lemma biquadNum_mul_biquadDen_sub {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s < t) :
    biquadNum c s * biquadDen c t < biquadNum c t * biquadDen c s := by
  rw [biquadNum_def, biquadNum_def, biquadDen_def, biquadDen_def]
  have ha1 : 0 < c.a1 := IsAdmissibleBiquad.a1_pos
  have ha2 : 0 < c.a2 := IsAdmissibleBiquad.a2_pos
  have hb0 : 0 < c.b0 := IsAdmissibleBiquad.b0_pos
  have hdet : 0 < c.a2 * c.b1 - c.a1 * c.b2 := sub_pos.mpr IsAdmissibleBiquad.det_pos
  have hts : 0 < t - s := sub_pos.mpr hst
  have hdiff :
      (c.a1 * t + c.a2 * t ^ 2) * (c.b0 + c.b1 * s + c.b2 * s ^ 2) -
        (c.a1 * s + c.a2 * s ^ 2) * (c.b0 + c.b1 * t + c.b2 * t ^ 2) =
      (t - s) * (c.a1 * c.b0 + c.a2 * c.b0 * (t + s) +
        (c.a2 * c.b1 - c.a1 * c.b2) * (s * t)) := by ring
  have hpos : 0 < (t - s) * (c.a1 * c.b0 + c.a2 * c.b0 * (t + s) +
      (c.a2 * c.b1 - c.a1 * c.b2) * (s * t)) := by positivity
  linarith

/-- Strict monotonicity of `biquadExponent c` on $[0, \infty)$. -/
theorem strictMonoOn_biquadExponent_Ici :
    StrictMonoOn (biquadExponent c) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hsq : x ^ 2 < y ^ 2 := by nlinarith
  rw [biquadExponent_def, biquadExponent_def]
  exact (div_lt_div_iff₀ (biquadDen_pos c (sq_nonneg x)) (biquadDen_pos c (sq_nonneg y))).mpr
    (biquadNum_mul_biquadDen_sub c (sq_nonneg x) (sq_nonneg y) hsq)

/-- Strict monotonicity of `biquadErfApprox c` on $[0, \infty)$. -/
theorem strictMonoOn_biquadErfApprox_Ici :
    StrictMonoOn (biquadErfApprox c) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [biquadErfApprox_eq_sqrt, biquadErfApprox_eq_sqrt]
  refine Real.sqrt_lt_sqrt (biquadSqrtArg_nonneg c x) ?_
  rw [biquadSqrtArg_def, biquadSqrtArg_def, sub_lt_sub_iff_left, Real.exp_lt_exp, neg_lt_neg_iff]
  exact strictMonoOn_biquadExponent_Ici c hx hy hxy

/-- Strict monotonicity of `biquadCdfApprox c` on $[0, \infty)$. -/
theorem strictMonoOn_biquadCdfApprox_Ici :
    StrictMonoOn (biquadCdfApprox c) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [biquadCdfApprox_eq_erf, biquadCdfApprox_eq_erf]
  have hlt := strictMonoOn_biquadErfApprox_Ici c hx hy hxy
  linarith

/-- Strict monotonicity of `biquadCdfSym c` on $\mathbb{R}$. -/
theorem strictMono_biquadCdfSym : StrictMono (biquadCdfSym c) := by
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · have hy : 0 ≤ y := hx.trans hxy.le
    rw [biquadCdfSym_of_nonneg c hx, biquadCdfSym_of_nonneg c hy]
    exact strictMonoOn_biquadCdfApprox_Ici c hx hy hxy
  · rcases le_or_gt 0 y with hy | hy
    · rw [biquadCdfSym_of_neg c hx, biquadCdfSym_of_nonneg c hy]
      have hx' : 1 / 2 < biquadCdfApprox c (-x) := half_lt_biquadCdfApprox c (neg_pos.mpr hx).ne'
      have hy' : 1 / 2 ≤ biquadCdfApprox c y := by
        rw [← biquadCdfApprox_zero c]
        exact (strictMonoOn_biquadCdfApprox_Ici c).monotoneOn (by simp) hy hy
      linarith
    · rw [biquadCdfSym_of_neg c hx, biquadCdfSym_of_neg c hy]
      have hlt := strictMonoOn_biquadCdfApprox_Ici c (neg_pos.mpr hy).le (neg_pos.mpr hx).le
        (neg_lt_neg hxy)
      linarith

/-- Strict monotonicity of `biquadErfSym c` on $\mathbb{R}$. -/
theorem strictMono_biquadErfSym : StrictMono (biquadErfSym c) := by
  intro x y hxy
  have hcdf := strictMono_biquadCdfSym c hxy
  rw [biquadCdfSym_eq_erfSym, biquadCdfSym_eq_erfSym] at hcdf
  linarith

/-- Global continuity of `biquadExponent c` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_biquadExponent : Continuous (biquadExponent c) := by
  have hden : ∀ x : ℝ, biquadDen c (x ^ 2) ≠ 0 :=
    fun x ↦ (biquadDen_pos c (sq_nonneg x)).ne'
  rw [funext (biquadExponent_def c)]
  refine Continuous.div ?_ ?_ hden
  · simp only [biquadNum_def]
    fun_prop
  · simp only [biquadDen_def]
    fun_prop

/-- Global continuity of `biquadErfApprox c` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_biquadErfApprox : Continuous (biquadErfApprox c) := by
  rw [funext (biquadErfApprox_def c)]
  have hexp : Continuous (fun x ↦ Real.exp (-biquadExponent c x)) :=
    Real.continuous_exp.comp (continuous_biquadExponent c).neg
  exact (continuous_const.sub hexp).sqrt

/-- Global continuity of `biquadCdfApprox c` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_biquadCdfApprox : Continuous (biquadCdfApprox c) := by
  rw [funext (biquadCdfApprox_def c)]
  have hexp : Continuous (fun x ↦ Real.exp (-biquadExponent c x)) :=
    Real.continuous_exp.comp (continuous_biquadExponent c).neg
  exact continuous_const.add (continuous_const.mul (continuous_const.sub hexp).sqrt)

/-- Global continuity of `biquadCdfSym c` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_biquadCdfSym : Continuous (biquadCdfSym c) := by
  have heq : biquadCdfSym c =
      Set.piecewise (Set.Ici 0) (biquadCdfApprox c) (fun x ↦ 1 - biquadCdfApprox c (-x)) := by
    ext x
    by_cases hx : 0 ≤ x
    · simp [Set.piecewise, hx]
    · simp [Set.piecewise, hx, not_le.mp hx]
  rw [heq]
  have h1 : ContinuousOn (biquadCdfApprox c) (Set.univ ∩ closure (Set.Ici (0 : ℝ))) :=
    (continuous_biquadCdfApprox c).continuousOn
  have h2 : ContinuousOn (fun x ↦ 1 - biquadCdfApprox c (-x))
      (Set.univ ∩ closure (Set.Ici (0 : ℝ))ᶜ) :=
    (continuous_const.sub ((continuous_biquadCdfApprox c).comp continuous_neg)).continuousOn
  have hpw := ContinuousOn.piecewise (fun x hx ↦ ?_) h1 h2
  · exact continuousOn_univ.mp hpw
  · have hx0 : x = 0 := by simpa [frontier_Ici] using hx
    subst hx0
    norm_num [biquadCdfApprox_zero]

/-- Global continuity of `biquadErfSym c` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_biquadErfSym : Continuous (biquadErfSym c) := by
  have heq : biquadErfSym c = fun x ↦ 2 * biquadCdfSym c x - 1 := by
    ext x
    rw [biquadCdfSym_eq_erfSym]
    ring
  rw [heq]
  exact (continuous_const.mul (continuous_biquadCdfSym c)).sub continuous_const

/-- Upper bound `biquadExponent c x < c.a2 / c.b2` when $b_2 > 0$. -/
theorem biquadExponent_lt_expLimit {hb2 : 0 < c.b2} (x : ℝ) :
    biquadExponent c x < c.a2 / c.b2 := by
  have hden := biquadDen_pos c (sq_nonneg x)
  rw [biquadExponent_def, div_lt_div_iff₀ hden hb2, biquadNum_def, biquadDen_def]
  have hdet : 0 < c.a2 * c.b1 - c.a1 * c.b2 := sub_pos.mpr IsAdmissibleBiquad.det_pos
  have ha2 : 0 < c.a2 := IsAdmissibleBiquad.a2_pos
  have hb0 : 0 < c.b0 := IsAdmissibleBiquad.b0_pos
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith [mul_nonneg hdet.le hx2, mul_pos ha2 hb0]

/-- Strict upper bound `biquadErfApprox c x < biquadErfUpper c` for all $x \in \mathbb{R}$. -/
theorem biquadErfApprox_lt_upper (x : ℝ) :
    biquadErfApprox c x < biquadErfUpper c := by
  by_cases hb2 : c.b2 = 0
  · simp only [biquadErfUpper_def, hb2, ↓reduceIte]
    exact biquadErfApprox_lt_one c x
  · have hb2_pos : 0 < c.b2 := lt_of_le_of_ne IsAdmissibleBiquad.b2_nonneg (Ne.symm hb2)
    simp only [biquadErfUpper_def, hb2, ↓reduceIte, biquadErfApprox_eq_sqrt, biquadSqrtArg_def]
    refine Real.sqrt_lt_sqrt (biquadSqrtArg_nonneg c x) ?_
    rw [sub_lt_sub_iff_left, Real.exp_lt_exp, neg_lt_neg_iff]
    exact biquadExponent_lt_expLimit c (hb2 := hb2_pos) x

/-- Strict upper bound `biquadCdfApprox c x < biquadCdfUpper c` for all $x \in \mathbb{R}$. -/
theorem biquadCdfApprox_lt_upper (x : ℝ) :
    biquadCdfApprox c x < biquadCdfUpper c := by
  rw [biquadCdfApprox_eq_erf, biquadCdfUpper_def]
  linarith [biquadErfApprox_lt_upper c x]

/-- Positivity of `biquadErfUpper c` under `IsAdmissibleBiquad c`. -/
theorem biquadErfUpper_pos : 0 < biquadErfUpper c := by
  have h0 := biquadErfApprox_pos c one_ne_zero
  exact h0.trans (biquadErfApprox_lt_upper c 1)

omit [IsAdmissibleBiquad c] in
/-- Upper bound `biquadErfUpper c ≤ 1`. -/
theorem biquadErfUpper_le_one : biquadErfUpper c ≤ 1 := by
  by_cases hb2 : c.b2 = 0
  · simp [biquadErfUpper_def, hb2]
  · simp only [biquadErfUpper_def, hb2, ↓reduceIte]
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    have hpos : 0 < Real.exp (-(c.a2 / c.b2)) := Real.exp_pos _
    linarith

/-- Strict inequality `1 / 2 < biquadCdfUpper c` under `IsAdmissibleBiquad c`. -/
theorem half_lt_biquadCdfUpper : 1 / 2 < biquadCdfUpper c := by
  rw [biquadCdfUpper_def]
  linarith [biquadErfUpper_pos c]

omit [IsAdmissibleBiquad c] in
/-- Upper bound `biquadCdfUpper c ≤ 1`. -/
theorem biquadCdfUpper_le_one : biquadCdfUpper c ≤ 1 := by
  rw [biquadCdfUpper_def]
  linarith [biquadErfUpper_le_one c]

/-- Asymptotic limit of `biquadExponent c` as $x \to +\infty$ when $b_2 = 0$: tends to $+\infty$. -/
theorem tendsto_biquadExponent_atTop_of_b2_zero (hb2 : c.b2 = 0) :
    Tendsto (biquadExponent c) atTop atTop := by
  have ha1 : 0 < c.a1 := IsAdmissibleBiquad.a1_pos
  have ha2 : 0 < c.a2 := IsAdmissibleBiquad.a2_pos
  have hb0 : 0 < c.b0 := IsAdmissibleBiquad.b0_pos
  have hb1 : 0 ≤ c.b1 := IsAdmissibleBiquad.b1_nonneg
  have hcb_pos : 0 < c.b0 + c.b1 := by linarith
  have hge : ∀ᶠ x in atTop, (c.a2 / (c.b0 + c.b1)) * x ^ 2 ≤ biquadExponent c x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have hnum_ge : c.a2 * x ^ 4 ≤ biquadNum c (x ^ 2) := by
      rw [biquadNum_def]
      have hx1 : 0 ≤ c.a1 * x ^ 2 := mul_nonneg ha1.le (sq_nonneg x)
      nlinarith [show (x ^ 2) ^ 2 = x ^ 4 by ring]
    have hden_pos : 0 < biquadDen c (x ^ 2) := biquadDen_pos c (sq_nonneg x)
    have hden_le : biquadDen c (x ^ 2) ≤ (c.b0 + c.b1) * x ^ 2 := by
      rw [biquadDen_def, hb2, zero_mul, add_zero]
      nlinarith
    rw [biquadExponent_def, le_div_iff₀ hden_pos]
    calc
      c.a2 / (c.b0 + c.b1) * x ^ 2 * biquadDen c (x ^ 2)
          ≤ c.a2 / (c.b0 + c.b1) * x ^ 2 * ((c.b0 + c.b1) * x ^ 2) := by
            gcongr
      _ = c.a2 * x ^ 4 := by
            field_simp [hcb_pos.ne']
      _ ≤ biquadNum c (x ^ 2) := hnum_ge
  refine tendsto_atTop_mono' atTop hge ?_
  exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop (div_pos ha2 hcb_pos)

omit [IsAdmissibleBiquad c] in
/-- Asymptotic limit of `biquadExponent c` as $x \to +\infty$ when $b_2 > 0$:
tends to $a_2 / b_2$. -/
theorem tendsto_biquadExponent_atTop_of_b2_pos (hb2 : 0 < c.b2) :
    Tendsto (biquadExponent c) atTop (𝓝 (c.a2 / c.b2)) := by
  have ht0 : Tendsto (fun x : ℝ ↦ c.a1 / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have ht1 : Tendsto (fun x : ℝ ↦ c.b0 / x ^ 4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 4 ≠ 0))
  have ht2 : Tendsto (fun x : ℝ ↦ c.b1 / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h1 : Tendsto (fun x : ℝ ↦ c.a1 / x ^ 2 + c.a2) atTop (𝓝 (0 + c.a2)) :=
    ht0.add tendsto_const_nhds
  have h2 : Tendsto (fun x : ℝ ↦ c.b0 / x ^ 4 + c.b1 / x ^ 2 + c.b2) atTop (𝓝 (0 + 0 + c.b2)) :=
    (ht1.add ht2).add tendsto_const_nhds
  rw [zero_add] at h1
  rw [zero_add, zero_add] at h2
  have hdiv : Tendsto
      (fun x : ℝ ↦ (c.a1 / x ^ 2 + c.a2) / (c.b0 / x ^ 4 + c.b1 / x ^ 2 + c.b2))
      atTop (𝓝 (c.a2 / c.b2)) :=
    h1.div h2 hb2.ne'
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  rw [biquadExponent_def, biquadNum_def, biquadDen_def]
  field_simp [hx0]

/-- Asymptotic limit of `biquadErfApprox c` as $x \to +\infty$: tends to `biquadErfUpper c`. -/
theorem tendsto_biquadErfApprox_atTop :
    Tendsto (biquadErfApprox c) atTop (𝓝 (biquadErfUpper c)) := by
  by_cases hb2 : c.b2 = 0
  · simp only [biquadErfUpper_def, hb2, ↓reduceIte]
    have hneg : Tendsto (fun x ↦ -biquadExponent c x) atTop atBot :=
      Filter.tendsto_neg_atBot_iff.mpr (tendsto_biquadExponent_atTop_of_b2_zero c hb2)
    have hexp : Tendsto (fun x ↦ Real.exp (-biquadExponent c x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have hw : Tendsto (biquadSqrtArg c) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hexp
    rw [funext (biquadErfApprox_def c)]
    simpa [biquadSqrtArg_def] using hw.sqrt
  · have hb2_pos : 0 < c.b2 := lt_of_le_of_ne IsAdmissibleBiquad.b2_nonneg (Ne.symm hb2)
    simp only [biquadErfUpper_def, hb2, ↓reduceIte]
    have hexp : Tendsto (fun x ↦ Real.exp (-biquadExponent c x)) atTop
        (𝓝 (Real.exp (-(c.a2 / c.b2)))) :=
      (Real.continuous_exp.tendsto _).comp (tendsto_biquadExponent_atTop_of_b2_pos c hb2_pos).neg
    have hw : Tendsto (biquadSqrtArg c) atTop (𝓝 (1 - Real.exp (-(c.a2 / c.b2)))) :=
      tendsto_const_nhds.sub hexp
    exact hw.sqrt

/-- Asymptotic limit of `biquadCdfApprox c` as $x \to +\infty$: tends to `biquadCdfUpper c`. -/
theorem tendsto_biquadCdfApprox_atTop :
    Tendsto (biquadCdfApprox c) atTop (𝓝 (biquadCdfUpper c)) := by
  have h : Tendsto (fun x ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * biquadErfApprox c x) atTop
      (𝓝 ((1 / 2 : ℝ) + (1 / 2 : ℝ) * biquadErfUpper c)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_biquadErfApprox_atTop c))
  rw [biquadCdfUpper_def]
  exact h.congr fun _ ↦ rfl

/-- Asymptotic limit of `biquadCdfSym c` as $x \to +\infty$: tends to `biquadCdfUpper c`. -/
theorem tendsto_biquadCdfSym_atTop :
    Tendsto (biquadCdfSym c) atTop (𝓝 (biquadCdfUpper c)) := by
  refine (tendsto_biquadCdfApprox_atTop c).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (biquadCdfSym_of_nonneg c hx).symm

/-- Asymptotic limit of `biquadCdfSym c` as $x \to -\infty$: tends to `1 - biquadCdfUpper c`. -/
theorem tendsto_biquadCdfSym_atBot :
    Tendsto (biquadCdfSym c) atBot (𝓝 (1 - biquadCdfUpper c)) := by
  have h : Tendsto (fun x ↦ (1 : ℝ) - biquadCdfSym c (-x)) atBot
      (𝓝 ((1 : ℝ) - biquadCdfUpper c)) :=
    tendsto_const_nhds.sub ((tendsto_biquadCdfSym_atTop c).comp tendsto_neg_atBot_atTop)
  refine h.congr fun x ↦ ?_
  rw [biquadCdfSym_neg]
  ring

/-- Exact image of $[0, \infty)$ under `biquadErfApprox c`: `Ico 0 (biquadErfUpper c)`. -/
theorem image_biquadErfApprox_Ici :
    biquadErfApprox c '' Set.Ici 0 = Set.Ico 0 (biquadErfUpper c) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨Real.sqrt_nonneg _, biquadErfApprox_lt_upper c x⟩
  · intro y hy
    obtain ⟨B, hB0, hBy⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and
        ((tendsto_biquadErfApprox_atTop c).eventually (lt_mem_nhds hy.2))).exists
    have hmem : y ∈ Set.Icc (biquadErfApprox c 0) (biquadErfApprox c B) := by
      rw [biquadErfApprox_zero]
      exact ⟨hy.1, hBy.le⟩
    have hcont : ContinuousOn (biquadErfApprox c) (Set.Icc 0 B) :=
      (continuous_biquadErfApprox c).continuousOn
    obtain ⟨x, hx, hx_eq⟩ := intermediate_value_Icc hB0 hcont hmem
    exact ⟨x, hx.1, hx_eq⟩

/-- Exact image of $[0, \infty)$ under `biquadCdfApprox c`: `Ico (1/2) (biquadCdfUpper c)`. -/
theorem image_biquadCdfApprox_Ici :
    biquadCdfApprox c '' Set.Ici 0 = Set.Ico (1 / 2) (biquadCdfUpper c) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, biquadCdfApprox_lt_upper c x⟩
    rw [← biquadCdfApprox_zero c]
    exact (strictMonoOn_biquadCdfApprox_Ici c).monotoneOn (by simp) hx hx
  · intro p hp
    have hy : 2 * p - 1 ∈ Set.Ico 0 (biquadErfUpper c) := by
      rw [biquadCdfUpper_def] at hp
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    obtain ⟨x, hx, hfx⟩ := (image_biquadErfApprox_Ici c).superset hy
    exact ⟨x, hx, by rw [biquadCdfApprox_eq_erf, hfx]; ring⟩

/-- Exact range of `biquadCdfSym c` on $\mathbb{R}$:
`Ioo (1 - biquadCdfUpper c) (biquadCdfUpper c)`. -/
theorem range_biquadCdfSym :
    Set.range (biquadCdfSym c) = Set.Ioo (1 - biquadCdfUpper c) (biquadCdfUpper c) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rcases le_or_gt 0 x with hx | hx
    · rw [biquadCdfSym_of_nonneg c hx]
      have h1 : 1 / 2 ≤ biquadCdfApprox c x := by
        rw [← biquadCdfApprox_zero c]
        exact (strictMonoOn_biquadCdfApprox_Ici c).monotoneOn (by simp) hx hx
      have hsub : 1 - biquadCdfUpper c < 1 / 2 := by
        linarith [half_lt_biquadCdfUpper c]
      exact ⟨hsub.trans_le h1, biquadCdfApprox_lt_upper c x⟩
    · rw [biquadCdfSym_of_neg c hx]
      have h1 : 1 / 2 < biquadCdfApprox c (-x) := half_lt_biquadCdfApprox c (neg_pos.mpr hx).ne'
      exact ⟨by linarith [biquadCdfApprox_lt_upper c (-x)],
        by linarith [half_lt_biquadCdfUpper c]⟩
  · intro p hp
    rcases le_or_gt (1 / 2) p with hp_half | hp_half
    · have hp_mem : p ∈ Set.Ico (1 / 2) (biquadCdfUpper c) := ⟨hp_half, hp.2⟩
      obtain ⟨x, hx, hfx⟩ := (image_biquadCdfApprox_Ici c).superset hp_mem
      exact ⟨x, by rw [biquadCdfSym_of_nonneg c hx, hfx]⟩
    · have hp_mem : 1 - p ∈ Set.Ico (1 / 2) (biquadCdfUpper c) :=
        ⟨by linarith, by linarith [hp.1]⟩
      obtain ⟨x, hx, hfx⟩ := (image_biquadCdfApprox_Ici c).superset hp_mem
      have hx_pos : 0 < x := by
        by_contra hx0
        have hx_eq : x = 0 := le_antisymm (not_lt.mp hx0) hx
        subst hx_eq
        simp at hfx
        linarith
      refine ⟨-x, ?_⟩
      rw [biquadCdfSym_of_neg c (neg_lt_zero.mpr hx_pos), neg_neg, hfx]
      ring

/-- Exact range of `biquadErfSym c` on $\mathbb{R}$: `Ioo (-biquadErfUpper c) (biquadErfUpper c)`.
-/
theorem range_biquadErfSym :
    Set.range (biquadErfSym c) = Set.Ioo (-biquadErfUpper c) (biquadErfUpper c) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hmem : biquadCdfSym c x ∈ Set.Ioo (1 - biquadCdfUpper c) (biquadCdfUpper c) :=
      (range_biquadCdfSym c).subset ⟨x, rfl⟩
    rw [biquadCdfSym_eq_erfSym, biquadCdfUpper_def] at hmem
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · intro y hy
    have hp : (1 + y) / 2 ∈ Set.Ioo (1 - biquadCdfUpper c) (biquadCdfUpper c) := by
      rw [biquadCdfUpper_def]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨x, hfx⟩ := (range_biquadCdfSym c).superset hp
    refine ⟨x, ?_⟩
    rw [biquadCdfSym_eq_erfSym] at hfx
    linarith

end RangeAndMonotonicity

/-! ### Closed-Form Inverse Round-Trip Theorems and Order Isomorphisms -/

section ClosedFormInverse

variable (c : BiquadCoeffs) [IsAdmissibleBiquad c]

private lemma inv_quad_disc_pos {v : ℝ} (hv : 0 ≤ v) (hvt : c.b2 * v < c.a2) :
    0 ≤ (c.b1 * v - c.a1) ^ 2 + 4 * (c.a2 - c.b2 * v) * (c.b0 * v) := by
  have ha2 : 0 < c.a2 - c.b2 * v := sub_pos.mpr hvt
  have hb0 : 0 ≤ c.b0 * v := mul_nonneg (IsAdmissibleBiquad.b0_pos (c := c)).le hv
  nlinarith [sq_nonneg (c.b1 * v - c.a1)]

private lemma inv_quad_root_nonneg {v : ℝ} (hv : 0 ≤ v) (hvt : c.b2 * v < c.a2) :
    0 ≤ (c.b1 * v - c.a1 + Real.sqrt ((c.b1 * v - c.a1) ^ 2 + 4 * (c.a2 - c.b2 * v) *
      (c.b0 * v))) / (2 * (c.a2 - c.b2 * v)) := by
  set B := c.b1 * v - c.a1
  set A := c.a2 - c.b2 * v
  set C := c.b0 * v
  have hA : 0 < A := sub_pos.mpr hvt
  have hC : 0 ≤ C := mul_nonneg (IsAdmissibleBiquad.b0_pos (c := c)).le hv
  have hdisc : B ^ 2 ≤ B ^ 2 + 4 * A * C := by linarith [mul_nonneg hA.le hC]
  have hsqrt : |B| ≤ Real.sqrt (B ^ 2 + 4 * A * C) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdisc
  have hnum : 0 ≤ B + Real.sqrt (B ^ 2 + 4 * A * C) := by
    linarith [neg_le_abs B]
  exact div_nonneg hnum (by positivity)

private lemma inv_quad_root_pos {v : ℝ} (hv : 0 < v) (hvt : c.b2 * v < c.a2) :
    0 < (c.b1 * v - c.a1 + Real.sqrt ((c.b1 * v - c.a1) ^ 2 + 4 * (c.a2 - c.b2 * v) *
      (c.b0 * v))) / (2 * (c.a2 - c.b2 * v)) := by
  set B := c.b1 * v - c.a1
  set A := c.a2 - c.b2 * v
  set C := c.b0 * v
  have hA : 0 < A := sub_pos.mpr hvt
  have hC : 0 < C := mul_pos (IsAdmissibleBiquad.b0_pos (c := c)) hv
  have hdisc : B ^ 2 < B ^ 2 + 4 * A * C := by linarith [mul_pos hA hC]
  have hsqrt : |B| < Real.sqrt (B ^ 2 + 4 * A * C) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg B) hdisc
  have hnum : 0 < B + Real.sqrt (B ^ 2 + 4 * A * C) := by
    linarith [neg_le_abs B]
  exact div_pos hnum (by positivity)

/-- Right inverse for the biquadratic exponent:
for `0 ≤ v` with `c.b2 * v < c.a2`, `biquadExponent c (biquadExponentInv c v) = v`. -/
theorem biquadExponent_biquadExponentInv {v : ℝ} (hv : 0 ≤ v) (hvt : c.b2 * v < c.a2) :
    biquadExponent c (biquadExponentInv c v) = v := by
  set A := c.a2 - c.b2 * v
  set B := c.b1 * v - c.a1
  set C := c.b0 * v
  set D := B ^ 2 + 4 * A * C
  set s := (B + Real.sqrt D) / (2 * A)
  have hs_nn : 0 ≤ s := inv_quad_root_nonneg c hv hvt
  have hA : 0 < A := sub_pos.mpr hvt
  have hD : 0 ≤ D := inv_quad_disc_pos c hv hvt
  have hx_sq : biquadExponentInv c v ^ 2 = s := by
    rw [biquadExponentInv_def]
    exact Real.sq_sqrt hs_nn
  have hquad : A * s ^ 2 - B * s - C = 0 := by
    have h2A : (2 * A : ℝ) ≠ 0 := by positivity
    have hsq_D : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
    dsimp only [s]
    have hexpand : A * ((B + Real.sqrt D) / (2 * A)) ^ 2 -
        B * ((B + Real.sqrt D) / (2 * A)) - C =
        (Real.sqrt D ^ 2 - D) / (4 * A) := by
      field_simp [hA.ne']
      dsimp only [D]
      ring
    rw [hexpand, hsq_D, sub_self, zero_div]
  have hden : 0 < biquadDen c s := biquadDen_pos c hs_nn
  rw [biquadExponent_def, hx_sq]
  refine (div_eq_iff hden.ne').mpr ?_
  rw [biquadNum_def, biquadDen_def]
  dsimp only [A, B, C] at hquad
  linarith [hquad]

/-- Left inverse for the biquadratic exponent:
for `0 ≤ x`, `biquadExponentInv c (biquadExponent c x) = x`. -/
theorem biquadExponentInv_biquadExponent {x : ℝ} (hx : 0 ≤ x) :
    biquadExponentInv c (biquadExponent c x) = x := by
  set v := biquadExponent c x
  have hv : 0 ≤ v := biquadExponent_nonneg c x
  have hvt : c.b2 * v < c.a2 := by
    rcases eq_or_lt_of_le (IsAdmissibleBiquad.b2_nonneg (c := c)) with hb2 | hb2
    · rw [← hb2, zero_mul]
      exact IsAdmissibleBiquad.a2_pos (c := c)
    · have hlt := biquadExponent_lt_expLimit c (hb2 := hb2) x
      calc
        c.b2 * v = v * c.b2 := mul_comm _ _
        _ < (c.a2 / c.b2) * c.b2 := mul_lt_mul_of_pos_right hlt hb2
        _ = c.a2 := div_mul_cancel₀ _ hb2.ne'
  set s := x ^ 2
  have hs_nn : 0 ≤ s := sq_nonneg x
  set A := c.a2 - c.b2 * v
  set B := c.b1 * v - c.a1
  set C := c.b0 * v
  set D := B ^ 2 + 4 * A * C
  have hA : 0 < A := sub_pos.mpr hvt
  have hD : 0 ≤ D := inv_quad_disc_pos c hv hvt
  have hden : 0 < biquadDen c s := biquadDen_pos c hs_nn
  have hv_eq : biquadNum c s = v * biquadDen c s :=
    (div_eq_iff hden.ne').mp rfl
  have hquad : A * s ^ 2 - B * s - C = 0 := by
    rw [biquadNum_def, biquadDen_def] at hv_eq
    dsimp only [A, B, C]
    linarith
  have hcomp : (2 * A * s - B) ^ 2 = D := by
    dsimp only [D]
    linear_combination 4 * A * hquad
  have hsign : 0 ≤ 2 * A * s - B := by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp only [s, zero_pow two_ne_zero, mul_zero, zero_sub, v, biquadExponent_zero, B]
      linarith [IsAdmissibleBiquad.a1_pos (c := c)]
    · have ha1 : 0 < c.a1 := IsAdmissibleBiquad.a1_pos (c := c)
      have ha2 : 0 < c.a2 := IsAdmissibleBiquad.a2_pos (c := c)
      have hdet : 0 ≤ c.a2 * c.b1 - c.a1 * c.b2 :=
        (sub_pos.mpr (IsAdmissibleBiquad.det_pos (c := c))).le
      have hb0 : 0 < c.b0 := IsAdmissibleBiquad.b0_pos (c := c)
      have hb2_nn : 0 ≤ c.b2 := IsAdmissibleBiquad.b2_nonneg (c := c)
      have hs_pos : 0 < s := sq_pos_of_pos hx_pos
      have hval : (2 * A * s - B) * biquadDen c s =
          (2 * c.a2 * s + c.a1) * biquadDen c s -
            (2 * c.b2 * s + c.b1) * biquadNum c s := by
        dsimp only [A, B]
        rw [hv_eq]
        ring
      have hexpand : (2 * A * s - B) * biquadDen c s =
          c.a1 * c.b0 + 2 * c.a2 * c.b0 * s +
            (c.a2 * c.b1 - c.a1 * c.b2) * s ^ 2 := by
        rw [hval, biquadNum_def, biquadDen_def]
        ring
      have hpos : 0 < (2 * A * s - B) * biquadDen c s := by
        rw [hexpand]
        positivity
      exact (mul_pos_iff_of_pos_right hden).mp hpos |>.le
  have hsqrt : Real.sqrt D = 2 * A * s - B := by
    rw [← hcomp, Real.sqrt_sq hsign]
  rw [biquadExponentInv_def]
  change Real.sqrt ((B + Real.sqrt D) / (2 * A)) = x
  rw [hsqrt, show (B + (2 * A * s - B)) / (2 * A) = x ^ 2 by
    field_simp [hA.ne']; simp [s]]
  exact Real.sqrt_sq hx

/-- Range helper: for `y ∈ Ico 0 (biquadErfUpper c)`, `1 - y ^ 2 > 0` and
`c.b2 * (-Real.log (1 - y ^ 2)) < c.a2`. -/
lemma erf_log_arg_bounds {y : ℝ} (hy : y ∈ Set.Ico 0 (biquadErfUpper c)) :
    0 < 1 - y ^ 2 ∧ 0 ≤ -Real.log (1 - y ^ 2) ∧
      c.b2 * (-Real.log (1 - y ^ 2)) < c.a2 := by
  have hy1 : y < 1 := hy.2.trans_le (biquadErfUpper_le_one c)
  have hy_sq1 : y ^ 2 < 1 := by nlinarith [hy.1, hy1]
  have h1y2_pos : 0 < 1 - y ^ 2 := sub_pos.mpr hy_sq1
  have hlog_nn : 0 ≤ -Real.log (1 - y ^ 2) := by
    rw [neg_nonneg]
    exact Real.log_nonpos h1y2_pos.le (by linarith [sq_nonneg y])
  refine ⟨h1y2_pos, hlog_nn, ?_⟩
  rcases eq_or_lt_of_le (IsAdmissibleBiquad.b2_nonneg (c := c)) with hb2 | hb2
  · rw [← hb2, zero_mul]
    exact IsAdmissibleBiquad.a2_pos (c := c)
  · have hb2_ne : c.b2 ≠ 0 := hb2.ne'
    have hupper : biquadErfUpper c = Real.sqrt (1 - Real.exp (-(c.a2 / c.b2))) := by
      simp [biquadErfUpper_def, hb2_ne]
    have hy_sq : y ^ 2 < 1 - Real.exp (-(c.a2 / c.b2)) := by
      have hy2 := hy.2
      rw [hupper] at hy2
      have hsqrt_sq : Real.sqrt (1 - Real.exp (-(c.a2 / c.b2))) ^ 2 =
          1 - Real.exp (-(c.a2 / c.b2)) := by
        refine Real.sq_sqrt ?_
        have hle : Real.exp (-(c.a2 / c.b2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (div_pos (IsAdmissibleBiquad.a2_pos (c := c)) hb2).le)
        linarith
      nlinarith [hy.1, Real.sqrt_nonneg (1 - Real.exp (-(c.a2 / c.b2)))]
    have hexp_lt : Real.exp (-(c.a2 / c.b2)) < 1 - y ^ 2 := by linarith
    have hlog_lt : -(c.a2 / c.b2) < Real.log (1 - y ^ 2) := by
      rw [← Real.log_exp (-(c.a2 / c.b2))]
      exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    have hneg : -Real.log (1 - y ^ 2) < c.a2 / c.b2 := by linarith
    calc
      c.b2 * (-Real.log (1 - y ^ 2)) < c.b2 * (c.a2 / c.b2) :=
        mul_lt_mul_of_pos_left hneg hb2
      _ = c.a2 := mul_div_cancel₀ _ hb2.ne'

/-- Right inverse for `biquadErfApprox c`:
for `y ∈ Ico 0 (biquadErfUpper c)`, `biquadErfApprox c (biquadErfApproxInv c y) = y`. -/
theorem biquadErfApprox_biquadErfApproxInv {y : ℝ} (hy : y ∈ Set.Ico 0 (biquadErfUpper c)) :
    biquadErfApprox c (biquadErfApproxInv c y) = y := by
  obtain ⟨hpos, hv_nn, hvt⟩ := erf_log_arg_bounds c hy
  rw [biquadErfApproxInv_def, biquadErfApprox_eq_sqrt, biquadSqrtArg_def,
    biquadExponent_biquadExponentInv c hv_nn hvt, neg_neg, Real.exp_log hpos]
  simp [Real.sqrt_sq hy.1]

/-- Left inverse for `biquadErfApprox c`:
for `0 ≤ x`, `biquadErfApproxInv c (biquadErfApprox c x) = x`. -/
theorem biquadErfApproxInv_biquadErfApprox {x : ℝ} (hx : 0 ≤ x) :
    biquadErfApproxInv c (biquadErfApprox c x) = x := by
  rw [biquadErfApproxInv_def, biquadErfApprox_def, ← biquadSqrtArg_def,
    Real.sq_sqrt (biquadSqrtArg_nonneg c x), biquadSqrtArg_def,
    sub_sub_cancel, Real.log_exp, neg_neg]
  exact biquadExponentInv_biquadExponent c hx

/-- Right inverse for `biquadCdfApprox c`:
for `p ∈ Ico (1 / 2) (biquadCdfUpper c)`, `biquadCdfApprox c (biquadCdfApproxInv c p) = p`. -/
theorem biquadCdfApprox_biquadCdfApproxInv {p : ℝ}
    (hp : p ∈ Set.Ico (1 / 2) (biquadCdfUpper c)) :
    biquadCdfApprox c (biquadCdfApproxInv c p) = p := by
  have hy : 2 * p - 1 ∈ Set.Ico 0 (biquadErfUpper c) := by
    rw [biquadCdfUpper_def] at hp
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  rw [biquadCdfApprox_eq_erf, biquadCdfApproxInv_def, biquadErfApprox_biquadErfApproxInv c hy]
  ring

/-- Left inverse for `biquadCdfApprox c`:
for `0 ≤ x`, `biquadCdfApproxInv c (biquadCdfApprox c x) = x`. -/
theorem biquadCdfApproxInv_biquadCdfApprox {x : ℝ} (hx : 0 ≤ x) :
    biquadCdfApproxInv c (biquadCdfApprox c x) = x := by
  rw [biquadCdfApproxInv_def, biquadCdfApprox_eq_erf,
    show 2 * (1 / 2 + 1 / 2 * biquadErfApprox c x) - 1 = biquadErfApprox c x by ring]
  exact biquadErfApproxInv_biquadErfApprox c hx

omit [IsAdmissibleBiquad c] in
/-- Nonnegativity of `biquadExponentInv c v`. -/
theorem biquadExponentInv_nonneg (v : ℝ) : 0 ≤ biquadExponentInv c v := by
  rw [biquadExponentInv_def]
  exact Real.sqrt_nonneg _

omit [IsAdmissibleBiquad c] in
/-- Nonnegativity of `biquadErfApproxInv c y`. -/
theorem biquadErfApproxInv_nonneg (y : ℝ) : 0 ≤ biquadErfApproxInv c y :=
  biquadExponentInv_nonneg c _

omit [IsAdmissibleBiquad c] in
/-- Nonnegativity of `biquadCdfApproxInv c p`. -/
theorem biquadCdfApproxInv_nonneg (p : ℝ) : 0 ≤ biquadCdfApproxInv c p :=
  biquadErfApproxInv_nonneg c _

/-- Strict positivity of `biquadCdfApproxInv c p` when `p ∈ Ioo (1 / 2) (biquadCdfUpper c)`. -/
theorem biquadCdfApproxInv_pos {p : ℝ} (hp : p ∈ Set.Ioo (1 / 2) (biquadCdfUpper c)) :
    0 < biquadCdfApproxInv c p := by
  have hzero : 0 < 2 * p - 1 := by linarith [hp.1]
  have hy_lt : 2 * p - 1 < 1 := by linarith [hp.2, biquadCdfUpper_le_one c]
  have hy_mem : 2 * p - 1 ∈ Set.Ico 0 (biquadErfUpper c) := by
    rw [biquadCdfUpper_def] at hp
    exact ⟨hzero.le, by linarith [hp.2]⟩
  obtain ⟨hpos, _, hvt⟩ := erf_log_arg_bounds c hy_mem
  have h1y2_lt1 : 1 - (2 * p - 1) ^ 2 < 1 := by nlinarith [hzero, hy_lt]
  have hv_pos : 0 < -Real.log (1 - (2 * p - 1) ^ 2) :=
    neg_pos.mpr (Real.log_neg hpos h1y2_lt1)
  rw [biquadCdfApproxInv_def, biquadErfApproxInv_def, biquadExponentInv_def]
  exact Real.sqrt_pos.mpr (inv_quad_root_pos c hv_pos hvt)

/-- Right inverse for the full-line symmetric CDF approximation:
for `p ∈ Ioo (1 - biquadCdfUpper c) (biquadCdfUpper c)`,
`biquadCdfSym c (biquadCdfSymInv c p) = p`. -/
theorem biquadCdfSym_biquadCdfSymInv {p : ℝ}
    (hp : p ∈ Set.Ioo (1 - biquadCdfUpper c) (biquadCdfUpper c)) :
    biquadCdfSym c (biquadCdfSymInv c p) = p := by
  rcases le_or_gt (1 / 2) p with hp_half | hp_half
  · rw [biquadCdfSymInv_of_half_le c hp_half,
      biquadCdfSym_of_nonneg c (biquadCdfApproxInv_nonneg c p),
      biquadCdfApprox_biquadCdfApproxInv c ⟨hp_half, hp.2⟩]
  · have hp' : 1 - p ∈ Set.Ioo (1 / 2) (biquadCdfUpper c) :=
      ⟨by linarith, by linarith [hp.1]⟩
    have hpos : 0 < biquadCdfApproxInv c (1 - p) := biquadCdfApproxInv_pos c hp'
    rw [biquadCdfSymInv_of_lt_half c hp_half,
      biquadCdfSym_of_neg c (neg_lt_zero.mpr hpos), neg_neg,
      biquadCdfApprox_biquadCdfApproxInv c ⟨hp'.1.le, hp'.2⟩]
    ring

/-- Left inverse for the full-line symmetric CDF approximation:
`biquadCdfSymInv c (biquadCdfSym c x) = x` for all `x ∈ ℝ`. -/
theorem biquadCdfSymInv_biquadCdfSym (x : ℝ) :
    biquadCdfSymInv c (biquadCdfSym c x) = x := by
  rcases le_or_gt 0 x with hx | hx
  · have hp : 1 / 2 ≤ biquadCdfApprox c x := by
      rw [← biquadCdfApprox_zero c]
      exact (strictMonoOn_biquadCdfApprox_Ici c).monotoneOn (by simp) hx hx
    rw [biquadCdfSym_of_nonneg c hx, biquadCdfSymInv_of_half_le c hp,
      biquadCdfApproxInv_biquadCdfApprox c hx]
  · have hp : 1 / 2 < biquadCdfApprox c (-x) := half_lt_biquadCdfApprox c (neg_pos.mpr hx).ne'
    have hp_lt : 1 - biquadCdfApprox c (-x) < 1 / 2 := by linarith
    rw [biquadCdfSym_of_neg c hx, biquadCdfSymInv_of_lt_half c hp_lt,
      show 1 - (1 - biquadCdfApprox c (-x)) = biquadCdfApprox c (-x) by ring,
      biquadCdfApproxInv_biquadCdfApprox c (neg_pos.mpr hx).le, neg_neg]

/-- Right inverse for the full-line odd `erf` approximation:
for `y ∈ Ioo (-biquadErfUpper c) (biquadErfUpper c)`,
`biquadErfSym c (biquadErfSymInv c y) = y`. -/
theorem biquadErfSym_biquadErfSymInv {y : ℝ}
    (hy : y ∈ Set.Ioo (-biquadErfUpper c) (biquadErfUpper c)) :
    biquadErfSym c (biquadErfSymInv c y) = y := by
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [biquadErfSymInv_of_nonneg c hy0,
      biquadErfSym_of_nonneg c (biquadErfApproxInv_nonneg c y),
      biquadErfApprox_biquadErfApproxInv c ⟨hy0, hy.2⟩]
  · have hy' : -y ∈ Set.Ico 0 (biquadErfUpper c) := ⟨(neg_pos.mpr hy0).le, by linarith [hy.1]⟩
    have h1y_pos : 0 < biquadErfApproxInv c (-y) := by
      have hp : (1 + -y) / 2 ∈ Set.Ioo (1 / 2) (biquadCdfUpper c) := by
        rw [biquadCdfUpper_def]
        exact ⟨by linarith, by linarith [hy.1]⟩
      have hpos := biquadCdfApproxInv_pos c hp
      rwa [biquadCdfApproxInv_def, show 2 * ((1 + -y) / 2) - 1 = -y by ring] at hpos
    rw [biquadErfSymInv_of_neg c hy0,
      biquadErfSym_of_neg c (neg_lt_zero.mpr h1y_pos), neg_neg,
      biquadErfApprox_biquadErfApproxInv c hy']
    ring

/-- Left inverse for the full-line odd `erf` approximation:
`biquadErfSymInv c (biquadErfSym c x) = x` for all `x ∈ ℝ`. -/
theorem biquadErfSymInv_biquadErfSym (x : ℝ) :
    biquadErfSymInv c (biquadErfSym c x) = x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [biquadErfSym_of_nonneg c hx,
      biquadErfSymInv_of_nonneg c (by rw [biquadErfApprox_def]; exact Real.sqrt_nonneg _),
      biquadErfApproxInv_biquadErfApprox c hx]
  · have hpos : 0 < biquadErfApprox c (-x) := biquadErfApprox_pos c (neg_pos.mpr hx).ne'
    rw [biquadErfSym_of_neg c hx, biquadErfSymInv_of_neg c (neg_lt_zero.mpr hpos), neg_neg,
      biquadErfApproxInv_biquadErfApprox c (neg_pos.mpr hx).le, neg_neg]

/-! ### Bundled Order Isomorphisms and Equivalences -/

/-- The nonnegative half-line CDF approximation `biquadCdfApprox c` as an `OrderIso` from
`[0, ∞)` onto `[1 / 2, biquadCdfUpper c)`. -/
noncomputable def biquadCdfApproxOrderIso :
    Set.Ici (0 : ℝ) ≃o Set.Ico (1 / 2 : ℝ) (biquadCdfUpper c) where
  toFun x := ⟨biquadCdfApprox c x.1, by
    have hmem : biquadCdfApprox c x.1 ∈ biquadCdfApprox c '' Set.Ici 0 := ⟨x.1, x.2, rfl⟩
    rwa [image_biquadCdfApprox_Ici c] at hmem⟩
  invFun p := ⟨biquadCdfApproxInv c p.1, biquadCdfApproxInv_nonneg c p.1⟩
  left_inv x := Subtype.ext (biquadCdfApproxInv_biquadCdfApprox c x.2)
  right_inv p := Subtype.ext (biquadCdfApprox_biquadCdfApproxInv c p.2)
  map_rel_iff' {x y} :=
    (strictMonoOn_biquadCdfApprox_Ici c).le_iff_le x.2 y.2

/-- The nonnegative half-line `erf` approximation `biquadErfApprox c` as an `OrderIso` from
`[0, ∞)` onto `[0, biquadErfUpper c)`. -/
noncomputable def biquadErfApproxOrderIso :
    Set.Ici (0 : ℝ) ≃o Set.Ico (0 : ℝ) (biquadErfUpper c) where
  toFun x := ⟨biquadErfApprox c x.1, by
    have hmem : biquadErfApprox c x.1 ∈ biquadErfApprox c '' Set.Ici 0 := ⟨x.1, x.2, rfl⟩
    rwa [image_biquadErfApprox_Ici c] at hmem⟩
  invFun y := ⟨biquadErfApproxInv c y.1, biquadErfApproxInv_nonneg c y.1⟩
  left_inv x := Subtype.ext (biquadErfApproxInv_biquadErfApprox c x.2)
  right_inv y := Subtype.ext (biquadErfApprox_biquadErfApproxInv c y.2)
  map_rel_iff' {x y} :=
    (strictMonoOn_biquadErfApprox_Ici c).le_iff_le x.2 y.2

/-- The full-line symmetric CDF approximation `biquadCdfSym c` as an `OrderIso` from
`ℝ` onto `(1 - biquadCdfUpper c, biquadCdfUpper c)`. -/
noncomputable def biquadCdfSymOrderIso :
    ℝ ≃o Set.Ioo (1 - biquadCdfUpper c) (biquadCdfUpper c) where
  toFun x := ⟨biquadCdfSym c x, (range_biquadCdfSym c).subset ⟨x, rfl⟩⟩
  invFun p := biquadCdfSymInv c p.1
  left_inv x := biquadCdfSymInv_biquadCdfSym c x
  right_inv p := Subtype.ext (biquadCdfSym_biquadCdfSymInv c p.2)
  map_rel_iff' := (strictMono_biquadCdfSym c).le_iff_le

/-- The full-line odd `erf` approximation `biquadErfSym c` as an `OrderIso` from
`ℝ` onto `(-biquadErfUpper c, biquadErfUpper c)`. -/
noncomputable def biquadErfSymOrderIso :
    ℝ ≃o Set.Ioo (-biquadErfUpper c) (biquadErfUpper c) where
  toFun x := ⟨biquadErfSym c x, (range_biquadErfSym c).subset ⟨x, rfl⟩⟩
  invFun y := biquadErfSymInv c y.1
  left_inv x := biquadErfSymInv_biquadErfSym c x
  right_inv y := Subtype.ext (biquadErfSym_biquadErfSymInv c y.2)
  map_rel_iff' := (strictMono_biquadErfSym c).le_iff_le

@[simp]
theorem coe_biquadCdfApproxOrderIso_apply (x : Set.Ici (0 : ℝ)) :
    (biquadCdfApproxOrderIso c x : ℝ) = biquadCdfApprox c x.1 := rfl

@[simp]
theorem biquadCdfApproxOrderIso_symm_apply (p : Set.Ico (1 / 2 : ℝ) (biquadCdfUpper c)) :
    ((biquadCdfApproxOrderIso c).symm p : ℝ) = biquadCdfApproxInv c p.1 := rfl

@[simp]
theorem coe_biquadErfApproxOrderIso_apply (x : Set.Ici (0 : ℝ)) :
    (biquadErfApproxOrderIso c x : ℝ) = biquadErfApprox c x.1 := rfl

@[simp]
theorem biquadErfApproxOrderIso_symm_apply (y : Set.Ico (0 : ℝ) (biquadErfUpper c)) :
    ((biquadErfApproxOrderIso c).symm y : ℝ) = biquadErfApproxInv c y.1 := rfl

@[simp]
theorem coe_biquadCdfSymOrderIso_apply (x : ℝ) :
    (biquadCdfSymOrderIso c x : ℝ) = biquadCdfSym c x := rfl

@[simp]
theorem biquadCdfSymOrderIso_symm_apply (p : Set.Ioo (1 - biquadCdfUpper c) (biquadCdfUpper c)) :
    (biquadCdfSymOrderIso c).symm p = biquadCdfSymInv c p.1 := rfl

@[simp]
theorem coe_biquadErfSymOrderIso_apply (x : ℝ) :
    (biquadErfSymOrderIso c x : ℝ) = biquadErfSym c x := rfl

@[simp]
theorem biquadErfSymOrderIso_symm_apply (y : Set.Ioo (-biquadErfUpper c) (biquadErfUpper c)) :
    (biquadErfSymOrderIso c).symm y = biquadErfSymInv c y.1 := rfl

end ClosedFormInverse

/-! ### Explicit Paper Parameterization Inverses and Round-Trips -/

section ConcreteInverses

/-- Explicit closed-form inverse of `phiSimple` on $[1/2, 1)$. -/
noncomputable def phiSimpleInv (p : ℝ) : ℝ :=
  biquadCdfApproxInv coeffsPhiSimple p

/-- Explicit closed-form symmetric full-line inverse of `phiSimpleSym` on $(0, 1)$. -/
noncomputable def phiSimpleSymInv (p : ℝ) : ℝ :=
  biquadCdfSymInv coeffsPhiSimple p

/-- Explicit closed-form inverse of `phi127` on
$[1/2, \mathrm{biquadCdfUpper}(\mathrm{coeffsPhi127}))$. -/
noncomputable def phi127Inv (p : ℝ) : ℝ :=
  biquadCdfApproxInv coeffsPhi127 p

/-- Explicit closed-form inverse of `phi735` on $[1/2, 1)$. -/
noncomputable def phi735Inv (p : ℝ) : ℝ :=
  biquadCdfApproxInv coeffsPhi735 p

/-- Explicit closed-form inverse of `erf147` on $[0, 1)$. -/
noncomputable def erf147Inv (y : ℝ) : ℝ :=
  biquadErfApproxInv coeffsErf147 y

/-- Explicit closed-form inverse of `erfSimple` on $[0, 1)$. -/
noncomputable def erfSimpleInv (y : ℝ) : ℝ :=
  biquadErfApproxInv coeffsErfSimple y

/-- Defining formula for `phiSimpleInv`. -/
theorem phiSimpleInv_def (p : ℝ) :
    phiSimpleInv p = biquadCdfApproxInv coeffsPhiSimple p := rfl

/-- Defining formula for `phiSimpleSymInv`. -/
theorem phiSimpleSymInv_def (p : ℝ) :
    phiSimpleSymInv p = biquadCdfSymInv coeffsPhiSimple p := rfl

/-- Defining formula for `phi127Inv`. -/
theorem phi127Inv_def (p : ℝ) :
    phi127Inv p = biquadCdfApproxInv coeffsPhi127 p := rfl

/-- Defining formula for `phi735Inv`. -/
theorem phi735Inv_def (p : ℝ) :
    phi735Inv p = biquadCdfApproxInv coeffsPhi735 p := rfl

/-- Defining formula for `erf147Inv`. -/
theorem erf147Inv_def (y : ℝ) :
    erf147Inv y = biquadErfApproxInv coeffsErf147 y := rfl

/-- Defining formula for `erfSimpleInv`. -/
theorem erfSimpleInv_def (y : ℝ) :
    erfSimpleInv y = biquadErfApproxInv coeffsErfSimple y := rfl

/-- Explicit closed-form formula for `phiSimpleInv p`: solves the quadratic equation in $x^2$
with $v = -\ln(1 - (2p - 1)^2) = -\ln(4p(1-p))$ and $b_2 = 0$. -/
theorem phiSimpleInv_eq (p : ℝ) :
    phiSimpleInv p =
      let v := -Real.log (1 - (2 * p - 1) ^ 2)
      let B := 2 * v - 17
      Real.sqrt ((B + Real.sqrt (B ^ 2 + 4 * (26.694 * v))) / 2) := by
  simp only [phiSimpleInv, biquadCdfApproxInv_def, biquadErfApproxInv_def, biquadExponentInv_def,
    coeffsPhiSimple_def, zero_mul, sub_zero]
  norm_num

/-- Upper range endpoint of `phiSimple` equals `1`. -/
@[simp]
theorem biquadCdfUpper_coeffsPhiSimple : biquadCdfUpper coeffsPhiSimple = 1 := by
  simp [biquadCdfUpper_def, biquadErfUpper_def, coeffsPhiSimple_def]
  norm_num

/-- Upper range endpoint of `phi735` equals `1`. -/
@[simp]
theorem biquadCdfUpper_coeffsPhi735 : biquadCdfUpper coeffsPhi735 = 1 := by
  simp [biquadCdfUpper_def, biquadErfUpper_def, coeffsPhi735_def]
  norm_num

/-- Upper range endpoint of `erf147` equals `1`. -/
@[simp]
theorem biquadErfUpper_coeffsErf147 : biquadErfUpper coeffsErf147 = 1 := by
  simp [biquadErfUpper_def, coeffsErf147_def]

/-- Upper range endpoint of `erfSimple` equals `1`. -/
@[simp]
theorem biquadErfUpper_coeffsErfSimple : biquadErfUpper coeffsErfSimple = 1 := by
  simp [biquadErfUpper_def, coeffsErfSimple_def]

/-- Full-line `OrderIso` between `ℝ` and `(0, 1)` induced by `phiSimpleSym`. -/
noncomputable def phiSimpleSymOrderIso : ℝ ≃o Set.Ioo (0 : ℝ) 1 :=
  (biquadCdfSymOrderIso coeffsPhiSimple).trans
    (Set.orderIsoOfEq _ _ (by simp [biquadCdfUpper_coeffsPhiSimple]))

@[simp]
theorem coe_phiSimpleSymOrderIso_apply (x : ℝ) :
    (phiSimpleSymOrderIso x : ℝ) = phiSimpleSym x := rfl

@[simp]
theorem phiSimpleSymOrderIso_symm_apply (p : Set.Ioo (0 : ℝ) 1) :
    phiSimpleSymOrderIso.symm p = phiSimpleSymInv p.1 := rfl

/-- Explicit inverse round-trip for `phiSimple`:
`phiSimple (phiSimpleInv p) = p` for `p ∈ [1/2, 1)`, and
`phiSimpleInv (phiSimple x) = x` for `x ≥ 0`. -/
theorem phiSimple_inv_roundtrip :
    (∀ p ∈ Set.Ico (1 / 2 : ℝ) 1, phiSimple (phiSimpleInv p) = p) ∧
    (∀ x ≥ (0 : ℝ), phiSimpleInv (phiSimple x) = x) := by
  refine ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · have hp' : p ∈ Set.Ico (1 / 2 : ℝ) (biquadCdfUpper coeffsPhiSimple) := by
      simpa [biquadCdfUpper_coeffsPhiSimple] using hp
    exact biquadCdfApprox_biquadCdfApproxInv coeffsPhiSimple hp'
  · exact biquadCdfApproxInv_biquadCdfApprox coeffsPhiSimple hx

/-- Full-line symmetric inverse round-trip for `phiSimpleSym`:
`phiSimpleSym (phiSimpleSymInv p) = p` for `p ∈ (0, 1)` and
`phiSimpleSymInv (phiSimpleSym x) = x` for all `x ∈ ℝ`. -/
theorem phiSimpleSym_inv_roundtrip :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, phiSimpleSym (phiSimpleSymInv p) = p) ∧
    (∀ x : ℝ, phiSimpleSymInv (phiSimpleSym x) = x) := by
  refine ⟨fun p hp ↦ ?_, fun x ↦ biquadCdfSymInv_biquadCdfSym coeffsPhiSimple x⟩
  have hp' : p ∈ Set.Ioo (1 - biquadCdfUpper coeffsPhiSimple) (biquadCdfUpper coeffsPhiSimple) := by
    simpa [biquadCdfUpper_coeffsPhiSimple, show (1 - 1 : ℝ) = 0 by norm_num] using hp
  exact biquadCdfSym_biquadCdfSymInv coeffsPhiSimple hp'

/-- Explicit inverse round-trip for `phi127`. -/
theorem phi127_inv_roundtrip :
    (∀ p ∈ Set.Ico (1 / 2 : ℝ) (biquadCdfUpper coeffsPhi127), phi127 (phi127Inv p) = p) ∧
    (∀ x ≥ (0 : ℝ), phi127Inv (phi127 x) = x) :=
  ⟨fun _ hp ↦ biquadCdfApprox_biquadCdfApproxInv coeffsPhi127 hp,
   fun _ hx ↦ biquadCdfApproxInv_biquadCdfApprox coeffsPhi127 hx⟩

/-- Explicit inverse round-trip for `phi735`. -/
theorem phi735_inv_roundtrip :
    (∀ p ∈ Set.Ico (1 / 2 : ℝ) 1, phi735 (phi735Inv p) = p) ∧
    (∀ x ≥ (0 : ℝ), phi735Inv (phi735 x) = x) := by
  refine ⟨fun p hp ↦ ?_, fun x hx ↦ biquadCdfApproxInv_biquadCdfApprox coeffsPhi735 hx⟩
  have hp' : p ∈ Set.Ico (1 / 2 : ℝ) (biquadCdfUpper coeffsPhi735) := by
    simpa [biquadCdfUpper_coeffsPhi735] using hp
  exact biquadCdfApprox_biquadCdfApproxInv coeffsPhi735 hp'

/-- Explicit inverse round-trip for `erf147`. -/
theorem erf147_inv_roundtrip :
    (∀ y ∈ Set.Ico (0 : ℝ) 1, erf147 (erf147Inv y) = y) ∧
    (∀ x ≥ (0 : ℝ), erf147Inv (erf147 x) = x) := by
  refine ⟨fun y hy ↦ ?_, fun x hx ↦ biquadErfApproxInv_biquadErfApprox coeffsErf147 hx⟩
  have hy' : y ∈ Set.Ico (0 : ℝ) (biquadErfUpper coeffsErf147) := by
    simpa [biquadErfUpper_coeffsErf147] using hy
  exact biquadErfApprox_biquadErfApproxInv coeffsErf147 hy'

/-- Explicit inverse round-trip for `erfSimple`. -/
theorem erfSimple_inv_roundtrip :
    (∀ y ∈ Set.Ico (0 : ℝ) 1, erfSimple (erfSimpleInv y) = y) ∧
    (∀ x ≥ (0 : ℝ), erfSimpleInv (erfSimple x) = x) := by
  refine ⟨fun y hy ↦ ?_, fun x hx ↦ biquadErfApproxInv_biquadErfApprox coeffsErfSimple hx⟩
  have hy' : y ∈ Set.Ico (0 : ℝ) (biquadErfUpper coeffsErfSimple) := by
    simpa [biquadErfUpper_coeffsErfSimple] using hy
  exact biquadErfApprox_biquadErfApproxInv coeffsErfSimple hy'

end ConcreteInverses

end Papers.arxiv_1211_6403

end
