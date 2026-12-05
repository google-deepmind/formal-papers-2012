module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Önder Gökmen Yıldız, Murat Tosun, Sıddıka
   Özkaldı Karakuş, "A note on inextensible flows of curves in E^n", arXiv:1207.1543 (v1),
   https://arxiv.org/abs/1207.1543. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1207_1543.CurvatureEvolution

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Discrepancy Counterexamples and Non-Vacuity Witnesses (`arXiv:1207.1543v1`)

This module constructs genuine differential-geometric witnesses under standard Lean axioms:

1. **Expanding circle in $E^2$ (`expandingCircleCurve`)**: a $C^\infty$, regular,
   non-degenerate curve flow on $[0, 1] \times [0, 1)$ satisfying
   $\partial_t v = \partial_u f_0 - f_1 v k_0$ everywhere while $\partial_t v = e^t \neq 0$,
   refuting the literal "if and only if" of Lemma 3.3 (`main.tex`, lines 241–252) in
   `lemma3_3_literal_iff_false`.
2. **Rotating double helix in $E^4$ (`rotatingHelix4Curve`)**: a $C^\infty$, unit-speed,
   inextensible, non-degenerate curve flow ($k_0 = \frac{17}{5}$, $k_1 = \frac{252}{85}$,
   $k_2 = \frac{50}{17}$) jointly satisfying every hypothesis of the formalization
   (`nonvacuous_rotatingHelix4`) and, via its interior shift onto $[0, 1] \times [0, 1)$,
   explicitly refuting the unamended statement and proof formulas of Theorem 3.6 equations 1–3
   (`main.tex`, lines 460–467, 519–522, 559–560, and 564–565) in:
   - `theorem3_6_eq1_statement_false`,
   - `theorem3_6_eq1_proof_false`,
   - `theorem3_6_eq2_false`,
   - `theorem3_6_eq3_statement_false`,
   - `theorem3_6_eq3_proof_false`.

## Main declarations

- `Papers.arxiv_1207_1543.expandingCircleCurve`: expanding circle in $E^2$.
- `Papers.arxiv_1207_1543.lemma3_3_literal_iff_false`: disproof of the literal "if and only if"
  of Lemma 3.3.
- `Papers.arxiv_1207_1543.rotatingHelix4Curve`: unit-speed rotating double helix in $E^4$.
- `Papers.arxiv_1207_1543.nonvacuous_rotatingHelix4`: joint intended-domain non-vacuity witness.
- `Papers.arxiv_1207_1543.theorem3_6_eq1_statement_false`,
  `Papers.arxiv_1207_1543.theorem3_6_eq1_proof_false`,
  `Papers.arxiv_1207_1543.theorem3_6_eq2_false`,
  `Papers.arxiv_1207_1543.theorem3_6_eq3_statement_false`,
  `Papers.arxiv_1207_1543.theorem3_6_eq3_proof_false`: disproofs of the unamended Theorem 3.6
  equations 1–3.

## Source correspondence

- `arXiv:1207.1543v1` (`main.tex`), Section 3 (`Lemma 3.3`, lines 241–252; `Theorem 3.6`,
  lines 451–575).
-/

public section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_1207_1543

section ExpandingCircleCounterexample

/-- Expanding circle flow $\alpha(u, t) = e^t(\cos u, \sin u)$ in $E^2$. -/
noncomputable def expandingCircleCurve (u t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.exp t * Real.cos u, Real.exp t * Real.sin u]

/-- Orthonormal Frenet frame along `expandingCircleCurve`: $V_0 = (-\sin u, \cos u)$ and
$V_1 = (-\cos u, -\sin u)$. -/
noncomputable def expandingCircleFrame (i : Fin 2) (u _ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  match i with
  | 0 => !₂[-Real.sin u, Real.cos u]
  | 1 => !₂[-Real.cos u, -Real.sin u]

/-- Curvature function of `expandingCircleCurve`: $k_0(u, t) = e^{-t}$ and $k_m = 0$ for
$m \ge 1$. -/
noncomputable def expandingCircleCurv (m : ℕ) (_ t : ℝ) : ℝ :=
  if m = 0 then Real.exp (-t) else 0

/-- Flow coefficients of `expandingCircleCurve`: $f_0 = 0$ and $f_1 = -e^t$. -/
noncomputable def expandingCircleCoeff (i : Fin 2) (_ t : ℝ) : ℝ :=
  if i.val = 0 then 0 else -Real.exp t

private lemma toLp_comp_hasDerivAt {n : ℕ} {g g' : ℝ → Fin n → ℝ} {s : ℝ}
    (hg : ∀ i : Fin n, HasDerivAt (fun x ↦ g x i) (g' s i) s) :
    HasDerivAt (fun x ↦ WithLp.toLp 2 (g x)) (WithLp.toLp 2 (g' s)) s := by
  let e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  exact e.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pi.mpr hg)

private lemma toLp_comp_contDiff {n : ℕ} {g : ℝ × ℝ → Fin n → ℝ}
    (hg : ∀ i : Fin n, ContDiff ℝ ⊤ fun p ↦ g p i) :
    ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ WithLp.toLp 2 (g p) := by
  let e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  exact e.contDiff.comp (contDiff_pi.mpr hg)

private lemma contDiff_expandingCircleCurve :
    ContDiff ℝ ⊤ (Function.uncurry expandingCircleCurve) := by
  refine toLp_comp_contDiff (n := 2)
    (g := fun p ↦ ![Real.exp p.2 * Real.cos p.1, Real.exp p.2 * Real.sin p.1]) fun i ↦ ?_
  fin_cases i
  · exact (Real.contDiff_exp.comp contDiff_snd).mul (Real.contDiff_cos.comp contDiff_fst)
  · exact (Real.contDiff_exp.comp contDiff_snd).mul (Real.contDiff_sin.comp contDiff_fst)

private lemma contDiff_expandingCircleFrame (i : Fin 2) :
    ContDiff ℝ ⊤ (Function.uncurry (expandingCircleFrame i)) := by
  fin_cases i
  · refine toLp_comp_contDiff (n := 2)
      (g := fun p ↦ ![-Real.sin p.1, Real.cos p.1]) fun j ↦ ?_
    fin_cases j
    · exact (Real.contDiff_sin.comp contDiff_fst).neg
    · exact Real.contDiff_cos.comp contDiff_fst
  · refine toLp_comp_contDiff (n := 2)
      (g := fun p ↦ ![-Real.cos p.1, -Real.sin p.1]) fun j ↦ ?_
    fin_cases j
    · exact (Real.contDiff_cos.comp contDiff_fst).neg
    · exact (Real.contDiff_sin.comp contDiff_fst).neg

private lemma hasDerivAt_expandingCircleCurve_u (u t : ℝ) :
    HasDerivAt (fun u' ↦ expandingCircleCurve u' t)
      (Real.exp t • expandingCircleFrame 0 u t) u := by
  have hd : HasDerivAt (fun u' ↦ expandingCircleCurve u' t)
      (!₂[Real.exp t * (-Real.sin u), Real.exp t * Real.cos u]) u := by
    refine toLp_comp_hasDerivAt (n := 2)
      (g := fun u' ↦ ![Real.exp t * Real.cos u', Real.exp t * Real.sin u'])
      (g' := fun x ↦ ![Real.exp t * (-Real.sin x), Real.exp t * Real.cos x]) fun j ↦ ?_
    fin_cases j
    · exact (Real.hasDerivAt_cos u).const_mul (Real.exp t)
    · exact (Real.hasDerivAt_sin u).const_mul (Real.exp t)
  refine hd.congr_deriv ?_
  ext j
  fin_cases j <;> simp [expandingCircleFrame]

private lemma norm_expandingCircleFrame_zero (u t : ℝ) :
    ‖expandingCircleFrame 0 u t‖ = 1 := by
  rw [norm_euclidean_eq_sqrt_inner, inner_euclidean_eq_sum, Fin.sum_univ_two]
  simp only [expandingCircleFrame, PiLp.toLp_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hid : (-Real.sin u) * (-Real.sin u) + Real.cos u * Real.cos u = 1 := by
    linear_combination Real.sin_sq_add_cos_sq u
  rw [hid, Real.sqrt_one]

private lemma curveSpeed_expandingCircleCurve (u t : ℝ) :
    curveSpeed expandingCircleCurve u t = Real.exp t := by
  rw [curveSpeed_def, partialU_def, (hasDerivAt_expandingCircleCurve_u u t).deriv, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos t).le, norm_expandingCircleFrame_zero, mul_one]

private lemma orthonormal_expandingCircleFrame (u t : ℝ) :
    Orthonormal ℝ (fun i : Fin 2 ↦ expandingCircleFrame i u t) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_euclidean_eq_sum, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [expandingCircleFrame]
  · linear_combination Real.sin_sq_add_cos_sq u
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq u

private lemma reparamFrenet_expandingCircle :
    IsReparamFrenetFrameOn expandingCircleCurve expandingCircleFrame expandingCircleCurv
      (Set.Icc 0 1) (Set.Ico 0 1) := by
  refine ⟨fun u _ t _ ↦ orthonormal_expandingCircleFrame u t, fun _ u _ t _ ↦ ?_,
    fun i u _ t _ ↦ ?_, fun m _ _ _ _ hm ↦ ?_⟩
  · rw [partialU_def, (hasDerivAt_expandingCircleCurve_u u t).deriv,
      curveSpeed_expandingCircleCurve u t]
    rfl
  · rw [curveSpeed_expandingCircleCurve u t]
    have hexp : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    fin_cases i
    · have hd : HasDerivAt (fun u' ↦ expandingCircleFrame 0 u' t)
          (!₂[-Real.cos u, -Real.sin u]) u := by
        refine toLp_comp_hasDerivAt (n := 2)
          (g := fun u' ↦ ![-Real.sin u', Real.cos u'])
          (g' := fun x ↦ ![-Real.cos x, -Real.sin x]) fun j ↦ ?_
        fin_cases j
        · exact (Real.hasDerivAt_sin u).neg
        · exact Real.hasDerivAt_cos u
      refine hd.congr_deriv ?_
      rw [Fin.sum_univ_two]
      ext j
      fin_cases j <;> simp [expandingCircleFrame, expandingCircleCurv]
      · linear_combination -(Real.cos u) * hexp
      · linear_combination -(Real.sin u) * hexp
    · have hd : HasDerivAt (fun u' ↦ expandingCircleFrame 1 u' t)
          (!₂[Real.sin u, -Real.cos u]) u := by
        refine toLp_comp_hasDerivAt (n := 2)
          (g := fun u' ↦ ![-Real.cos u', -Real.sin u'])
          (g' := fun x ↦ ![Real.sin x, -Real.cos x]) fun j ↦ ?_
        fin_cases j
        · exact ((Real.hasDerivAt_cos u).neg).congr_deriv (by simp)
        · exact (Real.hasDerivAt_sin u).neg
      refine hd.congr_deriv ?_
      rw [Fin.sum_univ_two]
      ext j
      fin_cases j <;> simp [expandingCircleFrame, expandingCircleCurv]
      · linear_combination -(Real.sin u) * hexp
      · linear_combination -(Real.cos u) * hexp
  · simp [expandingCircleCurv, show m ≠ 0 by omega]

private lemma flowDecomposition_expandingCircle :
    IsCurveFlowDecomposition expandingCircleCurve expandingCircleFrame expandingCircleCoeff
      (Set.Icc 0 1) (Set.Ico 0 1) := by
  intro u _ t _
  have hd : HasDerivAt (fun t' ↦ expandingCircleCurve u t')
      (!₂[Real.exp t * Real.cos u, Real.exp t * Real.sin u]) t := by
    refine toLp_comp_hasDerivAt (n := 2)
      (g := fun t' ↦ ![Real.exp t' * Real.cos u, Real.exp t' * Real.sin u])
      (g' := fun x ↦ ![Real.exp x * Real.cos u, Real.exp x * Real.sin u]) fun j ↦ ?_
    fin_cases j
    · exact (Real.hasDerivAt_exp t).mul_const (Real.cos u)
    · exact (Real.hasDerivAt_exp t).mul_const (Real.sin u)
  rw [partialT_def, hd.deriv, Fin.sum_univ_two]
  ext j
  fin_cases j <;> simp [expandingCircleFrame, expandingCircleCoeff]

/-- **Counterexample refuting the literal equivalence between inextensibility and speed evolution**:
even for a $C^\infty$, everywhere-regular, non-degenerate reparametrized Frenet curve flow on
$[0, 1] \times [0, 1)$, the identity $\partial_t v = \partial_u f_0 - f_1 v k_0$ holds
identically for the expanding circle $\alpha(u, t) = e^t(\cos u, \sin u)$, yet
$\partial_t v(u, t) = e^t \neq 0$, so the flow is not inextensible. (The sharp equivalence is
$\partial_t v = 0 \iff \partial_u f_0 = f_1 v k_0$, proved in `isInextensibleFlow_iff_partialU_eq`.)
-/
theorem lemma3_3_literal_iff_false :
    ¬ (∀ {n : ℕ} (_hn : 2 ≤ n) {l w : ℝ} (_hl : 0 < l) (_hw : 0 < w)
        {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
        {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
        {k : ℕ → ℝ → ℝ → ℝ} {f : Fin n → ℝ → ℝ → ℝ},
        ContDiff ℝ ⊤ (Function.uncurry α) →
        (∀ i : Fin n, ContDiff ℝ ⊤ (Function.uncurry (V i))) →
        (∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w, 0 < curveSpeed α u t) →
        IsReparamFrenetFrameOn α V k (Set.Icc 0 l) (Set.Ico 0 w) →
        (∀ t ∈ Set.Ico 0 w, IsNonDegenerateCurveOn (fun m u ↦ k m u t) n (Set.Icc 0 l)) →
        IsCurveFlowDecomposition α V f (Set.Icc 0 l) (Set.Ico 0 w) →
        (IsInextensibleFlow α (Set.Icc 0 l) (Set.Ico 0 w) ↔
          ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w,
            partialT (curveSpeed α) u t =
              partialU (f ⟨0, by omega⟩) u t -
                f ⟨1, by omega⟩ u t * curveSpeed α u t * k 0 u t)) := by
  intro H
  have hiff := H (n := 2) le_rfl (l := 1) (w := 1) one_pos one_pos
    (α := expandingCircleCurve) (V := expandingCircleFrame)
    (k := expandingCircleCurv) (f := expandingCircleCoeff)
    contDiff_expandingCircleCurve contDiff_expandingCircleFrame
    (fun u _ t _ ↦ by rw [curveSpeed_expandingCircleCurve]; exact Real.exp_pos t)
    reparamFrenet_expandingCircle
    (fun t _ m hm u _ ↦ by
      have hm0 : m = 0 := by omega
      subst hm0
      simp [expandingCircleCurv, (Real.exp_pos (-t)).ne'])
    flowDecomposition_expandingCircle
  have hrhs : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1,
      partialT (curveSpeed expandingCircleCurve) u t =
        partialU (expandingCircleCoeff 0) u t -
          expandingCircleCoeff 1 u t * curveSpeed expandingCircleCurve u t *
            expandingCircleCurv 0 u t := by
    intro u _ t _
    have hdt : partialT (curveSpeed expandingCircleCurve) u t = Real.exp t := by
      have heq : (fun t' ↦ curveSpeed expandingCircleCurve u t') = fun t' ↦ Real.exp t' := by
        ext t'
        exact curveSpeed_expandingCircleCurve u t'
      rw [partialT_def, heq, (Real.hasDerivAt_exp t).deriv]
    have hdu : partialU (expandingCircleCoeff 0) u t = 0 := by
      have heq : (fun u' ↦ expandingCircleCoeff 0 u' t) = fun _ ↦ (0 : ℝ) := rfl
      rw [partialU_def, heq, deriv_const]
    have hexp : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hdt, hdu, curveSpeed_expandingCircleCurve u t]
    simp only [expandingCircleCoeff, expandingCircleCurv, ↓reduceIte, Fin.val_one, one_ne_zero]
    linear_combination -Real.exp t * hexp
  have hinext := hiff.mpr hrhs
  have h00 := hinext 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_lt_one⟩
  have hdt0 : partialT (curveSpeed expandingCircleCurve) 0 0 = 1 := by
    have heq : (fun t' ↦ curveSpeed expandingCircleCurve 0 t') = fun t' ↦ Real.exp t' := by
      ext t'
      exact curveSpeed_expandingCircleCurve 0 t'
    rw [partialT_def, heq, (Real.hasDerivAt_exp 0).deriv, Real.exp_zero]
  rw [hdt0] at h00
  norm_num at h00

end ExpandingCircleCounterexample

section RotatingHelix4Witness

/-- Base unit-speed non-degenerate helix in $E^4$:
$$\gamma(s) = \left(\frac{3}{25}\cos(5s),\ \frac{3}{25}\sin(5s),\
  \frac{2}{5}\cos(2s),\ \frac{2}{5}\sin(2s)\right).$$ -/
noncomputable def helix4Base (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(3 / 25 : ℝ) * Real.cos (5 * s), (3 / 25 : ℝ) * Real.sin (5 * s),
    (2 / 5 : ℝ) * Real.cos (2 * s), (2 / 5 : ℝ) * Real.sin (2 * s)]

/-- Base moving Frenet frame $\{V_0, V_1, V_2, V_3\}$ along `helix4Base`. -/
noncomputable def helix4BaseFrame (i : Fin 4) (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  match i with
  | 0 => !₂[-(3 / 5 : ℝ) * Real.sin (5 * s), (3 / 5 : ℝ) * Real.cos (5 * s),
      -(4 / 5 : ℝ) * Real.sin (2 * s), (4 / 5 : ℝ) * Real.cos (2 * s)]
  | 1 => !₂[-(15 / 17 : ℝ) * Real.cos (5 * s), -(15 / 17 : ℝ) * Real.sin (5 * s),
      -(8 / 17 : ℝ) * Real.cos (2 * s), -(8 / 17 : ℝ) * Real.sin (2 * s)]
  | 2 => !₂[(4 / 5 : ℝ) * Real.sin (5 * s), -(4 / 5 : ℝ) * Real.cos (5 * s),
      -(3 / 5 : ℝ) * Real.sin (2 * s), (3 / 5 : ℝ) * Real.cos (2 * s)]
  | 3 => !₂[(8 / 17 : ℝ) * Real.cos (5 * s), (8 / 17 : ℝ) * Real.sin (5 * s),
      -(15 / 17 : ℝ) * Real.cos (2 * s), -(15 / 17 : ℝ) * Real.sin (2 * s)]

/-- Orthogonal plane-mixing rotation $Q(t) \in \mathrm{SO}(4)$:
$(x_0, x_1, x_2, x_3) \mapsto (\cos t\cdot x_0 - \sin t\cdot x_2,\
\cos t\cdot x_1 - \sin t\cdot x_3,\ \sin t\cdot x_0 + \cos t\cdot x_2,\
\sin t\cdot x_1 + \cos t\cdot x_3)$. -/
noncomputable def rot4 (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos t * x 0 - Real.sin t * x 2, Real.cos t * x 1 - Real.sin t * x 3,
    Real.sin t * x 0 + Real.cos t * x 2, Real.sin t * x 1 + Real.cos t * x 3]

/-- Skew-symmetric generator $J(x_0, x_1, x_2, x_3) = (-x_2, -x_3, x_0, x_1)$ of `rot4`. -/
noncomputable def rot4Generator (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-x 2, -x 3, x 0, x 1]

/-- Isometrically rotating unit-speed double helix $\alpha(s, t) = Q(t)\gamma(s)$ in $E^4$. -/
noncomputable def rotatingHelix4Curve (s t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  rot4 t (helix4Base s)

/-- Moving Frenet frame $V_i(s, t) = Q(t) V_i(s)$ along `rotatingHelix4Curve`. -/
noncomputable def rotatingHelix4Frame (i : Fin 4) (s t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  rot4 t (helix4BaseFrame i s)

/-- Constant nonzero curvatures $k_0 = \frac{17}{5}$, $k_1 = \frac{252}{85}$, $k_2 = \frac{50}{17}$
of `rotatingHelix4Curve` ($k_m = 0$ for $m \ge 3$). -/
noncomputable def rotatingHelix4Curv (m : ℕ) (_ _ : ℝ) : ℝ :=
  match m with
  | 0 => 17 / 5
  | 1 => 252 / 85
  | 2 => 50 / 17
  | _ => 0

/-- Scalar flow speed coefficients $f_i(s, t) = \langle J \gamma(s), V_i(s) \rangle$ of
`rotatingHelix4Curve`. -/
noncomputable def rotatingHelix4Coeff (i : Fin 4) (s _ : ℝ) : ℝ :=
  ⟪rot4Generator (helix4Base s), helix4BaseFrame i s⟫

private lemma rot4_smul (t c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    rot4 t (c • x) = c • rot4 t x := by
  ext i
  fin_cases i <;> simp [rot4] <;> ring

private lemma rot4_add (t : ℝ) (x y : EuclideanSpace ℝ (Fin 4)) :
    rot4 t (x + y) = rot4 t x + rot4 t y := by
  ext i
  fin_cases i <;> simp [rot4] <;> ring

private lemma inner_rot4 (t : ℝ) (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪rot4 t x, rot4 t y⟫ = ⟪x, y⟫ := by
  rw [inner_euclidean_eq_sum, inner_euclidean_eq_sum, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [rot4]
  dsimp
  linear_combination
    (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) * Real.cos_sq_add_sin_sq t

private lemma norm_rot4 (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖rot4 t x‖ = ‖x‖ := by
  rw [norm_euclidean_eq_sqrt_inner, norm_euclidean_eq_sqrt_inner, inner_rot4]

private lemma hasDerivAt_rot4_s {g : ℝ → EuclideanSpace ℝ (Fin 4)} {g' : EuclideanSpace ℝ (Fin 4)}
    {t s : ℝ} (hg : HasDerivAt g g' s) :
    HasDerivAt (fun s' ↦ rot4 t (g s')) (rot4 t g') s := by
  let proj : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    fun j ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) j
  have hcoord : ∀ j : Fin 4, HasDerivAt (fun s' ↦ g s' j) (g' j) s := fun j ↦
    (proj j).hasFDerivAt.comp_hasDerivAt s hg
  refine toLp_comp_hasDerivAt (n := 4)
    (g := fun s' ↦ ![Real.cos t * g s' 0 - Real.sin t * g s' 2,
      Real.cos t * g s' 1 - Real.sin t * g s' 3,
      Real.sin t * g s' 0 + Real.cos t * g s' 2,
      Real.sin t * g s' 1 + Real.cos t * g s' 3])
    (g' := fun _ ↦ ![Real.cos t * g' 0 - Real.sin t * g' 2,
      Real.cos t * g' 1 - Real.sin t * g' 3,
      Real.sin t * g' 0 + Real.cos t * g' 2,
      Real.sin t * g' 1 + Real.cos t * g' 3]) fun j ↦ ?_
  fin_cases j
  · exact ((hcoord 0).const_mul (Real.cos t)).sub ((hcoord 2).const_mul (Real.sin t))
  · exact ((hcoord 1).const_mul (Real.cos t)).sub ((hcoord 3).const_mul (Real.sin t))
  · exact ((hcoord 0).const_mul (Real.sin t)).add ((hcoord 2).const_mul (Real.cos t))
  · exact ((hcoord 1).const_mul (Real.sin t)).add ((hcoord 3).const_mul (Real.cos t))

private lemma hasDerivAt_rot4_t (x : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    HasDerivAt (fun t' ↦ rot4 t' x) (rot4 t (rot4Generator x)) t := by
  have hd : HasDerivAt (fun t' ↦ rot4 t' x)
      (!₂[(-Real.sin t) * x 0 - Real.cos t * x 2, (-Real.sin t) * x 1 - Real.cos t * x 3,
        Real.cos t * x 0 + (-Real.sin t) * x 2, Real.cos t * x 1 + (-Real.sin t) * x 3]) t := by
    refine toLp_comp_hasDerivAt (n := 4)
      (g := fun t' ↦ ![Real.cos t' * x 0 - Real.sin t' * x 2,
        Real.cos t' * x 1 - Real.sin t' * x 3,
        Real.sin t' * x 0 + Real.cos t' * x 2,
        Real.sin t' * x 1 + Real.cos t' * x 3])
      (g' := fun t' ↦ ![(-Real.sin t') * x 0 - Real.cos t' * x 2,
        (-Real.sin t') * x 1 - Real.cos t' * x 3,
        Real.cos t' * x 0 + (-Real.sin t') * x 2,
        Real.cos t' * x 1 + (-Real.sin t') * x 3]) fun j ↦ ?_
    fin_cases j
    · exact ((Real.hasDerivAt_cos t).mul_const (x 0)).sub ((Real.hasDerivAt_sin t).mul_const (x 2))
    · exact ((Real.hasDerivAt_cos t).mul_const (x 1)).sub ((Real.hasDerivAt_sin t).mul_const (x 3))
    · exact ((Real.hasDerivAt_sin t).mul_const (x 0)).add ((Real.hasDerivAt_cos t).mul_const (x 2))
    · exact ((Real.hasDerivAt_sin t).mul_const (x 1)).add ((Real.hasDerivAt_cos t).mul_const (x 3))
  refine hd.congr_deriv ?_
  ext j
  fin_cases j <;> simp [rot4, rot4Generator] <;> ring

private lemma contDiff_rot4_apply {g : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hg : ∀ j : Fin 4, ContDiff ℝ ⊤ fun s ↦ g s j) :
    ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ rot4 p.2 (g p.1) := by
  refine toLp_comp_contDiff (n := 4)
    (g := fun p ↦ ![Real.cos p.2 * g p.1 0 - Real.sin p.2 * g p.1 2,
      Real.cos p.2 * g p.1 1 - Real.sin p.2 * g p.1 3,
      Real.sin p.2 * g p.1 0 + Real.cos p.2 * g p.1 2,
      Real.sin p.2 * g p.1 1 + Real.cos p.2 * g p.1 3]) fun j ↦ ?_
  fin_cases j
  · exact ((Real.contDiff_cos.comp contDiff_snd).mul ((hg 0).comp contDiff_fst)).sub
      ((Real.contDiff_sin.comp contDiff_snd).mul ((hg 2).comp contDiff_fst))
  · exact ((Real.contDiff_cos.comp contDiff_snd).mul ((hg 1).comp contDiff_fst)).sub
      ((Real.contDiff_sin.comp contDiff_snd).mul ((hg 3).comp contDiff_fst))
  · exact ((Real.contDiff_sin.comp contDiff_snd).mul ((hg 0).comp contDiff_fst)).add
      ((Real.contDiff_cos.comp contDiff_snd).mul ((hg 2).comp contDiff_fst))
  · exact ((Real.contDiff_sin.comp contDiff_snd).mul ((hg 1).comp contDiff_fst)).add
      ((Real.contDiff_cos.comp contDiff_snd).mul ((hg 3).comp contDiff_fst))

private lemma contDiff_rotatingHelix4Curve :
    ContDiff ℝ ⊤ (Function.uncurry rotatingHelix4Curve) := by
  refine contDiff_rot4_apply fun j ↦ ?_
  fin_cases j
  · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma contDiff_rotatingHelix4Frame (i : Fin 4) :
    ContDiff ℝ ⊤ (Function.uncurry (rotatingHelix4Frame i)) := by
  fin_cases i <;> refine contDiff_rot4_apply fun j ↦ ?_
  · fin_cases j
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · fin_cases j
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  · fin_cases j
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · fin_cases j
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma hasDerivAt_cos_mul (c s : ℝ) :
    HasDerivAt (fun s' ↦ Real.cos (c * s')) (-c * Real.sin (c * s)) s := by
  have h := (Real.hasDerivAt_cos (c * s)).comp s ((hasDerivAt_id s).const_mul c)
  refine h.congr_deriv ?_
  ring

private lemma hasDerivAt_sin_mul (c s : ℝ) :
    HasDerivAt (fun s' ↦ Real.sin (c * s')) (c * Real.cos (c * s)) s := by
  have h := (Real.hasDerivAt_sin (c * s)).comp s ((hasDerivAt_id s).const_mul c)
  refine h.congr_deriv ?_
  ring

private lemma hasDerivAt_helix4Base (s : ℝ) :
    HasDerivAt helix4Base (helix4BaseFrame 0 s) s := by
  refine (toLp_comp_hasDerivAt (n := 4)
    (g := fun s' ↦ ![(3 / 25 : ℝ) * Real.cos (5 * s'), (3 / 25 : ℝ) * Real.sin (5 * s'),
      (2 / 5 : ℝ) * Real.cos (2 * s'), (2 / 5 : ℝ) * Real.sin (2 * s')])
    (g' := fun x ↦ ![-(3 / 5 : ℝ) * Real.sin (5 * x), (3 / 5 : ℝ) * Real.cos (5 * x),
      -(4 / 5 : ℝ) * Real.sin (2 * x), (4 / 5 : ℝ) * Real.cos (2 * x)]) fun j ↦ ?_).congr_deriv
      ?_
  · fin_cases j
    · exact ((hasDerivAt_cos_mul 5 s).const_mul (3 / 25 : ℝ)).congr_deriv (by simp; ring)
    · exact ((hasDerivAt_sin_mul 5 s).const_mul (3 / 25 : ℝ)).congr_deriv (by simp; ring)
    · exact ((hasDerivAt_cos_mul 2 s).const_mul (2 / 5 : ℝ)).congr_deriv (by simp; ring)
    · exact ((hasDerivAt_sin_mul 2 s).const_mul (2 / 5 : ℝ)).congr_deriv (by simp; ring)
  · ext j
    fin_cases j <;> rfl

private lemma orthonormal_helix4BaseFrame (s : ℝ) :
    Orthonormal ℝ (fun i : Fin 4 ↦ helix4BaseFrame i s) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_euclidean_eq_sum, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [helix4BaseFrame]
  · linear_combination (9 / 25 : ℝ) * Real.sin_sq_add_cos_sq (5 * s) +
      (16 / 25 : ℝ) * Real.sin_sq_add_cos_sq (2 * s)
  · ring
  · linear_combination -(12 / 25 : ℝ) * Real.sin_sq_add_cos_sq (5 * s) +
      (12 / 25 : ℝ) * Real.sin_sq_add_cos_sq (2 * s)
  · ring
  · ring
  · linear_combination (225 / 289 : ℝ) * Real.sin_sq_add_cos_sq (5 * s) +
      (64 / 289 : ℝ) * Real.sin_sq_add_cos_sq (2 * s)
  · ring
  · linear_combination -(120 / 289 : ℝ) * Real.sin_sq_add_cos_sq (5 * s) +
      (120 / 289 : ℝ) * Real.sin_sq_add_cos_sq (2 * s)
  · linear_combination -(12 / 25 : ℝ) * Real.sin_sq_add_cos_sq (5 * s) +
      (12 / 25 : ℝ) * Real.sin_sq_add_cos_sq (2 * s)
  · ring
  · linear_combination (16 / 25 : ℝ) * Real.sin_sq_add_cos_sq (5 * s) +
      (9 / 25 : ℝ) * Real.sin_sq_add_cos_sq (2 * s)
  · ring
  · ring
  · linear_combination -(120 / 289 : ℝ) * Real.sin_sq_add_cos_sq (5 * s) +
      (120 / 289 : ℝ) * Real.sin_sq_add_cos_sq (2 * s)
  · ring
  · linear_combination (64 / 289 : ℝ) * Real.sin_sq_add_cos_sq (5 * s) +
      (225 / 289 : ℝ) * Real.sin_sq_add_cos_sq (2 * s)

private lemma hasDerivAt_helix4BaseFrame (i : Fin 4) (s : ℝ) :
    HasDerivAt (helix4BaseFrame i)
      (∑ j : Fin 4, frenetMatrix 4 (fun m ↦ rotatingHelix4Curv m s 0) i j •
        helix4BaseFrame j s) s := by
  fin_cases i
  · refine (toLp_comp_hasDerivAt (n := 4)
      (g := fun s' ↦ ![-(3 / 5 : ℝ) * Real.sin (5 * s'), (3 / 5 : ℝ) * Real.cos (5 * s'),
        -(4 / 5 : ℝ) * Real.sin (2 * s'), (4 / 5 : ℝ) * Real.cos (2 * s')])
      (g' := fun x ↦ ![-(3 : ℝ) * Real.cos (5 * x), -(3 : ℝ) * Real.sin (5 * x),
        -(8 / 5 : ℝ) * Real.cos (2 * x), -(8 / 5 : ℝ) * Real.sin (2 * x)]) fun j ↦ ?_).congr_deriv
      ?_
    · fin_cases j
      · exact ((hasDerivAt_sin_mul 5 s).const_mul (-(3 / 5 : ℝ))).congr_deriv (by simp; ring)
      · exact ((hasDerivAt_cos_mul 5 s).const_mul (3 / 5 : ℝ)).congr_deriv (by simp; ring)
      · exact ((hasDerivAt_sin_mul 2 s).const_mul (-(4 / 5 : ℝ))).congr_deriv (by simp; ring)
      · exact ((hasDerivAt_cos_mul 2 s).const_mul (4 / 5 : ℝ)).congr_deriv (by simp; ring)
    · dsimp only
      rw [frenetMatrix_action_zero (n := 4) (by omega)]
      ext j
      fin_cases j <;> simp [helix4BaseFrame, rotatingHelix4Curv] <;> ring
  · refine (toLp_comp_hasDerivAt (n := 4)
      (g := fun s' ↦ ![-(15 / 17 : ℝ) * Real.cos (5 * s'), -(15 / 17 : ℝ) * Real.sin (5 * s'),
        -(8 / 17 : ℝ) * Real.cos (2 * s'), -(8 / 17 : ℝ) * Real.sin (2 * s')])
      (g' := fun x ↦ ![(75 / 17 : ℝ) * Real.sin (5 * x), -(75 / 17 : ℝ) * Real.cos (5 * x),
        (16 / 17 : ℝ) * Real.sin (2 * x), -(16 / 17 : ℝ) * Real.cos (2 * x)])
      fun j ↦ ?_).congr_deriv
      ?_
    · fin_cases j
      · exact ((hasDerivAt_cos_mul 5 s).const_mul (-(15 / 17 : ℝ))).congr_deriv (by simp; ring)
      · exact ((hasDerivAt_sin_mul 5 s).const_mul (-(15 / 17 : ℝ))).congr_deriv (by simp; ring)
      · exact ((hasDerivAt_cos_mul 2 s).const_mul (-(8 / 17 : ℝ))).congr_deriv (by simp; ring)
      · exact ((hasDerivAt_sin_mul 2 s).const_mul (-(8 / 17 : ℝ))).congr_deriv (by simp; ring)
    · dsimp only
      rw [frenetMatrix_action_middle (n := 4) _ _ ⟨1, by decide⟩ (by decide) (by decide)]
      ext j
      fin_cases j <;> simp [helix4BaseFrame, rotatingHelix4Curv] <;> ring
  · refine (toLp_comp_hasDerivAt (n := 4)
      (g := fun s' ↦ ![(4 / 5 : ℝ) * Real.sin (5 * s'), -(4 / 5 : ℝ) * Real.cos (5 * s'),
        -(3 / 5 : ℝ) * Real.sin (2 * s'), (3 / 5 : ℝ) * Real.cos (2 * s')])
      (g' := fun x ↦ ![(4 : ℝ) * Real.cos (5 * x), (4 : ℝ) * Real.sin (5 * x),
        -(6 / 5 : ℝ) * Real.cos (2 * x), -(6 / 5 : ℝ) * Real.sin (2 * x)]) fun j ↦ ?_).congr_deriv
      ?_
    · fin_cases j
      · exact ((hasDerivAt_sin_mul 5 s).const_mul (4 / 5 : ℝ)).congr_deriv (by simp; ring)
      · exact ((hasDerivAt_cos_mul 5 s).const_mul (-(4 / 5 : ℝ))).congr_deriv (by simp; ring)
      · exact ((hasDerivAt_sin_mul 2 s).const_mul (-(3 / 5 : ℝ))).congr_deriv (by simp; ring)
      · exact ((hasDerivAt_cos_mul 2 s).const_mul (3 / 5 : ℝ)).congr_deriv (by simp; ring)
    · dsimp only
      rw [frenetMatrix_action_middle (n := 4) _ _ ⟨2, by decide⟩ (by decide) (by decide)]
      ext j
      fin_cases j <;> simp [helix4BaseFrame, rotatingHelix4Curv] <;> ring
  · refine (toLp_comp_hasDerivAt (n := 4)
      (g := fun s' ↦ ![(8 / 17 : ℝ) * Real.cos (5 * s'), (8 / 17 : ℝ) * Real.sin (5 * s'),
        -(15 / 17 : ℝ) * Real.cos (2 * s'), -(15 / 17 : ℝ) * Real.sin (2 * s')])
      (g' := fun x ↦ ![-(40 / 17 : ℝ) * Real.sin (5 * x), (40 / 17 : ℝ) * Real.cos (5 * x),
        (30 / 17 : ℝ) * Real.sin (2 * x), -(30 / 17 : ℝ) * Real.cos (2 * x)])
      fun j ↦ ?_).congr_deriv
      ?_
    · fin_cases j
      · exact ((hasDerivAt_cos_mul 5 s).const_mul (8 / 17 : ℝ)).congr_deriv (by simp; ring)
      · exact ((hasDerivAt_sin_mul 5 s).const_mul (8 / 17 : ℝ)).congr_deriv (by simp; ring)
      · exact ((hasDerivAt_cos_mul 2 s).const_mul (-(15 / 17 : ℝ))).congr_deriv (by simp; ring)
      · exact ((hasDerivAt_sin_mul 2 s).const_mul (-(15 / 17 : ℝ))).congr_deriv (by simp; ring)
    · dsimp only
      rw [frenetMatrix_action_last (n := 4) (by decide)]
      ext j
      fin_cases j <;> simp [helix4BaseFrame, rotatingHelix4Curv] <;> ring

private lemma rotatingHelix4_movingFrenet (t : ℝ) :
    IsMovingFrenetFrameOn (fun s ↦ rotatingHelix4Curve s t) (fun i s ↦ rotatingHelix4Frame i s t)
      (fun m s ↦ rotatingHelix4Curv m s t) Set.univ := by
  refine ⟨fun s _ ↦ ?_, fun _ s _ ↦ ?_, fun i s _ ↦ ?_, fun m _ _ hm ↦ ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    have horth := (orthonormal_iff_ite.mp (orthonormal_helix4BaseFrame s)) i j
    simpa only [rotatingHelix4Frame, inner_rot4] using horth
  · have hder : HasDerivAt (fun s' ↦ rotatingHelix4Curve s' t)
        (rotatingHelix4Frame 0 s t) s :=
      hasDerivAt_rot4_s (hasDerivAt_helix4Base s)
    rw [hder.deriv]
    rfl
  · have hder := hasDerivAt_rot4_s (t := t) (hasDerivAt_helix4BaseFrame i s)
    refine hder.congr_deriv ?_
    change rot4 t (∑ j : Fin 4, frenetMatrix 4 (fun m ↦ rotatingHelix4Curv m s 0) i j •
      helix4BaseFrame j s) =
      ∑ j : Fin 4, frenetMatrix 4 (fun m ↦ rotatingHelix4Curv m s t) i j •
        rotatingHelix4Frame j s t
    have hsum : ∀ (S : Finset (Fin 4)) (g : Fin 4 → EuclideanSpace ℝ (Fin 4)),
        rot4 t (∑ j ∈ S, g j) = ∑ j ∈ S, rot4 t (g j) := by
      intro S g
      induction S using Finset.induction with
      | empty => ext r; fin_cases r <;> simp [rot4]
      | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rot4_add, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rot4_smul]
    rfl
  · match m with
    | 0 | 1 | 2 => omega
    | m + 3 => rfl

private lemma rotatingHelix4_flowDecomp :
    IsCurveFlowDecomposition rotatingHelix4Curve rotatingHelix4Frame rotatingHelix4Coeff
      Set.univ Set.univ := by
  intro s _ t _
  have hT : partialT rotatingHelix4Curve s t = rot4 t (rot4Generator (helix4Base s)) :=
    (hasDerivAt_rot4_t (helix4Base s) t).deriv
  have hexp := (rotatingHelix4_movingFrenet t).eq_sum_inner_smul (Set.mem_univ s)
    (partialT rotatingHelix4Curve s t)
  rw [hexp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [hT, rotatingHelix4Frame, inner_rot4, real_inner_comm]
  rfl

private lemma rotatingHelix4_nonDegenerate (I : Set ℝ) (t : ℝ) :
    IsNonDegenerateCurveOn (fun m s ↦ rotatingHelix4Curv m s t) 4 I := by
  intro m hm _ _
  match m with
  | 0 => simp [rotatingHelix4Curv]
  | 1 => simp [rotatingHelix4Curv]
  | 2 => simp [rotatingHelix4Curv]
  | m + 3 => omega

private lemma rotatingHelix4_speed (s t : ℝ) :
    curveSpeed rotatingHelix4Curve s t = 1 :=
  curveSpeed_eq_one_of_isMovingFrenetFrameOn (by omega) (Set.mem_univ s)
    (rotatingHelix4_movingFrenet t)

private lemma rotatingHelix4_inextensible :
    IsInextensibleFlow rotatingHelix4Curve Set.univ Set.univ := by
  intro s _ t _
  have heq : (fun t' ↦ curveSpeed rotatingHelix4Curve s t') = fun _ ↦ (1 : ℝ) := by
    ext t'
    exact rotatingHelix4_speed s t'
  rw [partialT_def, heq, deriv_const]

private lemma rotatingHelix4_preservesArcLength (l : ℝ) (hl : 0 < l) :
    PreservesArcLengthVariation rotatingHelix4Curve l Set.univ :=
  (isInextensibleFlow_iff_preservesArcLengthVariation hl
    (fun _ _ _ _ ↦ contDiff_rotatingHelix4Curve.contDiffAt.of_le le_top)
    (fun s _ t _ ↦ by rw [rotatingHelix4_speed]; exact one_pos)).mp
    fun s _ t _ ↦ rotatingHelix4_inextensible s (Set.mem_univ s) t (Set.mem_univ t)

private lemma rotatingHelix4_coeff_zero_zero (i : Fin 4) :
    rotatingHelix4Coeff i 0 0 =
      match i with
      | 0 => 0
      | 1 => 126 / 425
      | 2 => 0
      | 3 => -(5 / 17) := by
  rw [rotatingHelix4Coeff, inner_euclidean_eq_sum, Fin.sum_univ_four]
  fin_cases i <;> simp [rot4Generator, helix4Base, helix4BaseFrame] <;> norm_num

private lemma hasDerivAt_rot4Gen_helix4Base (s : ℝ) :
    HasDerivAt (fun s' ↦ rot4Generator (helix4Base s'))
      (rot4Generator (helix4BaseFrame 0 s)) s := by
  have hb := hasDerivAt_helix4Base s
  let proj : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    fun j ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) j
  have hcoord : ∀ j : Fin 4, HasDerivAt (fun s' ↦ helix4Base s' j) (helix4BaseFrame 0 s j) s :=
    fun j ↦ (proj j).hasFDerivAt.comp_hasDerivAt s hb
  refine toLp_comp_hasDerivAt (n := 4)
    (g := fun s' ↦ ![-helix4Base s' 2, -helix4Base s' 3, helix4Base s' 0, helix4Base s' 1])
    (g' := fun x ↦ ![-(helix4BaseFrame 0 x 2), -(helix4BaseFrame 0 x 3),
      helix4BaseFrame 0 x 0, helix4BaseFrame 0 x 1]) fun j ↦ ?_
  fin_cases j
  · exact (hcoord 2).neg
  · exact (hcoord 3).neg
  · exact hcoord 0
  · exact hcoord 1

private lemma rotatingHelix4_partialU_coeff_zero_zero (i : Fin 4) :
    partialU (rotatingHelix4Coeff i) 0 0 =
      ⟪rot4Generator (helix4BaseFrame 0 0), helix4BaseFrame i 0⟫ +
        ⟪rot4Generator (helix4Base 0),
          ∑ j : Fin 4, frenetMatrix 4 (fun m ↦ rotatingHelix4Curv m 0 0) i j •
            helix4BaseFrame j 0⟫ := by
  have h1 := hasDerivAt_rot4Gen_helix4Base 0
  have h2 := hasDerivAt_helix4BaseFrame i 0
  have hd := h1.inner ℝ h2
  have heq : (fun s' ↦ rotatingHelix4Coeff i s' 0) =
      fun s' ↦ ⟪rot4Generator (helix4Base s'), helix4BaseFrame i s'⟫ := rfl
  rw [partialU_def, heq, hd.deriv, add_comm]

private lemma rotatingHelix4_partialU_coeff1 :
    partialU (rotatingHelix4Coeff 1) 0 0 = 0 := by
  rw [rotatingHelix4_partialU_coeff_zero_zero 1, inner_euclidean_eq_sum, inner_euclidean_eq_sum,
    Fin.sum_univ_four, Fin.sum_univ_four,
    frenetMatrix_action_middle (n := 4) _ _ 1 (by decide) (by decide)]
  simp [rot4Generator, helix4Base, helix4BaseFrame, rotatingHelix4Curv]

private lemma rotatingHelix4_partialU_coeff2 :
    partialU (rotatingHelix4Coeff 2) 0 0 = -(93 / 125) := by
  rw [rotatingHelix4_partialU_coeff_zero_zero 2, inner_euclidean_eq_sum, inner_euclidean_eq_sum,
    Fin.sum_univ_four, Fin.sum_univ_four,
    frenetMatrix_action_middle (n := 4) _ _ 2 (by decide) (by decide)]
  simp [rot4Generator, helix4Base, helix4BaseFrame, rotatingHelix4Curv]
  norm_num

private lemma rotatingHelix4_psi_eq (p j : Fin 4) (s t : ℝ) :
    frameRotationCoeff rotatingHelix4Frame p j s t =
      ⟪rot4Generator (helix4BaseFrame j s), helix4BaseFrame p s⟫ := by
  have hT : partialT (rotatingHelix4Frame j) s t =
      rot4 t (rot4Generator (helix4BaseFrame j s)) :=
    (hasDerivAt_rot4_t (helix4BaseFrame j s) t).deriv
  rw [frameRotationCoeff_def, hT, rotatingHelix4Frame, inner_rot4]

private lemma rotatingHelix4_psi_zero_zero (p j : Fin 4) :
    frameRotationCoeff rotatingHelix4Frame p j 0 0 =
      ⟪rot4Generator (helix4BaseFrame j 0), helix4BaseFrame p 0⟫ :=
  rotatingHelix4_psi_eq p j 0 0

private lemma rotatingHelix4_psi_0_2 :
    frameRotationCoeff rotatingHelix4Frame 0 2 0 0 = -1 := by
  rw [rotatingHelix4_psi_zero_zero, inner_euclidean_eq_sum, Fin.sum_univ_four]
  simp [rot4Generator, helix4BaseFrame]
  norm_num

private lemma rotatingHelix4_psi_2_0 :
    frameRotationCoeff rotatingHelix4Frame 2 0 0 0 = 1 := by
  rw [rotatingHelix4_psi_zero_zero, inner_euclidean_eq_sum, Fin.sum_univ_four]
  simp [rot4Generator, helix4BaseFrame]
  norm_num

private lemma rotatingHelix4_psi_1_3 :
    frameRotationCoeff rotatingHelix4Frame 1 3 0 0 = -1 := by
  rw [rotatingHelix4_psi_zero_zero, inner_euclidean_eq_sum, Fin.sum_univ_four]
  simp [rot4Generator, helix4BaseFrame]
  norm_num

private lemma rotatingHelix4_psi_3_1 :
    frameRotationCoeff rotatingHelix4Frame 3 1 0 0 = 1 := by
  rw [rotatingHelix4_psi_zero_zero, inner_euclidean_eq_sum, Fin.sum_univ_four]
  simp [rot4Generator, helix4BaseFrame]
  norm_num

private lemma rotatingHelix4_partialU_psi_0_1 :
    partialU (frameRotationCoeff rotatingHelix4Frame 0 1) 0 0 = -(252 / 85) := by
  have h1 : HasDerivAt (fun s' ↦ rot4Generator (helix4BaseFrame 1 s'))
      (rot4Generator (∑ j : Fin 4, frenetMatrix 4 (fun m ↦ rotatingHelix4Curv m 0 0) 1 j •
        helix4BaseFrame j 0)) 0 := by
    have hb := hasDerivAt_helix4BaseFrame 1 0
    let proj : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      fun j ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) j
    have hcoord : ∀ j : Fin 4, HasDerivAt (fun s' ↦ helix4BaseFrame 1 s' j)
        ((∑ r : Fin 4, frenetMatrix 4 (fun m ↦ rotatingHelix4Curv m 0 0) 1 r •
          helix4BaseFrame r 0) j) 0 :=
      fun j ↦ (proj j).hasFDerivAt.comp_hasDerivAt 0 hb
    refine toLp_comp_hasDerivAt (n := 4)
      (g := fun s' ↦ ![-(helix4BaseFrame 1 s' 2), -(helix4BaseFrame 1 s' 3),
        helix4BaseFrame 1 s' 0, helix4BaseFrame 1 s' 1])
      (g' := fun _ ↦
        ![-((∑ r : Fin 4, frenetMatrix 4 (fun m ↦ rotatingHelix4Curv m 0 0) 1 r •
            helix4BaseFrame r 0) 2),
          -((∑ r : Fin 4, frenetMatrix 4 (fun m ↦ rotatingHelix4Curv m 0 0) 1 r •
            helix4BaseFrame r 0) 3),
          (∑ r : Fin 4, frenetMatrix 4 (fun m ↦ rotatingHelix4Curv m 0 0) 1 r •
            helix4BaseFrame r 0) 0,
          (∑ r : Fin 4, frenetMatrix 4 (fun m ↦ rotatingHelix4Curv m 0 0) 1 r •
            helix4BaseFrame r 0) 1]) fun j ↦ ?_
    fin_cases j
    · exact (hcoord 2).neg
    · exact (hcoord 3).neg
    · exact hcoord 0
    · exact hcoord 1
  have h2 := hasDerivAt_helix4BaseFrame 0 0
  have hd := h1.inner ℝ h2
  have heq : (fun s' ↦ frameRotationCoeff rotatingHelix4Frame 0 1 s' 0) =
      fun s' ↦ ⟪rot4Generator (helix4BaseFrame 1 s'), helix4BaseFrame 0 s'⟫ := by
    ext s'
    exact rotatingHelix4_psi_eq 0 1 s' 0
  rw [partialU_def, heq, hd.deriv]
  have hact0 :
      ∑ j : Fin 4, frenetMatrix 4 (fun m ↦ rotatingHelix4Curv m 0 0) 0 j • helix4BaseFrame j 0 =
        rotatingHelix4Curv 0 0 0 • helix4BaseFrame ⟨1, by omega⟩ 0 :=
    frenetMatrix_action_zero (n := 4) (by omega) _ _
  rw [hact0, frenetMatrix_action_middle (n := 4) _ _ 1 (by decide) (by decide),
    inner_euclidean_eq_sum, inner_euclidean_eq_sum, Fin.sum_univ_four, Fin.sum_univ_four]
  simp [rot4Generator, helix4BaseFrame, rotatingHelix4Curv]
  norm_num

/-- **Joint intended-domain non-vacuity witness**: the rotating double helix `rotatingHelix4Curve`
in $E^4$ jointly satisfies $C^\infty$ regularity of $\alpha$ and $V_i$, unit speed ($v = 1$),
inextensibility (`IsInextensibleFlow` and `PreservesArcLengthVariation`), the moving Frenet frame
equations (`IsMovingFrenetFrameOn`), non-degeneracy (`IsNonDegenerateCurveOn` with
$k_0 = \frac{17}{5}$, $k_1 = \frac{252}{85}$, $k_2 = \frac{50}{17}$), and flow decomposition
(`IsCurveFlowDecomposition`), with simultaneously nonzero dynamic terms $f_3(0, 0) = -\frac{5}{17}$,
$\partial_u f_2(0, 0) = -\frac{93}{125}$, $\Psi_{0, 2}(0, 0) = -1$, and
$\Psi_{2, 0}(0, 0) = 1$. -/
theorem nonvacuous_rotatingHelix4 :
    ContDiff ℝ ⊤ (Function.uncurry rotatingHelix4Curve) ∧
    (∀ i : Fin 4, ContDiff ℝ ⊤ (Function.uncurry (rotatingHelix4Frame i))) ∧
    (∀ s t : ℝ, curveSpeed rotatingHelix4Curve s t = 1) ∧
    IsInextensibleFlow rotatingHelix4Curve Set.univ Set.univ ∧
    (∀ l : ℝ, 0 < l → PreservesArcLengthVariation rotatingHelix4Curve l Set.univ) ∧
    (∀ t ∈ (Set.univ : Set ℝ),
      IsMovingFrenetFrameOn (fun s ↦ rotatingHelix4Curve s t)
        (fun i s ↦ rotatingHelix4Frame i s t) (fun m s ↦ rotatingHelix4Curv m s t) Set.univ) ∧
    (∀ t ∈ (Set.univ : Set ℝ),
      IsNonDegenerateCurveOn (fun m s ↦ rotatingHelix4Curv m s t) 4 Set.univ) ∧
    IsCurveFlowDecomposition rotatingHelix4Curve rotatingHelix4Frame rotatingHelix4Coeff
      Set.univ Set.univ ∧
    rotatingHelix4Coeff 3 0 0 = -(5 / 17) ∧
    partialU (rotatingHelix4Coeff 2) 0 0 = -(93 / 125) ∧
    frameRotationCoeff rotatingHelix4Frame 0 2 0 0 = -1 ∧
    frameRotationCoeff rotatingHelix4Frame 2 0 0 0 = 1 :=
  ⟨contDiff_rotatingHelix4Curve, contDiff_rotatingHelix4Frame, rotatingHelix4_speed,
    rotatingHelix4_inextensible, rotatingHelix4_preservesArcLength,
    fun t _ ↦ rotatingHelix4_movingFrenet t, fun t _ ↦ rotatingHelix4_nonDegenerate Set.univ t,
    rotatingHelix4_flowDecomp, rotatingHelix4_coeff_zero_zero 3,
    rotatingHelix4_partialU_coeff2, rotatingHelix4_psi_0_2, rotatingHelix4_psi_2_0⟩

private noncomputable def shiftedHelix4Curve (s t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  rotatingHelix4Curve (s - 1 / 2) (t - 1 / 2)

private noncomputable def shiftedHelix4Frame (i : Fin 4) (s t : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  rotatingHelix4Frame i (s - 1 / 2) (t - 1 / 2)

private noncomputable def shiftedHelix4Coeff (i : Fin 4) (s t : ℝ) : ℝ :=
  rotatingHelix4Coeff i (s - 1 / 2) (t - 1 / 2)

private lemma half_mem_interior_Icc : (1 / 2 : ℝ) ∈ interior (Set.Icc (0 : ℝ) 1) := by
  rw [interior_Icc]
  exact ⟨by norm_num, by norm_num⟩

private lemma half_mem_interior_Ico : (1 / 2 : ℝ) ∈ interior (Set.Ico (0 : ℝ) 1) := by
  rw [interior_Ico]
  exact ⟨by norm_num, by norm_num⟩

private lemma partialU_shift_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ → E) :
    partialU (fun s' t' ↦ g (s' - 1 / 2) (t' - 1 / 2)) (1 / 2) (1 / 2) = partialU g 0 0 := by
  rw [partialU_def, partialU_def]
  have heq : (fun s' ↦ g (s' - 1 / 2) (1 / 2 - 1 / 2)) = fun x ↦ g (x - 1 / 2) 0 := by
    ext s'
    simp
  rw [heq, deriv_comp_sub_const (fun u ↦ g u 0) (1 / 2)]
  simp

private lemma partialT_shift_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ → E) :
    partialT (fun s' t' ↦ g (s' - 1 / 2) (t' - 1 / 2)) (1 / 2) (1 / 2) = partialT g 0 0 := by
  rw [partialT_def, partialT_def]
  have heq : (fun t' ↦ g (1 / 2 - 1 / 2) (t' - 1 / 2)) = fun x ↦ g 0 (x - 1 / 2) := by
    ext t'
    simp
  rw [heq, deriv_comp_sub_const (fun v ↦ g 0 v) (1 / 2)]
  simp

private lemma shiftedHelix4_contDiff_curve :
    ContDiff ℝ ⊤ (Function.uncurry shiftedHelix4Curve) := by
  have heq : Function.uncurry shiftedHelix4Curve =
      Function.uncurry rotatingHelix4Curve ∘
        fun p : ℝ × ℝ ↦ (p.1 - 1 / 2, p.2 - 1 / 2) := rfl
  rw [heq]
  exact contDiff_rotatingHelix4Curve.comp
    ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const))

private lemma shiftedHelix4_contDiff_frame (i : Fin 4) :
    ContDiff ℝ ⊤ (Function.uncurry (shiftedHelix4Frame i)) := by
  have heq : Function.uncurry (shiftedHelix4Frame i) =
      Function.uncurry (rotatingHelix4Frame i) ∘
        fun p : ℝ × ℝ ↦ (p.1 - 1 / 2, p.2 - 1 / 2) := rfl
  rw [heq]
  exact (contDiff_rotatingHelix4Frame i).comp
    ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const))

private lemma shiftedHelix4_movingFrenet_univ (t : ℝ) :
    IsMovingFrenetFrameOn (fun s' ↦ shiftedHelix4Curve s' t)
      (fun i s' ↦ shiftedHelix4Frame i s' t)
      (fun m s' ↦ rotatingHelix4Curv m s' t) Set.univ := by
  have hF := rotatingHelix4_movingFrenet (t - 1 / 2)
  refine ⟨fun s _ ↦ hF.1 (s - 1 / 2) (Set.mem_univ _), fun _ s _ ↦ ?_,
    fun i s _ ↦ ?_, fun m _ _ hm ↦ hF.2.2.2 m (0 : ℝ) (Set.mem_univ _) hm⟩
  · have hc : HasDerivAt (fun s' ↦ rotatingHelix4Curve s' (t - 1 / 2))
        (rotatingHelix4Frame 0 (s - 1 / 2) (t - 1 / 2)) (s - 1 / 2) :=
      hasDerivAt_rot4_s (t := t - 1 / 2) (hasDerivAt_helix4Base (s - 1 / 2))
    have hcomp := hc.comp_sub_const s (1 / 2)
    change rotatingHelix4Frame 0 (s - 1 / 2) (t - 1 / 2) =
      deriv (fun x ↦ rotatingHelix4Curve (x - 1 / 2) (t - 1 / 2)) s
    rw [hcomp.deriv]
  · have hb : HasDerivAt (fun u ↦ rotatingHelix4Frame i u (t - 1 / 2))
        (∑ j : Fin 4, frenetMatrix 4 (fun m ↦ rotatingHelix4Curv m s t) i j •
          rotatingHelix4Frame j (s - 1 / 2) (t - 1 / 2)) (s - 1 / 2) :=
      hF.2.2.1 i (s - 1 / 2) (Set.mem_univ _)
    exact hb.comp_sub_const s (1 / 2)

private lemma shiftedHelix4_movingFrenet (t : ℝ) :
    IsMovingFrenetFrameOn (fun s' ↦ shiftedHelix4Curve s' t)
      (fun i s' ↦ shiftedHelix4Frame i s' t)
      (fun m s' ↦ rotatingHelix4Curv m s' t) (Set.Icc 0 1) :=
  let hF := shiftedHelix4_movingFrenet_univ t
  ⟨fun s _ ↦ hF.1 s (Set.mem_univ _), fun h0 s _ ↦ hF.2.1 h0 s (Set.mem_univ _),
    fun i s _ ↦ hF.2.2.1 i s (Set.mem_univ _), fun m s _ hm ↦ hF.2.2.2 m s (Set.mem_univ _) hm⟩

private lemma shiftedHelix4_flowDecomp :
    IsCurveFlowDecomposition shiftedHelix4Curve shiftedHelix4Frame shiftedHelix4Coeff
      (Set.Icc 0 1) (Set.Ico 0 1) := by
  intro s _ t _
  have hT : partialT shiftedHelix4Curve s t =
      partialT rotatingHelix4Curve (s - 1 / 2) (t - 1 / 2) := by
    rw [partialT_def, partialT_def]
    exact congrArg (fun x ↦ x) (deriv_comp_sub_const (fun v ↦ rotatingHelix4Curve (s - 1 / 2) v)
      (1 / 2) t)
  rw [hT, rotatingHelix4_flowDecomp (s - 1 / 2) (Set.mem_univ _) (t - 1 / 2) (Set.mem_univ _)]
  rfl

private lemma shiftedHelix4_speed (s t : ℝ) :
    curveSpeed shiftedHelix4Curve s t = 1 :=
  curveSpeed_eq_one_of_isMovingFrenetFrameOn (by omega) (Set.mem_univ s)
    (shiftedHelix4_movingFrenet_univ t)

private lemma shiftedHelix4_inextensible :
    IsInextensibleFlow shiftedHelix4Curve (Set.Icc 0 1) (Set.Ico 0 1) := by
  intro s _ t _
  have heq : (fun t' ↦ curveSpeed shiftedHelix4Curve s t') = fun _ ↦ (1 : ℝ) := by
    ext t'
    exact shiftedHelix4_speed s t'
  rw [partialT_def, heq, deriv_const]

private lemma shiftedHelix4_preservesArcLength :
    PreservesArcLengthVariation shiftedHelix4Curve 1 (Set.Ico 0 1) :=
  (isInextensibleFlow_iff_preservesArcLengthVariation one_pos
    (fun _ _ _ _ ↦ shiftedHelix4_contDiff_curve.contDiffAt.of_le le_top)
    (fun s _ t _ ↦ by rw [shiftedHelix4_speed]; exact one_pos)).mp
    shiftedHelix4_inextensible

private lemma shiftedHelix4_psi_eq (p j : Fin 4) (s t : ℝ) :
    frameRotationCoeff shiftedHelix4Frame p j s t =
      frameRotationCoeff rotatingHelix4Frame p j (s - 1 / 2) (t - 1 / 2) := by
  rw [frameRotationCoeff_def, frameRotationCoeff_def, partialT_def, partialT_def]
  simp only [shiftedHelix4Frame]
  rw [deriv_comp_sub_const (fun v ↦ rotatingHelix4Frame j (s - 1 / 2) v) (1 / 2) t]

private lemma shiftedHelix4_partialU_psi (p j : Fin 4) :
    partialU (frameRotationCoeff shiftedHelix4Frame p j) (1 / 2) (1 / 2) =
      partialU (frameRotationCoeff rotatingHelix4Frame p j) 0 0 := by
  have heq : frameRotationCoeff shiftedHelix4Frame p j =
      fun s' t' ↦ frameRotationCoeff rotatingHelix4Frame p j (s' - 1 / 2) (t' - 1 / 2) := by
    ext s' t'
    exact shiftedHelix4_psi_eq p j s' t'
  rw [heq, partialU_shift_half (frameRotationCoeff rotatingHelix4Frame p j)]

private lemma instantiate_shiftedHelix4
    {P : ∀ (n : ℕ), 4 ≤ n → (ℝ → ℝ → EuclideanSpace ℝ (Fin n)) →
      (Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)) →
      (ℕ → ℝ → ℝ → ℝ) → (Fin n → ℝ → ℝ → ℝ) → ℝ → ℝ → Prop}
    (H : ∀ {n : ℕ} (hn : 4 ≤ n) {l w : ℝ} (_hl : 0 < l) (_hw : 0 < w)
        {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
        {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
        {k : ℕ → ℝ → ℝ → ℝ} {f : Fin n → ℝ → ℝ → ℝ},
        ContDiff ℝ ⊤ (Function.uncurry α) →
        (∀ i : Fin n, ContDiff ℝ ⊤ (Function.uncurry (V i))) →
        (∀ t ∈ Set.Ico 0 w, IsMovingFrenetFrameOn (fun s' ↦ α s' t)
          (fun i s' ↦ V i s' t) (fun m s' ↦ k m s' t) (Set.Icc 0 l)) →
        (∀ t ∈ Set.Ico 0 w, IsNonDegenerateCurveOn (fun m s' ↦ k m s' t) n (Set.Icc 0 l)) →
        IsCurveFlowDecomposition α V f (Set.Icc 0 l) (Set.Ico 0 w) →
        IsInextensibleFlow α (Set.Icc 0 l) (Set.Ico 0 w) →
        PreservesArcLengthVariation α l (Set.Ico 0 w) →
        ∀ {s t : ℝ}, s ∈ interior (Set.Icc 0 l) → t ∈ interior (Set.Ico 0 w) →
          P n hn α V k f s t) :
    P 4 le_rfl shiftedHelix4Curve shiftedHelix4Frame rotatingHelix4Curv shiftedHelix4Coeff
      (1 / 2) (1 / 2) :=
  H (n := 4) le_rfl (l := 1) (w := 1) one_pos one_pos
    shiftedHelix4_contDiff_curve shiftedHelix4_contDiff_frame
    (fun t _ ↦ shiftedHelix4_movingFrenet t)
    (fun t _ ↦ rotatingHelix4_nonDegenerate (Set.Icc 0 1) t)
    shiftedHelix4_flowDecomp shiftedHelix4_inextensible shiftedHelix4_preservesArcLength
    half_mem_interior_Icc half_mem_interior_Ico

private lemma shiftedHelix4_true_k0 :
    partialT (rotatingHelix4Curv 0) (1 / 2) (1 / 2) =
      shiftedHelix4Coeff 1 (1 / 2) (1 / 2) * rotatingHelix4Curv 0 (1 / 2) (1 / 2) ^ 2 +
        shiftedHelix4Coeff 0 (1 / 2) (1 / 2) *
          arcLengthDeriv shiftedHelix4Curve (rotatingHelix4Curv 0) (1 / 2) (1 / 2) +
        arcLengthDeriv shiftedHelix4Curve
          (arcLengthDeriv shiftedHelix4Curve (shiftedHelix4Coeff 1)) (1 / 2) (1 / 2) -
        2 * arcLengthDeriv shiftedHelix4Curve (shiftedHelix4Coeff 2) (1 / 2) (1 / 2) *
          rotatingHelix4Curv 1 (1 / 2) (1 / 2) -
        shiftedHelix4Coeff 2 (1 / 2) (1 / 2) *
          arcLengthDeriv shiftedHelix4Curve (rotatingHelix4Curv 1) (1 / 2) (1 / 2) -
        shiftedHelix4Coeff 1 (1 / 2) (1 / 2) * rotatingHelix4Curv 1 (1 / 2) (1 / 2) ^ 2 +
        shiftedHelix4Coeff 3 (1 / 2) (1 / 2) * rotatingHelix4Curv 2 (1 / 2) (1 / 2) *
          rotatingHelix4Curv 1 (1 / 2) (1 / 2) :=
  partialT_curvature_zero_arcLength (n := 4) le_rfl
    half_mem_interior_Icc half_mem_interior_Ico
    (shiftedHelix4_contDiff_curve.contDiffAt.of_le le_top)
    (fun t _ ↦ shiftedHelix4_movingFrenet t)
    (fun i ↦ (shiftedHelix4_contDiff_frame i).contDiffAt.of_le le_top)
    shiftedHelix4_flowDecomp

/-- **Counterexample refuting the unamended first curvature-evolution PDE ($n \ge 4$)**: the
unamended formula writes $-2(\partial_s f_2)k_2 - f_4 k_3 k_2$ instead of
$-2(\partial_s f_3)k_2 + f_4 k_3 k_2$, which fails on `shiftedHelix4Curve` at
$(s, t) = (\frac{1}{2}, \frac{1}{2}) \in (0, 1) \times (0, 1)$ with residual
$\mathrm{True} - \mathrm{Statement} = \frac{46872}{10625} - \frac{25200}{4913}
= -\frac{2203992}{3070625} \neq 0$. -/
theorem theorem3_6_eq1_statement_false :
    ¬ (∀ {n : ℕ} (hn : 4 ≤ n) {l w : ℝ} (_hl : 0 < l) (_hw : 0 < w)
        {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
        {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
        {k : ℕ → ℝ → ℝ → ℝ} {f : Fin n → ℝ → ℝ → ℝ},
        ContDiff ℝ ⊤ (Function.uncurry α) →
        (∀ i : Fin n, ContDiff ℝ ⊤ (Function.uncurry (V i))) →
        (∀ t ∈ Set.Ico 0 w, IsMovingFrenetFrameOn (fun s' ↦ α s' t)
          (fun i s' ↦ V i s' t) (fun m s' ↦ k m s' t) (Set.Icc 0 l)) →
        (∀ t ∈ Set.Ico 0 w, IsNonDegenerateCurveOn (fun m s' ↦ k m s' t) n (Set.Icc 0 l)) →
        IsCurveFlowDecomposition α V f (Set.Icc 0 l) (Set.Ico 0 w) →
        IsInextensibleFlow α (Set.Icc 0 l) (Set.Ico 0 w) →
        PreservesArcLengthVariation α l (Set.Ico 0 w) →
        ∀ {s t : ℝ}, s ∈ interior (Set.Icc 0 l) → t ∈ interior (Set.Ico 0 w) →
          partialT (k 0) s t =
            f ⟨1, by omega⟩ s t * (k 0 s t) ^ 2 +
              f ⟨0, by omega⟩ s t * arcLengthDeriv α (k 0) s t +
              arcLengthDeriv α (arcLengthDeriv α (f ⟨1, by omega⟩)) s t -
              2 * arcLengthDeriv α (f ⟨1, by omega⟩) s t * k 1 s t -
              f ⟨2, by omega⟩ s t * arcLengthDeriv α (k 1) s t -
              f ⟨1, by omega⟩ s t * (k 1 s t) ^ 2 -
              f ⟨3, by omega⟩ s t * k 2 s t * k 1 s t) := by
  intro H
  have hclaim := instantiate_shiftedHelix4
    (P := fun n hn α V k f s t ↦
      partialT (k 0) s t =
        f ⟨1, by omega⟩ s t * (k 0 s t) ^ 2 +
          f ⟨0, by omega⟩ s t * arcLengthDeriv α (k 0) s t +
          arcLengthDeriv α (arcLengthDeriv α (f ⟨1, by omega⟩)) s t -
          2 * arcLengthDeriv α (f ⟨1, by omega⟩) s t * k 1 s t -
          f ⟨2, by omega⟩ s t * arcLengthDeriv α (k 1) s t -
          f ⟨1, by omega⟩ s t * (k 1 s t) ^ 2 -
          f ⟨3, by omega⟩ s t * k 2 s t * k 1 s t) H
  have htrue := shiftedHelix4_true_k0
  have hk_fin : (∀ h, (⟨0, h⟩ : Fin 4) = 0) ∧ (∀ h, (⟨1, h⟩ : Fin 4) = 1) ∧
      (∀ h, (⟨2, h⟩ : Fin 4) = 2) ∧ (∀ h, (⟨3, h⟩ : Fin 4) = 3) :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hk_fin.1, hk_fin.2.1, hk_fin.2.2.1, hk_fin.2.2.2] at hclaim
  have hv1 : curveSpeed shiftedHelix4Curve (1 / 2) (1 / 2) = 1 :=
    shiftedHelix4_speed (1 / 2) (1 / 2)
  have hf1_u : partialU (shiftedHelix4Coeff 1) (1 / 2) (1 / 2) = 0 := by
    have heq : shiftedHelix4Coeff 1 = fun s' t' ↦ rotatingHelix4Coeff 1 (s' - 1 / 2) (t' - 1 / 2) :=
      rfl
    rw [heq, partialU_shift_half (rotatingHelix4Coeff 1)]
    exact rotatingHelix4_partialU_coeff1
  have hf2_u : partialU (shiftedHelix4Coeff 2) (1 / 2) (1 / 2) = -(93 / 125) := by
    have heq : shiftedHelix4Coeff 2 = fun s' t' ↦ rotatingHelix4Coeff 2 (s' - 1 / 2) (t' - 1 / 2) :=
      rfl
    rw [heq, partialU_shift_half (rotatingHelix4Coeff 2)]
    exact rotatingHelix4_partialU_coeff2
  have hf3 : shiftedHelix4Coeff 3 (1 / 2) (1 / 2) = -(5 / 17) := by
    simpa [shiftedHelix4Coeff] using rotatingHelix4_coeff_zero_zero 3
  simp only [arcLengthDeriv_of_curveSpeed_eq_one hv1] at hclaim htrue
  have hdiff :
      -2 * partialU (shiftedHelix4Coeff 2) (1 / 2) (1 / 2) * rotatingHelix4Curv 1 (1 / 2) (1 / 2) +
        shiftedHelix4Coeff 3 (1 / 2) (1 / 2) * rotatingHelix4Curv 2 (1 / 2) (1 / 2) *
          rotatingHelix4Curv 1 (1 / 2) (1 / 2) =
      -2 * partialU (shiftedHelix4Coeff 1) (1 / 2) (1 / 2) * rotatingHelix4Curv 1 (1 / 2) (1 / 2) -
        shiftedHelix4Coeff 3 (1 / 2) (1 / 2) * rotatingHelix4Curv 2 (1 / 2) (1 / 2) *
          rotatingHelix4Curv 1 (1 / 2) (1 / 2) := by
    linarith [htrue, hclaim]
  rw [hf1_u, hf2_u, hf3] at hdiff
  simp only [rotatingHelix4Curv] at hdiff
  norm_num at hdiff

/-- **Counterexample refuting the proof variant of the first curvature-evolution PDE ($n \ge 4$)**:
even with the corrected coefficient $-2(\partial_s f_3)k_2$, the minus sign on $-f_4 k_3 k_2$
fails on `shiftedHelix4Curve` at $(s, t) = (\frac{1}{2}, \frac{1}{2}) \in (0, 1) \times (0, 1)$
because $\mathrm{True} - \mathrm{Proof} = 2 f_3(0, 0) k_2 k_1 = -\frac{25200}{4913} \neq 0$. -/
theorem theorem3_6_eq1_proof_false :
    ¬ (∀ {n : ℕ} (hn : 4 ≤ n) {l w : ℝ} (_hl : 0 < l) (_hw : 0 < w)
        {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
        {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
        {k : ℕ → ℝ → ℝ → ℝ} {f : Fin n → ℝ → ℝ → ℝ},
        ContDiff ℝ ⊤ (Function.uncurry α) →
        (∀ i : Fin n, ContDiff ℝ ⊤ (Function.uncurry (V i))) →
        (∀ t ∈ Set.Ico 0 w, IsMovingFrenetFrameOn (fun s' ↦ α s' t)
          (fun i s' ↦ V i s' t) (fun m s' ↦ k m s' t) (Set.Icc 0 l)) →
        (∀ t ∈ Set.Ico 0 w, IsNonDegenerateCurveOn (fun m s' ↦ k m s' t) n (Set.Icc 0 l)) →
        IsCurveFlowDecomposition α V f (Set.Icc 0 l) (Set.Ico 0 w) →
        IsInextensibleFlow α (Set.Icc 0 l) (Set.Ico 0 w) →
        PreservesArcLengthVariation α l (Set.Ico 0 w) →
        ∀ {s t : ℝ}, s ∈ interior (Set.Icc 0 l) → t ∈ interior (Set.Ico 0 w) →
          partialT (k 0) s t =
            f ⟨1, by omega⟩ s t * (k 0 s t) ^ 2 +
              f ⟨0, by omega⟩ s t * arcLengthDeriv α (k 0) s t +
              arcLengthDeriv α (arcLengthDeriv α (f ⟨1, by omega⟩)) s t -
              2 * arcLengthDeriv α (f ⟨2, by omega⟩) s t * k 1 s t -
              f ⟨2, by omega⟩ s t * arcLengthDeriv α (k 1) s t -
              f ⟨1, by omega⟩ s t * (k 1 s t) ^ 2 -
              f ⟨3, by omega⟩ s t * k 2 s t * k 1 s t) := by
  intro H
  have hclaim := instantiate_shiftedHelix4
    (P := fun n hn α V k f s t ↦
      partialT (k 0) s t =
        f ⟨1, by omega⟩ s t * (k 0 s t) ^ 2 +
          f ⟨0, by omega⟩ s t * arcLengthDeriv α (k 0) s t +
          arcLengthDeriv α (arcLengthDeriv α (f ⟨1, by omega⟩)) s t -
          2 * arcLengthDeriv α (f ⟨2, by omega⟩) s t * k 1 s t -
          f ⟨2, by omega⟩ s t * arcLengthDeriv α (k 1) s t -
          f ⟨1, by omega⟩ s t * (k 1 s t) ^ 2 -
          f ⟨3, by omega⟩ s t * k 2 s t * k 1 s t) H
  have htrue := shiftedHelix4_true_k0
  have hk_fin : (∀ h, (⟨0, h⟩ : Fin 4) = 0) ∧ (∀ h, (⟨1, h⟩ : Fin 4) = 1) ∧
      (∀ h, (⟨2, h⟩ : Fin 4) = 2) ∧ (∀ h, (⟨3, h⟩ : Fin 4) = 3) :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hk_fin.1, hk_fin.2.1, hk_fin.2.2.1, hk_fin.2.2.2] at hclaim
  have hf3 : shiftedHelix4Coeff 3 (1 / 2) (1 / 2) = -(5 / 17) := by
    simpa [shiftedHelix4Coeff] using rotatingHelix4_coeff_zero_zero 3
  have hdiff :
      2 * (shiftedHelix4Coeff 3 (1 / 2) (1 / 2) * rotatingHelix4Curv 2 (1 / 2) (1 / 2) *
        rotatingHelix4Curv 1 (1 / 2) (1 / 2)) = 0 := by
    linarith [htrue, hclaim]
  rw [hf3] at hdiff
  simp only [rotatingHelix4Curv] at hdiff
  norm_num at hdiff

/-- **Counterexample refuting the unamended second curvature-evolution PDE ($n \ge 4$)**: omitting
$+k_i \Psi_{(i-1)(i+1)}$ fails on `shiftedHelix4Curve` at $i = 2$ ($0$-based) and
$(s, t) = (\frac{1}{2}, \frac{1}{2})$, since
$k_2 \Psi_{1, 3} = \frac{50}{17} \cdot (-1) = -\frac{50}{17} \neq 0$. -/
theorem theorem3_6_eq2_false :
    ¬ (∀ {n : ℕ} (_hn : 4 ≤ n) {l w : ℝ} (_hl : 0 < l) (_hw : 0 < w)
        {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
        {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
        {k : ℕ → ℝ → ℝ → ℝ} {f : Fin n → ℝ → ℝ → ℝ},
        ContDiff ℝ ⊤ (Function.uncurry α) →
        (∀ i : Fin n, ContDiff ℝ ⊤ (Function.uncurry (V i))) →
        (∀ t ∈ Set.Ico 0 w, IsMovingFrenetFrameOn (fun s' ↦ α s' t)
          (fun i s' ↦ V i s' t) (fun m s' ↦ k m s' t) (Set.Icc 0 l)) →
        (∀ t ∈ Set.Ico 0 w, IsNonDegenerateCurveOn (fun m s' ↦ k m s' t) n (Set.Icc 0 l)) →
        IsCurveFlowDecomposition α V f (Set.Icc 0 l) (Set.Ico 0 w) →
        IsInextensibleFlow α (Set.Icc 0 l) (Set.Ico 0 w) →
        PreservesArcLengthVariation α l (Set.Ico 0 w) →
        ∀ {s t : ℝ}, s ∈ interior (Set.Icc 0 l) → t ∈ interior (Set.Ico 0 w) →
          ∀ (i : Fin n), 1 < i.val → i.val + 1 < n →
            partialT (k (i.val - 1)) s t =
              -arcLengthDeriv α (frameRotationCoeff V ⟨i.val - 1, by omega⟩ i) s t -
                frameRotationCoeff V ⟨i.val - 2, by omega⟩ i s t * k (i.val - 2) s t) := by
  intro H
  have hclaim := instantiate_shiftedHelix4
    (P := fun n _ α V k _ s t ↦ ∀ (i : Fin n), 1 < i.val → i.val + 1 < n →
      partialT (k (i.val - 1)) s t =
        -arcLengthDeriv α (frameRotationCoeff V ⟨i.val - 1, by omega⟩ i) s t -
          frameRotationCoeff V ⟨i.val - 2, by omega⟩ i s t * k (i.val - 2) s t) H
    2 (by decide) (by decide)
  have htrue := partialT_curvature_pred_arcLength (n := 4)
    half_mem_interior_Icc half_mem_interior_Ico (fun t _ ↦ shiftedHelix4_movingFrenet t)
    (fun i ↦ (shiftedHelix4_contDiff_frame i).contDiffAt.of_le le_top)
    2 (by decide) (by decide)
  simp only [Fin.val_two, Nat.reduceSub, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceDIte]
    at htrue hclaim
  have hpsi13 :
      frameRotationCoeff shiftedHelix4Frame ⟨1, by decide⟩ ⟨3, by decide⟩ (1 / 2) (1 / 2) = -1 := by
    rw [shiftedHelix4_psi_eq, sub_self]
    change frameRotationCoeff rotatingHelix4Frame 1 3 0 0 = -1
    exact rotatingHelix4_psi_1_3
  have hterm : rotatingHelix4Curv 2 (1 / 2) (1 / 2) *
      frameRotationCoeff shiftedHelix4Frame ⟨1, by decide⟩ ⟨3, by decide⟩ (1 / 2) (1 / 2) = 0 := by
    linarith [htrue, hclaim]
  rw [hpsi13] at hterm
  simp only [rotatingHelix4Curv] at hterm
  norm_num at hterm

/-- **Counterexample refuting the unamended third curvature-evolution PDE ($n \ge 4$)**:
substituting $\Psi_{(i-1)i}$ and $k_{i+2}$ and omitting $+k_{i-1}\Psi_{(i+1)(i-1)}$ fails on
`shiftedHelix4Curve` at $i = 1$ ($0$-based, i.e. second frame vector) and
$(s, t) = (\frac{1}{2}, \frac{1}{2})$, where $\partial_t k_1 = 0$ while the claimed RHS equals
$-\frac{252}{85} \neq 0$. -/
theorem theorem3_6_eq3_statement_false :
    ¬ (∀ {n : ℕ} (_hn : 4 ≤ n) {l w : ℝ} (_hl : 0 < l) (_hw : 0 < w)
        {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
        {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
        {k : ℕ → ℝ → ℝ → ℝ} {f : Fin n → ℝ → ℝ → ℝ},
        ContDiff ℝ ⊤ (Function.uncurry α) →
        (∀ i : Fin n, ContDiff ℝ ⊤ (Function.uncurry (V i))) →
        (∀ t ∈ Set.Ico 0 w, IsMovingFrenetFrameOn (fun s' ↦ α s' t)
          (fun i s' ↦ V i s' t) (fun m s' ↦ k m s' t) (Set.Icc 0 l)) →
        (∀ t ∈ Set.Ico 0 w, IsNonDegenerateCurveOn (fun m s' ↦ k m s' t) n (Set.Icc 0 l)) →
        IsCurveFlowDecomposition α V f (Set.Icc 0 l) (Set.Ico 0 w) →
        IsInextensibleFlow α (Set.Icc 0 l) (Set.Ico 0 w) →
        PreservesArcLengthVariation α l (Set.Ico 0 w) →
        ∀ {s t : ℝ}, s ∈ interior (Set.Icc 0 l) → t ∈ interior (Set.Ico 0 w) →
          ∀ (i : Fin n), 0 < i.val → ∀ (hin2 : i.val + 2 < n),
            partialT (k i.val) s t =
              arcLengthDeriv α (frameRotationCoeff V ⟨i.val - 1, by omega⟩ i) s t -
                frameRotationCoeff V ⟨i.val + 2, hin2⟩ i s t * k (i.val + 2) s t) := by
  intro H
  have hclaim := instantiate_shiftedHelix4
    (P := fun n _ α V k _ s t ↦ ∀ (i : Fin n), 0 < i.val → ∀ (hin2 : i.val + 2 < n),
      partialT (k i.val) s t =
        arcLengthDeriv α (frameRotationCoeff V ⟨i.val - 1, by omega⟩ i) s t -
          frameRotationCoeff V ⟨i.val + 2, hin2⟩ i s t * k (i.val + 2) s t) H
    1 (by decide) (by decide)
  have hlhs : partialT (rotatingHelix4Curv 1) (1 / 2) (1 / 2) = 0 := by
    have heq : (fun t' ↦ rotatingHelix4Curv 1 (1 / 2) t') = fun _ ↦ (252 / 85 : ℝ) := rfl
    rw [partialT_def, heq, deriv_const]
  have hv1 : curveSpeed shiftedHelix4Curve (1 / 2) (1 / 2) = 1 :=
    shiftedHelix4_speed (1 / 2) (1 / 2)
  have hdu :
      partialU (frameRotationCoeff shiftedHelix4Frame 0 1) (1 / 2) (1 / 2) = -(252 / 85) := by
    rw [shiftedHelix4_partialU_psi 0 1]
    exact rotatingHelix4_partialU_psi_0_1
  have h0 : ∀ h, (⟨0, h⟩ : Fin 4) = 0 := fun _ ↦ rfl
  simp only [Fin.val_one, Nat.sub_self, Nat.reduceAdd,
    arcLengthDeriv_of_curveSpeed_eq_one hv1] at hclaim
  rw [h0, hlhs, hdu] at hclaim
  simp only [rotatingHelix4Curv] at hclaim
  norm_num at hclaim

/-- **Counterexample refuting the proof variant of the third curvature-evolution PDE ($n \ge 4$)**:
even with $\Psi_{(i+1)i}$ and $k_{i+1}$, omitting $+k_{i-1}\Psi_{(i+1)(i-1)}$ fails on
`shiftedHelix4Curve` at $i = 1$ ($0$-based) and $(s, t) = (\frac{1}{2}, \frac{1}{2})$, since
$k_0 \Psi_{2, 0} = \frac{17}{5} \cdot 1 = \frac{17}{5} \neq 0$. -/
theorem theorem3_6_eq3_proof_false :
    ¬ (∀ {n : ℕ} (_hn : 4 ≤ n) {l w : ℝ} (_hl : 0 < l) (_hw : 0 < w)
        {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
        {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
        {k : ℕ → ℝ → ℝ → ℝ} {f : Fin n → ℝ → ℝ → ℝ},
        ContDiff ℝ ⊤ (Function.uncurry α) →
        (∀ i : Fin n, ContDiff ℝ ⊤ (Function.uncurry (V i))) →
        (∀ t ∈ Set.Ico 0 w, IsMovingFrenetFrameOn (fun s' ↦ α s' t)
          (fun i s' ↦ V i s' t) (fun m s' ↦ k m s' t) (Set.Icc 0 l)) →
        (∀ t ∈ Set.Ico 0 w, IsNonDegenerateCurveOn (fun m s' ↦ k m s' t) n (Set.Icc 0 l)) →
        IsCurveFlowDecomposition α V f (Set.Icc 0 l) (Set.Ico 0 w) →
        IsInextensibleFlow α (Set.Icc 0 l) (Set.Ico 0 w) →
        PreservesArcLengthVariation α l (Set.Ico 0 w) →
        ∀ {s t : ℝ}, s ∈ interior (Set.Icc 0 l) → t ∈ interior (Set.Ico 0 w) →
          ∀ (i : Fin n), 0 < i.val → ∀ (hin2 : i.val + 2 < n),
            partialT (k i.val) s t =
              arcLengthDeriv α (frameRotationCoeff V ⟨i.val + 1, by omega⟩ i) s t -
                frameRotationCoeff V ⟨i.val + 2, hin2⟩ i s t * k (i.val + 1) s t) := by
  intro H
  have hclaim := instantiate_shiftedHelix4
    (P := fun n _ α V k _ s t ↦ ∀ (i : Fin n), 0 < i.val → ∀ (hin2 : i.val + 2 < n),
      partialT (k i.val) s t =
        arcLengthDeriv α (frameRotationCoeff V ⟨i.val + 1, by omega⟩ i) s t -
          frameRotationCoeff V ⟨i.val + 2, hin2⟩ i s t * k (i.val + 1) s t) H
    1 (by decide) (by decide)
  have htrue := partialT_curvature_succ_arcLength (n := 4)
    half_mem_interior_Icc half_mem_interior_Ico (fun t _ ↦ shiftedHelix4_movingFrenet t)
    (fun i ↦ (shiftedHelix4_contDiff_frame i).contDiffAt.of_le le_top)
    1 (by decide) (by decide)
  simp only [Fin.val_one, Nat.reduceAdd, Nat.sub_self] at htrue hclaim
  have hpsi20 :
      frameRotationCoeff shiftedHelix4Frame ⟨2, by decide⟩ ⟨0, by decide⟩ (1 / 2) (1 / 2) = 1 := by
    rw [shiftedHelix4_psi_eq, sub_self]
    change frameRotationCoeff rotatingHelix4Frame 2 0 0 0 = 1
    exact rotatingHelix4_psi_2_0
  have hterm : rotatingHelix4Curv 0 (1 / 2) (1 / 2) *
      frameRotationCoeff shiftedHelix4Frame ⟨2, by decide⟩ ⟨0, by decide⟩ (1 / 2) (1 / 2) = 0 := by
    linarith [htrue, hclaim]
  rw [hpsi20] at hterm
  simp only [rotatingHelix4Curv] at hterm
  norm_num at hterm

end RotatingHelix4Witness

end Papers.arxiv_1207_1543
