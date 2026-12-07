module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisong Yang, Ruifeng Zhang, "Existence of
   Optical Vortices", arXiv:1209.1449 (v2), https://arxiv.org/abs/1209.1449. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact

/-!
# Optical Vortex Definitions, Functionals, and Boundary Value Problem

Core definitions for the radial $n$-vortex boundary value problem arising from the two-dimensional
cubic nonlinear Schrödinger equation over a bounded disk of radius $R > 0$.

## Main declarations

- `potPos`, `potNeg`, `potPosMax`, `potNegMax`, `potAbsMax`, `weightedPotPosMax`: potential
  decomposition $V = V^+ - V^-$ and maxima $V_0^+, V_0^-, V_0$ over $[0, R]$.
- `beamPower`, `vortexEnergy`, `HasFiniteEnergy`, `IsAdmissible`: beam power functional $P(u)$,
  energy functional $E(u)$, guarded finite-energy predicate, and admissible class $\mathcal{A}$.
- `actionFunctional`, `saddleAction`: constrained action functional $I(u)$ (for general
  focusing/defocusing sign $s \in \mathbb{R}$) and unconstrained action functional $I_\beta(u)$.
- `IsVortexSolution`: classical radial solution $(u, \beta)$ of the two-point boundary value
  problem $(r u_r)_r - \frac{n^2}{r} u + r (V + s u^2) u = \beta r u$ with $u(0) = u(R) = 0$.

## Source correspondence

Formalizes the problem setup of `arXiv:1209.1449v2` (`main.tex`),
equations `(1.3)`, `(2.1)`--`(2.5)`, `(2.8)`, `(3.1)`, `(4.1)`, and `(4.2)`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_1209_1449

/-! ### Potential decomposition and maxima on `[0, R]` -/

/-- Positive part $V^+(r) = \max\{V(r), 0\}$ of a radial potential $V$. -/
def potPos (V : ℝ → ℝ) (r : ℝ) : ℝ := max (V r) 0

/-- Negative part $V^-(r) = \max\{-V(r), 0\}$ of a radial potential $V$. -/
def potNeg (V : ℝ → ℝ) (r : ℝ) : ℝ := max (-V r) 0

/-- Definitional unfolding of `potPos`. -/
theorem potPos_def (V : ℝ → ℝ) (r : ℝ) : potPos V r = max (V r) 0 := by
  unfold potPos; rfl

/-- Definitional unfolding of `potNeg`. -/
theorem potNeg_def (V : ℝ → ℝ) (r : ℝ) : potNeg V r = max (-V r) 0 := by
  unfold potNeg; rfl

@[simp]
lemma potPos_nonneg (V : ℝ → ℝ) (r : ℝ) : 0 ≤ potPos V r := le_max_right _ _

@[simp]
lemma potNeg_nonneg (V : ℝ → ℝ) (r : ℝ) : 0 ≤ potNeg V r := le_max_right _ _

/-- Pointwise decomposition $V(r) = V^+(r) - V^-(r)$. -/
theorem potPos_sub_potNeg (V : ℝ → ℝ) (r : ℝ) : potPos V r - potNeg V r = V r := by
  rw [potPos_def, potNeg_def]
  rcases le_total (V r) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

/-- Pointwise identity $|V(r)| = V^+(r) + V^-(r)$. -/
theorem potPos_add_potNeg (V : ℝ → ℝ) (r : ℝ) : potPos V r + potNeg V r = |V r| := by
  rw [potPos_def, potNeg_def]
  rcases le_total (V r) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]

/-- Pointwise upper bound $V(r) \le V^+(r)$. -/
theorem le_potPos (V : ℝ → ℝ) (r : ℝ) : V r ≤ potPos V r := le_max_left _ _

/-- Pointwise lower bound $-V^-(r) \le V(r)$. -/
theorem neg_potNeg_le (V : ℝ → ℝ) (r : ℝ) : -potNeg V r ≤ V r := by
  have h := le_max_left (-V r) 0
  rw [← potNeg_def] at h
  linarith

/-- Pointwise identity $V^+(r) = 0$ when $V(r) \le 0$. -/
theorem potPos_eq_zero_of_nonpos {V : ℝ → ℝ} {r : ℝ} (h : V r ≤ 0) : potPos V r = 0 :=
  max_eq_right h

/-- Pointwise identity $V^-(r) = 0$ when $0 \le V(r)$. -/
theorem potNeg_eq_zero_of_nonneg {V : ℝ → ℝ} {r : ℝ} (h : 0 ≤ V r) : potNeg V r = 0 :=
  max_eq_right (neg_nonpos.mpr h)

/-- Pointwise identity $|V(r)| = \max\{V^+(r), V^-(r)\}$. -/
theorem abs_eq_max_potPos_potNeg (V : ℝ → ℝ) (r : ℝ) :
    |V r| = max (potPos V r) (potNeg V r) := by
  rw [potPos_def, potNeg_def]
  rcases le_total (V r) 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h),
      max_eq_right (neg_nonneg.mpr h)]
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), max_eq_left h]

/-- Continuity of $V^+$ on a set where $V$ is continuous. -/
theorem continuousOn_potPos {V : ℝ → ℝ} {s : Set ℝ} (hV : ContinuousOn V s) :
    ContinuousOn (potPos V) s :=
  hV.sup continuousOn_const

/-- Continuity of $V^-$ on a set where $V$ is continuous. -/
theorem continuousOn_potNeg {V : ℝ → ℝ} {s : Set ℝ} (hV : ContinuousOn V s) :
    ContinuousOn (potNeg V) s :=
  hV.neg.sup continuousOn_const

/-- Maximum $V_0^+ = \max \{ V^+(r) \mid r \in [0, R] \}$. -/
def potPosMax (V : ℝ → ℝ) (R : ℝ) : ℝ := sSup (potPos V '' Icc 0 R)

/-- Maximum $V_0^- = \max \{ V^-(r) \mid r \in [0, R] \}$. -/
def potNegMax (V : ℝ → ℝ) (R : ℝ) : ℝ := sSup (potNeg V '' Icc 0 R)

/-- Maximum $V_0 = \max \{ |V(r)| \mid r \in [0, R] \}$. -/
def potAbsMax (V : ℝ → ℝ) (R : ℝ) : ℝ := sSup ((fun r ↦ |V r|) '' Icc 0 R)

/-- Maximum $\max \{ r^2 V^+(r) \mid r \in [0, R] \}$ appearing in the negative-$\beta$ bound. -/
def weightedPotPosMax (V : ℝ → ℝ) (R : ℝ) : ℝ :=
  sSup ((fun r ↦ r ^ 2 * potPos V r) '' Icc 0 R)

/-- Definitional unfolding of `potPosMax`. -/
theorem potPosMax_def (V : ℝ → ℝ) (R : ℝ) : potPosMax V R = sSup (potPos V '' Icc 0 R) := by
  unfold potPosMax; rfl

/-- Definitional unfolding of `potNegMax`. -/
theorem potNegMax_def (V : ℝ → ℝ) (R : ℝ) : potNegMax V R = sSup (potNeg V '' Icc 0 R) := by
  unfold potNegMax; rfl

/-- Definitional unfolding of `potAbsMax`. -/
theorem potAbsMax_def (V : ℝ → ℝ) (R : ℝ) :
    potAbsMax V R = sSup ((fun r ↦ |V r|) '' Icc 0 R) := by
  unfold potAbsMax; rfl

/-- Definitional unfolding of `weightedPotPosMax`. -/
theorem weightedPotPosMax_def (V : ℝ → ℝ) (R : ℝ) :
    weightedPotPosMax V R = sSup ((fun r ↦ r ^ 2 * potPos V r) '' Icc 0 R) := by
  unfold weightedPotPosMax; rfl

private lemma bddAbove_image_Icc_of_continuousOn {f : ℝ → ℝ} {R : ℝ}
    (hf : ContinuousOn f (Icc 0 R)) : BddAbove (f '' Icc 0 R) :=
  (isCompact_Icc.image_of_continuousOn hf).bddAbove

/-- For continuous $V$ on $[0, R]$, $V^+(r) \le V_0^+$ for all $r \in [0, R]$. -/
theorem potPos_le_potPosMax {V : ℝ → ℝ} {R r : ℝ} (hV : ContinuousOn V (Icc 0 R))
    (hr : r ∈ Icc 0 R) : potPos V r ≤ potPosMax V R :=
  le_csSup (bddAbove_image_Icc_of_continuousOn (continuousOn_potPos hV)) (mem_image_of_mem _ hr)

/-- For continuous $V$ on $[0, R]$, $V^-(r) \le V_0^-$ for all $r \in [0, R]$. -/
theorem potNeg_le_potNegMax {V : ℝ → ℝ} {R r : ℝ} (hV : ContinuousOn V (Icc 0 R))
    (hr : r ∈ Icc 0 R) : potNeg V r ≤ potNegMax V R :=
  le_csSup (bddAbove_image_Icc_of_continuousOn (continuousOn_potNeg hV)) (mem_image_of_mem _ hr)

/-- For continuous $V$ on $[0, R]$, $|V(r)| \le V_0$ for all $r \in [0, R]$. -/
theorem abs_le_potAbsMax {V : ℝ → ℝ} {R r : ℝ} (hV : ContinuousOn V (Icc 0 R))
    (hr : r ∈ Icc 0 R) : |V r| ≤ potAbsMax V R :=
  le_csSup (bddAbove_image_Icc_of_continuousOn hV.abs) (mem_image_of_mem _ hr)

/-- For continuous $V$ on $[0, R]$, $r^2 V^+(r) \le \max_{s \in [0, R]} s^2 V^+(s)$. -/
theorem mul_potPos_le_weightedPotPosMax {V : ℝ → ℝ} {R r : ℝ} (hV : ContinuousOn V (Icc 0 R))
    (hr : r ∈ Icc 0 R) : r ^ 2 * potPos V r ≤ weightedPotPosMax V R := by
  have hc : ContinuousOn (fun s : ℝ ↦ s ^ 2 * potPos V s) (Icc 0 R) :=
    (continuousOn_pow 2).mul (continuousOn_potPos hV)
  exact le_csSup (bddAbove_image_Icc_of_continuousOn hc) (mem_image_of_mem _ hr)

/-- For $0 \le R$ and continuous $V$ on $[0, R]$, $V_0^+ \ge 0$. -/
theorem potPosMax_nonneg {V : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R)) :
    0 ≤ potPosMax V R :=
  (potPos_nonneg V 0).trans (potPos_le_potPosMax hV (left_mem_Icc.mpr hR))

/-- For $0 \le R$ and continuous $V$ on $[0, R]$, $V_0^- \ge 0$. -/
theorem potNegMax_nonneg {V : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R)) :
    0 ≤ potNegMax V R :=
  (potNeg_nonneg V 0).trans (potNeg_le_potNegMax hV (left_mem_Icc.mpr hR))

/-- For $0 \le R$ and continuous $V$ on $[0, R]$, $V_0 \ge 0$. -/
theorem potAbsMax_nonneg {V : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R)) :
    0 ≤ potAbsMax V R :=
  (abs_nonneg (V 0)).trans (abs_le_potAbsMax hV (left_mem_Icc.mpr hR))

/-- For $0 \le R$ and continuous $V$ on $[0, R]$, $\max_{r \in [0, R]} r^2 V^+(r) \ge 0$. -/
theorem weightedPotPosMax_nonneg {V : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) : 0 ≤ weightedPotPosMax V R := by
  have h0 : (0 : ℝ) ^ 2 * potPos V 0 = 0 := by simp
  rw [← h0]
  exact mul_potPos_le_weightedPotPosMax hV (left_mem_Icc.mpr hR)

/-- For $0 \le R$ and continuous $V$ on $[0, R]$, $V_0 = \max\{V_0^+, V_0^-\}$. -/
theorem potAbsMax_eq_max {V : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R)) :
    potAbsMax V R = max (potPosMax V R) (potNegMax V R) := by
  have hne : (Icc (0 : ℝ) R).Nonempty := ⟨0, left_mem_Icc.mpr hR⟩
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    dsimp only
    rw [abs_eq_max_potPos_potNeg]
    exact max_le_max (potPos_le_potPosMax hV hr) (potNeg_le_potNegMax hV hr)
  · refine max_le ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact (le_max_left _ _).trans
        ((abs_eq_max_potPos_potNeg V r).symm.le.trans (abs_le_potAbsMax hV hr))
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact (le_max_right _ _).trans
        ((abs_eq_max_potPos_potNeg V r).symm.le.trans (abs_le_potAbsMax hV hr))

/-- For $0 \le R$ and non-positive continuous $V$ on $[0, R]$, $V_0^+ = 0$. -/
theorem potPosMax_eq_zero_of_nonpos {V : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hnonpos : ∀ r ∈ Icc 0 R, V r ≤ 0) :
    potPosMax V R = 0 := by
  have hne : (Icc (0 : ℝ) R).Nonempty := ⟨0, left_mem_Icc.mpr hR⟩
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact (potPos_eq_zero_of_nonpos (hnonpos r hr)).le
  · exact potPosMax_nonneg hR hV

/-- For $0 \le R$ and non-positive continuous $V$ on $[0, R]$,
$\max_{r \in [0, R]} r^2 V^+(r) = 0$. -/
theorem weightedPotPosMax_eq_zero_of_nonpos {V : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hnonpos : ∀ r ∈ Icc 0 R, V r ≤ 0) :
    weightedPotPosMax V R = 0 := by
  have hne : (Icc (0 : ℝ) R).Nonempty := ⟨0, left_mem_Icc.mpr hR⟩
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    simp [potPos_eq_zero_of_nonpos (hnonpos r hr)]
  · exact weightedPotPosMax_nonneg hR hV

/-- Upper bound $V(r) \le V_0^+$ on $[0, R]$. -/
theorem le_potPosMax {V : ℝ → ℝ} {R r : ℝ} (hV : ContinuousOn V (Icc 0 R)) (hr : r ∈ Icc 0 R) :
    V r ≤ potPosMax V R :=
  (le_potPos V r).trans (potPos_le_potPosMax hV hr)

/-- Lower bound $-V_0^- \le V(r)$ on $[0, R]$. -/
theorem neg_potNegMax_le {V : ℝ → ℝ} {R r : ℝ} (hV : ContinuousOn V (Icc 0 R))
    (hr : r ∈ Icc 0 R) : -potNegMax V R ≤ V r :=
  (neg_le_neg (potNeg_le_potNegMax hV hr)).trans (neg_potNeg_le V r)

/-! ### Functionals, finite energy, and admissible class -/

/-- Beam power functional $P(u) = 2\pi \int_0^R r u(r)^2 \, dr$. -/
def beamPower (R : ℝ) (u : ℝ → ℝ) : ℝ :=
  2 * Real.pi * ∫ r in (0 : ℝ)..R, r * (u r) ^ 2

/-- Energy functional
$E(u) = \frac{1}{2} \int_0^R \left( r (u'(r))^2 + \frac{u(r)^2}{r} + \frac{r}{2} u(r)^4 \right) dr$.
-/
def vortexEnergy (R : ℝ) (u : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..R,
    (r * (deriv u r) ^ 2 + (u r) ^ 2 / r + (r / 2) * (u r) ^ 4)

/-- Guarded finite-energy predicate $E(u) < \infty$: each of the three nonnegative energy
densities $r (u')^2$, $u^2 / r$, and $r u^4$ is Lebesgue integrable on $(0, R]$. -/
def HasFiniteEnergy (R : ℝ) (u : ℝ → ℝ) : Prop :=
  IntegrableOn (fun r ↦ r * (deriv u r) ^ 2) (Ioc 0 R) ∧
  IntegrableOn (fun r ↦ (u r) ^ 2 / r) (Ioc 0 R) ∧
  IntegrableOn (fun r ↦ r * (u r) ^ 4) (Ioc 0 R)

/-- Admissible class $\mathcal{A}$ of absolutely continuous functions on $[0, R]$ vanishing at both
endpoints with finite energy $E(u) < \infty$. -/
def IsAdmissible (R : ℝ) (u : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval u 0 R ∧ u 0 = 0 ∧ u R = 0 ∧ HasFiniteEnergy R u

/-- Action functional for general focusing/defocusing sign $s \in \mathbb{R}$:
$I(u) = \frac{1}{2} \int_0^R \left( r (u')^2 + \frac{n^2}{r} u^2 - r V u^2
- s \frac{r}{2} u^4 \right) dr$.
Taking $s = 1$ gives the focusing action and $s = -1$ gives the defocusing action. -/
def actionFunctional (R : ℝ) (n : ℤ) (V : ℝ → ℝ) (s : ℝ) (u : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..R,
    (r * (deriv u r) ^ 2 + ((n : ℝ) ^ 2 / r) * (u r) ^ 2
      - r * V r * (u r) ^ 2 - s * (r / 2) * (u r) ^ 4)

/-- Saddle-point action functional with prescribed propagation constant $\beta \in \mathbb{R}$:
$I_\beta(u) = \frac{1}{2} \int_0^R \left( r (u')^2 + \frac{n^2}{r} u^2 + (\beta - V) r u^2
- \frac{r}{2} u^4 \right) dr$. -/
def saddleAction (R : ℝ) (n : ℤ) (V : ℝ → ℝ) (β : ℝ) (u : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..R,
    (r * (deriv u r) ^ 2 + ((n : ℝ) ^ 2 / r) * (u r) ^ 2
      + (β - V r) * r * (u r) ^ 2 - (r / 2) * (u r) ^ 4)

/-- Definitional unfolding of `beamPower`. -/
theorem beamPower_def (R : ℝ) (u : ℝ → ℝ) :
    beamPower R u = 2 * Real.pi * ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 := by
  unfold beamPower; rfl

/-- Definitional unfolding of `vortexEnergy`. -/
theorem vortexEnergy_def (R : ℝ) (u : ℝ → ℝ) :
    vortexEnergy R u = (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..R,
      (r * (deriv u r) ^ 2 + (u r) ^ 2 / r + (r / 2) * (u r) ^ 4) := by
  unfold vortexEnergy; rfl

/-- Definitional unfolding of `HasFiniteEnergy`. -/
theorem hasFiniteEnergy_def (R : ℝ) (u : ℝ → ℝ) :
    HasFiniteEnergy R u =
      (IntegrableOn (fun r ↦ r * (deriv u r) ^ 2) (Ioc 0 R) ∧
       IntegrableOn (fun r ↦ (u r) ^ 2 / r) (Ioc 0 R) ∧
       IntegrableOn (fun r ↦ r * (u r) ^ 4) (Ioc 0 R)) := by
  unfold HasFiniteEnergy; rfl

/-- Simp characterization of `HasFiniteEnergy`. -/
@[simp]
lemma hasFiniteEnergy_iff {R : ℝ} {u : ℝ → ℝ} :
    HasFiniteEnergy R u ↔
      IntegrableOn (fun r ↦ r * (deriv u r) ^ 2) (Ioc 0 R) ∧
      IntegrableOn (fun r ↦ (u r) ^ 2 / r) (Ioc 0 R) ∧
      IntegrableOn (fun r ↦ r * (u r) ^ 4) (Ioc 0 R) := Iff.rfl

/-- Definitional unfolding of `IsAdmissible`. -/
theorem isAdmissible_def (R : ℝ) (u : ℝ → ℝ) :
    IsAdmissible R u =
      (AbsolutelyContinuousOnInterval u 0 R ∧ u 0 = 0 ∧ u R = 0 ∧ HasFiniteEnergy R u) := by
  unfold IsAdmissible; rfl

/-- Simp characterization of `IsAdmissible`. -/
@[simp]
lemma isAdmissible_iff {R : ℝ} {u : ℝ → ℝ} :
    IsAdmissible R u ↔
      AbsolutelyContinuousOnInterval u 0 R ∧ u 0 = 0 ∧ u R = 0 ∧ HasFiniteEnergy R u := Iff.rfl

/-- Definitional unfolding of `actionFunctional`. -/
theorem actionFunctional_def (R : ℝ) (n : ℤ) (V : ℝ → ℝ) (s : ℝ) (u : ℝ → ℝ) :
    actionFunctional R n V s u = (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..R,
      (r * (deriv u r) ^ 2 + ((n : ℝ) ^ 2 / r) * (u r) ^ 2
        - r * V r * (u r) ^ 2 - s * (r / 2) * (u r) ^ 4) := by
  unfold actionFunctional; rfl

/-- Definitional unfolding of `saddleAction`. -/
theorem saddleAction_def (R : ℝ) (n : ℤ) (V : ℝ → ℝ) (β : ℝ) (u : ℝ → ℝ) :
    saddleAction R n V β u = (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..R,
      (r * (deriv u r) ^ 2 + ((n : ℝ) ^ 2 / r) * (u r) ^ 2
        + (β - V r) * r * (u r) ^ 2 - (r / 2) * (u r) ^ 4) := by
  unfold saddleAction; rfl

@[simp]
theorem beamPower_zero (R : ℝ) : beamPower R (0 : ℝ → ℝ) = 0 := by
  simp [beamPower_def]

@[simp]
theorem beamPower_abs (R : ℝ) (u : ℝ → ℝ) : beamPower R (fun r ↦ |u r|) = beamPower R u := by
  simp [beamPower_def]

@[simp]
theorem beamPower_neg (R : ℝ) (u : ℝ → ℝ) : beamPower R (-u) = beamPower R u := by
  simp [beamPower_def]

@[simp]
theorem beamPower_smul (R c : ℝ) (u : ℝ → ℝ) :
    beamPower R (fun r ↦ c * u r) = c ^ 2 * beamPower R u := by
  simp only [beamPower_def]
  have h : (fun r ↦ r * (c * u r) ^ 2) = fun r ↦ c ^ 2 * (r * (u r) ^ 2) := by
    ext r; ring
  rw [h, intervalIntegral.integral_const_mul]
  ring

/-- Nonnegativity of beam power for $0 \le R$. -/
theorem beamPower_nonneg {R : ℝ} (hR : 0 ≤ R) (u : ℝ → ℝ) : 0 ≤ beamPower R u := by
  rw [beamPower_def]
  refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg hR fun r hr ↦ ?_
  have hr0 : 0 ≤ r := hr.1
  positivity

/-- The zero function has finite energy. -/
theorem hasFiniteEnergy_zero (R : ℝ) : HasFiniteEnergy R (0 : ℝ → ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- The zero function is admissible. -/
theorem isAdmissible_zero (R : ℝ) : IsAdmissible R (0 : ℝ → ℝ) := by
  refine ⟨?_, rfl, rfl, hasFiniteEnergy_zero R⟩
  exact (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval

/-! ### Classical two-point boundary value problem -/

/-- Classical solution of the radial $n$-vortex two-point boundary value problem
$(r u_r)_r - \frac{n^2}{r} u + r (V(r) + s u(r)^2) u(r) = \beta r u(r)$ on $(0, R)$
with boundary conditions $u(0) = u(R) = 0$.
Taking $s = 1$ gives the focusing BVP and $s = -1$ gives the defocusing BVP. -/
def IsVortexSolution (R : ℝ) (n : ℤ) (V : ℝ → ℝ) (s β : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc 0 R) ∧
  ContDiffOn ℝ 2 u (Ioo 0 R) ∧
  u 0 = 0 ∧
  u R = 0 ∧
  ∀ r ∈ Ioo 0 R,
    deriv (fun t ↦ t * deriv u t) r - ((n : ℝ) ^ 2 / r) * u r +
      r * (V r + s * (u r) ^ 2) * u r = β * r * u r

/-- Definitional unfolding of `IsVortexSolution`. -/
theorem isVortexSolution_def (R : ℝ) (n : ℤ) (V : ℝ → ℝ) (s β : ℝ) (u : ℝ → ℝ) :
    IsVortexSolution R n V s β u =
      (ContinuousOn u (Icc 0 R) ∧
       ContDiffOn ℝ 2 u (Ioo 0 R) ∧
       u 0 = 0 ∧
       u R = 0 ∧
       ∀ r ∈ Ioo 0 R,
         deriv (fun t ↦ t * deriv u t) r - ((n : ℝ) ^ 2 / r) * u r +
           r * (V r + s * (u r) ^ 2) * u r = β * r * u r) := by
  unfold IsVortexSolution; rfl

/-- Simp characterization of `IsVortexSolution`. -/
@[simp]
lemma isVortexSolution_iff {R : ℝ} {n : ℤ} {V : ℝ → ℝ} {s β : ℝ} {u : ℝ → ℝ} :
    IsVortexSolution R n V s β u ↔
      ContinuousOn u (Icc 0 R) ∧
      ContDiffOn ℝ 2 u (Ioo 0 R) ∧
      u 0 = 0 ∧
      u R = 0 ∧
      ∀ r ∈ Ioo 0 R,
        deriv (fun t ↦ t * deriv u t) r - ((n : ℝ) ^ 2 / r) * u r +
          r * (V r + s * (u r) ^ 2) * u r = β * r * u r := Iff.rfl

/-- Negating a classical vortex solution yields another classical vortex solution. -/
theorem IsVortexSolution.neg {R : ℝ} {n : ℤ} {V : ℝ → ℝ} {s β : ℝ} {u : ℝ → ℝ}
    (hu : IsVortexSolution R n V s β u) : IsVortexSolution R n V s β (-u) := by
  rcases hu with ⟨hcont, hc2, h0, hR, hode⟩
  refine ⟨hcont.neg, hc2.neg, by simp [h0], by simp [hR], fun r hr ↦ ?_⟩
  have h1 : (fun t ↦ t * deriv (-u) t) = -(fun t ↦ t * deriv u t) := by
    ext t; simp [deriv.neg]
  rw [h1, deriv.neg]
  have hr_ode := hode r hr
  simp only [Pi.neg_apply, neg_sq]
  linarith

/-- Constrained minimization predicate for $I$ on $\{u \in \mathcal{A} \mid P(u) = P_0\}$. -/
def IsConstrainedMinimizer (R : ℝ) (n : ℤ) (V : ℝ → ℝ) (s P₀ : ℝ) (u : ℝ → ℝ) : Prop :=
  IsAdmissible R u ∧
  beamPower R u = P₀ ∧
  ∀ v : ℝ → ℝ, IsAdmissible R v → beamPower R v = P₀ →
    actionFunctional R n V s u ≤ actionFunctional R n V s v

/-- Definitional unfolding of `IsConstrainedMinimizer`. -/
theorem isConstrainedMinimizer_def (R : ℝ) (n : ℤ) (V : ℝ → ℝ) (s P₀ : ℝ) (u : ℝ → ℝ) :
    IsConstrainedMinimizer R n V s P₀ u =
      (IsAdmissible R u ∧
       beamPower R u = P₀ ∧
       ∀ v : ℝ → ℝ, IsAdmissible R v → beamPower R v = P₀ →
         actionFunctional R n V s u ≤ actionFunctional R n V s v) := by
  unfold IsConstrainedMinimizer; rfl

/-- Simp characterization of `IsConstrainedMinimizer`. -/
@[simp]
lemma isConstrainedMinimizer_iff {R : ℝ} {n : ℤ} {V : ℝ → ℝ} {s P₀ : ℝ} {u : ℝ → ℝ} :
    IsConstrainedMinimizer R n V s P₀ u ↔
      IsAdmissible R u ∧
      beamPower R u = P₀ ∧
      ∀ v : ℝ → ℝ, IsAdmissible R v → beamPower R v = P₀ →
        actionFunctional R n V s u ≤ actionFunctional R n V s v := Iff.rfl

end Papers.arxiv_1209_1449

end
