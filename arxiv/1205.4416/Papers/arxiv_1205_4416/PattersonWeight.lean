/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.CriticalExponent
public import Papers.arxiv_1205_4416.PattersonSullivanLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Patterson's Slowly Varying Weight Function for `apollonianSpinGroup`

Constructs Patterson's slowly varying weight function $h : \mathbb{R} \to \mathbb{R}$
(Patterson 1976, Lemma 3.1) for `apollonianSpinGroup` at its critical exponent
$\delta = \mathrm{apollonianCriticalExponent}$, unconditionally (without assuming divergence type):
- `pattersonSlowWeight`: piecewise-exponential weight $h(r) = \exp(\ell(r)) \ge 1$, monotone
  nondecreasing on $[0, \infty)$,
- `pattersonSlowWeight_slowly_varying`: for every $\varepsilon > 0$, there exists $R_0 \ge 0$ such
  that $h(r + t) \le e^{\varepsilon t} h(r)$ for all $r \ge R_0$ and $t \ge 0$,
- `apollonianWeightedPoincare_summable`: for every $s > \delta$,
  $P_h(s) = \sum_{\gamma \in \Gamma} h(d(\gamma \cdot j, j)) e^{-s d(\gamma \cdot j, j)}$
  is summable, and
- `apollonianWeightedPoincare_tendsto_atTop`: $P_h(\delta + 1/(n+1)) \to +\infty$ as $n \to \infty$.
-/

public section

namespace Papers.arxiv_1205_4416

open Finset Filter Topology Matrix

private lemma sl2GaussianToComplex_inj :
    Function.Injective (fun g : SpecialLinearGroup (Fin 2) GaussianInt ↦
      sl2GaussianToComplex g) := by
  intro g₁ g₂ h
  apply SpecialLinearGroup.ext
  intro i j
  have hij : (sl2GaussianToComplex g₁).val i j = (sl2GaussianToComplex g₂).val i j :=
    congr_fun (congr_fun (congr_arg Subtype.val h) i) j
  have hre : ((g₁.val i j).re : ℝ) = ((g₂.val i j).re : ℝ) := by
    have := congr_arg Complex.re hij
    simpa [sl2GaussianToComplex, gaussianToComplex] using this
  have him : ((g₁.val i j).im : ℝ) = ((g₂.val i j).im : ℝ) := by
    have := congr_arg Complex.im hij
    simpa [sl2GaussianToComplex, gaussianToComplex] using this
  exact Zsqrtd.ext (Int.cast_injective hre) (Int.cast_injective him)

private lemma exists_shell_sum_ge (r₀ ε M : ℝ) (_hr₀ : 0 ≤ r₀) (hε : 0 < ε) :
    ∃ r₁ : ℝ, r₀ + 1 ≤ r₁ ∧
      M ≤ ∑ g ∈ (apollonianSpinBall r₁ \ apollonianSpinBall r₀),
        pattersonWeight (apollonianCriticalExponent - ε) (sl2GaussianToComplex g) := by
  classical
  have hnot := not_apollonianPoincareBounded_of_lt_crit
    (show apollonianCriticalExponent - ε < apollonianCriticalExponent by linarith)
  dsimp only [apollonianPoincareBounded] at hnot
  push Not at hnot
  let S₀ : ℝ := ∑ g ∈ apollonianSpinBall r₀,
    pattersonWeight (apollonianCriticalExponent - ε) (sl2GaussianToComplex g)
  obtain ⟨R, hR_nn, hR_gt⟩ := hnot (S₀ + max M 0)
  let r₁ : ℝ := max R (r₀ + 1)
  refine ⟨r₁, le_max_right R (r₀ + 1), ?_⟩
  have hsub_R : apollonianSpinBall R ⊆ apollonianSpinBall r₁ := by
    intro g hg
    rw [mem_apollonianSpinBall] at hg ⊢
    exact ⟨hg.1.trans (le_max_left R (r₀ + 1)), hg.2⟩
  have hsub_r0 : apollonianSpinBall r₀ ⊆ apollonianSpinBall r₁ := by
    intro g hg
    rw [mem_apollonianSpinBall] at hg ⊢
    exact ⟨hg.1.trans (by linarith [le_max_right R (r₀ + 1)]), hg.2⟩
  have hpoinc_eq : poincarePartial ((apollonianSpinBall R).image sl2GaussianToComplex)
      (apollonianCriticalExponent - ε) =
      ∑ g ∈ apollonianSpinBall R,
        pattersonWeight (apollonianCriticalExponent - ε) (sl2GaussianToComplex g) := by
    dsimp only [poincarePartial]
    exact Finset.sum_image fun a _ b _ hab ↦ sl2GaussianToComplex_inj hab
  have hsum_R_le : ∑ g ∈ apollonianSpinBall R,
        pattersonWeight (apollonianCriticalExponent - ε) (sl2GaussianToComplex g) ≤
      ∑ g ∈ apollonianSpinBall r₁,
        pattersonWeight (apollonianCriticalExponent - ε) (sl2GaussianToComplex g) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_R fun _ _ _ ↦ (Real.exp_pos _).le
  have hsplit : ∑ g ∈ apollonianSpinBall r₁,
        pattersonWeight (apollonianCriticalExponent - ε) (sl2GaussianToComplex g) =
      S₀ + ∑ g ∈ (apollonianSpinBall r₁ \ apollonianSpinBall r₀),
        pattersonWeight (apollonianCriticalExponent - ε) (sl2GaussianToComplex g) := by
    rw [← Finset.sum_sdiff hsub_r0, add_comm]
  rw [hpoinc_eq] at hR_gt
  have hle_max : M ≤ max M 0 := le_max_left M 0
  linarith

private noncomputable def pattersonStepAux : ℕ → {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2}
  | 0 => ⟨(0, 0), le_rfl, le_rfl⟩
  | k + 1 =>
    let prev := pattersonStepAux k
    let r₀ := prev.val.1
    let L₀ := prev.val.2
    let ε := (1 : ℝ) / ((k : ℝ) + 1)
    let hε : 0 < ε := by positivity
    let r₁ := Classical.choose
      (exists_shell_sum_ge r₀ ε (Real.exp (ε * r₀ - L₀)) prev.property.1 hε)
    let hr₁ := (Classical.choose_spec
      (exists_shell_sum_ge r₀ ε (Real.exp (ε * r₀ - L₀)) prev.property.1 hε)).1
    ⟨(r₁, L₀ + ε * (r₁ - r₀)), by linarith [prev.property.1], by
      have : 0 ≤ ε * (r₁ - r₀) := mul_nonneg hε.le (by linarith)
      linarith [prev.property.2]⟩

/-- The `k`-th knot `r_k` in Patterson's piecewise-exponential weight construction. -/
private noncomputable def pattersonKnot (k : ℕ) : ℝ := (pattersonStepAux k).val.1

/-- The `k`-th log-weight `L_k = log h(r_k)` at the `k`-th knot `r_k`. -/
private noncomputable def pattersonKnotLog (k : ℕ) : ℝ := (pattersonStepAux k).val.2

private lemma pattersonKnot_zero : pattersonKnot 0 = 0 := rfl
private lemma pattersonKnotLog_zero : pattersonKnotLog 0 = 0 := rfl

private lemma pattersonKnot_nonneg (k : ℕ) : 0 ≤ pattersonKnot k := (pattersonStepAux k).property.1
private lemma pattersonKnotLog_nonneg (k : ℕ) : 0 ≤ pattersonKnotLog k :=
  (pattersonStepAux k).property.2

private lemma pattersonKnot_succ_ge (k : ℕ) : pattersonKnot k + 1 ≤ pattersonKnot (k + 1) := by
  dsimp only [pattersonKnot, pattersonStepAux]
  exact (Classical.choose_spec
    (exists_shell_sum_ge (pattersonStepAux k).val.1 ((1 : ℝ) / ((k : ℝ) + 1))
      (Real.exp (((1 : ℝ) / ((k : ℝ) + 1)) * (pattersonStepAux k).val.1 -
        (pattersonStepAux k).val.2))
      (pattersonStepAux k).property.1 (by positivity))).1

private lemma pattersonKnotLog_succ (k : ℕ) :
    pattersonKnotLog (k + 1) =
      pattersonKnotLog k + (1 / ((k : ℝ) + 1)) * (pattersonKnot (k + 1) - pattersonKnot k) := rfl

private lemma pattersonKnot_ge_nat (k : ℕ) : (k : ℝ) ≤ pattersonKnot k := by
  induction k with
  | zero => simp [pattersonKnot_zero]
  | succ k ih =>
    push_cast
    linarith [pattersonKnot_succ_ge k]

private lemma pattersonKnot_strictMono : StrictMono pattersonKnot := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  linarith [pattersonKnot_succ_ge k]

private lemma pattersonKnot_shell_sum (k : ℕ) :
    1 ≤ ∑ g ∈ (apollonianSpinBall (pattersonKnot (k + 1)) \
          apollonianSpinBall (pattersonKnot k)),
      Real.exp (pattersonKnotLog k - (1 / ((k : ℝ) + 1)) * pattersonKnot k) *
        pattersonWeight (apollonianCriticalExponent - 1 / ((k : ℝ) + 1))
          (sl2GaussianToComplex g) := by
  have hspec := (Classical.choose_spec
    (exists_shell_sum_ge (pattersonStepAux k).val.1 ((1 : ℝ) / ((k : ℝ) + 1))
      (Real.exp (((1 : ℝ) / ((k : ℝ) + 1)) * (pattersonStepAux k).val.1 -
        (pattersonStepAux k).val.2))
      (pattersonStepAux k).property.1 (by positivity))).2
  change Real.exp (((1 : ℝ) / ((k : ℝ) + 1)) * pattersonKnot k - pattersonKnotLog k) ≤
    ∑ g ∈ (apollonianSpinBall (pattersonKnot (k + 1)) \ apollonianSpinBall (pattersonKnot k)),
      pattersonWeight (apollonianCriticalExponent - 1 / ((k : ℝ) + 1))
        (sl2GaussianToComplex g) at hspec
  rw [← Finset.mul_sum]
  have hpos : 0 < Real.exp (pattersonKnotLog k - (1 / ((k : ℝ) + 1)) * pattersonKnot k) :=
    Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hspec hpos.le
  rw [← Real.exp_add] at hmul
  have hzero : pattersonKnotLog k - 1 / ((k : ℝ) + 1) * pattersonKnot k +
      (1 / ((k : ℝ) + 1) * pattersonKnot k - pattersonKnotLog k) = 0 := by ring
  rw [hzero, Real.exp_zero] at hmul
  exact hmul

/-- Index `k` such that `pattersonKnot k ≤ r < pattersonKnot (k + 1)` (for `r ≥ 0`). -/
private noncomputable def pattersonIdx (r : ℝ) : ℕ :=
  open scoped Classical in
  Nat.find (show ∃ k : ℕ, r < pattersonKnot (k + 1) from
    ⟨Nat.floor (max r 0) + 1, by
      have h1 : r ≤ max r 0 := le_max_left r 0
      have h2 : max r 0 < (Nat.floor (max r 0) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : ((Nat.floor (max r 0) + 1 + 1 : ℕ) : ℝ) ≤
          pattersonKnot (Nat.floor (max r 0) + 1 + 1) := pattersonKnot_ge_nat _
      push_cast at h3
      linarith⟩)

private lemma lt_pattersonKnot_succ_idx (r : ℝ) : r < pattersonKnot (pattersonIdx r + 1) := by
  classical
  exact Nat.find_spec (show ∃ k : ℕ, r < pattersonKnot (k + 1) from
    ⟨Nat.floor (max r 0) + 1, by
      have h1 : r ≤ max r 0 := le_max_left r 0
      have h2 : max r 0 < (Nat.floor (max r 0) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : ((Nat.floor (max r 0) + 1 + 1 : ℕ) : ℝ) ≤
          pattersonKnot (Nat.floor (max r 0) + 1 + 1) := pattersonKnot_ge_nat _
      push_cast at h3
      linarith⟩)

private lemma pattersonKnot_idx_le {r : ℝ} (hr : 0 ≤ r) :
    pattersonKnot (pattersonIdx r) ≤ r := by
  classical
  cases h : pattersonIdx r with
  | zero => simpa [pattersonKnot_zero] using hr
  | succ m =>
    have hmin := Nat.find_min (show ∃ k : ℕ, r < pattersonKnot (k + 1) from
      ⟨Nat.floor (max r 0) + 1, by
        have h1 : r ≤ max r 0 := le_max_left r 0
        have h2 : max r 0 < (Nat.floor (max r 0) : ℝ) + 1 := Nat.lt_floor_add_one _
        have h3 : ((Nat.floor (max r 0) + 1 + 1 : ℕ) : ℝ) ≤
            pattersonKnot (Nat.floor (max r 0) + 1 + 1) := pattersonKnot_ge_nat _
        push_cast at h3
        linarith⟩) (show m < pattersonIdx r by omega)
    exact not_lt.mp hmin

private lemma pattersonIdx_eq_of_mem {r : ℝ} {k : ℕ}
    (hlo : pattersonKnot k ≤ r) (hhi : r < pattersonKnot (k + 1)) :
    pattersonIdx r = k := by
  have hr : 0 ≤ r := (pattersonKnot_nonneg k).trans hlo
  have h1 : pattersonKnot (pattersonIdx r) ≤ r := pattersonKnot_idx_le hr
  have h2 : r < pattersonKnot (pattersonIdx r + 1) := lt_pattersonKnot_succ_idx r
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : pattersonKnot (pattersonIdx r + 1) ≤ pattersonKnot k :=
      pattersonKnot_strictMono.monotone (Nat.succ_le_of_lt hlt)
    linarith
  · have : pattersonKnot (k + 1) ≤ pattersonKnot (pattersonIdx r) :=
      pattersonKnot_strictMono.monotone (Nat.succ_le_of_lt hgt)
    linarith

/-- Piecewise-linear log-weight $\ell(r) = \log h(r)$ for Patterson's construction. -/
private noncomputable def pattersonLogWeight (r : ℝ) : ℝ :=
  if r ≤ 0 then 0
  else
    let k := pattersonIdx r
    pattersonKnotLog k + (1 / ((k : ℝ) + 1)) * (r - pattersonKnot k)

/-- **Patterson's Slowly Varying Weight Function** $h(r) = \exp(\ell(r))$ for
`apollonianSpinGroup`. -/
noncomputable def pattersonSlowWeight (r : ℝ) : ℝ :=
  Real.exp (pattersonLogWeight r)

private lemma pattersonLogWeight_eq_on_interval {r : ℝ} {k : ℕ}
    (hlo : pattersonKnot k ≤ r) (hhi : r < pattersonKnot (k + 1)) :
    pattersonLogWeight r = pattersonKnotLog k + (1 / ((k : ℝ) + 1)) * (r - pattersonKnot k) := by
  by_cases hr0 : r ≤ 0
  · have hr_eq : r = 0 := le_antisymm hr0 ((pattersonKnot_nonneg k).trans hlo)
    have hk0 : k = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      linarith [pattersonKnot_ge_nat k]
    subst hk0; subst hr_eq
    simp [pattersonLogWeight, pattersonKnot_zero, pattersonKnotLog_zero]
  · simp only [pattersonLogWeight, hr0, ↓reduceIte, pattersonIdx_eq_of_mem hlo hhi]

private lemma pattersonLogWeight_at_knot (k : ℕ) :
    pattersonLogWeight (pattersonKnot k) = pattersonKnotLog k := by
  rw [pattersonLogWeight_eq_on_interval le_rfl (by linarith [pattersonKnot_succ_ge k])]
  ring

private lemma pattersonLogWeight_nonneg (r : ℝ) : 0 ≤ pattersonLogWeight r := by
  by_cases hr0 : r ≤ 0
  · simp [pattersonLogWeight, hr0]
  · simp only [pattersonLogWeight, hr0, ↓reduceIte]
    have hr : 0 ≤ r := le_of_not_ge hr0
    have hlo := pattersonKnot_idx_le hr
    have hlog := pattersonKnotLog_nonneg (pattersonIdx r)
    have hslope : 0 ≤ (1 : ℝ) / ((pattersonIdx r : ℝ) + 1) := by positivity
    nlinarith

theorem one_le_pattersonSlowWeight (r : ℝ) : 1 ≤ pattersonSlowWeight r :=
  Real.one_le_exp (pattersonLogWeight_nonneg r)

theorem pattersonSlowWeight_pos (r : ℝ) : 0 < pattersonSlowWeight r :=
  Real.exp_pos _

private lemma pattersonLogWeight_knot_mono {m n : ℕ} (hmn : m ≤ n) :
    pattersonKnotLog m ≤ pattersonKnotLog n := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i k _
    rw [pattersonKnotLog_succ]
    have hstep : 0 ≤ (1 / ((k : ℝ) + 1)) * (pattersonKnot (k + 1) - pattersonKnot k) :=
      mul_nonneg (by positivity) (by linarith [pattersonKnot_succ_ge k])
    linarith

private lemma pattersonLogWeight_knot_diff_le {N m n : ℕ} (hNm : N ≤ m) (hmn : m ≤ n) :
    pattersonKnotLog n - pattersonKnotLog m ≤
      (1 / ((N : ℝ) + 1)) * (pattersonKnot n - pattersonKnot m) := by
  induction hmn with
  | refl => simp
  | @step k hle ih =>
    rw [pattersonKnotLog_succ]
    have hNk : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : N ≤ k := hNm.trans hle
      exact_mod_cast Nat.add_le_add_right this 1
    have hslope : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hNk
    have hdiff : 0 ≤ pattersonKnot (k + 1) - pattersonKnot k := by
      linarith [pattersonKnot_succ_ge k]
    have hstep : (1 / ((k : ℝ) + 1)) * (pattersonKnot (k + 1) - pattersonKnot k) ≤
        (1 / ((N : ℝ) + 1)) * (pattersonKnot (k + 1) - pattersonKnot k) :=
      mul_le_mul_of_nonneg_right hslope hdiff
    linarith

private lemma pattersonLogWeight_mono {a b : ℝ} (hab : a ≤ b) :
    pattersonLogWeight a ≤ pattersonLogWeight b := by
  by_cases ha : a ≤ 0
  · rw [show pattersonLogWeight a = 0 by simp [pattersonLogWeight, ha]]
    exact pattersonLogWeight_nonneg b
  · have ha_pos : 0 < a := lt_of_not_ge ha
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have hka_lo : pattersonKnot (pattersonIdx a) ≤ a := pattersonKnot_idx_le ha_pos.le
    have hka_hi : a < pattersonKnot (pattersonIdx a + 1) := lt_pattersonKnot_succ_idx a
    have hkb_lo : pattersonKnot (pattersonIdx b) ≤ b := pattersonKnot_idx_le hb_pos.le
    have hkb_hi : b < pattersonKnot (pattersonIdx b + 1) := lt_pattersonKnot_succ_idx b
    rw [pattersonLogWeight_eq_on_interval hka_lo hka_hi,
      pattersonLogWeight_eq_on_interval hkb_lo hkb_hi]
    by_cases heq : pattersonIdx a = pattersonIdx b
    · rw [heq]
      have : 0 ≤ (1 : ℝ) / ((pattersonIdx b : ℝ) + 1) := by positivity
      nlinarith
    · have hlt : pattersonIdx a < pattersonIdx b := by
        by_contra hge
        push Not at hge
        have hgt : pattersonIdx b < pattersonIdx a := lt_of_le_of_ne hge (Ne.symm heq)
        have : pattersonKnot (pattersonIdx b + 1) ≤ pattersonKnot (pattersonIdx a) :=
          pattersonKnot_strictMono.monotone (Nat.succ_le_of_lt hgt)
        linarith
      have h1 : pattersonKnotLog (pattersonIdx a) +
            (1 / ((pattersonIdx a : ℝ) + 1)) * (a - pattersonKnot (pattersonIdx a)) ≤
          pattersonKnotLog (pattersonIdx a + 1) := by
        rw [pattersonKnotLog_succ]
        have : 0 ≤ (1 : ℝ) / ((pattersonIdx a : ℝ) + 1) := by positivity
        nlinarith
      have h2 : pattersonKnotLog (pattersonIdx a + 1) ≤ pattersonKnotLog (pattersonIdx b) :=
        pattersonLogWeight_knot_mono (Nat.succ_le_of_lt hlt)
      have h3 : 0 ≤ (1 / ((pattersonIdx b : ℝ) + 1)) * (b - pattersonKnot (pattersonIdx b)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith

theorem pattersonSlowWeight_mono {a b : ℝ} (hab : a ≤ b) :
    pattersonSlowWeight a ≤ pattersonSlowWeight b :=
  Real.exp_le_exp.mpr (pattersonLogWeight_mono hab)

private lemma pattersonLogWeight_lip_from_knot (N : ℕ) {a b : ℝ}
    (ha : pattersonKnot N ≤ a) (hab : a ≤ b) :
    pattersonLogWeight b - pattersonLogWeight a ≤ (1 / ((N : ℝ) + 1)) * (b - a) := by
  have ha_nn : 0 ≤ a := (pattersonKnot_nonneg N).trans ha
  have hb_nn : 0 ≤ b := ha_nn.trans hab
  have hka_lo : pattersonKnot (pattersonIdx a) ≤ a := pattersonKnot_idx_le ha_nn
  have hka_hi : a < pattersonKnot (pattersonIdx a + 1) := lt_pattersonKnot_succ_idx a
  have hkb_lo : pattersonKnot (pattersonIdx b) ≤ b := pattersonKnot_idx_le hb_nn
  have hkb_hi : b < pattersonKnot (pattersonIdx b + 1) := lt_pattersonKnot_succ_idx b
  have hN_le_ka : N ≤ pattersonIdx a := by
    by_contra hlt
    push Not at hlt
    have : pattersonKnot (pattersonIdx a + 1) ≤ pattersonKnot N :=
      pattersonKnot_strictMono.monotone (Nat.succ_le_of_lt hlt)
    linarith
  rw [pattersonLogWeight_eq_on_interval hka_lo hka_hi,
    pattersonLogWeight_eq_on_interval hkb_lo hkb_hi]
  have hslope_ka : (1 : ℝ) / ((pattersonIdx a : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hN_le_ka 1)
  by_cases heq : pattersonIdx a = pattersonIdx b
  · rw [heq] at hslope_ka ⊢
    nlinarith
  · have hlt : pattersonIdx a < pattersonIdx b := by
      by_contra hge
      push Not at hge
      have hgt : pattersonIdx b < pattersonIdx a := lt_of_le_of_ne hge (Ne.symm heq)
      have : pattersonKnot (pattersonIdx b + 1) ≤ pattersonKnot (pattersonIdx a) :=
        pattersonKnot_strictMono.monotone (Nat.succ_le_of_lt hgt)
      linarith
    have hN_le_kb : N ≤ pattersonIdx b := hN_le_ka.trans hlt.le
    have hslope_kb : (1 : ℝ) / ((pattersonIdx b : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hN_le_kb 1)
    have hmid := pattersonLogWeight_knot_diff_le (N := N) (hN_le_ka.trans (Nat.le_succ _))
      (Nat.succ_le_of_lt hlt)
    have hfirst : pattersonKnotLog (pattersonIdx a + 1) -
          (pattersonKnotLog (pattersonIdx a) +
            (1 / ((pattersonIdx a : ℝ) + 1)) * (a - pattersonKnot (pattersonIdx a))) ≤
        (1 / ((N : ℝ) + 1)) * (pattersonKnot (pattersonIdx a + 1) - a) := by
      rw [pattersonKnotLog_succ]
      have : pattersonKnot (pattersonIdx a + 1) - a ≥ 0 := by linarith
      nlinarith
    have hlast : (1 / ((pattersonIdx b : ℝ) + 1)) * (b - pattersonKnot (pattersonIdx b)) ≤
        (1 / ((N : ℝ) + 1)) * (b - pattersonKnot (pattersonIdx b)) :=
      mul_le_mul_of_nonneg_right hslope_kb (by linarith)
    linarith

/-- **Slowly Varying Property (Patterson 1976, Lemma 3.1)**:
for every $\varepsilon > 0$, there exists $R_0 \ge 0$ such that for all $r \ge R_0$ and all
$t \ge 0$, $h(r + t) \le e^{\varepsilon t} h(r)$. -/
theorem pattersonSlowWeight_slowly_varying {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ r t : ℝ, R₀ ≤ r → 0 ≤ t →
      pattersonSlowWeight (r + t) ≤ Real.exp (ε * t) * pattersonSlowWeight r := by
  let N : ℕ := Nat.ceil (1 / ε)
  refine ⟨pattersonKnot N, pattersonKnot_nonneg N, fun r t hr ht ↦ ?_⟩
  have hN_ge : 1 / ε < (N : ℝ) + 1 := by
    have : 1 / ε ≤ (N : ℝ) := Nat.le_ceil (1 / ε)
    linarith
  have hslope : (1 : ℝ) / ((N : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 < ε * ((N : ℝ) + 1) := by
      have := (div_lt_iff₀ hε).mp hN_ge
      linarith
    linarith
  have hlip := pattersonLogWeight_lip_from_knot N hr (by linarith : r ≤ r + t)
  dsimp only [pattersonSlowWeight]
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsub : r + t - r = t := by ring
  rw [hsub] at hlip
  have : (1 / ((N : ℝ) + 1)) * t ≤ ε * t := mul_le_mul_of_nonneg_right hslope ht
  linarith

/-- **Two-sided Slowly Varying Ratio Bound**:
for every $\varepsilon > 0$ and $B \ge 0$, there exists $R_0 \ge 0$ such that whenever
$r_1 \ge R_0$ and $|r_2 - r_1| \le B$,
$$e^{-\varepsilon B} \le \frac{h(r_2)}{h(r_1)} \le e^{\varepsilon B}.$$ -/
theorem pattersonSlowWeight_ratio_close {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ r₁ r₂ : ℝ, R₀ ≤ r₁ → |r₂ - r₁| ≤ B →
      Real.exp (-(ε * B)) * pattersonSlowWeight r₁ ≤ pattersonSlowWeight r₂ ∧
      pattersonSlowWeight r₂ ≤ Real.exp (ε * B) * pattersonSlowWeight r₁ := by
  obtain ⟨R₁, hR₁_nn, hsv⟩ := pattersonSlowWeight_slowly_varying hε
  refine ⟨R₁ + B, by linarith, fun r₁ r₂ hr₁ hdiff ↦ ?_⟩
  rw [abs_le] at hdiff
  have hr₂_ge : R₁ ≤ r₂ := by linarith
  have hr₁_ge : R₁ ≤ r₁ := by linarith
  constructor
  · rcases le_total r₂ r₁ with hle | hle
    · have h1 := hsv r₂ (r₁ - r₂) hr₂_ge (by linarith)
      rw [add_sub_cancel] at h1
      have h2 : Real.exp (ε * (r₁ - r₂)) ≤ Real.exp (ε * B) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hε.le)
      have h3 : pattersonSlowWeight r₁ ≤ Real.exp (ε * B) * pattersonSlowWeight r₂ :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (pattersonSlowWeight_pos r₂).le)
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(ε * B))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h4
      exact h4
    · have hmono := pattersonSlowWeight_mono hle
      have hexp : Real.exp (-(ε * B)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact (mul_le_of_le_one_left (pattersonSlowWeight_pos r₁).le hexp).trans hmono
  · rcases le_total r₁ r₂ with hle | hle
    · have h1 := hsv r₁ (r₂ - r₁) hr₁_ge (by linarith)
      rw [add_sub_cancel] at h1
      have h2 : Real.exp (ε * (r₂ - r₁)) ≤ Real.exp (ε * B) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hε.le)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (pattersonSlowWeight_pos r₁).le)
    · have hmono := pattersonSlowWeight_mono hle
      have hexp : 1 ≤ Real.exp (ε * B) := Real.one_le_exp (by positivity)
      exact hmono.trans (le_mul_of_one_le_left (pattersonSlowWeight_pos r₁).le hexp)

/-! ### Modified Poincaré Series $P_h(s)$ -/

/-- The $h$-weighted Patterson–Sullivan term for $\gamma \in \Gamma$ at exponent $s$:
$w_h(s, \gamma) = h(d(\gamma \cdot j, j)) \, e^{-s \, d(\gamma \cdot j, j)}$. -/
@[expose] noncomputable def pattersonWeightedTerm (s : ℝ) (γ : apollonianSpinGroup) : ℝ :=
  pattersonSlowWeight (h3Dist (h3Act (sl2GaussianToComplex γ.val) h3Basepoint) h3Basepoint) *
    pattersonWeight s (sl2GaussianToComplex γ.val)

theorem pattersonWeightedTerm_pos (s : ℝ) (γ : apollonianSpinGroup) :
    0 < pattersonWeightedTerm s γ :=
  mul_pos (pattersonSlowWeight_pos _) (Real.exp_pos _)

/-- The $h$-weighted Poincaré series $P_h(s) = \sum_{\gamma \in \Gamma} h(d(\gamma j, j))
e^{-s d(\gamma j, j)}$. -/
@[expose] noncomputable def apollonianWeightedPoincare (s : ℝ) : ℝ :=
  ∑' γ : apollonianSpinGroup, pattersonWeightedTerm s γ

/-- For every $s > \delta$, the $h$-weighted Poincaré series $P_h(s)$ is summable. -/
theorem apollonianWeightedPoincare_summable {s : ℝ} (hs : apollonianCriticalExponent < s) :
    Summable (pattersonWeightedTerm s) := by
  let ε : ℝ := (s - apollonianCriticalExponent) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hs' : apollonianCriticalExponent < s - ε := by dsimp only [ε]; linarith
  obtain ⟨R₀, hR₀_nn, hsv⟩ := pattersonSlowWeight_slowly_varying hε
  let C : ℝ := pattersonSlowWeight R₀
  have hC_pos : 0 < C := pattersonSlowWeight_pos R₀
  have hbase := (apollonianPoincareSeries_summable hs').mul_left C
  refine Summable.of_nonneg_of_le (fun γ ↦ (pattersonWeightedTerm_pos s γ).le) (fun γ ↦ ?_) hbase
  dsimp only [pattersonWeightedTerm, pattersonWeight]
  set d := h3Dist (h3Act (sl2GaussianToComplex γ.val) h3Basepoint) h3Basepoint
  have hd_nn : 0 ≤ d := h3Dist_nonneg _ _
  have hh_le : pattersonSlowWeight d ≤ C * Real.exp (ε * d) := by
    rcases le_total d R₀ with hle | hle
    · have h1 : pattersonSlowWeight d ≤ C := pattersonSlowWeight_mono hle
      have h2 : 1 ≤ Real.exp (ε * d) := Real.one_le_exp (by positivity)
      exact h1.trans (le_mul_of_one_le_right hC_pos.le h2)
    · have h1 := hsv R₀ (d - R₀) le_rfl (by linarith)
      rw [add_sub_cancel] at h1
      have h2 : Real.exp (ε * (d - R₀)) ≤ Real.exp (ε * d) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc pattersonSlowWeight d
          ≤ Real.exp (ε * (d - R₀)) * C := h1
        _ ≤ Real.exp (ε * d) * C := mul_le_mul_of_nonneg_right h2 hC_pos.le
        _ = C * Real.exp (ε * d) := mul_comm _ _
  calc pattersonSlowWeight d * Real.exp (-s * d)
      ≤ (C * Real.exp (ε * d)) * Real.exp (-s * d) :=
        mul_le_mul_of_nonneg_right hh_le (Real.exp_pos _).le
    _ = C * (Real.exp (ε * d) * Real.exp (-s * d)) := by ring
    _ = C * Real.exp (-(s - ε) * d) := by
        rw [← Real.exp_add]; congr 2; ring

theorem one_le_apollonianWeightedPoincare {s : ℝ} (hs : apollonianCriticalExponent < s) :
    1 ≤ apollonianWeightedPoincare s := by
  have hsum := apollonianWeightedPoincare_summable hs
  have h1 := hsum.le_tsum (1 : apollonianSpinGroup)
    (fun γ _ ↦ (pattersonWeightedTerm_pos s γ).le)
  have hval : 1 ≤ pattersonWeightedTerm s (1 : apollonianSpinGroup) := by
    dsimp only [pattersonWeightedTerm, pattersonWeight]
    simp only [OneMemClass.coe_one, map_one, h3Act_one, h3Dist_self, mul_zero, Real.exp_zero,
      mul_one]
    exact one_le_pattersonSlowWeight 0
  exact hval.trans h1

theorem apollonianWeightedPoincare_pos {s : ℝ} (hs : apollonianCriticalExponent < s) :
    0 < apollonianWeightedPoincare s :=
  lt_of_lt_of_le one_pos (one_le_apollonianWeightedPoincare hs)

/-- **Divergence of the $h$-Weighted Poincaré Series as $s \to \delta^+$**:
for every $M \in \mathbb{R}$, there exists $\eta > 0$ such that for all
$s \in (\delta, \delta + \eta)$, $M \le P_h(s)$. -/
theorem apollonianWeightedPoincare_large_near_crit (M : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, apollonianCriticalExponent < s →
      s < apollonianCriticalExponent + η → M ≤ apollonianWeightedPoincare s := by
  classical
  let N : ℕ := Nat.ceil (max (2 * M) 1)
  have hN_ge : 2 * M ≤ (N : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  let R : ℝ := pattersonKnot N
  have hR_nn : 0 ≤ R := pattersonKnot_nonneg N
  let η : ℝ := Real.log 2 / (R + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη_pos : 0 < η := div_pos hlog2 (by linarith)
  refine ⟨η, hη_pos, fun s hs_gt hs_lt ↦ ?_⟩
  -- Lower bound the partial sum over the ball of radius `R = pattersonKnot N` at exponent `δ`
  have hball_delta : (N : ℝ) ≤ ∑ g ∈ apollonianSpinBall R,
      pattersonSlowWeight (h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint) *
        pattersonWeight apollonianCriticalExponent (sl2GaussianToComplex g) := by
    -- Sum over disjoint shells `k ∈ range N`
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) (fun k ↦
        apollonianSpinBall (pattersonKnot (k + 1)) \ apollonianSpinBall (pattersonKnot k)) := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hg₁ hg₂
      rw [Finset.mem_sdiff, mem_apollonianSpinBall, mem_apollonianSpinBall] at hg₁ hg₂
      have hd₁_hi : h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint ≤
          pattersonKnot (k₁ + 1) := hg₁.1.1
      have hd₁_lo : pattersonKnot k₁ <
          h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint := by
        by_contra hle; push Not at hle; exact hg₁.2 ⟨hle, hg₁.1.2⟩
      have hd₂_hi : h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint ≤
          pattersonKnot (k₂ + 1) := hg₂.1.1
      have hd₂_lo : pattersonKnot k₂ <
          h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint := by
        by_contra hle; push Not at hle; exact hg₂.2 ⟨hle, hg₂.1.2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := pattersonKnot_strictMono.monotone (Nat.succ_le_of_lt hlt)
        linarith
      · have := pattersonKnot_strictMono.monotone (Nat.succ_le_of_lt hgt)
        linarith
    have hsub : (Finset.range N).biUnion (fun k ↦
        apollonianSpinBall (pattersonKnot (k + 1)) \ apollonianSpinBall (pattersonKnot k)) ⊆
        apollonianSpinBall R := by
      intro g hg
      obtain ⟨k, hk, hgk⟩ := Finset.mem_biUnion.mp hg
      rw [Finset.mem_sdiff, mem_apollonianSpinBall] at hgk
      rw [mem_apollonianSpinBall]
      have hk_le : pattersonKnot (k + 1) ≤ R :=
        pattersonKnot_strictMono.monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
      exact ⟨hgk.1.1.trans hk_le, hgk.1.2⟩
    have hshell : ∀ k ∈ Finset.range N, (1 : ℝ) ≤
        ∑ g ∈ (apollonianSpinBall (pattersonKnot (k + 1)) \
            apollonianSpinBall (pattersonKnot k)),
          pattersonSlowWeight (h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint) *
            pattersonWeight apollonianCriticalExponent (sl2GaussianToComplex g) := by
      intro k _
      refine (pattersonKnot_shell_sum k).trans (Finset.sum_le_sum fun g hg ↦ ?_)
      rw [Finset.mem_sdiff, mem_apollonianSpinBall, mem_apollonianSpinBall] at hg
      set d := h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint
      have hd_lo : pattersonKnot k ≤ d := by
        by_contra hlt; push Not at hlt; exact hg.2 ⟨hlt.le, hg.1.2⟩
      have hd_hi : d ≤ pattersonKnot (k + 1) := hg.1.1
      have hlog_eq : pattersonKnotLog k + (1 / ((k : ℝ) + 1)) * (d - pattersonKnot k) ≤
          pattersonLogWeight d := by
        rcases lt_or_eq_of_le hd_hi with hlt | heq
        · rw [pattersonLogWeight_eq_on_interval hd_lo hlt]
        · rw [heq, pattersonLogWeight_at_knot, pattersonKnotLog_succ]
      dsimp only [pattersonSlowWeight, pattersonWeight]
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith
    calc (N : ℝ) = ∑ _k ∈ Finset.range N, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range N,
            ∑ g ∈ (apollonianSpinBall (pattersonKnot (k + 1)) \
              apollonianSpinBall (pattersonKnot k)),
              pattersonSlowWeight
                (h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint) *
                pattersonWeight apollonianCriticalExponent (sl2GaussianToComplex g) :=
          Finset.sum_le_sum hshell
      _ = ∑ g ∈ (Finset.range N).biUnion (fun k ↦
              apollonianSpinBall (pattersonKnot (k + 1)) \ apollonianSpinBall (pattersonKnot k)),
            pattersonSlowWeight
              (h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint) *
              pattersonWeight apollonianCriticalExponent (sl2GaussianToComplex g) :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ g ∈ apollonianSpinBall R,
            pattersonSlowWeight
              (h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint) *
              pattersonWeight apollonianCriticalExponent (sl2GaussianToComplex g) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            mul_nonneg (pattersonSlowWeight_pos _).le (Real.exp_pos _).le
  -- Lift the finite ball to a `Finset apollonianSpinGroup`
  let emb : {g // g ∈ apollonianSpinBall R} ↪ apollonianSpinGroup :=
    ⟨fun g ↦ ⟨g.val, ((mem_apollonianSpinBall R g.val).mp g.property).2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : apollonianSpinGroup ↦ x.val) h)⟩
  let F : Finset apollonianSpinGroup := (apollonianSpinBall R).attach.map emb
  have hF_sum : ∑ γ ∈ F, pattersonWeightedTerm s γ =
      ∑ g ∈ apollonianSpinBall R,
        pattersonSlowWeight (h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint) *
          pattersonWeight s (sl2GaussianToComplex g) := by
    rw [Finset.sum_map]
    exact Finset.sum_attach (apollonianSpinBall R) fun g ↦
      pattersonSlowWeight (h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint) *
        pattersonWeight s (sl2GaussianToComplex g)
  have hle_tsum : ∑ γ ∈ F, pattersonWeightedTerm s γ ≤ apollonianWeightedPoincare s :=
    (apollonianWeightedPoincare_summable hs_gt).sum_le_tsum F
      (fun γ _ ↦ (pattersonWeightedTerm_pos s γ).le)
  -- Compare `s` with `δ` on the finite ball of radius `R`: `exp (-s d) ≥ (1/2) * exp (-δ d)`
  have hhalf : (1 / 2 : ℝ) * ∑ g ∈ apollonianSpinBall R,
        pattersonSlowWeight (h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint) *
          pattersonWeight apollonianCriticalExponent (sl2GaussianToComplex g) ≤
      ∑ g ∈ apollonianSpinBall R,
        pattersonSlowWeight (h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint) *
          pattersonWeight s (sl2GaussianToComplex g) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg ↦ ?_
    set d := h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint
    have hd_le : d ≤ R := ((mem_apollonianSpinBall R g).mp hg).1
    have hd_nn : 0 ≤ d := h3Dist_nonneg _ _
    have hdiff_le : (s - apollonianCriticalExponent) * d ≤ Real.log 2 := by
      have h1 : (s - apollonianCriticalExponent) * d ≤
          (s - apollonianCriticalExponent) * (R + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : (s - apollonianCriticalExponent) * (R + 1) < η * (R + 1) :=
        mul_lt_mul_of_pos_right (by linarith) (by linarith)
      have h3 : η * (R + 1) = Real.log 2 := div_mul_cancel₀ _ (by linarith)
      linarith
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(s - apollonianCriticalExponent) * d) := by
      have : Real.exp (-(Real.log 2)) = 1 / 2 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      rw [← this]
      exact Real.exp_le_exp.mpr (by linarith)
    dsimp only [pattersonWeight]
    have hfac : Real.exp (-s * d) =
        Real.exp (-(s - apollonianCriticalExponent) * d) *
          Real.exp (-apollonianCriticalExponent * d) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hfac]
    have hpos_rest : 0 ≤ pattersonSlowWeight d * Real.exp (-apollonianCriticalExponent * d) :=
      mul_nonneg (pattersonSlowWeight_pos _).le (Real.exp_pos _).le
    calc 1 / 2 * (pattersonSlowWeight d * Real.exp (-apollonianCriticalExponent * d))
        ≤ Real.exp (-(s - apollonianCriticalExponent) * d) *
            (pattersonSlowWeight d * Real.exp (-apollonianCriticalExponent * d)) :=
          mul_le_mul_of_nonneg_right hexp_ge hpos_rest
      _ = pattersonSlowWeight d * (Real.exp (-(s - apollonianCriticalExponent) * d) *
            Real.exp (-apollonianCriticalExponent * d)) := by ring
  linarith

/-- For the sequence $s_n = \delta + 1/(n+1)$, $P_h(s_n) \to +\infty$ as $n \to \infty$. -/
theorem apollonianWeightedPoincare_tendsto_atTop :
    Tendsto (fun n : ℕ ↦ apollonianWeightedPoincare
      (apollonianCriticalExponent + 1 / ((n : ℝ) + 1))) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨η, hη, hlarge⟩ := apollonianWeightedPoincare_large_near_crit M
  refine ⟨Nat.ceil (1 / η), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 / ((n : ℝ) + 1) < η := by
    rw [div_lt_iff₀ hn_pos]
    have hceil : 1 / η ≤ (n : ℝ) := (Nat.le_ceil (1 / η)).trans (by exact_mod_cast hn)
    have h2 : 1 ≤ η * (n : ℝ) := by
      have := (div_le_iff₀ hη).mp hceil
      linarith
    linarith
  exact hlarge _ (lt_add_of_pos_right _ (by positivity)) (by linarith)

end Papers.arxiv_1205_4416
