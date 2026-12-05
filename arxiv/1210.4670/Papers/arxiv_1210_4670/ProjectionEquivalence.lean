module

/- Source paper attribution (adapted work):
   Creators/Authors: Shanwen Hu and Yifeng Xue.
   Title: Completeness of $n$--tuple of projections in $C^*$--algebras.
   Source: https://arxiv.org/abs/1210.4670 (arXiv:1210.4670v1, 2012-10-17).
   Copyright: Copyright (c) 2012 Shanwen Hu and Yifeng Xue, retained under CC BY 3.0.
   License: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
   https://creativecommons.org/licenses/by/3.0/ and
   https://creativecommons.org/licenses/by/3.0/legalcode.
   Disclaimer of warranties: Distributed without warranties (Sections 5--6 of CC BY 3.0).
   Modifications: This Lean 4 module is an AI-generated formalization adapted from the source.
   Non-endorsement: Provided without endorsement by the original authors or arXiv. -/

public import Papers.arxiv_1210_4670.JoinRepresentations

import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Section 4 (Part I): Equivalence Relations on $\mathbf{PC}_n(\mathcal{A})$ and Congruence Homotopy

This module formalizes the first half of Section 4 of Shanwen Hu and Yifeng Xue, *Completeness of
$n$--tuple of projections in $C^*$--algebras* (`arXiv:1210.4670v1`,
`main.tex`), covering:

* **Definition 4.1** (`\label{def5a}`, `Papers.arxiv_1210_4670.IsTupleEquiv`,
  `Papers.arxiv_1210_4670.IsTupleUnitaryEquiv`,
  `Papers.arxiv_1210_4670.IsTupleHomotopic`):
  componentwise Murray–von Neumann equivalence `~`, simultaneous unitary equivalence `~_u`, and
  homotopic equivalence `~_h` inside $\mathbf{PC}_n(\mathcal{A})$, together with the implications
  `~_h → ~` (via continuous unitary path lifting for projection paths) and
  `~_u → ~_h` when $\mathcal{U}(\mathcal{A})$ is path-connected.
* **Lemma 4.2** (`\label{lem5b}`,
  `Papers.arxiv_1210_4670.IsComplete.congruence_isComplete_and_isTupleHomotopic`):
  if $(P_1, \dots, P_n) \in \mathbf{PC}_n(\mathcal{A})$ and $C \in \mathcal{A}_+ \cap
  \mathcal{A}^\times$ satisfies $P_i C^2 P_i = P_i$ for all $i$, then
  $(C P_1 C, \dots, C P_n C) \in \mathbf{PC}_n(\mathcal{A})$ and
  $(P_1, \dots, P_n) \sim_h (C P_1 C, \dots, C P_n C)$ in $\mathbf{PC}_n(\mathcal{A})$.
* **Corollary 4.3** (`\label{coro5a}`,
  `Papers.arxiv_1210_4670.IsComplete.isTupleHomotopic_completeOrthogProj`):
  every $(P_1, \dots, P_n) \in \mathbf{PC}_n(\mathcal{A})$ is homotopically equivalent in
  $\mathbf{PC}_n(\mathcal{A})$ to its canonical orthogonal resolution
  $(A^{-1/2} P_1 A^{-1/2}, \dots, A^{-1/2} P_n A^{-1/2}) \in \mathbf{PO}_n(\mathcal{A})$.
* **Theorem 4.4** (`\label{th3}`,
  `Papers.arxiv_1210_4670.isTupleEquiv_tfae_of_isComplete`):
  three-way equivalence on $\mathbf{PC}_n(\mathcal{A})$ between $P \sim P'$, existence of
  $D \in \mathrm{GL}(\mathcal{A})$ satisfying $P_i D D^* P_i = P_i$ and $P'_i = D^* P_i D$, and
  factorization $P \sim_u S \sim_h P'$ through some $S \in \mathbf{PC}_n(\mathcal{A})$.

## Main declarations

- `Papers.arxiv_1210_4670.IsTupleEquiv`,
  `Papers.arxiv_1210_4670.IsTupleUnitaryEquiv`,
  `Papers.arxiv_1210_4670.IsTupleHomotopic`
- `Papers.arxiv_1210_4670.exists_continuous_unitary_path_of_projection_path`
- `Papers.arxiv_1210_4670.IsComplete.congruence_isComplete_and_isTupleHomotopic`
- `Papers.arxiv_1210_4670.IsComplete.isTupleHomotopic_completeOrthogProj`
- `Papers.arxiv_1210_4670.isTupleEquiv_tfae_of_isComplete`

## Source correspondence

- `main.tex`:
  - Definition 4.1 & remarks (`\label{def5a}`, lines 788–809):
    `Papers.arxiv_1210_4670.IsTupleEquiv`,
    `Papers.arxiv_1210_4670.IsTupleUnitaryEquiv`,
    `Papers.arxiv_1210_4670.IsTupleHomotopic`,
    `Papers.arxiv_1210_4670.IsTupleHomotopic.isTupleEquiv`,
    `Papers.arxiv_1210_4670.IsTupleUnitaryEquiv.isTupleHomotopic`.
  - Lemma 4.2 (`\label{lem5b}`, lines 811–834):
    `Papers.arxiv_1210_4670.IsComplete.congruence_isComplete_and_isTupleHomotopic`.
  - Corollary 4.3 (`\label{coro5a}`, lines 839–842):
    `Papers.arxiv_1210_4670.IsComplete.isTupleHomotopic_completeOrthogProj`.
  - Theorem 4.4 (`\label{th3}`, lines 844–880):
    `Papers.arxiv_1210_4670.isTupleEquiv_tfae_of_isComplete`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder unitInterval

namespace Papers.arxiv_1210_4670

open CStarAlgebra

/-! ### Section 4.1: Continuous Unitary Path Lifting for Projection Paths -/

section UnitaryPathLift

private lemma spectrum_one_sub_sq_proj_subset {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : ‖p - q‖ ≤ 1 / 2) :
    spectrum ℝ (1 - (p - q) ^ 2) ⊆ Set.Icc (3 / 4 : ℝ) 1 := by
  intro x hx
  by_cases hnt : Nontrivial A
  · have hnorm_sq : ‖(p - q) ^ 2‖ ≤ 1 / 4 := by
      calc ‖(p - q) ^ 2‖ ≤ ‖p - q‖ ^ 2 := norm_pow_le (p - q) 2
        _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpq 2
        _ = 1 / 4 := by norm_num
    have hsq_nn : 0 ≤ (p - q) ^ 2 := by
      rw [sq]
      nth_rw 1 [← (hp.isSelfAdjoint.sub hq.isSelfAdjoint).star_eq]
      exact star_mul_self_nonneg (p - q)
    have hx' : 1 - x ∈ spectrum ℝ ((p - q) ^ 2) := by
      rw [spectrum.mem_iff] at hx ⊢
      intro hu
      apply hx
      have heq : algebraMap ℝ A x - (1 - (p - q) ^ 2) =
          -(algebraMap ℝ A (1 - x) - (p - q) ^ 2) := by
        rw [map_sub, map_one]; abel
      exact heq ▸ hu.neg
    have hx1_nn : 0 ≤ 1 - x := spectrum_nonneg_of_nonneg hsq_nn hx'
    have hx1_le : ‖1 - x‖ ≤ ‖(p - q) ^ 2‖ := spectrum.norm_le_norm_of_mem hx'
    rw [Real.norm_eq_abs, abs_of_nonneg hx1_nn] at hx1_le
    exact ⟨by linarith, by linarith⟩
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    exact absurd (isUnit_of_subsingleton _) hx

private lemma continuous_closeProjUnitary_along {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {p : unitInterval → A} (hp_cont : Continuous p)
    (hp : ∀ t, IsStarProjection (p t)) (s₀ : unitInterval)
    {q : unitInterval → unitInterval} (hq_cont : Continuous q)
    (hq_close : ∀ t, ‖p s₀ - p (q t)‖ < 1 / 2) :
    Continuous fun t : unitInterval ↦
      (hp s₀).closeProjUnitary (hp (q t)) ((hq_close t).trans (by norm_num)) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous fun t : unitInterval ↦
    (((hp s₀).closeProjUnitary (hp (q t)) ((hq_close t).trans (by norm_num)) : unitary A) : A)
  have hcoe : (fun t : unitInterval ↦
      (((hp s₀).closeProjUnitary (hp (q t)) ((hq_close t).trans (by norm_num)) : unitary A) : A)) =
      fun t : unitInterval ↦
        closeProjIntertwiner (p s₀) (p (q t)) *
          cfc (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (1 - (p s₀ - p (q t)) ^ 2) := by
    ext1 t
    rw [IsStarProjection.coe_closeProjUnitary]
    congr 1
    exact CFC.rpow_eq_cfc_real
      (isStrictlyPositive_one_sub_sq_sub (hp s₀) (hp (q t))
        ((hq_close t).trans (by norm_num))).nonneg
  rw [hcoe]
  have hpq_cont : Continuous fun t : unitInterval ↦ p (q t) := hp_cont.comp hq_cont
  have hz_cont : Continuous fun t : unitInterval ↦ closeProjIntertwiner (p s₀) (p (q t)) := by
    have h1 : (fun t : unitInterval ↦ closeProjIntertwiner (p s₀) (p (q t))) =
        fun t ↦ p (q t) * p s₀ + (1 - p (q t)) * (1 - p s₀) := by
      funext t; exact closeProjIntertwiner_def (p s₀) (p (q t))
    rw [h1]
    exact (hpq_cont.mul continuous_const).add ((continuous_const.sub hpq_cont).mul continuous_const)
  have hs_cont : Continuous fun t : unitInterval ↦ 1 - (p s₀ - p (q t)) ^ 2 :=
    continuous_const.sub ((continuous_const.sub hpq_cont).pow 2)
  have hcfc_cont : Continuous fun t : unitInterval ↦
      cfc (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (1 - (p s₀ - p (q t)) ^ 2) := by
    refine Continuous.cfc' isCompact_Icc (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) hs_cont
      (fun t ↦ spectrum_one_sub_sq_proj_subset (hp s₀) (hp (q t)) (hq_close t).le) ?_ ?_
    · refine ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_
      linarith [hx.1]
    · exact fun t ↦ IsSelfAdjoint.sub (.one A)
        (((hp s₀).isSelfAdjoint.sub (hp (q t)).isSelfAdjoint).pow 2)
  exact hz_cont.mul hcfc_cont

private lemma closeProjUnitary_self_eq_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {p : A} (hp : IsStarProjection p) (hp0 : ‖p - p‖ < 1) :
    hp.closeProjUnitary hp hp0 = 1 := by
  ext
  rw [IsStarProjection.coe_closeProjUnitary, closeProjIntertwiner_self hp.isIdempotentElem,
    one_mul, sub_self, show (0 : A) ^ 2 = 0 by simp, sub_zero, CFC.one_rpow]
  rfl

/-- **Wegge–Olsen Corollary 5.2.9 (Unitary Path Lifting)**: for any norm-continuous path of
$*$-projections $p \colon [0, 1] \to \mathcal{A}$ in a unital complex $C^*$-algebra, there exists
a continuous unitary path $u \colon [0, 1] \to \mathcal{U}(\mathcal{A})$ such that $u(0) = 1$
and $u(t) p(0) u(t)^* = p(t)$ for every $t \in [0, 1]$. -/
theorem exists_continuous_unitary_path_of_projection_path {A : Type*} [CStarAlgebra A]
    (p : C(unitInterval, A)) (hp : ∀ t, IsStarProjection (p t)) :
    ∃ u : C(unitInterval, unitary A),
      u 0 = 1 ∧ ∀ t, (u t : A) * p 0 * star (u t : A) = p t := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hp_uc : UniformContinuous p := CompactSpace.uniformContinuous_of_continuous p.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hp_uc (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos
  let N : ℕ := k + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let pt : ℕ → unitInterval := fun m ↦
    ⟨min 1 ((m : ℝ) / (N : ℝ)),
      ⟨le_min zero_le_one (div_nonneg (Nat.cast_nonneg m) hN_pos.le), min_le_left _ _⟩⟩
  have hpt_zero : pt 0 = 0 := by ext; simp [pt]
  have hpt_N : pt N = 1 := by
    ext
    simp only [pt, Set.Icc.coe_one, div_self hN_pos.ne', min_self]
  have hpt_coe {m : ℕ} (hm : m ≤ N) : (pt m : ℝ) = (m : ℝ) / (N : ℝ) := by
    change min 1 ((m : ℝ) / (N : ℝ)) = (m : ℝ) / (N : ℝ)
    exact min_eq_right ((div_le_one hN_pos).mpr (by exact_mod_cast hm))
  have hstep : ∀ (m : ℕ), m ≤ N →
      ∃ u : C(unitInterval, unitary A),
        u 0 = 1 ∧
        (∀ t : unitInterval, (t : ℝ) ≤ (m : ℝ) / (N : ℝ) →
          (u t : A) * p 0 * star (u t : A) = p t) ∧
        (∀ t : unitInterval, (m : ℝ) / (N : ℝ) ≤ (t : ℝ) → u t = u (pt m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨ContinuousMap.const unitInterval (1 : unitary A), rfl, fun t ht ↦ ?_, fun t _ ↦ rfl⟩
      have ht0 : t = 0 := Subtype.ext (le_antisymm (by simpa using ht) t.2.1)
      subst ht0
      simp
    | succ m ih =>
      intro hmN
      obtain ⟨um, hum0, hum_conj, hum_const⟩ := ih (Nat.le_of_succ_le hmN)
      let a : ℝ := (m : ℝ) / (N : ℝ)
      let b : ℝ := ((m + 1 : ℕ) : ℝ) / (N : ℝ)
      have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
      have hb_le1 : b ≤ 1 := by
        dsimp only [b]
        exact (div_le_one hN_pos).mpr (by exact_mod_cast hmN)
      have hab : a ≤ b := by
        dsimp only [a, b]
        gcongr
        omega
      let q : unitInterval → unitInterval := fun t ↦
        ⟨min (max (t : ℝ) a) b,
          ⟨le_min (ha_nn.trans (le_max_right _ _)) (ha_nn.trans hab),
           (min_le_right _ _).trans hb_le1⟩⟩
      have hq_cont : Continuous q := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtype_val.max continuous_const).min continuous_const
      have hq_dist : ∀ t : unitInterval, dist (pt m) (q t) < δ := fun t ↦ by
        have hq_ge : a ≤ (q t : ℝ) := le_min (le_max_right _ _) hab
        have hq_le : (q t : ℝ) ≤ b := min_le_right _ _
        have hptm_eq : (pt m : ℝ) = a := hpt_coe (Nat.le_of_succ_le hmN)
        have hdiff : |(pt m : ℝ) - (q t : ℝ)| ≤ 1 / (N : ℝ) := by
          rw [hptm_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq_ge)]
          calc (q t : ℝ) - a ≤ b - a := sub_le_sub_right hq_le a
            _ = 1 / (N : ℝ) := by
                dsimp only [a, b]; push_cast; ring
        rw [Subtype.dist_eq, Real.dist_eq]
        exact hdiff.trans_lt (by simpa [N] using hk)
      have hq_close : ∀ t : unitInterval, ‖p (pt m) - p (q t)‖ < 1 / 2 := fun t ↦ by
        simpa [dist_eq_norm] using hδ (hq_dist t)
      let w : unitInterval → unitary A := fun t ↦
        (hp (pt m)).closeProjUnitary (hp (q t)) ((hq_close t).trans (by norm_num))
      have hw_cont : Continuous w :=
        continuous_closeProjUnitary_along p.continuous hp (pt m) hq_cont hq_close
      let u' : C(unitInterval, unitary A) :=
        ⟨fun t ↦ w t * um t, hw_cont.mul um.continuous⟩
      have hq_eq_ptm : ∀ t : unitInterval, (t : ℝ) ≤ a → q t = pt m := fun t ht ↦ by
        ext
        rw [hpt_coe (Nat.le_of_succ_le hmN)]
        change min (max (t : ℝ) a) b = a
        rw [max_eq_right ht, min_eq_left hab]
      have hw_eq_one : ∀ t : unitInterval, (t : ℝ) ≤ a → w t = 1 := fun t ht ↦ by
        have hqt := hq_eq_ptm t ht
        dsimp only [w]
        have heq : (hp (pt m)).closeProjUnitary (hp (q t)) ((hq_close t).trans (by norm_num)) =
            (hp (pt m)).closeProjUnitary (hp (pt m))
              ((by simp : ‖p (pt m) - p (pt m)‖ < 1)) := by
          apply Subtype.ext
          rw [IsStarProjection.coe_closeProjUnitary, IsStarProjection.coe_closeProjUnitary, hqt]
        exact heq.trans (closeProjUnitary_self_eq_one (hp (pt m)) _)
      refine ⟨u', ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · change w 0 * um 0 = 1
        rw [hw_eq_one 0 ha_nn, hum0, mul_one]
      · rcases le_or_gt (t : ℝ) a with hta | hat
        · change (w t * um t : unitary A).val * p 0 * star (w t * um t : unitary A).val = p t
          rw [hw_eq_one t hta, one_mul]
          exact hum_conj t hta
        · have hqt : q t = t := by
            ext
            change min (max (t : ℝ) a) b = (t : ℝ)
            rw [max_eq_left hat.le, min_eq_left ht]
          have hwt_conj : (w t : A) * p (pt m) * star (w t : A) = p t := by
            dsimp only [w]
            rw [IsStarProjection.closeProjUnitary_conj, hqt]
          have hum_t : um t = um (pt m) := hum_const t hat.le
          have hum_ptm : (um (pt m) : A) * p 0 * star (um (pt m) : A) = p (pt m) :=
            hum_conj (pt m) (hpt_coe (Nat.le_of_succ_le hmN)).le
          calc ((w t * um t : unitary A) : A) * p 0 * star ((w t * um t : unitary A) : A)
              = ((w t : A) * (um t : A)) * p 0 * star ((w t : A) * (um t : A)) := rfl
            _ = (w t : A) * ((um (pt m) : A) * p 0 * star (um (pt m) : A)) * star (w t : A) := by
                  rw [hum_t, star_mul]; simp only [mul_assoc]
            _ = (w t : A) * p (pt m) * star (w t : A) := by rw [hum_ptm]
            _ = p t := hwt_conj
      · have hqt : q t = pt (m + 1) := by
          ext
          rw [hpt_coe hmN]
          change min (max (t : ℝ) a) b = b
          rw [max_eq_left (hab.trans ht), min_eq_right ht]
        have hq_ptm1 : q (pt (m + 1)) = pt (m + 1) := by
          ext
          rw [hpt_coe hmN]
          change min (max (pt (m + 1) : ℝ) a) b = b
          rw [hpt_coe hmN, max_eq_left hab, min_self]
        have hwt : w t = w (pt (m + 1)) := by
          apply Subtype.ext
          dsimp only [w]
          rw [IsStarProjection.coe_closeProjUnitary, IsStarProjection.coe_closeProjUnitary,
            hqt, hq_ptm1]
        have hum_t : um t = um (pt m) := hum_const t (hab.trans ht)
        have hum_ptm1 : um (pt (m + 1)) = um (pt m) :=
          hum_const (pt (m + 1)) ((hpt_coe hmN).symm ▸ hab)
        change w t * um t = w (pt (m + 1)) * um (pt (m + 1))
        rw [hwt, hum_t, hum_ptm1]
  obtain ⟨u, hu0, hu_conj, _⟩ := hstep N le_rfl
  refine ⟨u, hu0, fun t ↦ hu_conj t ?_⟩
  rw [div_self hN_pos.ne']
  exact t.2.2

end UnitaryPathLift

/-! ### Section 4.2: Equivalence Relations on $\mathbf{PC}_n(\mathcal{A})$ (Definition 4.1) -/

section TupleRelations

section RelationsAlgebraic

variable {A : Type*} [Ring A] [StarRing A]

/-- **Definition 4.1(1)**: componentwise Murray–von Neumann equivalence
$P \sim P'$ between two $n$-tuples $P, P' : \mathrm{Fin}\, n \to \mathcal{A}$ via
$P_i = U_i^* U_i$ and $P'_i = U_i U_i^*$. -/
def IsTupleEquiv {n : ℕ} (P P' : Fin n → A) : Prop :=
  ∃ U : Fin n → A, ∀ i : Fin n, P i = star (U i) * U i ∧ P' i = U i * star (U i)

/-- Definitional unfolding of `IsTupleEquiv`. -/
theorem isTupleEquiv_def {n : ℕ} (P P' : Fin n → A) :
    IsTupleEquiv P P' =
      (∃ U : Fin n → A, ∀ i : Fin n, P i = star (U i) * U i ∧ P' i = U i * star (U i)) := rfl

/-- Characterization of `IsTupleEquiv`. -/
@[simp, grind =]
theorem isTupleEquiv_iff {n : ℕ} {P P' : Fin n → A} :
    IsTupleEquiv P P' ↔
      ∃ U : Fin n → A, ∀ i : Fin n, P i = star (U i) * U i ∧ P' i = U i * star (U i) := Iff.rfl

/-- Reflexivity of `IsTupleEquiv` on tuples of $*$-projections. -/
theorem IsTupleEquiv.refl {n : ℕ} {P : Fin n → A} (hP : ∀ i, IsStarProjection (P i)) :
    IsTupleEquiv P P :=
  ⟨P, fun i ↦ by
    rw [(hP i).isSelfAdjoint.star_eq, (hP i).isIdempotentElem.eq]
    exact ⟨rfl, rfl⟩⟩

/-- Symmetry of `IsTupleEquiv`. -/
theorem IsTupleEquiv.symm {n : ℕ} {P P' : Fin n → A} (h : IsTupleEquiv P P') :
    IsTupleEquiv P' P := by
  obtain ⟨U, hU⟩ := h
  exact ⟨fun i ↦ star (U i), fun i ↦
    ⟨by simpa only [star_star] using (hU i).2, by simpa only [star_star] using (hU i).1⟩⟩

/-- Transitivity of `IsTupleEquiv` for tuples of $*$-projections. -/
theorem IsTupleEquiv.trans {n : ℕ} {P Q R : Fin n → A}
    (hP : ∀ i, IsStarProjection (P i)) (hR : ∀ i, IsStarProjection (R i))
    (hPQ : IsTupleEquiv P Q) (hQR : IsTupleEquiv Q R) : IsTupleEquiv P R := by
  obtain ⟨U, hU⟩ := hPQ
  obtain ⟨V, hV⟩ := hQR
  refine ⟨fun i ↦ V i * U i, fun i ↦ ⟨?_, ?_⟩⟩
  · calc P i = P i * P i := (hP i).isIdempotentElem.eq.symm
      _ = (star (U i) * U i) * (star (U i) * U i) := by rw [(hU i).1]
      _ = star (U i) * (U i * star (U i)) * U i := by simp only [mul_assoc]
      _ = star (U i) * (star (V i) * V i) * U i := by rw [← (hU i).2, (hV i).1]
      _ = star (V i * U i) * (V i * U i) := by rw [star_mul]; simp only [mul_assoc]
  · calc R i = R i * R i := (hR i).isIdempotentElem.eq.symm
      _ = (V i * star (V i)) * (V i * star (V i)) := by rw [(hV i).2]
      _ = V i * (star (V i) * V i) * star (V i) := by simp only [mul_assoc]
      _ = V i * (U i * star (U i)) * star (V i) := by rw [← (hV i).1, (hU i).2]
      _ = (V i * U i) * star (V i * U i) := by rw [star_mul]; simp only [mul_assoc]

/-- **Definition 4.1(2)**: simultaneous unitary equivalence $P \sim_u P'$ via
$U P_i U^* = P'_i$ for some unitary $U \in \mathcal{U}(\mathcal{A})$. -/
def IsTupleUnitaryEquiv {n : ℕ} (P P' : Fin n → A) : Prop :=
  ∃ u : unitary A, ∀ i : Fin n, (u : A) * P i * star (u : A) = P' i

/-- Definitional unfolding of `IsTupleUnitaryEquiv`. -/
theorem isTupleUnitaryEquiv_def {n : ℕ} (P P' : Fin n → A) :
    IsTupleUnitaryEquiv P P' =
      (∃ u : unitary A, ∀ i : Fin n, (u : A) * P i * star (u : A) = P' i) := rfl

/-- Characterization of `IsTupleUnitaryEquiv`. -/
@[simp, grind =]
theorem isTupleUnitaryEquiv_iff {n : ℕ} {P P' : Fin n → A} :
    IsTupleUnitaryEquiv P P' ↔
      ∃ u : unitary A, ∀ i : Fin n, (u : A) * P i * star (u : A) = P' i := Iff.rfl

/-- Reflexivity of `IsTupleUnitaryEquiv`. -/
theorem IsTupleUnitaryEquiv.refl {n : ℕ} (P : Fin n → A) : IsTupleUnitaryEquiv P P :=
  ⟨1, fun i ↦ by simp⟩

/-- Symmetry of `IsTupleUnitaryEquiv`. -/
theorem IsTupleUnitaryEquiv.symm {n : ℕ} {P P' : Fin n → A} (h : IsTupleUnitaryEquiv P P') :
    IsTupleUnitaryEquiv P' P := by
  obtain ⟨u, hu⟩ := h
  refine ⟨star u, fun i ↦ ?_⟩
  calc (star u : unitary A).val * P' i * star (star u : unitary A).val
      = star (u : A) * ((u : A) * P i * star (u : A)) * (u : A) := by
          rw [← hu i, Unitary.coe_star, star_star]
    _ = (star (u : A) * (u : A)) * P i * (star (u : A) * (u : A)) := by simp only [mul_assoc]
    _ = P i := by rw [Unitary.coe_star_mul_self, one_mul, mul_one]

/-- Transitivity of `IsTupleUnitaryEquiv`. -/
theorem IsTupleUnitaryEquiv.trans {n : ℕ} {P Q R : Fin n → A}
    (hPQ : IsTupleUnitaryEquiv P Q) (hQR : IsTupleUnitaryEquiv Q R) : IsTupleUnitaryEquiv P R := by
  obtain ⟨u, hu⟩ := hPQ
  obtain ⟨v, hv⟩ := hQR
  refine ⟨v * u, fun i ↦ ?_⟩
  calc ((v * u : unitary A) : A) * P i * star ((v * u : unitary A) : A)
      = ((v : A) * (u : A)) * P i * star ((v : A) * (u : A)) := rfl
    _ = (v : A) * ((u : A) * P i * star (u : A)) * star (v : A) := by
          rw [star_mul]; simp only [mul_assoc]
    _ = R i := by rw [hu i, hv i]

/-- Simultaneous unitary equivalence implies componentwise Murray–von Neumann equivalence on
tuples of $*$-projections. -/
theorem IsTupleUnitaryEquiv.isTupleEquiv {n : ℕ} {P P' : Fin n → A}
    (hP : ∀ i, IsStarProjection (P i)) (h : IsTupleUnitaryEquiv P P') :
    IsTupleEquiv P P' := by
  obtain ⟨u, hu⟩ := h
  refine ⟨fun i ↦ (u : A) * P i, fun i ↦ ⟨?_, ?_⟩⟩
  · calc P i = P i * 1 * P i := by rw [mul_one, (hP i).isIdempotentElem.eq]
      _ = P i * (star (u : A) * (u : A)) * P i := by rw [Unitary.coe_star_mul_self]
      _ = (P i * star (u : A)) * ((u : A) * P i) := by simp only [mul_assoc]
      _ = star ((u : A) * P i) * ((u : A) * P i) := by
            rw [star_mul, (hP i).isSelfAdjoint.star_eq]
  · calc P' i = (u : A) * (P i * P i) * star (u : A) := by
            rw [(hP i).isIdempotentElem.eq, hu i]
      _ = ((u : A) * P i) * star ((u : A) * P i) := by
            rw [star_mul, (hP i).isSelfAdjoint.star_eq]; simp only [mul_assoc]

end RelationsAlgebraic

section UnitaryConjComplete

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Conjugating a completeSpace $n$-tuple of projections by a unitary $u \in
\mathcal{U}(\mathcal{A})$
yields a completeSpace $n$-tuple of projections. -/
theorem IsComplete.unitary_conj {n : ℕ} {P : Fin n → A} (hP : IsComplete P) (u : unitary A) :
    IsComplete (fun i ↦ (u : A) * P i * star (u : A)) := by
  let uA : Aˣ := ⟨(u : A), star (u : A), u.2.2, u.2.1⟩
  have hQ_ideal (i : Fin n) : rightIdealSubmodule ((u : A) * P i * star (u : A)) =
      (rightIdealSubmodule (P i)).map (LinearMap.mul ℂ A (uA : A)) := by
    rw [map_mul_rightIdealSubmodule]
    ext x
    simp only [mem_rightIdealSubmodule_iff]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨star (u : A) * y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨(u : A) * y, ?_⟩⟩
    · simpa only [uA, mul_assoc] using hy
    · calc ((u : A) * P i * star (u : A)) * ((u : A) * y)
          = (u : A) * P i * ((star (u : A) * (u : A)) * y) := by simp only [mul_assoc]
        _ = (u : A) * P i * y := by rw [Unitary.coe_star_mul_self, one_mul]
        _ = x := hy
  exact ⟨hP.1.unitary_conj u, isDirectSumDecomposition_of_unit_mul hP.2 uA hQ_ideal⟩

/-- Simultaneous unitary equivalence preserves completeness of projection tuples. -/
theorem IsTupleUnitaryEquiv.isComplete_iff {n : ℕ} {P P' : Fin n → A}
    (h : IsTupleUnitaryEquiv P P') : IsComplete P ↔ IsComplete P' := by
  refine ⟨fun hP ↦ ?_, fun hP' ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h
    have hfun : P' = fun i ↦ (u : A) * P i * star (u : A) := funext fun i ↦ (hu i).symm
    rw [hfun]
    exact hP.unitary_conj u
  · obtain ⟨u, hu⟩ := h.symm
    have hfun : P = fun i ↦ (u : A) * P' i * star (u : A) := funext fun i ↦ (hu i).symm
    rw [hfun]
    exact hP'.unitary_conj u

end UnitaryConjComplete

section HomotopyRelation

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [TopologicalSpace A]

/-- **Definition 4.1(3)**: homotopic equivalence $P \sim_h P'$ via a
norm-continuous path $F \colon [0, 1] \to \mathbf{PC}_n(\mathcal{A})$ from $P$ to $P'$. -/
def IsTupleHomotopic {n : ℕ} (P P' : Fin n → A) : Prop :=
  ∃ F : C(unitInterval, completeProjectionSet n A),
    (F 0 : Fin n → A) = P ∧ (F 1 : Fin n → A) = P'

/-- Definitional unfolding of `IsTupleHomotopic`. -/
theorem isTupleHomotopic_def {n : ℕ} (P P' : Fin n → A) :
    IsTupleHomotopic P P' =
      (∃ F : C(unitInterval, completeProjectionSet n A),
        (F 0 : Fin n → A) = P ∧ (F 1 : Fin n → A) = P') := rfl

/-- Characterization of `IsTupleHomotopic` via `Joined` in
`completeProjectionSet n A`. -/
theorem isTupleHomotopic_iff_joined {n : ℕ} {P P' : Fin n → A} :
    IsTupleHomotopic P P' ↔
      ∃ (hP : IsComplete P) (hP' : IsComplete P'),
        Joined (⟨P, hP⟩ : completeProjectionSet n A) ⟨P', hP'⟩ := by
  constructor
  · rintro ⟨F, hF0, hF1⟩
    have hP : IsComplete P := hF0 ▸ (F 0).2
    have hP' : IsComplete P' := hF1 ▸ (F 1).2
    refine ⟨hP, hP', ⟨{
      toFun := F
      continuous_toFun := F.continuous
      source' := Subtype.ext hF0
      target' := Subtype.ext hF1 }⟩⟩
  · rintro ⟨hP, hP', ⟨γ⟩⟩
    exact ⟨γ.toContinuousMap, congrArg Subtype.val γ.source, congrArg Subtype.val γ.target⟩

/-- Left endpoint of `IsTupleHomotopic P P'` is completeSpace. -/
theorem IsTupleHomotopic.isComplete_left {n : ℕ} {P P' : Fin n → A}
    (h : IsTupleHomotopic P P') : IsComplete P :=
  (isTupleHomotopic_iff_joined.mp h).1

/-- Right endpoint of `IsTupleHomotopic P P'` is completeSpace. -/
theorem IsTupleHomotopic.isComplete_right {n : ℕ} {P P' : Fin n → A}
    (h : IsTupleHomotopic P P') : IsComplete P' :=
  (isTupleHomotopic_iff_joined.mp h).2.1

/-- Reflexivity of `IsTupleHomotopic` for completeSpace projection tuples. -/
theorem IsTupleHomotopic.refl {n : ℕ} {P : Fin n → A} (hP : IsComplete P) :
    IsTupleHomotopic P P :=
  isTupleHomotopic_iff_joined.mpr ⟨hP, hP, Joined.refl _⟩

/-- Symmetry of `IsTupleHomotopic`. -/
theorem IsTupleHomotopic.symm {n : ℕ} {P P' : Fin n → A} (h : IsTupleHomotopic P P') :
    IsTupleHomotopic P' P := by
  obtain ⟨hP, hP', hjoined⟩ := isTupleHomotopic_iff_joined.mp h
  exact isTupleHomotopic_iff_joined.mpr ⟨hP', hP, hjoined.symm⟩

/-- Transitivity of `IsTupleHomotopic`. -/
theorem IsTupleHomotopic.trans {n : ℕ} {P Q R : Fin n → A}
    (hPQ : IsTupleHomotopic P Q) (hQR : IsTupleHomotopic Q R) : IsTupleHomotopic P R := by
  obtain ⟨hP, hQ, h1⟩ := isTupleHomotopic_iff_joined.mp hPQ
  obtain ⟨hQ', hR, h2⟩ := isTupleHomotopic_iff_joined.mp hQR
  exact isTupleHomotopic_iff_joined.mpr ⟨hP, hR, h1.trans h2⟩

end HomotopyRelation

section RelationImplications

/-- Homotopic equivalence in $\mathbf{PC}_n(\mathcal{A})$ implies componentwise Murray–von
Neumann equivalence: $P \sim_h P' \Rightarrow P \sim P'$ (Section 4, lines 803–805). -/
theorem IsTupleHomotopic.isTupleEquiv {A : Type*} [CStarAlgebra A] {n : ℕ} {P P' : Fin n → A}
    (h : IsTupleHomotopic P P') : IsTupleEquiv P P' := by
  obtain ⟨F, hF0, hF1⟩ := h
  have hex : ∀ i : Fin n, ∃ u : C(unitInterval, unitary A),
      u 0 = 1 ∧ ∀ t, (u t : A) * ((F 0 : Fin n → A) i) * star (u t : A) = (F t : Fin n → A) i :=
    fun i ↦ exists_continuous_unitary_path_of_projection_path
      ⟨fun t ↦ (F t : Fin n → A) i, (continuous_apply i).comp (continuous_subtype_val.comp
        F.continuous)⟩
      fun t ↦ ((F t).2.1.isStarProjection i)
  choose u hu0 hu_conj using hex
  refine ⟨fun i ↦ (u i 1 : A) * P i, fun i ↦ ⟨?_, ?_⟩⟩
  · have hP_proj : IsStarProjection (P i) := by
      have h0 : IsStarProjection ((F 0 : Fin n → A) i) := (F 0).2.1.isStarProjection i
      rwa [hF0] at h0
    calc P i = P i * 1 * P i := by rw [mul_one, hP_proj.isIdempotentElem.eq]
      _ = P i * (star (u i 1 : A) * (u i 1 : A)) * P i := by rw [Unitary.coe_star_mul_self]
      _ = (P i * star (u i 1 : A)) * ((u i 1 : A) * P i) := by simp only [mul_assoc]
      _ = star ((u i 1 : A) * P i) * ((u i 1 : A) * P i) := by
            rw [star_mul, hP_proj.isSelfAdjoint.star_eq]
  · have hP_proj : IsStarProjection (P i) := by
      have h0 : IsStarProjection ((F 0 : Fin n → A) i) := (F 0).2.1.isStarProjection i
      rwa [hF0] at h0
    have hconj1 : (u i 1 : A) * P i * star (u i 1 : A) = P' i := by
      simpa only [hF0, hF1] using hu_conj i 1
    calc P' i = (u i 1 : A) * (P i * P i) * star (u i 1 : A) := by
          rw [hP_proj.isIdempotentElem.eq, hconj1]
      _ = ((u i 1 : A) * P i) * star ((u i 1 : A) * P i) := by
          rw [star_mul, hP_proj.isSelfAdjoint.star_eq]; simp only [mul_assoc]

/-- When $\mathcal{U}(\mathcal{A})$ is path-connected, simultaneous unitary equivalence in
$\mathbf{PC}_n(\mathcal{A})$ implies homotopic equivalence: $P \sim_u P' \Rightarrow P \sim_h P'$
(Section 4, lines 806–809). -/
theorem IsTupleUnitaryEquiv.isTupleHomotopic {A : Type*} [CStarAlgebra A]
    [PathConnectedSpace (unitary A)] {n : ℕ} {P P' : Fin n → A}
    (hP : IsComplete P) (h : IsTupleUnitaryEquiv P P') : IsTupleHomotopic P P' := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨γ⟩ := PathConnectedSpace.joined (1 : unitary A) u
  have hcont_val : Continuous fun t : unitInterval ↦ (γ t : A) :=
    continuous_subtype_val.comp γ.continuous
  let F : C(unitInterval, completeProjectionSet n A) :=
    ⟨fun t ↦ ⟨fun i ↦ (γ t : A) * P i * star (γ t : A), hP.unitary_conj (γ t)⟩,
      Continuous.subtype_mk
        (continuous_pi fun i ↦ ((hcont_val.mul continuous_const).mul hcont_val.star)) _⟩
  refine ⟨F, ?_, ?_⟩
  · ext i; simp [F]
  · ext i; simp [F, hu i]

end RelationImplications

end TupleRelations

/-! ### Section 4.3: Congruence Homotopy (Lemma 4.2 and Corollary 4.3) -/

section CongruenceHomotopy

private lemma continuous_rpow_const_of_isUnit_nonneg {A X : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [TopologicalSpace X] {C : A} (hC_nn : 0 ≤ C)
    (hC_unit : IsUnit C) {f : X → ℝ} (hf : Continuous f) :
    Continuous fun x ↦ C ^ f x := by
  by_cases hnt : Nontrivial A
  · have hsp : IsStrictlyPositive C := IsStrictlyPositive.iff_of_unital.mpr ⟨hC_nn, hC_unit⟩
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let J : Set ℝ := Set.Icc (f x₀ - 1) (f x₀ + 1)
    let K : Set (ℝ × ℝ) := J ×ˢ spectrum ℝ C
    have hK_comp : IsCompact K := isCompact_Icc.prod (spectrum.isCompact C)
    have hpow_cont : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ p.1) K :=
      ContinuousOn.rpow continuousOn_snd continuousOn_fst fun p hp ↦
        Or.inl (hsp.spectrum_pos hp.2).ne'
    have huc := hK_comp.uniformContinuousOn_of_continuous hpow_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    have hnhds : ∀ᶠ x in 𝓝 x₀, |f x - f x₀| < min δ 1 := by
      have h1 := Metric.tendsto_nhds.mp (hf.continuousAt (x := x₀)) (min δ 1)
        (lt_min hδ_pos zero_lt_one)
      simpa only [Real.dist_eq] using h1
    refine hnhds.mono fun x hx ↦ ?_
    have hfx_J : f x ∈ J := ⟨by linarith [(abs_lt.mp hx).1, min_le_right δ 1],
      by linarith [(abs_lt.mp hx).2, min_le_right δ 1]⟩
    have hfx0_J : f x₀ ∈ J := ⟨by linarith, by linarith⟩
    have hcont_fx : ContinuousOn (fun lam : ℝ ↦ lam ^ f x) (spectrum ℝ C) :=
      ContinuousOn.rpow_const continuousOn_id fun _ hlam ↦ Or.inl (hsp.spectrum_pos hlam).ne'
    have hcont_fx0 : ContinuousOn (fun lam : ℝ ↦ lam ^ f x₀) (spectrum ℝ C) :=
      ContinuousOn.rpow_const continuousOn_id fun _ hlam ↦ Or.inl (hsp.spectrum_pos hlam).ne'
    have hsub_cfc : C ^ f x - C ^ f x₀ = cfc (fun lam : ℝ ↦ lam ^ f x - lam ^ f x₀) C := by
      rw [CFC.rpow_eq_cfc_real hC_nn, CFC.rpow_eq_cfc_real hC_nn,
        ← cfc_sub _ _ C hcont_fx hcont_fx0]
    have hnorm_le : ‖C ^ f x - C ^ f x₀‖ ≤ ε / 2 := by
      rw [hsub_cfc]
      refine norm_cfc_le (half_pos hε).le fun lam hlam ↦ ?_
      have hdist : dist (f x, lam) (f x₀, lam) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
        exact (Real.dist_eq _ _ ▸ hx).trans_le (min_le_left δ 1)
      have hlt := hδ (f x, lam) ⟨hfx_J, hlam⟩ (f x₀, lam) ⟨hfx0_J, hlam⟩ hdist
      simpa only [Real.dist_eq, Real.norm_eq_abs] using hlt.le
    rw [dist_eq_norm]
    exact hnorm_le.trans_lt (half_lt_self hε)
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, show (fun x ↦ C ^ f x) = fun _ ↦ C ^ f x₀ from
      funext fun _ ↦ Subsingleton.elim _ _]
    exact tendsto_const_nhds

private lemma continuous_kaplanskyOrthogonalize_comp {A X : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [TopologicalSpace X] {e : X → A} (he : Continuous e) :
    Continuous fun x ↦ kaplanskyOrthogonalize (e x) := by
  have hcoe : (fun x ↦ kaplanskyOrthogonalize (e x)) =
      fun x ↦ e x * star (e x) * Ring.inverse (kaplanskyWeight (e x)) := by
    ext1 x
    rw [kaplanskyOrthogonalize_def, ← Ring.inverse_unit (kaplanskyWeightUnit (e x)),
      coe_kaplanskyWeightUnit]
  rw [hcoe]
  refine (he.mul he.star).mul ?_
  rw [continuous_iff_continuousAt]
  intro x
  have hw_cont : Continuous fun y ↦ kaplanskyWeight (e y) := by
    have heq : (fun y ↦ kaplanskyWeight (e y)) =
        fun y ↦ 1 + star (e y - star (e y)) * (e y - star (e y)) := by
      ext1 y; exact kaplanskyWeight_def (e y)
    rw [heq]
    exact continuous_const.add ((he.sub he.star).star.mul (he.sub he.star))
  have hinv_at : ContinuousAt Ring.inverse (kaplanskyWeight (e x)) := by
    rw [← coe_kaplanskyWeightUnit (e x)]
    exact NormedRing.inverse_continuousAt (kaplanskyWeightUnit (e x))
  exact hinv_at.comp (f := fun y ↦ kaplanskyWeight (e y)) (x := x) hw_cont.continuousAt

/-- **Lemma 4.2**: if $(P_1, \dots, P_n) \in \mathbf{PC}_n(\mathcal{A})$ and
$C \in \mathcal{A}_+$ is invertible with $P_i C^2 P_i = P_i$ for every $i$, then
$(C P_1 C, \dots, C P_n C) \in \mathbf{PC}_n(\mathcal{A})$ and
$(P_1, \dots, P_n) \sim_h (C P_1 C, \dots, C P_n C)$ in $\mathbf{PC}_n(\mathcal{A})$. -/
theorem IsComplete.congruence_isComplete_and_isTupleHomotopic {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : ℕ} {P : Fin n → A} (hP : IsComplete P)
    {C : A} (hC_nn : 0 ≤ C) (hC_unit : IsUnit C)
    (hPCP : ∀ i : Fin n, P i * C ^ 2 * P i = P i) :
    IsComplete (fun i ↦ C * P i * C) ∧ IsTupleHomotopic P (fun i ↦ C * P i * C) := by
  let Q' : Fin n → A := fun i ↦ C * P i * C
  have hC_sa : IsSelfAdjoint C := hC_nn.isSelfAdjoint
  have hQ'_proj (i : Fin n) : IsStarProjection (Q' i) := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]
      dsimp only [Q']
      calc (C * P i * C) * (C * P i * C)
          = C * (P i * (C * C) * P i) * C := by simp only [mul_assoc]
        _ = C * P i * C := by rw [← sq, hPCP i]
    · rw [IsSelfAdjoint]
      dsimp only [Q']
      rw [star_mul, star_mul, hC_sa.star_eq, (hP.1.isStarProjection i).isSelfAdjoint.star_eq,
        mul_assoc]
  have huC : Aˣ := hC_unit.unit
  have hC_pos_cont : Continuous fun t : unitInterval ↦ C ^ (t : ℝ) :=
    continuous_rpow_const_of_isUnit_nonneg hC_nn hC_unit continuous_subtype_val
  have hC_neg_cont : Continuous fun t : unitInterval ↦ C ^ (-(t : ℝ)) :=
    continuous_rpow_const_of_isUnit_nonneg hC_nn hC_unit continuous_subtype_val.neg
  have hC_mul_inv (t : unitInterval) : C ^ (t : ℝ) * C ^ (-(t : ℝ)) = 1 := by
    rw [← CFC.rpow_add hC_unit, add_neg_cancel, CFC.rpow_zero C hC_nn]
  have hC_inv_mul (t : unitInterval) : C ^ (-(t : ℝ)) * C ^ (t : ℝ) = 1 := by
    rw [← CFC.rpow_add hC_unit, neg_add_cancel, CFC.rpow_zero C hC_nn]
  let Q : unitInterval → Fin n → A := fun t i ↦ C ^ (t : ℝ) * P i * C ^ (-(t : ℝ))
  have hQ_idem (t : unitInterval) (i : Fin n) : IsIdempotentElem (Q t i) := by
    rw [IsIdempotentElem]
    dsimp only [Q]
    calc (C ^ (t : ℝ) * P i * C ^ (-(t : ℝ))) * (C ^ (t : ℝ) * P i * C ^ (-(t : ℝ)))
        = C ^ (t : ℝ) * (P i * (C ^ (-(t : ℝ)) * C ^ (t : ℝ)) * P i) * C ^ (-(t : ℝ)) := by
            simp only [mul_assoc]
      _ = C ^ (t : ℝ) * P i * C ^ (-(t : ℝ)) := by
            rw [hC_inv_mul t, mul_one, (hP.1.isStarProjection i).isIdempotentElem.eq]
  let P_path : unitInterval → Fin n → A := fun t i ↦ kaplanskyOrthogonalize (Q t i)
  have hP_comp (t : unitInterval) : IsComplete (P_path t) := by
    have hP_proj (i : Fin n) : IsStarProjection (P_path t i) :=
      isStarProjection_kaplanskyOrthogonalize (hQ_idem t i)
    have hPQ (i : Fin n) : P_path t i * Q t i = Q t i :=
      kaplanskyOrthogonalize_mul_self (hQ_idem t i)
    have hQP (i : Fin n) : Q t i * P_path t i = P_path t i :=
      mul_kaplanskyOrthogonalize (hQ_idem t i)
    have hP_nt : IsProjectionTuple (P_path t) := by
      refine ⟨hP.1.1, fun i ↦ ⟨hP_proj i, fun h0 ↦ hP.1.ne_zero i ?_, fun h1 ↦ hP.1.ne_one i ?_⟩⟩
      · have hQ0 : Q t i = 0 := by rw [← hPQ i, h0, zero_mul]
        calc P i = (C ^ (-(t : ℝ)) * C ^ (t : ℝ)) * P i * (C ^ (-(t : ℝ)) * C ^ (t : ℝ)) := by
              rw [hC_inv_mul t, one_mul, mul_one]
          _ = C ^ (-(t : ℝ)) * Q t i * C ^ (t : ℝ) := by dsimp only [Q]; simp only [mul_assoc]
          _ = 0 := by rw [hQ0, mul_zero, zero_mul]
      · have hQ1 : Q t i = 1 := by
          have := hQP i
          rwa [h1, mul_one] at this
        calc P i = (C ^ (-(t : ℝ)) * C ^ (t : ℝ)) * P i * (C ^ (-(t : ℝ)) * C ^ (t : ℝ)) := by
              rw [hC_inv_mul t, one_mul, mul_one]
          _ = C ^ (-(t : ℝ)) * Q t i * C ^ (t : ℝ) := by dsimp only [Q]; simp only [mul_assoc]
          _ = 1 := by rw [hQ1, mul_one, hC_inv_mul t]
    let ut : Aˣ := ⟨C ^ (t : ℝ), C ^ (-(t : ℝ)), hC_mul_inv t, hC_inv_mul t⟩
    have h_ideal (i : Fin n) : rightIdealSubmodule (P_path t i) =
        (rightIdealSubmodule (P i)).map (LinearMap.mul ℂ A (ut : A)) := by
      have hPQ_ideal : rightIdealSubmodule (P_path t i) = rightIdealSubmodule (Q t i) :=
        rightIdealSubmodule_eq_of_mul_eq (hPQ i) (hQP i)
      rw [hPQ_ideal, map_mul_rightIdealSubmodule]
      ext x
      simp only [mem_rightIdealSubmodule_iff]
      refine ⟨fun ⟨y, hy⟩ ↦ ⟨C ^ (-(t : ℝ)) * y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨C ^ (t : ℝ) * y, ?_⟩⟩
      · simpa only [ut, Q, mul_assoc] using hy
      · calc Q t i * (C ^ (t : ℝ) * y)
            = C ^ (t : ℝ) * P i * ((C ^ (-(t : ℝ)) * C ^ (t : ℝ)) * y) := by
                dsimp only [Q]; simp only [mul_assoc]
          _ = (ut : A) * P i * y := by rw [hC_inv_mul t, one_mul]
          _ = x := hy
    exact ⟨hP_nt, isDirectSumDecomposition_of_unit_mul hP.2 ut h_ideal⟩
  have hP_cont : Continuous fun t : unitInterval ↦ P_path t := by
    refine continuous_pi fun i ↦ continuous_kaplanskyOrthogonalize_comp ?_
    exact (hC_pos_cont.mul continuous_const).mul hC_neg_cont
  let F : C(unitInterval, completeProjectionSet n A) :=
    ⟨fun t ↦ ⟨P_path t, hP_comp t⟩, hP_cont.subtype_mk _⟩
  have hF0 : (F 0 : Fin n → A) = P := by
    ext i
    have hQ0 : Q 0 i = P i := by
      dsimp only [Q]
      simp [CFC.rpow_zero C hC_nn]
    change kaplanskyOrthogonalize (Q 0 i) = P i
    rw [hQ0, kaplanskyOrthogonalize_eq_self (hP.1.isStarProjection i)]
  have hF1 : (F 1 : Fin n → A) = Q' := by
    ext i
    have hC1 : C ^ (1 : ℝ) = C := CFC.rpow_one C hC_nn
    have hCm1 : C ^ (-(1 : ℝ)) = (↑hC_unit.unit⁻¹ : A) := by
      have hCu : C = (hC_unit.unit : A) := (IsUnit.unit_spec hC_unit).symm
      conv_lhs => rw [hCu]
      rw [show (-(1 : ℝ)) = -1 by norm_num]
      exact CFC.rpow_neg_one_eq_inv hC_unit.unit (hCu ▸ hC_nn)
    have hQ1 : Q 1 i = C * P i * (↑hC_unit.unit⁻¹ : A) := by
      dsimp only [Q]; simp only [Set.Icc.coe_one, hC1, hCm1]
    have hQ1_Q' : Q 1 i * Q' i = Q' i := by
      rw [hQ1]
      dsimp only [Q']
      calc (C * P i * (↑hC_unit.unit⁻¹ : A)) * (C * P i * C)
          = C * P i * (((↑hC_unit.unit⁻¹ : A) * (hC_unit.unit : A)) * P i) * C := by
              rw [IsUnit.unit_spec]; simp only [mul_assoc]
        _ = C * (P i * P i) * C := by rw [hC_unit.unit.inv_mul, one_mul]; simp only [mul_assoc]
        _ = C * P i * C := by rw [(hP.1.isStarProjection i).isIdempotentElem.eq]
    have hQ'_Q1 : Q' i * Q 1 i = Q 1 i := by
      rw [hQ1]
      dsimp only [Q']
      calc (C * P i * C) * (C * P i * (↑hC_unit.unit⁻¹ : A))
          = C * (P i * C ^ 2 * P i) * (↑hC_unit.unit⁻¹ : A) := by
              rw [sq]; simp only [mul_assoc]
        _ = C * P i * (↑hC_unit.unit⁻¹ : A) := by rw [hPCP i]
    exact (eq_kaplanskyOrthogonalize_of_mul_eq (hQ'_proj i) hQ1_Q' hQ'_Q1).symm
  exact ⟨by change IsComplete Q'; rw [← hF1]; exact (F 1).2, ⟨F, hF0, hF1⟩⟩

/-- **Corollary 4.3**: every completeSpace $n$-tuple
$(P_1, \dots, P_n) \in \mathbf{PC}_n(\mathcal{A})$ is homotopically equivalent in
$\mathbf{PC}_n(\mathcal{A})$ to its canonical orthogonal resolution
$(A^{-1/2} P_1 A^{-1/2}, \dots, A^{-1/2} P_n A^{-1/2}) \in \mathbf{PO}_n(\mathcal{A})$. -/
theorem IsComplete.isTupleHomotopic_completeOrthogProj {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : ℕ} {P : Fin n → A} (hP : IsComplete P) :
    IsTupleHomotopic P hP.completeOrthogProj := by
  let S : A := ∑ j, P j
  let C : A := S ^ (-(1 / 2 : ℝ))
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (hP.1.isStarProjection j).nonneg
  have hS_unit : IsUnit S := hP.hasInvertibleSum.2
  have hC_nn : 0 ≤ C := CFC.rpow_nonneg
  obtain ⟨hsqrt_C, hC_sqrt⟩ := sqrt_mul_rpow_neg_half hS_nn hS_unit
  have hC_unit : IsUnit C := isUnit_iff_exists.mpr ⟨CFC.sqrt S, hC_sqrt, hsqrt_C⟩
  have hC_sq : C ^ 2 = (↑hP.sumUnit⁻¹ : A) := by
    rw [sq]
    calc S ^ (-(1 / 2 : ℝ)) * S ^ (-(1 / 2 : ℝ))
        = S ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) := (CFC.rpow_add hS_unit).symm
      _ = S ^ (-1 : ℝ) := by norm_num
      _ = (hP.sumUnit : A) ^ (-1 : ℝ) := by rw [hP.coe_sumUnit]
      _ = (↑hP.sumUnit⁻¹ : A) := CFC.rpow_neg_one_eq_inv hP.sumUnit (hP.coe_sumUnit ▸ hS_nn)
  have hPCP : ∀ i : Fin n, P i * C ^ 2 * P i = P i := fun i ↦ by
    rw [hC_sq]
    exact hP.mul_inv_sum_mul_self hP.coe_sumUnit i
  have hfun : (fun i : Fin n ↦ C * P i * C) = hP.completeOrthogProj := by
    ext1 i; exact (hP.completeOrthogProj_def i).symm
  simpa only [hfun] using (hP.congruence_isComplete_and_isTupleHomotopic hC_nn hC_unit hPCP).2

end CongruenceHomotopy

/-! ### Section 4.4: Equivalence Characterization on $\mathbf{PC}_n(\mathcal{A})$ (Theorem 4.4) -/

section EquivalenceCharacterization

/-- **Theorem 4.4**: for completeSpace $n$-tuples $P, P' \in \mathbf{PC}_n(\mathcal{A})$
in a unital complex $C^*$-algebra $\mathcal{A}$, the following three conditions are equivalent:
1. $P \sim P'$ (`IsTupleEquiv P P'`).
2. There exists $D \in \mathrm{GL}(\mathcal{A})$ (`D : Aˣ`) such that $P_i D D^* P_i = P_i$ and
   $P'_i = D^* P_i D$ for all $i$.
3. There exists $S \in \mathbf{PC}_n(\mathcal{A})$ such that $P \sim_u S$ and $S \sim_h P'$. -/
theorem isTupleEquiv_tfae_of_isComplete {A : Type*} [CStarAlgebra A]
    {n : ℕ} {P P' : Fin n → A}
    (hP : IsComplete P) (hP' : IsComplete P') :
    List.TFAE [
      IsTupleEquiv P P',
      ∃ D : Aˣ, (∀ i : Fin n, P i * ((D : A) * star (D : A)) * P i = P i) ∧
        (∀ i : Fin n, P' i = star (D : A) * P i * (D : A)),
      ∃ S : Fin n → A, IsComplete S ∧ IsTupleUnitaryEquiv P S ∧ IsTupleHomotopic S P'] := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  tfae_have 1 → 2 := fun h1 ↦ by
    obtain ⟨U, hU⟩ := h1
    have hUP (i : Fin n) : U i * P i = U i := by
      have hsq : star (U i * (P i - 1)) * (U i * (P i - 1)) = 0 := by
        rw [star_mul, star_sub, star_one, (hP.1.isStarProjection i).isSelfAdjoint.star_eq]
        calc (P i - 1) * star (U i) * (U i * (P i - 1))
            = (P i - 1) * (star (U i) * U i) * (P i - 1) := by simp only [mul_assoc]
          _ = (P i - 1) * P i * (P i - 1) := by rw [← (hU i).1]
          _ = (P i * P i - P i) * (P i - 1) := by noncomm_ring
          _ = 0 := by rw [(hP.1.isStarProjection i).isIdempotentElem.eq, sub_self, zero_mul]
      have hn : ‖U i * (P i - 1)‖ = 0 := by
        have h2 : ‖U i * (P i - 1)‖ ^ 2 = 0 := by
          rw [sq, ← CStarRing.norm_star_mul_self, hsq, norm_zero]
        exact sq_eq_zero_iff.mp h2
      have hsub0 : U i * P i - U i = 0 := by
        have := norm_eq_zero.mp hn
        rwa [mul_sub, mul_one] at this
      exact sub_eq_zero.mp hsub0
    have hP'U (i : Fin n) : P' i * U i = U i := by
      have hsq : star (star ((P' i - 1) * U i)) * star ((P' i - 1) * U i) = 0 := by
        rw [star_star, star_mul, star_sub, star_one,
          (hP'.1.isStarProjection i).isSelfAdjoint.star_eq]
        calc (P' i - 1) * U i * (star (U i) * (P' i - 1))
            = (P' i - 1) * (U i * star (U i)) * (P' i - 1) := by simp only [mul_assoc]
          _ = (P' i - 1) * P' i * (P' i - 1) := by rw [← (hU i).2]
          _ = (P' i * P' i - P' i) * (P' i - 1) := by noncomm_ring
          _ = 0 := by rw [(hP'.1.isStarProjection i).isIdempotentElem.eq, sub_self, zero_mul]
      have hn : ‖(P' i - 1) * U i‖ = 0 := by
        have h2 : ‖(P' i - 1) * U i‖ ^ 2 = 0 := by
          rw [← norm_star ((P' i - 1) * U i), sq, ← CStarRing.norm_star_mul_self, hsq, norm_zero]
        exact sq_eq_zero_iff.mp h2
      have hsub0 : P' i * U i - U i = 0 := by
        have := norm_eq_zero.mp hn
        rwa [sub_mul, one_mul] at this
      exact sub_eq_zero.mp hsub0
    have hPU_star (i : Fin n) : P i * star (U i) = star (U i) := by
      have hs := congrArg star (hUP i)
      rwa [star_mul, (hP.1.isStarProjection i).isSelfAdjoint.star_eq] at hs
    have hUsP' (i : Fin n) : star (U i) * P' i = star (U i) := by
      have hs := congrArg star (hP'U i)
      rwa [star_mul, (hP'.1.isStarProjection i).isSelfAdjoint.star_eq] at hs
    let A0 : A := ∑ i, P i
    let A' : A := ∑ i, P' i
    have hA0_nn : 0 ≤ A0 := Finset.sum_nonneg fun i _ ↦ (hP.1.isStarProjection i).nonneg
    have hA'_nn : 0 ≤ A' := Finset.sum_nonneg fun i _ ↦ (hP'.1.isStarProjection i).nonneg
    have hA0_unit : IsUnit A0 := hP.hasInvertibleSum.2
    have hA'_unit : IsUnit A' := hP'.hasInvertibleSum.2
    let h : A := A0 ^ (-(1 / 2 : ℝ))
    let h' : A := A' ^ (-(1 / 2 : ℝ))
    let s0 : A := CFC.sqrt A0
    let s' : A := CFC.sqrt A'
    obtain ⟨hsqrt_h, hh_sqrt⟩ := sqrt_mul_rpow_neg_half hA0_nn hA0_unit
    obtain ⟨hsqrt_h', hh'_sqrt⟩ := sqrt_mul_rpow_neg_half hA'_nn hA'_unit
    have hs0_sq : s0 * s0 = A0 := CFC.sqrt_mul_sqrt_self A0 hA0_nn
    have hs'_sq : s' * s' = A' := CFC.sqrt_mul_sqrt_self A' hA'_nn
    have hh_sq : h * h = (↑hP.sumUnit⁻¹ : A) := by
      have hA0_eq : A0 = (hP.sumUnit : A) := hP.coe_sumUnit.symm
      dsimp only [h]
      rw [← CFC.rpow_add hA0_unit, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, hA0_eq]
      exact CFC.rpow_neg_one_eq_inv hP.sumUnit (hA0_eq ▸ hA0_nn)
    have hh'_sq : h' * h' = (↑hP'.sumUnit⁻¹ : A) := by
      have hA'_eq : A' = (hP'.sumUnit : A) := hP'.coe_sumUnit.symm
      dsimp only [h']
      rw [← CFC.rpow_add hA'_unit, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, hA'_eq]
      exact CFC.rpow_neg_one_eq_inv hP'.sumUnit (hA'_eq ▸ hA'_nn)
    have hh_sa : IsSelfAdjoint h := CFC.rpow_nonneg.isSelfAdjoint
    have hh'_sa : IsSelfAdjoint h' := CFC.rpow_nonneg.isSelfAdjoint
    let X : A := ∑ i : Fin n, P i * star (U i) * P' i
    have hX_star : star X = ∑ i : Fin n, P' i * U i * P i := by
      dsimp only [X]
      rw [star_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_mul, star_mul, star_star, (hP.1.isStarProjection i).isSelfAdjoint.star_eq,
        (hP'.1.isStarProjection i).isSelfAdjoint.star_eq, mul_assoc]
    let W : A := h * X * h'
    have hW_star_mul : star W * W = 1 := by
      have hmid : star X * (↑hP.sumUnit⁻¹ : A) * X = A' := by
        rw [hX_star, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [X]
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · calc P' i * U i * P i * (↑hP.sumUnit⁻¹ : A) * (P i * star (U i) * P' i)
              = P' i * U i * (P i * (↑hP.sumUnit⁻¹ : A) * P i) * star (U i) * P' i := by
                  simp only [mul_assoc]
            _ = (P' i * U i) * P i * (star (U i) * P' i) := by
                  rw [hP.mul_inv_sum_mul_self hP.coe_sumUnit i]; simp only [mul_assoc]
            _ = U i * (star (U i) * U i) * star (U i) := by
                  rw [hP'U i, hUsP' i, (hU i).1]
            _ = (U i * star (U i)) * (U i * star (U i)) := by simp only [mul_assoc]
            _ = P' i := by rw [← (hU i).2, (hP'.1.isStarProjection i).isIdempotentElem.eq]
        · intro j _ hji
          calc P' i * U i * P i * (↑hP.sumUnit⁻¹ : A) * (P j * star (U j) * P' j)
              = P' i * U i * (P i * (↑hP.sumUnit⁻¹ : A) * P j) * star (U j) * P' j := by
                  simp only [mul_assoc]
            _ = 0 := by rw [hP.mul_inv_sum_mul_of_ne hP.coe_sumUnit hji.symm, mul_zero,
                zero_mul, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      calc star W * W
          = (h' * star X * h) * (h * X * h') := by
              dsimp only [W]; rw [star_mul, star_mul, hh_sa.star_eq, hh'_sa.star_eq]
              simp only [mul_assoc]
        _ = h' * (star X * (h * h) * X) * h' := by simp only [mul_assoc]
        _ = h' * A' * h' := by rw [hh_sq, hmid]
        _ = (h' * s') * (s' * h') := by rw [← hs'_sq]; simp only [mul_assoc]
        _ = 1 := by rw [hh'_sqrt, hsqrt_h', mul_one]
    have hW_mul_star : W * star W = 1 := by
      have hmid : X * (↑hP'.sumUnit⁻¹ : A) * star X = A0 := by
        dsimp only [X]
        rw [hX_star, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · calc P i * star (U i) * P' i * (↑hP'.sumUnit⁻¹ : A) * (P' i * U i * P i)
              = P i * star (U i) * (P' i * (↑hP'.sumUnit⁻¹ : A) * P' i) * U i * P i := by
                  simp only [mul_assoc]
            _ = (P i * star (U i)) * P' i * (U i * P i) := by
                  rw [hP'.mul_inv_sum_mul_self hP'.coe_sumUnit i]; simp only [mul_assoc]
            _ = star (U i) * (U i * star (U i)) * U i := by
                  rw [hPU_star i, hUP i, (hU i).2]
            _ = (star (U i) * U i) * (star (U i) * U i) := by simp only [mul_assoc]
            _ = P i := by rw [← (hU i).1, (hP.1.isStarProjection i).isIdempotentElem.eq]
        · intro j _ hji
          calc P i * star (U i) * P' i * (↑hP'.sumUnit⁻¹ : A) * (P' j * U j * P j)
              = P i * star (U i) * (P' i * (↑hP'.sumUnit⁻¹ : A) * P' j) * U j * P j := by
                  simp only [mul_assoc]
            _ = 0 := by rw [hP'.mul_inv_sum_mul_of_ne hP'.coe_sumUnit hji.symm, mul_zero,
                zero_mul, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      calc W * star W
          = (h * X * h') * (h' * star X * h) := by
              dsimp only [W]; rw [star_mul, star_mul, hh_sa.star_eq, hh'_sa.star_eq]
              simp only [mul_assoc]
        _ = h * (X * (h' * h') * star X) * h := by simp only [mul_assoc]
        _ = h * A0 * h := by rw [hh'_sq, hmid]
        _ = (h * s0) * (s0 * h) := by rw [← hs0_sq]; simp only [mul_assoc]
        _ = 1 := by rw [hh_sqrt, hsqrt_h, mul_one]
    have hW_unit : IsUnit W := isUnit_iff_exists.mpr ⟨star W, hW_mul_star, hW_star_mul⟩
    have hh_unit : IsUnit h := isUnit_iff_exists.mpr ⟨s0, hh_sqrt, hsqrt_h⟩
    have hs'_unit : IsUnit s' := isUnit_iff_exists.mpr ⟨h', hsqrt_h', hh'_sqrt⟩
    let D_val : A := h * W * s'
    have hD_unit : IsUnit D_val := (hh_unit.mul hW_unit).mul hs'_unit
    let D : Aˣ := hD_unit.unit
    have hD_eq : (D : A) = (↑hP.sumUnit⁻¹ : A) * X := by
      rw [IsUnit.unit_spec]
      dsimp only [D_val, W]
      calc h * (h * X * h') * s' = (h * h) * X * (h' * s') := by simp only [mul_assoc]
        _ = (↑hP.sumUnit⁻¹ : A) * X := by rw [hh_sq, hh'_sqrt, mul_one]
    have hinv_sa : IsSelfAdjoint (↑hP.sumUnit⁻¹ : A) :=
      (CFC.inv_nonneg_of_nonneg hP.sumUnit (hP.coe_sumUnit ▸ hA0_nn)).isSelfAdjoint
    have hP'_eq : ∀ i : Fin n, P' i = star (D : A) * P i * (D : A) := fun i ↦ by
      rw [hD_eq, star_mul, hinv_sa.star_eq, hX_star]
      have hL : (∑ k : Fin n, P' k * U k * P k) * (↑hP.sumUnit⁻¹ : A) * P i =
          P' i * U i * P i := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_eq_single i]
        · calc P' i * U i * P i * (↑hP.sumUnit⁻¹ : A) * P i
              = (P' i * U i) * (P i * (↑hP.sumUnit⁻¹ : A) * P i) := by simp only [mul_assoc]
            _ = P' i * U i * P i := by rw [hP.mul_inv_sum_mul_self hP.coe_sumUnit i]
        · intro k _ hki
          calc P' k * U k * P k * (↑hP.sumUnit⁻¹ : A) * P i
              = (P' k * U k) * (P k * (↑hP.sumUnit⁻¹ : A) * P i) := by simp only [mul_assoc]
            _ = 0 := by rw [hP.mul_inv_sum_mul_of_ne hP.coe_sumUnit hki, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      symm
      calc ((∑ k : Fin n, P' k * U k * P k) * (↑hP.sumUnit⁻¹ : A)) * P i *
            ((↑hP.sumUnit⁻¹ : A) * X)
          = ((∑ k : Fin n, P' k * U k * P k) * (↑hP.sumUnit⁻¹ : A) * P i) *
            ((↑hP.sumUnit⁻¹ : A) * X) := by simp only [mul_assoc]
        _ = (P' i * U i * P i) * ((↑hP.sumUnit⁻¹ : A) * X) := by rw [hL]
        _ = ∑ j : Fin n, P' i * U i * (P i * (↑hP.sumUnit⁻¹ : A) * P j) * star (U j) * P' j := by
              dsimp only [X]; rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by simp only [mul_assoc]
        _ = P' i * U i * P i * star (U i) * P' i := by
              rw [Finset.sum_eq_single i]
              · rw [hP.mul_inv_sum_mul_self hP.coe_sumUnit i]
              · intro j _ hji
                rw [hP.mul_inv_sum_mul_of_ne hP.coe_sumUnit hji.symm, mul_zero, zero_mul,
                  zero_mul]
              · intro hi; exact absurd (Finset.mem_univ i) hi
        _ = U i * (star (U i) * U i) * star (U i) := by
              calc P' i * U i * P i * star (U i) * P' i
                  = (P' i * U i) * P i * (star (U i) * P' i) := by simp only [mul_assoc]
                _ = U i * (star (U i) * U i) * star (U i) := by
                      rw [hP'U i, hUsP' i, (hU i).1]
        _ = P' i := by
              calc U i * (star (U i) * U i) * star (U i)
                  = (U i * star (U i)) * (U i * star (U i)) := by simp only [mul_assoc]
                _ = P' i := by rw [← (hU i).2, (hP'.1.isStarProjection i).isIdempotentElem.eq]
    have hPDD_eq : ∀ i : Fin n, P i * ((D : A) * star (D : A)) * P i = P i := fun i ↦ by
      have hidem : (star (D : A) * P i * (D : A)) * (star (D : A) * P i * (D : A)) =
          star (D : A) * P i * (D : A) := by
        rw [← hP'_eq i, (hP'.1.isStarProjection i).isIdempotentElem.eq]
      have hconj : star (D : A) * (P i * ((D : A) * star (D : A)) * P i) * (D : A) =
          star (D : A) * P i * (D : A) := by
        simpa only [mul_assoc] using hidem
      have hLs : star (↑D⁻¹ : A) * star (D : A) = 1 := by
        rw [← star_mul, D.mul_inv, star_one]
      have h1 := congrArg (fun z : A ↦ star (↑D⁻¹ : A) * z * (↑D⁻¹ : A)) hconj
      calc P i * ((D : A) * star (D : A)) * P i
          = (star (↑D⁻¹ : A) * star (D : A)) * (P i * ((D : A) * star (D : A)) * P i) *
              ((D : A) * (↑D⁻¹ : A)) := by
              rw [hLs, D.mul_inv, one_mul, mul_one]
        _ = star (↑D⁻¹ : A) * (star (D : A) * (P i * ((D : A) * star (D : A)) * P i) *
              (D : A)) * (↑D⁻¹ : A) := by simp only [mul_assoc]
        _ = star (↑D⁻¹ : A) * (star (D : A) * P i * (D : A)) * (↑D⁻¹ : A) := h1
        _ = (star (↑D⁻¹ : A) * star (D : A)) * P i * ((D : A) * (↑D⁻¹ : A)) := by
              simp only [mul_assoc]
        _ = P i := by rw [hLs, D.mul_inv, one_mul, mul_one]
    exact ⟨D, hPDD_eq, hP'_eq⟩
  tfae_have 2 → 3 := fun ⟨D, hPDD, hP'eq⟩ ↦ by
    let E : A := (D : A) * star (D : A)
    have hE_nn : 0 ≤ E := mul_star_self_nonneg (D : A)
    have hE_unit : IsUnit E := D.isUnit.mul D.isUnit.star
    let hE : A := E ^ (-(1 / 2 : ℝ))
    let sE : A := CFC.sqrt E
    obtain ⟨hsE_hE, hhE_sE⟩ := sqrt_mul_rpow_neg_half hE_nn hE_unit
    have hsE_sq : sE * sE = E := CFC.sqrt_mul_sqrt_self E hE_nn
    have hhE_sa : IsSelfAdjoint hE := CFC.rpow_nonneg.isSelfAdjoint
    let U_val : A := hE * (D : A)
    have hU_mul_star : U_val * star U_val = 1 := by
      dsimp only [U_val]
      rw [star_mul, hhE_sa.star_eq]
      calc (hE * (D : A)) * (star (D : A) * hE)
          = hE * E * hE := by simp only [E, mul_assoc]
        _ = (hE * sE) * (sE * hE) := by rw [← hsE_sq]; simp only [mul_assoc]
        _ = 1 := by rw [hhE_sE, hsE_hE, mul_one]
    have hU_unit : IsUnit U_val :=
      ((hE_unit.cfcRpow (-(1 / 2 : ℝ)) hE_nn).mul D.isUnit)
    have hU_star_mul : star U_val * U_val = 1 := by
      obtain ⟨uU, huU⟩ := hU_unit
      have hinv : star U_val = (↑uU⁻¹ : A) := calc
        star U_val = ((↑uU⁻¹ : A) * (uU : A)) * star U_val := by rw [uU.inv_mul, one_mul]
        _ = (↑uU⁻¹ : A) * (U_val * star U_val) := by rw [huU, mul_assoc]
        _ = (↑uU⁻¹ : A) := by rw [hU_mul_star, mul_one]
      rw [hinv, ← huU, uU.inv_mul]
    let U : unitary A := ⟨U_val, Unitary.mem_iff.mpr ⟨hU_star_mul, hU_mul_star⟩⟩
    let u : unitary A := star U
    let S : Fin n → A := fun i ↦ (u : A) * P i * star (u : A)
    have hS_comp : IsComplete S := hP.unitary_conj u
    have hPS_unitary : IsTupleUnitaryEquiv P S := ⟨u, fun _ ↦ rfl⟩
    let C : A := (u : A) * sE * star (u : A)
    have hC_nn : 0 ≤ C := star_right_conjugate_nonneg (CFC.sqrt_nonneg E) (u : A)
    have hsE_unit : IsUnit sE := isUnit_iff_exists.mpr ⟨hE, hsE_hE, hhE_sE⟩
    have hu_unit : IsUnit (u : A) := isUnit_iff_exists.mpr ⟨star (u : A), u.2.2, u.2.1⟩
    have hC_unit : IsUnit C := (hu_unit.mul hsE_unit).mul hu_unit.star
    have hSCS : ∀ i : Fin n, S i * C ^ 2 * S i = S i := fun i ↦ by
      have hC_sq : C ^ 2 = (u : A) * E * star (u : A) := by
        rw [sq]
        dsimp only [C]
        calc ((u : A) * sE * star (u : A)) * ((u : A) * sE * star (u : A))
            = (u : A) * sE * (star (u : A) * (u : A)) * sE * star (u : A) := by
                simp only [mul_assoc]
          _ = (u : A) * (sE * sE) * star (u : A) := by
                rw [Unitary.coe_star_mul_self, mul_one, mul_assoc (u : A) sE sE]
          _ = (u : A) * E * star (u : A) := by rw [hsE_sq]
      rw [hC_sq]
      dsimp only [S]
      calc ((u : A) * P i * star (u : A)) * ((u : A) * E * star (u : A)) *
            ((u : A) * P i * star (u : A))
          = (u : A) * P i * (star (u : A) * (u : A)) * E * (star (u : A) * (u : A)) *
              P i * star (u : A) := by simp only [mul_assoc]
        _ = (u : A) * (P i * E * P i) * star (u : A) := by
              rw [Unitary.coe_star_mul_self, mul_one, mul_one]; simp only [mul_assoc]
        _ = (u : A) * P i * star (u : A) := by rw [hPDD i]
    have hCSC : (fun i : Fin n ↦ C * S i * C) = P' := by
      ext1 i
      have hsE_ustar : sE * star (u : A) = (D : A) := by
        have hustar : star (u : A) = U_val := by
          change star (star U : unitary A).val = U_val
          rw [Unitary.coe_star, star_star]
        rw [hustar]
        dsimp only [U_val]
        rw [← mul_assoc, hsE_hE, one_mul]
      have hu_sE : (u : A) * sE = star (D : A) := by
        have hs := congrArg star hsE_ustar
        rwa [star_mul, star_star, (CFC.sqrt_nonneg E).isSelfAdjoint.star_eq] at hs
      calc C * S i * C
          = ((u : A) * sE * star (u : A)) * ((u : A) * P i * star (u : A)) *
              ((u : A) * sE * star (u : A)) := rfl
        _ = (u : A) * sE * (star (u : A) * (u : A)) * P i * (star (u : A) * (u : A)) *
              sE * star (u : A) := by simp only [mul_assoc]
        _ = ((u : A) * sE) * P i * (sE * star (u : A)) := by
              rw [Unitary.coe_star_mul_self, mul_one, mul_one]; simp only [mul_assoc]
        _ = star (D : A) * P i * (D : A) := by rw [hu_sE, hsE_ustar]
        _ = P' i := (hP'eq i).symm
    have hSP'_hom := (hS_comp.congruence_isComplete_and_isTupleHomotopic hC_nn hC_unit hSCS).2
    rw [hCSC] at hSP'_hom
    exact ⟨S, hS_comp, hPS_unitary, hSP'_hom⟩
  tfae_have 3 → 1 := fun ⟨S, hS, hPS, hSP'⟩ ↦
    (hPS.isTupleEquiv hP.1.isStarProjection).trans hP.1.isStarProjection hP'.1.isStarProjection
      hSP'.isTupleEquiv
  tfae_finish

end EquivalenceCharacterization

end Papers.arxiv_1210_4670
