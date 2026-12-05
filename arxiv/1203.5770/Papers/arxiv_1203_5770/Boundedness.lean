module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elias Camouzis, "On the Boundedness of Solutions of a Rational System with a Variable
Coefficient", arXiv:1203.5770v1, https://arxiv.org/abs/1203.5770. Original paper copyright (c)
2012 the author, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1203_5770.DoubleSums

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_1203_5770.Counterexample

/-!
# Boundedness Characterization, Repaired Upper Bounds, and Double-Sum Disproofs

Formalization of the Section 2 boundedness theory and refutations from Elias Camouzis,
*On the Boundedness of Solutions of a Rational System with a Variable Coefficient*
(`arXiv:1203.5770v1`, `main.tex`, lines 272--292, 445--490, 700--728):

* Explicit disproof `Papers.arxiv_1203_5770.Dynamics.erratum_lemma2_6_parts4_5_disproof` showing
  that along a positive solution with `1 / 16 ≤ γ n ≤ 1 / 2`, a strictly increasing subsequence `k`
  with `x ∘ k` bounded and `dualW γ x y (k i) → M > 0` can nonetheless satisfy
  `liminf (fun p ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop) = 0` and
  `liminf (fun i ↦ x (k i + 1)) atTop = 0`.
* Repaired boundedness theorem under a uniform positive lower bound `0 < m ≤ y n` and upper
  coefficient bound `γ n ≤ g < 1`: explicit upper bounds `x (n + 1) < m⁻¹` (`n ≥ 1`),
  `y (n + 1) < m⁻¹ + g * y n` (`n ≥ 2`), `BddAbove (Set.range x)`, `BddAbove (Set.range y)`,
  eventual bound `y n ≤ max (y 2) ((m * (1 - g))⁻¹)`, and asymptotic upper bound
  `limsup y atTop ≤ (m * (1 - g))⁻¹`.
* Exact three-way `List.TFAE` equivalence `Papers.arxiv_1203_5770.Dynamics.bounded_tfae` showing
  that when `γ n ≤ g < 1`, joint upper boundedness
  `BddAbove (Set.range x) ∧ BddAbove (Set.range y)`, existence of a uniform positive lower bound
  `∃ m > 0, ∀ n, m ≤ y n`, and upper boundedness of the conjugate sequence
  `BddAbove (Set.range (dualW γ x y))` are equivalent.
* Concrete non-constant period-2 boundedness witness
  `Papers.arxiv_1203_5770.Dynamics.witness_period_two_bounded`.

## Main declarations

* `Papers.arxiv_1203_5770.Dynamics.erratum_lemma2_6_parts4_5_disproof`: explicit counterexample
  refuting the unconditional `0 < liminf phi` and `0 < liminf (x ∘ (k · + 1))` conclusions of
  Lemma 2.6(4)--(5).
* `Papers.arxiv_1203_5770.Dynamics.x_succ_lt_inv_of_y_ge`,
  `Papers.arxiv_1203_5770.Dynamics.bddAbove_x_of_y_ge_pos`: uniform upper bound `x (n + 1) < m⁻¹`
  for `n ≥ 1` and upper boundedness of `x` from `0 < m ≤ y n`.
* `Papers.arxiv_1203_5770.Dynamics.y_succ_lt_inv_add_mul_of_y_ge`,
  `Papers.arxiv_1203_5770.Dynamics.bddAbove_y_of_y_ge_pos`,
  `Papers.arxiv_1203_5770.Dynamics.limsup_y_le_of_y_ge_pos`,
  `Papers.arxiv_1203_5770.Dynamics.bounded_of_y_ge_pos`: linear contraction bound, upper
  boundedness of `y`, `limsup y atTop ≤ (m * (1 - g))⁻¹`, and combined repaired boundedness
  theorem.
* `Papers.arxiv_1203_5770.Dynamics.bounded_of_dualW_bddAbove`,
  `Papers.arxiv_1203_5770.Dynamics.exists_pos_le_y_of_bddAbove`,
  `Papers.arxiv_1203_5770.Dynamics.bounded_tfae`: equivalence between boundedness of `(x, y)`, a
  uniform positive lower bound on `y`, and upper boundedness of `dualW`.
* `Papers.arxiv_1203_5770.Dynamics.witness_period_two_bounded`: concrete non-constant period-2
  bounded solution witness.

## Source correspondence

* `main.tex` (`arXiv:1203.5770v1`):
  - Section 2, Lemma 2.6, Parts 4--5 (lines 445--490): refuted by
    `Papers.arxiv_1203_5770.Dynamics.erratum_lemma2_6_parts4_5_disproof`.
  - Section 2, Theorem 2.1 (lines 279--289, 701--721): conditional conclusion under a positive
    lower bound on `y` formalized in `Papers.arxiv_1203_5770.Dynamics.x_succ_lt_inv_of_y_ge`,
    `Papers.arxiv_1203_5770.Dynamics.bddAbove_x_of_y_ge_pos`,
    `Papers.arxiv_1203_5770.Dynamics.y_succ_lt_inv_add_mul_of_y_ge`,
    `Papers.arxiv_1203_5770.Dynamics.bddAbove_y_of_y_ge_pos`,
    `Papers.arxiv_1203_5770.Dynamics.limsup_y_le_of_y_ge_pos`, and
    `Papers.arxiv_1203_5770.Dynamics.bounded_of_y_ge_pos`; exact equivalence under `γ n ≤ g < 1`
    formalized in `Papers.arxiv_1203_5770.Dynamics.bounded_of_dualW_bddAbove`,
    `Papers.arxiv_1203_5770.Dynamics.exists_pos_le_y_of_bddAbove`, and
    `Papers.arxiv_1203_5770.Dynamics.bounded_tfae`.
  - See `Papers/arxiv_1203_5770/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
    for full details.
-/

public section

namespace Papers.arxiv_1203_5770.Dynamics

open _root_.Filter
open scoped Topology

/-! ### Disproof of Unrestricted Double-Sum and Subsequence `liminf` Positivity -/

section Erratum

private lemma cex_phi_mem_Icc {k : ℕ → ℕ} {M : ℝ}
    (hw : Tendsto (fun i ↦ dualW cexGamma cexX cexY (k i)) atTop (𝓝 M)) :
    ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
      phi cexGamma cexX (k p.1) p.2 ∈ Set.Icc 0 (M + 1) := by
  have hw_le : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, dualW cexGamma cexX cexY (k p.1) ≤ M + 1 :=
    (hw.comp tendsto_fst).eventually (ge_mem_nhds (lt_add_one M))
  have hp2 : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.2 :=
    tendsto_snd.eventually (eventually_ge_atTop 1)
  filter_upwards [hw_le, hp2] with p hwp hp2_ge
  exact ⟨phi_nonneg (fun n ↦ (cex_isSolution.gamma_pos n).le)
      (fun n ↦ (cex_isSolution.x_pos n).le) (k p.1) p.2,
    (phi_lt_dualW cex_isSolution (k p.1) p.2 hp2_ge).le.trans hwp⟩

private lemma cex_phi_row_tendsto_zero {k : ℕ → ℕ}
    (hr_tend : ∀ r : ℕ, Tendsto (fun i ↦ cexX (k i + r + 1)) atTop (𝓝 0)) (N : ℕ) :
    Tendsto (fun i ↦ phi cexGamma cexX (k i) N) atTop (𝓝 0) := by
  have hγ_le_one : ∀ n, cexGamma n ≤ 1 := fun n ↦ (cexGamma_bounds n).2.trans (by norm_num)
  have hterm : ∀ r ∈ Finset.Icc 1 N,
      Tendsto (fun i ↦ mu cexGamma (k i) r * cexX (k i + r)) atTop (𝓝 0) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_lim : Tendsto (fun i ↦ cexX (k i + r)) atTop (𝓝 0) := by
      have hidx : ∀ i, k i + r = k i + (r - 1) + 1 := fun i ↦ by omega
      simpa only [hidx] using hr_tend (r - 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_lim (fun i ↦ ?_)
      fun i ↦ ?_
    · exact mul_nonneg (mu_nonneg (fun n ↦ (cex_isSolution.gamma_pos n).le) (k i) r)
        (cex_isSolution.x_pos (k i + r)).le
    · have hmu_le : mu cexGamma (k i) r ≤ 1 := by
        simpa only [one_pow] using
          mu_le_pow (fun n ↦ (cex_isSolution.gamma_pos n).le) hγ_le_one (k i) r
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hmu_le (cex_isSolution.x_pos (k i + r)).le
  have hsum := tendsto_finsetSum (Finset.Icc 1 N) hterm
  simpa only [Finset.sum_const_zero, ← phi_def] using hsum

/-- Explicit disproof of the unrestricted double-sum and subsequence `liminf` positivity claims:
on the bounded-coefficient solution `(cexGamma, cexX, cexY)` (`1 / 16 ≤ γ n ≤ 1 / 2`), there
exists a strictly increasing subsequence `k` (`1 ≤ k i`) with `x ∘ k` bounded above and
`dualW γ x y (k i) → M > 0`, yet both
`Filter.liminf (fun p ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop) = 0` and
`Filter.liminf (fun i ↦ x (k i + 1)) atTop = 0`. -/
theorem erratum_lemma2_6_parts4_5_disproof :
    ∃ (γ x y : ℕ → ℝ) (γ' γ'' M : ℝ) (k : ℕ → ℕ),
      0 < γ' ∧ γ' < 1 ∧ 0 < γ'' ∧ γ'' < 1 ∧
      (∀ n, γ' ≤ γ n ∧ γ n ≤ γ'') ∧
      IsSolution γ x y ∧
      StrictMono k ∧
      (∀ i, 1 ≤ k i) ∧
      BddAbove (Set.range (x ∘ k)) ∧
      0 < M ∧
      Tendsto (fun i ↦ dualW γ x y (k i)) atTop (𝓝 M) ∧
      _root_.Filter.liminf (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop) = 0 ∧
      _root_.Filter.liminf (fun i ↦ x (k i + 1)) atTop = 0 ∧
      ¬ (0 < _root_.Filter.liminf (fun p : ℕ × ℕ ↦ phi γ x (k p.1) p.2) (atTop ×ˢ atTop)) ∧
      ¬ (0 < _root_.Filter.liminf (fun i ↦ x (k i + 1)) atTop) := by
  obtain ⟨k, M, hk_mono, hk_pos, hM_ge, _, hx_bdd, _, hw_tend, hr_tend, hliminf_x⟩ :=
    cex_subseq_exists
  have hM_pos : 0 < M := by linarith
  have hmem : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
      phi cexGamma cexX (k p.1) p.2 ∈ Set.Icc 0 (M + 1) := cex_phi_mem_Icc hw_tend
  have h0_le : 0 ≤ _root_.Filter.liminf (fun p : ℕ × ℕ ↦ phi cexGamma cexX (k p.1) p.2)
      (atTop ×ˢ atTop) :=
    _root_.Filter.le_liminf_of_eventually_mem_Icc hmem
  have h_le0 : _root_.Filter.liminf (fun p : ℕ × ℕ ↦ phi cexGamma cexX (k p.1) p.2)
      (atTop ×ˢ atTop) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hfreq : ∃ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, phi cexGamma cexX (k p.1) p.2 ≤ ε := by
      rw [_root_.Filter.prod_atTop_atTop_eq, _root_.Filter.frequently_atTop]
      rintro ⟨N₁, N₂⟩
      set N := max N₁ N₂
      obtain ⟨I, hI⟩ := eventually_atTop.mp
        ((cex_phi_row_tendsto_zero hr_tend N).eventually (ge_mem_nhds hε))
      refine ⟨(max I N₁, N), ⟨le_max_right I N₁, le_max_right N₁ N₂⟩, ?_⟩
      exact hI (max I N₁) (le_max_left I N₁)
    exact _root_.Filter.liminf_le_of_frequently_le hfreq
      (_root_.Filter.isBoundedUnder_ge_of_eventually_mem_Icc hmem)
  have hliminf_phi : _root_.Filter.liminf (fun p : ℕ × ℕ ↦ phi cexGamma cexX (k p.1) p.2)
      (atTop ×ˢ atTop) = 0 := le_antisymm h_le0 h0_le
  exact ⟨cexGamma, cexX, cexY, 1 / 16, 1 / 2, M, k, by norm_num, by norm_num, by norm_num,
    by norm_num, cexGamma_bounds, cex_isSolution, hk_mono, hk_pos, hx_bdd, hM_pos, hw_tend,
    hliminf_phi, hliminf_x, by rw [hliminf_phi]; norm_num, by rw [hliminf_x]; norm_num⟩

end Erratum

/-! ### Repaired Boundedness Theorem and Exact Equivalence -/

section Boundedness

/-- Along any positive solution with `0 < m ≤ y n` for all `n`, every term `x (n + 1)` with
`n ≥ 1` satisfies `x (n + 1) < m⁻¹`. -/
theorem x_succ_lt_inv_of_y_ge {γ x y : ℕ → ℝ} {m : ℝ}
    (h : IsSolution γ x y) (hm : 0 < m) (hy_ge : ∀ n, m ≤ y n) :
    ∀ n ≥ 1, x (n + 1) < m⁻¹ := by
  intro n hn
  have hprev : n = (n - 1) + 1 := by omega
  have hy_prev_pos : 0 < y (n - 1) := h.y_pos (n - 1)
  have hx_prev : x (n - 1) = x n * y (n - 1) := by
    have hstep := h.x_succ (n - 1)
    rw [← hprev] at hstep
    exact (div_eq_iff hy_prev_pos.ne').mp hstep.symm
  have hy_n : y n = (x n + γ (n - 1)) * y (n - 1) := by
    have hstep := h.y_succ (n - 1)
    rw [← hprev] at hstep
    rw [hstep, hx_prev]
    ring
  have hx_n_pos : 0 < x n := h.x_pos n
  have hγ_pos : 0 < γ (n - 1) := h.gamma_pos (n - 1)
  have hden_pos : 0 < x n + γ (n - 1) := add_pos hx_n_pos hγ_pos
  have hfrac_lt : x n / (x n + γ (n - 1)) < 1 :=
    (div_lt_one hden_pos).mpr (lt_add_of_pos_right _ hγ_pos)
  have hx_eq : x (n + 1) = (y (n - 1))⁻¹ * (x n / (x n + γ (n - 1))) := by
    rw [h.x_succ n, hy_n]
    field_simp [hy_prev_pos.ne', hden_pos.ne']
  have hinv_le : (y (n - 1))⁻¹ ≤ m⁻¹ := inv_anti₀ hm (hy_ge (n - 1))
  calc
    x (n + 1) = (y (n - 1))⁻¹ * (x n / (x n + γ (n - 1))) := hx_eq
    _ < (y (n - 1))⁻¹ * 1 := mul_lt_mul_of_pos_left hfrac_lt (inv_pos.mpr hy_prev_pos)
    _ = (y (n - 1))⁻¹ := mul_one _
    _ ≤ m⁻¹ := hinv_le

/-- Along any positive solution with `0 < m ≤ y n` for all `n`, the first component `x` is
bounded above. -/
theorem bddAbove_x_of_y_ge_pos {γ x y : ℕ → ℝ} {m : ℝ}
    (h : IsSolution γ x y) (hm : 0 < m) (hy_ge : ∀ n, m ≤ y n) :
    BddAbove (Set.range x) := by
  refine ⟨max (max (x 0) (x 1)) m⁻¹, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases n with _ | _ | k
  · exact (le_max_left (x 0) (x 1)).trans (le_max_left _ _)
  · exact (le_max_right (x 0) (x 1)).trans (le_max_left _ _)
  · exact (x_succ_lt_inv_of_y_ge h hm hy_ge (k + 1) (by omega)).le.trans (le_max_right _ _)

/-- Along any positive solution with `γ n ≤ g` and `0 < m ≤ y n` for all `n`, every term
`y (n + 1)` with `n ≥ 2` satisfies `y (n + 1) < m⁻¹ + g * y n`. -/
theorem y_succ_lt_inv_add_mul_of_y_ge {γ x y : ℕ → ℝ} {g m : ℝ}
    (h : IsSolution γ x y) (hγ_le : ∀ n, γ n ≤ g) (hm : 0 < m) (hy_ge : ∀ n, m ≤ y n) :
    ∀ n ≥ 2, y (n + 1) < m⁻¹ + g * y n := by
  intro n hn
  have hxn : x n < m⁻¹ := by
    have hidx : n = (n - 1) + 1 := by omega
    rw [hidx]
    exact x_succ_lt_inv_of_y_ge h hm hy_ge (n - 1) (by omega)
  have hmul : γ n * y n ≤ g * y n := mul_le_mul_of_nonneg_right (hγ_le n) (h.y_pos n).le
  rw [h.y_succ n]
  linarith

/-- Along any positive solution with `γ n ≤ g < 1` and `0 < m ≤ y n` for all `n`, the second
component `y` is bounded above, and `y n ≤ max (y 2) ((m * (1 - g))⁻¹)` for all `n ≥ 2`. -/
theorem bddAbove_y_of_y_ge_pos {γ x y : ℕ → ℝ} {g m : ℝ}
    (h : IsSolution γ x y) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1)
    (hm : 0 < m) (hy_ge : ∀ n, m ≤ y n) :
    BddAbove (Set.range y) ∧ ∀ n ≥ 2, y n ≤ max (y 2) ((m * (1 - g))⁻¹) := by
  set B := max (y 2) ((m * (1 - g))⁻¹)
  have hg0 : 0 ≤ g := (h.gamma_pos 0).le.trans (hγ_le 0)
  have h1g_pos : 0 < 1 - g := sub_pos.mpr hg
  have htail : ∀ k : ℕ, y (k + 2) ≤ B := by
    intro k
    induction k with
    | zero => exact le_max_left (y 2) _
    | succ k ih =>
      have hstep : y (k + 2 + 1) < m⁻¹ + g * y (k + 2) :=
        y_succ_lt_inv_add_mul_of_y_ge h hγ_le hm hy_ge (k + 2) (by omega)
      have hmul : g * y (k + 2) ≤ g * B := mul_le_mul_of_nonneg_left ih hg0
      have hK_le : (m * (1 - g))⁻¹ ≤ B := le_max_right (y 2) _
      have hm_inv : m⁻¹ = (1 - g) * (m * (1 - g))⁻¹ := by
        field_simp [hm.ne', h1g_pos.ne']
      have hsum_le : m⁻¹ + g * B ≤ B := by
        have h1 : (1 - g) * (m * (1 - g))⁻¹ ≤ (1 - g) * B :=
          mul_le_mul_of_nonneg_left hK_le h1g_pos.le
        linarith [hm_inv]
      have hidx : k + 1 + 2 = k + 2 + 1 := by omega
      rw [hidx]
      linarith [hstep, hmul, hsum_le]
  have hy_ge2 : ∀ n ≥ 2, y n ≤ B := by
    intro n hn
    have hidx : n = (n - 2) + 2 := by omega
    rw [hidx]
    exact htail (n - 2)
  refine ⟨⟨max (y 0) (max (y 1) B), ?_⟩, hy_ge2⟩
  rintro _ ⟨n, rfl⟩
  rcases n with _ | _ | k
  · exact le_max_left _ _
  · exact (le_max_left (y 1) B).trans (le_max_right _ _)
  · exact (hy_ge2 (k + 2) (by omega)).trans ((le_max_right (y 1) B).trans (le_max_right _ _))

/-- Along any positive solution with `γ n ≤ g < 1` and `0 < m ≤ y n` for all `n`,
`Filter.limsup y atTop ≤ (m * (1 - g))⁻¹`. -/
theorem limsup_y_le_of_y_ge_pos {γ x y : ℕ → ℝ} {g m : ℝ}
    (h : IsSolution γ x y) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1)
    (hm : 0 < m) (hy_ge : ∀ n, m ≤ y n) :
    _root_.Filter.limsup y atTop ≤ (m * (1 - g))⁻¹ := by
  set K := (m * (1 - g))⁻¹
  have hg0 : 0 ≤ g := (h.gamma_pos 0).le.trans (hγ_le 0)
  have h1g_pos : 0 < 1 - g := sub_pos.mpr hg
  have hm_id : m⁻¹ + g * K = K := by
    dsimp only [K]
    field_simp [hm.ne', h1g_pos.ne']
    ring
  have hbound : ∀ k : ℕ, y (k + 2) ≤ g ^ k * y 2 + K * (1 - g ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : y (k + 2 + 1) < m⁻¹ + g * y (k + 2) :=
        y_succ_lt_inv_add_mul_of_y_ge h hγ_le hm hy_ge (k + 2) (by omega)
      have hmul : g * y (k + 2) ≤ g * (g ^ k * y 2 + K * (1 - g ^ k)) :=
        mul_le_mul_of_nonneg_left ih hg0
      have hid : m⁻¹ + g * (g ^ k * y 2 + K * (1 - g ^ k)) =
          g ^ (k + 1) * y 2 + K * (1 - g ^ (k + 1)) := by
        calc
          m⁻¹ + g * (g ^ k * y 2 + K * (1 - g ^ k))
              = g ^ (k + 1) * y 2 + (m⁻¹ + g * K) - K * g ^ (k + 1) := by
            rw [pow_succ']
            ring
          _ = g ^ (k + 1) * y 2 + K * (1 - g ^ (k + 1)) := by
            rw [hm_id]
            ring
      have hidx : k + 1 + 2 = k + 2 + 1 := by omega
      rw [hidx]
      have hsum : m⁻¹ + g * y (k + 2) ≤ m⁻¹ + g * (g ^ k * y 2 + K * (1 - g ^ k)) := by
        linarith
      exact (hstep.le.trans hsum).trans_eq hid
  let u : ℕ → ℝ := fun n ↦ g ^ (n - 2) * y 2 + K * (1 - g ^ (n - 2))
  have hpow0 : Tendsto (fun k : ℕ ↦ g ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hg0 hg
  have hu_shift : Tendsto (fun k ↦ u (k + 2)) atTop (𝓝 K) := by
    have hlim : Tendsto (fun k ↦ g ^ k * y 2 + K * (1 - g ^ k)) atTop
        (𝓝 (0 * y 2 + K * (1 - 0))) :=
      (hpow0.mul_const (y 2)).add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow0))
    have hval : 0 * y 2 + K * (1 - 0) = K := by ring
    rw [hval] at hlim
    simpa only [u, Nat.add_sub_cancel] using hlim
  have hu_tend : Tendsto u atTop (𝓝 K) := (tendsto_add_atTop_iff_nat 2).mp hu_shift
  have hy_mem : ∀ᶠ n in atTop, y n ∈ Set.Icc m (max (y 2) K) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact ⟨hy_ge n, (bddAbove_y_of_y_ge_pos h hγ_le hg hm hy_ge).2 n hn⟩
  have hu_mem : ∀ᶠ n in atTop, u n ∈ Set.Icc (K - 1) (K + 1) :=
    (hu_tend.eventually (le_mem_nhds (sub_one_lt K))).and
      (hu_tend.eventually (ge_mem_nhds (lt_add_one K)))
  have hy_le_u : y ≤ᶠ[atTop] u := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hidx : n = (n - 2) + 2 := by omega
    conv_lhs => rw [hidx]
    exact hbound (n - 2)
  exact (_root_.Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc
    hy_mem hu_mem hy_le_u).trans_eq hu_tend.limsup_eq

/-- Combined boundedness theorem under a uniform positive lower bound `0 < m ≤ y n` and upper
coefficient bound `γ n ≤ g < 1`: `x (n + 1) < m⁻¹` for all `n ≥ 1`, both `x` and `y` are
bounded above, and `limsup y atTop ≤ (m * (1 - g))⁻¹`. -/
theorem bounded_of_y_ge_pos {γ x y : ℕ → ℝ} {g m : ℝ}
    (h : IsSolution γ x y) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1)
    (hm : 0 < m) (hy_ge : ∀ n, m ≤ y n) :
    (∀ n ≥ 1, x (n + 1) < m⁻¹) ∧
      BddAbove (Set.range x) ∧
      BddAbove (Set.range y) ∧
      _root_.Filter.limsup y atTop ≤ (m * (1 - g))⁻¹ :=
  ⟨x_succ_lt_inv_of_y_ge h hm hy_ge,
    bddAbove_x_of_y_ge_pos h hm hy_ge,
    (bddAbove_y_of_y_ge_pos h hγ_le hg hm hy_ge).1,
    limsup_y_le_of_y_ge_pos h hγ_le hg hm hy_ge⟩

/-- If `γ n ≤ g < 1` along a positive solution and the conjugate sequence `dualW γ x y` is
bounded above, then `y` has a uniform positive lower bound and both `x` and `y` are bounded
above. -/
theorem bounded_of_dualW_bddAbove {γ x y : ℕ → ℝ} {g : ℝ}
    (h : IsSolution γ x y) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1)
    (hw_bdd : BddAbove (Set.range (dualW γ x y))) :
    (∃ m > 0, ∀ n, m ≤ y n) ∧ BddAbove (Set.range x) ∧ BddAbove (Set.range y) := by
  obtain ⟨B, hB⟩ := hw_bdd
  have hB_pos : 0 < B := (h.dualW_pos 0).trans_le (hB ⟨0, rfl⟩)
  have hm_pos : 0 < B⁻¹ := inv_pos.mpr hB_pos
  have hy_ge : ∀ n, B⁻¹ ≤ y n := by
    intro n
    have hw_le : (y n)⁻¹ ≤ B := by
      rw [← h.dualW_succ_eq_inv n]
      exact hB ⟨n + 1, rfl⟩
    exact (inv_le_comm₀ (h.y_pos n) hB_pos).mp hw_le
  exact ⟨⟨B⁻¹, hm_pos, hy_ge⟩,
    bddAbove_x_of_y_ge_pos h hm_pos hy_ge,
    (bddAbove_y_of_y_ge_pos h hγ_le hg hm_pos hy_ge).1⟩

/-- If `γ n ≤ g < 1` along a positive solution and `x` is bounded above, then `y` is bounded
below by a uniform positive constant `m > 0`. -/
theorem exists_pos_le_y_of_bddAbove {γ x y : ℕ → ℝ} {g : ℝ}
    (h : IsSolution γ x y) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1)
    (hx_bdd : BddAbove (Set.range x)) :
    ∃ m > 0, ∀ n, m ≤ y n := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨Mx, hMx⟩ := hx_bdd
  have hMx_pos : 0 < Mx := (h.x_pos 0).trans_le (hMx ⟨0, rfl⟩)
  set α : ℝ := (1 - g) / 2
  have hα_pos : 0 < α := by
    dsimp only [α]
    linarith
  have hαg_lt : α + g < 1 := by
    dsimp only [α]
    linarith
  set δ : ℝ := min (1 / 2) (α / (2 * (Mx + 1) ^ 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hα_pos (by positivity))
  obtain ⟨n₀, hn₀⟩ := hnot δ hδ_pos
  have hy_step_lt : ∀ n, x n < α * y n → y (n + 1) < y n := by
    intro n hxn
    have hmul : γ n * y n ≤ g * y n := mul_le_mul_of_nonneg_right (hγ_le n) (h.y_pos n).le
    have h1 : y (n + 1) < (α + g) * y n := by
      rw [h.y_succ n]
      linarith
    have h2 : (α + g) * y n < 1 * y n := mul_lt_mul_of_pos_right hαg_lt (h.y_pos n)
    linarith
  have hT_ex : ∃ t : ℕ, α * y (n₀ + t) ≤ x (n₀ + t) := by
    by_contra hnone
    push Not at hnone
    have hy_le_n0 : ∀ t : ℕ, y (n₀ + t) ≤ y n₀ := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep := hy_step_lt (n₀ + t) (hnone t)
        rw [← Nat.add_assoc]
        exact hstep.le.trans ih
    have hx_grow : ∀ t : ℕ, 2 ^ t * x n₀ ≤ x (n₀ + t) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hy_half : y (n₀ + t) ≤ 1 / 2 :=
          (hy_le_n0 t).trans (hn₀.le.trans (min_le_left _ _))
        have hx_step : 2 * x (n₀ + t) ≤ x (n₀ + t + 1) := by
          rw [h.x_succ (n₀ + t), le_div_iff₀ (h.y_pos (n₀ + t))]
          nlinarith [(h.x_pos (n₀ + t)).le]
        calc
          2 ^ (t + 1) * x n₀ = 2 * (2 ^ t * x n₀) := by ring
          _ ≤ 2 * x (n₀ + t) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ ≤ x (n₀ + (t + 1)) := by simpa only [Nat.add_assoc] using hx_step
    obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one
      (div_pos (h.x_pos n₀) (show (0 : ℝ) < Mx + 1 by positivity))
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have hpow_gt : Mx + 1 < (2 : ℝ) ^ t * x n₀ := by
      rw [one_div, inv_pow, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity)] at ht
      linarith
    have hx_le_Mx : x (n₀ + t) ≤ Mx := hMx ⟨n₀ + t, rfl⟩
    linarith [hx_grow t]
  let T := Nat.find hT_ex
  have hT_spec : α * y (n₀ + T) ≤ x (n₀ + T) := Nat.find_spec hT_ex
  have hT_min : ∀ u < T, x (n₀ + u) < α * y (n₀ + u) := fun u hu ↦ by
    by_contra hge
    exact Nat.find_min hT_ex hu (not_lt.mp hge)
  have hy_mono_T : ∀ u ≤ T, y (n₀ + u) ≤ y n₀ := by
    intro u hu
    induction u with
    | zero => simp
    | succ u ih =>
      have hstep := hy_step_lt (n₀ + u) (hT_min u (by omega))
      rw [← Nat.add_assoc]
      exact hstep.le.trans (ih (by omega))
  set N := n₀ + T
  have hyN_lt : y N < δ := (hy_mono_T T le_rfl).trans_lt hn₀
  have hxN1_ge : α ≤ x (N + 1) := by
    rw [h.x_succ N, le_div_iff₀ (h.y_pos N)]
    exact hT_spec
  have hxN_le : x N ≤ Mx * y N := by
    have hxN_eq : x N = x (N + 1) * y N :=
      (div_eq_iff (h.y_pos N).ne').mp (h.x_succ N).symm
    rw [hxN_eq]
    exact mul_le_mul_of_nonneg_right (hMx ⟨N + 1, rfl⟩) (h.y_pos N).le
  have hyN1_le : y (N + 1) ≤ (Mx + 1) * y N := by
    have hγN : γ N ≤ 1 := (hγ_le N).trans hg.le
    have hmul : γ N * y N ≤ 1 * y N := mul_le_mul_of_nonneg_right hγN (h.y_pos N).le
    rw [h.y_succ N]
    linarith
  have hxN2_ge : α / ((Mx + 1) * y N) ≤ x (N + 2) := by
    rw [show N + 2 = (N + 1) + 1 by omega, h.x_succ (N + 1)]
    exact div_le_div₀ (h.x_pos (N + 1)).le hxN1_ge (h.y_pos (N + 1)) hyN1_le
  have hxN2_le : x (N + 2) ≤ Mx := hMx ⟨N + 2, rfl⟩
  have hden_pos : 0 < (Mx + 1) * y N := mul_pos (by positivity) (h.y_pos N)
  have hprod_ge : α ≤ Mx * ((Mx + 1) * y N) :=
    (div_le_iff₀ hden_pos).mp (hxN2_ge.trans hxN2_le)
  have hsq_gt : Mx * ((Mx + 1) * y N) < (Mx + 1) ^ 2 * y N := by
    have hlt : Mx < Mx + 1 := lt_add_one Mx
    have hpos_mul : 0 < (Mx + 1) * y N := hden_pos
    nlinarith
  have hyN_small : y N < α / (2 * (Mx + 1) ^ 2) := hyN_lt.trans_le (min_le_right _ _)
  have hprod_lt : 2 * (Mx + 1) ^ 2 * y N < α := by
    rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Mx + 1) ^ 2), mul_comm] at hyN_small
  linarith

/-- Three-way equivalence along any positive solution with `γ n ≤ g < 1`:
1. both `x` and `y` are bounded above,
2. `y` is bounded below by a positive constant `m > 0`, and
3. the conjugate sequence `dualW γ x y` is bounded above. -/
theorem bounded_tfae {γ x y : ℕ → ℝ} {g : ℝ}
    (h : IsSolution γ x y) (hγ_le : ∀ n, γ n ≤ g) (hg : g < 1) :
    [BddAbove (Set.range x) ∧ BddAbove (Set.range y),
      ∃ m > 0, ∀ n, m ≤ y n,
      BddAbove (Set.range (dualW γ x y))].TFAE := by
  tfae_have 1 → 2 := fun hxy ↦ exists_pos_le_y_of_bddAbove h hγ_le hg hxy.1
  tfae_have 2 → 3 := by
    rintro ⟨m, hm, hy_ge⟩
    refine ⟨max (dualW γ x y 0) m⁻¹, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact le_max_left _ _
    | succ k =>
      rw [h.dualW_succ_eq_inv k]
      exact (inv_anti₀ hm (hy_ge k)).trans (le_max_right _ _)
  tfae_have 3 → 1 := fun hw ↦ (bounded_of_dualW_bddAbove h hγ_le hg hw).2
  tfae_finish

end Boundedness

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness on a non-constant period-2 bounded solution with `x₀ = 4 / 5`,
`y₀ = 10 / 9`, `γ_{2k} = 9 / 100`, `γ_{2k + 1} = 176 / 405`, verifying all hypotheses and
conclusions of `Dynamics.bounded_of_y_ge_pos` and `Dynamics.bounded_tfae`, explicit component
upper bounds, `Filter.limsup y atTop ≤ 20 / 9`, and `BddAbove (Set.range (dualW γ x y))`. -/
theorem witness_period_two_bounded :
    let γ : ℕ → ℝ := fun n ↦ if n % 2 = 0 then (9 / 100 : ℝ) else 176 / 405
    let x := ratX γ (4 / 5) (10 / 9)
    let y := ratY γ (4 / 5) (10 / 9)
    γ 0 ≠ γ 1 ∧ x 0 ≠ x 1 ∧ y 0 ≠ y 1 ∧
      IsSolution γ x y ∧
      (∀ n, 9 / 100 ≤ γ n ∧ γ n ≤ 176 / 405) ∧
      (∀ n, γ n ≤ 1 / 2) ∧
      (∀ n, 9 / 10 ≤ y n) ∧
      (∀ n ≥ 1, x (n + 1) < (9 / 10 : ℝ)⁻¹) ∧
      (∀ n, x n ≤ 4 / 5) ∧
      (∀ n, y n ≤ 10 / 9) ∧
      (∀ n ≥ 2, y n ≤ 20 / 9) ∧
      BddAbove (Set.range x) ∧
      BddAbove (Set.range y) ∧
      _root_.Filter.limsup y atTop ≤ 20 / 9 ∧
      BddAbove (Set.range (dualW γ x y)) ∧
      [BddAbove (Set.range x) ∧ BddAbove (Set.range y),
        ∃ m > 0, ∀ n, m ≤ y n,
        BddAbove (Set.range (dualW γ x y))].TFAE := by
  intro γ x y
  have hγ_pos : ∀ n, 0 < γ n := fun n ↦ by
    dsimp only [γ]
    split_ifs <;> norm_num
  have hγ_bds : ∀ n, 9 / 100 ≤ γ n ∧ γ n ≤ 176 / 405 := fun n ↦ by
    dsimp only [γ]
    split_ifs <;> constructor <;> norm_num
  have hγ_half : ∀ n, γ n ≤ 1 / 2 := fun n ↦
    (hγ_bds n).2.trans (by norm_num)
  have hsol : IsSolution γ x y :=
    isSolution_ratOrbit hγ_pos (by norm_num) (by norm_num)
  have hper : ∀ m : ℕ,
      x (2 * m) = 4 / 5 ∧ y (2 * m) = 10 / 9 ∧
        x (2 * m + 1) = 18 / 25 ∧ y (2 * m + 1) = 9 / 10 := by
    intro m
    induction m with
    | zero =>
      have hx0 : x 0 = 4 / 5 := ratX_zero γ (4 / 5) (10 / 9)
      have hy0 : y 0 = 10 / 9 := ratY_zero γ (4 / 5) (10 / 9)
      have hx1 : x 1 = 18 / 25 := by
        rw [show x 1 = ratX γ (4 / 5) (10 / 9) (0 + 1) from rfl, ratX_succ]
        change x 0 / y 0 = 18 / 25
        rw [hx0, hy0]
        norm_num
      have hy1 : y 1 = 9 / 10 := by
        rw [show y 1 = ratY γ (4 / 5) (10 / 9) (0 + 1) from rfl, ratY_succ]
        change x 0 + γ 0 * y 0 = 9 / 10
        rw [hx0, hy0]
        norm_num [γ]
      exact ⟨hx0, hy0, hx1, hy1⟩
    | succ m ih =>
      rcases ih with ⟨_, _, hx_odd, hy_odd⟩
      have hγ_odd : γ (2 * m + 1) = 176 / 405 := by
        dsimp only [γ]
        simp
      have hγ_even : γ (2 * (m + 1)) = 9 / 100 := by
        dsimp only [γ]
        simp [Nat.mul_mod_right]
      have hx_even' : x (2 * (m + 1)) = 4 / 5 := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
        rw [show x ((2 * m + 1) + 1) = ratX γ (4 / 5) (10 / 9) ((2 * m + 1) + 1) from rfl,
          ratX_succ]
        change x (2 * m + 1) / y (2 * m + 1) = 4 / 5
        rw [hx_odd, hy_odd]
        norm_num
      have hy_even' : y (2 * (m + 1)) = 10 / 9 := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
        rw [show y ((2 * m + 1) + 1) = ratY γ (4 / 5) (10 / 9) ((2 * m + 1) + 1) from rfl,
          ratY_succ]
        change x (2 * m + 1) + γ (2 * m + 1) * y (2 * m + 1) = 10 / 9
        rw [hx_odd, hy_odd, hγ_odd]
        norm_num
      have hx_odd' : x (2 * (m + 1) + 1) = 18 / 25 := by
        rw [show x (2 * (m + 1) + 1) = ratX γ (4 / 5) (10 / 9) (2 * (m + 1) + 1) from rfl,
          ratX_succ]
        change x (2 * (m + 1)) / y (2 * (m + 1)) = 18 / 25
        rw [hx_even', hy_even']
        norm_num
      have hy_odd' : y (2 * (m + 1) + 1) = 9 / 10 := by
        rw [show y (2 * (m + 1) + 1) = ratY γ (4 / 5) (10 / 9) (2 * (m + 1) + 1) from rfl,
          ratY_succ]
        change x (2 * (m + 1)) + γ (2 * (m + 1)) * y (2 * (m + 1)) = 9 / 10
        rw [hx_even', hy_even', hγ_even]
        norm_num
      exact ⟨hx_even', hy_even', hx_odd', hy_odd'⟩
  have hy_ge : ∀ n, 9 / 10 ≤ y n := fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [(hper m).2.1]
      norm_num
    · rw [(hper m).2.2.2]
  have hx_le : ∀ n, x n ≤ 4 / 5 := fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [(hper m).1]
    · rw [(hper m).2.2.1]
      norm_num
  have hy_le : ∀ n, y n ≤ 10 / 9 := fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [(hper m).2.1]
    · rw [(hper m).2.2.2]
      norm_num
  obtain ⟨hx_lt, hx_bdd, hy_bdd, hlimsup⟩ := bounded_of_y_ge_pos hsol
    hγ_half (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 9 / 10) hy_ge
  have hy_ge2 : ∀ n ≥ 2, y n ≤ 20 / 9 := fun n hn ↦ by
    have hle := (bddAbove_y_of_y_ge_pos hsol hγ_half (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 9 / 10) hy_ge).2 n hn
    have hy2 : y 2 = 10 / 9 := (hper 1).2.1
    rw [hy2] at hle
    norm_num at hle
    exact hle
  have hlimsup_20 : _root_.Filter.limsup y atTop ≤ 20 / 9 := by
    norm_num at hlimsup
    exact hlimsup
  have htfae := bounded_tfae hsol hγ_half (by norm_num : (1 / 2 : ℝ) < 1)
  have hy_ex : ∃ m > 0, ∀ n, m ≤ y n := ⟨9 / 10, by norm_num, hy_ge⟩
  have hw_bdd : BddAbove (Set.range (dualW γ x y)) := (htfae.out 2 3).mp hy_ex
  refine ⟨?_, ?_, ?_, hsol, hγ_bds, hγ_half, hy_ge, hx_lt, hx_le, hy_le, hy_ge2,
    hx_bdd, hy_bdd, hlimsup_20, hw_bdd, htfae⟩
  · dsimp only [γ]
    norm_num
  · rw [(hper 0).1, (hper 0).2.2.1]
    norm_num
  · rw [(hper 0).2.1, (hper 0).2.2.2]
    norm_num

end Witnesses

end Papers.arxiv_1203_5770.Dynamics
