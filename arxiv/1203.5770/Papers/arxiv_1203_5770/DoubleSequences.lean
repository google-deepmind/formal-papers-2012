module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elias Camouzis, "On the Boundedness of Solutions of a Rational System with a Variable
Coefficient", arXiv:1203.5770v1, https://arxiv.org/abs/1203.5770. Original paper copyright (c)
2012 the author, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Topology.Algebra.Ring.Real

import PaperLib.Order.Filter.IteratedLimit
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Double Sequences and Double Subsequences

Formalization of the Section 1 double sequence theory from Elias Camouzis,
*On the Boundedness of Solutions of a Rational System with a Variable Coefficient*
(`main.tex`, `arXiv:1203.5770v1`, lines 156–268): joint
`atTop ×ˢ atTop` convergence characterization, double subsequences, iterated limits of double
subsequences, equality of double and iterated limits for strictly antitone and strictly monotone
double subsequences, and joint convergence from uniform row convergence.

## Main declarations

- `Papers.arxiv_1203_5770.Filter.tendsto_prod_atTop_iff`: $\varepsilon$-$N$ characterization of
  convergence along `atTop ×ˢ atTop` for real double sequences.
- `Papers.arxiv_1203_5770.Filter.IsDoubleSubseq`,
  `Papers.arxiv_1203_5770.Filter.isDoubleSubseq_def`,
  `Papers.arxiv_1203_5770.Filter.IsDoubleSubseq.strictMono_fst`,
  `Papers.arxiv_1203_5770.Filter.IsDoubleSubseq.strictMono_snd`,
  `Papers.arxiv_1203_5770.Filter.IsDoubleSubseq.tendsto_fst`,
  `Papers.arxiv_1203_5770.Filter.IsDoubleSubseq.tendsto_snd`,
  `Papers.arxiv_1203_5770.Filter.IsDoubleSubseq.tendsto_prod`,
  `Papers.arxiv_1203_5770.Filter.IsDoubleSubseq.one_le_of_le`: double subsequence predicate and
  coordinatewise monotonicity and divergence API.
- `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_inner_tendsto`,
  `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_iterated_tendsto`: passage of rowwise and iterated
  limits to arbitrary double subsequences.
- `Papers.arxiv_1203_5770.Filter.IsDoubleSubseq.strictAnti_comp`,
  `Papers.arxiv_1203_5770.Filter.IsDoubleSubseq.strictMono_comp`,
  `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_strictAnti_limits_eq`,
  `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_strictAnti_exists_limit`,
  `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_strictMono_limits_eq`,
  `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_strictMono_exists_limit`: coincidence of joint and
  iterated limits for strictly antitone and strictly monotone double subsequences.
- `Papers.arxiv_1203_5770.Filter.tendstoUniformlyOn_Ici_iff`,
  `Papers.arxiv_1203_5770.Filter.doubleSeq_tendsto_prod_of_tendstoUniformly_Ici`,
  `Papers.arxiv_1203_5770.Filter.doubleSeq_tendsto_prod_of_tendstoUniformly`,
  `Papers.arxiv_1203_5770.Filter.doubleSeq_tendsto_prod_of_uniform_eps`: joint `atTop ×ˢ atTop`
  convergence from uniform row convergence and convergence of the row limits.
- `Papers.arxiv_1203_5770.Filter.exists_doubleSeq_strictAnti_and_uniform_witness`,
  `Papers.arxiv_1203_5770.Filter.exists_doubleSeq_strictMono_witness`: concrete non-vacuity
  witnesses on non-constant positive real double sequences.

## Source correspondence

- `main.tex` (`arXiv:1203.5770v1`):
  - Section 1, double-limit definition (lines 156–176):
    `Papers.arxiv_1203_5770.Filter.tendsto_prod_atTop_iff`.
  - Section 1, double subsequence definition (lines 180–188):
    `Papers.arxiv_1203_5770.Filter.IsDoubleSubseq` and helpers.
  - Section 1, Theorem 1.1 (lines 193–225):
    `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_inner_tendsto`,
    `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_iterated_tendsto` (generalized by omitting
    unnecessary boundedness, positivity, and lower-index hypotheses on `n`).
  - Section 1, Theorem 1.2 (lines 229–249):
    `Papers.arxiv_1203_5770.Filter.IsDoubleSubseq.strictAnti_comp`,
    `Papers.arxiv_1203_5770.Filter.IsDoubleSubseq.strictMono_comp`,
    `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_strictAnti_limits_eq`,
    `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_strictAnti_exists_limit`,
    `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_strictMono_limits_eq`,
    `Papers.arxiv_1203_5770.Filter.doubleSeq_subseq_strictMono_exists_limit` (using `IsGLB`/`IsLUB`
    in place of assuming the joint limit in advance, omitting redundant upper-bound hypotheses in
    the antitone case, and deriving `0 < C` from `0 < ϕ i j ≤ C`).
  - Section 1, Theorem 1.3 (lines 252–267):
    `Papers.arxiv_1203_5770.Filter.tendstoUniformlyOn_Ici_iff`,
    `Papers.arxiv_1203_5770.Filter.doubleSeq_tendsto_prod_of_tendstoUniformly_Ici`,
    `Papers.arxiv_1203_5770.Filter.doubleSeq_tendsto_prod_of_tendstoUniformly`,
    `Papers.arxiv_1203_5770.Filter.doubleSeq_tendsto_prod_of_uniform_eps`.
-/

public section

namespace Papers.arxiv_1203_5770.Filter

open _root_.Filter Topology
open scoped Uniformity

/-- A real double sequence `ϕ : ℕ → ℕ → ℝ` converges to `L` along `atTop ×ˢ atTop` if and only if
for every `ε > 0`, there exists `N : ℕ` such that `|ϕ k n - L| < ε` for all `k ≥ N` and
`n ≥ N`. -/
theorem tendsto_prod_atTop_iff {ϕ : ℕ → ℕ → ℝ} {L : ℝ} :
    Tendsto (Function.uncurry ϕ) (atTop ×ˢ atTop) (𝓝 L) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ n ≥ N, |ϕ k n - L| < ε := by
  rw [_root_.Filter.prod_atTop_atTop_eq, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨max N.1 N.2, fun k hk n hn ↦ ?_⟩
    have hp : N ≤ (k, n) := ⟨(le_max_left N.1 N.2).trans hk, (le_max_right N.1 N.2).trans hn⟩
    simpa only [Function.uncurry_apply_pair, Real.dist_eq] using hN (k, n) hp
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨(N, N), fun p hp ↦ ?_⟩
    simpa only [Function.uncurry, Real.dist_eq] using hN p.1 hp.1 p.2 hp.2

/-- A pair of index sequences `(k, n)` on `ℕ` forms a double subsequence when both `k` and `n` are
strictly increasing. -/
@[expose] def IsDoubleSubseq (k n : ℕ → ℕ) : Prop :=
  StrictMono k ∧ StrictMono n

/-- Characterization of `IsDoubleSubseq` as strict monotonicity of both index sequences. -/
theorem isDoubleSubseq_def {k n : ℕ → ℕ} :
    IsDoubleSubseq k n ↔ StrictMono k ∧ StrictMono n :=
  Iff.rfl

/-- The first index sequence of a double subsequence is strictly increasing. -/
theorem IsDoubleSubseq.strictMono_fst {k n : ℕ → ℕ} (h : IsDoubleSubseq k n) : StrictMono k :=
  h.1

/-- The second index sequence of a double subsequence is strictly increasing. -/
theorem IsDoubleSubseq.strictMono_snd {k n : ℕ → ℕ} (h : IsDoubleSubseq k n) : StrictMono n :=
  h.2

/-- The first index sequence of a double subsequence tends to `atTop`. -/
theorem IsDoubleSubseq.tendsto_fst {k n : ℕ → ℕ} (h : IsDoubleSubseq k n) :
    Tendsto k atTop atTop :=
  h.1.tendsto_atTop

/-- The second index sequence of a double subsequence tends to `atTop`. -/
theorem IsDoubleSubseq.tendsto_snd {k n : ℕ → ℕ} (h : IsDoubleSubseq k n) :
    Tendsto n atTop atTop :=
  h.2.tendsto_atTop

/-- The product reindexing `(s, t) ↦ (k s, n t)` of a double subsequence tends to `atTop ×ˢ atTop`
along `atTop ×ˢ atTop`. -/
theorem IsDoubleSubseq.tendsto_prod {k n : ℕ → ℕ} (h : IsDoubleSubseq k n) :
    Tendsto (fun p : ℕ × ℕ ↦ (k p.1, n p.2)) (atTop ×ˢ atTop) (atTop ×ˢ atTop) :=
  h.tendsto_fst.prodMap h.tendsto_snd

/-- If `(k, n)` is a double subsequence with `1 ≤ k 0` and `1 ≤ n 0`, then `1 ≤ k s` and
`1 ≤ n t` for all `s` and `t`. -/
theorem IsDoubleSubseq.one_le_of_le {k n : ℕ → ℕ} (h : IsDoubleSubseq k n)
    (hk : 1 ≤ k 0) (hn : 1 ≤ n 0) : (∀ s, 1 ≤ k s) ∧ (∀ t, 1 ≤ n t) :=
  ⟨fun s ↦ hk.trans (h.1.monotone (Nat.zero_le s)),
   fun t ↦ hn.trans (h.2.monotone (Nat.zero_le t))⟩

/-- If every row `j ↦ ϕ i j` (`1 ≤ i`) converges to `w i` as `j → ∞`, and `(k, n)` is a double
subsequence with `1 ≤ k s` for all `s`, then each restricted row `t ↦ ϕ (k s) (n t)` converges to
`w (k s)` as `t → ∞`. Note that the boundedness, positivity, and `1 ≤ n t` hypotheses of the
source statement are not required for this conclusion. -/
theorem doubleSeq_subseq_inner_tendsto {ϕ : ℕ → ℕ → ℝ} {w : ℕ → ℝ} {k n : ℕ → ℕ}
    (hw : ∀ i, 1 ≤ i → Tendsto (fun j ↦ ϕ i j) atTop (𝓝 (w i)))
    (hsub : IsDoubleSubseq k n) (hk : ∀ s, 1 ≤ k s) :
    ∀ s, Tendsto (fun t ↦ ϕ (k s) (n t)) atTop (𝓝 (w (k s))) :=
  fun s ↦ (hw (k s) (hk s)).comp hsub.tendsto_snd

/-- If every row `j ↦ ϕ i j` (`1 ≤ i`) converges to `w i` and `w i → L` as `i → ∞`, then for any
double subsequence `(k, n)` with `1 ≤ k s` for all `s`, the iterated limit
`s ↦ atTop.limUnder (fun t ↦ ϕ (k s) (n t))` converges to `L` as `s → ∞`. Note that the
boundedness, positivity, and `1 ≤ n t` hypotheses of the source statement are not required for this
conclusion. -/
theorem doubleSeq_subseq_iterated_tendsto {ϕ : ℕ → ℕ → ℝ} {w : ℕ → ℝ} {k n : ℕ → ℕ} {L : ℝ}
    (hw : ∀ i, 1 ≤ i → Tendsto (fun j ↦ ϕ i j) atTop (𝓝 (w i)))
    (hL : Tendsto w atTop (𝓝 L)) (hsub : IsDoubleSubseq k n) (hk : ∀ s, 1 ≤ k s) :
    Tendsto (fun s ↦ atTop.limUnder (fun t ↦ ϕ (k s) (n t))) atTop (𝓝 L) := by
  have hinner : ∀ s, atTop.limUnder (fun t ↦ ϕ (k s) (n t)) = w (k s) := fun s ↦
    (doubleSeq_subseq_inner_tendsto hw hsub hk s).limUnder_eq
  exact (hL.comp hsub.tendsto_fst).congr fun s ↦ (hinner s).symm

private lemma IsDoubleSubseq.prod_lt_prod {k n : ℕ → ℕ} (h : IsDoubleSubseq k n)
    {p q : ℕ × ℕ} (hpq : p < q) : (k p.1, n p.2) < (k q.1, n q.2) := by
  refine ⟨⟨h.1.monotone hpq.1.1, h.2.monotone hpq.1.2⟩, fun hle ↦ hpq.2 ?_⟩
  exact ⟨h.1.le_iff_le.mp hle.1, h.2.le_iff_le.mp hle.2⟩

/-- If `(k, n)` is a double subsequence with `1 ≤ k s` and `1 ≤ n t`, and `ϕ (k s) (n t) < ϕ i j`
whenever `(i, j) < (k s, n t)` with `1 ≤ i, j`, then `(s, t) ↦ ϕ (k s) (n t)` is strictly antitone
on `ℕ × ℕ`. -/
theorem IsDoubleSubseq.strictAnti_comp {ϕ : ℕ → ℕ → ℝ} {k n : ℕ → ℕ}
    (hsub : IsDoubleSubseq k n) (hk : ∀ s, 1 ≤ k s) (hn : ∀ t, 1 ≤ n t)
    (hlt : ∀ s t i j, 1 ≤ i → 1 ≤ j → (i, j) < (k s, n t) → ϕ (k s) (n t) < ϕ i j) :
    StrictAnti (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)) :=
  fun p q hpq ↦ hlt q.1 q.2 (k p.1) (n p.2) (hk p.1) (hn p.2) (hsub.prod_lt_prod hpq)

/-- If `(k, n)` is a double subsequence with `1 ≤ k s` and `1 ≤ n t`, and `ϕ i j < ϕ (k s) (n t)`
whenever `(i, j) < (k s, n t)` with `1 ≤ i, j`, then `(s, t) ↦ ϕ (k s) (n t)` is strictly
monotone on `ℕ × ℕ`. -/
theorem IsDoubleSubseq.strictMono_comp {ϕ : ℕ → ℕ → ℝ} {k n : ℕ → ℕ}
    (hsub : IsDoubleSubseq k n) (hk : ∀ s, 1 ≤ k s) (hn : ∀ t, 1 ≤ n t)
    (hgt : ∀ s t i j, 1 ≤ i → 1 ≤ j → (i, j) < (k s, n t) → ϕ i j < ϕ (k s) (n t)) :
    StrictMono (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)) :=
  fun p q hpq ↦ hgt q.1 q.2 (k p.1) (n p.2) (hk p.1) (hn p.2) (hsub.prod_lt_prod hpq)

private lemma antitone_limits_eq_of_isGLB {f : ℕ × ℕ → ℝ} {L : ℝ}
    (hanti : Antitone f) (hL : IsGLB (Set.range f) L) :
    Tendsto f (atTop ×ˢ atTop) (𝓝 L) ∧
      (∀ s, ∃ y, Tendsto (fun t ↦ f (s, t)) atTop (𝓝 y)) ∧
      (∀ t, ∃ x, Tendsto (fun s ↦ f (s, t)) atTop (𝓝 x)) ∧
      atTop.limUnder (fun s ↦ atTop.limUnder (fun t ↦ f (s, t))) = L ∧
      atTop.limUnder (fun t ↦ atTop.limUnder (fun s ↦ f (s, t))) = L := by
  have hprod : Tendsto f (atTop ×ˢ atTop) (𝓝 L) := by
    rw [_root_.Filter.prod_atTop_atTop_eq]
    exact tendsto_atTop_isGLB hanti hL
  have hs_ex : ∀ s, ∃ y, Tendsto (fun t ↦ f (s, t)) atTop (𝓝 y) := by
    intro s
    have hrow_anti : Antitone (fun t ↦ f (s, t)) := fun _ _ ht ↦ hanti ⟨le_rfl, ht⟩
    have hrow_bdd : BddBelow (Set.range fun t ↦ f (s, t)) := by
      refine ⟨L, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact hL.1 ⟨(s, t), rfl⟩
    exact ⟨sInf (Set.range fun t ↦ f (s, t)),
      tendsto_atTop_isGLB hrow_anti (isGLB_csInf ⟨f (s, 0), 0, rfl⟩ hrow_bdd)⟩
  have ht_ex : ∀ t, ∃ x, Tendsto (fun s ↦ f (s, t)) atTop (𝓝 x) := by
    intro t
    have hcol_anti : Antitone (fun s ↦ f (s, t)) := fun _ _ hs ↦ hanti ⟨hs, le_rfl⟩
    have hcol_bdd : BddBelow (Set.range fun s ↦ f (s, t)) := by
      refine ⟨L, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact hL.1 ⟨(s, t), rfl⟩
    exact ⟨sInf (Set.range fun s ↦ f (s, t)),
      tendsto_atTop_isGLB hcol_anti (isGLB_csInf ⟨f (0, t), 0, rfl⟩ hcol_bdd)⟩
  have hlim_st : atTop.limUnder (fun s ↦ atTop.limUnder (fun t ↦ f (s, t))) = L :=
    _root_.Filter.limUnder_limUnder_of_tendsto_prod_left hprod (Eventually.of_forall hs_ex)
  have hcomm :
      atTop.limUnder (fun t ↦ atTop.limUnder (fun s ↦ f (s, t))) =
        atTop.limUnder (fun s ↦ atTop.limUnder (fun t ↦ f (s, t))) :=
    _root_.Filter.limUnder_limUnder_comm_of_tendsto_prod hprod
      (Eventually.of_forall ht_ex) (Eventually.of_forall hs_ex)
  exact ⟨hprod, hs_ex, ht_ex, hlim_st, hcomm.trans hlim_st⟩

private lemma monotone_limits_eq_of_isLUB {f : ℕ × ℕ → ℝ} {L : ℝ}
    (hmono : Monotone f) (hL : IsLUB (Set.range f) L) :
    Tendsto f (atTop ×ˢ atTop) (𝓝 L) ∧
      (∀ s, ∃ y, Tendsto (fun t ↦ f (s, t)) atTop (𝓝 y)) ∧
      (∀ t, ∃ x, Tendsto (fun s ↦ f (s, t)) atTop (𝓝 x)) ∧
      atTop.limUnder (fun s ↦ atTop.limUnder (fun t ↦ f (s, t))) = L ∧
      atTop.limUnder (fun t ↦ atTop.limUnder (fun s ↦ f (s, t))) = L := by
  have hprod : Tendsto f (atTop ×ˢ atTop) (𝓝 L) := by
    rw [_root_.Filter.prod_atTop_atTop_eq]
    exact tendsto_atTop_isLUB hmono hL
  have hs_ex : ∀ s, ∃ y, Tendsto (fun t ↦ f (s, t)) atTop (𝓝 y) := by
    intro s
    have hrow_mono : Monotone (fun t ↦ f (s, t)) := fun _ _ ht ↦ hmono ⟨le_rfl, ht⟩
    have hrow_bdd : BddAbove (Set.range fun t ↦ f (s, t)) := by
      refine ⟨L, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact hL.1 ⟨(s, t), rfl⟩
    exact ⟨sSup (Set.range fun t ↦ f (s, t)),
      tendsto_atTop_isLUB hrow_mono (isLUB_csSup ⟨f (s, 0), 0, rfl⟩ hrow_bdd)⟩
  have ht_ex : ∀ t, ∃ x, Tendsto (fun s ↦ f (s, t)) atTop (𝓝 x) := by
    intro t
    have hcol_mono : Monotone (fun s ↦ f (s, t)) := fun _ _ hs ↦ hmono ⟨hs, le_rfl⟩
    have hcol_bdd : BddAbove (Set.range fun s ↦ f (s, t)) := by
      refine ⟨L, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact hL.1 ⟨(s, t), rfl⟩
    exact ⟨sSup (Set.range fun s ↦ f (s, t)),
      tendsto_atTop_isLUB hcol_mono (isLUB_csSup ⟨f (0, t), 0, rfl⟩ hcol_bdd)⟩
  have hlim_st : atTop.limUnder (fun s ↦ atTop.limUnder (fun t ↦ f (s, t))) = L :=
    _root_.Filter.limUnder_limUnder_of_tendsto_prod_left hprod (Eventually.of_forall hs_ex)
  have hcomm :
      atTop.limUnder (fun t ↦ atTop.limUnder (fun s ↦ f (s, t))) =
        atTop.limUnder (fun s ↦ atTop.limUnder (fun t ↦ f (s, t))) :=
    _root_.Filter.limUnder_limUnder_comm_of_tendsto_prod hprod
      (Eventually.of_forall ht_ex) (Eventually.of_forall hs_ex)
  exact ⟨hprod, hs_ex, ht_ex, hlim_st, hcomm.trans hlim_st⟩

/-- Decreasing branch: if `ϕ : ℕ → ℕ → ℝ` is positive on `1 ≤ i, j`, `1 ≤ k s` and `1 ≤ n t`
for all `s, t`, the reindexed sequence `p ↦ ϕ (k p.1) (n p.2)` is strictly antitone on `ℕ × ℕ`,
and `L` is the greatest lower bound of its range, then `0 ≤ L`, the sequence converges jointly to
`L` along `atTop ×ˢ atTop`, every row and column converges, and both iterated limits equal `L`.
Neither upper boundedness nor `IsDoubleSubseq k n` is required once `StrictAnti` and `IsGLB` are
assumed. -/
theorem doubleSeq_subseq_strictAnti_limits_eq {ϕ : ℕ → ℕ → ℝ} {k n : ℕ → ℕ} {L : ℝ}
    (hpos : ∀ i j, 1 ≤ i → 1 ≤ j → 0 < ϕ i j) (hk : ∀ s, 1 ≤ k s) (hn : ∀ t, 1 ≤ n t)
    (hanti : StrictAnti (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)))
    (hL : IsGLB (Set.range (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2))) L) :
    0 ≤ L ∧
      Tendsto (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)) (atTop ×ˢ atTop) (𝓝 L) ∧
      (∀ s, ∃ y, Tendsto (fun t ↦ ϕ (k s) (n t)) atTop (𝓝 y)) ∧
      (∀ t, ∃ x, Tendsto (fun s ↦ ϕ (k s) (n t)) atTop (𝓝 x)) ∧
      atTop.limUnder (fun s ↦ atTop.limUnder (fun t ↦ ϕ (k s) (n t))) = L ∧
      atTop.limUnder (fun t ↦ atTop.limUnder (fun s ↦ ϕ (k s) (n t))) = L := by
  have hnonneg : 0 ≤ L := by
    apply hL.2
    rintro _ ⟨p, rfl⟩
    exact (hpos (k p.1) (n p.2) (hk p.1) (hn p.2)).le
  exact ⟨hnonneg, antitone_limits_eq_of_isGLB hanti.antitone hL⟩

/-- Existence form of the decreasing branch: if `ϕ : ℕ → ℕ → ℝ` is positive on `1 ≤ i, j`,
`1 ≤ k s` and `1 ≤ n t` for all `s, t`, and `p ↦ ϕ (k p.1) (n p.2)` is strictly antitone on
`ℕ × ℕ`, then there exists `L ≥ 0` such that the joint limit and both iterated limits exist and
equal `L`. -/
theorem doubleSeq_subseq_strictAnti_exists_limit {ϕ : ℕ → ℕ → ℝ} {k n : ℕ → ℕ}
    (hpos : ∀ i j, 1 ≤ i → 1 ≤ j → 0 < ϕ i j) (hk : ∀ s, 1 ≤ k s) (hn : ∀ t, 1 ≤ n t)
    (hanti : StrictAnti (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2))) :
    ∃ L, 0 ≤ L ∧
      Tendsto (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)) (atTop ×ˢ atTop) (𝓝 L) ∧
      (∀ s, ∃ y, Tendsto (fun t ↦ ϕ (k s) (n t)) atTop (𝓝 y)) ∧
      (∀ t, ∃ x, Tendsto (fun s ↦ ϕ (k s) (n t)) atTop (𝓝 x)) ∧
      atTop.limUnder (fun s ↦ atTop.limUnder (fun t ↦ ϕ (k s) (n t))) = L ∧
      atTop.limUnder (fun t ↦ atTop.limUnder (fun s ↦ ϕ (k s) (n t))) = L := by
  have hbdd : BddBelow (Set.range (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (hpos (k p.1) (n p.2) (hk p.1) (hn p.2)).le
  have hL : IsGLB (Set.range (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)))
      (sInf (Set.range (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)))) :=
    isGLB_csInf ⟨ϕ (k 0) (n 0), (0, 0), rfl⟩ hbdd
  exact ⟨_, doubleSeq_subseq_strictAnti_limits_eq hpos hk hn hanti hL⟩

/-- Increasing branch (`IsLUB` form): if `0 < ϕ i j ≤ C` for `1 ≤ i, j`, `1 ≤ k s` and `1 ≤ n t`
for all `s, t`, the reindexed sequence `p ↦ ϕ (k p.1) (n p.2)` is strictly monotone on `ℕ × ℕ`,
and `L` is the least upper bound of its range, then `0 ≤ L ≤ C`, the sequence converges jointly to
`L` along `atTop ×ˢ atTop`, every row and column converges, and both iterated limits equal `L`.
Note that `IsDoubleSubseq k n` is not required once `StrictMono` is assumed, and `0 < C` follows
from positivity and upper boundedness at `(k 0, n 0)`. -/
theorem doubleSeq_subseq_strictMono_limits_eq {ϕ : ℕ → ℕ → ℝ} {k n : ℕ → ℕ} {C L : ℝ}
    (hbd : ∀ i j, 1 ≤ i → 1 ≤ j → 0 < ϕ i j ∧ ϕ i j ≤ C)
    (hk : ∀ s, 1 ≤ k s) (hn : ∀ t, 1 ≤ n t)
    (hmono : StrictMono (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)))
    (hL : IsLUB (Set.range (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2))) L) :
    0 ≤ L ∧ L ≤ C ∧
      Tendsto (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)) (atTop ×ˢ atTop) (𝓝 L) ∧
      (∀ s, ∃ y, Tendsto (fun t ↦ ϕ (k s) (n t)) atTop (𝓝 y)) ∧
      (∀ t, ∃ x, Tendsto (fun s ↦ ϕ (k s) (n t)) atTop (𝓝 x)) ∧
      atTop.limUnder (fun s ↦ atTop.limUnder (fun t ↦ ϕ (k s) (n t))) = L ∧
      atTop.limUnder (fun t ↦ atTop.limUnder (fun s ↦ ϕ (k s) (n t))) = L := by
  have hnonneg : 0 ≤ L :=
    (hbd (k 0) (n 0) (hk 0) (hn 0)).1.le.trans (hL.1 ⟨(0, 0), rfl⟩)
  have hleC : L ≤ C := by
    apply hL.2
    rintro _ ⟨p, rfl⟩
    exact (hbd (k p.1) (n p.2) (hk p.1) (hn p.2)).2
  exact ⟨hnonneg, hleC, monotone_limits_eq_of_isLUB hmono.monotone hL⟩

/-- Increasing branch (existence form): if `0 < ϕ i j ≤ C` for `1 ≤ i, j`, `1 ≤ k s` and `1 ≤ n t`
for all `s, t`, and `p ↦ ϕ (k p.1) (n p.2)` is strictly monotone on `ℕ × ℕ`, then there exists
`L ∈ [0, C]` such that the joint limit and both iterated limits exist and equal `L`. Note that
`0 < C` follows from `hbd` at `(k 0, n 0)`, and `IsDoubleSubseq k n` is not required once
`StrictMono` is assumed. -/
theorem doubleSeq_subseq_strictMono_exists_limit {ϕ : ℕ → ℕ → ℝ} {k n : ℕ → ℕ} {C : ℝ}
    (hbd : ∀ i j, 1 ≤ i → 1 ≤ j → 0 < ϕ i j ∧ ϕ i j ≤ C)
    (hk : ∀ s, 1 ≤ k s) (hn : ∀ t, 1 ≤ n t)
    (hmono : StrictMono (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2))) :
    ∃ L, 0 ≤ L ∧ L ≤ C ∧
      Tendsto (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)) (atTop ×ˢ atTop) (𝓝 L) ∧
      (∀ s, ∃ y, Tendsto (fun t ↦ ϕ (k s) (n t)) atTop (𝓝 y)) ∧
      (∀ t, ∃ x, Tendsto (fun s ↦ ϕ (k s) (n t)) atTop (𝓝 x)) ∧
      atTop.limUnder (fun s ↦ atTop.limUnder (fun t ↦ ϕ (k s) (n t))) = L ∧
      atTop.limUnder (fun t ↦ atTop.limUnder (fun s ↦ ϕ (k s) (n t))) = L := by
  have hbdd : BddAbove (Set.range (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2))) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (hbd (k p.1) (n p.2) (hk p.1) (hn p.2)).2
  have hL : IsLUB (Set.range (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)))
      (sSup (Set.range (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)))) :=
    isLUB_csSup ⟨ϕ (k 0) (n 0), (0, 0), rfl⟩ hbdd
  exact ⟨_, doubleSeq_subseq_strictMono_limits_eq hbd hk hn hmono hL⟩

/-- Equivalence between `TendstoUniformlyOn (fun n k ↦ ϕ k n) w atTop (Set.Ici m)` and the
explicit `ε`-`N` uniform row-convergence condition
`∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ k ≥ m, |ϕ k n - w k| < ε`. -/
theorem tendstoUniformlyOn_Ici_iff {ϕ : ℕ → ℕ → ℝ} {w : ℕ → ℝ} {m : ℕ} :
    TendstoUniformlyOn (fun n k ↦ ϕ k n) w atTop (Set.Ici m) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ m, |ϕ k n - w k| < ε := by
  rw [Metric.tendstoUniformlyOn_iff]
  simp only [eventually_atTop, Set.mem_Ici, Real.dist_eq, abs_sub_comm (w _)]

/-- If `n ↦ (fun k ↦ ϕ k n)` converges uniformly on `Set.Ici m` to `w` as `n → ∞` and `w k → L`
as `k → ∞` in a uniform space, then `Function.uncurry ϕ` converges to `L` along `atTop ×ˢ atTop`. -/
theorem doubleSeq_tendsto_prod_of_tendstoUniformly_Ici {α : Type*} [UniformSpace α]
    {ϕ : ℕ → ℕ → α} {w : ℕ → α} {L : α} {m : ℕ}
    (hunif : TendstoUniformlyOn (fun n k ↦ ϕ k n) w atTop (Set.Ici m))
    (hw : Tendsto w atTop (𝓝 L)) :
    Tendsto (Function.uncurry ϕ) (atTop ×ˢ atTop) (𝓝 L) := by
  rw [Uniform.tendsto_nhds_right]
  intro u hu
  rw [mem_map]
  obtain ⟨v, hv, hvu⟩ := comp_mem_uniformity_sets hu
  have h1 : ∀ᶠ k in atTop, (L, w k) ∈ v := (Uniform.tendsto_nhds_right.mp hw) hv
  have hm : ∀ᶠ k in atTop, m ≤ k := eventually_ge_atTop m
  have h2 : ∀ᶠ n in atTop, ∀ k ∈ Set.Ici m, (w k, ϕ k n) ∈ v := hunif v hv
  filter_upwards [(h1.and hm).prod_mk h2] with p ⟨⟨hp1, hpm⟩, hp2⟩
  exact hvu ⟨w p.1, hp1, hp2 p.1 hpm⟩

/-- If `n ↦ (fun k ↦ ϕ k n)` converges uniformly on `Set.Ici 1` to `w` as `n → ∞` and `w k → L`
as `k → ∞` in a uniform space, then `Function.uncurry ϕ` converges to `L` along `atTop ×ˢ atTop`. -/
theorem doubleSeq_tendsto_prod_of_tendstoUniformly {α : Type*} [UniformSpace α]
    {ϕ : ℕ → ℕ → α} {w : ℕ → α} {L : α}
    (hunif : TendstoUniformlyOn (fun n k ↦ ϕ k n) w atTop (Set.Ici 1))
    (hw : Tendsto w atTop (𝓝 L)) :
    Tendsto (Function.uncurry ϕ) (atTop ×ˢ atTop) (𝓝 L) :=
  doubleSeq_tendsto_prod_of_tendstoUniformly_Ici hunif hw

/-- If a real double sequence `ϕ : ℕ → ℕ → ℝ` satisfies `ϕ k n → w k` uniformly for `k ≥ 1` in
`ε`-`N` form and `w k → L` as `k → ∞`, then `Function.uncurry ϕ` converges to `L` along
`atTop ×ˢ atTop`. -/
theorem doubleSeq_tendsto_prod_of_uniform_eps {ϕ : ℕ → ℕ → ℝ} {w : ℕ → ℝ} {L : ℝ}
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ 1, |ϕ k n - w k| < ε)
    (hw : Tendsto w atTop (𝓝 L)) :
    Tendsto (Function.uncurry ϕ) (atTop ×ˢ atTop) (𝓝 L) :=
  doubleSeq_tendsto_prod_of_tendstoUniformly (tendstoUniformlyOn_Ici_iff.mpr hunif) hw

private lemma tendsto_inv_nat_real : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) := by
  have hcast : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop :=
    tendsto_atTop.2 fun b ↦
      let ⟨n, hn⟩ := exists_nat_ge b
      eventually_atTop.2 ⟨n, fun _ hm ↦ hn.trans (Nat.cast_le.2 hm)⟩
  exact hcast.inv_tendsto_atTop

private lemma inv_add_inv_lt_of_prod_lt {i j k n : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : (i, j) < (k, n)) : (k : ℝ)⁻¹ + (n : ℝ)⁻¹ < (i : ℝ)⁻¹ + (j : ℝ)⁻¹ := by
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hinv_k : (k : ℝ)⁻¹ ≤ (i : ℝ)⁻¹ := inv_anti₀ hi_pos (Nat.cast_le.mpr h.1.1)
  have hinv_n : (n : ℝ)⁻¹ ≤ (j : ℝ)⁻¹ := inv_anti₀ hj_pos (Nat.cast_le.mpr h.1.2)
  have hstrict : i < k ∨ j < n := by
    rcases lt_or_eq_of_le h.1.1 with hik | hik
    · exact Or.inl hik
    · refine Or.inr (lt_of_le_of_ne h.1.2 fun hjn ↦ h.2 ?_)
      exact ⟨hik.symm.le, hjn.symm.le⟩
  rcases hstrict with hik | hjn
  · linarith [inv_strictAnti₀ hi_pos (Nat.cast_lt.mpr hik)]
  · linarith [inv_strictAnti₀ hj_pos (Nat.cast_lt.mpr hjn)]

/-- Non-vacuity witness for double subsequence convergence, the strictly antitone branch, and
uniform row convergence on a non-constant positive real double sequence
`ϕ k n = 1 + k⁻¹ + n⁻¹` with double subsequence `(k s, n t) = (s + 1, t + 1)` and limit `1`. -/
theorem exists_doubleSeq_strictAnti_and_uniform_witness :
    ∃ (ϕ : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (k n : ℕ → ℕ),
      ϕ 1 1 ≠ ϕ 2 2 ∧
      (∀ i j, 1 ≤ i → 1 ≤ j → 0 < ϕ i j) ∧
      IsDoubleSubseq k n ∧ 1 ≤ k 0 ∧ 1 ≤ n 0 ∧
      StrictAnti (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)) ∧
      IsGLB (Set.range (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2))) 1 ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ i ≥ 1, |ϕ i m - w i| < ε) ∧
      Tendsto w atTop (𝓝 1) ∧
      Tendsto (Function.uncurry ϕ) (atTop ×ˢ atTop) (𝓝 1) ∧
      Tendsto (fun s ↦ atTop.limUnder (fun t ↦ ϕ (k s) (n t))) atTop (𝓝 1) ∧
      atTop.limUnder (fun s ↦ atTop.limUnder (fun t ↦ ϕ (k s) (n t))) = 1 ∧
      atTop.limUnder (fun t ↦ atTop.limUnder (fun s ↦ ϕ (k s) (n t))) = 1 := by
  let ϕ : ℕ → ℕ → ℝ := fun i j ↦ 1 + (i : ℝ)⁻¹ + (j : ℝ)⁻¹
  let w : ℕ → ℝ := fun i ↦ 1 + (i : ℝ)⁻¹
  let k : ℕ → ℕ := fun s ↦ s + 1
  let n : ℕ → ℕ := fun t ↦ t + 1
  have hne : ϕ 1 1 ≠ ϕ 2 2 := by
    dsimp [ϕ]
    norm_num
  have hpos : ∀ i j, 1 ≤ i → 1 ≤ j → 0 < ϕ i j := fun i j hi hj ↦ by
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    dsimp [ϕ]
    positivity
  have hsub : IsDoubleSubseq k n :=
    ⟨fun _ _ h ↦ Nat.add_lt_add_right h 1, fun _ _ h ↦ Nat.add_lt_add_right h 1⟩
  have hk0 : 1 ≤ k 0 := le_rfl
  have hn0 : 1 ≤ n 0 := le_rfl
  obtain ⟨hk, hn⟩ := hsub.one_le_of_le hk0 hn0
  have hlt : ∀ s t i j, 1 ≤ i → 1 ≤ j → (i, j) < (k s, n t) → ϕ (k s) (n t) < ϕ i j :=
    fun s t i j hi hj hij ↦ by
      dsimp [ϕ]
      linarith [inv_add_inv_lt_of_prod_lt hi hj hij]
  have hanti : StrictAnti (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)) :=
    hsub.strictAnti_comp hk hn hlt
  have hL : IsGLB (Set.range (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2))) 1 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      dsimp [ϕ, k, n]
      have hnn : (0 : ℝ) ≤ ((p.1 + 1 : ℕ) : ℝ)⁻¹ + ((p.2 + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    · intro b hb
      by_contra hlt_b
      have hb1 : 1 < b := lt_of_not_ge hlt_b
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hb1)
      have hmem := hb ⟨(2 * N + 1, 2 * N + 1), rfl⟩
      have hcast_eq : ((2 * N + 1 + 1 : ℕ) : ℝ) = 2 * ((N : ℝ) + 1) := by
        push_cast
        ring
      have hle_val : ϕ (k (2 * N + 1)) (n (2 * N + 1)) < b := by
        dsimp [ϕ, k, n]
        rw [hcast_eq]
        have htwo : (2 * ((N : ℝ) + 1))⁻¹ + (2 * ((N : ℝ) + 1))⁻¹ = ((N : ℝ) + 1)⁻¹ := by
          rw [mul_inv, ← add_mul]
          norm_num
        rw [add_assoc, htwo]
        rw [one_div] at hN
        linarith
      linarith
  have hw_lim : Tendsto w atTop (𝓝 1) := by
    have h1 : Tendsto (fun i : ℕ ↦ 1 + (i : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_nat_real
    simpa only [add_zero] using h1
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ i ≥ 1, |ϕ i m - w i| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N + 1, fun m hm i _ ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNm : ((N : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hm
    have hinv_le : (m : ℝ)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hNm
    have heq : ϕ i m - w i = (m : ℝ)⁻¹ := by
      dsimp [ϕ, w]
      ring
    rw [heq, abs_of_pos (inv_pos.mpr hm_pos)]
    rw [one_div] at hN
    linarith
  have hw_row : ∀ i, 1 ≤ i → Tendsto (fun j ↦ ϕ i j) atTop (𝓝 (w i)) := fun i _ ↦ by
    have h1 : Tendsto (fun j : ℕ ↦ 1 + (i : ℝ)⁻¹ + (j : ℝ)⁻¹) atTop (𝓝 (1 + (i : ℝ)⁻¹ + 0)) :=
      tendsto_const_nhds.add tendsto_inv_nat_real
    simpa only [add_zero] using h1
  have hprod_ϕ : Tendsto (Function.uncurry ϕ) (atTop ×ˢ atTop) (𝓝 1) :=
    doubleSeq_tendsto_prod_of_uniform_eps hunif hw_lim
  have hiter_sub : Tendsto (fun s ↦ atTop.limUnder (fun t ↦ ϕ (k s) (n t))) atTop (𝓝 1) :=
    doubleSeq_subseq_iterated_tendsto hw_row hw_lim hsub hk
  obtain ⟨_, _, _, _, hlim_st, hlim_ts⟩ :=
    doubleSeq_subseq_strictAnti_limits_eq hpos hk hn hanti hL
  exact ⟨ϕ, w, k, n, hne, hpos, hsub, hk0, hn0, hanti, hL, hunif, hw_lim, hprod_ϕ, hiter_sub,
    hlim_st, hlim_ts⟩

/-- Non-vacuity witness for the strictly monotone bounded branch on the non-constant positive
real double sequence `ϕ k n = 3 - k⁻¹ - n⁻¹` bounded above by `3`, with double subsequence
`(k s, n t) = (s + 1, t + 1)` and limit `3`. -/
theorem exists_doubleSeq_strictMono_witness :
    ∃ (ϕ : ℕ → ℕ → ℝ) (k n : ℕ → ℕ),
      ϕ 1 1 ≠ ϕ 2 2 ∧
      (∀ i j, 1 ≤ i → 1 ≤ j → 0 < ϕ i j ∧ ϕ i j ≤ 3) ∧
      IsDoubleSubseq k n ∧ 1 ≤ k 0 ∧ 1 ≤ n 0 ∧
      StrictMono (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)) ∧
      IsLUB (Set.range (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2))) 3 ∧
      Tendsto (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)) (atTop ×ˢ atTop) (𝓝 3) ∧
      atTop.limUnder (fun s ↦ atTop.limUnder (fun t ↦ ϕ (k s) (n t))) = 3 ∧
      atTop.limUnder (fun t ↦ atTop.limUnder (fun s ↦ ϕ (k s) (n t))) = 3 := by
  let ϕ : ℕ → ℕ → ℝ := fun i j ↦ 3 - (i : ℝ)⁻¹ - (j : ℝ)⁻¹
  let k : ℕ → ℕ := fun s ↦ s + 1
  let n : ℕ → ℕ := fun t ↦ t + 1
  have hne : ϕ 1 1 ≠ ϕ 2 2 := by
    dsimp [ϕ]
    norm_num
  have hbd : ∀ i j, 1 ≤ i → 1 ≤ j → 0 < ϕ i j ∧ ϕ i j ≤ 3 := fun i j hi hj ↦ by
    have hi1 : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    have hi_inv : (i : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hi1
    have hj_inv : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hj1
    have hi_pos : (0 : ℝ) ≤ (i : ℝ)⁻¹ := by positivity
    have hj_pos : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
    dsimp [ϕ]
    constructor <;> linarith
  have hsub : IsDoubleSubseq k n :=
    ⟨fun _ _ h ↦ Nat.add_lt_add_right h 1, fun _ _ h ↦ Nat.add_lt_add_right h 1⟩
  have hk0 : 1 ≤ k 0 := le_rfl
  have hn0 : 1 ≤ n 0 := le_rfl
  obtain ⟨hk, hn⟩ := hsub.one_le_of_le hk0 hn0
  have hgt : ∀ s t i j, 1 ≤ i → 1 ≤ j → (i, j) < (k s, n t) → ϕ i j < ϕ (k s) (n t) :=
    fun s t i j hi hj hij ↦ by
      dsimp [ϕ]
      linarith [inv_add_inv_lt_of_prod_lt hi hj hij]
  have hmono : StrictMono (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2)) :=
    hsub.strictMono_comp hk hn hgt
  have hL : IsLUB (Set.range (fun p : ℕ × ℕ ↦ ϕ (k p.1) (n p.2))) 3 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact (hbd (k p.1) (n p.2) (hk p.1) (hn p.2)).2
    · intro b hb
      by_contra hlt_b
      have hb3 : b < 3 := lt_of_not_ge hlt_b
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hb3)
      have hmem := hb ⟨(2 * N + 1, 2 * N + 1), rfl⟩
      have hcast_eq : ((2 * N + 1 + 1 : ℕ) : ℝ) = 2 * ((N : ℝ) + 1) := by
        push_cast
        ring
      have hgt_val : b < ϕ (k (2 * N + 1)) (n (2 * N + 1)) := by
        dsimp [ϕ, k, n]
        rw [hcast_eq]
        have htwo : (2 * ((N : ℝ) + 1))⁻¹ + (2 * ((N : ℝ) + 1))⁻¹ = ((N : ℝ) + 1)⁻¹ := by
          rw [mul_inv, ← add_mul]
          norm_num
        rw [sub_sub, htwo]
        rw [one_div] at hN
        linarith
      linarith
  obtain ⟨_, _, hprod, _, _, hlim_st, hlim_ts⟩ :=
    doubleSeq_subseq_strictMono_limits_eq hbd hk hn hmono hL
  exact ⟨ϕ, k, n, hne, hbd, hsub, hk0, hn0, hmono, hL, hprod, hlim_st, hlim_ts⟩

end Papers.arxiv_1203_5770.Filter
