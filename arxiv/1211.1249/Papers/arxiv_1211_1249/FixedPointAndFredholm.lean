module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuemei Chen, Yingying Qi, Chunyan Yang,
   "New Existence Theorems about the Solutions of Some Stochastic Integral Equations",
   arXiv:1211.1249, https://arxiv.org/abs/1211.1249. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Fixed Point Theorems and Deterministic Fredholm Integral Equations

This module formalizes the foundational functional-analytic fixed point principles and the
deterministic nonlinear Fredholm integral equation results from Section 1 and Section 2 of
Xuemei Chen, Yingying Qi, and Chunyan Yang, *New Existence Theorems about the Solutions of Some
Stochastic Integral Equations* (`arXiv:1211.1249`).

## Main declarations

* `Papers.arxiv_1211_1249.IsCompactOperatorOn`: compact operators on subsets of normed spaces,
  with unfolding lemmas `Papers.arxiv_1211_1249.isCompactOperatorOn_def` and
  `Papers.arxiv_1211_1249.isCompactOperatorOn_iff`.
* `Papers.arxiv_1211_1249.schauder_fixed_point`: Schauder's fixed point theorem for a compact
  self-map of a nonempty bounded closed convex subset of a real Banach space.
* `Papers.arxiv_1211_1249.banach_fixed_point`: Banach's contraction mapping theorem on a
  nonempty closed subset of a Banach space over a nontrivially normed field.
* `Papers.arxiv_1211_1249.uniformContinuousOn_of_continuousOn_compact`: uniform continuity of a
  continuous map on a nonempty compact subset of a normed space.
* `Papers.arxiv_1211_1249.fredholmMap`: integral operator evaluation for the Fredholm equation
  on `[a, b]`, with `Papers.arxiv_1211_1249.fredholmMap_def` and
  `Papers.arxiv_1211_1249.fredholmMap_apply`.
* `Papers.arxiv_1211_1249.fredholm_integral_eq_unamended_counterexample`: counterexample
  showing that the unamended bound in the source statement does not guarantee a solution.
* `Papers.arxiv_1211_1249.fredholm_integral_eq_existence`: repaired existence theorem for the
  nonlinear Fredholm integral equation via Arzelà–Ascoli and Schauder's fixed point theorem.
* `Papers.arxiv_1211_1249.fredholm_integral_eq_unique`: global existence and uniqueness theorem
  for the nonlinear Fredholm integral equation via Banach's fixed point theorem.

## Source correspondence

* Section 2, Definition 2.1 corresponds to `IsCompactOperatorOn`.
* Section 1, Theorem 1.1 corresponds to `schauder_fixed_point`.
* Section 1, Theorem 1.2 corresponds to `banach_fixed_point`.
* Section 2, Lemma 2.1 corresponds to `uniformContinuousOn_of_continuousOn_compact`.
* Section 1, Equation (1) and Theorem 1.3 correspond to `fredholmMap`,
  `fredholm_integral_eq_unamended_counterexample`, and `fredholm_integral_eq_existence`.
* Section 1, Theorem 1.4 corresponds to `fredholm_integral_eq_unique`.

## Formalization Notes

In `arXiv:1211.1249` (Section 1, Theorem 1.3, condition (b)), the authors define
`(b - a) * M := max_{(x, y, u) ∈ Q} |F(x, y, u)|` and assume `|lam| * M ≤ r`. Because the
integral over `[a, b]` introduces an additional factor of `b - a`, the operator bound on
`{u ∈ C([a, b], ℝ) | ‖u‖ ≤ r}` is `|lam| * (b - a) * max_Q |F| = |lam| * (b - a)^2 * M`,
rather than `|lam| * M`. When `a = 0`, `b = 2`, `r = 1`, `lam = 1`, and `F ≡ 1`, we have
`M = 1 / 2` and `|lam| * M = 1 / 2 ≤ 1`, but every function in the closed ball fails to solve the
integral equation (`fredholm_integral_eq_unamended_counterexample`). Replacing the hypothesis by
`|lam| * (b - a) * sup_Q |F| ≤ r` yields the valid existence result
`fredholm_integral_eq_existence`.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_1211_1249

/-! ### Compact Operators and Fixed Point Principles -/

/-- An operator `A : E → F` between normed spaces is a **compact operator** on a subset
`M ⊆ E` if `A` is continuous on `M` and maps every bounded subset `S ⊆ M` to a set whose closure
in `F` is compact. -/
def IsCompactOperatorOn {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (M : Set E) (A : E → F) : Prop :=
  ContinuousOn A M ∧ ∀ S ⊆ M, Bornology.IsBounded S → IsCompact (closure (A '' S))

/-- Unfolding characterization of `IsCompactOperatorOn`. -/
theorem isCompactOperatorOn_def {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (M : Set E) (A : E → F) :
    IsCompactOperatorOn M A ↔
      ContinuousOn A M ∧ ∀ S ⊆ M, Bornology.IsBounded S → IsCompact (closure (A '' S)) :=
  Iff.rfl

/-- Characterization of a compact operator on `M`: `A` is continuous on `M` and maps bounded
subsets of `M` to relatively compact sets. -/
@[simp, grind =]
theorem isCompactOperatorOn_iff {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (M : Set E) (A : E → F) :
    IsCompactOperatorOn M A ↔
      ContinuousOn A M ∧ ∀ S ⊆ M, Bornology.IsBounded S → IsCompact (closure (A '' S)) :=
  Iff.rfl

/-- **Schauder's fixed point theorem**: every compact self-map `A : M → M` of a bounded, closed,
convex, nonempty subset `M` of a real normed space `E` has at least one fixed point in `M`. -/
theorem schauder_fixed_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} (hM_bdd : Bornology.IsBounded M)
    (hM_closed : IsClosed M) (hM_conv : Convex ℝ M) (hM_ne : M.Nonempty) {A : E → E}
    (hA_comp : IsCompactOperatorOn M A) (hA_maps : Set.MapsTo A M M) :
    ∃ u ∈ M, Function.IsFixedPt A u :=
  TauCeti.schauderFixedPoint_closedConvex_continuousOn
    hM_closed hM_conv hM_ne hA_comp.1 hA_maps (hA_comp.2 M Subset.rfl hM_bdd)

/-- **Banach's fixed point theorem**: every `k`-contractive self-map `A : M → M` (with
`0 ≤ k < 1`) of a closed, nonempty subset `M` of a Banach space `E` has a unique fixed point in
`M`. -/
theorem banach_fixed_point {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {M : Set E}
    (hM_closed : IsClosed M) (hM_ne : M.Nonempty) {A : E → E}
    (hA_maps : Set.MapsTo A M M) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hA_contr : ∀ u ∈ M, ∀ v ∈ M, ‖A u - A v‖ ≤ k * ‖u - v‖) :
    ∃! u, u ∈ M ∧ Function.IsFixedPt A u := by
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have : Nonempty M := hM_ne.to_subtype
  let g : M → M := hA_maps.restrict A M M
  have hg : ContractingWith ⟨k, hk0⟩ g := by
    refine ⟨hk1, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact hA_contr u.1 u.2 v.1 v.2
  refine ⟨(hg.fixedPoint g).1, ⟨(hg.fixedPoint g).2, Subtype.ext_iff.1 hg.fixedPoint_isFixedPt⟩,
    ?_⟩
  rintro v ⟨hvM, hv_fix⟩
  exact congrArg Subtype.val (hg.fixedPoint_unique (x := ⟨v, hvM⟩) (Subtype.ext hv_fix))

/-- Every continuous map from a compact nonempty subset `M` of a normed group `X` to a normed
group `Y` is uniformly continuous on `M`. -/
theorem uniformContinuousOn_of_continuousOn_compact {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {M : Set X} (hM_compact : IsCompact M) (hM_ne : M.Nonempty)
    {A : X → Y} (hA_cont : ContinuousOn A M) : UniformContinuousOn A M := by
  obtain ⟨_, _⟩ := hM_ne
  exact hM_compact.uniformContinuousOn_of_continuous hA_cont

/-! ### Deterministic Nonlinear Fredholm Integral Equations -/

/-- The integral operator evaluation associated with the nonlinear Fredholm integral equation on
`[a, b]`, sending `u ∈ C([a, b], ℝ)` and `x ∈ [a, b]` to `lam * ∫ y in a..b, F x y (u y)`. -/
@[expose] noncomputable def fredholmMap (F : ℝ → ℝ → ℝ → ℝ) (lam a b : ℝ) (hab : a < b)
    (u : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) : ℝ :=
  lam * ∫ y in a..b, F x.1 y (u (Set.projIcc a b hab.le y))

/-- Unfolding identity for `fredholmMap`. -/
theorem fredholmMap_def (F : ℝ → ℝ → ℝ → ℝ) (lam a b : ℝ) (hab : a < b)
    (u : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    fredholmMap F lam a b hab u x =
      lam * ∫ y in a..b, F x.1 y (u (Set.projIcc a b hab.le y)) :=
  rfl

/-- Evaluation formula for `fredholmMap`. -/
@[simp, grind =]
theorem fredholmMap_apply (F : ℝ → ℝ → ℝ → ℝ) (lam a b : ℝ) (hab : a < b)
    (u : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    fredholmMap F lam a b hab u x =
      lam * ∫ y in a..b, F x.1 y (u (Set.projIcc a b hab.le y)) :=
  rfl

private lemma fredholmIntegrand_continuousOn {G : ℝ → ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hG : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.univ))
    (u : C(Set.Icc a b, ℝ)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 q.2 (u (Set.projIcc a b hab.le q.2)))
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  have hmap : Set.MapsTo (fun q : ℝ × ℝ ↦ (q.1, q.2, u (Set.projIcc a b hab.le q.2)))
      (Set.Icc a b ×ˢ Set.Icc a b) (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.univ) :=
    fun q hq ↦ ⟨hq.1, hq.2, Set.mem_univ _⟩
  have hcont_inner : Continuous fun q : ℝ × ℝ ↦
      (q.1, q.2, u (Set.projIcc a b hab.le q.2)) :=
    continuous_fst.prodMk
      (continuous_snd.prodMk (u.continuous.comp (continuous_projIcc.comp continuous_snd)))
  exact hG.comp hcont_inner.continuousOn hmap

private lemma fredholmIntegrand_intervalIntegrable {G : ℝ → ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hG : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.univ))
    (u : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    IntervalIntegrable (fun y ↦ G x.1 y (u (Set.projIcc a b hab.le y))) volume a b := by
  have hcont : ContinuousOn (fun y ↦ G x.1 y (u (Set.projIcc a b hab.le y))) (Set.Icc a b) :=
    (fredholmIntegrand_continuousOn hab hG u).comp
      (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨x.2, hy⟩
  exact hcont.intervalIntegrable_of_Icc hab.le

private lemma fredholmMap_continuous {G : ℝ → ℝ → ℝ → ℝ} (lam : ℝ) {a b : ℝ} (hab : a < b)
    (hG : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.univ))
    (u : C(Set.Icc a b, ℝ)) :
    Continuous fun x : Set.Icc a b ↦ fredholmMap G lam a b hab u x := by
  have hcont_xy := fredholmIntegrand_continuousOn hab hG u
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_xy
  refine continuous_const.mul (intervalIntegral.continuous_of_dominated_interval
    (bound := fun _ ↦ C) ?_ ?_ intervalIntegrable_const ?_)
  · exact fun x ↦
      Set.uIoc_of_le hab.le ▸ (fredholmIntegrand_intervalIntegrable hab hG u x).aestronglyMeasurable
  · refine fun x ↦ ae_of_all _ fun y hy ↦ ?_
    rw [Set.uIoc_of_le hab.le] at hy
    exact hC (x.1, y) ⟨x.2, Set.Ioc_subset_Icc_self hy⟩
  · refine ae_of_all _ fun y hy ↦ ?_
    rw [Set.uIoc_of_le hab.le] at hy
    exact hcont_xy.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun x ↦ ⟨x.2, Set.Ioc_subset_Icc_self hy⟩

private noncomputable def fredholmContinuousMap (G : ℝ → ℝ → ℝ → ℝ) (lam a b : ℝ) (hab : a < b)
    (hG : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
      (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.univ))
    (u : C(Set.Icc a b, ℝ)) : C(Set.Icc a b, ℝ) :=
  ⟨fun x ↦ fredholmMap G lam a b hab u x, fredholmMap_continuous lam hab hG u⟩

private lemma abs_fredholmMap_sub_le {G₁ G₂ : ℝ → ℝ → ℝ → ℝ} (lam : ℝ) {a b : ℝ} (hab : a < b)
    (hG₁ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ G₁ p.1 p.2.1 p.2.2)
      (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.univ))
    (hG₂ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ G₂ p.1 p.2.1 p.2.2)
      (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.univ))
    (u₁ u₂ : C(Set.Icc a b, ℝ)) (x₁ x₂ : Set.Icc a b) {ε : ℝ}
    (hdiff : ∀ y ∈ Set.Icc a b,
      |G₁ x₁.1 y (u₁ (Set.projIcc a b hab.le y)) -
        G₂ x₂.1 y (u₂ (Set.projIcc a b hab.le y))| ≤ ε) :
    |fredholmMap G₁ lam a b hab u₁ x₁ - fredholmMap G₂ lam a b hab u₂ x₂| ≤
      |lam| * (ε * (b - a)) := by
  have hi₁ := fredholmIntegrand_intervalIntegrable hab hG₁ u₁ x₁
  have hi₂ := fredholmIntegrand_intervalIntegrable hab hG₂ u₂ x₂
  have hint : ‖∫ y in a..b, (G₁ x₁.1 y (u₁ (Set.projIcc a b hab.le y)) -
      G₂ x₂.1 y (u₂ (Set.projIcc a b hab.le y)))‖ ≤ ε * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    rw [Set.uIoc_of_le hab.le] at hy
    simpa only [Real.norm_eq_abs] using hdiff y (Set.Ioc_subset_Icc_self hy)
  calc
    |fredholmMap G₁ lam a b hab u₁ x₁ - fredholmMap G₂ lam a b hab u₂ x₂|
        = |lam * ((∫ y in a..b, G₁ x₁.1 y (u₁ (Set.projIcc a b hab.le y))) -
            (∫ y in a..b, G₂ x₂.1 y (u₂ (Set.projIcc a b hab.le y))))| := by
          simp only [fredholmMap_apply]
          ring_nf
    _ = |lam| * |∫ y in a..b, (G₁ x₁.1 y (u₁ (Set.projIcc a b hab.le y)) -
          G₂ x₂.1 y (u₂ (Set.projIcc a b hab.le y)))| := by
          rw [abs_mul, ← intervalIntegral.integral_sub hi₁ hi₂]
    _ ≤ |lam| * (ε * |b - a|) :=
          mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hint) (abs_nonneg lam)
    _ = |lam| * (ε * (b - a)) := by
          rw [abs_of_pos (sub_pos.2 hab)]

private lemma abs_mul_div_two_mul_le {lam a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    |lam| * (ε / (2 * ((|lam| + 1) * (b - a))) * (b - a)) ≤ ε / 2 := by
  set ε' : ℝ := ε / (2 * ((|lam| + 1) * (b - a)))
  have hba : 0 < b - a := sub_pos.2 hab
  have hden : 0 < 2 * ((|lam| + 1) * (b - a)) := by positivity
  have hε' : 0 ≤ ε' := (div_pos hε hden).le
  have h1 : |lam| * (ε' * (b - a)) ≤ (|lam| + 1) * (b - a) * ε' := by
    have hmul : |lam| * (b - a) ≤ (|lam| + 1) * (b - a) :=
      mul_le_mul_of_nonneg_right (by linarith) hba.le
    calc
      |lam| * (ε' * (b - a)) = |lam| * (b - a) * ε' := by ring
      _ ≤ (|lam| + 1) * (b - a) * ε' := mul_le_mul_of_nonneg_right hmul hε'
  have h2 : (|lam| + 1) * (b - a) * ε' = ε / 2 := by
    dsimp only [ε']
    field_simp
  exact h1.trans_eq h2

/-- Counterexample to the unamended condition `(b - a) * M = max_Q |F|` and `|lam| * M ≤ r`:
for `a = 0`, `b = 2`, `r = 1`, `lam = 1`, and `F x y u = 1`, `F` is continuous on
`Q = [0, 2] × [0, 2] × [-1, 1]`, the supremum of `|F|` on `Q` is `1`, so `M = 1 / 2` satisfies
`(b - a) * M = 1` and `|lam| * M ≤ r`, yet no `u ∈ C([0, 2], ℝ)` with `‖u‖ ≤ 1` solves the
Fredholm integral equation. -/
theorem fredholm_integral_eq_unamended_counterexample :
    ∃ (a b r lam : ℝ) (hab : a < b) (_ : 0 < r) (F : ℝ → ℝ → ℝ → ℝ) (M : ℝ),
      let Q := Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.Icc (-r) r
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) Q ∧
      (b - a) * M = sSup ((fun p : ℝ × ℝ × ℝ ↦ |F p.1 p.2.1 p.2.2|) '' Q) ∧
      |lam| * M ≤ r ∧
      ¬ ∃ u : C(Set.Icc a b, ℝ),
        ‖u‖ ≤ r ∧ ∀ x : Set.Icc a b, u x = fredholmMap F lam a b hab u x := by
  refine ⟨0, 2, 1, 1, by norm_num, by norm_num, fun _ _ _ ↦ 1, 1 / 2, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_const
  · have hQ_ne : (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1).Nonempty :=
      ⟨(0, 0, 0), by norm_num⟩
    have himg : ((fun _ : ℝ × ℝ × ℝ ↦ |(1 : ℝ)|) ''
        (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1)) = {1} := by
      simpa only [abs_one] using hQ_ne.image_const 1
    rw [himg, csSup_singleton]
    norm_num
  · norm_num
  · rintro ⟨u, hu_norm, hu_eq⟩
    let x₀ : Set.Icc (0 : ℝ) 2 := ⟨0, by norm_num, by norm_num⟩
    have hu_le : u x₀ ≤ 1 :=
      (Real.le_norm_self (u x₀)).trans ((ContinuousMap.norm_coe_le_norm u x₀).trans hu_norm)
    have hfred : fredholmMap (fun _ _ _ ↦ 1) 1 0 2 (by norm_num) u x₀ = 2 := by
      simp [fredholmMap]
    linarith [hu_eq x₀]

/-- **Repaired existence theorem for the nonlinear Fredholm integral equation**: if `F` is
continuous on `Q = [a, b] × [a, b] × [-r, r]` (with `a < b` and `r > 0`) and
`|lam| * (b - a) * sup_Q |F| ≤ r`, then the Fredholm integral equation has at least one
continuous solution `u ∈ C([a, b], ℝ)` with `‖u‖ ≤ r`. -/
theorem fredholm_integral_eq_existence {a b r lam : ℝ} (hab : a < b) (hr : 0 < r)
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)
      (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.Icc (-r) r))
    (hbound : |lam| * (b - a) *
      sSup ((fun p : ℝ × ℝ × ℝ ↦ |F p.1 p.2.1 p.2.2|) ''
        (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.Icc (-r) r)) ≤ r) :
    ∃ u : C(Set.Icc a b, ℝ), ‖u‖ ≤ r ∧ ∀ x : Set.Icc a b, u x = fredholmMap F lam a b hab u x := by
  set Q : Set (ℝ × ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.Icc (-r) r
  set M₀ : ℝ := sSup ((fun p : ℝ × ℝ × ℝ ↦ |F p.1 p.2.1 p.2.2|) '' Q)
  have hQ_compact : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hQ_bdd : BddAbove ((fun p : ℝ × ℝ × ℝ ↦ |F p.1 p.2.1 p.2.2|) '' Q) :=
    (hQ_compact.image_of_continuousOn hF.norm).bddAbove
  have hF_le : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ∀ v ∈ Set.Icc (-r) r,
      |F x y v| ≤ M₀ :=
    fun x hx y hy v hv ↦ le_csSup hQ_bdd ⟨(x, y, v), ⟨hx, hy, hv⟩, rfl⟩
  have hr_le : -r ≤ r := by linarith
  let F_ext : ℝ → ℝ → ℝ → ℝ := fun x y v ↦ F x y (Set.projIcc (-r) r hr_le v)
  have hF_ext : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F_ext p.1 p.2.1 p.2.2)
      (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.univ) := by
    have hmap : Set.MapsTo (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1, (Set.projIcc (-r) r hr_le p.2.2 : ℝ)))
        (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.univ) Q :=
      fun p hp ↦ ⟨hp.1, hp.2.1, (Set.projIcc (-r) r hr_le p.2.2).2⟩
    have hcont_inner : Continuous fun p : ℝ × ℝ × ℝ ↦
        (p.1, p.2.1, (Set.projIcc (-r) r hr_le p.2.2 : ℝ)) :=
      continuous_fst.prodMk (continuous_snd.fst.prodMk
        ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd.snd))
    exact hF.comp hcont_inner.continuousOn hmap
  have h0_cont : ContinuousOn (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ))
      (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.univ) :=
    continuousOn_const
  let T : C(Set.Icc a b, ℝ) → C(Set.Icc a b, ℝ) :=
    fredholmContinuousMap F_ext lam a b hab hF_ext
  have hT_pt : ∀ u : C(Set.Icc a b, ℝ), ∀ x : Set.Icc a b, |T u x| ≤ r := by
    intro u x
    have hle := abs_fredholmMap_sub_le (G₂ := fun _ _ _ ↦ (0 : ℝ)) lam hab hF_ext h0_cont
        u 0 x x (ε := M₀) fun y hy ↦ by
      simpa [F_ext] using hF_le x.1 x.2 y hy _ (Set.projIcc (-r) r hr_le _).2
    have hzero : fredholmMap (fun _ _ _ ↦ (0 : ℝ)) lam a b hab 0 x = 0 := by
      simp [fredholmMap]
    rw [hzero, sub_zero] at hle
    calc
      |T u x| ≤ |lam| * (M₀ * (b - a)) := hle
      _ = |lam| * (b - a) * M₀ := by ring
      _ ≤ r := hbound
  have hT_norm : ∀ u : C(Set.Icc a b, ℝ), ‖T u‖ ≤ r :=
    fun u ↦ (ContinuousMap.norm_le _ hr.le).2 fun x ↦ by
      simpa only [Real.norm_eq_abs] using hT_pt u x
  have hT_unif : UniformContinuous T := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    have hden_pos : 0 < 2 * ((|lam| + 1) * (b - a)) := by
      have hba : 0 < b - a := sub_pos.2 hab
      positivity
    set ε' : ℝ := ε / (2 * ((|lam| + 1) * (b - a)))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1
      (hQ_compact.uniformContinuousOn_of_continuous hF) ε' (div_pos hε hden_pos)
    refine ⟨δ, hδ_pos, fun {u v} huv ↦ ?_⟩
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro x
    have hle := abs_fredholmMap_sub_le lam hab hF_ext hF_ext u v x x (ε := ε') fun y hy ↦ by
      have hp1 : (x.1, y, (Set.projIcc (-r) r hr_le (u (Set.projIcc a b hab.le y)) : ℝ)) ∈ Q :=
        ⟨x.2, hy, (Set.projIcc (-r) r hr_le _).2⟩
      have hp2 : (x.1, y, (Set.projIcc (-r) r hr_le (v (Set.projIcc a b hab.le y)) : ℝ)) ∈ Q :=
        ⟨x.2, hy, (Set.projIcc (-r) r hr_le _).2⟩
      have hdist_uv : |(Set.projIcc (-r) r hr_le (u (Set.projIcc a b hab.le y)) : ℝ) -
          Set.projIcc (-r) r hr_le (v (Set.projIcc a b hab.le y))| < δ :=
        (Set.abs_projIcc_sub_projIcc hr_le).trans_lt
          ((ContinuousMap.norm_coe_le_norm (u - v) _).trans_lt
            (by simpa only [dist_eq_norm] using huv))
      have hdist : dist
          (x.1, y, (Set.projIcc (-r) r hr_le (u (Set.projIcc a b hab.le y)) : ℝ))
          (x.1, y, (Set.projIcc (-r) r hr_le (v (Set.projIcc a b hab.le y)) : ℝ)) < δ := by
        rw [Prod.dist_eq, dist_self, Prod.dist_eq, dist_self, Real.dist_eq]
        exact max_lt hδ_pos (max_lt hδ_pos hdist_uv)
      exact (hδ _ hp1 _ hp2 hdist).le
    calc
      ‖(T u - T v) x‖ = |T u x - T v x| := Real.norm_eq_abs _
      _ ≤ |lam| * (ε' * (b - a)) := hle
      _ ≤ ε / 2 := abs_mul_div_two_mul_le hab hε
      _ < ε := half_lt_self hε
  have hT_equi : Equicontinuous fun u : C(Set.Icc a b, ℝ) ↦ ⇑(T u) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hden_pos : 0 < 2 * ((|lam| + 1) * (b - a)) := by
      have hba : 0 < b - a := sub_pos.2 hab
      positivity
    set ε' : ℝ := ε / (2 * ((|lam| + 1) * (b - a)))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1
      (hQ_compact.uniformContinuousOn_of_continuous hF) ε' (div_pos hε hden_pos)
    refine ⟨δ, hδ_pos, fun x hx u ↦ ?_⟩
    have hle := abs_fredholmMap_sub_le lam hab hF_ext hF_ext u u x₀ x (ε := ε') fun y hy ↦ by
      have hp1 : (x₀.1, y, (Set.projIcc (-r) r hr_le (u (Set.projIcc a b hab.le y)) : ℝ)) ∈ Q :=
        ⟨x₀.2, hy, (Set.projIcc (-r) r hr_le _).2⟩
      have hp2 : (x.1, y, (Set.projIcc (-r) r hr_le (u (Set.projIcc a b hab.le y)) : ℝ)) ∈ Q :=
        ⟨x.2, hy, (Set.projIcc (-r) r hr_le _).2⟩
      have hdist : dist
          (x₀.1, y, (Set.projIcc (-r) r hr_le (u (Set.projIcc a b hab.le y)) : ℝ))
          (x.1, y, (Set.projIcc (-r) r hr_le (u (Set.projIcc a b hab.le y)) : ℝ)) < δ := by
        rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
        exact max_lt (by simpa only [Subtype.dist_eq, dist_comm] using hx)
          (max_lt hδ_pos hδ_pos)
      exact (hδ _ hp1 _ hp2 hdist).le
    calc
      dist (T u x₀) (T u x) = |T u x₀ - T u x| := Real.dist_eq _ _
      _ ≤ |lam| * (ε' * (b - a)) := hle
      _ ≤ ε / 2 := abs_mul_div_two_mul_le hab hε
      _ < ε := half_lt_self hε
  have hrange_compact : IsCompact (closure (range T)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hT_equi fun x ↦
      ⟨Set.Icc (-r) r, isCompact_Icc, fun u ↦ abs_le.1 (hT_pt u x)⟩
  set M : Set C(Set.Icc a b, ℝ) := closedBall 0 r
  have hT_comp : IsCompactOperatorOn M T :=
    ⟨hT_unif.continuous.continuousOn, fun S _ _ ↦
      hrange_compact.of_isClosed_subset isClosed_closure
        (closure_mono (image_subset_range T S))⟩
  have hT_maps : Set.MapsTo T M M :=
    fun u _ ↦ mem_closedBall_zero_iff.2 (hT_norm u)
  obtain ⟨u, huM, hu_fix⟩ := schauder_fixed_point isBounded_closedBall isClosed_closedBall
    (convex_closedBall 0 r) (nonempty_closedBall.2 hr.le) hT_comp hT_maps
  have hu_norm : ‖u‖ ≤ r := mem_closedBall_zero_iff.1 huM
  refine ⟨u, hu_norm, fun x ↦ ?_⟩
  have hux : u x = T u x := congrArg (fun f : C(Set.Icc a b, ℝ) ↦ f x) hu_fix.symm
  rw [hux]
  simp only [T, fredholmContinuousMap, ContinuousMap.coe_mk, fredholmMap_apply, F_ext]
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have huy : u (Set.projIcc a b hab.le y) ∈ Set.Icc (-r) r :=
    abs_le.1 ((Real.norm_eq_abs _).symm.trans_le
      ((ContinuousMap.norm_coe_le_norm u _).trans hu_norm))
  rw [Set.projIcc_of_mem hr_le huy]

/-- **Global existence and uniqueness theorem for the nonlinear Fredholm integral equation**:
if `F` and `F_u = ∂F/∂u` are continuous on `[a, b] × [a, b] × ℝ` (with `a < b`), `|F_u| ≤ L`
everywhere on `[a, b] × [a, b] × ℝ`, and `(b - a) * |lam| * L < 1`, then the Fredholm integral
equation has a unique solution `u ∈ C([a, b], ℝ)`. -/
theorem fredholm_integral_eq_unique {a b lam L : ℝ} (hab : a < b) {F F_u : ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)
      (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.univ))
    (hFu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F_u p.1 p.2.1 p.2.2)
      (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.univ))
    (hderiv : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ∀ u : ℝ,
      HasDerivAt (fun v ↦ F x y v) (F_u x y u) u)
    (hFu_bound : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ∀ u : ℝ, |F_u x y u| ≤ L)
    (hcontr : (b - a) * |lam| * L < 1) :
    ∃! u : C(Set.Icc a b, ℝ), ∀ x : Set.Icc a b, u x = fredholmMap F lam a b hab u x := by
  have hLip_F : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ∀ v₁ v₂ : ℝ,
      |F x y v₁ - F x y v₂| ≤ L * |v₁ - v₂| := by
    intro x hx y hy v₁ v₂
    let g : ℝ → ℝ := fun t ↦ F x y (v₂ + t * (v₁ - v₂))
    let g' : ℝ → ℝ := fun t ↦ F_u x y (v₂ + t * (v₁ - v₂)) * (v₁ - v₂)
    have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ v₂ + s * (v₁ - v₂)) (v₁ - v₂) t := by
        simpa using ((hasDerivAt_id t).mul_const (v₁ - v₂)).const_add v₂
      exact (hderiv x hx y hy (v₂ + t * (v₁ - v₂))).comp t hlin
    have hg'_cont : Continuous g' := by
      have h1 : Continuous fun t : ℝ ↦ F_u x y (v₂ + t * (v₁ - v₂)) := by
        refine hFu.comp_continuous (continuous_const.prodMk
          (continuous_const.prodMk (continuous_const.add (continuous_id.mul_const _))))
          fun t ↦ ⟨hx, hy, Set.mem_univ _⟩
      exact h1.mul continuous_const
    have hftc : ∫ t in (0 : ℝ)..1, g' t = g 1 - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hg'_cont.intervalIntegrable 0 1)
    have hfg : g 1 - g 0 = F x y v₁ - F x y v₂ := by
      simp [g]
    rw [← hfg, ← hftc]
    have hint : ‖∫ t in (0 : ℝ)..1, g' t‖ ≤ (L * |v₁ - v₂|) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
      simp only [g', Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hFu_bound x hx y hy (v₂ + t * (v₁ - v₂))) (abs_nonneg _)
    calc
      |∫ t in (0 : ℝ)..1, g' t|
          ≤ (L * |v₁ - v₂|) * |(1 : ℝ) - 0| := by simpa only [Real.norm_eq_abs] using hint
      _ = L * |v₁ - v₂| := by norm_num
  have hL_nonneg : 0 ≤ L :=
    (abs_nonneg (F_u a a 0)).trans
      (hFu_bound a (left_mem_Icc.2 hab.le) a (left_mem_Icc.2 hab.le) 0)
  set k : ℝ := (b - a) * |lam| * L
  have hk0 : 0 ≤ k := mul_nonneg (mul_nonneg (sub_pos.2 hab).le (abs_nonneg lam)) hL_nonneg
  let T : C(Set.Icc a b, ℝ) → C(Set.Icc a b, ℝ) := fredholmContinuousMap F lam a b hab hF
  have hT_contr : ∀ u ∈ (Set.univ : Set C(Set.Icc a b, ℝ)),
      ∀ v ∈ (Set.univ : Set C(Set.Icc a b, ℝ)), ‖T u - T v‖ ≤ k * ‖u - v‖ := by
    intro u _ v _
    refine (ContinuousMap.norm_le _ (mul_nonneg hk0 (norm_nonneg _))).2 fun x ↦ ?_
    have hle := abs_fredholmMap_sub_le lam hab hF hF u v x x (ε := L * ‖u - v‖) fun y hy ↦
      (hLip_F x.1 x.2 y hy _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (u - v) _) hL_nonneg)
    calc
      ‖(T u - T v) x‖ = |T u x - T v x| := Real.norm_eq_abs _
      _ ≤ |lam| * (L * ‖u - v‖ * (b - a)) := hle
      _ = k * ‖u - v‖ := by
          dsimp only [k]
          ring
  obtain ⟨u, ⟨-, hu_fix⟩, hu_uniq⟩ :=
    banach_fixed_point isClosed_univ Set.univ_nonempty (Set.mapsTo_univ T Set.univ)
      hk0 hcontr hT_contr
  refine ⟨u, fun x ↦ congrArg (fun f : C(Set.Icc a b, ℝ) ↦ f x) hu_fix.symm, fun v hv ↦ ?_⟩
  exact hu_uniq v ⟨Set.mem_univ v, ContinuousMap.ext fun x ↦ (hv x).symm⟩

/-- Witness showing that the global contraction hypotheses on `[a, b] × [a, b] × ℝ` do not place
the unique Fredholm solution inside the ball `{u | ‖u‖ ≤ r}` for an arbitrary radius `r > 0`:
taking `a = 0`, `b = 1`, `lam = 1`, `L = 0`, and constant `F x y u = r + 1`, all hypotheses hold,
yet the unique continuous solution is constant `r + 1`, which has norm `r + 1 > r`. -/
theorem fredholm_integral_eq_unique_not_in_ball {r : ℝ} (_ : 0 < r) :
    let F : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ r + 1
    let F_u : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F_u p.1 p.2.1 p.2.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.univ) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ u : ℝ,
      HasDerivAt (fun v ↦ F x y v) (F_u x y u) u) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ u : ℝ, |F_u x y u| ≤ (0 : ℝ)) ∧
    ((1 : ℝ) - 0) * |(1 : ℝ)| * 0 < 1 ∧
    ¬ ∃ u : C(Set.Icc (0 : ℝ) 1, ℝ),
      ‖u‖ ≤ r ∧ ∀ x : Set.Icc (0 : ℝ) 1, u x = fredholmMap F 1 0 1 zero_lt_one u x := by
  refine ⟨continuousOn_const, continuousOn_const, fun _ _ _ _ u ↦ hasDerivAt_const u (r + 1),
    fun _ _ _ _ _ ↦ by norm_num, by norm_num, ?_⟩
  rintro ⟨u, hu_norm, hu_eq⟩
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  have hle : u x₀ ≤ r := (Real.le_norm_self (u x₀)).trans
    ((ContinuousMap.norm_coe_le_norm u x₀).trans hu_norm)
  have hfred : fredholmMap (fun _ _ _ ↦ r + 1) 1 0 1 zero_lt_one u x₀ = r + 1 := by
    simp [fredholmMap]
  linarith [hu_eq x₀]

end Papers.arxiv_1211_1249
