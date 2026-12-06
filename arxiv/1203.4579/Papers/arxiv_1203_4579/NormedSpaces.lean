module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leoni Dalla and George K. Papageorgiou,
   "Metrics and norms used for obtaining sparse solutions to underdetermined Systems of Linear
   Equations", arXiv:1203.4579v2, https://arxiv.org/abs/1203.4579 (2012). Original paper
   copyright (c) 2012 the authors, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1203_4579.SparsityMetrics

/-!
# Normed Spaces, Convexity, and Minkowski Functionals (`arXiv:1203.4579v2`, §4)

Formalizes Section 4 of Leoni Dalla and George K. Papageorgiou, *Metrics and norms used for
obtaining sparse solutions to underdetermined Systems of Linear Equations* (`arXiv:1203.4579v2`),
using canonical `Mathlib` linear, convex, normed, gauge, and `PiLp` carriers:

1. **Vector spaces, convexity, and concave functions (Definitions 7–10)**:
   bidirectional equivalence between the 8 vector-space axioms
   (`Papers.arxiv_1203_4579.IsVectorSpaceAxioms`) and `AddCommGroup`/`Module`, `[0, 1]`-segment
   characterizations of `Convex ℝ`, `ConvexOn ℝ`, and `ConcaveOn ℝ`, and the `[0, 1] ⊆ ℝ`
   counterexample to the literal quantifier `x, y ∈ X` printed in Definition 8.
2. **Absolute value, norms, and metric-norm correspondence (Section 4, Definition 11)**:
   `Papers.arxiv_1203_4579.IsNormFun`, construction of `NormedAddCommGroup` and `NormedSpace ℝ`
   via `AddGroupNorm.toNormedAddCommGroup`, convexity of every norm on `Set.univ`, and the exact
   converse characterizing metrics derived from norms via translation invariance and homogeneity.
3. **$p$-norms and the optimization functional $f_p$ (Section 4, Equation (13), Figure 9)**:
   $p$-norms on product normed spaces `PiLp p X` and `ℝ^n` ($1 \le p \le \infty$),
   `Papers.arxiv_1203_4579.lpQuasiNorm` scalar homogeneity for all $p > 0$, convexity iff
   $p \ge 1$ for $n \ge 2$, concavity on every fixed-sign orthant for $0 < p \le 1$, the $n = 1$
   convexity/triangle/ball-convexity counterexample, and the repaired failure theorems for $n \ge 2$
   and $0 < p < 1$.
4. **Non-homogeneity of $d_{(\sigma_s; p)}$ and power sums (Section 4, Figure 10)**:
   translation invariance and non-homogeneity of $\sigma_s$ and `d_{(σ_s; p)}(x, 0)` for
   $0 < s < 1$, and convexity vs non-convexity of $\sum_i |x_i|^s$ for $s \ge 1$ vs $0 < s < 1$.
5. **Closed-ball convexity and Minkowski gauge equivalence (Section 4, Remark)**: convexity of
   normed closed balls, two-sided norm equivalence `(‖x‖ / R) ≤ gauge K x ≤ (‖x‖ / r)`,
   `Papers.arxiv_1203_4579.GaugeSpace` with `unitBall = K` and `ContinuousLinearEquiv`, and
   concrete intended-domain instantiation on a non-Euclidean open ellipse in
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_1203_4579.IsVectorSpaceAxioms`, `Papers.arxiv_1203_4579.isVectorSpaceAxioms_def`,
  `Papers.arxiv_1203_4579.isVectorSpaceAxioms_iff`,
  `Papers.arxiv_1203_4579.isVectorSpaceAxioms_of_module`,
  `Papers.arxiv_1203_4579.zeroOfVectorSpaceAxioms`,
  `Papers.arxiv_1203_4579.zeroOfVectorSpaceAxioms_spec`,
  `Papers.arxiv_1203_4579.negOfVectorSpaceAxioms`,
  `Papers.arxiv_1203_4579.negOfVectorSpaceAxioms_spec`,
  `Papers.arxiv_1203_4579.addCommGroupOfVectorSpaceAxioms`,
  `Papers.arxiv_1203_4579.moduleOfVectorSpaceAxioms`
- `Papers.arxiv_1203_4579.convex_iff_forall_mem_Icc`,
  `Papers.arxiv_1203_4579.not_literal_def8_Icc_zero_one`,
  `Papers.arxiv_1203_4579.literal_def8_eq_univ`,
  `Papers.arxiv_1203_4579.convexOn_iff_forall_mem_Icc`,
  `Papers.arxiv_1203_4579.concaveOn_iff_forall_mem_Icc`,
  `Papers.arxiv_1203_4579.convexOn_abs_univ`
- `Papers.arxiv_1203_4579.IsNormFun`, `Papers.arxiv_1203_4579.isNormFun_def`,
  `Papers.arxiv_1203_4579.isNormFun_iff`, `Papers.arxiv_1203_4579.isNormFun_norm`,
  `Papers.arxiv_1203_4579.normedAddCommGroupOfIsNormFun`,
  `Papers.arxiv_1203_4579.normedSpaceOfIsNormFun`,
  `Papers.arxiv_1203_4579.IsNormFun.convexOn_univ`,
  `Papers.arxiv_1203_4579.isMetricFun_sub_of_isNormFun`,
  `Papers.arxiv_1203_4579.isNormFun_of_isMetricFun_trans_homog`
- `Papers.arxiv_1203_4579.piLp_norm_eq_rpow`, `Papers.arxiv_1203_4579.piLp_norm_eq_sup'`,
  `Papers.arxiv_1203_4579.isNormFun_piLp`, `Papers.arxiv_1203_4579.piLp_real_norm_eq_rpow`,
  `Papers.arxiv_1203_4579.piLp_real_norm_eq_sup'`, `Papers.arxiv_1203_4579.isNormFun_piLp_real`
- `Papers.arxiv_1203_4579.lpQuasiNorm`, `Papers.arxiv_1203_4579.lpQuasiNorm_def`,
  `Papers.arxiv_1203_4579.lpQuasiNorm_eq_norm_piLp`, `Papers.arxiv_1203_4579.lpQuasiNorm_smul`,
  `Papers.arxiv_1203_4579.convexOn_lpQuasiNorm_univ`,
  `Papers.arxiv_1203_4579.convexOn_lpQuasiNorm_univ_iff`,
  `Papers.arxiv_1203_4579.concaveOn_lpQuasiNorm_nonneg`,
  `Papers.arxiv_1203_4579.concaveOn_lpQuasiNorm_orthant`,
  `Papers.arxiv_1203_4579.lpQuasiNorm_fin_one_eq_abs`,
  `Papers.arxiv_1203_4579.convexOn_lpQuasiNorm_fin_one`,
  `Papers.arxiv_1203_4579.lpQuasiNorm_fin_one_add_le`,
  `Papers.arxiv_1203_4579.convex_closedBall_lpQuasiNorm_fin_one`,
  `Papers.arxiv_1203_4579.not_triangle_lpQuasiNorm_of_lt_one`,
  `Papers.arxiv_1203_4579.not_convexOn_lpQuasiNorm_of_lt_one`,
  `Papers.arxiv_1203_4579.not_convex_closedBall_lpQuasiNorm_of_lt_one`
- `Papers.arxiv_1203_4579.rpow_abs_sub_add_right`,
  `Papers.arxiv_1203_4579.not_isNormFun_rpow_abs`,
  `Papers.arxiv_1203_4579.sparsityMetricDist_not_homog`,
  `Papers.arxiv_1203_4579.not_isNormFun_sparsityMetricDist_zero`,
  `Papers.arxiv_1203_4579.not_isNormFun_piLp_snowflaking_dist_zero`,
  `Papers.arxiv_1203_4579.convexOn_sparsityMetricDist_zero_univ`,
  `Papers.arxiv_1203_4579.not_convexOn_sparsityMetricDist_zero_of_lt_one`,
  `Papers.arxiv_1203_4579.convex_closedBall_normed`
- `Papers.arxiv_1203_4579.balanced_of_convex_symm`,
  `Papers.arxiv_1203_4579.gauge_two_sided_bounds`, `Papers.arxiv_1203_4579.isNormFun_gauge`,
  `Papers.arxiv_1203_4579.GaugeSpace`,
  `Papers.arxiv_1203_4579.GaugeSpace.gaugeContinuousLinearEquiv`,
  `Papers.arxiv_1203_4579.GaugeSpace.ball_one_eq_image`,
  `Papers.arxiv_1203_4579.openEllipsoidTwo`,
  `Papers.arxiv_1203_4579.gauge_openEllipsoidTwo_ne_norm`

## Source correspondence

- Section 4, Definition 7 (`lines 315–329`, vector space): `IsVectorSpaceAxioms`,
  `isVectorSpaceAxioms_of_module`, `addCommGroupOfVectorSpaceAxioms`,
  `moduleOfVectorSpaceAxioms`.
- Section 4, Definition 8 (`lines 331–334`, convex set): `convex_iff_forall_mem_Icc`,
  `not_literal_def8_Icc_zero_one`, `literal_def8_eq_univ`.
- Section 4, Definition 9 (`lines 335–339`, convex function): `convexOn_iff_forall_mem_Icc`.
- Section 4, Definition 10 (`lines 340–344`, concave function): `concaveOn_iff_forall_mem_Icc`.
- Section 4, Definition 11 (`lines 354–363`, norm; `lines 346–352`, `364`): `convexOn_abs_univ`,
  `IsNormFun`, `isNormFun_norm`, `normedAddCommGroupOfIsNormFun`, `normedSpaceOfIsNormFun`,
  `IsNormFun.convexOn_univ`, `isMetricFun_sub_of_isNormFun`,
  `isNormFun_of_isMetricFun_trans_homog`.
- Section 4 (`lines 366–385`, Equation (13), Figures 9–10): `piLp_norm_eq_rpow`,
  `piLp_norm_eq_sup'`, `isNormFun_piLp`, `piLp_real_norm_eq_rpow`, `piLp_real_norm_eq_sup'`,
  `isNormFun_piLp_real`, `lpQuasiNorm_*`, `convexOn_lpQuasiNorm_*`, `concaveOn_lpQuasiNorm_*`,
  `not_*_lpQuasiNorm_of_lt_one`, `rpow_abs_sub_add_right`, `not_isNormFun_rpow_abs`,
  `sparsityMetricDist_not_homog`, `not_isNormFun_sparsityMetricDist_zero`,
  `not_isNormFun_piLp_snowflaking_dist_zero`, `convexOn_sparsityMetricDist_zero_univ`,
  `not_convexOn_sparsityMetricDist_zero_of_lt_one`.
- Section 4, Remark (`lines 385–387`): `convex_closedBall_normed`, `gauge_two_sided_bounds`,
  `isNormFun_gauge`, `GaugeSpace`, `GaugeSpace.gaugeContinuousLinearEquiv`,
  `GaugeSpace.ball_one_eq_image`, `openEllipsoidTwo`, `gauge_openEllipsoidTwo_ne_norm`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for two Section 4 boundary clarifications:
1. Definition 8 prints `x, y ∈ X` instead of `x, y ∈ A`; `not_literal_def8_Icc_zero_one` and
   `literal_def8_eq_univ` witness this on `[0, 1] ⊆ ℝ`.
2. In the discussion of Equation (13), the failure of the triangle inequality, convexity, and
   closed-ball convexity of `f_p` for `0 < p < 1` on `ℝ^n` requires `2 ≤ n`; at `n = 1` all three
   hold (`lpQuasiNorm_fin_one_add_le`, `convexOn_lpQuasiNorm_fin_one`,
   `convex_closedBall_lpQuasiNorm_fin_one`).
-/

public section

open Filter Set Bornology Metric
open scoped ENNReal NNReal Topology Pointwise

namespace Papers.arxiv_1203_4579

/-! ### Vector spaces, convex sets, and convex/concave functions (Definitions 7–10) -/

section VectorSpaceAndConvexity

/-- Definition 7 (`lines 315–329`): the eight vector-space axioms over a field `F`. -/
@[expose]
def IsVectorSpaceAxioms {F X : Type*} [Field F] (add : X → X → X) (smul : F → X → X) : Prop :=
  (∀ x y : X, add x y = add y x) ∧
  (∀ x y z : X, add (add x y) z = add x (add y z)) ∧
  (∃ zero : X, ∀ x : X, add x zero = x ∧ add zero x = x) ∧
  (∃ zero : X, (∀ x : X, add x zero = x ∧ add zero x = x) ∧
    ∀ x : X, ∃ neg : X, add x neg = zero ∧ add neg x = zero) ∧
  (∀ (c : F) (x y : X), smul c (add x y) = add (smul c x) (smul c y)) ∧
  (∀ (c d : F) (x : X), smul (c + d) x = add (smul c x) (smul d x)) ∧
  (∀ (c d : F) (x : X), smul c (smul d x) = smul (c * d) x) ∧
  (∀ x : X, smul 1 x = x)

/-- Definitional expansion of `IsVectorSpaceAxioms`. -/
theorem isVectorSpaceAxioms_def {F X : Type*} [Field F] (add : X → X → X) (smul : F → X → X) :
    IsVectorSpaceAxioms add smul =
      ((∀ x y : X, add x y = add y x) ∧
      (∀ x y z : X, add (add x y) z = add x (add y z)) ∧
      (∃ zero : X, ∀ x : X, add x zero = x ∧ add zero x = x) ∧
      (∃ zero : X, (∀ x : X, add x zero = x ∧ add zero x = x) ∧
        ∀ x : X, ∃ neg : X, add x neg = zero ∧ add neg x = zero) ∧
      (∀ (c : F) (x y : X), smul c (add x y) = add (smul c x) (smul c y)) ∧
      (∀ (c d : F) (x : X), smul (c + d) x = add (smul c x) (smul d x)) ∧
      (∀ (c d : F) (x : X), smul c (smul d x) = smul (c * d) x) ∧
      (∀ x : X, smul 1 x = x)) := rfl

/-- Equivalence form of `IsVectorSpaceAxioms`. -/
@[grind =]
theorem isVectorSpaceAxioms_iff {F X : Type*} [Field F] (add : X → X → X) (smul : F → X → X) :
    IsVectorSpaceAxioms add smul ↔
      (∀ x y : X, add x y = add y x) ∧
      (∀ x y z : X, add (add x y) z = add x (add y z)) ∧
      (∃ zero : X, ∀ x : X, add x zero = x ∧ add zero x = x) ∧
      (∃ zero : X, (∀ x : X, add x zero = x ∧ add zero x = x) ∧
        ∀ x : X, ∃ neg : X, add x neg = zero ∧ add neg x = zero) ∧
      (∀ (c : F) (x y : X), smul c (add x y) = add (smul c x) (smul c y)) ∧
      (∀ (c d : F) (x : X), smul (c + d) x = add (smul c x) (smul d x)) ∧
      (∀ (c d : F) (x : X), smul c (smul d x) = smul (c * d) x) ∧
      (∀ x : X, smul 1 x = x) := Iff.rfl

/-- Any Mathlib `[AddCommGroup X] [Module F X]` (e.g. `F = ℝ` or `F = ℂ`) satisfies
`IsVectorSpaceAxioms`. -/
theorem isVectorSpaceAxioms_of_module (F X : Type*) [Field F] [AddCommGroup X] [Module F X] :
    IsVectorSpaceAxioms (· + · : X → X → X) (· • · : F → X → X) :=
  ⟨add_comm, add_assoc, ⟨0, fun x ↦ ⟨add_zero x, zero_add x⟩⟩,
    ⟨0, ⟨fun x ↦ ⟨add_zero x, zero_add x⟩, fun x ↦ ⟨-x, ⟨add_neg_cancel x, neg_add_cancel x⟩⟩⟩⟩,
    smul_add, add_smul, fun c d x ↦ (mul_smul c d x).symm, one_smul F⟩

/-- Canonical additive identity chosen from `IsVectorSpaceAxioms`. -/
noncomputable def zeroOfVectorSpaceAxioms {F X : Type*} [Field F] {add : X → X → X}
    {smul : F → X → X} (h : IsVectorSpaceAxioms add smul) : X :=
  Classical.choose h.2.2.2.1

/-- Specification of `zeroOfVectorSpaceAxioms`. -/
theorem zeroOfVectorSpaceAxioms_spec {F X : Type*} [Field F] {add : X → X → X}
    {smul : F → X → X} (h : IsVectorSpaceAxioms add smul) :
    (∀ x : X, add x (zeroOfVectorSpaceAxioms h) = x ∧
      add (zeroOfVectorSpaceAxioms h) x = x) ∧
    ∀ x : X, ∃ neg : X,
      add x neg = zeroOfVectorSpaceAxioms h ∧ add neg x = zeroOfVectorSpaceAxioms h :=
  Classical.choose_spec h.2.2.2.1

/-- Canonical additive inverse chosen from `IsVectorSpaceAxioms`. -/
noncomputable def negOfVectorSpaceAxioms {F X : Type*} [Field F] {add : X → X → X}
    {smul : F → X → X} (h : IsVectorSpaceAxioms add smul) (x : X) : X :=
  Classical.choose ((zeroOfVectorSpaceAxioms_spec h).2 x)

/-- Specification of `negOfVectorSpaceAxioms`. -/
theorem negOfVectorSpaceAxioms_spec {F X : Type*} [Field F] {add : X → X → X}
    {smul : F → X → X} (h : IsVectorSpaceAxioms add smul) (x : X) :
    add x (negOfVectorSpaceAxioms h x) = zeroOfVectorSpaceAxioms h ∧
      add (negOfVectorSpaceAxioms h x) x = zeroOfVectorSpaceAxioms h :=
  Classical.choose_spec ((zeroOfVectorSpaceAxioms_spec h).2 x)

/-- Canonical `AddCommGroup` constructed from `IsVectorSpaceAxioms`. -/
@[instance_reducible]
noncomputable def addCommGroupOfVectorSpaceAxioms {F X : Type*} [Field F] {add : X → X → X}
    {smul : F → X → X} (h : IsVectorSpaceAxioms add smul) : AddCommGroup X :=
  let instZero : Zero X := ⟨zeroOfVectorSpaceAxioms h⟩
  let instAdd : Add X := ⟨add⟩
  let instNeg : Neg X := ⟨negOfVectorSpaceAxioms h⟩
  { add := add
    add_assoc := h.2.1
    zero := zeroOfVectorSpaceAxioms h
    zero_add := fun x ↦ ((zeroOfVectorSpaceAxioms_spec h).1 x).2
    add_zero := fun x ↦ ((zeroOfVectorSpaceAxioms_spec h).1 x).1
    nsmul := @nsmulRec X instZero instAdd
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    neg := negOfVectorSpaceAxioms h
    zsmul := @zsmulRec X instZero instAdd instNeg (@nsmulRec X instZero instAdd)
    zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl
    neg_add_cancel := fun x ↦ (negOfVectorSpaceAxioms_spec h x).2
    add_comm := h.1 }

/-- Canonical `Module F X` constructed from `IsVectorSpaceAxioms` over
`addCommGroupOfVectorSpaceAxioms h`. -/
@[instance_reducible]
noncomputable def moduleOfVectorSpaceAxioms {F X : Type*} [Field F] {add : X → X → X}
    {smul : F → X → X} (h : IsVectorSpaceAxioms add smul) :
    @Module F X _ (addCommGroupOfVectorSpaceAxioms h).toAddCommMonoid :=
  let zero : X := zeroOfVectorSpaceAxioms h
  have hzero : ∀ x : X, add x zero = x ∧ add zero x = x := (zeroOfVectorSpaceAxioms_spec h).1
  have hzero_smul : ∀ x : X, smul 0 x = zero := fun x ↦ by
    let w := negOfVectorSpaceAxioms h (smul 0 x)
    have hw : add (smul 0 x) w = zero := (negOfVectorSpaceAxioms_spec h (smul 0 x)).1
    have hid : add (smul 0 x) (smul 0 x) = smul 0 x := by
      rw [← h.2.2.2.2.2.1 0 0 x, zero_add]
    calc smul 0 x = add (smul 0 x) zero := (hzero _).1.symm
      _ = add (smul 0 x) (add (smul 0 x) w) := by rw [hw]
      _ = add (add (smul 0 x) (smul 0 x)) w := (h.2.1 _ _ _).symm
      _ = add (smul 0 x) w := by rw [hid]
      _ = zero := hw
  have hsmul_zero : ∀ c : F, smul c zero = zero := fun c ↦ by
    let w := negOfVectorSpaceAxioms h (smul c zero)
    have hw : add (smul c zero) w = zero := (negOfVectorSpaceAxioms_spec h (smul c zero)).1
    have hid : add (smul c zero) (smul c zero) = smul c zero := by
      rw [← h.2.2.2.2.1 c zero zero, (hzero zero).1]
    calc smul c zero = add (smul c zero) zero := (hzero _).1.symm
      _ = add (smul c zero) (add (smul c zero) w) := by rw [hw]
      _ = add (add (smul c zero) (smul c zero)) w := (h.2.1 _ _ _).symm
      _ = add (smul c zero) w := by rw [hid]
      _ = zero := hw
  let _ : AddCommGroup X := addCommGroupOfVectorSpaceAxioms h
  let _ : SMul F X := ⟨smul⟩
  { smul := smul
    one_smul := h.2.2.2.2.2.2.2
    mul_smul := fun c d x ↦ (h.2.2.2.2.2.2.1 c d x).symm
    smul_zero := hsmul_zero
    smul_add := h.2.2.2.2.1
    add_smul := h.2.2.2.2.2.1
    zero_smul := hzero_smul }

/-- Definition 8 (`lines 331–334`, repaired): `A ⊆ X` is `Convex ℝ A` iff
`t • x + (1 - t) • y ∈ A` for all `x, y ∈ A` and `t ∈ [0, 1]`. -/
theorem convex_iff_forall_mem_Icc {X : Type*} [AddCommGroup X] [Module ℝ X] (A : Set X) :
    Convex ℝ A ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x + (1 - t) • y ∈ A := by
  rw [convex_iff_forall_pos]
  constructor
  · intro h x hx y hy t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hy
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simpa using hx
      · exact h hx hy ht0 (sub_pos.mpr ht1) (by ring)
  · intro h x hx y hy a b ha hb hab
    have ha1 : a ≤ 1 := by linarith
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    exact h x hx y hy a ⟨ha.le, ha1⟩

/-- Counterexample to the literal quantifier `x, y ∈ X` in Definition 8 (Section 4): `[0, 1] ⊆ ℝ`
is convex yet fails `∀ x y : ℝ, ∀ t ∈ [0, 1], t * x + (1 - t) * y ∈ [0, 1]`
(`x = 2, y = 0, t = 1`). -/
theorem not_literal_def8_Icc_zero_one :
    Convex ℝ (Set.Icc (0 : ℝ) 1) ∧
      ¬ (∀ x y : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, t * x + (1 - t) * y ∈ Set.Icc (0 : ℝ) 1) := by
  refine ⟨convex_Icc 0 1, fun h ↦ ?_⟩
  have hmem := h 2 0 1 ⟨zero_le_one, le_rfl⟩
  norm_num at hmem

/-- Any subset `A ⊆ X` satisfying the literal quantifier `∀ x y ∈ X, ∀ t ∈ [0, 1], ... ∈ A` of
Definition 8 must equal `Set.univ`. -/
theorem literal_def8_eq_univ {X : Type*} [AddCommGroup X] [Module ℝ X] {A : Set X}
    (h : ∀ x y : X, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x + (1 - t) • y ∈ A) :
    A = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  simpa using h x 0 1 ⟨zero_le_one, le_rfl⟩

/-- Definition 9 (`lines 335–339`): `ConvexOn ℝ A f` in `[0, 1]`-combination form. -/
theorem convexOn_iff_forall_mem_Icc {X : Type*} [AddCommGroup X] [Module ℝ X] (A : Set X)
    (f : X → ℝ) :
    ConvexOn ℝ A f ↔
      Convex ℝ A ∧
        ∀ x ∈ A, ∀ y ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y := by
  rw [convexOn_iff_forall_pos]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy t ht ↦ ?_, fun h x hx y hy a b ha hb hab ↦ ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp
      · simpa [smul_eq_mul] using h hx hy ht0 (sub_pos.mpr ht1) (by ring)
  · have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    simpa [smul_eq_mul] using h x hx y hy a ⟨ha.le, by linarith⟩

/-- Definition 10 (`lines 340–344`): `ConcaveOn ℝ A f` in `[0, 1]`-combination form. -/
theorem concaveOn_iff_forall_mem_Icc {X : Type*} [AddCommGroup X] [Module ℝ X] (A : Set X)
    (f : X → ℝ) :
    ConcaveOn ℝ A f ↔
      Convex ℝ A ∧
        ∀ x ∈ A, ∀ y ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          t * f x + (1 - t) * f y ≤ f (t • x + (1 - t) • y) := by
  rw [concaveOn_iff_forall_pos]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy t ht ↦ ?_, fun h x hx y hy a b ha hb hab ↦ ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp
      · simpa [smul_eq_mul] using h hx hy ht0 (sub_pos.mpr ht1) (by ring)
  · have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    simpa [smul_eq_mul] using h x hx y hy a ⟨ha.le, by linarith⟩

end VectorSpaceAndConvexity

/-! ### Norms and metric-norm correspondence (Section 4, Definition 11) -/

section NormsAndCorrespondence

/-- Definition 11 (`lines 354–363`): predicate for a norm on a real vector space `X`. -/
@[expose]
def IsNormFun {X : Type*} [AddCommGroup X] [Module ℝ X] (N : X → ℝ) : Prop :=
  (∀ x : X, 0 ≤ N x) ∧ (∀ x : X, N x = 0 ↔ x = 0) ∧
    (∀ (c : ℝ) (x : X), N (c • x) = |c| * N x) ∧ (∀ x y : X, N (x + y) ≤ N x + N y)

/-- Definitional expansion of `IsNormFun`. -/
theorem isNormFun_def {X : Type*} [AddCommGroup X] [Module ℝ X] (N : X → ℝ) :
    IsNormFun N =
      ((∀ x : X, 0 ≤ N x) ∧ (∀ x : X, N x = 0 ↔ x = 0) ∧
        (∀ (c : ℝ) (x : X), N (c • x) = |c| * N x) ∧ (∀ x y : X, N (x + y) ≤ N x + N y)) := rfl

/-- Characterization of `IsNormFun`. -/
@[grind =]
theorem isNormFun_iff {X : Type*} [AddCommGroup X] [Module ℝ X] {N : X → ℝ} :
    IsNormFun N ↔
      (∀ x : X, 0 ≤ N x) ∧ (∀ x : X, N x = 0 ↔ x = 0) ∧
        (∀ (c : ℝ) (x : X), N (c • x) = |c| * N x) ∧ (∀ x y : X, N (x + y) ≤ N x + N y) :=
  Iff.rfl

/-- Nonnegativity of a norm satisfying `IsNormFun`. -/
theorem IsNormFun.nonneg {X : Type*} [AddCommGroup X] [Module ℝ X] {N : X → ℝ}
    (hN : IsNormFun N) (x : X) : 0 ≤ N x := hN.1 x

/-- Separation property (`N x = 0 ↔ x = 0`) of a norm satisfying `IsNormFun`. -/
theorem IsNormFun.eq_zero_iff {X : Type*} [AddCommGroup X] [Module ℝ X] {N : X → ℝ}
    (hN : IsNormFun N) (x : X) : N x = 0 ↔ x = 0 := hN.2.1 x

/-- Positive homogeneity (`N (c • x) = |c| * N x`) of a norm satisfying `IsNormFun`. -/
theorem IsNormFun.smul {X : Type*} [AddCommGroup X] [Module ℝ X] {N : X → ℝ}
    (hN : IsNormFun N) (c : ℝ) (x : X) : N (c • x) = |c| * N x := hN.2.2.1 c x

/-- Triangle inequality (`N (x + y) ≤ N x + N y`) of a norm satisfying `IsNormFun`. -/
theorem IsNormFun.add_le {X : Type*} [AddCommGroup X] [Module ℝ X] {N : X → ℝ}
    (hN : IsNormFun N) (x y : X) : N (x + y) ≤ N x + N y := hN.2.2.2 x y

/-- Strict positivity (`0 < N x`) for nonzero vectors under `IsNormFun`. -/
theorem IsNormFun.pos_of_ne_zero {X : Type*} [AddCommGroup X] [Module ℝ X] {N : X → ℝ}
    (hN : IsNormFun N) {x : X} (hx : x ≠ 0) : 0 < N x :=
  lt_of_le_of_ne (hN.nonneg x) fun h ↦ hx ((hN.eq_zero_iff x).mp h.symm)

/-- Symmetry (`N (-x) = N x`) of a norm satisfying `IsNormFun`. -/
theorem IsNormFun.map_neg {X : Type*} [AddCommGroup X] [Module ℝ X] {N : X → ℝ}
    (hN : IsNormFun N) (x : X) : N (-x) = N x := by
  simpa using hN.smul (-1) x

/-- Every Mathlib `[NormedAddCommGroup X] [NormedSpace ℝ X]` satisfies `IsNormFun`. -/
theorem isNormFun_norm (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsNormFun (norm : X → ℝ) :=
  ⟨norm_nonneg, fun _ ↦ norm_eq_zero, fun c x ↦ by simp [norm_smul, Real.norm_eq_abs], norm_add_le⟩

/-- Absolute value on `ℝ` (`lines 346–352`) is positive homogeneous, convex on `ℝ`, and
satisfies `IsNormFun`. -/
theorem convexOn_abs_univ :
    IsNormFun (abs : ℝ → ℝ) ∧ ConvexOn ℝ Set.univ (abs : ℝ → ℝ) := by
  refine ⟨⟨abs_nonneg, fun _ ↦ abs_eq_zero, fun c x ↦ abs_mul c x, abs_add_le⟩,
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩⟩
  simpa [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x) (b * y)

/-- Every `hN : IsNormFun N` yields a genuine `AddGroupNorm X` in Mathlib. -/
def IsNormFun.toAddGroupNorm {X : Type*} [AddCommGroup X] [Module ℝ X] {N : X → ℝ}
    (hN : IsNormFun N) : AddGroupNorm X where
  toFun := N
  map_zero' := (hN.eq_zero_iff 0).mpr rfl
  add_le' := hN.add_le
  neg' := hN.map_neg
  eq_zero_of_map_eq_zero' _ h := (hN.eq_zero_iff _).mp h

/-- Canonical `NormedAddCommGroup X` induced by `hN : IsNormFun N` via
`AddGroupNorm.toNormedAddCommGroup`. -/
@[instance_reducible]
def normedAddCommGroupOfIsNormFun {X : Type*} [AddCommGroup X] [Module ℝ X] {N : X → ℝ}
    (hN : IsNormFun N) : NormedAddCommGroup X :=
  AddGroupNorm.toNormedAddCommGroup hN.toAddGroupNorm

/-- Canonical `NormedSpace ℝ X` over `normedAddCommGroupOfIsNormFun hN`. -/
@[instance_reducible]
def normedSpaceOfIsNormFun {X : Type*} [AddCommGroup X] [Module ℝ X] {N : X → ℝ}
    (hN : IsNormFun N) :
    @NormedSpace ℝ X _ (normedAddCommGroupOfIsNormFun hN).toSeminormedAddCommGroup :=
  @NormedSpace.mk ℝ X _ (normedAddCommGroupOfIsNormFun hN).toSeminormedAddCommGroup _ fun c x ↦ by
    change N (c • x) ≤ ‖c‖ * N x
    rw [hN.smul, Real.norm_eq_abs]

/-- Line 364: every norm `hN : IsNormFun N` is convex on `Set.univ`. -/
theorem IsNormFun.convexOn_univ {X : Type*} [AddCommGroup X] [Module ℝ X] {N : X → ℝ}
    (hN : IsNormFun N) : ConvexOn ℝ Set.univ N := by
  let _ : NormedAddCommGroup X := normedAddCommGroupOfIsNormFun hN
  let _ : NormedSpace ℝ X := normedSpaceOfIsNormFun hN
  exact convexOn_univ_norm

/-- Line 364 (forward direction): `d x y = N (x - y)` satisfies `IsMetricFun`,
`d x 0 = N x`, translation invariance, and homogeneity. -/
theorem isMetricFun_sub_of_isNormFun {X : Type*} [AddCommGroup X] [Module ℝ X] {N : X → ℝ}
    (hN : IsNormFun N) :
    IsMetricFun (fun x y : X ↦ N (x - y)) ∧
      (∀ x : X, N (x - 0) = N x) ∧
      (∀ x y z : X, N ((x + z) - (y + z)) = N (x - y)) ∧
      (∀ (c : ℝ) (x : X), N (c • x - 0) = |c| * N x) :=
  ⟨⟨fun x y ↦ hN.nonneg (x - y),
      fun x y ↦ (hN.eq_zero_iff (x - y)).trans sub_eq_zero,
      fun x y ↦ by dsimp only; rw [← neg_sub y x, hN.map_neg],
      fun x y z ↦ by
        calc N (x - z) = N ((x - y) + (y - z)) := by rw [sub_add_sub_cancel]
          _ ≤ N (x - y) + N (y - z) := hN.add_le _ _⟩,
    fun x ↦ by simp,
    fun x y z ↦ by simp,
    fun c x ↦ by simp [hN.smul]⟩

/-- Line 364 (converse): any translation-invariant, positively homogeneous metric `ρ` on a real
vector space satisfies `IsNormFun (fun x ↦ ρ x 0)` and `ρ x y = ρ (x - y) 0`. -/
theorem isNormFun_of_isMetricFun_trans_homog {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ρ : X → X → ℝ} (hρ : IsMetricFun ρ) (htrans : ∀ x y z : X, ρ (x + z) (y + z) = ρ x y)
    (hhom : ∀ (c : ℝ) (x : X), ρ (c • x) 0 = |c| * ρ x 0) :
    IsNormFun (fun x : X ↦ ρ x 0) ∧ ∀ x y : X, ρ x y = ρ (x - y) 0 := by
  have hsub : ∀ x y : X, ρ x y = ρ (x - y) 0 := fun x y ↦ by
    have h := htrans x y (-y)
    simpa [sub_eq_add_neg] using h.symm
  refine ⟨⟨fun x ↦ hρ.nonneg x 0, fun x ↦ hρ.eq_zero_iff x 0, hhom, fun x y ↦ ?_⟩, hsub⟩
  calc ρ (x + y) 0 ≤ ρ (x + y) y + ρ y 0 := hρ.triangle (x + y) y 0
    _ = ρ x 0 + ρ y 0 := by
        have h := htrans x 0 y
        simpa using congrArg (· + ρ y 0) h

end NormsAndCorrespondence

/-! ### $p$-norms and the $f_p$ optimization family (Section 4, Equation (13)) -/

section LpQuasiNormSection

/-- Product $p$-norm formula on `PiLp p X` (`line 366`) for `1 ≤ p < ∞`. -/
theorem piLp_norm_eq_rpow {n : ℕ} {X : Fin n → Type*} [∀ i, NormedAddCommGroup (X i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (x : PiLp p X) :
    ‖x‖ = (∑ i : Fin n, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) :=
  PiLp.norm_eq_sum (p.toReal_pos_iff_ne_top.mpr hp) x

/-- Product `∞`-norm formula on `PiLp ⊤ X` (`line 366`) for `1 ≤ n`. -/
theorem piLp_norm_eq_sup' {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] (x : PiLp ⊤ X) :
    ‖x‖ = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖x i‖) := by
  simpa [dist_zero_right] using piLp_dist_top_eq_sup' hn x 0

/-- Every product `PiLp p X` of real normed spaces (`1 ≤ p ≤ ∞`) satisfies `IsNormFun`. -/
theorem isNormFun_piLp {n : ℕ} {X : Fin n → Type*} [∀ i, NormedAddCommGroup (X i)]
    [∀ i, NormedSpace ℝ (X i)] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsNormFun (norm : PiLp p X → ℝ) :=
  isNormFun_norm _

/-- Usual $p$-norm formula on `ℝ^n` (`lines 369–372`) for `1 ≤ p < ∞`. -/
theorem piLp_real_norm_eq_rpow {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (x : PiLp p (fun _ : Fin n ↦ ℝ)) :
    ‖x‖ = (∑ i : Fin n, |x i| ^ p.toReal) ^ (1 / p.toReal) := by
  simpa [Real.norm_eq_abs] using piLp_norm_eq_rpow hp x

/-- Sup norm (`∞`-norm) formula on `ℝ^n` (`line 372`) for `1 ≤ n`. -/
theorem piLp_real_norm_eq_sup' {n : ℕ} (hn : 1 ≤ n) (x : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :
    ‖x‖ = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |x i|) := by
  simpa [Real.norm_eq_abs] using piLp_norm_eq_sup' hn x

/-- Every `PiLp p (fun _ : Fin n ↦ ℝ)` (`1 ≤ p ≤ ∞`) satisfies `IsNormFun`. -/
theorem isNormFun_piLp_real (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsNormFun (norm : PiLp p (fun _ : Fin n ↦ ℝ) → ℝ) :=
  isNormFun_piLp p

/-- The optimization functional `f_p(x) = (∑ i, |x i| ^ p) ^ (1 / p)` (Equation (13)) for
`p > 0`. -/
@[expose]
noncomputable def lpQuasiNorm (n : ℕ) (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |x i| ^ p) ^ (1 / p)

/-- Definitional expansion of `lpQuasiNorm`. -/
theorem lpQuasiNorm_def (n : ℕ) (p : ℝ) (x : Fin n → ℝ) :
    lpQuasiNorm n p x = (∑ i : Fin n, |x i| ^ p) ^ (1 / p) := rfl

/-- For `1 ≤ p`, `lpQuasiNorm n p x` agrees with the `PiLp (ENNReal.ofReal p)` norm. -/
theorem lpQuasiNorm_eq_norm_piLp {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (x : Fin n → ℝ) :
    lpQuasiNorm n p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
  have hp_to : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0.le]
    exact hp0
  rw [PiLp.norm_eq_sum hp_to, ENNReal.toReal_ofReal hp0.le]
  simp [lpQuasiNorm_def, Real.norm_eq_abs]

/-- Equation `line 381`: `f_p` is positively homogeneous for every `p > 0`
(Figure 9). -/
theorem lpQuasiNorm_smul {n : ℕ} {p : ℝ} (hp : 0 < p) (c : ℝ) (x : Fin n → ℝ) :
    lpQuasiNorm n p (c • x) = |c| * lpQuasiNorm n p x := by
  simp only [lpQuasiNorm_def, Pi.smul_apply, smul_eq_mul, abs_mul]
  have hsum : ∑ i : Fin n, (|c| * |x i|) ^ p = |c| ^ p * ∑ i : Fin n, |x i| ^ p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Real.mul_rpow (abs_nonneg c) (abs_nonneg (x i))
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) p),
    one_div, Real.rpow_rpow_inv (abs_nonneg c) hp.ne']

/-- Equation `line 381`: `f_p` is convex on `ℝ^n` for every `p ≥ 1` (Figure 9 (i)-(ii)). -/
theorem convexOn_lpQuasiNorm_univ {n : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpQuasiNorm n p) := by
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
  have hfun : lpQuasiNorm n p =
      fun x : Fin n → ℝ ↦ ‖WithLp.toLp (ENNReal.ofReal p) x‖ :=
    funext fun x ↦ lpQuasiNorm_eq_norm_piLp hp x
  rw [hfun]
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  dsimp only
  have hadd : WithLp.toLp (ENNReal.ofReal p) (a • x + b • y) =
      a • WithLp.toLp (ENNReal.ofReal p) x + b • WithLp.toLp (ENNReal.ofReal p) y := rfl
  rw [hadd]
  calc ‖a • WithLp.toLp (ENNReal.ofReal p) x + b • WithLp.toLp (ENNReal.ofReal p) y‖
      ≤ ‖a • WithLp.toLp (ENNReal.ofReal p) x‖ + ‖b • WithLp.toLp (ENNReal.ofReal p) y‖ :=
        norm_add_le _ _
    _ = a * ‖WithLp.toLp (ENNReal.ofReal p) x‖ + b * ‖WithLp.toLp (ENNReal.ofReal p) y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Reverse Minkowski inequality for `0 < p ≤ 1` on nonnegative vectors in `ℝ^n`. -/
theorem lpQuasiNorm_superadditive_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    lpQuasiNorm n p x + lpQuasiNorm n p y ≤ lpQuasiNorm n p (x + y) := by
  have hq : 1 ≤ 1 / p := (one_le_div hp0).mpr hp1
  have hconv := convexOn_rpow hq
  have hx_nonneg : 0 ≤ lpQuasiNorm n p x :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hy_nonneg : 0 ≤ lpQuasiNorm n p y :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  rcases hx_nonneg.eq_or_lt with hAx0 | hAx_pos
  · rw [← hAx0, zero_add]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le) (by positivity)
    rw [abs_of_nonneg (hy i), Pi.add_apply, abs_of_nonneg (add_nonneg (hx i) (hy i))]
    exact le_add_of_nonneg_left (hx i)
  · rcases hy_nonneg.eq_or_lt with hBy0 | hBy_pos
    · rw [← hBy0, add_zero]
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le) (by positivity)
      rw [abs_of_nonneg (hx i), Pi.add_apply, abs_of_nonneg (add_nonneg (hx i) (hy i))]
      exact le_add_of_nonneg_right (hy i)
    · let A : ℝ := lpQuasiNorm n p x
      let B : ℝ := lpQuasiNorm n p y
      let S : ℝ := A + B
      have hS_pos : 0 < S := add_pos hAx_pos hBy_pos
      let θ : ℝ := A / S
      have hθ0 : 0 ≤ θ := div_nonneg hAx_pos.le hS_pos.le
      have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hS_pos).mpr (by linarith [hBy_pos]))
      have hθ_sum : θ + (1 - θ) = 1 := by ring
      have h1θ_eq : 1 - θ = B / S := by
        dsimp only [θ, S]
        rw [one_sub_div hS_pos.ne']
        ring
      have hsumA : ∑ i : Fin n, (x i / A) ^ p = 1 := by
        have hAp : A ^ p = ∑ i : Fin n, |x i| ^ p := by
          dsimp only [A, lpQuasiNorm]
          rw [one_div, Real.rpow_inv_rpow
            (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hp0.ne']
        calc ∑ i : Fin n, (x i / A) ^ p
            = ∑ i : Fin n, x i ^ p / A ^ p := Finset.sum_congr rfl fun i _ ↦
                Real.div_rpow (hx i) hAx_pos.le _
          _ = (∑ i : Fin n, |x i| ^ p) / A ^ p := by
                rw [← Finset.sum_div]
                congr 1
                exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hx i)]
          _ = 1 := by rw [← hAp, div_self (Real.rpow_pos_of_pos hAx_pos p).ne']
      have hsumB : ∑ i : Fin n, (y i / B) ^ p = 1 := by
        have hBp : B ^ p = ∑ i : Fin n, |y i| ^ p := by
          dsimp only [B, lpQuasiNorm]
          rw [one_div, Real.rpow_inv_rpow
            (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hp0.ne']
        calc ∑ i : Fin n, (y i / B) ^ p
            = ∑ i : Fin n, y i ^ p / B ^ p := Finset.sum_congr rfl fun i _ ↦
                Real.div_rpow (hy i) hBy_pos.le _
          _ = (∑ i : Fin n, |y i| ^ p) / B ^ p := by
                rw [← Finset.sum_div]
                congr 1
                exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hy i)]
          _ = 1 := by rw [← hBp, div_self (Real.rpow_pos_of_pos hBy_pos p).ne']
      have hcoord : ∀ i : Fin n,
          θ * (x i / A) ^ p + (1 - θ) * (y i / B) ^ p ≤ ((x i + y i) / S) ^ p := fun i ↦ by
        let u : ℝ := (x i / A) ^ p
        let v : ℝ := (y i / B) ^ p
        have hu0 : 0 ≤ u := Real.rpow_nonneg (div_nonneg (hx i) hAx_pos.le) _
        have hv0 : 0 ≤ v := Real.rpow_nonneg (div_nonneg (hy i) hBy_pos.le) _
        have hjensen := hconv.2 hu0 hv0 hθ0 h1θ0 hθ_sum
        simp only [smul_eq_mul] at hjensen
        have huq : u ^ (1 / p) = x i / A := by
          dsimp only [u]
          rw [one_div, Real.rpow_rpow_inv (div_nonneg (hx i) hAx_pos.le) hp0.ne']
        have hvq : v ^ (1 / p) = y i / B := by
          dsimp only [v]
          rw [one_div, Real.rpow_rpow_inv (div_nonneg (hy i) hBy_pos.le) hp0.ne']
        have hrhs : θ * u ^ (1 / p) + (1 - θ) * v ^ (1 / p) = (x i + y i) / S := by
          rw [huq, hvq, h1θ_eq]
          dsimp only [θ]
          rw [div_mul_div_cancel₀' hAx_pos.ne', div_mul_div_cancel₀' hBy_pos.ne', ← add_div]
        rw [hrhs] at hjensen
        have hnonneg : 0 ≤ θ * u + (1 - θ) * v := by positivity
        have hp_le := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) hjensen hp0.le
        rwa [← Real.rpow_mul hnonneg, one_div_mul_cancel hp0.ne', Real.rpow_one] at hp_le
      have hsum_ge : 1 ≤ ∑ i : Fin n, ((x i + y i) / S) ^ p := by
        calc (1 : ℝ) = θ * 1 + (1 - θ) * 1 := by linarith
          _ = θ * (∑ i : Fin n, (x i / A) ^ p) + (1 - θ) * (∑ i : Fin n, (y i / B) ^ p) := by
              rw [hsumA, hsumB]
          _ = ∑ i : Fin n, (θ * (x i / A) ^ p + (1 - θ) * (y i / B) ^ p) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          _ ≤ ∑ i : Fin n, ((x i + y i) / S) ^ p := Finset.sum_le_sum fun i _ ↦ hcoord i
      have hsum_eq : ∑ i : Fin n, ((x i + y i) / S) ^ p =
          (∑ i : Fin n, |(x + y) i| ^ p) / S ^ p := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.div_rpow (add_nonneg (hx i) (hy i)) hS_pos.le, Pi.add_apply,
          abs_of_nonneg (add_nonneg (hx i) (hy i))]
      rw [hsum_eq, one_le_div (Real.rpow_pos_of_pos hS_pos p)] at hsum_ge
      have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hS_pos.le p) hsum_ge
        (by positivity : 0 ≤ 1 / p)
      rw [one_div, Real.rpow_rpow_inv hS_pos.le hp0.ne'] at hfinal
      change A + B ≤ (∑ i : Fin n, |(x + y) i| ^ p) ^ p⁻¹ at hfinal
      change lpQuasiNorm n p x + lpQuasiNorm n p y ≤ (∑ i : Fin n, |(x + y) i| ^ p) ^ (1 / p)
      rwa [one_div]

/-- Line 381 ("partially concave"): for `0 < p ≤ 1`, `lpQuasiNorm n p` is concave on the
nonnegative orthant `{x : Fin n → ℝ | ∀ i, 0 ≤ x i}`. -/
theorem concaveOn_lpQuasiNorm_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ConcaveOn ℝ {x : Fin n → ℝ | ∀ i, 0 ≤ x i} (lpQuasiNorm n p) := by
  have hconv_set : Convex ℝ {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
    rw [convex_iff_forall_mem_Icc]
    intro x hx y hy t ht i
    exact add_nonneg (mul_nonneg ht.1 (hx i)) (mul_nonneg (sub_nonneg.mpr ht.2) (hy i))
  refine ⟨hconv_set, fun x hx y hy a b ha hb _ ↦ ?_⟩
  have hax : ∀ i, 0 ≤ (a • x) i := fun i ↦ mul_nonneg ha (hx i)
  have hby : ∀ i, 0 ≤ (b • y) i := fun i ↦ mul_nonneg hb (hy i)
  have hsuper := lpQuasiNorm_superadditive_nonneg hp0 hp1 hax hby
  simpa [smul_eq_mul, lpQuasiNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb] using hsuper

/-- Line 381 ("partially concave"): for `0 < p ≤ 1`, `lpQuasiNorm n p` is concave on every
fixed-sign orthant `{x : Fin n → ℝ | ∀ i, 0 ≤ σ i * x i}` (`σ i ∈ {-1, 1}`). -/
theorem concaveOn_lpQuasiNorm_orthant {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {σ : Fin n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    ConcaveOn ℝ {x : Fin n → ℝ | ∀ i, 0 ≤ σ i * x i} (lpQuasiNorm n p) := by
  have hconv_set : Convex ℝ {x : Fin n → ℝ | ∀ i, 0 ≤ σ i * x i} := by
    rw [convex_iff_forall_mem_Icc]
    intro x hx y hy t ht i
    have heq : σ i * (t * x i + (1 - t) * y i) = t * (σ i * x i) + (1 - t) * (σ i * y i) := by ring
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq] using
      add_nonneg (mul_nonneg ht.1 (hx i)) (mul_nonneg (sub_nonneg.mpr ht.2) (hy i))
  have hnorm_eq : ∀ z : Fin n → ℝ, lpQuasiNorm n p z = lpQuasiNorm n p (fun i ↦ σ i * z i) :=
    fun z ↦ by
      simp only [lpQuasiNorm_def, abs_mul]
      refine congrArg (· ^ (1 / p)) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rcases hσ i with hi | hi <;> simp [hi]
  refine ⟨hconv_set, fun x hx y hy a b ha hb _ ↦ ?_⟩
  let x' : Fin n → ℝ := fun i ↦ σ i * x i
  let y' : Fin n → ℝ := fun i ↦ σ i * y i
  have hax : ∀ i, 0 ≤ (a • x') i := fun i ↦ mul_nonneg ha (hx i)
  have hby : ∀ i, 0 ≤ (b • y') i := fun i ↦ mul_nonneg hb (hy i)
  have hsuper := lpQuasiNorm_superadditive_nonneg hp0 hp1 hax hby
  have hadd_eq : (a • x' + b • y') = fun i ↦ σ i * (a • x + b • y) i := by
    ext i
    simp only [x', y', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hadd_eq, lpQuasiNorm_smul hp0, lpQuasiNorm_smul hp0, abs_of_nonneg ha,
    abs_of_nonneg hb] at hsuper
  rw [hnorm_eq x, hnorm_eq y, hnorm_eq (a • x + b • y)]
  exact hsuper

/-- Counterexample at `n = 1` to `lines 381, 385`: `f_p(x) = |x 0|` for every `p > 0`. -/
theorem lpQuasiNorm_fin_one_eq_abs {p : ℝ} (hp : 0 < p) (x : Fin 1 → ℝ) :
    lpQuasiNorm 1 p x = |x 0| := by
  simp only [lpQuasiNorm_def, Fin.sum_univ_one]
  rw [one_div, Real.rpow_rpow_inv (abs_nonneg _) hp.ne']

/-- Counterexample at `n = 1` to `line 381`: `f_p` satisfies the triangle inequality on `ℝ¹` for
every `p > 0` (including `0 < p < 1`). -/
theorem lpQuasiNorm_fin_one_add_le {p : ℝ} (hp : 0 < p) (x y : Fin 1 → ℝ) :
    lpQuasiNorm 1 p (x + y) ≤ lpQuasiNorm 1 p x + lpQuasiNorm 1 p y := by
  simp only [lpQuasiNorm_fin_one_eq_abs hp, Pi.add_apply]
  exact abs_add_le (x 0) (y 0)

/-- Counterexample at `n = 1` to `line 381`: `f_p` is convex on `ℝ¹` for every `p > 0`
(including `0 < p < 1`). -/
theorem convexOn_lpQuasiNorm_fin_one {p : ℝ} (hp : 0 < p) :
    ConvexOn ℝ Set.univ (lpQuasiNorm 1 p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [lpQuasiNorm_fin_one_eq_abs hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
    _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Counterexample at `n = 1` to `line 385`: all closed balls of `f_p` on `ℝ¹` are convex for
every `p > 0` (including `0 < p < 1`). -/
theorem convex_closedBall_lpQuasiNorm_fin_one {p : ℝ} (hp : 0 < p) (r : ℝ) :
    Convex ℝ {x : Fin 1 → ℝ | lpQuasiNorm 1 p x ≤ r} := by
  simpa using (convexOn_lpQuasiNorm_fin_one hp).convex_le r

private lemma lpQuasiNorm_single_eq {n : ℕ} {p : ℝ} (hp : 0 < p) (i : Fin n) (a : ℝ) :
    lpQuasiNorm n p (Pi.single i a) = |a| := by
  classical
  rw [lpQuasiNorm_def, Finset.sum_eq_single i]
  · simp [one_div, Real.rpow_rpow_inv (abs_nonneg a) hp.ne']
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji, Real.zero_rpow hp.ne']
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Repaired `line 381` for `2 ≤ n` and `0 < p < 1`: `f_p` violates the triangle inequality. -/
theorem not_triangle_lpQuasiNorm_of_lt_one {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∃ x y : Fin n → ℝ, lpQuasiNorm n p x + lpQuasiNorm n p y < lpQuasiNorm n p (x + y) := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let x : Fin n → ℝ := Pi.single i₀ 1
  let y : Fin n → ℝ := Pi.single i₁ 1
  refine ⟨x, y, ?_⟩
  rw [lpQuasiNorm_single_eq hp0 i₀ 1, lpQuasiNorm_single_eq hp0 i₁ 1, abs_one]
  have hsum : ∑ k : Fin n, |(x + y) k| ^ p = 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin n))),
      Finset.sum_pair hij]
    · simp [x, y, Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hij]; norm_num
    · intro k _ hk
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [x, y, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2, Real.zero_rpow hp0.ne']
  rw [lpQuasiNorm_def, hsum]
  have hexp : 1 < 1 / p := (one_lt_div hp0).mpr hp1
  have hgt : (2 : ℝ) < (2 : ℝ) ^ (1 / p) := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
  norm_num
  simpa [one_div] using hgt

/-- Repaired `line 381` for `2 ≤ n` and `0 < p < 1`: `f_p` is not convex on `ℝ^n`
(Figure 9 (iii)-(iv)). -/
theorem not_convexOn_lpQuasiNorm_of_lt_one {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ¬ ConvexOn ℝ Set.univ (lpQuasiNorm n p) := by
  intro hconv
  obtain ⟨x, y, hlt⟩ := not_triangle_lpQuasiNorm_of_lt_one hn hp0 hp1
  have hmid := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsmul : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = (1 / 2 : ℝ) • (x + y) := by
    rw [smul_add]
  rw [hsmul, lpQuasiNorm_smul hp0, abs_of_pos (by positivity)] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

/-- Repaired `line 385` for `2 ≤ n` and `0 < p < 1`: closed balls of `f_p` of positive radius
fail to be convex. -/
theorem not_convex_closedBall_lpQuasiNorm_of_lt_one {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {r : ℝ} (hr : 0 < r) :
    ¬ Convex ℝ {x : Fin n → ℝ | lpQuasiNorm n p x ≤ r} := by
  classical
  intro hconv
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let x : Fin n → ℝ := Pi.single i₀ r
  let y : Fin n → ℝ := Pi.single i₁ r
  have hx_mem : x ∈ {z : Fin n → ℝ | lpQuasiNorm n p z ≤ r} := by
    simp [x, lpQuasiNorm_single_eq hp0, abs_of_pos hr]
  have hy_mem : y ∈ {z : Fin n → ℝ | lpQuasiNorm n p z ≤ r} := by
    simp [y, lpQuasiNorm_single_eq hp0, abs_of_pos hr]
  have hmid := (convex_iff_forall_mem_Icc _).mp hconv x hx_mem y hy_mem (1 / 2)
    ⟨by norm_num, by norm_num⟩
  rw [Set.mem_ofPred_eq] at hmid
  let m : Fin n → ℝ := (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y
  have hm0 : m i₀ = r / 2 := by
    simp only [m, x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hij]
    ring
  have hm1 : m i₁ = r / 2 := by
    simp only [m, x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hij.symm]
    ring
  have hsum : ∑ k : Fin n, |m k| ^ p = 2 * (r / 2) ^ p := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin n))),
      Finset.sum_pair hij, hm0, hm1, abs_of_pos (half_pos hr)]
    · ring
    · intro k _ hk
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [m, x, y, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2, Real.zero_rpow hp0.ne']
  change lpQuasiNorm n p m ≤ r at hmid
  rw [lpQuasiNorm_def, hsum, Real.mul_rpow zero_le_two (Real.rpow_nonneg (by positivity) _),
    one_div, Real.rpow_rpow_inv (by positivity) hp0.ne', ← one_div] at hmid
  have hgt : (2 : ℝ) ^ (1 / p - 1) > 1 := by
    have hexp : 0 < 1 / p - 1 := sub_pos.mpr ((one_lt_div hp0).mpr hp1)
    exact Real.one_lt_rpow one_lt_two hexp
  have hpow2 : (2 : ℝ) ^ (1 / p) = 2 * (2 : ℝ) ^ (1 / p - 1) := by
    rw [← Real.rpow_one_add' zero_le_two (by linarith [sub_pos.mpr ((one_lt_div hp0).mpr hp1)])]
    ring_nf
  have hlt_mid : r < (2 : ℝ) ^ (1 / p) * (r / 2) := by
    rw [hpow2]
    have : r * (2 : ℝ) ^ (1 / p - 1) = (2 * (2 : ℝ) ^ (1 / p - 1)) * (r / 2) := by ring
    rw [← this]
    exact lt_mul_of_one_lt_right hr hgt
  linarith

/-- Repaired `line 381` for `2 ≤ n` and `0 < p`: `f_p` is convex on `ℝ^n` iff `1 ≤ p`. -/
theorem convexOn_lpQuasiNorm_univ_iff {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p) :
    ConvexOn ℝ Set.univ (lpQuasiNorm n p) ↔ 1 ≤ p :=
  ⟨fun hconv ↦ le_of_not_gt fun hp1 ↦ not_convexOn_lpQuasiNorm_of_lt_one hn hp0 hp1 hconv,
    convexOn_lpQuasiNorm_univ⟩

end LpQuasiNormSection

/-! ### Non-homogeneity of $d_{(\sigma_s; p)}$ and power sums (Section 4, Figure 10) -/

section NonHomogeneityAndPowerSums

/-- Equation `line 383`: `σ_s(x, y) = |x - y| ^ s` on `ℝ` is translation-invariant for all `s`. -/
theorem rpow_abs_sub_add_right (s x y z : ℝ) :
    |(x + z) - (y + z)| ^ s = |x - y| ^ s := by
  simp [add_sub_add_right_eq_sub]

/-- Equation `line 383`: `x ↦ |x| ^ s` on `ℝ` fails positive homogeneity and is not a norm
(`IsNormFun`) for `s ≠ 1`. -/
theorem not_isNormFun_rpow_abs {s : ℝ} (hs1 : s ≠ 1) :
    ¬ IsNormFun (fun x : ℝ ↦ |x| ^ s) := by
  intro hN
  have hsm := hN.smul 2 1
  simp only [smul_eq_mul, mul_one, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_one,
    Real.one_rpow, mul_one] at hsm
  have hpow : (2 : ℝ) ^ s = (2 : ℝ) ^ (1 : ℝ) := by simpa [Real.rpow_one] using hsm
  exact hs1 ((Real.rpow_right_inj (zero_lt_two : (0 : ℝ) < 2) (by norm_num)).mp hpow)

/-- Section 4 & Figure 10 (ii)–(v): `d_s(x, 0) = ∑ i, |x i| ^ s` fails
positive homogeneity for every `s > 0` with `s ≠ 1` (`1 ≤ n`). -/
theorem sparsityMetricDist_not_homog {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) :
    ∃ (c : ℝ) (x : Fin n → ℝ),
      sparsityMetricDist n s (c • x) 0 ≠ |c| * sparsityMetricDist n s x 0 := by
  classical
  let x : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  refine ⟨2, x, ?_⟩
  have h1 : sparsityMetricDist n s x 0 = 1 := by
    rw [sparsityMetricDist_def, Finset.sum_eq_single ⟨0, hn⟩]
    · simp [x]
    · intro j _ hj; simp [x, Pi.single_eq_of_ne hj, Real.zero_rpow hs0.ne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have h2 : sparsityMetricDist n s ((2 : ℝ) • x) 0 = (2 : ℝ) ^ s := by
    rw [sparsityMetricDist_def, Finset.sum_eq_single ⟨0, hn⟩]
    · simp [x]
    · intro j _ hj; simp [x, Pi.single_eq_of_ne hj, Real.zero_rpow hs0.ne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [h1, h2, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), mul_one]
  intro heq
  have hpow : (2 : ℝ) ^ s = (2 : ℝ) ^ (1 : ℝ) := by simpa [Real.rpow_one] using heq
  exact hs1 ((Real.rpow_right_inj (zero_lt_two : (0 : ℝ) < 2) (by norm_num)).mp hpow)

/-- Equation `line 383`: `x ↦ d_s(x, 0)` is not a norm (`IsNormFun`) for `0 < s ≠ 1`. -/
theorem not_isNormFun_sparsityMetricDist_zero {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≠ 1) : ¬ IsNormFun (fun x : Fin n → ℝ ↦ sparsityMetricDist n s x 0) := by
  intro hN
  obtain ⟨c, x, hne⟩ := sparsityMetricDist_not_homog hn hs0 hs1
  exact hne (hN.smul c x)

/-- Equation `line 383`: for any `0 < s < 1` and `1 ≤ p ≤ ∞` on `ℝ^n` (`1 ≤ n`),
`x ↦ d_{(σ_s; p)}(x, 0)` on `PiLp p (fun _ : Fin n ↦ Snowflaking ℝ s hs₀ hs₁)` fails positive
homogeneity and is not `IsNormFun`. -/
theorem not_isNormFun_piLp_snowflaking_dist_zero {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ IsNormFun (fun x : Fin n → ℝ ↦
      dist (WithLp.toLp p (fun i ↦ (Snowflaking.toSnowflaking (x i) :
        Snowflaking ℝ s hs₀ hs₁.le)))
        (WithLp.toLp p (fun _ ↦ Snowflaking.toSnowflaking (0 : ℝ)))) := by
  classical
  intro hN
  let x : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have hsingle : ∀ a : ℝ, 0 ≤ a →
      dist (WithLp.toLp p (fun i ↦ (Snowflaking.toSnowflaking ((a • x) i) :
        Snowflaking ℝ s hs₀ hs₁.le)))
        (WithLp.toLp p (fun _ ↦ Snowflaking.toSnowflaking (0 : ℝ))) = a ^ s := fun a ha ↦ by
    rcases p.dichotomy with rfl | hp1
    · rw [piLp_snowflaking_real_dist_top_eq_sup' hn hs₀ hs₁.le]
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · by_cases hi : i = ⟨0, hn⟩
        · subst hi; simp [x, abs_of_nonneg ha]
        · simp [x, Pi.single_eq_of_ne hi, Real.zero_rpow hs₀.ne', Real.rpow_nonneg ha s]
      · simpa [x, abs_of_nonneg ha] using
          Finset.le_sup' (fun i ↦ |(a • x) i - 0| ^ s) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    · have hpt : p ≠ ⊤ := p.toReal_pos_iff_ne_top.mp (zero_lt_one.trans_le hp1)
      have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp1
      rw [piLp_snowflaking_real_dist_toLp hs₀ hs₁.le hpt, Finset.sum_eq_single ⟨0, hn⟩]
      · simp [x, abs_of_nonneg ha, one_div, Real.rpow_rpow_inv (Real.rpow_nonneg ha s) hp0.ne']
      · intro j _ hj
        simp [x, Pi.single_eq_of_ne hj, Real.zero_rpow hs₀.ne', Real.zero_rpow hp0.ne']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsm := hN.smul 2 x
  have h2 := hsingle 2 zero_le_two
  have h1 := hsingle 1 zero_le_one
  rw [one_smul] at h1
  rw [h2, h1, Real.one_rpow, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), mul_one] at hsm
  have hlt : (2 : ℝ) ^ s < 2 := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs₁
  linarith

/-- Figure 10 (i)–(ii): for `s ≥ 1`, `x ↦ ∑ i, |x i| ^ s` is convex on `ℝ^n`. -/
theorem convexOn_sparsityMetricDist_zero_univ {n : ℕ} {s : ℝ} (hs : 1 ≤ s) :
    ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ sparsityMetricDist n s x 0) := by
  have hcoord : ∀ i : Fin n, ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ |x i| ^ s) := fun i ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have htri : |a * x i + b * y i| ≤ a * |x i| + b * |y i| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hpow := Real.rpow_le_rpow (abs_nonneg _) htri (zero_le_one.trans hs)
    have hconv := (convexOn_rpow hs).2 (abs_nonneg (x i)) (abs_nonneg (y i)) ha hb hab
    exact hpow.trans (by simpa [smul_eq_mul] using hconv)
  have hsum : ∀ F : Finset (Fin n),
      ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ ∑ i ∈ F, |x i| ^ s) := fun F ↦ by
    classical
    induction F using Finset.induction_on with
    | empty => simpa using convexOn_const (0 : ℝ) convex_univ
    | @insert i F hi ih =>
        convert (hcoord i).add ih using 1
        ext x
        simp [Finset.sum_insert hi]
  simpa [sparsityMetricDist_def] using hsum Finset.univ

/-- Figure 10 (iv)–(v): for `1 ≤ n` and `0 < s < 1`, `x ↦ ∑ i, |x i| ^ s` is not
convex on `ℝ^n`. -/
theorem not_convexOn_sparsityMetricDist_zero_of_lt_one {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) :
    ¬ ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ sparsityMetricDist n s x 0) := by
  classical
  intro hconv
  let x : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have hmid := hconv.2 (Set.mem_univ x) (Set.mem_univ (0 : Fin n → ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hx0 : sparsityMetricDist n s 0 0 = 0 := by
    simp [sparsityMetricDist_def, Real.zero_rpow hs0.ne']
  have hx1 : sparsityMetricDist n s x 0 = 1 := by
    rw [sparsityMetricDist_def, Finset.sum_eq_single ⟨0, hn⟩]
    · simp [x]
    · intro j _ hj; simp [x, Pi.single_eq_of_ne hj, Real.zero_rpow hs0.ne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hx_half : sparsityMetricDist n s ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (0 : Fin n → ℝ)) 0 =
      (1 / 2 : ℝ) ^ s := by
    rw [smul_zero, add_zero, sparsityMetricDist_def, Finset.sum_eq_single ⟨0, hn⟩]
    · simp [x]
    · intro j _ hj; simp [x, Pi.single_eq_of_ne hj, Real.zero_rpow hs0.ne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  dsimp only at hmid
  rw [smul_eq_mul, smul_eq_mul, hx0, hx1, hx_half, mul_zero, add_zero, mul_one] at hmid
  have hgt : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ s := by
    simpa [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) hs1
  linarith

end NonHomogeneityAndPowerSums

/-! ### Closed-ball convexity and Minkowski gauge norm equivalence (`lines 385–387`) -/

section GaugeNormEquivalence

/-- Lines 385–386: in any normed real vector space, every closed ball is convex. -/
theorem convex_closedBall_normed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) (r : ℝ) : Convex ℝ (closedBall x r) :=
  convex_closedBall x r

/-- Convexity and symmetry (`∀ x ∈ K, -x ∈ K`) imply `Balanced ℝ K`. -/
theorem balanced_of_convex_symm {X : Type*} [AddCommGroup X] [Module ℝ X] {K : Set X}
    (hconv : Convex ℝ K) (hsymm : ∀ x ∈ K, -x ∈ K) : Balanced ℝ K :=
  (balanced_iff_neg_mem hconv).mpr hsymm

/-- Remark (`line 387`): explicit two-sided norm equivalence `(‖x‖ / R) ≤ gauge K x ≤ ‖x‖ / r`
when `ball 0 r ⊆ K ⊆ ball 0 R` (`0 < r, 0 < R`). -/
theorem gauge_two_sided_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrK : ball (0 : X) r ⊆ K)
    (hKR : K ⊆ ball (0 : X) R) (x : X) :
    ‖x‖ / R ≤ gauge K x ∧ gauge K x ≤ ‖x‖ / r := by
  have habs_ball : Absorbent ℝ (ball (0 : X) r) := absorbent_ball_zero hr
  have habs_K : Absorbent ℝ K := habs_ball.mono hrK
  refine ⟨?_, ?_⟩
  · rw [← gauge_ball hR.le]
    exact gauge_mono habs_K hKR x
  · rw [le_div_iff₀ hr, mul_comm]
    exact mul_gauge_le_norm hrK

/-- Remark (`line 387`): the Minkowski functional `gauge K` satisfies `IsNormFun` when `K`
is convex, symmetric (`∀ x ∈ K, -x ∈ K`), and satisfies `ball 0 r ⊆ K ⊆ ball 0 R`
(`r, R > 0`). -/
theorem isNormFun_gauge {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hconv : Convex ℝ K) (hsymm : ∀ x ∈ K, -x ∈ K) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hrK : ball (0 : X) r ⊆ K) (hKR : K ⊆ ball (0 : X) R) :
    IsNormFun (gauge K) := by
  have hbal : Balanced ℝ K := balanced_of_convex_symm hconv hsymm
  have habs : Absorbent ℝ K := (absorbent_ball_zero hr).mono hrK
  refine ⟨gauge_nonneg, fun x ↦ ⟨fun hx0 ↦ ?_, fun hx0 ↦ ?_⟩,
    fun c x ↦ ?_, fun x y ↦ gauge_add_le hconv habs x y⟩
  · have hlow := (gauge_two_sided_bounds hr hR hrK hKR x).1
    rw [hx0, div_le_iff₀ hR, zero_mul] at hlow
    exact norm_eq_zero.mp (le_antisymm hlow (norm_nonneg x))
  · subst hx0; exact gauge_zero
  · simpa [Real.norm_eq_abs] using gauge_smul hbal c x

/-- Type copy of `X` endowed with the Minkowski functional norm `gauge K` for a convex,
symmetric, open set `K` satisfying `ball 0 r ⊆ K ⊆ ball 0 R` (`line 387`). -/
@[ext]
structure GaugeSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) (hconv : Convex ℝ K) (hsymm : ∀ x ∈ K, -x ∈ K) (hopen : IsOpen K)
    (r R : ℝ) (hr : 0 < r) (hR : 0 < R) (hrK : ball (0 : X) r ⊆ K)
    (hKR : K ⊆ ball (0 : X) R) where
  /-- The underlying vector in `X`. -/
  val : X

namespace GaugeSpace

section Instances

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
  {hconv : Convex ℝ K} {hsymm : ∀ x ∈ K, -x ∈ K} {hopen : IsOpen K}
  {r R : ℝ} {hr : 0 < r} {hR : 0 < R} {hrK : ball (0 : X) r ⊆ K} {hKR : K ⊆ ball (0 : X) R}

/-- Equivalence from `GaugeSpace ...` to `X`. -/
@[expose]
def ofGauge : GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR ≃ X where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence from `X` to `GaugeSpace ...`. -/
@[expose]
def toGauge : X ≃ GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR := ofGauge.symm

@[simp]
theorem ofGauge_toGauge (x : X) :
    (toGauge x : GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR).ofGauge = x := rfl

@[simp]
theorem val_toGauge (x : X) :
    (toGauge x : GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR).val = x := rfl

@[simp]
theorem toGauge_ofGauge (x : GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR) :
    toGauge x.ofGauge = x := rfl

/-- Additive zero on `GaugeSpace`. -/
instance : Zero (GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR) := ⟨⟨0⟩⟩
/-- Vector addition on `GaugeSpace`. -/
instance : Add (GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Additive negation on `GaugeSpace`. -/
instance : Neg (GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Vector subtraction on `GaugeSpace`. -/
instance : Sub (GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Natural-number scalar multiplication on `GaugeSpace`. -/
instance : SMul ℕ (GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
/-- Integer scalar multiplication on `GaugeSpace`. -/
instance : SMul ℤ (GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
/-- Real scalar multiplication on `GaugeSpace`. -/
instance : SMul ℝ (GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

/-- Additive commutative group structure on `GaugeSpace` inherited from `X`. -/
instance : AddCommGroup (GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR) :=
  Function.Injective.addCommGroup val (fun _ _ h ↦ GaugeSpace.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `GaugeSpace` inherited from `X`. -/
instance : Module ℝ (GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR) :=
  Function.Injective.module ℝ
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ GaugeSpace.ext h) (fun _ _ ↦ rfl)

/-- `AddGroupNorm` induced by `gauge K` on `GaugeSpace`. -/
@[expose]
noncomputable def gaugeAddGroupNorm :
    AddGroupNorm (GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR) :=
  let hN := isNormFun_gauge hconv hsymm hr hR hrK hKR
  { toFun := fun x ↦ gauge K x.val
    map_zero' := gauge_zero
    add_le' := fun x y ↦ hN.add_le x.val y.val
    neg' := fun x ↦ hN.map_neg x.val
    eq_zero_of_map_eq_zero' := fun x hx ↦ GaugeSpace.ext ((hN.eq_zero_iff x.val).mp hx) }

/-- `NormedAddCommGroup` structure on `GaugeSpace` induced by the Minkowski functional `gauge K`.
-/
noncomputable instance : NormedAddCommGroup (GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR) :=
  AddGroupNorm.toNormedAddCommGroup gaugeAddGroupNorm

/-- `NormedSpace ℝ` structure on `GaugeSpace` over the Minkowski norm `gauge K`. -/
noncomputable instance : NormedSpace ℝ (GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR) where
  norm_smul_le c x := by
    change gauge K (c • x.val) ≤ ‖c‖ * gauge K x.val
    exact ((isNormFun_gauge hconv hsymm hr hR hrK hKR).smul c x.val).le.trans_eq
      (by simp [Real.norm_eq_abs])

theorem norm_toGauge (x : X) :
    ‖(toGauge x : GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR)‖ = gauge K x := rfl

@[simp]
theorem norm_ofGauge (x : GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR) :
    ‖x‖ = gauge K x.val := rfl

/-- Exact Minkowski functional formula (`line 387`): `‖toGauge x‖ = inf {λ > 0 | x ∈ λ • K}`. -/
theorem norm_toGauge_eq_sInf (x : X) :
    ‖(toGauge x : GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR)‖ =
      sInf {c : ℝ | 0 < c ∧ x ∈ c • K} := rfl

/-- Remark (`line 387`): `K` constitutes the unit open ball of `‖·‖_K` on `GaugeSpace`. -/
theorem ball_one_eq_image :
    ball (0 : GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR) 1 = toGauge '' K := by
  have hzero : (0 : X) ∈ K := hrK (mem_ball_self hr)
  have heq : {x : X | gauge K x < 1} = K :=
    setOfPred_gauge_lt_one_eq_self_of_isOpen hconv hzero hopen
  ext y
  simp only [mem_ball, dist_zero_right, norm_ofGauge, Set.mem_image]
  constructor
  · intro hy
    refine ⟨y.val, ?_, toGauge_ofGauge y⟩
    have : y.val ∈ {x : X | gauge K x < 1} := hy
    rwa [heq] at this
  · rintro ⟨x, hx, rfl⟩
    have : x ∈ {z : X | gauge K z < 1} := heq.symm ▸ hx
    exact this

/-- Remark (`line 387`): `GaugeSpace` is linearly homeomorphic to `(X, ‖·‖)` via the identity map,
establishing topological equivalence of the Minkowski norm `‖·‖_K` and `‖·‖`. -/
noncomputable def gaugeContinuousLinearEquiv :
    X ≃L[ℝ] GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR :=
  let leq : X ≃ₗ[ℝ] GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR :=
    { toFun := toGauge
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := ofGauge
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let fwd : X →L[ℝ] GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR :=
    leq.toLinearMap.mkContinuous r⁻¹ fun x ↦ by
      change gauge K x ≤ r⁻¹ * ‖x‖
      rw [inv_mul_eq_div]
      exact (gauge_two_sided_bounds hr hR hrK hKR x).2
  let bwd : GaugeSpace K hconv hsymm hopen r R hr hR hrK hKR →L[ℝ] X :=
    leq.symm.toLinearMap.mkContinuous R fun y ↦ by
      change ‖y.val‖ ≤ R * gauge K y.val
      rw [← div_le_iff₀' hR]
      exact (gauge_two_sided_bounds hr hR hrK hKR y.val).1
  ContinuousLinearEquiv.mk leq fwd.continuous bwd.continuous

end Instances

end GaugeSpace

/-- Non-Euclidean intended-domain witness for Remark (`line 387`): the open ellipsoid
`{(x₀, x₁) ∈ ℝ² | (x₀ / 2)² + x₁² < 1}` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def openEllipsoidTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0 / 2) ^ 2 + x 1 ^ 2 < 1}

/-- Definitional expansion of `openEllipsoidTwo`. -/
theorem openEllipsoidTwo_def :
    openEllipsoidTwo = {x : EuclideanSpace ℝ (Fin 2) | (x 0 / 2) ^ 2 + x 1 ^ 2 < 1} := rfl

/-- `openEllipsoidTwo` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_openEllipsoidTwo : IsOpen openEllipsoidTwo := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 / 2) ^ 2 + x 1 ^ 2) := by
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact ((hc0.div_const 2).pow 2).add (hc1.pow 2)
  exact isOpen_Iio.preimage hcont

/-- `openEllipsoidTwo` is origin-symmetric (`-K = K`). -/
theorem symm_openEllipsoidTwo : ∀ x ∈ openEllipsoidTwo, -x ∈ openEllipsoidTwo := by
  intro x hx
  change ((-x) 0 / 2) ^ 2 + (-x) 1 ^ 2 < 1
  change (x 0 / 2) ^ 2 + x 1 ^ 2 < 1 at hx
  simpa [neg_div] using hx

/-- `openEllipsoidTwo` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_openEllipsoidTwo : Convex ℝ openEllipsoidTwo := by
  rw [convex_iff_forall_mem_Icc]
  intro x hx y hy t ht
  change ((t • x + (1 - t) • y) 0 / 2) ^ 2 + (t • x + (1 - t) • y) 1 ^ 2 < 1
  change (x 0 / 2) ^ 2 + x 1 ^ 2 < 1 at hx
  change (y 0 / 2) ^ 2 + y 1 ^ 2 < 1 at hy
  have hquad : ∀ a b : ℝ, (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := fun a b ↦ by
    have hdiff : t * a ^ 2 + (1 - t) * b ^ 2 - (t * a + (1 - t) * b) ^ 2 =
        t * (1 - t) * (a - b) ^ 2 := by ring
    have hnn : 0 ≤ t * (1 - t) * (a - b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)
    linarith
  have h0 := hquad (x 0 / 2) (y 0 / 2)
  have h1 := hquad (x 1) (y 1)
  have hsum : t * ((x 0 / 2) ^ 2 + x 1 ^ 2) + (1 - t) * ((y 0 / 2) ^ 2 + y 1 ^ 2) < 1 := by
    have hnonneg_sub : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hy
    · have hlt1 : t * ((x 0 / 2) ^ 2 + x 1 ^ 2) < t * 1 := mul_lt_mul_of_pos_left hx ht0
      have hle2 : (1 - t) * ((y 0 / 2) ^ 2 + y 1 ^ 2) ≤ (1 - t) * 1 :=
        mul_le_mul_of_nonneg_left hy.le hnonneg_sub
      linarith
  calc ((t • x + (1 - t) • y) 0 / 2) ^ 2 + (t • x + (1 - t) • y) 1 ^ 2
      = (t * (x 0 / 2) + (1 - t) * (y 0 / 2)) ^ 2 + (t * x 1 + (1 - t) * y 1) ^ 2 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    _ ≤ (t * (x 0 / 2) ^ 2 + (1 - t) * (y 0 / 2) ^ 2) +
          (t * x 1 ^ 2 + (1 - t) * y 1 ^ 2) := add_le_add h0 h1
    _ = t * ((x 0 / 2) ^ 2 + x 1 ^ 2) + (1 - t) * ((y 0 / 2) ^ 2 + y 1 ^ 2) := by ring
    _ < 1 := hsum

/-- The open Euclidean unit ball is contained in `openEllipsoidTwo`. -/
theorem ball_one_subset_openEllipsoidTwo :
    ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ openEllipsoidTwo := by
  intro x hx
  rw [mem_ball_zero_iff] at hx
  have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  change (x 0 / 2) ^ 2 + x 1 ^ 2 < 1
  nlinarith [sq_nonneg (x 0)]

/-- `openEllipsoidTwo` is contained in the open Euclidean ball of radius `2`. -/
theorem openEllipsoidTwo_subset_ball_two :
    openEllipsoidTwo ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  intro x hx
  change (x 0 / 2) ^ 2 + x 1 ^ 2 < 1 at hx
  rw [mem_ball_zero_iff]
  have hsq : ‖x‖ ^ 2 < 4 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 1)]
  nlinarith [norm_nonneg x]

/-- Concrete non-degenerate `GaugeSpace` and `ContinuousLinearEquiv` instantiation on
`openEllipsoidTwo`, confirming `gauge openEllipsoidTwo ≠ norm`. -/
theorem gauge_openEllipsoidTwo_ne_norm :
    let E := GaugeSpace openEllipsoidTwo convex_openEllipsoidTwo symm_openEllipsoidTwo
      isOpen_openEllipsoidTwo 1 2 zero_lt_one zero_lt_two
      ball_one_subset_openEllipsoidTwo openEllipsoidTwo_subset_ball_two
    (∃ _ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E, True) ∧
      gauge openEllipsoidTwo ≠ (norm : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  refine ⟨⟨GaugeSpace.gaugeContinuousLinearEquiv, trivial⟩, fun heq ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hnorm : ‖x‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp [x]
  have hmem : x ∈ (3 / 4 : ℝ) • openEllipsoidTwo := by
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num)]
    change (((3 / 4 : ℝ)⁻¹ • x) 0 / 2) ^ 2 + ((3 / 4 : ℝ)⁻¹ • x) 1 ^ 2 < 1
    simp [x]
    norm_num
  have hle : gauge openEllipsoidTwo x ≤ 3 / 4 := gauge_le_of_mem (by norm_num) hmem
  have hgx : gauge openEllipsoidTwo x = ‖x‖ := congrFun heq x
  linarith

end GaugeNormEquivalence

end Papers.arxiv_1203_4579

