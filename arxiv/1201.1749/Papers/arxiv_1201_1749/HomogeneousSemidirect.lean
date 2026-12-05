module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Operator Covariant
   Transform and Local Principle", arXiv:1201.1749 (v1), https://arxiv.org/abs/1201.1749, DOI:
   https://doi.org/10.1088/1751-8113/45/24/244022. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1749.HomogeneousSemidirectDefs

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Affine Group Isomorphism, `r`-Self-Covering Sets, and Simonenko Symbols

Continuation of Section 3 (`\label{sec:affine-group-local}`, lines 390–531 and 600–608) of
Vladimir V. Kisil, *Operator Covariant Transform and Local Principle* (`arXiv:1201.1749v1`):
the explicit identification of `HomogeneousSemidirect (Multiplicative (Fin 1 → ℝ))` with `AxPlusB`,
the `r`-self-covering property with general quasi-ball and sharp Euclidean `2`-self-covering
theorems, and the Simonenko presymbols and symbol via covariant transform of `fiducialProj`.

## Main declarations

* `Papers.«arxiv-1201.1749».HomogeneousLocalization.axPlusBMulEquiv`: group isomorphism
  `HomogeneousSemidirect (Multiplicative (Fin 1 → ℝ)) ≃* AxPlusB` (`\label{ex:ax+b-appear}`).
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.IsSelfCovering`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.isSelfCovering_closedHomBall`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.isSelfCovering_euclidClosedUnitBall`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.two_le_of_isSelfCovering_euclid`:
  `r`-self-covering predicate, general homogeneous quasi-ball covering, and sharp Euclidean `r = 2`
  theorem.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.fiducialProj`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.simonenkoPresymbol`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.altSimonenkoPresymbol`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.simonenkoSymbol`:
  Simonenko presymbols and symbol, covariant-transform intertwining, and essential-norm
  equivalence.

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:affine-group-local}`):
  Example `\label{ex:ax+b-appear}` item (1) (lines 393–402), `r`-self-covering definition and
  Euclidean unit-ball optimality (lines 444–452), Eq. `\label{eq:fiducial}` (lines 492–508),
  Eq. `\label{eq:alt-presymbol}` (lines 512–523), and Simonenko symbol (lines 600–608).
  See `KisilHeisenberg.lean` for `KisilHeisenberg` and Korányi `3`-self-covering, and
  `HomogeneousSemidirectErrata.lean` for Section 3 representation and presymbol errata.

## Formalization notes

None in this module (see `Papers/arxiv-1201.1749/HomogeneousSemidirectErrata.lean`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_1201_1749.HomogeneousLocalization

open CovariantTransform SimonenkoLocal

/-! ### 1. The `ax + b` isomorphism (`\label{ex:ax+b-appear}` item 1) -/

section AffineExample

/-- Explicit group isomorphism `HomogeneousSemidirect (Multiplicative (Fin 1 → ℝ)) ≃* AxPlusB`. -/
noncomputable def axPlusBMulEquiv :
    HomogeneousSemidirect (Multiplicative (Fin 1 → ℝ)) ≃* AxPlusB where
  toFun h := AxPlusB.mk h.fst (Multiplicative.toAdd h.snd 0)
  invFun p := ⟨p.fst, Multiplicative.ofAdd (fun _ ↦ p.snd)⟩
  left_inv h := HomogeneousSemidirect.ext rfl <| by
    apply Multiplicative.toAdd.injective; ext i; fin_cases i; rfl
  right_inv _ := AxPlusB.ext rfl rfl
  map_mul' h₁ h₂ := AxPlusB.ext rfl <| by
    change Multiplicative.toAdd (h₁ * h₂).snd 0 =
      h₁.fst.val * Multiplicative.toAdd h₂.snd 0 + Multiplicative.toAdd h₁.snd 0
    simp only [HomogeneousSemidirect.mul_snd, toAdd_mul, Pi.add_apply]
    have hd : HomogeneousGroup.dilation h₁.fst.val h₂.snd =
        Multiplicative.ofAdd (fun i ↦ h₁.fst.val * Multiplicative.toAdd h₂.snd i) := by
      apply HomogeneousGroup.coords.injective; ext i; rw [HomogeneousGroup.coords_dilation]
      change h₁.fst.val ^ (1 : ℝ) * Multiplicative.toAdd h₂.snd i = _; rw [Real.rpow_one]; rfl
    rw [hd, toAdd_ofAdd, add_comm]

theorem axPlusBMulEquiv_def (h : HomogeneousSemidirect (Multiplicative (Fin 1 → ℝ))) :
    axPlusBMulEquiv h = AxPlusB.mk h.fst (Multiplicative.toAdd h.snd 0) := rfl

@[simp, grind =] theorem axPlusBMulEquiv_apply
    (h : HomogeneousSemidirect (Multiplicative (Fin 1 → ℝ))) :
    axPlusBMulEquiv h = AxPlusB.mk h.fst (Multiplicative.toAdd h.snd 0) := rfl

@[simp, grind =] theorem axPlusBMulEquiv_symm_apply (p : AxPlusB) :
    axPlusBMulEquiv.symm p = ⟨p.fst, Multiplicative.ofAdd (fun _ ↦ p.snd)⟩ := rfl

end AffineExample

/-! ### 2. `r`-self-covering sets (lines 444–452) -/

section SelfCovering

section GeneralSelfCovering

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- A set `F_e ⊆ G` is `r`-self-covering if `r > 0` and whenever two left translates
`g₁ * F_e` and `g₂ * F_e` intersect, their union is contained in `(r, g) • F_e` for some
`g : G`. -/
def IsSelfCovering (F_e : Set G) (r : ℝ) : Prop :=
  ∃ hr : 0 < r, ∀ g₁ g₂ : G,
    ((fun x ↦ g₁ * x) '' F_e ∩ (fun x ↦ g₂ * x) '' F_e).Nonempty →
      ∃ g : G, (fun x ↦ g₁ * x) '' F_e ∪ (fun x ↦ g₂ * x) '' F_e ⊆
        (⟨⟨r, hr⟩, g⟩ : HomogeneousSemidirect G) • F_e

theorem isSelfCovering_def (F_e : Set G) (r : ℝ) :
    IsSelfCovering F_e r ↔ ∃ hr : 0 < r, ∀ g₁ g₂ : G,
      ((fun x ↦ g₁ * x) '' F_e ∩ (fun x ↦ g₂ * x) '' F_e).Nonempty →
        ∃ g : G, (fun x ↦ g₁ * x) '' F_e ∪ (fun x ↦ g₂ * x) '' F_e ⊆
          (⟨⟨r, hr⟩, g⟩ : HomogeneousSemidirect G) • F_e := Iff.rfl

theorem isSelfCovering_iff_act (F_e : Set G) (r : ℝ) :
    IsSelfCovering F_e r ↔ ∃ hr : 0 < r, ∀ g₁ g₂ : G,
      ((⟨1, g₁⟩ : HomogeneousSemidirect G) • F_e ∩
          (⟨1, g₂⟩ : HomogeneousSemidirect G) • F_e).Nonempty →
        ∃ g : G, (⟨1, g₁⟩ : HomogeneousSemidirect G) • F_e ∪
            (⟨1, g₂⟩ : HomogeneousSemidirect G) • F_e ⊆
          (⟨⟨r, hr⟩, g⟩ : HomogeneousSemidirect G) • F_e := by
  simp only [isSelfCovering_def, HomogeneousSemidirect.act_one_fst_set]

/-- Scaling invariance of the self-covering property at scale `t > 0`. -/
theorem isSelfCovering_dilate {F_e : Set G} {r t : ℝ} (hr_sc : IsSelfCovering F_e r)
    (ht : 0 < t) (h₁ h₂ : G)
    (hne : ((⟨⟨t, ht⟩, h₁⟩ : HomogeneousSemidirect G) • F_e ∩
      (⟨⟨t, ht⟩, h₂⟩ : HomogeneousSemidirect G) • F_e).Nonempty) :
    ∃ (hr : 0 < r) (h : G),
      (⟨⟨t, ht⟩, h₁⟩ : HomogeneousSemidirect G) • F_e ∪
          (⟨⟨t, ht⟩, h₂⟩ : HomogeneousSemidirect G) • F_e ⊆
        (⟨⟨r * t, mul_pos hr ht⟩, h⟩ : HomogeneousSemidirect G) • F_e := by
  obtain ⟨hr, hsc⟩ := hr_sc
  have him_eq : ∀ (u : G) (s : Set G), (⟨⟨t, ht⟩, u⟩ : HomogeneousSemidirect G) • s =
      HomogeneousGroup.dilation t '' ((fun x ↦ HomogeneousGroup.dilation t⁻¹ u * x) '' s) := by
    intro u s; ext y; constructor
    · rintro ⟨x, hx, rfl⟩; refine ⟨HomogeneousGroup.dilation t⁻¹ u * x, ⟨x, hx, rfl⟩, ?_⟩
      change HomogeneousGroup.dilation t (HomogeneousGroup.dilation t⁻¹ u * x) =
        u * HomogeneousGroup.dilation t x
      rw [HomogeneousGroup.dilation_mul ht, HomogeneousGroup.dilation_dilation_inv ht]
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩; refine ⟨x, hx, ?_⟩
      change u * HomogeneousGroup.dilation t x =
        HomogeneousGroup.dilation t (HomogeneousGroup.dilation t⁻¹ u * x)
      rw [HomogeneousGroup.dilation_mul ht, HomogeneousGroup.dilation_dilation_inv ht]
  obtain ⟨z, hz1, hz2⟩ := hne; rw [him_eq] at hz1 hz2
  obtain ⟨w₁, hw₁, rfl⟩ := hz1; obtain ⟨w₂, hw₂, hw_eq⟩ := hz2
  obtain ⟨g, hg⟩ := hsc (HomogeneousGroup.dilation t⁻¹ h₁) (HomogeneousGroup.dilation t⁻¹ h₂)
    ⟨w₁, hw₁, (HomogeneousGroup.dilationHomeomorph t ht).injective hw_eq ▸ hw₂⟩
  refine ⟨hr, HomogeneousGroup.dilation t g, fun y hy ↦ ?_⟩
  have hy' : y ∈ HomogeneousGroup.dilation t ''
      ((fun x ↦ HomogeneousGroup.dilation t⁻¹ h₁ * x) '' F_e ∪
        (fun x ↦ HomogeneousGroup.dilation t⁻¹ h₂ * x) '' F_e) := by
    rcases hy with hy1 | hy2 <;> rw [him_eq] at *
    · obtain ⟨w, hw, rfl⟩ := hy1; exact ⟨w, Or.inl hw, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := hy2; exact ⟨w, Or.inr hw, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hy'; obtain ⟨x, hx, hwx⟩ := hg hw; refine ⟨x, hx, ?_⟩
  change HomogeneousGroup.dilation t g * HomogeneousGroup.dilation (r * t) x =
    HomogeneousGroup.dilation t w
  rw [← hwx]
  change HomogeneousGroup.dilation t g * HomogeneousGroup.dilation (r * t) x =
    HomogeneousGroup.dilation t (g * HomogeneousGroup.dilation r x)
  rw [HomogeneousGroup.dilation_mul ht, HomogeneousGroup.dilation_dilation ht hr, mul_comm t r]

/-- In any homogeneous group `G` with quasi-triangle constant `C`, the closed unit `homNorm`-ball
is `C * (1 + 2 * C)`-self-covering. -/
theorem isSelfCovering_closedHomBall :
    IsSelfCovering {x : G | HomogeneousGroup.homNorm x ≤ 1}
      (HomogeneousGroup.quasiTriangleConst G *
        (1 + 2 * HomogeneousGroup.quasiTriangleConst G)) := by
  let C := HomogeneousGroup.quasiTriangleConst G
  have hC : 1 ≤ C := HomogeneousGroup.one_le_quasiTriangleConst
  have hr : 0 < C * (1 + 2 * C) := by positivity
  refine ⟨hr, fun g₁ g₂ ⟨z, hz1, hz2⟩ ↦ ⟨g₁, ?_⟩⟩
  have h1 : HomogeneousGroup.homDist g₁ z ≤ 1 := by
    obtain ⟨x, hx, rfl⟩ := hz1; simpa [HomogeneousGroup.homDist_def] using hx
  have h2 : HomogeneousGroup.homDist z g₂ ≤ 1 := by
    obtain ⟨x, hx, rfl⟩ := hz2; rw [HomogeneousGroup.homDist_symm]
    simpa [HomogeneousGroup.homDist_def] using hx
  have hg12 : HomogeneousGroup.homDist g₁ g₂ ≤ 2 * C := by
    have htri := HomogeneousGroup.homDist_triangle g₁ z g₂
    change HomogeneousGroup.homDist g₁ g₂ ≤
      C * (HomogeneousGroup.homDist g₁ z + HomogeneousGroup.homDist z g₂) at htri; nlinarith
  intro y hy
  have hy_le : HomogeneousGroup.homDist g₁ y ≤ C * (1 + 2 * C) := by
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · have hx' : HomogeneousGroup.homNorm x ≤ 1 := hx
      rw [HomogeneousGroup.homDist_def, inv_mul_cancel_left]; nlinarith
    · have hx' : HomogeneousGroup.homDist g₂ (g₂ * x) ≤ 1 := by
        simpa [HomogeneousGroup.homDist_def] using hx
      have htri := HomogeneousGroup.homDist_triangle g₁ g₂ (g₂ * x)
      change HomogeneousGroup.homDist g₁ (g₂ * x) ≤
        C * (HomogeneousGroup.homDist g₁ g₂ + HomogeneousGroup.homDist g₂ (g₂ * x)) at htri
      nlinarith
  refine ⟨HomogeneousGroup.dilation (C * (1 + 2 * C))⁻¹ (g₁⁻¹ * y), ?_, ?_⟩
  · change HomogeneousGroup.homNorm (HomogeneousGroup.dilation _ (g₁⁻¹ * y)) ≤ 1
    rw [HomogeneousGroup.homNorm_dilation (inv_pos.mpr hr).le, inv_mul_le_iff₀ hr, mul_one]
    exact hy_le
  · change g₁ * HomogeneousGroup.dilation _ (HomogeneousGroup.dilation _ (g₁⁻¹ * y)) = y
    rw [HomogeneousGroup.dilation_dilation_inv hr, mul_inv_cancel_left]

/-- The closed unit `homNorm`-ball contains a neighborhood of `1` in `G`. -/
theorem closedHomBall_mem_nhds_one : {x : G | HomogeneousGroup.homNorm x ≤ 1} ∈ 𝓝 (1 : G) :=
  Filter.mem_of_superset
    ((HomogeneousGroup.isOpen_homBall 1 1).mem_nhds
      (HomogeneousGroup.mem_homBall_self 1 zero_lt_one))
    fun _ hx ↦ (by simpa [HomogeneousGroup.homBall_def, HomogeneousGroup.homDist_one_left]
      using hx : HomogeneousGroup.homNorm _ < 1).le

end GeneralSelfCovering

section EuclideanSelfCovering

/-- The closed Euclidean unit ball `{x | ∑ i, (Multiplicative.toAdd x i)^2 ≤ 1}` in
`Multiplicative (Fin d → ℝ)`. -/
def euclidClosedUnitBall (d : ℕ) : Set (Multiplicative (Fin d → ℝ)) :=
  {x : Multiplicative (Fin d → ℝ) | ∑ i : Fin d, (Multiplicative.toAdd x i) ^ 2 ≤ 1}

theorem euclidClosedUnitBall_def (d : ℕ) :
    euclidClosedUnitBall d =
      {x : Multiplicative (Fin d → ℝ) | ∑ i : Fin d, (Multiplicative.toAdd x i) ^ 2 ≤ 1} := rfl

private theorem mem_euclidClosedUnitBall_iff {d : ℕ} (x : Multiplicative (Fin d → ℝ)) :
    x ∈ euclidClosedUnitBall d ↔ ‖WithLp.toLp 2 (Multiplicative.toAdd x)‖ ≤ 1 := by
  have hsq : ‖WithLp.toLp 2 (Multiplicative.toAdd x)‖ ^ 2 =
      ∑ i : Fin d, (Multiplicative.toAdd x i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [euclidClosedUnitBall_def, Set.mem_ofPred_eq, ← hsq]
  constructor <;> intro h <;> nlinarith [norm_nonneg (WithLp.toLp 2 (Multiplicative.toAdd x))]

/-- `euclidClosedUnitBall d` is compact in `Multiplicative (Fin d → ℝ)`. -/
theorem isCompact_euclidClosedUnitBall (d : ℕ) : IsCompact (euclidClosedUnitBall d) := by
  let f : EuclideanSpace ℝ (Fin d) → Multiplicative (Fin d → ℝ) :=
    fun v ↦ Multiplicative.ofAdd (WithLp.ofLp v)
  have him : f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 = euclidClosedUnitBall d := by
    ext x; constructor
    · rintro ⟨v, hv, rfl⟩; rw [mem_euclidClosedUnitBall_iff]
      simpa [f, Metric.mem_closedBall, dist_zero_right] using hv
    · intro hx; refine ⟨WithLp.toLp 2 (Multiplicative.toAdd x), ?_, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using (mem_euclidClosedUnitBall_iff x).mp hx
  rw [← him]; exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))

/-- `euclidClosedUnitBall d` contains a neighborhood of `1`. -/
theorem euclidClosedUnitBall_mem_nhds_one (d : ℕ) :
    euclidClosedUnitBall d ∈ 𝓝 (1 : Multiplicative (Fin d → ℝ)) := by
  let U : Set (Multiplicative (Fin d → ℝ)) :=
    {x : Multiplicative (Fin d → ℝ) | ∑ i : Fin d, (Multiplicative.toAdd x i) ^ 2 < 1}
  have hU_open : IsOpen U := isOpen_lt
    (by fun_prop : Continuous fun x : Multiplicative (Fin d → ℝ) ↦
      ∑ i : Fin d, (Multiplicative.toAdd x i) ^ 2) continuous_const
  exact Filter.mem_of_superset (hU_open.mem_nhds (by simp [U])) fun x hx ↦
    (le_of_lt (show ∑ i : Fin d, (Multiplicative.toAdd x i) ^ 2 < 1 from hx) :
      x ∈ euclidClosedUnitBall d)

private theorem smul_euclid_eq {d : ℕ} (r : PosReal) (g x : Multiplicative (Fin d → ℝ)) :
    Multiplicative.toAdd ((⟨r, g⟩ : HomogeneousSemidirect (Multiplicative (Fin d → ℝ))) • x) =
      Multiplicative.toAdd g + r.val • Multiplicative.toAdd x := by
  ext i; have hd := HomogeneousGroup.coords_dilation r.val x i
  change r.val ^ (1 : ℝ) * Multiplicative.toAdd x i = _ at hd; rw [Real.rpow_one] at hd
  change Multiplicative.toAdd (g * HomogeneousGroup.dilation r.val x) i =
    Multiplicative.toAdd g i + r.val * Multiplicative.toAdd x i
  rw [toAdd_mul, Pi.add_apply]; exact congrArg (Multiplicative.toAdd g i + ·) hd.symm

/-- The closed Euclidean unit ball in `Multiplicative (Fin d → ℝ)` is `2`-self-covering. -/
theorem isSelfCovering_euclidClosedUnitBall (d : ℕ) :
    IsSelfCovering (euclidClosedUnitBall d) 2 := by
  refine ⟨two_pos, fun g₁ g₂ ⟨z, hz1, hz2⟩ ↦ ?_⟩
  let toE : Multiplicative (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 (Multiplicative.toAdd x)
  obtain ⟨u₁, hu₁, rfl⟩ := hz1; obtain ⟨u₂, hu₂, hzu⟩ := hz2
  have hu₁' : ‖toE u₁‖ ≤ 1 := (mem_euclidClosedUnitBall_iff u₁).mp hu₁
  have hu₂' : ‖toE u₂‖ ≤ 1 := (mem_euclidClosedUnitBall_iff u₂).mp hu₂
  have hdiff_le : ‖toE g₁ - toE g₂‖ ≤ 2 := by
    have hdiff : toE g₁ - toE g₂ = toE u₂ - toE u₁ := by
      have hadd := congrArg Multiplicative.toAdd hzu.symm
      rw [toAdd_mul, toAdd_mul] at hadd; ext i; have hi := congrFun hadd i
      simp only [Pi.add_apply] at hi
      change Multiplicative.toAdd g₁ i - Multiplicative.toAdd g₂ i =
        Multiplicative.toAdd u₂ i - Multiplicative.toAdd u₁ i; linarith
    rw [hdiff]; exact (norm_sub_le _ _).trans (by linarith)
  let g : Multiplicative (Fin d → ℝ) :=
    Multiplicative.ofAdd ((1 / 2 : ℝ) • (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂))
  have hstep : ∀ a b u : Multiplicative (Fin d → ℝ),
      ‖toE a - toE b‖ ≤ 2 → u ∈ euclidClosedUnitBall d →
      Multiplicative.toAdd g = (1 / 2 : ℝ) • (Multiplicative.toAdd a + Multiplicative.toAdd b) →
      a * u ∈ (⟨⟨2, two_pos⟩, g⟩ : HomogeneousSemidirect _) • euclidClosedUnitBall d := by
    intro a b u hab hu hg_eq
    have hu' : ‖toE u‖ ≤ 1 := (mem_euclidClosedUnitBall_iff u).mp hu
    let w : Multiplicative (Fin d → ℝ) := Multiplicative.ofAdd
      ((1 / 4 : ℝ) • (Multiplicative.toAdd a - Multiplicative.toAdd b) +
        (1 / 2 : ℝ) • Multiplicative.toAdd u)
    refine ⟨w, (mem_euclidClosedUnitBall_iff w).mpr ?_, ?_⟩
    · change ‖toE w‖ ≤ 1
      have hwE : toE w = (1 / 4 : ℝ) • (toE a - toE b) + (1 / 2 : ℝ) • toE u := rfl
      rw [hwE]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
        Real.norm_of_nonneg (by norm_num)]; linarith
    · apply Multiplicative.toAdd.injective; rw [smul_euclid_eq ⟨2, two_pos⟩ g w, hg_eq]; ext i
      simp only [w, toAdd_mul, toAdd_ofAdd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply]; ring
  refine ⟨g, fun y hy ↦ ?_⟩; rcases hy with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · exact hstep g₁ g₂ u hdiff_le hu rfl
  · exact hstep g₂ g₁ u (by rw [norm_sub_rev]; exact hdiff_le) hu (by simp [g, add_comm])

/-- Sharpness of the `2`-self-covering constant: any bounded subset of
`Multiplicative (Fin d → ℝ)` containing at least two distinct points satisfies `2 ≤ r` whenever
it is `r`-self-covering. -/
theorem two_le_of_isSelfCovering_euclid {d : ℕ} {F_e : Set (Multiplicative (Fin d → ℝ))}
    (hb : Bornology.IsBounded (Multiplicative.toAdd '' F_e))
    (hnt : ∃ a ∈ F_e, ∃ b ∈ F_e, a ≠ b) {r : ℝ} (hr : IsSelfCovering F_e r) : 2 ≤ r := by
  obtain ⟨hr_pos, hsc⟩ := hr; obtain ⟨a, ha, b, hb', hab⟩ := hnt
  have hex_coord : ∃ i₀ : Fin d, Multiplicative.toAdd a i₀ ≠ Multiplicative.toAdd b i₀ := by
    by_contra h; push Not at h; exact hab (Multiplicative.toAdd.injective (funext h))
  obtain ⟨i₀, hi₀⟩ := hex_coord
  let I : Set ℝ := (fun x : Multiplicative (Fin d → ℝ) ↦ Multiplicative.toAdd x i₀) '' F_e
  have hI_ne : I.Nonempty := ⟨Multiplicative.toAdd a i₀, a, ha, rfl⟩
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hI_above : BddAbove I := ⟨R, by
    rintro _ ⟨x, hx, rfl⟩; have hxR := hR (Multiplicative.toAdd x) ⟨x, hx, rfl⟩
    exact (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (Multiplicative.toAdd x) i₀).trans hxR)⟩
  have hI_below : BddBelow I := ⟨-R, by
    rintro _ ⟨x, hx, rfl⟩; have hxR := hR (Multiplicative.toAdd x) ⟨x, hx, rfl⟩
    have habs : |Multiplicative.toAdd x i₀| ≤ R :=
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (Multiplicative.toAdd x) i₀).trans hxR
    linarith [neg_abs_le (Multiplicative.toAdd x i₀)]⟩
  let m := sInf I; let M := sSup I; let D := M - m
  have hm_le_a : m ≤ Multiplicative.toAdd a i₀ := csInf_le hI_below ⟨a, ha, rfl⟩
  have ha_le_M : Multiplicative.toAdd a i₀ ≤ M := le_csSup hI_above ⟨a, ha, rfl⟩
  have hm_le_b : m ≤ Multiplicative.toAdd b i₀ := csInf_le hI_below ⟨b, hb', rfl⟩
  have hb_le_M : Multiplicative.toAdd b i₀ ≤ M := le_csSup hI_above ⟨b, hb', rfl⟩
  have hD_pos : 0 < D := by rcases lt_or_gt_of_ne hi₀ with hlt | hgt <;> dsimp [D] <;> linarith
  by_contra hlt2; push Not at hlt2
  let ε : ℝ := (2 - r) * D / 5
  have hε_pos : 0 < ε := div_pos (mul_pos (sub_pos.mpr hlt2) hD_pos) (by norm_num)
  obtain ⟨_, ⟨p, hp, rfl⟩, hpy⟩ := exists_lt_of_csInf_lt hI_ne (lt_add_of_pos_right m hε_pos)
  obtain ⟨_, ⟨q, hq, rfl⟩, hqy⟩ := exists_lt_of_lt_csSup hI_ne (sub_lt_self M hε_pos)
  let g₂ : Multiplicative (Fin d → ℝ) :=
    Multiplicative.ofAdd (Multiplicative.toAdd q - Multiplicative.toAdd p)
  obtain ⟨g, hg⟩ := hsc 1 g₂ ⟨q, ⟨q, hq, one_mul q⟩, p, hp, by
    apply Multiplicative.toAdd.injective; simp [g₂]⟩
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := hg (Or.inl ⟨p, hp, one_mul p⟩)
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := hg (Or.inr ⟨q, hq, rfl⟩)
  have hx₁_i : Multiplicative.toAdd g i₀ + r * Multiplicative.toAdd x₁ i₀ =
      Multiplicative.toAdd p i₀ := by
    have := congrFun (congrArg Multiplicative.toAdd hx₁_eq) i₀
    rw [smul_euclid_eq ⟨r, hr_pos⟩ g x₁] at this; simpa using this
  have hx₂_i : Multiplicative.toAdd g i₀ + r * Multiplicative.toAdd x₂ i₀ =
      2 * Multiplicative.toAdd q i₀ - Multiplicative.toAdd p i₀ := by
    have := congrFun (congrArg Multiplicative.toAdd hx₂_eq) i₀
    rw [smul_euclid_eq ⟨r, hr_pos⟩ g x₂, toAdd_mul] at this
    simp only [g₂, toAdd_ofAdd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hm_x1 : m ≤ Multiplicative.toAdd x₁ i₀ := csInf_le hI_below ⟨x₁, hx₁, rfl⟩
  have hx2_M : Multiplicative.toAdd x₂ i₀ ≤ M := le_csSup hI_above ⟨x₂, hx₂, rfl⟩
  have hdiff_rhs : r * (Multiplicative.toAdd x₂ i₀ - Multiplicative.toAdd x₁ i₀) ≤ r * D :=
    mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
  have heps : 4 * ε = (4 / 5 : ℝ) * ((2 - r) * D) := by dsimp [ε]; ring
  linarith [mul_pos (sub_pos.mpr hlt2) hD_pos]

/-- Specialization of `two_le_of_isSelfCovering_euclid` to bounded subsets containing a
neighborhood of `1` on `Multiplicative (Fin d → ℝ)` with `0 < d`. -/
theorem two_le_of_isSelfCovering_euclid_of_nhds {d : ℕ} (hd : 0 < d)
    {F_e : Set (Multiplicative (Fin d → ℝ))}
    (hb : Bornology.IsBounded (Multiplicative.toAdd '' F_e))
    (hnhds : F_e ∈ 𝓝 (1 : Multiplicative (Fin d → ℝ)))
    {r : ℝ} (hr : IsSelfCovering F_e r) : 2 ≤ r := by
  have h1 : (1 : Multiplicative (Fin d → ℝ)) ∈ F_e := mem_of_mem_nhds hnhds
  let v : Fin d → ℝ := fun _ ↦ 1
  have hcont : Continuous fun t : ℝ ↦ (Multiplicative.ofAdd (t • v) : Multiplicative (Fin d → ℝ)) :=
    continuous_ofAdd.comp (continuous_id.smul continuous_const)
  have ht0 : Filter.Tendsto (fun t : ℝ ↦ (Multiplicative.ofAdd (t • v) :
      Multiplicative (Fin d → ℝ))) (𝓝 (0 : ℝ)) (𝓝 1) := by
    have h := hcont.continuousAt.tendsto (x := (0 : ℝ))
    simpa only [zero_smul, ofAdd_zero] using h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ht0.eventually hnhds)
  refine two_le_of_isSelfCovering_euclid hb ⟨1, h1, Multiplicative.ofAdd ((ε / 2) • v),
    hball (by simp [Metric.mem_ball, dist_zero_right, abs_of_pos hε, half_lt_self hε]), ?_⟩ hr
  intro hEq
  have h0 : ((ε / 2) • v) ⟨0, hd⟩ = (0 : Fin d → ℝ) ⟨0, hd⟩ :=
    congrFun (congrArg Multiplicative.toAdd hEq.symm) ⟨0, hd⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply, v] at h0
  linarith

end EuclideanSelfCovering

end SelfCovering

/-! ### 3. Simonenko presymbols `Ŝ_A`, `S̃_A` and Simonenko symbol `S_A` -/

section SimonenkoSymbols

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "LpG" => Lp E p (HomogeneousGroup.haarMeasure G)

/-- Fiducial operator `F(A) = P_{F_e} ∘L A ∘L P_{F_e}` (Eq. `\label{eq:fiducial}`, line 497). -/
noncomputable def fiducialProj (F_e : Set G) (hFe : MeasurableSet F_e) (A : LpG →L[𝕜] LpG) :
    LpG →L[𝕜] LpG :=
  (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 F_e hFe).comp
    (A.comp (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 F_e hFe))

theorem fiducialProj_def (F_e : Set G) (hFe : MeasurableSet F_e) (A : LpG →L[𝕜] LpG) :
    fiducialProj F_e hFe A =
      (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 F_e hFe).comp
        (A.comp (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 F_e hFe)) := rfl

/-- The **Simonenko presymbol** `Ŝ_A(h₁, h₂) = P_e ρ(h₁⁻¹) A ρ(h₂) P_e` (lines 499–507). -/
noncomputable def simonenkoPresymbol (F_e : Set G) (hFe : MeasurableSet F_e)
    (A : LpG →L[𝕜] LpG) (h₁ h₂ : HomogeneousSemidirect G) : LpG →L[𝕜] LpG :=
  (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 F_e hFe).comp
    ((doubleOpRep h₁⁻¹ h₂⁻¹ A).comp
      (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 F_e hFe))

theorem simonenkoPresymbol_def (F_e : Set G) (hFe : MeasurableSet F_e) (A : LpG →L[𝕜] LpG)
    (h₁ h₂ : HomogeneousSemidirect G) :
    simonenkoPresymbol F_e hFe A h₁ h₂ =
      (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 F_e hFe).comp
        ((doubleOpRep h₁⁻¹ h₂⁻¹ A).comp
          (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 F_e hFe)) := rfl

theorem simonenkoPresymbol_eq_sandwich (F_e : Set G) (hFe : MeasurableSet F_e)
    (A : LpG →L[𝕜] LpG) (h₁ h₂ : HomogeneousSemidirect G) :
    simonenkoPresymbol F_e hFe A h₁ h₂ =
      (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 F_e hFe).comp
        (((semidirectLpRep (𝕜 := 𝕜) h₁⁻¹).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (A.comp (semidirectLpRep (𝕜 := 𝕜) h₂).toContinuousLinearEquiv.toContinuousLinearMap)).comp
          (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 F_e hFe)) := by
  rw [simonenkoPresymbol_def, doubleOpRep_def, inv_inv]

/-- `simonenkoPresymbol` is the covariant transform of `fiducialProj F_e hFe` with respect to
`doubleOpRepPerm`. -/
theorem simonenkoPresymbol_eq_covariantTransform (F_e : Set G) (hFe : MeasurableSet F_e)
    (A : LpG →L[𝕜] LpG) :
    Function.uncurry (simonenkoPresymbol F_e hFe A) =
      covariantTransform (doubleOpRepPerm G 𝕜 E p) (fiducialProj F_e hFe) A := by
  ext ⟨h₁, h₂⟩ f; rfl

/-- Intertwining property of `simonenkoPresymbol` under `doubleOpRep`. -/
theorem simonenkoPresymbol_intertwine (F_e : Set G) (hFe : MeasurableSet F_e) (A : LpG →L[𝕜] LpG)
    (k₁ k₂ h₁ h₂ : HomogeneousSemidirect G) :
    simonenkoPresymbol F_e hFe (doubleOpRep k₁ k₂ A) h₁ h₂ =
      simonenkoPresymbol F_e hFe A (k₁⁻¹ * h₁) (k₂⁻¹ * h₂) := by
  have heval := congrFun (covariantTransform_intertwine (doubleOpRepPerm G 𝕜 E p)
    (fiducialProj F_e hFe) (k₁, k₂) A) (h₁, h₂)
  simpa only [← simonenkoPresymbol_eq_covariantTransform, doubleOpRepPerm_apply,
    leftRegularAction_apply, Function.uncurry_apply_pair, Prod.inv_mk, Prod.mk_mul_mk] using heval

/-- Alternative **Simonenko presymbol** `S̃_A(h₁, h₂) = P_{h₁ • F_e} A P_{h₂ • F_e}`
(Eq. `\label{eq:alt-presymbol}`, line 514). -/
noncomputable def altSimonenkoPresymbol (F_e : Set G) (hFe : MeasurableSet F_e)
    (A : LpG →L[𝕜] LpG) (h₁ h₂ : HomogeneousSemidirect G) : LpG →L[𝕜] LpG :=
  (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 (h₁ • F_e)
      (HomogeneousSemidirect.measurableSet_smul_set h₁ hFe)).comp
    (A.comp (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 (h₂ • F_e)
      (HomogeneousSemidirect.measurableSet_smul_set h₂ hFe)))

theorem altSimonenkoPresymbol_def (F_e : Set G) (hFe : MeasurableSet F_e) (A : LpG →L[𝕜] LpG)
    (h₁ h₂ : HomogeneousSemidirect G) :
    altSimonenkoPresymbol F_e hFe A h₁ h₂ =
      (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 (h₁ • F_e)
          (HomogeneousSemidirect.measurableSet_smul_set h₁ hFe)).comp
        (A.comp (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 (h₂ • F_e)
          (HomogeneousSemidirect.measurableSet_smul_set h₂ hFe))) := rfl

/-- Exact bridge: `Ŝ_A(h₁, h₂) = Π(h₁⁻¹, h₂⁻¹) S̃_A(h₁, h₂)`. -/
theorem simonenkoPresymbol_eq_doubleOpRep_alt (F_e : Set G) (hFe : MeasurableSet F_e)
    (A : LpG →L[𝕜] LpG) (h₁ h₂ : HomogeneousSemidirect G) :
    simonenkoPresymbol F_e hFe A h₁ h₂ =
      doubleOpRep h₁⁻¹ h₂⁻¹ (altSimonenkoPresymbol F_e hFe A h₁ h₂) := by
  rw [simonenkoPresymbol_eq_sandwich, altSimonenkoPresymbol_def, doubleOpRep_def, inv_inv]
  simp only [← ContinuousLinearMap.comp_assoc]
  rw [indicatorProjLp_comp_semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) h₁⁻¹ hFe,
    indicatorProjLp_congr (by rw [inv_inv] : (h₁⁻¹)⁻¹ • F_e = h₁ • F_e) _
      (HomogeneousSemidirect.measurableSet_smul_set h₁ hFe)]
  simp only [ContinuousLinearMap.comp_assoc]; congr 2
  rw [semidirectLpRep_comp_indicatorProjLp (𝕜 := 𝕜) (E := E) (p := p) h₂ hFe]

/-- Inverse bridge: `S̃_A(h₁, h₂) = Π(h₁, h₂) Ŝ_A(h₁, h₂)`. -/
theorem altSimonenkoPresymbol_eq_doubleOpRep (F_e : Set G) (hFe : MeasurableSet F_e)
    (A : LpG →L[𝕜] LpG) (h₁ h₂ : HomogeneousSemidirect G) :
    altSimonenkoPresymbol F_e hFe A h₁ h₂ =
      doubleOpRep h₁ h₂ (simonenkoPresymbol F_e hFe A h₁ h₂) := by
  rw [simonenkoPresymbol_eq_doubleOpRep_alt, ← doubleOpRep_mul, mul_inv_cancel, mul_inv_cancel,
    doubleOpRep_one_one]

/-- `Ŝ_A(h₁, h₂)` and `S̃_A(h₁, h₂)` have equal essential norm. -/
theorem essentialNorm_simonenkoPresymbol_eq_alt (F_e : Set G) (hFe : MeasurableSet F_e)
    (A : LpG →L[𝕜] LpG) (h₁ h₂ : HomogeneousSemidirect G) :
    (simonenkoPresymbol F_e hFe A h₁ h₂).essentialNorm =
      (altSimonenkoPresymbol F_e hFe A h₁ h₂).essentialNorm := by
  rw [simonenkoPresymbol_eq_doubleOpRep_alt, essentialNorm_doubleOpRep]

/-- `Ŝ_A(h₁, h₂)` is compact if and only if `S̃_A(h₁, h₂)` is compact. -/
theorem isCompactOperator_simonenkoPresymbol_iff_alt (F_e : Set G) (hFe : MeasurableSet F_e)
    (A : LpG →L[𝕜] LpG) (h₁ h₂ : HomogeneousSemidirect G) :
    IsCompactOperator (simonenkoPresymbol F_e hFe A h₁ h₂) ↔
      IsCompactOperator (altSimonenkoPresymbol F_e hFe A h₁ h₂) := by
  rw [simonenkoPresymbol_eq_doubleOpRep_alt, isCompactOperator_doubleOpRep_iff]

/-- The **Simonenko symbol** `S_A(h) = Ŝ_A(h, h) = P_e ρ(h⁻¹) A ρ(h) P_e` (lines 601–608). -/
noncomputable def simonenkoSymbol (F_e : Set G) (hFe : MeasurableSet F_e) (A : LpG →L[𝕜] LpG)
    (h : HomogeneousSemidirect G) : LpG →L[𝕜] LpG := simonenkoPresymbol F_e hFe A h h

theorem simonenkoSymbol_def (F_e : Set G) (hFe : MeasurableSet F_e) (A : LpG →L[𝕜] LpG)
    (h : HomogeneousSemidirect G) :
    simonenkoSymbol F_e hFe A h = simonenkoPresymbol F_e hFe A h h := rfl

/-- Intertwining property of `simonenkoSymbol` under diagonal `doubleOpRep k k`. -/
theorem simonenkoSymbol_intertwine (F_e : Set G) (hFe : MeasurableSet F_e) (A : LpG →L[𝕜] LpG)
    (k : HomogeneousSemidirect G) :
    simonenkoSymbol F_e hFe (doubleOpRep k k A) =
      leftRegularAction k (simonenkoSymbol F_e hFe A) := by
  funext h; exact simonenkoPresymbol_intertwine F_e hFe A k k h h

theorem simonenkoSymbol_eq_doubleOpRep_alt (F_e : Set G) (hFe : MeasurableSet F_e)
    (A : LpG →L[𝕜] LpG) (h : HomogeneousSemidirect G) :
    simonenkoSymbol F_e hFe A h = doubleOpRep h⁻¹ h⁻¹ (altSimonenkoPresymbol F_e hFe A h h) :=
  simonenkoPresymbol_eq_doubleOpRep_alt F_e hFe A h h

theorem essentialNorm_simonenkoSymbol_eq_alt (F_e : Set G) (hFe : MeasurableSet F_e)
    (A : LpG →L[𝕜] LpG) (h : HomogeneousSemidirect G) :
    (simonenkoSymbol F_e hFe A h).essentialNorm =
      (altSimonenkoPresymbol F_e hFe A h h).essentialNorm :=
  essentialNorm_simonenkoPresymbol_eq_alt F_e hFe A h h

end SimonenkoSymbols

end Papers.arxiv_1201_1749.HomogeneousLocalization
