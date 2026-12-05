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

public import PaperLib.Analysis.HeisenbergHeat.Group
public import Papers.arxiv_1201_1749.HomogeneousSemidirect

/-!
# The Heisenberg Group, Homogeneous Semidirect Product, and Korányi Self-Covering

Formalization of the Heisenberg-group examples in Section 3 (`\label{sec:affine-group-local}`,
lines 362–374, 403–411, and 444–449) of Vladimir V. Kisil, *Operator Covariant Transform and
Local Principle* (`arXiv:1201.1749v1`): Kisil's Eq. (8) coordinates `(s, x, y)` on `ℍⁿ`, its
isomorphism with `HeisenbergGroupN n`, its `SmoothHomogeneousGroup` structure, the explicit
group law on `HomogeneousSemidirect (KisilHeisenberg n)`, and `3`-self-covering of the closed unit
Korányi ball.

## Main declarations

* `Papers.«arxiv-1201.1749».HomogeneousLocalization.KisilHeisenberg`: the `n`-dimensional
  Heisenberg group in Kisil's `(s, x, y)` coordinates (`\label{ex:nilpotent}` item 2).
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.KisilHeisenberg.mulEquivHeisenbergGroupN`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.KisilHeisenberg.instSmoothHomogeneousGroup`:
  explicit isomorphism with `HeisenbergGroupN n` and transported smooth homogeneous group structure.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.KisilHeisenberg.semidirect_mul_eq`: explicit
  multiplication law on `HomogeneousSemidirect (KisilHeisenberg n)` (`\label{eq:H-n-group-law}`).
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.isSelfCovering_heisenberg_koranyiBall`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.closedKoranyiBall_mem_nhds_one`:
  `3`-self-covering and identity-neighborhood property for the closed unit Korányi ball.

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:affine-group-local}`):
  Example `\label{ex:nilpotent}` item (2) and Eq. `\label{eq:H-n-group-law}` (lines 362–374),
  Example `\label{ex:ax+b-appear}` item (2) (lines 403–411), and self-covering on `ℍⁿ`
  (lines 444–449).

## Formalization notes

None in this module (the LaTeX source reuses `\label{eq:H-n-group-law}` for both `ℍⁿ` and
`ℍ̄ⁿ`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_1201_1749.HomogeneousLocalization

/-! ### 1. Kisil's Heisenberg group `KisilHeisenberg n` and `SmoothHomogeneousGroup` -/

/-- The `n`-dimensional Heisenberg group `ℍⁿ` in Kisil's Eq. (8) coordinates `(s, x, y)` with
`(s, x, y) * (s', x', y') = (s + s' + (1/2) * (⟪x, y'⟫ - ⟪x', y⟫), x + x', y + y')`. -/
@[ext] structure KisilHeisenberg (n : ℕ) where
  /-- Central coordinate `s ∈ ℝ`. -/
  s : ℝ
  /-- First horizontal Euclidean coordinate `x ∈ ℝⁿ`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Second horizontal Euclidean coordinate `y ∈ ℝⁿ`. -/
  y : EuclideanSpace ℝ (Fin n)

namespace KisilHeisenberg

section GroupAndSmooth

variable {n : ℕ}

instance instOne : One (KisilHeisenberg n) := ⟨⟨0, 0, 0⟩⟩

noncomputable instance instMul : Mul (KisilHeisenberg n) :=
  ⟨fun η ζ ↦ ⟨η.s + ζ.s + (1 / 2 : ℝ) * (inner ℝ η.x ζ.y - inner ℝ ζ.x η.y),
    η.x + ζ.x, η.y + ζ.y⟩⟩

instance instInv : Inv (KisilHeisenberg n) := ⟨fun η ↦ ⟨-η.s, -η.x, -η.y⟩⟩

@[simp, grind =] theorem one_s : (1 : KisilHeisenberg n).s = 0 := rfl
@[simp, grind =] theorem one_x : (1 : KisilHeisenberg n).x = 0 := rfl
@[simp, grind =] theorem one_y : (1 : KisilHeisenberg n).y = 0 := rfl

@[simp, grind =] theorem mul_s (η ζ : KisilHeisenberg n) :
    (η * ζ).s = η.s + ζ.s + (1 / 2 : ℝ) * (inner ℝ η.x ζ.y - inner ℝ ζ.x η.y) := rfl

@[simp, grind =] theorem mul_x (η ζ : KisilHeisenberg n) : (η * ζ).x = η.x + ζ.x := rfl
@[simp, grind =] theorem mul_y (η ζ : KisilHeisenberg n) : (η * ζ).y = η.y + ζ.y := rfl
@[simp, grind =] theorem inv_s (η : KisilHeisenberg n) : η⁻¹.s = -η.s := rfl
@[simp, grind =] theorem inv_x (η : KisilHeisenberg n) : η⁻¹.x = -η.x := rfl
@[simp, grind =] theorem inv_y (η : KisilHeisenberg n) : η⁻¹.y = -η.y := rfl

/-- `KisilHeisenberg n` is a group under Eq. (8) multiplication. -/
noncomputable instance instGroup : Group (KisilHeisenberg n) where
  mul_assoc η ζ ξ := by
    ext <;> [simp only [mul_s, mul_x, mul_y, inner_add_left, inner_add_right];
      simp [add_assoc]; simp [add_assoc]]
    ring
  one_mul η := by ext <;> simp
  mul_one η := by ext <;> simp
  inv_mul_cancel η := by
    ext <;> [simp only [mul_s, inv_s, inv_x, inv_y, inner_neg_left, inner_neg_right, one_s];
      simp; simp]
    ring

/-- Group isomorphism `KisilHeisenberg n ≃* HeisenbergGroupN n` sending
`(s, x, y) ↦ (x, y, 4 * s)`. -/
noncomputable def mulEquivHeisenbergGroupN : KisilHeisenberg n ≃* HeisenbergGroupN n where
  toFun η := ⟨η.x, η.y, 4 * η.s⟩
  invFun ζ := ⟨ζ.τ / 4, ζ.x, ζ.y⟩
  left_inv η := by ext <;> [dsimp; rfl; rfl]; ring
  right_inv ζ := by ext <;> [rfl; rfl; dsimp]; ring
  map_mul' η ζ := by ext <;> [rfl; rfl; (simp only [mul_s, HeisenbergGroupN.mul_τ]; ring)]

theorem mulEquivHeisenbergGroupN_def (η : KisilHeisenberg n) :
    mulEquivHeisenbergGroupN η = ⟨η.x, η.y, 4 * η.s⟩ := rfl

@[simp, grind =] theorem mulEquivHeisenbergGroupN_apply (η : KisilHeisenberg n) :
    mulEquivHeisenbergGroupN η = ⟨η.x, η.y, 4 * η.s⟩ := rfl

@[simp, grind =] theorem mulEquivHeisenbergGroupN_symm_apply (ζ : HeisenbergGroupN n) :
    mulEquivHeisenbergGroupN.symm ζ = ⟨ζ.τ / 4, ζ.x, ζ.y⟩ := rfl

instance instTopologicalSpace : TopologicalSpace (KisilHeisenberg n) :=
  TopologicalSpace.induced (fun η : KisilHeisenberg n ↦ (η.s, η.x, η.y)) inferInstance

/-- Global product homeomorphism `KisilHeisenberg n ≃ₜ ℝ × EuclideanSpace ℝ (Fin n) × ...`. -/
def homeomorphProd :
    KisilHeisenberg n ≃ₜ ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) where
  toFun η := (η.s, η.x, η.y)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =] theorem homeomorphProd_apply (η : KisilHeisenberg n) :
    homeomorphProd η = (η.s, η.x, η.y) := rfl

@[simp, grind =] theorem homeomorphProd_symm_apply
    (p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    homeomorphProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

/-- Homeomorphism `KisilHeisenberg n ≃ₜ HeisenbergGroupN n` realizing `mulEquivHeisenbergGroupN`. -/
noncomputable def homeomorphHeisenbergGroupN : KisilHeisenberg n ≃ₜ HeisenbergGroupN n where
  toEquiv := mulEquivHeisenbergGroupN.toEquiv
  continuous_toFun := by
    rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
    exact (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦ (p.2.1, p.2.2, 4 * p.1)).comp homeomorphProd.continuous
  continuous_invFun := by
    rw [← homeomorphProd.comp_continuous_iff]
    exact (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.2.2 / 4, p.1, p.2.1)).comp
        HeisenbergGroupN.homeomorphProd.continuous

/-- `KisilHeisenberg n` is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (KisilHeisenberg n) where
  continuous_mul := by
    rw [← homeomorphHeisenbergGroupN.comp_continuous_iff]
    change Continuous fun p : KisilHeisenberg n × KisilHeisenberg n ↦
      mulEquivHeisenbergGroupN (p.1 * p.2)
    simp_rw [mulEquivHeisenbergGroupN.map_mul]
    exact (homeomorphHeisenbergGroupN.continuous.comp continuous_fst).mul
      (homeomorphHeisenbergGroupN.continuous.comp continuous_snd)
  continuous_inv := by
    rw [← homeomorphHeisenbergGroupN.comp_continuous_iff]
    change Continuous fun η : KisilHeisenberg n ↦ mulEquivHeisenbergGroupN η⁻¹
    simp_rw [mulEquivHeisenbergGroupN.map_inv]; exact homeomorphHeisenbergGroupN.continuous.inv

instance instMeasurableSpace : MeasurableSpace (KisilHeisenberg n) := borel (KisilHeisenberg n)
instance instBorelSpace : BorelSpace (KisilHeisenberg n) := ⟨rfl⟩

/-- Anisotropic dilation `τ_r(s, x, y) = (r² * s, r • x, r • y)` on `KisilHeisenberg n`. -/
def dilation (r : ℝ) (η : KisilHeisenberg n) : KisilHeisenberg n :=
  ⟨r ^ 2 * η.s, r • η.x, r • η.y⟩

theorem dilation_def (r : ℝ) (η : KisilHeisenberg n) :
    dilation r η = ⟨r ^ 2 * η.s, r • η.x, r • η.y⟩ := rfl

@[simp, grind =] theorem dilation_s (r : ℝ) (η : KisilHeisenberg n) :
    (dilation r η).s = r ^ 2 * η.s := rfl
@[simp, grind =] theorem dilation_x (r : ℝ) (η : KisilHeisenberg n) :
    (dilation r η).x = r • η.x := rfl
@[simp, grind =] theorem dilation_y (r : ℝ) (η : KisilHeisenberg n) :
    (dilation r η).y = r • η.y := rfl

private theorem map_symm_haar_eq :
    Measure.map (⇑(homeomorphHeisenbergGroupN (n := n)).symm)
      (HomogeneousGroup.haarMeasure (HeisenbergGroupN n)) =
      Measure.map ((homeomorphHeisenbergGroupN (n := n)).trans
        (HomogeneousGroup.coords (G := HeisenbergGroupN n))).symm volume := by
  rw [show ((homeomorphHeisenbergGroupN (n := n)).trans
        (HomogeneousGroup.coords (G := HeisenbergGroupN n))).symm =
      (⇑(homeomorphHeisenbergGroupN (n := n)).symm) ∘
        (HomogeneousGroup.coords (G := HeisenbergGroupN n)).symm from rfl,
    ← Measure.map_map homeomorphHeisenbergGroupN.symm.continuous.measurable
      (HomogeneousGroup.coords (G := HeisenbergGroupN n)).symm.continuous.measurable,
    HomogeneousGroup.haarMeasure_def]

/-- `KisilHeisenberg n` is a smooth homogeneous Lie group (`SmoothHomogeneousGroup`) of
topological dimension `2 * n + 1` and homogeneous dimension `2 * n + 2`. -/
noncomputable instance instSmoothHomogeneousGroup :
    SmoothHomogeneousGroup (KisilHeisenberg n) where
  dim := HomogeneousGroup.dim (HeisenbergGroupN n)
  coords := homeomorphHeisenbergGroupN.trans (HomogeneousGroup.coords (G := HeisenbergGroupN n))
  coords_one := by
    change HomogeneousGroup.coords (mulEquivHeisenbergGroupN (1 : KisilHeisenberg n)) = 0
    rw [map_one, HomogeneousGroup.coords_one]
  weights := HomogeneousGroup.weights (G := HeisenbergGroupN n)
  weights_pos := HomogeneousGroup.weights_pos (G := HeisenbergGroupN n)
  dilation_mul_raw {r} hr η ζ := by
    apply mulEquivHeisenbergGroupN.injective
    have hmap (ξ : KisilHeisenberg n) : mulEquivHeisenbergGroupN ((homeomorphHeisenbergGroupN.trans
          (HomogeneousGroup.coords (G := HeisenbergGroupN n))).symm (fun i ↦
            r ^ HomogeneousGroup.weights (G := HeisenbergGroupN n) i *
              (homeomorphHeisenbergGroupN.trans
                (HomogeneousGroup.coords (G := HeisenbergGroupN n))) ξ i)) =
        (HomogeneousGroup.coords (G := HeisenbergGroupN n)).symm (fun i ↦
          r ^ HomogeneousGroup.weights (G := HeisenbergGroupN n) i *
            HomogeneousGroup.coords (mulEquivHeisenbergGroupN ξ) i) := by
      change mulEquivHeisenbergGroupN (mulEquivHeisenbergGroupN.symm _) = _
      rw [mulEquivHeisenbergGroupN.apply_symm_apply]; rfl
    rw [mulEquivHeisenbergGroupN.map_mul, hmap η, hmap ζ, hmap (η * ζ),
      mulEquivHeisenbergGroupN.map_mul]; exact HomogeneousGroup.dilation_mul_raw hr _ _
  isLeftInvariant_haarMeasure := by
    rw [← map_symm_haar_eq]; refine ⟨fun g ↦ ?_⟩
    have hconj : (g * ·) ∘ (⇑(homeomorphHeisenbergGroupN (n := n)).symm) =
        (⇑(homeomorphHeisenbergGroupN (n := n)).symm) ∘ (mulEquivHeisenbergGroupN g * ·) := by
      ext1 ζ; apply mulEquivHeisenbergGroupN.injective
      change mulEquivHeisenbergGroupN (g * mulEquivHeisenbergGroupN.symm ζ) =
        mulEquivHeisenbergGroupN (mulEquivHeisenbergGroupN.symm (mulEquivHeisenbergGroupN g * ζ))
      rw [mulEquivHeisenbergGroupN.map_mul, mulEquivHeisenbergGroupN.apply_symm_apply,
        mulEquivHeisenbergGroupN.apply_symm_apply]
    rw [Measure.map_map (continuous_const_mul g).measurable
        homeomorphHeisenbergGroupN.symm.continuous.measurable, hconj,
      ← Measure.map_map homeomorphHeisenbergGroupN.symm.continuous.measurable
        (continuous_const_mul _).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self]
  isRightInvariant_haarMeasure := by
    rw [← map_symm_haar_eq]; refine ⟨fun g ↦ ?_⟩
    have hconj : (· * g) ∘ (⇑(homeomorphHeisenbergGroupN (n := n)).symm) =
        (⇑(homeomorphHeisenbergGroupN (n := n)).symm) ∘ (· * mulEquivHeisenbergGroupN g) := by
      ext1 ζ; apply mulEquivHeisenbergGroupN.injective
      change mulEquivHeisenbergGroupN (mulEquivHeisenbergGroupN.symm ζ * g) =
        mulEquivHeisenbergGroupN (mulEquivHeisenbergGroupN.symm (ζ * mulEquivHeisenbergGroupN g))
      rw [mulEquivHeisenbergGroupN.map_mul, mulEquivHeisenbergGroupN.apply_symm_apply,
        mulEquivHeisenbergGroupN.apply_symm_apply]
    rw [Measure.map_map (continuous_mul_const g).measurable
        homeomorphHeisenbergGroupN.symm.continuous.measurable, hconj,
      ← Measure.map_map homeomorphHeisenbergGroupN.symm.continuous.measurable
        (continuous_mul_const _).measurable, Measure.IsMulRightInvariant.map_mul_right_eq_self]
  contDiff_mul_coords := by
    convert SmoothHomogeneousGroup.contDiff_mul_coords (G := HeisenbergGroupN n) using 1
    ext p i; change HomogeneousGroup.coords (mulEquivHeisenbergGroupN
      (mulEquivHeisenbergGroupN.symm _ * mulEquivHeisenbergGroupN.symm _)) i = _
    rw [mulEquivHeisenbergGroupN.map_mul, mulEquivHeisenbergGroupN.apply_symm_apply,
      mulEquivHeisenbergGroupN.apply_symm_apply]; rfl
  contDiff_inv_coords := by
    convert SmoothHomogeneousGroup.contDiff_inv_coords (G := HeisenbergGroupN n) using 1
    ext u i; change HomogeneousGroup.coords (mulEquivHeisenbergGroupN
      ((mulEquivHeisenbergGroupN.symm _)⁻¹)) i = _
    rw [mulEquivHeisenbergGroupN.map_inv, mulEquivHeisenbergGroupN.apply_symm_apply]; rfl

@[simp] theorem dim_eq : HomogeneousGroup.dim (KisilHeisenberg n) = 2 * n + 1 := rfl

@[simp] theorem homDim_eq : HomogeneousGroup.homDim (KisilHeisenberg n) = 2 * n + 2 := by
  rw [HomogeneousGroup.homDim_def]
  change ∑ i : Fin (HomogeneousGroup.dim (HeisenbergGroupN n)),
    HomogeneousGroup.weights (G := HeisenbergGroupN n) i = 2 * n + 2
  rw [← HomogeneousGroup.homDim_def (G := HeisenbergGroupN n), HeisenbergGroupN.homDim_eq]

/-- The homogeneous-group dilation on `KisilHeisenberg n` agrees with `KisilHeisenberg.dilation`. -/
theorem homogeneousGroup_dilation_eq (r : ℝ) (η : KisilHeisenberg n) :
    HomogeneousGroup.dilation r η = dilation r η := by
  apply mulEquivHeisenbergGroupN.injective
  have hlhs : mulEquivHeisenbergGroupN (HomogeneousGroup.dilation r η) =
      HomogeneousGroup.dilation r (mulEquivHeisenbergGroupN η) := by
    rw [HomogeneousGroup.dilation_def, HomogeneousGroup.dilation_def]
    change mulEquivHeisenbergGroupN (mulEquivHeisenbergGroupN.symm _) = _
    rw [mulEquivHeisenbergGroupN.apply_symm_apply]; rfl
  rw [hlhs, HeisenbergGroupN.homogeneousGroup_dilation_eq]; ext <;> [rfl; rfl; (dsimp; ring)]

/-- Explicit group law on `HomogeneousSemidirect (KisilHeisenberg n)`
(Eq. `\label{eq:H-n-group-law}`, line 409). -/
theorem semidirect_mul_eq (h₁ h₂ : HomogeneousSemidirect (KisilHeisenberg n)) :
    (h₁ * h₂).fst = h₁.fst * h₂.fst ∧
      (h₁ * h₂).snd.s = h₁.snd.s + h₁.fst.val ^ 2 * h₂.snd.s +
        (h₁.fst.val / 2) * (inner ℝ h₁.snd.x h₂.snd.y - inner ℝ h₂.snd.x h₁.snd.y) ∧
      (h₁ * h₂).snd.x = h₁.snd.x + h₁.fst.val • h₂.snd.x ∧
      (h₁ * h₂).snd.y = h₁.snd.y + h₁.fst.val • h₂.snd.y := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;>
    simp only [HomogeneousSemidirect.mul_snd, homogeneousGroup_dilation_eq, mul_s, mul_x, mul_y,
      dilation_s, dilation_x, dilation_y, real_inner_smul_right, real_inner_smul_left]
  ring

end GroupAndSmooth

end KisilHeisenberg

/-! ### 2. Korányi `3`-self-covering on `HeisenbergGroupN n` -/

section HeisenbergSelfCovering

/-- The closed unit Korányi ball `{η : HeisenbergGroupN n | HeisenbergGroupN.koranyiNorm η ≤ 1}`
is `3`-self-covering. -/
theorem isSelfCovering_heisenberg_koranyiBall (n : ℕ) :
    IsSelfCovering {η : HeisenbergGroupN n | HeisenbergGroupN.koranyiNorm η ≤ 1} 3 := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  refine ⟨h3, fun g₁ g₂ ⟨z, hz1, hz2⟩ ↦ ⟨g₁, ?_⟩⟩
  have h1 : dist g₁ z ≤ 1 := by
    obtain ⟨x, hx, rfl⟩ := hz1; simpa [dist_comm, HeisenbergGroupN.dist_eq] using hx
  have h2 : dist z g₂ ≤ 1 := by
    obtain ⟨x, hx, rfl⟩ := hz2; simpa [HeisenbergGroupN.dist_eq] using hx
  have hg12 : dist g₁ g₂ ≤ 2 := (dist_triangle g₁ z g₂).trans (by linarith)
  intro y hy
  have hy_le : dist g₁ y ≤ 3 := by
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact (by simpa [dist_comm, HeisenbergGroupN.dist_eq] using hx : dist g₁ (g₁ * x) ≤ 1).trans
        (by norm_num)
    · have hx' : dist g₂ (g₂ * x) ≤ 1 := by simpa [dist_comm, HeisenbergGroupN.dist_eq] using hx
      exact (dist_triangle g₁ g₂ (g₂ * x)).trans (by linarith)
  refine ⟨HomogeneousGroup.dilation (3⁻¹ : ℝ) (g₁⁻¹ * y), ?_, ?_⟩
  · change HeisenbergGroupN.koranyiNorm (HomogeneousGroup.dilation 3⁻¹ (g₁⁻¹ * y)) ≤ 1
    rw [HeisenbergGroupN.homogeneousGroup_dilation_eq, HeisenbergGroupN.koranyiNorm_dilation,
      abs_of_pos (inv_pos.mpr h3), inv_mul_le_iff₀ h3, mul_one,
      ← HeisenbergGroupN.koranyiNorm_inv (g₁⁻¹ * y), mul_inv_rev, inv_inv]
    simpa [HeisenbergGroupN.dist_eq] using hy_le
  · change g₁ * HomogeneousGroup.dilation 3 (HomogeneousGroup.dilation 3⁻¹ (g₁⁻¹ * y)) = y
    rw [HomogeneousGroup.dilation_dilation_inv h3, mul_inv_cancel_left]

/-- The closed unit Korányi ball contains a neighborhood of `1` in `HeisenbergGroupN n`. -/
theorem closedKoranyiBall_mem_nhds_one (n : ℕ) :
    {η : HeisenbergGroupN n | HeisenbergGroupN.koranyiNorm η ≤ 1} ∈
      𝓝 (1 : HeisenbergGroupN n) := by
  have heq : {η : HeisenbergGroupN n | HeisenbergGroupN.koranyiNorm η ≤ 1} =
      Metric.closedBall (1 : HeisenbergGroupN n) 1 := by
    ext η; simp [Metric.mem_closedBall, HeisenbergGroupN.dist_eq]
  rw [heq]; exact Metric.closedBall_mem_nhds 1 zero_lt_one

end HeisenbergSelfCovering

end Papers.arxiv_1201_1749.HomogeneousLocalization
