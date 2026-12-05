module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Li, "On the dimension of splines spaces
   over T-meshes with smoothing cofactor-conformality method", arXiv:1210.5312v1,
   https://arxiv.org/abs/1210.5312v1. Original paper copyright (c) 2012 Xin Li, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1210_5312.BiDegreePoly
public import Papers.arxiv_1210_5312.ConformalityMatrix
public import Papers.arxiv_1210_5312.CounterexampleMatrix
public import Papers.arxiv_1210_5312.DimensionTheorems
public import Papers.arxiv_1210_5312.GridBuilder
public import Papers.arxiv_1210_5312.SplineSpace
public import Papers.arxiv_1210_5312.TMesh

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Regular T-Meshes, Section 5.1 Instability, Example 4.1a, and Non-Vacuity Witnesses

Instantiates concrete `RegularTMesh` objects on canonical `EuclideanSpace ℝ (Fin 2)` rectangles
via `GridBuilder` and proves exact analytic `splineSpace` dimension theorems on them under
standard Lean axioms:

* **Section 5.1 counterexample (`\label{fig:counter}`, `instable_li.pdf`)**:
  - `counterexampleMesh37 s t hs ht`: the 37-cell mesh drawn in Figure 8 on arbitrary strictly
    increasing knot vectors `s, t : Fin 10 → ℝ`, satisfying the `[LiWaZh06]` condition (2 interior
    mono-vertices on each of its 4 interior `l`-edges) with `C^h = C^v = 2`, `V^+ = 20`,
    `V = 36`, and exact analytic dimension `53` at uniform knots vs. `52` under any small
    perturbation `s₃ = 3 + ε` (`0 < ε < 1`).
  - `counterexampleMesh33 s t hs ht`: the 33-cell variant omitting the 4 outer corner cells,
    yielding `C^h = C^v = 2`, `V^+ = 16`, `V = 32`, and exact analytic dimension `49` at uniform
    knots vs. `48` under `s₃ = 3 + ε` (`0 < ε < 1`), reproducing the paper's exact reported
    numbers `49` and `48` (see `README.md#formalization-notes`).
* **Example 4.1a (`ex11.pdf`)**: `example41aMesh` — a 4-cell non-convex T-mesh with a vanished
  vertical interior `l`-edge (`¬ NoVanishedLEdges 3 3 2 2`) whose analytic spline space
  `S(3, 3, 2, 2, T)` has exact dimension `24`.
* **Joint non-vacuity witness (`monoVertexWitnessMesh`)**: a 21-cell T-mesh with cross-cuts,
  interior `l`-edges, free vertices, and mono-vertices simultaneously satisfying all hypotheses of
  Theorem 3.3, Theorem 4.4, and Theorem 5.1 for `(d₁, d₂, α, β) = (3, 3, 1, 1)` with exact
  analytic spline space dimension `112`.
-/

public section

noncomputable section

namespace Papers.arxiv_1210_5312

open Matrix
open scoped BigOperators

/-- Classical decidability of propositions inside `CounterexampleMesh`. -/
local instance (priority := low) instPropDecidableMesh (p : Prop) : Decidable p := Classical.dec p
/-- Classical decidable equality on `HSeg` inside `CounterexampleMesh`. -/
local instance instDecidableEqHSegMesh : DecidableEq HSeg := Classical.typeDecidableEq _
/-- Classical decidable equality on `VSeg` inside `CounterexampleMesh`. -/
local instance instDecidableEqVSegMesh : DecidableEq VSeg := Classical.typeDecidableEq _

/-! ### 1. Cubic Conformality Bridge to `counterexampleLinMap` -/

/-- Extract the 8 inner knots `(u 1, …, u 8)` from a 10-element knot vector `u : Fin 10 → ℝ`. -/
def innerKnots (u : Fin 10 → ℝ) : Fin 8 → ℝ := fun i ↦ u ⟨i.1 + 1, by omega⟩

theorem innerKnots_def (u : Fin 10 → ℝ) :
    innerKnots u = fun i : Fin 8 ↦ u ⟨i.1 + 1, by omega⟩ := by rfl

@[simp, grind =]
theorem innerKnots_apply (u : Fin 10 → ℝ) (i : Fin 8) :
    innerKnots u i = u ⟨i.1 + 1, by omega⟩ := by rfl

private def biDegreeZeroEquiv : biDegreeSubmodule 0 0 ≃ₗ[ℝ] ℝ where
  toFun P := P.1.coeff 0
  map_add' _ _ := by simp
  map_smul' _ _ := MvPolynomial.coeff_smul _ _ _
  invFun c := ⟨MvPolynomial.C c, mem_biDegreeSubmodule_iff_coeff.mpr fun m hm ↦ by
    rw [MvPolynomial.coeff_C, ite_eq_right_iff]; rintro rfl; simp at hm⟩
  left_inv P := by
    ext1; ext m; rcases eq_or_ne m 0 with rfl | hm
    · simp
    have hgt : 0 < m 0 ∨ 0 < m 1 := by
      by_contra h; push Not at h
      exact hm (Finsupp.ext fun i ↦ by fin_cases i <;> simp [Finsupp.zero_apply] <;> omega)
    rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ (hm h.symm).elim,
      (mem_biDegreeSubmodule_iff_coeff.mp P.2) m hgt]
  right_inv _ := by simp

private lemma biDegreeZero_eq_C (P : biDegreeSubmodule 0 0) :
    P.1 = MvPolynomial.C (biDegreeZeroEquiv P) := by
  simpa [biDegreeZeroEquiv] using congrArg Subtype.val (biDegreeZeroEquiv.symm_apply_apply P).symm

private lemma sum_C_mul_coordPow3_eq_zero_iff {ι : Type*} (k : Fin 2) (S : Finset ι)
    (c z : ι → ℝ) :
    (∑ i ∈ S, MvPolynomial.C (c i) * (MvPolynomial.X k - MvPolynomial.C (z i)) ^ 3) = 0 ↔
      ∀ r : Fin 4, ∑ i ∈ S, z i ^ r.1 * c i = 0 := by
  let a (r : ℕ) := ∑ i ∈ S, z i ^ r * c i
  have hP : (∑ i ∈ S, MvPolynomial.C (c i) * (MvPolynomial.X k - MvPolynomial.C (z i)) ^ 3) =
      MvPolynomial.monomial (Finsupp.single k 3) (a 0) + MvPolynomial.monomial (Finsupp.single k 2)
      (-3 * a 1) + MvPolynomial.monomial (Finsupp.single k 1) (3 * a 2) +
      MvPolynomial.monomial 0 (-a 3) := by
    have hmon (d : ℕ) (r : ℝ) : MvPolynomial.monomial (Finsupp.single k d) r =
        MvPolynomial.C r * (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) ^ d := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon 3, hmon 2, hmon 1, ← MvPolynomial.C_apply]
    simp only [a, map_sum, map_mul, map_pow, map_neg, map_ofNat, neg_mul,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hP]; refine ⟨fun h0 r ↦ ?_, fun hr ↦ by
    simp [show a 0 = 0 from hr 0, show a 1 = 0 from hr 1,
      show a 2 = 0 from hr 2, show a 3 = 0 from hr 3]⟩
  have hcoeff (d : ℕ) := congrArg (fun p ↦ p.coeff (Finsupp.single k d)) h0
  have h3 := hcoeff 3; have h2 := hcoeff 2; have h1 := hcoeff 1; have h0' := hcoeff 0
  simp [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
    Finsupp.single_eq_single_iff, eq_comm (a := (0 : Fin 2 →₀ ℕ))] at h3 h2 h1 h0'
  change a r.1 = 0; fin_cases r <;> dsimp <;> linarith

private def cyclePts : Fin 16 → Fin 10 × Fin 10 :=
  ![(2, 2), (3, 2), (4, 2), (8, 2), (7, 2), (7, 3), (7, 4), (7, 8),
    (7, 7), (6, 7), (5, 7), (1, 7), (2, 7), (2, 6), (2, 5), (2, 1)]

private lemma cyclePts_inj : Function.Injective cyclePts := by decide

private lemma sum_fin16_cm (f : Fin 16 → ℝ) :
    ∑ i : Fin 16, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by simp [Fin.sum_univ_succ, add_assoc]

private def cycleIdx : Fin 4 → Finset (Fin 16) :=
  ![{0, 1, 2, 3, 4}, {4, 5, 6, 7, 8}, {8, 9, 10, 11, 12}, {12, 13, 14, 15, 0}]

private def cycleCoord : Fin 4 → ℝ × ℝ → ℝ := ![Prod.fst, Prod.snd, Prod.fst, Prod.snd]

private def kerConformalityCycleEquiv {T : RegularTMesh} (s t : Fin 10 → ℝ)
    (hs : StrictMono s) (ht : StrictMono t)
    (hNF : T.nonFreeIntVertices = (Finset.univ.image cyclePts).image (gridPt s t))
    (hH : ∃ h₁ h₂ : HSeg, T.hInteriorLEdges = {h₁, h₂} ∧
      h₁.vertices.toFinset = (cycleIdx 0).image (fun i ↦ gridPt s t (cyclePts i)) ∧
      h₂.vertices.toFinset = (cycleIdx 2).image (fun i ↦ gridPt s t (cyclePts i)))
    (hV : ∃ v₁ v₂ : VSeg, T.vInteriorLEdges = {v₁, v₂} ∧
      v₁.vertices.toFinset = (cycleIdx 1).image (fun i ↦ gridPt s t (cyclePts i)) ∧
      v₂.vertices.toFinset = (cycleIdx 3).image (fun i ↦ gridPt s t (cyclePts i))) :
    LinearMap.ker (conformalityMap T 3 3 2 2) ≃ₗ[ℝ]
      LinearMap.ker (counterexampleLinMap (innerKnots s) (innerKnots t)) := by
  let φ : Fin 16 → ℝ × ℝ := fun i ↦ gridPt s t (cyclePts i)
  have hφ : Function.Injective φ := (gridPt_injective hs ht).comp cyclePts_inj
  let eVert : Fin 16 ≃ {v // v ∈ T.nonFreeIntVertices} := Equiv.ofBijective
    (fun i ↦ ⟨φ i, hNF ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
    ⟨fun _ _ h ↦ hφ (congrArg Subtype.val h), fun ⟨val, hv⟩ ↦ by
      rw [hNF] at hv
      obtain ⟨_, hp, hpe⟩ := Finset.mem_image.mp hv
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
      exact ⟨i, Subtype.ext ((congrArg (gridPt s t) hi).trans hpe)⟩⟩
  let eDom : ({v // v ∈ T.nonFreeIntVertices} → biDegreeSubmodule 0 0) ≃ₗ[ℝ] (Fin 16 → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ (biDegreeSubmodule 0 0) eVert).trans
      (LinearEquiv.piCongrRight fun _ ↦ biDegreeZeroEquiv)
  have hker_iff : ∀ d, d ∈ LinearMap.ker (conformalityMap T 3 3 2 2) ↔
      eDom d ∈ LinearMap.ker (counterexampleLinMap (innerKnots s) (innerKnots t)) := by
    intro d; obtain ⟨h₁, h₂, hH_eq, hh1, hh2⟩ := hH; obtain ⟨v₁, v₂, hV_eq, hv1, hv2⟩ := hV
    have hsum_idx (vs : Finset (ℝ × ℝ)) (hsub : ∀ v ∈ vs, v ∈ T.nonFreeIntVertices)
        (idx : Finset (Fin 16)) (hidx : vs = idx.image φ) (g : ℝ × ℝ → MvPolynomial (Fin 2) ℝ) :
        (∑ v ∈ vs.attach, (d ⟨v.1, hsub v.1 v.2⟩).1 * g v.1) =
          ∑ i ∈ idx, MvPolynomial.C (eDom d i) * g (φ i) :=
      (Finset.sum_bij (fun i hi ↦ (⟨φ i, hidx ▸ Finset.mem_image_of_mem _ hi⟩ : ↥vs))
        (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ hφ (congrArg Subtype.val h))
        (fun v _ ↦ let ⟨i, hi, he⟩ := Finset.mem_image.mp (hidx ▸ v.2); ⟨i, hi, Subtype.ext he⟩)
        fun i _ ↦ by
          change MvPolynomial.C (biDegreeZeroEquiv (d (eVert i))) * g (φ i) = _
          rw [← biDegreeZero_eq_C]; rfl).symm
    have hH_eqv {seg : HSeg} (hseg : seg ∈ T.hInteriorLEdges) {idx : Finset (Fin 16)}
        (hidx : seg.vertices.toFinset = idx.image φ) :
        ((conformalityMap T 3 3 2 2 d).1 ⟨seg, hseg⟩).1 = 0 ↔
          ∀ r : Fin 4, ∑ i ∈ idx, (φ i).1 ^ r.1 * eDom d i = 0 := by
      rw [conformalityMap_fst_apply (by decide) (by decide)]
      dsimp only
      have hs0 := hsum_idx seg.vertices.toFinset
        (fun v hv ↦ T.mem_nonFreeIntVertices_of_mem_hInteriorLEdges hseg (List.mem_toFinset.mp hv))
        idx hidx (fun v ↦ xFactor v.1 (2 + 1))
      have hcast :
          (∑ v ∈ seg.vertices.toFinset.attach,
              (d ⟨v.1, T.mem_nonFreeIntVertices_of_mem_hInteriorLEdges hseg
                (List.mem_toFinset.mp v.2)⟩).1 * xFactor v.1.1 (2 + 1)) =
            ∑ i ∈ idx, MvPolynomial.C (eDom d i) * xFactor (φ i).1 (2 + 1) := by
        convert hs0
      rw [hcast]
      simpa [xFactor_def] using sum_C_mul_coordPow3_eq_zero_iff 0 idx (eDom d) (fun i ↦ (φ i).1)
    have hV_eqv {seg : VSeg} (hseg : seg ∈ T.vInteriorLEdges) {idx : Finset (Fin 16)}
        (hidx : seg.vertices.toFinset = idx.image φ) :
        ((conformalityMap T 3 3 2 2 d).2 ⟨seg, hseg⟩).1 = 0 ↔
          ∀ r : Fin 4, ∑ i ∈ idx, (φ i).2 ^ r.1 * eDom d i = 0 := by
      rw [conformalityMap_snd_apply (by decide) (by decide)]
      dsimp only
      have hs0 := hsum_idx seg.vertices.toFinset
        (fun v hv ↦ T.mem_nonFreeIntVertices_of_mem_vInteriorLEdges hseg (List.mem_toFinset.mp hv))
        idx hidx (fun v ↦ yFactor v.2 (2 + 1))
      have hcast :
          (∑ v ∈ seg.vertices.toFinset.attach,
              (d ⟨v.1, T.mem_nonFreeIntVertices_of_mem_vInteriorLEdges hseg
                (List.mem_toFinset.mp v.2)⟩).1 * yFactor v.1.2 (2 + 1)) =
            ∑ i ∈ idx, MvPolynomial.C (eDom d i) * yFactor (φ i).2 (2 + 1) := by
        convert hs0
      rw [hcast]
      simpa [yFactor_def] using sum_C_mul_coordPow3_eq_zero_iff 1 idx (eDom d) (fun i ↦ (φ i).2)
    have hmem_iff : d ∈ LinearMap.ker (conformalityMap T 3 3 2 2) ↔
        ∀ (b : Fin 4) (r : Fin 4), ∑ i ∈ cycleIdx b, cycleCoord b (φ i) ^ r.1 * eDom d i = 0 := by
      rw [LinearMap.mem_ker, Prod.ext_iff, funext_iff, funext_iff]
      simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Subtype.ext_iff,
        ZeroMemClass.coe_zero]
      have hh1m : h₁ ∈ T.hInteriorLEdges := by simp [hH_eq]
      have hh2m : h₂ ∈ T.hInteriorLEdges := by simp [hH_eq]
      have hv1m : v₁ ∈ T.vInteriorLEdges := by simp [hV_eq]
      have hv2m : v₂ ∈ T.vInteriorLEdges := by simp [hV_eq]
      refine ⟨fun ⟨hH0, hV0⟩ b r ↦ ?_, fun h ↦ ⟨fun ⟨s, hs'⟩ ↦ ?_, fun ⟨s, hs'⟩ ↦ ?_⟩⟩
      · fin_cases b
        · exact (hH_eqv hh1m hh1).mp (hH0 ⟨h₁, hh1m⟩) r
        · exact (hV_eqv hv1m hv1).mp (hV0 ⟨v₁, hv1m⟩) r
        · exact (hH_eqv hh2m hh2).mp (hH0 ⟨h₂, hh2m⟩) r
        · exact (hV_eqv hv2m hv2).mp (hV0 ⟨v₂, hv2m⟩) r
      · rcases (by simpa [hH_eq] using hs' : s = h₁ ∨ s = h₂) with rfl | rfl
        exacts [(hH_eqv hh1m hh1).mpr (h 0), (hH_eqv hh2m hh2).mpr (h 2)]
      · rcases (by simpa [hV_eq] using hs' : s = v₁ ∨ s = v₂) with rfl | rfl
        exacts [(hV_eqv hv1m hv1).mpr (h 1), (hV_eqv hv2m hv2).mpr (h 3)]
    rw [hmem_iff, LinearMap.mem_ker, counterexampleLinMap_apply, funext_iff]
    have hrow (b r : Fin 4) (x : Fin 16 → ℝ) :
        (counterexampleMatrix (innerKnots s) (innerKnots t) *ᵥ x)
        ⟨4 * b.1 + r.1, by omega⟩ = ∑ j ∈ cycleIdx b, cycleCoord b (φ j) ^ r.1 * x j := by
      fin_cases b <;> fin_cases r <;> simp [Matrix.mulVec, dotProduct, sum_fin16_cm,
        counterexampleMatrix_apply, innerKnots_apply, φ, cyclePts, cycleIdx, cycleCoord,
        gridPt_apply] <;> ring
    exact ⟨fun h i ↦
        (show i = ⟨4 * (i.1 / 4) + i.1 % 4, by omega⟩ from Fin.ext (by dsimp; omega)) ▸
          (hrow ⟨i.1 / 4, by omega⟩ ⟨i.1 % 4, by omega⟩ (eDom d)).trans (h _ _),
      fun h b r ↦ (hrow b r (eDom d)) ▸ h _⟩
  exact ⟨⟨⟨fun d ↦ ⟨eDom d.1, (hker_iff d.1).mp d.2⟩, fun _ _ ↦ Subtype.ext (map_add eDom _ _)⟩,
      fun _ _ ↦ Subtype.ext (map_smul eDom _ _)⟩,
    fun y ↦ ⟨eDom.symm y.1, (hker_iff _).mpr (eDom.apply_symm_apply _ ▸ y.2)⟩,
    fun d ↦ Subtype.ext (eDom.symm_apply_apply _), fun y ↦ Subtype.ext (eDom.apply_symm_apply _)⟩

/-! ### 2. Section 5.1 Counterexample Meshes (`counterexampleMesh37`, `counterexampleMesh33`) -/

private abbrev sk (m : ℕ) := strictMono_stdGridKnots m

private def counterexampleBoxes37List : List (GridBox 10) :=
  [mkBox 0 1 0 1, mkBox 1 3 0 1, mkBox 3 4 0 1, mkBox 4 8 0 1, mkBox 8 9 0 1, mkBox 0 1 1 5,
   mkBox 0 1 5 6, mkBox 0 1 6 8, mkBox 0 1 8 9, mkBox 1 5 8 9, mkBox 5 6 8 9, mkBox 6 8 8 9,
   mkBox 8 9 8 9, mkBox 8 9 1 3, mkBox 8 9 3 4, mkBox 8 9 4 8, mkBox 1 2 1 5, mkBox 1 2 5 6,
   mkBox 1 2 6 7, mkBox 1 5 7 8, mkBox 5 6 7 8, mkBox 6 7 7 8, mkBox 7 8 4 8, mkBox 7 8 3 4,
   mkBox 7 8 2 3, mkBox 2 3 1 2, mkBox 3 4 1 2, mkBox 4 8 1 2, mkBox 2 3 2 5, mkBox 3 4 2 5,
   mkBox 4 7 2 3, mkBox 4 7 3 4, mkBox 4 5 4 5, mkBox 2 5 5 6, mkBox 2 5 6 7, mkBox 5 6 4 7,
   mkBox 6 7 4 7]

private def c37G : CheckedGrid 10 := { L := counterexampleBoxes37List, fuel := 8 }

private def c33G : CheckedGrid 10 :=
  { L := counterexampleBoxes37List.filter fun b ↦
      !(boxEqB b (mkBox 0 1 0 1) || boxEqB b (mkBox 8 9 0 1) ||
        boxEqB b (mkBox 0 1 8 9) || boxEqB b (mkBox 8 9 8 9)), fuel := 7 }

private def listSetEqB {m : ℕ} (a b : List (Fin m × Fin m)) : Bool :=
  a.all (fun p ↦ b.any (p == ·)) && b.all (fun p ↦ a.any (p == ·))

private lemma toFinset_eq_of_listSetEqB {m : ℕ} {a b : List (Fin m × Fin m)}
    (h : listSetEqB a b = true) : a.toFinset = b.toFinset := by
  simp only [listSetEqB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  ext p; simp only [List.mem_toFinset]
  exact ⟨fun hp ↦ let ⟨_, hq, he⟩ := h.1 p hp; he ▸ hq,
    fun hp ↦ let ⟨_, hq, he⟩ := h.2 p hp; he ▸ hq⟩

private lemma map_gridPt_toFinset_eq {s t : Fin 10 → ℝ} (pts : List (Fin 10 × Fin 10))
    (idxs : List (Fin 16)) (heq : listSetEqB pts (idxs.map cyclePts) = true) :
    (pts.map (gridPt s t)).toFinset = idxs.toFinset.image (fun i ↦ gridPt s t (cyclePts i)) := by
  have h0 := toFinset_eq_of_listSetEqB heq; ext v
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  simp_rw [← List.mem_toFinset, h0, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, h⟩ ↦ ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ ↦ ⟨_, ⟨i, hi, rfl⟩, h⟩⟩

private def checkCyclePairB (f : GridHSeg 10 → List (Fin 10 × Fin 10))
    (a b : List (Fin 16)) : List (GridHSeg 10) → Bool
  | [g₁, g₂] => (listSetEqB (f g₁) (a.map cyclePts) && listSetEqB (f g₂) (b.map cyclePts)) ||
      (listSetEqB (f g₂) (a.map cyclePts) && listSetEqB (f g₁) (b.map cyclePts))
  | _ => false

private lemma pair_of_checkCyclePairB {α : Type*} [DecidableEq α] (toSeg : GridHSeg 10 → α)
    (segVerts : α → List (ℝ × ℝ)) (f : GridHSeg 10 → List (Fin 10 × Fin 10)) (s t : Fin 10 → ℝ)
    (hfv : ∀ g, segVerts (toSeg g) = (f g).map (gridPt s t)) {segs : List (GridHSeg 10)}
    {a b : List (Fin 16)} (hc : checkCyclePairB f a b segs = true) :
    ∃ x₁ x₂ : α, segs.toFinset.image toSeg = {x₁, x₂} ∧
      (segVerts x₁).toFinset = a.toFinset.image (fun i ↦ gridPt s t (cyclePts i)) ∧
      (segVerts x₂).toFinset = b.toFinset.image (fun i ↦ gridPt s t (cyclePts i)) := by
  rcases segs with _ | ⟨g₁, _ | ⟨g₂, _ | _⟩⟩ <;>
    simp only [checkCyclePairB, Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [⟨toSeg g₁, toSeg g₂, by simp, hfv _ ▸ map_gridPt_toFinset_eq _ _ h1,
      hfv _ ▸ map_gridPt_toFinset_eq _ _ h2⟩,
    ⟨toSeg g₂, toSeg g₁, by simp [Finset.pair_comm], hfv _ ▸ map_gridPt_toFinset_eq _ _ h1,
      hfv _ ▸ map_gridPt_toFinset_eq _ _ h2⟩]

private def CheckedGrid.kerCycleEquiv (G : CheckedGrid 10) (s t : Fin 10 → ℝ)
    (hs : StrictMono s) (ht : StrictMono t)
    (h : listSetEqB (listNonFreeVerts G.L G.hsL G.vsL) ((List.finRange 16).map cyclePts) = true ∧
      checkCyclePairB GridHSeg.vertices [0, 1, 2, 3, 4] [8, 9, 10, 11, 12]
        (filterSegsByPts (listIntVerts G.L) id G.hsL) = true ∧
      checkCyclePairB (fun g ↦ g.vertices.map Prod.swap) [4, 5, 6, 7, 8] [12, 13, 14, 15, 0]
        (filterSegsByPts (listIntVerts G.L) Prod.swap G.vsL) = true := by decide) :
    LinearMap.ker (conformalityMap (G.mesh s t hs ht) 3 3 2 2) ≃ₗ[ℝ]
      LinearMap.ker (counterexampleLinMap (innerKnots s) (innerKnots t)) :=
  kerConformalityCycleEquiv s t hs ht
    (by rw [G.nonFreeIntVertices_mesh s t hs ht, toFinset_eq_of_listSetEqB h.1]; ext; simp)
    (by rw [G.hInteriorLEdges_mesh s t hs ht]
        obtain ⟨h₁, h₂, h1, h2, h3⟩ := pair_of_checkCyclePairB (GridHSeg.toHSeg s t hs ht)
          HSeg.vertices GridHSeg.vertices s t (fun _ ↦ GridHSeg.toHSeg_vertices s t hs ht _) h.2.1
        refine ⟨h₁, h₂, ?_, ?_, ?_⟩
        · convert h1
        · convert h2 using 1; simp [cycleIdx]
        · convert h3 using 1; simp [cycleIdx])
    (by rw [G.vInteriorLEdges_mesh s t hs ht]
        obtain ⟨v₁, v₂, h1, h2, h3⟩ := pair_of_checkCyclePairB (GridHSeg.toTransposedVSeg s t hs ht)
          VSeg.vertices (fun g ↦ g.vertices.map Prod.swap) s t
          (fun _ ↦ by simp [GridHSeg.toTransposedVSeg_vertices, List.map_map, Function.comp_def])
          h.2.2
        refine ⟨v₁, v₂, ?_, ?_, ?_⟩
        · convert h1
        · convert h2 using 1; simp [cycleIdx]
        · convert h3 using 1; simp [cycleIdx])

/-- Perturbed 10-knot horizontal grid vector shifting knot `s₃ = 3` (index `3`) to `3 + ε`. -/
def perturbedGridKnots10 (ε : ℝ) : Fin 10 → ℝ :=
  fun i ↦ if i = 3 then 3 + ε else (i.1 : ℝ)

@[simp]
theorem perturbedGridKnots10_apply (ε : ℝ) (i : Fin 10) :
    perturbedGridKnots10 ε i = if i = 3 then 3 + ε else (i.1 : ℝ) := by rfl

/-- `perturbedGridKnots10 ε` is strictly increasing for `-1 < ε < 1`. -/
theorem strictMono_perturbedGridKnots10 {ε : ℝ} (hε₀ : -1 < ε) (hε₁ : ε < 1) :
    StrictMono (perturbedGridKnots10 ε) := by
  intro i j hij
  simp only [perturbedGridKnots10_apply]
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- The inner knots of `stdGridKnots 10` coincide with `stdKnots`. -/
theorem innerKnots_stdGridKnots10 : innerKnots (stdGridKnots 10) = stdKnots := by
  funext i; simp [innerKnots_apply, stdGridKnots_apply, stdKnots_apply]

/-- The inner knots of `perturbedGridKnots10 ε` coincide with `perturbedKnots ε`. -/
theorem innerKnots_perturbedGridKnots10 (ε : ℝ) :
    innerKnots (perturbedGridKnots10 ε) = perturbedKnots ε := by
  funext i
  fin_cases i <;> simp [innerKnots_apply, perturbedGridKnots10_apply, perturbedKnots_apply] <;>
    norm_num

section CounterexampleMeshes
variable (s t : Fin 10 → ℝ) (hs : StrictMono s) (ht : StrictMono t)

/-- The 37-cell Section 5.1 counterexample T-mesh (`\label{fig:counter}`, `instable_li.pdf`) on
arbitrary strictly increasing knot vectors `s, t : Fin 10 → ℝ`. -/
def counterexampleMesh37 : RegularTMesh := c37G.mesh s t hs ht

/-- The 33-cell Section 5.1 counterexample T-mesh (omitting the 4 outer corner cells) on arbitrary
strictly increasing knot vectors `s, t : Fin 10 → ℝ`. -/
def counterexampleMesh33 : RegularTMesh := c33G.mesh s t hs ht

private lemma c37_counts : GridCounts (counterexampleMesh37 s t hs ht) 2 2 2 2 36 20 :=
  c37G.counts s t hs ht

private lemma c37_mono : GridMono (counterexampleMesh37 s t hs ht) (· = 2) :=
  c37G.mono s t hs ht _ (· == 2) fun _ ↦ beq_iff_eq.mp

private lemma c33_counts : GridCounts (counterexampleMesh33 s t hs ht) 2 2 2 2 32 16 :=
  c33G.counts s t hs ht

private lemma c33_mono : GridMono (counterexampleMesh33 s t hs ht) (· = 2) :=
  c33G.mono s t hs ht _ (· == 2) fun _ ↦ beq_iff_eq.mp

theorem numHCrossCuts_counterexampleMesh37 :
    (counterexampleMesh37 s t hs ht).numHCrossCuts = 2 := (c37_counts s t hs ht).1

theorem numVCrossCuts_counterexampleMesh37 :
    (counterexampleMesh37 s t hs ht).numVCrossCuts = 2 := (c37_counts s t hs ht).2.1

theorem numHInteriorLEdges_counterexampleMesh37 :
    (counterexampleMesh37 s t hs ht).numHInteriorLEdges = 2 := (c37_counts s t hs ht).2.2.1

theorem numVInteriorLEdges_counterexampleMesh37 :
    (counterexampleMesh37 s t hs ht).numVInteriorLEdges = 2 := (c37_counts s t hs ht).2.2.2.1

theorem numIntVertices_counterexampleMesh37 :
    (counterexampleMesh37 s t hs ht).numIntVertices = 36 := (c37_counts s t hs ht).2.2.2.2.1

theorem numFreeVertices_counterexampleMesh37 :
    (counterexampleMesh37 s t hs ht).numFreeVertices = 20 := (c37_counts s t hs ht).2.2.2.2.2

theorem hInteriorLEdges_monoVertices_counterexampleMesh37 :
    ∀ e ∈ (counterexampleMesh37 s t hs ht).hInteriorLEdges,
      (e.interiorMonoVertices (counterexampleMesh37 s t hs ht)).card = 2 := (c37_mono s t hs ht).1

theorem vInteriorLEdges_monoVertices_counterexampleMesh37 :
    ∀ e ∈ (counterexampleMesh37 s t hs ht).vInteriorLEdges,
      (e.interiorMonoVertices (counterexampleMesh37 s t hs ht)).card = 2 := (c37_mono s t hs ht).2

theorem numHCrossCuts_counterexampleMesh33 :
    (counterexampleMesh33 s t hs ht).numHCrossCuts = 2 := (c33_counts s t hs ht).1

theorem numVCrossCuts_counterexampleMesh33 :
    (counterexampleMesh33 s t hs ht).numVCrossCuts = 2 := (c33_counts s t hs ht).2.1

theorem numHInteriorLEdges_counterexampleMesh33 :
    (counterexampleMesh33 s t hs ht).numHInteriorLEdges = 2 := (c33_counts s t hs ht).2.2.1

theorem numVInteriorLEdges_counterexampleMesh33 :
    (counterexampleMesh33 s t hs ht).numVInteriorLEdges = 2 := (c33_counts s t hs ht).2.2.2.1

theorem numIntVertices_counterexampleMesh33 :
    (counterexampleMesh33 s t hs ht).numIntVertices = 32 := (c33_counts s t hs ht).2.2.2.2.1

theorem numFreeVertices_counterexampleMesh33 :
    (counterexampleMesh33 s t hs ht).numFreeVertices = 16 := (c33_counts s t hs ht).2.2.2.2.2

theorem hInteriorLEdges_monoVertices_counterexampleMesh33 :
    ∀ e ∈ (counterexampleMesh33 s t hs ht).hInteriorLEdges,
      (e.interiorMonoVertices (counterexampleMesh33 s t hs ht)).card = 2 := (c33_mono s t hs ht).1

theorem vInteriorLEdges_monoVertices_counterexampleMesh33 :
    ∀ e ∈ (counterexampleMesh33 s t hs ht).vInteriorLEdges,
      (e.interiorMonoVertices (counterexampleMesh33 s t hs ht)).card = 2 := (c33_mono s t hs ht).2

/-- Exact linear equivalence between the global conformality kernel of `counterexampleMesh37` for
`(3, 3, 2, 2)` and the kernel of `counterexampleLinMap (innerKnots s) (innerKnots t)`. -/
def kerConformalityCounterexample37Equiv :
    LinearMap.ker (conformalityMap (counterexampleMesh37 s t hs ht) 3 3 2 2) ≃ₗ[ℝ]
      LinearMap.ker (counterexampleLinMap (innerKnots s) (innerKnots t)) :=
  c37G.kerCycleEquiv s t hs ht

/-- Exact linear equivalence between the global conformality kernel of `counterexampleMesh33` for
`(3, 3, 2, 2)` and the kernel of `counterexampleLinMap (innerKnots s) (innerKnots t)`. -/
def kerConformalityCounterexample33Equiv :
    LinearMap.ker (conformalityMap (counterexampleMesh33 s t hs ht) 3 3 2 2) ≃ₗ[ℝ]
      LinearMap.ker (counterexampleLinMap (innerKnots s) (innerKnots t)) :=
  c33G.kerCycleEquiv s t hs ht

theorem finrank_ker_conformalityMap_counterexampleMesh37 :
    Module.finrank ℝ (LinearMap.ker (conformalityMap (counterexampleMesh37 s t hs ht) 3 3 2 2)) =
      Module.finrank ℝ (LinearMap.ker (counterexampleLinMap (innerKnots s) (innerKnots t))) :=
  (kerConformalityCounterexample37Equiv s t hs ht).finrank_eq

theorem finrank_ker_conformalityMap_counterexampleMesh33 :
    Module.finrank ℝ (LinearMap.ker (conformalityMap (counterexampleMesh33 s t hs ht) 3 3 2 2)) =
      Module.finrank ℝ (LinearMap.ker (counterexampleLinMap (innerKnots s) (innerKnots t))) :=
  (kerConformalityCounterexample33Equiv s t hs ht).finrank_eq

/-- Exact analytic spline dimension of `counterexampleMesh37` for arbitrary strictly increasing
knots `s, t : Fin 10 → ℝ`. -/
theorem finrank_splineSpace_counterexampleMesh37 :
    Module.finrank ℝ (splineSpace (counterexampleMesh37 s t hs ht) 3 3 2 2) =
      52 + Module.finrank ℝ
        (LinearMap.ker (counterexampleLinMap (innerKnots s) (innerKnots t))) := by
  rw [finrank_splineSpace_eq _ (by decide) (by decide),
    numHCrossCuts_counterexampleMesh37, numVCrossCuts_counterexampleMesh37,
    numFreeVertices_counterexampleMesh37, finrank_ker_conformalityMap_counterexampleMesh37]

/-- Exact analytic spline dimension of `counterexampleMesh33` for arbitrary strictly increasing
knots `s, t : Fin 10 → ℝ`. -/
theorem finrank_splineSpace_counterexampleMesh33 :
    Module.finrank ℝ (splineSpace (counterexampleMesh33 s t hs ht) 3 3 2 2) =
      48 + Module.finrank ℝ
        (LinearMap.ker (counterexampleLinMap (innerKnots s) (innerKnots t))) := by
  rw [finrank_splineSpace_eq _ (by decide) (by decide),
    numHCrossCuts_counterexampleMesh33, numVCrossCuts_counterexampleMesh33,
    numFreeVertices_counterexampleMesh33, finrank_ker_conformalityMap_counterexampleMesh33]

end CounterexampleMeshes

/-- At uniform knots `sᵢ = i`, `tⱼ = j`, the drawn 37-cell Figure 8 counterexample T-mesh has
exact analytic spline space dimension `53`. -/
theorem finrank_splineSpace_counterexampleMesh37_std :
    Module.finrank ℝ
      (splineSpace
        (counterexampleMesh37 (stdGridKnots 10) (stdGridKnots 10)
          (strictMono_stdGridKnots 10) (strictMono_stdGridKnots 10))
        3 3 2 2) = 53 := by
  rw [finrank_splineSpace_counterexampleMesh37, innerKnots_stdGridKnots10,
    finrank_ker_counterexampleLinMap_stdKnots]

/-- Under any small knot perturbation `s₃ = 3 + ε` (`0 < ε < 1`), the drawn 37-cell Figure 8
counterexample T-mesh drops in analytic spline space dimension from `53` to `52`. -/
theorem finrank_splineSpace_counterexampleMesh37_perturbed {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Module.finrank ℝ
      (splineSpace
        (counterexampleMesh37 (perturbedGridKnots10 ε) (stdGridKnots 10)
          (strictMono_perturbedGridKnots10 (by linarith) hε₁) (strictMono_stdGridKnots 10))
        3 3 2 2) = 52 := by
  rw [finrank_splineSpace_counterexampleMesh37, innerKnots_perturbedGridKnots10,
    innerKnots_stdGridKnots10, finrank_ker_counterexampleLinMap_perturbedKnots hε₀ hε₁]

/-- At uniform knots `sᵢ = i`, `tⱼ = j`, the 33-cell Section 5.1 counterexample T-mesh has exact
analytic spline space dimension `49`, matching the numerical value reported in Section 5.1. -/
theorem finrank_splineSpace_counterexampleMesh33_std :
    Module.finrank ℝ
      (splineSpace
        (counterexampleMesh33 (stdGridKnots 10) (stdGridKnots 10)
          (strictMono_stdGridKnots 10) (strictMono_stdGridKnots 10))
        3 3 2 2) = 49 := by
  rw [finrank_splineSpace_counterexampleMesh33, innerKnots_stdGridKnots10,
    finrank_ker_counterexampleLinMap_stdKnots]

/-- Under any small knot perturbation `s₃ = 3 + ε` (`0 < ε < 1`), the 33-cell Section 5.1
counterexample T-mesh drops in analytic spline space dimension from `49` to `48`, matching the
numerical value reported in Section 5.1. -/
theorem finrank_splineSpace_counterexampleMesh33_perturbed {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Module.finrank ℝ
      (splineSpace
        (counterexampleMesh33 (perturbedGridKnots10 ε) (stdGridKnots 10)
          (strictMono_perturbedGridKnots10 (by linarith) hε₁) (strictMono_stdGridKnots 10))
        3 3 2 2) = 48 := by
  rw [finrank_splineSpace_counterexampleMesh33, innerKnots_perturbedGridKnots10,
    innerKnots_stdGridKnots10, finrank_ker_counterexampleLinMap_perturbedKnots hε₀ hε₁]

/-! ### 3. Example 4.1a (`example41aMesh`) -/

private def ex41aG : CheckedGrid 5 :=
  { L := [mkBox 1 3 0 1, mkBox 0 2 1 2, mkBox 2 4 1 2, mkBox 1 3 2 3], fuel := 2 }

/-- Concrete 4-cell T-mesh for Example 4.1a (`ex11.pdf`) on uniform knots `0..4`. -/
def example41aMesh : RegularTMesh := ex41aG.mesh (stdGridKnots 5) (stdGridKnots 5) (sk 5) (sk 5)

private lemma ex41a_counts : GridCounts example41aMesh 2 0 0 1 2 0 := ex41aG.counts ..

theorem numHCrossCuts_example41aMesh : example41aMesh.numHCrossCuts = 2 := ex41a_counts.1

theorem numVCrossCuts_example41aMesh : example41aMesh.numVCrossCuts = 0 := ex41a_counts.2.1

theorem numFreeVertices_example41aMesh : example41aMesh.numFreeVertices = 0 :=
  ex41a_counts.2.2.2.2.2

theorem numHInteriorLEdges_example41aMesh : example41aMesh.numHInteriorLEdges = 0 :=
  ex41a_counts.2.2.1

theorem numVInteriorLEdges_example41aMesh : example41aMesh.numVInteriorLEdges = 1 :=
  ex41a_counts.2.2.2.1

private lemma ex41a_vseg : ∃ seg ∈ example41aMesh.vInteriorLEdges,
    seg.vertices = [(2, 1), (2, 2)] := by
  obtain ⟨gs, hgs, hgv⟩ : ∃ gs ∈ filterSegsByPts (listIntVerts ex41aG.L) Prod.swap ex41aG.vsL,
      gs.vertices = [(1, 2), (2, 2)] := by decide
  refine ⟨gs.toTransposedVSeg _ _ (sk 5) (sk 5), ?_, by
    simp [GridHSeg.toTransposedVSeg_vertices, hgv, gridPt_apply, stdGridKnots_apply]⟩
  rw [example41aMesh, ex41aG.vInteriorLEdges_mesh]
  exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hgs)

/-- Example 4.1a has a vanished vertical interior `l`-edge (2 vertices `< N^v = 4`). -/
theorem not_noVanishedLEdges_example41aMesh : ¬ example41aMesh.NoVanishedLEdges 3 3 2 2 := by
  intro hnv; obtain ⟨seg, hseg, hvs⟩ := ex41a_vseg
  have hle := ((example41aMesh.noVanishedLEdges_iff 3 3 2 2).mp hnv).2 seg hseg
  rw [hvs, show thresholdV 3 2 = 4 by decide] at hle; simp at hle

/-- The global conformality map of `example41aMesh` for `(3, 3, 2, 2)` has trivial kernel. -/
theorem ker_conformalityMap_example41aMesh :
    LinearMap.ker (conformalityMap example41aMesh 3 3 2 2) = ⊥ := by
  obtain ⟨seg, hseg, hvs⟩ := ex41a_vseg
  have hNF : example41aMesh.nonFreeIntVertices = {(2, 1), (2, 2)} := by
    rw [example41aMesh, ex41aG.nonFreeIntVertices_mesh,
      toFinset_eq_of_listSetEqB (b := [(2, 1), (2, 2)]) (by decide)]
    simp [gridPt_apply, stdGridKnots_apply]
  rw [Submodule.eq_bot_iff]; intro d hd
  have h0 : ((conformalityMap example41aMesh 3 3 2 2 d).2 ⟨seg, hseg⟩).1 = 0 := by
    rw [LinearMap.mem_ker.mp hd]; rfl
  rw [conformalityMap_snd_apply (by decide) (by decide)] at h0
  have mv {v} (hv : v ∈ seg.vertices) :=
    example41aMesh.mem_nonFreeIntVertices_of_mem_vInteriorLEdges hseg hv
  let c₁ := biDegreeZeroEquiv (d ⟨(2, 1), mv (by simp [hvs])⟩)
  let c₂ := biDegreeZeroEquiv (d ⟨(2, 2), mv (by simp [hvs])⟩)
  have hsum : (∑ v ∈ seg.vertices.toFinset.attach,
        (d ⟨v.1, mv (List.mem_toFinset.mp v.2)⟩).1 * yFactor v.1.2 3) =
      ∑ i : Fin 2, MvPolynomial.C (![c₁, c₂] i) *
        (MvPolynomial.X 1 - MvPolynomial.C (![(1 : ℝ), 2] i)) ^ 3 := by
    rw [Fin.sum_univ_two, show seg.vertices.toFinset.attach =
        {⟨(2, 1), by simp [hvs]⟩, ⟨(2, 2), by simp [hvs]⟩} by
        ext ⟨v, hv⟩
        simp only [Finset.mem_attach, Finset.mem_insert, Subtype.mk.injEq,
          Finset.mem_singleton, true_iff]
        simpa [hvs] using hv,
      Finset.sum_pair fun h ↦ by norm_num [Subtype.ext_iff] at h]
    simp [c₁, c₂, biDegreeZero_eq_C, yFactor_def]
  rw [hsum, sum_C_mul_coordPow3_eq_zero_iff 1] at h0
  have eq0 : c₁ + c₂ = 0 := by simpa [Fin.sum_univ_two] using h0 0
  have eq1 : 1 * c₁ + 2 * c₂ = 0 := by simpa [Fin.sum_univ_two] using h0 1
  funext ⟨v, hv⟩; rcases (by simpa [hNF] using hv : v = (2, 1) ∨ v = (2, 2)) with rfl | rfl
  exacts [biDegreeZeroEquiv.injective (by simpa [c₁] using (show c₁ = 0 by linarith)),
    biDegreeZeroEquiv.injective (by simpa [c₂] using (show c₂ = 0 by linarith))]

theorem finrank_ker_conformalityMap_example41aMesh :
    Module.finrank ℝ (LinearMap.ker (conformalityMap example41aMesh 3 3 2 2)) = 0 := by
  rw [ker_conformalityMap_example41aMesh, finrank_bot]

/-- Example 4.1a (`ex11.pdf`): the analytic spline space `S(3, 3, 2, 2, example41aMesh)` has exact
dimension `16 + 2 * 4 = 24`. -/
theorem finrank_splineSpace_example41aMesh :
    Module.finrank ℝ (splineSpace example41aMesh 3 3 2 2) = 24 := by
  rw [finrank_splineSpace_eq _ (by decide) (by decide),
    numHCrossCuts_example41aMesh, numVCrossCuts_example41aMesh,
    numFreeVertices_example41aMesh, finrank_ker_conformalityMap_example41aMesh]

/-! ### 4. Joint Non-Vacuity Witness (`monoVertexWitnessMesh`) and Errata Witnesses -/

private def monoWG : CheckedGrid 6 :=
  { L := [mkBox 0 1 0 1, mkBox 1 2 0 1, mkBox 2 4 0 1, mkBox 4 5 0 1, mkBox 0 1 1 3,
      mkBox 1 2 1 2, mkBox 2 3 1 2, mkBox 3 4 1 2, mkBox 1 2 2 3, mkBox 2 3 2 3, mkBox 3 4 2 3,
      mkBox 4 5 1 3, mkBox 0 1 3 4, mkBox 1 2 3 4, mkBox 2 3 3 4, mkBox 3 4 3 4, mkBox 4 5 3 4,
      mkBox 0 1 4 5, mkBox 1 2 4 5, mkBox 2 4 4 5, mkBox 4 5 4 5], fuel := 6 }

/-- Concrete 21-cell T-mesh witnessing joint non-vacuity of Theorems 3.3, 4.4, and 5.1 for
`(d₁, d₂, α, β) = (3, 3, 1, 1)` with cross-cuts, interior `l`-edges, free vertices, and
mono-vertices. -/
def monoVertexWitnessMesh : RegularTMesh :=
  monoWG.mesh (stdGridKnots 6) (stdGridKnots 6) (sk 6) (sk 6)

private lemma monoW_counts : GridCounts monoVertexWitnessMesh 3 3 1 1 16 9 := monoWG.counts ..

private lemma monoW_mono : GridMono monoVertexWitnessMesh (1 ≤ ·) :=
  monoWG.mono _ _ (sk 6) (sk 6) _ (fun n ↦ decide (1 ≤ n)) fun _ ↦ decide_eq_true_eq.mp

theorem numHCrossCuts_monoVertexWitnessMesh : monoVertexWitnessMesh.numHCrossCuts = 3 :=
  monoW_counts.1

theorem numVCrossCuts_monoVertexWitnessMesh : monoVertexWitnessMesh.numVCrossCuts = 3 :=
  monoW_counts.2.1

theorem numHInteriorLEdges_monoVertexWitnessMesh : monoVertexWitnessMesh.numHInteriorLEdges = 1 :=
  monoW_counts.2.2.1

theorem numVInteriorLEdges_monoVertexWitnessMesh : monoVertexWitnessMesh.numVInteriorLEdges = 1 :=
  monoW_counts.2.2.2.1

theorem numIntVertices_monoVertexWitnessMesh : monoVertexWitnessMesh.numIntVertices = 16 :=
  monoW_counts.2.2.2.2.1

theorem numFreeVertices_monoVertexWitnessMesh : monoVertexWitnessMesh.numFreeVertices = 9 :=
  monoW_counts.2.2.2.2.2

theorem hInteriorLEdges_monoVertices_monoVertexWitnessMesh :
    ∀ s ∈ monoVertexWitnessMesh.hInteriorLEdges,
      thresholdH 3 1 - 1 ≤ (s.interiorMonoVertices monoVertexWitnessMesh).card := by
  rw [show thresholdH 3 1 - 1 = 1 by decide]; exact monoW_mono.1

theorem vInteriorLEdges_monoVertices_monoVertexWitnessMesh :
    ∀ s ∈ monoVertexWitnessMesh.vInteriorLEdges,
      thresholdV 3 1 - 1 ≤ (s.interiorMonoVertices monoVertexWitnessMesh).card := by
  rw [show thresholdV 3 1 - 1 = 1 by decide]; exact monoW_mono.2

theorem isDiagonalizable_monoVertexWitnessMesh : monoVertexWitnessMesh.IsDiagonalizable 3 3 1 1 :=
  isDiagonalizable_of_monoVertices hInteriorLEdges_monoVertices_monoVertexWitnessMesh
    vInteriorLEdges_monoVertices_monoVertexWitnessMesh

theorem noVanishedLEdges_monoVertexWitnessMesh : monoVertexWitnessMesh.NoVanishedLEdges 3 3 1 1 :=
  isDiagonalizable_monoVertexWitnessMesh.noVanishedLEdges

/-- Joint non-vacuity dimension evaluation for `monoVertexWitnessMesh`: Theorem 5.1 (via Theorem 4.4
and Theorem 3.3) yields `dim S(3, 3, 1, 1, monoVertexWitnessMesh) = 16 + 2*8 + 2*8 + 16*4 = 112`. -/
theorem finrank_splineSpace_monoVertexWitnessMesh :
    Module.finrank ℝ (splineSpace monoVertexWitnessMesh 3 3 1 1) = 112 := by
  have h := finrank_splineSpace_add_of_monoVertices (by decide : 1 < 3) (by decide : 1 < 3)
    hInteriorLEdges_monoVertices_monoVertexWitnessMesh
    vInteriorLEdges_monoVertices_monoVertexWitnessMesh
  rw [numHCrossCuts_monoVertexWitnessMesh, numVCrossCuts_monoVertexWitnessMesh,
    numHInteriorLEdges_monoVertexWitnessMesh, numVInteriorLEdges_monoVertexWitnessMesh,
    numIntVertices_monoVertexWitnessMesh] at h
  omega

/-- Errata witness for Lemma 4.3 (`\label{lemma:four}`): on the diagonalizable T-mesh
`monoVertexWitnessMesh` for `(3, 3, 1, 1)`, the conformality map has `12`-dimensional kernel
(`n_c = 28 > 16 = n_r`), so it has full row rank (surjective) rather than full column rank
(injective). -/
theorem finrank_ker_conformalityMap_monoVertexWitnessMesh :
    Module.finrank ℝ (LinearMap.ker (conformalityMap monoVertexWitnessMesh 3 3 1 1)) = 12 := by
  rw [finrank_ker_conformalityMap_of_diagonalizable (by decide) (by decide)
    isDiagonalizable_monoVertexWitnessMesh, numIntVertices_monoVertexWitnessMesh,
    numFreeVertices_monoVertexWitnessMesh, numHInteriorLEdges_monoVertexWitnessMesh,
    numVInteriorLEdges_monoVertexWitnessMesh]

/-- Errata witness for Lemma 4.3 (`\label{lemma:four}`): `conformalityMap` on the diagonalizable
T-mesh `monoVertexWitnessMesh` is not injective (does not have full column rank). -/
theorem not_injective_conformalityMap_monoVertexWitnessMesh :
    ¬ Function.Injective (conformalityMap monoVertexWitnessMesh 3 3 1 1) := by
  intro hinj
  have hker := LinearMap.ker_eq_bot.mpr hinj
  have h0 : Module.finrank ℝ (LinearMap.ker (conformalityMap monoVertexWitnessMesh 3 3 1 1)) = 0 :=
    by rw [hker, finrank_bot]
  have h12 := finrank_ker_conformalityMap_monoVertexWitnessMesh
  omega

/-- Formalization note witness for Lemma 4.6 (`\label{lemma:dia}`): the subset condition cannot
hold for the empty subset `S = ∅` of interior `l`-edges, so `S.Nonempty` is strictly necessary. -/
theorem not_empty_subset_diagonalizable_criterion (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    ¬ ∃ e ∈ (∅ : Finset (InteriorLEdge T)),
        InteriorLEdge.threshold d₁ d₂ α β e ≤
          (InteriorLEdge.vertices e \
            ((∅ : Finset (InteriorLEdge T)).erase e).biUnion InteriorLEdge.vertices).card := by
  rintro ⟨e, he, _⟩
  exact Finset.notMem_empty e he

end Papers.arxiv_1210_5312

end
end
