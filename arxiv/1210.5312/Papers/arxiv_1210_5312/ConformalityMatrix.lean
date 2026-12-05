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
public import Papers.arxiv_1210_5312.TMesh

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Conformality Matrix, Diagonalizable T-Meshes, and Mono-Vertex Criterion

Formalizes Section 3 (global conformality conditions linear map), Section 4 (Definitions 4.1–4.2,
Lemma 4.3, and Lemma 4.6), and the combinatorial core of Section 5.2 (Theorem 5.1) of Xin Li
(*"On the dimension of splines spaces over T-meshes with smoothing cofactor-conformality method"*,
`arXiv:1210.5312`) under standard Lean axioms:

* **Interior `l`-edge incidence**: `InteriorLEdge T`, vertex sets `InteriorLEdge.vertices`,
  vanished-edge thresholds `InteriorLEdge.threshold`, and non-free interior vertices
  `RegularTMesh.nonFreeIntVertices`.
* **Global conformality linear map** (Section 3, Equations (7)–(8)):
  `conformalityMap T d₁ d₂ α β` on non-free interior vertices (with domain dimension `n_c` and
  codomain dimension `n_r` matching Table 1) and `conformalityMapFull T d₁ d₂ α β` on all interior
  vertices, together with the kernel splitting `kerConformalityFullEquiv` separating free-vertex
  degrees of freedom.
* **Vanished `l`-edges and diagonalizability** (Remark 3.2, Definitions 4.1–4.2):
  `RegularTMesh.NoVanishedLEdges`, `newVertexSet`, `newVertexCount`, and
  `RegularTMesh.IsDiagonalizable`.
* **Lemma 4.3 (`\label{lemma:four}`)**: `conformalityMap_surjective_of_diagonalizable` (full row
  rank / surjectivity of the global conformality map on a diagonalizable T-mesh; correcting the
  paper's typographical "full column rank" / `n_c ≤ n_r` to "full row rank" / `n_r ≤ n_c`,
  consistent with the paper's own block partition and Theorem 4.4) and exact kernel dimension
  `finrank_ker_conformalityMap_of_diagonalizable`.
* **Lemma 4.6 (`\label{lemma:dia}`)**: `isDiagonalizable_iff_forall_subset` characterizing
  diagonalizability via nonempty subsets of interior `l`-edges.
* **Section 5.2 mono-vertex criterion**: `isDiagonalizable_of_monoVertices` proving that if every
  horizontal (resp. vertical) interior `l`-edge has at least `N^h - 1` (resp. `N^v - 1`)
  non-endpoint mono-vertices, then `T` is diagonalizable.
-/

public section
noncomputable section

namespace Papers.arxiv_1210_5312

open scoped BigOperators

/-- Classical decidability of propositions inside `ConformalityMatrix`. -/
local instance (priority := low) instPropDecidableCM (p : Prop) : Decidable p := Classical.dec p

/-! ### 1. Interior l-Edge Type & Incidence API -/

/-- Sum type of all horizontal and vertical interior `l`-edges of a regular T-mesh `T`. -/
abbrev InteriorLEdge (T : RegularTMesh) :=
  {s // s ∈ T.hInteriorLEdges} ⊕ {s // s ∈ T.vInteriorLEdges}

/-- Finset of vertices lying on an interior `l`-edge `e`. -/
def InteriorLEdge.vertices {T : RegularTMesh} : InteriorLEdge T → Finset (ℝ × ℝ)
  | Sum.inl s => s.1.vertices.toFinset
  | Sum.inr s => s.1.vertices.toFinset

@[simp, grind =] theorem InteriorLEdge.vertices_inl {T : RegularTMesh}
    (s : {s // s ∈ T.hInteriorLEdges}) :
    InteriorLEdge.vertices (Sum.inl s : InteriorLEdge T) = s.1.vertices.toFinset := by rfl

@[simp, grind =] theorem InteriorLEdge.vertices_inr {T : RegularTMesh}
    (s : {s // s ∈ T.vInteriorLEdges}) :
    InteriorLEdge.vertices (Sum.inr s : InteriorLEdge T) = s.1.vertices.toFinset := by rfl

/-- Vanished-edge vertex threshold `N^h` or `N^v` associated to an interior `l`-edge `e`. -/
def InteriorLEdge.threshold (d₁ d₂ α β : ℕ) {T : RegularTMesh} : InteriorLEdge T → ℕ
  | Sum.inl _ => thresholdH d₁ α
  | Sum.inr _ => thresholdV d₂ β

@[simp, grind =] theorem InteriorLEdge.threshold_inl (d₁ d₂ α β : ℕ) {T : RegularTMesh}
    (s : {s // s ∈ T.hInteriorLEdges}) :
    InteriorLEdge.threshold d₁ d₂ α β (Sum.inl s : InteriorLEdge T) = thresholdH d₁ α := by rfl

@[simp, grind =] theorem InteriorLEdge.threshold_inr (d₁ d₂ α β : ℕ) {T : RegularTMesh}
    (s : {s // s ∈ T.vInteriorLEdges}) :
    InteriorLEdge.threshold d₁ d₂ α β (Sum.inr s : InteriorLEdge T) = thresholdV d₂ β := by rfl

/-- Non-free interior vertices `V \ V^+` (interior vertices on at least one interior `l`-edge). -/
def RegularTMesh.nonFreeIntVertices (T : RegularTMesh) : Finset (ℝ × ℝ) :=
  T.interiorVertices \ T.freeVertices

theorem RegularTMesh.nonFreeIntVertices_def (T : RegularTMesh) :
    T.nonFreeIntVertices = T.interiorVertices \ T.freeVertices := by rfl

@[simp, grind =] theorem RegularTMesh.mem_nonFreeIntVertices_iff {T : RegularTMesh} {v : ℝ × ℝ} :
    v ∈ T.nonFreeIntVertices ↔ v ∈ T.interiorVertices ∧ v ∉ T.freeVertices := by
  exact Finset.mem_sdiff

theorem RegularTMesh.freeVertices_subset_interiorVertices (T : RegularTMesh) :
    T.freeVertices ⊆ T.interiorVertices := fun _ hv ↦
  (T.isFreeVertex_iff.mp (T.mem_freeVertices_iff.mp hv)).1

theorem RegularTMesh.nonFreeIntVertices_subset_interiorVertices (T : RegularTMesh) :
    T.nonFreeIntVertices ⊆ T.interiorVertices := by
  rw [RegularTMesh.nonFreeIntVertices_def]; exact Finset.sdiff_subset

theorem RegularTMesh.card_nonFreeIntVertices (T : RegularTMesh) :
    T.nonFreeIntVertices.card = T.numIntVertices - T.numFreeVertices := by
  rw [RegularTMesh.nonFreeIntVertices_def, Finset.card_sdiff_of_subset
    T.freeVertices_subset_interiorVertices, T.numIntVertices_def, T.numFreeVertices_def]

theorem RegularTMesh.mem_nonFreeIntVertices_of_mem_hInteriorLEdges {T : RegularTMesh} {s : HSeg}
    (hs : s ∈ T.hInteriorLEdges) {v : ℝ × ℝ} (hv : v ∈ s.vertices) :
    v ∈ T.nonFreeIntVertices :=
  T.mem_nonFreeIntVertices_iff.mpr (T.mem_interiorVertices_of_mem_hInteriorLEdges hs hv)

theorem RegularTMesh.mem_nonFreeIntVertices_of_mem_vInteriorLEdges {T : RegularTMesh} {s : VSeg}
    (hs : s ∈ T.vInteriorLEdges) {v : ℝ × ℝ} (hv : v ∈ s.vertices) :
    v ∈ T.nonFreeIntVertices :=
  T.mem_nonFreeIntVertices_iff.mpr (T.mem_interiorVertices_of_mem_vInteriorLEdges hs hv)

theorem mem_nonFreeIntVertices_of_mem_interiorLEdge {T : RegularTMesh} {e : InteriorLEdge T}
    {v : ℝ × ℝ} (hv : v ∈ InteriorLEdge.vertices e) : v ∈ T.nonFreeIntVertices := by
  cases e with
  | inl s => exact T.mem_nonFreeIntVertices_of_mem_hInteriorLEdges s.2 (List.mem_toFinset.mp hv)
  | inr s => exact T.mem_nonFreeIntVertices_of_mem_vInteriorLEdges s.2 (List.mem_toFinset.mp hv)

theorem card_interiorLEdge (T : RegularTMesh) :
    Fintype.card (InteriorLEdge T) = T.numInteriorLEdges := by
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    T.numInteriorLEdges_def, T.numHInteriorLEdges_def, T.numVInteriorLEdges_def]

theorem card_nonFreeIntVertices_subtype (T : RegularTMesh) :
    Fintype.card {v // v ∈ T.nonFreeIntVertices} = T.numIntVertices - T.numFreeVertices := by
  rw [Fintype.card_coe, T.card_nonFreeIntVertices]

/-! ### 2. Global Conformality Conditions Linear Map `M` (Section 3) -/

/-- Codomain of the global conformality linear map: one bi-degree `(d₁, d₂ - β - 1)` polynomial per
horizontal interior `l`-edge and one bi-degree `(d₁ - α - 1, d₂)` polynomial per vertical interior
`l`-edge (Equations (7)–(8)). -/
abbrev ConformalityCodomain (T : RegularTMesh) (d₁ d₂ α β : ℕ) :=
  ({s // s ∈ T.hInteriorLEdges} → biDegreeSubmodule d₁ (d₂ - β - 1)) ×
  ({s // s ∈ T.vInteriorLEdges} → biDegreeSubmodule (d₁ - α - 1) d₂)

/-- Global conformality conditions linear map `M` on non-free interior vertex cofactors
(Section 3, Equations (7)–(8)), assembling horizontal and vertical edge conformality sums. -/
def conformalityMap (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    ({v // v ∈ T.nonFreeIntVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) →ₗ[ℝ]
      ConformalityCodomain T d₁ d₂ α β :=
  if h : α < d₁ ∧ β < d₂ then
    { toFun := fun d ↦
        (fun s ↦
          ⟨∑ v ∈ s.1.vertices.toFinset.attach,
              (d ⟨v.1, T.mem_nonFreeIntVertices_of_mem_hInteriorLEdges s.2
                (List.mem_toFinset.mp v.2)⟩).1 * xFactor v.1.1 (α + 1),
            (biDegreeSubmodule d₁ (d₂ - β - 1)).sum_mem fun v _ ↦ by
              have hm := mul_mem_biDegreeSubmodule
                (d ⟨v.1, T.mem_nonFreeIntVertices_of_mem_hInteriorLEdges s.2
                  (List.mem_toFinset.mp v.2)⟩).2
                (xFactor_mem_biDegreeSubmodule v.1.1 (α + 1))
              rwa [show (d₁ - α - 1) + (α + 1) = d₁ by omega, add_zero] at hm⟩,
         fun s ↦
          ⟨∑ v ∈ s.1.vertices.toFinset.attach,
              (d ⟨v.1, T.mem_nonFreeIntVertices_of_mem_vInteriorLEdges s.2
                (List.mem_toFinset.mp v.2)⟩).1 * yFactor v.1.2 (β + 1),
            (biDegreeSubmodule (d₁ - α - 1) d₂).sum_mem fun v _ ↦ by
              have hm := mul_mem_biDegreeSubmodule
                (d ⟨v.1, T.mem_nonFreeIntVertices_of_mem_vInteriorLEdges s.2
                  (List.mem_toFinset.mp v.2)⟩).2
                (yFactor_mem_biDegreeSubmodule v.1.2 (β + 1))
              rwa [add_zero, show (d₂ - β - 1) + (β + 1) = d₂ by omega] at hm⟩)
      map_add' := fun _ _ ↦ by
        refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_) <;>
          (ext1; simp [Finset.sum_add_distrib, add_mul])
      map_smul' := fun _ _ ↦ by
        refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_) <;>
          (ext1; simp [Finset.smul_sum]) }
  else 0

@[simp, grind =] theorem conformalityMap_fst_apply {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂)
    (d : {v // v ∈ T.nonFreeIntVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1))
    (s : {s // s ∈ T.hInteriorLEdges}) :
    ((conformalityMap T d₁ d₂ α β d).1 s).1 =
      ∑ v ∈ s.1.vertices.toFinset.attach,
        (d ⟨v.1, T.mem_nonFreeIntVertices_of_mem_hInteriorLEdges s.2
          (List.mem_toFinset.mp v.2)⟩).1 * xFactor v.1.1 (α + 1) := by
  simp [conformalityMap, hα, hβ]

@[simp, grind =] theorem conformalityMap_snd_apply {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂)
    (d : {v // v ∈ T.nonFreeIntVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1))
    (s : {s // s ∈ T.vInteriorLEdges}) :
    ((conformalityMap T d₁ d₂ α β d).2 s).1 =
      ∑ v ∈ s.1.vertices.toFinset.attach,
        (d ⟨v.1, T.mem_nonFreeIntVertices_of_mem_vInteriorLEdges s.2
          (List.mem_toFinset.mp v.2)⟩).1 * yFactor v.1.2 (β + 1) := by
  simp [conformalityMap, hα, hβ]

/-- Domain dimension `n_c = (d₁ - α)(d₂ - β)(V - V^+)` of `conformalityMap` (Table 1). -/
theorem finrank_conformalityDomain (T : RegularTMesh) {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) :
    Module.finrank ℝ
      ({v // v ∈ T.nonFreeIntVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) =
      (d₁ - α) * (d₂ - β) * (T.numIntVertices - T.numFreeVertices) := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    card_nonFreeIntVertices_subtype, smul_eq_mul, finrank_biDegreeSubmodule,
    show d₁ - α - 1 + 1 = d₁ - α by omega, show d₂ - β - 1 + 1 = d₂ - β by omega, mul_comm]

/-- Codomain dimension `n_r = (d₁ + 1)(d₂ - β) T^h + (d₂ + 1)(d₁ - α) T^v` of `conformalityMap`
(Table 1). -/
theorem finrank_conformalityCodomain (T : RegularTMesh) {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) :
    Module.finrank ℝ (ConformalityCodomain T d₁ d₂ α β) =
      (d₁ + 1) * (d₂ - β) * T.numHInteriorLEdges +
      (d₂ + 1) * (d₁ - α) * T.numVInteriorLEdges := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_coe, Fintype.card_coe, smul_eq_mul, smul_eq_mul,
    finrank_biDegreeSubmodule, finrank_biDegreeSubmodule,
    show d₁ - α - 1 + 1 = d₁ - α by omega, show d₂ - β - 1 + 1 = d₂ - β by omega,
    T.numHInteriorLEdges_def, T.numVInteriorLEdges_def]; ring

/-- Restriction linear map from all interior vertex cofactors to non-free interior vertex
cofactors. -/
def restrictNonFree (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    ({v // v ∈ T.interiorVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) →ₗ[ℝ]
      ({v // v ∈ T.nonFreeIntVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) where
  toFun d v := d ⟨v.1, T.nonFreeIntVertices_subset_interiorVertices v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem restrictNonFree_apply (T : RegularTMesh) (d₁ d₂ α β : ℕ)
    (d : {v // v ∈ T.interiorVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1))
    (v : {v // v ∈ T.nonFreeIntVertices}) :
    restrictNonFree T d₁ d₂ α β d v = d ⟨v.1, T.nonFreeIntVertices_subset_interiorVertices v.2⟩ :=
  by rfl

/-- Global conformality linear map on all interior vertex cofactors `{v // v ∈ T.interiorVertices}`,
which depends only on non-free interior vertices since free vertices lie on no interior `l`-edge. -/
def conformalityMapFull (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    ({v // v ∈ T.interiorVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) →ₗ[ℝ]
      ConformalityCodomain T d₁ d₂ α β :=
  (conformalityMap T d₁ d₂ α β).comp (restrictNonFree T d₁ d₂ α β)

theorem conformalityMapFull_def (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    conformalityMapFull T d₁ d₂ α β =
      (conformalityMap T d₁ d₂ α β).comp (restrictNonFree T d₁ d₂ α β) := by rfl

@[simp, grind =] theorem conformalityMapFull_apply (T : RegularTMesh) (d₁ d₂ α β : ℕ)
    (d : {v // v ∈ T.interiorVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) :
    conformalityMapFull T d₁ d₂ α β d =
      conformalityMap T d₁ d₂ α β (restrictNonFree T d₁ d₂ α β d) := by rfl

/-- Canonical linear equivalence splitting the kernel of `conformalityMapFull` into free-vertex
cofactors and the kernel of `conformalityMap` on non-free interior vertices. -/
def kerConformalityFullEquiv (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    LinearMap.ker (conformalityMapFull T d₁ d₂ α β) ≃ₗ[ℝ]
      ({v // v ∈ T.freeVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) ×
      LinearMap.ker (conformalityMap T d₁ d₂ α β) where
  toFun x := (fun v ↦ x.1 ⟨v.1, T.freeVertices_subset_interiorVertices v.2⟩,
    ⟨restrictNonFree T d₁ d₂ α β x.1, x.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p :=
    ⟨fun v ↦ if hv : v.1 ∈ T.freeVertices then p.1 ⟨v.1, hv⟩
        else p.2.1 ⟨v.1, T.mem_nonFreeIntVertices_iff.mpr ⟨v.2, hv⟩⟩, by
      change conformalityMap T d₁ d₂ α β _ = 0
      have hres : restrictNonFree T d₁ d₂ α β
          (fun v ↦ if hv : v.1 ∈ T.freeVertices then p.1 ⟨v.1, hv⟩
            else p.2.1 ⟨v.1, T.mem_nonFreeIntVertices_iff.mpr ⟨v.2, hv⟩⟩) = p.2.1 := by
        funext v
        rw [restrictNonFree_apply,
          dite_eq_right_of_eq_false (eq_false (T.mem_nonFreeIntVertices_iff.mp v.2).2)]
      rw [hres]; exact p.2.2⟩
  left_inv x := by ext v; by_cases hv : v.1 ∈ T.freeVertices <;> simp [hv]
  right_inv p := by
    refine Prod.ext (funext fun v ↦ by simp [v.2]) ?_
    apply Subtype.ext; funext v
    exact dite_eq_right_of_eq_false (eq_false (T.mem_nonFreeIntVertices_iff.mp v.2).2)

/-- Kernel dimension of `conformalityMapFull` splits as free-vertex degrees of freedom plus
`finrank (ker conformalityMap)`. -/
theorem finrank_ker_conformalityMapFull (T : RegularTMesh) {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) :
    Module.finrank ℝ (LinearMap.ker (conformalityMapFull T d₁ d₂ α β)) =
      T.numFreeVertices * (d₁ - α) * (d₂ - β) +
      Module.finrank ℝ (LinearMap.ker (conformalityMap T d₁ d₂ α β)) := by
  have hsurj_res : Function.Surjective (restrictNonFree T d₁ d₂ α β) := fun d ↦
    ⟨fun v ↦ if hv : v.1 ∈ T.nonFreeIntVertices then d ⟨v.1, hv⟩ else 0, by
      funext v; rw [restrictNonFree_apply]; exact dite_eq_left_of_eq_true (eq_true v.2)⟩
  have hrange : LinearMap.range (conformalityMapFull T d₁ d₂ α β) =
      LinearMap.range (conformalityMap T d₁ d₂ α β) := by
    rw [conformalityMapFull_def, LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj_res,
      Submodule.map_top]
  have h1 := LinearMap.finrank_range_add_finrank_ker (conformalityMapFull T d₁ d₂ α β)
  have h2 := LinearMap.finrank_range_add_finrank_ker (conformalityMap T d₁ d₂ α β)
  rw [hrange] at h1
  have hdomFull : Module.finrank ℝ
      ({v // v ∈ T.interiorVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) =
      (d₁ - α) * (d₂ - β) * T.numIntVertices := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, finrank_biDegreeSubmodule, show d₁ - α - 1 + 1 = d₁ - α by omega,
      show d₂ - β - 1 + 1 = d₂ - β by omega, T.numIntVertices_def, mul_comm]
  rw [hdomFull] at h1; rw [finrank_conformalityDomain T hα hβ] at h2
  have hle : T.numFreeVertices ≤ T.numIntVertices := by
    rw [T.numFreeVertices_def, T.numIntVertices_def]
    exact Finset.card_le_card T.freeVertices_subset_interiorVertices
  have hmul : (d₁ - α) * (d₂ - β) * T.numIntVertices =
      T.numFreeVertices * (d₁ - α) * (d₂ - β) +
      (d₁ - α) * (d₂ - β) * (T.numIntVertices - T.numFreeVertices) := by
    have : T.numIntVertices = T.numFreeVertices + (T.numIntVertices - T.numFreeVertices) := by omega
    conv_lhs => rw [this]
    ring
  omega

/-! ### 3. Vanished l-Edges & Diagonalizable T-Meshes (Remark 3.2, Definitions 4.1–4.2) -/

/-- A regular T-mesh has no vanished `l`-edges if every horizontal (resp. vertical) interior
`l`-edge has at least `N^h` (resp. `N^v`) vertices (Remark 3.2). -/
def RegularTMesh.NoVanishedLEdges (T : RegularTMesh) (d₁ d₂ α β : ℕ) : Prop :=
  (∀ s ∈ T.hInteriorLEdges, thresholdH d₁ α ≤ s.vertices.length) ∧
  (∀ s ∈ T.vInteriorLEdges, thresholdV d₂ β ≤ s.vertices.length)

theorem RegularTMesh.noVanishedLEdges_iff (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    T.NoVanishedLEdges d₁ d₂ α β ↔
      (∀ s ∈ T.hInteriorLEdges, thresholdH d₁ α ≤ s.vertices.length) ∧
      (∀ s ∈ T.vInteriorLEdges, thresholdV d₂ β ≤ s.vertices.length) := by rfl

/-- Vertices on the `j`-th interior `l`-edge `ord j` that do not lie on any earlier interior
`l`-edge `ord k` (`k < j`) (Definition 4.1). -/
def newVertexSet {T : RegularTMesh}
    (ord : Fin (Fintype.card (InteriorLEdge T)) ≃ InteriorLEdge T)
    (j : Fin (Fintype.card (InteriorLEdge T))) : Finset (ℝ × ℝ) :=
  InteriorLEdge.vertices (ord j) \
    (Finset.univ.filter (· < j)).biUnion (fun k ↦ InteriorLEdge.vertices (ord k))

theorem newVertexSet_def {T : RegularTMesh}
    (ord : Fin (Fintype.card (InteriorLEdge T)) ≃ InteriorLEdge T)
    (j : Fin (Fintype.card (InteriorLEdge T))) :
    newVertexSet ord j =
      InteriorLEdge.vertices (ord j) \
        (Finset.univ.filter (· < j)).biUnion (fun k ↦ InteriorLEdge.vertices (ord k)) := by rfl

/-- The `j`-th entry `ν^i_j` of the new-vertex-vector for ordering `ord` (Definition 4.1). -/
def newVertexCount {T : RegularTMesh}
    (ord : Fin (Fintype.card (InteriorLEdge T)) ≃ InteriorLEdge T)
    (j : Fin (Fintype.card (InteriorLEdge T))) : ℕ :=
  (newVertexSet ord j).card

theorem newVertexCount_def {T : RegularTMesh}
    (ord : Fin (Fintype.card (InteriorLEdge T)) ≃ InteriorLEdge T)
    (j : Fin (Fintype.card (InteriorLEdge T))) :
    newVertexCount ord j = (newVertexSet ord j).card := by rfl

/-- A T-mesh is diagonalizable for `(d₁, d₂, α, β)` if there exists an ordering of all interior
`l`-edges whose new-vertex-vector satisfies `ν_j ≥ N^h` on horizontal `l`-edges and `ν_j ≥ N^v`
on vertical `l`-edges (Definition 4.2). -/
def RegularTMesh.IsDiagonalizable (T : RegularTMesh) (d₁ d₂ α β : ℕ) : Prop :=
  ∃ ord : Fin (Fintype.card (InteriorLEdge T)) ≃ InteriorLEdge T,
    ∀ j, InteriorLEdge.threshold d₁ d₂ α β (ord j) ≤ newVertexCount ord j

theorem RegularTMesh.isDiagonalizable_iff (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    T.IsDiagonalizable d₁ d₂ α β ↔
      ∃ ord : Fin (Fintype.card (InteriorLEdge T)) ≃ InteriorLEdge T,
        ∀ j, InteriorLEdge.threshold d₁ d₂ α β (ord j) ≤ newVertexCount ord j := by rfl

/-- Diagonalizability implies there are no vanished interior `l`-edges. -/
theorem RegularTMesh.IsDiagonalizable.noVanishedLEdges {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hdiag : T.IsDiagonalizable d₁ d₂ α β) : T.NoVanishedLEdges d₁ d₂ α β := by
  obtain ⟨ord, hord⟩ := hdiag
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hj := hord (ord.symm (Sum.inl ⟨s, hs⟩))
    rw [Equiv.apply_symm_apply, InteriorLEdge.threshold_inl, newVertexCount_def] at hj
    have hsub : newVertexSet ord (ord.symm (Sum.inl ⟨s, hs⟩)) ⊆ s.vertices.toFinset := by
      rw [newVertexSet_def, Equiv.apply_symm_apply, InteriorLEdge.vertices_inl]
      exact Finset.sdiff_subset
    calc thresholdH d₁ α ≤ (newVertexSet ord _).card := hj
      _ ≤ s.vertices.toFinset.card := Finset.card_le_card hsub
      _ = s.vertices.length :=
        List.toFinset_card_of_nodup (T.hSeg_spec (T.mem_hInteriorLEdges_iff.mp hs).1).2.2.1
  · have hj := hord (ord.symm (Sum.inr ⟨s, hs⟩))
    rw [Equiv.apply_symm_apply, InteriorLEdge.threshold_inr, newVertexCount_def] at hj
    have hsub : newVertexSet ord (ord.symm (Sum.inr ⟨s, hs⟩)) ⊆ s.vertices.toFinset := by
      rw [newVertexSet_def, Equiv.apply_symm_apply, InteriorLEdge.vertices_inr]
      exact Finset.sdiff_subset
    calc thresholdV d₂ β ≤ (newVertexSet ord _).card := hj
      _ ≤ s.vertices.toFinset.card := Finset.card_le_card hsub
      _ = s.vertices.length :=
        List.toFinset_card_of_nodup (T.vSeg_spec (T.mem_vInteriorLEdges_iff.mp hs).1).2.2.1

/-! ### 4. Surjectivity / Full Row Rank of `conformalityMap` (Lemma 4.3) -/

private lemma fst_injOn_hSeg_vertices {T : RegularTMesh} {s : HSeg} (hs : s ∈ T.hSegs) :
    Set.InjOn Prod.fst (s.vertices.toFinset : Set (ℝ × ℝ)) := fun v₁ hv₁ v₂ hv₂ hx ↦ by
  have hy := (T.hSeg_spec hs).2.2.2.2.2.2.2.1
  exact Prod.ext hx ((hy v₁ (List.mem_toFinset.mp hv₁)).1.trans
    (hy v₂ (List.mem_toFinset.mp hv₂)).1.symm)

private lemma snd_injOn_vSeg_vertices {T : RegularTMesh} {s : VSeg} (hs : s ∈ T.vSegs) :
    Set.InjOn Prod.snd (s.vertices.toFinset : Set (ℝ × ℝ)) := fun v₁ hv₁ v₂ hv₂ hy ↦ by
  have hx := (T.vSeg_spec hs).2.2.2.2.2.2.2.1
  exact Prod.ext ((hx v₁ (List.mem_toFinset.mp hv₁)).1.trans
    (hx v₂ (List.mem_toFinset.mp hv₂)).1.symm) hy

private lemma sum_attach_supported_eq {S A : Finset (ℝ × ℝ)} (hS : S ⊆ A)
    (eFin : Fin S.card ≃ {v // v ∈ S}) (d₁ d₂ α β : ℕ)
    (g : Fin S.card → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1))
    (fac : ℝ × ℝ → MvPolynomial (Fin 2) ℝ) :
    ∑ v ∈ A.attach,
        ((if hv : v.1 ∈ S then g (eFin.symm ⟨v.1, hv⟩) else 0) :
          biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)).1 * fac v.1 =
      ∑ i : Fin S.card, (g i).1 * fac (eFin i).1 := by
  have hsplit : ∑ v ∈ A.attach,
      ((if hv : v.1 ∈ S then g (eFin.symm ⟨v.1, hv⟩) else 0) :
        biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)).1 * fac v.1 =
      ∑ v ∈ A.attach.filter (fun v ↦ v.1 ∈ S),
        ((if hv : v.1 ∈ S then g (eFin.symm ⟨v.1, hv⟩) else 0) :
          biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)).1 * fac v.1 := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
    have hv' : v.1 ∉ S := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩)
    simp [hv']
  rw [hsplit]
  refine Finset.sum_bij (fun v hv ↦ eFin.symm ⟨v.1, (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb hab ↦ Subtype.ext <|
      congrArg (Subtype.val : {v // v ∈ S} → ℝ × ℝ) (eFin.symm.injective hab))
    (fun i _ ↦ ⟨⟨(eFin i).1, hS (eFin i).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (eFin i).2⟩, by simp⟩)
    (fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2])

private lemma exists_perturbation_hSeg {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) (s : {s // s ∈ T.hInteriorLEdges})
    {S : Finset (ℝ × ℝ)} (hS_sub : S ⊆ s.1.vertices.toFinset)
    (hS_card : thresholdH d₁ α ≤ S.card) (r : biDegreeSubmodule d₁ (d₂ - β - 1)) :
    ∃ δ : {v // v ∈ T.nonFreeIntVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1),
      (∀ v, v.1 ∉ S → δ v = 0) ∧ (conformalityMap T d₁ d₂ α β δ).1 s = r := by
  let eFin : Fin S.card ≃ {v // v ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hx : Function.Injective (fun i : Fin S.card ↦ (eFin i).1.1) := fun i j hij ↦
    eFin.injective (Subtype.ext <| fst_injOn_hSeg_vertices (T.mem_hInteriorLEdges_iff.mp s.2).1
      (hS_sub (eFin i).2) (hS_sub (eFin j).2) hij)
  obtain ⟨g, hg⟩ := horizEdgeMap_surjective (d₁ := d₁) (d₂ := d₂) (α := α) (β := β)
    hα hx hS_card r
  refine ⟨fun v ↦ if hv : v.1 ∈ S then g (eFin.symm ⟨v.1, hv⟩) else 0,
    fun v hv ↦ dite_eq_right_iff.mpr fun h ↦ (hv h).elim, ?_⟩
  ext1; rw [conformalityMap_fst_apply hα hβ,
    sum_attach_supported_eq hS_sub eFin d₁ d₂ α β g (fun v ↦ xFactor v.1 (α + 1)),
    ← hg, horizEdgeMap_apply hα]

private lemma exists_perturbation_vSeg {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) (s : {s // s ∈ T.vInteriorLEdges})
    {S : Finset (ℝ × ℝ)} (hS_sub : S ⊆ s.1.vertices.toFinset)
    (hS_card : thresholdV d₂ β ≤ S.card) (r : biDegreeSubmodule (d₁ - α - 1) d₂) :
    ∃ δ : {v // v ∈ T.nonFreeIntVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1),
      (∀ v, v.1 ∉ S → δ v = 0) ∧ (conformalityMap T d₁ d₂ α β δ).2 s = r := by
  let eFin : Fin S.card ≃ {v // v ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hy : Function.Injective (fun i : Fin S.card ↦ (eFin i).1.2) := fun i j hij ↦
    eFin.injective (Subtype.ext <| snd_injOn_vSeg_vertices (T.mem_vInteriorLEdges_iff.mp s.2).1
      (hS_sub (eFin i).2) (hS_sub (eFin j).2) hij)
  obtain ⟨g, hg⟩ := vertEdgeMap_surjective (d₁ := d₁) (d₂ := d₂) (α := α) (β := β)
    hβ hy hS_card r
  refine ⟨fun v ↦ if hv : v.1 ∈ S then g (eFin.symm ⟨v.1, hv⟩) else 0,
    fun v hv ↦ dite_eq_right_iff.mpr fun h ↦ (hv h).elim, ?_⟩
  ext1; rw [conformalityMap_snd_apply hα hβ,
    sum_attach_supported_eq hS_sub eFin d₁ d₂ α β g (fun v ↦ yFactor v.2 (β + 1)),
    ← hg, vertEdgeMap_apply hβ]

private lemma conformalityMap_eq_zero_of_disjoint {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂)
    {δ : {v // v ∈ T.nonFreeIntVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)}
    {S : Finset (ℝ × ℝ)} (hsupp : ∀ v, v.1 ∉ S → δ v = 0) :
    (∀ s : {s // s ∈ T.hInteriorLEdges}, Disjoint S s.1.vertices.toFinset →
      (conformalityMap T d₁ d₂ α β δ).1 s = 0) ∧
    (∀ s : {s // s ∈ T.vInteriorLEdges}, Disjoint S s.1.vertices.toFinset →
      (conformalityMap T d₁ d₂ α β δ).2 s = 0) := by
  refine ⟨fun s hdisj ↦ ?_, fun s hdisj ↦ ?_⟩
  · ext1; rw [conformalityMap_fst_apply hα hβ]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [hsupp ⟨v.1, _⟩ (Finset.disjoint_right.mp hdisj v.2)]; simp
  · ext1; rw [conformalityMap_snd_apply hα hβ]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [hsupp ⟨v.1, _⟩ (Finset.disjoint_right.mp hdisj v.2)]; simp

/-- Lemma 4.3 (`\label{lemma:four}`): if a regular T-mesh `T` is diagonalizable for
`(d₁, d₂, α, β)` with `α < d₁` and `β < d₂`, then the global conformality linear map `M` is
surjective (has full row rank, correcting the paper's typographical "full column rank"). -/
theorem conformalityMap_surjective_of_diagonalizable {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) (hdiag : T.IsDiagonalizable d₁ d₂ α β) :
    Function.Surjective (conformalityMap T d₁ d₂ α β) := by
  obtain ⟨ord, hord⟩ := hdiag
  intro b
  let satisfies (d : {v // v ∈ T.nonFreeIntVertices} →
      biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1))
      (k : Fin (Fintype.card (InteriorLEdge T))) : Prop :=
    match ord k with
    | Sum.inl s => (conformalityMap T d₁ d₂ α β d).1 s = b.1 s
    | Sum.inr s => (conformalityMap T d₁ d₂ α β d).2 s = b.2 s
  have hind : ∀ m : ℕ, m ≤ Fintype.card (InteriorLEdge T) →
      ∃ d, ∀ k : Fin (Fintype.card (InteriorLEdge T)), k.1 < m → satisfies d k := by
    intro m; induction m with
    | zero => intro _; exact ⟨0, fun k hk ↦ (Nat.not_lt_zero _ hk).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨d, hd⟩ := ih (Nat.le_of_succ_le hm)
      let j : Fin (Fintype.card (InteriorLEdge T)) := ⟨m, hm⟩
      let Sj := newVertexSet ord j
      have hSj_disj : ∀ k : Fin (Fintype.card (InteriorLEdge T)), k < j →
          Disjoint Sj (InteriorLEdge.vertices (ord k)) := fun k hkj ↦ by
        rw [Finset.disjoint_left]; intro v hvS hvk
        exact (Finset.mem_sdiff.mp hvS).2
          (Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, hvk⟩)
      have hstep : ∃ δ, (∀ v, v.1 ∉ Sj → δ v = 0) ∧ satisfies (d + δ) j := by
        have hcard := hord j; rw [newVertexCount_def] at hcard
        cases hj_eq : ord j with
        | inl s =>
          rw [hj_eq, InteriorLEdge.threshold_inl] at hcard
          have hsub : Sj ⊆ s.1.vertices.toFinset := by
            have : Sj ⊆ InteriorLEdge.vertices (ord j) := Finset.sdiff_subset
            rwa [hj_eq, InteriorLEdge.vertices_inl] at this
          obtain ⟨δ, hδ_supp, hδ_eq⟩ := exists_perturbation_hSeg hα hβ s hsub hcard
            (b.1 s - (conformalityMap T d₁ d₂ α β d).1 s)
          refine ⟨δ, hδ_supp, ?_⟩
          dsimp only [satisfies]; rw [hj_eq]; dsimp only
          rw [map_add, Prod.fst_add, Pi.add_apply, hδ_eq]; abel
        | inr s =>
          rw [hj_eq, InteriorLEdge.threshold_inr] at hcard
          have hsub : Sj ⊆ s.1.vertices.toFinset := by
            have : Sj ⊆ InteriorLEdge.vertices (ord j) := Finset.sdiff_subset
            rwa [hj_eq, InteriorLEdge.vertices_inr] at this
          obtain ⟨δ, hδ_supp, hδ_eq⟩ := exists_perturbation_vSeg hα hβ s hsub hcard
            (b.2 s - (conformalityMap T d₁ d₂ α β d).2 s)
          refine ⟨δ, hδ_supp, ?_⟩
          dsimp only [satisfies]; rw [hj_eq]; dsimp only
          rw [map_add, Prod.snd_add, Pi.add_apply, hδ_eq]; abel
      obtain ⟨δ, hδ_supp, hδ_j⟩ := hstep
      refine ⟨d + δ, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · have hkj : k < j := hlt
        have hzero := conformalityMap_eq_zero_of_disjoint hα hβ hδ_supp
        have hdk := hd k hlt
        dsimp only [satisfies] at hdk ⊢
        cases hk_eq : ord k with
        | inl s =>
          rw [hk_eq] at hdk; dsimp only at hdk ⊢
          have hdisj : Disjoint Sj s.1.vertices.toFinset := by
            have := hSj_disj k hkj; rwa [hk_eq, InteriorLEdge.vertices_inl] at this
          rw [map_add, Prod.fst_add, Pi.add_apply, hzero.1 s hdisj, add_zero, hdk]
        | inr s =>
          rw [hk_eq] at hdk; dsimp only at hdk ⊢
          have hdisj : Disjoint Sj s.1.vertices.toFinset := by
            have := hSj_disj k hkj; rwa [hk_eq, InteriorLEdge.vertices_inr] at this
          rw [map_add, Prod.snd_add, Pi.add_apply, hzero.2 s hdisj, add_zero, hdk]
      · exact (Fin.ext heq : k = j) ▸ hδ_j
  obtain ⟨d, hd⟩ := hind (Fintype.card (InteriorLEdge T)) le_rfl
  refine ⟨d, Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)⟩
  · have h := hd (ord.symm (Sum.inl s)) (ord.symm (Sum.inl s)).2
    dsimp only [satisfies] at h; rwa [Equiv.apply_symm_apply] at h
  · have h := hd (ord.symm (Sum.inr s)) (ord.symm (Sum.inr s)).2
    dsimp only [satisfies] at h; rwa [Equiv.apply_symm_apply] at h

/-- Rank-nullity identity for `conformalityMap` on a diagonalizable T-mesh:
`dim(ker M) + n_r = n_c` (Theorem 4.4 proof). -/
theorem finrank_ker_conformalityMap_add_of_diagonalizable {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) (hdiag : T.IsDiagonalizable d₁ d₂ α β) :
    Module.finrank ℝ (LinearMap.ker (conformalityMap T d₁ d₂ α β)) +
      ((d₁ + 1) * (d₂ - β) * T.numHInteriorLEdges +
       (d₂ + 1) * (d₁ - α) * T.numVInteriorLEdges) =
      (d₁ - α) * (d₂ - β) * (T.numIntVertices - T.numFreeVertices) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (conformalityMap T d₁ d₂ α β)
  rw [LinearMap.range_eq_top.mpr (conformalityMap_surjective_of_diagonalizable hα hβ hdiag),
    finrank_top, finrank_conformalityCodomain T hα hβ, finrank_conformalityDomain T hα hβ] at hrk
  omega

/-- Dimension of the conformality kernel `dim(ker M) = n_c - n_r` on a diagonalizable T-mesh
(Theorem 4.4 proof). -/
theorem finrank_ker_conformalityMap_of_diagonalizable {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) (hdiag : T.IsDiagonalizable d₁ d₂ α β) :
    Module.finrank ℝ (LinearMap.ker (conformalityMap T d₁ d₂ α β)) =
      (d₁ - α) * (d₂ - β) * (T.numIntVertices - T.numFreeVertices) -
      ((d₁ + 1) * (d₂ - β) * T.numHInteriorLEdges +
       (d₂ + 1) * (d₁ - α) * T.numVInteriorLEdges) := by
  have h := finrank_ker_conformalityMap_add_of_diagonalizable hα hβ hdiag; omega

/-! ### 5. Subset Characterization of Diagonalizability (Lemma 4.6) -/

private lemma exists_subset_ordering {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hsub : ∀ S : Finset (InteriorLEdge T), S.Nonempty →
      ∃ e ∈ S, InteriorLEdge.threshold d₁ d₂ α β e ≤
        (InteriorLEdge.vertices e \ (S.erase e).biUnion InteriorLEdge.vertices).card) :
    ∀ (n : ℕ) (S : Finset (InteriorLEdge T)), S.card = n →
      ∃ ord : Fin n ≃ {e // e ∈ S},
        ∀ j : Fin n, InteriorLEdge.threshold d₁ d₂ α β (ord j).1 ≤
          (InteriorLEdge.vertices (ord j).1 \
            (Finset.univ.filter (· < j)).biUnion
              (fun k ↦ InteriorLEdge.vertices (ord k).1)).card := by
  intro n; induction n with
  | zero =>
    intro S hS; have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    refine ⟨⟨fun j ↦ (Nat.not_lt_zero _ j.2).elim,
      fun e ↦ (by rw [hSe] at e; exact (Finset.notMem_empty _ e.2).elim),
      fun j ↦ (Nat.not_lt_zero _ j.2).elim,
      fun e ↦ (by rw [hSe] at e; exact (Finset.notMem_empty _ e.2).elim)⟩,
      fun j ↦ (Nat.not_lt_zero _ j.2).elim⟩
  | succ n ih =>
    intro S hS
    obtain ⟨e, heS, he_card⟩ := hsub S (Finset.card_pos.mp (by omega))
    have hcard_erase : (S.erase e).card = n := by rw [Finset.card_erase_of_mem heS, hS]; simp
    obtain ⟨ord', hord'⟩ := ih (S.erase e) hcard_erase
    let toFun : Fin (n + 1) → {x // x ∈ S} := fun j ↦
      if hj : j.1 < n then ⟨(ord' ⟨j.1, hj⟩).1, Finset.mem_of_mem_erase (ord' ⟨j.1, hj⟩).2⟩
      else ⟨e, heS⟩
    let invFun : {x // x ∈ S} → Fin (n + 1) := fun x ↦
      if hx : x.1 = e then Fin.last n
      else (ord'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).castSucc
    have hleft : Function.LeftInverse invFun toFun := fun j ↦ by
      dsimp only [toFun, invFun]
      by_cases hj : j.1 < n
      · have hne : (ord' ⟨j.1, hj⟩).1 ≠ e := (Finset.mem_erase.mp (ord' ⟨j.1, hj⟩).2).1
        simp [hj, hne]
      · simp only [hj, ↓reduceDIte]
        ext; have := j.2; dsimp [Fin.last]; omega
    have hright : Function.RightInverse invFun toFun := fun x ↦ by
      dsimp only [toFun, invFun]
      by_cases hx : x.1 = e
      · simp only [hx, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
        exact Subtype.ext hx.symm
      · simp only [hx, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta]
        exact Subtype.ext (congrArg (Subtype.val : {y // y ∈ S.erase e} → InteriorLEdge T)
          (ord'.apply_symm_apply ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩))
    let ord : Fin (n + 1) ≃ {x // x ∈ S} := ⟨toFun, invFun, hleft, hright⟩
    refine ⟨ord, fun j ↦ ?_⟩
    by_cases hj : j.1 < n
    · have hord_j : (ord j).1 = (ord' ⟨j.1, hj⟩).1 := by simp [ord, toFun, hj]
      rw [hord_j]
      have hbi : (Finset.univ.filter (· < j)).biUnion (fun k ↦ InteriorLEdge.vertices (ord k).1) =
          (Finset.univ.filter (· < (⟨j.1, hj⟩ : Fin n))).biUnion
            (fun k ↦ InteriorLEdge.vertices (ord' k).1) := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hkj, hvk⟩
          have hklt : k.1 < n := lt_trans hkj hj
          exact ⟨⟨k.1, hklt⟩, hkj, by simpa [ord, toFun, hklt] using hvk⟩
        · rintro ⟨k, hkj, hvk⟩
          exact ⟨k.castSucc, hkj, by simpa [ord, toFun, k.2] using hvk⟩
      rw [hbi]; exact hord' ⟨j.1, hj⟩
    · have hj_eq : j = Fin.last n := Fin.ext (by have := j.2; dsimp [Fin.last]; omega)
      have hord_j : (ord j).1 = e := by simp [ord, toFun, hj]
      rw [hord_j]
      have hbi : (Finset.univ.filter (· < j)).biUnion (fun k ↦ InteriorLEdge.vertices (ord k).1) =
          (S.erase e).biUnion InteriorLEdge.vertices := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hkj, hvk⟩
          have hklt : k.1 < n := by rw [hj_eq] at hkj; exact hkj
          exact ⟨(ord' ⟨k.1, hklt⟩).1, (ord' ⟨k.1, hklt⟩).2, by simpa [ord, toFun, hklt] using hvk⟩
        · rintro ⟨x, hx, hvx⟩
          let k0 : Fin n := ord'.symm ⟨x, hx⟩
          refine ⟨k0.castSucc, ?_, ?_⟩
          · rw [hj_eq]; exact k0.2
          · have hval : (ord k0.castSucc).1 = x := by
              change (toFun k0.castSucc).1 = x
              simp only [toFun, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta]
              exact congrArg Subtype.val (ord'.apply_symm_apply ⟨x, hx⟩)
            rwa [hval]
      rw [hbi]; exact he_card

/-- Lemma 4.6 (`\label{lemma:dia}`): a regular T-mesh `T` is diagonalizable if and only if every
nonempty subset `S` of interior `l`-edges contains an interior `l`-edge `e ∈ S` having at least
`e.threshold` vertices not lying on any other interior `l`-edge of `S`. -/
theorem isDiagonalizable_iff_forall_subset (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    T.IsDiagonalizable d₁ d₂ α β ↔
      ∀ S : Finset (InteriorLEdge T), S.Nonempty →
        ∃ e ∈ S, InteriorLEdge.threshold d₁ d₂ α β e ≤
          (InteriorLEdge.vertices e \ (S.erase e).biUnion InteriorLEdge.vertices).card := by
  constructor
  · rintro ⟨ord, hord⟩ S hS
    let idxSet : Finset (Fin (Fintype.card (InteriorLEdge T))) := S.image ord.symm
    have hne : idxSet.Nonempty := hS.image _
    let j := idxSet.max' hne
    obtain ⟨e, heS, he_eq⟩ := Finset.mem_image.mp (Finset.max'_mem idxSet hne)
    have hord_j : ord j = e := by
      change ord (idxSet.max' hne) = e; rw [← he_eq, Equiv.apply_symm_apply]
    refine ⟨e, heS, ?_⟩
    have hsub : newVertexSet ord j ⊆
        InteriorLEdge.vertices e \ (S.erase e).biUnion InteriorLEdge.vertices := by
      intro v hv
      rw [newVertexSet_def, Finset.mem_sdiff, hord_j] at hv
      refine Finset.mem_sdiff.mpr ⟨hv.1, fun hmem ↦ hv.2 ?_⟩
      obtain ⟨e', he', hve'⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨hne', he'S⟩ := Finset.mem_erase.mp he'
      have hle : ord.symm e' ≤ j := Finset.le_max' idxSet _ (Finset.mem_image_of_mem _ he'S)
      have hlt : ord.symm e' < j := lt_of_le_of_ne hle fun h ↦ hne' (by
        have := congrArg ord h; rwa [Equiv.apply_symm_apply, hord_j] at this)
      exact Finset.mem_biUnion.mpr ⟨ord.symm e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        by rwa [Equiv.apply_symm_apply]⟩
    have hj_bound := hord j
    rw [hord_j, newVertexCount_def] at hj_bound
    exact hj_bound.trans (Finset.card_le_card hsub)
  · intro hsub
    obtain ⟨ordU, hordU⟩ := exists_subset_ordering hsub (Fintype.card (InteriorLEdge T))
      Finset.univ Finset.card_univ
    let ord : Fin (Fintype.card (InteriorLEdge T)) ≃ InteriorLEdge T :=
      ordU.trans (Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _)
    refine ⟨ord, fun j ↦ ?_⟩
    simpa [ord, newVertexCount_def, newVertexSet_def] using hordU j

/-! ### 6. Mono-Vertex Criterion Implies Diagonalizability (Section 5.2, Theorem 5.1) -/

/-- Non-endpoint mono-vertices lying on a horizontal segment `s` in `T`. -/
def HSeg.interiorMonoVertices (T : RegularTMesh) (s : HSeg) : Finset (ℝ × ℝ) :=
  (s.vertices.toFinset \ {s.leftEndpoint, s.rightEndpoint}).filter T.isMonoVertex

theorem HSeg.interiorMonoVertices_def (T : RegularTMesh) (s : HSeg) :
    s.interiorMonoVertices T =
      (s.vertices.toFinset \ {s.leftEndpoint, s.rightEndpoint}).filter T.isMonoVertex := by rfl

@[simp, grind =]
theorem HSeg.mem_interiorMonoVertices_iff {T : RegularTMesh} {s : HSeg} {v : ℝ × ℝ} :
    v ∈ s.interiorMonoVertices T ↔
      v ∈ s.vertices ∧ v ≠ s.leftEndpoint ∧ v ≠ s.rightEndpoint ∧ T.isMonoVertex v := by
  simp [HSeg.interiorMonoVertices_def, and_assoc]

/-- Non-endpoint mono-vertices lying on a vertical segment `s` in `T`. -/
def VSeg.interiorMonoVertices (T : RegularTMesh) (s : VSeg) : Finset (ℝ × ℝ) :=
  (s.vertices.toFinset \ {s.botEndpoint, s.topEndpoint}).filter T.isMonoVertex

theorem VSeg.interiorMonoVertices_def (T : RegularTMesh) (s : VSeg) :
    s.interiorMonoVertices T =
      (s.vertices.toFinset \ {s.botEndpoint, s.topEndpoint}).filter T.isMonoVertex := by rfl

@[simp, grind =]
theorem VSeg.mem_interiorMonoVertices_iff {T : RegularTMesh} {s : VSeg} {v : ℝ × ℝ} :
    v ∈ s.interiorMonoVertices T ↔
      v ∈ s.vertices ∧ v ≠ s.botEndpoint ∧ v ≠ s.topEndpoint ∧ T.isMonoVertex v := by
  simp [VSeg.interiorMonoVertices_def, and_assoc]

private lemma hSeg_rightEndpoint_mem {T : RegularTMesh} {s : HSeg} (hs : s ∈ T.hSegs) :
    s.rightEndpoint ∈ s.vertices := by
  have hspec := T.hSeg_spec hs
  rw [hspec.2.2.2.2.1, HSeg.rightEndpoint_def]
  refine List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨s.edges.getLast hspec.1, List.getLast_mem hspec.1, ?_⟩)
  rw [hspec.2.2.2.2.2.2.2.2.2.2.2 hspec.1]

private lemma vSeg_botEndpoint_mem {T : RegularTMesh} {s : VSeg} (hs : s ∈ T.vSegs) :
    s.botEndpoint ∈ s.vertices := by
  rw [(T.vSeg_spec hs).2.2.2.2.1, VSeg.botEndpoint_def]; exact List.mem_cons_self

private lemma vSeg_y₀_lt_of_mem_not_bot {T : RegularTMesh} {s : VSeg} (hs : s ∈ T.vSegs)
    {v : ℝ × ℝ} (hv : v ∈ s.vertices) (hne : v ≠ s.botEndpoint) : s.y₀ < v.2 := by
  have hspec := T.vSeg_spec hs
  rw [hspec.2.2.2.2.1] at hv
  rcases List.mem_cons.mp hv with rfl | hv_tail
  · exact (hne s.botEndpoint_def.symm).elim
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv_tail
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hmono : ∀ j (hj : j < s.edges.length), s.y₀ ≤ (s.edges[j]).y₀ := by
      intro j; induction j with
      | zero =>
        intro hj
        have hhead := hspec.2.2.2.2.2.2.2.2.2.2.1 hspec.1
        rw [List.head_eq_getElem_zero] at hhead; exact hhead.symm.le
      | succ j ih =>
        intro hj
        have hprev := ih (Nat.lt_of_succ_lt hj)
        have hch := hspec.2.2.2.2.2.2.2.2.2.1 j hj
        linarith [(s.edges[j]'(Nat.lt_of_succ_lt hj)).hy]
    exact lt_of_le_of_lt (hmono i hi) (s.edges[i]).hy

private lemma hSeg_interiorMono_subset_unique {T : RegularTMesh} {s : {s // s ∈ T.hInteriorLEdges}}
    {S : Finset (InteriorLEdge T)} :
    s.1.interiorMonoVertices T ⊆
      InteriorLEdge.vertices (Sum.inl s : InteriorLEdge T) \
        (S.erase (Sum.inl s)).biUnion InteriorLEdge.vertices := by
  intro v hv
  obtain ⟨hvs, _, _, hmono⟩ := HSeg.mem_interiorMonoVertices_iff.mp hv
  refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hvs, fun hmem ↦ ?_⟩
  obtain ⟨e', he', hve'⟩ := Finset.mem_biUnion.mp hmem
  have hne : e' ≠ Sum.inl s := (Finset.mem_erase.mp he').1
  cases e' with
  | inl s' =>
    have hsne : s.1 ≠ s'.1 := fun h ↦ hne (congrArg Sum.inl (Subtype.ext h.symm))
    exact Finset.disjoint_left.mp
      (T.hSegs_disjoint_vertices (T.mem_hInteriorLEdges_iff.mp s.2).1
        (T.mem_hInteriorLEdges_iff.mp s'.2).1 hsne)
      (List.mem_toFinset.mpr hvs) hve'
  | inr s' =>
    rcases (T.isMonoVertex_iff.mp hmono).2 with ⟨_, hnoV⟩ | ⟨hnoH, _⟩
    · exact hnoV s'.1 s'.2 (List.mem_toFinset.mp hve')
    · exact hnoH s.1 s.2 hvs

private lemma vSeg_interiorMono_subset_unique {T : RegularTMesh} {s : {s // s ∈ T.vInteriorLEdges}}
    {S : Finset (InteriorLEdge T)} :
    s.1.interiorMonoVertices T ⊆
      InteriorLEdge.vertices (Sum.inr s : InteriorLEdge T) \
        (S.erase (Sum.inr s)).biUnion InteriorLEdge.vertices := by
  intro v hv
  obtain ⟨hvs, _, _, hmono⟩ := VSeg.mem_interiorMonoVertices_iff.mp hv
  refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hvs, fun hmem ↦ ?_⟩
  obtain ⟨e', he', hve'⟩ := Finset.mem_biUnion.mp hmem
  have hne : e' ≠ Sum.inr s := (Finset.mem_erase.mp he').1
  cases e' with
  | inl s' =>
    rcases (T.isMonoVertex_iff.mp hmono).2 with ⟨_, hnoV⟩ | ⟨hnoH, _⟩
    · exact hnoV s.1 s.2 hvs
    · exact hnoH s'.1 s'.2 (List.mem_toFinset.mp hve')
  | inr s' =>
    have hsne : s.1 ≠ s'.1 := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h.symm))
    exact Finset.disjoint_left.mp
      (T.vSegs_disjoint_vertices (T.mem_vInteriorLEdges_iff.mp s.2).1
        (T.mem_vInteriorLEdges_iff.mp s'.2).1 hsne)
      (List.mem_toFinset.mpr hvs) hve'

private lemma vSeg_card_unique_of_bot_mem {T : RegularTMesh} {d₂ β : ℕ}
    {sv : {s // s ∈ T.vInteriorLEdges}} {S : Finset (InteriorLEdge T)}
    (hV : thresholdV d₂ β - 1 ≤ (sv.1.interiorMonoVertices T).card)
    (hbot_uniq : sv.1.botEndpoint ∈
      InteriorLEdge.vertices (Sum.inr sv : InteriorLEdge T) \
        (S.erase (Sum.inr sv)).biUnion InteriorLEdge.vertices) :
    thresholdV d₂ β ≤
      (InteriorLEdge.vertices (Sum.inr sv : InteriorLEdge T) \
        (S.erase (Sum.inr sv)).biUnion InteriorLEdge.vertices).card := by
  have hnot : sv.1.botEndpoint ∉ sv.1.interiorMonoVertices T := fun hm ↦
    (VSeg.mem_interiorMonoVertices_iff.mp hm).2.1 rfl
  have hcard := Finset.card_le_card
    (Finset.insert_subset hbot_uniq (vSeg_interiorMono_subset_unique (S := S)))
  rw [Finset.card_insert_of_notMem hnot] at hcard; omega

/-- Section 5.2 combinatorial core (Theorem 5.1): if every horizontal interior `l`-edge has at
least `N^h - 1` non-endpoint mono-vertices and every vertical interior `l`-edge has at least
`N^v - 1` non-endpoint mono-vertices, then `T` is diagonalizable. -/
theorem isDiagonalizable_of_monoVertices {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hH : ∀ s ∈ T.hInteriorLEdges, thresholdH d₁ α - 1 ≤ (s.interiorMonoVertices T).card)
    (hV : ∀ s ∈ T.vInteriorLEdges, thresholdV d₂ β - 1 ≤ (s.interiorMonoVertices T).card) :
    T.IsDiagonalizable d₁ d₂ α β := by
  rw [isDiagonalizable_iff_forall_subset]; intro S hS
  let SH : Finset {s // s ∈ T.hInteriorLEdges} :=
    T.hInteriorLEdges.attach.filter (fun s ↦ Sum.inl s ∈ S)
  by_cases hSH : SH.Nonempty
  · obtain ⟨sh, hsh_mem, hsh_min⟩ := SH.exists_min_image (fun s ↦ s.1.y) hSH
    have hsh_S : Sum.inl sh ∈ S := (Finset.mem_filter.mp hsh_mem).2
    have hsh_spec := (T.mem_hInteriorLEdges_iff.mp sh.2).1
    by_cases hR : sh.1.rightEndpoint ∈
        InteriorLEdge.vertices (Sum.inl sh : InteriorLEdge T) \
          (S.erase (Sum.inl sh)).biUnion InteriorLEdge.vertices
    · refine ⟨Sum.inl sh, hsh_S, ?_⟩; rw [InteriorLEdge.threshold_inl]
      have hnot : sh.1.rightEndpoint ∉ sh.1.interiorMonoVertices T := fun hm ↦
        (HSeg.mem_interiorMonoVertices_iff.mp hm).2.2.1 rfl
      have hcard := Finset.card_le_card
        (Finset.insert_subset hR (hSeg_interiorMono_subset_unique (S := S)))
      rw [Finset.card_insert_of_notMem hnot] at hcard; have hbh := hH sh.1 sh.2; omega
    · have hR_in_bi : sh.1.rightEndpoint ∈
          (S.erase (Sum.inl sh)).biUnion InteriorLEdge.vertices := by
        by_contra hnot
        exact hR (Finset.mem_sdiff.mpr
          ⟨List.mem_toFinset.mpr (hSeg_rightEndpoint_mem hsh_spec), hnot⟩)
      obtain ⟨e', he'_er, hR_e'⟩ := Finset.mem_biUnion.mp hR_in_bi
      obtain ⟨he'_ne, he'_S⟩ := Finset.mem_erase.mp he'_er
      cases e' with
      | inl sh' =>
        exfalso
        exact Finset.disjoint_left.mp (T.hSegs_disjoint_vertices hsh_spec
            (T.mem_hInteriorLEdges_iff.mp sh'.2).1
            fun h ↦ he'_ne (congrArg Sum.inl (Subtype.ext h.symm)))
          (List.mem_toFinset.mpr (hSeg_rightEndpoint_mem hsh_spec)) hR_e'
      | inr sv =>
        have hsv_spec := (T.mem_vInteriorLEdges_iff.mp sv.2).1
        have hR_not_end : sh.1.rightEndpoint ≠ sv.1.botEndpoint := fun heq ↦
          T.no_corner_of_two_interior_ledges (T.mem_hInteriorLEdges_iff.mp sh.2).2.2
            ⟨⟨sh.1, sh.2, Or.inr rfl⟩, ⟨sv.1, sv.2, Or.inl heq⟩⟩
        have hbot_lt : sv.1.y₀ < sh.1.y := by
          simpa [HSeg.rightEndpoint_def] using
            vSeg_y₀_lt_of_mem_not_bot hsv_spec (List.mem_toFinset.mp hR_e') hR_not_end
        refine ⟨Sum.inr sv, he'_S, ?_⟩
        rw [InteriorLEdge.threshold_inr]
        refine vSeg_card_unique_of_bot_mem (hV sv.1 sv.2)
          (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (vSeg_botEndpoint_mem hsv_spec),
            fun hmem ↦ ?_⟩)
        obtain ⟨e₂, he₂_er, hbot_e₂⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨he₂_ne, he₂_S⟩ := Finset.mem_erase.mp he₂_er
        cases e₂ with
        | inl sh' =>
          have hyle := hsh_min sh' (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he₂_S⟩)
          have hy_eq : sv.1.botEndpoint.2 = sh'.1.y :=
            ((T.hSeg_spec (T.mem_hInteriorLEdges_iff.mp sh'.2).1).2.2.2.2.2.2.2.1
              _ (List.mem_toFinset.mp hbot_e₂)).1
          rw [VSeg.botEndpoint_def] at hy_eq; linarith
        | inr sv' =>
          exact Finset.disjoint_left.mp (T.vSegs_disjoint_vertices hsv_spec
              (T.mem_vInteriorLEdges_iff.mp sv'.2).1
              fun h ↦ he₂_ne (congrArg Sum.inr (Subtype.ext h.symm)))
            (List.mem_toFinset.mpr (vSeg_botEndpoint_mem hsv_spec)) hbot_e₂
  · obtain ⟨e, heS⟩ := hS
    cases e with
    | inl sh => exact (hSH ⟨sh, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, heS⟩⟩).elim
    | inr sv =>
      have hsv_spec := (T.mem_vInteriorLEdges_iff.mp sv.2).1
      refine ⟨Sum.inr sv, heS, ?_⟩
      rw [InteriorLEdge.threshold_inr]
      refine vSeg_card_unique_of_bot_mem (hV sv.1 sv.2)
        (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (vSeg_botEndpoint_mem hsv_spec),
          fun hmem ↦ ?_⟩)
      obtain ⟨e₂, he₂_er, hbot_e₂⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨he₂_ne, he₂_S⟩ := Finset.mem_erase.mp he₂_er
      cases e₂ with
      | inl sh' => exact hSH ⟨sh', Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he₂_S⟩⟩
      | inr sv' =>
        exact Finset.disjoint_left.mp (T.vSegs_disjoint_vertices hsv_spec
            (T.mem_vInteriorLEdges_iff.mp sv'.2).1
            fun h ↦ he₂_ne (congrArg Sum.inr (Subtype.ext h.symm)))
          (List.mem_toFinset.mpr (vSeg_botEndpoint_mem hsv_spec)) hbot_e₂

end Papers.arxiv_1210_5312

end
end
