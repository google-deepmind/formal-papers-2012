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
public import Papers.arxiv_1210_5312.GridHomology
public import Papers.arxiv_1210_5312.ConformalityMatrix

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smoothing Cofactor-Conformality System and Algebraic Core of Theorem 3.3

Formalizes Section 3 (Equations (1)–(11) and the algebraic core of Theorem 3.3, `\label{the:dim1}`)
of Xin Li (*"On the dimension of splines spaces over T-meshes with smoothing cofactor-conformality
method"*, `arXiv:1210.5312`) under standard Lean axioms.

## Main declarations

* **Edge-divisible cell polynomial space** (`cellJumpSubmodule`): the submodule of per-cell
  bi-degree `(d₁, d₂)` polynomials whose jumps across horizontal and vertical interior edges are
  divisible by `(y - y_e)^{β + 1}` and `(x - x_e)^{α + 1}`, respectively (Equations (1)–(4)).
* **Edge-jump embedding & compatible edge cofactors** (`edgeJumpMap`, `compatibleEdgeCofactors`,
  `cellJumpEquivBaseAndEdges`): identifies `cellJumpSubmodule T d₁ d₂ α β` linearly with
  `biDegreeSubmodule d₁ d₂ × compatibleEdgeCofactors T d₁ d₂ α β hα hβ` via cellular cochain
  exactness (`GridHomology`) and unique edge-cofactor factorization (`BiDegreePoly`, Equation (5)).
* **Vertex cofactors and segment-chain telescoping** (`compatibleEdgeCofactorsEquiv`): identifies
  `compatibleEdgeCofactors T d₁ d₂ α β hα hβ` linearly with horizontal cross-cut cofactors,
  vertical cross-cut cofactors, and `ker (conformalityMapFull T d₁ d₂ α β)` (Equations (6)–(11)).
* **Combined cofactor decomposition and dimension formula** (`cellJumpEquivCofactorData`,
  `finrank_cellJumpSubmodule`): splits off free-vertex degrees of freedom via
  `kerConformalityFullEquiv` and proves the exact dimension identity of Theorem 3.3.

## Source correspondence

* Equations (1)–(5) of `arXiv:1210.5312`: `cellJumpSubmodule`, `edgeJumpMap`,
  `compatibleEdgeCofactors`, `cellJumpEquivBaseAndEdges`.
* Equations (6)–(11) of `arXiv:1210.5312`: `compatibleEdgeCofactorsEquiv`.
* Algebraic core of Theorem 3.3 (`\label{the:dim1}`): `cellJumpEquivCofactorData`,
  `finrank_cellJumpSubmodule`.
-/

public section

noncomputable section

namespace Papers.arxiv_1210_5312

open scoped BigOperators

/-- Classical decidability of propositions inside `CofactorSystem`. -/
local instance (priority := low) instPropDecidableCS (p : Prop) : Decidable p := Classical.dec p

/-! ### 1. Cell-Jump Divisibility Submodule (Equations (1)–(4)) -/

/-- Submodule of per-cell bi-degree `(d₁, d₂)` polynomials whose jumps across every horizontal
interior edge are divisible by `(y - y_e)^{β + 1}` and across every vertical interior edge are
divisible by `(x - x_e)^{α + 1}` (Equations (1)–(4)). -/
def cellJumpSubmodule (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    Submodule ℝ ({c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂) where
  carrier :=
    {p | (∀ e : {e // e ∈ hEdges T.cells},
            yFactor e.1.y (β + 1) ∣
              (p ⟨e.1.topCell, (mem_hEdges_iff.mp e.2).2⟩ -
               p ⟨e.1.botCell, (mem_hEdges_iff.mp e.2).1⟩).1) ∧
         (∀ e : {e // e ∈ vEdges T.cells},
            xFactor e.1.x (α + 1) ∣
              (p ⟨e.1.rightCell, (mem_vEdges_iff.mp e.2).2⟩ -
               p ⟨e.1.leftCell, (mem_vEdges_iff.mp e.2).1⟩).1)}
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' {p q} hp hq := ⟨fun e ↦ by
    have h : ((p + q) ⟨e.1.topCell, (mem_hEdges_iff.mp e.2).2⟩ -
        (p + q) ⟨e.1.botCell, (mem_hEdges_iff.mp e.2).1⟩).1 =
        (p ⟨e.1.topCell, (mem_hEdges_iff.mp e.2).2⟩ -
         p ⟨e.1.botCell, (mem_hEdges_iff.mp e.2).1⟩).1 +
        (q ⟨e.1.topCell, (mem_hEdges_iff.mp e.2).2⟩ -
         q ⟨e.1.botCell, (mem_hEdges_iff.mp e.2).1⟩).1 := by
      simp only [Pi.add_apply, Submodule.coe_sub, Submodule.coe_add]; ring
    rw [h]; exact dvd_add (hp.1 e) (hq.1 e),
    fun e ↦ by
    have h : ((p + q) ⟨e.1.rightCell, (mem_vEdges_iff.mp e.2).2⟩ -
        (p + q) ⟨e.1.leftCell, (mem_vEdges_iff.mp e.2).1⟩).1 =
        (p ⟨e.1.rightCell, (mem_vEdges_iff.mp e.2).2⟩ -
         p ⟨e.1.leftCell, (mem_vEdges_iff.mp e.2).1⟩).1 +
        (q ⟨e.1.rightCell, (mem_vEdges_iff.mp e.2).2⟩ -
         q ⟨e.1.leftCell, (mem_vEdges_iff.mp e.2).1⟩).1 := by
      simp only [Pi.add_apply, Submodule.coe_sub, Submodule.coe_add]; ring
    rw [h]; exact dvd_add (hp.2 e) (hq.2 e)⟩
  smul_mem' r {p} hp := ⟨fun e ↦ by
    obtain ⟨k, hk⟩ := hp.1 e
    refine ⟨r • k, ?_⟩
    rw [Submodule.coe_sub, Pi.smul_apply, Pi.smul_apply, Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower, ← smul_sub, ← Submodule.coe_sub, hk, mul_smul_comm],
    fun e ↦ by
    obtain ⟨k, hk⟩ := hp.2 e
    refine ⟨r • k, ?_⟩
    rw [Submodule.coe_sub, Pi.smul_apply, Pi.smul_apply, Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower, ← smul_sub, ← Submodule.coe_sub, hk, mul_smul_comm]⟩

theorem cellJumpSubmodule_def (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    (cellJumpSubmodule T d₁ d₂ α β : Set ({c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂)) =
      {p | (∀ e : {e // e ∈ hEdges T.cells},
              yFactor e.1.y (β + 1) ∣
                (p ⟨e.1.topCell, (mem_hEdges_iff.mp e.2).2⟩ -
                 p ⟨e.1.botCell, (mem_hEdges_iff.mp e.2).1⟩).1) ∧
           (∀ e : {e // e ∈ vEdges T.cells},
              xFactor e.1.x (α + 1) ∣
                (p ⟨e.1.rightCell, (mem_vEdges_iff.mp e.2).2⟩ -
                 p ⟨e.1.leftCell, (mem_vEdges_iff.mp e.2).1⟩).1)} := by
  rfl

@[simp] theorem mem_cellJumpSubmodule_iff {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    {p : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂} :
    p ∈ cellJumpSubmodule T d₁ d₂ α β ↔
      (∀ e : {e // e ∈ hEdges T.cells},
         yFactor e.1.y (β + 1) ∣
           (p ⟨e.1.topCell, (mem_hEdges_iff.mp e.2).2⟩ -
            p ⟨e.1.botCell, (mem_hEdges_iff.mp e.2).1⟩).1) ∧
      (∀ e : {e // e ∈ vEdges T.cells},
         xFactor e.1.x (α + 1) ∣
           (p ⟨e.1.rightCell, (mem_vEdges_iff.mp e.2).2⟩ -
            p ⟨e.1.leftCell, (mem_vEdges_iff.mp e.2).1⟩).1) := by
  rfl

/-! ### 2. Edge-Jump Embedding and Compatible Edge Cofactors (Equations (1)–(5)) -/

/-- Linear embedding sending horizontal and vertical edge smoothing cofactors `(μ, λ)` to the
corresponding edge jumps `(μ_e (y - y_e)^{β + 1}, λ_e (x - x_e)^{α + 1})`. -/
def edgeJumpMap (T : RegularTMesh) (d₁ d₂ α β : ℕ) (hα : α < d₁) (hβ : β < d₂) :
    (({e // e ∈ hEdges T.cells} → biDegreeSubmodule d₁ (d₂ - β - 1)) ×
     ({e // e ∈ vEdges T.cells} → biDegreeSubmodule (d₁ - α - 1) d₂)) →ₗ[ℝ]
      (({e // e ∈ hEdges T.cells} → biDegreeSubmodule d₁ d₂) ×
       ({e // e ∈ vEdges T.cells} → biDegreeSubmodule d₁ d₂)) where
  toFun ω :=
    (fun e ↦ ⟨(ω.1 e).1 * yFactor e.1.y (β + 1), by
        have hm := mul_mem_biDegreeSubmodule (ω.1 e).2
          (yFactor_mem_biDegreeSubmodule e.1.y (β + 1))
        rwa [add_zero, show d₂ - β - 1 + (β + 1) = d₂ by omega] at hm⟩,
     fun e ↦ ⟨(ω.2 e).1 * xFactor e.1.x (α + 1), by
        have hm := mul_mem_biDegreeSubmodule (ω.2 e).2
          (xFactor_mem_biDegreeSubmodule e.1.x (α + 1))
        rwa [show d₁ - α - 1 + (α + 1) = d₁ by omega, add_zero] at hm⟩)
  map_add' _ _ := by
    refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_) <;> (ext1; simp [add_mul])
  map_smul' _ _ := by
    refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_) <;> (ext1; simp)

@[simp] theorem edgeJumpMap_fst_apply (T : RegularTMesh) {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂)
    (ω : ({e // e ∈ hEdges T.cells} → biDegreeSubmodule d₁ (d₂ - β - 1)) ×
      ({e // e ∈ vEdges T.cells} → biDegreeSubmodule (d₁ - α - 1) d₂))
    (e : {e // e ∈ hEdges T.cells}) :
    ((edgeJumpMap T d₁ d₂ α β hα hβ ω).1 e).1 = (ω.1 e).1 * yFactor e.1.y (β + 1) := by rfl

@[simp] theorem edgeJumpMap_snd_apply (T : RegularTMesh) {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂)
    (ω : ({e // e ∈ hEdges T.cells} → biDegreeSubmodule d₁ (d₂ - β - 1)) ×
      ({e // e ∈ vEdges T.cells} → biDegreeSubmodule (d₁ - α - 1) d₂))
    (e : {e // e ∈ vEdges T.cells}) :
    ((edgeJumpMap T d₁ d₂ α β hα hβ ω).2 e).1 = (ω.2 e).1 * xFactor e.1.x (α + 1) := by rfl

/-- The edge-jump embedding `edgeJumpMap` is injective. -/
theorem edgeJumpMap_injective (T : RegularTMesh) {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) :
    Function.Injective (edgeJumpMap T d₁ d₂ α β hα hβ) := fun ω₁ _ heq ↦
  Prod.ext
    (funext fun e ↦ (existsUnique_yFactor_cofactor
      (P := (edgeJumpMap T d₁ d₂ α β hα hβ ω₁).1 e) ⟨(ω₁.1 e).1, mul_comm _ _⟩).unique
      rfl (congrArg (fun p ↦ (p.1 e).1) heq))
    (funext fun e ↦ (existsUnique_xFactor_cofactor
      (P := (edgeJumpMap T d₁ d₂ α β hα hβ ω₁).2 e) ⟨(ω₁.2 e).1, mul_comm _ _⟩).unique
      rfl (congrArg (fun p ↦ (p.2 e).1) heq))

/-- Submodule of edge smoothing cofactor pairs `(μ, λ)` satisfying the interior-vertex circulation
compatibility condition `δ¹ (edgeJumpMap (μ, λ)) = 0` (Equation (5)). -/
def compatibleEdgeCofactors (T : RegularTMesh) (d₁ d₂ α β : ℕ) (hα : α < d₁) (hβ : β < d₂) :
    Submodule ℝ
      (({e // e ∈ hEdges T.cells} → biDegreeSubmodule d₁ (d₂ - β - 1)) ×
       ({e // e ∈ vEdges T.cells} → biDegreeSubmodule (d₁ - α - 1) d₂)) :=
  LinearMap.ker ((coboundary1 T (biDegreeSubmodule d₁ d₂)).comp (edgeJumpMap T d₁ d₂ α β hα hβ))

theorem compatibleEdgeCofactors_def (T : RegularTMesh) (d₁ d₂ α β : ℕ)
    (hα : α < d₁) (hβ : β < d₂) :
    compatibleEdgeCofactors T d₁ d₂ α β hα hβ =
      LinearMap.ker
        ((coboundary1 T (biDegreeSubmodule d₁ d₂)).comp (edgeJumpMap T d₁ d₂ α β hα hβ)) := by rfl

@[simp] theorem mem_compatibleEdgeCofactors_iff {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    {hα : α < d₁} {hβ : β < d₂}
    {ω : ({e // e ∈ hEdges T.cells} → biDegreeSubmodule d₁ (d₂ - β - 1)) ×
      ({e // e ∈ vEdges T.cells} → biDegreeSubmodule (d₁ - α - 1) d₂)} :
    ω ∈ compatibleEdgeCofactors T d₁ d₂ α β hα hβ ↔
      coboundary1 T (biDegreeSubmodule d₁ d₂) (edgeJumpMap T d₁ d₂ α β hα hβ ω) = 0 := by rfl

/-- Canonical linear equivalence between edge-divisible cell polynomials and pairs consisting of
the base-cell polynomial and compatible edge smoothing cofactors (Section 3, Equations (1)–(5)). -/
def cellJumpEquivBaseAndEdges (T : RegularTMesh) {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) :
    cellJumpSubmodule T d₁ d₂ α β ≃ₗ[ℝ]
      biDegreeSubmodule d₁ d₂ × compatibleEdgeCofactors T d₁ d₂ α β hα hβ := by
  let baseCell : {c // c ∈ T.cells} := ⟨T.nonempty.choose, T.nonempty.choose_spec⟩
  let extract (p : cellJumpSubmodule T d₁ d₂ α β) :
      ({e // e ∈ hEdges T.cells} → biDegreeSubmodule d₁ (d₂ - β - 1)) ×
      ({e // e ∈ vEdges T.cells} → biDegreeSubmodule (d₁ - α - 1) d₂) :=
    (fun e ↦ (existsUnique_yFactor_cofactor (p.2.1 e)).choose,
     fun e ↦ (existsUnique_xFactor_cofactor (p.2.2 e)).choose)
  have hextract_jump : ∀ p : cellJumpSubmodule T d₁ d₂ α β,
      edgeJumpMap T d₁ d₂ α β hα hβ (extract p) =
        coboundary0 T (biDegreeSubmodule d₁ d₂) p.1 := fun p ↦ by
    refine Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_)
    · ext1; rw [edgeJumpMap_fst_apply, coboundary0_fst_apply]
      exact ((existsUnique_yFactor_cofactor (p.2.1 e)).choose_spec.1).symm
    · ext1; rw [edgeJumpMap_snd_apply, coboundary0_snd_apply]
      exact ((existsUnique_xFactor_cofactor (p.2.2 e)).choose_spec.1).symm
  have hextract_compat : ∀ p : cellJumpSubmodule T d₁ d₂ α β,
      extract p ∈ compatibleEdgeCofactors T d₁ d₂ α β hα hβ := fun p ↦ by
    rw [mem_compatibleEdgeCofactors_iff, hextract_jump p]
    exact congrArg (fun f ↦ f p.1) (coboundary1_comp_coboundary0 T (biDegreeSubmodule d₁ d₂))
  let recon (q : biDegreeSubmodule d₁ d₂ × compatibleEdgeCofactors T d₁ d₂ α β hα hβ) :
      {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂ :=
    let g := (exists_cellPolys_of_vertex_compat T d₁ d₂
      (edgeJumpMap T d₁ d₂ α β hα hβ q.2.1).1
      (edgeJumpMap T d₁ d₂ α β hα hβ q.2.1).2 q.2.2).1.choose
    fun c ↦ g c + (q.1 - g baseCell)
  have hrecon_cb : ∀ q, coboundary0 T (biDegreeSubmodule d₁ d₂) (recon q) =
      edgeJumpMap T d₁ d₂ α β hα hβ q.2.1 := fun q ↦
    ((coboundary0_eq_iff_exists_const T).mpr ⟨_, fun _ ↦ rfl⟩).trans
      (exists_cellPolys_of_vertex_compat T d₁ d₂ (edgeJumpMap T d₁ d₂ α β hα hβ q.2.1).1
        (edgeJumpMap T d₁ d₂ α β hα hβ q.2.1).2 q.2.2).1.choose_spec
  have hrecon_mem : ∀ q, recon q ∈ cellJumpSubmodule T d₁ d₂ α β := fun q ↦ ⟨fun e ↦ by
    have h1 := congrArg (fun p ↦ (p.1 e).1) (hrecon_cb q)
    rw [coboundary0_fst_apply, edgeJumpMap_fst_apply] at h1
    exact ⟨(q.2.1.1 e).1, by rw [h1, mul_comm]⟩,
    fun e ↦ by
    have h2 := congrArg (fun p ↦ (p.2 e).1) (hrecon_cb q)
    rw [coboundary0_snd_apply, edgeJumpMap_snd_apply] at h2
    exact ⟨(q.2.1.2 e).1, by rw [h2, mul_comm]⟩⟩
  exact
    { toFun := fun p ↦ (p.1 baseCell, ⟨extract p, hextract_compat p⟩)
      map_add' := fun p₁ p₂ ↦ by
        refine Prod.ext rfl (Subtype.ext (edgeJumpMap_injective T hα hβ ?_))
        dsimp only
        rw [Prod.snd_add, Submodule.coe_add, map_add, hextract_jump, hextract_jump, hextract_jump,
          Submodule.coe_add, map_add]
      map_smul' := fun r p ↦ by
        refine Prod.ext rfl (Subtype.ext (edgeJumpMap_injective T hα hβ ?_))
        dsimp only
        rw [RingHom.id_apply, Prod.smul_snd, Submodule.coe_smul_of_tower, map_smul, hextract_jump,
          hextract_jump, Submodule.coe_smul_of_tower, map_smul]
      invFun := fun q ↦ ⟨recon q, hrecon_mem q⟩
      left_inv := fun p ↦ by
        apply Subtype.ext
        have hcb : coboundary0 T (biDegreeSubmodule d₁ d₂)
            (recon (p.1 baseCell, ⟨extract p, hextract_compat p⟩)) =
            coboundary0 T (biDegreeSubmodule d₁ d₂) p.1 :=
          (hrecon_cb _).trans (hextract_jump p)
        obtain ⟨w, hw⟩ := (coboundary0_eq_iff_exists_const T).mp hcb
        have hbase : recon (p.1 baseCell, ⟨extract p, hextract_compat p⟩) baseCell =
            p.1 baseCell := by dsimp only [recon]; abel
        have hw0 : w = 0 := add_left_cancel (by rw [← hw baseCell, hbase, add_zero])
        funext c; dsimp only; rw [hw c, hw0, add_zero]
      right_inv := fun q ↦ by
        refine Prod.ext (by dsimp only [recon]; abel)
          (Subtype.ext (edgeJumpMap_injective T hα hβ ?_))
        exact (hextract_jump ⟨recon q, hrecon_mem q⟩).trans (hrecon_cb q) }

/-! ### 3. Vertex Cofactors, Segment-Chain Indexing, and Telescoping (Equations (6)–(11)) -/

private lemma hVal_edgeJumpMap {T : RegularTMesh} {d₁ d₂ α β : ℕ} (hα : α < d₁) (hβ : β < d₂)
    (ω : ({e // e ∈ hEdges T.cells} → biDegreeSubmodule d₁ (d₂ - β - 1)) ×
      ({e // e ∈ vEdges T.cells} → biDegreeSubmodule (d₁ - α - 1) d₂)) (v : ℝ × ℝ) :
    (hValRight T (edgeJumpMap T d₁ d₂ α β hα hβ ω).1 v).1 =
      (hValRight T ω.1 v).1 * yFactor v.2 (β + 1) ∧
    (hValLeft T (edgeJumpMap T d₁ d₂ α β hα hβ ω).1 v).1 =
      (hValLeft T ω.1 v).1 * yFactor v.2 (β + 1) :=
  ⟨by cases h : hEdgeRight? T v with
      | none => simp [hValRight_of_none h]
      | some e => rw [hValRight_of_some h, hValRight_of_some h, edgeJumpMap_fst_apply,
          (hEdgeRight?_eq_some_iff.mp h).1],
   by cases h : hEdgeLeft? T v with
      | none => simp [hValLeft_of_none h]
      | some e => rw [hValLeft_of_some h, hValLeft_of_some h, edgeJumpMap_fst_apply,
          (hEdgeLeft?_eq_some_iff.mp h).1]⟩

private lemma vVal_edgeJumpMap {T : RegularTMesh} {d₁ d₂ α β : ℕ} (hα : α < d₁) (hβ : β < d₂)
    (ω : ({e // e ∈ hEdges T.cells} → biDegreeSubmodule d₁ (d₂ - β - 1)) ×
      ({e // e ∈ vEdges T.cells} → biDegreeSubmodule (d₁ - α - 1) d₂)) (v : ℝ × ℝ) :
    (vValTop T (edgeJumpMap T d₁ d₂ α β hα hβ ω).2 v).1 =
      (vValTop T ω.2 v).1 * xFactor v.1 (α + 1) ∧
    (vValBot T (edgeJumpMap T d₁ d₂ α β hα hβ ω).2 v).1 =
      (vValBot T ω.2 v).1 * xFactor v.1 (α + 1) :=
  ⟨by cases h : vEdgeTop? T v with
      | none => simp [vValTop_of_none h]
      | some e => rw [vValTop_of_some h, vValTop_of_some h, edgeJumpMap_snd_apply,
          (vEdgeTop?_eq_some_iff.mp h).1],
   by cases h : vEdgeBot? T v with
      | none => simp [vValBot_of_none h]
      | some e => rw [vValBot_of_some h, vValBot_of_some h, edgeJumpMap_snd_apply,
          (vEdgeBot?_eq_some_iff.mp h).1]⟩

private lemma mem_compatibleEdgeCofactors_iff_vertex_mul {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    {hα : α < d₁} {hβ : β < d₂}
    {ω : ({e // e ∈ hEdges T.cells} → biDegreeSubmodule d₁ (d₂ - β - 1)) ×
      ({e // e ∈ vEdges T.cells} → biDegreeSubmodule (d₁ - α - 1) d₂)} :
    ω ∈ compatibleEdgeCofactors T d₁ d₂ α β hα hβ ↔
      ∀ v : {v // v ∈ T.interiorVertices},
        ((vValTop T ω.2 v.1).1 - (vValBot T ω.2 v.1).1) * xFactor v.1.1 (α + 1) =
          ((hValRight T ω.1 v.1).1 - (hValLeft T ω.1 v.1).1) * yFactor v.1.2 (β + 1) := by
  rw [mem_compatibleEdgeCofactors_iff, funext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [Pi.zero_apply, coboundary1_apply, sub_eq_zero, Subtype.ext_iff]
  simp only [Submodule.coe_sub, (hVal_edgeJumpMap hα hβ ω v.1).1, (hVal_edgeJumpMap hα hβ ω v.1).2,
    (vVal_edgeJumpMap hα hβ ω v.1).1, (vVal_edgeJumpMap hα hβ ω v.1).2, ← sub_mul, eq_comm]

private lemma list_take_map_sum_eq_sum_range {α W : Type*} [AddCommMonoid W]
    (L : List α) (g : α → W) {m : ℕ} (hm : m ≤ L.length) :
    ((L.take m).map g).sum =
      ∑ i ∈ Finset.range m, if hi : i < L.length then g (L[i]'hi) else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt : m < L.length := Nat.lt_of_succ_le hm
    have htake : L.take (m + 1) = L.take m ++ [L[m]'hlt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih (Nat.le_of_succ_le hm), Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true hlt)]

private lemma list_map_sum_eq_sum_range {α W : Type*} [AddCommMonoid W]
    (L : List α) (g : α → W) :
    (L.map g).sum =
      ∑ i ∈ Finset.range L.length, if hi : i < L.length then g (L[i]'hi) else 0 := by
  simpa [List.take_length] using list_take_map_sum_eq_sum_range L g le_rfl

private lemma coe_list_sum_biDegree {a b : ℕ} (L : List (biDegreeSubmodule a b)) :
    L.sum.1 = (L.map Subtype.val).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma getElem_eq_of_eq {α : Type*} {L₁ L₂ : List α} (hL : L₁ = L₂) {i : ℕ}
    (hi₁ : i < L₁.length) : L₁[i]'hi₁ = L₂[i]'(hL ▸ hi₁) := by subst hL; rfl

private def segChainVal {W : Type*} [AddCommGroup W] (n : ℕ) (hL hR : Prop)
    [Decidable hL] [Decidable hR] (c0 : W) (a : ℕ → W) (k : ℕ) : W :=
  if hL then ∑ i ∈ Finset.range (k + 1), a i
  else if hR then -∑ i ∈ Finset.Ico (k + 1) (n + 1), a i
  else c0 + ∑ i ∈ Finset.Ico 1 (k + 1), a i

private lemma segChainVal_zero_of_hL {W : Type*} [AddCommGroup W] {n : ℕ} {hL hR : Prop}
    [Decidable hL] [Decidable hR] (c0 : W) (a : ℕ → W) (hl : hL) :
    segChainVal n hL hR c0 a 0 = a 0 := by simp [segChainVal, hl]

private lemma segChainVal_zero_of_not_hL_not_hR {W : Type*} [AddCommGroup W] {n : ℕ} {hL hR : Prop}
    [Decidable hL] [Decidable hR] (c0 : W) (a : ℕ → W) (hl : ¬hL) (hr : ¬hR) :
    segChainVal n hL hR c0 a 0 = c0 := by simp [segChainVal, hl, hr]

private lemma segChainVal_step {W : Type*} [AddCommGroup W] {n : ℕ} {hL hR : Prop}
    [Decidable hL] [Decidable hR] (c0 : W) (a : ℕ → W) {j : ℕ} (hj : j + 1 < n) :
    segChainVal n hL hR c0 a (j + 1) - segChainVal n hL hR c0 a j = a (j + 1) := by
  unfold segChainVal; by_cases hl : hL
  · simp only [hl, ↓reduceIte, Finset.sum_range_succ, add_sub_cancel_left]
  · by_cases hr : hR
    · simp only [hl, hr, ↓reduceIte, neg_sub_neg]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j + 1 < n + 1), add_sub_cancel_right]
    · simp only [hl, hr, ↓reduceIte]
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1)]; abel

private lemma neg_segChainVal_last {W : Type*} [AddCommGroup W] {n : ℕ} (hn : 0 < n)
    {hL hR : Prop} [Decidable hL] [Decidable hR] (c0 : W) (a : ℕ → W) (hr : hR)
    (hsum : hL → ∑ i ∈ Finset.range (n + 1), a i = 0) :
    -segChainVal n hL hR c0 a (n - 1) = a n := by
  unfold segChainVal; have hn1 : n - 1 + 1 = n := by omega
  by_cases hl : hL
  · simp only [hl, ↓reduceIte, hn1]; have h0 := hsum hl
    rw [Finset.sum_range_succ] at h0; exact neg_eq_of_add_eq_zero_right h0
  · simp only [hl, hr, ↓reduceIte, hn1, neg_neg, Nat.Ico_succ_singleton, Finset.sum_singleton]

private lemma segChainVal_eq_of_diffs {W : Type*} [AddCommGroup W] {n k : ℕ} (hk : k < n)
    {hL hR : Prop} [Decidable hL] [Decidable hR] (c0 : W) (a Δ : ℕ → W)
    (hsum_all : ∑ i ∈ Finset.range (n + 1), Δ i = 0)
    (h0 : hL → a 0 = Δ 0) (h0c : ¬hL → ¬hR → c0 = Δ 0)
    (hmid : ∀ i, 1 ≤ i → i < n → a i = Δ i) (hlast : hR → a n = Δ n) :
    segChainVal n hL hR c0 a k = ∑ i ∈ Finset.range (k + 1), Δ i := by
  unfold segChainVal; by_cases hl : hL
  · simp only [hl, ↓reduceIte]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt := Finset.mem_range.mp hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact h0 hl
    · exact hmid i hpos (by omega)
  · by_cases hr : hR
    · simp only [hl, hr, ↓reduceIte]
      have hcongr : ∑ i ∈ Finset.Ico (k + 1) (n + 1), a i =
          ∑ i ∈ Finset.Ico (k + 1) (n + 1), Δ i :=
        Finset.sum_congr rfl fun i hi ↦ by
          obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hi
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hin
          · exact hlast hr
          · exact hmid i (by omega) hin
      rw [hcongr]
      have hsplit := Finset.sum_range_add_sum_Ico Δ (by omega : k + 1 ≤ n + 1)
      rw [hsum_all] at hsplit; exact neg_eq_of_add_eq_zero_left hsplit
    · simp only [hl, hr, ↓reduceIte]
      have hcongr : ∑ i ∈ Finset.Ico 1 (k + 1), a i = ∑ i ∈ Finset.Ico 1 (k + 1), Δ i :=
        Finset.sum_congr rfl fun i hi ↦
          hmid i (Finset.mem_Ico.mp hi).1 (by have := (Finset.mem_Ico.mp hi).2; omega)
      rw [h0c hl hr, hcongr, ← Finset.sum_range_add_sum_Ico Δ (by omega : 1 ≤ k + 1),
        Finset.sum_range_one]

private def hSegOfEdge (T : RegularTMesh) (e : {e // e ∈ hEdges T.cells}) : HSeg :=
  (T.exists_hSeg_of_hEdge e.2).choose
private lemma hSegOfEdge_mem (T : RegularTMesh) (e : {e // e ∈ hEdges T.cells}) :
    hSegOfEdge T e ∈ T.hSegs := (T.exists_hSeg_of_hEdge e.2).choose_spec.1
private lemma mem_hSegOfEdge_edges (T : RegularTMesh) (e : {e // e ∈ hEdges T.cells}) :
    e.1 ∈ (hSegOfEdge T e).edges := (T.exists_hSeg_of_hEdge e.2).choose_spec.2
private def hEdgeIdx (T : RegularTMesh) (e : {e // e ∈ hEdges T.cells}) : ℕ :=
  (List.mem_iff_getElem.mp (mem_hSegOfEdge_edges T e)).choose
private lemma hEdgeIdx_lt (T : RegularTMesh) (e : {e // e ∈ hEdges T.cells}) :
    hEdgeIdx T e < (hSegOfEdge T e).edges.length :=
  (List.mem_iff_getElem.mp (mem_hSegOfEdge_edges T e)).choose_spec.1
private lemma hEdgeIdx_getElem (T : RegularTMesh) (e : {e // e ∈ hEdges T.cells}) :
    (hSegOfEdge T e).edges[hEdgeIdx T e]'(hEdgeIdx_lt T e) = e.1 :=
  (List.mem_iff_getElem.mp (mem_hSegOfEdge_edges T e)).choose_spec.2

private lemma eq_hSegOfEdge {T : RegularTMesh} {e : {e // e ∈ hEdges T.cells}}
    {s : HSeg} (hs : s ∈ T.hSegs) (he : e.1 ∈ s.edges) : s = hSegOfEdge T e := by
  by_contra hne; have hs' := hSegOfEdge_mem T e
  have hv1 : (e.1.x₁, e.1.y) ∈ s.vertices := by
    have hsp := T.hSeg_spec hs; rw [hsp.2.2.2.2.1]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨e.1, he, Prod.ext rfl (hsp.2.2.2.1 e.1 he).2.symm⟩)
  have hv2 : (e.1.x₁, e.1.y) ∈ (hSegOfEdge T e).vertices := by
    have hsp := T.hSeg_spec hs'; rw [hsp.2.2.2.2.1]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e.1, mem_hSegOfEdge_edges T e,
      Prod.ext rfl (hsp.2.2.2.1 e.1 (mem_hSegOfEdge_edges T e)).2.symm⟩)
  exact Finset.disjoint_left.mp (T.hSegs_disjoint_vertices hs hs' hne)
    (List.mem_toFinset.mpr hv1) (List.mem_toFinset.mpr hv2)

private def vSegOfEdge (T : RegularTMesh) (e : {e // e ∈ vEdges T.cells}) : VSeg :=
  (T.exists_vSeg_of_vEdge e.2).choose
private lemma vSegOfEdge_mem (T : RegularTMesh) (e : {e // e ∈ vEdges T.cells}) :
    vSegOfEdge T e ∈ T.vSegs := (T.exists_vSeg_of_vEdge e.2).choose_spec.1
private lemma mem_vSegOfEdge_edges (T : RegularTMesh) (e : {e // e ∈ vEdges T.cells}) :
    e.1 ∈ (vSegOfEdge T e).edges := (T.exists_vSeg_of_vEdge e.2).choose_spec.2
private def vEdgeIdx (T : RegularTMesh) (e : {e // e ∈ vEdges T.cells}) : ℕ :=
  (List.mem_iff_getElem.mp (mem_vSegOfEdge_edges T e)).choose
private lemma vEdgeIdx_lt (T : RegularTMesh) (e : {e // e ∈ vEdges T.cells}) :
    vEdgeIdx T e < (vSegOfEdge T e).edges.length :=
  (List.mem_iff_getElem.mp (mem_vSegOfEdge_edges T e)).choose_spec.1
private lemma vEdgeIdx_getElem (T : RegularTMesh) (e : {e // e ∈ vEdges T.cells}) :
    (vSegOfEdge T e).edges[vEdgeIdx T e]'(vEdgeIdx_lt T e) = e.1 :=
  (List.mem_iff_getElem.mp (mem_vSegOfEdge_edges T e)).choose_spec.2

private lemma eq_vSegOfEdge {T : RegularTMesh} {e : {e // e ∈ vEdges T.cells}}
    {s : VSeg} (hs : s ∈ T.vSegs) (he : e.1 ∈ s.edges) : s = vSegOfEdge T e := by
  by_contra hne; have hs' := vSegOfEdge_mem T e
  have hv1 : (e.1.x, e.1.y₁) ∈ s.vertices := by
    have hsp := T.vSeg_spec hs; rw [hsp.2.2.2.2.1]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨e.1, he, Prod.ext (hsp.2.2.2.1 e.1 he).2.symm rfl⟩)
  have hv2 : (e.1.x, e.1.y₁) ∈ (vSegOfEdge T e).vertices := by
    have hsp := T.vSeg_spec hs'; rw [hsp.2.2.2.2.1]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e.1, mem_vSegOfEdge_edges T e,
      Prod.ext (hsp.2.2.2.1 e.1 (mem_vSegOfEdge_edges T e)).2.symm rfl⟩)
  exact Finset.disjoint_left.mp (T.vSegs_disjoint_vertices hs hs' hne)
    (List.mem_toFinset.mpr hv1) (List.mem_toFinset.mpr hv2)

private lemma hSeg_vertices_length {T : RegularTMesh} {s : HSeg} (hs : s ∈ T.hSegs) :
    s.vertices.length = s.edges.length + 1 := by rw [(T.hSeg_spec hs).2.2.2.2.1]; simp
private lemma hSeg_vertices_zero {T : RegularTMesh} {s : HSeg} (hs : s ∈ T.hSegs) :
    s.vertices[0]'(by rw [hSeg_vertices_length hs]; omega) = s.leftEndpoint := by
  simp [(T.hSeg_spec hs).2.2.2.2.1, HSeg.leftEndpoint_def]
private lemma hSeg_vertices_succ {T : RegularTMesh} {s : HSeg} (hs : s ∈ T.hSegs)
    {j : ℕ} (hj : j < s.edges.length) :
    s.vertices[j + 1]'(by rw [hSeg_vertices_length hs]; omega) = ((s.edges[j]'hj).x₁, s.y) := by
  simp [(T.hSeg_spec hs).2.2.2.2.1]
private lemma hSeg_vertices_last {T : RegularTMesh} {s : HSeg} (hs : s ∈ T.hSegs) :
    s.vertices[s.edges.length]'(by rw [hSeg_vertices_length hs]; omega) = s.rightEndpoint := by
  have hsp := T.hSeg_spec hs
  have hpos : 0 < s.edges.length := List.length_pos_of_ne_nil hsp.1
  have hlast := hsp.2.2.2.2.2.2.2.2.2.2.2 hsp.1; rw [List.getLast_eq_getElem] at hlast
  have h1 : s.edges.length - 1 + 1 = s.edges.length := by omega
  have hidx : s.vertices[s.edges.length]'(by rw [hSeg_vertices_length hs]; omega) =
      ((s.edges[s.edges.length - 1]'(Nat.sub_lt hpos zero_lt_one)).x₁, s.y) := by
    simpa [h1] using hSeg_vertices_succ hs (Nat.sub_lt hpos zero_lt_one)
  rw [hidx, hlast, HSeg.rightEndpoint_def]

private lemma vSeg_vertices_length {T : RegularTMesh} {s : VSeg} (hs : s ∈ T.vSegs) :
    s.vertices.length = s.edges.length + 1 := by rw [(T.vSeg_spec hs).2.2.2.2.1]; simp
private lemma vSeg_vertices_zero {T : RegularTMesh} {s : VSeg} (hs : s ∈ T.vSegs) :
    s.vertices[0]'(by rw [vSeg_vertices_length hs]; omega) = s.botEndpoint := by
  simp [(T.vSeg_spec hs).2.2.2.2.1, VSeg.botEndpoint_def]
private lemma vSeg_vertices_succ {T : RegularTMesh} {s : VSeg} (hs : s ∈ T.vSegs)
    {j : ℕ} (hj : j < s.edges.length) :
    s.vertices[j + 1]'(by rw [vSeg_vertices_length hs]; omega) = (s.x, (s.edges[j]'hj).y₁) := by
  simp [(T.vSeg_spec hs).2.2.2.2.1]
private lemma vSeg_vertices_last {T : RegularTMesh} {s : VSeg} (hs : s ∈ T.vSegs) :
    s.vertices[s.edges.length]'(by rw [vSeg_vertices_length hs]; omega) = s.topEndpoint := by
  have hsp := T.vSeg_spec hs
  have hpos : 0 < s.edges.length := List.length_pos_of_ne_nil hsp.1
  have hlast := hsp.2.2.2.2.2.2.2.2.2.2.2 hsp.1; rw [List.getLast_eq_getElem] at hlast
  have h1 : s.edges.length - 1 + 1 = s.edges.length := by omega
  have hidx : s.vertices[s.edges.length]'(by rw [vSeg_vertices_length hs]; omega) =
      (s.x, (s.edges[s.edges.length - 1]'(Nat.sub_lt hpos zero_lt_one)).y₁) := by
    simpa [h1] using vSeg_vertices_succ hs (Nat.sub_lt hpos zero_lt_one)
  rw [hidx, hlast, VSeg.topEndpoint_def]

private def hVertexTerm (T : RegularTMesh) {d₁ d₂ α β : ℕ} (hα : α < d₁)
    (d : {v // v ∈ T.interiorVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1))
    (v : ℝ × ℝ) : biDegreeSubmodule d₁ (d₂ - β - 1) :=
  if hv : v ∈ T.interiorVertices then
    ⟨(d ⟨v, hv⟩).1 * xFactor v.1 (α + 1), by
      have hm := mul_mem_biDegreeSubmodule (d ⟨v, hv⟩).2 (xFactor_mem_biDegreeSubmodule v.1 (α + 1))
      rwa [show d₁ - α - 1 + (α + 1) = d₁ by omega, add_zero] at hm⟩
  else 0

private def vVertexTerm (T : RegularTMesh) {d₁ d₂ α β : ℕ} (hβ : β < d₂)
    (d : {v // v ∈ T.interiorVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1))
    (v : ℝ × ℝ) : biDegreeSubmodule (d₁ - α - 1) d₂ :=
  if hv : v ∈ T.interiorVertices then
    ⟨(d ⟨v, hv⟩).1 * yFactor v.2 (β + 1), by
      have hm := mul_mem_biDegreeSubmodule (d ⟨v, hv⟩).2 (yFactor_mem_biDegreeSubmodule v.2 (β + 1))
      rwa [add_zero, show d₂ - β - 1 + (β + 1) = d₂ by omega] at hm⟩
  else 0

private def hSegValOfData (T : RegularTMesh) {d₁ d₂ α β : ℕ} (hα : α < d₁)
    (cH : {s // s ∈ T.hCrossCuts} → biDegreeSubmodule d₁ (d₂ - β - 1))
    (d : {v // v ∈ T.interiorVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1))
    (s : HSeg) (k : ℕ) : biDegreeSubmodule d₁ (d₂ - β - 1) :=
  segChainVal s.edges.length
    (s.leftEndpoint ∈ T.interiorVertices) (s.rightEndpoint ∈ T.interiorVertices)
    (if hs : s ∈ T.hCrossCuts then cH ⟨s, hs⟩ else 0)
    (fun i ↦ if hi : i < s.vertices.length then hVertexTerm T hα d (s.vertices[i]'hi) else 0) k

private def vSegValOfData (T : RegularTMesh) {d₁ d₂ α β : ℕ} (hβ : β < d₂)
    (cV : {s // s ∈ T.vCrossCuts} → biDegreeSubmodule (d₁ - α - 1) d₂)
    (d : {v // v ∈ T.interiorVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1))
    (s : VSeg) (k : ℕ) : biDegreeSubmodule (d₁ - α - 1) d₂ :=
  segChainVal s.edges.length
    (s.botEndpoint ∈ T.interiorVertices) (s.topEndpoint ∈ T.interiorVertices)
    (if hs : s ∈ T.vCrossCuts then cV ⟨s, hs⟩ else 0)
    (fun i ↦ if hi : i < s.vertices.length then vVertexTerm T hβ d (s.vertices[i]'hi) else 0) k

private lemma hSegRecon_eval {T : RegularTMesh} {d₁ d₂ α β : ℕ} (hα : α < d₁)
    (cH : {s // s ∈ T.hCrossCuts} → biDegreeSubmodule d₁ (d₂ - β - 1))
    (d : {v // v ∈ T.interiorVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1))
    {s : HSeg} (hs : s ∈ T.hSegs) {k : ℕ} (hk : k < s.edges.length)
    (he : s.edges[k]'hk ∈ hEdges T.cells) :
    hSegValOfData T hα cH d (hSegOfEdge T ⟨s.edges[k]'hk, he⟩)
      (hEdgeIdx T ⟨s.edges[k]'hk, he⟩) = hSegValOfData T hα cH d s k := by
  let e : {e // e ∈ hEdges T.cells} := ⟨s.edges[k]'hk, he⟩
  have hs_eq : hSegOfEdge T e = s := (eq_hSegOfEdge hs (List.getElem_mem hk)).symm
  have hget := (getElem_eq_of_eq (congrArg HSeg.edges hs_eq) (hEdgeIdx_lt T e)).symm.trans
    (hEdgeIdx_getElem T e)
  have hk_eq : hEdgeIdx T e = k := ((T.hSeg_spec hs).2.1.getElem_inj_iff).mp hget
  rw [hs_eq, hk_eq]

private lemma vSegRecon_eval {T : RegularTMesh} {d₁ d₂ α β : ℕ} (hβ : β < d₂)
    (cV : {s // s ∈ T.vCrossCuts} → biDegreeSubmodule (d₁ - α - 1) d₂)
    (d : {v // v ∈ T.interiorVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1))
    {s : VSeg} (hs : s ∈ T.vSegs) {k : ℕ} (hk : k < s.edges.length)
    (he : s.edges[k]'hk ∈ vEdges T.cells) :
    vSegValOfData T hβ cV d (vSegOfEdge T ⟨s.edges[k]'hk, he⟩)
      (vEdgeIdx T ⟨s.edges[k]'hk, he⟩) = vSegValOfData T hβ cV d s k := by
  let e : {e // e ∈ vEdges T.cells} := ⟨s.edges[k]'hk, he⟩
  have hs_eq : vSegOfEdge T e = s := (eq_vSegOfEdge hs (List.getElem_mem hk)).symm
  have hget := (getElem_eq_of_eq (congrArg VSeg.edges hs_eq) (vEdgeIdx_lt T e)).symm.trans
    (vEdgeIdx_getElem T e)
  have hk_eq : vEdgeIdx T e = k := ((T.vSeg_spec hs).2.1.getElem_inj_iff).mp hget
  rw [hs_eq, hk_eq]

private lemma hSeg_sum_hVertexTerm_eq_zero {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) (d : LinearMap.ker (conformalityMapFull T d₁ d₂ α β))
    {s : HSeg} (hs : s ∈ T.hInteriorLEdges) :
    ∑ i ∈ Finset.range (s.edges.length + 1),
      (if hi : i < s.vertices.length then hVertexTerm T hα d.1 (s.vertices[i]'hi) else 0) = 0 := by
  have hs' := (T.mem_hInteriorLEdges_iff.mp hs).1
  ext1; rw [Submodule.coe_sum, Submodule.coe_zero, ← hSeg_vertices_length hs']
  have hmap : ∑ i ∈ Finset.range s.vertices.length,
      (if hi : i < s.vertices.length then hVertexTerm T hα d.1 (s.vertices[i]'hi) else 0).1 =
      (s.vertices.map fun v ↦ (hVertexTerm T hα d.1 v).1).sum := by
    rw [list_map_sum_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
  rw [hmap, ← List.sum_toFinset _ (T.hSeg_spec hs').2.2.1,
    ← Finset.sum_attach s.vertices.toFinset (fun v ↦ (hVertexTerm T hα d.1 v).1)]
  have hker : ((conformalityMapFull T d₁ d₂ α β d.1).1 ⟨s, hs⟩).1 = 0 := by
    have h0 : conformalityMapFull T d₁ d₂ α β d.1 = 0 := d.2; rw [h0]; rfl
  rw [conformalityMapFull_apply, conformalityMap_fst_apply hα hβ] at hker; rw [← hker]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hv := (T.mem_interiorVertices_of_mem_hInteriorLEdges hs (List.mem_toFinset.mp v.2)).1
  simp [hVertexTerm, hv]

private lemma vSeg_sum_vVertexTerm_eq_zero {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) (d : LinearMap.ker (conformalityMapFull T d₁ d₂ α β))
    {s : VSeg} (hs : s ∈ T.vInteriorLEdges) :
    ∑ i ∈ Finset.range (s.edges.length + 1),
      (if hi : i < s.vertices.length then vVertexTerm T hβ d.1 (s.vertices[i]'hi) else 0) = 0 := by
  have hs' := (T.mem_vInteriorLEdges_iff.mp hs).1
  ext1; rw [Submodule.coe_sum, Submodule.coe_zero, ← vSeg_vertices_length hs']
  have hmap : ∑ i ∈ Finset.range s.vertices.length,
      (if hi : i < s.vertices.length then vVertexTerm T hβ d.1 (s.vertices[i]'hi) else 0).1 =
      (s.vertices.map fun v ↦ (vVertexTerm T hβ d.1 v).1).sum := by
    rw [list_map_sum_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
  rw [hmap, ← List.sum_toFinset _ (T.vSeg_spec hs').2.2.1,
    ← Finset.sum_attach s.vertices.toFinset (fun v ↦ (vVertexTerm T hβ d.1 v).1)]
  have hker : ((conformalityMapFull T d₁ d₂ α β d.1).2 ⟨s, hs⟩).1 = 0 := by
    have h0 : conformalityMapFull T d₁ d₂ α β d.1 = 0 := d.2; rw [h0]; rfl
  rw [conformalityMapFull_apply, conformalityMap_snd_apply hα hβ] at hker; rw [← hker]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hv := (T.mem_interiorVertices_of_mem_vInteriorLEdges hs (List.mem_toFinset.mp v.2)).1
  simp [vVertexTerm, hv]

private lemma hVal_sub_recon {T : RegularTMesh} {d₁ d₂ α β : ℕ} (hα : α < d₁) (hβ : β < d₂)
    (cH : {s // s ∈ T.hCrossCuts} → biDegreeSubmodule d₁ (d₂ - β - 1))
    (d : LinearMap.ker (conformalityMapFull T d₁ d₂ α β)) (v : {v // v ∈ T.interiorVertices}) :
    let μ := fun e ↦ hSegValOfData T hα cH d.1 (hSegOfEdge T e) (hEdgeIdx T e)
    hValRight T μ v.1 - hValLeft T μ v.1 = hVertexTerm T hα d.1 v.1 := by
  intro μ
  obtain ⟨s, hs, hvs⟩ := T.exists_hSeg_of_interiorVertex v.2
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hvs
  have hsp := T.hSeg_spec hs
  have hlen := hSeg_vertices_length hs
  have hpos : 0 < s.edges.length := List.length_pos_of_ne_nil hsp.1
  rcases Nat.eq_zero_or_pos i with rfl | hgt0
  · have hv_eq : v.1 = s.leftEndpoint := hget.symm.trans (hSeg_vertices_zero hs)
    have hL : s.leftEndpoint ∈ T.interiorVertices := hv_eq ▸ v.2
    obtain ⟨hleft, hright⟩ := hSeg_leftEndpoint_incident hs
    rw [hv_eq, hValRight_of_some hright, hValLeft_of_none hleft, sub_zero,
      show (⟨s.edges.head hsp.1, (hsp.2.2.2.1 _ (List.head_mem hsp.1)).1⟩ :
        {e // e ∈ hEdges T.cells}) = ⟨s.edges[0]'hpos, (hsp.2.2.2.1 _ (List.getElem_mem hpos)).1⟩
        from Subtype.ext (List.head_eq_getElem_zero hsp.1)]
    dsimp only [μ]
    rw [hSegRecon_eval hα cH d.1 hs hpos, hSegValOfData, segChainVal_zero_of_hL _ _ hL,
      dite_eq_left_of_eq_true (eq_true (by omega : 0 < s.vertices.length)), hSeg_vertices_zero hs]
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ (hlen ▸ hi)) with hilt | rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hgt0)
      have hv_eq : v.1 = ((s.edges[j]'(Nat.lt_of_succ_lt hilt)).x₁, s.y) :=
        hget.symm.trans (hSeg_vertices_succ hs (Nat.lt_of_succ_lt hilt))
      obtain ⟨heᵢ, heₙ, _, hleft, hright⟩ := hSeg_internal_incident hs j hilt
      rw [hv_eq, hValRight_of_some hright, hValLeft_of_some hleft]
      dsimp only [μ]
      rw [hSegRecon_eval hα cH d.1 hs hilt heₙ,
        hSegRecon_eval hα cH d.1 hs (Nat.lt_of_succ_lt hilt) heᵢ,
        hSegValOfData, hSegValOfData, segChainVal_step _ _ hilt,
        dite_eq_left_of_eq_true (eq_true hi), hSeg_vertices_succ hs (Nat.lt_of_succ_lt hilt)]
    · have hv_eq : v.1 = s.rightEndpoint := hget.symm.trans (hSeg_vertices_last hs)
      have hR : s.rightEndpoint ∈ T.interiorVertices := hv_eq ▸ v.2
      obtain ⟨hright, hleft⟩ := hSeg_rightEndpoint_incident hs
      rw [hv_eq, hValRight_of_none hright, hValLeft_of_some hleft, zero_sub,
        show (⟨s.edges.getLast hsp.1, (hsp.2.2.2.1 _ (List.getLast_mem hsp.1)).1⟩ :
          {e // e ∈ hEdges T.cells}) =
          ⟨s.edges[s.edges.length - 1]'(Nat.sub_lt hpos zero_lt_one),
            (hsp.2.2.2.1 _ (List.getElem_mem _)).1⟩
          from Subtype.ext (List.getLast_eq_getElem hsp.1)]
      dsimp only [μ]
      rw [hSegRecon_eval hα cH d.1 hs (Nat.sub_lt hpos zero_lt_one), hSegValOfData,
        neg_segChainVal_last hpos _ _ hR (fun hL ↦
          hSeg_sum_hVertexTerm_eq_zero hα hβ d (T.mem_hInteriorLEdges_iff.mpr ⟨hs, hL, hR⟩)),
        dite_eq_left_of_eq_true (eq_true hi), hSeg_vertices_last hs]

private lemma vVal_sub_recon {T : RegularTMesh} {d₁ d₂ α β : ℕ} (hα : α < d₁) (hβ : β < d₂)
    (cV : {s // s ∈ T.vCrossCuts} → biDegreeSubmodule (d₁ - α - 1) d₂)
    (d : LinearMap.ker (conformalityMapFull T d₁ d₂ α β)) (v : {v // v ∈ T.interiorVertices}) :
    let lam := fun e ↦ vSegValOfData T hβ cV d.1 (vSegOfEdge T e) (vEdgeIdx T e)
    vValTop T lam v.1 - vValBot T lam v.1 = vVertexTerm T hβ d.1 v.1 := by
  intro lam
  obtain ⟨s, hs, hvs⟩ := T.exists_vSeg_of_interiorVertex v.2
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hvs
  have hsp := T.vSeg_spec hs
  have hlen := vSeg_vertices_length hs
  have hpos : 0 < s.edges.length := List.length_pos_of_ne_nil hsp.1
  rcases Nat.eq_zero_or_pos i with rfl | hgt0
  · have hv_eq : v.1 = s.botEndpoint := hget.symm.trans (vSeg_vertices_zero hs)
    have hB : s.botEndpoint ∈ T.interiorVertices := hv_eq ▸ v.2
    obtain ⟨hbot, htop⟩ := vSeg_botEndpoint_incident hs
    rw [hv_eq, vValTop_of_some htop, vValBot_of_none hbot, sub_zero,
      show (⟨s.edges.head hsp.1, (hsp.2.2.2.1 _ (List.head_mem hsp.1)).1⟩ :
        {e // e ∈ vEdges T.cells}) = ⟨s.edges[0]'hpos, (hsp.2.2.2.1 _ (List.getElem_mem hpos)).1⟩
        from Subtype.ext (List.head_eq_getElem_zero hsp.1)]
    dsimp only [lam]
    rw [vSegRecon_eval hβ cV d.1 hs hpos, vSegValOfData, segChainVal_zero_of_hL _ _ hB,
      dite_eq_left_of_eq_true (eq_true (by omega : 0 < s.vertices.length)), vSeg_vertices_zero hs]
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ (hlen ▸ hi)) with hilt | rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hgt0)
      have hv_eq : v.1 = (s.x, (s.edges[j]'(Nat.lt_of_succ_lt hilt)).y₁) :=
        hget.symm.trans (vSeg_vertices_succ hs (Nat.lt_of_succ_lt hilt))
      obtain ⟨heᵢ, heₙ, _, hbot, htop⟩ := vSeg_internal_incident hs j hilt
      rw [hv_eq, vValTop_of_some htop, vValBot_of_some hbot]
      dsimp only [lam]
      rw [vSegRecon_eval hβ cV d.1 hs hilt heₙ,
        vSegRecon_eval hβ cV d.1 hs (Nat.lt_of_succ_lt hilt) heᵢ,
        vSegValOfData, vSegValOfData, segChainVal_step _ _ hilt,
        dite_eq_left_of_eq_true (eq_true hi), vSeg_vertices_succ hs (Nat.lt_of_succ_lt hilt)]
    · have hv_eq : v.1 = s.topEndpoint := hget.symm.trans (vSeg_vertices_last hs)
      have hT : s.topEndpoint ∈ T.interiorVertices := hv_eq ▸ v.2
      obtain ⟨htop, hbot⟩ := vSeg_topEndpoint_incident hs
      rw [hv_eq, vValTop_of_none htop, vValBot_of_some hbot, zero_sub,
        show (⟨s.edges.getLast hsp.1, (hsp.2.2.2.1 _ (List.getLast_mem hsp.1)).1⟩ :
          {e // e ∈ vEdges T.cells}) =
          ⟨s.edges[s.edges.length - 1]'(Nat.sub_lt hpos zero_lt_one),
            (hsp.2.2.2.1 _ (List.getElem_mem _)).1⟩
          from Subtype.ext (List.getLast_eq_getElem hsp.1)]
      dsimp only [lam]
      rw [vSegRecon_eval hβ cV d.1 hs (Nat.sub_lt hpos zero_lt_one), vSegValOfData,
        neg_segChainVal_last hpos _ _ hT (fun hB ↦
          vSeg_sum_vVertexTerm_eq_zero hα hβ d (T.mem_vInteriorLEdges_iff.mpr ⟨hs, hB, hT⟩)),
        dite_eq_left_of_eq_true (eq_true hi), vSeg_vertices_last hs]

/-- Canonical linear equivalence identifying compatible edge cofactors `(μ, λ)` with horizontal
cross-cut cofactors, vertical cross-cut cofactors, and vertex cofactors in
`ker (conformalityMapFull T d₁ d₂ α β)` (Section 3, Equations (6)–(11)). -/
def compatibleEdgeCofactorsEquiv (T : RegularTMesh) {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) :
    compatibleEdgeCofactors T d₁ d₂ α β hα hβ ≃ₗ[ℝ]
      ({s // s ∈ T.hCrossCuts} → biDegreeSubmodule d₁ (d₂ - β - 1)) ×
      ({s // s ∈ T.vCrossCuts} → biDegreeSubmodule (d₁ - α - 1) d₂) ×
      LinearMap.ker (conformalityMapFull T d₁ d₂ α β) := by
  let vCof (x : compatibleEdgeCofactors T d₁ d₂ α β hα hβ)
      (v : {v // v ∈ T.interiorVertices}) : biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1) :=
    (existsUnique_vertex_cofactor (vValTop T x.1.2 v.1) (vValBot T x.1.2 v.1)
      (hValRight T x.1.1 v.1) (hValLeft T x.1.1 v.1)
      (mem_compatibleEdgeCofactors_iff_vertex_mul.mp x.2 v)).choose
  have hvCof_spec : ∀ x v,
      (vValTop T x.1.2 v.1).1 - (vValBot T x.1.2 v.1).1 = (vCof x v).1 * yFactor v.1.2 (β + 1) ∧
      (hValRight T x.1.1 v.1).1 - (hValLeft T x.1.1 v.1).1 = (vCof x v).1 * xFactor v.1.1 (α + 1) :=
    fun x v ↦ (existsUnique_vertex_cofactor _ _ _ _
      (mem_compatibleEdgeCofactors_iff_vertex_mul.mp x.2 v)).choose_spec.1
  have hvCof_uniq : ∀ x v (d₀ : biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)),
      (vValTop T x.1.2 v.1).1 - (vValBot T x.1.2 v.1).1 = d₀.1 * yFactor v.1.2 (β + 1) →
      (hValRight T x.1.1 v.1).1 - (hValLeft T x.1.1 v.1).1 = d₀.1 * xFactor v.1.1 (α + 1) →
      d₀ = vCof x v := fun x v d₀ h1 h2 ↦
    (existsUnique_vertex_cofactor _ _ _ _
      (mem_compatibleEdgeCofactors_iff_vertex_mul.mp x.2 v)).choose_spec.2 d₀ ⟨h1, h2⟩
  have hvCof_ker : ∀ x, vCof x ∈ LinearMap.ker (conformalityMapFull T d₁ d₂ α β) := fun x ↦ by
    rw [LinearMap.mem_ker]
    refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
    · ext1; have hs' := (T.mem_hInteriorLEdges_iff.mp s.2).1
      rw [conformalityMapFull_apply, conformalityMap_fst_apply hα hβ]
      have hcongr : ∑ v ∈ s.1.vertices.toFinset.attach,
          (restrictNonFree T d₁ d₂ α β (vCof x) ⟨v.1,
            T.mem_nonFreeIntVertices_of_mem_hInteriorLEdges s.2
              (List.mem_toFinset.mp v.2)⟩).1 * xFactor v.1.1 (α + 1) =
          ∑ v ∈ s.1.vertices.toFinset.attach,
            (hValRight T x.1.1 v.1 - hValLeft T x.1.1 v.1).1 :=
        Finset.sum_congr rfl fun v _ ↦ by
          have hv := (T.mem_interiorVertices_of_mem_hInteriorLEdges s.2
            (List.mem_toFinset.mp v.2)).1
          rw [restrictNonFree_apply, ← (hvCof_spec x ⟨v.1, hv⟩).2]; rfl
      rw [hcongr,
        Finset.sum_attach s.1.vertices.toFinset
          (fun v ↦ (hValRight T x.1.1 v - hValLeft T x.1.1 v).1),
        List.sum_toFinset _ (T.hSeg_spec hs').2.2.1,
        show (s.1.vertices.map fun v ↦ (hValRight T x.1.1 v - hValLeft T x.1.1 v).1) =
          (s.1.vertices.map fun v ↦ hValRight T x.1.1 v - hValLeft T x.1.1 v).map Subtype.val
          by rw [List.map_map]; rfl,
        ← coe_list_sum_biDegree, hSeg_sum_hVal_sub hs' x.1.1]; rfl
    · ext1; have hs' := (T.mem_vInteriorLEdges_iff.mp s.2).1
      rw [conformalityMapFull_apply, conformalityMap_snd_apply hα hβ]
      have hcongr : ∑ v ∈ s.1.vertices.toFinset.attach,
          (restrictNonFree T d₁ d₂ α β (vCof x) ⟨v.1,
            T.mem_nonFreeIntVertices_of_mem_vInteriorLEdges s.2
              (List.mem_toFinset.mp v.2)⟩).1 * yFactor v.1.2 (β + 1) =
          ∑ v ∈ s.1.vertices.toFinset.attach,
            (vValTop T x.1.2 v.1 - vValBot T x.1.2 v.1).1 :=
        Finset.sum_congr rfl fun v _ ↦ by
          have hv := (T.mem_interiorVertices_of_mem_vInteriorLEdges s.2
            (List.mem_toFinset.mp v.2)).1
          rw [restrictNonFree_apply, ← (hvCof_spec x ⟨v.1, hv⟩).1]; rfl
      rw [hcongr,
        Finset.sum_attach s.1.vertices.toFinset
          (fun v ↦ (vValTop T x.1.2 v - vValBot T x.1.2 v).1),
        List.sum_toFinset _ (T.vSeg_spec hs').2.2.1,
        show (s.1.vertices.map fun v ↦ (vValTop T x.1.2 v - vValBot T x.1.2 v).1) =
          (s.1.vertices.map fun v ↦ vValTop T x.1.2 v - vValBot T x.1.2 v).map Subtype.val
          by rw [List.map_map]; rfl,
        ← coe_list_sum_biDegree, vSeg_sum_vVal_sub hs' x.1.2]; rfl
  let cHOf (x : compatibleEdgeCofactors T d₁ d₂ α β hα hβ) (s : {s // s ∈ T.hCrossCuts}) :
      biDegreeSubmodule d₁ (d₂ - β - 1) :=
    have hs' := (T.mem_hCrossCuts_iff.mp s.2).1
    have hne := (T.hSeg_spec hs').1
    x.1.1 ⟨s.1.edges.head hne, ((T.hSeg_spec hs').2.2.2.1 _ (List.head_mem hne)).1⟩
  let cVOf (x : compatibleEdgeCofactors T d₁ d₂ α β hα hβ) (s : {s // s ∈ T.vCrossCuts}) :
      biDegreeSubmodule (d₁ - α - 1) d₂ :=
    have hs' := (T.mem_vCrossCuts_iff.mp s.2).1
    have hne := (T.vSeg_spec hs').1
    x.1.2 ⟨s.1.edges.head hne, ((T.vSeg_spec hs').2.2.2.1 _ (List.head_mem hne)).1⟩
  let invEdges (y : ({s // s ∈ T.hCrossCuts} → biDegreeSubmodule d₁ (d₂ - β - 1)) ×
      ({s // s ∈ T.vCrossCuts} → biDegreeSubmodule (d₁ - α - 1) d₂) ×
      LinearMap.ker (conformalityMapFull T d₁ d₂ α β)) :
      ({e // e ∈ hEdges T.cells} → biDegreeSubmodule d₁ (d₂ - β - 1)) ×
      ({e // e ∈ vEdges T.cells} → biDegreeSubmodule (d₁ - α - 1) d₂) :=
    (fun e ↦ hSegValOfData T hα y.1 y.2.2.1 (hSegOfEdge T e) (hEdgeIdx T e),
     fun e ↦ vSegValOfData T hβ y.2.1 y.2.2.1 (vSegOfEdge T e) (vEdgeIdx T e))
  have hinv_compat : ∀ y, invEdges y ∈ compatibleEdgeCofactors T d₁ d₂ α β hα hβ := fun y ↦ by
    rw [mem_compatibleEdgeCofactors_iff_vertex_mul]; intro v
    have hH := congrArg Subtype.val (hVal_sub_recon hα hβ y.1 y.2.2 v)
    have hV := congrArg Subtype.val (vVal_sub_recon hα hβ y.2.1 y.2.2 v)
    simp only [Submodule.coe_sub, hVertexTerm, vVertexTerm, v.2, ↓reduceDIte] at hH hV
    change ((vValTop T (invEdges y).2 v.1).1 - (vValBot T (invEdges y).2 v.1).1) *
        xFactor v.1.1 (α + 1) =
      ((hValRight T (invEdges y).1 v.1).1 - (hValLeft T (invEdges y).1 v.1).1) *
        yFactor v.1.2 (β + 1)
    rw [hH, hV]; ring
  exact
    { toFun := fun x ↦ (cHOf x, cVOf x, ⟨vCof x, hvCof_ker x⟩)
      map_add' := fun x₁ x₂ ↦ by
        refine Prod.ext rfl (Prod.ext rfl (Subtype.ext (funext fun v ↦ ?_)))
        refine (hvCof_uniq (x₁ + x₂) v (vCof x₁ v + vCof x₂ v) ?_ ?_).symm
        · have h1 := (hvCof_spec x₁ v).1; have h2 := (hvCof_spec x₂ v).1
          simp only [Submodule.coe_add, Prod.snd_add, vValTop_add, vValBot_add, add_mul, ← h1, ← h2]
          ring
        · have h1 := (hvCof_spec x₁ v).2; have h2 := (hvCof_spec x₂ v).2
          simp only [Submodule.coe_add, Prod.fst_add, hValRight_add, hValLeft_add, add_mul,
            ← h1, ← h2]
          ring
      map_smul' := fun r x ↦ by
        refine Prod.ext rfl (Prod.ext rfl (Subtype.ext (funext fun v ↦ ?_)))
        refine (hvCof_uniq (r • x) v (r • vCof x v) ?_ ?_).symm
        · have h1 := (hvCof_spec x v).1
          have hT : vValTop T (r • x).1.2 v.1 = r • vValTop T x.1.2 v.1 :=
            vValTop_smul T r x.1.2 v.1
          have hB : vValBot T (r • x).1.2 v.1 = r • vValBot T x.1.2 v.1 :=
            vValBot_smul T r x.1.2 v.1
          rw [hT, hB, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
            Submodule.coe_smul_of_tower, smul_mul_assoc, ← h1, smul_sub]
        · have h1 := (hvCof_spec x v).2
          have hR : hValRight T (r • x).1.1 v.1 = r • hValRight T x.1.1 v.1 :=
            hValRight_smul T r x.1.1 v.1
          have hL : hValLeft T (r • x).1.1 v.1 = r • hValLeft T x.1.1 v.1 :=
            hValLeft_smul T r x.1.1 v.1
          rw [hR, hL, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
            Submodule.coe_smul_of_tower, smul_mul_assoc, ← h1, smul_sub]
      invFun := fun y ↦ ⟨invEdges y, hinv_compat y⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; refine Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_)
        · change hSegValOfData T hα (cHOf x) (vCof x) (hSegOfEdge T e) (hEdgeIdx T e) = x.1.1 e
          set s := hSegOfEdge T e; set k := hEdgeIdx T e
          have hs : s ∈ T.hSegs := hSegOfEdge_mem T e
          have hk : k < s.edges.length := hEdgeIdx_lt T e
          have hsp := T.hSeg_spec hs
          have hlen : s.vertices.length = s.edges.length + 1 := hSeg_vertices_length hs
          let Δ : ℕ → biDegreeSubmodule d₁ (d₂ - β - 1) := fun i ↦
            if hi : i < s.vertices.length then
              hValRight T x.1.1 (s.vertices[i]'hi) - hValLeft T x.1.1 (s.vertices[i]'hi)
            else 0
          have hsum_all : ∑ i ∈ Finset.range (s.edges.length + 1), Δ i = 0 := by
            dsimp only [Δ]
            rw [← hlen, ← list_map_sum_eq_sum_range s.vertices
              (fun v ↦ hValRight T x.1.1 v - hValLeft T x.1.1 v), hSeg_sum_hVal_sub hs x.1.1]
          have htake : ∑ i ∈ Finset.range (k + 1), Δ i = x.1.1 e := by
            dsimp only [Δ]
            rw [← list_take_map_sum_eq_sum_range s.vertices
                (fun v ↦ hValRight T x.1.1 v - hValLeft T x.1.1 v)
                (by omega : k + 1 ≤ s.vertices.length),
              hSeg_take_sum_hVal_sub hs x.1.1 k hk]
            exact congrArg x.1.1 (Subtype.ext (hEdgeIdx_getElem T e))
          have hterm_eq : ∀ i (hi : i < s.vertices.length), s.vertices[i]'hi ∈ T.interiorVertices →
              hVertexTerm T hα (vCof x) (s.vertices[i]'hi) = Δ i := fun i hi hint ↦ by
            ext1; simp only [hVertexTerm, Δ, hi, hint, ↓reduceDIte, Submodule.coe_sub]
            exact (hvCof_spec x ⟨s.vertices[i]'hi, hint⟩).2.symm
          exact (segChainVal_eq_of_diffs hk _ _ Δ hsum_all
            (fun hL ↦ by
              have hi0 : 0 < s.vertices.length := by omega
              rw [dite_eq_left_of_eq_true (eq_true hi0)]
              exact hterm_eq 0 hi0 (by rwa [hSeg_vertices_zero hs]))
            (fun hL hR ↦ by
              have hcr : s ∈ T.hCrossCuts := T.mem_hCrossCuts_iff.mpr
                ⟨hs, T.mem_boundaryVertices_iff.mpr ⟨hsp.2.2.2.2.2.1, hL⟩,
                  T.mem_boundaryVertices_iff.mpr ⟨hsp.2.2.2.2.2.2.1, hR⟩⟩
              have hi0 : 0 < s.vertices.length := by omega
              obtain ⟨hleft, hright⟩ := hSeg_leftEndpoint_incident hs
              simp only [hcr, ↓reduceDIte, cHOf, Δ, hi0, hSeg_vertices_zero hs,
                hValRight_of_some hright, hValLeft_of_none hleft, sub_zero])
            (fun i hi1 hin ↦ by
              have hi' : i < s.vertices.length := by omega
              rw [dite_eq_left_of_eq_true (eq_true hi')]
              obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
              obtain ⟨_, _, hint, _, _⟩ := hSeg_internal_incident hs j hin
              exact hterm_eq (j + 1) hi' (by rwa [hSeg_vertices_succ hs (Nat.lt_of_succ_lt hin)]))
            (fun hR ↦ by
              have hin : s.edges.length < s.vertices.length := by omega
              rw [dite_eq_left_of_eq_true (eq_true hin)]
              exact hterm_eq s.edges.length hin (by rwa [hSeg_vertices_last hs]))).trans htake
        · change vSegValOfData T hβ (cVOf x) (vCof x) (vSegOfEdge T e) (vEdgeIdx T e) = x.1.2 e
          set s := vSegOfEdge T e; set k := vEdgeIdx T e
          have hs : s ∈ T.vSegs := vSegOfEdge_mem T e
          have hk : k < s.edges.length := vEdgeIdx_lt T e
          have hsp := T.vSeg_spec hs
          have hlen : s.vertices.length = s.edges.length + 1 := vSeg_vertices_length hs
          let Δ : ℕ → biDegreeSubmodule (d₁ - α - 1) d₂ := fun i ↦
            if hi : i < s.vertices.length then
              vValTop T x.1.2 (s.vertices[i]'hi) - vValBot T x.1.2 (s.vertices[i]'hi)
            else 0
          have hsum_all : ∑ i ∈ Finset.range (s.edges.length + 1), Δ i = 0 := by
            dsimp only [Δ]
            rw [← hlen, ← list_map_sum_eq_sum_range s.vertices
              (fun v ↦ vValTop T x.1.2 v - vValBot T x.1.2 v), vSeg_sum_vVal_sub hs x.1.2]
          have htake : ∑ i ∈ Finset.range (k + 1), Δ i = x.1.2 e := by
            dsimp only [Δ]
            rw [← list_take_map_sum_eq_sum_range s.vertices
                (fun v ↦ vValTop T x.1.2 v - vValBot T x.1.2 v)
                (by omega : k + 1 ≤ s.vertices.length),
              vSeg_take_sum_vVal_sub hs x.1.2 k hk]
            exact congrArg x.1.2 (Subtype.ext (vEdgeIdx_getElem T e))
          have hterm_eq : ∀ i (hi : i < s.vertices.length), s.vertices[i]'hi ∈ T.interiorVertices →
              vVertexTerm T hβ (vCof x) (s.vertices[i]'hi) = Δ i := fun i hi hint ↦ by
            ext1; simp only [vVertexTerm, Δ, hi, hint, ↓reduceDIte, Submodule.coe_sub]
            exact (hvCof_spec x ⟨s.vertices[i]'hi, hint⟩).1.symm
          exact (segChainVal_eq_of_diffs hk _ _ Δ hsum_all
            (fun hB ↦ by
              have hi0 : 0 < s.vertices.length := by omega
              rw [dite_eq_left_of_eq_true (eq_true hi0)]
              exact hterm_eq 0 hi0 (by rwa [vSeg_vertices_zero hs]))
            (fun hB hT ↦ by
              have hcr : s ∈ T.vCrossCuts := T.mem_vCrossCuts_iff.mpr
                ⟨hs, T.mem_boundaryVertices_iff.mpr ⟨hsp.2.2.2.2.2.1, hB⟩,
                  T.mem_boundaryVertices_iff.mpr ⟨hsp.2.2.2.2.2.2.1, hT⟩⟩
              have hi0 : 0 < s.vertices.length := by omega
              obtain ⟨hbot, htop⟩ := vSeg_botEndpoint_incident hs
              simp only [hcr, ↓reduceDIte, cVOf, Δ, hi0, vSeg_vertices_zero hs,
                vValTop_of_some htop, vValBot_of_none hbot, sub_zero])
            (fun i hi1 hin ↦ by
              have hi' : i < s.vertices.length := by omega
              rw [dite_eq_left_of_eq_true (eq_true hi')]
              obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
              obtain ⟨_, _, hint, _, _⟩ := vSeg_internal_incident hs j hin
              exact hterm_eq (j + 1) hi' (by rwa [vSeg_vertices_succ hs (Nat.lt_of_succ_lt hin)]))
            (fun hT ↦ by
              have hin : s.edges.length < s.vertices.length := by omega
              rw [dite_eq_left_of_eq_true (eq_true hin)]
              exact hterm_eq s.edges.length hin (by rwa [vSeg_vertices_last hs]))).trans htake
      right_inv := fun y ↦ by
        refine Prod.ext (funext fun s ↦ ?_) (Prod.ext (funext fun s ↦ ?_)
          (Subtype.ext (funext fun v ↦ ?_)))
        · obtain ⟨hs, hL, hR⟩ := T.mem_hCrossCuts_iff.mp s.2
          have hne := (T.hSeg_spec hs).1; have hpos := List.length_pos_of_ne_nil hne
          change (invEdges y).1 ⟨s.1.edges.head hne, _⟩ = y.1 s
          rw [show (⟨s.1.edges.head hne, ((T.hSeg_spec hs).2.2.2.1 _ (List.head_mem hne)).1⟩ :
              {e // e ∈ hEdges T.cells}) =
              ⟨s.1.edges[0]'hpos, ((T.hSeg_spec hs).2.2.2.1 _ (List.getElem_mem hpos)).1⟩ from
              Subtype.ext (List.head_eq_getElem_zero hne)]
          dsimp only [invEdges]
          rw [hSegRecon_eval hα y.1 y.2.2.1 hs hpos, hSegValOfData,
            segChainVal_zero_of_not_hL_not_hR _ _
              (T.mem_boundaryVertices_iff.mp hL).2 (T.mem_boundaryVertices_iff.mp hR).2,
            dite_eq_left_of_eq_true (eq_true s.2)]
        · obtain ⟨hs, hB, hT⟩ := T.mem_vCrossCuts_iff.mp s.2
          have hne := (T.vSeg_spec hs).1; have hpos := List.length_pos_of_ne_nil hne
          change (invEdges y).2 ⟨s.1.edges.head hne, _⟩ = y.2.1 s
          rw [show (⟨s.1.edges.head hne, ((T.vSeg_spec hs).2.2.2.1 _ (List.head_mem hne)).1⟩ :
              {e // e ∈ vEdges T.cells}) =
              ⟨s.1.edges[0]'hpos, ((T.vSeg_spec hs).2.2.2.1 _ (List.getElem_mem hpos)).1⟩ from
              Subtype.ext (List.head_eq_getElem_zero hne)]
          dsimp only [invEdges]
          rw [vSegRecon_eval hβ y.2.1 y.2.2.1 hs hpos, vSegValOfData,
            segChainVal_zero_of_not_hL_not_hR _ _
              (T.mem_boundaryVertices_iff.mp hB).2 (T.mem_boundaryVertices_iff.mp hT).2,
            dite_eq_left_of_eq_true (eq_true s.2)]
        · refine (hvCof_uniq ⟨invEdges y, hinv_compat y⟩ v (y.2.2.1 v) ?_ ?_).symm
          · have hV := congrArg Subtype.val (vVal_sub_recon hα hβ y.2.1 y.2.2 v)
            simpa [invEdges, vVertexTerm, v.2] using hV
          · have hH := congrArg Subtype.val (hVal_sub_recon hα hβ y.1 y.2.2 v)
            simpa [invEdges, hVertexTerm, v.2] using hH }

/-! ### 4. Combined Cofactor Decomposition and Dimension Formula (Theorem 3.3 Core) -/

/-- Combined linear equivalence decomposing `cellJumpSubmodule T d₁ d₂ α β` into the base-cell
polynomial, horizontal and vertical cross-cut cofactors, free-vertex cofactors, and
`ker (conformalityMap T d₁ d₂ α β)` (Section 3, Theorem 3.3). -/
def cellJumpEquivCofactorData (T : RegularTMesh) {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) :
    cellJumpSubmodule T d₁ d₂ α β ≃ₗ[ℝ]
      biDegreeSubmodule d₁ d₂ ×
      ({s // s ∈ T.hCrossCuts} → biDegreeSubmodule d₁ (d₂ - β - 1)) ×
      ({s // s ∈ T.vCrossCuts} → biDegreeSubmodule (d₁ - α - 1) d₂) ×
      ({v // v ∈ T.freeVertices} → biDegreeSubmodule (d₁ - α - 1) (d₂ - β - 1)) ×
      LinearMap.ker (conformalityMap T d₁ d₂ α β) :=
  (cellJumpEquivBaseAndEdges T hα hβ).trans <|
    (LinearEquiv.prodCongr (LinearEquiv.refl ℝ _) (compatibleEdgeCofactorsEquiv T hα hβ)).trans <|
      LinearEquiv.prodCongr (LinearEquiv.refl ℝ _) <|
        LinearEquiv.prodCongr (LinearEquiv.refl ℝ _) <|
          LinearEquiv.prodCongr (LinearEquiv.refl ℝ _) (kerConformalityFullEquiv T d₁ d₂ α β)

private lemma finrank_of_equiv_prod (A B C : Type*)
    [AddCommGroup A] [Module ℝ A] [Module.Finite ℝ A]
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    (e : A ≃ₗ[ℝ] B × C) :
    Module.finrank ℝ A = Module.finrank ℝ B + Module.finrank ℝ C := by
  let f : A →ₗ[ℝ] B := (LinearMap.fst ℝ B C).comp e.toLinearMap
  have hsurj : Function.Surjective f := fun b ↦ ⟨e.symm (b, 0), by simp [f]⟩
  have hker : LinearMap.ker f ≃ₗ[ℝ] C :=
    { toFun := fun x ↦ (e x.1).2
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      invFun := fun c ↦ ⟨e.symm (0, c), by simp [f]⟩
      left_inv := fun x ↦ Subtype.ext <| e.injective <| by
        rw [e.apply_symm_apply]; exact Prod.ext x.2.symm rfl
      right_inv := fun c ↦ by simp }
  have hrk := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
  rw [f.quotKerEquivRange.finrank_eq, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    hker.finrank_eq] at hrk
  exact hrk.symm

/-- Algebraic core of Theorem 3.3 (`\label{the:dim1}`): exact real dimension of the edge-divisible
cell-polynomial space `cellJumpSubmodule T d₁ d₂ α β` in terms of cross-cuts, free vertices, and
`dim(ker M)`. -/
theorem finrank_cellJumpSubmodule (T : RegularTMesh) {d₁ d₂ α β : ℕ}
    (hα : α < d₁) (hβ : β < d₂) :
    Module.finrank ℝ (cellJumpSubmodule T d₁ d₂ α β) =
      (d₁ + 1) * (d₂ + 1) +
      T.numHCrossCuts * (d₁ + 1) * (d₂ - β) +
      T.numVCrossCuts * (d₂ + 1) * (d₁ - α) +
      T.numFreeVertices * (d₁ - α) * (d₂ - β) +
      Module.finrank ℝ (LinearMap.ker (conformalityMap T d₁ d₂ α β)) := by
  have : Module.Finite ℝ (cellJumpSubmodule T d₁ d₂ α β) :=
    FiniteDimensional.finiteDimensional_submodule _
  have : Module.Finite ℝ (LinearMap.ker (conformalityMapFull T d₁ d₂ α β)) :=
    FiniteDimensional.finiteDimensional_submodule _
  have : Module.Finite ℝ (compatibleEdgeCofactors T d₁ d₂ α β hα hβ) :=
    Module.Finite.equiv (compatibleEdgeCofactorsEquiv T hα hβ).symm
  have h1 := finrank_of_equiv_prod (cellJumpSubmodule T d₁ d₂ α β)
    (biDegreeSubmodule d₁ d₂) (compatibleEdgeCofactors T d₁ d₂ α β hα hβ)
    (cellJumpEquivBaseAndEdges T hα hβ)
  have h2 := finrank_of_equiv_prod (compatibleEdgeCofactors T d₁ d₂ α β hα hβ)
    ({s // s ∈ T.hCrossCuts} → biDegreeSubmodule d₁ (d₂ - β - 1))
    (({s // s ∈ T.vCrossCuts} → biDegreeSubmodule (d₁ - α - 1) d₂) ×
      LinearMap.ker (conformalityMapFull T d₁ d₂ α β))
    (compatibleEdgeCofactorsEquiv T hα hβ)
  have h2b := finrank_of_equiv_prod
    (({s // s ∈ T.vCrossCuts} → biDegreeSubmodule (d₁ - α - 1) d₂) ×
      LinearMap.ker (conformalityMapFull T d₁ d₂ α β))
    ({s // s ∈ T.vCrossCuts} → biDegreeSubmodule (d₁ - α - 1) d₂)
    (LinearMap.ker (conformalityMapFull T d₁ d₂ α β))
    (LinearEquiv.refl ℝ _)
  have h3 := finrank_ker_conformalityMapFull T hα hβ
  have hBase := finrank_biDegreeSubmodule d₁ d₂
  have hH : Module.finrank ℝ ({s // s ∈ T.hCrossCuts} → biDegreeSubmodule d₁ (d₂ - β - 1)) =
      T.numHCrossCuts * (d₁ + 1) * (d₂ - β) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, finrank_biDegreeSubmodule, show d₂ - β - 1 + 1 = d₂ - β by omega,
      ← T.numHCrossCuts_def]
    ring
  have hV : Module.finrank ℝ ({s // s ∈ T.vCrossCuts} → biDegreeSubmodule (d₁ - α - 1) d₂) =
      T.numVCrossCuts * (d₂ + 1) * (d₁ - α) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, finrank_biDegreeSubmodule, show d₁ - α - 1 + 1 = d₁ - α by omega,
      ← T.numVCrossCuts_def]
    ring
  omega

end Papers.arxiv_1210_5312

end
end
