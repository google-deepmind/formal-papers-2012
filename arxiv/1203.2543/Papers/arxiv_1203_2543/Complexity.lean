/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hélio B. Macêdo Filho, Simone Dantas,
   Raphael C. S. Machado, Celina M. H. de Figueiredo, "Biclique-colouring verification
   complexity and biclique-colouring power graphs", arXiv:1203.2543,
   https://arxiv.org/abs/1203.2543. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
import Papers.arxiv_1203_2543.ComplexityNP
import Papers.arxiv_1203_2543.CycleAlgorithm

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# `NP`-Completeness, `coNP`-Completeness, and Algorithm 1 Complexity

This module proves the hardness and completeness theorems of Section 2 and Section 6 together with
the binary polynomial-time computability of Algorithm 1 from Macêdo Filho, Dantas, Machado, and de
Figueiredo (`arXiv:1203.2543`, `main.tex`):

* **Theorem 1 (`thm:bicliquecoloracaoinvalidanpcompleto`, `main.tex:226-341`)**:
  `c4k4FreeBicliqueContainment_npComplete` and `bicliqueContainment_npComplete`, proved via the
  polynomial-time reduction `euThreeSATToBC` from `Cslib.Complexity.EUThreeSAT` using the 4-clause
  literal-overlap gadget and the universal-vertex / literal-matching / clause-vertex graph.
* **Corollary 2 (`cor:checkbicliquecolouring`, `main.tex:343-347`)**:
  `c4k4FreeBicliqueColoringCheck_coNPComplete` and `bicliqueColoringCheck_coNPComplete`.
* **Section 6 Corollary (`main.tex:1070-1073`)**:
  `c4k4FreeStarColoringCheck_coNPComplete` (`coNP`-completeness of checking a star-colouring on
  `{C_4, K_4}`-free graphs).
* **Algorithm 1 polynomial-time computability (`thm:algoritmopowerofcycle`, `main.tex:902-986`)**:
  `computableInPolyTime_cyclePowerBicliqueChromaticAlg`.
-/

namespace Papers.arxiv_1203_2543

open Cslib.Complexity Cslib.Logic.PL SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

section Reduction

private theorem computableInPolyTime_boolToNat :
    ComputableInPolyTime (fun b : Bool ↦ b.toNat) encBool encNat :=
  ComputableInPolyTime.of_finite _

/-- Literal vertex identifier `2 * (2 * v + b.toNat) + 1` (always odd). -/
private def litVertex (v : ℕ) (b : Bool) : ℕ :=
  2 * (2 * v + b.toNat) + 1

/-- Clause vertex identifier `2 * (idx + 1)` (always even and `≥ 2`). -/
private def clauseVertex (idx : ℕ) : ℕ :=
  2 * (idx + 1)

private lemma litVertex_ne_zero (v : ℕ) (b : Bool) : litVertex v b ≠ 0 := by
  unfold litVertex; omega

private lemma clauseVertex_ne_zero (i : ℕ) : clauseVertex i ≠ 0 := by
  unfold clauseVertex; omega

private lemma litVertex_ne_clauseVertex (v : ℕ) (b : Bool) (i : ℕ) :
    litVertex v b ≠ clauseVertex i := by
  unfold litVertex clauseVertex; omega

private lemma litVertex_inj {v₁ v₂ : ℕ} {b₁ b₂ : Bool} (h : litVertex v₁ b₁ = litVertex v₂ b₂) :
    v₁ = v₂ ∧ b₁ = b₂ := by
  unfold litVertex at h
  cases b₁ <;> cases b₂ <;> simp only [Bool.toNat_false, Bool.toNat_true] at h
  · exact ⟨by omega, rfl⟩
  · omega
  · omega
  · exact ⟨by omega, rfl⟩

private lemma clauseVertex_inj {i j : ℕ} (h : clauseVertex i = clauseVertex j) : i = j := by
  unfold clauseVertex at h; omega

private lemma bool_eq_of_ne_ne {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : c = a := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact absurd rfl h1 | exact absurd rfl h2

private lemma bool_not_eq_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

private lemma bool_eq_of_ne_not {a b : Bool} (h : a ≠ !b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

/-- 4-clause gadget of Theorem 1 (`main.tex:295-302`): replaces clause `(l₁, l₂, l₃)` at index `j`
with four 3-clauses using three fresh variables `y₀, y₁, y₂` unique to `j`, ensuring distinct
clauses share at most one literal. -/
private def expandClause (cj : Clause ℕ × ℕ) : CNF ℕ :=
  let l₁ := cj.1.getD 0 (0, false)
  let l₂ := cj.1.getD 1 (0, false)
  let l₃ := cj.1.getD 2 (0, false)
  let j := cj.2
  let y₀ := 2 * (3 * j) + 1
  let y₁ := 2 * (3 * j + 1) + 1
  let y₂ := 2 * (3 * j + 2) + 1
  [[(2 * l₁.1, l₁.2), (y₀, true), (y₁, true)],
   [(2 * l₂.1, l₂.2), (y₀, true), (y₁, false)],
   [(2 * l₂.1, l₂.2), (y₀, false), (y₂, true)],
   [(2 * l₃.1, l₃.2), (y₀, false), (y₂, false)]]

/-- Expanded CNF formula applying `expandClause` to every indexed clause of `φ`. -/
private def expandCNF (φ : CNF ℕ) : CNF ℕ :=
  φ.zipIdx.flatMap expandClause

/-- Graph construction of Theorem 1 (`main.tex:243-261`) from a CNF formula `ψ`. -/
private def graphOfCNF (ψ : CNF ℕ) : BicliqueContainmentInstance :=
  let litVerts := ψ.vars.flatMap fun v ↦ [litVertex v false, litVertex v true]
  let clauseVerts := ψ.zipIdx.map fun cj ↦ clauseVertex cj.2
  let vPrime := 0 :: litVerts
  let allVerts := vPrime ++ clauseVerts
  let uEdges := (litVerts ++ clauseVerts).map fun w ↦ (0, w)
  let litEdges := ψ.vars.map fun v ↦ (litVertex v false, litVertex v true)
  let clauseEdges :=
    ψ.zipIdx.flatMap fun cj ↦ cj.1.map fun l ↦ (clauseVertex cj.2, litVertex l.1 l.2)
  ⟨⟨allVerts, uEdges ++ litEdges ++ clauseEdges⟩, vPrime⟩

/-- Fixed `{C_4, K_4}`-free YES-instance (`K_2` with `V' = V`). -/
private def bcYesInstance : BicliqueContainmentInstance :=
  ⟨⟨[0, 1], [(0, 1)]⟩, [0, 1]⟩

/-- Fixed `{C_4, K_4}`-free NO-instance (`K_1` with `V' = ∅`). -/
private def bcNoInstance : BicliqueContainmentInstance :=
  ⟨⟨[0], []⟩, []⟩

/-- Complete polynomial-time reduction from `EUThreeSAT` to `{C_4, K_4}`-free
**Biclique Containment** (`thm:bicliquecoloracaoinvalidanpcompleto`, `main.tex:237-341`). -/
def euThreeSATToBC (φ : CNF ℕ) : BicliqueContainmentInstance :=
  if !EUThreeSAT.syntaxCheck φ then bcNoInstance
  else if φ.isEmpty then bcYesInstance
  else graphOfCNF (expandCNF φ)

private lemma expandClause_length (cj : Clause ℕ × ℕ) : (expandClause cj).length = 4 := rfl

private lemma expandCNF_length (φ : CNF ℕ) : (expandCNF φ).length = 4 * φ.length := by
  unfold expandCNF
  have h := List.length_flatMap (l := φ.zipIdx) (f := expandClause)
  simp only [expandClause_length, List.map_const', List.length_zipIdx, List.sum_replicate,
    smul_eq_mul] at h
  omega

private lemma expandCNF_getElem (φ : CNF ℕ) (i : ℕ) (hi : i < (expandCNF φ).length) :
    have hq : i / 4 < φ.length := by rw [expandCNF_length] at hi; omega
    (expandCNF φ)[i] = (expandClause (φ[i / 4], i / 4))[i % 4]'(by
      rw [expandClause_length]; exact Nat.mod_lt i (by omega)) := by
  intro hq
  unfold expandCNF
  have hlen : ∀ l : List (Clause ℕ × ℕ), ∀ k (hk : k < (l.flatMap expandClause).length),
      have hkl : k / 4 < l.length := by
        have h1 : (l.flatMap expandClause).length = l.length * 4 := by
          rw [List.length_flatMap]; simp [expandClause_length]
        omega
      (l.flatMap expandClause)[k] =
        (expandClause l[k / 4])[k % 4]'(by
          rw [expandClause_length]; exact Nat.mod_lt k (by omega)) := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons a l ih =>
      intro k hk hkl
      simp only [List.flatMap_cons]
      by_cases hk4 : k < 4
      · rw [List.getElem_append_left (by rw [expandClause_length]; exact hk4)]
        have hdiv0 : k / 4 = 0 := Nat.div_eq_of_lt hk4
        have hmod : k % 4 = k := Nat.mod_eq_of_lt hk4
        simp only [hdiv0, hmod, List.getElem_cons_zero]
      · rw [List.getElem_append_right (by rw [expandClause_length]; omega)]
        have hksub : k - 4 < (l.flatMap expandClause).length := by
          simp only [List.flatMap_cons, List.length_append, expandClause_length] at hk
          omega
        have h1 := ih (k - 4) hksub
        have hdiv : k / 4 = (k - 4) / 4 + 1 := by omega
        have hmod : k % 4 = (k - 4) % 4 := by omega
        have hlen4 : (expandClause a).length = 4 := rfl
        have hstep : (l.flatMap expandClause)[k - (expandClause a).length]'(by
            rw [hlen4]; exact hksub) = (l.flatMap expandClause)[k - 4]'hksub := by
          congr 1
        rw [hstep, h1]
        have heq_l : l[(k - 4) / 4]'(by
            have h2 : (l.flatMap expandClause).length = l.length * 4 := by
              rw [List.length_flatMap]; simp [expandClause_length]
            omega) = (a :: l)[k / 4] := by
          simp only [hdiv, List.getElem_cons_succ]
        simp only [heq_l, hmod]
  have hmain := hlen φ.zipIdx i hi
  rw [hmain]
  have hzip : φ.zipIdx[i / 4]'(by simpa using hq) = (φ[i / 4], i / 4) := by
    simp [List.getElem_zipIdx]
  simp only [hzip]

private lemma expandCNF_isExactThreeDistinct {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) :
    (expandCNF φ).IsExactThreeDistinct := by
  intro d hd
  obtain ⟨⟨c, j⟩, hcj, hd'⟩ := List.mem_flatMap.mp hd
  have hget := List.mem_zipIdx_iff_getElem?.mp hcj
  dsimp only at hget
  obtain ⟨hj, heq⟩ := List.getElem?_eq_some_iff.mp hget
  have hc : c ∈ φ := heq ▸ List.getElem_mem hj
  obtain ⟨l₁, l₂, l₃, rfl, -, -, -⟩ := Clause.isExactThreeDistinct_iff.mp (hφ c hc)
  simp only [expandClause, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons,
    List.not_mem_nil, or_false] at hd'
  rcases hd' with rfl | rfl | rfl | rfl <;>
    exact Clause.isExactThreeDistinct_iff.mpr ⟨_, _, _, rfl, by omega, by omega, by omega⟩

private lemma expandClause_same_index_at_most_one {l₁ l₂ l₃ : Literal ℕ}
    (h12 : l₁.1 ≠ l₂.1) (h13 : l₁.1 ≠ l₃.1) (h23 : l₂.1 ≠ l₃.1)
    {j r₁ r₂ : ℕ} (hr₁ : r₁ < 4) (hr₂ : r₂ < 4) (hreq : r₁ ≠ r₂) {x y : Literal ℕ}
    (hx1 : x ∈ (expandClause ([l₁, l₂, l₃], j))[r₁]'hr₁)
    (hx2 : x ∈ (expandClause ([l₁, l₂, l₃], j))[r₂]'hr₂)
    (hy1 : y ∈ (expandClause ([l₁, l₂, l₃], j))[r₁]'hr₁)
    (hy2 : y ∈ (expandClause ([l₁, l₂, l₃], j))[r₂]'hr₂) :
    x = y := by
  interval_cases r₁ <;> interval_cases r₂
  all_goals try exact absurd rfl hreq
  all_goals
    simp only [expandClause, List.getD_cons_zero, List.getD_cons_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2 hy1 hy2
  all_goals
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with hx2 | hx2 | hx2 <;>
      first
      | exact absurd (Prod.mk.inj hx2).1 (by omega)
      | exact absurd (Prod.mk.inj hx2).2 (by decide)
      | (rcases hy1 with rfl | rfl | rfl <;> rcases hy2 with hy2 | hy2 | hy2 <;>
          first
          | rfl
          | exact absurd (Prod.mk.inj hy2).1 (by omega)
          | exact absurd (Prod.mk.inj hy2).2 (by decide))

private lemma expandClause_diff_index_at_most_one {a₁ a₂ a₃ b₁ b₂ b₃ : Literal ℕ}
    {j₁ j₂ r₁ r₂ : ℕ} (hjne : j₁ ≠ j₂) (hr₁ : r₁ < 4) (hr₂ : r₂ < 4) {x y : Literal ℕ}
    (hx1 : x ∈ (expandClause ([a₁, a₂, a₃], j₁))[r₁]'hr₁)
    (hx2 : x ∈ (expandClause ([b₁, b₂, b₃], j₂))[r₂]'hr₂)
    (hy1 : y ∈ (expandClause ([a₁, a₂, a₃], j₁))[r₁]'hr₁)
    (hy2 : y ∈ (expandClause ([b₁, b₂, b₃], j₂))[r₂]'hr₂) :
    x = y := by
  interval_cases r₁ <;> interval_cases r₂
  all_goals
    simp only [expandClause, List.getD_cons_zero, List.getD_cons_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2 hy1 hy2
  all_goals
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with hx2 | hx2 | hx2
    all_goals try exact absurd (Prod.mk.inj hx2).1 (by omega)
    rcases hy1 with rfl | rfl | rfl <;> rcases hy2 with hy2 | hy2 | hy2 <;>
      first | rfl | exact absurd (Prod.mk.inj hy2).1 (by omega)

private lemma expandCNF_at_most_one_common {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < (expandCNF φ).length) (hi₂ : i₂ < (expandCNF φ).length)
    (hne : i₁ ≠ i₂) {l₁ l₂ : Literal ℕ}
    (h11 : l₁ ∈ (expandCNF φ)[i₁]) (h12 : l₁ ∈ (expandCNF φ)[i₂])
    (h21 : l₂ ∈ (expandCNF φ)[i₁]) (h22 : l₂ ∈ (expandCNF φ)[i₂]) :
    l₁ = l₂ := by
  have hq₁ : i₁ / 4 < φ.length := by rw [expandCNF_length] at hi₁; omega
  have hq₂ : i₂ / 4 < φ.length := by rw [expandCNF_length] at hi₂; omega
  rw [expandCNF_getElem φ i₁ hi₁] at h11 h21
  rw [expandCNF_getElem φ i₂ hi₂] at h12 h22
  obtain ⟨a₁, a₂, a₃, ha_eq, ha12, ha13, ha23⟩ :=
    Clause.isExactThreeDistinct_iff.mp (hφ φ[i₁ / 4] (List.getElem_mem hq₁))
  obtain ⟨b₁, b₂, b₃, hb_eq, -, -, -⟩ :=
    Clause.isExactThreeDistinct_iff.mp (hφ φ[i₂ / 4] (List.getElem_mem hq₂))
  rw [ha_eq] at h11 h21
  rw [hb_eq] at h12 h22
  by_cases hqeq : i₁ / 4 = i₂ / 4
  · have hreq : i₁ % 4 ≠ i₂ % 4 := by omega
    have hbeq : [b₁, b₂, b₃] = [a₁, a₂, a₃] := by
      rw [← hb_eq, ← ha_eq]; congr 1; exact hqeq.symm
    simp only [List.cons.injEq, and_true] at hbeq
    obtain ⟨rfl, rfl, rfl⟩ := hbeq
    rw [← hqeq] at h12 h22
    exact expandClause_same_index_at_most_one ha12 ha13 ha23
      (Nat.mod_lt i₁ (by omega)) (Nat.mod_lt i₂ (by omega)) hreq h11 h12 h21 h22
  · exact expandClause_diff_index_at_most_one hqeq
      (Nat.mod_lt i₁ (by omega)) (Nat.mod_lt i₂ (by omega)) h11 h12 h21 h22

private lemma expandCNF_satisfiable_iff {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) :
    (expandCNF φ).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun v ↦ τ (2 * v), (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨l₁, l₂, l₃, hcl, -, -, -⟩ := Clause.isExactThreeDistinct_iff.mp (hφ _ hc)
    have hall : ∀ d ∈ expandClause (φ[j], j), d.eval τ = true := by
      intro d hd
      exact (CNF.eval_eq_true_iff _ _).mp hτ d
        (List.mem_flatMap.mpr ⟨(φ[j], j),
          List.mem_zipIdx_iff_getElem?.mpr (by simp [hj]), hd⟩)
    rw [hcl] at hall ⊢
    have h0 := hall [(2 * l₁.1, l₁.2), (2 * (3 * j) + 1, true), (2 * (3 * j + 1) + 1, true)]
      (by simp [expandClause])
    have h1 := hall [(2 * l₂.1, l₂.2), (2 * (3 * j) + 1, true), (2 * (3 * j + 1) + 1, false)]
      (by simp [expandClause])
    have h2 := hall [(2 * l₂.1, l₂.2), (2 * (3 * j) + 1, false), (2 * (3 * j + 2) + 1, true)]
      (by simp [expandClause])
    have h3 := hall [(2 * l₃.1, l₃.2), (2 * (3 * j) + 1, false), (2 * (3 * j + 2) + 1, false)]
      (by simp [expandClause])
    simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk] at h0 h1 h2 h3 ⊢
    cases h_l1 : (τ (2 * l₁.1) == l₁.2) <;>
    cases h_l2 : (τ (2 * l₂.1) == l₂.2) <;>
    cases h_l3 : (τ (2 * l₃.1) == l₃.2) <;>
    cases h_y0 : τ (2 * (3 * j) + 1) <;>
    cases h_y1 : τ (2 * (3 * j + 1) + 1) <;>
    cases h_y2 : τ (2 * (3 * j + 2) + 1) <;>
    simp_all
  · rintro ⟨σ, hσ⟩
    let τ : ℕ → Bool := fun x ↦
      if x % 2 = 0 then σ (x / 2)
      else
        let idx := (x - 1) / 2
        let j := idx / 3
        let r := idx % 3
        let c := φ.getD j []
        let l₁ := c.getD 0 (0, false)
        let l₂ := c.getD 1 (0, false)
        if Literal.eval σ l₁ then false
        else if Literal.eval σ l₂ then (r == 0 || r == 1)
        else true
    refine ⟨τ, (CNF.eval_eq_true_iff _ _).mpr fun d hd ↦ ?_⟩
    obtain ⟨⟨c, j⟩, hcj, hd'⟩ := List.mem_flatMap.mp hd
    have hget_zip := List.mem_zipIdx_iff_getElem?.mp hcj
    dsimp only at hget_zip
    obtain ⟨hj, hcj_eq⟩ := List.getElem?_eq_some_iff.mp hget_zip
    have hsat := (CNF.eval_eq_true_iff _ _).mp hσ φ[j] (List.getElem_mem hj)
    obtain ⟨l₁, l₂, l₃, hcl, -, -, -⟩ :=
      Clause.isExactThreeDistinct_iff.mp (hφ φ[j] (List.getElem_mem hj))
    have hc_eq : c = [l₁, l₂, l₃] := hcj_eq.symm.trans hcl
    have hget : φ.getD j [] = [l₁, l₂, l₃] := by
      rw [List.getD_eq_getElem _ _ hj, hcl]
    have hτ_even : ∀ v : ℕ, τ (2 * v) = σ v := fun v ↦ by
      dsimp only [τ]; simp
    have hτ_y : ∀ r : ℕ, r < 3 →
        τ (2 * (3 * j + r) + 1) =
          if Literal.eval σ l₁ then false
          else if Literal.eval σ l₂ then (r == 0 || r == 1)
          else true := by
      intro r hr
      dsimp only [τ]
      have hodd : ¬((2 * (3 * j + r) + 1) % 2 = 0) := by omega
      have hidx : (2 * (3 * j + r) + 1 - 1) / 2 = 3 * j + r := by omega
      have hj' : (3 * j + r) / 3 = j := by omega
      have hr' : (3 * j + r) % 3 = r := by omega
      simp only [hodd, ↓reduceIte, hidx, hj', hr', hget, List.getD_cons_zero, List.getD_cons_succ]
    rw [hcl] at hsat
    rw [hc_eq] at hd'
    simp only [expandClause, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons,
      List.not_mem_nil, or_false] at hd'
    simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false] at hsat
    have hy0 : τ (2 * (3 * j) + 1) =
        if Literal.eval σ l₁ then false
        else if Literal.eval σ l₂ then (0 == 0 || 0 == 1)
        else true := by
      simpa only [Nat.add_zero] using hτ_y 0 (by omega)
    have hy1 := hτ_y 1 (by omega)
    have hy2 := hτ_y 2 (by omega)
    rcases hd' with rfl | rfl | rfl | rfl <;>
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, hτ_even,
        hy0, hy1, hy2] <;>
      cases h1 : Literal.eval σ l₁ <;> cases h2 : Literal.eval σ l₂ <;>
        cases h3 : Literal.eval σ l₃ <;>
      simp_all [Literal.eval]

private lemma mem_graphOfCNF_vertices_iff (ψ : CNF ℕ) (w : ℕ) :
    w ∈ (graphOfCNF ψ).graph.vertices ↔
      w = 0 ∨ (∃ v ∈ ψ.vars, w = litVertex v false ∨ w = litVertex v true) ∨
        (∃ i < ψ.length, w = clauseVertex i) := by
  simp only [graphOfCNF, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
    List.not_mem_nil, or_false, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ((rfl | ⟨v, hv, h⟩) | ⟨⟨c, i⟩, hget, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨v, hv, h⟩)
    · dsimp only at hget
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hget
      exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
  · rintro (rfl | ⟨v, hv, h⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨v, hv, h⟩)
    · exact Or.inr ⟨(ψ[i], i), List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩, rfl⟩

private lemma mem_graphOfCNF_subset_iff (ψ : CNF ℕ) (w : ℕ) :
    w ∈ (graphOfCNF ψ).subset ↔
      w = 0 ∨ ∃ v ∈ ψ.vars, w = litVertex v false ∨ w = litVertex v true := by
  simp [graphOfCNF]

private lemma graphOfCNF_adj_zero_iff (ψ : CNF ℕ) {w : ℕ}
    (hw : w ∈ (graphOfCNF ψ).graph.vertices) :
    (graphOfCNF ψ).graph.toSimpleGraph.Adj 0 w ↔ w ≠ 0 := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨hne, _⟩; exact hne.symm
  · intro hne
    refine ⟨hne.symm, Or.inl ?_⟩
    simp only [graphOfCNF, List.mem_append, List.mem_map, Prod.mk.injEq, true_and]
    left; left
    rw [mem_graphOfCNF_vertices_iff] at hw
    rcases hw with rfl | ⟨v, hv, h⟩ | ⟨i, hi, rfl⟩
    · exact absurd rfl hne
    · exact ⟨w, Or.inl (List.mem_flatMap.mpr ⟨v, hv, by simpa using h⟩), rfl⟩
    · exact ⟨clauseVertex i, Or.inr ⟨(ψ[i], i),
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩), rfl⟩, rfl⟩

private lemma graphOfCNF_adj_lit_lit_iff (ψ : CNF ℕ) {v₁ v₂ : ℕ} {b₁ b₂ : Bool}
    (hv₁ : v₁ ∈ ψ.vars) :
    (graphOfCNF ψ).graph.toSimpleGraph.Adj (litVertex v₁ b₁) (litVertex v₂ b₂) ↔
      v₁ = v₂ ∧ b₁ ≠ b₂ := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, hed | hed⟩
    · simp only [graphOfCNF, List.mem_append, List.mem_map, List.mem_flatMap, Prod.mk.injEq] at hed
      rcases hed with (⟨_, _, h0, _⟩ | ⟨v, _, h1, h2⟩) | ⟨⟨c, i⟩, _, l, _, h1, _⟩
      · exact absurd h0.symm (litVertex_ne_zero _ _)
      · obtain ⟨rfl, rfl⟩ := litVertex_inj h1.symm
        obtain ⟨rfl, rfl⟩ := litVertex_inj h2.symm
        exact ⟨rfl, Bool.false_ne_true⟩
      · exact absurd h1.symm (litVertex_ne_clauseVertex _ _ _)
    · simp only [graphOfCNF, List.mem_append, List.mem_map, List.mem_flatMap, Prod.mk.injEq] at hed
      rcases hed with (⟨_, _, h0, _⟩ | ⟨v, _, h1, h2⟩) | ⟨⟨c, i⟩, _, l, _, h1, _⟩
      · exact absurd h0.symm (litVertex_ne_zero _ _)
      · obtain ⟨rfl, rfl⟩ := litVertex_inj h1.symm
        obtain ⟨rfl, rfl⟩ := litVertex_inj h2.symm
        exact ⟨rfl, Bool.false_ne_true.symm⟩
      · exact absurd h1.symm (litVertex_ne_clauseVertex _ _ _)
  · rintro ⟨rfl, hb⟩
    refine ⟨fun h ↦ hb (litVertex_inj h).2, ?_⟩
    cases b₁ <;> cases b₂
    · exact absurd rfl hb
    · left
      simp only [graphOfCNF, List.mem_append, List.mem_map]
      left; right; exact ⟨v₁, hv₁, rfl⟩
    · right
      simp only [graphOfCNF, List.mem_append, List.mem_map]
      left; right; exact ⟨v₁, hv₁, rfl⟩
    · exact absurd rfl hb

private lemma graphOfCNF_adj_clause_lit_iff (ψ : CNF ℕ) {i : ℕ} (hi : i < ψ.length)
    (v : ℕ) (b : Bool) :
    (graphOfCNF ψ).graph.toSimpleGraph.Adj (clauseVertex i) (litVertex v b) ↔
      (v, b) ∈ ψ[i] := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, hed | hed⟩
    · simp only [graphOfCNF, List.mem_append, List.mem_map, List.mem_flatMap, Prod.mk.injEq,
        List.mem_zipIdx_iff_getElem?] at hed
      rcases hed with (⟨_, _, h0, _⟩ | ⟨w, _, h1, _⟩) | ⟨⟨c, j⟩, hget, l, hl, h1, h2⟩
      · exact absurd h0.symm (clauseVertex_ne_zero _)
      · exact absurd h1 (litVertex_ne_clauseVertex _ _ _)
      · have hij : j = i := clauseVertex_inj h1
        subst hij
        dsimp only at hget
        obtain ⟨_, hc⟩ := List.getElem?_eq_some_iff.mp hget
        obtain ⟨rfl, rfl⟩ := litVertex_inj h2
        dsimp only at hl
        rwa [hc]
    · simp only [graphOfCNF, List.mem_append, List.mem_map, List.mem_flatMap, Prod.mk.injEq] at hed
      rcases hed with (⟨_, _, h0, _⟩ | ⟨w, _, _, h2⟩) | ⟨⟨c, j⟩, _, l, _, h1, _⟩
      · exact absurd h0.symm (litVertex_ne_zero _ _)
      · exact absurd h2 (litVertex_ne_clauseVertex _ _ _)
      · exact absurd h1.symm (litVertex_ne_clauseVertex _ _ _)
  · intro hmem
    refine ⟨(litVertex_ne_clauseVertex v b i).symm, Or.inl ?_⟩
    simp only [graphOfCNF, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_zipIdx_iff_getElem?]
    right
    exact ⟨(ψ[i], i), List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩, (v, b), hmem, rfl⟩

private lemma graphOfCNF_not_adj_clause_clause (ψ : CNF ℕ) (i j : ℕ) :
    ¬(graphOfCNF ψ).graph.toSimpleGraph.Adj (clauseVertex i) (clauseVertex j) := by
  rw [Graph.toSimpleGraph_adj]
  rintro ⟨_, hed | hed⟩
  · simp only [graphOfCNF, List.mem_append, List.mem_map, List.mem_flatMap, Prod.mk.injEq] at hed
    rcases hed with (⟨_, _, h0, _⟩ | ⟨w, _, h1, _⟩) | ⟨⟨c, r⟩, _, l, _, _, h2⟩
    · exact clauseVertex_ne_zero _ h0.symm
    · exact litVertex_ne_clauseVertex _ _ _ h1
    · exact litVertex_ne_clauseVertex _ _ _ h2
  · simp only [graphOfCNF, List.mem_append, List.mem_map, List.mem_flatMap, Prod.mk.injEq] at hed
    rcases hed with (⟨_, _, h0, _⟩ | ⟨w, _, h1, _⟩) | ⟨⟨c, r⟩, _, l, _, _, h2⟩
    · exact clauseVertex_ne_zero _ h0.symm
    · exact litVertex_ne_clauseVertex _ _ _ h1
    · exact litVertex_ne_clauseVertex _ _ _ h2

private lemma isC4K4Free_graphOfCNF (ψ : CNF ℕ)
    (hnoComp : ∀ i (hi : i < ψ.length) v, ¬((v, false) ∈ ψ[i] ∧ (v, true) ∈ ψ[i]))
    (huniq : ∀ i₁ (hi₁ : i₁ < ψ.length) i₂ (hi₂ : i₂ < ψ.length), i₁ ≠ i₂ →
      ∀ l₁ l₂, l₁ ∈ ψ[i₁] → l₁ ∈ ψ[i₂] → l₂ ∈ ψ[i₁] → l₂ ∈ ψ[i₂] → l₁ = l₂) :
    IsC4K4Free (graphOfCNF ψ).graph.induced := by
  have hclassify : ∀ x : {v // v ∈ (graphOfCNF ψ).graph.vertices},
      x.val = 0 ∨ (∃ v ∈ ψ.vars, ∃ b : Bool, x.val = litVertex v b) ∨
        (∃ i < ψ.length, x.val = clauseVertex i) := by
    intro x
    rcases (mem_graphOfCNF_vertices_iff ψ x.val).mp x.2 with h0 | ⟨v, hv, h | h⟩ | hC
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨v, hv, false, h⟩)
    · exact Or.inr (Or.inl ⟨v, hv, true, h⟩)
    · exact Or.inr (Or.inr hC)
  rw [isC4K4Free_iff]
  constructor
  · rw [hasInducedCycle_four_iff]
    rintro ⟨a, b, c, d, hab, hbc, hcd, hda, hac, hnac, hbd, hnbd⟩
    have hne0 : ∀ x : {v // v ∈ (graphOfCNF ψ).graph.vertices},
        (∃ y, x ≠ y ∧ ¬(graphOfCNF ψ).graph.induced.Adj x y) → x.val ≠ 0 := by
      rintro x ⟨y, hxy, hnadj⟩ hx0
      apply hnadj
      rw [Graph.induced_adj, hx0, graphOfCNF_adj_zero_iff ψ y.2]
      intro hy0; exact hxy (Subtype.ext (hx0.trans hy0.symm))
    have ha0 : a.val ≠ 0 := hne0 a ⟨c, hac, hnac⟩
    have hb0 : b.val ≠ 0 := hne0 b ⟨d, hbd, hnbd⟩
    have hc0 : c.val ≠ 0 := hne0 c ⟨a, hac.symm, fun h ↦ hnac h.symm⟩
    have hd0 : d.val ≠ 0 := hne0 d ⟨b, hbd.symm, fun h ↦ hnbd h.symm⟩
    have hnot_lit_lit : ∀ x y z w : {v // v ∈ (graphOfCNF ψ).graph.vertices},
        x.val ≠ 0 → y.val ≠ 0 → z.val ≠ 0 → w.val ≠ 0 →
        (graphOfCNF ψ).graph.induced.Adj x y →
        (graphOfCNF ψ).graph.induced.Adj y z →
        (graphOfCNF ψ).graph.induced.Adj z w →
        (graphOfCNF ψ).graph.induced.Adj w x →
        x ≠ z → y ≠ w →
        (∃ v ∈ ψ.vars, ∃ s : Bool, x.val = litVertex v s) →
        (∃ v ∈ ψ.vars, ∃ s : Bool, y.val = litVertex v s) → False := by
      rintro x y z w _ _ hz0 hw0 hxy hyz hzw hwx hxz hyw ⟨vx, hvx, sx, hx⟩ ⟨vy, hvy, sy, hy⟩
      have hxy' : vx = vy ∧ sx ≠ sy := by
        rw [Graph.induced_adj, hx, hy, graphOfCNF_adj_lit_lit_iff ψ hvx] at hxy; exact hxy
      have hzC : ∃ i < ψ.length, z.val = clauseVertex i := by
        rcases hclassify z with h0 | ⟨vz, hvz, sz, hz⟩ | hC
        · exact absurd h0 hz0
        · exfalso
          rw [Graph.induced_adj, hy, hz, graphOfCNF_adj_lit_lit_iff ψ hvy] at hyz
          have hsz : sz = sx := bool_eq_of_ne_ne hxy'.2 hyz.2
          exact hxz (Subtype.ext (by rw [hx, hz, hxy'.1, hyz.1, hsz]))
        · exact hC
      have hwC : ∃ j < ψ.length, w.val = clauseVertex j := by
        rcases hclassify w with h0 | ⟨vw, hvw, sw, hw⟩ | hC
        · exact absurd h0 hw0
        · exfalso
          rw [Graph.induced_adj, hw, hx, graphOfCNF_adj_lit_lit_iff ψ hvw] at hwx
          have hsw : sw = sy := (bool_eq_of_ne_ne hwx.2 hxy'.2).symm
          exact hyw (Subtype.ext (by rw [hy, hw, ← hxy'.1, hwx.1, hsw]))
        · exact hC
      obtain ⟨i, _, hz⟩ := hzC
      obtain ⟨j, _, hw⟩ := hwC
      rw [Graph.induced_adj, hz, hw] at hzw
      exact graphOfCNF_not_adj_clause_clause ψ i j hzw
    rcases hclassify a with h0 | haL | ⟨ia, hia, ha⟩
    · exact absurd h0 ha0
    · rcases hclassify b with h0 | hbL | ⟨ib, hib, hb⟩
      · exact absurd h0 hb0
      · exact hnot_lit_lit a b c d ha0 hb0 hc0 hd0 hab hbc hcd hda hac hbd haL hbL
      · rcases hclassify c with h0 | ⟨vc, hvc, sc, hc⟩ | ⟨ic, _, hc⟩
        · exact absurd h0 hc0
        · rcases hclassify d with h0 | hdL | ⟨id', hid', hd⟩
          · exact absurd h0 hd0
          · exact hnot_lit_lit c d a b hc0 hd0 ha0 hb0 hcd hda hab hbc hac.symm hbd.symm
              ⟨vc, hvc, sc, hc⟩ hdL
          · obtain ⟨va, hva, sa, ha⟩ := haL
            have hne_bd : ib ≠ id' := fun h ↦ hbd (Subtype.ext (by rw [hb, hd, h]))
            have hne_ac : (va, sa) ≠ (vc, sc) := fun h ↦
              hac (Subtype.ext (by rw [ha, hc]; cases h; rfl))
            rw [Graph.induced_adj, SimpleGraph.adj_comm, hb, ha,
              graphOfCNF_adj_clause_lit_iff ψ hib] at hab
            rw [Graph.induced_adj, hb, hc, graphOfCNF_adj_clause_lit_iff ψ hib] at hbc
            rw [Graph.induced_adj, SimpleGraph.adj_comm, hd, hc,
              graphOfCNF_adj_clause_lit_iff ψ hid'] at hcd
            rw [Graph.induced_adj, hd, ha, graphOfCNF_adj_clause_lit_iff ψ hid'] at hda
            exact hne_ac (huniq ib hib id' hid' hne_bd (va, sa) (vc, sc) hab hda hbc hcd)
        · rw [Graph.induced_adj, hb, hc] at hbc
          exact graphOfCNF_not_adj_clause_clause ψ ib ic hbc
    · rcases hclassify b with h0 | ⟨vb, hvb, sb, hb⟩ | ⟨ib, _, hb⟩
      · exact absurd h0 hb0
      · rcases hclassify c with h0 | hcL | ⟨ic, hic, hc⟩
        · exact absurd h0 hc0
        · exact hnot_lit_lit b c d a hb0 hc0 hd0 ha0 hbc hcd hda hab hbd hac.symm
            ⟨vb, hvb, sb, hb⟩ hcL
        · rcases hclassify d with h0 | ⟨vd, hvd, sd, hd⟩ | ⟨id', _, hd⟩
          · exact absurd h0 hd0
          · have hne_ac : ia ≠ ic := fun h ↦ hac (Subtype.ext (by rw [ha, hc, h]))
            have hne_bd : (vb, sb) ≠ (vd, sd) := fun h ↦
              hbd (Subtype.ext (by rw [hb, hd]; cases h; rfl))
            rw [Graph.induced_adj, ha, hb, graphOfCNF_adj_clause_lit_iff ψ hia] at hab
            rw [Graph.induced_adj, SimpleGraph.adj_comm, hc, hb,
              graphOfCNF_adj_clause_lit_iff ψ hic] at hbc
            rw [Graph.induced_adj, hc, hd, graphOfCNF_adj_clause_lit_iff ψ hic] at hcd
            rw [Graph.induced_adj, SimpleGraph.adj_comm, ha, hd,
              graphOfCNF_adj_clause_lit_iff ψ hia] at hda
            exact hne_bd (huniq ia hia ic hic hne_ac (vb, sb) (vd, sd) hab hbc hda hcd)
          · rw [Graph.induced_adj, hc, hd] at hcd
            exact graphOfCNF_not_adj_clause_clause ψ ic id' hcd
      · rw [Graph.induced_adj, ha, hb] at hab
        exact graphOfCNF_not_adj_clause_clause ψ ia ib hab
  · intro S ⟨hclique, hcard⟩
    have hno2C : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        (∃ i < ψ.length, x.val = clauseVertex i) →
        (∃ j < ψ.length, y.val = clauseVertex j) → False := by
      rintro x hx y hy hxy ⟨i, _, hxv⟩ ⟨j, _, hyv⟩
      have hadj := hclique hx hy hxy
      rw [Graph.induced_adj, hxv, hyv] at hadj
      exact graphOfCNF_not_adj_clause_clause ψ i j hadj
    have hno3L : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z →
        (∃ v ∈ ψ.vars, ∃ b : Bool, x.val = litVertex v b) →
        (∃ v ∈ ψ.vars, ∃ b : Bool, y.val = litVertex v b) →
        (∃ v ∈ ψ.vars, ∃ b : Bool, z.val = litVertex v b) → False := by
      rintro x hx y hy z hz hxy hyz hxz ⟨vx, hvx, bx, hxv⟩ ⟨vy, hvy, by', hyv⟩ ⟨vz, _, bz, hzv⟩
      have h1 := hclique hx hy hxy
      have h2 := hclique hy hz hyz
      have h3 := hclique hx hz hxz
      rw [Graph.induced_adj, hxv, hyv, graphOfCNF_adj_lit_lit_iff ψ hvx] at h1
      rw [Graph.induced_adj, hyv, hzv, graphOfCNF_adj_lit_lit_iff ψ hvy] at h2
      rw [Graph.induced_adj, hxv, hzv, graphOfCNF_adj_lit_lit_iff ψ hvx] at h3
      cases bx <;> cases by' <;> cases bz
      · exact h1.2 rfl
      · exact h1.2 rfl
      · exact h3.2 rfl
      · exact h2.2 rfl
      · exact h2.2 rfl
      · exact h3.2 rfl
      · exact h1.2 rfl
      · exact h1.2 rfl
    classical
    let S0 := S.filter fun x ↦ x.val = 0
    let SC := S.filter fun x ↦ ∃ i < ψ.length, x.val = clauseVertex i
    let SL := S.filter fun x ↦ ∃ v ∈ ψ.vars, ∃ b : Bool, x.val = litVertex v b
    have hS0_le : S0.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦
      Subtype.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hSC_le : SC.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      by_contra hne
      exact hno2C x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have hSL_le : SL.card ≤ 2 := by
      by_contra hgt
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (by omega : 2 < SL.card)
      exact hno3L x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
        z (Finset.mem_filter.mp hz).1 hxy hyz hxz
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
    have hcov : S ⊆ S0 ∪ SC ∪ SL := by
      intro x hx
      rcases hclassify x with h0 | hL | hC
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h0⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hL⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hC⟩))
    have hsum : S.card ≤ S0.card + SC.card + SL.card :=
      (Finset.card_le_card hcov).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hSC1 : SC.card = 1 := by omega
    have hSL2 : SL.card = 2 := by omega
    obtain ⟨xc, hxc⟩ := Finset.card_eq_one.mp hSC1
    have hxc_mem : xc ∈ SC := by rw [hxc]; exact Finset.mem_singleton_self xc
    obtain ⟨hxcS, i, hi, hxcv⟩ := Finset.mem_filter.mp hxc_mem
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < SL.card)
    obtain ⟨hx1S, v1, hv1, b1, hx1v⟩ := Finset.mem_filter.mp hx1
    obtain ⟨hx2S, v2, hv2, b2, hx2v⟩ := Finset.mem_filter.mp hx2
    have hadj12 := hclique hx1S hx2S hx12
    rw [Graph.induced_adj, hx1v, hx2v, graphOfCNF_adj_lit_lit_iff ψ hv1] at hadj12
    obtain ⟨rfl, hb12⟩ := hadj12
    have hxc1 : xc ≠ x1 := fun h ↦ litVertex_ne_clauseVertex v1 b1 i (by rw [← hx1v, ← h, hxcv])
    have hxc2 : xc ≠ x2 := fun h ↦ litVertex_ne_clauseVertex v1 b2 i (by rw [← hx2v, ← h, hxcv])
    have hc1 := hclique hxcS hx1S hxc1
    have hc2 := hclique hxcS hx2S hxc2
    rw [Graph.induced_adj, hxcv, hx1v, graphOfCNF_adj_clause_lit_iff ψ hi] at hc1
    rw [Graph.induced_adj, hxcv, hx2v, graphOfCNF_adj_clause_lit_iff ψ hi] at hc2
    cases b1 <;> cases b2
    · exact hb12 rfl
    · exact hnoComp i hi v1 ⟨hc1, hc2⟩
    · exact hnoComp i hi v1 ⟨hc2, hc1⟩
    · exact hb12 rfl

private lemma graphOfCNF_mem_bicliqueContainment_iff (ψ : CNF ℕ)
    (hne : ψ.vars ≠ [])
    (hnoComp : ∀ i (hi : i < ψ.length) v, ¬((v, false) ∈ ψ[i] ∧ (v, true) ∈ ψ[i])) :
    graphOfCNF ψ ∈ BicliqueContainment ↔ ψ.Satisfiable := by
  have h0mem : 0 ∈ (graphOfCNF ψ).graph.vertices :=
    (mem_graphOfCNF_vertices_iff ψ 0).mpr (Or.inl rfl)
  let u0 : {v // v ∈ (graphOfCNF ψ).graph.vertices} := ⟨0, h0mem⟩
  rw [mem_bicliqueContainment_iff]
  constructor
  · rintro ⟨K, hbic, hKsub⟩
    obtain ⟨A, B, hAne, hBne, hdisj, hindA, hindB, hAB, rfl⟩ :=
      isCompleteBipartiteSet_parts (isBiclique_iff.mp hbic).1
    have hmax := (isBiclique_iff_no_extension hAne hBne hdisj hindA hindB hAB).mp hbic
    have hu0_mem : u0 ∈ A ∪ B := by
      by_contra hu0
      obtain ⟨a, ha⟩ := hAne
      obtain ⟨b, hb⟩ := hBne
      have ha_sub : a.val ∈ (graphOfCNF ψ).subset := hKsub a (Or.inl ha)
      have hb_sub : b.val ∈ (graphOfCNF ψ).subset := hKsub b (Or.inr hb)
      have ha0 : a.val ≠ 0 := fun h ↦
        hu0 (Or.inl ((show a = u0 from Subtype.ext h) ▸ ha))
      have hb0 : b.val ≠ 0 := fun h ↦
        hu0 (Or.inr ((show b = u0 from Subtype.ext h) ▸ hb))
      have ha_lit : ∃ v ∈ ψ.vars, ∃ sa : Bool, a.val = litVertex v sa := by
        rcases (mem_graphOfCNF_subset_iff ψ a.val).mp ha_sub with h | ⟨va, hva, hae | hae⟩
        · exact absurd h ha0
        · exact ⟨va, hva, false, hae⟩
        · exact ⟨va, hva, true, hae⟩
      obtain ⟨va, hva, sa, hae⟩ := ha_lit
      have hba : b.val = litVertex va (!sa) := by
        rcases (mem_graphOfCNF_subset_iff ψ b.val).mp hb_sub with h | ⟨vb, _, hbe | hbe⟩
        · exact absurd h hb0
        · have hab := hAB a ha b hb
          rw [Graph.induced_adj, hae, hbe, graphOfCNF_adj_lit_lit_iff ψ hva] at hab
          rw [hbe, hab.1, bool_not_eq_of_ne hab.2]
        · have hab := hAB a ha b hb
          rw [Graph.induced_adj, hae, hbe, graphOfCNF_adj_lit_lit_iff ψ hva] at hab
          rw [hbe, hab.1, bool_not_eq_of_ne hab.2]
      have hA_eq : A = {a} := by
        ext x
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ ha⟩
        have hxb := hAB x hx b hb
        rcases (mem_graphOfCNF_subset_iff ψ x.val).mp (hKsub x (Or.inl hx)) with
          h | ⟨vx, hvx, hxe | hxe⟩
        · exfalso; exact hu0 (Or.inl ((show x = u0 from Subtype.ext h) ▸ hx))
        · rw [Graph.induced_adj, hxe, hba, graphOfCNF_adj_lit_lit_iff ψ hvx] at hxb
          exact Subtype.ext (by rw [hxe, hae, hxb.1, ← bool_eq_of_ne_not hxb.2])
        · rw [Graph.induced_adj, hxe, hba, graphOfCNF_adj_lit_lit_iff ψ hvx] at hxb
          exact Subtype.ext (by rw [hxe, hae, hxb.1, ← bool_eq_of_ne_not hxb.2])
      have hB_eq : B = {b} := by
        ext y
        refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hb⟩
        have hay := hAB a ha y hy
        rcases (mem_graphOfCNF_subset_iff ψ y.val).mp (hKsub y (Or.inr hy)) with
          h | ⟨vy, _, hye | hye⟩
        · exfalso; exact hu0 (Or.inr ((show y = u0 from Subtype.ext h) ▸ hy))
        · rw [Graph.induced_adj, hae, hye, graphOfCNF_adj_lit_lit_iff ψ hva] at hay
          exact Subtype.ext (by rw [hye, hba, hay.1, bool_not_eq_of_ne hay.2])
        · rw [Graph.induced_adj, hae, hye, graphOfCNF_adj_lit_lit_iff ψ hva] at hay
          exact Subtype.ext (by rw [hye, hba, hay.1, bool_not_eq_of_ne hay.2])
      obtain ⟨c, hc, sb, hmem_sb⟩ := CNF.mem_vars.mp hva
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hcmem : clauseVertex i ∈ (graphOfCNF ψ).graph.vertices :=
        (mem_graphOfCNF_vertices_iff ψ _).mpr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
      let w : {v // v ∈ (graphOfCNF ψ).graph.vertices} := ⟨clauseVertex i, hcmem⟩
      have hw_nmem : w ∉ A ∪ B := by
        intro hw
        rcases (mem_graphOfCNF_subset_iff ψ w.val).mp (hKsub w hw) with h | ⟨_, _, h | h⟩
        · exact clauseVertex_ne_zero i h
        · exact litVertex_ne_clauseVertex _ _ i h.symm
        · exact litVertex_ne_clauseVertex _ _ i h.symm
      obtain ⟨hnoA, hnoB⟩ := hmax w hw_nmem
      by_cases hpol : sb = sa
      · subst hpol
        apply hnoB
        rw [hA_eq, hB_eq]
        refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
        · subst hy
          rw [Graph.induced_adj, hba, graphOfCNF_adj_clause_lit_iff ψ hi]
          intro hopp
          cases sb
          · exact hnoComp i hi va ⟨hmem_sb, hopp⟩
          · exact hnoComp i hi va ⟨hopp, hmem_sb⟩
        · subst hx
          rw [Graph.induced_adj, hae, graphOfCNF_adj_clause_lit_iff ψ hi]
          exact hmem_sb
      · have hpol' : sb = !sa := (bool_not_eq_of_ne (Ne.symm hpol)).symm
        subst hpol'
        apply hnoA
        rw [hA_eq, hB_eq]
        refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
        · subst hx
          rw [Graph.induced_adj, hae, graphOfCNF_adj_clause_lit_iff ψ hi]
          intro hopp
          cases sa
          · exact hnoComp i hi va ⟨hopp, hmem_sb⟩
          · exact hnoComp i hi va ⟨hmem_sb, hopp⟩
        · subst hy
          rw [Graph.induced_adj, hba, graphOfCNF_adj_clause_lit_iff ψ hi]
          exact hmem_sb
    have hexY : ∃ Y : Set {v // v ∈ (graphOfCNF ψ).graph.vertices},
        (∀ y ∈ Y, y.val ≠ 0 ∧ y.val ∈ (graphOfCNF ψ).subset) ∧
        (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬(graphOfCNF ψ).graph.induced.Adj y₁ y₂) ∧
        (∀ w : {v // v ∈ (graphOfCNF ψ).graph.vertices}, w ≠ u0 → w ∉ Y →
          ∃ y ∈ Y, (graphOfCNF ψ).graph.induced.Adj w y) := by
      rcases hu0_mem with huA | huB
      · have hA_eq : A = {u0} := by
          ext x
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ huA⟩
          by_contra hne
          exact hindA u0 huA x hx ((graphOfCNF_adj_zero_iff ψ x.2).mpr
            fun h ↦ hne (Subtype.ext h))
        refine ⟨B, fun y hy ↦ ⟨fun h ↦
            Set.disjoint_left.mp hdisj huA ((show y = u0 from Subtype.ext h) ▸ hy),
            hKsub y (Or.inr hy)⟩, hindB, fun w hw0 hwB ↦ ?_⟩
        have hw_nmem : w ∉ A ∪ B := by
          rintro (hA | hB)
          · rw [hA_eq] at hA; exact hw0 hA
          · exact hwB hB
        have hnoB := (hmax w hw_nmem).2
        by_contra hall
        push Not at hall
        apply hnoB
        refine ⟨hall, fun a ha ↦ ?_⟩
        rw [hA_eq] at ha; subst ha
        rw [Graph.induced_adj, SimpleGraph.adj_comm, graphOfCNF_adj_zero_iff ψ w.2]
        exact fun h ↦ hw0 (Subtype.ext h)
      · have hB_eq : B = {u0} := by
          ext x
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ huB⟩
          by_contra hne
          exact hindB u0 huB x hx ((graphOfCNF_adj_zero_iff ψ x.2).mpr
            fun h ↦ hne (Subtype.ext h))
        refine ⟨A, fun y hy ↦ ⟨fun h ↦
            Set.disjoint_right.mp hdisj huB ((show y = u0 from Subtype.ext h) ▸ hy),
            hKsub y (Or.inl hy)⟩, hindA, fun w hw0 hwA ↦ ?_⟩
        have hw_nmem : w ∉ A ∪ B := by
          rintro (hA | hB)
          · exact hwA hA
          · rw [hB_eq] at hB; exact hw0 hB
        have hnoA := (hmax w hw_nmem).1
        by_contra hall
        push Not at hall
        apply hnoA
        refine ⟨hall, fun b hb ↦ ?_⟩
        rw [hB_eq] at hb; subst hb
        rw [Graph.induced_adj, SimpleGraph.adj_comm, graphOfCNF_adj_zero_iff ψ w.2]
        exact fun h ↦ hw0 (Subtype.ext h)
    obtain ⟨Y, hYsub, hYind, hYdom⟩ := hexY
    classical
    let σ : ℕ → Bool := fun v ↦ decide (∃ h : litVertex v true ∈ (graphOfCNF ψ).graph.vertices,
      (⟨litVertex v true, h⟩ : {w // w ∈ (graphOfCNF ψ).graph.vertices}) ∈ Y)
    refine ⟨σ, (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hcmem : clauseVertex i ∈ (graphOfCNF ψ).graph.vertices :=
      (mem_graphOfCNF_vertices_iff ψ _).mpr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
    let w : {v // v ∈ (graphOfCNF ψ).graph.vertices} := ⟨clauseVertex i, hcmem⟩
    have hw_ne0 : w ≠ u0 := fun h ↦ clauseVertex_ne_zero i (congrArg Subtype.val h)
    have hw_notY : w ∉ Y := fun hw ↦ by
      rcases (mem_graphOfCNF_subset_iff ψ w.val).mp (hYsub w hw).2 with h | ⟨_, _, h | h⟩
      · exact clauseVertex_ne_zero i h
      · exact litVertex_ne_clauseVertex _ _ i h.symm
      · exact litVertex_ne_clauseVertex _ _ i h.symm
    obtain ⟨y, hyY, hwy⟩ := hYdom w hw_ne0 hw_notY
    rcases (mem_graphOfCNF_subset_iff ψ y.val).mp (hYsub y hyY).2 with h | ⟨v, hv, hyf | hyt⟩
    · exact absurd h (hYsub y hyY).1
    · rw [Graph.induced_adj, hyf, graphOfCNF_adj_clause_lit_iff ψ hi] at hwy
      refine (Clause.eval_eq_true_iff _ _).mpr ⟨(v, false), hwy, ?_⟩
      dsimp only [σ]
      rw [decide_eq_false_iff_not]
      rintro ⟨hvt, hyT⟩
      have hadj : (graphOfCNF ψ).graph.induced.Adj y ⟨litVertex v true, hvt⟩ := by
        rw [Graph.induced_adj, hyf, graphOfCNF_adj_lit_lit_iff ψ hv]
        exact ⟨rfl, Bool.false_ne_true⟩
      exact hYind y hyY _ hyT hadj
    · rw [Graph.induced_adj, hyt, graphOfCNF_adj_clause_lit_iff ψ hi] at hwy
      refine (Clause.eval_eq_true_iff _ _).mpr ⟨(v, true), hwy, ?_⟩
      dsimp only [σ]
      rw [decide_eq_true_eq]
      have hy_eq : (⟨litVertex v true, hyt ▸ y.2⟩ :
          {w // w ∈ (graphOfCNF ψ).graph.vertices}) = y := Subtype.ext hyt.symm
      exact ⟨hyt ▸ y.2, by rwa [hy_eq]⟩
  · rintro ⟨σ, hσ⟩
    let A : Set {v // v ∈ (graphOfCNF ψ).graph.vertices} := {u0}
    let B : Set {v // v ∈ (graphOfCNF ψ).graph.vertices} :=
      {y | ∃ v ∈ ψ.vars, y.val = litVertex v (σ v)}
    have hAne : A.Nonempty := ⟨u0, rfl⟩
    have hBne : B.Nonempty := by
      obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil ψ.vars hne
      have hmem : litVertex v0 (σ v0) ∈ (graphOfCNF ψ).graph.vertices :=
        (mem_graphOfCNF_vertices_iff ψ _).mpr (Or.inr (Or.inl ⟨v0, hv0, by cases σ v0 <;> simp⟩))
      exact ⟨⟨litVertex v0 (σ v0), hmem⟩, v0, hv0, rfl⟩
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_singleton_left]
      rintro ⟨v, _, hv⟩
      exact litVertex_ne_zero v (σ v) hv.symm
    have hindA : ∀ x ∈ A, ∀ y ∈ A, ¬(graphOfCNF ψ).graph.induced.Adj x y := by
      rintro _ rfl _ rfl; exact (graphOfCNF ψ).graph.induced.loopless.irrefl _
    have hindB : ∀ x ∈ B, ∀ y ∈ B, ¬(graphOfCNF ψ).graph.induced.Adj x y := by
      rintro x ⟨vx, hvx, hx⟩ y ⟨vy, _, hy⟩ hadj
      rw [Graph.induced_adj, hx, hy, graphOfCNF_adj_lit_lit_iff ψ hvx] at hadj
      exact hadj.2 (congrArg σ hadj.1)
    have hAB : ∀ x ∈ A, ∀ y ∈ B, (graphOfCNF ψ).graph.induced.Adj x y := by
      rintro _ rfl y ⟨vy, _, hy⟩
      rw [Graph.induced_adj, graphOfCNF_adj_zero_iff ψ y.2, hy]
      exact litVertex_ne_zero vy (σ vy)
    refine ⟨A ∪ B, ?_, ?_⟩
    · rw [isBiclique_iff_no_extension hAne hBne hdisj hindA hindB hAB]
      intro w hw
      have hw0 : w.val ≠ 0 := fun h ↦ hw (Or.inl (Subtype.ext h))
      constructor
      · rintro ⟨hwnA, _⟩
        exact hwnA u0 rfl ((graphOfCNF_adj_zero_iff ψ w.2).mpr hw0).symm
      · rintro ⟨hwnB, _⟩
        rcases (mem_graphOfCNF_vertices_iff ψ w.val).mp w.2 with
          h0 | ⟨v, hv, hwf | hwt⟩ | ⟨i, hi, hwC⟩
        · exact hw0 h0
        · have hσv : σ v = true := by
            by_contra hfalse
            have hsf : σ v = false := Bool.eq_false_iff.mpr hfalse
            exact hw (Or.inr ⟨v, hv, by rw [hwf, hsf]⟩)
          have hmem : litVertex v (σ v) ∈ (graphOfCNF ψ).graph.vertices :=
            (mem_graphOfCNF_vertices_iff ψ _).mpr (Or.inr (Or.inl ⟨v, hv, Or.inr (by rw [hσv])⟩))
          apply hwnB ⟨litVertex v (σ v), hmem⟩ ⟨v, hv, rfl⟩
          rw [Graph.induced_adj, hwf, graphOfCNF_adj_lit_lit_iff ψ hv]
          exact ⟨rfl, by rw [hσv]; exact Bool.false_ne_true⟩
        · have hσv : σ v = false := by
            by_contra htrue
            have hst : σ v = true := Bool.eq_true_of_not_eq_false htrue
            exact hw (Or.inr ⟨v, hv, by rw [hwt, hst]⟩)
          have hmem : litVertex v (σ v) ∈ (graphOfCNF ψ).graph.vertices :=
            (mem_graphOfCNF_vertices_iff ψ _).mpr (Or.inr (Or.inl ⟨v, hv, Or.inl (by rw [hσv])⟩))
          apply hwnB ⟨litVertex v (σ v), hmem⟩ ⟨v, hv, rfl⟩
          rw [Graph.induced_adj, hwt, graphOfCNF_adj_lit_lit_iff ψ hv]
          exact ⟨rfl, by rw [hσv]; exact Bool.false_ne_true.symm⟩
        · have hsat := (CNF.eval_eq_true_iff _ _).mp hσ ψ[i] (List.getElem_mem hi)
          obtain ⟨⟨v, b⟩, hvb, hσeq⟩ := (Clause.eval_eq_true_iff _ _).mp hsat
          have hv : v ∈ ψ.vars := CNF.mem_vars.mpr ⟨ψ[i], List.getElem_mem hi, b, hvb⟩
          have hmem : litVertex v (σ v) ∈ (graphOfCNF ψ).graph.vertices :=
            (mem_graphOfCNF_vertices_iff ψ _).mpr
              (Or.inr (Or.inl ⟨v, hv, by cases σ v <;> simp⟩))
          apply hwnB ⟨litVertex v (σ v), hmem⟩ ⟨v, hv, rfl⟩
          rw [Graph.induced_adj, hwC, graphOfCNF_adj_clause_lit_iff ψ hi, hσeq]
          exact hvb
    · rintro x (rfl | ⟨v, hv, hx⟩)
      · exact (mem_graphOfCNF_subset_iff ψ 0).mpr (Or.inl rfl)
      · exact (mem_graphOfCNF_subset_iff ψ x.val).mpr
          (Or.inr ⟨v, hv, by cases h : σ v <;> simp [hx, h]⟩)

private lemma isC4K4Free_of_card_le_three {G : Graph} (hcard : G.vertices.toFinset.card ≤ 3) :
    IsC4K4Free G.induced := by
  rw [isC4K4Free_iff]
  constructor
  · rw [hasInducedCycle_four_iff]
    rintro ⟨a, b, c, d, hab, hbc, hcd, hda, hac, -, hbd, -⟩
    have h4 : ({a, b, c, d} : Finset {v // v ∈ G.vertices}).card = 4 := by
      have h1 : a ∉ ({b, c, d} : Finset _) := by
        simp [hab.ne, hac, hda.ne.symm]
      have h2 : b ∉ ({c, d} : Finset _) := by
        simp [hbc.ne, hbd]
      have h3 : c ≠ d := hcd.ne
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_pair h3]
    have hle : ({a, b, c, d} : Finset _).card ≤ Fintype.card {v // v ∈ G.vertices} :=
      Finset.card_le_univ _
    rw [Graph.card_vertexSubtype] at hle
    omega
  · intro S ⟨_, hS⟩
    have hle : S.card ≤ Fintype.card {v // v ∈ G.vertices} := Finset.card_le_univ _
    rw [Graph.card_vertexSubtype] at hle
    omega

private lemma noComp_of_isExactThreeDistinct {ψ : CNF ℕ} (hψ : ψ.IsExactThreeDistinct) :
    ∀ i (hi : i < ψ.length) v, ¬((v, false) ∈ ψ[i] ∧ (v, true) ∈ ψ[i]) := by
  intro i hi v ⟨hf, ht⟩
  obtain ⟨l₁, l₂, l₃, heq, h12, h13, h23⟩ :=
    Clause.isExactThreeDistinct_iff.mp (hψ _ (List.getElem_mem hi))
  rw [heq] at hf ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ht
  rcases hf with hf | hf | hf <;> rcases ht with ht | ht | ht
  · exact Bool.false_ne_true (Prod.mk.inj (hf.trans ht.symm)).2
  · exact h12 (by rw [← hf, ← ht])
  · exact h13 (by rw [← hf, ← ht])
  · exact h12 (by rw [← hf, ← ht])
  · exact Bool.false_ne_true (Prod.mk.inj (hf.trans ht.symm)).2
  · exact h23 (by rw [← hf, ← ht])
  · exact h13 (by rw [← hf, ← ht])
  · exact h23 (by rw [← hf, ← ht])
  · exact Bool.false_ne_true (Prod.mk.inj (hf.trans ht.symm)).2

/-- The image of `euThreeSATToBC` is always `{C_4, K_4}`-free. -/
theorem isC4K4Free_euThreeSATToBC (φ : CNF ℕ) :
    IsC4K4Free (euThreeSATToBC φ).graph.induced := by
  cases hsyn : EUThreeSAT.syntaxCheck φ
  · have h : euThreeSATToBC φ = bcNoInstance := by simp [euThreeSATToBC, hsyn]
    rw [h]
    exact isC4K4Free_of_card_le_three (G := bcNoInstance.graph) (by decide)
  · cases hemp : φ.isEmpty
    · have h : euThreeSATToBC φ = graphOfCNF (expandCNF φ) := by simp [euThreeSATToBC, hsyn, hemp]
      rw [h]
      have hφ : φ.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff φ).mp hsyn
      exact isC4K4Free_graphOfCNF (expandCNF φ)
        (noComp_of_isExactThreeDistinct (expandCNF_isExactThreeDistinct hφ))
        (fun i₁ hi₁ i₂ hi₂ hne l₁ l₂ ↦ expandCNF_at_most_one_common hφ hi₁ hi₂ hne)
    · have h : euThreeSATToBC φ = bcYesInstance := by simp [euThreeSATToBC, hsyn, hemp]
      rw [h]
      exact isC4K4Free_of_card_le_three (G := bcYesInstance.graph) (by decide)

/-- Correctness of the reduction `euThreeSATToBC`: `φ ∈ EUThreeSAT` iff
`euThreeSATToBC φ ∈ BicliqueContainment`. -/
theorem euThreeSATToBC_mem_iff (φ : CNF ℕ) :
    euThreeSATToBC φ ∈ BicliqueContainment ↔ φ ∈ EUThreeSAT := by
  unfold euThreeSATToBC
  cases hsyn : EUThreeSAT.syntaxCheck φ
  · simp only [Bool.not_false, ↓reduceIte, mem_bicliqueContainment_iff]
    refine iff_of_false ?_ ?_
    · rintro ⟨K, hbic, hsub⟩
      obtain ⟨A, B, ⟨a, ha⟩, -, -, -, -, -, rfl⟩ :=
        isCompleteBipartiteSet_parts (isBiclique_iff.mp hbic).1
      exact List.not_mem_nil (hsub a (Or.inl ha))
    · intro h
      have := (EUThreeSAT.syntaxCheck_iff φ).mpr h.1
      rw [hsyn] at this; exact Bool.false_ne_true this
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hemp : φ.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hφ : φ.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff φ).mp hsyn
      have hφne : φ ≠ [] := fun h ↦ by simp [h] at hemp
      have hvars_ne : (expandCNF φ).vars ≠ [] := by
        intro hnil
        have hlen : 0 < (expandCNF φ).length := by
          rw [expandCNF_length]
          have := List.length_pos_of_ne_nil hφne
          omega
        have hc0 := List.getElem_mem hlen
        have h3 := expandCNF_isExactThreeDistinct hφ _ hc0
        obtain ⟨l₁, l₂, l₃, heq, -, -, -⟩ := Clause.isExactThreeDistinct_iff.mp h3
        have hmem : l₁.1 ∈ (expandCNF φ).vars :=
          CNF.mem_vars.mpr ⟨_, hc0, l₁.2, by simp [heq]⟩
        rw [hnil] at hmem
        exact List.not_mem_nil hmem
      rw [graphOfCNF_mem_bicliqueContainment_iff (expandCNF φ) hvars_ne
          (noComp_of_isExactThreeDistinct (expandCNF_isExactThreeDistinct hφ)),
        expandCNF_satisfiable_iff hφ]
      exact ⟨fun h ↦ ⟨hφ, h⟩, fun h ↦ h.2⟩
    · simp only [↓reduceIte, mem_bicliqueContainment_iff]
      have hnil : φ = [] := List.isEmpty_iff.mp hemp
      subst hnil
      refine iff_of_true ?_ ⟨fun c hc ↦ absurd hc (List.not_mem_nil), ⟨fun _ ↦ false, rfl⟩⟩
      have h0 : 0 ∈ bcYesInstance.graph.vertices := by simp [bcYesInstance]
      have h1 : 1 ∈ bcYesInstance.graph.vertices := by simp [bcYesInstance]
      have hadj : bcYesInstance.graph.induced.Adj ⟨0, h0⟩ ⟨1, h1⟩ := by
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
        exact ⟨Nat.zero_ne_one, Or.inl (by simp [bcYesInstance])⟩
      refine ⟨{⟨0, h0⟩} ∪ {⟨1, h1⟩}, ?_, fun v _ ↦ by
        rcases v with ⟨v, hv⟩
        simpa [bcYesInstance] using hv⟩
      rw [isBiclique_iff_no_extension ⟨⟨0, h0⟩, rfl⟩ ⟨⟨1, h1⟩, rfl⟩
        (by rw [Set.disjoint_singleton]; exact hadj.ne)
        (by rintro _ rfl _ rfl; exact bcYesInstance.graph.induced.loopless.irrefl _)
        (by rintro _ rfl _ rfl; exact bcYesInstance.graph.induced.loopless.irrefl _)
        (by rintro _ rfl _ rfl; exact hadj)]
      intro w hw
      exfalso
      rcases w with ⟨w, hwv⟩
      simp only [bcYesInstance, List.mem_cons, List.not_mem_nil, or_false] at hwv
      rcases hwv with rfl | rfl
      · exact hw (Or.inl rfl)
      · exact hw (Or.inr rfl)

private theorem computableInPolyTime_litVertex :
    ComputableInPolyTime (fun p : ℕ × Bool ↦ litVertex p.1 p.2)
      (encPair encNat encBool) encNat := by
  unfold litVertex
  have hb : ComputableInPolyTime (fun p : ℕ × Bool ↦ p.2.toNat)
      (encPair encNat encBool) encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_boolToNat.comp (snd encNat encBool)
  exact binary_add'
    (binary_mul' (const 2) (binary_add' (binary_mul' (const 2) (fst encNat encBool)) hb))
    (const 1)

private theorem computableInPolyTime_clauseVertex :
    ComputableInPolyTime clauseVertex encUnary encNat := by
  unfold clauseVertex
  simpa only [Function.comp_def] using unary_to_binary.comp (by fun_prop)

private theorem computableInPolyTime_expandClause :
    ComputableInPolyTime expandClause
      (encPair (encList (encPair encNat encBool)) encUnary) encCNF := by
  have hget : ∀ k : ℕ,
      ComputableInPolyTime
        (fun cj : Clause ℕ × ℕ ↦ cj.1.getD k (0, false))
        (encPair (encList (encPair encNat encBool)) encUnary) (encPair encNat encBool) := fun k ↦
    listGetDWithInput (fst _ _) (const k) (0, false)
  have hlit : ∀ k : ℕ,
      ComputableInPolyTime
        (fun cj : Clause ℕ × ℕ ↦ (2 * (cj.1.getD k (0, false)).1, (cj.1.getD k (0, false)).2))
        (encPair (encList (encPair encNat encBool)) encUnary) (encPair encNat encBool) := fun k ↦
    (binary_mul' (const 2) (hget k).fst').prod (hget k).snd'
  have hy0 : ComputableInPolyTime
      (fun cj : Clause ℕ × ℕ ↦ 2 * (3 * cj.2) + 1)
      (encPair (encList (encPair encNat encBool)) encUnary) encNat := by
    have hu : ComputableInPolyTime (fun cj : Clause ℕ × ℕ ↦ 2 * (3 * cj.2) + 1)
        (encPair (encList (encPair encNat encBool)) encUnary) encUnary :=
      unary_add' (unary_mul' (const 2) (unary_mul' (const 3) (snd _ _))) (const 1)
    simpa only [Function.comp_def] using unary_to_binary.comp hu
  have hy1 : ComputableInPolyTime
      (fun cj : Clause ℕ × ℕ ↦ 2 * (3 * cj.2 + 1) + 1)
      (encPair (encList (encPair encNat encBool)) encUnary) encNat := by
    have hu : ComputableInPolyTime (fun cj : Clause ℕ × ℕ ↦ 2 * (3 * cj.2 + 1) + 1)
        (encPair (encList (encPair encNat encBool)) encUnary) encUnary :=
      unary_add' (unary_mul' (const 2) (unary_add' (unary_mul' (const 3) (snd _ _)) (const 1)))
        (const 1)
    simpa only [Function.comp_def] using unary_to_binary.comp hu
  have hy2 : ComputableInPolyTime
      (fun cj : Clause ℕ × ℕ ↦ 2 * (3 * cj.2 + 2) + 1)
      (encPair (encList (encPair encNat encBool)) encUnary) encNat := by
    have hu : ComputableInPolyTime (fun cj : Clause ℕ × ℕ ↦ 2 * (3 * cj.2 + 2) + 1)
        (encPair (encList (encPair encNat encBool)) encUnary) encUnary :=
      unary_add' (unary_mul' (const 2) (unary_add' (unary_mul' (const 3) (snd _ _)) (const 2)))
        (const 1)
    simpa only [Function.comp_def] using unary_to_binary.comp hu
  have hc0 : ComputableInPolyTime
      (fun cj : Clause ℕ × ℕ ↦
        [(2 * (cj.1.getD 0 (0, false)).1, (cj.1.getD 0 (0, false)).2),
         (2 * (3 * cj.2) + 1, true), (2 * (3 * cj.2 + 1) + 1, true)])
      (encPair (encList (encPair encNat encBool)) encUnary) (encList (encPair encNat encBool)) :=
    cons' (hlit 0) (cons' (hy0.prod (const true)) (cons' (hy1.prod (const true)) (const [])))
  have hc1 : ComputableInPolyTime
      (fun cj : Clause ℕ × ℕ ↦
        [(2 * (cj.1.getD 1 (0, false)).1, (cj.1.getD 1 (0, false)).2),
         (2 * (3 * cj.2) + 1, true), (2 * (3 * cj.2 + 1) + 1, false)])
      (encPair (encList (encPair encNat encBool)) encUnary) (encList (encPair encNat encBool)) :=
    cons' (hlit 1) (cons' (hy0.prod (const true)) (cons' (hy1.prod (const false)) (const [])))
  have hc2 : ComputableInPolyTime
      (fun cj : Clause ℕ × ℕ ↦
        [(2 * (cj.1.getD 1 (0, false)).1, (cj.1.getD 1 (0, false)).2),
         (2 * (3 * cj.2) + 1, false), (2 * (3 * cj.2 + 2) + 1, true)])
      (encPair (encList (encPair encNat encBool)) encUnary) (encList (encPair encNat encBool)) :=
    cons' (hlit 1) (cons' (hy0.prod (const false)) (cons' (hy2.prod (const true)) (const [])))
  have hc3 : ComputableInPolyTime
      (fun cj : Clause ℕ × ℕ ↦
        [(2 * (cj.1.getD 2 (0, false)).1, (cj.1.getD 2 (0, false)).2),
         (2 * (3 * cj.2) + 1, false), (2 * (3 * cj.2 + 2) + 1, false)])
      (encPair (encList (encPair encNat encBool)) encUnary) (encList (encPair encNat encBool)) :=
    cons' (hlit 2) (cons' (hy0.prod (const false)) (cons' (hy2.prod (const false)) (const [])))
  unfold expandClause encCNF
  exact cons' hc0 (cons' hc1 (cons' hc2 (cons' hc3 (const []))))

private theorem computableInPolyTime_expandCNF :
    ComputableInPolyTime expandCNF encCNF encCNF := by
  unfold expandCNF
  have hzip : ComputableInPolyTime (List.zipIdx (α := Clause ℕ)) encCNF
      (encList (encPair (encList (encPair encNat encBool)) encUnary)) := by
    unfold encCNF; fun_prop
  have hstep : ComputableInPolyTime
      (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ expandClause p.2)
      (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary)) encCNF := by
    simpa only [Function.comp_def] using
      computableInPolyTime_expandClause.comp (snd encCNF _)
  unfold encCNF at hzip hstep ⊢
  exact flatMapWithInput hzip hstep

private theorem computableInPolyTime_graphOfCNF :
    ComputableInPolyTime graphOfCNF encCNF encBicliqueContainmentInstance := by
  have hvars : ComputableInPolyTime (CNF.vars (V := ℕ)) encCNF (encList encNat) := by
    unfold CNF.vars encCNF; fun_prop
  have hlitF : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ litVertex p.2 false)
      (encPair encCNF encNat) encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_litVertex.comp ((snd encCNF encNat).prod (const false))
  have hlitT : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ litVertex p.2 true)
      (encPair encCNF encNat) encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_litVertex.comp ((snd encCNF encNat).prod (const true))
  have hlitVerts : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦ ψ.vars.flatMap fun v ↦ [litVertex v false, litVertex v true])
      encCNF (encList encNat) :=
    flatMapWithInput hvars (cons' hlitF (cons' hlitT (const [])))
  have hzip : ComputableInPolyTime (List.zipIdx (α := Clause ℕ)) encCNF
      (encList (encPair (encList (encPair encNat encBool)) encUnary)) := by
    unfold encCNF; fun_prop
  have hcv1 : ComputableInPolyTime
      (fun p : CNF ℕ × (Clause ℕ × ℕ) ↦ clauseVertex p.2.2)
      (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary)) encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_clauseVertex.comp (snd _ _).snd'
  have hclauseVerts : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦ ψ.zipIdx.map fun cj ↦ clauseVertex cj.2)
      encCNF (encList encNat) :=
    mapWithInput hzip hcv1
  have hvPrime : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦ 0 :: (ψ.vars.flatMap fun v ↦ [litVertex v false, litVertex v true]))
      encCNF (encList encNat) :=
    cons' (const 0) hlitVerts
  have hallVerts : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦
        (0 :: (ψ.vars.flatMap fun v ↦ [litVertex v false, litVertex v true])) ++
        (ψ.zipIdx.map fun cj ↦ clauseVertex cj.2))
      encCNF (encList encNat) :=
    listAppend' hvPrime hclauseVerts
  have huEdges : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦
        ((ψ.vars.flatMap fun v ↦ [litVertex v false, litVertex v true]) ++
         (ψ.zipIdx.map fun cj ↦ clauseVertex cj.2)).map fun w ↦ (0, w))
      encCNF (encList (encPair encNat encNat)) :=
    mapWithInput (listAppend' hlitVerts hclauseVerts) ((const 0).prod (snd _ _))
  have hlitEdges : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦ ψ.vars.map fun v ↦ (litVertex v false, litVertex v true))
      encCNF (encList (encPair encNat encNat)) :=
    mapWithInput hvars (hlitF.prod hlitT)
  have hcv2 : ComputableInPolyTime
      (fun p : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ ↦ clauseVertex p.1.2.2)
      (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        (encPair encNat encBool)) encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_clauseVertex.comp (fst _ _).snd'.snd'
  have hlv2 : ComputableInPolyTime
      (fun p : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ ↦ litVertex p.2.1 p.2.2)
      (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        (encPair encNat encBool)) encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_litVertex.comp (snd _ _)
  have hclauseEdges : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦
        ψ.zipIdx.flatMap fun cj ↦ cj.1.map fun l ↦ (clauseVertex cj.2, litVertex l.1 l.2))
      encCNF (encList (encPair encNat encNat)) :=
    flatMapWithInput hzip (mapWithInput (snd _ _).fst' (hcv2.prod hlv2))
  unfold graphOfCNF
  exact computableInPolyTime_bc_mk
    (encGraph_mk_polyTime hallVerts (listAppend' (listAppend' huEdges hlitEdges) hclauseEdges))
    hvPrime

/-- The reduction `euThreeSATToBC` is computable in polynomial time. -/
theorem computableInPolyTime_euThreeSATToBC :
    ComputableInPolyTime euThreeSATToBC encCNF encBicliqueContainmentInstance := by
  unfold euThreeSATToBC
  have h1 : ComputableInPolyTime (fun φ : CNF ℕ ↦ !EUThreeSAT.syntaxCheck φ) encCNF encBool := by
    simpa only [Function.comp_def] using bool_not.comp EUThreeSAT.computableInPolyTime_syntaxCheck
  have h2 : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.isEmpty) encCNF encBool := by
    unfold encCNF; fun_prop
  have h3 : ComputableInPolyTime (fun φ : CNF ℕ ↦ graphOfCNF (expandCNF φ))
      encCNF encBicliqueContainmentInstance := by
    simpa only [Function.comp_def] using
      computableInPolyTime_graphOfCNF.comp computableInPolyTime_expandCNF
  exact h1.ite' (const bcNoInstance) (h2.ite' (const bcYesInstance) h3)

end Reduction

section MainComplexityTheorems

/-- **Theorem 1 (`thm:bicliquecoloracaoinvalidanpcompleto`, `main.tex:226-230`)**:
**Biclique Containment** restricted to `{C_4, K_4}`-free graphs is `NP`-complete. -/
theorem c4k4FreeBicliqueContainment_npComplete :
    NPComplete encC4K4FreeBicliqueContainmentInstance C4K4FreeBicliqueContainment := by
  refine ⟨c4k4FreeBicliqueContainment_mem_NP, EUThreeSAT_npHard.trans ?_⟩
  refine ⟨fun φ ↦ ⟨euThreeSATToBC φ, isC4K4Free_euThreeSATToBC φ⟩, ?_, fun φ ↦ ?_⟩
  · have hid : ComputableInPolyTime
        (fun x : BicliqueContainmentInstance ↦ x)
        encBicliqueContainmentInstance encBicliqueContainmentInstance := id'
    have hwrap : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ (⟨euThreeSATToBC φ, isC4K4Free_euThreeSATToBC φ⟩ :
          C4K4FreeBicliqueContainmentInstance))
        encCNF encC4K4FreeBicliqueContainmentInstance := by
      have h1 : ∀ φ : CNF ℕ,
          encC4K4FreeBicliqueContainmentInstance ⟨euThreeSATToBC φ, isC4K4Free_euThreeSATToBC φ⟩ =
            encBicliqueContainmentInstance (euThreeSATToBC φ) :=
        fun φ ↦ encC4K4FreeBicliqueContainmentInstance_apply _
      obtain ⟨t, s, ht, hs, k, St, hfin, tm, htm⟩ := computableInPolyTime_euThreeSATToBC
      exact ⟨t, s, ht, hs, k, St, hfin, tm, fun φ ↦ by rw [h1 φ]; exact htm φ⟩
    exact hwrap
  · rw [mem_c4k4FreeBicliqueContainment_iff]
    exact (euThreeSATToBC_mem_iff φ).symm

/-- **Theorem 1 (general graphs, `thm:bicliquecoloracaoinvalidanpcompleto`, `main.tex:226-230`)**:
**Biclique Containment** on general graphs is `NP`-complete. -/
theorem bicliqueContainment_npComplete :
    NPComplete encBicliqueContainmentInstance BicliqueContainment := by
  refine ⟨bicliqueContainment_mem_NP, c4k4FreeBicliqueContainment_npComplete.2.trans ?_⟩
  exact ⟨Subtype.val,
    ComputableInPolyTime.of_eq fun x ↦ (encC4K4FreeBicliqueContainmentInstance_apply x).symm,
    fun _ ↦ mem_c4k4FreeBicliqueContainment_iff⟩

private def memNatList (v : ℕ) : List ℕ → Bool
  | [] => false
  | u :: us => decide (v = u) || memNatList v us

private lemma memNatList_eq_decide (v : ℕ) (l : List ℕ) :
    memNatList v l = decide (v ∈ l) := by
  induction l with
  | nil => rfl
  | cons u us ih => by_cases h : v = u <;> simp [memNatList, ih, h]

/-- Reduction from **Biclique Containment** complement to **Biclique-Colouring Verification**:
assign colour `0` to every vertex in `V'` and distinct positive colours `v + 1` to every vertex
outside `V'`. -/
def bcToColoring (x : BicliqueContainmentInstance) : GraphColoringInstance :=
  ⟨x.graph, x.graph.vertices.map fun v ↦ if memNatList v x.subset then 0 else v + 1⟩

private theorem bcToColoring_colorOf (x : BicliqueContainmentInstance)
    (v : {v // v ∈ (bcToColoring x).graph.vertices}) :
    (bcToColoring x).colorOf v = if v.val ∈ x.subset then 0 else v.val + 1 := by
  rw [GraphColoringInstance.colorOf_eq]
  dsimp only [bcToColoring]
  have hlt : x.graph.vertices.idxOf v.val < x.graph.vertices.length :=
    List.idxOf_lt_length_iff.mpr v.2
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_idxOf hlt,
    memNatList_eq_decide]
  by_cases h : v.val ∈ x.subset <;> simp [h]

private theorem bcToColoring_mem_iff (x : BicliqueContainmentInstance) :
    bcToColoring x ∈ BicliqueColoringCheck ↔ x ∈ BicliqueContainmentᶜ := by
  rw [mem_bicliqueColoringCheck_iff, Set.mem_compl_iff, mem_bicliqueContainment_iff,
    isBicliqueColoring_iff]
  constructor
  · rintro hcol ⟨B, hbic, hBsub⟩
    obtain ⟨u, hu, v, hv, hne⟩ := hcol B hbic
    rw [bcToColoring_colorOf, bcToColoring_colorOf] at hne
    simp only [hBsub u hu, hBsub v hv, ↓reduceIte] at hne
    exact hne rfl
  · intro hno B hbic
    by_contra hmono
    push Not at hmono
    obtain ⟨A, B', ⟨a, ha⟩, ⟨b, hb⟩, hdisj, -, -, -, hBeq⟩ :=
      isCompleteBipartiteSet_parts (isBiclique_iff.mp hbic).1
    have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp hdisj ha (h ▸ hb)
    apply hno
    refine ⟨B, hbic, fun v hv ↦ ?_⟩
    let v' : {w // w ∈ (bcToColoring x).graph.vertices} := ⟨v.val, v.2⟩
    have hv' : v' ∈ B := hv
    by_contra hvnot
    have hex_other : ∃ w ∈ B, w ≠ v' := by
      by_cases hva : a = v'
      · exact ⟨b, hBeq ▸ Or.inr hb, fun h ↦ hab_ne (hva.trans h.symm)⟩
      · exact ⟨a, hBeq ▸ Or.inl ha, hva⟩
    obtain ⟨w, hw, hwv⟩ := hex_other
    have hce := hmono v' hv' w hw
    rw [bcToColoring_colorOf, bcToColoring_colorOf] at hce
    dsimp only [v'] at hce
    simp only [hvnot, ↓reduceIte] at hce
    by_cases hwin : w.val ∈ x.subset
    · simp only [hwin, ↓reduceIte] at hce
      omega
    · simp only [hwin, ↓reduceIte] at hce
      exact hwv (Subtype.ext (by dsimp only [v']; omega))

private theorem computableInPolyTime_bcToColoring :
    ComputableInPolyTime bcToColoring encBicliqueContainmentInstance encGraphColoringInstance := by
  have hdef : bcToColoring = fun x ↦
      ⟨x.graph, x.graph.vertices.map fun v ↦ if decide (v ∈ x.subset) then 0 else v + 1⟩ := by
    funext x
    simp [bcToColoring, memNatList_eq_decide]
  rw [hdef]
  refine computableInPolyTime_gc_mk (computableInPolyTime_bc_graph id') ?_
  refine mapWithInput (encGraph_vertices_polyTime (computableInPolyTime_bc_graph id')) ?_
  exact (decide_mem (computableInPolyTime_bc_subset (fst _ _)) (snd _ _)).ite'
    (const 0) (binary_add' (snd _ _) (const 1))

/-- **Corollary 2 (`cor:checkbicliquecolouring`, `main.tex:343-347`)**:
Checking whether a vertex colouring of a `{C_4, K_4}`-free graph is a biclique-colouring is
`coNP`-complete. -/
theorem c4k4FreeBicliqueColoringCheck_coNPComplete :
    coNPComplete encC4K4FreeColoringInstance C4K4FreeBicliqueColoringCheck := by
  have hhard : coNPHard encC4K4FreeBicliqueContainmentInstance C4K4FreeBicliqueContainmentᶜ :=
    NPHard.compl c4k4FreeBicliqueContainment_npComplete.2
  refine ⟨c4k4FreeBicliqueColoringCheck_mem_coNP, hhard.trans ?_⟩
  refine ⟨fun x ↦ ⟨bcToColoring x.val, x.2⟩, ?_, fun x ↦ ?_⟩
  · have h1 : ComputableInPolyTime
        (fun x : C4K4FreeBicliqueContainmentInstance ↦ bcToColoring x.val)
        encC4K4FreeBicliqueContainmentInstance encGraphColoringInstance := by
      simpa only [Function.comp_def] using computableInPolyTime_bcToColoring.comp
        (ComputableInPolyTime.of_eq fun x ↦ (encC4K4FreeBicliqueContainmentInstance_apply x).symm)
    obtain ⟨t, s, ht, hs, k, St, hfin, tm, htm⟩ := h1
    exact ⟨t, s, ht, hs, k, St, hfin, tm, fun x ↦ by
      rw [encC4K4FreeColoringInstance_apply]; exact htm x⟩
  · rw [mem_c4k4FreeBicliqueColoringCheck_iff, Set.mem_compl_iff,
      mem_c4k4FreeBicliqueContainment_iff, ← Set.mem_compl_iff]
    exact (bcToColoring_mem_iff x.val).symm

/-- **Corollary 2 (general graphs, `cor:checkbicliquecolouring`, `main.tex:343-347`)**:
Checking whether a vertex colouring of a graph is a biclique-colouring is `coNP`-complete. -/
theorem bicliqueColoringCheck_coNPComplete :
    coNPComplete encGraphColoringInstance BicliqueColoringCheck := by
  refine ⟨bicliqueColoringCheck_mem_coNP,
    c4k4FreeBicliqueColoringCheck_coNPComplete.2.trans ?_⟩
  exact ⟨Subtype.val,
    ComputableInPolyTime.of_eq fun x ↦ (encC4K4FreeColoringInstance_apply x).symm,
    fun _ ↦ mem_c4k4FreeBicliqueColoringCheck_iff⟩

/-- On `{C_4, K_4}`-free graphs, a vertex colouring is a star-colouring if and only if it is a
biclique-colouring (`main.tex:1066-1068`). -/
theorem c4k4FreeStarColoringCheck_eq_biclique :
    C4K4FreeStarColoringCheck = C4K4FreeBicliqueColoringCheck := by
  ext x
  rw [mem_c4k4FreeStarColoringCheck_iff, mem_c4k4FreeBicliqueColoringCheck_iff,
    mem_starColoringCheck_iff, mem_bicliqueColoringCheck_iff,
    isStarColoring_iff, isBicliqueColoring_iff]
  have hnc4 : ¬HasInducedCycle x.val.graph.induced 4 := (isC4K4Free_iff.mp x.2).1
  refine forall_congr' fun S ↦ ?_
  rw [isBiclique_iff_isMaximalStar_of_not_hasInducedCycle_four hnc4]

/-- **Section 6 Corollary (`main.tex:1070-1073`)**:
Checking whether a vertex colouring of a `{C_4, K_4}`-free graph is a star-colouring is
`coNP`-complete. -/
theorem c4k4FreeStarColoringCheck_coNPComplete :
    coNPComplete encC4K4FreeColoringInstance C4K4FreeStarColoringCheck := by
  rw [c4k4FreeStarColoringCheck_eq_biclique]
  exact c4k4FreeBicliqueColoringCheck_coNPComplete

/-- **Algorithm 1 Polynomial-Time Complexity (`thm:algoritmopowerofcycle`, `main.tex:902-986`)**:
`cyclePowerBicliqueChromaticAlg` is computable in polynomial time in the binary encoding of
`(n, k)`. -/
theorem computableInPolyTime_cyclePowerBicliqueChromaticAlg :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ cyclePowerBicliqueChromaticAlg p.1 p.2)
      (encPair encNat encNat) encNat := by
  have hc0 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 / p.2)
      (encPair encNat encNat) encNat :=
    binary_div' (fst encNat encNat) (snd encNat encNat)
  have hb0 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 - p.1 / p.2 * p.2)
      (encPair encNat encNat) encNat :=
    binary_sub' (fst encNat encNat) (binary_mul' hc0 (snd encNat encNat))
  have hcond0 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        decide (p.1 / p.2 % 2 = 0 ∧ p.1 - p.1 / p.2 * p.2 ≤ p.1 / p.2))
      (encPair encNat encNat) encBool :=
    decide_and
      (decide_eq' (binary_mod' hc0 (const 2)) (const 0))
      (binary_le' hb0 hc0)
  have hc1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 / p.2 - 1)
      (encPair encNat encNat) encNat :=
    binary_sub' hc0 (const 1)
  have hb1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 - (p.1 / p.2 - 1) * p.2)
      (encPair encNat encNat) encNat :=
    binary_sub' (fst encNat encNat) (binary_mul' hc1 (snd encNat encNat))
  have hcond1 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        decide ((p.1 / p.2 - 1) % 2 = 0 ∧ p.1 - (p.1 / p.2 - 1) * p.2 ≤ p.1 / p.2 - 1))
      (encPair encNat encNat) encBool :=
    decide_and
      (decide_eq' (binary_mod' hc1 (const 2)) (const 0))
      (binary_le' hb1 hc1)
  have hmain : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        if decide (p.1 / p.2 % 2 = 0 ∧ p.1 - p.1 / p.2 * p.2 ≤ p.1 / p.2) then 2
        else if decide ((p.1 / p.2 - 1) % 2 = 0 ∧
            p.1 - (p.1 / p.2 - 1) * p.2 ≤ p.1 / p.2 - 1) then 2 else 3)
      (encPair encNat encNat) encNat :=
    hcond0.ite' (const 2) (hcond1.ite' (const 2) (const 3))
  convert hmain using 1
  funext p
  rw [cyclePowerBicliqueChromaticAlg_eq_ite]
  simp only [decide_eq_true_eq]

end MainComplexityTheorems

section NonVacuityWitnesses

/-- Non-degenerate `{C_4, K_4}`-free graph `P_3` (3 vertices, 2 edges) with `V' = {0, 1, 2}`
witnessing that `C4K4FreeBicliqueContainment` is nonempty. -/
theorem exists_mem_c4k4FreeBicliqueContainment :
    ∃ x : C4K4FreeBicliqueContainmentInstance, x ∈ C4K4FreeBicliqueContainment := by
  let G : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  have hfree : IsC4K4Free G.induced := isC4K4Free_of_card_le_three (G := G) (by decide)
  refine ⟨⟨⟨G, [0, 1, 2]⟩, hfree⟩, ?_⟩
  have h0 : 0 ∈ G.vertices := by simp [G]
  have h1 : 1 ∈ G.vertices := by simp [G]
  have h2 : 2 ∈ G.vertices := by simp [G]
  have h01 : G.induced.Adj ⟨0, h0⟩ ⟨1, h1⟩ := by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    exact ⟨Nat.zero_ne_one, Or.inl (by simp [G])⟩
  have h12 : G.induced.Adj ⟨1, h1⟩ ⟨2, h2⟩ := by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    exact ⟨show (1 : ℕ) ≠ 2 from by decide, Or.inl (by simp [G])⟩
  have h02 : ¬G.induced.Adj ⟨0, h0⟩ ⟨2, h2⟩ := by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; simp [G]
  rw [mem_c4k4FreeBicliqueContainment_iff, mem_bicliqueContainment_iff]
  refine ⟨{⟨1, h1⟩} ∪ {⟨0, h0⟩, ⟨2, h2⟩}, ?_, fun v _ ↦ v.2⟩
  rw [isBiclique_iff_no_extension ⟨⟨1, h1⟩, rfl⟩ ⟨⟨0, h0⟩, Or.inl rfl⟩
    (by rw [Set.disjoint_singleton_left]; rintro (h | h) <;> [exact h01.ne h.symm; exact h12.ne h])
    (by rintro _ rfl _ rfl; exact G.induced.loopless.irrefl _)
    (by rintro _ (rfl | rfl) _ (rfl | rfl)
        · exact G.induced.loopless.irrefl _
        · exact h02
        · exact fun h ↦ h02 h.symm
        · exact G.induced.loopless.irrefl _)
    (by rintro _ rfl _ (rfl | rfl) <;> [exact h01.symm; exact h12])]
  intro w hw
  exfalso
  rcases w with ⟨w, hwv⟩
  simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hwv
  rcases hwv with rfl | rfl | rfl
  · exact hw (Or.inr (Or.inl rfl))
  · exact hw (Or.inl rfl)
  · exact hw (Or.inr (Or.inr rfl))

/-- Non-degenerate `{C_4, K_4}`-free graph `P_3` with a `2`-colouring `[0, 1, 0]` witnessing that
`C4K4FreeBicliqueColoringCheck` and `C4K4FreeStarColoringCheck` are nonempty. -/
theorem exists_mem_c4k4FreeBicliqueColoringCheck :
    ∃ x : C4K4FreeColoringInstance,
      x ∈ C4K4FreeBicliqueColoringCheck ∧ x ∈ C4K4FreeStarColoringCheck := by
  let G : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  have hfree : IsC4K4Free G.induced := isC4K4Free_of_card_le_three (G := G) (by decide)
  let x : C4K4FreeColoringInstance := ⟨⟨G, [0, 1, 0]⟩, hfree⟩
  have hbic : x ∈ C4K4FreeBicliqueColoringCheck := by
    rw [mem_c4k4FreeBicliqueColoringCheck_iff, mem_bicliqueColoringCheck_iff,
      isBicliqueColoring_iff]
    intro B hB
    obtain ⟨A, B', ⟨a, ha⟩, ⟨b, hb⟩, -, -, -, hAB, rfl⟩ :=
      isCompleteBipartiteSet_parts (isBiclique_iff.mp hB).1
    have hadj := hAB a ha b hb
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
    refine ⟨a, Or.inl ha, b, Or.inr hb, ?_⟩
    rcases a with ⟨va, hva⟩
    rcases b with ⟨vb, hvb⟩
    dsimp only [x, G] at hva hvb hadj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hva hvb
    rcases hva with rfl | rfl | rfl <;> rcases hvb with rfl | rfl | rfl <;>
      simp [x, G, GraphColoringInstance.colorOf_eq] at hadj ⊢
  exact ⟨x, hbic, by rwa [c4k4FreeStarColoringCheck_eq_biclique]⟩

end NonVacuityWitnesses

end Papers.arxiv_1203_2543
