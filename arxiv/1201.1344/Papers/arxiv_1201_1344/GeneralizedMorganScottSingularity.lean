module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Luo, "An Invariant of Algebraic
   Curves from the Pascal Theorem", arXiv:1201.1344 (v1), https://arxiv.org/abs/1201.1344.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1344.GeneralizedMorganScott

/-!
# Singularity Dichotomies for Classical and Generalized Morgan-Scott Spline Spaces

This module formalizes under standard Lean axioms the smoothing-cofactor isomorphism with
`msConformalitySpace`, the exact algebraic singularity dichotomies for $S_2^1(\Delta_{MS})$ and
$S_{\mu+1}^\mu(\Delta_{MS}^\mu)$ ($\mu \ge 1$), and concrete rational-coordinate singular and
non-singular witnesses, following Appendix 5.1 of Zhongxuan Luo, *"An Invariant of Algebraic Curves
from the Pascal Theorem"* (`arXiv:1201.1344v1`).

## Main declarations

- Generalized $S_{\mu+1}^\mu(\Delta_{MS}^\mu)$ dichotomy:
  `GeneralizedMorganScottConfig.homogeneousEquivMsConformality`,
  `GeneralizedMorganScottConfig.finrank_S_eq_choose_add_one_iff`,
  `GeneralizedMorganScottConfig.finrank_S_eq_choose_iff`,
  `GeneralizedMorganScottConfig.finrank_S_eq_choose_add_one_iff_inv`,
  `GeneralizedMorganScottConfig.finrank_S_eq_choose_or_choose_add_one`,
  `GeneralizedMorganScottConfig.finrank_S32_eq_eleven_iff`,
  `GeneralizedMorganScottConfig.finrank_S32_eq_ten_iff`,
  `GeneralizedMorganScottConfig.ofMorganScott`.
- Classical Morgan-Scott $S_2^1(\Delta_{MS})$ dichotomy:
  `MorganScottConfig.homogeneousEquivMsConformality`,
  `MorganScottConfig.finrank_S21_eq_seven_iff`,
  `MorganScottConfig.finrank_S21_eq_six_iff`,
  `MorganScottConfig.finrank_S21_eq_six_or_seven`.
- Concrete rational-coordinate witnesses: `symmetricMorganScott`, `nonsingularMorganScott`,
  `singularFourCellsMorganScott`, `symmetricMS2`, `nonsingularMS2` and dimension evaluations.

## Source correspondence

- Theorem 5.5 (`Invariant_Luo_Final.tex`, lines 884–891):
  `MorganScottConfig.homogeneousEquivMsConformality`,
  `MorganScottConfig.finrank_S21_eq_seven_iff`, `MorganScottConfig.finrank_S21_eq_six_iff`,
  `MorganScottConfig.finrank_S21_eq_six_or_seven`.
- Theorem 5.7 (`Invariant_Luo_Final.tex`, lines 912–949):
  `GeneralizedMorganScottConfig.homogeneousEquivMsConformality`,
  `GeneralizedMorganScottConfig.finrank_S_eq_choose_add_one_iff`,
  `GeneralizedMorganScottConfig.finrank_S_eq_choose_iff`,
  `GeneralizedMorganScottConfig.finrank_S_eq_choose_add_one_iff_inv`,
  `GeneralizedMorganScottConfig.finrank_S32_eq_eleven_iff`,
  `GeneralizedMorganScottConfig.finrank_S32_eq_ten_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1201_1344

open Finset MvPolynomial Set SimplexSpline

private abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Cofactor Isomorphism and Singularity Dichotomy for $S_{\mu+1}^\mu(\Delta_{MS}^\mu)$ -/

section CofactorIsomorphism

namespace GeneralizedMorganScottConfig

variable {μ : ℕ} (G : GeneralizedMorganScottConfig μ)

private lemma hasChain_comp {α β : Type*} {f : α → β} {P : β → MvPolynomial (Fin 2) ℝ}
    {x : Pt} {a b : α} (h : HasChain μ (P ∘ f) x a b) : HasChain μ P x (f a) (f b) := by
  obtain ⟨m, c, h0, hm, hs⟩ := h; exact ⟨m, f ∘ c, congrArg f h0, congrArg f hm, hs⟩

private lemma fan_star_hasChain {P : MSTriIdx μ → MvPolynomial (Fin 2) ℝ}
    {α : ℝ} {c : Fin (μ + 1) → ℝ}
    (hd0 : P .inner - P .cornerC = MvPolynomial.C α * affineToMvPoly G.base.u ^ (μ + 1))
    (hdL : P .cornerC - P (.fanC ⟨0, G.hμ⟩) =
      MvPolynomial.C (c 0) * affineToMvPoly (G.lC 0) ^ (μ + 1))
    (hdF : ∀ k (hk : k + 1 < μ), P (.fanC ⟨k, by omega⟩) - P (.fanC ⟨k + 1, hk⟩) =
      MvPolynomial.C (c ⟨k + 1, by omega⟩) *
        affineToMvPoly (G.lC ⟨k + 1, by omega⟩) ^ (μ + 1))
    (hdR : P (.fanC ⟨μ - 1, by have := G.hμ; omega⟩) - P .cornerA =
      MvPolynomial.C (c (Fin.last μ)) * affineToMvPoly (G.lC (Fin.last μ)) ^ (μ + 1)) :
    (∀ x ∈ (G.triangles .inner).closedSimplex ∩ (G.triangles .cornerC).closedSimplex,
      HasChain μ P x .inner .cornerC) ∧
    (∀ i x, x ∈ (G.triangles .inner).closedSimplex ∩ (G.triangles (.fanC i)).closedSimplex →
      HasChain μ P x .inner (.fanC i)) ∧
    (∀ x ∈ (G.triangles .cornerC).closedSimplex ∩ (G.triangles .cornerA).closedSimplex,
      HasChain μ P x .cornerC .cornerA) ∧
    (∀ i x, x ∈ (G.triangles .cornerC).closedSimplex ∩ (G.triangles (.fanC i)).closedSimplex →
      HasChain μ P x .cornerC (.fanC i)) ∧
    (∀ i x, x ∈ (G.triangles .cornerA).closedSimplex ∩ (G.triangles (.fanC i)).closedSimplex →
      HasChain μ P x .cornerA (.fanC i)) ∧
    (∀ i j x, x ∈ (G.triangles (.fanC i)).closedSimplex ∩ (G.triangles (.fanC j)).closedSimplex →
      HasChain μ P x (.fanC i) (.fanC j)) := by
  have hμ := G.hμ
  let fL : Fin (μ + 3) → MSTriIdx μ := fun k ↦
    if k.1 = 0 then .inner else if k.1 = 1 then .cornerC
    else if hk : k.1 < μ + 2 then .fanC ⟨k.1 - 2, by omega⟩ else .cornerA
  let L : List (MSTriIdx μ) := List.ofFn fL
  have hLc : ∀ t₁ ∈ L, ∀ t₂ ∈ L, HasChain μ P G.base.c t₁ t₂ := fun _ ht₁ _ ht₂ ↦
    chain_of_mem_list L (fun k hk ↦ by
      rw [List.length_ofFn] at hk; rw [List.getElem_ofFn, List.getElem_ofFn]
      rcases k with _ | _ | k'
      · exact ⟨MvPolynomial.C α, G.base.u, G.base.u_c, by simpa [fL] using hd0⟩
      · refine ⟨MvPolynomial.C (c 0), G.lC 0, by rw [lC_def, lineFunctional_apply]; simp, ?_⟩
        simpa [fL, show 2 < μ + 2 by omega] using hdL
      · by_cases hk' : k' + 1 < μ
        · refine ⟨MvPolynomial.C (c ⟨k' + 1, by omega⟩), G.lC ⟨k' + 1, by omega⟩,
            by rw [lC_def, lineFunctional_apply]; simp, ?_⟩
          have hf1 : fL ⟨k' + 2, by omega⟩ = .fanC ⟨k', by omega⟩ := by
            simp [fL, show k' + 2 < μ + 2 by omega]
          have hf2 : fL ⟨k' + 2 + 1, hk⟩ = .fanC ⟨k' + 1, hk'⟩ := by
            simp [fL, show k' + 2 + 1 < μ + 2 by omega]
          rw [hf1, hf2]; exact hdF k' hk'
        · have hk'eq : k' = μ - 1 := by omega
          subst hk'eq
          refine ⟨MvPolynomial.C (c (Fin.last μ)), G.lC (Fin.last μ),
            by rw [lC_def, lineFunctional_apply]; simp, ?_⟩
          have hf1 : fL ⟨μ - 1 + 2, by omega⟩ = .fanC ⟨μ - 1, by omega⟩ := by
            simp [fL, show μ - 1 + 2 < μ + 2 by omega]
          have hf2 : fL ⟨μ - 1 + 2 + 1, hk⟩ = .cornerA := by
            simp [fL, show ¬ (μ - 1 + 2 + 1 < μ + 2) by omega]
          rw [hf1, hf2]; exact hdR) ht₁ ht₂
  have hmem_in : .inner ∈ L := List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩
  have hmem_cC : .cornerC ∈ L := List.mem_ofFn.mpr ⟨⟨1, by omega⟩, rfl⟩
  have hmem_cA : .cornerA ∈ L := List.mem_ofFn.mpr ⟨⟨μ + 2, by omega⟩, by simp [fL]⟩
  have hmem_fC (i : Fin μ) : .fanC i ∈ L :=
    List.mem_ofFn.mpr ⟨⟨i.1 + 2, by omega⟩, by simp [fL, show i.1 + 2 < μ + 2 by omega]⟩
  refine ⟨fun x hx ↦ ?_,
    fun i x hx ↦ (Set.mem_singleton_iff.mp (G.inter_inner_fanC i ▸ hx)) ▸
      hLc .inner hmem_in (.fanC i) (hmem_fC i),
    fun x hx ↦ ?_, fun i x hx ↦ ?_, fun i x hx ↦ ?_, fun i j x hx ↦ ?_⟩
  · rw [G.triangles_inner, G.triangles_cornerC] at hx
    exact step1_chain G.base.u (MvPolynomial.C α)
      (mem_segment_zero_lineFunctional (G.base_inter_0_1 ▸ hx)) hd0
  · rw [G.triangles_cornerC, G.triangles_cornerA] at hx
    exact (Set.mem_singleton_iff.mp (G.base_inter_1_2 ▸ hx)) ▸
      hLc .cornerC hmem_cC .cornerA hmem_cA
  · rcases Nat.eq_zero_or_pos i.1 with hi | hi
    · have heq : i = ⟨0, hμ⟩ := Fin.ext hi; subst heq
      refine step1_chain (G.lC 0) (MvPolynomial.C (c 0)) ?_ hdL
      rw [lC_def, ptC_zero]
      exact mem_segment_zero_lineFunctional
        (segment_symm ℝ G.base.A G.base.c ▸ ((G.pair_cornerC_fanC_zero hi).2.2 ▸ hx))
    · exact (Set.mem_singleton_iff.mp (G.inter_cornerC_fanC_pos hi ▸ hx)) ▸
        hLc .cornerC hmem_cC (.fanC i) (hmem_fC i)
  · by_cases hi : i.1 + 1 = μ
    · have heq : i = ⟨μ - 1, Nat.sub_lt hμ zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      subst heq
      refine symm_chain (step1_chain (G.lC (Fin.last μ)) (MvPolynomial.C (c (Fin.last μ))) ?_ hdR)
      rw [lC_def, ptC_last]
      exact mem_segment_zero_lineFunctional
        (segment_symm ℝ G.base.B G.base.c ▸ ((G.pair_cornerA_fanC_last hi).2.2 ▸ hx))
    · exact (Set.mem_singleton_iff.mp (G.inter_cornerA_fanC_lt (Nat.lt_of_le_of_ne i.2 hi) ▸ hx)) ▸
        hLc .cornerA hmem_cA (.fanC i) (hmem_fC i)
  · have hlt {a b : Fin μ} (hab : a < b)
        (h : x ∈ (G.triangles (.fanC a)).closedSimplex ∩ (G.triangles (.fanC b)).closedSimplex) :
        HasChain μ P x (.fanC a) (.fanC b) := by
      by_cases hadj : a.1 + 1 = b.1
      · have ha1 : a.1 + 1 < μ := hadj.symm ▸ b.2
        have hb_eq : (⟨a.1 + 1, ha1⟩ : Fin μ) = b := Fin.ext hadj
        have hs_eq : (⟨a.1 + 1, by omega⟩ : Fin (μ + 1)) = a.succ := Fin.ext rfl
        have hstep : P (.fanC a) - P (.fanC b) =
            MvPolynomial.C (c a.succ) * affineToMvPoly (G.lC a.succ) ^ (μ + 1) := by
          simpa only [Fin.eta, hb_eq, hs_eq] using hdF a.1 ha1
        refine step1_chain (G.lC a.succ) (MvPolynomial.C (c a.succ)) ?_ hstep
        rw [lC_def]
        exact mem_segment_zero_lineFunctional
          (segment_symm ℝ (G.ptC a.succ) G.base.c ▸ ((G.pair_fanC_fanC_adj hadj).2.2 ▸ h))
      · have hfar : a.1 + 1 < b.1 := by have : a.1 < b.1 := hab; omega
        exact (Set.mem_singleton_iff.mp ((G.pair_fanC_fanC_far hfar).2.2 ▸ h)) ▸
          hLc (.fanC a) (hmem_fC a) (.fanC b) (hmem_fC b)
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlt h hx
    · exact ⟨0, ![.fanC i], rfl, rfl, fun r ↦ Fin.elim0 r⟩
    · exact symm_chain (hlt h ⟨hx.2, hx.1⟩)

private lemma fan_meet_hasChain {P : MSTriIdx μ → MvPolynomial (Fin 2) ℝ} {cR cL : ℝ}
    (hdR : P (.fanC ⟨μ - 1, by have := G.hμ; omega⟩) - P .cornerA =
      MvPolynomial.C cR * affineToMvPoly (G.lC (Fin.last μ)) ^ (μ + 1))
    (hdL : P .cornerA - P (.fanA ⟨0, G.hμ⟩) =
      MvPolynomial.C cL * affineToMvPoly (G.lA 0) ^ (μ + 1))
    (i j : Fin μ) (x : Pt)
    (hx : x ∈ (G.triangles (.fanC i)).closedSimplex ∩ (G.triangles (.fanA j)).closedSimplex) :
    HasChain μ P x (.fanC i) (.fanA j) := by
  have hμ := G.hμ; have hμ' : μ - 1 < μ := by omega
  by_cases h : i.1 + 1 = μ ∧ j.1 = 0
  · have hxB : x = G.base.B :=
      Set.mem_singleton_iff.mp ((G.pair_fanC_fanA_meet h.1 h.2).2.2 ▸ hx)
    have hi : i = ⟨μ - 1, hμ'⟩ := Fin.ext (by dsimp; omega)
    have hj : j = ⟨0, hμ⟩ := Fin.ext h.2
    subst hxB; rw [hi, hj]
    refine chain_of_mem_list [.fanC ⟨μ - 1, hμ'⟩, .cornerA, .fanA ⟨0, hμ⟩]
      (fun k hk ↦ ?_) (by simp) (by simp)
    rcases k with _ | _ | k
    · exact ⟨MvPolynomial.C cR, G.lC (Fin.last μ),
        by rw [lC_def, ptC_last, lineFunctional_apply]; simp, hdR⟩
    · exact ⟨MvPolynomial.C cL, G.lA 0,
        by rw [lA_def, ptA_zero, lineFunctional_apply]; simp, hdL⟩
    · simp only [List.length_cons, List.length_nil] at hk; omega
  · exact absurd (G.inter_fanC_fanA_disj h ▸ hx) (Set.notMem_empty x)

private lemma fan_step_eq (hμ : 1 ≤ μ) {c₁ c₂ : Fin (μ + 1) → ℝ}
    {ℓ : Fin (μ + 1) → Pt →ᵃ[ℝ] ℝ} (tL tR : MSTriIdx μ) (tF : Fin μ → MSTriIdx μ)
    {P₁ P₂ : MSTriIdx μ → MvPolynomial (Fin 2) ℝ}
    (hℓ : ∀ k, (ℓ k).linear ≠ 0) (hP : ∀ t, P₁ t = P₂ t)
    (hL₁ : P₁ tL - P₁ (tF ⟨0, hμ⟩) = MvPolynomial.C (c₁ 0) * affineToMvPoly (ℓ 0) ^ (μ + 1))
    (hL₂ : P₂ tL - P₂ (tF ⟨0, hμ⟩) = MvPolynomial.C (c₂ 0) * affineToMvPoly (ℓ 0) ^ (μ + 1))
    (hF₁ : ∀ k (hk : k + 1 < μ), P₁ (tF ⟨k, by omega⟩) - P₁ (tF ⟨k + 1, hk⟩) =
      MvPolynomial.C (c₁ ⟨k + 1, by omega⟩) * affineToMvPoly (ℓ ⟨k + 1, by omega⟩) ^ (μ + 1))
    (hF₂ : ∀ k (hk : k + 1 < μ), P₂ (tF ⟨k, by omega⟩) - P₂ (tF ⟨k + 1, hk⟩) =
      MvPolynomial.C (c₂ ⟨k + 1, by omega⟩) * affineToMvPoly (ℓ ⟨k + 1, by omega⟩) ^ (μ + 1))
    (hR₁ : P₁ (tF ⟨μ - 1, by omega⟩) - P₁ tR =
      MvPolynomial.C (c₁ (Fin.last μ)) * affineToMvPoly (ℓ (Fin.last μ)) ^ (μ + 1))
    (hR₂ : P₂ (tF ⟨μ - 1, by omega⟩) - P₂ tR =
      MvPolynomial.C (c₂ (Fin.last μ)) * affineToMvPoly (ℓ (Fin.last μ)) ^ (μ + 1)) :
    c₁ = c₂ := by
  funext j
  by_cases hj0 : j.1 = 0
  · have heq : j = 0 := Fin.ext hj0; subst heq
    exact C_mul_pow_eq_iff (hℓ 0) (hL₁.symm.trans (by rw [hP, hP, hL₂]))
  · by_cases hjm : j.1 < μ
    · rw [show j = ⟨(j.1 - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact C_mul_pow_eq_iff (hℓ _)
        ((hF₁ (j.1 - 1) (by omega)).symm.trans (by rw [hP, hP, hF₂ (j.1 - 1) (by omega)]))
    · have heq : j = Fin.last μ := Fin.ext (by simp [Fin.last]; omega); subst heq
      exact C_mul_pow_eq_iff (hℓ _) (hR₁.symm.trans (by rw [hP, hP, hR₂]))

private lemma fanPoly_diffs (hμ : 1 ≤ μ) (PL PR : MvPolynomial (Fin 2) ℝ)
    (f : Fin (μ + 1) → MvPolynomial (Fin 2) ℝ) (hsum : (∑ j, f j) = PL - PR) :
    (PL - (PL - ∑ j ∈ Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ 0), f j) = f 0) ∧
    (∀ k (hk : k + 1 < μ),
      (PL - ∑ j ∈ Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ k), f j) -
        (PL - ∑ j ∈ Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ k + 1), f j) =
      f ⟨k + 1, by omega⟩) ∧
    ((PL - ∑ j ∈ Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ μ - 1), f j) - PR =
      f (Fin.last μ)) := by
  refine ⟨?_, fun k hk ↦ ?_, ?_⟩
  · have h0 : Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ 0) = {0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_zero, Nat.le_zero]
    rw [h0, Finset.sum_singleton]; ring
  · have hset : Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ k + 1) =
        insert ⟨k + 1, by omega⟩ (Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hset, Finset.sum_insert (by simp)]; ring
  · have hset : (Finset.univ : Finset (Fin (μ + 1))) =
        insert (Fin.last μ) (Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ μ - 1)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.ext_iff, Fin.val_last, true_iff]; omega
    rw [hset, Finset.sum_insert (by simp; omega)] at hsum; linear_combination -hsum

private lemma extract_fan_side {s : cellDomain (fun t ↦ (G.triangles t).closedSimplex) → ℝ}
    (hs : s ∈ polygonalSplineSpace (fun t ↦ (G.triangles t).closedSimplex) (μ + 1) μ)
    (cP : MSTriIdx μ → MvPolynomial (Fin 2) ℝ)
    (hcPdeg : ∀ t, cP t ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (μ + 1))
    (hcPs : ∀ t x (hx : x ∈ (G.triangles t).closedSimplex),
      s ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩ = polyEval2 (cP t) x)
    {v_c v_L v_R p₀ p₁ : Pt} {Q : Fin (μ + 1) → Pt} {tL tR : MSTriIdx μ} {tF : Fin μ → MSTriIdx μ}
    (hQ0 : Q 0 = p₀) (hQ1 : Q (Fin.last μ) = p₁)
    (hL : 0 < signedArea p₀ v_c v_L) (hR : 0 < signedArea p₁ v_R v_c)
    (hF : ∀ i : Fin μ, 0 < signedArea (Q i.castSucc) (Q i.succ) v_c)
    (htL : G.triangles tL = mkTriangle p₀ v_c v_L hL)
    (htR : G.triangles tR = mkTriangle p₁ v_R v_c hR)
    (htF : ∀ i, G.triangles (tF i) = mkTriangle (Q i.castSucc) (Q i.succ) v_c (hF i)) :
    ∃ c : Fin (μ + 1) → ℝ,
      (∀ i : Fin μ, cP (tF i) = cP tL -
        ∑ j ∈ Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ i.1),
          MvPolynomial.C (c j) * affineToMvPoly (lineFunctional v_c (Q j)) ^ (μ + 1)) ∧
      (∑ j : Fin (μ + 1), MvPolynomial.C (c j) *
          affineToMvPoly (lineFunctional v_c (Q j)) ^ (μ + 1)) = cP tL - cP tR :=
  extract_fan_cofactors hs cP hcPdeg hcPs G.hμ (v_c := v_c) (v_L := v_L) (v_R := v_R) (Q := Q)
    tL tR tF (hQ0 ▸ hL) (by rw [hQ1, signedArea_cycle, signedArea_cycle]; exact hR) hF
    (fun x hx ↦ by rw [mem_closedSimplex_mkTriangle_iff, hQ0] at hx
                   rw [htL]; exact (mem_closedSimplex_mkTriangle_iff hL).mpr hx)
    (fun x hx ↦ by rw [mem_closedSimplex_mkTriangle_iff, hQ1] at hx
                   rw [htR]; exact (mem_closedSimplex_mkTriangle_iff hR).mpr ⟨hx.2.1, hx.2.2, hx.1⟩)
    (fun i ↦ by rw [htF i])

private noncomputable def msPolyOf
    (Λ : msConformalitySpace μ G.base.u G.base.v G.base.w G.lC G.lA G.lB) :
    MSTriIdx μ → MvPolynomial (Fin 2) ℝ
  | .inner => 0
  | .cornerC => -(MvPolynomial.C Λ.1.2.2.2.1 * affineToMvPoly G.base.u ^ (μ + 1))
  | .cornerA => MvPolynomial.C Λ.1.2.2.2.2.1 * affineToMvPoly G.base.v ^ (μ + 1)
  | .cornerB => MvPolynomial.C Λ.1.2.2.2.2.2 * affineToMvPoly G.base.w ^ (μ + 1)
  | .fanC i => -(MvPolynomial.C Λ.1.2.2.2.1 * affineToMvPoly G.base.u ^ (μ + 1)) -
      ∑ j ∈ Finset.univ.filter (fun j : Fin (μ + 1) ↦ j.1 ≤ i.1),
        MvPolynomial.C (Λ.1.1 j) * affineToMvPoly (G.lC j) ^ (μ + 1)
  | .fanA j => MvPolynomial.C Λ.1.2.2.2.2.1 * affineToMvPoly G.base.v ^ (μ + 1) -
      ∑ k ∈ Finset.univ.filter (fun k : Fin (μ + 1) ↦ k.1 ≤ j.1),
        MvPolynomial.C (Λ.1.2.1 k) * affineToMvPoly (G.lA k) ^ (μ + 1)
  | .fanB r => MvPolynomial.C Λ.1.2.2.2.2.2 * affineToMvPoly G.base.w ^ (μ + 1) -
      ∑ k ∈ Finset.univ.filter (fun k : Fin (μ + 1) ↦ k.1 ≤ r.1),
        MvPolynomial.C (Λ.1.2.2.1 k) * affineToMvPoly (G.lB k) ^ (μ + 1)

private lemma msPolyOf_deg
    (Λ : msConformalitySpace μ G.base.u G.base.v G.base.w G.lC G.lA G.lB) (t : MSTriIdx μ) :
    G.msPolyOf Λ t ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (μ + 1) := by
  cases t with
  | inner => exact Submodule.zero_mem _
  | cornerC => exact Submodule.neg_mem _ (C_mul_affineToMvPoly_pow_mem _ _ _)
  | cornerA | cornerB => exact C_mul_affineToMvPoly_pow_mem _ _ _
  | fanC _ =>
    exact Submodule.sub_mem _ (Submodule.neg_mem _ (C_mul_affineToMvPoly_pow_mem _ _ _))
      (Submodule.sum_mem _ fun _ _ ↦ C_mul_affineToMvPoly_pow_mem _ _ _)
  | fanA _ | fanB _ =>
    exact Submodule.sub_mem _ (C_mul_affineToMvPoly_pow_mem _ _ _)
      (Submodule.sum_mem _ fun _ _ ↦ C_mul_affineToMvPoly_pow_mem _ _ _)

private lemma msPolyOf_diffs_C
    (Λ : msConformalitySpace μ G.base.u G.base.v G.base.w G.lC G.lA G.lB) :
    (G.msPolyOf Λ .cornerC - G.msPolyOf Λ (.fanC ⟨0, G.hμ⟩) =
      MvPolynomial.C (Λ.1.1 0) * affineToMvPoly (G.lC 0) ^ (μ + 1)) ∧
    (∀ k (hk : k + 1 < μ),
      G.msPolyOf Λ (.fanC ⟨k, by omega⟩) - G.msPolyOf Λ (.fanC ⟨k + 1, hk⟩) =
        MvPolynomial.C (Λ.1.1 ⟨k + 1, by omega⟩) *
          affineToMvPoly (G.lC ⟨k + 1, by omega⟩) ^ (μ + 1)) ∧
    (G.msPolyOf Λ (.fanC ⟨μ - 1, by have := G.hμ; omega⟩) - G.msPolyOf Λ .cornerA =
      MvPolynomial.C (Λ.1.1 (Fin.last μ)) * affineToMvPoly (G.lC (Fin.last μ)) ^ (μ + 1)) :=
  fanPoly_diffs G.hμ (G.msPolyOf Λ .cornerC) (G.msPolyOf Λ .cornerA)
    (fun j ↦ MvPolynomial.C (Λ.1.1 j) * affineToMvPoly (G.lC j) ^ (μ + 1))
    (by dsimp only [msPolyOf]; linear_combination Λ.2.1)

private lemma msPolyOf_diffs_A
    (Λ : msConformalitySpace μ G.base.u G.base.v G.base.w G.lC G.lA G.lB) :
    (G.msPolyOf Λ .cornerA - G.msPolyOf Λ (.fanA ⟨0, G.hμ⟩) =
      MvPolynomial.C (Λ.1.2.1 0) * affineToMvPoly (G.lA 0) ^ (μ + 1)) ∧
    (∀ k (hk : k + 1 < μ),
      G.msPolyOf Λ (.fanA ⟨k, by omega⟩) - G.msPolyOf Λ (.fanA ⟨k + 1, hk⟩) =
        MvPolynomial.C (Λ.1.2.1 ⟨k + 1, by omega⟩) *
          affineToMvPoly (G.lA ⟨k + 1, by omega⟩) ^ (μ + 1)) ∧
    (G.msPolyOf Λ (.fanA ⟨μ - 1, by have := G.hμ; omega⟩) - G.msPolyOf Λ .cornerB =
      MvPolynomial.C (Λ.1.2.1 (Fin.last μ)) * affineToMvPoly (G.lA (Fin.last μ)) ^ (μ + 1)) :=
  fanPoly_diffs G.hμ (G.msPolyOf Λ .cornerA) (G.msPolyOf Λ .cornerB)
    (fun k ↦ MvPolynomial.C (Λ.1.2.1 k) * affineToMvPoly (G.lA k) ^ (μ + 1))
    (by dsimp only [msPolyOf]; linear_combination Λ.2.2.1)

private lemma msPolyOf_diffs_B
    (Λ : msConformalitySpace μ G.base.u G.base.v G.base.w G.lC G.lA G.lB) :
    (G.msPolyOf Λ .cornerB - G.msPolyOf Λ (.fanB ⟨0, G.hμ⟩) =
      MvPolynomial.C (Λ.1.2.2.1 0) * affineToMvPoly (G.lB 0) ^ (μ + 1)) ∧
    (∀ k (hk : k + 1 < μ),
      G.msPolyOf Λ (.fanB ⟨k, by omega⟩) - G.msPolyOf Λ (.fanB ⟨k + 1, hk⟩) =
        MvPolynomial.C (Λ.1.2.2.1 ⟨k + 1, by omega⟩) *
          affineToMvPoly (G.lB ⟨k + 1, by omega⟩) ^ (μ + 1)) ∧
    (G.msPolyOf Λ (.fanB ⟨μ - 1, by have := G.hμ; omega⟩) - G.msPolyOf Λ .cornerC =
      MvPolynomial.C (Λ.1.2.2.1 (Fin.last μ)) * affineToMvPoly (G.lB (Fin.last μ)) ^ (μ + 1)) :=
  fanPoly_diffs G.hμ (G.msPolyOf Λ .cornerB) (G.msPolyOf Λ .cornerC)
    (fun k ↦ MvPolynomial.C (Λ.1.2.2.1 k) * affineToMvPoly (G.lB k) ^ (μ + 1))
    (by dsimp only [msPolyOf]; linear_combination Λ.2.2.2)

private lemma msPolyOf_mem_spline
    (Λ : msConformalitySpace μ G.base.u G.base.v G.base.w G.lC G.lA G.lB) :
    ∃ s ∈ polygonalSplineSpace (fun t ↦ (G.triangles t).closedSimplex) (μ + 1) μ,
      ∀ t x (hx : x ∈ (G.triangles t).closedSimplex),
        s ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩ = polyEval2 (G.msPolyOf Λ t) x := by
  have hD_C := G.msPolyOf_diffs_C Λ
  have hD_A := G.msPolyOf_diffs_A Λ
  have hD_B := G.msPolyOf_diffs_B Λ
  refine mem_polygonalSplineSpace_of_edge_cofactors
    (fun t ↦ (G.triangles t).isCompact_closedSimplex.isClosed) (G.msPolyOf Λ) (G.msPolyOf_deg Λ) ?_
  have hC := G.fan_star_hasChain (P := G.msPolyOf Λ) (α := Λ.1.2.2.2.1) (c := Λ.1.1)
    (by dsimp only [msPolyOf]; ring) hD_C.1 hD_C.2.1 hD_C.2.2
  have hA := G.rot.fan_star_hasChain (P := G.msPolyOf Λ ∘ rotIdx)
    (α := -Λ.1.2.2.2.2.1) (c := Λ.1.2.1)
    (by simp only [Function.comp_apply, rotIdx_inner, rotIdx_cornerC, G.rot_base_u]
        dsimp only [msPolyOf]; rw [map_neg]; ring)
    (by simpa only [Function.comp_apply, rotIdx_cornerC, rotIdx_fanC, G.rot_lC] using hD_A.1)
    (fun k hk ↦ by
      simpa only [Function.comp_apply, rotIdx_fanC, G.rot_lC] using hD_A.2.1 k hk)
    (by simpa only [Function.comp_apply, rotIdx_fanC, rotIdx_cornerA, G.rot_lC] using hD_A.2.2)
  have hB := G.rot.rot.fan_star_hasChain (P := G.msPolyOf Λ ∘ rotIdx ∘ rotIdx)
    (α := -Λ.1.2.2.2.2.2) (c := Λ.1.2.2.1)
    (by simp only [Function.comp_apply, rotIdx_inner, rotIdx_cornerC, rotIdx_cornerA, G.rot2_base_u]
        dsimp only [msPolyOf]; rw [map_neg]; ring)
    (by simpa only [Function.comp_apply, rotIdx_cornerC, rotIdx_cornerA, rotIdx_fanC, rotIdx_fanA,
          G.rot2_lC] using hD_B.1)
    (fun k hk ↦ by
      simpa only [Function.comp_apply, rotIdx_fanC, rotIdx_fanA, G.rot2_lC] using hD_B.2.1 k hk)
    (by simpa only [Function.comp_apply, rotIdx_fanC, rotIdx_fanA, rotIdx_cornerA, rotIdx_cornerB,
          G.rot2_lC] using hD_B.2.2)
  have hCA := G.fan_meet_hasChain (P := G.msPolyOf Λ) hD_C.2.2 hD_A.1
  have hAB := G.rot.fan_meet_hasChain (P := G.msPolyOf Λ ∘ rotIdx)
    (by simpa only [Function.comp_apply, rotIdx_fanC, rotIdx_cornerA, G.rot_lC] using hD_A.2.2)
    (by simpa only [Function.comp_apply, rotIdx_cornerA, rotIdx_fanA, G.rot_lA] using hD_B.1)
  have hBC := G.rot.rot.fan_meet_hasChain (P := G.msPolyOf Λ ∘ rotIdx ∘ rotIdx)
    (by simpa only [Function.comp_apply, rotIdx_fanC, rotIdx_fanA, rotIdx_cornerA, rotIdx_cornerB,
          G.rot2_lC] using hD_B.2.2)
    (by simpa only [Function.comp_apply, rotIdx_cornerA, rotIdx_cornerB, rotIdx_fanA, rotIdx_fanB,
          G.rot2_lA] using hD_C.1)
  let Q : Fin 3 → MSTriIdx μ → MSTriIdx μ → Prop :=
    ![fun a b ↦ ∀ x ∈ (G.triangles a).closedSimplex ∩ (G.triangles b).closedSimplex,
        HasChain μ (G.msPolyOf Λ) x a b,
      fun a b ↦ ∀ x ∈ (G.rot.triangles a).closedSimplex ∩ (G.rot.triangles b).closedSimplex,
        HasChain μ (G.msPolyOf Λ ∘ rotIdx) x a b,
      fun a b ↦ ∀ x ∈ (G.rot.rot.triangles a).closedSimplex ∩
        (G.rot.rot.triangles b).closedSimplex, HasChain μ (G.msPolyOf Λ ∘ rotIdx ∘ rotIdx) x a b]
  intro t₁ t₂ x hx
  by_cases heq : t₁ = t₂
  · subst heq; exact ⟨0, ![t₁], rfl, rfl, fun r ↦ Fin.elim0 r⟩
  · refine msTriIdx_pair_of_rot (Q := Q)
      (fun _ _ h y hy ↦ symm_chain (h y ⟨hy.2, hy.1⟩))
      (fun a b h y hy ↦ hasChain_comp (h y (by
        rwa [G.rot_triangles_closedSimplex, G.rot_triangles_closedSimplex])))
      (fun a b h y hy ↦ hasChain_comp (f := rotIdx ∘ rotIdx) (h y (by
        rw [G.rot.rot_triangles_closedSimplex, G.rot.rot_triangles_closedSimplex,
          G.rot_triangles_closedSimplex, G.rot_triangles_closedSimplex]; exact hy)))
      (fun k ↦ by
        fin_cases k
        · exact hC.1
        · exact hA.1
        · exact hB.1)
      (fun k i ↦ by
        fin_cases k
        · exact hC.2.1 i
        · exact hA.2.1 i
        · exact hB.2.1 i)
      (fun k ↦ by
        fin_cases k
        · exact hC.2.2.1
        · exact hA.2.2.1
        · exact hB.2.2.1)
      (fun k i ↦ by
        fin_cases k
        · exact hC.2.2.2.1 i
        · exact hA.2.2.2.1 i
        · exact hB.2.2.2.1 i)
      (fun k i ↦ by
        fin_cases k
        · exact hC.2.2.2.2.1 i
        · exact hA.2.2.2.2.1 i
        · exact hB.2.2.2.2.1 i)
      (fun k i ↦ by
        fin_cases k
        · exact fun y hy ↦ absurd (G.inter_cornerB_fanC i ▸ hy) (Set.notMem_empty y)
        · exact fun y hy ↦ absurd (G.rot.inter_cornerB_fanC i ▸ hy) (Set.notMem_empty y)
        · exact fun y hy ↦ absurd (G.rot.rot.inter_cornerB_fanC i ▸ hy) (Set.notMem_empty y))
      (fun k i j _ ↦ by
        fin_cases k
        · exact hC.2.2.2.2.2 i j
        · exact hA.2.2.2.2.2 i j
        · exact hB.2.2.2.2.2 i j)
      (fun k i j ↦ by
        fin_cases k
        · exact hCA i j
        · exact hAB i j
        · exact hBC i j) heq x hx

private lemma msPolyOf_inj
    {Λ₁ Λ₂ : msConformalitySpace μ G.base.u G.base.v G.base.w G.lC G.lA G.lB}
    (hP : ∀ t, G.msPolyOf Λ₁ t = G.msPolyOf Λ₂ t) : Λ₁ = Λ₂ := by
  have hD_C₁ := G.msPolyOf_diffs_C Λ₁; have hD_C₂ := G.msPolyOf_diffs_C Λ₂
  have hD_A₁ := G.msPolyOf_diffs_A Λ₁; have hD_A₂ := G.msPolyOf_diffs_A Λ₂
  have hD_B₁ := G.msPolyOf_diffs_B Λ₁; have hD_B₂ := G.msPolyOf_diffs_B Λ₂
  have hcu := C_mul_pow_eq_iff (ℓ := G.base.u)
    (line_ne_zero_of_signedArea (by rw [signedArea_cycle]; exact G.base.habc.ne'))
    (neg_inj.mp (hP .cornerC))
  have hcv := C_mul_pow_eq_iff (ℓ := G.base.v)
    (line_ne_zero_of_signedArea (by rw [signedArea_cycle, signedArea_cycle]; exact G.base.habc.ne'))
    (hP .cornerA)
  have hcw := C_mul_pow_eq_iff (ℓ := G.base.w)
    (line_ne_zero_of_signedArea G.base.habc.ne') (hP .cornerB)
  have hc1 := fan_step_eq G.hμ (ℓ := G.lC) .cornerC .cornerA .fanC
    (fun k ↦ by rw [G.lC_def, G.ptC_def]; exact line_ne_zero_of_signedArea (G.hC_ca k)) hP
    hD_C₁.1 hD_C₂.1 hD_C₁.2.1 hD_C₂.2.1 hD_C₁.2.2 hD_C₂.2.2
  have hc2 := fan_step_eq G.hμ (ℓ := G.lA) .cornerA .cornerB .fanA
    (fun k ↦ by rw [G.lA_def, G.ptA_def]; exact line_ne_zero_of_signedArea (G.hA_ab k)) hP
    hD_A₁.1 hD_A₂.1 hD_A₁.2.1 hD_A₂.2.1 hD_A₁.2.2 hD_A₂.2.2
  have hc3 := fan_step_eq G.hμ (ℓ := G.lB) .cornerB .cornerC .fanB
    (fun k ↦ by rw [G.lB_def, G.ptB_def]; exact line_ne_zero_of_signedArea (G.hB_bc k)) hP
    hD_B₁.1 hD_B₂.1 hD_B₁.2.1 hD_B₂.2.1 hD_B₁.2.2 hD_B₂.2.2
  exact Subtype.ext (Prod.ext hc1 (Prod.ext hc2 (Prod.ext hc3 (Prod.ext hcu (Prod.ext hcv hcw)))))

private lemma msPolyOf_surj
    (s : homogeneousPolygonalSplineSpace (fun t ↦ (G.triangles t).closedSimplex) (μ + 1) μ .inner)
    (cP : MSTriIdx μ → MvPolynomial (Fin 2) ℝ) (hcP0 : cP .inner = 0)
    (hcPdeg : ∀ t, cP t ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (μ + 1))
    (hcPs : ∀ t x (hx : x ∈ (G.triangles t).closedSimplex),
      s.1 ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩ = polyEval2 (cP t) x) :
    ∃ Λ : msConformalitySpace μ G.base.u G.base.v G.base.w G.lC G.lA G.lB,
      ∀ t, G.msPolyOf Λ t = cP t := by
  have h_bca : 0 < signedArea G.base.b G.base.c G.base.a := by
    rw [signedArea_cycle]; exact G.base.habc
  have h_cbA : 0 < signedArea G.base.c G.base.b G.base.A := by
    rw [signedArea_cycle]; exact G.base.hAcb
  have h_cab : 0 < signedArea G.base.c G.base.a G.base.b := by
    rw [signedArea_cycle, signedArea_cycle]; exact G.base.habc
  have h_acB : 0 < signedArea G.base.a G.base.c G.base.B := by
    rw [signedArea_cycle]; exact G.base.hBac
  have h_baC : 0 < signedArea G.base.b G.base.a G.base.C := by
    rw [signedArea_cycle]; exact G.base.hCba
  obtain ⟨cu, hcu⟩ := exists_const_cofactor_tri s.2.1 h_bca h_cbA
    (by
      rw [G.triangles_inner]
      exact (mkTriangle_closedSimplex_cycle G.base.habc h_bca).symm.subset)
    (by
      rw [G.triangles_cornerC]
      exact (mkTriangle_closedSimplex_cycle G.base.hAcb h_cbA).symm.subset)
    (hcPdeg .inner) (hcPdeg .cornerC) (hcPs .inner) (hcPs .cornerC)
  obtain ⟨cv, hcv⟩ := exists_const_cofactor_tri_symm s.2.1 h_cab h_acB
    (by
      rw [G.triangles_inner]
      exact (mkTriangle_closedSimplex_cycle2 G.base.habc h_cab).symm.subset)
    (by
      rw [G.triangles_cornerA]
      exact (mkTriangle_closedSimplex_cycle G.base.hBac h_acB).symm.subset)
    (hcPdeg .inner) (hcPdeg .cornerA) (hcPs .inner) (hcPs .cornerA)
  obtain ⟨cw, hcw⟩ := exists_const_cofactor_tri_symm s.2.1 G.base.habc h_baC
    (by rw [G.triangles_inner]; exact Subset.rfl)
    (by
      rw [G.triangles_cornerB]
      exact (mkTriangle_closedSimplex_cycle G.base.hCba h_baC).symm.subset)
    (hcPdeg .inner) (hcPdeg .cornerB) (hcPs .inner) (hcPs .cornerB)
  have hPcC : cP .cornerC = -(MvPolynomial.C cu * affineToMvPoly G.base.u ^ (μ + 1)) := by
    have h' : cP .inner - cP .cornerC = MvPolynomial.C cu * affineToMvPoly G.base.u ^ (μ + 1) :=
      hcu
    linear_combination -h' + hcP0
  have hPcA : cP .cornerA = MvPolynomial.C cv * affineToMvPoly G.base.v ^ (μ + 1) := by
    have h' : cP .cornerA - cP .inner = MvPolynomial.C cv * affineToMvPoly G.base.v ^ (μ + 1) :=
      hcv
    linear_combination h' + hcP0
  have hPcB : cP .cornerB = MvPolynomial.C cw * affineToMvPoly G.base.w ^ (μ + 1) := by
    have h' : cP .cornerB - cP .inner = MvPolynomial.C cw * affineToMvPoly G.base.w ^ (μ + 1) :=
      hcw
    linear_combination h' + hcP0
  obtain ⟨c₁, hc₁F, hc₁S⟩ := G.extract_fan_side s.2.1 cP hcPdeg hcPs G.ptC_zero G.ptC_last
    G.base.hAcb G.base.hBac G.fanC_pos G.triangles_cornerC G.triangles_cornerA G.triangles_fanC
  obtain ⟨c₂, hc₂F, hc₂S⟩ := G.extract_fan_side s.2.1 cP hcPdeg hcPs G.ptA_zero G.ptA_last
    G.base.hBac G.base.hCba G.fanA_pos G.triangles_cornerA G.triangles_cornerB G.triangles_fanA
  obtain ⟨c₃, hc₃F, hc₃S⟩ := G.extract_fan_side s.2.1 cP hcPdeg hcPs G.ptB_zero G.ptB_last
    G.base.hCba G.base.hAcb G.fanB_pos G.triangles_cornerB G.triangles_cornerC G.triangles_fanB
  refine ⟨⟨(c₁, c₂, c₃, cu, cv, cw), by
    rw [mem_msConformalitySpace_iff]
    refine ⟨by simp only [G.lC_def]; linear_combination hc₁S + hPcC - hPcA,
      by simp only [G.lA_def]; linear_combination hc₂S + hPcA - hPcB,
      by simp only [G.lB_def]; linear_combination hc₃S + hPcB - hPcC⟩⟩, fun t ↦ ?_⟩
  cases t with
  | inner => exact hcP0.symm | cornerC => exact hPcC.symm
  | cornerA => exact hPcA.symm | cornerB => exact hPcB.symm
  | fanC i => rw [hc₁F i]; dsimp only [msPolyOf]; simp only [G.lC_def, ← hPcC]
  | fanA j => rw [hc₂F j]; dsimp only [msPolyOf]; simp only [G.lA_def, ← hPcA]
  | fanB r => rw [hc₃F r]; dsimp only [msPolyOf]; simp only [G.lB_def, ← hPcB]

/-- Linear equivalence between the homogeneous $S_{\mu+1}^\mu(\Delta_{MS}^\mu)$ spline space
vanishing on the inner triangle `(a, b, c)` and the degree-`μ + 1` vertex conformality space
`msConformalitySpace μ G.base.u G.base.v G.base.w G.lC G.lA G.lB`. -/
noncomputable def homogeneousEquivMsConformality :
    homogeneousPolygonalSplineSpace (fun t ↦ (G.triangles t).closedSimplex) (μ + 1) μ .inner
      ≃ₗ[ℝ] msConformalitySpace μ G.base.u G.base.v G.base.w G.lC G.lA G.lB :=
  homogeneousSplineEquiv_of_polyMap (fun t ↦ (G.triangles t).openSimplex_nonempty)
    G.msPolyOf (fun _ ↦ rfl)
    (fun _ _ t ↦ by
      cases t with
      | inner => simp [msPolyOf]
      | cornerC | cornerA | cornerB =>
        simp only [msPolyOf, Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; ring
      | fanC _ | fanA _ | fanB _ =>
        simp only [msPolyOf, Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, map_add,
          add_mul, Finset.sum_add_distrib]; ring)
    (fun _ _ t ↦ by
      cases t with
      | inner => simp [msPolyOf]
      | cornerC | cornerA | cornerB =>
        simp only [msPolyOf, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul,
          map_mul]; ring
      | fanC _ | fanA _ | fanB _ =>
        simp only [msPolyOf, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply,
          smul_eq_mul, map_mul, mul_sub, mul_neg, Finset.mul_sum, mul_assoc])
    G.msPolyOf_deg G.msPolyOf_mem_spline (fun _ _ hP ↦ G.msPolyOf_inj hP) G.msPolyOf_surj

/-- **Singularity criterion for $S_{\mu+1}^\mu(\Delta_{MS}^\mu)$ (singular case, all `μ ≥ 1`)**:
the bivariate spline space has elevated dimension `Nat.choose (μ + 3) 2 + 1` if and only if the
product of characteristic ratios `(∏ a) / (∏ b)` across the three inner vertices equals
`(-1) ^ (μ + 1)`. -/
theorem finrank_S_eq_choose_add_one_iff :
    Module.finrank ℝ (bivariateSplineSpace G.triangles (μ + 1) μ) = (μ + 3).choose 2 + 1 ↔
      ((∏ i, G.aC i) / (∏ i, G.bC i)) * ((∏ j, G.aA j) / (∏ j, G.bA j)) *
        ((∏ r, G.aB r) / (∏ r, G.bB r)) = (-1 : ℝ) ^ (μ + 1) := by
  rw [finrank_bivariateSplineSpace_eq_choose_add G.triangles (μ + 1) μ .inner,
    G.homogeneousEquivMsConformality.finrank_eq, show μ + 1 + 2 = μ + 3 by omega]
  have h1 := finrank_msConformalitySpace_eq_one_iff μ G.base.u_c G.base.v_c G.base.w_c G.base.v_a
    G.base.w_a G.base.u_a G.base.w_b G.base.u_b G.base.v_b G.lC_eq G.lA_eq G.lB_eq G.aC_ne_zero
    G.bC_ne_zero G.pairwise_ratio_C G.aA_ne_zero G.bA_ne_zero G.pairwise_ratio_A G.aB_ne_zero
    G.bB_ne_zero G.pairwise_ratio_B
  exact ⟨fun h ↦ h1.mp (by omega), fun h ↦ by have := h1.mpr h; omega⟩

/-- **Generic non-singular dimension of $S_{\mu+1}^\mu(\Delta_{MS}^\mu)$ (all `μ ≥ 1`)**:
the bivariate spline space has dimension `Nat.choose (μ + 3) 2` if and only if the product of
characteristic ratios `(∏ a) / (∏ b)` across the three inner vertices does not equal
`(-1) ^ (μ + 1)`. -/
theorem finrank_S_eq_choose_iff :
    Module.finrank ℝ (bivariateSplineSpace G.triangles (μ + 1) μ) = (μ + 3).choose 2 ↔
      ((∏ i, G.aC i) / (∏ i, G.bC i)) * ((∏ j, G.aA j) / (∏ j, G.bA j)) *
        ((∏ r, G.aB r) / (∏ r, G.bB r)) ≠ (-1 : ℝ) ^ (μ + 1) := by
  rw [finrank_bivariateSplineSpace_eq_choose_add G.triangles (μ + 1) μ .inner,
    G.homogeneousEquivMsConformality.finrank_eq, show μ + 1 + 2 = μ + 3 by omega]
  have h0 := finrank_msConformalitySpace_eq_zero_iff μ G.base.u_c G.base.v_c G.base.w_c G.base.v_a
    G.base.w_a G.base.u_a G.base.w_b G.base.u_b G.base.v_b G.lC_eq G.lA_eq G.lB_eq G.aC_ne_zero
    G.bC_ne_zero G.pairwise_ratio_C G.aA_ne_zero G.bA_ne_zero G.pairwise_ratio_A G.aB_ne_zero
    G.bB_ne_zero G.pairwise_ratio_B
  exact ⟨fun h ↦ h0.mp (by omega), fun h ↦ by have := h0.mpr h; omega⟩

/-- Inverted-ratio form of `finrank_S_eq_choose_add_one_iff` using `(∏ b) / (∏ a)`. -/
theorem finrank_S_eq_choose_add_one_iff_inv :
    Module.finrank ℝ (bivariateSplineSpace G.triangles (μ + 1) μ) = (μ + 3).choose 2 + 1 ↔
      ((∏ i, G.bC i) / (∏ i, G.aC i)) * ((∏ j, G.bA j) / (∏ j, G.aA j)) *
        ((∏ r, G.bB r) / (∏ r, G.aB r)) = (-1 : ℝ) ^ (μ + 1) := by
  refine G.finrank_S_eq_choose_add_one_iff.trans ((inv_inj.symm).trans ?_)
  rw [mul_inv, mul_inv, inv_div, inv_div, inv_div, ← inv_pow, inv_neg, inv_one]

/-- Exact dimension dichotomy: `S_{μ+1}^μ(Δ_{MS}^μ)` always has dimension either
`Nat.choose (μ + 3) 2` or `Nat.choose (μ + 3) 2 + 1`. -/
theorem finrank_S_eq_choose_or_choose_add_one :
    Module.finrank ℝ (bivariateSplineSpace G.triangles (μ + 1) μ) = (μ + 3).choose 2 ∨
      Module.finrank ℝ (bivariateSplineSpace G.triangles (μ + 1) μ) = (μ + 3).choose 2 + 1 := by
  by_cases h : ((∏ i, G.aC i) / (∏ i, G.bC i)) * ((∏ j, G.aA j) / (∏ j, G.bA j)) *
      ((∏ r, G.aB r) / (∏ r, G.bB r)) = (-1 : ℝ) ^ (μ + 1)
  · exact Or.inr (G.finrank_S_eq_choose_add_one_iff.mpr h)
  · exact Or.inl (G.finrank_S_eq_choose_iff.mpr h)

/-- Singularity criterion for $S_3^2(\Delta_{MS}^2)$: dimension `11` iff the product of
characteristic ratios `(∏ a) / (∏ b)` across the three inner vertices equals `-1`. -/
theorem finrank_S32_eq_eleven_iff (G : GeneralizedMorganScottConfig 2) :
    Module.finrank ℝ (bivariateSplineSpace G.triangles 3 2) = 11 ↔
      ((∏ i, G.aC i) / (∏ i, G.bC i)) * ((∏ j, G.aA j) / (∏ j, G.bA j)) *
        ((∏ r, G.aB r) / (∏ r, G.bB r)) = -1 := by
  have h := G.finrank_S_eq_choose_add_one_iff; norm_num only [Nat.choose] at h; exact h

/-- Generic non-singular dimension of $S_3^2(\Delta_{MS}^2)$: dimension `10` iff the product of
characteristic ratios `(∏ a) / (∏ b)` across the three inner vertices is not `-1`. -/
theorem finrank_S32_eq_ten_iff (G : GeneralizedMorganScottConfig 2) :
    Module.finrank ℝ (bivariateSplineSpace G.triangles 3 2) = 10 ↔
      ((∏ i, G.aC i) / (∏ i, G.bC i)) * ((∏ j, G.aA j) / (∏ j, G.bA j)) *
        ((∏ r, G.aB r) / (∏ r, G.bB r)) ≠ -1 := by
  have h := G.finrank_S_eq_choose_iff; norm_num only [Nat.choose] at h; exact h

private def t01 : Fin 2 → ℝ := ![0, 1]

private lemma strictMono_t01 : StrictMono t01 := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [t01]

private lemma ofMS_gen (P : Pt → Prop) {p q : Pt} (hp : P p) (hq : P q) (i : Fin 2) :
    P ((1 - t01 i) • p + t01 i • q) := by
  fin_cases i <;> simp [t01, hp, hq]

/-- Canonical `μ = 1` generalized Morgan-Scott configuration induced by a classical
`MorganScottConfig` with unsubdivided outer edges `t = ![0, 1]`. -/
noncomputable def ofMorganScott (Δ : MorganScottConfig) :
    GeneralizedMorganScottConfig 1 where
  hμ := le_rfl; base := Δ; tC := t01; tA := t01; tB := t01
  htC_zero := rfl; htC_last := rfl; htC_mono := strictMono_t01
  htA_zero := rfl; htA_last := rfl; htA_mono := strictMono_t01
  htB_zero := rfl; htB_last := rfl; htB_mono := strictMono_t01
  hC_ca := ofMS_gen (fun p ↦ signedArea Δ.c p Δ.a ≠ 0) Δ.hcAa
    (by rw [signedArea_cycle, signedArea_cycle]; exact Δ.hBac.ne')
  hC_bc := ofMS_gen (fun p ↦ signedArea Δ.c p Δ.b ≠ 0)
    (by rw [signedArea_swap_left]; exact neg_ne_zero.mpr Δ.hAcb.ne') Δ.hcBb
  hA_ab := ofMS_gen (fun p ↦ signedArea Δ.a p Δ.b ≠ 0) Δ.haBb
    (by rw [signedArea_cycle, signedArea_cycle]; exact Δ.hCba.ne')
  hA_ca := ofMS_gen (fun p ↦ signedArea Δ.a p Δ.c ≠ 0)
    (by rw [signedArea_swap_left]; exact neg_ne_zero.mpr Δ.hBac.ne') Δ.haCc
  hB_bc := ofMS_gen (fun p ↦ signedArea Δ.b p Δ.c ≠ 0) Δ.hbCc
    (by rw [signedArea_cycle, signedArea_cycle]; exact Δ.hAcb.ne')
  hB_ab := ofMS_gen (fun p ↦ signedArea Δ.b p Δ.a ≠ 0)
    (by rw [signedArea_swap_left]; exact neg_ne_zero.mpr Δ.hCba.ne') Δ.hbAa

/-- The underlying `MorganScottConfig` of `ofMorganScott Δ` is `Δ`. -/
@[simp] theorem ofMorganScott_base (Δ : MorganScottConfig) :
    (ofMorganScott Δ).base = Δ := by rfl

end GeneralizedMorganScottConfig

end CofactorIsomorphism

/-! ### 2. Classical Morgan-Scott $S_2^1(\Delta_{MS})$ Singularity Dichotomy -/

section ClassicalMorganScott

namespace MorganScottConfig

private noncomputable def homogeneousSplineEquivOfCellEq {α β : Type*} (e : α ≃ β)
    {K₁ : α → Set Pt} {K₂ : β → Set Pt} {k μ : ℕ} {t₀ : α} {s₀ : β}
    (ht₀ : e t₀ = s₀) (hK : ∀ a, K₁ a = K₂ (e a)) :
    homogeneousPolygonalSplineSpace K₁ k μ t₀ ≃ₗ[ℝ]
      homogeneousPolygonalSplineSpace K₂ k μ s₀ := by
  have hKeq : K₁ = K₂ ∘ e := funext hK; subst hKeq ht₀
  have hdom : cellDomain (K₂ ∘ e) = cellDomain K₂ := by
    ext x; simp only [mem_cellDomain_iff, Function.comp_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨e.symm b, by simpa using hb⟩⟩
  exact
    { toFun := fun s ↦ ⟨fun x ↦ s.1 ⟨x.1, hdom.symm ▸ x.2⟩,
        ⟨⟨fun b ↦ by obtain ⟨p, hp, heq⟩ := s.2.1.1 (e.symm b)
                     exact ⟨p, hp, fun x hx ↦ heq x (by simpa using hx)⟩,
          by obtain ⟨F, hF, hFc⟩ := s.2.1.2
             exact ⟨F, fun x ↦ hF ⟨x.1, hdom.symm ▸ x.2⟩, hdom ▸ hFc⟩⟩,
         fun x hx ↦ s.2.2 x hx⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun s ↦ ⟨fun x ↦ s.1 ⟨x.1, hdom ▸ x.2⟩,
        ⟨⟨fun a ↦ by obtain ⟨p, hp, heq⟩ := s.2.1.1 (e a); exact ⟨p, hp, fun x hx ↦ heq x hx⟩,
          by obtain ⟨F, hF, hFc⟩ := s.2.1.2
             exact ⟨F, fun x ↦ hF ⟨x.1, hdom ▸ x.2⟩, hdom.symm ▸ hFc⟩⟩,
         fun x hx ↦ s.2.2 x hx⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma ofMorganScott_rays (Δ : MorganScottConfig) :
    let G := GeneralizedMorganScottConfig.ofMorganScott Δ
    G.lC = ![Δ.l₁, Δ.l₂] ∧ G.lA = ![Δ.l₃, Δ.l₄] ∧ G.lB = ![Δ.l₅, Δ.l₆] := by
  intro G
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_, funext fun r ↦ ?_⟩
  · fin_cases i
    · change G.lC 0 = Δ.l₁; rw [G.lC_def, G.ptC_zero]; rfl
    · change G.lC (Fin.last 1) = Δ.l₂; rw [G.lC_def, G.ptC_last]; rfl
  · fin_cases j
    · change G.lA 0 = Δ.l₃; rw [G.lA_def, G.ptA_zero]; rfl
    · change G.lA (Fin.last 1) = Δ.l₄; rw [G.lA_def, G.ptA_last]; rfl
  · fin_cases r
    · change G.lB 0 = Δ.l₅; rw [G.lB_def, G.ptB_zero]; rfl
    · change G.lB (Fin.last 1) = Δ.l₆; rw [G.lB_def, G.ptB_last]; rfl

/-- Linear equivalence between the homogeneous $S_2^1(\Delta_{MS})$ spline space vanishing on the
central triangle `(a, b, c)` and the $\mu = 1$ Morgan-Scott conformality space on
`(u, v, w; ![l₁, l₂], ![l₃, l₄], ![l₅, l₆])`. -/
noncomputable def homogeneousEquivMsConformality (Δ : MorganScottConfig) :
    homogeneousPolygonalSplineSpace (fun t ↦ (Δ.triangles t).closedSimplex) 2 1 0 ≃ₗ[ℝ]
      msConformalitySpace 1 Δ.u Δ.v Δ.w ![Δ.l₁, Δ.l₂] ![Δ.l₃, Δ.l₄] ![Δ.l₅, Δ.l₆] := by
  let G := GeneralizedMorganScottConfig.ofMorganScott Δ
  let e : Fin 7 ≃ MSTriIdx 1 := (MSTriIdx.equivFin 1).symm
  have he0 : e 0 = .inner := (Equiv.symm_apply_eq _).mpr (by simp)
  have he1 : e 1 = .cornerC := (Equiv.symm_apply_eq _).mpr (by simp)
  have he2 : e 2 = .cornerA := (Equiv.symm_apply_eq _).mpr (by simp)
  have he3 : e 3 = .cornerB := (Equiv.symm_apply_eq _).mpr (by simp)
  have he4 : e 4 = .fanC 0 := (Equiv.symm_apply_eq _).mpr (by simp)
  have he5 : e 5 = .fanA 0 := (Equiv.symm_apply_eq _).mpr (by simp)
  have he6 : e 6 = .fanB 0 := (Equiv.symm_apply_eq _).mpr (by simp)
  have hK : ∀ t : Fin 7, (Δ.triangles t).closedSimplex = (G.triangles (e t)).closedSimplex := by
    intro t; fin_cases t
    · change (Δ.triangles 0).closedSimplex = (G.triangles (e 0)).closedSimplex
      rw [he0, G.triangles_inner]; rfl
    · change (Δ.triangles 1).closedSimplex = (G.triangles (e 1)).closedSimplex
      rw [he1, G.triangles_cornerC]; rfl
    · change (Δ.triangles 2).closedSimplex = (G.triangles (e 2)).closedSimplex
      rw [he2, G.triangles_cornerA]; rfl
    · change (Δ.triangles 3).closedSimplex = (G.triangles (e 3)).closedSimplex
      rw [he3, G.triangles_cornerB]; rfl
    · change (Δ.triangles 4).closedSimplex = (G.triangles (e 4)).closedSimplex
      rw [he4, G.triangles_fanC]; ext x; rw [mem_closedSimplex_mkTriangle_iff]
      have h0 : G.ptC (0 : Fin 1).castSucc = Δ.A := G.ptC_zero
      have h1 : G.ptC (0 : Fin 1).succ = Δ.B := G.ptC_last
      rw [h0, h1]; exact mem_closedSimplex_mkTriangle_iff Δ.hABc
    · change (Δ.triangles 5).closedSimplex = (G.triangles (e 5)).closedSimplex
      rw [he5, G.triangles_fanA]; ext x; rw [mem_closedSimplex_mkTriangle_iff]
      have h0 : G.ptA (0 : Fin 1).castSucc = Δ.B := G.ptA_zero
      have h1 : G.ptA (0 : Fin 1).succ = Δ.C := G.ptA_last
      rw [h0, h1]; exact mem_closedSimplex_mkTriangle_iff Δ.hBCa
    · change (Δ.triangles 6).closedSimplex = (G.triangles (e 6)).closedSimplex
      rw [he6, G.triangles_fanB]; ext x; rw [mem_closedSimplex_mkTriangle_iff]
      have h0 : G.ptB (0 : Fin 1).castSucc = Δ.C := G.ptB_zero
      have h1 : G.ptB (0 : Fin 1).succ = Δ.A := G.ptB_last
      rw [h0, h1]; exact mem_closedSimplex_mkTriangle_iff Δ.hCAb
  obtain ⟨hlC, hlA, hlB⟩ := Δ.ofMorganScott_rays
  exact (homogeneousSplineEquivOfCellEq e
    (K₂ := fun t ↦ (G.triangles t).closedSimplex) he0 hK).trans
    (G.homogeneousEquivMsConformality.trans (LinearEquiv.ofEq _ _ (by
      rw [hlC, hlA, hlB, GeneralizedMorganScottConfig.ofMorganScott_base])))

private lemma ofMorganScott_ratio_eq (Δ : MorganScottConfig) :
    let G := GeneralizedMorganScottConfig.ofMorganScott Δ
    ((∏ i, G.bC i) / (∏ i, G.aC i)) * ((∏ j, G.bA j) / (∏ j, G.aA j)) *
      ((∏ r, G.bB r) / (∏ r, G.aB r)) =
    ((Δ.b₁ * Δ.b₂) / (Δ.a₁ * Δ.a₂)) * ((Δ.b₃ * Δ.b₄) / (Δ.a₃ * Δ.a₄)) *
      ((Δ.b₅ * Δ.b₆) / (Δ.a₅ * Δ.a₆)) := by
  intro G
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, G.aC_def, G.bC_def, G.aA_def,
    G.bA_def, G.aB_def, G.bB_def, Fin.succ_zero_eq_one]
  have hC0 : G.ptC 0 = Δ.A := G.ptC_zero; have hC1 : G.ptC (1 : Fin 2) = Δ.B := G.ptC_last
  have hA0 : G.ptA 0 = Δ.B := G.ptA_zero; have hA1 : G.ptA (1 : Fin 2) = Δ.C := G.ptA_last
  have hB0 : G.ptB 0 = Δ.C := G.ptB_zero; have hB1 : G.ptB (1 : Fin 2) = Δ.A := G.ptB_last
  rw [hC0, hC1, hA0, hA1, hB0, hB1, Δ.a₁_def, Δ.b₁_def, Δ.a₂_def, Δ.b₂_def, Δ.a₃_def, Δ.b₃_def,
    Δ.a₄_def, Δ.b₄_def, Δ.a₅_def, Δ.b₅_def, Δ.a₆_def, Δ.b₆_def]; rfl

private lemma finrank_S21_eq_ofMorganScott (Δ : MorganScottConfig) :
    Module.finrank ℝ (bivariateSplineSpace Δ.triangles 2 1) =
      Module.finrank ℝ (bivariateSplineSpace
        (GeneralizedMorganScottConfig.ofMorganScott Δ).triangles 2 1) := by
  let G := GeneralizedMorganScottConfig.ofMorganScott Δ
  obtain ⟨hlC, hlA, hlB⟩ := Δ.ofMorganScott_rays
  rw [finrank_bivariateSplineSpace_eq_choose_add Δ.triangles 2 1 0,
    finrank_bivariateSplineSpace_eq_choose_add G.triangles 2 1 .inner,
    Δ.homogeneousEquivMsConformality.finrank_eq,
    G.homogeneousEquivMsConformality.finrank_eq, hlC, hlA, hlB,
    GeneralizedMorganScottConfig.ofMorganScott_base]

/-- **Morgan-Scott $S_2^1(\Delta_{MS})$ singularity criterion**: the spline space has singular
dimension `7` if and only if
`((b₁ * b₂) / (a₁ * a₂)) * ((b₃ * b₄) / (a₃ * a₄)) * ((b₅ * b₆) / (a₅ * a₆)) = 1`. -/
theorem finrank_S21_eq_seven_iff (Δ : MorganScottConfig) :
    Module.finrank ℝ (bivariateSplineSpace Δ.triangles 2 1) = 7 ↔
      ((Δ.b₁ * Δ.b₂) / (Δ.a₁ * Δ.a₂)) * ((Δ.b₃ * Δ.b₄) / (Δ.a₃ * Δ.a₄)) *
        ((Δ.b₅ * Δ.b₆) / (Δ.a₅ * Δ.a₆)) = 1 := by
  rw [Δ.finrank_S21_eq_ofMorganScott, ← Δ.ofMorganScott_ratio_eq]
  have h := (GeneralizedMorganScottConfig.ofMorganScott Δ).finrank_S_eq_choose_add_one_iff_inv
  norm_num only [Nat.choose] at h; exact h

/-- **Generic non-singular dimension of $S_2^1(\Delta_{MS})$**: the spline space has dimension `6`
if and only if
`((b₁ * b₂) / (a₁ * a₂)) * ((b₃ * b₄) / (a₃ * a₄)) * ((b₅ * b₆) / (a₅ * a₆)) ≠ 1`. -/
theorem finrank_S21_eq_six_iff (Δ : MorganScottConfig) :
    Module.finrank ℝ (bivariateSplineSpace Δ.triangles 2 1) = 6 ↔
      ((Δ.b₁ * Δ.b₂) / (Δ.a₁ * Δ.a₂)) * ((Δ.b₃ * Δ.b₄) / (Δ.a₃ * Δ.a₄)) *
        ((Δ.b₅ * Δ.b₆) / (Δ.a₅ * Δ.a₆)) ≠ 1 := by
  rw [Δ.finrank_S21_eq_ofMorganScott, ← Δ.ofMorganScott_ratio_eq]
  let G := GeneralizedMorganScottConfig.ofMorganScott Δ
  have h0 := G.finrank_S_eq_choose_iff; norm_num only [Nat.choose] at h0
  refine h0.trans (not_congr ((inv_inj.symm).trans ?_))
  rw [mul_inv, mul_inv, inv_div, inv_div, inv_div, inv_one]

/-- Exact dimension dichotomy for the classical Morgan-Scott spline space $S_2^1(\Delta_{MS})$: its
dimension is always either `6` or `7`. -/
theorem finrank_S21_eq_six_or_seven (Δ : MorganScottConfig) :
    Module.finrank ℝ (bivariateSplineSpace Δ.triangles 2 1) = 6 ∨
      Module.finrank ℝ (bivariateSplineSpace Δ.triangles 2 1) = 7 := by
  by_cases h : ((Δ.b₁ * Δ.b₂) / (Δ.a₁ * Δ.a₂)) * ((Δ.b₃ * Δ.b₄) / (Δ.a₃ * Δ.a₄)) *
      ((Δ.b₅ * Δ.b₆) / (Δ.a₅ * Δ.a₆)) = 1
  · exact Or.inr (Δ.finrank_S21_eq_seven_iff.mpr h)
  · exact Or.inl (Δ.finrank_S21_eq_six_iff.mpr h)

end MorganScottConfig

end ClassicalMorganScott

/-! ### 3. Concrete Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

private noncomputable def mkPt (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

private lemma signedArea_mkPt (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    signedArea (mkPt x₁ y₁) (mkPt x₂ y₂) (mkPt x₃ y₃) =
      ((x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁)) / 2 := by
  rw [signedArea_def]; rfl

private lemma convex_mkPt (t x₁ y₁ x₂ y₂ : ℝ) :
    (1 - t) • mkPt x₁ y₁ + t • mkPt x₂ y₂ =
      mkPt ((1 - t) * x₁ + t * x₂) ((1 - t) * y₁ + t * y₂) := by
  ext i; fin_cases i <;> rfl

private lemma sa_pos {x₁ y₁ x₂ y₂ x₃ y₃ : ℝ}
    (h : 0 < (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁)) :
    0 < signedArea (mkPt x₁ y₁) (mkPt x₂ y₂) (mkPt x₃ y₃) := by
  rw [signedArea_mkPt]; linarith

private lemma sa_ne {x₁ y₁ x₂ y₂ x₃ y₃ : ℝ}
    (h : (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁) ≠ 0) :
    signedArea (mkPt x₁ y₁) (mkPt x₂ y₂) (mkPt x₃ y₃) ≠ 0 := by
  rw [signedArea_mkPt]; exact div_ne_zero h two_ne_zero

/-- Symmetric rational-coordinate Morgan-Scott configuration with outer triangle
`((0, 0), (6, 0), (0, 6))` and inner triangle `((5/2, 5/2), (1, 5/2), (5/2, 1))`, singular for
$S_2^1(\Delta_{MS})$ (`finrank = 7`) and non-singular for the 4-cell $S_1^0$ partition
(`finrank = 3`). -/
noncomputable def symmetricMorganScott : MorganScottConfig :=
  ⟨mkPt 0 0, mkPt 6 0, mkPt 0 6, mkPt (5 / 2) (5 / 2), mkPt 1 (5 / 2), mkPt (5 / 2) 1,
    sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num),
    sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num),
    sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num),
    sa_pos (by norm_num), sa_pos (by norm_num), sa_ne (by norm_num), sa_ne (by norm_num),
    sa_ne (by norm_num), sa_ne (by norm_num), sa_ne (by norm_num), sa_ne (by norm_num)⟩

/-- `symmetricMorganScott` achieves the singular dimension `7` for $S_2^1(\Delta_{MS})$. -/
theorem finrank_symmetricMorganScott_S21 :
    Module.finrank ℝ (bivariateSplineSpace symmetricMorganScott.triangles 2 1) = 7 := by
  rw [MorganScottConfig.finrank_S21_eq_seven_iff]
  simp only [MorganScottConfig.a₁_def, MorganScottConfig.b₁_def, MorganScottConfig.a₂_def,
    MorganScottConfig.b₂_def, MorganScottConfig.a₃_def, MorganScottConfig.b₃_def,
    MorganScottConfig.a₄_def, MorganScottConfig.b₄_def, MorganScottConfig.a₅_def,
    MorganScottConfig.b₅_def, MorganScottConfig.a₆_def, MorganScottConfig.b₆_def,
    symmetricMorganScott, signedArea_mkPt]; norm_num

/-- `symmetricMorganScott` achieves the generic non-singular dimension `3` on its 4-cell $S_1^0$
partition. -/
theorem finrank_symmetricMorganScott_fourCells_S10 :
    Module.finrank ℝ (polygonalSplineSpace symmetricMorganScott.fourCells 1 0) = 3 := by
  rw [MorganScottConfig.finrank_fourCells_S10_eq_three_iff]
  simp only [MorganScottConfig.a₁_def, MorganScottConfig.b₁_def, MorganScottConfig.a₃_def,
    MorganScottConfig.b₃_def, MorganScottConfig.a₅_def, MorganScottConfig.b₅_def,
    symmetricMorganScott, signedArea_mkPt]; norm_num

/-- Perturbed rational-coordinate Morgan-Scott configuration (`c = (2, 1)`), non-singular for
$S_2^1(\Delta_{MS})$ (`finrank = 6`). -/
noncomputable def nonsingularMorganScott : MorganScottConfig :=
  ⟨mkPt 0 0, mkPt 6 0, mkPt 0 6, mkPt (5 / 2) (5 / 2), mkPt 1 (5 / 2), mkPt 2 1,
    sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num),
    sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num),
    sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num),
    sa_pos (by norm_num), sa_pos (by norm_num), sa_ne (by norm_num), sa_ne (by norm_num),
    sa_ne (by norm_num), sa_ne (by norm_num), sa_ne (by norm_num), sa_ne (by norm_num)⟩

/-- `nonsingularMorganScott` achieves the generic non-singular dimension `6` for
$S_2^1(\Delta_{MS})$. -/
theorem finrank_nonsingularMorganScott_S21 :
    Module.finrank ℝ (bivariateSplineSpace nonsingularMorganScott.triangles 2 1) = 6 := by
  rw [MorganScottConfig.finrank_S21_eq_six_iff]
  simp only [MorganScottConfig.a₁_def, MorganScottConfig.b₁_def, MorganScottConfig.a₂_def,
    MorganScottConfig.b₂_def, MorganScottConfig.a₃_def, MorganScottConfig.b₃_def,
    MorganScottConfig.a₄_def, MorganScottConfig.b₄_def, MorganScottConfig.a₅_def,
    MorganScottConfig.b₅_def, MorganScottConfig.a₆_def, MorganScottConfig.b₆_def,
    nonsingularMorganScott, signedArea_mkPt]; norm_num

/-- Rational-coordinate Morgan-Scott configuration (`a = (4, 1), b = (1, 4), c = (1, 1)`) whose
4-cell $S_1^0$ partition is singular (`finrank = 4`, with `b₁/a₁ = b₃/a₃ = b₅/a₅ = -1`). -/
noncomputable def singularFourCellsMorganScott : MorganScottConfig :=
  ⟨mkPt 0 0, mkPt 6 0, mkPt 0 6, mkPt 4 1, mkPt 1 4, mkPt 1 1,
    sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num),
    sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num),
    sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num), sa_pos (by norm_num),
    sa_pos (by norm_num), sa_pos (by norm_num), sa_ne (by norm_num), sa_ne (by norm_num),
    sa_ne (by norm_num), sa_ne (by norm_num), sa_ne (by norm_num), sa_ne (by norm_num)⟩

/-- `singularFourCellsMorganScott` achieves the singular dimension `4` on its 4-cell $S_1^0$
partition. -/
theorem finrank_singularFourCellsMorganScott_S10 :
    Module.finrank ℝ (polygonalSplineSpace singularFourCellsMorganScott.fourCells 1 0) = 4 := by
  rw [MorganScottConfig.finrank_fourCells_S10_eq_four_iff]
  simp only [MorganScottConfig.a₁_def, MorganScottConfig.b₁_def, MorganScottConfig.a₃_def,
    MorganScottConfig.b₃_def, MorganScottConfig.a₅_def, MorganScottConfig.b₅_def,
    singularFourCellsMorganScott, signedArea_mkPt]; norm_num

private lemma strictMono_fin3 {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    StrictMono (![0, r, 1] : Fin 3 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [zero_lt_one]

private lemma ms2_side_ne {r x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ : ℝ}
    (h0 : (x₁ - x₀) * (y₃ - y₀) - (y₁ - y₀) * (x₃ - x₀) ≠ 0)
    (hm : ((1 - r) * x₁ + r * x₂ - x₀) * (y₃ - y₀) -
      ((1 - r) * y₁ + r * y₂ - y₀) * (x₃ - x₀) ≠ 0)
    (h1 : (x₂ - x₀) * (y₃ - y₀) - (y₂ - y₀) * (x₃ - x₀) ≠ 0) (i : Fin 3) :
    signedArea (mkPt x₀ y₀)
      ((1 - ![0, r, 1] i) • mkPt x₁ y₁ + ![0, r, 1] i • mkPt x₂ y₂) (mkPt x₃ y₃) ≠ 0 := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, convex_mkPt, signedArea_mkPt]
  · exact div_ne_zero (by simpa only [sub_zero, one_mul, zero_mul, add_zero] using h0) two_ne_zero
  · exact div_ne_zero hm two_ne_zero
  · exact div_ne_zero (by simpa only [sub_self, zero_mul, one_mul, zero_add] using h1) two_ne_zero

/-- Symmetric rational-coordinate generalized Morgan-Scott configuration $\Delta_{MS}^2$ on
`symmetricMorganScott` with midpoint edge subdivisions `t = ![0, 1/2, 1]`, singular for
$S_3^2(\Delta_{MS}^2)$ (`finrank = 11`). -/
noncomputable def symmetricMS2 : GeneralizedMorganScottConfig 2 :=
  ⟨by omega, symmetricMorganScott, ![0, 1 / 2, 1], ![0, 1 / 2, 1], ![0, 1 / 2, 1],
    rfl, rfl, strictMono_fin3 (by norm_num) (by norm_num),
    rfl, rfl, strictMono_fin3 (by norm_num) (by norm_num),
    rfl, rfl, strictMono_fin3 (by norm_num) (by norm_num),
    ms2_side_ne (by norm_num) (by norm_num) (by norm_num),
    ms2_side_ne (by norm_num) (by norm_num) (by norm_num),
    ms2_side_ne (by norm_num) (by norm_num) (by norm_num),
    ms2_side_ne (by norm_num) (by norm_num) (by norm_num),
    ms2_side_ne (by norm_num) (by norm_num) (by norm_num),
    ms2_side_ne (by norm_num) (by norm_num) (by norm_num)⟩

/-- `symmetricMS2` achieves the singular dimension `11` for $S_3^2(\Delta_{MS}^2)$. -/
theorem finrank_symmetricMS2_S32 :
    Module.finrank ℝ (bivariateSplineSpace symmetricMS2.triangles 3 2) = 11 := by
  rw [GeneralizedMorganScottConfig.finrank_S32_eq_eleven_iff]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, GeneralizedMorganScottConfig.aC_def,
    GeneralizedMorganScottConfig.bC_def, GeneralizedMorganScottConfig.aA_def,
    GeneralizedMorganScottConfig.bA_def, GeneralizedMorganScottConfig.aB_def,
    GeneralizedMorganScottConfig.bB_def, GeneralizedMorganScottConfig.ptC_def,
    GeneralizedMorganScottConfig.ptA_def, GeneralizedMorganScottConfig.ptB_def, symmetricMS2,
    symmetricMorganScott, Matrix.cons_val_zero, Matrix.cons_val_succ, convex_mkPt, signedArea_mkPt]
  norm_num

/-- Non-singular rational-coordinate generalized Morgan-Scott configuration $\Delta_{MS}^2$ on
`symmetricMorganScott` with `tC = ![0, 1/3, 1]` and `tA = tB = ![0, 1/2, 1]` (`finrank = 10`). -/
noncomputable def nonsingularMS2 : GeneralizedMorganScottConfig 2 :=
  ⟨by omega, symmetricMorganScott, ![0, 1 / 3, 1], ![0, 1 / 2, 1], ![0, 1 / 2, 1],
    rfl, rfl, strictMono_fin3 (by norm_num) (by norm_num),
    rfl, rfl, strictMono_fin3 (by norm_num) (by norm_num),
    rfl, rfl, strictMono_fin3 (by norm_num) (by norm_num),
    ms2_side_ne (by norm_num) (by norm_num) (by norm_num),
    ms2_side_ne (by norm_num) (by norm_num) (by norm_num),
    symmetricMS2.hA_ab, symmetricMS2.hA_ca, symmetricMS2.hB_bc, symmetricMS2.hB_ab⟩

/-- `nonsingularMS2` achieves the generic non-singular dimension `10` for
$S_3^2(\Delta_{MS}^2)$. -/
theorem finrank_nonsingularMS2_S32 :
    Module.finrank ℝ (bivariateSplineSpace nonsingularMS2.triangles 3 2) = 10 := by
  rw [GeneralizedMorganScottConfig.finrank_S32_eq_ten_iff]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, GeneralizedMorganScottConfig.aC_def,
    GeneralizedMorganScottConfig.bC_def, GeneralizedMorganScottConfig.aA_def,
    GeneralizedMorganScottConfig.bA_def, GeneralizedMorganScottConfig.aB_def,
    GeneralizedMorganScottConfig.bB_def, GeneralizedMorganScottConfig.ptC_def,
    GeneralizedMorganScottConfig.ptA_def, GeneralizedMorganScottConfig.ptB_def, nonsingularMS2,
    symmetricMorganScott, Matrix.cons_val_zero, Matrix.cons_val_succ, convex_mkPt, signedArea_mkPt]
  norm_num

end Witnesses

end Papers.arxiv_1201_1344
