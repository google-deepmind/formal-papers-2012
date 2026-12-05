module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Bagheri Gh., Diane Donovan, E. S.
   Mahmoodian, "On the existence of 3-way k-homogeneous Latin trades", arXiv:1207.1969,
   https://arxiv.org/abs/1207.1969v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.LatinTrade

import Papers.arxiv_1207_1969.NonExistenceSetup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Non-Existence of `(3, 4, 6)` and `(3, 4, 7)` Homogeneous Latin Trades

Formalization of the non-existence proofs in Section 3.1 of Bagheri Gh., Donovan, and Mahmoodian,
*On the existence of 3-way k-homogeneous Latin trades* (`arXiv:1207.1969v1`), establishing
`¬ ExistsHomogeneousLatinTrade 3 4 6` and `¬ ExistsHomogeneousLatinTrade 3 4 7` under standard Lean
axioms.

## Main declarations

- `not_exists_trade_three_four_six`: non-existence of a `(3, 4, 6)` homogeneous Latin trade.
- `not_exists_trade_three_four_seven`: non-existence of a `(3, 4, 7)` homogeneous Latin trade.

## Source correspondence

In `main.tex` (`arXiv:1207.1969v1`, Section 3.1):
- Proposition 2 (`\label{(3,4,6)}`, lines 503–641): `not_exists_trade_three_four_six`.
- Proposition 3 (`\label{(3,4,7)}`, lines 643–806): `not_exists_trade_three_four_seven` (proved
  combinatorially without computer search across both `t = 0` and `t = 1` filled cells on the
  missing-symbol transversal).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1207_1969

open LatinTrade

/-- There is no `3`-way `4`-homogeneous Latin trade of order `6`. -/
theorem not_exists_trade_three_four_six : ¬ ExistsHomogeneousLatinTrade 3 4 6 := by
  classical
  rintro ⟨T₀, hT₀⟩; obtain ⟨T, hT, h0⟩ := exists_normalized_three_four hT₀
  obtain ⟨hblock1, hblock2, hblock3⟩ := norm_block_counting hT h0
  have ht0 : ((idxLt4 6).filter fun i ↦ (T 0 i i).isSome).card = 0 := by omega
  have hsum_le := (sum_le_mul_card ((Finset.univ : Finset (Fin 6)).erase 0)
    (fun u ↦ ((idxLt4 6).filter fun i ↦ u ∈ partialRowSymbolFinset (T 0) i).card) 2 fun u hu ↦
      norm_row_sym_count_le_two hT h0 (norm_diag_empty_of_card_zero ht0)
        (fun _ hj ↦ norm_col_ge_le2 hT (by omega) (by omega) hj)
        (Finset.mem_erase.mp hu).1).trans_eq
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
  have hsum_eq := norm_sum_row_counts hT h0; omega

private lemma seven_t1_row_bound {T : Trade 7} (hT : IsHomogeneousLatinTrade 4 T)
    (h0 : NormZeros T) {i₀ : Fin 7} (hi₀ : i₀.val < 4) (hdiag : (T 0 i₀ i₀).isSome) :
    (partialRowSymbolFinset (T 0) i₀).erase 0 ⊆ partialColSymbolFinset (T 0) i₀ ∧
    ∀ a ∈ (partialRowSymbolFinset (T 0) i₀).erase 0,
      3 ≤ ((idxLt4 7).filter fun j ↦ a ∈ partialColSymbolFinset (T 0) j).card := by
  classical
  have hrow_lt : ∀ j : Fin 7, (T 0 i₀ j).isSome → j.val < 4 := fun j hj ↦ by
    have hS_eq : idxLt4 7 = Finset.univ.filter fun c : Fin 7 ↦ (T 0 i₀ c).isSome :=
      Finset.eq_of_subset_of_card_le (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        if heq : c = i₀ then heq ▸ hdiag else norm_offDiag_isSome hT h0 hi₀
          (Finset.mem_filter.mp hc).2 (Ne.symm heq)⟩)
        (by rw [card_idxLt4 (by omega), hT.row_card 0 i₀])
    have hj_m : j ∈ idxLt4 7 := by rw [hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    exact (Finset.mem_filter.mp hj_m).2
  refine ⟨(norm_cell_no_zero_covers_row hT h0 hi₀ hdiag
      fun r hr ↦ ((h0 i₀ i₀).mp ⟨r, hr⟩).2.2 rfl).1, fun a ha ↦ ?_⟩
  obtain ⟨jCol, hjCol_inj, hjCol_spec, _⟩ := norm_row_sym_cols hT (Finset.mem_of_mem_erase ha)
  exact (by rw [Finset.card_image_of_injective _ hjCol_inj, Finset.card_fin] :
    3 = (Finset.univ.image jCol).card).trans_le (Finset.card_le_card fun j hj ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
      have hj_lt := hrow_lt _ ((hT.isLatinTrade.isSome_iff r 0 i₀ _).mp
        (Option.isSome_iff_exists.mpr ⟨a, hjCol_spec r⟩))
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt⟩, mem_colSym_of_eq hT (hjCol_spec r)⟩)

private lemma seven_t1_contra {T : Trade 7} (hT : IsHomogeneousLatinTrade 4 T)
    (h0 : NormZeros T) (ht1 : ((idxLt4 7).filter fun i ↦ (T 0 i i).isSome).card = 1) : False := by
  classical
  let R := partialRowSymbolFinset (T 0); let C := partialColSymbolFinset (T 0)
  obtain ⟨i₀, hi₀_mem⟩ := Finset.card_eq_one.mp ht1
  have hi₀_in := Finset.mem_filter.mp (hi₀_mem ▸ Finset.mem_singleton_self i₀)
  have hi₀_lt : i₀.val < 4 := (Finset.mem_filter.mp hi₀_in.1).2
  have hdiag_other : ∀ i ∈ (idxLt4 7).erase i₀, ¬ (T 0 i i).isSome := fun i hi hsome ↦ by
    have him : i ∈ (idxLt4 7).filter fun i ↦ (T 0 i i).isSome :=
      Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hi, hsome⟩
    rw [hi₀_mem, Finset.mem_singleton] at him; exact (Finset.mem_erase.mp hi).1 him
  let A : Finset (Fin 7) := (R i₀).erase 0; let B : Finset (Fin 7) := Finset.univ \ R i₀
  have hA_card : A.card = 3 := norm_card_row_erase_zero hT h0 hi₀_lt
  have hB_card : B.card = 3 := by
    have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (R i₀))
    rw [Finset.card_fin, card_partialRowSymbolFinset (hT.isLatinTrade.isPartialLatinSquare 0) i₀,
      hT.row_card 0 i₀] at hsub; dsimp only [B]; omega
  obtain ⟨hAC_sub, hA_cols⟩ := seven_t1_row_bound hT h0 hi₀_lt hi₀_in.2
  obtain ⟨_, hC_rows⟩ := seven_t1_row_bound (isHomogeneousLatinTrade_transpose hT)
    (normZeros_transpose h0) hi₀_lt hi₀_in.2
  have hAC_eq : A = (C i₀).erase 0 := Finset.eq_of_subset_of_card_le
    (fun a ha ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, hAC_sub ha⟩)
    (by rw [hA_card, norm_card_col_erase_zero hT h0 hi₀_lt])
  have hsum_rows_ge6 : 6 ≤ ∑ i ∈ (idxLt4 7).erase i₀, (R i ∩ A).card := by
    rw [sum_card_inter_eq]
    refine (by rw [hA_card] : 6 = A.card * 2).trans_le (mul_card_le_sum A _ 2 fun a ha ↦ ?_)
    have ha_T : a ∈ (partialRowSymbolFinset (transposeTrade T 0) i₀).erase 0 := by
      rwa [partialRowSymbolFinset_transpose, ← hAC_eq]
    have h3 : 3 ≤ ((idxLt4 7).filter fun i ↦ a ∈ R i).card := by
      simpa [R, partialColSymbolFinset_transpose] using hC_rows a ha_T
    have hsub : ((idxLt4 7).filter fun i ↦ a ∈ R i) ⊆
        insert i₀ (((idxLt4 7).erase i₀).filter fun i ↦ a ∈ R i) := fun i hi ↦
      if heq : i = i₀ then heq ▸ Finset.mem_insert_self _ _ else Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heq, (Finset.mem_filter.mp hi).1⟩,
          (Finset.mem_filter.mp hi).2⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
  have hsum_cols_le3 : ∑ j ∈ idxGe4 7, (C j ∩ A).card ≤ 3 := by
    rw [sum_card_inter_eq]
    refine (sum_le_mul_card A _ 1 fun a ha ↦ ?_).trans_eq (by rw [hA_card, mul_one])
    dsimp only [C]
    have htot := card_filter_lt4_add_ge4 7 (fun j ↦ a ∈ partialColSymbolFinset (T 0) j)
    rw [norm_card_col_contains hT a] at htot; have h3 := hA_cols a ha; omega
  have hcol_ge_ge1 : ∀ j ∈ idxGe4 7, 1 ≤ (C j ∩ A).card := fun j hj ↦ by
    have hsub : C j \ A ⊆ B := fun s hs ↦
      let ⟨hsC, hsA⟩ := Finset.mem_sdiff.mp hs
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hR ↦ hsA (Finset.mem_erase.mpr
        ⟨fun h0_eq ↦ norm_zero_not_mem_col_ge h0 (Finset.mem_filter.mp hj).2 (h0_eq ▸ hsC), hR⟩)⟩
    have hle := (Finset.card_le_card hsub).trans (le_of_eq hB_card)
    have hcs := Finset.card_inter_add_card_sdiff (C j) A
    rw [card_partialColSymbolFinset (hT.isLatinTrade.isPartialLatinSquare 0) j,
      hT.col_card 0 j] at hcs; omega
  have hsum_rows_le3 := (sum_le_mul_card ((idxLt4 7).erase i₀) (fun i ↦ (R i ∩ A).card) 1
    fun i hi ↦ by
      obtain ⟨j', hj'_ge, _, hsub_C⟩ := norm_row_diag_empty_col_cover hT h0
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2 (hdiag_other i hi)
      have hj'_mem : j' ∈ idxGe4 7 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'_ge⟩
      have hsum := Finset.add_sum_erase (idxGe4 7) (fun k ↦ (C k ∩ A).card) hj'_mem
      have hrest : 2 ≤ ∑ k ∈ (idxGe4 7).erase j', (C k ∩ A).card :=
        (by rw [Finset.card_erase_of_mem hj'_mem, card_idxGe4 (by omega)] :
          2 = ((idxGe4 7).erase j').card * 1).trans_le (mul_card_le_sum ((idxGe4 7).erase j') _ 1
            fun k hk ↦ hcol_ge_ge1 k (Finset.mem_of_mem_erase hk))
      have hsub_i : R i ∩ A ⊆ C j' ∩ A := fun s hs ↦
        let ⟨hsR, hsA⟩ := Finset.mem_inter.mp hs
        Finset.mem_inter.mpr
          ⟨hsub_C (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hsA).1, hsR⟩), hsA⟩
      have hle := Finset.card_le_card hsub_i; omega).trans_eq
    (by rw [Finset.card_erase_of_mem hi₀_in.1, card_idxLt4 (by omega), mul_one])
  omega

private lemma seven_t0_disjoint_contra {T : Trade 7} (hT : IsHomogeneousLatinTrade 4 T)
    (h0 : NormZeros T) {l k j' : Fin 7} (hl : l.val < 4) (hk : k.val < 4) (hj' : j'.val < 4)
    (hlj : l ≠ j') (hkj : k ≠ j')
    (hdisj : Disjoint ((partialRowSymbolFinset (T 0) l).erase 0)
      ((partialRowSymbolFinset (T 0) k).erase 0)) : False := by
  classical
  let R := partialRowSymbolFinset (T 0); let C := partialColSymbolFinset (T 0)
  have h_two : ∀ x : Fin 7, x.val < 4 → x ≠ j' →
      2 ≤ ((R x).erase 0 ∩ (C j').erase 0).card := fun x hx hne ↦ by
    obtain ⟨r₀, hr₀⟩ := (h0 x j').mpr ⟨hx, hj', Fin.val_ne_of_ne hne⟩
    obtain ⟨img, hcard, hsubR, hsubC, _⟩ := cell_image_non_zero hT
      ((hT.isLatinTrade.isSome_iff r₀ 0 x j').mp (Option.isSome_iff_exists.mpr ⟨0, hr₀⟩))
      (Finset.univ.erase r₀) fun r hr heq0 ↦
        hT.isLatinTrade.ne_of_ne (Finset.mem_erase.mp hr).1 heq0 hr₀
    exact (by rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] :
      2 = img.card).trans_le (Finset.card_le_card (Finset.subset_inter hsubR hsubC))
  have h1 := h_two l hl hlj; have h2 := h_two k hk hkj
  have hdisj_inter :
      Disjoint ((R l).erase 0 ∩ (C j').erase 0) ((R k).erase 0 ∩ (C j').erase 0) :=
    (hdisj.mono_left Finset.inter_subset_left).mono_right Finset.inter_subset_left
  have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
    Finset.inter_subset_right :
      ((R l).erase 0 ∩ (C j').erase 0) ∪ ((R k).erase 0 ∩ (C j').erase 0) ⊆ (C j').erase 0)
  rw [Finset.card_union_of_disjoint hdisj_inter] at hle
  rw [norm_card_col_erase_zero hT h0 hj'] at hle; omega

private lemma seven_t0_contra {T : Trade 7} (hT : IsHomogeneousLatinTrade 4 T) (h0 : NormZeros T)
    (ht0 : ((idxLt4 7).filter fun i ↦ (T 0 i i).isSome).card = 0)
    (hc8 : ((idxGe4 7 ×ˢ idxGe4 7).filter fun p ↦ (T 0 p.1 p.2).isSome).card = 8) : False := by
  classical
  let R := partialRowSymbolFinset (T 0); let C := partialColSymbolFinset (T 0)
  have hdiag := norm_diag_empty_of_card_zero ht0
  have hnu_eq2 : ∀ u ∈ (Finset.univ : Finset (Fin 7)).erase 0,
      ((idxLt4 7).filter fun i ↦ u ∈ R i).card = 2 := fun u hu ↦
    eq_of_sum_eq_mul_card
      (fun _ hv ↦ norm_row_sym_count_le_two hT h0 hdiag
        (fun _ hj ↦ norm_col_ge_le2 hT (by omega) (by omega) hj)
        (Finset.mem_erase.mp hv).1)
      (by rw [norm_sum_row_counts hT h0, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin]) hu
  let c : Fin 7 → Fin 7 := fun i ↦
    if hi : i.val < 4 then
      (norm_row_diag_empty_col_cover hT h0 hi (hdiag i hi)).choose
    else i
  have hc_spec : ∀ i : Fin 7, i.val < 4 → 4 ≤ (c i).val ∧ (R i).erase 0 ⊆ C (c i) := fun i hi ↦ by
    have hsp := (norm_row_diag_empty_col_cover hT h0 hi (hdiag i hi)).choose_spec
    rw [show c i = (norm_row_diag_empty_col_cover hT h0 hi (hdiag i hi)).choose by simp [c, hi]]
    exact ⟨hsp.1, hsp.2.2⟩
  obtain ⟨i₀, hi₀, i₁, hi₁, hi_ne, hceq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [card_idxGe4 (by omega), card_idxLt4 (by omega)]; omega :
      (idxGe4 7).card < (idxLt4 7).card)
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hc_spec i (Finset.mem_filter.mp hi).2).1⟩)
  have hi₀_lt := (Finset.mem_filter.mp hi₀).2; have hi₁_lt := (Finset.mem_filter.mp hi₁).2
  have hsum_inter : ∑ i ∈ (idxLt4 7).erase i₀, ((R i₀).erase 0 ∩ (R i).erase 0).card = 3 := by
    have hcongr : ∀ i ∈ (idxLt4 7).erase i₀,
        (R i ∩ (R i₀).erase 0).card = ((R i₀).erase 0 ∩ (R i).erase 0).card := fun i _ ↦ by
      congr 1; ext u; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
    have hterm :
        ∀ u ∈ (R i₀).erase 0, (((idxLt4 7).erase i₀).filter fun i ↦ u ∈ R i).card = 1 :=
      fun u hu ↦ by
        have hfilter : ((idxLt4 7).erase i₀).filter (fun i ↦ u ∈ R i) =
            ((idxLt4 7).filter fun i ↦ u ∈ R i).erase i₀ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]
        have him : i₀ ∈ (idxLt4 7).filter fun i ↦ u ∈ R i :=
          Finset.mem_filter.mpr ⟨hi₀, Finset.mem_of_mem_erase hu⟩
        rw [hfilter, Finset.card_erase_of_mem him,
          hnu_eq2 u (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, Finset.mem_univ u⟩)]
    rw [← Finset.sum_congr rfl hcongr, sum_card_inter_eq, Finset.sum_congr rfl hterm,
      Finset.sum_const, norm_card_row_erase_zero hT h0 hi₀_lt, smul_eq_mul]
  have h01_ge2 : 2 ≤ ((R i₀).erase 0 ∩ (R i₁).erase 0).card := by
    have huc := Finset.card_union_add_card_inter ((R i₀).erase 0) ((R i₁).erase 0)
    have hle := (Finset.card_le_card (Finset.union_subset (hc_spec i₀ hi₀_lt).2
      (hceq ▸ (hc_spec i₁ hi₁_lt).2))).trans
      (by rw [card_partialColSymbolFinset (hT.isLatinTrade.isPartialLatinSquare 0) (c i₀),
        hT.col_card 0 (c i₀)])
    dsimp only [R] at huc hle ⊢; rw [norm_card_row_erase_zero hT h0 hi₀_lt,
      norm_card_row_erase_zero hT h0 hi₁_lt] at huc; omega
  have hi₁_er : i₁ ∈ (idxLt4 7).erase i₀ := Finset.mem_erase.mpr ⟨hi_ne.symm, hi₁⟩
  have hsum_er := Finset.add_sum_erase ((idxLt4 7).erase i₀)
    (fun i ↦ ((R i₀).erase 0 ∩ (R i).erase 0).card) hi₁_er
  have hge2 := (by rw [Finset.card_erase_of_mem hi₁_er, Finset.card_erase_of_mem hi₀,
      card_idxLt4 (by omega)] : 2 = (((idxLt4 7).erase i₀).erase i₁).card * 1).trans_le
    (mul_card_le_sum (((idxLt4 7).erase i₀).erase i₁)
      (fun i ↦ ((R i₀).erase 0 ∩ (R i).erase 0).card) 1 fun i hi ↦ by
        by_contra h0_card
        have hi_m := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
        exact seven_t0_disjoint_contra hT h0 hi₀_lt (Finset.mem_filter.mp hi_m).2 hi₁_lt
          hi_ne (Finset.mem_erase.mp hi).1 (Finset.disjoint_iff_inter_eq_empty.mpr
            (Finset.card_eq_zero.mp (by dsimp only [R] at h0_card; omega))))
  omega

/-- There is no `3`-way `4`-homogeneous Latin trade of order `7`. -/
theorem not_exists_trade_three_four_seven : ¬ ExistsHomogeneousLatinTrade 3 4 7 := by
  classical
  rintro ⟨T₀, hT₀⟩; obtain ⟨T, hT, h0⟩ := exists_normalized_three_four hT₀
  obtain ⟨hblock1, hblock2, hblock3⟩ := norm_block_counting hT h0
  rcases (by omega :
      ((idxLt4 7).filter fun i ↦ (T 0 i i).isSome).card = 0 ∧
      ((idxGe4 7 ×ˢ idxGe4 7).filter fun p ↦ (T 0 p.1 p.2).isSome).card = 8 ∨
      ((idxLt4 7).filter fun i ↦ (T 0 i i).isSome).card = 1) with ⟨ht0, hc8⟩ | ht1
  · exact seven_t0_contra hT h0 ht0 hc8
  · exact seven_t1_contra hT h0 ht1

end Papers.arxiv_1207_1969

end
