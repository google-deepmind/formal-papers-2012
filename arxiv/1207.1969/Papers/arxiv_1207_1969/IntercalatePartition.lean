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
public import Papers.arxiv_1207_1969.CirculantBaseRows

import Mathlib.Data.Fintype.Card

/-!
# Intercalate Partition of (μ, μ, m) Homogeneous Latin Trades

Formalizes the intercalate decomposition theorem and `(μ, μ, m)` divisibility characterization
from Section 2 of Bagheri Gh., Donovan, and Mahmoodian,
*On the existence of 3-way k-homogeneous Latin trades* (`arXiv:1207.1969v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `isHomogeneousLatinTrade_hasIntercalatePartition`: every `|ι|`-homogeneous `ι`-way Latin trade
  (`0 < |ι|`) on a finite carrier admits a partition into disjoint `|ι|`-intercalate blocks.
- `exists_intercalate_partition`: `Fin μ` / `Fin m` specialization asserting that any `(μ, μ, m)`
  homogeneous Latin trade (`0 < μ`) admits a `HasIntercalatePartition`.
- `hasIntercalatePartition_figTwoIntercalate`: concrete witness showing that `figTwoIntercalate`
  admits an intercalate partition.
- `exists_trade_mu_mu_m_iff`: for `1 ≤ μ` and `1 ≤ m`, a `(μ, μ, m)` homogeneous Latin trade
  exists if and only if `μ ∣ m`.

## Source correspondence

In `main.tex` (`arXiv:1207.1969v1`, Section 2):
- Theorem 5 (`\label{intercalate}`, lines 343–360):
  `isHomogeneousLatinTrade_hasIntercalatePartition`, `exists_intercalate_partition`,
  `hasIntercalatePartition_figTwoIntercalate`.
- Corollary 1 (`\label{khom}`, lines 363–366): `exists_trade_mu_mu_m_iff`.

## Standing conventions

Section 1 (`main.tex` lines 136–154) defines a `μ`-way `k`-homogeneous Latin trade with `1 ≤ μ`,
made explicit as `0 < Fintype.card ι`, `0 < μ`, and `1 ≤ μ` in
`isHomogeneousLatinTrade_hasIntercalatePartition`, `exists_intercalate_partition`, and
`exists_trade_mu_mu_m_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1207_1969

open LatinTrade

/-! ### Intercalate partition theorem -/

section IntercalatePartition

private lemma hasIntercalatePartition_comp_equiv {ι α β : Type*} [Fintype ι]
    {T : ι → α → α → Option α} (hT : IsLatinTrade T) (e : β ≃ α)
    (h : HasIntercalatePartition (fun r i j ↦ (T r (e i) (e j)).map e.symm)) :
    HasIntercalatePartition T := by
  obtain ⟨q, R, C, S, hdR, hdC, hdS, hcR, hcC, hcS, hblk, hsome⟩ := h
  refine ⟨q, fun b ↦ (R b).map e.toEmbedding, fun b ↦ (C b).map e.toEmbedding,
    fun b ↦ (S b).map e.toEmbedding,
    fun a b hab ↦ (Finset.disjoint_map e.toEmbedding).mpr (hdR hab),
    fun a b hab ↦ (Finset.disjoint_map e.toEmbedding).mpr (hdC hab),
    fun a b hab ↦ (Finset.disjoint_map e.toEmbedding).mpr (hdS hab),
    fun i ↦ let ⟨b, hb⟩ := hcR (e.symm i)
      ⟨b, Finset.mem_map.mpr ⟨e.symm i, hb, e.apply_symm_apply i⟩⟩,
    fun j ↦ let ⟨b, hb⟩ := hcC (e.symm j)
      ⟨b, Finset.mem_map.mpr ⟨e.symm j, hb, e.apply_symm_apply j⟩⟩,
    fun s ↦ let ⟨b, hb⟩ := hcS (e.symm s)
      ⟨b, Finset.mem_map.mpr ⟨e.symm s, hb, e.apply_symm_apply s⟩⟩,
    fun b ↦ ?_, fun r i j ↦ ?_⟩
  · have hb := hblk b
    refine hT.isIntercalateBlock_of_card (by simpa using hb.card_row)
      (by simpa using hb.card_col) (by simpa using hb.card_sym) fun r i hi j hj ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨t, ht, hval⟩ := hb.exists_mem_eq_some r hu hv
    obtain ⟨s, hs, hst⟩ := Option.map_eq_some_iff.mp hval
    exact ⟨e t, Finset.mem_map.mpr ⟨t, ht, rfl⟩, (e.symm_apply_eq.mp hst) ▸ hs⟩
  · have hs1 : (T r i j).isSome ↔ ((T r (e (e.symm i)) (e (e.symm j))).map e.symm).isSome := by
      simp
    rw [hs1, hsome r (e.symm i) (e.symm j)]
    constructor
    · rintro ⟨b, hi, hj⟩
      exact ⟨b, Finset.mem_map.mpr ⟨_, hi, e.apply_symm_apply i⟩,
        Finset.mem_map.mpr ⟨_, hj, e.apply_symm_apply j⟩⟩
    · rintro ⟨b, hi, hj⟩
      obtain ⟨u, hu, hue⟩ := Finset.mem_map.mp hi
      obtain ⟨v, hv, hve⟩ := Finset.mem_map.mp hj
      exact ⟨b, by simpa [← hue] using hu, by simpa [← hve] using hv⟩

private lemma partialRowSymbolFinset_eq_partialColSymbolFinset_of_isSome
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {T : ι → α → α → Option α} (hT : IsHomogeneousLatinTrade (Fintype.card ι) T)
    {r₀ r₁ r₂ : ι} {i j : α} (hij : (T r₀ i j).isSome) :
    partialRowSymbolFinset (T r₁) i = partialColSymbolFinset (T r₂) j := by
  have hsome : ∀ r : ι, ∃ s, T r i j = some s := fun r ↦
    Option.isSome_iff_exists.mp ((hT.isLatinTrade.isSome_iff r₀ r i j).mp hij)
  let f : ι → α := fun r ↦ (hsome r).choose
  have hf_spec : ∀ r, T r i j = some (f r) := fun r ↦ (hsome r).choose_spec
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    by_contra hne
    exact hT.isLatinTrade.ne_of_ne hne (hf_spec a) (hab ▸ hf_spec b)
  have hf_card : (Finset.univ.image f).card = Fintype.card ι := by
    rw [Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_univ]
  have hf_sub_row : Finset.univ.image f ⊆ partialRowSymbolFinset (T r₁) i := by
    intro s hs
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs
    have hmem : f r ∈ partialRowSymbols (T r) i := mem_partialRowSymbols_iff.mpr ⟨j, hf_spec r⟩
    rw [hT.isLatinTrade.partialRowSymbols_eq r r₁ i] at hmem
    exact mem_partialRowSymbolFinset_iff.mpr (mem_partialRowSymbols_iff.mp hmem)
  have hf_sub_col : Finset.univ.image f ⊆ partialColSymbolFinset (T r₂) j := by
    intro s hs
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs
    have hmem : f r ∈ partialColSymbols (T r) j := mem_partialColSymbols_iff.mpr ⟨i, hf_spec r⟩
    rw [hT.isLatinTrade.partialColSymbols_eq r r₂ j] at hmem
    exact mem_partialColSymbolFinset_iff.mpr (mem_partialColSymbols_iff.mp hmem)
  have hrow_card : (partialRowSymbolFinset (T r₁) i).card = Fintype.card ι := by
    rw [card_partialRowSymbolFinset (hT.isLatinTrade.isPartialLatinSquare r₁) i, hT.row_card r₁ i]
  have hcol_card : (partialColSymbolFinset (T r₂) j).card = Fintype.card ι := by
    rw [card_partialColSymbolFinset (hT.isLatinTrade.isPartialLatinSquare r₂) j, hT.col_card r₂ j]
  have h1 : Finset.univ.image f = partialRowSymbolFinset (T r₁) i :=
    Finset.eq_of_subset_of_card_le hf_sub_row (by rw [hf_card, hrow_card])
  have h2 : Finset.univ.image f = partialColSymbolFinset (T r₂) j :=
    Finset.eq_of_subset_of_card_le hf_sub_col (by rw [hf_card, hcol_card])
  exact h1.symm.trans h2

private lemma mem_of_row_sym_exists {ι α : Type*} [Fintype ι] [Fintype α]
    {T : ι → α → α → Option α} (hT : IsHomogeneousLatinTrade (Fintype.card ι) T)
    {R₀ : Finset α} (hR₀ : R₀.card = Fintype.card ι) {r : ι} {s : α}
    (hex : ∀ a ∈ R₀, ∃ b, T r a b = some s) {i j : α} (hij : T r i j = some s) : i ∈ R₀ := by
  classical
  let occ : Finset (α × α) := Finset.univ.filter fun p ↦ T r p.1 p.2 = some s
  let rowImg : Finset (α × α) := R₀.attach.image fun a ↦ (a.1, (hex a.1 a.2).choose)
  have hsub : rowImg ⊆ occ := by
    intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hex a.1 a.2).choose_spec⟩
  have hinj : Function.Injective fun a : {x // x ∈ R₀} ↦ (a.1, (hex a.1 a.2).choose) :=
    fun _ _ h ↦ Subtype.ext (Prod.ext_iff.mp h).1
  have hcard : occ.card ≤ rowImg.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hR₀, hT.sym_card r s]
  have hp : (i, j) ∈ rowImg := by
    rw [Finset.eq_of_subset_of_card_le hsub hcard]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hp
  have ha1 : (a : α) = i := (Prod.ext_iff.mp ha).1
  exact ha1 ▸ a.2

private lemma mem_of_col_sym_exists {ι α : Type*} [Fintype ι] [Fintype α]
    {T : ι → α → α → Option α} (hT : IsHomogeneousLatinTrade (Fintype.card ι) T)
    {C₀ : Finset α} (hC₀ : C₀.card = Fintype.card ι) {r : ι} {s : α}
    (hex : ∀ b ∈ C₀, ∃ a, T r a b = some s) {i j : α} (hij : T r i j = some s) : j ∈ C₀ := by
  classical
  let occ : Finset (α × α) := Finset.univ.filter fun p ↦ T r p.1 p.2 = some s
  let colImg : Finset (α × α) := C₀.attach.image fun b ↦ ((hex b.1 b.2).choose, b.1)
  have hsub : colImg ⊆ occ := by
    intro p hp
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hex b.1 b.2).choose_spec⟩
  have hinj : Function.Injective fun b : {x // x ∈ C₀} ↦ ((hex b.1 b.2).choose, b.1) :=
    fun _ _ h ↦ Subtype.ext (Prod.ext_iff.mp h).2
  have hcard : occ.card ≤ colImg.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hC₀, hT.sym_card r s]
  have hp : (i, j) ∈ colImg := by
    rw [Finset.eq_of_subset_of_card_le hsub hcard]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hp
  have hb2 : (b : α) = j := (Prod.ext_iff.mp hb).2
  exact hb2 ▸ b.2

private lemma exists_firstBlock {ι α : Type*} [Fintype ι] [Fintype α]
    (hι : 0 < Fintype.card ι) (hα : Nonempty α) {T : ι → α → α → Option α}
    (hT : IsHomogeneousLatinTrade (Fintype.card ι) T) :
    ∃ R₀ C₀ S₀ : Finset α,
      IsIntercalateBlock T R₀ C₀ S₀ ∧
      (∀ r s, s ∈ S₀ → ∀ i j, T r i j = some s → i ∈ R₀ ∧ j ∈ C₀) ∧
      (∀ r i j, i ∈ R₀ → (T r i j).isSome → j ∈ C₀) ∧
      (∀ r i j, j ∈ C₀ → (T r i j).isSome → i ∈ R₀) ∧
      (∀ r i, i ∈ R₀ → ∀ s, (∃ j, T r i j = some s) ↔ s ∈ S₀) ∧
      (∀ r j, j ∈ C₀ → ∀ s, (∃ i, T r i j = some s) ↔ s ∈ S₀) := by
  classical
  obtain ⟨r₀⟩ := Fintype.card_pos_iff.mp hι
  obtain ⟨i₀⟩ := hα
  have hpos : 0 < (Finset.univ.filter fun j ↦ (T r₀ i₀ j).isSome).card := by
    rw [hT.row_card r₀ i₀]; exact hι
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
  let C₀ : Finset α := Finset.univ.filter fun j ↦ (T r₀ i₀ j).isSome
  let R₀ : Finset α := Finset.univ.filter fun i ↦ (T r₀ i j₀).isSome
  let S₀ : Finset α := partialRowSymbolFinset (T r₀) i₀
  have hC₀_card : C₀.card = Fintype.card ι := hT.row_card r₀ i₀
  have hR₀_card : R₀.card = Fintype.card ι := hT.col_card r₀ j₀
  have hS₀_card : S₀.card = Fintype.card ι := by
    dsimp only [S₀]
    rw [card_partialRowSymbolFinset (hT.isLatinTrade.isPartialLatinSquare r₀) i₀,
      hT.row_card r₀ i₀]
  have hj₀_some : (T r₀ i₀ j₀).isSome := (Finset.mem_filter.mp hj₀).2
  have hcol₀_eq : partialColSymbolFinset (T r₀) j₀ = S₀ :=
    (partialRowSymbolFinset_eq_partialColSymbolFinset_of_isSome hT hj₀_some).symm
  have hR₀_sym : ∀ r i, i ∈ R₀ → partialRowSymbolFinset (T r) i = S₀ := fun r i hi ↦
    (partialRowSymbolFinset_eq_partialColSymbolFinset_of_isSome hT
      (Finset.mem_filter.mp hi).2).trans hcol₀_eq
  have hC₀_sym : ∀ r j, j ∈ C₀ → partialColSymbolFinset (T r) j = S₀ := fun r j hj ↦
    (partialRowSymbolFinset_eq_partialColSymbolFinset_of_isSome hT
      (Finset.mem_filter.mp hj).2).symm
  have hS₀_loc : ∀ r s, s ∈ S₀ → ∀ i j, T r i j = some s → i ∈ R₀ ∧ j ∈ C₀ :=
    fun r s hs i j hij ↦
      ⟨mem_of_row_sym_exists hT hR₀_card (fun a ha ↦
        mem_partialRowSymbolFinset_iff.mp ((hR₀_sym r a ha).symm ▸ hs)) hij,
       mem_of_col_sym_exists hT hC₀_card (fun b hb ↦
        mem_partialColSymbolFinset_iff.mp ((hC₀_sym r b hb).symm ▸ hs)) hij⟩
  have hR₀_to_C₀ : ∀ r i j, i ∈ R₀ → (T r i j).isSome → j ∈ C₀ := fun r i j hi hsome ↦ by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    have hs_mem : s ∈ S₀ := (hR₀_sym r i hi) ▸ mem_partialRowSymbolFinset_iff.mpr ⟨j, hs⟩
    exact (hS₀_loc r s hs_mem i j hs).2
  have hC₀_to_R₀ : ∀ r i j, j ∈ C₀ → (T r i j).isSome → i ∈ R₀ := fun r i j hj hsome ↦ by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    have hs_mem : s ∈ S₀ := (hC₀_sym r j hj) ▸ mem_partialColSymbolFinset_iff.mpr ⟨i, hs⟩
    exact (hS₀_loc r s hs_mem i j hs).1
  have hblock₀ : IsIntercalateBlock T R₀ C₀ S₀ := by
    refine hT.isLatinTrade.isIntercalateBlock_of_card hR₀_card hC₀_card hS₀_card ?_
    intro r i hi j hj
    let rowCells : Finset α := Finset.univ.filter fun c ↦ (T r i c).isSome
    have hsub : rowCells ⊆ C₀ := fun c hc ↦ hR₀_to_C₀ r i c hi (Finset.mem_filter.mp hc).2
    have hcard : C₀.card ≤ rowCells.card := by rw [hC₀_card, hT.row_card r i]
    have hj' : j ∈ rowCells := (Finset.eq_of_subset_of_card_le hsub hcard) ▸ hj
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj').2
    exact ⟨s, (hR₀_sym r i hi) ▸ mem_partialRowSymbolFinset_iff.mpr ⟨j, hs⟩, hs⟩
  refine ⟨R₀, C₀, S₀, hblock₀, hS₀_loc, hR₀_to_C₀, hC₀_to_R₀, ?_, ?_⟩
  · intro r i hi s
    simpa [mem_partialRowSymbolFinset_iff] using
      Finset.ext_iff.mp (hR₀_sym r i hi) s
  · intro r j hj s
    simpa [mem_partialColSymbolFinset_iff] using
      Finset.ext_iff.mp (hC₀_sym r j hj) s

private lemma hasIntercalatePartition_fin {ι : Type*} [Fintype ι] (hι : 0 < Fintype.card ι) :
    ∀ m : ℕ, ∀ {T : ι → Fin m → Fin m → Option (Fin m)},
      IsHomogeneousLatinTrade (Fintype.card ι) T → HasIntercalatePartition T := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hT
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a,
        fun a ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j,
        fun s ↦ Fin.elim0 s, fun b ↦ Fin.elim0 b, fun _ i ↦ Fin.elim0 i⟩
    · obtain ⟨r₀⟩ := Fintype.card_pos_iff.mp hι
      obtain ⟨R₀, C₀, S₀, hblock₀, hS₀_loc, hR₀_to_C₀, hC₀_to_R₀, hR₀_sym, hC₀_sym⟩ :=
        exists_firstBlock hι ⟨⟨0, hm⟩⟩ hT
      have hR₀_card : R₀.card = Fintype.card ι := hblock₀.card_row
      have hC₀_card : C₀.card = Fintype.card ι := hblock₀.card_col
      have hS₀_card : S₀.card = Fintype.card ι := hblock₀.card_sym
      by_cases hfull : Fintype.card ι = m
      · have hR₀_univ : R₀ = Finset.univ :=
          Finset.eq_univ_of_card R₀ (by rw [hR₀_card, hfull, Fintype.card_fin])
        have hC₀_univ : C₀ = Finset.univ :=
          Finset.eq_univ_of_card C₀ (by rw [hC₀_card, hfull, Fintype.card_fin])
        have hS₀_univ : S₀ = Finset.univ :=
          Finset.eq_univ_of_card S₀ (by rw [hS₀_card, hfull, Fintype.card_fin])
        refine ⟨1, fun _ ↦ R₀, fun _ ↦ C₀, fun _ ↦ S₀,
          fun a b hab ↦ False.elim (hab (Subsingleton.elim a b)),
          fun a b hab ↦ False.elim (hab (Subsingleton.elim a b)),
          fun a b hab ↦ False.elim (hab (Subsingleton.elim a b)),
          fun i ↦ ⟨0, hR₀_univ ▸ Finset.mem_univ i⟩,
          fun j ↦ ⟨0, hC₀_univ ▸ Finset.mem_univ j⟩,
          fun s ↦ ⟨0, hS₀_univ ▸ Finset.mem_univ s⟩,
          fun _ ↦ hblock₀, fun r i j ↦ ?_⟩
        refine ⟨fun _ ↦ ⟨0, hR₀_univ ▸ Finset.mem_univ i, hC₀_univ ▸ Finset.mem_univ j⟩, ?_⟩
        rintro ⟨_, hi, hj⟩
        obtain ⟨s, _, hs⟩ := hblock₀.exists_mem_eq_some r hi hj
        simp [hs]
      · have hm_lt : Fintype.card ι < m := lt_of_le_of_ne (by simpa using hT.le_card) hfull
        let n := m - Fintype.card ι
        have hn_pos : 0 < n := Nat.sub_pos_of_lt hm_lt
        have hn_lt : n < m := Nat.sub_lt hm hι
        have hRc : Fintype.card {i : Fin m // i ∉ R₀} = n := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hR₀_card]
        have hCc : Fintype.card {j : Fin m // j ∉ C₀} = n := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hC₀_card]
        have hSc : Fintype.card {s : Fin m // s ∉ S₀} = n := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS₀_card]
        let eR : Fin n ≃ {i : Fin m // i ∉ R₀} := (Fintype.equivFinOfCardEq hRc).symm
        let eC : Fin n ≃ {j : Fin m // j ∉ C₀} := (Fintype.equivFinOfCardEq hCc).symm
        let eS : {s : Fin m // s ∉ S₀} ≃ Fin n := Fintype.equivFinOfCardEq hSc
        let T' : ι → Fin n → Fin n → Option (Fin n) := fun r u v ↦
          match T r (eR u).1 (eC v).1 with
          | none => none
          | some s => if hs : s ∉ S₀ then some (eS ⟨s, hs⟩) else none
        have hT'_some : ∀ r u v t, T' r u v = some t ↔
            T r (eR u).1 (eC v).1 = some (eS.symm t).1 := by
          intro r u v t; dsimp only [T']
          cases hval : T r (eR u).1 (eC v).1 with
          | none => simp
          | some s =>
            have hs : s ∉ S₀ :=
              fun hs_mem ↦ (eR u).2 (hS₀_loc r s hs_mem (eR u).1 (eC v).1 hval).1
            dsimp only
            rw [dite_eq_left_of_eq_true (eq_true hs)]
            simp only [Option.some.injEq]
            exact ⟨fun het ↦ het ▸ by simp, fun hst ↦ eS.eq_symm_apply.mp (Subtype.ext hst)⟩
        have hT'_isSome : ∀ r u v, (T' r u v).isSome ↔ (T r (eR u).1 (eC v).1).isSome := by
          intro r u v
          rw [Option.isSome_iff_exists, Option.isSome_iff_exists]
          constructor
          · rintro ⟨t, ht⟩; exact ⟨(eS.symm t).1, (hT'_some r u v t).mp ht⟩
          · rintro ⟨s, hs⟩
            have hs_not : s ∉ S₀ :=
              fun hmem ↦ (eR u).2 (hS₀_loc r s hmem (eR u).1 (eC v).1 hs).1
            exact ⟨eS ⟨s, hs_not⟩, (hT'_some r u v _).mpr (by simpa using hs)⟩
        have hT'_row : ∀ r u, (Finset.univ.filter fun v ↦ (T' r u v).isSome).card =
            Fintype.card ι := fun r u ↦ by
          rw [← hT.row_card r (eR u).1]
          refine Finset.card_bij (fun v _ ↦ (eC v).1) (fun v hv ↦ ?_)
            (fun _ _ _ _ h ↦ eC.injective (Subtype.ext h)) (fun j hj ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact (hT'_isSome r u v).mp hv
          · have hsome : (T r (eR u).1 j).isSome := (Finset.mem_filter.mp hj).2
            have hj_not : j ∉ C₀ := fun hj_mem ↦ (eR u).2 (hC₀_to_R₀ r (eR u).1 j hj_mem hsome)
            refine ⟨eC.symm ⟨j, hj_not⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [hT'_isSome]; simpa using hsome
            · simp
        have hT'_col : ∀ r v, (Finset.univ.filter fun u ↦ (T' r u v).isSome).card =
            Fintype.card ι := fun r v ↦ by
          rw [← hT.col_card r (eC v).1]
          refine Finset.card_bij (fun u _ ↦ (eR u).1) (fun u hu ↦ ?_)
            (fun _ _ _ _ h ↦ eR.injective (Subtype.ext h)) (fun i hi ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact (hT'_isSome r u v).mp hu
          · have hsome : (T r i (eC v).1).isSome := (Finset.mem_filter.mp hi).2
            have hi_not : i ∉ R₀ := fun hi_mem ↦ (eC v).2 (hR₀_to_C₀ r i (eC v).1 hi_mem hsome)
            refine ⟨eR.symm ⟨i, hi_not⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [hT'_isSome]; simpa using hsome
            · simp
        have hT'_sym : ∀ r t,
            (Finset.univ.filter fun p : Fin n × Fin n ↦ T' r p.1 p.2 = some t).card =
              Fintype.card ι := fun r t ↦ by
          rw [← hT.sym_card r (eS.symm t).1]
          refine Finset.card_bij (fun p _ ↦ ((eR p.1).1, (eC p.2).1)) (fun p hp ↦ ?_)
            (fun _ _ _ _ h ↦ Prod.ext (eR.injective (Subtype.ext (Prod.ext_iff.mp h).1))
              (eC.injective (Subtype.ext (Prod.ext_iff.mp h).2))) (fun q hq ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact (hT'_some r p.1 p.2 t).mp hp
          · have hq' : T r q.1 q.2 = some (eS.symm t).1 := (Finset.mem_filter.mp hq).2
            have hq1_not : q.1 ∉ R₀ := fun hmem ↦
              (eS.symm t).2 ((hR₀_sym r q.1 hmem _).mp ⟨q.2, hq'⟩)
            have hq2_not : q.2 ∉ C₀ := fun hmem ↦
              (eS.symm t).2 ((hC₀_sym r q.2 hmem _).mp ⟨q.1, hq'⟩)
            refine ⟨(eR.symm ⟨q.1, hq1_not⟩, eC.symm ⟨q.2, hq2_not⟩), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (hT'_some _ _ _ _).mpr (by simpa using hq')⟩, by simp⟩
        have hT' : IsHomogeneousLatinTrade (Fintype.card ι) T' := by
          rw [isHomogeneousLatinTrade_iff_decidableEq, isLatinTrade_iff]
          refine ⟨⟨fun r ↦ ?_, fun r₁ r₂ u v ↦ ?_, fun r₁ r₂ hr u v t h₁ h₂ ↦ ?_,
              fun r₁ r₂ u ↦ ?_, fun r₁ r₂ v ↦ ?_⟩, ?_, hT'_row, hT'_col, hT'_sym⟩
          · rw [isPartialLatinSquare_iff]
            refine ⟨fun u v₁ v₂ t h₁ h₂ ↦ ?_, fun v u₁ u₂ t h₁ h₂ ↦ ?_⟩
            · exact eC.injective (Subtype.ext ((hT.isLatinTrade.isPartialLatinSquare r).1
                (eR u).1 (eC v₁).1 (eC v₂).1 (eS.symm t).1
                ((hT'_some r u v₁ t).mp h₁) ((hT'_some r u v₂ t).mp h₂)))
            · exact eR.injective (Subtype.ext ((hT.isLatinTrade.isPartialLatinSquare r).2
                (eC v).1 (eR u₁).1 (eR u₂).1 (eS.symm t).1
                ((hT'_some r u₁ v t).mp h₁) ((hT'_some r u₂ v t).mp h₂)))
          · rw [hT'_isSome, hT'_isSome]
            exact hT.isLatinTrade.isSome_iff r₁ r₂ (eR u).1 (eC v).1
          · exact hT.isLatinTrade.ne_of_ne hr ((hT'_some r₁ u v t).mp h₁)
              ((hT'_some r₂ u v t).mp h₂)
          · ext t; simp only [mem_partialRowSymbols_iff, hT'_some]; constructor
            · rintro ⟨v, hv⟩
              have hmem : (eS.symm t).1 ∈ partialRowSymbols (T r₁) (eR u).1 := ⟨(eC v).1, hv⟩
              rw [hT.isLatinTrade.partialRowSymbols_eq r₁ r₂ (eR u).1] at hmem
              obtain ⟨j, hj⟩ := hmem
              have hj_not : j ∉ C₀ := fun hj_mem ↦
                (eR u).2 (hC₀_to_R₀ r₂ (eR u).1 j hj_mem (Option.isSome_iff_exists.mpr ⟨_, hj⟩))
              exact ⟨eC.symm ⟨j, hj_not⟩, by simpa using hj⟩
            · rintro ⟨v, hv⟩
              have hmem : (eS.symm t).1 ∈ partialRowSymbols (T r₂) (eR u).1 := ⟨(eC v).1, hv⟩
              rw [← hT.isLatinTrade.partialRowSymbols_eq r₁ r₂ (eR u).1] at hmem
              obtain ⟨j, hj⟩ := hmem
              have hj_not : j ∉ C₀ := fun hj_mem ↦
                (eR u).2 (hC₀_to_R₀ r₁ (eR u).1 j hj_mem (Option.isSome_iff_exists.mpr ⟨_, hj⟩))
              exact ⟨eC.symm ⟨j, hj_not⟩, by simpa using hj⟩
          · ext t; simp only [mem_partialColSymbols_iff, hT'_some]; constructor
            · rintro ⟨u, hu⟩
              have hmem : (eS.symm t).1 ∈ partialColSymbols (T r₁) (eC v).1 := ⟨(eR u).1, hu⟩
              rw [hT.isLatinTrade.partialColSymbols_eq r₁ r₂ (eC v).1] at hmem
              obtain ⟨i, hi⟩ := hmem
              have hi_not : i ∉ R₀ := fun hi_mem ↦
                (eC v).2 (hR₀_to_C₀ r₂ i (eC v).1 hi_mem (Option.isSome_iff_exists.mpr ⟨_, hi⟩))
              exact ⟨eR.symm ⟨i, hi_not⟩, by simpa using hi⟩
            · rintro ⟨u, hu⟩
              have hmem : (eS.symm t).1 ∈ partialColSymbols (T r₂) (eC v).1 := ⟨(eR u).1, hu⟩
              rw [← hT.isLatinTrade.partialColSymbols_eq r₁ r₂ (eC v).1] at hmem
              obtain ⟨i, hi⟩ := hmem
              have hi_not : i ∉ R₀ := fun hi_mem ↦
                (eC v).2 (hR₀_to_C₀ r₁ i (eC v).1 hi_mem (Option.isSome_iff_exists.mpr ⟨_, hi⟩))
              exact ⟨eR.symm ⟨i, hi_not⟩, by simpa using hi⟩
          · have hle : (Finset.univ.filter fun v ↦ (T' r₀ ⟨0, hn_pos⟩ v).isSome).card ≤
                (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            rw [hT'_row r₀ ⟨0, hn_pos⟩, Finset.card_univ, Fintype.card_fin] at hle
            simpa using hle
        obtain ⟨q', R', C', S', hdR', hdC', hdS', hcR', hcC', hcS', hblk', hsome'⟩ :=
          ih n hn_lt hT'
        let embR : Fin n ↪ Fin m :=
          ⟨fun u ↦ (eR u).1, fun _ _ h ↦ eR.injective (Subtype.ext h)⟩
        let embC : Fin n ↪ Fin m :=
          ⟨fun v ↦ (eC v).1, fun _ _ h ↦ eC.injective (Subtype.ext h)⟩
        let embS : Fin n ↪ Fin m :=
          ⟨fun t ↦ (eS.symm t).1, fun _ _ h ↦ eS.symm.injective (Subtype.ext h)⟩
        let R : Fin (q' + 1) → Finset (Fin m) := Fin.cases R₀ (fun b ↦ (R' b).map embR)
        let C : Fin (q' + 1) → Finset (Fin m) := Fin.cases C₀ (fun b ↦ (C' b).map embC)
        let S : Fin (q' + 1) → Finset (Fin m) := Fin.cases S₀ (fun b ↦ (S' b).map embS)
        refine ⟨q' + 1, R, C, S, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
          · exact False.elim (hab rfl)
          · rw [Finset.disjoint_left]; intro i hi0 hib
            obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hib; exact (eR u).2 hi0
          · rw [Finset.disjoint_left]; intro i hia hi0
            obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hia; exact (eR u).2 hi0
          · exact (Finset.disjoint_map embR).mpr (hdR' (Fin.succ_inj.ne.mp hab))
        · intro a b hab
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
          · exact False.elim (hab rfl)
          · rw [Finset.disjoint_left]; intro j hj0 hjb
            obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hjb; exact (eC v).2 hj0
          · rw [Finset.disjoint_left]; intro j hja hj0
            obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hja; exact (eC v).2 hj0
          · exact (Finset.disjoint_map embC).mpr (hdC' (Fin.succ_inj.ne.mp hab))
        · intro a b hab
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
          · exact False.elim (hab rfl)
          · rw [Finset.disjoint_left]; intro s hs0 hsb
            obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hsb; exact (eS.symm t).2 hs0
          · rw [Finset.disjoint_left]; intro s hsa hs0
            obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hsa; exact (eS.symm t).2 hs0
          · exact (Finset.disjoint_map embS).mpr (hdS' (Fin.succ_inj.ne.mp hab))
        · intro i; by_cases hi : i ∈ R₀
          · exact ⟨0, hi⟩
          · obtain ⟨b', hb'⟩ := hcR' (eR.symm ⟨i, hi⟩)
            refine ⟨b'.succ, Finset.mem_map.mpr ⟨_, hb', ?_⟩⟩
            change (eR (eR.symm ⟨i, hi⟩)).1 = i; simp
        · intro j; by_cases hj : j ∈ C₀
          · exact ⟨0, hj⟩
          · obtain ⟨b', hb'⟩ := hcC' (eC.symm ⟨j, hj⟩)
            refine ⟨b'.succ, Finset.mem_map.mpr ⟨_, hb', ?_⟩⟩
            change (eC (eC.symm ⟨j, hj⟩)).1 = j; simp
        · intro s; by_cases hs : s ∈ S₀
          · exact ⟨0, hs⟩
          · obtain ⟨b', hb'⟩ := hcS' (eS ⟨s, hs⟩)
            refine ⟨b'.succ, Finset.mem_map.mpr ⟨_, hb', ?_⟩⟩
            change (eS.symm (eS ⟨s, hs⟩)).1 = s; simp
        · intro b
          rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
          · exact hblock₀
          · have hb' := hblk' b'
            refine hT.isLatinTrade.isIntercalateBlock_of_card (by simpa [R] using hb'.card_row)
              (by simpa [C] using hb'.card_col) (by simpa [S] using hb'.card_sym)
              fun r i hi j hj ↦ ?_
            obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi
            obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
            obtain ⟨t, ht, hval⟩ := hb'.exists_mem_eq_some r hu hv
            exact ⟨embS t, Finset.mem_map.mpr ⟨t, ht, rfl⟩, (hT'_some r u v t).mp hval⟩
        · intro r i j; constructor
          · intro hsome_cell
            by_cases hi : i ∈ R₀
            · exact ⟨0, hi, hR₀_to_C₀ r i j hi hsome_cell⟩
            · have hj : j ∉ C₀ := fun hj_mem ↦ hi (hC₀_to_R₀ r i j hj_mem hsome_cell)
              have hsome_t : (T' r (eR.symm ⟨i, hi⟩) (eC.symm ⟨j, hj⟩)).isSome := by
                rw [hT'_isSome]; simpa using hsome_cell
              obtain ⟨b', hu', hv'⟩ := (hsome' r _ _).mp hsome_t
              refine ⟨b'.succ, Finset.mem_map.mpr ⟨_, hu', ?_⟩,
                Finset.mem_map.mpr ⟨_, hv', ?_⟩⟩
              · change (eR (eR.symm ⟨i, hi⟩)).1 = i; simp
              · change (eC (eC.symm ⟨j, hj⟩)).1 = j; simp
          · rintro ⟨b, hi, hj⟩
            rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
            · obtain ⟨s, _, hs⟩ := hblock₀.exists_mem_eq_some r hi hj
              simp [hs]
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi
              obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
              change (T r (eR u).1 (eC v).1).isSome
              rw [← hT'_isSome]
              exact (hsome' r u v).mpr ⟨b', hu, hv⟩

/-- Whenever `0 < Fintype.card ι`, every `|ι|`-homogeneous `ι`-way Latin trade on a finite
carrier `α` admits a partition into disjoint `|ι|`-intercalates. -/
theorem isHomogeneousLatinTrade_hasIntercalatePartition {ι α : Type*} [Fintype ι] [Fintype α]
    {T : ι → α → α → Option α} (hι : 0 < Fintype.card ι)
    (hT : IsHomogeneousLatinTrade (Fintype.card ι) T) :
    HasIntercalatePartition T := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have hT' : IsHomogeneousLatinTrade (Fintype.card ι)
      (fun r i j ↦ (T r (e i) (e j)).map e.symm) :=
    hT.comp_equiv e e e.symm
  exact hasIntercalatePartition_comp_equiv hT.isLatinTrade e
    (hasIntercalatePartition_fin hι (Fintype.card α) hT')

/-- Any `(μ, μ, m)` homogeneous Latin trade (`0 < μ`) can be partitioned into disjoint
`μ`-intercalates. -/
theorem exists_intercalate_partition {μ m : ℕ} (hμ : 0 < μ)
    {T : Fin μ → Fin m → Fin m → Option (Fin m)} (hT : IsHomogeneousLatinTrade μ T) :
    HasIntercalatePartition T :=
  isHomogeneousLatinTrade_hasIntercalatePartition (by simpa [Fintype.card_fin] using hμ)
    (by simpa [Fintype.card_fin] using hT)

/-- Concrete witness showing that `figTwoIntercalate` admits a `1`-block intercalate partition. -/
theorem hasIntercalatePartition_figTwoIntercalate : HasIntercalatePartition figTwoIntercalate :=
  exists_intercalate_partition (by decide) isHomogeneousLatinTrade_figTwoIntercalate

end IntercalatePartition

/-! ### Characterization of `(μ, μ, m)` homogeneous Latin trades -/

section DivisibilityCharacterization

private def diagBlockTrade {ι α : Type*} (q : ℕ) (U : ι → α → α → Option α) :
    ι → (Fin q × α) → (Fin q × α) → Option (Fin q × α) :=
  fun r p₁ p₂ ↦ if p₁.1 = p₂.1 then (U r p₁.2 p₂.2).map (p₁.1, ·) else none

private lemma diagBlockTrade_eq_some_iff {ι α : Type*} {q : ℕ} {U : ι → α → α → Option α}
    {r : ι} {p₁ p₂ s : Fin q × α} :
    diagBlockTrade q U r p₁ p₂ = some s ↔
      p₁.1 = p₂.1 ∧ s.1 = p₁.1 ∧ U r p₁.2 p₂.2 = some s.2 := by
  dsimp only [diagBlockTrade]
  split_ifs with h
  · simp only [Option.map_eq_some_iff, Prod.ext_iff]
    exact ⟨fun ⟨_, ha, h1, h2⟩ ↦ ⟨h, h1.symm, h2 ▸ ha⟩,
      fun ⟨_, hs1, hs2⟩ ↦ ⟨s.2, hs2, hs1.symm, rfl⟩⟩
  · simp [h]

private lemma diagBlockTrade_isSome_iff {ι α : Type*} {q : ℕ} {U : ι → α → α → Option α}
    {r : ι} {p₁ p₂ : Fin q × α} :
    (diagBlockTrade q U r p₁ p₂).isSome ↔ p₁.1 = p₂.1 ∧ (U r p₁.2 p₂.2).isSome := by
  dsimp only [diagBlockTrade]
  split_ifs with h <;> simp [h]

private lemma isHomogeneousLatinTrade_diagBlockTrade {ι α : Type*} [Fintype α] {q k : ℕ}
    (hq : 0 < q) {U : ι → α → α → Option α} (hU : IsHomogeneousLatinTrade k U) :
    IsHomogeneousLatinTrade k (diagBlockTrade q U) := by
  classical
  rw [isHomogeneousLatinTrade_iff_decidableEq, isLatinTrade_iff]
  refine ⟨⟨fun r ↦ ?_, fun r₁ r₂ p₁ p₂ ↦ ?_, fun r₁ r₂ hr p₁ p₂ s h₁ h₂ ↦ ?_,
      fun r₁ r₂ p₁ ↦ ?_, fun r₁ r₂ p₂ ↦ ?_⟩, ?_, fun r p₁ ↦ ?_, fun r p₂ ↦ ?_, fun r s ↦ ?_⟩
  · rw [isPartialLatinSquare_iff]
    refine ⟨fun p₁ p₂ p₃ s h₁ h₂ ↦ ?_, fun p₂ p₁ p₃ s h₁ h₂ ↦ ?_⟩
    · rw [diagBlockTrade_eq_some_iff] at h₁ h₂
      exact Prod.ext (h₁.1.symm.trans h₂.1)
        ((hU.isLatinTrade.isPartialLatinSquare r).1 p₁.2 p₂.2 p₃.2 s.2 h₁.2.2 h₂.2.2)
    · rw [diagBlockTrade_eq_some_iff] at h₁ h₂
      exact Prod.ext (h₁.1.trans h₂.1.symm)
        ((hU.isLatinTrade.isPartialLatinSquare r).2 p₂.2 p₁.2 p₃.2 s.2 h₁.2.2 h₂.2.2)
  · simp only [diagBlockTrade_isSome_iff, hU.isLatinTrade.isSome_iff r₁ r₂]
  · rw [diagBlockTrade_eq_some_iff] at h₁ h₂
    exact hU.isLatinTrade.ne_of_ne hr h₁.2.2 h₂.2.2
  · ext s; simp only [mem_partialRowSymbols_iff, diagBlockTrade_eq_some_iff]; constructor
    · rintro ⟨p₂, _, hs1, hs2⟩
      have hmem : s.2 ∈ partialRowSymbols (U r₁) p₁.2 := ⟨p₂.2, hs2⟩
      rw [hU.isLatinTrade.partialRowSymbols_eq r₁ r₂ p₁.2] at hmem
      obtain ⟨j, hj⟩ := hmem
      exact ⟨(p₁.1, j), rfl, hs1, hj⟩
    · rintro ⟨p₂, _, hs1, hs2⟩
      have hmem : s.2 ∈ partialRowSymbols (U r₂) p₁.2 := ⟨p₂.2, hs2⟩
      rw [← hU.isLatinTrade.partialRowSymbols_eq r₁ r₂ p₁.2] at hmem
      obtain ⟨j, hj⟩ := hmem
      exact ⟨(p₁.1, j), rfl, hs1, hj⟩
  · ext s; simp only [mem_partialColSymbols_iff, diagBlockTrade_eq_some_iff]; constructor
    · rintro ⟨p₁, hb, hs1, hs2⟩
      have hmem : s.2 ∈ partialColSymbols (U r₁) p₂.2 := ⟨p₁.2, hs2⟩
      rw [hU.isLatinTrade.partialColSymbols_eq r₁ r₂ p₂.2] at hmem
      obtain ⟨i, hi⟩ := hmem
      exact ⟨(p₂.1, i), rfl, hb ▸ hs1, hi⟩
    · rintro ⟨p₁, hb, hs1, hs2⟩
      have hmem : s.2 ∈ partialColSymbols (U r₂) p₂.2 := ⟨p₁.2, hs2⟩
      rw [← hU.isLatinTrade.partialColSymbols_eq r₁ r₂ p₂.2] at hmem
      obtain ⟨i, hi⟩ := hmem
      exact ⟨(p₂.1, i), rfl, hb ▸ hs1, hi⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact le_trans hU.le_card (Nat.le_mul_of_pos_left _ hq)
  · rw [← hU.row_card r p₁.2]
    refine Finset.card_bij (fun p₂ _ ↦ p₂.2) (fun p₂ hp₂ ↦ ?_)
      (fun a ha b hb hab ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, diagBlockTrade_isSome_iff] at hp₂ ⊢
      exact hp₂.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, diagBlockTrade_isSome_iff] at ha hb
      exact Prod.ext (ha.1.symm.trans hb.1) hab
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨(p₁.1, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        diagBlockTrade_isSome_iff.mpr ⟨rfl, hj⟩⟩, rfl⟩
  · rw [← hU.col_card r p₂.2]
    refine Finset.card_bij (fun p₁ _ ↦ p₁.2) (fun p₁ hp₁ ↦ ?_)
      (fun a ha b hb hab ↦ ?_) (fun i hi ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, diagBlockTrade_isSome_iff] at hp₁ ⊢
      exact hp₁.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, diagBlockTrade_isSome_iff] at ha hb
      exact Prod.ext (ha.1.trans hb.1.symm) hab
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨(p₂.1, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        diagBlockTrade_isSome_iff.mpr ⟨rfl, hi⟩⟩, rfl⟩
  · rw [← hU.sym_card r s.2]
    refine Finset.card_bij (fun p _ ↦ (p.1.2, p.2.2)) (fun p hp ↦ ?_)
      (fun a ha b hb hab ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, diagBlockTrade_eq_some_iff] at hp ⊢
      exact hp.2.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        diagBlockTrade_eq_some_iff] at ha hb
      exact Prod.ext (Prod.ext (ha.2.1.symm.trans hb.2.1) (Prod.ext_iff.mp hab).1)
        (Prod.ext (ha.1.symm.trans (ha.2.1.symm.trans hb.2.1) |>.trans hb.1)
          (Prod.ext_iff.mp hab).2)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨((s.1, q.1), (s.1, q.2)), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        diagBlockTrade_eq_some_iff.mpr ⟨rfl, rfl, hq⟩⟩, rfl⟩

/-- For `1 ≤ μ` and `1 ≤ m`, a `(μ, μ, m)` homogeneous Latin trade exists if and only if
`μ ∣ m`. -/
theorem exists_trade_mu_mu_m_iff {μ m : ℕ} (hμ : 1 ≤ μ) (hm : 1 ≤ m) :
    ExistsHomogeneousLatinTrade μ μ m ↔ μ ∣ m := by
  constructor
  · rintro ⟨T, hT⟩
    simpa using (exists_intercalate_partition hμ hT).dvd_card
  · rintro ⟨q, rfl⟩
    have hq : 0 < q := Nat.pos_of_mul_pos_left hm
    obtain ⟨U, hU⟩ := exists_trade_k_k (le_refl μ)
    exact (isHomogeneousLatinTrade_diagBlockTrade hq hU).existsHomogeneousLatinTrade
      (Fintype.card_fin μ)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm])

end DivisibilityCharacterization

end Papers.arxiv_1207_1969

end
