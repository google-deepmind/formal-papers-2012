module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Anderson Pinheiro, Marcelo Firer,
   "Classification of poset-block spaces admitting MacWilliams-type identity", arXiv:1202.6409
   (v1), https://arxiv.org/abs/1202.6409, DOI: https://doi.org/10.1109/TIT.2012.2210192.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PosetBlock
public import PaperLib.Order.UpperLower.HierarchicalPoset

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Sigma

/-!
# Poset-Block Spaces, Hierarchical Levels, Dual Codes, and Leveled Enumerators

Foundational Section 1 and Section 2.2 setup for Pinheiro and Firer (2012),
*Classification of poset-block spaces admitting MacWilliams-type identity* (`arXiv:1202.6409v1`),
built on `PaperLib.Order.UpperLower.HierarchicalPoset` and
`PaperLib.InformationTheory.Coding.PosetBlock`:

1. **Ranks, height, levels, and dimensions**: `posetRank` ($h_P(j)$), `posetHeight` ($h(P)$),
   `posetLevel` ($\Gamma_P^i$), `levelCard` ($m_i$), `levelDim` ($b_i$), `totalBlockDim` ($n$),
   `prefixLevelCard` ($r_{i+1}$), `suffixLevelCard` ($\widehat{m_i}$), `suffixLevelDim`
   ($\widehat{b_i}$), and `posetBlockMinDist` ($\delta$).
2. **Hierarchical posets, equal level dimensions, and natural labeling**: `IsHierarchical`,
   `EqualLevelDims`, `commonBlockDim`, `exists_naturalLabeling`, and `naturalLabelingLinearEquiv`
   (the linear isometry `g` of Section 1).
3. **Leveled enumerators and level subcodes**: `topSupportLevel` ($s_P(u)$),
   `bottomSupportLevel` ($s_{\overline{P}}(u)$), `leveledWeightEnumerator`
   ($W_{\mathcal{C},(P,\pi)}(x; y_0, \dots, y_t)$), `subcodeLevel` ($\mathcal{C}_i$),
   `subcodeLevelStrict` ($\mathcal{C}_i^1$), `levelBlockWeight` ($w_{\pi_i}(u^i)$),
   `levelWeightEnumerator` ($LW_{\mathcal{C},(P,\pi)}^{(i)}$), and exact hierarchical weight
   formulas (`posetBlockWeight_eq_of_topSupportLevel`,
   `posetBlockWeight_dual_eq_of_bottomSupportLevel`, `leveledWeightEnumerator_eq_sum_level`).

## Source correspondence

* `bare_jrnl.tex`, Section 1 (`L71-162`) and Section 2.2 (`L312-348`, Eqs. (3)–(5)).
-/

public section

namespace Papers.arxiv_1202_6409

open Finset Order PosetBlock

/-! ### 1. Poset Rank, Poset Height, Levels, and Dimensions -/

section PosetLevels

variable {ι : Type*} [Fintype ι] (P : PartialOrder ι)

/-- The `1`-based chain rank $h_P(j) = \max \{|C| : C \subseteq \langle j \rangle_P \text{ chain}\}$
of an element `j` in a finite poset `(ι, P)`. -/
noncomputable def posetRank (j : ι) : ℕ :=
  @Order.strictPointHeight ι P inferInstance j + 1

theorem posetRank_def (j : ι) :
    posetRank P j = @Order.strictPointHeight ι P inferInstance j + 1 := by rfl

/-- Chain-cardinality characterization of `posetRank P j` matching Section 1 of the source. -/
theorem posetRank_eq_sSup_chain (j : ι) :
    posetRank P j =
      sSup {k : ℕ | k ≤ Fintype.card ι ∧
        ∃ C : Finset ι, (C : Set ι) ⊆ @Set.Iic ι P.toPreorder j ∧
          IsChain (fun a b ↦ P.le a b) (C : Set ι) ∧ C.card = k} := by
  rw [posetRank_def]
  exact @Order.strictPointHeight_add_one_eq_sSup_chain ι P inferInstance j

@[simp]
theorem one_le_posetRank (j : ι) : 1 ≤ posetRank P j := by
  rw [posetRank_def]; exact Nat.succ_pos _

/-- The height `h(P)` of a finite poset `(ι, P)`, equal to the maximum rank of its elements
(and `0` when `ι` is empty). -/
noncomputable def posetHeight : ℕ :=
  @Order.posetDepth ι P inferInstance

theorem posetHeight_def :
    posetHeight P = @Order.posetDepth ι P inferInstance := by rfl

/-- `posetHeight P` equals the supremum of `posetRank P j` over `j : ι`. -/
theorem posetHeight_eq_sup_posetRank :
    posetHeight P = Finset.univ.sup (posetRank P) := by
  rw [posetHeight_def, @Order.posetDepth_eq_sup_strictPointHeight_add_one ι P inferInstance]
  rfl

theorem posetRank_le_posetHeight (j : ι) : posetRank P j ≤ posetHeight P := by
  rw [posetRank_def, posetHeight_def]
  exact @Order.strictPointHeight_lt_posetDepth ι P inferInstance j

theorem posetHeight_pos_of_nonempty [Nonempty ι] : 0 < posetHeight P := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact lt_of_lt_of_le (one_le_posetRank P j) (posetRank_le_posetHeight P j)

/-- The `i`-th level $\Gamma_P^i = \{j : \iota \mid h_P(j) = i\}$ of `(ι, P)` (empty for `i = 0` or
`i > h(P)`). -/
noncomputable def posetLevel (i : ℕ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun j ↦ posetRank P j = i)

theorem posetLevel_def (i : ℕ) :
    posetLevel P i = by
      classical
      exact Finset.univ.filter (fun j ↦ posetRank P j = i) := by rfl

@[simp, grind =]
theorem mem_posetLevel_iff {i : ℕ} {j : ι} :
    j ∈ posetLevel P i ↔ posetRank P j = i := by
  classical
  simp [posetLevel_def]

@[simp]
theorem posetLevel_zero : posetLevel P 0 = ∅ := by
  ext j
  simp only [mem_posetLevel_iff, Finset.notMem_empty, iff_false]
  have h1 := one_le_posetRank P j
  omega

theorem posetLevel_eq_empty_of_posetHeight_lt {i : ℕ} (hi : posetHeight P < i) :
    posetLevel P i = ∅ := by
  ext j
  simp only [mem_posetLevel_iff, Finset.notMem_empty, iff_false]
  have hle := posetRank_le_posetHeight P j
  omega

theorem posetLevel_eq_heightLayer {i : ℕ} (hi : 1 ≤ i) :
    posetLevel P i = @Order.heightLayer ι P inferInstance (i - 1) := by
  ext j
  rw [mem_posetLevel_iff, posetRank_def, @Order.mem_heightLayer_iff ι P inferInstance]
  omega

theorem heightLayer_eq_posetLevel (h : ℕ) :
    @Order.heightLayer ι P inferInstance h = posetLevel P (h + 1) := by
  rw [posetLevel_eq_heightLayer P (by omega : 1 ≤ h + 1), Nat.add_sub_cancel]

theorem disjoint_posetLevel {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) :
    Disjoint (posetLevel P i₁) (posetLevel P i₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_posetLevel_iff P).mp h₁ |>.symm.trans ((mem_posetLevel_iff P).mp h₂))

theorem posetLevel_nonempty {i : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ posetHeight P) :
    (posetLevel P i).Nonempty := by
  rw [posetLevel_eq_heightLayer P hi1]
  rw [posetHeight_def] at hit
  exact @Order.heightLayer_nonempty_of_lt_posetDepth ι P inferInstance (i - 1) (by omega)

theorem biUnion_Icc_posetLevel [DecidableEq ι] :
    (Finset.Icc 1 (posetHeight P)).biUnion (posetLevel P) = Finset.univ := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_posetLevel_iff, Finset.mem_univ, iff_true]
  exact ⟨posetRank P j, ⟨one_le_posetRank P j, posetRank_le_posetHeight P j⟩, rfl⟩

/-- The number `m_i = |Γ_P^i|` of elements in the `i`-th level. -/
noncomputable def levelCard (i : ℕ) : ℕ := (posetLevel P i).card

theorem levelCard_def (i : ℕ) : levelCard P i = (posetLevel P i).card := by rfl

@[simp]
theorem levelCard_zero : levelCard P 0 = 0 := by
  rw [levelCard_def, posetLevel_zero, Finset.card_empty]

theorem levelCard_pos {i : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ posetHeight P) :
    0 < levelCard P i :=
  Finset.card_pos.mpr (posetLevel_nonempty P hi1 hit)

/-- Cumulative block count `m₁ + ⋯ + m_i`. Note `r_i = prefixLevelCard P (i - 1)`. -/
noncomputable def prefixLevelCard (i : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 i, levelCard P k

theorem prefixLevelCard_def (i : ℕ) :
    prefixLevelCard P i = ∑ k ∈ Finset.Icc 1 i, levelCard P k := by rfl

@[simp]
theorem prefixLevelCard_zero : prefixLevelCard P 0 = 0 := by
  rw [prefixLevelCard_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

@[simp]
theorem prefixLevelCard_one : prefixLevelCard P 1 = levelCard P 1 := by
  rw [prefixLevelCard_def, Finset.Icc_self, Finset.sum_singleton]

theorem prefixLevelCard_succ (i : ℕ) :
    prefixLevelCard P (i + 1) = prefixLevelCard P i + levelCard P (i + 1) := by
  rw [prefixLevelCard_def, prefixLevelCard_def,
    show Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), add_comm]

theorem prefixLevelCard_posetHeight :
    prefixLevelCard P (posetHeight P) = Fintype.card ι := by
  classical
  rw [prefixLevelCard_def]
  simp_rw [levelCard_def]
  rw [← Finset.card_biUnion (fun a _ b _ hne ↦ disjoint_posetLevel P hne),
    biUnion_Icc_posetLevel P, Finset.card_univ]

theorem prefixLevelCard_mono {a b : ℕ} (hab : a ≤ b) :
    prefixLevelCard P a ≤ prefixLevelCard P b :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)

private lemma prefixLevelCard_eq_posetHeight_of_ge {i : ℕ} (hi : posetHeight P ≤ i) :
    prefixLevelCard P i = Fintype.card ι := by
  rw [← prefixLevelCard_posetHeight P, prefixLevelCard_def, prefixLevelCard_def]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hi) fun k hk hkn ↦ ?_
  rw [Finset.mem_Icc] at hk hkn
  have hgt : posetHeight P < k := by omega
  rw [levelCard_def, posetLevel_eq_empty_of_posetHeight_lt P hgt, Finset.card_empty]

theorem prefixLevelCard_le_card (i : ℕ) : prefixLevelCard P i ≤ Fintype.card ι := by
  rcases le_or_gt i (posetHeight P) with hi | hi
  · exact (prefixLevelCard_mono P hi).trans_eq (prefixLevelCard_posetHeight P)
  · exact (prefixLevelCard_eq_posetHeight_of_ge P hi.le).le

/-- Suffix block count `\widehat{m_i} = m - (m₁ + ⋯ + m_i)`. -/
noncomputable def suffixLevelCard (i : ℕ) : ℕ :=
  Fintype.card ι - prefixLevelCard P i

theorem suffixLevelCard_def (i : ℕ) :
    suffixLevelCard P i = Fintype.card ι - prefixLevelCard P i := by rfl

@[simp]
theorem suffixLevelCard_zero : suffixLevelCard P 0 = Fintype.card ι := by
  rw [suffixLevelCard_def, prefixLevelCard_zero, Nat.sub_zero]

@[simp]
theorem suffixLevelCard_posetHeight : suffixLevelCard P (posetHeight P) = 0 := by
  rw [suffixLevelCard_def, prefixLevelCard_posetHeight, Nat.sub_self]

theorem suffixLevelCard_add_prefixLevelCard (i : ℕ) :
    suffixLevelCard P i + prefixLevelCard P i = Fintype.card ι := by
  rw [suffixLevelCard_def]
  exact Nat.sub_add_cancel (prefixLevelCard_le_card P i)

theorem suffixLevelCard_sub_succ (i : ℕ) :
    suffixLevelCard P i = suffixLevelCard P (i + 1) + levelCard P (i + 1) := by
  have h1 := suffixLevelCard_add_prefixLevelCard P i
  have h2 := suffixLevelCard_add_prefixLevelCard P (i + 1)
  have h3 := prefixLevelCard_succ P i
  omega

theorem suffixLevelCard_eq_sum_Ioc (i : ℕ) :
    suffixLevelCard P i = ∑ k ∈ Finset.Ioc i (posetHeight P), levelCard P k := by
  have hsub : suffixLevelCard P i + prefixLevelCard P i =
      (∑ k ∈ Finset.Ioc i (posetHeight P), levelCard P k) + prefixLevelCard P i := by
    rw [suffixLevelCard_add_prefixLevelCard, ← prefixLevelCard_posetHeight P]
    rcases le_or_gt i (posetHeight P) with hi | hi
    · have hpart : Finset.Icc 1 (posetHeight P) =
          Finset.Icc 1 i ∪ Finset.Ioc i (posetHeight P) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Ioc i (posetHeight P)) :=
        Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          rw [Finset.mem_Icc] at hk1; rw [Finset.mem_Ioc] at hk2; omega
      rw [prefixLevelCard_def, hpart, Finset.sum_union hdisj, add_comm, prefixLevelCard_def]
    · have hemp : Finset.Ioc i (posetHeight P) = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, zero_add, prefixLevelCard_posetHeight,
        prefixLevelCard_eq_posetHeight_of_ge P hi.le]
  omega

/-- Total ambient coordinate length `n = ∑ j, π j`. -/
def totalBlockDim (π : ι → ℕ) : ℕ := ∑ j : ι, π j

theorem totalBlockDim_def (π : ι → ℕ) : totalBlockDim π = ∑ j : ι, π j := by rfl

theorem card_sigma_fin_eq_totalBlockDim (π : ι → ℕ) :
    Fintype.card ((j : ι) × Fin (π j)) = totalBlockDim π := by
  simp [totalBlockDim_def, Fintype.card_sigma]

/-- Level dimension `b_i = ∑ j ∈ Γ_P^i, π j`. -/
noncomputable def levelDim (π : ι → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ posetLevel P i, π j

theorem levelDim_def (π : ι → ℕ) (i : ℕ) :
    levelDim P π i = ∑ j ∈ posetLevel P i, π j := by rfl

@[simp]
theorem levelDim_zero (π : ι → ℕ) : levelDim P π 0 = 0 := by
  rw [levelDim_def, posetLevel_zero, Finset.sum_empty]

/-- Prefix level dimension `∑ k ∈ Icc 1 i, b_k`. -/
noncomputable def prefixLevelDim (π : ι → ℕ) (i : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 i, levelDim P π k

theorem prefixLevelDim_def (π : ι → ℕ) (i : ℕ) :
    prefixLevelDim P π i = ∑ k ∈ Finset.Icc 1 i, levelDim P π k := by rfl

@[simp]
theorem prefixLevelDim_zero (π : ι → ℕ) : prefixLevelDim P π 0 = 0 := by
  rw [prefixLevelDim_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

theorem prefixLevelDim_succ (π : ι → ℕ) (i : ℕ) :
    prefixLevelDim P π (i + 1) = prefixLevelDim P π i + levelDim P π (i + 1) := by
  rw [prefixLevelDim_def, prefixLevelDim_def,
    show Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), add_comm]

theorem prefixLevelDim_posetHeight (π : ι → ℕ) :
    prefixLevelDim P π (posetHeight P) = totalBlockDim π := by
  classical
  rw [prefixLevelDim_def, totalBlockDim_def]
  simp_rw [levelDim_def]
  rw [← Finset.sum_biUnion (fun a _ b _ hne ↦ disjoint_posetLevel P hne), biUnion_Icc_posetLevel P]

theorem prefixLevelDim_le_totalBlockDim (π : ι → ℕ) (i : ℕ) :
    prefixLevelDim P π i ≤ totalBlockDim π := by
  classical
  rw [← prefixLevelDim_posetHeight P π, prefixLevelDim_def, prefixLevelDim_def]
  rcases le_or_gt i (posetHeight P) with hi | hi
  · exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hi)
  · refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hi.le) fun k hk hkn ↦ ?_).symm.le
    rw [Finset.mem_Icc] at hk hkn
    rw [levelDim_def, posetLevel_eq_empty_of_posetHeight_lt P (by omega), Finset.sum_empty]

/-- Suffix level dimension `\widehat{b_i} = n - (b₁ + ⋯ + b_i)`. -/
noncomputable def suffixLevelDim (π : ι → ℕ) (i : ℕ) : ℕ :=
  totalBlockDim π - prefixLevelDim P π i

theorem suffixLevelDim_def (π : ι → ℕ) (i : ℕ) :
    suffixLevelDim P π i = totalBlockDim π - prefixLevelDim P π i := by rfl

@[simp]
theorem suffixLevelDim_zero (π : ι → ℕ) : suffixLevelDim P π 0 = totalBlockDim π := by
  rw [suffixLevelDim_def, prefixLevelDim_zero, Nat.sub_zero]

@[simp]
theorem suffixLevelDim_posetHeight (π : ι → ℕ) : suffixLevelDim P π (posetHeight P) = 0 := by
  rw [suffixLevelDim_def, prefixLevelDim_posetHeight, Nat.sub_self]

theorem suffixLevelDim_add_prefixLevelDim (π : ι → ℕ) (i : ℕ) :
    suffixLevelDim P π i + prefixLevelDim P π i = totalBlockDim π := by
  rw [suffixLevelDim_def]
  exact Nat.sub_add_cancel (prefixLevelDim_le_totalBlockDim P π i)

theorem suffixLevelDim_sub_succ (π : ι → ℕ) (i : ℕ) :
    suffixLevelDim P π i = suffixLevelDim P π (i + 1) + levelDim P π (i + 1) := by
  have h1 := suffixLevelDim_add_prefixLevelDim P π i
  have h2 := suffixLevelDim_add_prefixLevelDim P π (i + 1)
  have h3 := prefixLevelDim_succ P π i
  omega

theorem suffixLevelDim_eq_sum_Ioc (π : ι → ℕ) (i : ℕ) :
    suffixLevelDim P π i = ∑ k ∈ Finset.Ioc i (posetHeight P), levelDim P π k := by
  have hsub : suffixLevelDim P π i + prefixLevelDim P π i =
      (∑ k ∈ Finset.Ioc i (posetHeight P), levelDim P π k) + prefixLevelDim P π i := by
    rw [suffixLevelDim_add_prefixLevelDim, ← prefixLevelDim_posetHeight P π]
    rcases le_or_gt i (posetHeight P) with hi | hi
    · have hpart : Finset.Icc 1 (posetHeight P) =
          Finset.Icc 1 i ∪ Finset.Ioc i (posetHeight P) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Ioc i (posetHeight P)) :=
        Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          rw [Finset.mem_Icc] at hk1; rw [Finset.mem_Ioc] at hk2; omega
      rw [prefixLevelDim_def, hpart, Finset.sum_union hdisj, add_comm, prefixLevelDim_def]
    · have hemp : Finset.Ioc i (posetHeight P) = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, zero_add, prefixLevelDim_def, prefixLevelDim_def]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : posetHeight P ≤ i))
        fun k hk hkn ↦ ?_
      rw [Finset.mem_Icc] at hk hkn
      rw [levelDim_def, posetLevel_eq_empty_of_posetHeight_lt P (by omega), Finset.sum_empty]
  omega

end PosetLevels

/-! ### 2. Hierarchical Posets, Equal Level Dimensions, and Natural Labeling -/

section HierarchicalAndEqualDims

variable {ι : Type*} [Fintype ι] (P : PartialOrder ι)

/-- Predicate stating that `(ι, P)` is a hierarchical finite poset (`Order.IsHierarchicalPoset`).
-/
def IsHierarchical : Prop :=
  @Order.IsHierarchicalPoset ι P inferInstance

theorem isHierarchical_def :
    IsHierarchical P ↔ @Order.IsHierarchicalPoset ι P inferInstance := by rfl

@[simp, grind =]
theorem isHierarchical_iff :
    IsHierarchical P ↔
      ∀ ⦃i : ℕ⦄ ⦃x y : ι⦄, x ∈ posetLevel P i → y ∈ posetLevel P (i + 1) → P.le x y := by
  rw [isHierarchical_def, @Order.isHierarchicalPoset_iff ι P inferInstance]
  refine ⟨fun h i x y hx hy ↦ ?_, fun h k x y hx hy ↦ ?_⟩
  · have hi1 : 1 ≤ i := by
      have := one_le_posetRank P x
      rw [(mem_posetLevel_iff P).mp hx] at this
      exact this
    rw [posetLevel_eq_heightLayer P hi1] at hx
    rw [posetLevel_eq_heightLayer P (by omega), show i + 1 - 1 = i - 1 + 1 by omega] at hy
    exact h hx hy
  · rw [heightLayer_eq_posetLevel P k] at hx
    rw [heightLayer_eq_posetLevel P (k + 1)] at hy
    exact h hx hy

theorem isHierarchical_iff_rank_lt :
    IsHierarchical P ↔ ∀ ⦃x y : ι⦄, posetRank P x < posetRank P y → P.le x y := by
  rw [isHierarchical_def,
    @Order.isHierarchicalPoset_iff_forall_strictPointHeight_lt ι P inferInstance]
  refine ⟨fun h x y hxy ↦ h (by rw [posetRank_def, posetRank_def] at hxy; omega),
    fun h x y hxy ↦ h (by rw [posetRank_def, posetRank_def]; omega)⟩

theorem IsHierarchical.le_of_rank_lt {P : PartialOrder ι} (hP : IsHierarchical P)
    {x y : ι} (hxy : posetRank P x < posetRank P y) : P.le x y :=
  (isHierarchical_iff_rank_lt P).mp hP hxy

end HierarchicalAndEqualDims

theorem isHierarchical_discreteOrder (ι : Type*) [Fintype ι] :
    IsHierarchical (PosetCode.discreteOrder ι) := by
  rw [isHierarchical_iff]
  intro i x y hx hy
  exfalso
  have h1 : posetRank (PosetCode.discreteOrder ι) x = 1 := by
    rw [posetRank_def]
    have h0 : @Order.strictPointHeight ι (PosetCode.discreteOrder ι) inferInstance x = 0 :=
      (@Order.strictPointHeight_eq_zero_iff_isMin ι (PosetCode.discreteOrder ι) inferInstance x).mpr
        fun z hzx ↦ (PosetCode.discreteOrder_le_iff x z).mpr
          ((PosetCode.discreteOrder_le_iff z x).mp hzx).symm
    rw [h0]
  have h2 : posetRank (PosetCode.discreteOrder ι) y = 1 := by
    rw [posetRank_def]
    have h0 : @Order.strictPointHeight ι (PosetCode.discreteOrder ι) inferInstance y = 0 :=
      (@Order.strictPointHeight_eq_zero_iff_isMin ι (PosetCode.discreteOrder ι) inferInstance y).mpr
        fun z hzy ↦ (PosetCode.discreteOrder_le_iff y z).mpr
          ((PosetCode.discreteOrder_le_iff z y).mp hzy).symm
    rw [h0]
  rw [(mem_posetLevel_iff _).mp hx] at h1
  rw [(mem_posetLevel_iff _).mp hy] at h2
  omega

theorem isHierarchical_of_linearOrder {ι : Type*} [LinearOrder ι] [Fintype ι] :
    IsHierarchical (inferInstance : PartialOrder ι) :=
  (isHierarchical_def _).mpr Order.IsHierarchicalPoset.of_linearOrder

section HierarchicalDualAndEqualDims

variable {ι : Type*} [Fintype ι] (P : PartialOrder ι)

theorem IsHierarchical.dualOrder {P : PartialOrder ι} (hP : IsHierarchical P) :
    IsHierarchical (PosetBlock.dualOrder P) := by
  have hHP : @Order.IsHierarchicalPoset ι P inferInstance := (isHierarchical_def P).mp hP
  have hdual : @Order.IsHierarchicalPoset ιᵒᵈ (@OrderDual.instPartialOrder ι P) inferInstance :=
    @Order.IsHierarchicalPoset.instOrderDual ι P inferInstance hHP
  let e : @OrderIso ιᵒᵈ ι (@OrderDual.instPartialOrder ι P).toLE
      (PosetBlock.dualOrder P).toLE :=
    { toFun := OrderDual.ofDual
      invFun := OrderDual.toDual
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        change (PosetBlock.dualOrder P).le (OrderDual.ofDual a) (OrderDual.ofDual b) ↔
          (@OrderDual.instPartialOrder ι P).le a b
        rw [PosetBlock.dualOrder_le_iff]; rfl }
  exact (isHierarchical_def _).mpr
    ((@OrderIso.isHierarchicalPoset_iff ιᵒᵈ ι (@OrderDual.instPartialOrder ι P) inferInstance
      (PosetBlock.dualOrder P) inferInstance e).mp hdual)

theorem posetHeight_dualOrder (P : PartialOrder ι) :
    posetHeight (PosetBlock.dualOrder P) = posetHeight P := by
  rw [posetHeight_def, posetHeight_def,
    @Order.posetDepth_def ι (PosetBlock.dualOrder P) inferInstance,
    @Order.posetDepth_def ι P inferInstance]
  congr 1; ext m
  refine ⟨fun ⟨hm, f, hf⟩ ↦ ⟨hm, fun i ↦ f i.rev, fun _ _ hij ↦ ?_⟩,
    fun ⟨hm, g, hg⟩ ↦ ⟨hm, fun i ↦ g i.rev, fun _ _ hij ↦ ?_⟩⟩
  · exact (PosetBlock.dualOrder_lt_iff P _ _).mp (hf (Fin.rev_lt_rev.mpr hij))
  · exact (PosetBlock.dualOrder_lt_iff P _ _).mpr (hg (Fin.rev_lt_rev.mpr hij))

theorem posetRank_dualOrder {P : PartialOrder ι} (hP : IsHierarchical P) (j : ι) :
    posetRank (PosetBlock.dualOrder P) j = posetHeight P + 1 - posetRank P j := by
  have hHP : @Order.IsHierarchicalPoset ι P inferInstance := (isHierarchical_def P).mp hP
  have heq : @Order.strictPointHeight ι (PosetBlock.dualOrder P) inferInstance j =
      @Order.strictPointHeight ιᵒᵈ (@OrderDual.instPartialOrder ι P) inferInstance
        (OrderDual.toDual j) := by
    have hiso := @OrderIso.strictPointHeight_apply ι ιᵒᵈ (PosetBlock.dualOrder P) inferInstance
      (@OrderDual.instPartialOrder ι P) inferInstance (PosetBlock.dualOrderToOrderDual P) j
    rw [PosetBlock.dualOrderToOrderDual_apply] at hiso
    exact hiso.symm
  rw [posetRank_def, heq,
    @Order.IsHierarchicalPoset.strictPointHeight_toDual ι P inferInstance hHP j,
    posetHeight_def, posetRank_def]
  have hlt := @Order.strictPointHeight_lt_posetDepth ι P inferInstance j
  omega

/-- Predicate stating that blocks at every level of `(ι, P)` have equal dimensions under `π`. -/
def EqualLevelDims (π : ι → ℕ) : Prop :=
  ∀ i : ℕ, ∀ j₁ ∈ posetLevel P i, ∀ j₂ ∈ posetLevel P i, π j₁ = π j₂

theorem equalLevelDims_def (π : ι → ℕ) :
    EqualLevelDims P π ↔ ∀ i : ℕ, ∀ j₁ ∈ posetLevel P i, ∀ j₂ ∈ posetLevel P i, π j₁ = π j₂ := by
  rfl

/-- Canonical representative block dimension `d_i` at level `i` (equal to `0` if level `i` is
empty). -/
noncomputable def commonBlockDim (π : ι → ℕ) (i : ℕ) : ℕ := by
  classical
  exact if h : (posetLevel P i).Nonempty then π h.choose else 0

theorem commonBlockDim_eq {P : PartialOrder ι} {π : ι → ℕ} (hπ : EqualLevelDims P π)
    {i : ℕ} {j : ι} (hj : j ∈ posetLevel P i) :
    π j = commonBlockDim P π i := by
  classical
  have hne : (posetLevel P i).Nonempty := ⟨j, hj⟩
  rw [commonBlockDim]
  split_ifs
  exact hπ i j hj _ hne.choose_spec

theorem levelDim_eq_mul_commonBlockDim {P : PartialOrder ι} {π : ι → ℕ}
    {d : ℕ → ℕ} {i : ℕ} (hd : ∀ j ∈ posetLevel P i, π j = d i) :
    levelDim P π i = levelCard P i * d i := by
  rw [levelDim_def, Finset.sum_congr rfl hd, Finset.sum_const, smul_eq_mul, levelCard_def]

theorem dualOrder_posetLevel_eq {P : PartialOrder ι} (hP : IsHierarchical P)
    {i : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ posetHeight P) :
    posetLevel (PosetBlock.dualOrder P) i = posetLevel P (posetHeight P + 1 - i) := by
  ext j
  rw [mem_posetLevel_iff, mem_posetLevel_iff, posetRank_dualOrder hP]
  have h1 := one_le_posetRank P j
  have h2 := posetRank_le_posetHeight P j
  omega

theorem EqualLevelDims.dualOrder {P : PartialOrder ι} {π : ι → ℕ}
    (hP : IsHierarchical P) (hπ : EqualLevelDims P π) :
    EqualLevelDims (PosetBlock.dualOrder P) π := by
  intro i j₁ hj₁ j₂ hj₂
  have hi1 : 1 ≤ i := by
    have := one_le_posetRank (PosetBlock.dualOrder P) j₁
    rw [(mem_posetLevel_iff _).mp hj₁] at this; exact this
  have hit : i ≤ posetHeight P := by
    have := posetRank_le_posetHeight (PosetBlock.dualOrder P) j₁
    rw [(mem_posetLevel_iff _).mp hj₁, posetHeight_dualOrder] at this; exact this
  rw [dualOrder_posetLevel_eq hP hi1 hit] at hj₁ hj₂
  exact hπ (posetHeight P + 1 - i) j₁ hj₁ j₂ hj₂

end HierarchicalDualAndEqualDims

/-- **Natural labeling order isomorphism** (`Section 1` of the source): any finite poset `(ι, P)`
is order-isomorphic to a partial order on `Fin (Fintype.card ι)` whose levels occupy contiguous
intervals `{r_i, ..., r_i + m_i - 1}` (`0`-indexed). -/
theorem exists_naturalLabeling {ι : Type*} [Fintype ι] (P : PartialOrder ι) :
    ∃ (Q : PartialOrder (Fin (Fintype.card ι)))
      (e : @OrderIso ι (Fin (Fintype.card ι)) P.toLE Q.toLE),
      ∀ i : ℕ, ∀ j ∈ posetLevel P i,
        prefixLevelCard P (i - 1) ≤ (e j).1 ∧ (e j).1 < prefixLevelCard P i := by
  classical
  let m := Fintype.card ι
  let levelEquiv : ∀ i : ℕ, ↥(posetLevel P i) ≃ Fin (levelCard P i) :=
    fun i ↦ Fintype.equivFinOfCardEq (Fintype.card_coe (posetLevel P i))
  let fwdVal : ι → ℕ := fun x ↦
    prefixLevelCard P (posetRank P x - 1) +
      (levelEquiv (posetRank P x) ⟨x, (mem_posetLevel_iff P).mpr rfl⟩).1
  let fwd : ι → Fin m := fun x ↦
    ⟨fwdVal x, by
      have hi1 := one_le_posetRank P x
      have hlt := (levelEquiv (posetRank P x) ⟨x, (mem_posetLevel_iff P).mpr rfl⟩).isLt
      have hs := prefixLevelCard_succ P (posetRank P x - 1)
      rw [Nat.sub_add_cancel hi1] at hs
      have hle := prefixLevelCard_le_card P (posetRank P x)
      dsimp only [fwdVal]
      omega⟩
  have hcast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (z : ι) (hz₁ : z ∈ posetLevel P k₁)
      (hz₂ : z ∈ posetLevel P k₂),
      (levelEquiv k₁ ⟨z, hz₁⟩).1 = (levelEquiv k₂ ⟨z, hz₂⟩).1 := by
    rintro k₁ k₂ rfl z _ _; rfl
  have hfwd_inj : Function.Injective fwd := by
    intro x y hxy
    have hx : fwdVal x = fwdVal y := Fin.ext_iff.mp hxy
    by_cases hrank : posetRank P x = posetRank P y
    · have hy_idx := hcast hrank.symm y ((mem_posetLevel_iff P).mpr rfl)
        ((mem_posetLevel_iff P).mpr hrank.symm)
      have hpref : prefixLevelCard P (posetRank P x - 1) =
          prefixLevelCard P (posetRank P y - 1) :=
        congrArg (fun k ↦ prefixLevelCard P (k - 1)) hrank
      have hsub_idx :
          (levelEquiv (posetRank P x) ⟨x, (mem_posetLevel_iff P).mpr rfl⟩).1 =
            (levelEquiv (posetRank P x) ⟨y, (mem_posetLevel_iff P).mpr hrank.symm⟩).1 := by
        dsimp only [fwdVal] at hx
        omega
      have hsub := (levelEquiv (posetRank P x)).injective (Fin.ext hsub_idx)
      exact congrArg Subtype.val hsub
    · rcases lt_or_gt_of_ne hrank with hlt | hlt
      · have hle : posetRank P x ≤ posetRank P y - 1 := by omega
        have hx_lt := (levelEquiv (posetRank P x) ⟨x, (mem_posetLevel_iff P).mpr rfl⟩).isLt
        have h1 := prefixLevelCard_succ P (posetRank P x - 1)
        rw [Nat.sub_add_cancel (one_le_posetRank P x)] at h1
        have hmono := prefixLevelCard_mono P hle
        dsimp only [fwdVal] at hx
        omega
      · have hle : posetRank P y ≤ posetRank P x - 1 := by omega
        have hy_lt := (levelEquiv (posetRank P y) ⟨y, (mem_posetLevel_iff P).mpr rfl⟩).isLt
        have h1 := prefixLevelCard_succ P (posetRank P y - 1)
        rw [Nat.sub_add_cancel (one_le_posetRank P y)] at h1
        have hmono := prefixLevelCard_mono P hle
        dsimp only [fwdVal] at hx
        omega
  let eEquiv : ι ≃ Fin m :=
    Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card fwd).mpr
      ⟨hfwd_inj, (Fintype.card_fin m).symm⟩)
  let Q : PartialOrder (Fin m) :=
    { le := fun a b ↦ P.le (eEquiv.symm a) (eEquiv.symm b)
      lt := fun a b ↦ P.lt (eEquiv.symm a) (eEquiv.symm b)
      le_refl := fun a ↦ P.le_refl _
      le_trans := fun a b c hab hbc ↦ P.le_trans _ _ _ hab hbc
      lt_iff_le_not_ge := fun a b ↦ P.lt_iff_le_not_ge _ _
      le_antisymm := fun a b hab hba ↦ eEquiv.symm.injective (P.le_antisymm _ _ hab hba) }
  let e : @OrderIso ι (Fin m) P.toLE Q.toLE :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {a b} ↦ by
        change P.le (eEquiv.symm (eEquiv a)) (eEquiv.symm (eEquiv b)) ↔ P.le a b
        simp only [Equiv.symm_apply_apply] }
  refine ⟨Q, e, fun i j hj ↦ ?_⟩
  have hr : posetRank P j = i := (mem_posetLevel_iff P).mp hj
  have hev : (e j).1 = fwdVal j := rfl
  rw [hev]
  dsimp only [fwdVal]
  have hlt := (levelEquiv (posetRank P j) ⟨j, (mem_posetLevel_iff P).mpr rfl⟩).isLt
  have hi1 : 1 ≤ i := hr ▸ one_le_posetRank P j
  have h1 := prefixLevelCard_succ P (i - 1)
  rw [Nat.sub_add_cancel hi1] at h1
  have hpref : prefixLevelCard P (posetRank P j - 1) = prefixLevelCard P (i - 1) :=
    congrArg (fun k ↦ prefixLevelCard P (k - 1)) hr
  have hcard_eq : levelCard P (posetRank P j) = levelCard P i := congrArg (levelCard P) hr
  omega

/-- Linear isometry induced by the natural labeling `e` from `(ι, P, π)` to
`(Fin m, Q, π ∘ e⁻¹)`, preserving Euclidean dot product, poset-block weight, and admitting
MacWilliams-type identities. -/
noncomputable def naturalLabelingLinearEquiv {ι κ : Type*}
    {P : PartialOrder ι} {Q : PartialOrder κ} (π : ι → ℕ) {F : Type*} [Semiring F]
    (e : @OrderIso ι κ P.toLE Q.toLE) :
    (((i : ι) × Fin (π i)) → F) ≃ₗ[F] (((j : κ) × Fin (π (e.toEquiv.symm j))) → F) :=
  PosetBlock.blockPermEquiv π e.toEquiv

theorem naturalLabelingLinearEquiv_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : PartialOrder ι} {Q : PartialOrder κ} (π : ι → ℕ) {F : Type*} [Semiring F]
    (e : @OrderIso ι κ P.toLE Q.toLE) (u v : ((i : ι) × Fin (π i)) → F) :
    naturalLabelingLinearEquiv π e u ⬝ᵥ naturalLabelingLinearEquiv π e v = u ⬝ᵥ v :=
  PosetBlock.dotProduct_blockPermEquiv π e.toEquiv u v

theorem naturalLabelingLinearEquiv_weight {ι κ : Type*}
    {P : PartialOrder ι} {Q : PartialOrder κ} (π : ι → ℕ) {F : Type*} [Semiring F]
    (e : @OrderIso ι κ P.toLE Q.toLE) (u : ((i : ι) × Fin (π i)) → F) :
    posetBlockWeight Q (fun j ↦ π (e.toEquiv.symm j)) (naturalLabelingLinearEquiv π e u) =
      posetBlockWeight P π u :=
  PosetBlock.posetBlockWeight_blockPermEquiv π e u

/-! ### 3. Support Levels, Subcodes, and Leveled Weight Enumerators -/

section LeveledEnumerators

variable {ι : Type*} [Fintype ι]

/-- The highest level `s_P(u) = max {i : u^i ≠ 0}` (with `s_P(0) = 0`) of `blockSupport π u`. -/
noncomputable def topSupportLevel (P : PartialOrder ι) (π : ι → ℕ) {A : Type*} [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j ↦ j ∈ blockSupport π u)).sup (posetRank P)

theorem topSupportLevel_def (P : PartialOrder ι) (π : ι → ℕ) {A : Type*} [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) :
    topSupportLevel P π u = by
      classical
      exact (Finset.univ.filter (fun j ↦ j ∈ blockSupport π u)).sup (posetRank P) := by rfl

@[simp]
theorem topSupportLevel_zero (P : PartialOrder ι) (π : ι → ℕ) {A : Type*} [Zero A] :
    topSupportLevel P π (0 : ((i : ι) × Fin (π i)) → A) = 0 := by
  classical
  simp [topSupportLevel_def]

@[simp]
theorem topSupportLevel_eq_zero_iff (P : PartialOrder ι) (π : ι → ℕ) {A : Type*} [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) :
    topSupportLevel P π u = 0 ↔ u = 0 := by
  classical
  rw [topSupportLevel_def, ← blockSupport_eq_empty_iff π u, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · have hle := Finset.le_sup (f := posetRank P)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    rw [h] at hle
    exact absurd (one_le_posetRank P j |>.trans hle) (by omega)
  · have hemp : Finset.univ.filter (fun j ↦ j ∈ blockSupport π u) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; exact h j
    rw [hemp, Finset.sup_empty, bot_eq_zero]

theorem topSupportLevel_le_posetHeight (P : PartialOrder ι) (π : ι → ℕ) {A : Type*} [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) :
    topSupportLevel P π u ≤ posetHeight P := by
  classical
  rw [topSupportLevel_def]
  exact Finset.sup_le fun j _ ↦ posetRank_le_posetHeight P j

theorem topSupportLevel_le_iff (P : PartialOrder ι) (π : ι → ℕ) {A : Type*} [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) (i : ℕ) :
    topSupportLevel P π u ≤ i ↔ ∀ j : ι, i < posetRank P j → blockSlice π u j = 0 := by
  classical
  rw [topSupportLevel_def, Finset.sup_le_iff]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · by_contra hne
    have hle := h j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, (mem_blockSupport_iff π u j).mpr hne⟩)
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_blockSupport_iff] at hj
    by_contra! hgt
    exact hj (h j hgt)

theorem topSupportLevel_eq_iff (P : PartialOrder ι) (π : ι → ℕ) {A : Type*} [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) {i : ℕ} (hi : 1 ≤ i) :
    topSupportLevel P π u = i ↔
      (∀ j : ι, i < posetRank P j → blockSlice π u j = 0) ∧
        ∃ j ∈ posetLevel P i, blockSlice π u j ≠ 0 := by
  classical
  refine ⟨fun h ↦ ⟨(topSupportLevel_le_iff P π u i).mp h.le, ?_⟩, fun ⟨hle, j₀, hj₀, hne⟩ ↦ ?_⟩
  · have hu0 : u ≠ 0 := fun hz ↦ by rw [hz, topSupportLevel_zero] at h; omega
    obtain ⟨j₀, hj₀⟩ := Set.nonempty_iff_ne_empty.mpr ((blockSupport_eq_empty_iff π u).not.mpr hu0)
    have hne : (Finset.univ.filter (fun j ↦ j ∈ blockSupport π u)).Nonempty :=
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
    obtain ⟨j, hjf, hsup⟩ :=
      Finset.exists_mem_eq_sup (Finset.univ.filter (fun j ↦ j ∈ blockSupport π u)) hne (posetRank P)
    rw [Finset.mem_filter] at hjf
    refine ⟨j, (mem_posetLevel_iff P).mpr ?_, (mem_blockSupport_iff π u j).mp hjf.2⟩
    rw [← topSupportLevel_def P π u] at hsup
    exact hsup.symm.trans h
  · refine le_antisymm ((topSupportLevel_le_iff P π u i).mpr hle) ?_
    have hj₀' := (mem_posetLevel_iff P).mp hj₀
    rw [topSupportLevel_def, ← hj₀']
    exact Finset.le_sup (f := posetRank P)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, (mem_blockSupport_iff π u j₀).mpr hne⟩)

/-- The lowest active level `s_{\overline{P}}(u) = min {i : u^i ≠ 0}` (with `s_{\overline{P}}(0) =
posetHeight P + 1`). -/
noncomputable def bottomSupportLevel (P : PartialOrder ι) (π : ι → ℕ) {A : Type*} [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) : ℕ := by
  classical
  let s := Finset.univ.filter (fun j ↦ j ∈ blockSupport π u)
  exact if h : s.Nonempty then
    (s.image (posetRank P)).min' (h.image _)
  else posetHeight P + 1

theorem bottomSupportLevel_def (P : PartialOrder ι) (π : ι → ℕ) {A : Type*} [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) :
    bottomSupportLevel P π u = by
      classical
      let s := Finset.univ.filter (fun j ↦ j ∈ blockSupport π u)
      exact if h : s.Nonempty then
        (s.image (posetRank P)).min' (h.image _)
      else posetHeight P + 1 := by rfl

@[simp]
theorem bottomSupportLevel_zero (P : PartialOrder ι) (π : ι → ℕ) {A : Type*} [Zero A] :
    bottomSupportLevel P π (0 : ((i : ι) × Fin (π i)) → A) = posetHeight P + 1 := by
  classical
  simp [bottomSupportLevel_def]

theorem bottomSupportLevel_eq_iff (P : PartialOrder ι) (π : ι → ℕ) {A : Type*} [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) {i : ℕ} (hit : i ≤ posetHeight P) :
    bottomSupportLevel P π u = i ↔
      (∀ j : ι, posetRank P j < i → blockSlice π u j = 0) ∧
        ∃ j ∈ posetLevel P i, blockSlice π u j ≠ 0 := by
  classical
  let s := Finset.univ.filter (fun j ↦ j ∈ blockSupport π u)
  rw [bottomSupportLevel_def]
  change (if h : s.Nonempty then (s.image (posetRank P)).min' (h.image _) else posetHeight P + 1) =
      i ↔ _
  split_ifs with hs
  · refine ⟨fun hmin ↦ ⟨fun j hj ↦ ?_, ?_⟩, fun ⟨hzero, j₀, hj₀, hne⟩ ↦ ?_⟩
    · by_contra hne
      have hmem : posetRank P j ∈ s.image (posetRank P) := Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, (mem_blockSupport_iff π u j).mpr hne⟩)
      have hle := Finset.min'_le _ _ hmem
      omega
    · have hmem := Finset.min'_mem (s.image (posetRank P)) (hs.image _)
      rw [hmin, Finset.mem_image] at hmem
      obtain ⟨j, hj, hr⟩ := hmem
      exact ⟨j, (mem_posetLevel_iff P).mpr hr,
        (mem_blockSupport_iff π u j).mp (Finset.mem_filter.mp hj).2⟩
    · refine le_antisymm ?_ (Finset.le_min' _ _ _ ?_)
      · exact Finset.min'_le _ _ (Finset.mem_image.mpr
          ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀,
            (mem_blockSupport_iff π u j₀).mpr hne⟩, (mem_posetLevel_iff P).mp hj₀⟩)
      · intro r hr
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
        by_contra! hlt
        exact (mem_blockSupport_iff π u j).mp (Finset.mem_filter.mp hj).2 (hzero j hlt)
  · refine ⟨fun h ↦ by omega, fun ⟨_, j₀, _, hne⟩ ↦ ?_⟩
    exact (hs ⟨j₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ j₀, (mem_blockSupport_iff π u j₀).mpr hne⟩⟩).elim

theorem topSupportLevel_dualOrder {P : PartialOrder ι} (hP : IsHierarchical P)
    (π : ι → ℕ) {A : Type*} [Zero A] (u : ((i : ι) × Fin (π i)) → A) :
    topSupportLevel (PosetBlock.dualOrder P) π u =
      posetHeight P + 1 - bottomSupportLevel P π u := by
  by_cases hu : u = 0
  · subst hu; simp
  · classical
    let s := Finset.univ.filter (fun j ↦ j ∈ blockSupport π u)
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ := Set.nonempty_iff_ne_empty.mpr ((blockSupport_eq_empty_iff π u).not.mpr hu)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    obtain ⟨j₀, hj₀, hj₀_max⟩ := Finset.exists_mem_eq_sup s hs (posetRank (PosetBlock.dualOrder P))
    have htop :
        topSupportLevel (PosetBlock.dualOrder P) π u = posetRank (PosetBlock.dualOrder P) j₀ :=
      hj₀_max
    have hbot : bottomSupportLevel P π u = posetRank P j₀ := by
      rw [bottomSupportLevel_def]; change (if h : s.Nonempty then _ else _) = _
      split_ifs
      refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj₀)) ?_
      refine Finset.le_min' _ _ _ ?_
      intro r hr
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      have hsup_le : posetRank (PosetBlock.dualOrder P) j ≤
          posetRank (PosetBlock.dualOrder P) j₀ :=
        hj₀_max ▸ Finset.le_sup (f := posetRank (PosetBlock.dualOrder P)) hj
      rw [posetRank_dualOrder hP j, posetRank_dualOrder hP j₀] at hsup_le
      have hj1 := posetRank_le_posetHeight P j
      have hj0 := posetRank_le_posetHeight P j₀
      omega
    rw [htop, hbot, posetRank_dualOrder hP j₀]

/-- The number of nonzero blocks of `u` at level `i`, i.e., `w_{\pi_i}(u^i)`. -/
noncomputable def levelBlockWeight (P : PartialOrder ι) (π : ι → ℕ) {A : Type*} [Zero A]
    (i : ℕ) (u : ((j : ι) × Fin (π j)) → A) : ℕ := by
  classical
  exact (Finset.univ.filter fun j ↦ j ∈ posetLevel P i ∧ blockSlice π u j ≠ 0).card

theorem levelBlockWeight_def (P : PartialOrder ι) (π : ι → ℕ) {A : Type*} [Zero A]
    (i : ℕ) (u : ((j : ι) × Fin (π j)) → A) :
    levelBlockWeight P π i u = by
      classical
      exact (Finset.univ.filter fun j ↦ j ∈ posetLevel P i ∧ blockSlice π u j ≠ 0).card := by rfl

theorem levelBlockWeight_le_levelCard (P : PartialOrder ι) (π : ι → ℕ) {A : Type*} [Zero A]
    (i : ℕ) (u : ((j : ι) × Fin (π j)) → A) :
    levelBlockWeight P π i u ≤ levelCard P i := by
  classical
  rw [levelBlockWeight_def, levelCard_def]
  exact Finset.card_le_card fun _ hj ↦ (Finset.mem_filter.mp hj).2.1

theorem levelBlockWeight_pos_of_topSupportLevel {P : PartialOrder ι} (π : ι → ℕ)
    {A : Type*} [Zero A] {u : ((j : ι) × Fin (π j)) → A} {i : ℕ} (hi : 1 ≤ i)
    (ht : topSupportLevel P π u = i) : 0 < levelBlockWeight P π i u := by
  classical
  obtain ⟨j, hj, hne⟩ := ((topSupportLevel_eq_iff P π u hi).mp ht).2
  rw [levelBlockWeight_def, Finset.card_pos]
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hne⟩⟩

theorem levelBlockWeight_pos_of_bottomSupportLevel {P : PartialOrder ι} (π : ι → ℕ)
    {A : Type*} [Zero A] {u : ((j : ι) × Fin (π j)) → A} {i : ℕ}
    (hit : i ≤ posetHeight P) (hb : bottomSupportLevel P π u = i) :
    0 < levelBlockWeight P π i u := by
  classical
  obtain ⟨j, hj, hne⟩ := ((bottomSupportLevel_eq_iff P π u hit).mp hb).2
  rw [levelBlockWeight_def, Finset.card_pos]
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hne⟩⟩

private lemma posetBlockWeight_eq_of_topSupportLevel_aux [P : PartialOrder ι]
    [Order.IsHierarchicalPoset ι] (π : ι → ℕ) {A : Type*} [Zero A]
    {u : ((j : ι) × Fin (π j)) → A} {i : ℕ} (hi : 1 ≤ i) (ht : topSupportLevel P π u = i) :
    posetBlockWeight P π u = prefixLevelCard P (i - 1) + levelBlockWeight P π i u := by
  classical
  obtain ⟨hle, j₀, hj₀, hne⟩ := (topSupportLevel_eq_iff P π u hi).mp ht
  have hmax : ∀ y ∈ blockSupport π u, Order.strictPointHeight y ≤ i - 1 := fun y hy ↦ by
    by_contra! hgt
    have hgt' : i < posetRank P y := by rw [posetRank_def]; omega
    exact (mem_blockSupport_iff π u y).mp hy (hle y hgt')
  have hex : ∃ y ∈ blockSupport π u, Order.strictPointHeight y = i - 1 := by
    refine ⟨j₀, (mem_blockSupport_iff π u j₀).mpr hne, ?_⟩
    have hr := (mem_posetLevel_iff P).mp hj₀
    rw [posetRank_def] at hr; omega
  rw [posetBlockWeight_def, posetBlockSupport_def]
  have hcoe : Nat.card ↥(@lowerClosure ι P.toPreorder (blockSupport π u)) =
      Nat.card (@lowerClosure ι P.toPreorder (blockSupport π u) : Set ι) := rfl
  rw [hcoe, Order.IsHierarchicalPoset.natCard_lowerClosure_eq hmax hex]
  have hsum :
      ∑ k ∈ Finset.range (i - 1), (Order.heightLayer ι k).card = prefixLevelCard P (i - 1) := by
    rw [prefixLevelCard_def]
    refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
        by rw [Finset.mem_Icc] at hk; omega⟩) (fun k _ ↦ ?_)
    · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · rw [levelCard_def, heightLayer_eq_posetLevel P k]
  have htop : Nat.card ↥(blockSupport π u ∩ (Order.heightLayer ι (i - 1) : Set ι)) =
      levelBlockWeight P π i u := by
    rw [levelBlockWeight_def]
    let f : Finset ι := Finset.univ.filter fun j ↦ j ∈ posetLevel P i ∧ blockSlice π u j ≠ 0
    have hf : (f : Set ι) = blockSupport π u ∩ (Order.heightLayer ι (i - 1) : Set ι) := by
      ext j; simp only [f, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and,
        Set.mem_inter_iff, mem_blockSupport_iff, Finset.mem_coe, posetLevel_eq_heightLayer P hi]
      exact and_comm
    rw [← hf]
    exact Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset f)
  rw [hsum, htop]

/-- In a hierarchical poset, if `s_P(u) = i ≥ 1`, then
`w_{(P,π)}(u) = r_i + w_{\pi_i}(u^i)`. -/
theorem posetBlockWeight_eq_of_topSupportLevel {P : PartialOrder ι} (hP : IsHierarchical P)
    (π : ι → ℕ) {A : Type*} [Zero A] {u : ((j : ι) × Fin (π j)) → A} {i : ℕ} (hi : 1 ≤ i)
    (ht : topSupportLevel P π u = i) :
    posetBlockWeight P π u = prefixLevelCard P (i - 1) + levelBlockWeight P π i u :=
  @posetBlockWeight_eq_of_topSupportLevel_aux ι _ P ((isHierarchical_def P).mp hP) π _ _ u i hi ht

private lemma posetBlockWeight_dual_eq_of_bottomSupportLevel_aux [P : PartialOrder ι]
    [Order.IsHierarchicalPoset ι] (π : ι → ℕ) {A : Type*} [Zero A]
    {u : ((j : ι) × Fin (π j)) → A} {i : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ posetHeight P)
    (hb : bottomSupportLevel P π u = i) :
    posetBlockWeight (PosetBlock.dualOrder P) π u =
      suffixLevelCard P i + levelBlockWeight P π i u := by
  classical
  obtain ⟨hzero, j₀, hj₀, hne⟩ := (bottomSupportLevel_eq_iff P π u hit).mp hb
  have hmin : ∀ y ∈ blockSupport π u, i - 1 ≤ Order.strictPointHeight y := fun y hy ↦ by
    by_contra! hlt
    have hlt' : posetRank P y < i := by rw [posetRank_def]; omega
    exact (mem_blockSupport_iff π u y).mp hy (hzero y hlt')
  have hex : ∃ y ∈ blockSupport π u, Order.strictPointHeight y = i - 1 := by
    refine ⟨j₀, (mem_blockSupport_iff π u j₀).mpr hne, ?_⟩
    have hr := (mem_posetLevel_iff P).mp hj₀
    rw [posetRank_def] at hr; omega
  have hdual_sup : (posetBlockSupport (PosetBlock.dualOrder P) π u : Set ι) =
      (upperClosure (blockSupport π u) : Set ι) := by
    ext x
    rw [SetLike.mem_coe, mem_posetBlockSupport_iff, SetLike.mem_coe, mem_upperClosure]
    simp_rw [PosetBlock.dualOrder_le_iff, mem_blockSupport_iff]
  rw [posetBlockWeight_def]
  have hcoe : Nat.card ↥(posetBlockSupport (PosetBlock.dualOrder P) π u) =
      Nat.card (posetBlockSupport (PosetBlock.dualOrder P) π u : Set ι) := rfl
  rw [hcoe, hdual_sup, Order.IsHierarchicalPoset.natCard_upperClosure_eq hmin hex]
  have hsum : ∑ k ∈ Finset.Ico (i - 1 + 1) (Order.posetDepth ι), (Order.heightLayer ι k).card =
      suffixLevelCard P i := by
    rw [suffixLevelCard_eq_sum_Ioc, Nat.sub_add_cancel hi1, ← posetHeight_def P]
    refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ioc] at hk; omega),
        by rw [Finset.mem_Ioc] at hk; omega⟩) (fun k _ ↦ ?_)
    · rw [Finset.mem_Ico] at hk; rw [Finset.mem_Ioc]; omega
    · rw [levelCard_def, heightLayer_eq_posetLevel P k]
  have hbot : Nat.card ↥(blockSupport π u ∩ (Order.heightLayer ι (i - 1) : Set ι)) =
      levelBlockWeight P π i u := by
    rw [levelBlockWeight_def]
    let f : Finset ι := Finset.univ.filter fun j ↦ j ∈ posetLevel P i ∧ blockSlice π u j ≠ 0
    have hf : (f : Set ι) = blockSupport π u ∩ (Order.heightLayer ι (i - 1) : Set ι) := by
      ext j; simp only [f, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and,
        Set.mem_inter_iff, mem_blockSupport_iff, Finset.mem_coe, posetLevel_eq_heightLayer P hi1]
      exact and_comm
    rw [← hf]
    exact Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset f)
  rw [hbot, hsum, add_comm]

/-- In a hierarchical poset, if `s_{\overline{P}}(u) = i ∈ [1, h(P)]`, then
`w_{(\overline{P}, \pi)}(u) = \widehat{m_i} + w_{\pi_i}(u^i)` (`bare_jrnl.tex:326`). -/
theorem posetBlockWeight_dual_eq_of_bottomSupportLevel {P : PartialOrder ι} (hP : IsHierarchical P)
    (π : ι → ℕ) {A : Type*} [Zero A] {u : ((j : ι) × Fin (π j)) → A} {i : ℕ}
    (hi1 : 1 ≤ i) (hit : i ≤ posetHeight P) (hb : bottomSupportLevel P π u = i) :
    posetBlockWeight (PosetBlock.dualOrder P) π u =
      suffixLevelCard P i + levelBlockWeight P π i u :=
  @posetBlockWeight_dual_eq_of_bottomSupportLevel_aux ι _ P ((isHierarchical_def P).mp hP)
    π _ _ u i hi1 hit hb

/-- The `(P, π)`-minimum distance `\delta = \min \{w_{(P,\pi)}(v) : 0 \neq v \in \mathcal{C}\}`
of a linear `(P, π)`-code (returning `0` on the zero code `⊥`). -/
noncomputable def posetBlockMinDist {F : Type*} [Field F] [Finite F]
    (P : PartialOrder ι) (π : ι → ℕ)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) : ℕ := by
  classical
  let nz := (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset.filter (· ≠ 0)
  exact if h : nz.Nonempty then (nz.image (posetBlockWeight P π)).min' (h.image _) else 0

theorem posetBlockMinDist_le_weight {F : Type*} [Field F] [Finite F]
    (P : PartialOrder ι) (π : ι → ℕ)
    {C : TauCeti.LinearCode F ((j : ι) × Fin (π j))} {v : ((j : ι) × Fin (π j)) → F}
    (hvC : v ∈ C) (hv0 : v ≠ 0) :
    posetBlockMinDist P π C ≤ posetBlockWeight P π v := by
  classical
  let nz := (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset.filter (· ≠ 0)
  have hmem : v ∈ nz := Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hvC, hv0⟩
  have hne : nz.Nonempty := ⟨v, hmem⟩
  change (if h : nz.Nonempty then (nz.image (posetBlockWeight P π)).min' (h.image _) else 0) ≤ _
  split_ifs
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)

/-- The leveled `(P, π)`-weight enumerator $W_{\mathcal{C},(P,\pi)}(x; y_0, \dots, y_t)$
(`bare_jrnl.tex:156`). -/
noncomputable def leveledWeightEnumerator {F R : Type*} [Field F] [Finite F]
    (P : PartialOrder ι) (π : ι → ℕ) [CommRing R]
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) (x : R) (y : ℕ → R) : R :=
  ∑ u ∈ (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
    x ^ posetBlockWeight P π u * y (topSupportLevel P π u)

theorem leveledWeightEnumerator_def {F R : Type*} [Field F] [Finite F]
    (P : PartialOrder ι) (π : ι → ℕ) [CommRing R]
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) (x : R) (y : ℕ → R) :
    leveledWeightEnumerator P π C x y =
      ∑ u ∈ (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
        x ^ posetBlockWeight P π u * y (topSupportLevel P π u) := by rfl

theorem leveledWeightEnumerator_ones {F R : Type*} [Field F] [Finite F]
    (P : PartialOrder ι) (π : ι → ℕ) [CommRing R]
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) (x : R) :
    leveledWeightEnumerator P π C x (fun _ ↦ 1) =
      Polynomial.eval x (Polynomial.map (Int.castRingHom R)
        (posetBlockWeightPolynomial P π (C : Set (((j : ι) × Fin (π j)) → F)))) := by
  have hC : (C : Set (((j : ι) × Fin (π j)) → F)).Finite := Set.toFinite _
  rw [leveledWeightEnumerator_def, posetBlockWeightPolynomial_eq_sum P π hC,
    Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp [mul_one]

/-- The subcode $\mathcal{C}_i = \{u \in \mathcal{C} : \widetilde{u^{i+1}} = 0\}$
(`bare_jrnl.tex:328`). -/
def subcodeLevel {F : Type*} [Field F] (P : PartialOrder ι) (π : ι → ℕ)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) (i : ℕ) :
    TauCeti.LinearCode F ((j : ι) × Fin (π j)) where
  carrier := {u ∈ C | ∀ j : ι, i < posetRank P j → blockSlice π u j = 0}
  zero_mem' := ⟨C.zero_mem, fun j _ ↦ blockSlice_zero π j⟩
  add_mem' ha hb := ⟨C.add_mem ha.1 hb.1, fun j hj ↦ by
    rw [blockSlice_add, ha.2 j hj, hb.2 j hj, add_zero]⟩
  smul_mem' c _ ha := ⟨C.smul_mem c ha.1, fun j hj ↦ by
    rw [blockSlice_smul, ha.2 j hj, smul_zero]⟩

@[simp, grind =]
theorem mem_subcodeLevel_iff {F : Type*} [Field F] (P : PartialOrder ι) (π : ι → ℕ)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) (i : ℕ)
    (u : ((j : ι) × Fin (π j)) → F) :
    u ∈ subcodeLevel P π C i ↔ u ∈ C ∧ topSupportLevel P π u ≤ i := by
  change (u ∈ C ∧ ∀ j : ι, i < posetRank P j → blockSlice π u j = 0) ↔ _
  rw [topSupportLevel_le_iff]

@[simp]
theorem subcodeLevel_zero {F : Type*} [Field F] (P : PartialOrder ι) (π : ι → ℕ)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) :
    subcodeLevel P π C 0 = ⊥ := by
  ext u
  rw [mem_subcodeLevel_iff, Submodule.mem_bot, Nat.le_zero, topSupportLevel_eq_zero_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ by subst h; exact ⟨C.zero_mem, rfl⟩⟩

@[simp]
theorem subcodeLevel_posetHeight {F : Type*} [Field F] (P : PartialOrder ι) (π : ι → ℕ)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) :
    subcodeLevel P π C (posetHeight P) = C := by
  ext u
  rw [mem_subcodeLevel_iff]
  exact and_iff_left (topSupportLevel_le_posetHeight P π u)

/-- The set $\mathcal{C}_i^1 = \{u \in \mathcal{C}_i : u^i \neq 0\}$ (`bare_jrnl.tex:332`). -/
def subcodeLevelStrict {F : Type*} [Field F] (P : PartialOrder ι) (π : ι → ℕ)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) (i : ℕ) :
    Set (((j : ι) × Fin (π j)) → F) :=
  {u ∈ C | u ∈ subcodeLevel P π C i ∧ ∃ j ∈ posetLevel P i, blockSlice π u j ≠ 0}

theorem mem_subcodeLevelStrict_iff {F : Type*} [Field F] {P : PartialOrder ι} {π : ι → ℕ}
    {C : TauCeti.LinearCode F ((j : ι) × Fin (π j))} {i : ℕ} (hi : 1 ≤ i)
    {u : ((j : ι) × Fin (π j)) → F} :
    u ∈ subcodeLevelStrict P π C i ↔ u ∈ C ∧ topSupportLevel P π u = i := by
  rw [subcodeLevelStrict, Set.mem_ofPred_eq, mem_subcodeLevel_iff, topSupportLevel_eq_iff P π u hi,
    topSupportLevel_le_iff]
  exact ⟨fun ⟨hC, ⟨_, hle⟩, hex⟩ ↦ ⟨hC, hle, hex⟩,
    fun ⟨hC, hle, hex⟩ ↦ ⟨hC, ⟨hC, hle⟩, hex⟩⟩

/-- The level-$i$ weight enumerator polynomial $LW_{\mathcal{C},(P,\pi)}^{(i)}(x)$
(`bare_jrnl.tex:338, 340`). -/
noncomputable def levelWeightEnumerator {F : Type*} [Field F] (P : PartialOrder ι) (π : ι → ℕ)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) (i : ℕ) : Polynomial ℤ :=
  if i = 0 then
    Polynomial.C (posetBlockWeightDistribution P π (C : Set (((j : ι) × Fin (π j)) → F)) 0 : ℤ)
  else
    ∑ k ∈ Finset.Icc 1 (levelCard P i),
      Polynomial.monomial (prefixLevelCard P (i - 1) + k)
        (posetBlockWeightDistribution P π
          (C : Set (((j : ι) × Fin (π j)) → F)) (prefixLevelCard P (i - 1) + k) : ℤ)

theorem levelWeightEnumerator_def {F : Type*} [Field F] (P : PartialOrder ι) (π : ι → ℕ)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) (i : ℕ) :
    levelWeightEnumerator P π C i =
      if i = 0 then
        Polynomial.C (posetBlockWeightDistribution P π (C : Set (((j : ι) × Fin (π j)) → F)) 0 : ℤ)
      else
        ∑ k ∈ Finset.Icc 1 (levelCard P i),
          Polynomial.monomial (prefixLevelCard P (i - 1) + k)
            (posetBlockWeightDistribution P π
              (C : Set (((j : ι) × Fin (π j)) → F)) (prefixLevelCard P (i - 1) + k) : ℤ) := by
  rfl

@[simp]
theorem levelWeightEnumerator_zero {F : Type*} [Field F] (P : PartialOrder ι) (π : ι → ℕ)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) :
    levelWeightEnumerator P π C 0 = 1 := by
  rw [levelWeightEnumerator_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    posetBlockWeightDistribution_zero P π C.zero_mem]
  simp

theorem levelWeightEnumerator_eq_sum_topSupport {F : Type*} [Field F] [Finite F]
    {P : PartialOrder ι} (hP : IsHierarchical P) (π : ι → ℕ)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) (i : ℕ) :
    levelWeightEnumerator P π C i =
      ∑ u ∈ (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset with
        topSupportLevel P π u = i,
          Polynomial.X ^ posetBlockWeight P π u := by
  classical
  let Cf := (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [levelWeightEnumerator_zero]
    have hfilt : Cf.filter (fun u ↦ topSupportLevel P π u = 0) = {0} := by
      ext u
      simp only [Cf, Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe,
        topSupportLevel_eq_zero_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ C.zero_mem, h⟩⟩
    rw [hfilt, Finset.sum_singleton, posetBlockWeight_zero, pow_zero]
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hwt_iff : ∀ u ∈ C, (topSupportLevel P π u = i ↔
        ∃ k ∈ Finset.Icc 1 (levelCard P i),
          posetBlockWeight P π u = prefixLevelCard P (i - 1) + k) := by
      intro u hu
      constructor
      · intro ht
        refine ⟨levelBlockWeight P π i u, Finset.mem_Icc.mpr
          ⟨levelBlockWeight_pos_of_topSupportLevel π hi1 ht,
            levelBlockWeight_le_levelCard P π i u⟩,
          posetBlockWeight_eq_of_topSupportLevel hP π hi1 ht⟩
      · rintro ⟨k, hk, hwt⟩
        rw [Finset.mem_Icc] at hk
        by_contra hne
        rcases eq_or_ne u 0 with rfl | hu0
        · rw [posetBlockWeight_zero] at hwt; omega
        · obtain ⟨h, hh⟩ : ∃ h, topSupportLevel P π u = h := ⟨_, rfl⟩
          have hh1 : 1 ≤ h := Nat.pos_of_ne_zero fun h0 ↦
            hu0 ((topSupportLevel_eq_zero_iff P π u).mp (h0 ▸ hh))
          have hw_eq := posetBlockWeight_eq_of_topSupportLevel hP π hh1 hh
          have hpos := levelBlockWeight_pos_of_topSupportLevel π hh1 hh
          have hle := levelBlockWeight_le_levelCard P π h u
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hsucc := prefixLevelCard_succ P (h - 1)
            rw [Nat.sub_add_cancel hh1] at hsucc
            have h1 : prefixLevelCard P (h - 1) + levelBlockWeight P π h u ≤
                prefixLevelCard P h := by
              rw [hsucc]
              exact Nat.add_le_add_left hle _
            have h2 := prefixLevelCard_mono P (show h ≤ i - 1 by omega)
            omega
          · have hsucc_i := prefixLevelCard_succ P (i - 1)
            rw [Nat.sub_add_cancel hi1] at hsucc_i
            have h1 := prefixLevelCard_mono P (show i ≤ h - 1 by omega)
            omega
    rw [levelWeightEnumerator_def]
    split_ifs with heq
    · exact absurd heq hi0
    have hdisj : (Finset.Icc 1 (levelCard P i) : Set ℕ).PairwiseDisjoint
        (fun k ↦ Cf.filter fun u ↦ posetBlockWeight P π u = prefixLevelCard P (i - 1) + k) :=
      fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun u ha hb ↦ by
        rw [Finset.mem_filter] at ha hb; omega
    have hpart : Cf.filter (fun u ↦ topSupportLevel P π u = i) =
        (Finset.Icc 1 (levelCard P i)).biUnion
          (fun k ↦ Cf.filter fun u ↦ posetBlockWeight P π u = prefixLevelCard P (i - 1) + k) := by
      ext u
      simp only [Cf, Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe,
        Finset.mem_biUnion, Finset.mem_Icc]
      refine ⟨fun ⟨hu, ht⟩ ↦ ?_, fun ⟨k, hk, hu, hwt⟩ ↦ ?_⟩
      · obtain ⟨k, hk, hwt⟩ := (hwt_iff u hu).mp ht
        exact ⟨k, Finset.mem_Icc.mp hk, hu, hwt⟩
      · exact ⟨hu, (hwt_iff u hu).mpr ⟨k, Finset.mem_Icc.mpr hk, hwt⟩⟩
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2],
      Finset.sum_const, nsmul_eq_mul, ← Polynomial.C_mul_X_pow_eq_monomial,
      posetBlockWeightDistribution_eq_card_filter P π (Set.toFinite _)]
    simp [Cf]

theorem levelWeightEnumerator_eq_sum_subcodeLevelStrict {F : Type*} [Field F] [Finite F]
    {P : PartialOrder ι} (hP : IsHierarchical P) (π : ι → ℕ)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) {i : ℕ} (hi : 1 ≤ i) :
    levelWeightEnumerator P π C i =
      ∑ u ∈ (subcodeLevelStrict P π C i).toFinite.toFinset,
        Polynomial.X ^ posetBlockWeight P π u := by
  classical
  rw [levelWeightEnumerator_eq_sum_topSupport hP π C i]
  congr 1
  ext u
  simp [mem_subcodeLevelStrict_iff hi]

/-- Eq. (4) (`bare_jrnl.tex:341-343`):
`W_{C,(P,\pi)}(x; y₀, ..., y_t) = ∑ i=0..t LW_{C,(P,\pi)}^{(i)}(x) * y_i`. -/
theorem leveledWeightEnumerator_eq_sum_level {F R : Type*} [Field F] [Finite F]
    {P : PartialOrder ι} (hP : IsHierarchical P) (π : ι → ℕ) [CommRing R]
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) (x : R) (y : ℕ → R) :
    leveledWeightEnumerator P π C x y =
      ∑ i ∈ Finset.range (posetHeight P + 1),
        Polynomial.eval x (Polynomial.map (Int.castRingHom R) (levelWeightEnumerator P π C i)) *
          y i := by
  classical
  let Cf := (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset
  rw [leveledWeightEnumerator_def, ← Finset.sum_fiberwise_of_maps_to
    (g := topSupportLevel P π) (t := Finset.range (posetHeight P + 1))
    (fun u _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (topSupportLevel_le_posetHeight P π u)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [levelWeightEnumerator_eq_sum_topSupport hP π C i, Polynomial.map_sum,
    Polynomial.eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [(Finset.mem_filter.mp hu).2]
  simp

/-- Eq. (16) (`bare_jrnl.tex:520-522`): `|C_i| = ∑_{j=0}^i LW^{(j)}(1)`. -/
theorem natCard_subcodeLevel_eq_sum_eval_one {F : Type*} [Field F] [Finite F]
    {P : PartialOrder ι} (hP : IsHierarchical P) (π : ι → ℕ)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) (i : ℕ) :
    (Nat.card (subcodeLevel P π C i) : ℤ) =
      ∑ j ∈ Finset.range (i + 1), (levelWeightEnumerator P π C j).eval 1 := by
  classical
  let Cf := (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset
  have hsub_card : Nat.card (subcodeLevel P π C i) =
      (Cf.filter (fun u ↦ topSupportLevel P π u ≤ i)).card := by
    have hcoe : Nat.card (subcodeLevel P π C i) =
        Nat.card (subcodeLevel P π C i : Set (((j : ι) × Fin (π j)) → F)) := rfl
    rw [hcoe, Nat.card_eq_card_finite_toFinset (Set.toFinite _)]
    congr 1; ext u; simp [Cf]
  rw [hsub_card]
  have hpart : Cf.filter (fun u ↦ topSupportLevel P π u ≤ i) =
      (Finset.range (i + 1)).biUnion (fun j ↦ Cf.filter (fun u ↦ topSupportLevel P π u = j)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun ⟨hu, hle⟩ ↦ ⟨topSupportLevel P π u, Nat.lt_succ_of_le hle, hu, rfl⟩,
      fun ⟨j, hj, hu, heq⟩ ↦ ⟨hu, heq ▸ Nat.lt_succ_iff.mp hj⟩⟩
  have hdisj : (Finset.range (i + 1) : Set ℕ).PairwiseDisjoint
      (fun j ↦ Cf.filter fun u ↦ topSupportLevel P π u = j) :=
    fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun u ha hb ↦ by
      rw [Finset.mem_filter] at ha hb; omega
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [levelWeightEnumerator_eq_sum_topSupport hP π C j, Polynomial.eval_finsetSum]
  simp [Cf]

/-- Eq. (5) (`bare_jrnl.tex:345-348`):
`W_{C_i}(x) - W_{C_{i-1}}(x) = LW_{C,(P,\pi)}^{(i)}(x)` for `1 ≤ i`. -/
theorem weightPoly_subcodeLevel_sub_eq_levelWeightEnumerator {F : Type*} [Field F] [Finite F]
    {P : PartialOrder ι} (hP : IsHierarchical P) (π : ι → ℕ)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) {i : ℕ} (hi : 1 ≤ i) :
    posetBlockWeightPolynomial P π (subcodeLevel P π C i : Set (((j : ι) × Fin (π j)) → F)) -
      posetBlockWeightPolynomial P π
        (subcodeLevel P π C (i - 1) : Set (((j : ι) × Fin (π j)) → F)) =
      levelWeightEnumerator P π C i := by
  classical
  let Cf := (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset
  have hpoly (k : ℕ) :
      posetBlockWeightPolynomial P π (subcodeLevel P π C k : Set (((j : ι) × Fin (π j)) → F)) =
        ∑ u ∈ Cf.filter (fun u ↦ topSupportLevel P π u ≤ k),
          Polynomial.X ^ posetBlockWeight P π u := by
    rw [posetBlockWeightPolynomial_eq_sum P π (Set.toFinite _)]
    congr 1; ext u; simp [Cf]
  have hsplit : Cf.filter (fun u ↦ topSupportLevel P π u ≤ i) =
      Cf.filter (fun u ↦ topSupportLevel P π u ≤ i - 1) ∪
        Cf.filter (fun u ↦ topSupportLevel P π u = i) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hu, hle⟩ ↦ (lt_or_eq_of_le hle).elim
      (fun hlt ↦ Or.inl ⟨hu, by omega⟩) (fun heq ↦ Or.inr ⟨hu, heq⟩),
      fun h ↦ h.elim (fun ⟨hu, hle⟩ ↦ ⟨hu, by omega⟩) (fun ⟨hu, heq⟩ ↦ ⟨hu, heq.le⟩)⟩
  have hdisj : Disjoint (Cf.filter (fun u ↦ topSupportLevel P π u ≤ i - 1))
      (Cf.filter (fun u ↦ topSupportLevel P π u = i)) :=
    Finset.disjoint_left.mpr fun u ha hb ↦ by
      rw [Finset.mem_filter] at ha hb; omega
  rw [hpoly i, hpoly (i - 1), hsplit, Finset.sum_union hdisj, add_sub_cancel_left,
    levelWeightEnumerator_eq_sum_topSupport hP π C i]

end LeveledEnumerators

end Papers.arxiv_1202_6409
