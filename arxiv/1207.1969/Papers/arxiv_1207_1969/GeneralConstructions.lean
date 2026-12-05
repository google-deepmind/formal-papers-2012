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

public import Papers.arxiv_1207_1969.CirculantBaseRows
public import Papers.arxiv_1207_1969.IntercalatePartition
public import PaperLib.Combinatorics.LatinSquare.IdempotentMols

import PaperLib.Combinatorics.LatinSquare.MolsExistence
import PaperLib.Combinatorics.LatinSquare.Orthomorphism
import PaperLib.Combinatorics.LatinSquare.BitradeExistence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# General Constructions for Homogeneous Latin Trades

Formalization of Section 2 of Bagheri Gh., Donovan, and Mahmoodian,
*On the existence of 3-way k-homogeneous Latin trades* (`arXiv:1207.1969v1`), under standard Lean
axioms, re-exporting Section 1 (`CirculantBaseRows`) and the intercalate decomposition results
(`IntercalatePartition`), and proving Theorems 2, 3, 4, 6, 7, 8 and Corollaries 2, 3, 4 directly
on canonical `PaperLib.Combinatorics.LatinSquare` carriers.

## Main declarations

- Re-exported from `CirculantBaseRows`: `figOneCol`, `figOneSym`, `figOneTrade`,
  `isHomogeneousLatinTrade_figOneTrade`, `exists_trade_three_five_seven_figOne`,
  `baseAlgorithm_suff`, `algorithmOne_without_inj_counterexample`, `checkBaseRowMod`,
  `exists_trade_three_of_checkBaseRowMod`, `checkBaseRowUnbounded`,
  `exists_trade_three_of_checkBaseRowUnbounded`, `exists_trade_k_k`, `figTwoIntercalate`,
  `isHomogeneousLatinTrade_figTwoIntercalate`, `exists_trade_three_three_three_figTwo`.
- Re-exported from `IntercalatePartition`: `isHomogeneousLatinTrade_hasIntercalatePartition`,
  `exists_intercalate_partition`, `hasIntercalatePartition_figTwoIntercalate`,
  `exists_trade_mu_mu_m_iff`.
- Proved in this module: `exists_trade_sum`, `exists_trade_k_k_add_one_of_mols`,
  `exists_trade_three_k_k_add_one`, `exists_trade_kronecker`, `exists_trade_four_way`,
  `exists_trade_add`, `exists_trade_mul_add_mul`, `exists_trade_sq_le_of_mols`,
  `exists_trade_three_sq_le`, `exists_trade_of_range`.

## Source correspondence

In `main.tex` (`arXiv:1207.1969v1`, Section 2):
- Theorem 2 (`\label{sum}`, lines 305–320): `exists_trade_sum`.
- Theorem 3 (`\label{k(k+1)}`, lines 322–331): `exists_trade_k_k_add_one_of_mols`.
- Theorem 4 (`\label{k+1}`, lines 339–341): `exists_trade_three_k_k_add_one`.
- Theorem 5 (`\label{intercalate}`, lines 343–360): `exists_intercalate_partition` (via
  `IntercalatePartition`).
- Corollary 1 (`\label{khom}`, lines 363–366): `exists_trade_mu_mu_m_iff` (via
  `IntercalatePartition`).
- Theorem 6 (`\label{m_1m_2}`, lines 370–392): `exists_trade_kronecker`.
- Corollary 2 (`\label{4-way}`, lines 394–405): `exists_trade_four_way`.
- Theorem 7 (`\label{k(rm+sn)}`, lines 407–437): `exists_trade_add`, `exists_trade_mul_add_mul`.
- Corollary 3 (`\label{k^2}`, lines 440–448): `exists_trade_sq_le_of_mols`.
- Corollary 4 (lines 454–457): `exists_trade_three_sq_le`.
- Theorem 8 (`\label{2k-1}`, lines 462–471): `exists_trade_of_range`.

## Standing conventions

Section 1 (`main.tex` lines 136–154) defines a `μ`-way `k`-homogeneous Latin trade
`(T₁, ..., T_μ)` with standing parameters `1 ≤ μ` and `μ ≤ k`, made explicit as `μ ≤ k` in
`exists_trade_of_range`.

## Formalization Notes

None. (The Algorithm 1 erratum is documented in `CirculantBaseRows`.)
-/

public section

namespace Papers.arxiv_1207_1969

open LatinSquare LatinTrade

private lemma card_filter_prod_fst {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [∀ a, DecidablePred (P a)] :
    (Finset.univ.filter fun p : α × β ↦ P p.1 p.2).card =
      ∑ a : α, (Finset.univ.filter fun b : β ↦ P a b).card := by
  rw [← Finset.card_sigma]
  exact (Finset.card_equiv (Equiv.sigmaEquivProd α β) fun _ ↦ by simp).symm

/-! ### Sum and MOLS constructions (Theorems 2–4) -/

section SumAndMols

/-- Theorem 2: if `l ∉ {2, 6}` and a `(μ, k i, p)` homogeneous Latin trade
exists for each `i : Fin l`, then a `(μ, ∑ i, k i, l * p)` homogeneous Latin trade exists. -/
theorem exists_trade_sum {μ l p : ℕ} (hl2 : l ≠ 2) (hl6 : l ≠ 6)
    (k : Fin l → ℕ) (hk : ∀ i, ExistsHomogeneousLatinTrade μ (k i) p) :
    ExistsHomogeneousLatinTrade μ (∑ i : Fin l, k i) (l * p) := by
  classical
  obtain ⟨L, hL⟩ := exists_orthogonal_latinSquare_of_ne_two_ne_six hl2 hl6
  let L₁ : LatinSquare (Fin l) := L 0
  let L₂ : LatinSquare (Fin l) := L 1
  have hOrth : L₁.Orthogonal L₂ := hL (by decide : (0 : Fin 2) ≠ 1)
  choose U hU using hk
  let T : Fin μ → (Fin l × Fin p) → (Fin l × Fin p) → Option (Fin l × Fin p) :=
    fun r (i₁, x) (i₂, y) ↦ (U (L₂ i₁ i₂) r x y).map fun s ↦ (L₁ i₁ i₂, s)
  have hT_some : ∀ r i₁ x i₂ y c s, T r (i₁, x) (i₂, y) = some (c, s) ↔
      L₁ i₁ i₂ = c ∧ U (L₂ i₁ i₂) r x y = some s := fun r i₁ x i₂ y c s ↦ by
    dsimp only [T]; simp only [Option.map_eq_some_iff, Prod.ext_iff]
    exact ⟨fun ⟨s', hs', hc, hss⟩ ↦ ⟨hc, hss ▸ hs'⟩, fun ⟨hc, hs⟩ ↦ ⟨s, hs, hc, rfl⟩⟩
  have hT_isSome : ∀ r i₁ x i₂ y, (T r (i₁, x) (i₂, y)).isSome ↔
      (U (L₂ i₁ i₂) r x y).isSome := fun _ _ _ _ _ ↦ by simp [T]
  have hT : IsHomogeneousLatinTrade (∑ i : Fin l, k i) T := by
    rw [isHomogeneousLatinTrade_iff_decidableEq, isLatinTrade_iff]
    refine ⟨⟨fun r ↦ ?_, fun r₁ r₂ ⟨i₁, x⟩ ⟨i₂, y⟩ ↦ ?_,
        fun r₁ r₂ hr ⟨i₁, x⟩ ⟨i₂, y⟩ ⟨c, s⟩ h₁ h₂ ↦ ?_,
        fun r₁ r₂ ⟨i₁, x⟩ ↦ ?_, fun r₁ r₂ ⟨i₂, y⟩ ↦ ?_⟩, ?_,
      fun r ⟨i₁, x⟩ ↦ ?_, fun r ⟨i₂, y⟩ ↦ ?_, fun r ⟨c, s⟩ ↦ ?_⟩
    · refine ⟨fun ⟨i₁, x⟩ ⟨i₂, y₁⟩ ⟨i₂', y₂⟩ ⟨c, s⟩ h₁ h₂ ↦ ?_,
        fun ⟨i₂, y⟩ ⟨i₁, x₁⟩ ⟨i₁', x₂⟩ ⟨c, s⟩ h₁ h₂ ↦ ?_⟩
      · rw [hT_some] at h₁ h₂
        obtain rfl : i₂ = i₂' := L₁.row_injective i₁ (h₁.1.trans h₂.1.symm)
        exact Prod.ext rfl
          (((hU _).isLatinTrade.isPartialLatinSquare r).1 x y₁ y₂ s h₁.2 h₂.2)
      · rw [hT_some] at h₁ h₂
        obtain rfl : i₁ = i₁' := L₁.col_injective i₂ (h₁.1.trans h₂.1.symm)
        exact Prod.ext rfl
          (((hU _).isLatinTrade.isPartialLatinSquare r).2 y x₁ x₂ s h₁.2 h₂.2)
    · simp_rw [hT_isSome]; exact (hU _).isLatinTrade.isSome_iff r₁ r₂ x y
    · rw [hT_some] at h₁ h₂
      exact (hU _).isLatinTrade.ne_of_ne hr h₁.2 h₂.2
    · ext ⟨c, s⟩; simp only [mem_partialRowSymbols_iff]
      have hsym : ∀ r, (∃ p₂ : Fin l × Fin p, T r (i₁, x) p₂ = some (c, s)) ↔
          s ∈ partialRowSymbols (U (L₂ i₁ (L₁.ldiv i₁ c)) r) x := fun r ↦ by
        simp only [mem_partialRowSymbols_iff, Prod.exists, hT_some]
        refine ⟨fun ⟨i₂, y, hi₂, hy⟩ ↦ ?_,
          fun ⟨y, hy⟩ ↦ ⟨L₁.ldiv i₁ c, y, L₁.apply_ldiv i₁ c, hy⟩⟩
        obtain rfl : L₁.ldiv i₁ c = i₂ := L₁.ldiv_eq_iff.mpr hi₂
        exact ⟨y, hy⟩
      rw [hsym r₁, hsym r₂, (hU _).isLatinTrade.partialRowSymbols_eq]
    · ext ⟨c, s⟩; simp only [mem_partialColSymbols_iff]
      have hsym : ∀ r, (∃ p₁ : Fin l × Fin p, T r p₁ (i₂, y) = some (c, s)) ↔
          s ∈ partialColSymbols (U (L₂ (L₁.rdiv c i₂) i₂) r) y := fun r ↦ by
        simp only [mem_partialColSymbols_iff, Prod.exists, hT_some]
        refine ⟨fun ⟨i₁, x, hi₁, hx⟩ ↦ ?_,
          fun ⟨x, hx⟩ ↦ ⟨L₁.rdiv c i₂, x, L₁.apply_rdiv c i₂, hx⟩⟩
        obtain rfl : L₁.rdiv c i₂ = i₁ := L₁.rdiv_eq_iff.mpr hi₁
        exact ⟨x, hx⟩
      rw [hsym r₁, hsym r₂, (hU _).isLatinTrade.partialColSymbols_eq]
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      calc ∑ i : Fin l, k i ≤ ∑ _ : Fin l, p :=
            Finset.sum_le_sum fun i _ ↦ by simpa using (hU i).le_card
        _ = l * p := by simp
    · rw [card_filter_prod_fst (fun i₂ y ↦ (T r (i₁, x) (i₂, y)).isSome)]
      simp_rw [hT_isSome, (hU _).row_card r x]
      exact Fintype.sum_bijective (L₂ i₁) (L₂.row_bijective i₁)
        (fun i₂ ↦ k (L₂ i₁ i₂)) k (fun _ ↦ rfl)
    · rw [card_filter_prod_fst (fun i₁ x ↦ (T r (i₁, x) (i₂, y)).isSome)]
      simp_rw [hT_isSome, (hU _).col_card r y]
      exact Fintype.sum_bijective (fun i₁ ↦ L₂ i₁ i₂) (L₂.col_bijective i₂)
        (fun i₁ ↦ k (L₂ i₁ i₂)) k (fun _ ↦ rfl)
    · have hsum : (∑ j : Fin l, (Finset.univ.filter fun xy : Fin p × Fin p ↦
          U j r xy.1 xy.2 = some s).card) = ∑ j : Fin l, k j :=
        Finset.sum_congr rfl fun j _ ↦ (hU j).sym_card r s
      rw [← hsum, ← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨L₂ p.1.1 p.2.1, (p.1.2, p.2.2)⟩) ?_ ?_ ?_
      · intro ⟨⟨i₁, x⟩, ⟨i₂, y⟩⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT_some] at hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩⟩
      · intro ⟨⟨i₁, x₁⟩, ⟨i₂, y₁⟩⟩ hp₁ ⟨⟨i₁', x₂⟩, ⟨i₂', y₂⟩⟩ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT_some] at hp₁ hp₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
        have h12 : ((i₁, i₂) : Fin l × Fin l) = (i₁', i₂') :=
          hOrth.injective (Prod.ext (hp₁.1.trans hp₂.1.symm) heq.1)
        exact Prod.ext (Prod.ext (Prod.ext_iff.mp h12).1 heq.2.1)
          (Prod.ext (Prod.ext_iff.mp h12).2 heq.2.2)
      · rintro ⟨j, ⟨x, y⟩⟩ hj
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hj
        obtain ⟨⟨i₁, i₂⟩, hij⟩ := hOrth.surjective (c, j)
        obtain ⟨hc, hj_eq⟩ := Prod.mk.inj hij
        refine ⟨((i₁, x), (i₂, y)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [hT_some]; exact ⟨hc, hj_eq ▸ hj⟩
        · simp [hj_eq]
  exact hT.existsHomogeneousLatinTrade (Fintype.card_fin μ)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])

/-- Theorem 3: if `μ + 1` mutually orthogonal Latin squares of order `k + 1`
exist, then a `(μ, k, k + 1)` homogeneous Latin trade exists by deleting the main diagonals of `μ`
idempotent MOLS. -/
theorem exists_trade_k_k_add_one_of_mols {μ k : ℕ} (h : ExistsMols (μ + 1) (k + 1)) :
    ExistsHomogeneousLatinTrade μ k (k + 1) := by
  obtain ⟨L, hL, hI⟩ := existsIdempotentMols_of_existsMols_succ (Nat.succ_pos k) h
  let T : Fin μ → Fin (k + 1) → Fin (k + 1) → Option (Fin (k + 1)) :=
    fun r i j ↦ if i = j then none else some (L r i j)
  have hT_some : ∀ r i j s, T r i j = some s ↔ i ≠ j ∧ L r i j = s := fun r i j s ↦ by
    dsimp only [T]; split_ifs with hij <;> simp [hij]
  have hT_isSome : ∀ r i j, (T r i j).isSome ↔ i ≠ j := fun r i j ↦ by
    dsimp only [T]; split_ifs with hij <;> simp [hij]
  have hT : IsHomogeneousLatinTrade k T := by
    rw [isHomogeneousLatinTrade_iff_decidableEq, isLatinTrade_iff]
    refine ⟨⟨fun r ↦ ?_, fun _ _ i j ↦ by simp_rw [hT_isSome],
        fun r₁ r₂ hr i j s h₁ h₂ ↦ ?_, fun r₁ r₂ i ↦ ?_, fun r₁ r₂ j ↦ ?_⟩,
      by rw [Fintype.card_fin]; exact Nat.le_succ k,
      fun r i ↦ ?_, fun r j ↦ ?_, fun r s ↦ ?_⟩
    · refine ⟨fun i j₁ j₂ s h₁ h₂ ↦ ?_, fun j i₁ i₂ s h₁ h₂ ↦ ?_⟩
      · rw [hT_some] at h₁ h₂; exact (L r).row_injective i (h₁.2.trans h₂.2.symm)
      · rw [hT_some] at h₁ h₂; exact (L r).col_injective j (h₁.2.trans h₂.2.symm)
    · rw [hT_some] at h₁ h₂
      have hp : (L r₁ i j, L r₂ i j) = (L r₁ s s, L r₂ s s) := by
        rw [h₁.2, h₂.2, (hI r₁).diag s, (hI r₂).diag s]
      obtain ⟨hi, hj⟩ := Prod.mk.inj ((hL hr).injective hp)
      exact h₁.1 (hi.trans hj.symm)
    · have hrow : ∀ r, partialRowSymbols (T r) i = {s | s ≠ i} := fun r ↦ by
        ext s; simp only [mem_partialRowSymbols_iff, hT_some, Set.mem_ofPred_eq]
        refine ⟨?_, fun hne ↦ ?_⟩
        · rintro ⟨j, hij, hs⟩ heq
          exact hij ((L r).row_injective i (hs.trans (heq.trans ((hI r).diag i).symm))).symm
        · obtain ⟨j, hj⟩ := (L r).row_surjective i s
          exact ⟨j, fun heq ↦ hne (hj.symm.trans (heq ▸ (hI r).diag i)), hj⟩
      rw [hrow r₁, hrow r₂]
    · have hcol : ∀ r, partialColSymbols (T r) j = {s | s ≠ j} := fun r ↦ by
        ext s; simp only [mem_partialColSymbols_iff, hT_some, Set.mem_ofPred_eq]
        refine ⟨?_, fun hne ↦ ?_⟩
        · rintro ⟨i, hij, hs⟩ heq
          exact hij ((L r).col_injective j (hs.trans (heq.trans ((hI r).diag j).symm)))
        · obtain ⟨i, hi⟩ := (L r).col_surjective j s
          exact ⟨i, fun heq ↦ hne (hi.symm.trans (heq ▸ (hI r).diag j)), hi⟩
      rw [hcol r₁, hcol r₂]
    · have hf : (Finset.univ.filter fun j ↦ (T r i j).isSome) = Finset.univ.erase i := by
        ext j; simp [hT_isSome, ne_comm]
      rw [hf, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.add_sub_cancel]
    · have hf : (Finset.univ.filter fun i ↦ (T r i j).isSome) = Finset.univ.erase j := by
        ext i; simp [hT_isSome]
      rw [hf, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Nat.add_sub_cancel]
    · have hbij : (Finset.univ.erase s).card =
          (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) ↦ T r p.1 p.2 = some s).card := by
        refine Finset.card_bij (fun i _ ↦ (i, (L r).ldiv i s)) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_erase] at hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hT_some _ _ _ _).mpr ⟨?_, ?_⟩⟩
          · intro heq
            exact hi.1 (((hI r).diag i).symm.trans
              ((congrArg (L r i) heq).trans ((L r).apply_ldiv i s)))
          · exact (L r).apply_ldiv i s
        · intro _ _ _ _ h; exact (Prod.ext_iff.mp h).1
        · rintro ⟨i, j⟩ hij
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT_some] at hij
          have his : i ≠ s := fun heq ↦ hij.1 (by
            subst heq; exact ((L r).row_injective i (hij.2.trans ((hI r).diag i).symm)).symm)
          exact ⟨i, Finset.mem_erase.mpr ⟨his, Finset.mem_univ i⟩,
            Prod.ext rfl ((L r).ldiv_eq_iff.mpr hij.2)⟩
      rw [← hbij, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_fin,
        Nat.add_sub_cancel]
  exact hT.existsHomogeneousLatinTrade (Fintype.card_fin μ) (Fintype.card_fin (k + 1))

/-- Theorem 4: for every `k ≥ 11`, a `(3, k, k + 1)` homogeneous Latin trade
exists. -/
theorem exists_trade_three_k_k_add_one {k : ℕ} (hk : 11 ≤ k) :
    ExistsHomogeneousLatinTrade 3 k (k + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk_odd : k % 2 = 1
    · exact existsHomogeneousLatinTrade_three_pred_odd hk_odd (by omega)
    · have hk_even : k % 2 = 0 := by omega
      by_cases h3 : 3 ∣ k + 1
      · obtain ⟨p, hp3⟩ := h3
        have hp_ge5 : 5 ≤ p := by omega
        have hp_odd : p % 2 = 1 := by omega
        have hpred : ExistsHomogeneousLatinTrade 3 (p - 1) p := by
          rcases (show p = 5 ∨ p = 7 ∨ p = 9 ∨ p = 11 ∨ 13 ≤ p by omega) with
            rfl | rfl | rfl | rfl | hp13
          · exact exists_trade_k_k_add_one_of_mols (existsMols_four_of_coprime_six (by decide))
          · exact exists_trade_k_k_add_one_of_mols (existsMols_four_of_coprime_six (by decide))
          · have h9 : IsPrimePow 9 :=
              (isPrimePow_nat_iff 9).mpr ⟨3, 2, Nat.prime_three, by decide, rfl⟩
            exact exists_trade_k_k_add_one_of_mols ((existsMols_prime_pow h9).mono (by decide))
          · exact exists_trade_k_k_add_one_of_mols (existsMols_four_of_coprime_six (by decide))
          · have hlt : p - 1 < k := by omega
            have hge : 11 ≤ p - 1 := by omega
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using ih (p - 1) hlt hge
        have hsum_eq : ∑ i : Fin 3, (![p, p, p - 1] : Fin 3 → ℕ) i = k := by
          rw [Fin.sum_univ_three]; dsimp; omega
        have hsum := exists_trade_sum (μ := 3) (l := 3) (p := p) (by decide) (by decide)
          ![p, p, p - 1] fun i ↦ by
            fin_cases i <;> dsimp
            · exact exists_trade_k_k (by omega : 3 ≤ p)
            · exact exists_trade_k_k (by omega : 3 ≤ p)
            · exact hpred
        rwa [hsum_eq, ← hp3] at hsum
      · have hnd2 : ¬ 2 ∣ k + 1 := by omega
        have hcop2 : Nat.Coprime (k + 1) 2 :=
          Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd2)
        have hcop3 : Nat.Coprime (k + 1) 3 :=
          Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3)
        have hcop6 : Nat.Coprime (k + 1) 6 := by simpa using hcop2.mul_right hcop3
        exact exists_trade_k_k_add_one_of_mols (existsMols_four_of_coprime_six hcop6)

end SumAndMols

/-! ### Kronecker product and direct sum constructions (Theorems 6–8, Corollaries 2–4) -/

section KroneckerAndDirectSum

/-- Theorem 6: Kronecker product of `(μ₁, k₁, m₁)` and `(μ₂, k₂, m₂)`
homogeneous Latin trades yields a `(μ₁ * μ₂, k₁ * k₂, m₁ * m₂)` homogeneous Latin trade. -/
theorem exists_trade_kronecker {μ₁ μ₂ k₁ k₂ m₁ m₂ : ℕ}
    (h1 : ExistsHomogeneousLatinTrade μ₁ k₁ m₁)
    (h2 : ExistsHomogeneousLatinTrade μ₂ k₂ m₂) :
    ExistsHomogeneousLatinTrade (μ₁ * μ₂) (k₁ * k₂) (m₁ * m₂) := by
  classical
  obtain ⟨T, hT⟩ := h1
  obtain ⟨U, hU⟩ := h2
  let B : (Fin μ₁ × Fin μ₂) → (Fin m₁ × Fin m₂) → (Fin m₁ × Fin m₂) →
      Option (Fin m₁ × Fin m₂) :=
    fun (r₁, r₂) (i₁, i₂) (j₁, j₂) ↦
      (T r₁ i₁ j₁).bind fun s₁ ↦ (U r₂ i₂ j₂).map fun s₂ ↦ (s₁, s₂)
  have hB_some : ∀ r₁ r₂ i₁ i₂ j₁ j₂ s₁ s₂,
      B (r₁, r₂) (i₁, i₂) (j₁, j₂) = some (s₁, s₂) ↔
        T r₁ i₁ j₁ = some s₁ ∧ U r₂ i₂ j₂ = some s₂ := by
    intro r₁ r₂ i₁ i₂ j₁ j₂ s₁ s₂
    dsimp only [B]
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.ext_iff]
    exact ⟨fun ⟨a, ha, b, hb, hsa, hsb⟩ ↦ ⟨hsa ▸ ha, hsb ▸ hb⟩,
      fun ⟨ha, hb⟩ ↦ ⟨s₁, ha, s₂, hb, rfl, rfl⟩⟩
  have hB_isSome : ∀ r₁ r₂ i₁ i₂ j₁ j₂,
      (B (r₁, r₂) (i₁, i₂) (j₁, j₂)).isSome ↔
        (T r₁ i₁ j₁).isSome ∧ (U r₂ i₂ j₂).isSome := by
    intro r₁ r₂ i₁ i₂ j₁ j₂
    simp only [Option.isSome_iff_exists, Prod.exists, hB_some]
    exact ⟨fun ⟨s₁, s₂, h₁, h₂⟩ ↦ ⟨⟨s₁, h₁⟩, ⟨s₂, h₂⟩⟩,
      fun ⟨⟨s₁, h₁⟩, ⟨s₂, h₂⟩⟩ ↦ ⟨s₁, s₂, h₁, h₂⟩⟩
  have hB : IsHomogeneousLatinTrade (k₁ * k₂) B := by
    rw [isHomogeneousLatinTrade_iff_decidableEq, isLatinTrade_iff]
    refine ⟨⟨fun ⟨r₁, r₂⟩ ↦ ?_, fun ⟨r₁, r₂⟩ ⟨r₁', r₂'⟩ ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ ?_,
        fun ⟨r₁, r₂⟩ ⟨r₁', r₂'⟩ hr ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨s₁, s₂⟩ h₁ h₂ ↦ ?_,
        fun ⟨r₁, r₂⟩ ⟨r₁', r₂'⟩ ⟨i₁, i₂⟩ ↦ ?_, fun ⟨r₁, r₂⟩ ⟨r₁', r₂'⟩ ⟨j₁, j₂⟩ ↦ ?_⟩, ?_,
      fun ⟨r₁, r₂⟩ ⟨i₁, i₂⟩ ↦ ?_, fun ⟨r₁, r₂⟩ ⟨j₁, j₂⟩ ↦ ?_, fun ⟨r₁, r₂⟩ ⟨s₁, s₂⟩ ↦ ?_⟩
    · refine ⟨fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨j₁', j₂'⟩ ⟨s₁, s₂⟩ h₁ h₂ ↦ ?_,
        fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ⟨i₁', i₂'⟩ ⟨s₁, s₂⟩ h₁ h₂ ↦ ?_⟩
      · rw [hB_some] at h₁ h₂
        exact Prod.ext
          ((hT.isLatinTrade.isPartialLatinSquare r₁).1 i₁ j₁ j₁' s₁ h₁.1 h₂.1)
          ((hU.isLatinTrade.isPartialLatinSquare r₂).1 i₂ j₂ j₂' s₂ h₁.2 h₂.2)
      · rw [hB_some] at h₁ h₂
        exact Prod.ext
          ((hT.isLatinTrade.isPartialLatinSquare r₁).2 j₁ i₁ i₁' s₁ h₁.1 h₂.1)
          ((hU.isLatinTrade.isPartialLatinSquare r₂).2 j₂ i₂ i₂' s₂ h₁.2 h₂.2)
    · simp only [hB_isSome]
      exact and_congr (hT.isLatinTrade.isSome_iff r₁ r₁' i₁ j₁)
        (hU.isLatinTrade.isSome_iff r₂ r₂' i₂ j₂)
    · rw [hB_some] at h₁ h₂
      by_cases hne₁ : r₁ ≠ r₁'
      · exact hT.isLatinTrade.ne_of_ne hne₁ h₁.1 h₂.1
      · have hne₂ : r₂ ≠ r₂' := fun heq ↦ hr (Prod.ext (not_not.mp hne₁) heq)
        exact hU.isLatinTrade.ne_of_ne hne₂ h₁.2 h₂.2
    · ext ⟨s₁, s₂⟩
      have hsym : ∀ a₁ a₂, (s₁, s₂) ∈ partialRowSymbols (B (a₁, a₂)) (i₁, i₂) ↔
          s₁ ∈ partialRowSymbols (T a₁) i₁ ∧ s₂ ∈ partialRowSymbols (U a₂) i₂ := by
        intro a₁ a₂; simp only [mem_partialRowSymbols_iff, Prod.exists, hB_some]
        exact ⟨fun ⟨j₁, j₂, h₁, h₂⟩ ↦ ⟨⟨j₁, h₁⟩, ⟨j₂, h₂⟩⟩,
          fun ⟨⟨j₁, h₁⟩, ⟨j₂, h₂⟩⟩ ↦ ⟨j₁, j₂, h₁, h₂⟩⟩
      rw [hsym, hsym, hT.isLatinTrade.partialRowSymbols_eq, hU.isLatinTrade.partialRowSymbols_eq]
    · ext ⟨s₁, s₂⟩
      have hsym : ∀ a₁ a₂, (s₁, s₂) ∈ partialColSymbols (B (a₁, a₂)) (j₁, j₂) ↔
          s₁ ∈ partialColSymbols (T a₁) j₁ ∧ s₂ ∈ partialColSymbols (U a₂) j₂ := by
        intro a₁ a₂; simp only [mem_partialColSymbols_iff, Prod.exists, hB_some]
        exact ⟨fun ⟨i₁, i₂, h₁, h₂⟩ ↦ ⟨⟨i₁, h₁⟩, ⟨i₂, h₂⟩⟩,
          fun ⟨⟨i₁, h₁⟩, ⟨i₂, h₂⟩⟩ ↦ ⟨i₁, i₂, h₁, h₂⟩⟩
      rw [hsym, hsym, hT.isLatinTrade.partialColSymbols_eq, hU.isLatinTrade.partialColSymbols_eq]
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul (by simpa using hT.le_card) (by simpa using hU.le_card)
    · have hf : (Finset.univ.filter fun j : Fin m₁ × Fin m₂ ↦
          (B (r₁, r₂) (i₁, i₂) j).isSome) =
          (Finset.univ.filter fun j₁ ↦ (T r₁ i₁ j₁).isSome) ×ˢ
            (Finset.univ.filter fun j₂ ↦ (U r₂ i₂ j₂).isSome) := by
        ext ⟨j₁, j₂⟩; simp [hB_isSome]
      rw [hf, Finset.card_product, hT.row_card r₁ i₁, hU.row_card r₂ i₂]
    · have hf : (Finset.univ.filter fun i : Fin m₁ × Fin m₂ ↦
          (B (r₁, r₂) i (j₁, j₂)).isSome) =
          (Finset.univ.filter fun i₁ ↦ (T r₁ i₁ j₁).isSome) ×ˢ
            (Finset.univ.filter fun i₂ ↦ (U r₂ i₂ j₂).isSome) := by
        ext ⟨i₁, i₂⟩; simp [hB_isSome]
      rw [hf, Finset.card_product, hT.col_card r₁ j₁, hU.col_card r₂ j₂]
    · rw [← hT.sym_card r₁ s₁, ← hU.sym_card r₂ s₂, ← Finset.card_product]
      refine Finset.card_equiv (Equiv.prodProdProdComm (Fin m₁) (Fin m₂) (Fin m₁) (Fin m₂)) ?_
      intro ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩
      simp [hB_some]
  exact hB.existsHomogeneousLatinTrade
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])

private lemma exists_trade_two_of_le_or_even {k m : ℕ} (hk : 2 ≤ k) (hm : k ≤ m)
    (he : k = 2 → Even m) : ExistsHomogeneousLatinTrade 2 k m := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact existsHomogeneousLatinTrade_two_two_of_even (he rfl) hm
  · exact existsHomogeneousLatinTrade_two_of_le hk3 hm

/-- Corollary 2: existence of `(4, k₁ * k₂, m₁ * m₂)` homogeneous Latin
trades from bitrades whenever `2 ≤ kᵢ ≤ mᵢ` and `Even mᵢ` when `kᵢ = 2`. -/
theorem exists_trade_four_way {k₁ k₂ m₁ m₂ : ℕ}
    (hk₁ : 2 ≤ k₁) (hm₁ : k₁ ≤ m₁) (he₁ : k₁ = 2 → Even m₁)
    (hk₂ : 2 ≤ k₂) (hm₂ : k₂ ≤ m₂) (he₂ : k₂ = 2 → Even m₂) :
    ExistsHomogeneousLatinTrade 4 (k₁ * k₂) (m₁ * m₂) :=
  exists_trade_kronecker (exists_trade_two_of_le_or_even hk₁ hm₁ he₁)
    (exists_trade_two_of_le_or_even hk₂ hm₂ he₂)

private def sumTrade {μ m n : ℕ} (T₁ : Fin μ → Fin m → Fin m → Option (Fin m))
    (T₂ : Fin μ → Fin n → Fin n → Option (Fin n)) :
    Fin μ → (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Option (Fin m ⊕ Fin n)
  | r, Sum.inl i, Sum.inl j => (T₁ r i j).map Sum.inl
  | r, Sum.inr i, Sum.inr j => (T₂ r i j).map Sum.inr
  | _, _, _ => none

private lemma sumTrade_inl_inl {μ m n : ℕ} {T₁ : Fin μ → Fin m → Fin m → Option (Fin m)}
    {T₂ : Fin μ → Fin n → Fin n → Option (Fin n)} (r : Fin μ) (i j : Fin m) :
    sumTrade T₁ T₂ r (Sum.inl i) (Sum.inl j) = (T₁ r i j).map Sum.inl := rfl

private lemma sumTrade_inr_inr {μ m n : ℕ} {T₁ : Fin μ → Fin m → Fin m → Option (Fin m)}
    {T₂ : Fin μ → Fin n → Fin n → Option (Fin n)} (r : Fin μ) (i j : Fin n) :
    sumTrade T₁ T₂ r (Sum.inr i) (Sum.inr j) = (T₂ r i j).map Sum.inr := rfl

private lemma sumTrade_inl_inr {μ m n : ℕ} {T₁ : Fin μ → Fin m → Fin m → Option (Fin m)}
    {T₂ : Fin μ → Fin n → Fin n → Option (Fin n)} (r : Fin μ) (i : Fin m) (j : Fin n) :
    sumTrade T₁ T₂ r (Sum.inl i) (Sum.inr j) = none := rfl

private lemma sumTrade_inr_inl {μ m n : ℕ} {T₁ : Fin μ → Fin m → Fin m → Option (Fin m)}
    {T₂ : Fin μ → Fin n → Fin n → Option (Fin n)} (r : Fin μ) (i : Fin n) (j : Fin m) :
    sumTrade T₁ T₂ r (Sum.inr i) (Sum.inl j) = none := rfl

private lemma sumTrade_eq_some_inl {μ m n : ℕ} {T₁ : Fin μ → Fin m → Fin m → Option (Fin m)}
    {T₂ : Fin μ → Fin n → Fin n → Option (Fin n)} {r : Fin μ} {i j : Fin m ⊕ Fin n}
    {s₁ : Fin m} :
    sumTrade T₁ T₂ r i j = some (Sum.inl s₁) ↔
      ∃ i₁ j₁, i = Sum.inl i₁ ∧ j = Sum.inl j₁ ∧ T₁ r i₁ j₁ = some s₁ := by
  rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂
  · simp [sumTrade_inl_inl]
  · simp [sumTrade_inl_inr]
  · simp [sumTrade_inr_inl]
  · simp [sumTrade_inr_inr]

private lemma sumTrade_eq_some_inr {μ m n : ℕ} {T₁ : Fin μ → Fin m → Fin m → Option (Fin m)}
    {T₂ : Fin μ → Fin n → Fin n → Option (Fin n)} {r : Fin μ} {i j : Fin m ⊕ Fin n}
    {s₂ : Fin n} :
    sumTrade T₁ T₂ r i j = some (Sum.inr s₂) ↔
      ∃ i₂ j₂, i = Sum.inr i₂ ∧ j = Sum.inr j₂ ∧ T₂ r i₂ j₂ = some s₂ := by
  rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂
  · simp [sumTrade_inl_inl]
  · simp [sumTrade_inl_inr]
  · simp [sumTrade_inr_inl]
  · simp [sumTrade_inr_inr]

/-- Theorem 7: direct sum of `(μ, k, m)` and `(μ, k, n)` homogeneous Latin
trades yields a `(μ, k, m + n)` homogeneous Latin trade on `Fin m ⊕ Fin n`. -/
theorem exists_trade_add {μ k m n : ℕ}
    (hm : ExistsHomogeneousLatinTrade μ k m) (hn : ExistsHomogeneousLatinTrade μ k n) :
    ExistsHomogeneousLatinTrade μ k (m + n) := by
  classical
  obtain ⟨T₁, hT₁⟩ := hm
  obtain ⟨T₂, hT₂⟩ := hn
  let B := sumTrade T₁ T₂
  have hB : IsHomogeneousLatinTrade k B := by
    rw [isHomogeneousLatinTrade_iff_decidableEq, isLatinTrade_iff]
    refine ⟨⟨fun r ↦ ?_, fun r₁ r₂ i j ↦ ?_, fun r₁ r₂ hr i j s h₁ h₂ ↦ ?_,
        fun r₁ r₂ i ↦ ?_, fun r₁ r₂ j ↦ ?_⟩, ?_, fun r i ↦ ?_, fun r j ↦ ?_, fun r s ↦ ?_⟩
    · refine ⟨fun i j₁ j₂ s h₁ h₂ ↦ ?_, fun j i₁ i₂ s h₁ h₂ ↦ ?_⟩
      · rcases s with s₁ | s₂
        · obtain ⟨i₁, k₁, rfl, rfl, hk₁⟩ := sumTrade_eq_some_inl.mp h₁
          obtain ⟨i₁', k₂, heqi, rfl, hk₂⟩ := sumTrade_eq_some_inl.mp h₂
          obtain rfl := Sum.inl.inj heqi
          exact congrArg Sum.inl ((hT₁.isLatinTrade.isPartialLatinSquare r).1 i₁ k₁ k₂ s₁ hk₁ hk₂)
        · obtain ⟨i₂, k₁, rfl, rfl, hk₁⟩ := sumTrade_eq_some_inr.mp h₁
          obtain ⟨i₂', k₂, heqi, rfl, hk₂⟩ := sumTrade_eq_some_inr.mp h₂
          obtain rfl := Sum.inr.inj heqi
          exact congrArg Sum.inr ((hT₂.isLatinTrade.isPartialLatinSquare r).1 i₂ k₁ k₂ s₂ hk₁ hk₂)
      · rcases s with s₁ | s₂
        · obtain ⟨k₁, j₁, rfl, rfl, hk₁⟩ := sumTrade_eq_some_inl.mp h₁
          obtain ⟨k₂, j₁', rfl, heqj, hk₂⟩ := sumTrade_eq_some_inl.mp h₂
          obtain rfl := Sum.inl.inj heqj
          exact congrArg Sum.inl ((hT₁.isLatinTrade.isPartialLatinSquare r).2 j₁ k₁ k₂ s₁ hk₁ hk₂)
        · obtain ⟨k₁, j₂, rfl, rfl, hk₁⟩ := sumTrade_eq_some_inr.mp h₁
          obtain ⟨k₂, j₂', rfl, heqj, hk₂⟩ := sumTrade_eq_some_inr.mp h₂
          obtain rfl := Sum.inr.inj heqj
          exact congrArg Sum.inr ((hT₂.isLatinTrade.isPartialLatinSquare r).2 j₂ k₁ k₂ s₂ hk₁ hk₂)
    · rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂
      · simp only [B, sumTrade_inl_inl, Option.isSome_map]
        exact hT₁.isLatinTrade.isSome_iff r₁ r₂ i₁ j₁
      · simp [B, sumTrade_inl_inr]
      · simp [B, sumTrade_inr_inl]
      · simp only [B, sumTrade_inr_inr, Option.isSome_map]
        exact hT₂.isLatinTrade.isSome_iff r₁ r₂ i₂ j₂
    · rcases s with s₁ | s₂
      · obtain ⟨i₁, j₁, rfl, rfl, hk₁⟩ := sumTrade_eq_some_inl.mp h₁
        obtain ⟨_, _, _, _, hk₂⟩ := sumTrade_eq_some_inl.mp h₂
        exact hT₁.isLatinTrade.ne_of_ne hr hk₁ (by simpa [B, sumTrade_inl_inl] using h₂)
      · obtain ⟨i₂, j₂, rfl, rfl, hk₁⟩ := sumTrade_eq_some_inr.mp h₁
        exact hT₂.isLatinTrade.ne_of_ne hr hk₁ (by simpa [B, sumTrade_inr_inr] using h₂)
    · ext s; simp only [mem_partialRowSymbols_iff]
      rcases i with i₁ | i₂ <;> rcases s with s₁ | s₂
      · have hiff : ∀ r, (∃ j, B r (Sum.inl i₁) j = some (Sum.inl s₁)) ↔
            s₁ ∈ partialRowSymbols (T₁ r) i₁ := fun r ↦ by
          simp only [B, sumTrade_eq_some_inl, mem_partialRowSymbols_iff]
          exact ⟨fun ⟨j, i₁', j₁, hi, _, hj⟩ ↦ ⟨j₁, Sum.inl.inj hi ▸ hj⟩,
            fun ⟨j₁, hj⟩ ↦ ⟨Sum.inl j₁, i₁, j₁, rfl, rfl, hj⟩⟩
        rw [hiff r₁, hiff r₂, hT₁.isLatinTrade.partialRowSymbols_eq]
      · simp [B, sumTrade_eq_some_inr]
      · simp [B, sumTrade_eq_some_inl]
      · have hiff : ∀ r, (∃ j, B r (Sum.inr i₂) j = some (Sum.inr s₂)) ↔
            s₂ ∈ partialRowSymbols (T₂ r) i₂ := fun r ↦ by
          simp only [B, sumTrade_eq_some_inr, mem_partialRowSymbols_iff]
          exact ⟨fun ⟨j, i₂', j₂, hi, _, hj⟩ ↦ ⟨j₂, Sum.inr.inj hi ▸ hj⟩,
            fun ⟨j₂, hj⟩ ↦ ⟨Sum.inr j₂, i₂, j₂, rfl, rfl, hj⟩⟩
        rw [hiff r₁, hiff r₂, hT₂.isLatinTrade.partialRowSymbols_eq]
    · ext s; simp only [mem_partialColSymbols_iff]
      rcases j with j₁ | j₂ <;> rcases s with s₁ | s₂
      · have hiff : ∀ r, (∃ i, B r i (Sum.inl j₁) = some (Sum.inl s₁)) ↔
            s₁ ∈ partialColSymbols (T₁ r) j₁ := fun r ↦ by
          simp only [B, sumTrade_eq_some_inl, mem_partialColSymbols_iff]
          exact ⟨fun ⟨i, i₁, j₁', _, hj, hi⟩ ↦ ⟨i₁, Sum.inl.inj hj ▸ hi⟩,
            fun ⟨i₁, hi⟩ ↦ ⟨Sum.inl i₁, i₁, j₁, rfl, rfl, hi⟩⟩
        rw [hiff r₁, hiff r₂, hT₁.isLatinTrade.partialColSymbols_eq]
      · simp [B, sumTrade_eq_some_inr]
      · simp [B, sumTrade_eq_some_inl]
      · have hiff : ∀ r, (∃ i, B r i (Sum.inr j₂) = some (Sum.inr s₂)) ↔
            s₂ ∈ partialColSymbols (T₂ r) j₂ := fun r ↦ by
          simp only [B, sumTrade_eq_some_inr, mem_partialColSymbols_iff]
          exact ⟨fun ⟨i, i₂, j₂', _, hj, hi⟩ ↦ ⟨i₂, Sum.inr.inj hj ▸ hi⟩,
            fun ⟨i₂, hi⟩ ↦ ⟨Sum.inr i₂, i₂, j₂, rfl, rfl, hi⟩⟩
        rw [hiff r₁, hiff r₂, hT₂.isLatinTrade.partialColSymbols_eq]
    · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      exact le_trans (by simpa using hT₁.le_card) (Nat.le_add_right m n)
    · rcases i with i₁ | i₂
      · rw [← hT₁.row_card r i₁]
        refine Eq.symm (Finset.card_bij (fun j₁ _ ↦ Sum.inl j₁) ?_ ?_ ?_)
        · intro j₁ hj₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ ⊢
          simpa [B, sumTrade_inl_inl] using hj₁
        · intro _ _ _ _ h; exact Sum.inl.inj h
        · rintro (j₁ | j₂) hj
          · exact ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa [B, sumTrade_inl_inl] using hj⟩, rfl⟩
          · simp [B, sumTrade_inl_inr] at hj
      · rw [← hT₂.row_card r i₂]
        refine Eq.symm (Finset.card_bij (fun j₂ _ ↦ Sum.inr j₂) ?_ ?_ ?_)
        · intro j₂ hj₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₂ ⊢
          simpa [B, sumTrade_inr_inr] using hj₂
        · intro _ _ _ _ h; exact Sum.inr.inj h
        · rintro (j₁ | j₂) hj
          · simp [B, sumTrade_inr_inl] at hj
          · exact ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa [B, sumTrade_inr_inr] using hj⟩, rfl⟩
    · rcases j with j₁ | j₂
      · rw [← hT₁.col_card r j₁]
        refine Eq.symm (Finset.card_bij (fun i₁ _ ↦ Sum.inl i₁) ?_ ?_ ?_)
        · intro i₁ hi₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ ⊢
          simpa [B, sumTrade_inl_inl] using hi₁
        · intro _ _ _ _ h; exact Sum.inl.inj h
        · rintro (i₁ | i₂) hi
          · exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa [B, sumTrade_inl_inl] using hi⟩, rfl⟩
          · simp [B, sumTrade_inr_inl] at hi
      · rw [← hT₂.col_card r j₂]
        refine Eq.symm (Finset.card_bij (fun i₂ _ ↦ Sum.inr i₂) ?_ ?_ ?_)
        · intro i₂ hi₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₂ ⊢
          simpa [B, sumTrade_inr_inr] using hi₂
        · intro _ _ _ _ h; exact Sum.inr.inj h
        · rintro (i₁ | i₂) hi
          · simp [B, sumTrade_inl_inr] at hi
          · exact ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa [B, sumTrade_inr_inr] using hi⟩, rfl⟩
    · rcases s with s₁ | s₂
      · rw [← hT₁.sym_card r s₁]
        refine Eq.symm (Finset.card_bij (fun p _ ↦ (Sum.inl p.1, Sum.inl p.2)) ?_ ?_ ?_)
        · intro ⟨i₁, j₁⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          simp [B, sumTrade_inl_inl, hp]
        · intro _ _ _ _ h; exact Prod.ext (Sum.inl.inj (Prod.ext_iff.mp h).1)
            (Sum.inl.inj (Prod.ext_iff.mp h).2)
        · rintro ⟨i, j⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, sumTrade_eq_some_inl] at hp
          obtain ⟨i₁, j₁, rfl, rfl, hij⟩ := hp
          exact ⟨(i₁, j₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
      · rw [← hT₂.sym_card r s₂]
        refine Eq.symm (Finset.card_bij (fun p _ ↦ (Sum.inr p.1, Sum.inr p.2)) ?_ ?_ ?_)
        · intro ⟨i₂, j₂⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          simp [B, sumTrade_inr_inr, hp]
        · intro _ _ _ _ h; exact Prod.ext (Sum.inr.inj (Prod.ext_iff.mp h).1)
            (Sum.inr.inj (Prod.ext_iff.mp h).2)
        · rintro ⟨i, j⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, sumTrade_eq_some_inr] at hp
          obtain ⟨i₂, j₂, rfl, rfl, hij⟩ := hp
          exact ⟨(i₂, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
  exact hB.existsHomogeneousLatinTrade (Fintype.card_fin μ)
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin])

private lemma exists_trade_mul_pos {μ k m q : ℕ} (hq : 0 < q)
    (hm : ExistsHomogeneousLatinTrade μ k m) :
    ExistsHomogeneousLatinTrade μ k (q * m) := by
  induction q with
  | zero => exact False.elim (Nat.not_lt_zero 0 hq)
  | succ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq'
    · simpa using hm
    · simpa [Nat.succ_mul] using exists_trade_add (ih hq') hm

/-- Iterated direct-sum construction: if `(μ, k, m)` and `(μ, k, n)`
homogeneous Latin trades exist and `0 < r + s`, then a `(μ, k, r * m + s * n)` homogeneous Latin
trade exists. -/
theorem exists_trade_mul_add_mul {μ k m n : ℕ} (r s : ℕ) (hrs : 0 < r + s)
    (hm : ExistsHomogeneousLatinTrade μ k m) (hn : ExistsHomogeneousLatinTrade μ k n) :
    ExistsHomogeneousLatinTrade μ k (r * m + s * n) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hs : 0 < s := by omega
    simpa using exists_trade_mul_pos hs hn
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using exists_trade_mul_pos hr hm
    · exact exists_trade_add (exists_trade_mul_pos hr hm) (exists_trade_mul_pos hs hn)

private lemma exists_trade_sq_le_of_succ {μ k m : ℕ} (hμ : μ ≤ k) (hk1 : 1 ≤ k)
    (hsucc : ExistsHomogeneousLatinTrade μ k (k + 1)) (hm : k ^ 2 ≤ m) :
    ExistsHomogeneousLatinTrade μ k m := by
  let q := m / k
  let r := m % k
  have hr_lt : r < k := Nat.mod_lt m hk1
  have hdiv : k * q + r = m := Nat.div_add_mod m k
  have hq_ge : k ≤ q := by
    by_contra hlt
    have hq1 : q + 1 ≤ k := by omega
    have hsq : k * k ≤ m := by simpa [sq] using hm
    have hlt2 : k * q + r < k * (q + 1) := by rw [mul_add, mul_one]; omega
    have hle2 : k * (q + 1) ≤ k * k := Nat.mul_le_mul_left k hq1
    omega
  have hm_eq : (q - r) * k + r * (k + 1) = m := by
    have hrq : r ≤ q := by omega
    rw [Nat.sub_mul, mul_add, mul_one, ← add_assoc,
      Nat.sub_add_cancel (Nat.mul_le_mul_right k hrq), Nat.mul_comm q k, hdiv]
  rw [← hm_eq]
  exact exists_trade_mul_add_mul (q - r) r (by omega) (exists_trade_k_k hμ) hsucc

/-- Corollary 3: if `μ + 1` MOLS of order `k + 1` exist, then a `(μ, k, m)`
homogeneous Latin trade exists for every `m ≥ k ^ 2`. -/
theorem exists_trade_sq_le_of_mols {μ k m : ℕ} (hM : ExistsMols (μ + 1) (k + 1))
    (hm : k ^ 2 ≤ m) : ExistsHomogeneousLatinTrade μ k m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact isHomogeneousLatinTrade_zero μ m
  · obtain ⟨L, hL⟩ := hM
    have : Nontrivial (Fin (k + 1)) :=
      ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
    have hcard := card_add_one_le_of_areMutuallyOrthogonal hL
    simp only [Fintype.card_fin] at hcard
    exact exists_trade_sq_le_of_succ (by omega) hk1
      (exists_trade_k_k_add_one_of_mols ⟨L, hL⟩) hm

/-- Corollary 4: for `11 ≤ k` and `k ^ 2 ≤ m`, a `(3, k, m)` homogeneous Latin trade exists. -/
theorem exists_trade_three_sq_le {k m : ℕ} (hk : 11 ≤ k) (hm : k ^ 2 ≤ m) :
    ExistsHomogeneousLatinTrade 3 k m :=
  exists_trade_sq_le_of_succ (by omega) (by omega) (exists_trade_three_k_k_add_one hk) hm

/-- Theorem 8: if `μ ≤ k` and `(μ, k, l)` trades exist for all
`k + 1 ≤ l ≤ 2 * k - 1`, then a `(μ, k, m)` trade exists for all `m ≥ k`. -/
theorem exists_trade_of_range {μ k m : ℕ} (hμ : μ ≤ k)
    (hr : ∀ l, k + 1 ≤ l → l ≤ 2 * k - 1 → ExistsHomogeneousLatinTrade μ k l)
    (hm : k ≤ m) : ExistsHomogeneousLatinTrade μ k m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact isHomogeneousLatinTrade_zero μ m
  · induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases (by omega : m = k ∨ (k + 1 ≤ m ∧ m ≤ 2 * k - 1) ∨ 2 * k ≤ m) with
        rfl | ⟨h1, h2⟩ | h2k
      · exact exists_trade_k_k hμ
      · exact hr m h1 h2
      · have hsub := ih (m - k) (by omega) (by omega)
        simpa [Nat.sub_add_cancel (by omega : k ≤ m)] using
          exists_trade_add hsub (exists_trade_k_k hμ)

end KroneckerAndDirectSum

end Papers.arxiv_1207_1969

end
