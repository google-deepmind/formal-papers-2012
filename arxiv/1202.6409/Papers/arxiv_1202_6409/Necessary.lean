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

public import Papers.arxiv_1202_6409.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases

/-!
# Necessary Conditions for a Poset-Block MacWilliams-Type Identity

Formalization of Section 2 (counterexample and necessary conditions) of Pinheiro and Firer
(2012), *Classification of poset-block spaces admitting MacWilliams-type identity*
(`arXiv:1202.6409v1`):

1. **Counterexample showing hierarchy alone is insufficient**: `example1Poset`, `example1Pi`,
   `example1Code1`, `example1Code2`, `example1_isHierarchical`, `example1_weightPoly_code1`,
   `example1_weightPoly_code2`, `example1_weightPoly_dual1`, `example1_weightPoly_dual2`, and
   `example1_not_admitsMacWilliams`.
2. **Full-weight dual characterization and divisibility**: `posetBlockWeight_dual_eq_card_iff`,
   `posetBlockWeight_dual_eq_card_iff_forall`, and
   `suffixLevelDim_pow_dvd_card_orthogonal_dual_weight`.
3. **Inter-level comparability and inductive peeling**: `lema3i`, `peeledOrder`, `peeledPi`, and
   `lema4i`.
4. **Main necessary conditions**: `teorema2i` (`IsHierarchical`), `teorema22i` (`EqualLevelDims`),
   and `necessary_cond`.

All results are proved under standard Lean axioms.

## Source correspondence

* `bare_jrnl.tex`, Section 2 (`L175-308`): Example 1, Lemmas 1–3 (Eqs. (1)–(2)), Propositions 1–2,
  and Theorem 1.
-/

public section

namespace Papers.arxiv_1202_6409

open Finset Order PosetBlock

/-! ### 1. Counterexample: Hierarchical Poset with Unequal Block Dimensions -/

section Example1

/-- The V-shaped partial order on `Fin 3` with `0 ≤ 1` and `0 ≤ 2`. -/
@[instance_reducible]
def example1Poset : PartialOrder (Fin 3) where
  le a b := a = b ∨ a = 0
  lt a b := a = 0 ∧ b ≠ 0
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := hab.elim (fun h ↦ h ▸ hbc) (fun h ↦ Or.inr h)
  lt_iff_le_not_ge a b := by fin_cases a <;> fin_cases b <;> decide
  le_antisymm a b hab hba := by fin_cases a <;> fin_cases b <;> simp_all

theorem example1Poset_def :
    example1Poset =
      { le := fun a b ↦ a = b ∨ a = 0
        lt := fun a b ↦ a = 0 ∧ b ≠ 0
        le_refl := fun _ ↦ Or.inl rfl
        le_trans := fun _ _ _ hab hbc ↦ hab.elim (fun h ↦ h ▸ hbc) (fun h ↦ Or.inr h)
        lt_iff_le_not_ge := fun a b ↦ by fin_cases a <;> fin_cases b <;> decide
        le_antisymm := fun a b hab hba ↦ by fin_cases a <;> fin_cases b <;> simp_all } := by rfl

@[simp, grind =]
theorem example1Poset_le_iff (a b : Fin 3) : example1Poset.le a b ↔ a = b ∨ a = 0 := by rfl

@[simp, grind =]
theorem example1Poset_lt_iff (a b : Fin 3) : example1Poset.lt a b ↔ a = 0 ∧ b ≠ 0 := by rfl

/-- Block-dimension labeling `![1, 1, 2]` on `Fin 3`. -/
def example1Pi : Fin 3 → ℕ := ![1, 1, 2]

theorem example1Pi_def : example1Pi = ![1, 1, 2] := by rfl

@[simp] theorem example1Pi_zero : example1Pi 0 = 1 := by rfl
@[simp] theorem example1Pi_one : example1Pi 1 = 1 := by rfl
@[simp] theorem example1Pi_two : example1Pi 2 = 2 := by rfl

/-- Binary linear code spanned by the first basis vector of block `2`. -/
def example1Code1 :
    TauCeti.LinearCode (ZMod 2) ((i : Fin 3) × Fin (example1Pi i)) :=
  Submodule.span (ZMod 2)
    {Pi.single (⟨2, (⟨0, by decide⟩ : Fin (example1Pi 2))⟩ :
      (i : Fin 3) × Fin (example1Pi i)) (1 : ZMod 2)}

/-- Binary linear code spanned by the unique basis vector of block `1`. -/
def example1Code2 :
    TauCeti.LinearCode (ZMod 2) ((i : Fin 3) × Fin (example1Pi i)) :=
  Submodule.span (ZMod 2)
    {Pi.single (⟨1, (⟨0, by decide⟩ : Fin (example1Pi 1))⟩ :
      (i : Fin 3) × Fin (example1Pi i)) (1 : ZMod 2)}

theorem example1Code1_def :
    example1Code1 = Submodule.span (ZMod 2)
      {Pi.single (⟨2, (⟨0, by decide⟩ : Fin (example1Pi 2))⟩ :
        (i : Fin 3) × Fin (example1Pi i)) (1 : ZMod 2)} := by rfl

theorem example1Code2_def :
    example1Code2 = Submodule.span (ZMod 2)
      {Pi.single (⟨1, (⟨0, by decide⟩ : Fin (example1Pi 1))⟩ :
        (i : Fin 3) × Fin (example1Pi i)) (1 : ZMod 2)} := by rfl

private lemma strictPointHeight_example1Poset (x : Fin 3) :
    @Order.strictPointHeight (Fin 3) example1Poset inferInstance x =
      if x = 0 then 0 else 1 := by
  split_ifs with hx
  · subst hx
    exact (@Order.strictPointHeight_eq_zero_iff_isMin (Fin 3) example1Poset inferInstance 0).mpr
      fun z hz ↦ by rcases (example1Poset_le_iff z 0).mp hz with rfl | rfl <;> exact Or.inr rfl
  · refine le_antisymm ?_ ?_
    · obtain ⟨f, hlt, hf⟩ :=
        @Order.exists_strictMono_lt_strictPointHeight (Fin 3) example1Poset inferInstance x
      let g : Fin (@Order.strictPointHeight (Fin 3) example1Poset inferInstance x) → Fin 1 :=
        fun _ ↦ 0
      have hg : Function.Injective g := fun a b _ ↦ by
        have ha : f a = 0 := ((example1Poset_lt_iff (f a) x).mp (hlt a)).1
        have hb : f b = 0 := ((example1Poset_lt_iff (f b) x).mp (hlt b)).1
        exact (@StrictMono.injective _ _ _ example1Poset.toPreorder _ hf) (ha.trans hb.symm)
      simpa using Fintype.card_le_of_injective g hg
    · have hlt : example1Poset.lt 0 x := (example1Poset_lt_iff 0 x).mpr ⟨rfl, hx⟩
      have hm := @Order.strictPointHeight_strict_mono (Fin 3) example1Poset inferInstance 0 x hlt
      omega

private lemma posetRank_example1Poset (x : Fin 3) :
    posetRank example1Poset x = if x = 0 then 1 else 2 := by
  rw [posetRank_def, strictPointHeight_example1Poset]; split_ifs <;> rfl

/-- The V-poset on `Fin 3` is hierarchical. -/
theorem example1_isHierarchical : IsHierarchical example1Poset := by
  rw [isHierarchical_iff_rank_lt]
  intro x y hxy
  rw [posetRank_example1Poset, posetRank_example1Poset] at hxy
  by_cases hx : x = 0
  · exact (example1Poset_le_iff x y).mpr (Or.inr hx)
  · by_cases hy : y = 0 <;> simp [hx, hy] at hxy

private lemma span_singleton_zmod2_poly {ι : Type*} [Fintype ι] (P : PartialOrder ι)
    (π : ι → ℕ) {v : ((i : ι) × Fin (π i)) → ZMod 2} (hv0 : v ≠ 0) :
    posetBlockWeightPolynomial P π
        (Submodule.span (ZMod 2) {v} : Set (((i : ι) × Fin (π i)) → ZMod 2)) =
      1 + Polynomial.X ^ posetBlockWeight P π v := by
  have hfin :
      (Submodule.span (ZMod 2) {v} : Set (((i : ι) × Fin (π i)) → ZMod 2)).Finite :=
    Set.toFinite _
  have hset : hfin.toFinset = {0, v} := by
    ext u
    rw [Set.Finite.mem_toFinset, SetLike.mem_coe, Submodule.mem_span_singleton,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ h.elim (fun hu ↦ ⟨0, hu ▸ zero_smul _ _⟩)
      (fun hu ↦ ⟨1, hu ▸ one_smul _ _⟩)⟩
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
    · exact Or.inl (hc.symm.trans (zero_smul _ _))
    · exact Or.inr (hc.symm.trans (one_smul _ _))
  rw [posetBlockWeightPolynomial_eq_sum P π hfin, hset, Finset.sum_pair hv0.symm,
    posetBlockWeight_zero, pow_zero]

private lemma example1_weightPoly_single {i : Fin 3} (hi : i ≠ 0) (r : Fin (example1Pi i)) :
    let p : (j : Fin 3) × Fin (example1Pi j) := ⟨i, r⟩
    let C : TauCeti.LinearCode (ZMod 2) ((j : Fin 3) × Fin (example1Pi j)) :=
      Submodule.span (ZMod 2) {Pi.single p (1 : ZMod 2)}
    posetBlockWeightPolynomial example1Poset example1Pi
        (C : Set (((j : Fin 3) × Fin (example1Pi j)) → ZMod 2)) =
      1 + Polynomial.X ^ 2 := by
  classical
  intro p C
  let v : ((j : Fin 3) × Fin (example1Pi j)) → ZMod 2 := Pi.single p 1
  have hv0 : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h p
    rw [Pi.zero_apply] at h0; dsimp only [v] at h0; rw [Pi.single_eq_same] at h0
    exact one_ne_zero h0
  have hsupp : (posetBlockSupport example1Poset example1Pi v : Set (Fin 3)) = {0, i} := by
    ext j
    simp only [SetLike.mem_coe, mem_posetBlockSupport_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, hjk⟩
      have hki : k = i := by
        by_contra hne
        apply hk; ext s; rw [blockSlice_apply, Pi.zero_apply]
        exact Pi.single_eq_of_ne (fun h ↦ hne (congrArg Sigma.fst h)) _
      rw [hki] at hjk
      rcases (example1Poset_le_iff j i).mp hjk with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · intro hj
      refine ⟨i, fun h0 ↦ ?_, ?_⟩
      · have h1 := congrFun h0 r
        rw [blockSlice_apply, Pi.zero_apply] at h1; dsimp only [v, p] at h1
        rw [Pi.single_eq_same] at h1; exact one_ne_zero h1
      · rcases hj with rfl | rfl <;> simp [example1Poset_le_iff]
  have hwt : posetBlockWeight example1Poset example1Pi v = 2 := by
    rw [posetBlockWeight_def]
    change Nat.card (posetBlockSupport example1Poset example1Pi v : Set (Fin 3)) = 2
    rw [hsupp, Nat.card_coe_set_eq, Set.ncard_pair hi.symm]
  rw [span_singleton_zmod2_poly _ _ hv0, hwt]

/-- The `(example1Poset, example1Pi)`-weight enumerator of `example1Code1` is `1 + X^2`. -/
theorem example1_weightPoly_code1 :
    posetBlockWeightPolynomial example1Poset example1Pi
        (example1Code1 : Set (((i : Fin 3) × Fin (example1Pi i)) → ZMod 2)) =
      1 + Polynomial.X ^ 2 := by
  rw [example1Code1_def]
  exact example1_weightPoly_single (by decide) ⟨0, by decide⟩

/-- The `(example1Poset, example1Pi)`-weight enumerator of `example1Code2` is `1 + X^2`. -/
theorem example1_weightPoly_code2 :
    posetBlockWeightPolynomial example1Poset example1Pi
        (example1Code2 : Set (((i : Fin 3) × Fin (example1Pi i)) → ZMod 2)) =
      1 + Polynomial.X ^ 2 := by
  rw [example1Code2_def]
  exact example1_weightPoly_single (by decide) ⟨0, by decide⟩

private def ex1Word (a b c d : ZMod 2) : ((i : Fin 3) × Fin (example1Pi i)) → ZMod 2
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, ⟨0, _⟩⟩ => c
  | ⟨2, ⟨1, _⟩⟩ => d

private lemma posetBlockWeight_dual_ex1Word (a b c d : ZMod 2) :
    posetBlockWeight (PosetBlock.dualOrder example1Poset) example1Pi (ex1Word a b c d) =
      if a ≠ 0 then 3
      else (if b ≠ 0 then 1 else 0) + (if c ≠ 0 ∨ d ≠ 0 then 1 else 0) := by
  classical
  let u := ex1Word a b c d
  have hs0 : blockSlice example1Pi u 0 ≠ 0 ↔ a ≠ 0 := by
    rw [ne_eq, funext_iff]; simp_rw [blockSlice_apply, Pi.zero_apply]
    exact ⟨fun h ha ↦ h fun r ↦ by fin_cases r; exact ha, fun ha h ↦ ha (h ⟨0, by decide⟩)⟩
  have hs1 : blockSlice example1Pi u 1 ≠ 0 ↔ b ≠ 0 := by
    rw [ne_eq, funext_iff]; simp_rw [blockSlice_apply, Pi.zero_apply]
    exact ⟨fun h hb ↦ h fun r ↦ by fin_cases r; exact hb, fun hb h ↦ hb (h ⟨0, by decide⟩)⟩
  have hs2 : blockSlice example1Pi u 2 ≠ 0 ↔ c ≠ 0 ∨ d ≠ 0 := by
    rw [ne_eq, funext_iff]; simp_rw [blockSlice_apply, Pi.zero_apply]
    exact ⟨fun h ↦ by_contra fun hcd ↦ by
        simp only [not_or, not_ne_iff] at hcd
        exact h fun r ↦ by fin_cases r <;> simp [u, ex1Word, hcd],
      fun hcd h ↦ hcd.elim (fun hc ↦ hc (h ⟨0, by decide⟩)) (fun hd ↦ hd (h ⟨1, by decide⟩))⟩
  let S : Finset (Fin 3) := Finset.univ.filter fun j : Fin 3 ↦
    a ≠ 0 ∨ (j = 1 ∧ b ≠ 0) ∨ (j = 2 ∧ (c ≠ 0 ∨ d ≠ 0))
  have hsupp :
      (posetBlockSupport (PosetBlock.dualOrder example1Poset) example1Pi u : Set (Fin 3)) =
        (S : Set (Fin 3)) := by
    ext j; rw [SetLike.mem_coe, mem_posetBlockSupport_iff, Finset.mem_coe, Finset.mem_filter]
    simp_rw [PosetBlock.dualOrder_le_iff, example1Poset_le_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, hjk⟩; refine ⟨Finset.mem_univ j, ?_⟩; fin_cases k
      · exact Or.inl (hs0.mp hk)
      · rcases hjk with rfl | hk0
        · exact Or.inr (Or.inl ⟨rfl, hs1.mp hk⟩)
        · cases hk0
      · rcases hjk with rfl | hk0
        · exact Or.inr (Or.inr ⟨rfl, hs2.mp hk⟩)
        · cases hk0
    · rintro ⟨_, ha | ⟨rfl, hb⟩ | ⟨rfl, hcd⟩⟩
      · exact ⟨0, hs0.mpr ha, Or.inr rfl⟩
      · exact ⟨1, hs1.mpr hb, Or.inl rfl⟩
      · exact ⟨2, hs2.mpr hcd, Or.inl rfl⟩
  rw [posetBlockWeight_def]
  change Nat.card (posetBlockSupport (PosetBlock.dualOrder example1Poset) example1Pi u :
    Set (Fin 3)) = _
  rw [hsupp, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  dsimp only [S]; rw [Finset.card_filter, Fin.sum_univ_three]
  by_cases ha : a ≠ 0 <;> by_cases hb : b ≠ 0 <;> by_cases hcd : c ≠ 0 ∨ d ≠ 0 <;>
    simp [ha, hb, hcd]

private lemma zmod2_cases_sum (f : ZMod 2 → Polynomial ℤ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

/-- The `(dualOrder example1Poset, example1Pi)`-weight enumerator of `example1Code1⊥` is
`1 + 2X + X^2 + 4X^3`. -/
theorem example1_weightPoly_dual1 :
    posetBlockWeightPolynomial (PosetBlock.dualOrder example1Poset) example1Pi
        (Submodule.euclideanDual example1Code1 :
          Set (((i : Fin 3) × Fin (example1Pi i)) → ZMod 2)) =
      1 + 2 * Polynomial.X + Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 := by
  classical
  let mk : ZMod 2 × ZMod 2 × ZMod 2 → ((i : Fin 3) × Fin (example1Pi i)) → ZMod 2 :=
    fun ⟨a, b, d⟩ ↦ ex1Word a b 0 d
  have hmk_inj : Function.Injective mk := by
    rintro ⟨a₁, b₁, d₁⟩ ⟨a₂, b₂, d₂⟩ h
    have ha : a₁ = a₂ := congrFun h ⟨0, (⟨0, by decide⟩ : Fin (example1Pi 0))⟩
    have hb : b₁ = b₂ := congrFun h ⟨1, (⟨0, by decide⟩ : Fin (example1Pi 1))⟩
    have hd : d₁ = d₂ := congrFun h ⟨2, (⟨1, by decide⟩ : Fin (example1Pi 2))⟩
    simp [ha, hb, hd]
  have hfin : (Submodule.euclideanDual example1Code1 :
      Set (((i : Fin 3) × Fin (example1Pi i)) → ZMod 2)).Finite := Set.toFinite _
  let p : (i : Fin 3) × Fin (example1Pi i) := ⟨2, (⟨0, by decide⟩ : Fin (example1Pi 2))⟩
  have hmem : ∀ u, u ∈ Submodule.euclideanDual example1Code1 ↔ u p = 0 := fun u ↦ by
    rw [example1Code1_def, Submodule.mem_euclideanDual_span]; simp [p]
  have himg : hfin.toFinset = Finset.univ.image mk := by
    ext u; rw [Set.Finite.mem_toFinset, SetLike.mem_coe, hmem, Finset.mem_image]
    refine ⟨fun hu ↦ ⟨(u ⟨0, ⟨0, by decide⟩⟩, u ⟨1, ⟨0, by decide⟩⟩, u ⟨2, ⟨1, by decide⟩⟩),
      Finset.mem_univ _, ?_⟩, fun ⟨⟨_, _, _⟩, _, h⟩ ↦ h ▸ rfl⟩
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> first | exact hu.symm | rfl
  rw [posetBlockWeightPolynomial_eq_sum _ _ hfin, himg,
    Finset.sum_image (fun x _ y _ h ↦ hmk_inj h), Fintype.sum_prod_type, zmod2_cases_sum]
  simp only [Fintype.sum_prod_type, zmod2_cases_sum, mk, posetBlockWeight_dual_ex1Word]
  norm_num; ring

/-- The `(dualOrder example1Poset, example1Pi)`-weight enumerator of `example1Code2⊥` is
`1 + 3X + 4X^3`. -/
theorem example1_weightPoly_dual2 :
    posetBlockWeightPolynomial (PosetBlock.dualOrder example1Poset) example1Pi
        (Submodule.euclideanDual example1Code2 :
          Set (((i : Fin 3) × Fin (example1Pi i)) → ZMod 2)) =
      1 + 3 * Polynomial.X + 4 * Polynomial.X ^ 3 := by
  classical
  let mk : ZMod 2 × ZMod 2 × ZMod 2 → ((i : Fin 3) × Fin (example1Pi i)) → ZMod 2 :=
    fun ⟨a, c, d⟩ ↦ ex1Word a 0 c d
  have hmk_inj : Function.Injective mk := by
    rintro ⟨a₁, c₁, d₁⟩ ⟨a₂, c₂, d₂⟩ h
    have ha : a₁ = a₂ := congrFun h ⟨0, (⟨0, by decide⟩ : Fin (example1Pi 0))⟩
    have hc : c₁ = c₂ := congrFun h ⟨2, (⟨0, by decide⟩ : Fin (example1Pi 2))⟩
    have hd : d₁ = d₂ := congrFun h ⟨2, (⟨1, by decide⟩ : Fin (example1Pi 2))⟩
    simp [ha, hc, hd]
  have hfin : (Submodule.euclideanDual example1Code2 :
      Set (((i : Fin 3) × Fin (example1Pi i)) → ZMod 2)).Finite := Set.toFinite _
  let p : (i : Fin 3) × Fin (example1Pi i) := ⟨1, (⟨0, by decide⟩ : Fin (example1Pi 1))⟩
  have hmem : ∀ u, u ∈ Submodule.euclideanDual example1Code2 ↔ u p = 0 := fun u ↦ by
    rw [example1Code2_def, Submodule.mem_euclideanDual_span]; simp [p]
  have himg : hfin.toFinset = Finset.univ.image mk := by
    ext u; rw [Set.Finite.mem_toFinset, SetLike.mem_coe, hmem, Finset.mem_image]
    refine ⟨fun hu ↦ ⟨(u ⟨0, ⟨0, by decide⟩⟩, u ⟨2, ⟨0, by decide⟩⟩, u ⟨2, ⟨1, by decide⟩⟩),
      Finset.mem_univ _, ?_⟩, fun ⟨⟨_, _, _⟩, _, h⟩ ↦ h ▸ rfl⟩
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> first | exact hu.symm | rfl
  rw [posetBlockWeightPolynomial_eq_sum _ _ hfin, himg,
    Finset.sum_image (fun x _ y _ h ↦ hmk_inj h), Fintype.sum_prod_type, zmod2_cases_sum]
  simp only [Fintype.sum_prod_type, zmod2_cases_sum, mk, posetBlockWeight_dual_ex1Word]
  norm_num; ring

/-- The pair `(example1Poset, example1Pi)` over `ZMod 2` does not admit a MacWilliams-type
identity, showing that being hierarchical is not sufficient. -/
theorem example1_not_admitsMacWilliams :
    ¬ AdmitsMacWilliamsIdentity (ZMod 2) example1Poset example1Pi := by
  intro hMW
  have hcode :
      posetBlockWeightPolynomial example1Poset example1Pi
          (example1Code1 : Set (((i : Fin 3) × Fin (example1Pi i)) → ZMod 2)) =
        posetBlockWeightPolynomial example1Poset example1Pi
          (example1Code2 : Set (((i : Fin 3) × Fin (example1Pi i)) → ZMod 2)) :=
    example1_weightPoly_code1.trans example1_weightPoly_code2.symm
  have hdual := (admitsMacWilliamsIdentity_def _ _ _).mp hMW example1Code1 example1Code2 hcode
  rw [example1_weightPoly_dual1, example1_weightPoly_dual2] at hdual
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff 2) hdual
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_mul_X,
    Polynomial.coeff_X_pow] at hcoeff
  norm_num at hcoeff

end Example1

/-! ### 2. Full Dual Weight Characterization and Divisibility -/

section Lema2

private lemma suffixLevelDim_one_eq_sum_sdiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PartialOrder ι) (π : ι → ℕ) :
    suffixLevelDim P π 1 = ∑ j ∈ Finset.univ \ posetLevel P 1, π j := by
  rw [suffixLevelDim_def, prefixLevelDim_def, Finset.Icc_self, Finset.sum_singleton,
    levelDim_def, totalBlockDim_def]
  have hsdiff := Finset.sum_sdiff (f := π) (Finset.subset_univ (posetLevel P 1))
  omega

/-- A word has full `(dualOrder P, π)`-weight iff its block support contains the minimal level
`posetLevel P 1`. -/
theorem posetBlockWeight_dual_eq_card_iff {ι : Type*} [Fintype ι] (P : PartialOrder ι)
    (π : ι → ℕ) {A : Type*} [Zero A] (u : ((j : ι) × Fin (π j)) → A) :
    posetBlockWeight (PosetBlock.dualOrder P) π u = Fintype.card ι ↔
      (posetLevel P 1 : Set ι) ⊆ blockSupport π u := by
  classical
  have hfull : posetBlockWeight (PosetBlock.dualOrder P) π u = Fintype.card ι ↔
      (posetBlockSupport (PosetBlock.dualOrder P) π u : Set ι) = Set.univ := by
    rw [posetBlockWeight_def]
    let S : Finset ι :=
      Finset.univ.filter (fun x ↦ x ∈ posetBlockSupport (PosetBlock.dualOrder P) π u)
    have hS : (S : Set ι) = (posetBlockSupport (PosetBlock.dualOrder P) π u : Set ι) := by
      ext x; simp [S]
    have hcard : Nat.card (posetBlockSupport (PosetBlock.dualOrder P) π u) = S.card := by
      change Nat.card (posetBlockSupport (PosetBlock.dualOrder P) π u : Set ι) = S.card
      rw [← hS, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hcard, Finset.card_eq_iff_eq_univ, ← Finset.coe_eq_univ, hS]
  rw [hfull, Set.eq_univ_iff_forall]
  simp_rw [SetLike.mem_coe, mem_posetBlockSupport_iff, PosetBlock.dualOrder_le_iff,
    Set.subset_def, Finset.mem_coe, mem_blockSupport_iff]
  refine ⟨fun h j hj ↦ ?_, fun h x ↦ ?_⟩
  · have hmin : @IsMin ι P.toLE j :=
      (@Order.strictPointHeight_eq_zero_iff_isMin ι P inferInstance j).mp (by
        have hr := (mem_posetLevel_iff P).mp hj
        rw [posetRank_def] at hr
        omega)
    obtain ⟨y, hy, hyj⟩ := h j
    exact (P.le_antisymm _ _ hyj (hmin hyj)) ▸ hy
  · obtain ⟨z, hz0, hzx⟩ := @Order.exists_mem_heightLayer_zero_le ι P inferInstance x
    rw [heightLayer_eq_posetLevel P 0] at hz0
    exact ⟨z, h z hz0, hzx⟩

/-- Equivalent elementwise form of `posetBlockWeight_dual_eq_card_iff`. -/
theorem posetBlockWeight_dual_eq_card_iff_forall {ι : Type*} [Fintype ι] (P : PartialOrder ι)
    (π : ι → ℕ) {A : Type*} [Zero A] (u : ((j : ι) × Fin (π j)) → A) :
    posetBlockWeight (PosetBlock.dualOrder P) π u = Fintype.card ι ↔
      ∀ j ∈ posetLevel P 1, blockSlice π u j ≠ 0 := by
  rw [posetBlockWeight_dual_eq_card_iff]
  simp only [Set.subset_def, Finset.mem_coe, mem_blockSupport_iff]

/-- If `blockSupport π u ⊆ posetLevel P 1`, then `(Nat.card F) ^ suffixLevelDim P π 1` divides
the number of words orthogonal to `u` of full `(dualOrder P, π)`-weight. -/
theorem suffixLevelDim_pow_dvd_card_orthogonal_dual_weight {ι : Type*} [Fintype ι]
    {F : Type*} [Field F] [Finite F] {P : PartialOrder ι} {π : ι → ℕ}
    {u : ((j : ι) × Fin (π j)) → F}
    (hu : blockSupport π u ⊆ (posetLevel P 1 : Set ι)) :
    (Nat.card F) ^ suffixLevelDim P π 1 ∣
      Nat.card {v : ((j : ι) × Fin (π j)) → F //
        u ⬝ᵥ v = 0 ∧ posetBlockWeight (PosetBlock.dualOrder P) π v = Fintype.card ι} := by
  classical
  let W := ((j : ι) × Fin (π j)) → F
  let ι₀ := {j : ι // j ∈ posetLevel P 1}
  let ιc := {j : ι // j ∉ posetLevel P 1}
  let W₀ := ∀ j : ι₀, Fin (π j.1) → F
  let Wc := ∀ j : ιc, Fin (π j.1) → F
  let split : W ≃ W₀ × Wc :=
    { toFun := fun v ↦ (fun j k ↦ v ⟨j.1, k⟩, fun j k ↦ v ⟨j.1, k⟩)
      invFun := fun p ⟨j, k⟩ ↦
        if h : j ∈ posetLevel P 1 then p.1 ⟨j, h⟩ k else p.2 ⟨j, h⟩ k
      left_inv := fun v ↦ funext fun ⟨j, k⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨f₁, f₂⟩ ↦ Prod.ext
        (funext fun ⟨j, hj⟩ ↦ funext fun k ↦ by dsimp only; split_ifs; rfl)
        (funext fun ⟨j, hj⟩ ↦ funext fun k ↦ by dsimp only; split_ifs; rfl) }
  have hslice_eq (v : W) (j : ι₀) : (split v).1 j = blockSlice π v j.1 :=
    funext fun k ↦ (blockSlice_apply π v j.1 k).symm
  have hdot : ∀ v : W, u ⬝ᵥ v =
      ∑ j : ι₀, ∑ k : Fin (π j.1), u ⟨j.1, k⟩ * (split v).1 j k := fun v ↦ by
    rw [dotProduct, Fintype.sum_sigma]
    have hzero : ∀ j ∉ posetLevel P 1, ∑ k : Fin (π j), u ⟨j, k⟩ * v ⟨j, k⟩ = 0 := fun j hj ↦ by
      have hns : j ∉ blockSupport π u := fun hs ↦ hj (hu hs)
      rw [mem_blockSupport_iff, not_not] at hns
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : u ⟨j, k⟩ = 0 := by simpa [blockSlice_apply] using congrFun hns k
      rw [hk, zero_mul]
    rw [← Finset.sum_filter_of_ne (p := fun j ↦ j ∈ posetLevel P 1)
      (fun j _ hne ↦ by_contra fun hn ↦ hne (hzero j hn))]
    refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  let A := {f : W₀ //
    (∑ j : ι₀, ∑ k : Fin (π j.1), u ⟨j.1, k⟩ * f j k) = 0 ∧ ∀ j : ι₀, f j ≠ 0}
  let S := {v : W // u ⬝ᵥ v = 0 ∧ posetBlockWeight (PosetBlock.dualOrder P) π v = Fintype.card ι}
  have hcond : ∀ v : W,
      (u ⬝ᵥ v = 0 ∧ posetBlockWeight (PosetBlock.dualOrder P) π v = Fintype.card ι) ↔
        ((∑ j : ι₀, ∑ k : Fin (π j.1), u ⟨j.1, k⟩ * (split v).1 j k) = 0 ∧
          ∀ j : ι₀, (split v).1 j ≠ 0) := fun v ↦ by
    rw [hdot v, posetBlockWeight_dual_eq_card_iff_forall]
    refine and_congr_right fun _ ↦
      ⟨fun h j ↦ (hslice_eq v j).symm ▸ h j.1 j.2, fun h j hj ↦ (hslice_eq v ⟨j, hj⟩) ▸ h ⟨j, hj⟩⟩
  let eS : S ≃ A × Wc :=
    { toFun := fun ⟨v, hv⟩ ↦ (⟨(split v).1, (hcond v).mp hv⟩, (split v).2)
      invFun := fun ⟨⟨f₁, hf₁⟩, f₂⟩ ↦ ⟨split.symm (f₁, f₂), (hcond _).mpr (by simpa using hf₁)⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (split.left_inv v)
      right_inv := fun ⟨⟨f₁, _⟩, f₂⟩ ↦ by
        ext
        · change (split (split.symm (f₁, f₂))).1 _ _ = f₁ _ _; rw [split.apply_symm_apply]
        · change (split (split.symm (f₁, f₂))).2 _ _ = f₂ _ _; rw [split.apply_symm_apply] }
  have hF : Fintype F := Fintype.ofFinite F
  have hWc : Nat.card Wc = (Nat.card F) ^ suffixLevelDim P π 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, Nat.card_eq_fintype_card]
    simp_rw [Fintype.card_fun, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
    congr 1; rw [suffixLevelDim_one_eq_sum_sdiff]
    refine Finset.sum_bij (fun j _ ↦ j.1)
      (fun j _ ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_sdiff.mp hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [Nat.card_congr eS, Nat.card_prod, hWc]
  exact dvd_mul_left _ _

end Lema2

/-! ### 3. Inter-Level Comparability (Lemma 2, `lema3i`) and Peeling (Lemma 3, `lema4i`) -/

section Lema3AndLema4

private lemma natCard_subtype_ne {α : Type*} [Fintype α] (a : α) :
    Nat.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hcompl := Fintype.card_subtype_compl (fun x : α ↦ x = a)
  have heq : {x : α // x = a} ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ ⟨a, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm, fun _ ↦ rfl⟩
  have h1 : Fintype.card {x : α // x = a} = 1 := by
    rw [Fintype.card_congr heq, Fintype.card_unit]
  rw [h1] at hcompl
  exact hcompl

private lemma natCard_fin_fun_ne_zero {F : Type*} [Field F] [Finite F] (n : ℕ) :
    Nat.card {f : Fin n → F // f ≠ 0} = (Nat.card F) ^ n - 1 := by
  classical
  have hF : Fintype F := Fintype.ofFinite F
  rw [natCard_subtype_ne (0 : Fin n → F), Fintype.card_fun, Fintype.card_fin,
    Nat.card_eq_fintype_card]

private lemma natCard_fin_fun_apply_zero {F : Type*} [Field F] [Finite F]
    {n : ℕ} (hn : 0 < n) :
    Nat.card {f : Fin n → F // f ⟨0, hn⟩ = 0} = (Nat.card F) ^ (n - 1) := by
  have hF : Fintype F := Fintype.ofFinite F
  let k₀ : Fin n := ⟨0, hn⟩
  let e : {f : Fin n → F // f k₀ = 0} ≃ ({k : Fin n // k ≠ k₀} → F) :=
    { toFun := fun f k ↦ f.1 k.1
      invFun := fun g ↦ ⟨fun k ↦ if h : k = k₀ then 0 else g ⟨k, h⟩, by simp⟩
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| funext fun k ↦ by
        dsimp only; split_ifs with h
        · exact h ▸ hf.symm
        · rfl
      right_inv := fun g ↦ funext fun ⟨k, hk⟩ ↦ by
        dsimp only; split_ifs with h
        · exact absurd h hk
        · rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun]
  simp_rw [← Nat.card_eq_fintype_card]
  rw [natCard_subtype_ne k₀, Fintype.card_fin, Nat.card_eq_fintype_card]

private lemma natCard_fin_fun_ne_zero_and_apply_zero {F : Type*} [Field F] [Finite F]
    {n : ℕ} (hn : 0 < n) :
    Nat.card {f : Fin n → F // f ≠ 0 ∧ f ⟨0, hn⟩ = 0} = (Nat.card F) ^ (n - 1) - 1 := by
  classical
  let k₀ : Fin n := ⟨0, hn⟩
  let zeroSub : {f : Fin n → F // f k₀ = 0} := ⟨0, rfl⟩
  let e : {f : Fin n → F // f ≠ 0 ∧ f k₀ = 0} ≃
      {g : {f : Fin n → F // f k₀ = 0} // g ≠ zeroSub} :=
    { toFun := fun ⟨f, hne, h0⟩ ↦ ⟨⟨f, h0⟩, fun hg ↦ hne (congrArg Subtype.val hg)⟩
      invFun := fun ⟨⟨f, h0⟩, hg⟩ ↦ ⟨f, fun hf ↦ hg (Subtype.ext hf), h0⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hF : Fintype F := Fintype.ofFinite F
  rw [Nat.card_congr e, natCard_subtype_ne zeroSub, ← Nat.card_eq_fintype_card,
    natCard_fin_fun_apply_zero hn]

private lemma posetBlockWeightPolynomial_span_singleton_field {ι F : Type*} [Fintype ι]
    [Field F] [Finite F] (P : PartialOrder ι) (π : ι → ℕ)
    {v : ((j : ι) × Fin (π j)) → F} (hv0 : v ≠ 0) :
    posetBlockWeightPolynomial P π
        (Submodule.span F {v} : Set (((j : ι) × Fin (π j)) → F)) =
      1 + Polynomial.C ((Nat.card F : ℤ) - 1) * Polynomial.X ^ posetBlockWeight P π v := by
  classical
  have hF : Fintype F := Fintype.ofFinite F
  have hfin : (Submodule.span F {v} : Set (((j : ι) × Fin (π j)) → F)).Finite := Set.toFinite _
  let fwd : F → ((j : ι) × Fin (π j)) → F := fun c ↦ c • v
  have hfwd_inj : Function.Injective fwd := fun a b hab ↦ by
    dsimp only [fwd] at hab
    have hsub : (a - b) • v = 0 := by rw [sub_smul, hab, sub_self]
    rcases smul_eq_zero.mp hsub with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hv0
  have himg : hfin.toFinset = Finset.univ.image fwd := by
    ext u
    rw [Set.Finite.mem_toFinset, SetLike.mem_coe, Submodule.mem_span_singleton, Finset.mem_image]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, Finset.mem_univ c, hc⟩, fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩⟩
  rw [posetBlockWeightPolynomial_eq_sum P π hfin, himg,
    Finset.sum_image (fun x _ y _ h ↦ hfwd_inj h),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  dsimp only [fwd]
  rw [zero_smul, posetBlockWeight_zero, pow_zero]
  have hrest : ∀ c ∈ Finset.univ.erase (0 : F),
      (Polynomial.X : Polynomial ℤ) ^ posetBlockWeight P π (c • v) =
        (Polynomial.X : Polynomial ℤ) ^ posetBlockWeight P π v := fun c hc ↦ by
    rw [posetBlockWeight_smul_eq P π (Finset.mem_erase.mp hc).1 v]
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.cast_pred Nat.card_pos, map_sub, map_natCast, map_one]

private lemma coprime_pow_sub_one {q a : ℕ} (hq : 1 < q) (ha : 0 < a) :
    Nat.Coprime q (q ^ a - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hd_q : q.gcd (q ^ a - 1) ∣ q := Nat.gcd_dvd_left _ _
  have hd_sub : q.gcd (q ^ a - 1) ∣ q ^ a - 1 := Nat.gcd_dvd_right _ _
  have hd_pow : q.gcd (q ^ a - 1) ∣ q ^ a := hd_q.trans (dvd_pow_self q ha.ne')
  have h1le : 1 ≤ q ^ a := Nat.one_le_pow a q (by omega)
  have hd1 : q.gcd (q ^ a - 1) ∣ 1 :=
    (Nat.dvd_add_right hd_sub).mp ((Nat.sub_add_cancel h1le).symm ▸ hd_pow)
  exact hne (Nat.dvd_one.mp hd1)

/-- If `(ι, P, π)` admits a MacWilliams-type identity (with `0 < π j` for all `j`), then every
element of level `1` lies below every element of level `2`. -/
theorem lema3i {ι : Type*} [Fintype ι] {F : Type*} [Field F] [Finite F]
    {P : PartialOrder ι} {π : ι → ℕ} (hπ : ∀ j, 0 < π j)
    (hMW : AdmitsMacWilliamsIdentity F P π) :
    ∀ j ∈ posetLevel P 1, ∀ i ∈ posetLevel P 2, P.le j i := by
  classical
  by_contra! hcon
  obtain ⟨j₀, hj₀, i, hi, hnle⟩ := hcon
  have hi_not_l1 : i ∉ posetLevel P 1 := fun h1 ↦ by
    have hr1 := (mem_posetLevel_iff P).mp h1
    have hr2 := (mem_posetLevel_iff P).mp hi
    omega
  let p_i : (j : ι) × Fin (π j) := ⟨i, ⟨0, hπ i⟩⟩
  let u : ((j : ι) × Fin (π j)) → F := Pi.single p_i 1
  have hu0 : u ≠ 0 := fun h ↦ by
    have h1 := congrFun h p_i
    rw [Pi.zero_apply] at h1
    dsimp only [u] at h1
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  let k := posetBlockWeight P π u
  have hk_pos : 1 ≤ k := (posetBlockWeight_pos_iff P π u).mpr hu0
  have hsupp_u : (posetBlockSupport P π u : Set ι) = {x : ι | P.le x i} := by
    ext x
    rw [SetLike.mem_coe, mem_posetBlockSupport_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, hxy⟩
      have hyi : y = i := by
        by_contra hne
        apply hy
        ext r
        rw [blockSlice_apply, Pi.zero_apply]
        exact Pi.single_eq_of_ne (fun h ↦ hne (congrArg Sigma.fst h)) _
      exact hyi ▸ hxy
    · intro hxi
      refine ⟨i, fun h0 ↦ ?_, hxi⟩
      have h1 := congrFun h0 ⟨0, hπ i⟩
      rw [blockSlice_apply, Pi.zero_apply] at h1
      dsimp only [u, p_i] at h1
      rw [Pi.single_eq_same] at h1
      exact one_ne_zero h1
  have hsub_u : (posetBlockSupport P π u : Set ι) ⊆
      ((insert i ((posetLevel P 1).erase j₀) : Finset ι) : Set ι) := by
    intro x hx
    rw [hsupp_u, Set.mem_ofPred_eq] at hx
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase, mem_posetLevel_iff]
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact Or.inl rfl
    · right
      have hne : x ≠ j₀ := fun hxj ↦ hnle (hxj ▸ hx)
      have hrank : posetRank P x = 1 := by
        have hst := @Order.strictPointHeight_strict_mono ι P inferInstance x i hlt
        have hr2 := (mem_posetLevel_iff P).mp hi
        rw [posetRank_def] at hr2 ⊢
        omega
      exact ⟨hne, hrank⟩
  have hk_le : k ≤ (posetLevel P 1).card := by
    have hk_card : k = Nat.card (posetBlockSupport P π u : Set ι) := posetBlockWeight_def P π u
    have hcard_le : k ≤ (insert i ((posetLevel P 1).erase j₀)).card := by
      rw [hk_card, Nat.card_coe_set_eq,
        ← Set.ncard_coe_finset (insert i ((posetLevel P 1).erase j₀))]
      exact Set.ncard_le_ncard hsub_u (Set.toFinite _)
    have hi_not_er : i ∉ (posetLevel P 1).erase j₀ :=
      fun h ↦ hi_not_l1 (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hi_not_er, Finset.card_erase_of_mem hj₀] at hcard_le
    have hl1_pos : 1 ≤ (posetLevel P 1).card := Finset.card_pos.mpr ⟨j₀, hj₀⟩
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hk_le
  let v : ((j : ι) × Fin (π j)) → F :=
    ∑ x ∈ S, Pi.single (⟨x, ⟨0, hπ x⟩⟩ : (j : ι) × Fin (π j)) 1
  have hv_slice : ∀ y : ι, blockSlice π v y ≠ 0 ↔ y ∈ S := fun y ↦ by
    constructor
    · intro hy
      by_contra hyS
      apply hy
      ext r
      rw [blockSlice_apply, Pi.zero_apply]
      dsimp only [v]
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun x hx ↦
        Pi.single_eq_of_ne (fun h ↦ hyS (by rw [(Sigma.mk.inj h).1]; exact hx)) _
    · intro hy h0
      have h1 := congrFun h0 ⟨0, hπ y⟩
      rw [blockSlice_apply, Pi.zero_apply] at h1; dsimp only [v] at h1
      rw [Finset.sum_apply,
        Finset.sum_eq_single y
          (fun x _ hxy ↦ Pi.single_eq_of_ne (fun h ↦ hxy (Sigma.mk.inj h).1.symm) _)
          (fun hy' ↦ absurd hy hy'),
        Pi.single_eq_same] at h1
      exact one_ne_zero h1
  have hsupp_v : (posetBlockSupport P π v : Set ι) = (S : Set ι) := by
    ext y
    rw [SetLike.mem_coe, mem_posetBlockSupport_iff, Finset.mem_coe]
    refine ⟨?_, fun hy ↦ ⟨y, (hv_slice y).mpr hy, P.le_refl y⟩⟩
    rintro ⟨x, hx, hyx⟩
    have hxS : x ∈ S := (hv_slice x).mp hx
    have hmin : @IsMin ι P.toLE x :=
      (@Order.strictPointHeight_eq_zero_iff_isMin ι P inferInstance x).mp (by
        have hr := (mem_posetLevel_iff P).mp (hS_sub hxS)
        rw [posetRank_def] at hr; omega)
    exact (P.le_antisymm _ _ hyx (hmin hyx)) ▸ hxS
  have hv_wt : posetBlockWeight P π v = k := by
    rw [posetBlockWeight_def]
    change Nat.card (posetBlockSupport P π v : Set ι) = k
    rw [hsupp_v, Nat.card_coe_set_eq, Set.ncard_coe_finset, hS_card]
  have hv0 : v ≠ 0 := fun hv ↦ by rw [hv, posetBlockWeight_zero] at hv_wt; omega
  let W := ((j : ι) × Fin (π j)) → F
  let C_u : TauCeti.LinearCode F ((j : ι) × Fin (π j)) := Submodule.span F {u}
  let C_v : TauCeti.LinearCode F ((j : ι) × Fin (π j)) := Submodule.span F {v}
  have hpoly_eq :
      posetBlockWeightPolynomial P π (C_u : Set W) =
        posetBlockWeightPolynomial P π (C_v : Set W) := by
    rw [posetBlockWeightPolynomial_span_singleton_field P π hu0,
      posetBlockWeightPolynomial_span_singleton_field P π hv0, hv_wt]
  have hdual_eq := congrArg (fun p : Polynomial ℤ ↦ p.coeff (Fintype.card ι))
    ((admitsMacWilliamsIdentity_def _ _ _).mp hMW C_u C_v hpoly_eq)
  simp only [coeff_posetBlockWeightPolynomial] at hdual_eq
  have hdist_eq :
      posetBlockWeightDistribution (PosetBlock.dualOrder P) π
          (Submodule.euclideanDual C_u : Set W) (Fintype.card ι) =
        posetBlockWeightDistribution (PosetBlock.dualOrder P) π
          (Submodule.euclideanDual C_v : Set W) (Fintype.card ι) :=
    Int.ofNat.inj hdual_eq
  have hsupp_v_sub : blockSupport π v ⊆ (posetLevel P 1 : Set ι) := fun y hy ↦
    hS_sub ((hv_slice y).mp ((mem_blockSupport_iff π v y).mp hy))
  have hdvd_v : (Nat.card F) ^ suffixLevelDim P π 1 ∣
      posetBlockWeightDistribution (PosetBlock.dualOrder P) π
        (Submodule.euclideanDual C_v : Set W) (Fintype.card ι) := by
    rw [posetBlockWeightDistribution_def]
    have heq :
        {x : W // x ∈ (Submodule.euclideanDual C_v : Set W) ∧
          posetBlockWeight (PosetBlock.dualOrder P) π x = Fintype.card ι} =
        {x : W // v ⬝ᵥ x = 0 ∧
          posetBlockWeight (PosetBlock.dualOrder P) π x = Fintype.card ι} := by
      congr 1; ext x
      rw [SetLike.mem_coe, show C_v = Submodule.span F {v} from rfl,
        Submodule.mem_euclideanDual_span]
      simp
    rw [heq]
    exact suffixLevelDim_pow_dvd_card_orthogonal_dual_weight hsupp_v_sub
  let q := Nat.card F
  have hF : Fintype F := Fintype.ofFinite F
  have hq_gt : 1 < q := Finite.one_lt_card
  have hi_mem : i ∈ Finset.univ \ posetLevel P 1 :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_not_l1⟩
  have hpi_le_suf : π i ≤ suffixLevelDim P π 1 := by
    rw [suffixLevelDim_one_eq_sum_sdiff]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi_mem
  have hsuf_pos : 1 ≤ suffixLevelDim P π 1 := (hπ i).trans_le hpi_le_suf
  have hcount_u :
      posetBlockWeightDistribution (PosetBlock.dualOrder P) π
          (Submodule.euclideanDual C_u : Set W) (Fintype.card ι) =
        q ^ (suffixLevelDim P π 1 - 1) * ∏ j ∈ posetLevel P 1, (q ^ (π j) - 1) := by
    rw [posetBlockWeightDistribution_def]
    let ι₁ := {j : ι // j ∈ posetLevel P 1}
    let ιr := {j : ι // j ∉ posetLevel P 1 ∧ j ≠ i}
    let T₁ := ∀ j : ι₁, {f : Fin (π j.1) → F // f ≠ 0}
    let T₂ := {f : Fin (π i) → F // f ⟨0, hπ i⟩ = 0}
    let T₃ := ∀ j : ιr, Fin (π j.1) → F
    let Su := {x : W // x ∈ (Submodule.euclideanDual C_u : Set W) ∧
      posetBlockWeight (PosetBlock.dualOrder P) π x = Fintype.card ι}
    have hmem_u : ∀ x : W,
        (x ∈ (Submodule.euclideanDual C_u : Set W) ∧
          posetBlockWeight (PosetBlock.dualOrder P) π x = Fintype.card ι) ↔
          (x p_i = 0 ∧ ∀ j ∈ posetLevel P 1, blockSlice π x j ≠ 0) := fun x ↦ by
      rw [posetBlockWeight_dual_eq_card_iff_forall]
      refine and_congr_left fun _ ↦ ?_
      rw [SetLike.mem_coe, show C_u = Submodule.span F {u} from rfl,
        Submodule.mem_euclideanDual_span]
      simp [u, p_i, single_dotProduct]
    let eSu : Su ≃ T₁ × T₂ × T₃ :=
      { toFun := fun ⟨x, hx⟩ ↦
          let h := (hmem_u x).mp hx
          (fun j ↦ ⟨blockSlice π x j.1, h.2 j.1 j.2⟩,
            ⟨blockSlice π x i, by rw [blockSlice_apply]; exact h.1⟩,
            fun j ↦ blockSlice π x j.1)
        invFun := fun ⟨f₁, f₂, f₃⟩ ↦
          ⟨fun ⟨j, r⟩ ↦
            if hj : j ∈ posetLevel P 1 then (f₁ ⟨j, hj⟩).1 r
            else if hji : j = i then f₂.1 (Fin.cast (congrArg π hji) r)
            else f₃ ⟨j, hj, hji⟩ r,
          (hmem_u _).mpr ⟨by dsimp only [p_i]; simpa [hi_not_l1] using f₂.2,
            fun j hj ↦ by
              have hslice : blockSlice π
                  (fun ⟨j', r⟩ ↦ if hj' : j' ∈ posetLevel P 1 then (f₁ ⟨j', hj'⟩).1 r
                    else if hji : j' = i then f₂.1 (Fin.cast (congrArg π hji) r)
                    else f₃ ⟨j', hj', hji⟩ r) j = (f₁ ⟨j, hj⟩).1 := by
                ext r; rw [blockSlice_apply]; simp [hj]
              rw [hslice]; exact (f₁ ⟨j, hj⟩).2⟩⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| funext fun ⟨j, r⟩ ↦ by
          by_cases hj : j ∈ posetLevel P 1
          · simp [hj, blockSlice_apply]
          · by_cases hji : j = i
            · subst hji; simp [hi_not_l1, blockSlice_apply]
            · simp [hj, hji, blockSlice_apply]
        right_inv := fun ⟨f₁, f₂, f₃⟩ ↦ by
          refine Prod.ext (funext fun ⟨j, hj⟩ ↦ Subtype.ext <| funext fun r ↦ ?_)
            (Prod.ext (Subtype.ext <| funext fun r ↦ ?_)
              (funext fun ⟨j, hj, hji⟩ ↦ funext fun r ↦ ?_))
          · dsimp only; rw [blockSlice_apply]; simp [hj]
          · dsimp only; rw [blockSlice_apply]; simp [hi_not_l1]
          · dsimp only; rw [blockSlice_apply]; simp [hj, hji] }
    have hT₁ : Nat.card T₁ = ∏ j ∈ posetLevel P 1, (q ^ (π j) - 1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      simp_rw [← Nat.card_eq_fintype_card, natCard_fin_fun_ne_zero]
      refine Finset.prod_bij (fun j _ ↦ j.1) (fun j _ ↦ j.2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hT₂ : Nat.card T₂ = q ^ (π i - 1) := natCard_fin_fun_apply_zero (hπ i)
    have hT₃ : Nat.card T₃ = q ^ (suffixLevelDim P π 1 - π i) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]; dsimp only [q]
      simp_rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
        Finset.prod_pow_eq_pow_sum]
      congr 1; rw [suffixLevelDim_one_eq_sum_sdiff]
      have herase := Finset.add_sum_erase (Finset.univ \ posetLevel P 1) π hi_mem
      have hsum_r : ∑ j : ιr, π j.1 = ∑ j ∈ (Finset.univ \ posetLevel P 1).erase i, π j := by
        refine Finset.sum_bij (fun j _ ↦ j.1)
          (fun j _ ↦ Finset.mem_erase.mpr
            ⟨j.2.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, j.2.1⟩⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hj)).2,
            (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      omega
    change Nat.card Su = _
    rw [Nat.card_congr eSu, Nat.card_prod, Nat.card_prod, hT₁, hT₂, hT₃]
    have hexp : (π i - 1) + (suffixLevelDim P π 1 - π i) = suffixLevelDim P π 1 - 1 := by
      have hpi_pos := hπ i; omega
    calc
      (∏ j ∈ posetLevel P 1, (q ^ (π j) - 1)) * (q ^ (π i - 1) * q ^ (suffixLevelDim P π 1 - π i))
        = (∏ j ∈ posetLevel P 1, (q ^ (π j) - 1)) * q ^ (suffixLevelDim P π 1 - 1) := by
            rw [← pow_add, hexp]
      _ = q ^ (suffixLevelDim P π 1 - 1) * ∏ j ∈ posetLevel P 1, (q ^ (π j) - 1) := mul_comm _ _
  rw [← hdist_eq, hcount_u] at hdvd_v
  have hsuf_eq : suffixLevelDim P π 1 = (suffixLevelDim P π 1 - 1) + 1 :=
    (Nat.sub_add_cancel hsuf_pos).symm
  rw [hsuf_eq, pow_succ] at hdvd_v
  have hdvd_prod : q ∣ ∏ j ∈ posetLevel P 1, (q ^ (π j) - 1) :=
    (Nat.mul_dvd_mul_iff_left (pow_pos (by omega : 0 < q) _)).mp hdvd_v
  have hcop : Nat.Coprime q (∏ j ∈ posetLevel P 1, (q ^ (π j) - 1)) :=
    Nat.Coprime.prod_right fun j _ ↦ coprime_pow_sub_one hq_gt (hπ j)
  have hq1 : q ∣ 1 := (Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd dvd_rfl hdvd_prod
  exact absurd (Nat.dvd_one.mp hq1) (by omega)

/-- The peeled subposet obtained by deleting the minimal level `posetLevel P 1`. -/
@[instance_reducible]
def peeledOrder {ι : Type*} [Fintype ι] (P : PartialOrder ι) :
    PartialOrder {x : ι // 1 < posetRank P x} :=
  @Subtype.partialOrder ι P (fun x ↦ 1 < posetRank P x)

theorem peeledOrder_def {ι : Type*} [Fintype ι] (P : PartialOrder ι) :
    peeledOrder P = @Subtype.partialOrder ι P (fun x ↦ 1 < posetRank P x) := by rfl

theorem peeledOrder_le_iff {ι : Type*} [Fintype ι] (P : PartialOrder ι)
    (x y : {x : ι // 1 < posetRank P x}) :
    (peeledOrder P).le x y ↔ P.le x.1 y.1 := by rfl

theorem peeledOrder_lt_iff {ι : Type*} [Fintype ι] (P : PartialOrder ι)
    (x y : {x : ι // 1 < posetRank P x}) :
    (peeledOrder P).lt x y ↔ P.lt x.1 y.1 := by rfl

/-- Restriction of the block-length labeling `π` to the peeled subposet. -/
def peeledPi {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    (x : {x : ι // 1 < posetRank P x}) : ℕ := π x.1

theorem peeledPi_def {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ) :
    peeledPi P π = fun x ↦ π x.1 := by rfl

@[simp, grind =]
theorem peeledPi_apply {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    (x : {x : ι // 1 < posetRank P x}) :
    peeledPi P π x = π x.1 := by rfl

private lemma le_of_mem_posetLevel_one_of_one_lt_rank {ι : Type*} [Fintype ι]
    {F : Type*} [Field F] [Finite F] {P : PartialOrder ι} {π : ι → ℕ}
    (hπ : ∀ j, 0 < π j) (hMW : AdmitsMacWilliamsIdentity F P π)
    {j y : ι} (hj : j ∈ posetLevel P 1) (hy : 1 < posetRank P y) :
    P.le j y := by
  by_cases hy2 : posetRank P y = 2
  · exact lema3i hπ hMW j hj y ((mem_posetLevel_iff P).mpr hy2)
  · have hge2 : 2 ≤ @Order.strictPointHeight ι P inferInstance y := by
      rw [posetRank_def] at hy hy2; omega
    obtain ⟨f, hlt, hf⟩ :=
      @Order.exists_strictMono_lt_strictPointHeight ι P inferInstance y
    let z := f ⟨1, by omega⟩
    have hz_ht : @Order.strictPointHeight ι P inferInstance z = 1 :=
      @Order.strictPointHeight_chain_apply ι P inferInstance _ y f rfl hlt hf ⟨1, by omega⟩
    have hz2 : z ∈ posetLevel P 2 := by rw [mem_posetLevel_iff, posetRank_def, hz_ht]
    exact P.le_trans _ _ _ (lema3i hπ hMW j hj z hz2) (hlt ⟨1, by omega⟩).le

/-- If `(ι, P, π)` admits a MacWilliams-type identity (with `0 < π j`), then the peeled
poset-block space `(peeledOrder P, peeledPi P π)` also admits a MacWilliams-type identity. -/
theorem lema4i {ι : Type*} [Fintype ι] {F : Type*} [Field F] [Finite F]
    {P : PartialOrder ι} {π : ι → ℕ} (hπ : ∀ j, 0 < π j)
    (hMW : AdmitsMacWilliamsIdentity F P π) :
    AdmitsMacWilliamsIdentity F (peeledOrder P) (peeledPi P π) := by
  classical
  have hF : Fintype F := Fintype.ofFinite F
  let ι₀ := {j : ι // posetRank P j = 1}
  let ι₁ := {j : ι // 1 < posetRank P j}
  let P₁ := peeledOrder P
  let π₁ := peeledPi P π
  let W := ((j : ι) × Fin (π j)) → F
  let W₀ := ((j : ι₀) × Fin (π j.1)) → F
  let W₁ := ((j : ι₁) × Fin (π₁ j)) → F
  let split : W ≃ₗ[F] (W₀ × W₁) :=
    { toFun := fun w ↦ (fun p ↦ w ⟨p.1.1, p.2⟩, fun p ↦ w ⟨p.1.1, p.2⟩)
      invFun := fun uv p ↦
        if h : posetRank P p.1 = 1 then uv.1 ⟨⟨p.1, h⟩, p.2⟩
        else uv.2 ⟨⟨p.1, by have := one_le_posetRank P p.1; omega⟩, p.2⟩
      left_inv := fun w ↦ funext fun ⟨j, r⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨u, v⟩ ↦ Prod.ext
        (funext fun ⟨⟨j, hj⟩, r⟩ ↦ by dsimp only; split_ifs; rfl)
        (funext fun ⟨⟨j, hj⟩, r⟩ ↦ by
          dsimp only [π₁, peeledPi]; split_ifs with h
          · exact absurd h (by omega)
          · rfl)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hslice_lo : ∀ (u : W₀) (v : W₁) {x : ι} (hx : posetRank P x = 1) (r : Fin (π x)),
      blockSlice π (split.symm (u, v)) x r = u ⟨⟨x, hx⟩, r⟩ := fun u v x hx r ↦ by
    rw [blockSlice_apply]; change (split.symm (u, v)) ⟨x, r⟩ = _; simp [split, hx]
  have hslice_hi : ∀ (u : W₀) (v : W₁) {x : ι} (hx : 1 < posetRank P x)
      (r : Fin (π₁ ⟨x, hx⟩)),
      blockSlice π (split.symm (u, v)) x r = blockSlice π₁ v ⟨x, hx⟩ r := fun u v x hx r ↦ by
    rw [blockSlice_apply π (split.symm (u, v)) x r, blockSlice_apply π₁ v ⟨x, hx⟩ r]
    change (split.symm (u, v)) ⟨x, r⟩ = _
    simp [split, show posetRank P x ≠ 1 by omega]
  have hsplit_dot : ∀ u₁ u₂ : W₀, ∀ v₁ v₂ : W₁,
      split.symm (u₁, v₁) ⬝ᵥ split.symm (u₂, v₂) = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
    intro u₁ u₂ v₁ v₂
    rw [dotProduct, Fintype.sum_sigma, dotProduct, Fintype.sum_sigma, dotProduct,
      Fintype.sum_sigma,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ posetRank P j = 1)]
    congr 1
    · refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
        (fun j hj ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
      have h1 : posetRank P j = 1 := (Finset.mem_filter.mp hj).2
      change split.symm (u₁, v₁) ⟨j, r⟩ * split.symm (u₂, v₂) ⟨j, r⟩ = _
      simp [split, h1]
    · refine Finset.sum_bij (fun j hj ↦ ⟨j, by
          have := one_le_posetRank P j; have hne := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
        (fun j hj ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
      have h1 : posetRank P j ≠ 1 := (Finset.mem_filter.mp hj).2
      change split.symm (u₁, v₁) ⟨j, r⟩ * split.symm (u₂, v₂) ⟨j, r⟩ = _
      simp [split, h1, π₁]
  have hwt_pos : ∀ (u : W₀) {v : W₁}, v ≠ 0 →
      posetBlockWeight P π (split.symm (u, v)) = levelCard P 1 + posetBlockWeight P₁ π₁ v := by
    intro u v hv
    obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr
      ((blockSupport_eq_empty_iff π₁ v).not.mpr hv)
    have hsupp : (posetBlockSupport P π (split.symm (u, v)) : Set ι) =
        (posetLevel P 1 : Set ι) ∪ Subtype.val '' (posetBlockSupport P₁ π₁ v : Set ι₁) := by
      ext j
      simp only [SetLike.mem_coe, mem_posetBlockSupport_iff, Set.mem_union,
        mem_posetLevel_iff, Set.mem_image, peeledOrder_le_iff]
      constructor
      · rintro ⟨x, hx, hjx⟩
        by_cases hj1 : posetRank P j = 1
        · exact Or.inl hj1
        · have hj_gt : 1 < posetRank P j := by have := one_le_posetRank P j; omega
          have hx_gt : 1 < posetRank P x := by
            have hm := @Order.strictPointHeight_monotone ι P inferInstance j x hjx
            rw [posetRank_def] at hj_gt ⊢; omega
          exact Or.inr ⟨⟨j, hj_gt⟩, ⟨⟨x, hx_gt⟩,
            fun h0 ↦ hx (funext fun r ↦ by rw [hslice_hi u v hx_gt r]; exact congrFun h0 r),
            hjx⟩, rfl⟩
      · rintro (hj1 | ⟨⟨x, hx_gt⟩, ⟨⟨z, hz_gt⟩, hz, hxz⟩, rfl⟩)
        · exact ⟨y₀.1, fun h0 ↦ (mem_blockSupport_iff π₁ v y₀).mp hy₀ (funext fun r ↦ by
              rw [← hslice_hi u v y₀.2 r]; exact congrFun h0 r),
            le_of_mem_posetLevel_one_of_one_lt_rank hπ hMW ((mem_posetLevel_iff P).mpr hj1) y₀.2⟩
        · exact ⟨z, fun h0 ↦ hz (funext fun r ↦ by
              rw [← hslice_hi u v hz_gt r]; exact congrFun h0 r), hxz⟩
    have hdisj : Disjoint (posetLevel P 1 : Set ι)
        (Subtype.val '' (posetBlockSupport P₁ π₁ v : Set ι₁)) := by
      rw [Set.disjoint_left]
      rintro j hj1 ⟨⟨x, hx_gt⟩, _, rfl⟩
      dsimp only at hj1
      rw [Finset.mem_coe, mem_posetLevel_iff] at hj1
      omega
    rw [posetBlockWeight_def, posetBlockWeight_def, levelCard_def]
    change Nat.card (posetBlockSupport P π (split.symm (u, v)) : Set ι) = _
    rw [hsupp, Nat.card_coe_set_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_coe_finset, Set.ncard_image_of_injective _ Subtype.val_injective,
      ← Nat.card_coe_set_eq]
    rfl
  have hwt_dual : ∀ v : W₁,
      posetBlockWeight (PosetBlock.dualOrder P) π (split.symm (0, v)) =
        posetBlockWeight (PosetBlock.dualOrder P₁) π₁ v := by
    intro v
    have hsupp : (posetBlockSupport (PosetBlock.dualOrder P) π (split.symm (0, v)) : Set ι) =
        Subtype.val '' (posetBlockSupport (PosetBlock.dualOrder P₁) π₁ v : Set ι₁) := by
      ext j
      simp only [SetLike.mem_coe, mem_posetBlockSupport_iff, PosetBlock.dualOrder_le_iff,
        Set.mem_image, peeledOrder_le_iff]
      constructor
      · rintro ⟨x, hx, hxj⟩
        have hx_gt : 1 < posetRank P x := by
          by_contra hle
          have hx1 : posetRank P x = 1 := by have := one_le_posetRank P x; omega
          exact hx (funext fun r ↦ by rw [hslice_lo 0 v hx1 r]; rfl)
        have hj_gt : 1 < posetRank P j := by
          have hm := @Order.strictPointHeight_monotone ι P inferInstance x j hxj
          rw [posetRank_def] at hx_gt ⊢; omega
        exact ⟨⟨j, hj_gt⟩, ⟨⟨x, hx_gt⟩,
          fun h0 ↦ hx (funext fun r ↦ by rw [hslice_hi 0 v hx_gt r]; exact congrFun h0 r),
          hxj⟩, rfl⟩
      · rintro ⟨⟨x, hx_gt⟩, ⟨⟨z, hz_gt⟩, hz, hzx⟩, rfl⟩
        exact ⟨z, fun h0 ↦ hz (funext fun r ↦ by
            rw [← hslice_hi 0 v hz_gt r]; exact congrFun h0 r), hzx⟩
    rw [posetBlockWeight_def, posetBlockWeight_def]
    change Nat.card (posetBlockSupport (PosetBlock.dualOrder P) π (split.symm (0, v)) : Set ι) = _
    rw [hsupp, Nat.card_coe_set_eq, Set.ncard_image_of_injective _ Subtype.val_injective,
      ← Nat.card_coe_set_eq]
    rfl
  rw [admitsMacWilliamsIdentity_def]
  intro C₁' C₂' hC'
  let lift (C' : TauCeti.LinearCode F ((j : ι₁) × Fin (π₁ j))) :
      TauCeti.LinearCode F ((j : ι) × Fin (π j)) :=
    (Submodule.prod (⊤ : Submodule F W₀) C').map split.symm.toLinearMap
  have hmem_lift (C' : TauCeti.LinearCode F ((j : ι₁) × Fin (π₁ j))) (w : W) :
      w ∈ lift C' ↔ (split w).2 ∈ C' := by
    simp only [lift, Submodule.mem_map_equiv, LinearEquiv.symm_symm]
    exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨trivial, h2⟩⟩
  have hmem_dual_lift (C' : TauCeti.LinearCode F ((j : ι₁) × Fin (π₁ j))) (w : W) :
      w ∈ Submodule.euclideanDual (lift C') ↔
        (split w).1 = 0 ∧ (split w).2 ∈ Submodule.euclideanDual C' := by
    rw [Submodule.mem_euclideanDual, Submodule.mem_euclideanDual]
    constructor
    · intro hw
      refine ⟨funext fun p ↦ ?_, fun v hv ↦ ?_⟩
      · have hzero := hw (split.symm (Pi.single p 1, 0))
          ((hmem_lift C' _).mpr (by simp [C'.zero_mem]))
        rw [← split.symm_apply_apply w, hsplit_dot, zero_dotProduct, add_zero, single_dotProduct,
          one_mul] at hzero
        exact hzero
      · have hzero := hw (split.symm (0, v)) ((hmem_lift C' _).mpr (by simpa using hv))
        rw [← split.symm_apply_apply w, hsplit_dot, zero_dotProduct, zero_add] at hzero
        exact hzero
    · rintro ⟨hu0, hv⟩ x hx
      rw [← split.symm_apply_apply x, ← split.symm_apply_apply w, hsplit_dot, hu0,
        dotProduct_zero, zero_add]
      exact hv _ ((hmem_lift C' x).mp hx)
  have hpoly_lift (C' : TauCeti.LinearCode F ((j : ι₁) × Fin (π₁ j))) :
      posetBlockWeightPolynomial P π (lift C' : Set W) =
        (∑ u : W₀, Polynomial.X ^ posetBlockWeight P π (split.symm (u, 0))) +
          (Nat.card W₀ : Polynomial ℤ) * Polynomial.X ^ levelCard P 1 *
            (posetBlockWeightPolynomial P₁ π₁ (C' : Set W₁) - 1) := by
    have hfin : (lift C' : Set W).Finite := Set.toFinite _
    have hfin' : (C' : Set W₁).Finite := Set.toFinite _
    have himg : hfin.toFinset = (Finset.univ ×ˢ hfin'.toFinset).image split.symm := by
      ext w
      rw [Set.Finite.mem_toFinset, SetLike.mem_coe, hmem_lift, Finset.mem_image]
      refine ⟨fun hw ↦ ⟨split w, Finset.mem_product.mpr
        ⟨Finset.mem_univ _, hfin'.mem_toFinset.mpr hw⟩, split.symm_apply_apply w⟩, ?_⟩
      rintro ⟨⟨u, v⟩, huv, rfl⟩
      rw [Finset.mem_product, Set.Finite.mem_toFinset] at huv
      simpa using huv.2
    rw [posetBlockWeightPolynomial_eq_sum P π hfin, himg,
      Finset.sum_image (fun x _ y _ h ↦ split.symm.injective h), Finset.sum_product]
    have h0' : (0 : W₁) ∈ hfin'.toFinset := hfin'.mem_toFinset.mpr C'.zero_mem
    have hsum_v : ∀ u : W₀,
        ∑ v ∈ hfin'.toFinset,
            (Polynomial.X : Polynomial ℤ) ^ posetBlockWeight P π (split.symm (u, v)) =
          (Polynomial.X : Polynomial ℤ) ^ posetBlockWeight P π (split.symm (u, 0)) +
            ∑ v ∈ hfin'.toFinset.erase 0,
              (Polynomial.X : Polynomial ℤ) ^ (levelCard P 1 + posetBlockWeight P₁ π₁ v) :=
        fun u ↦ by
      rw [← Finset.add_sum_erase _ _ h0']
      congr 1
      exact Finset.sum_congr rfl fun v hv ↦ by rw [hwt_pos u (Finset.mem_erase.mp hv).1]
    simp_rw [hsum_v, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, nsmul_eq_mul, pow_add, ← Finset.mul_sum]
    congr 1
    rw [posetBlockWeightPolynomial_eq_sum P₁ π₁ hfin', ← Finset.add_sum_erase _ _ h0',
      posetBlockWeight_zero, pow_zero, add_sub_cancel_left, mul_assoc]
  have hpoly_dual_lift (C' : TauCeti.LinearCode F ((j : ι₁) × Fin (π₁ j))) :
      posetBlockWeightPolynomial (PosetBlock.dualOrder P) π
          (Submodule.euclideanDual (lift C') : Set W) =
        posetBlockWeightPolynomial (PosetBlock.dualOrder P₁) π₁
          (Submodule.euclideanDual C' : Set W₁) := by
    have hfin : (Submodule.euclideanDual (lift C') : Set W).Finite := Set.toFinite _
    have hfin' : (Submodule.euclideanDual C' : Set W₁).Finite := Set.toFinite _
    have himg : hfin.toFinset = hfin'.toFinset.image (fun v ↦ split.symm (0, v)) := by
      ext w
      rw [Set.Finite.mem_toFinset, SetLike.mem_coe, hmem_dual_lift, Finset.mem_image]
      refine ⟨fun ⟨hu0, hv⟩ ↦ ⟨(split w).2, hfin'.mem_toFinset.mpr hv, ?_⟩, ?_⟩
      · rw [← hu0]; exact split.symm_apply_apply w
      · rintro ⟨v, hv, rfl⟩
        rw [Set.Finite.mem_toFinset, SetLike.mem_coe] at hv
        rw [split.apply_symm_apply]
        exact ⟨rfl, hv⟩
    rw [posetBlockWeightPolynomial_eq_sum _ _ hfin, himg,
      Finset.sum_image (fun x _ y _ h ↦ Prod.ext_iff.mp (split.symm.injective h) |>.2),
      posetBlockWeightPolynomial_eq_sum _ _ hfin']
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hwt_dual v]
  have hC :
      posetBlockWeightPolynomial P π (lift C₁' : Set W) =
        posetBlockWeightPolynomial P π (lift C₂' : Set W) := by
    rw [hpoly_lift, hpoly_lift, hC']
  have hdual := (admitsMacWilliamsIdentity_def _ _ _).mp hMW (lift C₁') (lift C₂') hC
  rwa [hpoly_dual_lift, hpoly_dual_lift] at hdual

end Lema3AndLema4

/-! ### 4. Necessity of Hierarchy (Prop. 1, `teorema2i`) and Equal Level Dims (Prop. 2) -/

section NecessaryTheorems

private lemma heq_fin_fun_subtype {α : Type*} {π' : α → ℕ} {F : Type*}
    {P : ∀ a, (Fin (π' a) → F) → Prop} {a₁ a₂ : α} (ha : a₁ = a₂)
    {x₁ : Fin (π' a₁) → F} {x₂ : Fin (π' a₂) → F}
    (hx : ∀ r, x₁ (Fin.cast (congrArg π' ha.symm) r) = x₂ r)
    {h₁ : P a₁ x₁} {h₂ : P a₂ x₂} :
    HEq (⟨x₁, h₁⟩ : {x : Fin (π' a₁) → F // P a₁ x})
      (⟨x₂, h₂⟩ : {x : Fin (π' a₂) → F // P a₂ x}) := by
  subst ha
  have hfun : x₁ = x₂ := funext fun r ↦ by simpa using hx r
  cases hfun; rfl

private lemma teorema2i_aux (F : Type*) [Field F] [Finite F] :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ),
      Fintype.card ι = n → (∀ j, 0 < π j) → AdmitsMacWilliamsIdentity F P π →
        IsHierarchical P := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ P π hcard hπ hMW
    by_cases hemp : IsEmpty ι
    · rw [isHierarchical_iff]; intro _ x _ _ _; exact (hemp.false x).elim
    · rw [not_isEmpty_iff] at hemp
      let ι₁ := {x : ι // 1 < posetRank P x}
      let ι₁' := {x : ι // 0 < @Order.strictPointHeight ι P inferInstance x}
      have hpos_ht : 0 < posetHeight P := posetHeight_pos_of_nonempty P
      obtain ⟨x₀, hx₀⟩ := posetLevel_nonempty P le_rfl hpos_ht
      have hx₀_rank : ¬ (1 < posetRank P x₀) := by rw [(mem_posetLevel_iff P).mp hx₀]; omega
      have hcard_lt : Fintype.card ι₁ < n := by
        rw [← hcard]; exact Fintype.card_subtype_lt hx₀_rank
      have hsub_hier : IsHierarchical (peeledOrder P) :=
        ih (Fintype.card ι₁) hcard_lt (peeledOrder P) (peeledPi P π) rfl
          (fun x ↦ hπ x.1) (lema4i hπ hMW)
      let e : @OrderIso ι₁ ι₁' (peeledOrder P).toLE (@Subtype.partialOrder ι P
          (fun x ↦ 0 < @Order.strictPointHeight ι P inferInstance x)).toLE :=
        { toFun := fun x ↦ ⟨x.1, by have := x.2; rw [posetRank_def] at this; omega⟩
          invFun := fun x ↦ ⟨x.1, by have := x.2; rw [posetRank_def]; omega⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have hsub_pos :
          @Order.IsHierarchicalPoset ι₁'
            (@Subtype.partialOrder ι P
              (fun x ↦ 0 < @Order.strictPointHeight ι P inferInstance x))
            inferInstance :=
        (@OrderIso.isHierarchicalPoset_iff ι₁ ι₁' (peeledOrder P)
          inferInstance _ inferInstance e).mp ((isHierarchical_def _).mp hsub_hier)
      have h01 : ∀ x ∈ @Order.heightLayer ι P inferInstance 0,
          ∀ y ∈ @Order.heightLayer ι P inferInstance 1, P.le x y := by
        intro x hx y hy
        rw [heightLayer_eq_posetLevel P 0] at hx; rw [heightLayer_eq_posetLevel P 1] at hy
        exact lema3i hπ hMW x hx y hy
      exact (isHierarchical_def P).mpr
        (@Order.isHierarchicalPoset_of_layerZero_of_subtype_pos ι P inferInstance _ h01 hsub_pos)

/-- If `(ι, P, π)` over a finite field `F` (with `0 < π j` for all `j`) admits a MacWilliams-type
identity, then `P` is a hierarchical poset. -/
theorem teorema2i (F : Type*) [Field F] [Finite F] {ι : Type*} [Fintype ι]
    (P : PartialOrder ι) (π : ι → ℕ) (hπ : ∀ j, 0 < π j)
    (hMW : AdmitsMacWilliamsIdentity F P π) : IsHierarchical P :=
  teorema2i_aux F (Fintype.card ι) P π rfl hπ hMW

/-- If `(ι, P, π)` over a finite field `F` (with `0 < π j` for all `j`) admits a MacWilliams-type
identity, then blocks at the same level of `P` have equal dimensions. -/
theorem teorema22i (F : Type*) [Field F] [Finite F] {ι : Type*} [Fintype ι]
    {P : PartialOrder ι} {π : ι → ℕ} (hπ : ∀ j, 0 < π j)
    (hMW : AdmitsMacWilliamsIdentity F P π) : EqualLevelDims P π := by
  classical
  have hP : IsHierarchical P := teorema2i F P π hπ hMW
  rw [equalLevelDims_def]
  intro i j₁ hj₁ j₂ hj₂
  by_cases heq : j₁ = j₂
  · subst heq; rfl
  have hi1 : 1 ≤ i := by
    have := one_le_posetRank P j₁; rw [(mem_posetLevel_iff P).mp hj₁] at this; exact this
  have hit : i ≤ posetHeight P := by
    have := posetRank_le_posetHeight P j₁; rw [(mem_posetLevel_iff P).mp hj₁] at this; exact this
  let q := Nat.card F
  have hF : Fintype F := Fintype.ofFinite F
  have hq_gt : 1 < q := Finite.one_lt_card
  let W := ((j : ι) × Fin (π j)) → F
  let basisVec (j₀ : ι) : W := Pi.single (⟨j₀, ⟨0, hπ j₀⟩⟩ : (j : ι) × Fin (π j)) 1
  have hbasis_ne (j₀ : ι) : basisVec j₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨j₀, ⟨0, hπ j₀⟩⟩
    rw [Pi.zero_apply] at h0; simp only [basisVec, Pi.single_eq_same] at h0
    exact one_ne_zero h0
  have hbasis_top {j₀ : ι} (hj₀ : j₀ ∈ posetLevel P i) :
      topSupportLevel P π (basisVec j₀) = i := by
    refine (topSupportLevel_eq_iff P π (basisVec j₀) hi1).mpr ⟨fun j hj ↦ ?_, ⟨j₀, hj₀, ?_⟩⟩
    · ext r; rw [blockSlice_apply, Pi.zero_apply]
      have hne : j ≠ j₀ := fun h ↦ by rw [h, (mem_posetLevel_iff P).mp hj₀] at hj; omega
      exact Pi.single_eq_of_ne (fun h ↦ hne (congrArg Sigma.fst h)) _
    · intro h0; have h1 := congrFun h0 ⟨0, hπ j₀⟩
      rw [blockSlice_apply, Pi.zero_apply] at h1
      simp only [basisVec, Pi.single_eq_same] at h1; exact one_ne_zero h1
  have hbasis_lbw {j₀ : ι} (hj₀ : j₀ ∈ posetLevel P i) :
      levelBlockWeight P π i (basisVec j₀) = 1 := by
    rw [levelBlockWeight_def]
    have hf : Finset.univ.filter (fun j ↦ j ∈ posetLevel P i ∧ blockSlice π (basisVec j₀) j ≠ 0) =
        {j₀} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨_, hne⟩ ↦ by_contra fun hne' ↦ hne (funext fun r ↦ ?_), ?_⟩
      · rw [blockSlice_apply, Pi.zero_apply]
        exact Pi.single_eq_of_ne (fun h ↦ hne' (congrArg Sigma.fst h)) _
      · rintro rfl; refine ⟨hj₀, fun h0 ↦ ?_⟩
        have h1 := congrFun h0 ⟨0, hπ j⟩
        simp only [blockSlice_apply, basisVec, Pi.single_eq_same, Pi.zero_apply] at h1
        exact one_ne_zero h1
    rw [hf, Finset.card_singleton]
  have hbasis_wt {j₀ : ι} (hj₀ : j₀ ∈ posetLevel P i) :
      posetBlockWeight P π (basisVec j₀) = prefixLevelCard P (i - 1) + 1 := by
    rw [posetBlockWeight_eq_of_topSupportLevel hP π hi1 (hbasis_top hj₀), hbasis_lbw hj₀]
  let u := basisVec j₁
  let v := basisVec j₂
  let C_u : TauCeti.LinearCode F ((j : ι) × Fin (π j)) := Submodule.span F {u}
  let C_v : TauCeti.LinearCode F ((j : ι) × Fin (π j)) := Submodule.span F {v}
  have hpoly_eq :
      posetBlockWeightPolynomial P π (C_u : Set W) =
        posetBlockWeightPolynomial P π (C_v : Set W) := by
    rw [posetBlockWeightPolynomial_span_singleton_field P π (hbasis_ne j₁),
      posetBlockWeightPolynomial_span_singleton_field P π (hbasis_ne j₂),
      hbasis_wt hj₁, hbasis_wt hj₂]
  have hdual_eq := congrArg (fun p : Polynomial ℤ ↦ p.coeff (suffixLevelCard P i + 1))
    ((admitsMacWilliamsIdentity_def _ _ _).mp hMW C_u C_v hpoly_eq)
  simp only [coeff_posetBlockWeightPolynomial] at hdual_eq
  have hdist_eq :
      posetBlockWeightDistribution (PosetBlock.dualOrder P) π
          (Submodule.euclideanDual C_u : Set W) (suffixLevelCard P i + 1) =
        posetBlockWeightDistribution (PosetBlock.dualOrder P) π
          (Submodule.euclideanDual C_v : Set W) (suffixLevelCard P i + 1) :=
    Int.ofNat.inj hdual_eq
  have hwt_iff (x : W) :
      posetBlockWeight (PosetBlock.dualOrder P) π x = suffixLevelCard P i + 1 ↔
        bottomSupportLevel P π x = i ∧ levelBlockWeight P π i x = 1 := by
    constructor
    · intro hx
      have hx0 : x ≠ 0 := fun hz ↦ by rw [hz, posetBlockWeight_zero] at hx; omega
      let s := bottomSupportLevel P π x
      have hs_pos : 1 ≤ s := by
        by_contra! hs0
        have hs0' : s = 0 := by omega
        obtain ⟨y, hy, _⟩ := ((bottomSupportLevel_eq_iff P π x (Nat.zero_le _)).mp hs0').2
        have h1 := one_le_posetRank P y; rw [(mem_posetLevel_iff P).mp hy] at h1; omega
      have hs_le : s ≤ posetHeight P := by
        by_contra! hgt
        obtain ⟨j, hj⟩ := Set.nonempty_iff_ne_empty.mpr
          ((blockSupport_eq_empty_iff π x).not.mpr hx0)
        let sf := Finset.univ.filter (fun z ↦ z ∈ blockSupport π x)
        have hsf : sf.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        have hmin_le : s ≤ posetRank P j := by
          dsimp only [s]; rw [bottomSupportLevel_def]
          change (if h : sf.Nonempty then (sf.image (posetRank P)).min' (h.image _) else
            posetHeight P + 1) ≤ posetRank P j
          split_ifs
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
        have hjk := posetRank_le_posetHeight P j; omega
      have hbw := posetBlockWeight_dual_eq_of_bottomSupportLevel hP π hs_pos hs_le rfl
      have hlbw_pos := levelBlockWeight_pos_of_bottomSupportLevel π hs_le rfl
      have hlbw_le := levelBlockWeight_le_levelCard P π s x
      have hsi : s = i := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsuf_mono : suffixLevelCard P (i - 1) ≤ suffixLevelCard P s := by
            rw [suffixLevelCard_def, suffixLevelCard_def]
            have hpm := prefixLevelCard_mono P (show s ≤ i - 1 by omega); omega
          have hsub_succ := suffixLevelCard_sub_succ P (i - 1)
          rw [Nat.sub_add_cancel hi1] at hsub_succ
          have hlci : 1 ≤ levelCard P i := levelCard_pos P hi1 hit; omega
        · have hsub_succ := suffixLevelCard_sub_succ P (s - 1)
          rw [Nat.sub_add_cancel hs_pos] at hsub_succ
          have hsuf_mono : suffixLevelCard P (s - 1) ≤ suffixLevelCard P i := by
            rw [suffixLevelCard_def, suffixLevelCard_def]
            have hpm := prefixLevelCard_mono P (show i ≤ s - 1 by omega); omega
          omega
      subst hsi; rw [hx] at hbw; exact ⟨rfl, by omega⟩
    · rintro ⟨hb, hlbw⟩
      rw [posetBlockWeight_dual_eq_of_bottomSupportLevel hP π hi1 hit hb, hlbw]
  let Q_high : ℕ := ∏ j ∈ Finset.univ.filter (fun j ↦ i < posetRank P j), q ^ (π j)
  have hQ_pos : 0 < Q_high := Finset.prod_pos fun _ _ ↦ pow_pos (by omega : 0 < q) _
  have hcount (j₀ : ι) (hj₀ : j₀ ∈ posetLevel P i) :
      posetBlockWeightDistribution (PosetBlock.dualOrder P) π
          (Submodule.euclideanDual (Submodule.span F {basisVec j₀}) : Set W)
          (suffixLevelCard P i + 1) =
        Q_high * ((q ^ (π j₀ - 1) - 1) +
          ∑ j ∈ (posetLevel P i).erase j₀, (q ^ (π j) - 1)) := by
    rw [posetBlockWeightDistribution_def]
    let ι_mid := {j : ι // j ∈ posetLevel P i}
    let ι_high := {j : ι // i < posetRank P j}
    let M := Σ j : ι_mid, {f : Fin (π j.1) → F // f ≠ 0 ∧ (j.1 = j₀ → f ⟨0, hπ j.1⟩ = 0)}
    let Wh := ∀ j : ι_high, Fin (π j.1) → F
    let S := {x : W // x ∈ Submodule.euclideanDual (Submodule.span F {basisVec j₀}) ∧
      posetBlockWeight (PosetBlock.dualOrder P) π x = suffixLevelCard P i + 1}
    have hS_iff (x : W) :
        (x ∈ Submodule.euclideanDual (Submodule.span F {basisVec j₀}) ∧
          posetBlockWeight (PosetBlock.dualOrder P) π x = suffixLevelCard P i + 1) ↔
          (x ⟨j₀, ⟨0, hπ j₀⟩⟩ = 0 ∧ (∀ j, posetRank P j < i → blockSlice π x j = 0) ∧
            (Finset.univ.filter
              (fun j ↦ j ∈ posetLevel P i ∧ blockSlice π x j ≠ 0)).card = 1) := by
      rw [hwt_iff, bottomSupportLevel_eq_iff P π x hit, levelBlockWeight_def,
        Submodule.mem_euclideanDual_span]
      simp only [Set.mem_singleton_iff, forall_eq, basisVec, single_dotProduct, one_mul]
      refine and_congr_right fun _ ↦ ⟨fun ⟨⟨hz, _, _⟩, hc⟩ ↦ ⟨hz, hc⟩, fun ⟨hz, hc⟩ ↦ ?_⟩
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (hc ▸ Nat.one_pos)
      exact ⟨⟨hz, j, (Finset.mem_filter.mp hj).2⟩, hc⟩
    let pick (x : W) (h : (Finset.univ.filter
        (fun j ↦ j ∈ posetLevel P i ∧ blockSlice π x j ≠ 0)).card = 1) : ι_mid :=
      let s := (Finset.card_eq_one.mp h).choose
      have hmem : s ∈ Finset.univ.filter (fun j ↦ j ∈ posetLevel P i ∧ blockSlice π x j ≠ 0) :=
        (Finset.card_eq_one.mp h).choose_spec ▸ Finset.mem_singleton_self s
      ⟨s, (Finset.mem_filter.mp hmem).2.1⟩
    have hpick_ne (x : W) (h : (Finset.univ.filter
        (fun j ↦ j ∈ posetLevel P i ∧ blockSlice π x j ≠ 0)).card = 1) :
        blockSlice π x (pick x h).1 ≠ 0 := by
      have hmem : (pick x h).1 ∈
          Finset.univ.filter (fun j ↦ j ∈ posetLevel P i ∧ blockSlice π x j ≠ 0) :=
        (Finset.card_eq_one.mp h).choose_spec ▸ Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp hmem).2.2
    have hpick_unique (x : W) (h : (Finset.univ.filter
        (fun j ↦ j ∈ posetLevel P i ∧ blockSlice π x j ≠ 0)).card = 1)
        {j : ι} (hj : j ∈ posetLevel P i) (hjn : blockSlice π x j ≠ 0) :
        j = (pick x h).1 := by
      have hmem : j ∈ Finset.univ.filter (fun j ↦ j ∈ posetLevel P i ∧ blockSlice π x j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hjn⟩
      rwa [(Finset.card_eq_one.mp h).choose_spec, Finset.mem_singleton] at hmem
    let mkW (g_hi : Wh) (j : ι) (hj : j ∈ posetLevel P i) (f : Fin (π j) → F) : W :=
      fun ⟨y, r⟩ ↦ if hy : y = j then f (Fin.cast (congrArg π hy) r)
        else if hyi : i < posetRank P y then g_hi ⟨y, hyi⟩ r else 0
    have hfilt_mkW (g_hi : Wh) (j : ι) (hj : j ∈ posetLevel P i) (f : Fin (π j) → F)
        (hfne : f ≠ 0) :
        Finset.univ.filter (fun y ↦ y ∈ posetLevel P i ∧
          blockSlice π (mkW g_hi j hj f) y ≠ 0) = {j} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hyi, hne⟩ ↦ by_contra fun hyj ↦ hne (funext fun r ↦ ?_), ?_⟩
      · have hni : ¬ (i < posetRank P y) := by rw [(mem_posetLevel_iff P).mp hyi]; omega
        rw [blockSlice_apply, Pi.zero_apply]; dsimp only [mkW]; simp [hyj, hni]
      · rintro rfl; refine ⟨hj, fun h0 ↦ hfne (funext fun r ↦ ?_)⟩
        have h1 := congrFun h0 r; rw [blockSlice_apply, Pi.zero_apply] at h1
        simpa [mkW] using h1
    let eS : S ≃ Wh × M :=
      { toFun := fun ⟨x, hx⟩ ↦
          let h := (hS_iff x).mp hx
          (fun j ↦ blockSlice π x j.1,
            ⟨pick x h.2.2, ⟨blockSlice π x (pick x h.2.2).1, hpick_ne x h.2.2,
              fun heq ↦ by rw [blockSlice_apply, heq]; exact h.1⟩⟩)
        invFun := fun ⟨g_hi, ⟨⟨j, hj⟩, ⟨f, hfne, hf0⟩⟩⟩ ↦
          ⟨mkW g_hi j hj f, (hS_iff _).mpr ⟨by
              dsimp only [mkW]
              by_cases hj0 : j₀ = j
              · subst hj0; simpa using hf0 rfl
              · have hrank : ¬ (i < posetRank P j₀) := by
                  rw [(mem_posetLevel_iff P).mp hj₀]; omega
                simp [hj0, hrank],
            fun y hy ↦ funext fun r ↦ by
              rw [blockSlice_apply, Pi.zero_apply]
              have hyj : y ≠ j := fun heq ↦ by
                rw [heq, (mem_posetLevel_iff P).mp hj] at hy; omega
              dsimp only [mkW]; simp [hyj, show ¬ (i < posetRank P y) by omega],
            by rw [hfilt_mkW g_hi j hj f hfne, Finset.card_singleton]⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun ⟨y, r⟩ ↦ by
          have h := (hS_iff x).mp hx
          change (if hy : y = (pick x h.2.2).1 then
              blockSlice π x (pick x h.2.2).1 (Fin.cast (congrArg π hy) r)
            else if hyi : i < posetRank P y then blockSlice π x y r else 0) = x ⟨y, r⟩
          split_ifs with hy hyi
          · subst hy; rw [blockSlice_apply]; rfl
          · rw [blockSlice_apply]
          · rcases lt_or_eq_of_le (show posetRank P y ≤ i by omega) with hlt | heq
            · have hb := congrFun (h.2.1 y hlt) r
              rw [blockSlice_apply, Pi.zero_apply] at hb; exact hb.symm
            · by_contra! hne
              refine hy (hpick_unique x h.2.2 ((mem_posetLevel_iff P).mpr heq) fun h0 ↦ ?_)
              have h1 := congrFun h0 r; rw [blockSlice_apply, Pi.zero_apply] at h1
              exact hne h1.symm
        right_inv := fun ⟨g_hi, ⟨⟨j, hj⟩, ⟨f, hfne, hf0⟩⟩⟩ ↦ by
          dsimp only
          have hcard1 : (Finset.univ.filter (fun y ↦ y ∈ posetLevel P i ∧
              blockSlice π (mkW g_hi j hj f) y ≠ 0)).card = 1 := by
            rw [hfilt_mkW g_hi j hj f hfne, Finset.card_singleton]
          have hpick_eq : (pick (mkW g_hi j hj f) hcard1).1 = j := by
            symm; refine hpick_unique _ hcard1 hj fun h0 ↦ hfne (funext fun r ↦ ?_)
            have h1 := congrFun h0 r; rw [blockSlice_apply, Pi.zero_apply] at h1
            simpa [mkW] using h1
          refine Prod.ext (funext fun ⟨y, hy⟩ ↦ funext fun r ↦ ?_) ?_
          · have hyj : y ≠ j := fun h ↦ by rw [h, (mem_posetLevel_iff P).mp hj] at hy; omega
            dsimp only; rw [blockSlice_apply]; dsimp only [mkW]; simp [hyj, hy]
          · have hj_sub : pick (mkW g_hi j hj f) hcard1 = (⟨j, hj⟩ : ι_mid) :=
              Subtype.ext hpick_eq
            refine Sigma.ext hj_sub ?_
            dsimp only
            refine heq_fin_fun_subtype (π' := fun a : ι_mid ↦ π a.1)
              (P := fun a g ↦ g ≠ 0 ∧ (a.1 = j₀ → g ⟨0, hπ a.1⟩ = 0))
              hj_sub fun r ↦ ?_
            rw [blockSlice_apply]; simp [mkW, hpick_eq] }
    have hWh : Nat.card Wh = Q_high := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      simp_rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card]
      refine Finset.prod_bij (fun j _ ↦ j.1)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hM : Nat.card M =
        (q ^ (π j₀ - 1) - 1) + ∑ j ∈ (posetLevel P i).erase j₀, (q ^ (π j) - 1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [← Nat.card_eq_fintype_card]
      have hterm (j : ι_mid) :
          Nat.card {f : Fin (π j.1) → F // f ≠ 0 ∧ (j.1 = j₀ → f ⟨0, hπ j.1⟩ = 0)} =
            if j.1 = j₀ then q ^ (π j₀ - 1) - 1 else q ^ (π j.1) - 1 := by
        split_ifs with h
        · subst h
          have heq : {f : Fin (π j.1) → F // f ≠ 0 ∧ (j.1 = j.1 → f ⟨0, hπ j.1⟩ = 0)} =
              {f : Fin (π j.1) → F // f ≠ 0 ∧ f ⟨0, hπ j.1⟩ = 0} := by
            congr 1; ext f; simp
          rw [heq]; exact natCard_fin_fun_ne_zero_and_apply_zero (hπ j.1)
        · have heq : {f : Fin (π j.1) → F // f ≠ 0 ∧ (j.1 = j₀ → f ⟨0, hπ j.1⟩ = 0)} =
              {f : Fin (π j.1) → F // f ≠ 0} := by
            congr 1; ext f; simp [h]
          rw [heq]; exact natCard_fin_fun_ne_zero (π j.1)
      simp_rw [hterm]
      have hbij :
          ∑ j : ι_mid, (if j.1 = j₀ then q ^ (π j₀ - 1) - 1 else q ^ (π j.1) - 1) =
            ∑ j ∈ posetLevel P i,
              (if j = j₀ then q ^ (π j₀ - 1) - 1 else q ^ (π j) - 1) :=
        Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      rw [hbij, ← Finset.add_sum_erase _ _ hj₀, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp hj).1)
    change Nat.card S = _; rw [Nat.card_congr eS, Nat.card_prod, hWh, hM]
  rw [hcount j₁ hj₁, hcount j₂ hj₂] at hdist_eq
  have hsum_eq := Nat.mul_left_cancel hQ_pos hdist_eq
  have hS_split (j₀ : ι) (hj₀ : j₀ ∈ posetLevel P i) :
      ((q ^ (π j₀ - 1) - 1 : ℕ) : ℤ) +
          ∑ j ∈ (posetLevel P i).erase j₀, ((q ^ (π j) - 1 : ℕ) : ℤ) =
        (∑ j ∈ posetLevel P i, ((q ^ (π j) - 1 : ℕ) : ℤ)) -
          (q : ℤ) ^ (π j₀ - 1) * ((q : ℤ) - 1) := by
    have hsplit := Finset.add_sum_erase (posetLevel P i)
      (fun j ↦ ((q ^ (π j) - 1 : ℕ) : ℤ)) hj₀
    have h1 : 1 ≤ q ^ (π j₀ - 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ q ^ (π j₀) := Nat.one_le_pow _ _ (by omega)
    have hpow : q ^ (π j₀) = q ^ (π j₀ - 1) * q := by
      conv_lhs => rw [show π j₀ = (π j₀ - 1) + 1 from (Nat.sub_add_cancel (hπ j₀)).symm]
      rw [pow_succ]
    have h1' : 1 ≤ q ^ (π j₀ - 1) * q := hpow ▸ h2
    rw [← hsplit, hpow]; zify [h1, h1']; ring
  have hsum_z :
      (((q ^ (π j₁ - 1) - 1 : ℕ) : ℤ) +
          ∑ j ∈ (posetLevel P i).erase j₁, ((q ^ (π j) - 1 : ℕ) : ℤ)) =
        ((q ^ (π j₂ - 1) - 1 : ℕ) : ℤ) +
          ∑ j ∈ (posetLevel P i).erase j₂, ((q ^ (π j) - 1 : ℕ) : ℤ) := by
    exact_mod_cast hsum_eq
  rw [hS_split j₁ hj₁, hS_split j₂ hj₂] at hsum_z
  have hpow_mul : (q : ℤ) ^ (π j₁ - 1) * ((q : ℤ) - 1) =
      (q : ℤ) ^ (π j₂ - 1) * ((q : ℤ) - 1) := by omega
  have hq_sub_ne : ((q : ℤ) - 1) ≠ 0 := by omega
  have hpow_nat : q ^ (π j₁ - 1) = q ^ (π j₂ - 1) := by
    exact_mod_cast mul_right_cancel₀ hq_sub_ne hpow_mul
  have hsub_eq : π j₁ - 1 = π j₂ - 1 := Nat.pow_right_injective hq_gt hpow_nat
  have hp₁ := hπ j₁; have hp₂ := hπ j₂; omega

/-- Combined necessary condition for a poset-block space `(ι, P, π)` over a finite field `F`
(with `0 < π j` for all `j`) to admit a MacWilliams-type identity: `P` must be hierarchical and
blocks at the same level must have equal dimensions. -/
theorem necessary_cond (F : Type*) [Field F] [Finite F] {ι : Type*} [Fintype ι]
    {P : PartialOrder ι} {π : ι → ℕ} (hπ : ∀ j, 0 < π j)
    (hMW : AdmitsMacWilliamsIdentity F P π) :
    IsHierarchical P ∧ EqualLevelDims P π :=
  ⟨teorema2i F P π hπ hMW, teorema22i F hπ hMW⟩

end NecessaryTheorems

end Papers.arxiv_1202_6409
