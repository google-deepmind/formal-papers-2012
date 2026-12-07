module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangming Lang, Qingguo Li, Lankun Guo,
   "Generalized fuzzy rough sets based on fuzzy coverings", arXiv:1204.0072 (v2),
   https://arxiv.org/abs/1204.0072. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.FuzzyCovering
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_1204_0072.Approximations
public import Papers.arxiv_1204_0072.Basic
public import Papers.arxiv_1204_0072.CoveringAlgebra
public import Papers.arxiv_1204_0072.CoveringOperations

import Mathlib.Tactic.FinCases

/-!
# Consistent Functions and Fuzzy Covering Mappings

This module formalizes Section 4 of `arXiv:1204.0072v2` (*Generalized fuzzy rough sets based on
fuzzy coverings*, by Guangming Lang, Qingguo Li, and Lankun Guo;
`main.tex`, lines 1754–2171), covering consistent functions,
fuzzy relation–covering correspondences, Zadeh extension mappings, and two section discrepancies:

1. **Consistent functions and relation bridges (`main.tex:1770–1867`)**:
   - Equivalence of fuzzy consistency `IsConsistent` with classical consistency on embedded
     classical coverings (`isConsistent_toFuzzyCovering_iff`), Example 4.2 (`ex4_2_f`,
     `ex4_2_isConsistent`), and the bridge with `IsFuzzyRelConsistent` (Definition 2.7 vs.
     Definition 4.1: unconditional forward direction `isConsistent_of_isFuzzyRelConsistent`, full
     equivalence under symmetry `isFuzzyRelConsistent_iff_isConsistent_of_isFuzzySymmetric`, and
     a `Fin 3` asymmetric counterexample `exists_isConsistent_not_isFuzzyRelConsistent` to the
     unqualified prose claim in `main.tex:1810–1816`).
   - Corollary 4.3 (`fuzzyCovering_of_isAlphaReflexive`, `fuzzyCovering_of_isFuzzyReflexive`,
     `fuzzyCovering_of_isFuzzySimilarity`, `fuzzyCovering_of_isFuzzyEquivalence`).
   - Corollary 4.4(1),(3) (`isAlphaReflexive_neighborhood`, `pos_sInf_neighborhood_self`,
     `isFuzzyTransitive_neighborhood`), formalization note 5 (`cor4_4_counterexample` refuting
     parts `(2)` and `(4)` on `Fin 2`), and sharp repairs under neighborhood support symmetry
     (`cor4_4_2_repaired`, `cor4_4_4_repaired_iff`).
2. **Zadeh pushforward and pullback (`main.tex:1877–2028`)**:
   - Crisp specializations (`fuzzyPushforward_crispFuzzySet`, `fuzzyPullback_crispFuzzySet`,
     `coveringPushforward_isCrisp`, `coveringPullback_isCrisp`).
   - Theorem 4.6 (`fuzzyPushforward_inf_le`, `fuzzyPushforward_sup`,
     `fuzzyPushforward_inf_eq_of_isConsistent`), Example 4.7 (`ex4_7_inf_eq`), and Corollary 4.8
     (`fuzzyPushforward_sInf_of_isConsistent`, `fuzzyPushforward_finsetInf'_of_isConsistent`).
   - Theorem 4.9 (`le_fuzzyPullback_fuzzyPushforward`,
     `fuzzyPullback_fuzzyPushforward_of_isConsistent`), Example 4.10
     (`ex4_10_pullback_pushforward`), and Corollary 4.11
     (`fuzzyPullback_fuzzyPushforward_sInf_of_isConsistent`).
3. **Intersections and pushforward/pullback of coverings (`main.tex:2033–2171`)**:
   - Theorem 4.12 (`IsConsistent.neighborhood`, `IsConsistent.coveringInter`), Example 4.13
     (`ex4_13_f`, `ex4_13_consistent`), and Corollary 4.14 (`IsConsistent.familyInducedCovering`).
   - Theorem 4.16 (`coveringPullbackSet_coveringPushforwardSet_of_isConsistent`,
     `coveringPullback_coveringPushforward_of_isConsistent`) and Corollary 4.17
     (`coveringPullback_coveringPushforward_familyInducedCovering`).
   - Neighborhood pushforward (`coveringPushforward_neighborhood`), Theorem 4.18(1) formalization
     note 6 (`thm4_18_1_counterexample` on `Fin 2 → Fin 1`), Theorem 4.18(2)
     (`coveringPushforward_coveringInter_of_isConsistent`), and Corollary 4.19
     (`coveringPushforward_familyInducedCovering_of_isConsistent`).

## Formalization notes

- **Prose mismatch in Definition 2.7 vs. Definition 4.1 (`main.tex:1810–1816`)**: `main.tex:1811`
  checks constancy only in the second argument of `R`; without symmetry, `IsConsistent` wrt
  `{R x | x ∈ U₁}` does not imply `IsFuzzyRelConsistent`
  (`exists_isConsistent_not_isFuzzyRelConsistent`).
- **Corollary 4.4(2),(4) (`main.tex:1850–1864`)**: constancy of `C_x(x)` (even `α = 1`) does not
  force `R x y := C_x(y)` to be symmetric (`cor4_4_counterexample`); symmetry holds under
  neighborhood support symmetry (`cor4_4_2_repaired`, `cor4_4_4_repaired_iff`).
- **Theorem 4.18(1) (`main.tex:2112–2118`)**: `f(𝒞₁ ∩ 𝒞₂) ⊆ f(𝒞₁) ∩ f(𝒞₂)` fails for general
  mappings without consistency (`thm4_18_1_counterexample`), even when `f` is surjective.
-/

public section

namespace Papers.arxiv_1204_0072

open FuzzySet

section LocalHelpers

private def fn2 {α : Type*} (a0 a1 : α) : Fin 2 → α
  | 0 => a0
  | 1 => a1

@[simp] private lemma fn2_0 {α : Type*} (a0 a1 : α) : fn2 a0 a1 0 = a0 := rfl
@[simp] private lemma fn2_1 {α : Type*} (a0 a1 : α) : fn2 a0 a1 1 = a1 := rfl

private def fn3 {α : Type*} (a0 a1 a2 : α) : Fin 3 → α
  | 0 => a0
  | 1 => a1
  | 2 => a2

@[simp] private lemma fn3_0 {α : Type*} (a0 a1 a2 : α) : fn3 a0 a1 a2 0 = a0 := rfl
@[simp] private lemma fn3_1 {α : Type*} (a0 a1 a2 : α) : fn3 a0 a1 a2 1 = a1 := rfl
@[simp] private lemma fn3_2 {α : Type*} (a0 a1 a2 : α) : fn3 a0 a1 a2 2 = a2 := rfl

private lemma fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma fin3_eq (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma fin4_eq (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

end LocalHelpers

section ConsistentAndRelations

variable {U₁ U₂ : Type*}

/-- A mapping is fuzzy-consistent with respect to the crisp embedding `𝒞.toFuzzyCovering` if and
only if it is classically consistent with respect to `𝒞`. -/
theorem isConsistent_toFuzzyCovering_iff {𝒞 : ClassicalCovering U₁} {f : U₁ → U₂} :
    IsConsistent f 𝒞.toFuzzyCovering ↔ 𝒞.IsConsistent f := by
  constructor
  · intro hf x y hxy
    rw [ClassicalCovering.mem_neighborhood_iff]
    intro C hC hxC
    have hmem : crispFuzzySet C ∈ 𝒞.toFuzzyCovering :=
      ClassicalCovering.mem_toFuzzyCovering_iff.mpr ⟨C, hC, rfl⟩
    have heq := hf x y hxy _ hmem
    by_contra hyC
    rw [crispFuzzySet_of_mem hxC, crispFuzzySet_of_notMem hyC] at heq
    exact one_ne_zero heq
  · intro hf x y hxy A hA
    obtain ⟨C, hC, rfl⟩ := ClassicalCovering.mem_toFuzzyCovering_iff.mp hA
    have hyx : y ∈ 𝒞.neighborhood x := hf x y hxy
    have hxy' : x ∈ 𝒞.neighborhood y := hf y x hxy.symm
    rw [ClassicalCovering.mem_neighborhood_iff] at hyx hxy'
    by_cases hxC : x ∈ C
    · rw [crispFuzzySet_of_mem hxC, crispFuzzySet_of_mem (hyx C hC hxC)]
    · rw [crispFuzzySet_of_notMem hxC, crispFuzzySet_of_notMem fun hyC ↦ hxC (hxy' C hC hyC)]

/-- Illustrative mapping `Fin 4 → Fin 2` collapsing `{0, 2}` and `{1, 3}`. -/
@[expose] def ex4_2_f : Fin 4 → Fin 2
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1

/-- Surjectivity of `ex4_2_f`. -/
theorem ex4_2_f_surjective : Function.Surjective ex4_2_f := by
  intro y
  fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- `ex4_2_f` is consistent with respect to `ex3_5_covering`. -/
theorem ex4_2_isConsistent : IsConsistent ex4_2_f ex3_5_covering := by
  intro x y hxy C hC
  rcases hC with rfl | rfl | rfl <;>
    rcases fin4_eq x with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq y with rfl | rfl | rfl | rfl <;>
    first | rfl | exact False.elim (by contradiction)

/-- Relational consistency with respect to `R` implies fuzzy-covering consistency with respect to
any fuzzy covering with carrier `{R x | x ∈ U₁}`. -/
theorem isConsistent_of_isFuzzyRelConsistent {f : U₁ → U₂} {R : U₁ → U₁ → unitInterval}
    {𝒞 : FuzzyCovering U₁} (h𝒞 : 𝒞.carrier = Set.range R) (hR : IsFuzzyRelConsistent f R) :
    IsConsistent f 𝒞 := by
  intro x y hxy C hC
  rw [← FuzzyCovering.mem_carrier_iff, h𝒞] at hC
  obtain ⟨u, rfl⟩ := hC
  exact isFuzzyRelConsistent_iff.mp hR u x u y rfl hxy

/-- When `R` is symmetric and `𝒞.carrier = Set.range R`, relational consistency and fuzzy-covering
consistency coincide. -/
theorem isFuzzyRelConsistent_iff_isConsistent_of_isFuzzySymmetric {f : U₁ → U₂}
    {R : U₁ → U₁ → unitInterval} {𝒞 : FuzzyCovering U₁}
    (h𝒞 : 𝒞.carrier = Set.range R) (hSym : IsFuzzySymmetric R) :
    IsFuzzyRelConsistent f R ↔ IsConsistent f 𝒞 := by
  refine ⟨isConsistent_of_isFuzzyRelConsistent h𝒞, fun hCon ↦ ?_⟩
  rw [isFuzzyRelConsistent_iff]
  intro u v s t hus hvt
  have hRu : R u ∈ 𝒞 := by rw [← FuzzyCovering.mem_carrier_iff, h𝒞]; exact ⟨u, rfl⟩
  have hRt : R t ∈ 𝒞 := by rw [← FuzzyCovering.mem_carrier_iff, h𝒞]; exact ⟨t, rfl⟩
  calc
    R u v = R u t := hCon v t hvt (R u) hRu
    _ = R t u := hSym u t
    _ = R t s := hCon u s hus (R t) hRt
    _ = R s t := hSym t s

/-- Without symmetry of `R`, a surjective map `f : Fin 3 → Fin 2` can be consistent with respect
to `FuzzyCovering.ofReflexive hR` without being relation-consistent with respect to `R`. -/
theorem exists_isConsistent_not_isFuzzyRelConsistent :
    ∃ (f : Fin 3 → Fin 2) (R : Fin 3 → Fin 3 → unitInterval) (hR : IsFuzzyReflexive R),
      Function.Surjective f ∧ IsConsistent f (FuzzyCovering.ofReflexive hR) ∧
        ¬ IsFuzzyRelConsistent f R := by
  let f : Fin 3 → Fin 2 := fn3 0 0 1
  let R : Fin 3 → Fin 3 → unitInterval := fn3 (fn3 1 1 0) (fn3 1 1 1) (fn3 0 0 1)
  have hR : IsFuzzyReflexive R := fun i ↦ by rcases fin3_eq i with rfl | rfl | rfl <;> rfl
  refine ⟨f, R, hR, fun y ↦ by fin_cases y; exacts [⟨0, rfl⟩, ⟨2, rfl⟩], ?_, ?_⟩
  · intro x y hxy C hC
    obtain ⟨u, rfl⟩ := (FuzzyCovering.mem_ofReflexive_iff hR).mp hC
    rcases fin3_eq u with rfl | rfl | rfl <;>
      rcases fin3_eq x with rfl | rfl | rfl <;>
      rcases fin3_eq y with rfl | rfl | rfl <;>
      first | rfl | exact False.elim (by simp [f] at hxy)
  · intro hRel
    have h01 := isFuzzyRelConsistent_iff.mp hRel 0 2 1 2 rfl rfl
    exact zero_ne_one h01

/-- Every `α`-reflexive fuzzy relation with `0 < α` induces a fuzzy covering `{R x | x ∈ U₁}`. -/
theorem fuzzyCovering_of_isAlphaReflexive {R : U₁ → U₁ → unitInterval} {α : unitInterval}
    (hα : 0 < α) (hR : IsAlphaReflexive R α) :
    ∃ 𝒞 : FuzzyCovering U₁, 𝒞.carrier = Set.range R :=
  ⟨FuzzyCovering.ofAlphaReflexive hα hR, rfl⟩

/-- Every reflexive fuzzy relation induces a fuzzy covering `{R x | x ∈ U₁}`. -/
theorem fuzzyCovering_of_isFuzzyReflexive {R : U₁ → U₁ → unitInterval}
    (hR : IsFuzzyReflexive R) :
    ∃ 𝒞 : FuzzyCovering U₁, 𝒞.carrier = Set.range R :=
  ⟨FuzzyCovering.ofReflexive hR, rfl⟩

/-- Every fuzzy similarity relation induces a fuzzy covering `{R x | x ∈ U₁}`. -/
theorem fuzzyCovering_of_isFuzzySimilarity {R : U₁ → U₁ → unitInterval}
    (hR : IsFuzzySimilarity R) :
    ∃ 𝒞 : FuzzyCovering U₁, 𝒞.carrier = Set.range R :=
  ⟨FuzzyCovering.ofReflexive hR.1, rfl⟩

/-- Every fuzzy equivalence relation induces a fuzzy covering `{R x | x ∈ U₁}`. -/
theorem fuzzyCovering_of_isFuzzyEquivalence {R : U₁ → U₁ → unitInterval}
    (hR : IsFuzzyEquivalence R) :
    ∃ 𝒞 : FuzzyCovering U₁, 𝒞.carrier = Set.range R :=
  ⟨FuzzyCovering.ofReflexive hR.1, rfl⟩

/-- The neighborhood relation `R x y := 𝒞.neighborhood x y` is `α`-reflexive for
`α = sInf (Set.range fun x ↦ 𝒞.neighborhood x x)`. -/
theorem isAlphaReflexive_neighborhood (𝒞 : FuzzyCovering U₁) :
    IsAlphaReflexive (fun x y ↦ 𝒞.neighborhood x y)
      (sInf (Set.range fun x : U₁ ↦ 𝒞.neighborhood x x)) :=
  fun x ↦ sInf_le ⟨x, rfl⟩

/-- On a finite nonempty universe, a finite fuzzy covering has strictly positive diagonal infimum
`sInf (Set.range fun x ↦ 𝒞.neighborhood x x)`. -/
theorem pos_sInf_neighborhood_self [Finite U₁] [Nonempty U₁]
    (𝒞 : FuzzyCovering U₁) (hfin : 𝒞.carrier.Finite) :
    0 < sInf (Set.range fun x : U₁ ↦ 𝒞.neighborhood x x) := by
  classical
  let V : Finset unitInterval :=
    (Set.finite_range fun x : U₁ ↦ 𝒞.neighborhood x x).toFinset
  obtain ⟨x₀⟩ := ‹Nonempty U₁›
  have hVne : V.Nonempty := ⟨𝒞.neighborhood x₀ x₀, (Set.Finite.mem_toFinset _).mpr ⟨x₀, rfl⟩⟩
  have hmem : V.min' hVne ∈ Set.range fun x : U₁ ↦ 𝒞.neighborhood x x :=
    (Set.Finite.mem_toFinset _).mp (V.min'_mem hVne)
  obtain ⟨x, hx⟩ := hmem
  have hpos : 0 < V.min' hVne := hx ▸ 𝒞.pos_neighborhood_self hfin x
  refine hpos.trans_le (le_sInf ?_)
  rintro _ ⟨y, rfl⟩
  exact V.min'_le _ ((Set.Finite.mem_toFinset _).mpr ⟨y, rfl⟩)

/-- The neighborhood relation `R x y := 𝒞.neighborhood x y` is always `min`-transitive. -/
theorem isFuzzyTransitive_neighborhood (𝒞 : FuzzyCovering U₁) :
    IsFuzzyTransitive (fun x y ↦ 𝒞.neighborhood x y) := by
  intro x y z
  change min (𝒞.neighborhood x y) (𝒞.neighborhood y z) ≤ 𝒞.neighborhood x z
  rcases eq_or_lt_of_le (bot_le : (0 : unitInterval) ≤ 𝒞.neighborhood x y) with h0 | hpos
  · rw [← h0, min_eq_left bot_le]
    exact bot_le
  · exact min_le_of_right_le (neighborhood_le_of_pos 𝒞 hpos z)

/-- Finite counterexample on `Fin 2` showing that constant diagonal `𝒞.neighborhood x x = 1`
(hence `α = 1`) does not force `fun x y ↦ 𝒞.neighborhood x y` to be symmetric or an equivalence. -/
theorem cor4_4_counterexample :
    ∃ 𝒞 : FuzzyCovering (Fin 2),
      𝒞.carrier.Finite ∧
      (∀ x : Fin 2, 𝒞.neighborhood x x = 1) ∧
      sInf (Set.range fun x : Fin 2 ↦ 𝒞.neighborhood x x) = 1 ∧
      (∀ x y : Fin 2, 𝒞.neighborhood x x = 𝒞.neighborhood y y) ∧
      ¬ IsFuzzySymmetric (fun x y ↦ 𝒞.neighborhood x y) ∧
      ¬ IsFuzzyEquivalence (fun x y ↦ 𝒞.neighborhood x y) := by
  let b1 : Fin 2 → unitInterval := fn2 0 1
  let 𝒞 : FuzzyCovering (Fin 2) := {
    carrier := {(⊤ : Fin 2 → unitInterval), b1}
    nonNull_mem := by
      rintro C (rfl | rfl)
      · exact ⟨0, zero_lt_one⟩
      · exact ⟨1, zero_lt_one⟩
    cover_pos := fun _ ↦ lt_sSup_iff.mpr ⟨(1 : unitInterval), ⟨⊤, Or.inl rfl, rfl⟩, zero_lt_one⟩
  }
  have hnb0 : 𝒞.neighborhood 0 = ⊤ := by
    refine le_antisymm le_top (FuzzyCovering.le_neighborhood_iff.mpr fun C hC hC0 ↦ ?_)
    rcases hC with rfl | rfl
    · exact le_rfl
    · exact False.elim (lt_irrefl (0 : unitInterval) hC0)
  have hnb1 : 𝒞.neighborhood 1 = b1 := by
    refine le_antisymm (𝒞.neighborhood_le_of_mem_of_pos (Or.inr rfl) zero_lt_one)
      (FuzzyCovering.le_neighborhood_iff.mpr fun C hC _ ↦ ?_)
    rcases hC with rfl | rfl
    · exact le_top
    · exact le_rfl
  have hdiag1 : ∀ x : Fin 2, 𝒞.neighborhood x x = 1 := fun x ↦ by
    rcases fin2_eq x with rfl | rfl
    · rw [hnb0]; rfl
    · rw [hnb1]; rfl
  have hα : sInf (Set.range fun x : Fin 2 ↦ 𝒞.neighborhood x x) = 1 := by
    refine le_antisymm (unitInterval.le_one _) (le_sInf ?_)
    rintro _ ⟨x, rfl⟩
    exact (hdiag1 x).ge
  have hnsym : ¬ IsFuzzySymmetric (fun x y ↦ 𝒞.neighborhood x y) := by
    intro hsym
    have h01 : 𝒞.neighborhood 0 1 = 𝒞.neighborhood 1 0 := hsym 0 1
    rw [hnb0, hnb1] at h01
    exact one_ne_zero h01
  exact ⟨𝒞, Set.Finite.insert _ (Set.finite_singleton _), hdiag1, hα,
    fun x y ↦ (hdiag1 x).trans (hdiag1 y).symm, hnsym, fun h ↦ hnsym h.2.1⟩

/-- Under neighborhood support symmetry, constant diagonal values make the neighborhood relation
symmetric. -/
theorem cor4_4_2_repaired (𝒞 : FuzzyCovering U₁)
    (hdiag : ∀ x y : U₁, 𝒞.neighborhood x x = 𝒞.neighborhood y y)
    (hsym : ∀ x y : U₁, 0 < 𝒞.neighborhood x y → 0 < 𝒞.neighborhood y x) :
    IsFuzzySymmetric (fun x y ↦ 𝒞.neighborhood x y) := by
  intro x y
  change 𝒞.neighborhood x y = 𝒞.neighborhood y x
  rcases eq_or_lt_of_le (bot_le : (0 : unitInterval) ≤ 𝒞.neighborhood x y) with hxy0 | hxypos
  · rcases eq_or_lt_of_le (bot_le : (0 : unitInterval) ≤ 𝒞.neighborhood y x) with hyx0 | hyxpos
    · exact hxy0.symm.trans hyx0
    · have h0 := hsym y x hyxpos
      rw [← hxy0] at h0
      exact False.elim (lt_irrefl (0 : unitInterval) h0)
  · have hyxpos := hsym x y hxypos
    have hEq := neighborhood_eq_of_pos 𝒞 hxypos hyxpos
    calc
      𝒞.neighborhood x y = 𝒞.neighborhood y y := congrFun hEq.symm y
      _ = 𝒞.neighborhood x x := hdiag y x
      _ = 𝒞.neighborhood y x := (congrFun hEq x).symm

/-- Sharp characterization of when the neighborhood relation is a fuzzy equivalence relation:
diagonal infimum `1` together with neighborhood support symmetry. -/
theorem cor4_4_4_repaired_iff (𝒞 : FuzzyCovering U₁) :
    IsFuzzyEquivalence (fun x y ↦ 𝒞.neighborhood x y) ↔
      sInf (Set.range fun x : U₁ ↦ 𝒞.neighborhood x x) = 1 ∧
        ∀ x y : U₁, 0 < 𝒞.neighborhood x y → 0 < 𝒞.neighborhood y x := by
  refine ⟨fun h ↦ ⟨?_, fun x y hxy ↦ ?_⟩, fun ⟨hα, hsym⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · refine le_antisymm (unitInterval.le_one _) (le_sInf ?_)
    rintro _ ⟨x, rfl⟩
    exact (h.1 x).ge
  · change 0 < (fun a b ↦ 𝒞.neighborhood a b) y x
    rw [h.2.1 y x]
    exact hxy
  · intro x
    exact le_antisymm (unitInterval.le_one _) (hα ▸ isAlphaReflexive_neighborhood 𝒞 x)
  · refine cor4_4_2_repaired 𝒞 (fun x y ↦ ?_) hsym
    have hx : 𝒞.neighborhood x x = 1 :=
      le_antisymm (unitInterval.le_one _) (hα ▸ isAlphaReflexive_neighborhood 𝒞 x)
    have hy : 𝒞.neighborhood y y = 1 :=
      le_antisymm (unitInterval.le_one _) (hα ▸ isAlphaReflexive_neighborhood 𝒞 y)
    exact hx.trans hy.symm
  · exact isFuzzyTransitive_neighborhood 𝒞

end ConsistentAndRelations

section ZadehPushforwardPullback

variable {U₁ U₂ : Type*}

/-- Monotonicity of Zadeh's pushforward. -/
theorem fuzzyPushforward_mono {f : U₁ → U₂} {C₁ C₂ : U₁ → unitInterval} (h : C₁ ≤ C₂) :
    fuzzyPushforward f C₁ ≤ fuzzyPushforward f C₂ := by
  intro y
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (h x).trans (le_sSup ⟨x, hx, rfl⟩)

/-- Monotonicity of fuzzy pullback. -/
theorem fuzzyPullback_mono {f : U₁ → U₂} {T₁ T₂ : U₂ → unitInterval} (h : T₁ ≤ T₂) :
    fuzzyPullback f T₁ ≤ fuzzyPullback f T₂ :=
  fun x ↦ h (f x)

/-- Crisp specialization of Zadeh's pushforward: the pushforward of a crisp indicator equals the
crisp indicator of the direct image. -/
theorem fuzzyPushforward_crispFuzzySet (f : U₁ → U₂) (s : Set U₁) :
    fuzzyPushforward f (crispFuzzySet s) = crispFuzzySet (f '' s) := by
  funext y
  rw [fuzzyPushforward_apply]
  by_cases hy : y ∈ f '' s
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [crispFuzzySet_of_mem (s := f '' s) ⟨x, hx, rfl⟩]
    exact le_antisymm unitInterval.le_one' (le_sSup ⟨x, rfl, crispFuzzySet_of_mem hx⟩)
  · rw [crispFuzzySet_of_notMem hy]
    refine le_antisymm (sSup_le ?_) bot_le
    rintro _ ⟨x, hfx, rfl⟩
    have hx : x ∉ s := fun hxs ↦ hy ⟨x, hxs, hfx⟩
    rw [crispFuzzySet_of_notMem hx]

/-- Crisp specialization of fuzzy pullback: the pullback of a crisp indicator equals the crisp
indicator of the preimage. -/
theorem fuzzyPullback_crispFuzzySet (f : U₁ → U₂) (t : Set U₂) :
    fuzzyPullback f (crispFuzzySet t) = crispFuzzySet (f ⁻¹' t) := by
  classical
  ext x
  simp only [fuzzyPullback_apply, crispFuzzySet_apply, Set.mem_preimage]

/-- Zadeh's pushforward preserves crispness of fuzzy sets. -/
theorem isCrispFuzzySet_fuzzyPushforward {f : U₁ → U₂} {C : U₁ → unitInterval}
    (hC : IsCrispFuzzySet C) : IsCrispFuzzySet (fuzzyPushforward f C) := by
  intro y
  by_cases hy : ∃ x : U₁, f x = y ∧ C x = 1
  · obtain ⟨x, hfx, hx1⟩ := hy
    refine Or.inr (le_antisymm (unitInterval.le_one _) ?_)
    rw [← hx1]
    exact le_sSup ⟨x, hfx, rfl⟩
  · refine Or.inl (le_antisymm (sSup_le ?_) (unitInterval.nonneg _))
    rintro _ ⟨x, hfx, rfl⟩
    rcases hC x with hx0 | hx1
    · exact hx0.le
    · exact False.elim (hy ⟨x, hfx, hx1⟩)

/-- Fuzzy pullback preserves crispness of fuzzy sets. -/
theorem isCrispFuzzySet_fuzzyPullback {f : U₁ → U₂} {T : U₂ → unitInterval}
    (hT : IsCrispFuzzySet T) : IsCrispFuzzySet (fuzzyPullback f T) :=
  fun x ↦ hT (f x)

/-- Pushforward of a crisp fuzzy covering remains crisp. -/
theorem coveringPushforward_isCrisp {f : U₁ → U₂} (hf : Function.Surjective f)
    {𝒞 : FuzzyCovering U₁} (h𝒞 : ∀ C ∈ 𝒞, IsCrispFuzzySet C) :
    ∀ T ∈ coveringPushforward f hf 𝒞, IsCrispFuzzySet T := by
  rintro _ ⟨C, hC, rfl⟩
  exact isCrispFuzzySet_fuzzyPushforward (h𝒞 C hC)

/-- Pullback of a crisp fuzzy covering remains crisp. -/
theorem coveringPullback_isCrisp {f : U₁ → U₂} (hf : Function.Surjective f)
    {𝒞 : FuzzyCovering U₂} (h𝒞 : ∀ T ∈ 𝒞, IsCrispFuzzySet T) :
    ∀ C ∈ coveringPullback f hf 𝒞, IsCrispFuzzySet C := by
  rintro _ ⟨T, hT, rfl⟩
  exact isCrispFuzzySet_fuzzyPullback (h𝒞 T hT)

/-- When `f` is consistent with respect to `𝒞` and `C ∈ 𝒞`, evaluating `fuzzyPushforward f C` at
`f x` recovers `C x`. -/
theorem IsConsistent.fuzzyPushforward_apply {f : U₁ → U₂} {𝒞 : FuzzyCovering U₁}
    (hf : IsConsistent f 𝒞) {C : U₁ → unitInterval} (hC : C ∈ 𝒞) (x : U₁) :
    fuzzyPushforward f C (f x) = C x := by
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨x, rfl, rfl⟩)
  rintro _ ⟨x', hx', rfl⟩
  exact (hf x' x hx' C hC).le

/-- Sub-preservation of binary meets under Zadeh's pushforward. -/
theorem fuzzyPushforward_inf_le (f : U₁ → U₂) (C₁ C₂ : U₁ → unitInterval) :
    fuzzyPushforward f (C₁ ⊓ C₂) ≤ fuzzyPushforward f C₁ ⊓ fuzzyPushforward f C₂ :=
  le_inf (fuzzyPushforward_mono inf_le_left) (fuzzyPushforward_mono inf_le_right)

/-- Exact preservation of binary joins under Zadeh's pushforward. -/
theorem fuzzyPushforward_sup (f : U₁ → U₂) (C₁ C₂ : U₁ → unitInterval) :
    fuzzyPushforward f (C₁ ⊔ C₂) = fuzzyPushforward f C₁ ⊔ fuzzyPushforward f C₂ := by
  refine le_antisymm ?_ (sup_le (fuzzyPushforward_mono le_sup_left)
    (fuzzyPushforward_mono le_sup_right))
  intro y
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  exact max_le_max (le_sSup ⟨x, hx, rfl⟩) (le_sSup ⟨x, hx, rfl⟩)

/-- Under consistency of `f` with respect to `𝒞`, Zadeh's pushforward preserves binary meets of
members `C₁, C₂ ∈ 𝒞`. -/
theorem fuzzyPushforward_inf_eq_of_isConsistent {f : U₁ → U₂} {𝒞 : FuzzyCovering U₁}
    (hf : IsConsistent f 𝒞) {C₁ C₂ : U₁ → unitInterval} (hC₁ : C₁ ∈ 𝒞) (hC₂ : C₂ ∈ 𝒞) :
    fuzzyPushforward f (C₁ ⊓ C₂) = fuzzyPushforward f C₁ ⊓ fuzzyPushforward f C₂ := by
  refine le_antisymm (fuzzyPushforward_inf_le f C₁ C₂) ?_
  intro y
  by_cases hy : ∃ x : U₁, f x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [Pi.inf_apply, hf.fuzzyPushforward_apply hC₁ x, hf.fuzzyPushforward_apply hC₂ x]
    exact le_sSup ⟨x, rfl, rfl⟩
  · have hemp : f ⁻¹' {y} = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ hy ⟨x, hx⟩
    simp only [Pi.inf_apply, fuzzyPushforward_apply, hemp, Set.image_empty, min_self, le_rfl]

/-- Illustrative verification of binary meet preservation under `ex4_2_f` on `ex3_5_covering`. -/
theorem ex4_7_inf_eq :
    fuzzyPushforward ex4_2_f (ex3_5_C1' ⊓ ex3_5_C2') =
      fuzzyPushforward ex4_2_f ex3_5_C1' ⊓ fuzzyPushforward ex4_2_f ex3_5_C2' ∧
    fuzzyPushforward ex4_2_f (ex3_5_C1' ⊓ ex3_5_C3') =
      fuzzyPushforward ex4_2_f ex3_5_C1' ⊓ fuzzyPushforward ex4_2_f ex3_5_C3' ∧
    fuzzyPushforward ex4_2_f (ex3_5_C2' ⊓ ex3_5_C3') =
      fuzzyPushforward ex4_2_f ex3_5_C2' ⊓ fuzzyPushforward ex4_2_f ex3_5_C3' :=
  ⟨fuzzyPushforward_inf_eq_of_isConsistent ex4_2_isConsistent (Or.inl rfl) (Or.inr (Or.inl rfl)),
    fuzzyPushforward_inf_eq_of_isConsistent ex4_2_isConsistent (Or.inl rfl)
      (Or.inr (Or.inr rfl)),
    fuzzyPushforward_inf_eq_of_isConsistent ex4_2_isConsistent (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr rfl))⟩

/-- Under consistency of `f` with respect to `𝒞`, Zadeh's pushforward preserves `sInf` of any
nonempty subcollection `S ⊆ 𝒞.carrier`. -/
theorem fuzzyPushforward_sInf_of_isConsistent {f : U₁ → U₂} {𝒞 : FuzzyCovering U₁}
    (hf : IsConsistent f 𝒞) {S : Set (U₁ → unitInterval)} (hS : S ⊆ 𝒞.carrier)
    (hne : S.Nonempty) :
    fuzzyPushforward f (sInf S) = sInf (fuzzyPushforward f '' S) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨C, hCS, rfl⟩
    exact fuzzyPushforward_mono (sInf_le hCS)
  · intro y
    by_cases hy : ∃ x : U₁, f x = y
    · obtain ⟨x, rfl⟩ := hy
      have hle : sInf (fuzzyPushforward f '' S) (f x) ≤ sInf S x := by
        rw [sInf_apply]
        refine le_iInf fun C ↦ ?_
        have hCmem : C.1 ∈ 𝒞 := hS C.2
        have hleC : sInf (fuzzyPushforward f '' S) ≤ fuzzyPushforward f C.1 :=
          sInf_le ⟨C.1, C.2, rfl⟩
        exact (hleC (f x)).trans (hf.fuzzyPushforward_apply hCmem x).le
      exact hle.trans (le_sSup ⟨x, rfl, rfl⟩)
    · obtain ⟨C₀, hC₀⟩ := hne
      have hemp : f ⁻¹' {y} = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ hy ⟨x, hx⟩
      have hC₀y : fuzzyPushforward f C₀ y = 0 := by
        simp only [fuzzyPushforward_apply, hemp, Set.image_empty, sSup_empty]
        rfl
      have hle : sInf (fuzzyPushforward f '' S) y ≤ 0 := by
        rw [← hC₀y]
        exact (sInf_le (s := fuzzyPushforward f '' S) ⟨C₀, hC₀, rfl⟩) y
      exact hle.trans (unitInterval.nonneg _)

/-- Under consistency of `f` with respect to `𝒞`, Zadeh's pushforward preserves nonempty finite
indexed intersections `s.inf' hs g` of members of `𝒞`. -/
theorem fuzzyPushforward_finsetInf'_of_isConsistent {ι : Type*} {f : U₁ → U₂}
    {𝒞 : FuzzyCovering U₁} (hf : IsConsistent f 𝒞) {s : Finset ι} (hs : s.Nonempty)
    (g : ι → U₁ → unitInterval) (hg : ∀ i ∈ s, g i ∈ 𝒞) :
    fuzzyPushforward f (s.inf' hs g) = s.inf' hs (fun i ↦ fuzzyPushforward f (g i)) := by
  refine le_antisymm (Finset.le_inf' hs _ fun i hi ↦ fuzzyPushforward_mono (Finset.inf'_le g hi)) ?_
  intro y
  by_cases hy : ∃ x : U₁, f x = y
  · obtain ⟨x, rfl⟩ := hy
    have hle : s.inf' hs (fun i ↦ fuzzyPushforward f (g i)) (f x) ≤ s.inf' hs g x := by
      rw [Finset.inf'_apply, Finset.inf'_apply]
      refine Finset.le_inf' hs _ fun i hi ↦ ?_
      exact (Finset.inf'_le (fun j ↦ fuzzyPushforward f (g j) (f x)) hi).trans
        (hf.fuzzyPushforward_apply (hg i hi) x).le
    exact hle.trans (le_sSup ⟨x, rfl, rfl⟩)
  · have ⟨i₀, hi₀⟩ := hs
    have hemp : f ⁻¹' {y} = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ hy ⟨x, hx⟩
    have hi₀y : fuzzyPushforward f (g i₀) y = 0 := by
      simp only [fuzzyPushforward_apply, hemp, Set.image_empty, sSup_empty]
      rfl
    have hle : s.inf' hs (fun i ↦ fuzzyPushforward f (g i)) y ≤ 0 := by
      rw [← hi₀y]
      exact (Finset.inf'_le (fun i ↦ fuzzyPushforward f (g i)) hi₀) y
    exact hle.trans (unitInterval.nonneg _)

/-- Every fuzzy set is bounded above by the pullback of its pushforward. -/
theorem le_fuzzyPullback_fuzzyPushforward (f : U₁ → U₂) (C : U₁ → unitInterval) :
    C ≤ fuzzyPullback f (fuzzyPushforward f C) :=
  fun x ↦ le_sSup ⟨x, rfl, rfl⟩

/-- Under consistency of `f` with respect to `𝒞`, every `C ∈ 𝒞` is fixed by pullback after
pushforward. -/
theorem fuzzyPullback_fuzzyPushforward_of_isConsistent {f : U₁ → U₂}
    {𝒞 : FuzzyCovering U₁} (hf : IsConsistent f 𝒞) {C : U₁ → unitInterval} (hC : C ∈ 𝒞) :
    fuzzyPullback f (fuzzyPushforward f C) = C :=
  funext fun x ↦ hf.fuzzyPushforward_apply hC x

/-- Illustrative pullback-of-pushforward equalities on `ex3_5_covering` under `ex4_2_f`. -/
theorem ex4_10_pullback_pushforward :
    fuzzyPullback ex4_2_f (fuzzyPushforward ex4_2_f ex3_5_C1') = ex3_5_C1' ∧
      fuzzyPullback ex4_2_f (fuzzyPushforward ex4_2_f ex3_5_C2') = ex3_5_C2' ∧
      fuzzyPullback ex4_2_f (fuzzyPushforward ex4_2_f ex3_5_C3') = ex3_5_C3' :=
  ⟨fuzzyPullback_fuzzyPushforward_of_isConsistent ex4_2_isConsistent (Or.inl rfl),
    fuzzyPullback_fuzzyPushforward_of_isConsistent ex4_2_isConsistent (Or.inr (Or.inl rfl)),
    fuzzyPullback_fuzzyPushforward_of_isConsistent ex4_2_isConsistent (Or.inr (Or.inr rfl))⟩

/-- Under consistency of `f` with respect to `𝒞`, `sInf S` is fixed by pullback after pushforward
for any `S ⊆ 𝒞.carrier`. -/
theorem fuzzyPullback_fuzzyPushforward_sInf_of_isConsistent {f : U₁ → U₂}
    {𝒞 : FuzzyCovering U₁} (hf : IsConsistent f 𝒞) {S : Set (U₁ → unitInterval)}
    (hS : S ⊆ 𝒞.carrier) :
    fuzzyPullback f (fuzzyPushforward f (sInf S)) = sInf S := by
  refine le_antisymm ?_ (le_fuzzyPullback_fuzzyPushforward f (sInf S))
  intro x
  rw [fuzzyPullback_apply, fuzzyPushforward_apply]
  refine sSup_le ?_
  rintro _ ⟨x', hx', rfl⟩
  rw [sInf_apply, sInf_apply]
  refine iInf_le_iff.mpr fun _ hle ↦ ?_
  refine le_iInf fun C ↦ ?_
  have hC : C.1 ∈ 𝒞 := hS C.2
  exact (hle C).trans (hf x' x hx' C.1 hC).le

end ZadehPushforwardPullback

section ConsistencyAndPushforwardPullback

variable {U₁ U₂ : Type*}

/-- If `f` is consistent with respect to `𝒞`, then every point neighborhood `𝒞.neighborhood a` is
constant on every fiber of `f`. -/
theorem IsConsistent.neighborhood {f : U₁ → U₂} {𝒞 : FuzzyCovering U₁}
    (hf : IsConsistent f 𝒞) (a : U₁) {y z : U₁} (hyz : f y = f z) :
    𝒞.neighborhood a y = 𝒞.neighborhood a z := by
  rw [FuzzyCovering.neighborhood_apply, FuzzyCovering.neighborhood_apply]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, FuzzyCovering.mem_carrier_iff]
  constructor <;> rintro ⟨C, ⟨hC, hCa⟩, rfl⟩
  · exact ⟨C, ⟨hC, hCa⟩, (hf y z hyz C hC).symm⟩
  · exact ⟨C, ⟨hC, hCa⟩, hf y z hyz C hC⟩

/-- Consistency with respect to `𝒞` passes to the induced fuzzy covering `𝒞.inducedCovering`. -/
theorem IsConsistent.inducedCovering {f : U₁ → U₂} {𝒞 : FuzzyCovering U₁}
    (hf : IsConsistent f 𝒞) (hfin : 𝒞.carrier.Finite) :
    IsConsistent f (𝒞.inducedCovering hfin) := by
  rintro y z hyz _ ⟨a, rfl⟩
  exact hf.neighborhood a hyz

/-- Consistency is preserved under covering union. -/
theorem IsConsistent.coveringUnion {f : U₁ → U₂} {𝒞₁ 𝒞₂ : FuzzyCovering U₁}
    (hf₁ : IsConsistent f 𝒞₁) (hf₂ : IsConsistent f 𝒞₂) :
    IsConsistent f (coveringUnion 𝒞₁ 𝒞₂) := by
  rintro x y hxy C (hC | hC)
  · exact hf₁ x y hxy C hC
  · exact hf₂ x y hxy C hC

/-- Consistency is preserved under finite covering intersection. -/
theorem IsConsistent.coveringInter {f : U₁ → U₂} {𝒞₁ 𝒞₂ : FuzzyCovering U₁}
    (hf₁ : IsConsistent f 𝒞₁) (hf₂ : IsConsistent f 𝒞₂)
    (h₁ : 𝒞₁.carrier.Finite) (h₂ : 𝒞₂.carrier.Finite) :
    IsConsistent f (coveringInter 𝒞₁ 𝒞₂ h₁ h₂) := by
  rintro y z hyz _ ⟨a, rfl⟩
  simp only [Pi.inf_apply, hf₁.neighborhood a hyz, hf₂.neighborhood a hyz]

/-- Illustrative mapping `Fin 4 → Fin 2` collapsing `{0, 1}` and `{2, 3}`. -/
@[expose] def ex4_13_f : Fin 4 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1

/-- Surjectivity of `ex4_13_f`. -/
theorem ex4_13_f_surjective : Function.Surjective ex4_13_f := by
  intro y
  fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

/-- `ex4_13_f` is consistent with respect to `ex3_7_C1`, `ex3_7_C2`, and their intersection. -/
theorem ex4_13_consistent :
    IsConsistent ex4_13_f ex3_7_C1 ∧
      IsConsistent ex4_13_f ex3_7_C2 ∧
      IsConsistent ex4_13_f
        (coveringInter ex3_7_C1 ex3_7_C2
          (ex3_7_Delta_members_finite ex3_7_C1 (Or.inl rfl))
          (ex3_7_Delta_members_finite ex3_7_C2 (Or.inr (Or.inl rfl)))) := by
  have h1 : IsConsistent ex4_13_f ex3_7_C1 := by
    intro x y hxy C hC
    rcases hC with rfl | rfl | rfl <;>
      rcases fin4_eq x with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq y with rfl | rfl | rfl | rfl <;>
      first | rfl | exact False.elim (by contradiction)
  have h2 : IsConsistent ex4_13_f ex3_7_C2 := by
    intro x y hxy C hC
    rcases hC with rfl | rfl | rfl <;>
      rcases fin4_eq x with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq y with rfl | rfl | rfl | rfl <;>
      first | rfl | exact False.elim (by contradiction)
  exact ⟨h1, h2, h1.coveringInter h2 _ _⟩

/-- If `f` is consistent with every covering in `Δ`, then every family neighborhood
`familyNeighborhood Δ a` is constant on fibers of `f`. -/
theorem IsConsistent.familyNeighborhood {f : U₁ → U₂} {Δ : Set (FuzzyCovering U₁)}
    (hf : ∀ 𝒞 ∈ Δ, IsConsistent f 𝒞) (a : U₁) {y z : U₁} (hyz : f y = f z) :
    familyNeighborhood Δ a y = familyNeighborhood Δ a z := by
  rw [familyNeighborhood_apply, familyNeighborhood_apply]
  congr 1
  ext v
  simp only [Set.mem_image]
  constructor <;> rintro ⟨𝒞, h𝒞, rfl⟩
  · exact ⟨𝒞, h𝒞, ((hf 𝒞 h𝒞).neighborhood a hyz).symm⟩
  · exact ⟨𝒞, h𝒞, (hf 𝒞 h𝒞).neighborhood a hyz⟩

/-- If `f` is consistent with every covering in a finite family `Δ` of finite coverings, then `f`
is consistent with `familyInducedCovering Δ hΔ hfin`. -/
theorem IsConsistent.familyInducedCovering {f : U₁ → U₂} {Δ : Set (FuzzyCovering U₁)}
    (hΔ : Δ.Finite) (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite)
    (hf : ∀ 𝒞 ∈ Δ, IsConsistent f 𝒞) :
    IsConsistent f (familyInducedCovering Δ hΔ hfin) := by
  rintro y z hyz _ ⟨a, rfl⟩
  exact IsConsistent.familyNeighborhood hf a hyz

/-- Set-level pullback of pushforward recovers `𝒞.carrier` whenever `f` is consistent with `𝒞`. -/
theorem coveringPullbackSet_coveringPushforwardSet_of_isConsistent {f : U₁ → U₂}
    {𝒞 : FuzzyCovering U₁} (hcon : IsConsistent f 𝒞) :
    coveringPullbackSet f (coveringPushforwardSet f 𝒞.carrier) = 𝒞.carrier := by
  ext C
  simp only [mem_coveringPullbackSet_iff, mem_coveringPushforwardSet_iff]
  constructor
  · rintro ⟨T, ⟨C₀, hC₀, rfl⟩, rfl⟩
    rwa [fuzzyPullback_fuzzyPushforward_of_isConsistent hcon hC₀]
  · intro hC
    exact ⟨fuzzyPushforward f C, ⟨C, hC, rfl⟩,
      fuzzyPullback_fuzzyPushforward_of_isConsistent hcon hC⟩

/-- Covering-level pullback of pushforward recovers `𝒞` for any surjection consistent with `𝒞`. -/
theorem coveringPullback_coveringPushforward_of_isConsistent {f : U₁ → U₂}
    (hf : Function.Surjective f) {𝒞 : FuzzyCovering U₁} (hcon : IsConsistent f 𝒞) :
    coveringPullback f hf (coveringPushforward f hf 𝒞) = 𝒞 := by
  refine FuzzyCovering.ext ?_
  exact coveringPullbackSet_coveringPushforwardSet_of_isConsistent hcon

/-- Injectivity of `coveringPushforward f hf` on fuzzy coverings with respect to which `f` is
consistent. -/
theorem eq_of_coveringPushforward_eq_of_isConsistent {f : U₁ → U₂}
    (hf : Function.Surjective f) {𝒞₁ 𝒞₂ : FuzzyCovering U₁}
    (h₁ : IsConsistent f 𝒞₁) (h₂ : IsConsistent f 𝒞₂)
    (heq : coveringPushforward f hf 𝒞₁ = coveringPushforward f hf 𝒞₂) : 𝒞₁ = 𝒞₂ := by
  rw [← coveringPullback_coveringPushforward_of_isConsistent hf h₁,
    ← coveringPullback_coveringPushforward_of_isConsistent hf h₂, heq]

/-- Pullback of pushforward recovers the induced covering `familyInducedCovering Δ hΔ hfin`
whenever `f` is consistent with every covering in `Δ`. -/
theorem coveringPullback_coveringPushforward_familyInducedCovering {f : U₁ → U₂}
    (hf : Function.Surjective f) {Δ : Set (FuzzyCovering U₁)} (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) (hcon : ∀ 𝒞 ∈ Δ, IsConsistent f 𝒞) :
    coveringPullback f hf (coveringPushforward f hf (familyInducedCovering Δ hΔ hfin)) =
      familyInducedCovering Δ hΔ hfin :=
  coveringPullback_coveringPushforward_of_isConsistent hf
    (IsConsistent.familyInducedCovering hΔ hfin hcon)

end ConsistencyAndPushforwardPullback

section PushforwardOfIntersections

variable {U₁ U₂ : Type*}

private lemma fuzzyPushforward_neighborhood_apply {f : U₁ → U₂} {𝒞 : FuzzyCovering U₁}
    (hcon : IsConsistent f 𝒞) (x z : U₁) :
    fuzzyPushforward f (𝒞.neighborhood x) (f z) = 𝒞.neighborhood x z := by
  rw [fuzzyPushforward_apply]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨z, rfl, rfl⟩)
  rintro _ ⟨z', hz', rfl⟩
  exact (hcon.neighborhood x hz').le

/-- For a consistent surjection `f`, the neighborhood of `f x` in `coveringPushforward f hf 𝒞`
coincides with the pushforward of `𝒞.neighborhood x`. -/
theorem coveringPushforward_neighborhood {f : U₁ → U₂} (hf : Function.Surjective f)
    {𝒞 : FuzzyCovering U₁} (hcon : IsConsistent f 𝒞) (x : U₁) :
    (coveringPushforward f hf 𝒞).neighborhood (f x) = fuzzyPushforward f (𝒞.neighborhood x) := by
  funext y
  obtain ⟨z, rfl⟩ := hf y
  rw [fuzzyPushforward_neighborhood_apply hcon x z, FuzzyCovering.neighborhood_apply,
    FuzzyCovering.neighborhood_apply]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, FuzzyCovering.mem_carrier_iff,
    mem_coveringPushforward_iff]
  constructor
  · rintro ⟨T, ⟨⟨C, hC, rfl⟩, hTx⟩, rfl⟩
    rw [hcon.fuzzyPushforward_apply hC x] at hTx
    exact ⟨C, ⟨hC, hTx⟩, (hcon.fuzzyPushforward_apply hC z).symm⟩
  · rintro ⟨C, ⟨hC, hCx⟩, rfl⟩
    refine ⟨fuzzyPushforward f C, ⟨⟨C, hC, rfl⟩, ?_⟩, hcon.fuzzyPushforward_apply hC z⟩
    rwa [hcon.fuzzyPushforward_apply hC x]

/-- Finite counterexample on `Fin 2 → Fin 1` showing that `f(𝒞₁ ∩ 𝒞₂) ⊆ f(𝒞₁) ∩ f(𝒞₂)` can
fail for a surjection `f` when `f` is not consistent with respect to `𝒞₁`. -/
theorem thm4_18_1_counterexample :
    ∃ (f : Fin 2 → Fin 1) (hf : Function.Surjective f)
      (𝒞₁ 𝒞₂ : FuzzyCovering (Fin 2)) (h₁ : 𝒞₁.carrier.Finite) (h₂ : 𝒞₂.carrier.Finite),
      ¬ (coveringPushforward f hf (coveringInter 𝒞₁ 𝒞₂ h₁ h₂)).carrier ⊆
        (coveringInter (coveringPushforward f hf 𝒞₁) (coveringPushforward f hf 𝒞₂)
          (coveringPushforward_finite f hf h₁) (coveringPushforward_finite f hf h₂)).carrier := by
  let f : Fin 2 → Fin 1 := fun _ ↦ 0
  have hf : Function.Surjective f := fun y ↦ ⟨0, Subsingleton.elim _ _⟩
  let a0 : Fin 2 → unitInterval := fn2 1 0
  let a1 : Fin 2 → unitInterval := fn2 0 halfUnitInterval
  let 𝒞₁ : FuzzyCovering (Fin 2) := {
    carrier := {a0, a1}
    nonNull_mem := by
      rintro C (rfl | rfl)
      · exact ⟨0, zero_lt_one⟩
      · exact ⟨1, zero_lt_halfUnitInterval⟩
    cover_pos := fun x ↦ by
      rcases fin2_eq x with rfl | rfl
      · exact lt_sSup_iff.mpr ⟨1, ⟨a0, Or.inl rfl, rfl⟩, zero_lt_one⟩
      · exact lt_sSup_iff.mpr ⟨halfUnitInterval, ⟨a1, Or.inr rfl, rfl⟩, zero_lt_halfUnitInterval⟩
  }
  let 𝒞₂ : FuzzyCovering (Fin 2) := {
    carrier := {(⊤ : Fin 2 → unitInterval)}
    nonNull_mem := by rintro _ rfl; exact ⟨0, zero_lt_one⟩
    cover_pos := fun _ ↦ lt_sSup_iff.mpr ⟨1, ⟨⊤, rfl, rfl⟩, zero_lt_one⟩
  }
  have h₁ : 𝒞₁.carrier.Finite := Set.Finite.insert _ (Set.finite_singleton _)
  have h₂ : 𝒞₂.carrier.Finite := Set.finite_singleton _
  have hnb10 : 𝒞₁.neighborhood 0 = a0 := by
    refine le_antisymm (𝒞₁.neighborhood_le_of_mem_of_pos (Or.inl rfl) zero_lt_one)
      (FuzzyCovering.le_neighborhood_iff.mpr fun C hC hC0 ↦ ?_)
    rcases hC with rfl | rfl
    · exact le_rfl
    · exact False.elim (lt_irrefl (0 : unitInterval) hC0)
  have hnb20 : 𝒞₂.neighborhood 0 = ⊤ := by
    refine le_antisymm le_top (FuzzyCovering.le_neighborhood_iff.mpr fun C hC _ ↦ ?_)
    rcases hC with rfl
    exact le_rfl
  have hpush1 :
      (coveringPushforward f hf 𝒞₁).neighborhood 0 ≤ fun _ : Fin 1 ↦ halfUnitInterval := by
    intro y
    have hmem : fuzzyPushforward f a1 ∈ coveringPushforward f hf 𝒞₁ :=
      (mem_coveringPushforward_iff hf).mpr ⟨a1, Or.inr rfl, rfl⟩
    have hpos : 0 < fuzzyPushforward f a1 0 :=
      zero_lt_halfUnitInterval.trans_le (le_sSup ⟨1, rfl, rfl⟩)
    refine ((coveringPushforward f hf 𝒞₁).neighborhood_le_of_mem_of_pos hmem hpos y).trans ?_
    refine sSup_le ?_
    rintro _ ⟨x, _, rfl⟩
    rcases fin2_eq x with rfl | rfl
    · exact unitInterval.nonneg _
    · exact le_rfl
  refine ⟨f, hf, 𝒞₁, 𝒞₂, h₁, h₂, fun hsub ↦ ?_⟩
  have htop_mem : (⊤ : Fin 1 → unitInterval) ∈
      (coveringPushforward f hf (coveringInter 𝒞₁ 𝒞₂ h₁ h₂)).carrier := by
    refine ⟨𝒞₁.neighborhood 0 ⊓ 𝒞₂.neighborhood 0, ⟨0, rfl⟩, ?_⟩
    rw [hnb10, hnb20, inf_top_eq]
    funext y
    exact le_antisymm (sSup_le fun v ⟨x, _, hv⟩ ↦ hv ▸ unitInterval.le_one _)
      (le_sSup ⟨0, Subsingleton.elim _ _, rfl⟩)
  obtain ⟨y, hy⟩ := hsub htop_mem
  have h0 : ((coveringPushforward f hf 𝒞₁).neighborhood y ⊓
      (coveringPushforward f hf 𝒞₂).neighborhood y) 0 ≤ halfUnitInterval := by
    rw [Subsingleton.elim y 0]
    exact inf_le_of_left_le (hpush1 0)
  dsimp only at hy
  rw [hy] at h0
  exact halfUnitInterval_ne_one (le_antisymm unitInterval.le_one' h0)

/-- For a surjection `f` consistent with respect to both `𝒞₁` and `𝒞₂`, pushforward commutes
with finite covering intersection. -/
theorem coveringPushforward_coveringInter_of_isConsistent {f : U₁ → U₂}
    (hf : Function.Surjective f) {𝒞₁ 𝒞₂ : FuzzyCovering U₁}
    (h₁ : 𝒞₁.carrier.Finite) (h₂ : 𝒞₂.carrier.Finite)
    (hf₁ : IsConsistent f 𝒞₁) (hf₂ : IsConsistent f 𝒞₂) :
    coveringPushforward f hf (coveringInter 𝒞₁ 𝒞₂ h₁ h₂) =
      coveringInter (coveringPushforward f hf 𝒞₁) (coveringPushforward f hf 𝒞₂)
        (coveringPushforward_finite f hf h₁) (coveringPushforward_finite f hf h₂) := by
  have hUnion : IsConsistent f
      (coveringUnion (𝒞₁.inducedCovering h₁) (𝒞₂.inducedCovering h₂)) :=
    (hf₁.inducedCovering h₁).coveringUnion (hf₂.inducedCovering h₂)
  refine FuzzyCovering.ext ?_
  ext T
  simp only [FuzzyCovering.mem_carrier_iff, mem_coveringPushforward_iff, mem_coveringInter_iff]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨f x, ?_⟩
    rw [coveringPushforward_neighborhood hf hf₁ x, coveringPushforward_neighborhood hf hf₂ x]
    exact (fuzzyPushforward_inf_eq_of_isConsistent hUnion
      (mem_coveringUnion_iff.mpr (Or.inl ((𝒞₁.mem_inducedCovering_iff h₁).mpr ⟨x, rfl⟩)))
      (mem_coveringUnion_iff.mpr (Or.inr ((𝒞₂.mem_inducedCovering_iff h₂).mpr ⟨x, rfl⟩)))).symm
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hf y
    refine ⟨𝒞₁.neighborhood x ⊓ 𝒞₂.neighborhood x, ⟨x, rfl⟩, ?_⟩
    rw [coveringPushforward_neighborhood hf hf₁ x, coveringPushforward_neighborhood hf hf₂ x]
    exact fuzzyPushforward_inf_eq_of_isConsistent hUnion
      (mem_coveringUnion_iff.mpr (Or.inl ((𝒞₁.mem_inducedCovering_iff h₁).mpr ⟨x, rfl⟩)))
      (mem_coveringUnion_iff.mpr (Or.inr ((𝒞₂.mem_inducedCovering_iff h₂).mpr ⟨x, rfl⟩)))

/-- For a surjection `f` consistent with every covering in `Δ`, the family neighborhood of `f x`
in `systemPushforward f hf Δ` equals the pushforward of `familyNeighborhood Δ x`. -/
theorem coveringPushforward_familyNeighborhood {f : U₁ → U₂} (hf : Function.Surjective f)
    {Δ : Set (FuzzyCovering U₁)} (hcon : ∀ 𝒞 ∈ Δ, IsConsistent f 𝒞) (x : U₁) :
    familyNeighborhood (systemPushforward f hf Δ) (f x) =
      fuzzyPushforward f (familyNeighborhood Δ x) := by
  funext y
  obtain ⟨z, rfl⟩ := hf y
  have hrhs : fuzzyPushforward f (familyNeighborhood Δ x) (f z) = familyNeighborhood Δ x z := by
    rw [fuzzyPushforward_apply]
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨z, rfl, rfl⟩)
    rintro _ ⟨z', hz', rfl⟩
    exact (IsConsistent.familyNeighborhood hcon x hz').le
  rw [hrhs, familyNeighborhood_apply, familyNeighborhood_apply]
  congr 1
  ext v
  simp only [Set.mem_image, mem_systemPushforward_iff]
  constructor
  · rintro ⟨𝒟, ⟨𝒞, h𝒞, rfl⟩, rfl⟩
    refine ⟨𝒞, h𝒞, ?_⟩
    rw [coveringPushforward_neighborhood hf (hcon 𝒞 h𝒞) x,
      fuzzyPushforward_neighborhood_apply (hcon 𝒞 h𝒞) x z]
  · rintro ⟨𝒞, h𝒞, rfl⟩
    refine ⟨coveringPushforward f hf 𝒞, ⟨𝒞, h𝒞, rfl⟩, ?_⟩
    rw [coveringPushforward_neighborhood hf (hcon 𝒞 h𝒞) x,
      fuzzyPushforward_neighborhood_apply (hcon 𝒞 h𝒞) x z]

/-- For a surjection `f` consistent with every covering in a finite family `Δ` of finite fuzzy
coverings, pushforward commutes with the induced family covering. -/
theorem coveringPushforward_familyInducedCovering_of_isConsistent {f : U₁ → U₂}
    (hf : Function.Surjective f) {Δ : Set (FuzzyCovering U₁)} (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) (hcon : ∀ 𝒞 ∈ Δ, IsConsistent f 𝒞) :
    coveringPushforward f hf (familyInducedCovering Δ hΔ hfin) =
      familyInducedCovering (systemPushforward f hf Δ) (hΔ.image _)
        (by rintro _ ⟨𝒞, h𝒞, rfl⟩; exact coveringPushforward_finite f hf (hfin 𝒞 h𝒞)) := by
  refine FuzzyCovering.ext ?_
  ext T
  simp only [FuzzyCovering.mem_carrier_iff, mem_coveringPushforward_iff,
    mem_familyInducedCovering_iff]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨f x, coveringPushforward_familyNeighborhood hf hcon x⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨familyNeighborhood Δ x, ⟨x, rfl⟩,
      (coveringPushforward_familyNeighborhood hf hcon x).symm⟩

end PushforwardOfIntersections

end Papers.arxiv_1204_0072
