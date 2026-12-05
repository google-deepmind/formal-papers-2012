module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panu Horsmalahti, "Comparison of Bucket
   Sort and RADIX Sort", arXiv:1206.3511, https://arxiv.org/abs/1206.3511. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Sort.LowerBound
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Notation, Sorting Specifications, and Comparison Lower Bound

This module formalizes Section 2.1 ("Notation", `main.tex:83-122`) of Panu Horsmalahti,
*Comparison of Bucket Sort and RADIX Sort* (`arXiv:1206.3511`):

- Definitions 1, 2, and 3,
  bridged directly to Mathlib's `Asymptotics.IsBigO` and `Asymptotics.IsTheta`, together with a
  counterexample showing why the omitted positivity condition `c > 0` in literal Definition 2
  makes it degenerate.
- General correctness and stability specifications for key-based sorting algorithms
  (`main.tex:81, 117`), including uniqueness of stable sorting and two-pass lexicographic
  stability (used for both multi-field records and LSD radix sort).
- The information-theoretic `Ω(n log n)` lower bound for comparison-based sorting algorithms
  (`main.tex:115`), bridging directly to `Cslib.Query.IsSort.lowerBound_infinite`.
-/

public section

namespace Papers.arxiv_1206_3511

open Asymptotics Filter

/-! ## Asymptotic Notation (Section 2.1, Definitions 1–3) -/

/-- Definition 1 (`\label{onotation}`, `main.tex:91-94`): `f(n) = O(g(n))` if there exist
constants `c > 0` and `N : ℕ` such that `f n ≤ c * g n` for all `n ≥ N`. -/
def IsBigO (f g : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n ≤ c * g n

/-- Literal wording of Definition 2 (`\label{omeganotation}`, `main.tex:99-102`), which omits
the positivity constraint `c > 0` on the constant `c`. -/
def IsBigOmegaLiteral (f g : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * g n ≤ f n

/-- Definition 2 (`\label{omeganotation}`, `main.tex:99-102`) with the standard positivity
condition `c > 0`: `f(n) = Ω(g(n))` if there exist `c > 0` and `N : ℕ` such that
`c * g n ≤ f n` for all `n ≥ N`. -/
def IsBigOmega (f g : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * g n ≤ f n

/-- Definition 3 (`\label{thetanotation}`, `main.tex:107-110`): `f(n) = Θ(g(n))` if
`f(n) = O(g(n))` and `g(n) = O(f(n))`. -/
def IsBigTheta (f g : ℕ → ℝ) : Prop :=
  IsBigO f g ∧ IsBigO g f

/-- Characterization of Definition 1 (`IsBigO`). -/
theorem isBigO_iff {f g : ℕ → ℝ} :
    IsBigO f g ↔ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n ≤ c * g n := by rfl

/-- Characterization of repaired Definition 2 (`IsBigOmega`). -/
theorem isBigOmega_iff {f g : ℕ → ℝ} :
    IsBigOmega f g ↔ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * g n ≤ f n := by rfl

/-- Characterization of Definition 3 (`IsBigTheta`). -/
theorem isBigTheta_iff {f g : ℕ → ℝ} :
    IsBigTheta f g ↔ IsBigO f g ∧ IsBigO g f := by rfl

/-- Counterexample for literal Definition 2 (`\label{omeganotation}`, `main.tex:99-102`):
without `c > 0`, taking `c = 0` makes every nonnegative function satisfy `f = Ω_lit(g)` for
every `g`, including `1 = Ω_lit(n²)`. -/
theorem isBigOmegaLiteral_of_nonneg {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    IsBigOmegaLiteral f g :=
  ⟨0, 0, fun n _ ↦ by simpa using hf n⟩

/-- Concrete degeneration of literal Definition 2: the constant function `1` satisfies
`IsBigOmegaLiteral (fun _ ↦ 1) (fun n ↦ (n : ℝ) ^ 2)`. -/
theorem isBigOmegaLiteral_one_sq :
    IsBigOmegaLiteral (fun _ : ℕ ↦ (1 : ℝ)) (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  isBigOmegaLiteral_of_nonneg (fun _ ↦ zero_le_one)

/-- Sharpness witness showing that repairing Definition 2 with `c > 0` rules out the degenerate
`1 = Ω(n²)` behavior. -/
theorem not_isBigOmega_one_sq :
    ¬ IsBigOmega (fun _ : ℕ ↦ (1 : ℝ)) (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rintro ⟨c, hc, N, hN⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max (N : ℝ) (Real.sqrt (1 / c) + 1))
  have hmN : N ≤ m := by
    have : (N : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
    exact_mod_cast this.le
  have hm1 : 1 / c < (m : ℝ) ^ 2 := by
    have hgt : Real.sqrt (1 / c) + 1 < m := lt_of_le_of_lt (le_max_right _ _) hm
    have hpos : 0 ≤ Real.sqrt (1 / c) := Real.sqrt_nonneg _
    have hsq : (Real.sqrt (1 / c)) ^ 2 < (m : ℝ) ^ 2 := by
      nlinarith
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hle := hN m hmN
  have hmul : 1 < c * (m : ℝ) ^ 2 := by
    have := mul_lt_mul_of_pos_left hm1 hc
    rwa [mul_one_div_cancel hc.ne'] at this
  linarith

/-- For nonnegative functions, Definition 1 (`IsBigO`) is equivalent to Mathlib's
`Asymptotics.IsBigO Filter.atTop`. -/
theorem isBigO_iff_mathlib {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) :
    IsBigO f g ↔ f =O[atTop] g := by
  rw [Asymptotics.isBigO_iff']
  constructor
  · rintro ⟨c, hc, N, hN⟩
    refine ⟨c, hc, Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (hf n), Real.norm_of_nonneg (hg n)]
    exact hN n hn
  · rintro ⟨c, hc, hev⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨c, hc, N, fun n hn ↦ ?_⟩
    have := hN n hn
    rwa [Real.norm_of_nonneg (hf n), Real.norm_of_nonneg (hg n)] at this

/-- Equivalence between `IsBigOmega f g` (with `c > 0`) and `IsBigO g f`. -/
theorem isBigOmega_iff_isBigO {f g : ℕ → ℝ} : IsBigOmega f g ↔ IsBigO g f := by
  constructor
  · rintro ⟨c, hc, N, hN⟩
    refine ⟨c⁻¹, inv_pos.mpr hc, N, fun n hn ↦ ?_⟩
    have := mul_le_mul_of_nonneg_left (hN n hn) (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this
  · rintro ⟨c, hc, N, hN⟩
    refine ⟨c⁻¹, inv_pos.mpr hc, N, fun n hn ↦ ?_⟩
    have := mul_le_mul_of_nonneg_left (hN n hn) (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this

/-- For nonnegative functions, repaired Definition 2 (`IsBigOmega`) is equivalent to Mathlib's
`g =O[atTop] f`. -/
theorem isBigOmega_iff_mathlib {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) :
    IsBigOmega f g ↔ g =O[atTop] f := by
  rw [isBigOmega_iff_isBigO, isBigO_iff_mathlib hg hf]

/-- Definition 3 (`IsBigTheta`) is equivalent to simultaneous `IsBigO` and `IsBigOmega`. -/
theorem isBigTheta_iff_bigO_and_bigOmega {f g : ℕ → ℝ} :
    IsBigTheta f g ↔ IsBigO f g ∧ IsBigOmega f g := by
  rw [IsBigTheta, isBigOmega_iff_isBigO]

/-- For nonnegative functions, Definition 3 (`IsBigTheta`) is equivalent to Mathlib's
`Asymptotics.IsTheta Filter.atTop`. -/
theorem isBigTheta_iff_mathlib {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) :
    IsBigTheta f g ↔ f =Θ[atTop] g := by
  rw [IsBigTheta, isBigO_iff_mathlib hf hg, isBigO_iff_mathlib hg hf, Asymptotics.IsTheta]

/-- Reflexivity of `IsBigO`. -/
theorem isBigO_refl (f : ℕ → ℝ) : IsBigO f f :=
  ⟨1, one_pos, 0, fun n _ ↦ by simp⟩

/-- Transitivity of `IsBigO`. -/
theorem isBigO_trans {f g h : ℕ → ℝ} (hfg : IsBigO f g) (hgh : IsBigO g h) : IsBigO f h := by
  rcases hfg with ⟨c₁, hc₁, N₁, h₁⟩
  rcases hgh with ⟨c₂, hc₂, N₂, h₂⟩
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := h₁ n (le_of_max_le_left hn)
  have h2 := h₂ n (le_of_max_le_right hn)
  calc
    f n ≤ c₁ * g n := h1
    _ ≤ c₁ * (c₂ * h n) := mul_le_mul_of_nonneg_left h2 hc₁.le
    _ = c₁ * c₂ * h n := by ring

/-- Reflexivity of `IsBigTheta`. -/
theorem isBigTheta_refl (f : ℕ → ℝ) : IsBigTheta f f :=
  ⟨isBigO_refl f, isBigO_refl f⟩

/-- Symmetry of `IsBigTheta`. -/
theorem isBigTheta_symm {f g : ℕ → ℝ} (h : IsBigTheta f g) : IsBigTheta g f :=
  ⟨h.2, h.1⟩

/-- Transitivity of `IsBigTheta`. -/
theorem isBigTheta_trans {f g h : ℕ → ℝ} (hfg : IsBigTheta f g) (hgh : IsBigTheta g h) :
    IsBigTheta f h :=
  ⟨isBigO_trans hfg.1 hgh.1, isBigO_trans hgh.2 hfg.2⟩

/-- Sandwich criterion for `IsBigTheta` from positive constant lower and upper bounds. -/
theorem isBigTheta_of_bounds {f g : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {N : ℕ}
    (hlo : ∀ n ≥ N, c₁ * g n ≤ f n) (hhi : ∀ n ≥ N, f n ≤ c₂ * g n) :
    IsBigTheta f g := by
  rw [isBigTheta_iff_bigO_and_bigOmega]
  exact ⟨⟨c₂, hc₂, N, hhi⟩, ⟨c₁, hc₁, N, hlo⟩⟩

/-- Example from `main.tex:97`: if `f(n) = 2n²`, then `f(n) = O(n²)`. -/
theorem isBigO_two_mul_sq :
    IsBigO (fun n : ℕ ↦ 2 * (n : ℝ) ^ 2) (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  ⟨2, by positivity, 0, fun _ _ ↦ le_rfl⟩

/-- Bridge from an exact monotone `IsBigO` bound on `ℕ → ℕ` to `Cslib.CostIsBigO`. -/
theorem costIsBigO_of_isBigO {α : Type*} {size : α → ℕ} {cost : α → ℕ} {F : ℕ → ℕ}
    {g : ℕ → ℝ} (hF : Monotone F) (hg : ∀ n, 0 ≤ g n)
    (hO : IsBigO (fun n ↦ (F n : ℝ)) g) (hbound : ∀ a, cost a ≤ F (size a)) :
    Cslib.CostIsBigO atTop g size cost :=
  Cslib.CostIsBigO.of_le_nat hF
    ((isBigO_iff_mathlib (fun n ↦ Nat.cast_nonneg (F n)) hg).mp hO) hbound

/-! ## General Sorting and Stability Specifications (`main.tex:81, 117`) -/

/-- A function `sort : List α → List α` is a sorting algorithm with respect to `key : α → κ`
(`main.tex:81`) if every output is a permutation of the input and is nondecreasing by `key`. -/
def IsSortingAlgo {α κ : Type*} [Preorder κ] (key : α → κ) (sort : List α → List α) : Prop :=
  (∀ xs, (sort xs).Perm xs) ∧ (∀ xs, (sort xs).Pairwise (fun a b ↦ key a ≤ key b))

/-- A sorting algorithm is *stable* with respect to `key : α → κ` (`main.tex:117`) if it is a
correct sorting algorithm and preserves the relative order of all elements with equal keys. -/
def IsStableSort {α κ : Type*} [LinearOrder κ] (key : α → κ) (sort : List α → List α) : Prop :=
  IsSortingAlgo key sort ∧
    ∀ (xs : List α) (k : κ),
      (sort xs).filter (fun a ↦ decide (key a = k)) = xs.filter (fun a ↦ decide (key a = k))

/-- Characterization of `IsSortingAlgo`. -/
theorem isSortingAlgo_iff {α κ : Type*} [Preorder κ] {key : α → κ} {sort : List α → List α} :
    IsSortingAlgo key sort ↔
      (∀ xs, (sort xs).Perm xs) ∧ (∀ xs, (sort xs).Pairwise (fun a b ↦ key a ≤ key b)) := by rfl

/-- Characterization of `IsStableSort`. -/
theorem isStableSort_iff {α κ : Type*} [LinearOrder κ] {key : α → κ} {sort : List α → List α} :
    IsStableSort key sort ↔
      IsSortingAlgo key sort ∧
        ∀ (xs : List α) (k : κ),
          (sort xs).filter (fun a ↦ decide (key a = k)) =
            xs.filter (fun a ↦ decide (key a = k)) := by rfl

/-- Every sorting algorithm outputs a permutation of its input. -/
theorem IsSortingAlgo.perm {α κ : Type*} [Preorder κ] {key : α → κ} {sort : List α → List α}
    (h : IsSortingAlgo key sort) (xs : List α) : (sort xs).Perm xs := h.1 xs

/-- Every sorting algorithm outputs a key-nondecreasing list. -/
theorem IsSortingAlgo.pairwise {α κ : Type*} [Preorder κ] {key : α → κ} {sort : List α → List α}
    (h : IsSortingAlgo key sort) (xs : List α) :
    (sort xs).Pairwise (fun a b ↦ key a ≤ key b) := h.2 xs

/-- A stable sorting algorithm is a valid sorting algorithm. -/
theorem IsStableSort.isSortingAlgo {α κ : Type*} [LinearOrder κ] {key : α → κ}
    {sort : List α → List α} (h : IsStableSort key sort) : IsSortingAlgo key sort := h.1

/-- Every stable sorting algorithm outputs a permutation of its input. -/
theorem IsStableSort.perm {α κ : Type*} [LinearOrder κ] {key : α → κ} {sort : List α → List α}
    (h : IsStableSort key sort) (xs : List α) : (sort xs).Perm xs := h.1.1 xs

/-- Every stable sorting algorithm outputs a key-nondecreasing list. -/
theorem IsStableSort.pairwise {α κ : Type*} [LinearOrder κ] {key : α → κ} {sort : List α → List α}
    (h : IsStableSort key sort) (xs : List α) :
    (sort xs).Pairwise (fun a b ↦ key a ≤ key b) := h.1.2 xs

/-- Every stable sorting algorithm preserves equal-key subsequences in input order. -/
theorem IsStableSort.filter_eq {α κ : Type*} [LinearOrder κ] {key : α → κ} {sort : List α → List α}
    (h : IsStableSort key sort) (xs : List α) (k : κ) :
    (sort xs).filter (fun a ↦ decide (key a = k)) =
      xs.filter (fun a ↦ decide (key a = k)) := h.2 xs k

/-- Stability implies that any pair `[a, b]` of equal-key elements appearing in order in `xs`
remains in the same order in `sort xs` (`main.tex:117`). -/
theorem IsStableSort.pair_sublist {α κ : Type*} [LinearOrder κ] {key : α → κ}
    {sort : List α → List α} (h : IsStableSort key sort) {xs : List α} {a b : α}
    (hk : key a = key b) (hab : List.Sublist [a, b] xs) :
    List.Sublist [a, b] (sort xs) := by
  have hfilt : List.Sublist [a, b] (xs.filter (fun x ↦ decide (key x = key a))) := by
    have := hab.filter (fun x ↦ decide (key x = key a))
    simpa [hk] using this
  rw [← h.2 xs (key a)] at hfilt
  exact hfilt.trans List.filter_sublist

/-- Two lists that are both nondecreasing by `key` and have identical equal-key subsequences
for every key value are equal. -/
theorem eq_of_pairwise_of_filter_eq {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {l₁ l₂ : List α} (h₁ : l₁.Pairwise (fun a b ↦ key a ≤ key b))
    (h₂ : l₂.Pairwise (fun a b ↦ key a ≤ key b))
    (hf : ∀ k : κ, l₁.filter (fun a ↦ decide (key a = k)) =
      l₂.filter (fun a ↦ decide (key a = k))) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have := hf (key b)
      simp at this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have := hf (key a)
      simp at this
    | cons b bs =>
      have hkab : key a = key b := by
        apply le_antisymm
        · have hmem : b ∈ (a :: as).filter (fun x ↦ decide (key x = key b)) := by
            rw [hf (key b)]
            simp
          rw [List.mem_filter] at hmem
          rcases List.mem_cons.mp hmem.1 with rfl | hbs
          · exact le_rfl
          · exact (List.pairwise_cons.mp h₁).1 b hbs
        · have hmem : a ∈ (b :: bs).filter (fun x ↦ decide (key x = key a)) := by
            rw [← hf (key a)]
            simp
          rw [List.mem_filter] at hmem
          rcases List.mem_cons.mp hmem.1 with rfl | has
          · exact le_rfl
          · exact (List.pairwise_cons.mp h₂).1 a has
      have hab : a = b := by
        have hka := hf (key a)
        simp only [List.filter_cons, hkab, decide_true, ↓reduceIte, List.cons.injEq] at hka
        exact hka.1
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 fun k ↦ ?_
      have hk := hf k
      simp only [List.filter_cons] at hk
      by_cases hkeq : key a = k
      · simp only [hkeq, decide_true, ↓reduceIte, List.cons.injEq] at hk
        exact hk.2
      · simpa [hkeq] using hk

/-- Uniqueness of stable sorting: any two stable sorting algorithms for the same key function
produce identical outputs on every input list. -/
theorem IsStableSort.eq_of_isStableSort {α κ : Type*} [LinearOrder κ] {key : α → κ}
    {sort₁ sort₂ : List α → List α} (h₁ : IsStableSort key sort₁)
    (h₂ : IsStableSort key sort₂) (xs : List α) :
    sort₁ xs = sort₂ xs :=
  eq_of_pairwise_of_filter_eq key (h₁.1.2 xs) (h₂.1.2 xs) fun k ↦ by
    rw [h₁.2 xs k, h₂.2 xs k]

private theorem pair_sublist_of_lt {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    List.Sublist [l[i], l[j]] l := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact List.Sublist.cons_cons a
          (List.singleton_sublist.mpr (List.getElem_mem (by simpa using hj)))
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact List.Sublist.cons a (ih (by simpa using hi) (by simpa using hj) (by omega))

/-- Two-pass lexicographic stability: stably sorting on a secondary key `key₂` and then stably
sorting on a primary key `key₁` yields a stable sort on the lexicographic key
`fun a ↦ toLex (key₁ a, key₂ a)`. -/
theorem IsStableSort.comp_lex {α κ₁ κ₂ : Type*} [LinearOrder κ₁] [LinearOrder κ₂]
    {key₁ : α → κ₁} {key₂ : α → κ₂} {sort₁ sort₂ : List α → List α}
    (h₁ : IsStableSort key₁ sort₁) (h₂ : IsStableSort key₂ sort₂) :
    IsStableSort (fun a ↦ toLex (key₁ a, key₂ a)) (sort₁ ∘ sort₂) := by
  refine ⟨⟨fun xs ↦ (h₁.1.1 (sort₂ xs)).trans (h₂.1.1 xs), fun xs ↦ ?_⟩, fun xs k ↦ ?_⟩
  · have hp₁ := h₁.1.2 (sort₂ xs)
    have hfilt : ∀ k₁ : κ₁,
        ((sort₁ (sort₂ xs)).filter (fun a ↦ decide (key₁ a = k₁))).Pairwise
          (fun a b ↦ key₂ a ≤ key₂ b) := by
      intro k₁
      rw [h₁.2 (sort₂ xs) k₁]
      exact (h₂.1.2 xs).filter _
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle₁ : key₁ ((sort₁ (sort₂ xs))[i]) ≤ key₁ ((sort₁ (sort₂ xs))[j]) :=
      List.pairwise_iff_getElem.mp hp₁ i j hi hj hij
    rcases lt_or_eq_of_le hle₁ with hlt₁ | heq₁
    · exact Prod.Lex.le_iff.mpr (Or.inl hlt₁)
    · refine Prod.Lex.le_iff.mpr (Or.inr ⟨heq₁, ?_⟩)
      have hpair_sub : List.Sublist [(sort₁ (sort₂ xs))[i], (sort₁ (sort₂ xs))[j]]
          (sort₁ (sort₂ xs)) := pair_sublist_of_lt (sort₁ (sort₂ xs)) hi hj hij
      have hsub_f := hpair_sub.filter (fun a ↦ decide (key₁ a = key₁ ((sort₁ (sort₂ xs))[i])))
      have hpair_f : List.Sublist [(sort₁ (sort₂ xs))[i], (sort₁ (sort₂ xs))[j]]
          ((sort₁ (sort₂ xs)).filter (fun a ↦ decide (key₁ a = key₁ ((sort₁ (sort₂ xs))[i])))) := by
        simpa [heq₁] using hsub_f
      have hpw := (hfilt (key₁ ((sort₁ (sort₂ xs))[i]))).sublist hpair_f
      simpa using List.pairwise_pair.mp hpw
  · rcases k with ⟨k₁, k₂⟩
    have hpred : (fun a ↦ decide (toLex (key₁ a, key₂ a) = toLex (k₁, k₂))) =
        (fun a ↦ decide (key₁ a = k₁) && decide (key₂ a = k₂)) := by
      funext a
      by_cases h1 : key₁ a = k₁ <;> by_cases h2 : key₂ a = k₂ <;> simp [h1, h2]
    change (sort₁ (sort₂ xs)).filter (fun a ↦ decide (toLex (key₁ a, key₂ a) =
        toLex (k₁, k₂))) =
      xs.filter (fun a ↦ decide (toLex (key₁ a, key₂ a) = toLex (k₁, k₂)))
    rw [hpred]
    have hfilter_and : ∀ (l : List α),
        l.filter (fun a ↦ decide (key₁ a = k₁) && decide (key₂ a = k₂)) =
        (l.filter (fun a ↦ decide (key₁ a = k₁))).filter (fun a ↦ decide (key₂ a = k₂)) := by
      intro l
      rw [List.filter_filter]
      congr 1
      funext a
      exact Bool.and_comm _ _
    rw [hfilter_and, hfilter_and, h₁.2 (sort₂ xs) k₁]
    have hcomm : ∀ (l : List α),
        (l.filter (fun a ↦ decide (key₁ a = k₁))).filter (fun a ↦ decide (key₂ a = k₂)) =
        (l.filter (fun a ↦ decide (key₂ a = k₂))).filter (fun a ↦ decide (key₁ a = k₁)) := by
      intro l
      rw [List.filter_filter, List.filter_filter]
      congr 1
      funext a
      exact Bool.and_comm _ _
    rw [hcomm (sort₂ xs), h₂.2 xs k₂, ← hcomm xs]

/-- Mathlib's `List.insertionSort` with key comparison `fun a b ↦ key a ≤ key b` is a stable
sorting algorithm. -/
theorem mathlib_insertionSort_isStableSort {α κ : Type*} [LinearOrder κ] (key : α → κ) :
    IsStableSort key (List.insertionSort (fun a b ↦ key a ≤ key b)) := by
  refine ⟨⟨fun xs ↦ List.perm_insertionSort _ xs, fun xs ↦ List.pairwise_insertionSort _ xs⟩,
    fun xs k ↦ ?_⟩
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.insertionSort_cons]
    have hsorted : (List.insertionSort (fun a b ↦ key a ≤ key b) xs).Pairwise
        (fun a b ↦ key a ≤ key b) := List.pairwise_insertionSort _ xs
    suffices ∀ (ys : List α), ys.Pairwise (fun a b ↦ key a ≤ key b) →
        (List.orderedInsert (fun a b ↦ key a ≤ key b) x ys).filter (fun a ↦ decide (key a = k)) =
          (x :: ys).filter (fun a ↦ decide (key a = k)) by
      rw [this _ hsorted]
      simp only [List.filter_cons, ih]
    intro ys hys
    induction ys with
    | nil => simp
    | cons y ys' ihy =>
      rw [List.orderedInsert_cons]
      by_cases hxy : key x ≤ key y
      · simp [hxy]
      · simp only [hxy, ↓reduceIte, List.filter_cons]
        have hlt : key y < key x := lt_of_not_ge hxy
        rw [ihy (List.pairwise_cons.mp hys).2]
        simp only [List.filter_cons]
        by_cases hxk : key x = k
        · have hyk : key y ≠ k := by
            intro h
            rw [h, hxk] at hlt
            exact lt_irrefl k hlt
          simp [hxk, hyk]
        · simp [hxk]

/-! ## Comparison-Based Sorting Lower Bound (`main.tex:115`) -/

/-- Elementary factorial lower bound: for every `m : ℕ`, `m ^ m ≤ (2 * m)!`. -/
private theorem pow_le_factorial_two_mul (m : ℕ) : m ^ m ≤ Nat.factorial (2 * m) := by
  have hprod : ∏ _i ∈ Finset.range m, m ≤ ∏ i ∈ Finset.range m, (m + i + 1) :=
    Finset.prod_le_prod fun i _ ↦ by omega
  have hlhs : ∏ _i ∈ Finset.range m, m = m ^ m := by
    simp
  have hrhs : ∏ i ∈ Finset.range m, (m + i + 1) ≤ Nat.factorial (2 * m) := by
    have hmul : Nat.factorial m * (∏ i ∈ Finset.range m, (m + i + 1)) =
        Nat.factorial (2 * m) := by
      have hgen : ∀ k : ℕ, Nat.factorial m * (∏ i ∈ Finset.range k, (m + i + 1)) =
          Nat.factorial (m + k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, ← mul_assoc, ih, show m + (k + 1) = (m + k) + 1 by omega,
            Nat.factorial_succ, mul_comm]
      simpa [two_mul] using hgen m
    exact Nat.le_of_mul_le_mul_left
      (by rw [hmul]; exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos m))
      (Nat.factorial_pos m)
  exact hlhs ▸ hprod.trans hrhs

/-- For every `n : ℕ`, `(n / 2) ^ (n / 2) ≤ n!`. -/
private theorem half_pow_half_le_factorial (n : ℕ) : (n / 2) ^ (n / 2) ≤ Nat.factorial n :=
  (pow_le_factorial_two_mul (n / 2)).trans (Nat.factorial_le (by omega))

/-- The binary ceiling logarithm of `n!` is `Ω(n log₂ n)`. -/
theorem clog_factorial_isBigOmega_n_log_n :
    IsBigOmega (fun n : ℕ ↦ (Nat.clog 2 (Nat.factorial n) : ℝ))
      (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ)) := by
  refine ⟨1 / 8, by positivity, 16, fun n hn ↦ ?_⟩
  set m : ℕ := n / 2
  have hm_ge : 8 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (m : ℝ) ^ m ≤ (Nat.factorial n : ℝ) := by
    exact_mod_cast half_pow_half_le_factorial n
  have h2 : (Nat.factorial n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (Nat.factorial n)) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.factorial n)
  have hpow : (m : ℝ) ^ m ≤ (2 : ℝ) ^ (Nat.clog 2 (Nat.factorial n)) := h1.trans h2
  have hlog : Real.logb 2 ((m : ℝ) ^ m) ≤
      Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 (Nat.factorial n))) :=
    Real.logb_le_logb_of_le (by norm_num) (pow_pos hm_pos m) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have hnm : (n : ℝ) ≤ 4 * (m : ℝ) := by
    have : n ≤ 4 * m := by omega
    exact_mod_cast this
  have hlog_m : (1 / 2 : ℝ) * Real.logb 2 (n : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    have hnsq : (n : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h2m : n ≤ 2 * m + 1 := by omega
      have : n ≤ m * m := by nlinarith
      simpa [sq] using (show (n : ℝ) ≤ ((m * m : ℕ) : ℝ) by exact_mod_cast this)
    have hlog_sq : Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((m : ℝ) ^ 2) :=
      Real.logb_le_logb_of_le (by norm_num) hn_pos hnsq
    rw [Real.logb_pow] at hlog_sq
    norm_num at hlog_sq
    linarith
  have hlog_n_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  calc
    (1 / 8 : ℝ) * ((n : ℝ) * Real.logb 2 (n : ℝ))
        ≤ (1 / 8 : ℝ) * ((4 * (m : ℝ)) * (2 * Real.logb 2 (m : ℝ))) := by
          have hmul : (n : ℝ) * Real.logb 2 (n : ℝ) ≤
              (4 * (m : ℝ)) * (2 * Real.logb 2 (m : ℝ)) := by
            have h2m : Real.logb 2 (n : ℝ) ≤ 2 * Real.logb 2 (m : ℝ) := by linarith
            exact mul_le_mul hnm h2m hlog_n_nonneg (by positivity)
          linarith
    _ = (m : ℝ) * Real.logb 2 (m : ℝ) := by ring
    _ ≤ (Nat.clog 2 (Nat.factorial n) : ℝ) := hlog

/-- Comparison-based sorting lower bound (`main.tex:115`): any correct comparison-based sorting
algorithm on an infinite type makes at least `⌈log₂(n!)⌉` queries in the worst case (via
`Cslib.Query.IsSort.lowerBound_infinite`), which is `Ω(n log₂ n)`. -/
theorem comparison_sort_lower_bound_omega {α : Type} [Infinite α]
    {sort : List α → Cslib.FreeM (Cslib.Query.LEQuery α) (List α)}
    (hs : Cslib.Query.IsSort sort) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ xs : List α, xs.length ≤ n ∧
        ∃ oracle : {ι : Type} → Cslib.Query.LEQuery α ι → ι,
          c * ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤ ((sort xs).countQueries oracle : ℝ) := by
  obtain ⟨c, hc, N, hN⟩ := clog_factorial_isBigOmega_n_log_n
  refine ⟨c, hc, N, fun n hn ↦ ?_⟩
  obtain ⟨xs, hlen, oracle, hq⟩ := hs.lowerBound_infinite n
  refine ⟨xs, hlen, oracle, ?_⟩
  exact (hN n hn).trans (Nat.cast_le.mpr hq)

end Papers.arxiv_1206_3511
