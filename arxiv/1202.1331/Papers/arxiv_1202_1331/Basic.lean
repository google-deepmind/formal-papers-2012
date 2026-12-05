module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Positivity

/-!
# Definitions and Preliminary Results for Integer Subsets with High Volume and Low Perimeter

Lean 4 (`v4.36.0-rc2`, standard Lean axioms) formalization of the core definitions and preliminary
isoperimetric bounds from Patrick Devlin, *"Integer Subsets with High Volume and Low Perimeter"*,
`arXiv:1202.1331` (`2012-02-06`, unversioned source metadata, Public Domain;
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`, Sections 2
and 3).

## Main declarations

* **Boundary, volume, and perimeter on `Set ℕ`**:
  `Papers.arxiv_1202_1331.boundary`, `Papers.arxiv_1202_1331.vol`,
  `Papers.arxiv_1202_1331.per`, together with definitional and membership API
  (`boundary_def`, `mem_boundary_iff`, `mem_boundary_iff_int`, `vol_def`, `per_def`,
  `boundary_empty`, `boundary_univ`, `boundary_subset`, `vol_mono`, `vol_coe_finset`, `vol_empty`,
  `per_empty`, `vol_singleton`, `per_singleton`, `per_univ`, `vol_lt_top_iff_finite`,
  `vol_eq_natCast_iff`, `mem_le_of_vol_eq`, `boundary_compl_finite_of_finite`,
  `per_compl_lt_top_of_finite`, `per_le_vol`).
* **Computable finite boundary and perimeter formulas on `Finset ℕ`**:
  `Papers.arxiv_1202_1331.finBoundary`, `finBoundary_def`, `mem_finBoundary`,
  `coe_finBoundary`, `per_coe_finset`, `boundary_compl_coe_finset`, `per_compl_coe_finset`.
* **Extremal functions and auxiliary helper infima**:
  `Papers.arxiv_1202_1331.volEqInt`, `Papers.arxiv_1202_1331.minPer` ($P(n)$),
  `Papers.arxiv_1202_1331.minComplPer` ($Q(n)$),
  `Papers.arxiv_1202_1331.boundedMinPer` ($p(n; k)$),
  `Papers.arxiv_1202_1331.boundedMinComplPer` ($q(n; k)$),
  `Papers.arxiv_1202_1331.boundedMinComplPerMax` ($\sigma(n; k)$), and their realization,
  small-value, upper-bound, comparison, and monotonicity API.
* **Section 3 preliminary inequalities**:
  `Papers.arxiv_1202_1331.max_le_per_le_vol_le_triangular`,
  `Papers.arxiv_1202_1331.sqrt_two_mul_vol_sub_half_le_per`,
  `Papers.arxiv_1202_1331.minPer_ge_quad`,
  `Papers.arxiv_1202_1331.lowerBoundForP`,
  `Papers.arxiv_1202_1331.lowerBoundForP_le`,
  `Papers.arxiv_1202_1331.max_add_one_le_per_compl`,
  `Papers.arxiv_1202_1331.max_add_one_eq_per_compl_iff`,
  `Papers.arxiv_1202_1331.lowerBoundForQ_empty_counterexample`,
  `Papers.arxiv_1202_1331.sqrt_two_mul_vol_add_half_le_per_compl`,
  `Papers.arxiv_1202_1331.minComplPer_ge_quad`,
  `Papers.arxiv_1202_1331.lowerBoundForQ`,
  `Papers.arxiv_1202_1331.lowerBoundForQ_le`, and the benchmark evaluations
  `Papers.arxiv_1202_1331.witness_three_isoperimetric`.

## Source correspondence

Anchored strictly to compiled text before `\end{document}` in
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`
(`arXiv:1202.1331`):

* Section 2 definitions (lines 108–124): `boundary`, `vol`, `per`, `minPer`, `minComplPer`,
  `boundedMinPer`, `boundedMinComplPer`, `boundedMinComplPerMax`.
* Section 3, Lemma `\ref{basicInequality}` (lines 135–140): `max_le_per_le_vol_le_triangular`.
* Section 3, Proposition `\ref{lowerBoundForP}` (lines 142–151):
  `sqrt_two_mul_vol_sub_half_le_per`, `minPer_ge_quad`, `lowerBoundForP`, `lowerBoundForP_le`.
* Section 3, Miscellaneous Lemma (lines 156–165): `max_add_one_le_per_compl`,
  `max_add_one_eq_per_compl_iff`.
* Section 3, Proposition `\ref{lowerBoundForQ}` (lines 166–178):
  `lowerBoundForQ_empty_counterexample`, `sqrt_two_mul_vol_add_half_le_per_compl`,
  `minComplPer_ge_quad`, `lowerBoundForQ`, `lowerBoundForQ_le`.

## Formalization Notes

* **Proposition `\ref{lowerBoundForQ}` (`arXiv:1202.1331`, lines 166–170)**: the stated bound
  $\sqrt{2\mathrm{vol}(A)} + 1/2 \le (-1 + \sqrt{1 + 8\mathrm{vol}(A)})/2 + 1 \le \mathrm{per}(A^c)$
  for finite $A \subseteq \mathbb{N}$ omits the hypothesis $A \neq \emptyset$ inherited from the
  preceding lemma (lines 156–162). When $A = \emptyset$, $\mathrm{vol}(\emptyset) = 0$ and
  $\mathrm{per}(\emptyset^c) = \mathrm{per}(\mathbb{N}) = 0$, whereas
  $(-1 + \sqrt{1 + 8 \cdot 0})/2 + 1 = 1$ (and $\sqrt{0} + 1/2 = 1/2$). Formalized via
  `lowerBoundForQ_empty_counterexample` and repaired in `sqrt_two_mul_vol_add_half_le_per_compl`
  by assuming `A.Nonempty`.
-/

namespace Papers.arxiv_1202_1331

@[expose] public section

/-! ### 1. Boundary, Volume, and Perimeter on `Set ℕ` -/

/-- The discrete boundary $\partial A$ of a subset $A \subseteq \mathbb{N}$, consisting of those
$z \in A$ whose integer predecessor or successor lies outside $A$ (treating $-1 \notin A$ when
$z = 0$). -/
def boundary (A : Set ℕ) : Set ℕ :=
  {z ∈ A | z = 0 ∨ z - 1 ∉ A ∨ z + 1 ∉ A}

/-- Definitional expansion of `Papers.arxiv_1202_1331.boundary`. -/
theorem boundary_def (A : Set ℕ) :
    boundary A = {z ∈ A | z = 0 ∨ z - 1 ∉ A ∨ z + 1 ∉ A} :=
  rfl

@[simp, grind =]
theorem mem_boundary_iff {z : ℕ} {A : Set ℕ} :
    z ∈ boundary A ↔ z ∈ A ∧ (z = 0 ∨ z - 1 ∉ A ∨ z + 1 ∉ A) :=
  Iff.rfl

/-- Characterization of `boundary A` via integer shifts `z - 1` and `z + 1` outside the image
of `A` in `ℤ`. -/
theorem mem_boundary_iff_int {z : ℕ} {A : Set ℕ} :
    z ∈ boundary A ↔
      z ∈ A ∧ (¬ ((z : ℤ) - 1 ∈ ((↑) : ℕ → ℤ) '' A) ∨
        ¬ ((z : ℤ) + 1 ∈ ((↑) : ℕ → ℤ) '' A)) := by
  rw [mem_boundary_iff]
  refine and_congr_right fun _ ↦ ?_
  have hsucc : ((z : ℤ) + 1 ∈ ((↑) : ℕ → ℤ) '' A) ↔ z + 1 ∈ A := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_injective.mem_set_image
  rcases eq_or_ne z 0 with rfl | hz
  · have hneg : ¬ (((0 : ℕ) : ℤ) - 1 ∈ ((↑) : ℕ → ℤ) '' A) := by
      rintro ⟨a, -, ha⟩
      omega
    simp only [Nat.cast_zero, true_or, true_iff]
    exact Or.inl hneg
  · have hpred_cast : (z : ℤ) - 1 = ((z - 1 : ℕ) : ℤ) := by omega
    have hpred : ((z : ℤ) - 1 ∈ ((↑) : ℕ → ℤ) '' A) ↔ z - 1 ∈ A := by
      rw [hpred_cast]
      exact Nat.cast_injective.mem_set_image
    simp [hz, hpred, hsucc]

@[simp]
theorem boundary_empty : boundary ∅ = ∅ := by
  ext z
  simp

@[simp]
theorem boundary_univ : boundary Set.univ = {0} := by
  ext z
  simp

/-- The boundary of `A` is contained in `A`. -/
theorem boundary_subset (A : Set ℕ) : boundary A ⊆ A :=
  fun _ hz ↦ hz.1

/-- The volume $\mathrm{vol}(A) \in \mathbb{N}_\infty$ of $A \subseteq \mathbb{N}$, defined as
the supremum of finite subset sums $\sum_{z \in s} z$ over finite $s \subseteq A$. -/
noncomputable def vol (A : Set ℕ) : ℕ∞ :=
  ⨆ (s : Finset ℕ) (_ : (s : Set ℕ) ⊆ A), ((∑ z ∈ s, z : ℕ) : ℕ∞)

/-- Definitional expansion of `Papers.arxiv_1202_1331.vol`. -/
theorem vol_def (A : Set ℕ) :
    vol A = ⨆ (s : Finset ℕ) (_ : (s : Set ℕ) ⊆ A), ((∑ z ∈ s, z : ℕ) : ℕ∞) :=
  rfl

/-- The perimeter $\mathrm{per}(A) \in \mathbb{N}_\infty$ of $A \subseteq \mathbb{N}$, defined as
the volume of its discrete boundary $\partial A$. -/
noncomputable def per (A : Set ℕ) : ℕ∞ :=
  vol (boundary A)

/-- Definitional expansion of `Papers.arxiv_1202_1331.per`. -/
theorem per_def (A : Set ℕ) : per A = vol (boundary A) :=
  rfl

/-- Volume is monotone under set inclusion. -/
theorem vol_mono {A B : Set ℕ} (h : A ⊆ B) : vol A ≤ vol B :=
  iSup₂_le fun s hs ↦ le_iSup₂_of_le s (hs.trans h) le_rfl

/-- The volume of a coerced `Finset ℕ` equals its finite element sum. -/
theorem vol_coe_finset (s : Finset ℕ) :
    vol (s : Set ℕ) = ((∑ z ∈ s, z : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun t ht ↦ ?_
    exact Nat.cast_le.mpr (Finset.sum_le_sum_of_subset (Finset.coe_subset.mp ht))
  · exact le_iSup₂_of_le s Set.Subset.rfl le_rfl

@[simp]
theorem vol_empty : vol ∅ = 0 := by
  simpa using vol_coe_finset ∅

@[simp]
theorem per_empty : per ∅ = 0 := by
  simp [per_def]

@[simp]
theorem vol_singleton (a : ℕ) : vol {a} = (a : ℕ∞) := by
  simpa using vol_coe_finset {a}

@[simp]
theorem per_singleton (a : ℕ) : per {a} = (a : ℕ∞) := by
  have hbd : boundary ({a} : Set ℕ) = {a} := by
    ext z
    simp only [mem_boundary_iff, Set.mem_singleton_iff]
    constructor
    · exact fun hz ↦ hz.1
    · rintro rfl
      refine ⟨rfl, Or.inr (Or.inr ?_)⟩
      omega
  rw [per_def, hbd, vol_singleton]

@[simp]
theorem per_univ : per Set.univ = 0 := by
  simp [per_def]

/-- A subset of `ℕ` has finite volume if and only if it is finite. -/
theorem vol_lt_top_iff_finite {A : Set ℕ} : vol A < ⊤ ↔ A.Finite := by
  constructor
  · intro hlt
    by_contra hinf
    have hne : vol A ≠ ⊤ := hlt.ne
    set n := (vol A).toNat
    have hsub : ¬ A ⊆ (Finset.range (n + 1) : Set ℕ) :=
      fun h ↦ hinf ((Finset.finite_toSet _).subset h)
    obtain ⟨z, hzA, hznot⟩ := Set.not_subset.mp hsub
    have hzn : n + 1 ≤ z := by
      simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hznot
      exact hznot
    have hle : (z : ℕ∞) ≤ vol A := by
      simpa using vol_mono (Set.singleton_subset_iff.mpr hzA)
    rw [← ENat.natCast_toNat hne, Nat.cast_le] at hle
    omega
  · intro hfin
    rw [← hfin.coe_toFinset, vol_coe_finset]
    exact ENat.natCast_lt_top _

/-- Characterization of finite-volume equality `vol A = n` in terms of a `Finset ℕ` equal
to `A`. -/
theorem vol_eq_natCast_iff {A : Set ℕ} {n : ℕ} :
    vol A = n ↔ ∃ s : Finset ℕ, (s : Set ℕ) = A ∧ ∑ z ∈ s, z = n := by
  constructor
  · intro hvol
    have hfin : A.Finite := vol_lt_top_iff_finite.mp (by rw [hvol]; exact ENat.natCast_lt_top n)
    refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_⟩
    have hcoe : ((∑ z ∈ hfin.toFinset, z : ℕ) : ℕ∞) = (n : ℕ∞) := by
      rw [← vol_coe_finset, hfin.coe_toFinset, hvol]
    exact Nat.cast_injective hcoe
  · rintro ⟨s, rfl, rfl⟩
    exact vol_coe_finset s

/-- Every element of a set of volume `n` is at most `n`. -/
theorem mem_le_of_vol_eq {A : Set ℕ} {n z : ℕ} (hvol : vol A = n) (hz : z ∈ A) : z ≤ n := by
  have hle : (z : ℕ∞) ≤ n := by
    rw [← hvol, ← vol_singleton z]
    exact vol_mono (Set.singleton_subset_iff.mpr hz)
  exact Nat.cast_le.mp hle

/-- The perimeter of a set is at most its volume. -/
theorem per_le_vol (A : Set ℕ) : per A ≤ vol A :=
  vol_mono (boundary_subset A)

/-! ### 2. Computable Finite Boundary and Perimeter on `Finset ℕ` -/

/-- Computable boundary of a finite subset `A : Finset ℕ`. -/
def finBoundary (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun z ↦ z = 0 ∨ z - 1 ∉ A ∨ z + 1 ∉ A)

/-- Definitional expansion of `Papers.arxiv_1202_1331.finBoundary`. -/
theorem finBoundary_def (A : Finset ℕ) :
    finBoundary A = A.filter (fun z ↦ z = 0 ∨ z - 1 ∉ A ∨ z + 1 ∉ A) :=
  rfl

@[simp, grind =]
theorem mem_finBoundary {z : ℕ} {A : Finset ℕ} :
    z ∈ finBoundary A ↔ z ∈ A ∧ (z = 0 ∨ z - 1 ∉ A ∨ z + 1 ∉ A) := by
  simp [finBoundary_def]

/-- Coercion of `finBoundary A` agrees with `boundary (A : Set ℕ)`. -/
theorem coe_finBoundary (A : Finset ℕ) :
    (finBoundary A : Set ℕ) = boundary (A : Set ℕ) := by
  ext z
  simp

/-- Computable finite formula for `per (A : Set ℕ)`. -/
theorem per_coe_finset (A : Finset ℕ) :
    per (A : Set ℕ) = ((∑ z ∈ finBoundary A, z : ℕ) : ℕ∞) := by
  rw [per_def, ← coe_finBoundary, vol_coe_finset]

/-- Coerced finite-set characterization of `boundary (A : Set ℕ)ᶜ` given an upper bound `m` on
the elements of `A`. -/
theorem boundary_compl_coe_finset {A : Finset ℕ} {m : ℕ} (hm : ∀ z ∈ A, z ≤ m) :
    (((Finset.range (m + 2)).filter
      (fun z ↦ z ∉ A ∧ (z = 0 ∨ z - 1 ∈ A ∨ z + 1 ∈ A)) : Finset ℕ) : Set ℕ) =
      boundary (A : Set ℕ)ᶜ := by
  ext z
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, mem_boundary_iff,
    Set.mem_compl_iff, not_not]
  constructor
  · rintro ⟨_, hznot, hbd⟩
    exact ⟨hznot, hbd⟩
  · rintro ⟨hznot, hbd⟩
    refine ⟨?_, hznot, hbd⟩
    rcases hbd with rfl | hpred | hsucc
    · omega
    · have := hm (z - 1) hpred
      omega
    · have := hm (z + 1) hsucc
      omega

/-- Computable finite formula for `per (A : Set ℕ)ᶜ` given an upper bound `m` on `A`. -/
theorem per_compl_coe_finset {A : Finset ℕ} {m : ℕ} (hm : ∀ z ∈ A, z ≤ m) :
    per (A : Set ℕ)ᶜ =
      ((∑ z ∈ (Finset.range (m + 2)).filter
        (fun z ↦ z ∉ A ∧ (z = 0 ∨ z - 1 ∈ A ∨ z + 1 ∈ A)), z : ℕ) : ℕ∞) := by
  rw [per_def, ← boundary_compl_coe_finset hm, vol_coe_finset]

/-- The boundary of the complement of a finite subset of `ℕ` is finite. -/
theorem boundary_compl_finite_of_finite {A : Set ℕ} (hfin : A.Finite) :
    (boundary Aᶜ).Finite := by
  let s := hfin.toFinset
  let m := if h : s.Nonempty then s.max' h else 0
  have hm : ∀ z ∈ s, z ≤ m := by
    intro z hz
    have hne : s.Nonempty := ⟨z, hz⟩
    simp only [m, hne, ↓reduceDIte]
    exact Finset.le_max' s z hz
  rw [← hfin.coe_toFinset, ← boundary_compl_coe_finset hm]
  exact Finset.finite_toSet _

/-- The complement perimeter of a finite subset of `ℕ` is finite. -/
theorem per_compl_lt_top_of_finite {A : Set ℕ} (hfin : A.Finite) : per Aᶜ < ⊤ :=
  vol_lt_top_iff_finite.mpr (boundary_compl_finite_of_finite hfin)

/-! ### 3. Extremal Functions `P(n)`, `Q(n)` and Helper Infima `p(n; k)`, `q(n; k)`, `σ(n; k)` -/

/-- Predicate expressing that `A : Set ℕ` has finite integer volume equal to `n : ℤ`. -/
def volEqInt (A : Set ℕ) (n : ℤ) : Prop :=
  ∃ m : ℕ, (m : ℤ) = n ∧ vol A = m

/-- Definitional expansion of `Papers.arxiv_1202_1331.volEqInt`. -/
theorem volEqInt_def (A : Set ℕ) (n : ℤ) :
    volEqInt A n ↔ ∃ m : ℕ, (m : ℤ) = n ∧ vol A = m :=
  Iff.rfl

@[simp, grind =]
theorem volEqInt_natCast (A : Set ℕ) (n : ℕ) : volEqInt A n ↔ vol A = n := by
  constructor
  · rintro ⟨m, hm, hvol⟩
    obtain rfl : m = n := Int.ofNat.inj hm
    exact hvol
  · intro hvol
    exact ⟨n, rfl, hvol⟩

/-- No subset of `ℕ` has negative integer volume. -/
theorem not_volEqInt_of_neg {A : Set ℕ} {n : ℤ} (hn : n < 0) : ¬ volEqInt A n := by
  rintro ⟨m, hm, -⟩
  omega

/-- Minimum perimeter $P(n)$ among subsets of `ℕ` with volume `n`. -/
noncomputable def minPer (n : ℕ) : ℕ :=
  (⨅ (A : Set ℕ) (_ : vol A = n), per A).toNat

/-- Definitional expansion of `Papers.arxiv_1202_1331.minPer`. -/
theorem minPer_def (n : ℕ) :
    minPer n = (⨅ (A : Set ℕ) (_ : vol A = n), per A).toNat :=
  rfl

/-- Minimum complement perimeter $Q(n)$ among subsets of `ℕ` with volume `n`. -/
noncomputable def minComplPer (n : ℕ) : ℕ :=
  (⨅ (A : Set ℕ) (_ : vol A = n), per Aᶜ).toNat

/-- Definitional expansion of `Papers.arxiv_1202_1331.minComplPer`. -/
theorem minComplPer_def (n : ℕ) :
    minComplPer n = (⨅ (A : Set ℕ) (_ : vol A = n), per Aᶜ).toNat :=
  rfl

/-- Bounded minimum perimeter $p(n; k) \in \mathbb{N}_\infty$ over subsets of
`{0, ..., k}` with volume `n` (returning `⊤` when infeasible). -/
noncomputable def boundedMinPer (n k : ℤ) : ℕ∞ :=
  ⨅ (A : Set ℕ) (_ : ∀ z ∈ A, (z : ℤ) ≤ k) (_ : volEqInt A n), per A

/-- Definitional expansion of `Papers.arxiv_1202_1331.boundedMinPer`. -/
theorem boundedMinPer_def (n k : ℤ) :
    boundedMinPer n k =
      ⨅ (A : Set ℕ) (_ : ∀ z ∈ A, (z : ℤ) ≤ k) (_ : volEqInt A n), per A :=
  rfl

/-- Bounded minimum complement perimeter $q(n; k) \in \mathbb{N}_\infty$ over subsets of
`{0, ..., k}` with volume `n` (returning `⊤` when infeasible). -/
noncomputable def boundedMinComplPer (n k : ℤ) : ℕ∞ :=
  ⨅ (A : Set ℕ) (_ : ∀ z ∈ A, (z : ℤ) ≤ k) (_ : volEqInt A n), per Aᶜ

/-- Definitional expansion of `Papers.arxiv_1202_1331.boundedMinComplPer`. -/
theorem boundedMinComplPer_def (n k : ℤ) :
    boundedMinComplPer n k =
      ⨅ (A : Set ℕ) (_ : ∀ z ∈ A, (z : ℤ) ≤ k) (_ : volEqInt A n), per Aᶜ :=
  rfl

/-- Bounded minimum complement perimeter $\sigma(n; k) \in \mathbb{N}_\infty$ over subsets of
`{0, ..., k}` containing `k` with volume `n` (returning `⊤` when infeasible). -/
noncomputable def boundedMinComplPerMax (n k : ℤ) : ℕ∞ :=
  ⨅ (A : Set ℕ) (_ : ∀ z ∈ A, (z : ℤ) ≤ k)
    (_ : (k : ℤ) ∈ ((↑) : ℕ → ℤ) '' A) (_ : volEqInt A n), per Aᶜ

/-- Definitional expansion of `Papers.arxiv_1202_1331.boundedMinComplPerMax`. -/
theorem boundedMinComplPerMax_def (n k : ℤ) :
    boundedMinComplPerMax n k =
      ⨅ (A : Set ℕ) (_ : ∀ z ∈ A, (z : ℤ) ≤ k)
        (_ : (k : ℤ) ∈ ((↑) : ℕ → ℤ) '' A) (_ : volEqInt A n), per Aᶜ :=
  rfl

/-- Exact `ℕ∞` characterization of `minPer n`, showing the defining infimum is finite. -/
theorem natCast_minPer (n : ℕ) :
    (minPer n : ℕ∞) = ⨅ (A : Set ℕ) (_ : vol A = n), per A := by
  rw [minPer_def, ENat.natCast_toNat]
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top n) ?_
  calc
    (⨅ (A : Set ℕ) (_ : vol A = n), per A) ≤ per {n} := iInf₂_le {n} (vol_singleton n)
    _ = n := per_singleton n

/-- Exact `ℕ∞` characterization of `minComplPer n`, showing the defining infimum is finite. -/
theorem natCast_minComplPer (n : ℕ) :
    (minComplPer n : ℕ∞) = ⨅ (A : Set ℕ) (_ : vol A = n), per Aᶜ := by
  rw [minComplPer_def, ENat.natCast_toNat]
  have hlt : per ({n} : Set ℕ)ᶜ < ⊤ := per_compl_lt_top_of_finite (Set.finite_singleton n)
  exact ne_top_of_le_ne_top hlt.ne (iInf₂_le {n} (vol_singleton n))

/-- Lower-bound property of `minPer`: any set of volume `n` has perimeter at least `minPer n`. -/
theorem minPer_le_per {A : Set ℕ} {n : ℕ} (hvol : vol A = n) :
    (minPer n : ℕ∞) ≤ per A := by
  rw [natCast_minPer]
  exact iInf₂_le A hvol

/-- Attainment of `minPer`: for every `n : ℕ`, there exists a set of volume `n` and perimeter
`minPer n`. -/
theorem exists_vol_eq_per_eq (n : ℕ) :
    ∃ A : Set ℕ, vol A = n ∧ per A = minPer n := by
  have : Nonempty {A : Set ℕ // vol A = n} := ⟨⟨{n}, vol_singleton n⟩⟩
  obtain ⟨⟨A, hA⟩, hmin⟩ := ENat.exists_eq_iInf (fun A : {A : Set ℕ // vol A = n} ↦ per A.1)
  refine ⟨A, hA, le_antisymm ?_ (minPer_le_per hA)⟩
  rw [natCast_minPer]
  exact le_iInf₂ fun B hB ↦ hmin ▸ iInf_le (fun C : {C : Set ℕ // vol C = n} ↦ per C.1) ⟨B, hB⟩

/-- Lower-bound property of `minComplPer`: any set of volume `n` has complement perimeter at
least `minComplPer n`. -/
theorem minComplPer_le_per_compl {A : Set ℕ} {n : ℕ} (hvol : vol A = n) :
    (minComplPer n : ℕ∞) ≤ per Aᶜ := by
  rw [natCast_minComplPer]
  exact iInf₂_le A hvol

/-- Attainment of `minComplPer`: for every `n : ℕ`, there exists a set of volume `n` and
complement perimeter `minComplPer n`. -/
theorem exists_vol_eq_per_compl_eq (n : ℕ) :
    ∃ A : Set ℕ, vol A = n ∧ per Aᶜ = minComplPer n := by
  have : Nonempty {A : Set ℕ // vol A = n} := ⟨⟨{n}, vol_singleton n⟩⟩
  obtain ⟨⟨A, hA⟩, hmin⟩ := ENat.exists_eq_iInf (fun A : {A : Set ℕ // vol A = n} ↦ per A.1ᶜ)
  refine ⟨A, hA, le_antisymm ?_ (minComplPer_le_per_compl hA)⟩
  rw [natCast_minComplPer]
  exact le_iInf₂ fun B hB ↦
    hmin ▸ iInf_le (fun C : {C : Set ℕ // vol C = n} ↦ per C.1ᶜ) ⟨B, hB⟩

@[simp]
theorem minPer_zero : minPer 0 = 0 := by
  have hle : (minPer 0 : ℕ∞) ≤ (0 : ℕ) := by
    simpa [per_empty] using minPer_le_per vol_empty
  exact Nat.eq_zero_of_le_zero (Nat.cast_le.mp hle)

@[simp]
theorem minComplPer_zero : minComplPer 0 = 0 := by
  have hle : (minComplPer 0 : ℕ∞) ≤ (0 : ℕ) := by
    simpa [Set.compl_empty, per_univ] using minComplPer_le_per_compl vol_empty
  exact Nat.eq_zero_of_le_zero (Nat.cast_le.mp hle)

/-- `minPer n ≤ n` for all `n : ℕ`, witnessed by the singleton `{n}`. -/
theorem minPer_le_self (n : ℕ) : minPer n ≤ n := by
  have hle : (minPer n : ℕ∞) ≤ (n : ℕ) := by
    simpa [per_singleton] using minPer_le_per (vol_singleton n)
  exact Nat.cast_le.mp hle

/-- `minComplPer n ≤ 2 * n` for all `n : ℕ`, witnessed by `∅` for `n = 0` and `{n}` for
`n ≥ 1`. -/
theorem minComplPer_le_two_mul (n : ℕ) : minComplPer n ≤ 2 * n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hm : ∀ z ∈ ({n} : Finset ℕ), z ≤ n := by
      intro z hz
      rw [Finset.mem_singleton] at hz
      omega
    have hper_le : per ({n} : Set ℕ)ᶜ ≤ ((2 * n : ℕ) : ℕ∞) := by
      have hcoe : (({n} : Finset ℕ) : Set ℕ) = ({n} : Set ℕ) := Finset.coe_singleton n
      rw [← hcoe, per_compl_coe_finset hm, Nat.cast_le]
      let f := (Finset.range (n + 2)).filter
        (fun z ↦ z ∉ ({n} : Finset ℕ) ∧ (z = 0 ∨ z - 1 ∈ ({n} : Finset ℕ) ∨
          z + 1 ∈ ({n} : Finset ℕ)))
      have hsub : f ⊆ {0, n - 1, n + 1} := by
        intro z hz
        simp only [f, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hz.2.2 with rfl | hpred | hsucc
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inr (Or.inl (by omega))
      have hsum_ins : ∀ (a : ℕ) (t : Finset ℕ), ∑ x ∈ insert a t, x ≤ a + ∑ x ∈ t, x := by
        intro a t
        by_cases ha : a ∈ t
        · rw [Finset.insert_eq_of_mem ha]
          exact Nat.le_add_left _ _
        · rw [Finset.sum_insert ha]
      calc
        ∑ z ∈ f, z ≤ ∑ z ∈ ({0, n - 1, n + 1} : Finset ℕ), z :=
          Finset.sum_le_sum_of_subset hsub
        _ ≤ 0 + ((n - 1) + (n + 1)) := by
          have h1 := hsum_ins 0 {n - 1, n + 1}
          have h2 := hsum_ins (n - 1) {n + 1}
          simp only [Finset.sum_singleton] at h2
          omega
        _ = 2 * n := by omega
    have hle : (minComplPer n : ℕ∞) ≤ ((2 * n : ℕ) : ℕ∞) :=
      (minComplPer_le_per_compl (vol_singleton n)).trans hper_le
    exact Nat.cast_le.mp hle

/-- Unbounded `minPer` is at most the bounded version `boundedMinPer`. -/
theorem minPer_le_boundedMinPer (n : ℕ) (k : ℤ) :
    (minPer n : ℕ∞) ≤ boundedMinPer n k := by
  rw [natCast_minPer]
  refine le_iInf₂ fun A _ ↦ le_iInf fun hvol ↦ ?_
  exact iInf₂_le A ((volEqInt_natCast A n).mp hvol)

/-- Unbounded `minComplPer` is at most the bounded version `boundedMinComplPer`. -/
theorem minComplPer_le_boundedMinComplPer (n : ℕ) (k : ℤ) :
    (minComplPer n : ℕ∞) ≤ boundedMinComplPer n k := by
  rw [natCast_minComplPer]
  refine le_iInf₂ fun A _ ↦ le_iInf fun hvol ↦ ?_
  exact iInf₂_le A ((volEqInt_natCast A n).mp hvol)

/-- Dropping the condition `k ∈ A` decreases `boundedMinComplPerMax` to `boundedMinComplPer`. -/
theorem boundedMinComplPer_le_boundedMinComplPerMax (n k : ℤ) :
    boundedMinComplPer n k ≤ boundedMinComplPerMax n k := by
  refine le_iInf₂ fun A hle ↦ le_iInf₂ fun _ hvol ↦ ?_
  exact iInf_le_of_le A (iInf_le_of_le hle (iInf_le_of_le hvol le_rfl))

/-- For fixed `n`, `boundedMinPer n` is antitone in the upper bound `k`. -/
theorem boundedMinPer_antitone (n : ℤ) : Antitone (boundedMinPer n) := by
  intro k₁ k₂ hk
  refine le_iInf₂ fun A hle ↦ le_iInf fun hvol ↦ ?_
  exact iInf_le_of_le A (iInf_le_of_le (fun z hz ↦ (hle z hz).trans hk) (iInf_le_of_le hvol le_rfl))

/-- For fixed `n`, `boundedMinComplPer n` is antitone in the upper bound `k`. -/
theorem boundedMinComplPer_antitone (n : ℤ) : Antitone (boundedMinComplPer n) := by
  intro k₁ k₂ hk
  refine le_iInf₂ fun A hle ↦ le_iInf fun hvol ↦ ?_
  exact iInf_le_of_le A (iInf_le_of_le (fun z hz ↦ (hle z hz).trans hk) (iInf_le_of_le hvol le_rfl))

/-! ### 4. Section 3 Preliminary Results -/

private lemma finite_of_isGreatest {A : Set ℕ} {m : ℕ} (hm : IsGreatest A m) : A.Finite :=
  (Finset.finite_toSet (Finset.range (m + 1))).subset fun z hz ↦ by
    simpa [Finset.mem_range, Nat.lt_succ_iff] using hm.2 hz

/-- Fundamental isoperimetric chain for a subset `A ⊆ ℕ` with greatest element `m` (hence finite
and nonempty): $m \le \mathrm{per}(A) \le \mathrm{vol}(A) \le m(m + 1)/2$. -/
theorem max_le_per_le_vol_le_triangular {A : Set ℕ} {m : ℕ} (hm : IsGreatest A m) :
    (m : ℕ∞) ≤ per A ∧ per A ≤ vol A ∧ vol A ≤ (m * (m + 1) / 2 : ℕ) := by
  refine ⟨?_, per_le_vol A, ?_⟩
  · have hm_bd : m ∈ boundary A := by
      refine ⟨hm.1, Or.inr (Or.inr ?_)⟩
      intro hm1
      have := hm.2 hm1
      omega
    calc
      (m : ℕ∞) = vol {m} := (vol_singleton m).symm
      _ ≤ vol (boundary A) := vol_mono (Set.singleton_subset_iff.mpr hm_bd)
      _ = per A := rfl
  · have hsub : A ⊆ (Finset.range (m + 1) : Set ℕ) := fun z hz ↦ by
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hm.2 hz
    calc
      vol A ≤ vol (Finset.range (m + 1) : Set ℕ) := vol_mono hsub
      _ = ((∑ z ∈ Finset.range (m + 1), z : ℕ) : ℕ∞) := vol_coe_finset _
      _ = (m * (m + 1) / 2 : ℕ) := by
        rw [Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]

/-- For a subset `A ⊆ ℕ` with greatest element `m` (hence finite and nonempty), we have
$m + 1 \le \mathrm{per}(A^c)$. -/
theorem max_add_one_le_per_compl {A : Set ℕ} {m : ℕ} (hm : IsGreatest A m) :
    (m + 1 : ℕ∞) ≤ per Aᶜ := by
  have hm1_bd : m + 1 ∈ boundary Aᶜ := by
    refine ⟨?_, Or.inr (Or.inl ?_)⟩
    · intro hm1
      have := hm.2 hm1
      omega
    · simpa [Set.mem_compl_iff] using hm.1
  calc
    (m + 1 : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    _ = vol {m + 1} := (vol_singleton (m + 1)).symm
    _ ≤ per Aᶜ := vol_mono (Set.singleton_subset_iff.mpr hm1_bd)

/-- Equality characterization for `max_add_one_le_per_compl`: for a subset `A ⊆ ℕ` with greatest
element `m`, $\mathrm{per}(A^c) = m + 1$ holds if and only if $\{1, \dots, m\} \subseteq A$. -/
theorem max_add_one_eq_per_compl_iff {A : Set ℕ} {m : ℕ} (hm : IsGreatest A m) :
    per Aᶜ = (m + 1 : ℕ∞) ↔ Set.Icc 1 m ⊆ A := by
  have hfin : A.Finite := finite_of_isGreatest hm
  let s := hfin.toFinset
  have hs_mem : ∀ z : ℕ, z ∈ s ↔ z ∈ A := fun z ↦ hfin.mem_toFinset
  have hs_le : ∀ z ∈ s, z ≤ m := fun z hz ↦ hm.2 ((hs_mem z).mp hz)
  let B := (Finset.range (m + 2)).filter
    (fun z ↦ z ∉ s ∧ (z = 0 ∨ z - 1 ∈ s ∨ z + 1 ∈ s))
  have hper_eq : per Aᶜ = ((∑ z ∈ B, z : ℕ) : ℕ∞) := by
    rw [← hfin.coe_toFinset]
    exact per_compl_coe_finset hs_le
  have hm1_mem : m + 1 ∈ B := by
    simp only [B, Finset.mem_filter, Finset.mem_range, hs_mem]
    refine ⟨by omega, fun hm1 ↦ by have := hm.2 hm1; omega, Or.inr (Or.inl ?_)⟩
    simpa using hm.1
  constructor
  · intro hper
    rw [hper_eq, show (m + 1 : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) from by push_cast; rfl,
      Nat.cast_inj] at hper
    by_contra hnot
    rw [Set.not_subset] at hnot
    let T := (Finset.Icc 1 m).filter (fun z ↦ z ∉ s)
    have hT : T.Nonempty := by
      obtain ⟨z, hzIcc, hznot⟩ := hnot
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hzIcc, by
        simpa [hs_mem] using hznot⟩⟩
    let k := T.max' hT
    have hk_mem : k ∈ T := Finset.max'_mem T hT
    have hk_Icc : 1 ≤ k ∧ k ≤ m := Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1
    have hk_not : k ∉ s := (Finset.mem_filter.mp hk_mem).2
    have hk_lt_m : k < m := by
      rcases hk_Icc.2.eq_or_lt with hkm | hlt
      · exfalso
        apply hk_not
        rw [hkm, hs_mem]
        exact hm.1
      · exact hlt
    have hk1_mem : k + 1 ∈ s := by
      by_contra hk1_not
      have hk1_T : k + 1 ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk_lt_m⟩, hk1_not⟩
      have := Finset.le_max' T (k + 1) hk1_T
      omega
    have hk_B : k ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hk_not, Or.inr (Or.inr hk1_mem)⟩
    have hk_ne : k ≠ m + 1 := by omega
    have hsum_ge : k + (m + 1) ≤ ∑ z ∈ B, z := by
      calc
        k + (m + 1) = ∑ z ∈ ({k, m + 1} : Finset ℕ), z := by
          rw [Finset.sum_pair hk_ne]
        _ ≤ ∑ z ∈ B, z := Finset.sum_le_sum_of_subset fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
    omega
  · intro hIcc
    have hB_sub : B ⊆ {0, m + 1} := by
      intro z hz
      simp only [B, Finset.mem_filter, Finset.mem_range, hs_mem] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hneither
      push Not at hneither
      have hzIcc : z ∈ Set.Icc 1 m := ⟨by omega, by omega⟩
      exact hz.2.1 (hIcc hzIcc)
    have hsum_eq : ∑ z ∈ B, z = m + 1 := by
      have hB_erase : B.erase 0 = {m + 1} := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hz0, hzB⟩
          have := hB_sub hzB
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact this.resolve_left hz0
        · rintro rfl
          exact ⟨Nat.succ_ne_zero m, hm1_mem⟩
      by_cases h0 : 0 ∈ B
      · rw [← Finset.add_sum_erase B (fun z ↦ z) h0, hB_erase, Finset.sum_singleton, zero_add]
      · have hB_eq : B = {m + 1} := by
          rwa [← Finset.erase_eq_self.mpr h0]
        rw [hB_eq, Finset.sum_singleton]
    rw [hper_eq, hsum_eq]
    push_cast
    rfl

private lemma isGreatest_one_of_vol_eq_one {A : Set ℕ} (hvol : vol A = 1) :
    IsGreatest A 1 := by
  have hmem1 : 1 ∈ A := by
    by_contra h1
    have hsub : A ⊆ {0} := by
      intro z hz
      have hz_le := mem_le_of_vol_eq hvol hz
      have hz_ne : z ≠ 1 := fun h ↦ h1 (h ▸ hz)
      simp only [Set.mem_singleton_iff]
      omega
    have hle0 : vol A ≤ 0 := by
      simpa [vol_singleton] using vol_mono hsub
    rw [hvol] at hle0
    exact absurd hle0 (by decide)
  exact ⟨hmem1, fun z hz ↦ mem_le_of_vol_eq hvol hz⟩

@[simp]
theorem minPer_one : minPer 1 = 1 := by
  refine le_antisymm (minPer_le_self 1) ?_
  obtain ⟨A, hvol, hper⟩ := exists_vol_eq_per_eq 1
  have h1_le := (max_le_per_le_vol_le_triangular (isGreatest_one_of_vol_eq_one hvol)).1
  rw [hper, Nat.cast_le] at h1_le
  exact h1_le

@[simp]
theorem minComplPer_one : minComplPer 1 = 2 := by
  refine le_antisymm (minComplPer_le_two_mul 1) ?_
  obtain ⟨A, hvol, hper⟩ := exists_vol_eq_per_compl_eq 1
  have h2_le := max_add_one_le_per_compl (isGreatest_one_of_vol_eq_one hvol)
  rw [hper] at h2_le
  exact_mod_cast h2_le

private lemma sqrt_two_mul_sub_half_lt_quad (v : ℕ) :
    Real.sqrt (2 * (v : ℝ)) - 1 / 2 < (-1 + Real.sqrt (1 + 8 * (v : ℝ))) / 2 := by
  have hsq : Real.sqrt (8 * (v : ℝ)) = 2 * Real.sqrt (2 * (v : ℝ)) := by
    have h8 : (8 : ℝ) * (v : ℝ) = (2 : ℝ) ^ 2 * (2 * (v : ℝ)) := by ring
    rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hlt : Real.sqrt (8 * (v : ℝ)) < Real.sqrt (1 + 8 * (v : ℝ)) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  linarith

private lemma quad_le_of_two_mul_le_mul_succ {v p : ℕ} (h : 2 * v ≤ p * (p + 1)) :
    (-1 + Real.sqrt (1 + 8 * (v : ℝ))) / 2 ≤ (p : ℝ) := by
  have hreal : (2 : ℝ) * (v : ℝ) ≤ (p : ℝ) * ((p : ℝ) + 1) := by
    exact_mod_cast h
  have hsq : 1 + 8 * (v : ℝ) ≤ (2 * (p : ℝ) + 1) ^ 2 := by
    linarith [show (2 * (p : ℝ) + 1) ^ 2 = 1 + 4 * ((p : ℝ) * ((p : ℝ) + 1)) by ring]
  have hsqrt : Real.sqrt (1 + 8 * (v : ℝ)) ≤ 2 * (p : ℝ) + 1 := by
    calc
      Real.sqrt (1 + 8 * (v : ℝ)) ≤ Real.sqrt ((2 * (p : ℝ) + 1) ^ 2) :=
        Real.sqrt_le_sqrt hsq
      _ = 2 * (p : ℝ) + 1 := Real.sqrt_sq (by positivity)
  linarith

private lemma rpow_half_eq_sqrt (n : ℕ) :
    (n : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (n : ℝ) := by
  rw [← Real.sqrt_eq_rpow (n : ℝ)]

/-- Quantitative perimeter lower bound for any finite subset `A ⊆ ℕ`:
$\sqrt{2\mathrm{vol}(A)} - 1/2 \le (-1 + \sqrt{1 + 8\mathrm{vol}(A)})/2 \le \mathrm{per}(A)$. -/
theorem sqrt_two_mul_vol_sub_half_le_per {A : Set ℕ} (hfin : A.Finite) :
    Real.sqrt (2 * ((vol A).toNat : ℝ)) - 1 / 2 ≤
        (-1 + Real.sqrt (1 + 8 * ((vol A).toNat : ℝ))) / 2 ∧
      (-1 + Real.sqrt (1 + 8 * ((vol A).toNat : ℝ))) / 2 ≤ ((per A).toNat : ℝ) := by
  refine ⟨(sqrt_two_mul_sub_half_lt_quad (vol A).toNat).le, ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · let s := hfin.toFinset
    have hs_ne : s.Nonempty := hfin.toFinset_nonempty.mpr hne
    let m := s.max' hs_ne
    have hm : IsGreatest A m :=
      ⟨hfin.mem_toFinset.mp (Finset.max'_mem s hs_ne),
        fun z hz ↦ Finset.le_max' s z (hfin.mem_toFinset.mpr hz)⟩
    obtain ⟨hm_per, -, hvol_tri⟩ := max_le_per_le_vol_le_triangular hm
    have hvol_ne : vol A ≠ ⊤ := (vol_lt_top_iff_finite.mpr hfin).ne
    have hper_ne : per A ≠ ⊤ :=
      (lt_of_le_of_lt (per_le_vol A) (vol_lt_top_iff_finite.mpr hfin)).ne
    have hm_le_per : m ≤ (per A).toNat := by
      rw [← ENat.natCast_toNat hper_ne, Nat.cast_le] at hm_per
      exact hm_per
    have hvol_le_tri : (vol A).toNat ≤ m * (m + 1) / 2 := by
      rw [← ENat.natCast_toNat hvol_ne, Nat.cast_le] at hvol_tri
      exact hvol_tri
    have htwo_le : 2 * (vol A).toNat ≤ (per A).toNat * ((per A).toNat + 1) := by
      have h1 : 2 * (vol A).toNat ≤ 2 * (m * (m + 1) / 2) := Nat.mul_le_mul_left 2 hvol_le_tri
      have h2 : 2 * (m * (m + 1) / 2) ≤ m * (m + 1) := by omega
      have h3 : m * (m + 1) ≤ (per A).toNat * ((per A).toNat + 1) :=
        Nat.mul_le_mul hm_le_per (Nat.add_le_add_right hm_le_per 1)
      exact h1.trans (h2.trans h3)
    exact quad_le_of_two_mul_le_mul_succ htwo_le

/-- Quadratic lower bound $(-1 + \sqrt{1 + 8n})/2 \le P(n)$ for all `n : ℕ`. -/
theorem minPer_ge_quad (n : ℕ) :
    (-1 + Real.sqrt (1 + 8 * (n : ℝ))) / 2 ≤ (minPer n : ℝ) := by
  obtain ⟨A, hvol, hper⟩ := exists_vol_eq_per_eq n
  have hfin : A.Finite :=
    vol_lt_top_iff_finite.mp (by rw [hvol]; exact ENat.natCast_lt_top n)
  have h := (sqrt_two_mul_vol_sub_half_le_per hfin).2
  rwa [hvol, hper, ENat.toNat_natCast, ENat.toNat_natCast] at h

/-- Strict Miller et al. lower bound $\sqrt{2} n^{1/2} - 1/2 < P(n)$ for all `n ≥ 1`. -/
theorem lowerBoundForP {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) - 1 / 2 < (minPer n : ℝ) := by
  rw [rpow_half_eq_sqrt n, ← Real.sqrt_mul' 2 (Nat.cast_pos.mpr hn).le]
  exact (sqrt_two_mul_sub_half_lt_quad n).trans_le (minPer_ge_quad n)

/-- Non-strict Miller et al. lower bound $\sqrt{2} n^{1/2} - 1/2 \le P(n)$ for all `n ≥ 1`. -/
theorem lowerBoundForP_le {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) - 1 / 2 ≤ (minPer n : ℝ) :=
  (lowerBoundForP hn).le

/-- Counterexample showing the complement-perimeter lower bound fails when `A = ∅`:
`∅` is finite with `vol ∅ = 0` and `per ∅ᶜ = 0`, contradicting `(-1 + √1)/2 + 1 ≤ per ∅ᶜ`. -/
theorem lowerBoundForQ_empty_counterexample :
    (∅ : Set ℕ).Finite ∧ vol (∅ : Set ℕ) = 0 ∧ per (∅ : Set ℕ)ᶜ = 0 ∧
      ¬ ((-1 + Real.sqrt (1 + 8 * ((vol (∅ : Set ℕ)).toNat : ℝ))) / 2 + 1 ≤
        ((per (∅ : Set ℕ)ᶜ).toNat : ℝ)) := by
  refine ⟨Set.finite_empty, vol_empty, by simp, ?_⟩
  norm_num

/-- Repaired complement-perimeter lower bound for any nonempty finite subset `A ⊆ ℕ`:
$\sqrt{2\mathrm{vol}(A)} + 1/2 \le (-1 + \sqrt{1 + 8\mathrm{vol}(A)})/2 + 1$ and
$(-1 + \sqrt{1 + 8\mathrm{vol}(A)})/2 + 1 \le \mathrm{per}(A^c)$. -/
theorem sqrt_two_mul_vol_add_half_le_per_compl {A : Set ℕ}
    (hfin : A.Finite) (hne : A.Nonempty) :
    Real.sqrt (2 * ((vol A).toNat : ℝ)) + 1 / 2 ≤
        (-1 + Real.sqrt (1 + 8 * ((vol A).toNat : ℝ))) / 2 + 1 ∧
      (-1 + Real.sqrt (1 + 8 * ((vol A).toNat : ℝ))) / 2 + 1 ≤ ((per Aᶜ).toNat : ℝ) := by
  refine ⟨by linarith [sqrt_two_mul_sub_half_lt_quad (vol A).toNat], ?_⟩
  let s := hfin.toFinset
  have hs_ne : s.Nonempty := hfin.toFinset_nonempty.mpr hne
  let m := s.max' hs_ne
  have hm : IsGreatest A m :=
    ⟨hfin.mem_toFinset.mp (Finset.max'_mem s hs_ne),
      fun z hz ↦ Finset.le_max' s z (hfin.mem_toFinset.mpr hz)⟩
  have hvol_tri := (max_le_per_le_vol_le_triangular hm).2.2
  have hm1_le := max_add_one_le_per_compl hm
  have hvol_ne : vol A ≠ ⊤ := (vol_lt_top_iff_finite.mpr hfin).ne
  have hper_ne : per Aᶜ ≠ ⊤ := (per_compl_lt_top_of_finite hfin).ne
  have hvol_le_tri : (vol A).toNat ≤ m * (m + 1) / 2 := by
    rw [← ENat.natCast_toNat hvol_ne, Nat.cast_le] at hvol_tri
    exact hvol_tri
  have hm1_le_nat : m + 1 ≤ (per Aᶜ).toNat := by
    rw [← ENat.natCast_toNat hper_ne] at hm1_le
    exact_mod_cast hm1_le
  have htwo_le : 2 * (vol A).toNat ≤ m * (m + 1) := by
    have h1 : 2 * (vol A).toNat ≤ 2 * (m * (m + 1) / 2) := Nat.mul_le_mul_left 2 hvol_le_tri
    omega
  have hquad := quad_le_of_two_mul_le_mul_succ htwo_le
  have hm1_real : (m : ℝ) + 1 ≤ ((per Aᶜ).toNat : ℝ) := by
    exact_mod_cast hm1_le_nat
  linarith

/-- Quadratic lower bound $(-1 + \sqrt{1 + 8n})/2 + 1 \le Q(n)$ for all `n ≥ 1`. -/
theorem minComplPer_ge_quad {n : ℕ} (hn : 1 ≤ n) :
    (-1 + Real.sqrt (1 + 8 * (n : ℝ))) / 2 + 1 ≤ (minComplPer n : ℝ) := by
  obtain ⟨A, hvol, hper⟩ := exists_vol_eq_per_compl_eq n
  have hfin : A.Finite :=
    vol_lt_top_iff_finite.mp (by rw [hvol]; exact ENat.natCast_lt_top n)
  have hne : A.Nonempty := by
    by_contra h_emp
    rw [Set.not_nonempty_iff_eq_empty] at h_emp
    rw [h_emp, vol_empty] at hvol
    have hn0 : 0 = n := Nat.cast_injective hvol
    omega
  have h := (sqrt_two_mul_vol_add_half_le_per_compl hfin hne).2
  rwa [hvol, hper, ENat.toNat_natCast, ENat.toNat_natCast] at h

/-- Strict complement-perimeter lower bound $\sqrt{2} n^{1/2} + 1/2 < Q(n)$ for all `n ≥ 1`. -/
theorem lowerBoundForQ {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) + 1 / 2 < (minComplPer n : ℝ) := by
  rw [rpow_half_eq_sqrt n, ← Real.sqrt_mul' 2 (Nat.cast_pos.mpr hn).le]
  have hlt :
      Real.sqrt (2 * (n : ℝ)) + 1 / 2 < (-1 + Real.sqrt (1 + 8 * (n : ℝ))) / 2 + 1 := by
    linarith [sqrt_two_mul_sub_half_lt_quad n]
  exact hlt.trans_le (minComplPer_ge_quad hn)

/-- Non-strict complement-perimeter lower bound $\sqrt{2} n^{1/2} + 1/2 \le Q(n)$ for all
`n ≥ 1`. -/
theorem lowerBoundForQ_le {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) + 1 / 2 ≤ (minComplPer n : ℝ) :=
  (lowerBoundForQ hn).le

/-- Benchmark witness on `{0, 1, 2}` and `{0, 2}` illustrating both equality and strict
inequality in the preliminary complement-perimeter and triangular volume bounds. -/
theorem witness_three_isoperimetric :
    vol ({0, 1, 2} : Set ℕ) = 3 ∧
      per ({0, 1, 2} : Set ℕ) = 2 ∧
      per ({0, 1, 2} : Set ℕ)ᶜ = 3 ∧
      vol ({0, 2} : Set ℕ) = 2 ∧
      per ({0, 2} : Set ℕ) = 2 ∧
      per ({0, 2} : Set ℕ)ᶜ = 4 := by
  have hcoe1 : (({0, 1, 2} : Finset ℕ) : Set ℕ) = ({0, 1, 2} : Set ℕ) := by
    simp
  have hcoe2 : (({0, 2} : Finset ℕ) : Set ℕ) = ({0, 2} : Set ℕ) := by
    simp
  have hm1 : ∀ z ∈ ({0, 1, 2} : Finset ℕ), z ≤ 2 := by decide
  have hm2 : ∀ z ∈ ({0, 2} : Finset ℕ), z ≤ 2 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcoe1, vol_coe_finset]; decide
  · rw [← hcoe1, per_coe_finset]; decide
  · rw [← hcoe1, per_compl_coe_finset hm1]; decide
  · rw [← hcoe2, vol_coe_finset]; decide
  · rw [← hcoe2, per_coe_finset]; decide
  · rw [← hcoe2, per_compl_coe_finset hm2]; decide

end

end Papers.arxiv_1202_1331
