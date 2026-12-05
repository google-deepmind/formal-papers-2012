module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Edgar Dobriban, Dustin
   G. Mixon, William F. Sawin, "Certifying the restricted isometry property is hard",
   arXiv:1204.1580 (v2), https://arxiv.org/abs/1204.1580, DOI:
   https://doi.org/10.1109/TIT.2013.2248414. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1204_1580.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# 1-in-3-SAT to Bounded-Entry Spark Reduction (`Problem 3`)

Formalizes canonical 1-in-3-SAT (`OneInThreeClause`, `OneInThreeInstance`) and its polynomial-size
matrix embedding `oneInThreeToSpark` with entries strictly in `{-1, 0, 1}`, proving exact
equisatisfiability `oneInThreeToSpark_mem_iff` for every 1-in-3-SAT instance satisfying the
variable-to-clause amplification property `OneInThreeInstance.HasAmplification`.

## Main declarations

- `Papers.arxiv_1204_1580.yesSparkInstance`, `Papers.arxiv_1204_1580.noSparkInstance`
- `Papers.arxiv_1204_1580.OneInThreeClause`, `Papers.arxiv_1204_1580.OneInThreeInstance`
- `Papers.arxiv_1204_1580.OneInThreeInstance.HasAmplification`
- `Papers.arxiv_1204_1580.oneInThreeSparkEntry`, `Papers.arxiv_1204_1580.oneInThreeToSpark`
- `Papers.arxiv_1204_1580.oneInThreeToSpark_mem_iff`

## Source correspondence

- `rip_np_hard.tex`:
  - `\label{prob.spark}` (`Problem 3`, lines 96--106): polynomial-bit-length integer Spark
    decision problem (`boundedSparkLanguage p`, `sparkLanguage`).
-/

@[expose] public section

namespace Papers.arxiv_1204_1580

open scoped Matrix

/-! ### Section 1: Boundary Instances of Bounded-Entry Spark -/

/-- Canonical yes-instance of `boundedSparkLanguage p`: `1 × 1` zero matrix with `K = 1`. -/
def yesSparkInstance : SparkInstance where
  M := 1
  N := 1
  Ψ := Matrix.of fun _ _ ↦ 0
  K := 1

/-- Canonical no-instance of `boundedSparkLanguage p`: `1 × 1` identity matrix with `K = 1`. -/
def noSparkInstance : SparkInstance where
  M := 1
  N := 1
  Ψ := Matrix.of fun _ _ ↦ 1
  K := 1

/-- Definitional unfolding of `noSparkInstance`. -/
lemma noSparkInstance_def :
    noSparkInstance = ⟨1, 1, Matrix.of fun _ _ ↦ 1, 1⟩ := rfl

/-- `yesSparkInstance` belongs to `boundedSparkLanguage p` for every polynomial `p`. -/
theorem yesSparkInstance_mem_boundedSparkLanguage (p : Polynomial ℕ) :
    yesSparkInstance ∈ boundedSparkLanguage p := by
  rw [mem_boundedSparkLanguage_iff]
  refine ⟨⟨le_rfl, Finset.univ, by decide, ?_⟩, ?_⟩
  · rw [Fintype.not_linearIndependent_iff]
    refine ⟨fun _ ↦ 1, ?_, ⟨⟨0, by decide⟩, Finset.mem_univ _⟩, one_ne_zero⟩
    ext i
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change (1 : ℚ) * ((yesSparkInstance.Ψ.map Int.cast) i j.1) = 0
    rw [one_mul]
    rfl
  · have hmax : maxEntryAbs yesSparkInstance.Ψ = 0 := by
      rw [maxEntryAbs_def]
      simp [yesSparkInstance]
    rw [hmax]
    exact Nat.zero_le _

/-- `noSparkInstance` does not belong to `boundedSparkLanguage p` for any polynomial `p`. -/
theorem noSparkInstance_not_mem_boundedSparkLanguage (p : Polynomial ℕ) :
    noSparkInstance ∉ boundedSparkLanguage p := by
  rw [mem_boundedSparkLanguage_iff]
  rintro ⟨⟨_, S, hScard, hdep⟩, _⟩
  apply hdep
  rw [Fintype.linearIndependent_iff]
  intro g hsum j
  have hi := congr_fun hsum ⟨0, by decide⟩
  have hS : S = Finset.univ := Finset.eq_univ_of_card S (by
    change S.card = (Finset.univ : Finset (Fin 1)).card
    rw [hScard]
    decide)
  subst hS
  have hj0 : j = ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ := by
    ext
    exact Nat.lt_one_iff.mp j.1.2
  subst hj0
  have h1 : (∑ i : ↥(Finset.univ : Finset (Fin noSparkInstance.N)),
      g i • (noSparkInstance.Ψ.map Int.cast).col i.1) ⟨0, by decide⟩ =
      g ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ := by
    rw [Finset.sum_apply, Finset.sum_eq_single ⟨⟨0, by decide⟩, Finset.mem_univ _⟩]
    · change g ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ *
        ((noSparkInstance.Ψ.map Int.cast) ⟨0, by decide⟩ ⟨0, by decide⟩) =
        g ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
      simp [noSparkInstance]
    · intro b _ hb
      exfalso
      apply hb
      ext
      exact Nat.lt_one_iff.mp b.1.2
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact h1 ▸ hi

/-! ### Section 2: 1-in-3-SAT Carrier, Semantics, and Amplification Property -/

/-- A 1-in-3-SAT clause consisting of three literals `(v₁, p₁)`, `(v₂, p₂)`, `(v₃, p₃)`. -/
structure OneInThreeClause where
  /-- First variable index. -/
  v₁ : ℕ
  /-- First literal polarity (`true` = positive, `false` = negated). -/
  p₁ : Bool
  /-- Second variable index. -/
  v₂ : ℕ
  /-- Second literal polarity. -/
  p₂ : Bool
  /-- Third variable index. -/
  v₃ : ℕ
  /-- Third literal polarity. -/
  p₃ : Bool
  deriving DecidableEq

/-- Variable index of slot `s ∈ {0, 1, 2}` in `c : OneInThreeClause`. -/
def OneInThreeClause.var (c : OneInThreeClause) (s : ℕ) : ℕ :=
  if s = 0 then c.v₁ else if s = 1 then c.v₂ else c.v₃

/-- Polarity bit of slot `s ∈ {0, 1, 2}` in `c : OneInThreeClause`. -/
def OneInThreeClause.pol (c : OneInThreeClause) (s : ℕ) : Bool :=
  if s = 0 then c.p₁ else if s = 1 then c.p₂ else c.p₃

/-- Well-formedness of a 1-in-3-SAT clause over `n` variables: all three variable indices are
strictly less than `n` and pairwise distinct. -/
def OneInThreeClause.WellFormed (n : ℕ) (c : OneInThreeClause) : Prop :=
  c.v₁ < n ∧ c.v₂ < n ∧ c.v₃ < n ∧ c.v₁ ≠ c.v₂ ∧ c.v₁ ≠ c.v₃ ∧ c.v₂ ≠ c.v₃

lemma OneInThreeClause.var_lt_of_wellFormed {n : ℕ} {c : OneInThreeClause}
    (hwf : c.WellFormed n) (s : ℕ) : c.var s < n := by
  dsimp only [OneInThreeClause.var]
  split_ifs
  · exact hwf.1
  · exact hwf.2.1
  · exact hwf.2.2.1

/-- Satisfaction of a 1-in-3-SAT clause `c` under assignment `τ : ℕ → Bool`: strictly one of its
three literals evaluates to its target polarity. -/
def OneInThreeClause.Satisfies (τ : ℕ → Bool) (c : OneInThreeClause) : Prop :=
  (if τ c.v₁ = c.p₁ then (1 : ℕ) else 0) +
    (if τ c.v₂ = c.p₂ then (1 : ℕ) else 0) +
    (if τ c.v₃ = c.p₃ then (1 : ℕ) else 0) = 1

lemma OneInThreeClause.exists_unique_slot_of_satisfies {τ : ℕ → Bool} {c : OneInThreeClause}
    (hsat : c.Satisfies τ) :
    ∃ s < 3, τ (c.var s) = c.pol s ∧ ∀ s' < 3, s' ≠ s → τ (c.var s') ≠ c.pol s' := by
  dsimp only [OneInThreeClause.Satisfies] at hsat
  by_cases h1 : τ c.v₁ = c.p₁
  · have h2 : τ c.v₂ ≠ c.p₂ := by intro h; simp [h1, h] at hsat; omega
    have h3 : τ c.v₃ ≠ c.p₃ := by intro h; simp [h1, h] at hsat
    refine ⟨0, by decide, by simp [OneInThreeClause.var, OneInThreeClause.pol, h1], ?_⟩
    intro s' hs' hne
    interval_cases s'
    · exact (hne rfl).elim
    · simp [OneInThreeClause.var, OneInThreeClause.pol, h2]
    · simp [OneInThreeClause.var, OneInThreeClause.pol, h3]
  · by_cases h2 : τ c.v₂ = c.p₂
    · have h3 : τ c.v₃ ≠ c.p₃ := by intro h; simp [h1, h2, h] at hsat
      refine ⟨1, by decide, by simp [OneInThreeClause.var, OneInThreeClause.pol, h2], ?_⟩
      intro s' hs' hne
      interval_cases s'
      · simp [OneInThreeClause.var, OneInThreeClause.pol, h1]
      · exact (hne rfl).elim
      · simp [OneInThreeClause.var, OneInThreeClause.pol, h3]
    · have h3 : τ c.v₃ = c.p₃ := by
        by_contra h3'
        simp [h1, h2, h3'] at hsat
      refine ⟨2, by decide, by simp [OneInThreeClause.var, OneInThreeClause.pol, h3], ?_⟩
      intro s' hs' hne
      interval_cases s'
      · simp [OneInThreeClause.var, OneInThreeClause.pol, h1]
      · simp [OneInThreeClause.var, OneInThreeClause.pol, h2]
      · exact (hne rfl).elim

/-- A 1-in-3-SAT instance consisting of a variable count `numVars` and a list of clauses. -/
structure OneInThreeInstance where
  /-- Number of variables. -/
  numVars : ℕ
  /-- List of 1-in-3-SAT clauses. -/
  clauses : List OneInThreeClause
  deriving DecidableEq

/-- Well-formedness of `Ψ₃ : OneInThreeInstance`: at least one clause, every clause well-formed
over `Ψ₃.numVars`, and every variable `< Ψ₃.numVars` appears in at least one clause. -/
def OneInThreeInstance.IsWellFormed (Ψ₃ : OneInThreeInstance) : Prop :=
  1 ≤ Ψ₃.clauses.length ∧
  (∀ c ∈ Ψ₃.clauses, c.WellFormed Ψ₃.numVars) ∧
  (∀ v < Ψ₃.numVars, ∃ c ∈ Ψ₃.clauses, ∃ s < 3, c.var s = v)

/-- Satisfiability of `Ψ₃ : OneInThreeInstance`. -/
def OneInThreeInstance.IsSatisfiable (Ψ₃ : OneInThreeInstance) : Prop :=
  ∃ τ : ℕ → Bool, ∀ c ∈ Ψ₃.clauses, c.Satisfies τ

/-- Variable-to-clause amplification property: every rational valuation `val : ℕ → ℚ` satisfying
the homogeneous zero-signed-sum linear equation on every clause and nonzero on some variable
`v < Ψ₃.numVars` activates strictly more than half of the clauses
(`2 * activeClauses > Ψ₃.clauses.length + 1`). -/
def OneInThreeInstance.HasAmplification (Ψ₃ : OneInThreeInstance) : Prop :=
  ∀ val : ℕ → ℚ,
    (∀ c ∈ Ψ₃.clauses,
      (if c.p₁ then val c.v₁ else -val c.v₁) +
      (if c.p₂ then val c.v₂ else -val c.v₂) +
      (if c.p₃ then val c.v₃ else -val c.v₃) = 0) →
    (∃ v < Ψ₃.numVars, val v ≠ 0) →
    Ψ₃.clauses.length + 1 <
      2 * (Finset.univ.filter fun c : Fin Ψ₃.clauses.length ↦
        val (Ψ₃.clauses[c]).v₁ ≠ 0 ∨
        val (Ψ₃.clauses[c]).v₂ ≠ 0 ∨
        val (Ψ₃.clauses[c]).v₃ ≠ 0).card

/-! ### Section 3: Matrix Embedding `oneInThreeToSpark` and Equisatisfiability -/

/-- Entry `(r, col)` in `{-1, 0, 1}` of the Spark matrix constructed from `Ψ₃`. -/
def oneInThreeSparkEntry (Ψ₃ : OneInThreeInstance) (r col : ℕ) : ℤ :=
  let m := Ψ₃.clauses.length
  let wCol := 3 * m
  if r < m then
    if col = 3 * r ∨ col = 3 * r + 1 ∨ col = 3 * r + 2 ∨ col = wCol then 1 else 0
  else
    let idx := r - m
    let p1 := idx / (3 * m)
    let p2 := idx % (3 * m)
    let c1 := p1 / 3
    let s1 := p1 % 3
    let c2 := p2 / 3
    let s2 := p2 % 3
    if hc1 : c1 < m then
      if hc2 : c2 < m then
        if p1 ≠ p2 ∧ (Ψ₃.clauses[c1]'hc1).var s1 = (Ψ₃.clauses[c2]'hc2).var s2 then
          let pol1 := (Ψ₃.clauses[c1]'hc1).pol s1
          let pol2 := (Ψ₃.clauses[c2]'hc2).pol s2
          if col = p1 then if pol1 then 1 else -1
          else if col = p2 then if pol2 then -1 else 1
          else if col = wCol then (if pol1 then 0 else -1) - (if pol2 then 0 else -1)
          else 0
        else 0
      else 0
    else 0

lemma oneInThreeSparkEntry_natAbs_le_one (Ψ₃ : OneInThreeInstance) (r col : ℕ) :
    (oneInThreeSparkEntry Ψ₃ r col).natAbs ≤ 1 := by
  dsimp only [oneInThreeSparkEntry]
  split_ifs <;> decide

/-- Polynomial-size reduction from `OneInThreeInstance` to `SparkInstance` with entries in
`{-1, 0, 1}`. -/
def oneInThreeToSpark (Ψ₃ : OneInThreeInstance) : SparkInstance :=
  let m := Ψ₃.clauses.length
  if m = 0 then yesSparkInstance
  else
    ⟨m + 9 * m * m, 3 * m + 1, Matrix.of fun i j ↦ oneInThreeSparkEntry Ψ₃ i.1 j.1, m + 1⟩

lemma maxEntryAbs_oneInThreeToSpark_le_one (Ψ₃ : OneInThreeInstance) :
    maxEntryAbs (oneInThreeToSpark Ψ₃).Ψ ≤ 1 := by
  dsimp only [oneInThreeToSpark]
  by_cases hm : Ψ₃.clauses.length = 0
  · rw [ite_eq_left hm, maxEntryAbs_def]
    simp [yesSparkInstance]
  · rw [ite_eq_right hm]
    refine Finset.sup_le fun p _ ↦ ?_
    exact oneInThreeSparkEntry_natAbs_le_one Ψ₃ p.1.1 p.2.1

private theorem oneInThreeToSpark_mem_of_isSatisfiable (p : Polynomial ℕ) (Ψ₃ : OneInThreeInstance)
    (hwf : Ψ₃.IsWellFormed) (hsat : Ψ₃.IsSatisfiable) :
    oneInThreeToSpark Ψ₃ ∈ boundedSparkLanguage p := by
  obtain ⟨hm1, _, _⟩ := hwf
  have hm0 : Ψ₃.clauses.length ≠ 0 := by omega
  set m := Ψ₃.clauses.length
  set M := m + 9 * m * m
  set N := 3 * m + 1
  set K := m + 1
  have hinst : oneInThreeToSpark Ψ₃ =
      ⟨M, N, Matrix.of fun i j ↦ oneInThreeSparkEntry Ψ₃ i.1 j.1, K⟩ := by
    dsimp only [oneInThreeToSpark]
    exact ite_eq_right hm0
  have hbound : maxEntryAbs (oneInThreeToSpark Ψ₃).Ψ ≤
      2 ^ p.eval ((oneInThreeToSpark Ψ₃).M + (oneInThreeToSpark Ψ₃).N) :=
    (maxEntryAbs_oneInThreeToSpark_le_one Ψ₃).trans Nat.one_le_two_pow
  rw [mem_boundedSparkLanguage_iff]
  refine ⟨?_, hbound⟩
  rcases hsat with ⟨τ, hτ⟩
  rw [hinst, mem_sparkLanguage_iff]
  refine ⟨by dsimp [K]; omega, ?_⟩
  have hex_slot : ∀ c : Fin m, ∃ s < 3,
      τ ((Ψ₃.clauses[c.1]'c.2).var s) = (Ψ₃.clauses[c.1]'c.2).pol s ∧
      ∀ s' < 3, s' ≠ s → τ ((Ψ₃.clauses[c.1]'c.2).var s') ≠ (Ψ₃.clauses[c.1]'c.2).pol s' :=
    fun c ↦ OneInThreeClause.exists_unique_slot_of_satisfies (hτ _ (List.getElem_mem c.2))
  let sChoice : Fin m → Fin 3 := fun c ↦
    ⟨Classical.choose (hex_slot c), (Classical.choose_spec (hex_slot c)).1⟩
  have hsChoice_true : ∀ c : Fin m,
      τ ((Ψ₃.clauses[c.1]'c.2).var (sChoice c).1) = (Ψ₃.clauses[c.1]'c.2).pol (sChoice c).1 :=
    fun c ↦ (Classical.choose_spec (hex_slot c)).2.1
  have hsChoice_false : ∀ (c : Fin m) (s' : ℕ), s' < 3 → s' ≠ (sChoice c).1 →
      τ ((Ψ₃.clauses[c.1]'c.2).var s') ≠ (Ψ₃.clauses[c.1]'c.2).pol s' :=
    fun c s' hs' hne ↦ (Classical.choose_spec (hex_slot c)).2.2 s' hs' hne
  let clCol : Fin m → Fin N := fun c ↦ ⟨3 * c.1 + (sChoice c).1, by
    have := (sChoice c).2; dsimp [N]; omega⟩
  let wCol : Fin N := ⟨3 * m, by dsimp [N]; omega⟩
  let S_cl : Finset (Fin N) := Finset.univ.image clCol
  let S : Finset (Fin N) := S_cl ∪ {wCol}
  have hcl_inj : Function.Injective clCol := by
    intro c₁ c₂ h
    have hval := congrArg Fin.val h
    dsimp only [clCol] at hval
    have hs1 := (sChoice c₁).2
    have hs2 := (sChoice c₂).2
    exact Fin.ext (by omega)
  have hw_not_cl : wCol ∉ S_cl := by
    intro hw
    rcases Finset.mem_image.mp hw with ⟨c, _, heq⟩
    have hval := congrArg Fin.val heq
    dsimp only [clCol, wCol] at hval
    have hs := (sChoice c).2
    omega
  have hScard : S.card = K := by
    dsimp only [S, K]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hw_not_cl),
      Finset.card_image_of_injective _ hcl_inj, Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨S, hScard, ?_⟩
  rw [Fintype.not_linearIndependent_iff]
  let g : S → ℚ := fun j ↦ if j.1 = wCol then -1 else 1
  refine ⟨g, ?_, ⟨wCol, by simp [S]⟩, by simp [g]⟩
  ext r
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.map_apply,
    Matrix.of_apply, smul_eq_mul, Pi.zero_apply]
  rw [Finset.sum_coe_sort S fun j ↦ (if j = wCol then (-1 : ℚ) else 1) *
    (oneInThreeSparkEntry Ψ₃ r.1 j.1 : ℚ)]
  dsimp only [S]
  rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hw_not_cl), Finset.sum_singleton,
    Finset.sum_image (fun a _ b _ h ↦ hcl_inj h)]
  have hw_ite : (if wCol = wCol then (-1 : ℚ) else 1) = -1 := by simp
  have hcl_ite : ∀ c : Fin m, (if clCol c = wCol then (-1 : ℚ) else 1) = 1 := fun c ↦
    ite_eq_right fun h ↦ hw_not_cl (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, h⟩)
  simp only [hcl_ite, one_mul]
  by_cases hrm : r.1 < m
  · let rFin : Fin m := ⟨r.1, hrm⟩
    have hsum_cl : ∑ c : Fin m, (oneInThreeSparkEntry Ψ₃ r.1 (clCol c).1 : ℚ) = 1 := by
      rw [Finset.sum_eq_single rFin]
      · dsimp only [oneInThreeSparkEntry, clCol, rFin, m]
        rw [ite_eq_left hrm]
        have hs := (sChoice rFin).2
        have hcond : 3 * r.1 + (sChoice rFin).1 = 3 * r.1 ∨
            3 * r.1 + (sChoice rFin).1 = 3 * r.1 + 1 ∨
            3 * r.1 + (sChoice rFin).1 = 3 * r.1 + 2 ∨
            3 * r.1 + (sChoice rFin).1 = 3 * Ψ₃.clauses.length := by
          dsimp only [rFin, m] at hs ⊢
          omega
        rw [ite_eq_left hcond, Int.cast_one]
      · intro c _ hne
        have hne_val : c.1 ≠ r.1 := fun h ↦ hne (Fin.ext h)
        dsimp only [oneInThreeSparkEntry, clCol, m]
        rw [ite_eq_left hrm]
        have hs := (sChoice c).2
        have hcond : ¬ (3 * c.1 + (sChoice c).1 = 3 * r.1 ∨
            3 * c.1 + (sChoice c).1 = 3 * r.1 + 1 ∨
            3 * c.1 + (sChoice c).1 = 3 * r.1 + 2 ∨
            3 * c.1 + (sChoice c).1 = 3 * Ψ₃.clauses.length) := by
          dsimp only [m] at hs ⊢
          omega
        rw [ite_eq_right hcond, Int.cast_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hw_val : (oneInThreeSparkEntry Ψ₃ r.1 wCol.1 : ℚ) = 1 := by
      dsimp only [oneInThreeSparkEntry, wCol, m]
      rw [ite_eq_left hrm]
      simp
    rw [hsum_cl, hw_val]
    simp
  · have hr_ge : m ≤ r.1 := by omega
    have hr_lt : r.1 < m + 9 * m * m := r.2
    let idx := r.1 - m
    let p1 := idx / (3 * m)
    let p2 := idx % (3 * m)
    let c1 := p1 / 3
    let s1 := p1 % 3
    let c2 := p2 / 3
    let s2 := p2 % 3
    have hp1_lt : p1 < 3 * m := by
      dsimp [p1, idx]
      have h9 : 9 * m * m = (3 * m) * (3 * m) := by ring
      exact Nat.div_lt_of_lt_mul (by omega)
    have hp2_lt : p2 < 3 * m := Nat.mod_lt idx (by omega)
    have hc1_lt : c1 < m := Nat.div_lt_of_lt_mul (by omega)
    have hc2_lt : c2 < m := Nat.div_lt_of_lt_mul (by omega)
    by_cases hmatch : p1 ≠ p2 ∧
        (Ψ₃.clauses[c1]'hc1_lt).var s1 = (Ψ₃.clauses[c2]'hc2_lt).var s2
    · let c1Fin : Fin m := ⟨c1, hc1_lt⟩
      let c2Fin : Fin m := ⟨c2, hc2_lt⟩
      let pol1 := (Ψ₃.clauses[c1]'hc1_lt).pol s1
      let pol2 := (Ψ₃.clauses[c2]'hc2_lt).pol s2
      have hcol_ne : ∀ c : Fin m, c ≠ c1Fin → c ≠ c2Fin →
          (oneInThreeSparkEntry Ψ₃ r.1 (clCol c).1 : ℚ) = 0 := by
        intro c hne1 hne2
        have hvc1 : c.1 ≠ c1 := fun h ↦ hne1 (Fin.ext h)
        have hvc2 : c.1 ≠ c2 := fun h ↦ hne2 (Fin.ext h)
        have hs := (sChoice c).2
        have hne_p1 : (clCol c).1 ≠ p1 := by dsimp [clCol, c1, s1]; omega
        have hne_p2 : (clCol c).1 ≠ p2 := by dsimp [clCol, c2, s2]; omega
        have hne_w : (clCol c).1 ≠ 3 * m := by dsimp [clCol]; omega
        dsimp only [oneInThreeSparkEntry]
        rw [ite_eq_right hrm, dite_eq_left hc1_lt, dite_eq_left hc2_lt, ite_eq_left hmatch]
        rw [ite_eq_right hne_p1, ite_eq_right hne_p2, ite_eq_right hne_w, Int.cast_zero]
      have hc1_ne_c2 : c1Fin ≠ c2Fin ∨ c1Fin = c2Fin := ne_or_eq c1Fin c2Fin
      have hval_c : ∀ (c : Fin m),
          (oneInThreeSparkEntry Ψ₃ r.1 (clCol c).1 : ℚ) =
            (if (clCol c).1 = p1 then if pol1 then 1 else -1
             else if (clCol c).1 = p2 then if pol2 then -1 else 1
             else 0) := by
        intro c
        have hne_w : (clCol c).1 ≠ 3 * m := by have := (sChoice c).2; dsimp [clCol]; omega
        dsimp only [oneInThreeSparkEntry]
        rw [ite_eq_right hrm, dite_eq_left hc1_lt, dite_eq_left hc2_lt, ite_eq_left hmatch,
          ite_eq_right hne_w]
        simp only [Int.cast_ite, Int.cast_one, Int.cast_neg, Int.cast_zero,
          idx, p1, p2, c1, s1, c2, s2, pol1, pol2, m]
      have hw_val : (oneInThreeSparkEntry Ψ₃ r.1 wCol.1 : ℚ) =
          (if pol1 then 0 else -1) - (if pol2 then 0 else -1) := by
        have hne_p1 : wCol.1 ≠ p1 := by dsimp [wCol]; omega
        have hne_p2 : wCol.1 ≠ p2 := by dsimp [wCol]; omega
        dsimp only [oneInThreeSparkEntry, wCol]
        rw [ite_eq_right hrm, dite_eq_left hc1_lt, dite_eq_left hc2_lt, ite_eq_left hmatch,
          ite_eq_right hne_p1, ite_eq_right hne_p2, ite_eq_left rfl, Int.cast_sub,
          Int.cast_ite, Int.cast_ite, Int.cast_zero, Int.cast_neg, Int.cast_one]
      have htau1 : (if (clCol c1Fin).1 = p1 then (1 : ℚ) else 0) =
          if τ ((Ψ₃.clauses[c1]'hc1_lt).var s1) = pol1 then 1 else 0 := by
        by_cases hs_eq : (sChoice c1Fin).1 = s1
        · have hp_eq : (clCol c1Fin).1 = p1 := by
            change 3 * c1 + (sChoice c1Fin).1 = p1
            rw [hs_eq]
            dsimp only [c1, s1]; omega
          have ht : τ ((Ψ₃.clauses[c1]'hc1_lt).var s1) = pol1 := by
            dsimp only [pol1]; rw [← hs_eq]; exact hsChoice_true c1Fin
          simp [hp_eq, ht]
        · have hp_ne : (clCol c1Fin).1 ≠ p1 := by
            change 3 * c1 + (sChoice c1Fin).1 ≠ p1
            have hs_lt := (sChoice c1Fin).2
            dsimp only [c1, s1] at hs_eq ⊢; omega
          have hf : τ ((Ψ₃.clauses[c1]'hc1_lt).var s1) ≠ pol1 :=
            hsChoice_false c1Fin s1 (Nat.mod_lt p1 (by decide)) (Ne.symm hs_eq)
          simp [hp_ne, hf]
      have htau2 : (if (clCol c2Fin).1 = p2 then (1 : ℚ) else 0) =
          if τ ((Ψ₃.clauses[c2]'hc2_lt).var s2) = pol2 then 1 else 0 := by
        by_cases hs_eq : (sChoice c2Fin).1 = s2
        · have hp_eq : (clCol c2Fin).1 = p2 := by
            change 3 * c2 + (sChoice c2Fin).1 = p2
            rw [hs_eq]
            dsimp only [c2, s2]; omega
          have ht : τ ((Ψ₃.clauses[c2]'hc2_lt).var s2) = pol2 := by
            dsimp only [pol2]; rw [← hs_eq]; exact hsChoice_true c2Fin
          simp [hp_eq, ht]
        · have hp_ne : (clCol c2Fin).1 ≠ p2 := by
            change 3 * c2 + (sChoice c2Fin).1 ≠ p2
            have hs_lt := (sChoice c2Fin).2
            dsimp only [c2, s2] at hs_eq ⊢; omega
          have hf : τ ((Ψ₃.clauses[c2]'hc2_lt).var s2) ≠ pol2 :=
            hsChoice_false c2Fin s2 (Nat.mod_lt p2 (by decide)) (Ne.symm hs_eq)
          simp [hp_ne, hf]
      rcases hc1_ne_c2 with hne12 | heq12
      · have hsum_pair :
            ∑ c : Fin m, (oneInThreeSparkEntry Ψ₃ r.1 (clCol c).1 : ℚ) =
              (oneInThreeSparkEntry Ψ₃ r.1 (clCol c1Fin).1 : ℚ) +
              (oneInThreeSparkEntry Ψ₃ r.1 (clCol c2Fin).1 : ℚ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c1Fin),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ c2Fin⟩),
            ← add_assoc, add_eq_left]
          refine Finset.sum_eq_zero fun c hc ↦ ?_
          have h1 : c ≠ c1Fin := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          have h2 : c ≠ c2Fin := (Finset.mem_erase.mp hc).1
          exact hcol_ne c h1 h2
        have hne_c1p2 : (clCol c1Fin).1 ≠ p2 := by
          have : c1 ≠ c2 := fun h ↦ hne12 (Fin.ext h)
          dsimp [clCol, c1Fin, c2]; omega
        have hne_c2p1 : (clCol c2Fin).1 ≠ p1 := by
          have : c2 ≠ c1 := fun h ↦ hne12 (Fin.ext h.symm)
          dsimp [clCol, c2Fin, c1]; omega
        rw [hsum_pair, hval_c c1Fin, hval_c c2Fin, hw_val, ite_eq_right hne_c1p2,
          ite_eq_right hne_c2p1]
        have h1_rew : (if (clCol c1Fin).1 = p1 then if pol1 then (1 : ℚ) else -1 else 0) =
            (if pol1 then 1 else -1) * (if (clCol c1Fin).1 = p1 then 1 else 0) := by
          split_ifs <;> ring
        have h2_rew : (if (clCol c2Fin).1 = p2 then if pol2 then (-1 : ℚ) else 1 else 0) =
            (if pol2 then -1 else 1) * (if (clCol c2Fin).1 = p2 then 1 else 0) := by
          split_ifs <;> ring
        rw [h1_rew, h2_rew, htau1, htau2, hmatch.2]
        cases τ ((Ψ₃.clauses[c2]'hc2_lt).var s2) <;> cases pol1 <;> cases pol2 <;> norm_num
      · have hc12_eq : c1 = c2 := congrArg Fin.val heq12
        have hsum_single :
            ∑ c : Fin m, (oneInThreeSparkEntry Ψ₃ r.1 (clCol c).1 : ℚ) =
              (oneInThreeSparkEntry Ψ₃ r.1 (clCol c1Fin).1 : ℚ) := by
          refine Finset.sum_eq_single c1Fin (fun c _ hne ↦ ?_)
            (fun h ↦ (h (Finset.mem_univ _)).elim)
          exact hcol_ne c hne (heq12 ▸ hne)
        rw [hsum_single, hval_c c1Fin, hw_val]
        have h12_rew :
            (if (clCol c1Fin).1 = p1 then if pol1 then (1 : ℚ) else -1
             else if (clCol c1Fin).1 = p2 then if pol2 then -1 else 1
             else 0) =
            (if pol1 then 1 else -1) * (if (clCol c1Fin).1 = p1 then 1 else 0) +
            (if pol2 then -1 else 1) * (if (clCol c2Fin).1 = p2 then 1 else 0) := by
          have hne_p12 : p1 ≠ p2 := hmatch.1
          rw [show c2Fin = c1Fin from heq12.symm]
          split_ifs <;> first | exact (hne_p12 (by omega)).elim | ring
        rw [h12_rew, htau1, htau2, hmatch.2]
        cases τ ((Ψ₃.clauses[c2]'hc2_lt).var s2) <;> cases pol1 <;> cases pol2 <;> norm_num
    · have hsum_zero : ∑ c : Fin m, (oneInThreeSparkEntry Ψ₃ r.1 (clCol c).1 : ℚ) = 0 := by
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        dsimp only [oneInThreeSparkEntry]
        rw [ite_eq_right hrm, dite_eq_left hc1_lt, dite_eq_left hc2_lt, ite_eq_right hmatch]
        rfl
      have hw_zero : (oneInThreeSparkEntry Ψ₃ r.1 wCol.1 : ℚ) = 0 := by
        dsimp only [oneInThreeSparkEntry, wCol]
        rw [ite_eq_right hrm, dite_eq_left hc1_lt, dite_eq_left hc2_lt, ite_eq_right hmatch]
        rfl
      rw [hsum_zero, hw_zero]
      ring

private theorem isSatisfiable_of_mem_oneInThreeToSpark (p : Polynomial ℕ) (Ψ₃ : OneInThreeInstance)
  (hwf : Ψ₃.IsWellFormed) (hamp : Ψ₃.HasAmplification)
    (hmem : oneInThreeToSpark Ψ₃ ∈ boundedSparkLanguage p) :
    Ψ₃.IsSatisfiable := by
  obtain ⟨hm1, hwf_cl, hwf_var⟩ := hwf
  have hm0 : Ψ₃.clauses.length ≠ 0 := by omega
  set m := Ψ₃.clauses.length
  set M := m + 9 * m * m
  set N := 3 * m + 1
  set K := m + 1
  have hinst : oneInThreeToSpark Ψ₃ =
      ⟨M, N, Matrix.of fun i j ↦ oneInThreeSparkEntry Ψ₃ i.1 j.1, K⟩ := by
    dsimp only [oneInThreeToSpark]
    exact ite_eq_right hm0
  rw [mem_boundedSparkLanguage_iff] at hmem
  rcases hmem with ⟨hspark, _⟩
  rw [hinst, mem_sparkLanguage_iff] at hspark
  rcases hspark with ⟨_, S, hScard, hdep⟩
  rw [Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨g, hsum, ⟨j₀, hj₀S⟩, hg₀⟩
  let x : Fin N → ℚ := fun j ↦ if hj : j ∈ S then g ⟨j, hj⟩ else 0
  have hx_ne : ∃ j : Fin N, x j ≠ 0 := ⟨j₀, by simp [x, hj₀S, hg₀]⟩
  have hx_row : ∀ r : Fin M, ∑ j : Fin N, (oneInThreeSparkEntry Ψ₃ r.1 j.1 : ℚ) * x j = 0 := by
    intro r
    have hr := congr_fun hsum r
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.map_apply,
      Matrix.of_apply, smul_eq_mul, Pi.zero_apply] at hr
    rw [← Finset.sum_subset (Finset.subset_univ S), ← Finset.sum_attach S, ← hr]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [x]
      rw [dite_eq_left j.2, mul_comm]
    · intro j _ hjS
      simp [x, hjS]
  have hsupp_le : (Finset.univ.filter fun j : Fin N ↦ x j ≠ 0).card ≤ K := by
    calc (Finset.univ.filter fun j : Fin N ↦ x j ≠ 0).card ≤ S.card := by
          refine Finset.card_le_card fun j hj ↦ ?_
          by_contra hjS
          simp [x, hjS] at hj
      _ = K := hScard
  let wCol : Fin N := ⟨3 * m, by dsimp [N]; omega⟩
  have hcl_row : ∀ c : Fin m,
      x ⟨3 * c.1, by dsimp [N]; omega⟩ +
      x ⟨3 * c.1 + 1, by dsimp [N]; omega⟩ +
      x ⟨3 * c.1 + 2, by dsimp [N]; omega⟩ + x wCol = 0 := by
    intro c
    have hr := hx_row ⟨c.1, by dsimp [M]; omega⟩
    let j0 : Fin N := ⟨3 * c.1, by dsimp [N]; omega⟩
    let j1 : Fin N := ⟨3 * c.1 + 1, by dsimp [N]; omega⟩
    let j2 : Fin N := ⟨3 * c.1 + 2, by dsimp [N]; omega⟩
    have hsub : ({j0, j1, j2, wCol} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub] at hr
    · have h01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
      have h02 : j0 ≠ j2 := by intro h; have := congrArg Fin.val h; dsimp [j0, j2] at this; omega
      have h0w : j0 ≠ wCol := fun h ↦ by
        have := congrArg Fin.val h; dsimp [j0, wCol] at this; omega
      have h12 : j1 ≠ j2 := fun h ↦ by
        have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
      have h1w : j1 ≠ wCol := fun h ↦ by
        have := congrArg Fin.val h; dsimp [j1, wCol] at this; omega
      have h2w : j2 ≠ wCol := fun h ↦ by
        have := congrArg Fin.val h; dsimp [j2, wCol] at this; omega
      rw [Finset.sum_insert (by simp [h01, h02, h0w]),
        Finset.sum_insert (by simp [h12, h1w]),
        Finset.sum_insert (by simp [h2w]),
        Finset.sum_singleton] at hr
      have he0 : (oneInThreeSparkEntry Ψ₃ c.1 j0.1 : ℚ) = 1 := by
        dsimp only [oneInThreeSparkEntry, j0]; rw [ite_eq_left c.2]; simp
      have he1 : (oneInThreeSparkEntry Ψ₃ c.1 j1.1 : ℚ) = 1 := by
        dsimp only [oneInThreeSparkEntry, j1]; rw [ite_eq_left c.2]; simp
      have he2 : (oneInThreeSparkEntry Ψ₃ c.1 j2.1 : ℚ) = 1 := by
        dsimp only [oneInThreeSparkEntry, j2]; rw [ite_eq_left c.2]; simp
      have hew : (oneInThreeSparkEntry Ψ₃ c.1 wCol.1 : ℚ) = 1 := by
        dsimp only [oneInThreeSparkEntry, wCol, m]; rw [ite_eq_left c.2]; simp
      rw [he0, he1, he2, hew] at hr
      linarith
    · intro j _ hj_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
      have hne0 : j.1 ≠ 3 * c.1 := fun h ↦ hj_not.1 (Fin.ext h)
      have hne1 : j.1 ≠ 3 * c.1 + 1 := fun h ↦ hj_not.2.1 (Fin.ext h)
      have hne2 : j.1 ≠ 3 * c.1 + 2 := fun h ↦ hj_not.2.2.1 (Fin.ext h)
      have hnew : j.1 ≠ 3 * m := fun h ↦ hj_not.2.2.2 (Fin.ext h)
      dsimp only [oneInThreeSparkEntry]
      rw [ite_eq_left c.2]
      dsimp only [m] at hnew
      simp [hne0, hne1, hne2, hnew]
  have hcons_row : ∀ (c1 c2 : Fin m) (s1 s2 : Fin 3),
      (c1, s1) ≠ (c2, s2) →
      (Ψ₃.clauses[c1.1]'c1.2).var s1.1 = (Ψ₃.clauses[c2.1]'c2.2).var s2.1 →
      let pol1 := (Ψ₃.clauses[c1.1]'c1.2).pol s1.1
      let pol2 := (Ψ₃.clauses[c2.1]'c2.2).pol s2.1
      let j1 : Fin N := ⟨3 * c1.1 + s1.1, by have := s1.2; dsimp [N]; omega⟩
      let j2 : Fin N := ⟨3 * c2.1 + s2.1, by have := s2.2; dsimp [N]; omega⟩
      (if pol1 then x j1 else -x j1 - x wCol) = (if pol2 then x j2 else -x j2 - x wCol) := by
    intro c1 c2 s1 s2 hne_cs hvar_eq pol1 pol2 j1 j2
    let p1 := 3 * c1.1 + s1.1
    let p2 := 3 * c2.1 + s2.1
    have hp1_lt : p1 < 3 * m := by have := s1.2; dsimp [p1]; omega
    have hp2_lt : p2 < 3 * m := by have := s2.2; dsimp [p2]; omega
    have hp1_ne_p2 : p1 ≠ p2 := by
      intro h
      have hs1 := s1.2; have hs2 := s2.2
      have hc : c1 = c2 := Fin.ext (by dsimp [p1, p2] at h; omega)
      have hs : s1 = s2 := Fin.ext (by dsimp [p1, p2] at h; omega)
      exact hne_cs (Prod.ext hc hs)
    have hdiv1 : p1 / 3 = c1.1 := by have := s1.2; dsimp [p1]; omega
    have hmod1 : p1 % 3 = s1.1 := by have := s1.2; dsimp [p1]; omega
    have hdiv2 : p2 / 3 = c2.1 := by have := s2.2; dsimp [p2]; omega
    have hmod2 : p2 % 3 = s2.1 := by have := s2.2; dsimp [p2]; omega
    let idx := p1 * (3 * m) + p2
    have hidx_lt : idx < 9 * m * m := by
      have h9 : 9 * m * m = (3 * m) * (3 * m) := by ring
      have : p1 * (3 * m) + p2 < (3 * m) * (3 * m) := by nlinarith
      omega
    let r : Fin M := ⟨m + idx, by dsimp [M]; omega⟩
    have hr := hx_row r
    have hsub : ({j1, j2, wCol} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub] at hr
    · have hj12 : j1 ≠ j2 := fun h ↦ hp1_ne_p2 (congrArg Fin.val h)
      have hj1w : j1 ≠ wCol := fun h ↦ by
        have := congrArg Fin.val h; dsimp [j1, wCol] at this; omega
      have hj2w : j2 ≠ wCol := fun h ↦ by
        have := congrArg Fin.val h; dsimp [j2, wCol] at this; omega
      rw [Finset.sum_insert (by simp [hj12, hj1w]),
        Finset.sum_insert (by simp [hj2w]),
        Finset.sum_singleton] at hr
      have hr_ge : ¬ (r.1 < m) := by dsimp [r]; omega
      have hidx_eq : r.1 - m = idx := by dsimp [r]; omega
      have hp1_eq : idx / (3 * m) = p1 := by
        dsimp only [idx]
        rw [Nat.mul_comm p1 (3 * m), Nat.mul_add_div (by omega : 0 < 3 * m),
          Nat.div_eq_of_lt hp2_lt, add_zero]
      have hp2_eq : idx % (3 * m) = p2 := by
        dsimp only [idx]
        rw [Nat.mul_comm p1 (3 * m), Nat.mul_add_mod, Nat.mod_eq_of_lt hp2_lt]
      have hmatch : p1 ≠ p2 ∧
          (Ψ₃.clauses[c1.1]'c1.2).var s1.1 = (Ψ₃.clauses[c2.1]'c2.2).var s2.1 :=
        ⟨hp1_ne_p2, hvar_eq⟩
      have hc1' : c1.1 < Ψ₃.clauses.length := c1.2
      have hc2' : c2.1 < Ψ₃.clauses.length := c2.2
      have he1 : (oneInThreeSparkEntry Ψ₃ r.1 j1.1 : ℚ) = if pol1 then 1 else -1 := by
        dsimp only [oneInThreeSparkEntry]
        rw [ite_eq_right hr_ge]
        dsimp only [m] at hidx_eq hp1_eq hp2_eq
        simp only [hidx_eq, hp1_eq, hp2_eq, hdiv1, hmod1, hdiv2, hmod2,
          dite_eq_left hc1', dite_eq_left hc2', ite_eq_left hmatch,
          Int.cast_ite, Int.cast_one, Int.cast_neg, Int.cast_zero, Int.cast_sub]
        change (if p1 = p1 then (if pol1 then 1 else -1 : ℚ) else _) = _
        simp [pol1]
      have he2 : (oneInThreeSparkEntry Ψ₃ r.1 j2.1 : ℚ) = if pol2 then -1 else 1 := by
        dsimp only [oneInThreeSparkEntry]
        rw [ite_eq_right hr_ge]
        dsimp only [m] at hidx_eq hp1_eq hp2_eq
        simp only [hidx_eq, hp1_eq, hp2_eq, hdiv1, hmod1, hdiv2, hmod2,
          dite_eq_left hc1', dite_eq_left hc2', ite_eq_left hmatch,
          Int.cast_ite, Int.cast_one, Int.cast_neg, Int.cast_zero, Int.cast_sub]
        change (if p2 = p1 then _ else if p2 = p2 then (if pol2 then -1 else 1 : ℚ) else _) = _
        simp [hp1_ne_p2.symm, pol2]
      have hew : (oneInThreeSparkEntry Ψ₃ r.1 wCol.1 : ℚ) =
          (if pol1 then 0 else -1) - (if pol2 then 0 else -1) := by
        have hw1 : wCol.1 ≠ p1 := by dsimp [wCol]; omega
        have hw2 : wCol.1 ≠ p2 := by dsimp [wCol]; omega
        dsimp only [oneInThreeSparkEntry]
        rw [ite_eq_right hr_ge]
        dsimp only [m] at hidx_eq hp1_eq hp2_eq
        simp only [hidx_eq, hp1_eq, hp2_eq, hdiv1, hmod1, hdiv2, hmod2,
          dite_eq_left hc1', dite_eq_left hc2', ite_eq_left hmatch,
          Int.cast_ite, Int.cast_one, Int.cast_neg, Int.cast_zero, Int.cast_sub]
        dsimp only [wCol, m] at hw1 hw2 ⊢
        simp only [hw1, hw2, ↓reduceIte]
        rfl
      rw [he1, he2, hew] at hr
      generalize hp1 : pol1 = b1, hp2 : pol2 = b2 at hr ⊢
      cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
      · linear_combination hr
      · linear_combination hr
      · linear_combination hr
      · linear_combination hr
    · intro j _ hj_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
      have hnej1 : j.1 ≠ p1 := fun h ↦ hj_not.1 (Fin.ext h)
      have hnej2 : j.1 ≠ p2 := fun h ↦ hj_not.2.1 (Fin.ext h)
      have hnew : j.1 ≠ 3 * m := fun h ↦ hj_not.2.2 (Fin.ext h)
      have hr_ge : ¬ (r.1 < m) := by dsimp [r]; omega
      have hidx_eq : r.1 - m = idx := by dsimp [r]; omega
      have hp1_eq : idx / (3 * m) = p1 := by
        dsimp only [idx]
        rw [Nat.mul_comm p1 (3 * m), Nat.mul_add_div (by omega : 0 < 3 * m),
          Nat.div_eq_of_lt hp2_lt, add_zero]
      have hp2_eq : idx % (3 * m) = p2 := by
        dsimp only [idx]
        rw [Nat.mul_comm p1 (3 * m), Nat.mul_add_mod, Nat.mod_eq_of_lt hp2_lt]
      have hmatch : p1 ≠ p2 ∧
          (Ψ₃.clauses[c1.1]'c1.2).var s1.1 = (Ψ₃.clauses[c2.1]'c2.2).var s2.1 :=
        ⟨hp1_ne_p2, hvar_eq⟩
      have hc1' : c1.1 < Ψ₃.clauses.length := c1.2
      have hc2' : c2.1 < Ψ₃.clauses.length := c2.2
      dsimp only [oneInThreeSparkEntry]
      rw [ite_eq_right hr_ge]
      dsimp only [m] at hidx_eq hp1_eq hp2_eq hnew
      simp only [hidx_eq, hp1_eq, hp2_eq, hdiv1, hmod1, hdiv2, hmod2,
        dite_eq_left hc1', dite_eq_left hc2', ite_eq_left hmatch]
      simp [hnej1, hnej2, hnew]
  by_cases hw0 : x wCol = 0
  · -- Eliminate x wCol = 0 via amplification property
    exfalso
    let val : ℕ → ℚ := fun v ↦
      if hv : v < Ψ₃.numVars then
        let hocc := hwf_var v hv
        let c := Classical.choose hocc
        let hc := (Classical.choose_spec hocc).1
        let s := Classical.choose (Classical.choose_spec hocc).2
        let cIdx : Fin m := ⟨List.idxOf c Ψ₃.clauses, List.idxOf_lt_length_of_mem hc⟩
        let pol := (Ψ₃.clauses[cIdx.1]'cIdx.2).pol s
        let j : Fin N := ⟨3 * cIdx.1 + s, by
          have := (Classical.choose_spec (Classical.choose_spec hocc).2).1; dsimp [N]; omega⟩
        if pol then x j else -x j
      else 0
    have hval_spec : ∀ (c : Fin m) (s : Fin 3),
        let pol := (Ψ₃.clauses[c.1]'c.2).pol s.1
        let j : Fin N := ⟨3 * c.1 + s.1, by have := s.2; dsimp [N]; omega⟩
        val ((Ψ₃.clauses[c.1]'c.2).var s.1) = if pol then x j else -x j := by
      intro c s pol j
      let v := (Ψ₃.clauses[c.1]'c.2).var s.1
      have hv : v < Ψ₃.numVars :=
        OneInThreeClause.var_lt_of_wellFormed (hwf_cl _ (List.getElem_mem c.2)) s.1
      dsimp only [val]
      rw [dite_eq_left hv]
      set hocc := hwf_var v hv
      set c' := Classical.choose hocc
      set hc' := (Classical.choose_spec hocc).1
      set s' := Classical.choose (Classical.choose_spec hocc).2
      set hs' := (Classical.choose_spec (Classical.choose_spec hocc).2).1
      set hvar' := (Classical.choose_spec (Classical.choose_spec hocc).2).2
      let cIdx : Fin m := ⟨List.idxOf c' Ψ₃.clauses, List.idxOf_lt_length_of_mem hc'⟩
      let sFin' : Fin 3 := ⟨s', hs'⟩
      have hcIdx_eq : Ψ₃.clauses[cIdx.1]'cIdx.2 = c' := List.getElem_idxOf cIdx.2
      have hv_eq : (Ψ₃.clauses[cIdx.1]'cIdx.2).var sFin'.1 = v := by
        rw [hcIdx_eq]; exact hvar'
      by_cases hcs : (cIdx, sFin') = (c, s)
      · have hc_eq : List.idxOf (Classical.choose hocc) Ψ₃.clauses = c.1 :=
          congrArg (fun p : Fin m × Fin 3 ↦ p.1.1) hcs
        have hs_eq : Classical.choose (Classical.choose_spec hocc).2 = s.1 :=
          congrArg (fun p : Fin m × Fin 3 ↦ p.2.1) hcs
        simp only [hc_eq, hs_eq, j, pol]
      · have hrow := hcons_row cIdx c sFin' s hcs hv_eq
        simp only [hw0, sub_zero] at hrow
        exact hrow
    have hex_v : ∃ v < Ψ₃.numVars, val v ≠ 0 := by
      rcases hx_ne with ⟨j, hj⟩
      have hj_lt : j.1 < 3 * m := by
        have : j.1 ≠ 3 * m := fun h ↦ hj (by
          have hjw : j = wCol := Fin.ext h
          rw [hjw]; exact hw0)
        have := j.2; dsimp [N] at this; omega
      let c : Fin m := ⟨j.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩
      let s : Fin 3 := ⟨j.1 % 3, Nat.mod_lt j.1 (by decide)⟩
      let v := (Ψ₃.clauses[c.1]'c.2).var s.1
      refine ⟨v, OneInThreeClause.var_lt_of_wellFormed (hwf_cl _ (List.getElem_mem c.2)) s.1, ?_⟩
      have hvs := hval_spec c s
      have hj_eq : (⟨3 * c.1 + s.1, by have := s.2; dsimp [N]; omega⟩ : Fin N) = j := by
        ext; dsimp [c, s]; omega
      rw [hj_eq] at hvs
      rw [hvs]
      split_ifs <;> simp [hj]
    have hval_zero_sum : ∀ cl ∈ Ψ₃.clauses,
        (if cl.p₁ then val cl.v₁ else -val cl.v₁) +
        (if cl.p₂ then val cl.v₂ else -val cl.v₂) +
        (if cl.p₃ then val cl.v₃ else -val cl.v₃) = 0 := by
      intro cl hcl
      let c : Fin m := ⟨List.idxOf cl Ψ₃.clauses, List.idxOf_lt_length_of_mem hcl⟩
      have hc_eq : Ψ₃.clauses[c.1]'c.2 = cl := List.getElem_idxOf c.2
      have hv0 := hval_spec c ⟨0, by decide⟩
      have hv1 := hval_spec c ⟨1, by decide⟩
      have hv2 := hval_spec c ⟨2, by decide⟩
      simp only [OneInThreeClause.var, OneInThreeClause.pol, ↓reduceIte,
        Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, hc_eq] at hv0 hv1 hv2
      have hr := hcl_row c
      rw [hw0, add_zero] at hr
      rw [hv0, hv1, hv2]
      cases cl.p₁ <;> cases cl.p₂ <;> cases cl.p₃ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> linarith
    have hamp_lt := hamp val hval_zero_sum hex_v
    let activeCl : Finset (Fin m) := Finset.univ.filter fun c : Fin m ↦
      val (Ψ₃.clauses[c]).v₁ ≠ 0 ∨
      val (Ψ₃.clauses[c]).v₂ ≠ 0 ∨
      val (Ψ₃.clauses[c]).v₃ ≠ 0
    have hcard_le : 2 * activeCl.card ≤
        (Finset.univ.filter fun j : Fin N ↦ x j ≠ 0).card := by
      let suppX := Finset.univ.filter fun j : Fin N ↦ x j ≠ 0
      have hdisj_part : activeCl.biUnion (fun c : Fin m ↦
          suppX.filter fun j : Fin N ↦ j.1 / 3 = c.1) ⊆ suppX := by
        intro j hj
        rcases Finset.mem_biUnion.mp hj with ⟨c, _, hjc⟩
        exact (Finset.mem_filter.mp hjc).1
      calc 2 * activeCl.card = ∑ _c ∈ activeCl, 2 := by simp [mul_comm]
        _ ≤ ∑ c ∈ activeCl, (suppX.filter fun j : Fin N ↦ j.1 / 3 = c.1).card := by
            refine Finset.sum_le_sum fun c hc ↦ ?_
            have hact := (Finset.mem_filter.mp hc).2
            let j0 : Fin N := ⟨3 * c.1, by dsimp [N]; omega⟩
            let j1 : Fin N := ⟨3 * c.1 + 1, by dsimp [N]; omega⟩
            let j2 : Fin N := ⟨3 * c.1 + 2, by dsimp [N]; omega⟩
            have hsum0 : x j0 + x j1 + x j2 = 0 := by
              have hr := hcl_row c; rw [hw0, add_zero] at hr; exact hr
            have hex_nz : x j0 ≠ 0 ∨ x j1 ≠ 0 ∨ x j2 ≠ 0 := by
              have hv0 := hval_spec c ⟨0, by decide⟩
              have hv1 := hval_spec c ⟨1, by decide⟩
              have hv2 := hval_spec c ⟨2, by decide⟩
              simp only [OneInThreeClause.var, OneInThreeClause.pol, ↓reduceIte,
                Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide,
                show (2 : ℕ) ≠ 1 by decide] at hv0 hv1 hv2
              have hact' : val (Ψ₃.clauses[c.1]'c.2).v₁ ≠ 0 ∨
                  val (Ψ₃.clauses[c.1]'c.2).v₂ ≠ 0 ∨
                  val (Ψ₃.clauses[c.1]'c.2).v₃ ≠ 0 := hact
              rcases hact' with h | h | h
              · left; rw [hv0] at h; split_ifs at h <;> simp_all [j0]
              · right; left; rw [hv1] at h; split_ifs at h <;> simp_all [j1]
              · right; right; rw [hv2] at h; split_ifs at h <;> simp_all [j2]
            have htwo : (x j0 ≠ 0 ∧ x j1 ≠ 0) ∨ (x j0 ≠ 0 ∧ x j2 ≠ 0) ∨
                (x j1 ≠ 0 ∧ x j2 ≠ 0) := by
              by_cases h0 : x j0 = 0
              · rcases hex_nz with h | h | h
                · exact (h h0).elim
                · right; right; refine ⟨h, fun h2 ↦ h (by linarith)⟩
                · right; right; refine ⟨fun h1 ↦ h (by linarith), h⟩
              · by_cases h1 : x j1 = 0
                · right; left; refine ⟨h0, fun h2 ↦ h0 (by linarith)⟩
                · left; exact ⟨h0, h1⟩
            have hsub2 : ∀ a b : Fin N, a ≠ b → a.1 / 3 = c.1 → b.1 / 3 = c.1 →
                x a ≠ 0 → x b ≠ 0 →
                2 ≤ (suppX.filter fun j : Fin N ↦ j.1 / 3 = c.1).card := by
              intro a b hab hadiv hbdiv ha hb
              have hsub_ab : ({a, b} : Finset (Fin N)) ⊆
                  suppX.filter fun j : Fin N ↦ j.1 / 3 = c.1 := by
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hadiv⟩
                · rcases Finset.mem_singleton.mp hz' with rfl
                  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, hbdiv⟩
              calc 2 = ({a, b} : Finset (Fin N)).card := (Finset.card_pair hab).symm
                _ ≤ _ := Finset.card_le_card hsub_ab
            rcases htwo with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
            · exact hsub2 j0 j1
                (fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega)
                (by dsimp [j0]; omega) (by dsimp [j1]; omega) h0 h1
            · exact hsub2 j0 j2
                (fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j2] at this; omega)
                (by dsimp [j0]; omega) (by dsimp [j2]; omega) h0 h2
            · exact hsub2 j1 j2
                (fun h ↦ by have := congrArg Fin.val h; dsimp [j1, j2] at this; omega)
                (by dsimp [j1]; omega) (by dsimp [j2]; omega) h1 h2
        _ = (activeCl.biUnion (fun c : Fin m ↦
              suppX.filter fun j : Fin N ↦ j.1 / 3 = c.1)).card := by
            rw [Finset.card_biUnion]
            intro c₁ _ c₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro j hj₁ hj₂
            have hd1 := (Finset.mem_filter.mp hj₁).2
            have hd2 := (Finset.mem_filter.mp hj₂).2
            exact hne (Fin.ext (hd1.symm.trans hd2))
        _ ≤ suppX.card := Finset.card_le_card hdisj_part
    have hsupp_le' : (Finset.univ.filter fun j : Fin N ↦ x j ≠ 0).card ≤ m + 1 := hsupp_le
    dsimp only [activeCl] at hcard_le
    dsimp only [m] at hamp_lt hcard_le hsupp_le'
    omega
  · -- Case x wCol ≠ 0: normalize x wCol = -1 and extract valid 1-in-3-SAT assignment
    let α : ℚ := -1 / x wCol
    have hα : α ≠ 0 := div_ne_zero (by norm_num) hw0
    let y : Fin N → ℚ := fun j ↦ α * x j
    have hyw : y wCol = -1 := by dsimp [y, α]; field_simp [hw0]
    have hcl_y : ∀ c : Fin m,
        y ⟨3 * c.1, by dsimp [N]; omega⟩ +
        y ⟨3 * c.1 + 1, by dsimp [N]; omega⟩ +
        y ⟨3 * c.1 + 2, by dsimp [N]; omega⟩ = 1 := by
      intro c
      have hr := hcl_row c
      have hyr : y ⟨3 * c.1, by dsimp [N]; omega⟩ +
          y ⟨3 * c.1 + 1, by dsimp [N]; omega⟩ +
          y ⟨3 * c.1 + 2, by dsimp [N]; omega⟩ + y wCol = 0 := by
        dsimp [y]; linear_combination α * hr
      linarith
    have hsupp_y : (Finset.univ.filter fun j : Fin N ↦ y j ≠ 0).card ≤ m + 1 := by
      have heq : (Finset.univ.filter fun j : Fin N ↦ y j ≠ 0) =
          Finset.univ.filter fun j : Fin N ↦ x j ≠ 0 := by
        ext j; simp [y, hα]
      rw [heq]; exact hsupp_le
    have hexact_one : ∀ c : Fin m,
        ∃ s : Fin 3,
          y ⟨3 * c.1 + s.1, by have := s.2; dsimp [N]; omega⟩ = 1 ∧
          ∀ s' : Fin 3, s' ≠ s →
            y ⟨3 * c.1 + s'.1, by have := s'.2; dsimp [N]; omega⟩ = 0 := by
      let suppY := Finset.univ.filter fun j : Fin N ↦ y j ≠ 0
      have hw_mem : wCol ∈ suppY := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hyw]⟩
      have heach_nz : ∀ c : Fin m,
          1 ≤ (suppY.filter fun j : Fin N ↦ j.1 / 3 = c.1).card := by
        intro c
        let j0 : Fin N := ⟨3 * c.1, by dsimp [N]; omega⟩
        let j1 : Fin N := ⟨3 * c.1 + 1, by dsimp [N]; omega⟩
        let j2 : Fin N := ⟨3 * c.1 + 2, by dsimp [N]; omega⟩
        have hr := hcl_y c
        have hex : j0 ∈ suppY ∨ j1 ∈ suppY ∨ j2 ∈ suppY := by
          by_contra hnone
          simp only [suppY, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            not_or, not_not] at hnone
          linarith
        rcases hex with h | h | h
        · exact Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨h, by dsimp [j0]; omega⟩⟩
        · exact Finset.card_pos.mpr ⟨j1, Finset.mem_filter.mpr ⟨h, by dsimp [j1]; omega⟩⟩
        · exact Finset.card_pos.mpr ⟨j2, Finset.mem_filter.mpr ⟨h, by dsimp [j2]; omega⟩⟩
      have heach_eq_one : ∀ c : Fin m,
          (suppY.filter fun j : Fin N ↦ j.1 / 3 = c.1).card = 1 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨c₀, hne1⟩ := hnot
        have hge2 : 2 ≤ (suppY.filter fun j : Fin N ↦ j.1 / 3 = c₀.1).card := by
          have := heach_nz c₀; omega
        have hdisj_sub : insert wCol (Finset.univ.biUnion fun c : Fin m ↦
            suppY.filter fun j : Fin N ↦ j.1 / 3 = c.1) ⊆ suppY := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact hw_mem
          · rcases Finset.mem_biUnion.mp hj' with ⟨c, _, hjc⟩
            exact (Finset.mem_filter.mp hjc).1
        have hw_not_in : wCol ∉ Finset.univ.biUnion fun c : Fin m ↦
            suppY.filter fun j : Fin N ↦ j.1 / 3 = c.1 := by
          intro hw
          rcases Finset.mem_biUnion.mp hw with ⟨c, _, hjc⟩
          have hd := (Finset.mem_filter.mp hjc).2
          dsimp [wCol] at hd; omega
        have hsum_ge : m + 1 ≤ ∑ c : Fin m,
            (suppY.filter fun j : Fin N ↦ j.1 / 3 = c.1).card := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
          have hrest : m - 1 ≤ ∑ c ∈ Finset.univ.erase c₀,
              (suppY.filter fun j : Fin N ↦ j.1 / 3 = c.1).card := by
            calc m - 1 = ∑ _c ∈ Finset.univ.erase c₀, 1 := by
                  simp [Finset.card_erase_of_mem (Finset.mem_univ c₀)]
              _ ≤ _ := Finset.sum_le_sum fun c _ ↦ heach_nz c
          omega
        have htotal : m + 2 ≤ suppY.card := by
          calc m + 2 ≤ 1 + ∑ c : Fin m,
                (suppY.filter fun j : Fin N ↦ j.1 / 3 = c.1).card := by omega
            _ = (insert wCol (Finset.univ.biUnion fun c : Fin m ↦
                  suppY.filter fun j : Fin N ↦ j.1 / 3 = c.1)).card := by
                rw [Finset.card_insert_of_notMem hw_not_in, Nat.add_comm 1]
                congr 1
                refine (Finset.card_biUnion fun c₁ _ c₂ _ hne ↦ ?_).symm
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro z hz₁ hz₂
                have hd1 := (Finset.mem_filter.mp hz₁).2
                have hd2 := (Finset.mem_filter.mp hz₂).2
                exact hne (Fin.ext (hd1.symm.trans hd2))
            _ ≤ suppY.card := Finset.card_le_card hdisj_sub
        have hsupp_y' : suppY.card ≤ m + 1 := hsupp_y
        omega
      intro c
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (heach_eq_one c)
      have hj_mem : j ∈ suppY.filter fun z : Fin N ↦ z.1 / 3 = c.1 := by rw [hj]; simp
      have hd := (Finset.mem_filter.mp hj_mem).2
      let s : Fin 3 := ⟨j.1 % 3, Nat.mod_lt j.1 (by decide)⟩
      have hs_other : ∀ s' : Fin 3, s' ≠ s →
          y ⟨3 * c.1 + s'.1, by have := s'.2; dsimp [N]; omega⟩ = 0 := by
        intro s' hne
        let j' : Fin N := ⟨3 * c.1 + s'.1, by have := s'.2; dsimp [N]; omega⟩
        by_contra hnz
        have hj'_mem : j' ∈ suppY.filter fun z : Fin N ↦ z.1 / 3 = c.1 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩, ?_⟩
          have := s'.2; dsimp [j']; omega
        rw [hj, Finset.mem_singleton] at hj'_mem
        have hval := congrArg Fin.val hj'_mem
        have hs'_lt := s'.2
        have hdj : j.1 / 3 = c.1 := hd
        have hs_val : s.1 = j.1 % 3 := rfl
        have hdivmod : j.1 = 3 * (j.1 / 3) + j.1 % 3 := (Nat.div_add_mod j.1 3).symm
        dsimp [j'] at hval
        exact hne (Fin.ext (by omega))
      refine ⟨s, ?_, hs_other⟩
      have hr := hcl_y c
      have hj_eq : (⟨3 * c.1 + s.1, by have := s.2; dsimp [N]; omega⟩ : Fin N) = j := by
        ext; dsimp [s]; omega
      rw [hj_eq]
      have hs_cases : s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2 := by
        have := s.2; omega
      rcases hs_cases with hs0 | hs1 | hs2
      · have h1 := hs_other ⟨1, by decide⟩
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        have h2 := hs_other ⟨2, by decide⟩
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        have h0_eq : (⟨3 * c.1, by dsimp [N]; omega⟩ : Fin N) = j := by
          rw [← hj_eq]; ext; dsimp; omega
        rw [h0_eq] at hr
        linarith
      · have h0 : y ⟨3 * c.1, by dsimp [N]; omega⟩ = 0 :=
          hs_other ⟨0, by decide⟩
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        have h2 : y ⟨3 * c.1 + 2, by dsimp [N]; omega⟩ = 0 :=
          hs_other ⟨2, by decide⟩
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        have h1_eq : (⟨3 * c.1 + 1, by dsimp [N]; omega⟩ : Fin N) = j := by
          rw [← hj_eq]; ext; dsimp; omega
        rw [h1_eq] at hr
        linarith
      · have h0 : y ⟨3 * c.1, by dsimp [N]; omega⟩ = 0 :=
          hs_other ⟨0, by decide⟩
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        have h1 : y ⟨3 * c.1 + 1, by dsimp [N]; omega⟩ = 0 :=
          hs_other ⟨1, by decide⟩
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        have h2_eq : (⟨3 * c.1 + 2, by dsimp [N]; omega⟩ : Fin N) = j := by
          rw [← hj_eq]; ext; dsimp; omega
        rw [h2_eq] at hr
        linarith
    let τ : ℕ → Bool := fun v ↦
      if hv : v < Ψ₃.numVars then
        let hocc := hwf_var v hv
        let c := Classical.choose hocc
        let hc := (Classical.choose_spec hocc).1
        let s := Classical.choose (Classical.choose_spec hocc).2
        let hs := (Classical.choose_spec (Classical.choose_spec hocc).2).1
        let cIdx : Fin m := ⟨List.idxOf c Ψ₃.clauses, List.idxOf_lt_length_of_mem hc⟩
        let pol := (Ψ₃.clauses[cIdx.1]'cIdx.2).pol s
        let j : Fin N := ⟨3 * cIdx.1 + s, by dsimp [N]; omega⟩
        decide ((if pol then y j else -y j - y wCol) = 1)
      else false
    have hτ_lit : ∀ (c : Fin m) (s : Fin 3),
        let pol := (Ψ₃.clauses[c.1]'c.2).pol s.1
        let j : Fin N := ⟨3 * c.1 + s.1, by have := s.2; dsimp [N]; omega⟩
        (τ ((Ψ₃.clauses[c.1]'c.2).var s.1) = pol) ↔ y j = 1 := by
      intro c s pol j
      let v := (Ψ₃.clauses[c.1]'c.2).var s.1
      have hv : v < Ψ₃.numVars :=
        OneInThreeClause.var_lt_of_wellFormed (hwf_cl _ (List.getElem_mem c.2)) s.1
      dsimp only [τ]
      rw [dite_eq_left hv]
      set hocc := hwf_var v hv
      set c' := Classical.choose hocc
      set hc' := (Classical.choose_spec hocc).1
      set s' := Classical.choose (Classical.choose_spec hocc).2
      set hs' := (Classical.choose_spec (Classical.choose_spec hocc).2).1
      set hvar' := (Classical.choose_spec (Classical.choose_spec hocc).2).2
      let cIdx : Fin m := ⟨List.idxOf c' Ψ₃.clauses, List.idxOf_lt_length_of_mem hc'⟩
      let sFin' : Fin 3 := ⟨s', hs'⟩
      have hcIdx_eq : Ψ₃.clauses[cIdx.1]'cIdx.2 = c' := List.getElem_idxOf cIdx.2
      have hv_eq : (Ψ₃.clauses[cIdx.1]'cIdx.2).var sFin'.1 = v := by
        rw [hcIdx_eq]; exact hvar'
      have h_agree : (if (Ψ₃.clauses[cIdx.1]'cIdx.2).pol sFin'.1 then
            y ⟨3 * cIdx.1 + sFin'.1, by dsimp [N]; omega⟩
          else -y ⟨3 * cIdx.1 + sFin'.1, by dsimp [N]; omega⟩ - y wCol) =
          (if pol then y j else -y j - y wCol) := by
        by_cases hcs : (cIdx, sFin') = (c, s)
        · have hc_eq : cIdx.1 = c.1 := congrArg (fun p : Fin m × Fin 3 ↦ p.1.1) hcs
          have hs_eq : sFin'.1 = s.1 := congrArg (fun p : Fin m × Fin 3 ↦ p.2.1) hcs
          simp only [hc_eq, hs_eq, j, pol]
        · have hrow := hcons_row cIdx c sFin' s hcs hv_eq
          dsimp only at hrow
          dsimp only [y]
          rw [← mul_neg, ← mul_sub, ← mul_neg, ← mul_sub]
          split_ifs at hrow ⊢ <;> exact congrArg (α * ·) hrow
      rw [h_agree, hyw]
      obtain ⟨s₀, hs₀_one, hs₀_zero⟩ := hexact_one c
      have hy_bin : y j = 1 ∨ y j = 0 := by
        by_cases hss₀ : s = s₀
        · left
          have hjeq : j = ⟨3 * c.1 + s₀.1, by have := s₀.2; dsimp [N]; omega⟩ := by
            ext; simp [j, hss₀]
          rw [hjeq]; exact hs₀_one
        · right; exact hs₀_zero s hss₀
      rcases hy_bin with hy1 | hy0
      · rw [hy1]; cases pol <;> norm_num
      · rw [hy0]; cases pol <;> norm_num
    refine ⟨τ, fun cl hcl ↦ ?_⟩
    let c : Fin m := ⟨List.idxOf cl Ψ₃.clauses, List.idxOf_lt_length_of_mem hcl⟩
    have hc_eq : Ψ₃.clauses[c.1]'c.2 = cl := List.getElem_idxOf c.2
    obtain ⟨s₀, hs₀_one, hs₀_zero⟩ := hexact_one c
    have h0 := (hτ_lit c ⟨0, by decide⟩).mpr
    have h1 := (hτ_lit c ⟨1, by decide⟩).mpr
    have h2 := (hτ_lit c ⟨2, by decide⟩).mpr
    have h0' : (τ cl.v₁ = cl.p₁) ↔ s₀.1 = 0 := by
      refine ⟨fun ht ↦ ?_, fun heq ↦ ?_⟩
      · by_contra hne
        have hne' : (⟨0, by decide⟩ : Fin 3) ≠ s₀ := fun h ↦ hne (congrArg Fin.val h).symm
        have hzero := hs₀_zero ⟨0, by decide⟩ hne'
        have hone := ((hτ_lit c ⟨0, by decide⟩).mp
          (by simpa [hc_eq, OneInThreeClause.var, OneInThreeClause.pol] using ht))
        rw [hzero] at hone; norm_num at hone
      · have hone : y ⟨3 * c.1 + 0, by dsimp [N]; omega⟩ = 1 := by
          have : (⟨3 * c.1 + 0, by dsimp [N]; omega⟩ : Fin N) =
              ⟨3 * c.1 + s₀.1, by have := s₀.2; dsimp [N]; omega⟩ := by
            ext; dsimp; omega
          rw [this]; exact hs₀_one
        simpa [hc_eq, OneInThreeClause.var, OneInThreeClause.pol] using h0 hone
    have h1' : (τ cl.v₂ = cl.p₂) ↔ s₀.1 = 1 := by
      refine ⟨fun ht ↦ ?_, fun heq ↦ ?_⟩
      · by_contra hne
        have hne' : (⟨1, by decide⟩ : Fin 3) ≠ s₀ := fun h ↦ hne (congrArg Fin.val h).symm
        have hzero := hs₀_zero ⟨1, by decide⟩ hne'
        have hone := ((hτ_lit c ⟨1, by decide⟩).mp
          (by simpa [hc_eq, OneInThreeClause.var, OneInThreeClause.pol] using ht))
        rw [hzero] at hone; norm_num at hone
      · have hone : y ⟨3 * c.1 + 1, by dsimp [N]; omega⟩ = 1 := by
          have : (⟨3 * c.1 + 1, by dsimp [N]; omega⟩ : Fin N) =
              ⟨3 * c.1 + s₀.1, by have := s₀.2; dsimp [N]; omega⟩ := by
            ext; dsimp; omega
          rw [this]; exact hs₀_one
        simpa [hc_eq, OneInThreeClause.var, OneInThreeClause.pol] using h1 hone
    have h2' : (τ cl.v₃ = cl.p₃) ↔ s₀.1 = 2 := by
      refine ⟨fun ht ↦ ?_, fun heq ↦ ?_⟩
      · by_contra hne
        have hne' : (⟨2, by decide⟩ : Fin 3) ≠ s₀ := fun h ↦ hne (congrArg Fin.val h).symm
        have hzero := hs₀_zero ⟨2, by decide⟩ hne'
        have hone := ((hτ_lit c ⟨2, by decide⟩).mp
          (by simpa [hc_eq, OneInThreeClause.var, OneInThreeClause.pol] using ht))
        rw [hzero] at hone; norm_num at hone
      · have hone : y ⟨3 * c.1 + 2, by dsimp [N]; omega⟩ = 1 := by
          have : (⟨3 * c.1 + 2, by dsimp [N]; omega⟩ : Fin N) =
              ⟨3 * c.1 + s₀.1, by have := s₀.2; dsimp [N]; omega⟩ := by
            ext; dsimp; omega
          rw [this]; exact hs₀_one
        simpa [hc_eq, OneInThreeClause.var, OneInThreeClause.pol] using h2 hone
    have hsat_of_slots : ∀ (s₀ : Fin 3),
        ((τ cl.v₁ = cl.p₁) ↔ s₀.1 = 0) →
        ((τ cl.v₂ = cl.p₂) ↔ s₀.1 = 1) →
        ((τ cl.v₃ = cl.p₃) ↔ s₀.1 = 2) →
        cl.Satisfies τ := by
      intro s₀ h0'' h1'' h2''
      dsimp only [OneInThreeClause.Satisfies]
      rcases s₀ with ⟨_ | _ | _ | _, hs₀⟩
      · simp [h0'', h1'', h2'']
      · simp [h0'', h1'', h2'']
      · simp [h0'', h1'', h2'']
      · omega
    exact hsat_of_slots s₀ h0' h1' h2'

/-- Exact equisatisfiability `Ψ₃.IsSatisfiable ↔ oneInThreeToSpark Ψ₃ ∈ boundedSparkLanguage p`
for every well-formed amplified `OneInThreeInstance` and every polynomial `p : Polynomial ℕ`. -/
theorem oneInThreeToSpark_mem_iff (p : Polynomial ℕ) (Ψ₃ : OneInThreeInstance)
    (hwf : Ψ₃.IsWellFormed) (hamp : Ψ₃.HasAmplification) :
    Ψ₃.IsSatisfiable ↔ oneInThreeToSpark Ψ₃ ∈ boundedSparkLanguage p :=
  ⟨oneInThreeToSpark_mem_of_isSatisfiable p Ψ₃ hwf,
   isSatisfiable_of_mem_oneInThreeToSpark p Ψ₃ hwf hamp⟩

end Papers.arxiv_1204_1580
