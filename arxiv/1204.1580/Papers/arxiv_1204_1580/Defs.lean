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

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

/-!
# Restricted Isometry Property, Matrix Spark Decision Problems, and Binary Encodings

Formalizes the foundational definitions and decision problems of Bandeira, Dobriban, Mixon, and
Sawin, *Certifying the Restricted Isometry Property is Hard* (`arXiv:1204.1580v2`):

- **Definition 1**: `HasPaperRIP` and its exact equivalence
  `hasPaperRIP_iff_isRestrictedIsometry` with `Matrix.IsRestrictedIsometry`.
- **Problem 2**: `RIPInstance` and `ripLanguage` (deciding whether a rational
  matrix $\Phi \in \mathbb{Q}^{M \times N}$ satisfies the $(K, \delta)$-restricted isometry
  property for $K \ge 1$ and $\delta \in (0, 1)$).
- **Problem 3**: `SparkInstance`, `sparkLanguage`, and polynomial entry
  bit-length bounded instances `boundedSparkLanguage`, together with the equivalence
  `mem_sparkLanguage_iff_spark_le` with `Matrix.spark`.
- **Canonical prefix-free binary encodings**: `encodeSparkInstance` and `encodeRIPInstance` built
  on `Computability.encodeBinaryNatList`, with injectivity proofs.

## Main declarations

- `Papers.arxiv_1204_1580.HasPaperRIP`,
  `Papers.arxiv_1204_1580.hasPaperRIP_iff_isRestrictedIsometry`
- `Papers.arxiv_1204_1580.RIPInstance`, `Papers.arxiv_1204_1580.ripLanguage`
- `Papers.arxiv_1204_1580.SparkInstance`, `Papers.arxiv_1204_1580.sparkLanguage`,
  `Papers.arxiv_1204_1580.mem_sparkLanguage_iff_spark_le`,
  `Papers.arxiv_1204_1580.maxEntryAbs`, `Papers.arxiv_1204_1580.boundedSparkLanguage`
- `Papers.arxiv_1204_1580.encodeSparkInstance`,
  `Papers.arxiv_1204_1580.encodeSparkInstance_injective`,
  `Papers.arxiv_1204_1580.encodeRIPInstance`,
  `Papers.arxiv_1204_1580.encodeRIPInstance_injective`

## Source correspondence

- `rip_np_hard.tex`:
  - `\label{defn.rip}` (`Definition 1`): `HasPaperRIP`, `hasPaperRIP_iff_isRestrictedIsometry`.
  - `\label{prob.rip}` (`Problem 2`): `RIPInstance`, `ripLanguage`.
  - `\label{prob.spark}` (`Problem 3`): `SparkInstance`, `sparkLanguage`,
    `mem_sparkLanguage_iff_spark_le`, `boundedSparkLanguage`.
-/

@[expose] public section

namespace Papers.arxiv_1204_1580

/-! ### Section 1: Restricted Isometry Property -/

/-- A real matrix `Φ : Matrix (Fin M) (Fin N) ℝ` satisfies the `(K, δ)`-restricted isometry
property in the sense of Definition 1 when `0 ≤ δ < 1` and every vector
`x : Fin N → ℝ` with at most `K` nonzero entries satisfies
`(1 - δ) ∑ j, (x j) ^ 2 ≤ ∑ i, ((Φ.mulVec x) i) ^ 2 ≤ (1 + δ) ∑ j, (x j) ^ 2`. -/
def HasPaperRIP {M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℝ) (K : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ < 1 ∧ ∀ x : Fin N → ℝ, (Finset.univ.filter fun j ↦ x j ≠ 0).card ≤ K →
    (1 - δ) * (∑ j : Fin N, (x j) ^ 2) ≤ ∑ i : Fin M, ((Φ.mulVec x) i) ^ 2 ∧
      ∑ i : Fin M, ((Φ.mulVec x) i) ^ 2 ≤ (1 + δ) * (∑ j : Fin N, (x j) ^ 2)

/-- Definitional unfolding of `HasPaperRIP`. -/
lemma hasPaperRIP_def {M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℝ) (K : ℕ) (δ : ℝ) :
    HasPaperRIP Φ K δ =
      (0 ≤ δ ∧ δ < 1 ∧ ∀ x : Fin N → ℝ, (Finset.univ.filter fun j ↦ x j ≠ 0).card ≤ K →
        (1 - δ) * (∑ j : Fin N, (x j) ^ 2) ≤ ∑ i : Fin M, ((Φ.mulVec x) i) ^ 2 ∧
          ∑ i : Fin M, ((Φ.mulVec x) i) ^ 2 ≤ (1 + δ) * (∑ j : Fin N, (x j) ^ 2)) := rfl

/-- Exact equivalence between `HasPaperRIP` and `Matrix.IsRestrictedIsometry` for `δ < 1`. -/
theorem hasPaperRIP_iff_isRestrictedIsometry {M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℝ)
    (K : ℕ) (δ : ℝ) :
    HasPaperRIP Φ K δ ↔ δ < 1 ∧ Φ.IsRestrictedIsometry K δ := by
  classical
  rw [hasPaperRIP_def, Matrix.isRestrictedIsometry_iff]
  have hsp : ∀ x : Fin N → ℝ,
      Matrix.IsSparseVec K x ↔ (Finset.univ.filter fun j ↦ x j ≠ 0).card ≤ K := by
    intro x
    refine ⟨fun ⟨S, hScard, hS⟩ ↦ ?_, fun hcard ↦ ?_⟩
    · refine (Finset.card_le_card fun j hj ↦ ?_).trans hScard
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hjS
      exact hj (hS j hjS)
    · refine ⟨Finset.univ.filter fun j ↦ x j ≠ 0, hcard, fun j hj ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact not_not.mp hj
  constructor
  · rintro ⟨h0, h1, hrip⟩
    refine ⟨h1, h0, fun x hx ↦ ?_⟩
    simpa only [PaperLib.Matrix.vecL2NormSq_def] using hrip x ((hsp x).mp hx)
  · rintro ⟨h1, h0, hrip⟩
    refine ⟨h0, h1, fun x hx ↦ ?_⟩
    simpa only [PaperLib.Matrix.vecL2NormSq_def] using hrip x ((hsp x).mpr hx)

/-! ### Section 2: Decision Problems `\label{prob.rip}` and `\label{prob.spark}` -/

/-- Instance of Problem 2: a rational matrix `Φ : Matrix (Fin M) (Fin N) ℚ`,
a sparsity order `K : ℕ`, and a distortion parameter `δ : ℚ`. -/
@[ext] structure RIPInstance where
  /-- Number of rows of the sensing matrix. -/
  M : ℕ
  /-- Number of columns of the sensing matrix. -/
  N : ℕ
  /-- Sensing matrix with rational entries. -/
  Φ : Matrix (Fin M) (Fin N) ℚ
  /-- Sparsity parameter `K`. -/
  K : ℕ
  /-- Restricted isometry constant `δ`. -/
  δ : ℚ
  deriving DecidableEq

/-- Decision language for Problem 2: instances `(M, N, Φ, K, δ)` with
`1 ≤ K`, `0 < δ < 1`, such that the real matrix `Φ` satisfies `(K, δ)`-RIP. -/
def ripLanguage : Set RIPInstance :=
  {I | 1 ≤ I.K ∧ 0 < I.δ ∧ I.δ < 1 ∧
    (I.Φ.map (Rat.cast : ℚ → ℝ)).IsRestrictedIsometry I.K (I.δ : ℝ)}

/-- Definitional unfolding of `ripLanguage`. -/
lemma ripLanguage_def :
    ripLanguage = {I : RIPInstance | 1 ≤ I.K ∧ 0 < I.δ ∧ I.δ < 1 ∧
      (I.Φ.map (Rat.cast : ℚ → ℝ)).IsRestrictedIsometry I.K (I.δ : ℝ)} := rfl

/-- Membership characterization for `ripLanguage`. -/
@[simp, grind =] lemma mem_ripLanguage_iff {I : RIPInstance} :
    I ∈ ripLanguage ↔ 1 ≤ I.K ∧ 0 < I.δ ∧ I.δ < 1 ∧
      (I.Φ.map (Rat.cast : ℚ → ℝ)).IsRestrictedIsometry I.K (I.δ : ℝ) := Iff.rfl

/-- Instance of Problem 3: an integer matrix `Ψ : Matrix (Fin M) (Fin N) ℤ`
and a column-count parameter `K : ℕ`. -/
@[ext] structure SparkInstance where
  /-- Number of rows of the integer matrix. -/
  M : ℕ
  /-- Number of columns of the integer matrix. -/
  N : ℕ
  /-- Integer matrix `Ψ`. -/
  Ψ : Matrix (Fin M) (Fin N) ℤ
  /-- Target column count `K`. -/
  K : ℕ
  deriving DecidableEq

/-- Decision language for Problem 3: instances `(M, N, Ψ, K)` with
`1 ≤ K` such that there exist `K` columns of `Ψ` that are linearly dependent over `ℚ`. -/
def sparkLanguage : Set SparkInstance :=
  {I | 1 ≤ I.K ∧ ∃ S : Finset (Fin I.N), S.card = I.K ∧
    ¬ LinearIndependent ℚ (fun j : S ↦ (I.Ψ.map (Int.cast : ℤ → ℚ)).col j)}

/-- Definitional unfolding of `sparkLanguage`. -/
lemma sparkLanguage_def :
    sparkLanguage = {I : SparkInstance | 1 ≤ I.K ∧ ∃ S : Finset (Fin I.N), S.card = I.K ∧
      ¬ LinearIndependent ℚ (fun j : S ↦ (I.Ψ.map (Int.cast : ℤ → ℚ)).col j)} := rfl

/-- Membership characterization for `sparkLanguage`. -/
@[simp, grind =] lemma mem_sparkLanguage_iff {I : SparkInstance} :
    I ∈ sparkLanguage ↔ 1 ≤ I.K ∧ ∃ S : Finset (Fin I.N), S.card = I.K ∧
      ¬ LinearIndependent ℚ (fun j : S ↦ (I.Ψ.map (Int.cast : ℤ → ℚ)).col j) := Iff.rfl

/-- When `1 ≤ I.K` and `I.K ≤ I.N`, membership of `I` in `sparkLanguage` holds if and only if
`spark(Ψ) ≤ K` in `ℕ∞`. -/
theorem mem_sparkLanguage_iff_spark_le {I : SparkInstance} (hK1 : 1 ≤ I.K) (hKN : I.K ≤ I.N) :
    I ∈ sparkLanguage ↔ (I.Ψ.map (Int.cast : ℤ → ℚ)).spark ≤ (I.K : ℕ∞) := by
  classical
  rw [mem_sparkLanguage_iff, ← not_lt (b := (I.Ψ.map (Int.cast : ℤ → ℚ)).spark),
    Matrix.lt_spark_iff_linearIndependent]
  refine ⟨fun ⟨_, S, hScard, hdep⟩ hall ↦ hdep (hall S (le_of_eq hScard)), fun hnot ↦ ⟨hK1, ?_⟩⟩
  have hex : ∃ S : Finset (Fin I.N), S.card ≤ I.K ∧
      ¬ LinearIndependent ℚ (fun j : S ↦ (I.Ψ.map (Int.cast : ℤ → ℚ)).col j) := by
    by_contra hall
    push Not at hall
    exact hnot hall
  obtain ⟨S, hSle, hdep⟩ := hex
  obtain ⟨T, hST, hTcard⟩ :=
    Finset.exists_superset_card_eq hSle (by rw [Fintype.card_fin]; exact hKN)
  refine ⟨T, hTcard, fun hTli ↦ hdep ?_⟩
  let emb : S → T := fun j ↦ ⟨j.1, hST j.2⟩
  exact hTli.comp emb fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)

/-- When `1 ≤ I.K` and `I.K ≤ I.N`, non-membership of `I` in `sparkLanguage` holds if and only if
`K < spark(Ψ)` in `ℕ∞`. -/
theorem not_mem_sparkLanguage_iff_lt_spark {I : SparkInstance} (hK1 : 1 ≤ I.K) (hKN : I.K ≤ I.N) :
    I ∉ sparkLanguage ↔ (I.K : ℕ∞) < (I.Ψ.map (Int.cast : ℤ → ℚ)).spark := by
  rw [mem_sparkLanguage_iff_spark_le hK1 hKN, not_le]

/-- Maximum entry magnitude `‖Ψ‖_max = max_{i, j} |Ψ i j|` of an integer matrix. -/
def maxEntryAbs {M N : ℕ} (Ψ : Matrix (Fin M) (Fin N) ℤ) : ℕ :=
  Finset.univ.sup fun p : Fin M × Fin N ↦ (Ψ p.1 p.2).natAbs

/-- Definitional unfolding of `maxEntryAbs`. -/
lemma maxEntryAbs_def {M N : ℕ} (Ψ : Matrix (Fin M) (Fin N) ℤ) :
    maxEntryAbs Ψ = Finset.univ.sup fun p : Fin M × Fin N ↦ (Ψ p.1 p.2).natAbs := rfl

/-- Every entry of `Ψ` has `natAbs ≤ maxEntryAbs Ψ`. -/
lemma natAbs_le_maxEntryAbs {M N : ℕ} (Ψ : Matrix (Fin M) (Fin N) ℤ) (i : Fin M) (j : Fin N) :
    (Ψ i j).natAbs ≤ maxEntryAbs Ψ :=
  Finset.le_sup (f := fun p : Fin M × Fin N ↦ (Ψ p.1 p.2).natAbs) (Finset.mem_univ (i, j))

/-- Polynomial bit-length restricted Spark language: instances `I ∈ sparkLanguage` whose entries
have magnitude at most `2 ^ p.eval (I.M + I.N)`. -/
def boundedSparkLanguage (p : Polynomial ℕ) : Set SparkInstance :=
  {I | I ∈ sparkLanguage ∧ maxEntryAbs I.Ψ ≤ 2 ^ p.eval (I.M + I.N)}

/-- Definitional unfolding of `boundedSparkLanguage`. -/
lemma boundedSparkLanguage_def (p : Polynomial ℕ) :
    boundedSparkLanguage p =
      {I : SparkInstance | I ∈ sparkLanguage ∧ maxEntryAbs I.Ψ ≤ 2 ^ p.eval (I.M + I.N)} := rfl

/-- Membership characterization for `boundedSparkLanguage`. -/
@[simp, grind =] lemma mem_boundedSparkLanguage_iff {p : Polynomial ℕ} {I : SparkInstance} :
    I ∈ boundedSparkLanguage p ↔
      I ∈ sparkLanguage ∧ maxEntryAbs I.Ψ ≤ 2 ^ p.eval (I.M + I.N) := Iff.rfl

/-! ### Section 3: Canonical Prefix-Free Binary Encodings -/

/-- Sign tag for an integer (`0` if `z ≥ 0`, `1` if `z < 0`). -/
def intSignTag (z : ℤ) : ℕ := if z < 0 then 1 else 0

/-- Definitional unfolding of `intSignTag`. -/
lemma intSignTag_def (z : ℤ) : intSignTag z = if z < 0 then 1 else 0 := rfl

/-- Reconstruct an integer from its sign tag (`0` for nonnegative, `1` for negative) and
magnitude. -/
def intOfSignMag (tag mag : ℕ) : ℤ :=
  if tag = 0 then (mag : ℤ) else -((mag : ℤ))

/-- Definitional unfolding of `intOfSignMag`. -/
lemma intOfSignMag_def (tag mag : ℕ) :
    intOfSignMag tag mag = if tag = 0 then (mag : ℤ) else -((mag : ℤ)) := rfl

@[simp] lemma intOfSignMag_intSignTag_natAbs (z : ℤ) :
    intOfSignMag (intSignTag z) z.natAbs = z := by
  by_cases hz : z < 0
  · simp only [intOfSignMag, intSignTag, hz, ↓reduceIte, one_ne_zero]
    have hneg : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (le_of_lt hz)
    omega
  · simp only [intOfSignMag, intSignTag, hz, ↓reduceIte]
    exact Int.natAbs_of_nonneg (not_lt.mp hz)

/-- Flattened natural-number list representation of a `SparkInstance`:
`[M, N, K]` followed by row-major `(intSignTag (Ψ i j), (Ψ i j).natAbs)`. -/
def sparkToNatList (I : SparkInstance) : List ℕ :=
  [I.M, I.N, I.K] ++
    (List.range (I.M * I.N)).flatMap fun idx ↦
      if hN : 0 < I.N then
        if hlt : idx < I.M * I.N then
          let i : Fin I.M := ⟨idx / I.N, Nat.div_lt_of_lt_mul (Nat.mul_comm I.M I.N ▸ hlt)⟩
          let j : Fin I.N := ⟨idx % I.N, Nat.mod_lt idx hN⟩
          [intSignTag (I.Ψ i j), (I.Ψ i j).natAbs]
        else []
      else []

/-- Definitional unfolding of `sparkToNatList`. -/
lemma sparkToNatList_def (I : SparkInstance) :
    sparkToNatList I =
      [I.M, I.N, I.K] ++
        (List.range (I.M * I.N)).flatMap fun idx ↦
          if hN : 0 < I.N then
            if hlt : idx < I.M * I.N then
              let i : Fin I.M := ⟨idx / I.N, Nat.div_lt_of_lt_mul (Nat.mul_comm I.M I.N ▸ hlt)⟩
              let j : Fin I.N := ⟨idx % I.N, Nat.mod_lt idx hN⟩
              [intSignTag (I.Ψ i j), (I.Ψ i j).natAbs]
            else []
          else [] := rfl

/-- Canonical prefix-free binary bit-string encoding of `SparkInstance`. -/
def encodeSparkInstance (I : SparkInstance) : List Bool :=
  Computability.encodeBinaryNatList (sparkToNatList I)

/-- Definitional unfolding of `encodeSparkInstance`. -/
lemma encodeSparkInstance_def (I : SparkInstance) :
    encodeSparkInstance I = Computability.encodeBinaryNatList (sparkToNatList I) := rfl

/-- Flattened natural-number list representation of a `RIPInstance`:
`[M, N, K, intSignTag δ.num, δ.num.natAbs, δ.den]` followed by row-major
`(intSignTag (Φ i j).num, (Φ i j).num.natAbs, (Φ i j).den)`. -/
def ripToNatList (I : RIPInstance) : List ℕ :=
  [I.M, I.N, I.K, intSignTag I.δ.num, I.δ.num.natAbs, I.δ.den] ++
    (List.range (I.M * I.N)).flatMap fun idx ↦
      if hN : 0 < I.N then
        if hlt : idx < I.M * I.N then
          let i : Fin I.M := ⟨idx / I.N, Nat.div_lt_of_lt_mul (Nat.mul_comm I.M I.N ▸ hlt)⟩
          let j : Fin I.N := ⟨idx % I.N, Nat.mod_lt idx hN⟩
          [intSignTag (I.Φ i j).num, (I.Φ i j).num.natAbs, (I.Φ i j).den]
        else []
      else []

/-- Definitional unfolding of `ripToNatList`. -/
lemma ripToNatList_def (I : RIPInstance) :
    ripToNatList I =
      [I.M, I.N, I.K, intSignTag I.δ.num, I.δ.num.natAbs, I.δ.den] ++
        (List.range (I.M * I.N)).flatMap fun idx ↦
          if hN : 0 < I.N then
            if hlt : idx < I.M * I.N then
              let i : Fin I.M := ⟨idx / I.N, Nat.div_lt_of_lt_mul (Nat.mul_comm I.M I.N ▸ hlt)⟩
              let j : Fin I.N := ⟨idx % I.N, Nat.mod_lt idx hN⟩
              [intSignTag (I.Φ i j).num, (I.Φ i j).num.natAbs, (I.Φ i j).den]
            else []
          else [] := rfl

/-- Canonical prefix-free binary bit-string encoding of `RIPInstance`. -/
def encodeRIPInstance (I : RIPInstance) : List Bool :=
  Computability.encodeBinaryNatList (ripToNatList I)

/-- Definitional unfolding of `encodeRIPInstance`. -/
lemma encodeRIPInstance_def (I : RIPInstance) :
    encodeRIPInstance I = Computability.encodeBinaryNatList (ripToNatList I) := rfl

private lemma flatMap_grid_to_fn {M N : ℕ} {α : Type*} (f : Fin M → Fin N → α) (dflt : α)
    (emit : α → List ℕ) :
    ((List.range (M * N)).flatMap fun idx ↦
      if hN : 0 < N then
        if hlt : idx < M * N then
          let i : Fin M := ⟨idx / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hlt)⟩
          let j : Fin N := ⟨idx % N, Nat.mod_lt idx hN⟩
          emit (f i j)
        else []
      else []) =
    (List.range (M * N)).flatMap fun idx ↦
      emit (if hN : 0 < N then
        if hlt : idx < M * N then
          f ⟨idx / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hlt)⟩
            ⟨idx % N, Nat.mod_lt idx hN⟩
        else dflt
      else dflt) := by
  refine List.flatMap_congr fun idx hidx ↦ ?_
  have hlt : idx < M * N := List.mem_range.mp hidx
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hlt
  simp [hN, hlt]

private lemma flatMap_pair_getElem {M N : ℕ} (f : Fin M → Fin N → ℕ × ℕ) (k : ℕ)
    (hk : k < M * N) :
    ((List.range (M * N)).flatMap fun idx ↦
      if hN : 0 < N then
        if hlt : idx < M * N then
          let i : Fin M := ⟨idx / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hlt)⟩
          let j : Fin N := ⟨idx % N, Nat.mod_lt idx hN⟩
          [(f i j).1, (f i j).2]
        else []
      else [])[2 * k]? =
      some (f ⟨k / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hk)⟩
        ⟨k % N, Nat.mod_lt k (Nat.pos_of_ne_zero (by intro h0; subst h0; simp at hk))⟩).1 := by
  have hlen : ∀ (m : ℕ) (g : ℕ → ℕ × ℕ),
      ((List.range m).flatMap fun idx ↦ [(g idx).1, (g idx).2]).length = 2 * m := by
    intro m g
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih]
      simp; omega
  have hget : ∀ (m : ℕ) (g : ℕ → ℕ × ℕ) (r : ℕ), r < m →
      ((List.range m).flatMap fun idx ↦ [(g idx).1, (g idx).2])[2 * r]? = some (g r).1 := by
    intro m g
    induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      by_cases hrm : r < m
      · rw [List.getElem?_append_left (by rw [hlen]; omega)]
        exact ih r hrm
      · obtain rfl : r = m := by omega
        rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
        rfl
  let g : ℕ → ℕ × ℕ := fun idx ↦
    if hN : 0 < N then
      if hlt : idx < M * N then
        f ⟨idx / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hlt)⟩
          ⟨idx % N, Nat.mod_lt idx hN⟩
      else (0, 0)
    else (0, 0)
  rw [flatMap_grid_to_fn f (0, 0) fun p ↦ [p.1, p.2]]
  rw [hget (M * N) g k hk]
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hk
  simp [g, hN0, hk]

private lemma flatMap_pair_getElem_succ {M N : ℕ} (f : Fin M → Fin N → ℕ × ℕ) (k : ℕ)
    (hk : k < M * N) :
    ((List.range (M * N)).flatMap fun idx ↦
      if hN : 0 < N then
        if hlt : idx < M * N then
          let i : Fin M := ⟨idx / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hlt)⟩
          let j : Fin N := ⟨idx % N, Nat.mod_lt idx hN⟩
          [(f i j).1, (f i j).2]
        else []
      else [])[2 * k + 1]? =
      some (f ⟨k / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hk)⟩
        ⟨k % N, Nat.mod_lt k (Nat.pos_of_ne_zero (by intro h0; subst h0; simp at hk))⟩).2 := by
  have hlen : ∀ (m : ℕ) (g : ℕ → ℕ × ℕ),
      ((List.range m).flatMap fun idx ↦ [(g idx).1, (g idx).2]).length = 2 * m := by
    intro m g
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih]
      simp; omega
  have hget : ∀ (m : ℕ) (g : ℕ → ℕ × ℕ) (r : ℕ), r < m →
      ((List.range m).flatMap fun idx ↦ [(g idx).1, (g idx).2])[2 * r + 1]? = some (g r).2 := by
    intro m g
    induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      by_cases hrm : r < m
      · rw [List.getElem?_append_left (by rw [hlen]; omega)]
        exact ih r hrm
      · obtain rfl : r = m := by omega
        rw [List.getElem?_append_right (by rw [hlen]; omega), hlen,
          show 2 * r + 1 - 2 * r = 1 by omega]
        rfl
  let g : ℕ → ℕ × ℕ := fun idx ↦
    if hN : 0 < N then
      if hlt : idx < M * N then
        f ⟨idx / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hlt)⟩
          ⟨idx % N, Nat.mod_lt idx hN⟩
      else (0, 0)
    else (0, 0)
  rw [flatMap_grid_to_fn f (0, 0) fun p ↦ [p.1, p.2]]
  rw [hget (M * N) g k hk]
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hk
  simp [g, hN0, hk]

/-- Injectivity of `sparkToNatList`. -/
theorem sparkToNatList_injective : Function.Injective sparkToNatList := by
  intro I₁ I₂ h
  have h0 : (sparkToNatList I₁)[0]? = (sparkToNatList I₂)[0]? := congrArg (·[0]?) h
  have h1 : (sparkToNatList I₁)[1]? = (sparkToNatList I₂)[1]? := congrArg (·[1]?) h
  have h2 : (sparkToNatList I₁)[2]? = (sparkToNatList I₂)[2]? := congrArg (·[2]?) h
  simp only [sparkToNatList, List.cons_append, List.nil_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq] at h0 h1 h2
  rcases I₁ with ⟨M₁, N₁, Ψ₁, K₁⟩
  rcases I₂ with ⟨M₂, N₂, Ψ₂, K₂⟩
  dsimp only at h0 h1 h2
  subst h0; subst h1; subst h2
  simp only [sparkToNatList, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  congr 1
  ext i j
  let k : ℕ := i.1 * N₁ + j.1
  have hk : k < M₁ * N₁ := by
    calc i.1 * N₁ + j.1 < i.1 * N₁ + N₁ := Nat.add_lt_add_left j.2 _
      _ = (i.1 + 1) * N₁ := by ring
      _ ≤ M₁ * N₁ := Nat.mul_le_mul_right N₁ i.2
  have hN1 : 0 < N₁ := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j
  have hdiv : k / N₁ = i.1 := by
    rw [show k = j.1 + N₁ * i.1 by dsimp [k]; ring, Nat.add_mul_div_left _ _ hN1,
      Nat.div_eq_of_lt j.2, zero_add]
  have hmod : k % N₁ = j.1 := by
    rw [show k = j.1 + N₁ * i.1 by dsimp [k]; ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt j.2]
  have hp1 := flatMap_pair_getElem (fun a b ↦ (intSignTag (Ψ₁ a b), (Ψ₁ a b).natAbs)) k hk
  have hp2 := flatMap_pair_getElem (fun a b ↦ (intSignTag (Ψ₂ a b), (Ψ₂ a b).natAbs)) k hk
  have hq1 := flatMap_pair_getElem_succ (fun a b ↦ (intSignTag (Ψ₁ a b), (Ψ₁ a b).natAbs)) k hk
  have hq2 := flatMap_pair_getElem_succ (fun a b ↦ (intSignTag (Ψ₂ a b), (Ψ₂ a b).natAbs)) k hk
  have htag : intSignTag (Ψ₁ i j) = intSignTag (Ψ₂ i j) := by
    have heq := congrArg (·[2 * k]?) h
    rw [hp1, hp2, Option.some.injEq] at heq
    simpa only [Fin.mk.injEq, hdiv, hmod] using heq
  have hmag : (Ψ₁ i j).natAbs = (Ψ₂ i j).natAbs := by
    have heq := congrArg (·[2 * k + 1]?) h
    rw [hq1, hq2, Option.some.injEq] at heq
    simpa only [Fin.mk.injEq, hdiv, hmod] using heq
  rw [← intOfSignMag_intSignTag_natAbs (Ψ₁ i j), ← intOfSignMag_intSignTag_natAbs (Ψ₂ i j),
    htag, hmag]

/-- Injectivity of `encodeSparkInstance`. -/
theorem encodeSparkInstance_injective : Function.Injective encodeSparkInstance :=
  Computability.encodeBinaryNatList_injective.comp sparkToNatList_injective

private lemma flatMap_triple_getElem {M N : ℕ} (f : Fin M → Fin N → ℕ × ℕ × ℕ) (k : ℕ)
    (hk : k < M * N) :
    ((List.range (M * N)).flatMap fun idx ↦
      if hN : 0 < N then
        if hlt : idx < M * N then
          let i : Fin M := ⟨idx / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hlt)⟩
          let j : Fin N := ⟨idx % N, Nat.mod_lt idx hN⟩
          let v := f i j
          [v.1, v.2.1, v.2.2]
        else []
      else [])[3 * k]? =
      some (f ⟨k / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hk)⟩
        ⟨k % N, Nat.mod_lt k (Nat.pos_of_ne_zero (by intro h0; subst h0; simp at hk))⟩).1 ∧
    ((List.range (M * N)).flatMap fun idx ↦
      if hN : 0 < N then
        if hlt : idx < M * N then
          let i : Fin M := ⟨idx / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hlt)⟩
          let j : Fin N := ⟨idx % N, Nat.mod_lt idx hN⟩
          let v := f i j
          [v.1, v.2.1, v.2.2]
        else []
      else [])[3 * k + 1]? =
      some (f ⟨k / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hk)⟩
        ⟨k % N, Nat.mod_lt k (Nat.pos_of_ne_zero (by intro h0; subst h0; simp at hk))⟩).2.1 ∧
    ((List.range (M * N)).flatMap fun idx ↦
      if hN : 0 < N then
        if hlt : idx < M * N then
          let i : Fin M := ⟨idx / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hlt)⟩
          let j : Fin N := ⟨idx % N, Nat.mod_lt idx hN⟩
          let v := f i j
          [v.1, v.2.1, v.2.2]
        else []
      else [])[3 * k + 2]? =
      some (f ⟨k / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hk)⟩
        ⟨k % N, Nat.mod_lt k (Nat.pos_of_ne_zero (by intro h0; subst h0; simp at hk))⟩).2.2 := by
  have hlen : ∀ (m : ℕ) (g : ℕ → ℕ × ℕ × ℕ),
      ((List.range m).flatMap fun idx ↦ [(g idx).1, (g idx).2.1, (g idx).2.2]).length = 3 * m := by
    intro m g
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih]
      simp; omega
  have hget : ∀ (m : ℕ) (g : ℕ → ℕ × ℕ × ℕ) (r : ℕ), r < m →
      ((List.range m).flatMap fun idx ↦ [(g idx).1, (g idx).2.1, (g idx).2.2])[3 * r]? =
        some (g r).1 ∧
      ((List.range m).flatMap fun idx ↦ [(g idx).1, (g idx).2.1, (g idx).2.2])[3 * r + 1]? =
        some (g r).2.1 ∧
      ((List.range m).flatMap fun idx ↦ [(g idx).1, (g idx).2.1, (g idx).2.2])[3 * r + 2]? =
        some (g r).2.2 := by
    intro m g
    induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      by_cases hrm : r < m
      · rw [List.getElem?_append_left (by rw [hlen]; omega),
          List.getElem?_append_left (by rw [hlen]; omega),
          List.getElem?_append_left (by rw [hlen]; omega)]
        exact ih r hrm
      · obtain rfl : r = m := by omega
        rw [List.getElem?_append_right (by rw [hlen]),
          List.getElem?_append_right (by rw [hlen]; omega),
          List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.sub_self,
          show 3 * r + 1 - 3 * r = 1 by omega, show 3 * r + 2 - 3 * r = 2 by omega]
        exact ⟨rfl, rfl, rfl⟩
  let g : ℕ → ℕ × ℕ × ℕ := fun idx ↦
    if hN : 0 < N then
      if hlt : idx < M * N then
        f ⟨idx / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ hlt)⟩
          ⟨idx % N, Nat.mod_lt idx hN⟩
      else (0, 0, 0)
    else (0, 0, 0)
  rw [flatMap_grid_to_fn f (0, 0, 0) fun v ↦ [v.1, v.2.1, v.2.2]]
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hk
  simpa [g, hN0, hk] using hget (M * N) g k hk

/-- Injectivity of `ripToNatList`. -/
theorem ripToNatList_injective : Function.Injective ripToNatList := by
  intro I₁ I₂ h
  have h0 : (ripToNatList I₁)[0]? = (ripToNatList I₂)[0]? := congrArg (·[0]?) h
  have h1 : (ripToNatList I₁)[1]? = (ripToNatList I₂)[1]? := congrArg (·[1]?) h
  have h2 : (ripToNatList I₁)[2]? = (ripToNatList I₂)[2]? := congrArg (·[2]?) h
  have h3 : (ripToNatList I₁)[3]? = (ripToNatList I₂)[3]? := congrArg (·[3]?) h
  have h4 : (ripToNatList I₁)[4]? = (ripToNatList I₂)[4]? := congrArg (·[4]?) h
  have h5 : (ripToNatList I₁)[5]? = (ripToNatList I₂)[5]? := congrArg (·[5]?) h
  simp only [ripToNatList, List.cons_append, List.nil_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq] at h0 h1 h2 h3 h4 h5
  rcases I₁ with ⟨M₁, N₁, Φ₁, K₁, δ₁⟩
  rcases I₂ with ⟨M₂, N₂, Φ₂, K₂, δ₂⟩
  dsimp only at h0 h1 h2 h3 h4 h5
  subst h0; subst h1; subst h2
  have hδnum : δ₁.num = δ₂.num := by
    rw [← intOfSignMag_intSignTag_natAbs δ₁.num, ← intOfSignMag_intSignTag_natAbs δ₂.num, h3, h4]
  have hδ : δ₁ = δ₂ := Rat.ext hδnum h5
  subst hδ
  simp only [ripToNatList, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  congr 1
  ext i j
  let k : ℕ := i.1 * N₁ + j.1
  have hk : k < M₁ * N₁ := by
    calc i.1 * N₁ + j.1 < i.1 * N₁ + N₁ := Nat.add_lt_add_left j.2 _
      _ = (i.1 + 1) * N₁ := by ring
      _ ≤ M₁ * N₁ := Nat.mul_le_mul_right N₁ i.2
  have hN1 : 0 < N₁ := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j
  have hdiv : k / N₁ = i.1 := by
    rw [show k = j.1 + N₁ * i.1 by dsimp [k]; ring, Nat.add_mul_div_left _ _ hN1,
      Nat.div_eq_of_lt j.2, zero_add]
  have hmod : k % N₁ = j.1 := by
    rw [show k = j.1 + N₁ * i.1 by dsimp [k]; ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt j.2]
  have hp1 := flatMap_triple_getElem
    (fun a b ↦ (intSignTag (Φ₁ a b).num, (Φ₁ a b).num.natAbs, (Φ₁ a b).den)) k hk
  have hp2 := flatMap_triple_getElem
    (fun a b ↦ (intSignTag (Φ₂ a b).num, (Φ₂ a b).num.natAbs, (Φ₂ a b).den)) k hk
  have htag : intSignTag (Φ₁ i j).num = intSignTag (Φ₂ i j).num := by
    have heq := congrArg (·[3 * k]?) h
    rw [hp1.1, hp2.1, Option.some.injEq] at heq
    simpa only [Fin.mk.injEq, hdiv, hmod] using heq
  have hmag : (Φ₁ i j).num.natAbs = (Φ₂ i j).num.natAbs := by
    have heq := congrArg (·[3 * k + 1]?) h
    rw [hp1.2.1, hp2.2.1, Option.some.injEq] at heq
    simpa only [Fin.mk.injEq, hdiv, hmod] using heq
  have hden : (Φ₁ i j).den = (Φ₂ i j).den := by
    have heq := congrArg (·[3 * k + 2]?) h
    rw [hp1.2.2, hp2.2.2, Option.some.injEq] at heq
    simpa only [Fin.mk.injEq, hdiv, hmod] using heq
  refine Rat.ext ?_ hden
  rw [← intOfSignMag_intSignTag_natAbs (Φ₁ i j).num,
    ← intOfSignMag_intSignTag_natAbs (Φ₂ i j).num, htag, hmag]

/-- Injectivity of `encodeRIPInstance`. -/
theorem encodeRIPInstance_injective : Function.Injective encodeRIPInstance :=
  Computability.encodeBinaryNatList_injective.comp ripToNatList_injective

end Papers.arxiv_1204_1580
