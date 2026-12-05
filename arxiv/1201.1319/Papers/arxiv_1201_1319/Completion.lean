module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Kir, Mehmet Acikgoz, "A study
   involving the completion of quasi 2-normed space", arXiv:1201.1319 (v1),
   https://arxiv.org/abs/1201.1319v1, DOI: https://doi.org/10.1155/2013/512372. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1319.Basic

/-!
# Section 2: Completion of Quasi 2-Normed Spaces

Formalization of Section 2 of Mehmet Kir and Mehmet Acikgoz, "A study involving the completion of
quasi 2-normed space" (`arXiv:1201.1319v1`): the vector space `QuasiTwoCompletion X` of
equivalence classes of Cauchy sequences, limit independence across equivalent Cauchy pairs
(Theorem 7), the induced pseudo quasi `2`-norm on `QuasiTwoCompletion X` (Theorem 9), the
canonical isometric embedding `embedCompletion` onto `LinearMap.range embedCompletion` and its
density (Theorem 10), and completeness of `QuasiTwoCompletion X` under the repaired bounded
uniform continuity hypothesis (Theorem 11).

## Main declarations

* `Papers.arxiv_1201_1319.QuasiCauchySeq`, `Papers.arxiv_1201_1319.quasiCauchySetoid`,
  `Papers.arxiv_1201_1319.QuasiTwoCompletion`: quotient vector space of Cauchy sequences.
* `Papers.arxiv_1201_1319.tendsto_quasiTwoNorm_pair_congr`,
  `Papers.arxiv_1201_1319.limUnder_quasiTwoNorm_pair_congr`: equality of limits for equivalent
  Cauchy pairs (Theorem 7).
* `Papers.arxiv_1201_1319.completionQuasiTwoNorm`,
  `Papers.arxiv_1201_1319.quasiTwoCompletionPseudoQuasi`: pseudo quasi `2`-norm structure on
  `QuasiTwoCompletion X` (Theorem 9).
* `Papers.arxiv_1201_1319.embedCompletion`,
  `Papers.arxiv_1201_1319.isQuasiTwoIsometry_embedCompletion`,
  `Papers.arxiv_1201_1319.areIsometricQuasiTwoNormed_range_embedCompletion`,
  `Papers.arxiv_1201_1319.quasiTwoTendsto_embedCompletion_of_rep`,
  `Papers.arxiv_1201_1319.denseRange_embedCompletion`,
  `Papers.arxiv_1201_1319.closure_range_embedCompletion`: canonical isometric embedding and
  density of its range (Theorem 10).
* `Papers.arxiv_1201_1319.complete_quasiTwoCompletion`,
  `Papers.arxiv_1201_1319.complete_quasiTwoCompletion_of_isBoundedlyUniformlyContinuous`:
  completeness of `QuasiTwoCompletion X` (Theorem 11).

## Source correspondence

- `main.tex` (`arXiv:1201.1319v1`):
  - Quotient space `\widehat{X}` (`main.tex:411-424`): `QuasiTwoCompletion`.
  - Theorem 7 (`main.tex:426-435`): `tendsto_quasiTwoNorm_pair_congr`,
    `limUnder_quasiTwoNorm_pair_congr`.
  - Theorem 9 (`main.tex:473-533`): `completionQuasiTwoNorm`, `quasiTwoCompletionPseudoQuasi`.
  - Isometric copy `\widehat{X}_0` (`main.tex:535-549`): `embedCompletion`,
    `isQuasiTwoIsometry_embedCompletion`, `areIsometricQuasiTwoNormed_range_embedCompletion`.
  - Theorem 10 (`main.tex:551-555`): `quasiTwoTendsto_embedCompletion_of_rep`,
    `denseRange_embedCompletion`, `closure_range_embedCompletion`.
  - Theorem 11 (`main.tex:557-633`): `complete_quasiTwoCompletion`,
    `complete_quasiTwoCompletion_of_isBoundedlyUniformlyContinuous`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1201_1319

open Filter Function Set PaperLib.NormedSpace
open scoped Topology

/-! ### Quotient Vector Space of Cauchy Sequences -/

/-- A Cauchy sequence in `(X, quasiTwoNorm ℝ)`. -/
@[ext]
structure QuasiCauchySeq (X : Type*) [AddCommGroup X] [Module ℝ X]
    [PseudoQuasiTwoNormedSpace ℝ X] : Type _ where
  /-- Underlying sequence `ℕ → X`. -/
  val : ℕ → X
  /-- Witness that `val` is quasi `2`-Cauchy. -/
  isCauchy : IsQuasiTwoCauchySeq val

/-- The equivalence relation `QuasiCauchyEquiv` restricted to `QuasiCauchySeq X`. -/
@[expose]
def quasiCauchySetoid (X : Type*) [AddCommGroup X] [Module ℝ X]
    [PseudoQuasiTwoNormedSpace ℝ X] : Setoid (QuasiCauchySeq X) where
  r x y := QuasiCauchyEquiv x.val y.val
  iseqv :=
    { refl := fun x ↦ (equivalence_quasiCauchyEquiv (X := X)).refl x.val
      symm := fun h ↦ (equivalence_quasiCauchyEquiv (X := X)).symm h
      trans := fun h₁ h₂ ↦ (equivalence_quasiCauchyEquiv (X := X)).trans h₁ h₂ }

/-- Completion space: the quotient of Cauchy sequences in `X` modulo `QuasiCauchyEquiv`. -/
@[expose]
def QuasiTwoCompletion (X : Type*) [AddCommGroup X] [Module ℝ X]
    [PseudoQuasiTwoNormedSpace ℝ X] : Type _ :=
  Quotient (quasiCauchySetoid X)

/-- Quotient projection `QuasiCauchySeq X → QuasiTwoCompletion X`. -/
@[expose]
def QuasiTwoCompletion.mk {X : Type*} [AddCommGroup X] [Module ℝ X]
    [PseudoQuasiTwoNormedSpace ℝ X] (x : QuasiCauchySeq X) : QuasiTwoCompletion X :=
  Quotient.mk (quasiCauchySetoid X) x

section QuotientSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [PseudoQuasiTwoNormedSpace ℝ X]

/-- Injectivity of coercion from `QuasiCauchySeq X` to its underlying sequence `ℕ → X`. -/
theorem QuasiCauchySeq.val_injective :
    Function.Injective (QuasiCauchySeq.val (X := X)) :=
  fun _ _ h ↦ QuasiCauchySeq.ext h

/-- Pointwise additive commutative group structure on Cauchy sequences `QuasiCauchySeq X`. -/
instance : AddCommGroup (QuasiCauchySeq X) where
  zero := ⟨0, isQuasiTwoCauchySeq_const 0⟩
  add x y := ⟨x.val + y.val, isQuasiTwoCauchySeq_add x.isCauchy y.isCauchy⟩
  neg x := ⟨-x.val, by
    have heq : (fun n ↦ (-1 : ℝ) • x.val n) = -x.val := funext fun n ↦ neg_one_smul ℝ (x.val n)
    exact heq ▸ isQuasiTwoCauchySeq_smul (-1 : ℝ) x.isCauchy⟩
  sub x y := ⟨x.val - y.val, isQuasiTwoCauchySeq_sub x.isCauchy y.isCauchy⟩
  nsmul n x := ⟨n • x.val, by
    have heq : (fun i ↦ (n : ℝ) • x.val i) = n • x.val :=
      funext fun i ↦ Nat.cast_smul_eq_nsmul ℝ n (x.val i)
    exact heq ▸ isQuasiTwoCauchySeq_smul (n : ℝ) x.isCauchy⟩
  zsmul k x := ⟨k • x.val, by
    have heq : (fun i ↦ (k : ℝ) • x.val i) = k • x.val :=
      funext fun i ↦ Int.cast_smul_eq_zsmul ℝ k (x.val i)
    exact heq ▸ isQuasiTwoCauchySeq_smul (k : ℝ) x.isCauchy⟩
  add_assoc _ _ _ := QuasiCauchySeq.ext (add_assoc _ _ _)
  zero_add _ := QuasiCauchySeq.ext (zero_add _)
  add_zero _ := QuasiCauchySeq.ext (add_zero _)
  add_comm _ _ := QuasiCauchySeq.ext (add_comm _ _)
  neg_add_cancel _ := QuasiCauchySeq.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := QuasiCauchySeq.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := QuasiCauchySeq.ext (zero_smul ℕ _)
  nsmul_succ n x := QuasiCauchySeq.ext (succ_nsmul x.val n)
  zsmul_zero' _ := QuasiCauchySeq.ext (zero_smul ℤ _)
  zsmul_succ' n x := QuasiCauchySeq.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := QuasiCauchySeq.ext (SubNegMonoid.zsmul_neg' n x.val)

/-- Pointwise real vector-space structure on Cauchy sequences `QuasiCauchySeq X`. -/
instance : Module ℝ (QuasiCauchySeq X) where
  smul c x := ⟨c • x.val, isQuasiTwoCauchySeq_smul c x.isCauchy⟩
  one_smul _ := QuasiCauchySeq.ext (one_smul ℝ _)
  mul_smul _ _ _ := QuasiCauchySeq.ext (mul_smul _ _ _)
  smul_zero _ := QuasiCauchySeq.ext (smul_zero _)
  smul_add _ _ _ := QuasiCauchySeq.ext (smul_add _ _ _)
  add_smul _ _ _ := QuasiCauchySeq.ext (add_smul _ _ _)
  zero_smul _ := QuasiCauchySeq.ext (zero_smul ℝ _)

@[simp, grind =]
theorem QuasiCauchySeq.val_zero : ((0 : QuasiCauchySeq X).val) = 0 := rfl

@[simp, grind =]
theorem QuasiCauchySeq.val_add (x y : QuasiCauchySeq X) : ((x + y).val) = x.val + y.val := rfl

@[simp, grind =]
theorem QuasiCauchySeq.val_neg (x : QuasiCauchySeq X) : ((-x).val) = -x.val := rfl

@[simp, grind =]
theorem QuasiCauchySeq.val_sub (x y : QuasiCauchySeq X) : ((x - y).val) = x.val - y.val := rfl

@[simp, grind =]
theorem QuasiCauchySeq.val_smul (c : ℝ) (x : QuasiCauchySeq X) :
    ((c • x).val) = c • x.val := rfl

/-- Equality characterization in `QuasiTwoCompletion X` via `QuasiCauchyEquiv`. -/
theorem QuasiTwoCompletion.mk_eq_iff {x y : QuasiCauchySeq X} :
    QuasiTwoCompletion.mk x = QuasiTwoCompletion.mk y ↔ QuasiCauchyEquiv x.val y.val :=
  Quotient.eq (r := quasiCauchySetoid X)

/-- Surjectivity of the quotient projection `QuasiTwoCompletion.mk`. -/
theorem QuasiTwoCompletion.mk_surjective :
    Function.Surjective (QuasiTwoCompletion.mk (X := X)) :=
  Quotient.mk_surjective

/-- Induced additive commutative group structure on `QuasiTwoCompletion X`. -/
instance : AddCommGroup (QuasiTwoCompletion X) where
  zero := QuasiTwoCompletion.mk 0
  add := Quotient.map₂ (· + ·) fun _ _ hx _ _ hy ↦ quasiCauchyEquiv_add hx hy
  neg := Quotient.map (-·) fun x y hxy ↦ by
    have h := quasiCauchyEquiv_smul (-1 : ℝ) hxy
    have hx : (fun n ↦ (-1 : ℝ) • x.val n) = (-x).val := funext fun n ↦ neg_one_smul ℝ (x.val n)
    have hy : (fun n ↦ (-1 : ℝ) • y.val n) = (-y).val := funext fun n ↦ neg_one_smul ℝ (y.val n)
    change QuasiCauchyEquiv (-x).val (-y).val
    rwa [hx, hy] at h
  sub := Quotient.map₂ (· - ·) fun x₁ x₂ hx y₁ y₂ hy ↦ by
    have hneg := quasiCauchyEquiv_smul (-1 : ℝ) hy
    have hy₁ : (fun n ↦ (-1 : ℝ) • y₁.val n) = -y₁.val := funext fun n ↦ neg_one_smul ℝ (y₁.val n)
    have hy₂ : (fun n ↦ (-1 : ℝ) • y₂.val n) = -y₂.val := funext fun n ↦ neg_one_smul ℝ (y₂.val n)
    rw [hy₁, hy₂] at hneg
    have h := quasiCauchyEquiv_add hx hneg
    have hs₁ : (fun n ↦ x₁.val n + (-y₁.val) n) = (x₁ - y₁).val :=
      funext fun n ↦ (sub_eq_add_neg (x₁.val n) (y₁.val n)).symm
    have hs₂ : (fun n ↦ x₂.val n + (-y₂.val) n) = (x₂ - y₂).val :=
      funext fun n ↦ (sub_eq_add_neg (x₂.val n) (y₂.val n)).symm
    change QuasiCauchyEquiv (x₁ - y₁).val (x₂ - y₂).val
    rwa [hs₁, hs₂] at h
  nsmul n := Quotient.map (n • ·) fun x y hxy ↦ by
    have h := quasiCauchyEquiv_smul (n : ℝ) hxy
    have hx : (fun i ↦ (n : ℝ) • x.val i) = (n • x).val :=
      funext fun i ↦ Nat.cast_smul_eq_nsmul ℝ n (x.val i)
    have hy : (fun i ↦ (n : ℝ) • y.val i) = (n • y).val :=
      funext fun i ↦ Nat.cast_smul_eq_nsmul ℝ n (y.val i)
    change QuasiCauchyEquiv (n • x).val (n • y).val
    rwa [hx, hy] at h
  zsmul k := Quotient.map (k • ·) fun x y hxy ↦ by
    have h := quasiCauchyEquiv_smul (k : ℝ) hxy
    have hx : (fun i ↦ (k : ℝ) • x.val i) = (k • x).val :=
      funext fun i ↦ Int.cast_smul_eq_zsmul ℝ k (x.val i)
    have hy : (fun i ↦ (k : ℝ) • y.val i) = (k • y).val :=
      funext fun i ↦ Int.cast_smul_eq_zsmul ℝ k (y.val i)
    change QuasiCauchyEquiv (k • x).val (k • y).val
    rwa [hx, hy] at h
  add_assoc a b c := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    obtain ⟨y, rfl⟩ := QuasiTwoCompletion.mk_surjective b
    obtain ⟨z, rfl⟩ := QuasiTwoCompletion.mk_surjective c
    exact congrArg QuasiTwoCompletion.mk (add_assoc x y z)
  zero_add a := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    exact congrArg QuasiTwoCompletion.mk (zero_add x)
  add_zero a := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    exact congrArg QuasiTwoCompletion.mk (add_zero x)
  add_comm a b := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    obtain ⟨y, rfl⟩ := QuasiTwoCompletion.mk_surjective b
    exact congrArg QuasiTwoCompletion.mk (add_comm x y)
  neg_add_cancel a := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    exact congrArg QuasiTwoCompletion.mk (neg_add_cancel x)
  sub_eq_add_neg a b := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    obtain ⟨y, rfl⟩ := QuasiTwoCompletion.mk_surjective b
    exact congrArg QuasiTwoCompletion.mk (sub_eq_add_neg x y)
  nsmul_zero a := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    exact congrArg QuasiTwoCompletion.mk (zero_smul ℕ x)
  nsmul_succ n a := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    exact congrArg QuasiTwoCompletion.mk (succ_nsmul x n)
  zsmul_zero' a := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    exact congrArg QuasiTwoCompletion.mk (zero_smul ℤ x)
  zsmul_succ' n a := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    exact congrArg QuasiTwoCompletion.mk (SubNegMonoid.zsmul_succ' n x)
  zsmul_neg' n a := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    exact congrArg QuasiTwoCompletion.mk (SubNegMonoid.zsmul_neg' n x)

/-- Induced real vector-space structure on `QuasiTwoCompletion X`. -/
instance : Module ℝ (QuasiTwoCompletion X) where
  smul c := Quotient.map (c • ·) fun _ _ hxy ↦ quasiCauchyEquiv_smul c hxy
  one_smul a := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    exact congrArg QuasiTwoCompletion.mk (one_smul ℝ x)
  mul_smul c d a := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    exact congrArg QuasiTwoCompletion.mk (mul_smul c d x)
  smul_zero c := congrArg QuasiTwoCompletion.mk (smul_zero c)
  smul_add c a b := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    obtain ⟨y, rfl⟩ := QuasiTwoCompletion.mk_surjective b
    exact congrArg QuasiTwoCompletion.mk (smul_add c x y)
  add_smul c d a := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    exact congrArg QuasiTwoCompletion.mk (add_smul c d x)
  zero_smul a := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective a
    exact congrArg QuasiTwoCompletion.mk (zero_smul ℝ x)

@[simp, grind =]
theorem QuasiTwoCompletion.mk_zero : QuasiTwoCompletion.mk (0 : QuasiCauchySeq X) = 0 := rfl

@[simp, grind =]
theorem QuasiTwoCompletion.mk_add (x y : QuasiCauchySeq X) :
    QuasiTwoCompletion.mk (x + y) = QuasiTwoCompletion.mk x + QuasiTwoCompletion.mk y := rfl

@[simp, grind =]
theorem QuasiTwoCompletion.mk_neg (x : QuasiCauchySeq X) :
    QuasiTwoCompletion.mk (-x) = -QuasiTwoCompletion.mk x := rfl

@[simp, grind =]
theorem QuasiTwoCompletion.mk_sub (x y : QuasiCauchySeq X) :
    QuasiTwoCompletion.mk (x - y) = QuasiTwoCompletion.mk x - QuasiTwoCompletion.mk y := rfl

@[simp, grind =]
theorem QuasiTwoCompletion.mk_smul (c : ℝ) (x : QuasiCauchySeq X) :
    QuasiTwoCompletion.mk (c • x) = c • QuasiTwoCompletion.mk x := rfl

end QuotientSpace

/-! ### Theorem 7 and Theorem 9: Pseudo Quasi 2-Norm on the Completion -/

section CompletionQuasiTwoNorm

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [PseudoQuasiTwoNormedSpace ℝ X]

/-- Equivalent pairs of Cauchy sequences have the same limit of `quasiTwoNorm ℝ (x n) (y n)`. -/
theorem tendsto_quasiTwoNorm_pair_congr
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X)
    {x a y b : ℕ → X} (hx : IsQuasiTwoCauchySeq x) (ha : IsQuasiTwoCauchySeq a)
    (hy : IsQuasiTwoCauchySeq y) (hb : IsQuasiTwoCauchySeq b)
    (hxa : QuasiCauchyEquiv x a) (hyb : QuasiCauchyEquiv y b)
    {L₁ L₂ : ℝ}
    (hL₁ : Filter.Tendsto (fun n ↦ quasiTwoNorm ℝ (x n) (y n)) Filter.atTop (𝓝 L₁))
    (hL₂ : Filter.Tendsto (fun n ↦ quasiTwoNorm ℝ (a n) (b n)) Filter.atTop (𝓝 L₂)) :
    L₁ = L₂ := by
  have hdiff : Filter.Tendsto
      (fun n ↦ |quasiTwoNorm ℝ (x n) (y n) - quasiTwoNorm ℝ (a n) (b n)|)
      Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hA : IsQuasiTwoBounded (Set.range x ∪ Set.range a) :=
      isQuasiTwoBounded_union (isQuasiTwoBounded_range_of_cauchySeq hx)
        (isQuasiTwoBounded_range_of_cauchySeq ha)
    have hB : IsQuasiTwoBounded (Set.range y ∪ Set.range b) :=
      isQuasiTwoBounded_union (isQuasiTwoBounded_range_of_cauchySeq hy)
        (isQuasiTwoBounded_range_of_cauchySeq hb)
    obtain ⟨U, hU, hU_spec⟩ :=
      (isUniformlyContinuousOnBoundedQuasiTwoNorm_iff.mp huc) _ _ hA hB ε hε
    obtain ⟨N₁, hN₁⟩ := quasiCauchyEquiv_iff.mp hxa U hU
    obtain ⟨N₂, hN₂⟩ := quasiCauchyEquiv_iff.mp hyb U hU
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_abs]
    exact hU_spec (x n) (Or.inl ⟨n, rfl⟩) (a n) (Or.inr ⟨n, rfl⟩)
      (y n) (Or.inl ⟨n, rfl⟩) (b n) (Or.inr ⟨n, rfl⟩)
      (hN₁ n (le_trans (le_max_left _ _) hn)) (hN₂ n (le_trans (le_max_right _ _) hn))
  have hlim : Filter.Tendsto
      (fun n ↦ |quasiTwoNorm ℝ (x n) (y n) - quasiTwoNorm ℝ (a n) (b n)|)
      Filter.atTop (𝓝 |L₁ - L₂|) :=
    (hL₁.sub hL₂).abs
  have habs : |L₁ - L₂| = 0 := tendsto_nhds_unique hlim hdiff
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

/-- `Filter.limUnder` of `n ↦ quasiTwoNorm ℝ (x n) (y n)` depends only on the equivalence
classes of `x` and `y`. -/
theorem limUnder_quasiTwoNorm_pair_congr
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X)
    {x a y b : ℕ → X} (hx : IsQuasiTwoCauchySeq x) (ha : IsQuasiTwoCauchySeq a)
    (hy : IsQuasiTwoCauchySeq y) (hb : IsQuasiTwoCauchySeq b)
    (hxa : QuasiCauchyEquiv x a) (hyb : QuasiCauchyEquiv y b) :
    Filter.limUnder Filter.atTop (fun n ↦ quasiTwoNorm ℝ (x n) (y n)) =
      Filter.limUnder Filter.atTop (fun n ↦ quasiTwoNorm ℝ (a n) (b n)) := by
  obtain ⟨L₁, hL₁⟩ := tendsto_quasiTwoNorm_pair_of_cauchySeq huc hx hy
  obtain ⟨L₂, hL₂⟩ := tendsto_quasiTwoNorm_pair_of_cauchySeq huc ha hb
  rw [hL₁.limUnder_eq, hL₂.limUnder_eq]
  exact tendsto_quasiTwoNorm_pair_congr huc hx ha hy hb hxa hyb hL₁ hL₂

/-- The limit functional `(xHat, yHat) ↦ lim_{n → ∞} quasiTwoNorm ℝ (x n) (y n)` on
`QuasiTwoCompletion X`. -/
noncomputable def completionQuasiTwoNorm
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X)
    (xHat yHat : QuasiTwoCompletion X) : ℝ :=
  Quotient.liftOn₂ xHat yHat
    (fun x y ↦ Filter.limUnder Filter.atTop (fun n ↦ quasiTwoNorm ℝ (x.val n) (y.val n)))
    fun x₁ y₁ x₂ y₂ hx hy ↦
      limUnder_quasiTwoNorm_pair_congr huc x₁.isCauchy x₂.isCauchy y₁.isCauchy y₂.isCauchy hx hy

@[simp, grind =]
theorem completionQuasiTwoNorm_mk
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X)
    (x y : QuasiCauchySeq X) :
    completionQuasiTwoNorm huc (QuasiTwoCompletion.mk x) (QuasiTwoCompletion.mk y) =
      Filter.limUnder Filter.atTop (fun n ↦ quasiTwoNorm ℝ (x.val n) (y.val n)) := by
  unfold completionQuasiTwoNorm
  rfl

/-- Convergence of `n ↦ quasiTwoNorm ℝ (x.val n) (y.val n)` to `completionQuasiTwoNorm`. -/
theorem tendsto_completionQuasiTwoNorm_mk
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X)
    (x y : QuasiCauchySeq X) :
    Filter.Tendsto (fun n ↦ quasiTwoNorm ℝ (x.val n) (y.val n)) Filter.atTop
      (𝓝 (completionQuasiTwoNorm huc (QuasiTwoCompletion.mk x) (QuasiTwoCompletion.mk y))) := by
  obtain ⟨L, hL⟩ := tendsto_quasiTwoNorm_pair_of_cauchySeq huc x.isCauchy y.isCauchy
  rw [completionQuasiTwoNorm_mk, hL.limUnder_eq]
  exact hL

/-- Under `IsUniformlyContinuousOnBoundedQuasiTwoNorm X`, `completionQuasiTwoNorm huc` endows
`QuasiTwoCompletion X` with a `PseudoQuasiTwoNormedSpace ℝ` structure having the same
quasi-triangle constant `quasiConst ℝ X`. -/
@[instance_reducible]
noncomputable def quasiTwoCompletionPseudoQuasi
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X) :
    PseudoQuasiTwoNormedSpace ℝ (QuasiTwoCompletion X) where
  quasiTwoNorm' := completionQuasiTwoNorm huc
  quasiConst' := quasiConst ℝ X
  one_le_quasiConst' := one_le_quasiConst (𝕜 := ℝ) (E := X)
  quasiTwoNorm_eq_zero_of_not_linearIndependent' {xHat yHat} hdep := by
    classical
    by_cases hx0 : xHat = 0
    · subst hx0
      obtain ⟨y, rfl⟩ := QuasiTwoCompletion.mk_surjective yHat
      have hlim := tendsto_completionQuasiTwoNorm_mk huc 0 y
      have hzero :
          Filter.Tendsto (fun n ↦ quasiTwoNorm ℝ ((0 : QuasiCauchySeq X).val n) (y.val n))
            Filter.atTop (𝓝 0) := by
        simp only [QuasiCauchySeq.val_zero, Pi.zero_apply, quasiTwoNorm_zero_left]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim hzero
    · rw [LinearIndependent.pair_iff' hx0, not_forall] at hdep
      obtain ⟨c, hc⟩ := hdep
      rw [not_not] at hc
      rw [← hc]
      obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective xHat
      change completionQuasiTwoNorm huc (QuasiTwoCompletion.mk x)
        (QuasiTwoCompletion.mk (c • x)) = 0
      have hlim := tendsto_completionQuasiTwoNorm_mk huc x (c • x)
      have hzero : Filter.Tendsto (fun n ↦ quasiTwoNorm ℝ (x.val n) ((c • x).val n))
          Filter.atTop (𝓝 0) := by
        simp only [QuasiCauchySeq.val_smul, Pi.smul_apply, quasiTwoNorm_smul_right,
          quasiTwoNorm_self, mul_zero]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim hzero
  quasiTwoNorm_comm' xHat yHat := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective xHat
    obtain ⟨y, rfl⟩ := QuasiTwoCompletion.mk_surjective yHat
    simp only [completionQuasiTwoNorm_mk, quasiTwoNorm_comm]
  quasiTwoNorm_smul_left' c xHat yHat := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective xHat
    obtain ⟨y, rfl⟩ := QuasiTwoCompletion.mk_surjective yHat
    change completionQuasiTwoNorm huc (QuasiTwoCompletion.mk (c • x)) (QuasiTwoCompletion.mk y) =
      ‖c‖ * completionQuasiTwoNorm huc (QuasiTwoCompletion.mk x) (QuasiTwoCompletion.mk y)
    have h1 := tendsto_completionQuasiTwoNorm_mk huc (c • x) y
    have h2 := (tendsto_completionQuasiTwoNorm_mk huc x y).const_mul ‖c‖
    have h2' : Filter.Tendsto (fun n ↦ quasiTwoNorm ℝ ((c • x).val n) (y.val n)) Filter.atTop
        (𝓝 (‖c‖ * completionQuasiTwoNorm huc (QuasiTwoCompletion.mk x)
          (QuasiTwoCompletion.mk y))) := by
      refine h2.congr fun n ↦ ?_
      simp only [QuasiCauchySeq.val_smul, Pi.smul_apply, quasiTwoNorm_smul_left]
    exact tendsto_nhds_unique h1 h2'
  quasiTwoNorm_add_le' xHat yHat zHat := by
    obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective xHat
    obtain ⟨y, rfl⟩ := QuasiTwoCompletion.mk_surjective yHat
    obtain ⟨z, rfl⟩ := QuasiTwoCompletion.mk_surjective zHat
    change completionQuasiTwoNorm huc (QuasiTwoCompletion.mk (x + y)) (QuasiTwoCompletion.mk z) ≤
      quasiConst ℝ X *
        (completionQuasiTwoNorm huc (QuasiTwoCompletion.mk x) (QuasiTwoCompletion.mk z) +
          completionQuasiTwoNorm huc (QuasiTwoCompletion.mk y) (QuasiTwoCompletion.mk z))
    have h1 := tendsto_completionQuasiTwoNorm_mk huc (x + y) z
    have hx := tendsto_completionQuasiTwoNorm_mk huc x z
    have hy := tendsto_completionQuasiTwoNorm_mk huc y z
    have hrhs : Filter.Tendsto
        (fun n ↦ quasiConst ℝ X *
          (quasiTwoNorm ℝ (x.val n) (z.val n) + quasiTwoNorm ℝ (y.val n) (z.val n)))
        Filter.atTop
        (𝓝 (quasiConst ℝ X *
          (completionQuasiTwoNorm huc (QuasiTwoCompletion.mk x) (QuasiTwoCompletion.mk z) +
            completionQuasiTwoNorm huc (QuasiTwoCompletion.mk y) (QuasiTwoCompletion.mk z)))) :=
      (hx.add hy).const_mul (quasiConst ℝ X)
    exact le_of_tendsto_of_tendsto h1 hrhs (Filter.Eventually.of_forall fun n ↦ by
      simpa only [QuasiCauchySeq.val_add, Pi.add_apply] using
        quasiTwoNorm_add_le (x.val n) (y.val n) (z.val n))

/-- Evaluation of `quasiTwoNorm ℝ` for `quasiTwoCompletionPseudoQuasi`. -/
theorem quasiTwoCompletionPseudoQuasi_apply
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X) (xHat yHat : QuasiTwoCompletion X) :
    @quasiTwoNorm ℝ (QuasiTwoCompletion X) _ _ _ (quasiTwoCompletionPseudoQuasi huc) xHat yHat =
      completionQuasiTwoNorm huc xHat yHat := by
  rw [quasiTwoNorm_def]
  rfl

/-- The quasi-triangle constant of `quasiTwoCompletionPseudoQuasi` equals `quasiConst ℝ X`. -/
theorem quasiTwoCompletionPseudoQuasi_quasiConst
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X) :
    @quasiConst ℝ (QuasiTwoCompletion X) _ _ _ (quasiTwoCompletionPseudoQuasi huc) =
      quasiConst ℝ X := by
  rw [quasiConst_def]
  rfl

end CompletionQuasiTwoNorm

/-! ### Isometric Embedding, Density (Theorem 10), and Completeness (Theorem 11) -/

section EmbeddingDensityCompleteness

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [PseudoQuasiTwoNormedSpace ℝ X]

/-- Induced `PseudoQuasiTwoNormedSpace ℝ` structure on a `Submodule ℝ E` by restriction along
`S.subtype`. -/
@[instance_reducible]
noncomputable def submodulePseudoQuasiTwoNormedSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [PseudoQuasiTwoNormedSpace ℝ E] (S : Submodule ℝ E) : PseudoQuasiTwoNormedSpace ℝ S where
  quasiTwoNorm' x y := quasiTwoNorm ℝ (x : E) (y : E)
  quasiConst' := quasiConst ℝ E
  one_le_quasiConst' := one_le_quasiConst (𝕜 := ℝ) (E := E)
  quasiTwoNorm_eq_zero_of_not_linearIndependent' {x y} hdep := by
    apply quasiTwoNorm_eq_zero_of_not_linearIndependent
    intro hli
    apply hdep
    have hcomp : (![(x : E), (y : E)]) = S.subtype ∘ ![x, y] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp] at hli
    exact hli.of_comp S.subtype
  quasiTwoNorm_comm' x y := quasiTwoNorm_comm (x : E) (y : E)
  quasiTwoNorm_smul_left' c x y := quasiTwoNorm_smul_left c (x : E) (y : E)
  quasiTwoNorm_add_le' x y z := quasiTwoNorm_add_le (x : E) (y : E) (z : E)

/-- Evaluation of `quasiTwoNorm ℝ` for `submodulePseudoQuasiTwoNormedSpace`. -/
theorem submodulePseudoQuasiTwoNormedSpace_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [PseudoQuasiTwoNormedSpace ℝ E] (S : Submodule ℝ E) (x y : S) :
    @quasiTwoNorm ℝ S _ _ _ (submodulePseudoQuasiTwoNormedSpace S) x y =
      quasiTwoNorm ℝ (x : E) (y : E) := by
  rw [quasiTwoNorm_def]
  rfl

/-- Canonical linear embedding `X →ₗ[ℝ] QuasiTwoCompletion X` sending `x` to the equivalence
class of the constant sequence `n ↦ x`. -/
def embedCompletion : X →ₗ[ℝ] QuasiTwoCompletion X where
  toFun x := QuasiTwoCompletion.mk ⟨fun _ ↦ x, isQuasiTwoCauchySeq_const x⟩
  map_add' x y := by
    change QuasiTwoCompletion.mk ⟨fun _ ↦ x + y, _⟩ =
      QuasiTwoCompletion.mk (⟨fun _ ↦ x, _⟩ + ⟨fun _ ↦ y, _⟩)
    rfl
  map_smul' c x := by
    change QuasiTwoCompletion.mk ⟨fun _ ↦ c • x, _⟩ =
      QuasiTwoCompletion.mk (c • ⟨fun _ ↦ x, _⟩)
    rfl

/-- Characterization of `embedCompletion` as the class of the constant sequence. -/
theorem embedCompletion_eq_mk (x : X) :
    embedCompletion x = QuasiTwoCompletion.mk ⟨fun _ : ℕ ↦ x, isQuasiTwoCauchySeq_const x⟩ := by
  unfold embedCompletion
  rfl

/-- Evaluation of `completionQuasiTwoNorm` on constant embeddings recovers `quasiTwoNorm ℝ`. -/
@[simp, grind =]
theorem completionQuasiTwoNorm_embedCompletion
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X) (x y : X) :
    completionQuasiTwoNorm huc (embedCompletion x) (embedCompletion y) = quasiTwoNorm ℝ x y := by
  change Filter.limUnder Filter.atTop (fun _ : ℕ ↦ quasiTwoNorm ℝ x y) = quasiTwoNorm ℝ x y
  exact tendsto_const_nhds.limUnder_eq

/-- Evaluation of `completionQuasiTwoNorm` against one embedded element `embedCompletion z`. -/
theorem tendsto_completionQuasiTwoNorm_embed_right
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X) (x : QuasiCauchySeq X) (z : X) :
    Filter.Tendsto (fun n ↦ quasiTwoNorm ℝ (x.val n) z) Filter.atTop
      (𝓝 (completionQuasiTwoNorm huc (QuasiTwoCompletion.mk x) (embedCompletion z))) :=
  tendsto_completionQuasiTwoNorm_mk huc x ⟨fun _ ↦ z, isQuasiTwoCauchySeq_const z⟩

/-- `embedCompletion` is a quasi `2`-isometry into
`(QuasiTwoCompletion X, completionQuasiTwoNorm huc)`. -/
theorem isQuasiTwoIsometry_embedCompletion
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X) :
    @IsQuasiTwoIsometry X (QuasiTwoCompletion X) _ _ _ _ _ (quasiTwoCompletionPseudoQuasi huc)
      embedCompletion := by
  rw [@isQuasiTwoIsometry_iff X (QuasiTwoCompletion X) _ _ _ _ _
    (quasiTwoCompletionPseudoQuasi huc)]
  intro x y
  rw [quasiTwoCompletionPseudoQuasi_apply, completionQuasiTwoNorm_embedCompletion]

/-- Injectivity of `embedCompletion` whenever `X` is a non-degenerate `QuasiTwoNormedSpace`. -/
theorem embedCompletion_injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    [QuasiTwoNormedSpace ℝ E] : Function.Injective (embedCompletion (X := E)) := by
  intro x y hxy
  have heq : QuasiCauchyEquiv (fun _ : ℕ ↦ x) (fun _ : ℕ ↦ y) :=
    QuasiTwoCompletion.mk_eq_iff.mp hxy
  rw [quasiCauchyEquiv_iff_forall_tendsto] at heq
  by_contra hne
  obtain ⟨b, hb⟩ := exists_quasiTwoNorm_pos_of_ne_zero (𝕜 := ℝ) (sub_ne_zero.mpr hne)
  have h0 : quasiTwoNorm ℝ (x - y) b = 0 := tendsto_nhds_unique tendsto_const_nhds (heq b)
  exact hb.ne' h0

/-- When `E` is a `QuasiTwoNormedSpace ℝ E`, `E` and the embedded subspace
`LinearMap.range (embedCompletion (X := E))` are isometric quasi `2`-normed spaces. -/
theorem areIsometricQuasiTwoNormed_range_embedCompletion {E : Type*} [AddCommGroup E] [Module ℝ E]
    [QuasiTwoNormedSpace ℝ E] (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm E) :
    @AreIsometricQuasiTwoNormed E (LinearMap.range (embedCompletion (X := E))) _ _ _ _ _
      (@submodulePseudoQuasiTwoNormedSpace (QuasiTwoCompletion E) _ _
        (quasiTwoCompletionPseudoQuasi huc) (LinearMap.range (embedCompletion (X := E)))) := by
  let _ : PseudoQuasiTwoNormedSpace ℝ (QuasiTwoCompletion E) :=
    quasiTwoCompletionPseudoQuasi huc
  let instSub := submodulePseudoQuasiTwoNormedSpace (LinearMap.range (embedCompletion (X := E)))
  rw [@areIsometricQuasiTwoNormed_iff E (LinearMap.range (embedCompletion (X := E))) _ _ _ _ _
    instSub]
  let e := LinearEquiv.ofInjective (embedCompletion (X := E)) embedCompletion_injective
  refine ⟨e, e.bijective, ?_⟩
  rw [@isQuasiTwoIsometry_iff E (LinearMap.range (embedCompletion (X := E))) _ _ _ _ _ instSub]
  intro x y
  rw [@submodulePseudoQuasiTwoNormedSpace_apply (QuasiTwoCompletion E) _ _
    (quasiTwoCompletionPseudoQuasi huc) (LinearMap.range (embedCompletion (X := E))) (e x) (e y),
    quasiTwoCompletionPseudoQuasi_apply]
  exact completionQuasiTwoNorm_embedCompletion huc x y

/-- For every element `xHat = QuasiTwoCompletion.mk x`, the embedded sequence
`k ↦ embedCompletion (x.val k)` converges to `xHat` in `QuasiTwoCompletion X`. -/
theorem quasiTwoTendsto_embedCompletion_of_rep
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X) (x : QuasiCauchySeq X) :
    @QuasiTwoTendsto (QuasiTwoCompletion X) _ _ (quasiTwoCompletionPseudoQuasi huc)
      (fun k ↦ embedCompletion (x.val k)) (QuasiTwoCompletion.mk x) := by
  let _ : PseudoQuasiTwoNormedSpace ℝ (QuasiTwoCompletion X) := quasiTwoCompletionPseudoQuasi huc
  rw [quasiTwoTendsto_iff_tendsto, tendsto_quasiTwoNormTopology_iff]
  intro zHat
  obtain ⟨z, rfl⟩ := QuasiTwoCompletion.mk_surjective zHat
  rw [Metric.tendsto_atTop]
  intro ε hε
  let A : Set X := {w : X | ∃ i j : ℕ, w = x.val i - x.val j}
  have hA : IsQuasiTwoBounded A := by
    rw [isQuasiTwoBounded_iff]
    intro u
    obtain ⟨M, hM⟩ := bddAbove_quasiTwoNorm_of_isQuasiTwoCauchySeq x.isCauchy u
    refine ⟨quasiConst ℝ X * (max M 0 + max M 0), ?_⟩
    rintro _ ⟨w, ⟨i, j, rfl⟩, rfl⟩
    have hi : quasiTwoNorm ℝ (x.val i) u ≤ max M 0 := le_trans (hM ⟨i, rfl⟩) (le_max_left _ _)
    have hj : quasiTwoNorm ℝ (x.val j) u ≤ max M 0 := le_trans (hM ⟨j, rfl⟩) (le_max_left _ _)
    have hK := quasiConst_pos (𝕜 := ℝ) (E := X)
    calc
      quasiTwoNorm ℝ (x.val i - x.val j) u
        = quasiTwoNorm ℝ (x.val i + (-x.val j)) u := by rw [sub_eq_add_neg]
      _ ≤ quasiConst ℝ X * (quasiTwoNorm ℝ (x.val i) u + quasiTwoNorm ℝ (-x.val j) u) :=
          quasiTwoNorm_add_le _ _ u
      _ = quasiConst ℝ X * (quasiTwoNorm ℝ (x.val i) u + quasiTwoNorm ℝ (x.val j) u) := by
          rw [quasiTwoNorm_neg_left]
      _ ≤ quasiConst ℝ X * (max M 0 + max M 0) := by gcongr
  have hB : IsQuasiTwoBounded (Set.range z.val) := isQuasiTwoBounded_range_of_cauchySeq z.isCauchy
  obtain ⟨U, hU, hU_spec⟩ :=
    (isUniformlyContinuousOnBoundedQuasiTwoNorm_iff.mp huc)
      A (Set.range z.val) hA hB (ε / 2) (half_pos hε)
  obtain ⟨F, r, hr, hFU⟩ := mem_nhds_zero_quasiTwoNormTopology_iff.mp hU
  have hx_ev := isQuasiTwoCauchySeq_iff_forall_pos.mp x.isCauchy
  choose N hN using fun w ↦ hx_ev w r hr
  refine ⟨F.sup N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (quasiTwoNorm_nonneg _ _)]
  have hdiff_eq : embedCompletion (x.val k) - QuasiTwoCompletion.mk x =
      QuasiTwoCompletion.mk (⟨fun _ ↦ x.val k, isQuasiTwoCauchySeq_const (x.val k)⟩ - x) := by
    change QuasiTwoCompletion.mk ⟨fun _ ↦ x.val k, isQuasiTwoCauchySeq_const (x.val k)⟩ -
        QuasiTwoCompletion.mk x =
      QuasiTwoCompletion.mk (⟨fun _ ↦ x.val k, isQuasiTwoCauchySeq_const (x.val k)⟩ - x)
    exact (QuasiTwoCompletion.mk_sub _ x).symm
  rw [quasiTwoCompletionPseudoQuasi_apply, hdiff_eq]
  have hlim := tendsto_completionQuasiTwoNorm_mk huc
    (⟨fun _ ↦ x.val k, isQuasiTwoCauchySeq_const (x.val k)⟩ - x) z
  have hle_half : completionQuasiTwoNorm huc
      (QuasiTwoCompletion.mk (⟨fun _ ↦ x.val k, isQuasiTwoCauchySeq_const (x.val k)⟩ - x))
      (QuasiTwoCompletion.mk z) ≤ ε / 2 := by
    refine le_of_tendsto hlim ?_
    rw [Filter.eventually_atTop]
    refine ⟨F.sup N, fun n hn ↦ ?_⟩
    have hsub_mem : x.val k - x.val n ∈ U := hFU fun w hw ↦
      hN w k (le_trans (Finset.le_sup hw) hk) n (le_trans (Finset.le_sup hw) hn)
    have h0_mem : (0 : X) ∈ U := hFU (zero_mem_quasiTwoNormBall F hr)
    have hlt := hU_spec (x.val k - x.val n) ⟨k, n, rfl⟩ 0 ⟨0, 0, by simp⟩ (z.val n) ⟨n, rfl⟩
      (z.val n) ⟨n, rfl⟩ (by simpa only [sub_zero] using hsub_mem)
      (by simpa only [sub_self] using h0_mem)
    rw [quasiTwoNorm_zero_left, sub_zero, abs_of_nonneg (quasiTwoNorm_nonneg _ _)] at hlt
    change quasiTwoNorm ℝ (x.val k - x.val n) (z.val n) ≤ ε / 2
    exact hlt.le
  linarith

/-- The range of `embedCompletion` is dense in `QuasiTwoCompletion X` with respect to
`quasiTwoNormTopology ℝ (QuasiTwoCompletion X)`. -/
theorem denseRange_embedCompletion
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X) :
    @DenseRange (QuasiTwoCompletion X)
      (@quasiTwoNormTopology ℝ (QuasiTwoCompletion X) _ _ _ (quasiTwoCompletionPseudoQuasi huc))
      X embedCompletion := by
  let instQ := quasiTwoCompletionPseudoQuasi huc
  let _ : TopologicalSpace (QuasiTwoCompletion X) :=
    @quasiTwoNormTopology ℝ (QuasiTwoCompletion X) _ _ _ instQ
  intro xHat
  obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective xHat
  have htend : Filter.Tendsto (fun k ↦ embedCompletion (x.val k)) Filter.atTop
      (𝓝 (QuasiTwoCompletion.mk x)) :=
    (@quasiTwoTendsto_iff_tendsto (QuasiTwoCompletion X) _ _ instQ
      (fun k ↦ embedCompletion (x.val k)) (QuasiTwoCompletion.mk x)).mp
      (quasiTwoTendsto_embedCompletion_of_rep huc x)
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ ⟨x.val k, rfl⟩)

/-- The topological closure of `Set.range embedCompletion` equals `Set.univ` in
`QuasiTwoCompletion X`. -/
theorem closure_range_embedCompletion
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X) :
    @closure (QuasiTwoCompletion X)
      (@quasiTwoNormTopology ℝ (QuasiTwoCompletion X) _ _ _ (quasiTwoCompletionPseudoQuasi huc))
      (Set.range (embedCompletion (X := X))) = Set.univ :=
  let _ := @quasiTwoNormTopology ℝ (QuasiTwoCompletion X) _ _ _ (quasiTwoCompletionPseudoQuasi huc)
  (denseRange_embedCompletion huc).closure_range

private lemma tendsto_finset_sum_real {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} {b : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (b i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      have hfa : Filter.Tendsto (f a) l (𝓝 (b a)) := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (b i)) :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert ha] using hfa.add (ih hfs)

/-- Lifting the finite dominating bound from `IsContinuousAtZeroQuasiTwoNorm X` to
`QuasiTwoCompletion X`. -/
private lemma completion_finset_sum_bound
    (h0 : IsContinuousAtZeroQuasiTwoNorm X)
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X) :
    ∃ (F : Finset X) (C : ℝ), 0 < C ∧
      ∀ xHat yHat : QuasiTwoCompletion X,
        completionQuasiTwoNorm huc xHat yHat ≤
          C * (∑ z ∈ F, completionQuasiTwoNorm huc xHat (embedCompletion z)) *
            (∑ z ∈ F, completionQuasiTwoNorm huc yHat (embedCompletion z)) := by
  obtain ⟨F, C, hC, hbound⟩ := exists_finset_sum_bound_of_isContinuousAtZero h0
  refine ⟨F, C, hC, fun xHat yHat ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuasiTwoCompletion.mk_surjective xHat
  obtain ⟨y, rfl⟩ := QuasiTwoCompletion.mk_surjective yHat
  have hlhs := tendsto_completionQuasiTwoNorm_mk huc x y
  have hsum_x : Filter.Tendsto (fun n ↦ ∑ z ∈ F, quasiTwoNorm ℝ (x.val n) z) Filter.atTop
      (𝓝 (∑ z ∈ F, completionQuasiTwoNorm huc (QuasiTwoCompletion.mk x) (embedCompletion z))) :=
    tendsto_finset_sum_real F fun z _ ↦ tendsto_completionQuasiTwoNorm_embed_right huc x z
  have hsum_y : Filter.Tendsto (fun n ↦ ∑ z ∈ F, quasiTwoNorm ℝ (y.val n) z) Filter.atTop
      (𝓝 (∑ z ∈ F, completionQuasiTwoNorm huc (QuasiTwoCompletion.mk y) (embedCompletion z))) :=
    tendsto_finset_sum_real F fun z _ ↦ tendsto_completionQuasiTwoNorm_embed_right huc y z
  have hrhs : Filter.Tendsto
      (fun n ↦ C * (∑ z ∈ F, quasiTwoNorm ℝ (x.val n) z) * (∑ z ∈ F, quasiTwoNorm ℝ (y.val n) z))
      Filter.atTop
      (𝓝 (C * (∑ z ∈ F, completionQuasiTwoNorm huc (QuasiTwoCompletion.mk x) (embedCompletion z)) *
        (∑ z ∈ F, completionQuasiTwoNorm huc (QuasiTwoCompletion.mk y) (embedCompletion z)))) :=
    (hsum_x.const_mul C).mul hsum_y
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (Filter.Eventually.of_forall fun n ↦ hbound (x.val n) (y.val n))

private lemma exists_completion_approx_seq
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X) (F : Finset X)
    (a : ℕ → QuasiTwoCompletion X) :
    ∃ c : ℕ → X, ∀ n : ℕ, ∀ z ∈ F,
      completionQuasiTwoNorm huc (a n - embedCompletion (c n)) (embedCompletion z) <
        1 / ((n : ℝ) + 1) := by
  let _ : PseudoQuasiTwoNormedSpace ℝ (QuasiTwoCompletion X) := quasiTwoCompletionPseudoQuasi huc
  have happrox : ∀ n : ℕ, ∃ k : ℕ, ∃ r : QuasiCauchySeq X,
      QuasiTwoCompletion.mk r = a n ∧ ∀ z ∈ F,
        completionQuasiTwoNorm huc (a n - embedCompletion (r.val k)) (embedCompletion z) <
          1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨r, hr⟩ := QuasiTwoCompletion.mk_surjective (a n)
    have htend := quasiTwoTendsto_embedCompletion_of_rep huc r
    rw [quasiTwoTendsto_iff_tendsto, tendsto_quasiTwoNormTopology_iff] at htend
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hfin : ∀ z ∈ F, ∃ Kz : ℕ, ∀ k ≥ Kz,
        completionQuasiTwoNorm huc (a n - embedCompletion (r.val k)) (embedCompletion z) <
          1 / ((n : ℝ) + 1) := by
      intro z _
      obtain ⟨Kz, hKz⟩ :=
        Metric.tendsto_atTop.mp (htend (embedCompletion z)) (1 / ((n : ℝ) + 1)) hpos
      refine ⟨Kz, fun k hk ↦ ?_⟩
      have hsub := hKz k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (quasiTwoNorm_nonneg _ _),
        quasiTwoNorm_sub_rev, quasiTwoCompletionPseudoQuasi_apply] at hsub
      simpa only [hr] using hsub
    choose Kz hKz using hfin
    let k₀ : ℕ := F.attach.sup fun z ↦ Kz z.1 z.2
    refine ⟨k₀, r, hr, fun z hz ↦ hKz z hz k₀ ?_⟩
    exact Finset.le_sup (f := fun w : F ↦ Kz w.1 w.2) (Finset.mem_attach F ⟨z, hz⟩)
  choose k r _ hk_approx using happrox
  exact ⟨fun n ↦ (r n).val (k n), hk_approx⟩

private lemma completion_sum_bound_lt_eps
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X) (F : Finset X) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ xHat yHat : QuasiTwoCompletion X,
      completionQuasiTwoNorm huc xHat yHat ≤
        C * (∑ z ∈ F, completionQuasiTwoNorm huc xHat (embedCompletion z)) *
          (∑ z ∈ F, completionQuasiTwoNorm huc yHat (embedCompletion z)))
    {xHat yHat : QuasiTwoCompletion X} {ε : ℝ} (hε : 0 < ε)
    (hsum : ∑ z ∈ F, completionQuasiTwoNorm huc xHat (embedCompletion z) <
      ε / (C * (∑ z ∈ F, completionQuasiTwoNorm huc yHat (embedCompletion z) + 1) *
        ((F.card : ℝ) + 1))) :
    completionQuasiTwoNorm huc xHat yHat < ε := by
  let _ : PseudoQuasiTwoNormedSpace ℝ (QuasiTwoCompletion X) := quasiTwoCompletionPseudoQuasi huc
  let M : ℝ := ∑ z ∈ F, completionQuasiTwoNorm huc yHat (embedCompletion z) + 1
  have hsum_y_nn : 0 ≤ ∑ z ∈ F, completionQuasiTwoNorm huc yHat (embedCompletion z) :=
    Finset.sum_nonneg fun z _ ↦ by
      rw [← quasiTwoCompletionPseudoQuasi_apply huc]
      exact quasiTwoNorm_nonneg _ _
  have hM_pos : 0 < M := by linarith
  let δ : ℝ := ε / (C * M * ((F.card : ℝ) + 1))
  have hsum_y_lt : ∑ z ∈ F, completionQuasiTwoNorm huc yHat (embedCompletion z) < M := by
    dsimp [M]; linarith
  have hprod_lt : C * (∑ z ∈ F, completionQuasiTwoNorm huc xHat (embedCompletion z)) *
      (∑ z ∈ F, completionQuasiTwoNorm huc yHat (embedCompletion z)) < C * δ * M := by
    have h1 : C * (∑ z ∈ F, completionQuasiTwoNorm huc xHat (embedCompletion z)) < C * δ :=
      mul_lt_mul_of_pos_left hsum hC
    exact mul_lt_mul' h1.le hsum_y_lt hsum_y_nn (by positivity)
  have hCδM : C * δ * M ≤ ε := by
    dsimp [δ]
    have hcard_ge : 1 ≤ (F.card : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) F.card
      linarith
    calc
      C * (ε / (C * M * ((F.card : ℝ) + 1))) * M
        = ε / ((F.card : ℝ) + 1) := by field_simp [hC.ne', hM_pos.ne']
      _ ≤ ε / 1 := div_le_div_of_nonneg_left hε.le zero_lt_one hcard_ge
      _ = ε := div_one ε
  exact (hbound xHat yHat).trans_lt (hprod_lt.trans_le hCδM)

private lemma completion_approx_seq_cauchy
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X) (F : Finset X) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ xHat yHat : QuasiTwoCompletion X,
      completionQuasiTwoNorm huc xHat yHat ≤
        C * (∑ z ∈ F, completionQuasiTwoNorm huc xHat (embedCompletion z)) *
          (∑ z ∈ F, completionQuasiTwoNorm huc yHat (embedCompletion z)))
    {a : ℕ → QuasiTwoCompletion X}
    (ha : @IsQuasiTwoCauchySeq (QuasiTwoCompletion X) _ _ (quasiTwoCompletionPseudoQuasi huc) a)
    {c : ℕ → X}
    (hc : ∀ n : ℕ, ∀ z ∈ F,
      completionQuasiTwoNorm huc (a n - embedCompletion (c n)) (embedCompletion z) <
        1 / ((n : ℝ) + 1)) :
    IsQuasiTwoCauchySeq c := by
  let _ : PseudoQuasiTwoNormedSpace ℝ (QuasiTwoCompletion X) := quasiTwoCompletionPseudoQuasi huc
  rw [isQuasiTwoCauchySeq_iff_forall_pos]
  intro w ε hε
  let K : ℝ := quasiConst ℝ X
  have hK_pos : 0 < K := quasiConst_pos (𝕜 := ℝ) (E := X)
  have hK_ge : 1 ≤ K := one_le_quasiConst (𝕜 := ℝ) (E := X)
  let M : ℝ := ∑ z ∈ F, completionQuasiTwoNorm huc (embedCompletion w) (embedCompletion z) + 1
  let δ : ℝ := ε / (C * M * ((F.card : ℝ) + 1))
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ z ∈ F, completionQuasiTwoNorm huc (embedCompletion w) (embedCompletion z) :=
      Finset.sum_nonneg fun z _ ↦ by
        rw [← quasiTwoCompletionPseudoQuasi_apply huc]
        exact quasiTwoNorm_nonneg _ _
    linarith
  have hδ_pos : 0 < δ := by positivity
  let η : ℝ := δ / (3 * K ^ 2 * ((F.card : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n ≥ N₁, (1 : ℝ) / ((n : ℝ) + 1) < η := by
    obtain ⟨N₁, hN₁'⟩ := exists_nat_one_div_lt hη_pos
    exact ⟨N₁, fun n hn ↦ lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hN₁'⟩
  have ha_ev := isQuasiTwoCauchySeq_iff_forall_pos.mp ha
  have ha_F : ∀ z ∈ F, ∃ Nz : ℕ, ∀ m ≥ Nz, ∀ n ≥ Nz,
      completionQuasiTwoNorm huc (a m - a n) (embedCompletion z) < η := by
    intro z _
    simpa only [quasiTwoCompletionPseudoQuasi_apply] using ha_ev (embedCompletion z) η hη_pos
  choose Nz hNz using ha_F
  let N₂ : ℕ := F.attach.sup fun z ↦ Nz z.1 z.2
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have hcw : quasiTwoNorm ℝ (c m - c n) w =
      completionQuasiTwoNorm huc (embedCompletion (c m) - embedCompletion (c n))
        (embedCompletion w) := by
    rw [← map_sub, completionQuasiTwoNorm_embedCompletion]
  rw [hcw]
  refine completion_sum_bound_lt_eps huc F hC hbound hε ?_
  have hterm : ∀ z ∈ F,
      completionQuasiTwoNorm huc (embedCompletion (c m) - embedCompletion (c n))
        (embedCompletion z) < δ / ((F.card : ℝ) + 1) := by
    intro z hz
    have h1 : completionQuasiTwoNorm huc (embedCompletion (c m) - a m) (embedCompletion z) < η := by
      have hsub : completionQuasiTwoNorm huc (embedCompletion (c m) - a m) (embedCompletion z) =
          completionQuasiTwoNorm huc (a m - embedCompletion (c m)) (embedCompletion z) := by
        simp only [← quasiTwoCompletionPseudoQuasi_apply huc]
        exact quasiTwoNorm_sub_rev _ _ _
      rw [hsub]
      exact (hc m z hz).trans (hN₁ m (le_trans (le_max_left _ _) hm))
    have h2 : completionQuasiTwoNorm huc (a n - embedCompletion (c n)) (embedCompletion z) < η :=
      (hc n z hz).trans (hN₁ n (le_trans (le_max_left _ _) hn))
    have hN₂_le : Nz z hz ≤ N₂ :=
      Finset.le_sup (f := fun u : F ↦ Nz u.1 u.2) (Finset.mem_attach F ⟨z, hz⟩)
    have h3 : completionQuasiTwoNorm huc (a m - a n) (embedCompletion z) < η :=
      hNz z hz m (le_trans hN₂_le (le_trans (le_max_right _ _) hm))
        n (le_trans hN₂_le (le_trans (le_max_right _ _) hn))
    have hsplit1 : embedCompletion (c m) - embedCompletion (c n) =
        (embedCompletion (c m) - a m) + (a m - embedCompletion (c n)) :=
      (sub_add_sub_cancel _ _ _).symm
    have hsplit2 : a m - embedCompletion (c n) =
        (a m - a n) + (a n - embedCompletion (c n)) :=
      (sub_add_sub_cancel _ _ _).symm
    have htri1 := quasiTwoNorm_add_le (𝕜 := ℝ)
      (embedCompletion (c m) - a m) (a m - embedCompletion (c n)) (embedCompletion z)
    have htri2 := quasiTwoNorm_add_le (𝕜 := ℝ)
      (a m - a n) (a n - embedCompletion (c n)) (embedCompletion z)
    rw [← hsplit1] at htri1
    rw [← hsplit2] at htri2
    simp only [quasiTwoCompletionPseudoQuasi_apply, quasiTwoCompletionPseudoQuasi_quasiConst]
      at htri1 htri2
    have hK1 :
        K * completionQuasiTwoNorm huc (embedCompletion (c m) - a m) (embedCompletion z) ≤
          K ^ 2 * completionQuasiTwoNorm huc (embedCompletion (c m) - a m) (embedCompletion z) := by
      have hnn :
          0 ≤ completionQuasiTwoNorm huc (embedCompletion (c m) - a m) (embedCompletion z) := by
        rw [← quasiTwoCompletionPseudoQuasi_apply huc]
        exact quasiTwoNorm_nonneg _ _
      exact mul_le_mul_of_nonneg_right (by nlinarith) hnn
    have hbound_K : completionQuasiTwoNorm huc
        (embedCompletion (c m) - embedCompletion (c n)) (embedCompletion z) ≤
        K ^ 2 * (completionQuasiTwoNorm huc (embedCompletion (c m) - a m) (embedCompletion z) +
          completionQuasiTwoNorm huc (a m - a n) (embedCompletion z) +
          completionQuasiTwoNorm huc (a n - embedCompletion (c n)) (embedCompletion z)) := by
      nlinarith
    have hlt_3K :
        K ^ 2 * (completionQuasiTwoNorm huc (embedCompletion (c m) - a m) (embedCompletion z) +
          completionQuasiTwoNorm huc (a m - a n) (embedCompletion z) +
          completionQuasiTwoNorm huc (a n - embedCompletion (c n)) (embedCompletion z)) <
          K ^ 2 * (η + η + η) := by
      have hKsq_pos : 0 < K ^ 2 := by positivity
      gcongr
    have heq_3K : K ^ 2 * (η + η + η) = δ / ((F.card : ℝ) + 1) := by
      dsimp [η]
      field_simp [hK_pos.ne', show (F.card : ℝ) + 1 ≠ 0 by positivity]
      ring
    linarith
  calc
    ∑ z ∈ F, completionQuasiTwoNorm huc (embedCompletion (c m) - embedCompletion (c n))
        (embedCompletion z)
      ≤ ∑ _z ∈ F, (δ / ((F.card : ℝ) + 1)) := Finset.sum_le_sum fun z hz ↦ (hterm z hz).le
    _ = (F.card : ℝ) * (δ / ((F.card : ℝ) + 1)) := by simp
    _ < ((F.card : ℝ) + 1) * (δ / ((F.card : ℝ) + 1)) := by gcongr; exact lt_add_one _
    _ = δ := by field_simp [show (F.card : ℝ) + 1 ≠ 0 by positivity]

/-- Under `IsContinuousAtZeroQuasiTwoNorm X` and `IsUniformlyContinuousOnBoundedQuasiTwoNorm X`,
every Cauchy sequence in `QuasiTwoCompletion X` converges to some element of
`QuasiTwoCompletion X`. -/
theorem complete_quasiTwoCompletion
    (h0 : IsContinuousAtZeroQuasiTwoNorm X)
    (huc : IsUniformlyContinuousOnBoundedQuasiTwoNorm X) :
    @IsCompleteQuasiTwoNormed (QuasiTwoCompletion X) _ _
      (quasiTwoCompletionPseudoQuasi huc) := by
  let _ : PseudoQuasiTwoNormedSpace ℝ (QuasiTwoCompletion X) := quasiTwoCompletionPseudoQuasi huc
  obtain ⟨F, C, hC, hbound⟩ := completion_finset_sum_bound h0 huc
  rw [isCompleteQuasiTwoNormed_iff]
  intro a ha
  obtain ⟨c, hc⟩ := exists_completion_approx_seq huc F a
  have hc_cauchy := completion_approx_seq_cauchy huc F hC hbound ha hc
  let cSeq : QuasiCauchySeq X := ⟨c, hc_cauchy⟩
  let aHat : QuasiTwoCompletion X := QuasiTwoCompletion.mk cSeq
  refine ⟨aHat, ?_⟩
  rw [quasiTwoTendsto_iff_tendsto, tendsto_quasiTwoNormTopology_iff]
  intro bHat
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := ∑ z ∈ F, completionQuasiTwoNorm huc bHat (embedCompletion z) + 1
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ z ∈ F, completionQuasiTwoNorm huc bHat (embedCompletion z) :=
      Finset.sum_nonneg fun z _ ↦ by
        rw [← quasiTwoCompletionPseudoQuasi_apply huc]
        exact quasiTwoNorm_nonneg _ _
    linarith
  let δ : ℝ := ε / (C * M * ((F.card : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  let K : ℝ := quasiConst ℝ X
  have hK_pos : 0 < K := quasiConst_pos (𝕜 := ℝ) (E := X)
  let η : ℝ := δ / (2 * K * ((F.card : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n ≥ N₁, (1 : ℝ) / ((n : ℝ) + 1) < η := by
    obtain ⟨N₁, hN₁'⟩ := exists_nat_one_div_lt hη_pos
    exact ⟨N₁, fun n hn ↦ lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hN₁'⟩
  have hc_lim := quasiTwoTendsto_embedCompletion_of_rep huc cSeq
  rw [quasiTwoTendsto_iff_tendsto, tendsto_quasiTwoNormTopology_iff] at hc_lim
  have hc_F : ∀ z ∈ F, ∃ Nz : ℕ, ∀ n ≥ Nz,
      completionQuasiTwoNorm huc (embedCompletion (c n) - aHat) (embedCompletion z) < η := by
    intro z _
    obtain ⟨Nz, hNz⟩ := Metric.tendsto_atTop.mp (hc_lim (embedCompletion z)) η hη_pos
    refine ⟨Nz, fun n hn ↦ ?_⟩
    have hsub := hNz n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (quasiTwoNorm_nonneg _ _),
      quasiTwoCompletionPseudoQuasi_apply] at hsub
    exact hsub
  choose Nz hNz using hc_F
  let N₂ : ℕ := F.attach.sup fun z ↦ Nz z.1 z.2
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (quasiTwoNorm_nonneg _ _),
    quasiTwoCompletionPseudoQuasi_apply]
  refine completion_sum_bound_lt_eps huc F hC hbound hε ?_
  have hterm : ∀ z ∈ F,
      completionQuasiTwoNorm huc (a n - aHat) (embedCompletion z) < δ / ((F.card : ℝ) + 1) := by
    intro z hz
    have h1 : completionQuasiTwoNorm huc (a n - embedCompletion (c n)) (embedCompletion z) < η :=
      (hc n z hz).trans (hN₁ n (le_trans (le_max_left _ _) hn))
    have hN₂_le : Nz z hz ≤ N₂ :=
      Finset.le_sup (f := fun u : F ↦ Nz u.1 u.2) (Finset.mem_attach F ⟨z, hz⟩)
    have h2 :
        completionQuasiTwoNorm huc (embedCompletion (c n) - aHat) (embedCompletion z) < η :=
      hNz z hz n (le_trans hN₂_le (le_trans (le_max_right _ _) hn))
    have hsplit : a n - aHat = (a n - embedCompletion (c n)) + (embedCompletion (c n) - aHat) :=
      (sub_add_sub_cancel _ _ _).symm
    have htri := quasiTwoNorm_add_le (𝕜 := ℝ)
      (a n - embedCompletion (c n)) (embedCompletion (c n) - aHat) (embedCompletion z)
    rw [← hsplit] at htri
    simp only [quasiTwoCompletionPseudoQuasi_apply, quasiTwoCompletionPseudoQuasi_quasiConst]
      at htri
    have hlt_2K :
        K * (completionQuasiTwoNorm huc (a n - embedCompletion (c n)) (embedCompletion z) +
          completionQuasiTwoNorm huc (embedCompletion (c n) - aHat) (embedCompletion z)) <
          K * (η + η) := by gcongr
    have heq_2K : K * (η + η) = δ / ((F.card : ℝ) + 1) := by
      dsimp [η]
      field_simp [hK_pos.ne', show (F.card : ℝ) + 1 ≠ 0 by positivity]
      ring
    linarith
  calc
    ∑ z ∈ F, completionQuasiTwoNorm huc (a n - aHat) (embedCompletion z)
      ≤ ∑ _z ∈ F, (δ / ((F.card : ℝ) + 1)) := Finset.sum_le_sum fun z hz ↦ (hterm z hz).le
    _ = (F.card : ℝ) * (δ / ((F.card : ℝ) + 1)) := by simp
    _ < ((F.card : ℝ) + 1) * (δ / ((F.card : ℝ) + 1)) := by gcongr; exact lt_add_one _
    _ = δ := by field_simp [show (F.card : ℝ) + 1 ≠ 0 by positivity]

/-- Bundled completeness of `QuasiTwoCompletion X` assuming `IsBoundedlyUniformlyContinuous X`. -/
theorem complete_quasiTwoCompletion_of_isBoundedlyUniformlyContinuous
    (hbuc : IsBoundedlyUniformlyContinuous X) :
    @IsCompleteQuasiTwoNormed (QuasiTwoCompletion X) _ _
      (quasiTwoCompletionPseudoQuasi (isBoundedlyUniformlyContinuous_iff.mp hbuc).2) :=
  complete_quasiTwoCompletion (isBoundedlyUniformlyContinuous_iff.mp hbuc).1
    (isBoundedlyUniformlyContinuous_iff.mp hbuc).2

end EmbeddingDensityCompleteness

end Papers.arxiv_1201_1319
