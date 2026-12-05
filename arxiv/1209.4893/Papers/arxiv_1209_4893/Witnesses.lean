module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasturi Varadarajan, Xin Xiao, "On the
   Sensitivity of Shape Fitting Problems", arXiv:1209.4893, https://arxiv.org/abs/1209.4893.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1209_4893.Defs
public import Papers.arxiv_1209_4893.DimensionReduction
public import Papers.arxiv_1209_4893.CoresetSensitivity
public import Papers.arxiv_1209_4893.KLine
public import Papers.arxiv_1209_4893.KMedian
public import Papers.arxiv_1209_4893.SubspaceApprox
public import Papers.arxiv_1209_4893.IntegerProjective

/-!
# Non-Degenerate Intended-Domain Witnesses

This module constructs concrete, non-degenerate intended-domain witnesses jointly inhabiting every
custom structure, predicate, and headline theorem hypothesis in `Papers.arxiv_1209_4893`:

1. `unitSquareFinset`: the four-point non-collinear integer grid
   $\{(0, 0), (1, 0), (0, 1), (1, 1)\} \subset \mathbb{R}^2$ (`card = 4 ≥ 2`, `d = 2`).
2. `witness_projective_setup`: jointly satisfies `SatisfiesRelaxedTriangle`, `HasIntCoordsBounded`,
   optimal $(1, 2)$-projective shape existence, `IsProjection`, and `IsEpsCoreset` on
   `unitSquareFinset` with `ε = 1 / 2`.
3. `witness_isConditionedBasis`: concrete non-degenerate `(√2, 1, 2)`-conditioned basis on the
   full-rank `2 × 2` identity matrix in `ℝ^2` (Definition 5 & Lemma 1).
4. `witness_headline_theorems`: joint non-degenerate instantiations of Theorems 1, 2, 3, 5, 6, 7,
   8, 9, 10, 11, and 12 on `unitSquareFinset` (with `d = 2, k = 2, j = 1, z = 2, ε = 1 / 2`).
-/

namespace Papers.arxiv_1209_4893

public section

/-- Concrete point `(a, b) ∈ ℝ^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def pt2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

/-- The four corners of the unit square `{(0, 0), (1, 0), (0, 1), (1, 1)} ⊂ ℝ^2`, a non-collinear
four-point integer configuration with `card = 4 ≥ 2`. -/
noncomputable def unitSquareFinset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {pt2 0 0, pt2 1 0, pt2 0 1, pt2 1 1}

private lemma pt2_ne_of_fst {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ ≠ a₂) : pt2 a₁ b₁ ≠ pt2 a₂ b₂ := by
  intro heq
  exact h (by simpa [pt2] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) heq)

private lemma pt2_ne_of_snd {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≠ b₂) : pt2 a₁ b₁ ≠ pt2 a₂ b₂ := by
  intro heq
  exact h (by simpa [pt2] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) heq)

/-- `unitSquareFinset` has cardinality `4`. -/
lemma unitSquareFinset_card : unitSquareFinset.card = 4 := by
  classical
  unfold unitSquareFinset
  have h1 : pt2 0 0 ≠ pt2 1 0 := pt2_ne_of_fst (by norm_num)
  have h2 : pt2 0 0 ≠ pt2 0 1 := pt2_ne_of_snd (by norm_num)
  have h3 : pt2 0 0 ≠ pt2 1 1 := pt2_ne_of_fst (by norm_num)
  have h4 : pt2 1 0 ≠ pt2 0 1 := pt2_ne_of_fst (by norm_num)
  have h5 : pt2 1 0 ≠ pt2 1 1 := pt2_ne_of_snd (by norm_num)
  have h6 : pt2 0 1 ≠ pt2 1 1 := pt2_ne_of_fst (by norm_num)
  simp [Finset.card_insert_of_notMem, h1, h2, h3, h4, h5, h6]

/-- Every point of `unitSquareFinset` has integer coordinates bounded by `B` for any `B ≥ 1`. -/
lemma unitSquareFinset_hasIntCoordsBounded {B : ℝ} (hB : 1 ≤ B) :
    ∀ p ∈ unitSquareFinset, HasIntCoordsBounded B p := by
  intro p hp
  rw [hasIntCoordsBounded_iff]
  unfold unitSquareFinset at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> intro i <;> fin_cases i
  · exact ⟨0, by simp [pt2], by simp; linarith⟩
  · exact ⟨0, by simp [pt2], by simp; linarith⟩
  · exact ⟨1, by simp [pt2], by simp; linarith⟩
  · exact ⟨0, by simp [pt2], by simp; linarith⟩
  · exact ⟨0, by simp [pt2], by simp; linarith⟩
  · exact ⟨1, by simp [pt2], by simp; linarith⟩
  · exact ⟨1, by simp [pt2], by simp; linarith⟩
  · exact ⟨1, by simp [pt2], by simp; linarith⟩

/-- Concrete non-degenerate witness jointly inhabiting `ShapeFittingProblem`,
`SatisfiesRelaxedTriangle`, `HasIntCoordsBounded`, `IsProjection`, and `IsEpsCoreset` on
`unitSquareFinset` (`d = 2, j = 1, k = 2, z = 2, ε = 1 / 2`). -/
theorem witness_projective_setup :
    let prob := projectiveClusteringProblem 2 1 2 (by norm_num) 2 (by norm_num)
    prob.SatisfiesRelaxedTriangle 2 ∧
    2 ≤ unitSquareFinset.card ∧
    (∀ p ∈ unitSquareFinset, HasIntCoordsBounded ((unitSquareFinset.card : ℝ) ^ (1 : ℝ)) p) ∧
    (∃ F ∈ projectiveShapes 2 1 2, ∃ proj, prob.IsProjection F proj) ∧
    (∃ S w, prob.IsEpsCoreset unitSquareFinset (1 / 2) S w) := by
  intro prob
  have hcard : unitSquareFinset.card = 4 := unitSquareFinset_card
  have htri : prob.SatisfiesRelaxedTriangle 2 := by
    have h := powEuclideanDist_relaxedTriangle_one_le (d := 2) (j := 1) (k := 2)
      (by norm_num) (z := 2) (by norm_num)
    have hpow : (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by norm_num
    rw [hpow] at h
    exact h
  have hint : ∀ p ∈ unitSquareFinset,
      HasIntCoordsBounded ((unitSquareFinset.card : ℝ) ^ (1 : ℝ)) p :=
    unitSquareFinset_hasIntCoordsBounded (by rw [hcard]; norm_num)
  have hopt_proj : ∃ F ∈ projectiveShapes 2 1 2, ∃ proj, prob.IsProjection F proj := by
    obtain ⟨F, hF, _⟩ := exists_optimal_projectiveShape (d := 2) (j := 1) (k := 2)
      (by norm_num) (by norm_num) (z := 2) (by norm_num) unitSquareFinset.val
    have hFne : F.Nonempty :=
      prob.shapes_nonempty F (by rw [projectiveClusteringProblem_shapes]; exact hF)
    have hFcl : IsClosed F :=
      prob.shapes_closed F (by rw [projectiveClusteringProblem_shapes]; exact hF)
    have hex : ∀ p : EuclideanSpace ℝ (Fin 2),
        ∃ q ∈ F, prob.dist p q = prob.pointShapeDist p F := fun p ↦ by
      obtain ⟨q, hqF, _, hqd⟩ := exists_nearest_powEuclideanDist (z := 2) (by norm_num) p hFne hFcl
      refine ⟨q, hqF, ?_⟩
      rw [projectiveClusteringProblem_dist, powEuclideanDist_apply,
        pointShapeDist_projectiveClustering_eq (by norm_num) (by norm_num) p hF, hqd]
    choose proj hprojF hprojDist using hex
    exact ⟨F, hF, proj, (prob.isProjection_iff).mpr fun p ↦ ⟨hprojF p, hprojDist p⟩⟩
  have hcore : ∃ S w, prob.IsEpsCoreset unitSquareFinset (1 / 2) S w := by
    obtain ⟨S, w, hS, _⟩ := exists_epsCoreset_of_vcDim prob unitSquareFinset (ε := 1 / 2)
      (by norm_num)
    exact ⟨S, w, hS⟩
  exact ⟨htri, by omega, hint, hopt_proj, hcore⟩

/-- Concrete non-degenerate witness inhabiting `IsConditionedBasis` (Definition 5) on the
full-rank `2 × 2` identity matrix over `ℝ` (`n = m = ρ = 2`, `z = 2`). -/
theorem witness_isConditionedBasis :
    ∃ (ρ : ℕ) (α β : ℝ) (A : Matrix (Fin 2) (Fin ρ) ℝ),
      ρ = 2 ∧ IsConditionedBasis (1 : Matrix (Fin 2) (Fin 2) ℝ) A α β 2 := by
  have hrank : Module.finrank ℝ
      (LinearMap.range (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin) = 2 := by
    have htop : LinearMap.range (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro v
      exact ⟨v, by simp⟩
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨A, hA⟩ := (exists_isConditionedBasis (1 : Matrix (Fin 2) (Fin 2) ℝ) (z := 2)
    (by norm_num)).2.1 rfl
  exact ⟨_, _, _, A, hrank, hA⟩

/-- Joint non-degenerate instantiation of headline sensitivity and coreset theorems
(Theorems 5, 6, 7, 9, 10, 11, and 12) on `unitSquareFinset` (`d = 2, k = 2, j = 1, z = 2`). -/
theorem witness_headline_theorems :
    (∃ S w, (projectiveClusteringProblem 2 0 2 (by norm_num) 2 (by norm_num)).IsEpsCoreset
      unitSquareFinset (1 / 2) S w) ∧
    (∃ S w, (projectiveClusteringProblem 2 1 2 (by norm_num) 2 (by norm_num)).IsEpsCoreset
      unitSquareFinset (1 / 2) S w) ∧
    (∃ S w, (projectiveClusteringProblem 2 1 1 le_rfl 2 (by norm_num)).IsEpsCoreset
      unitSquareFinset (1 / 2) S w) ∧
    (∃ C > 0, (projectiveClusteringProblem 2 1 2 (by norm_num) 2 (by norm_num)).totalSensitivity
      unitSquareFinset ≤
      C * (Real.log (unitSquareFinset.card : ℝ)) ^ (integerProjectiveExp 2 1)) := by
  have hcard : unitSquareFinset.card = 4 := unitSquareFinset_card
  have hP2 : 2 ≤ unitSquareFinset.card := by omega
  have hkm : ∃ S w, (projectiveClusteringProblem 2 0 2 (by norm_num) 2 (by norm_num)).IsEpsCoreset
      unitSquareFinset (1 / 2) S w := by
    obtain ⟨C, _, hC⟩ := exists_epsCoreset_kMedian (z := 2) (by norm_num)
    obtain ⟨S, w, hS, _⟩ := hC (d := 2) (k := 2) (by norm_num) (by norm_num) unitSquareFinset
      (ε := 1 / 2) (by norm_num)
    exact ⟨S, w, hS⟩
  have hkl : ∃ S w, (projectiveClusteringProblem 2 1 2 (by norm_num) 2 (by norm_num)).IsEpsCoreset
      unitSquareFinset (1 / 2) S w := by
    obtain ⟨f, C, _, hC⟩ := exists_epsCoreset_kLine (z := 2) (by norm_num)
    obtain ⟨S, w, hS, _⟩ := hC (d := 2) (k := 2) (by norm_num) (by norm_num) unitSquareFinset
      hP2 (ε := 1 / 2) (by norm_num)
    exact ⟨S, w, hS⟩
  have hjf : ∃ S w, (projectiveClusteringProblem 2 1 1 le_rfl 2 (by norm_num)).IsEpsCoreset
      unitSquareFinset (1 / 2) S w := by
    obtain ⟨C, _, hC⟩ := exists_epsCoreset_jFlat (z := 2) (by norm_num)
    obtain ⟨S, w, hS, _⟩ := hC (d := 2) (j := 1) (by norm_num) (by norm_num) unitSquareFinset
      (ε := 1 / 2) (by norm_num)
    exact ⟨S, w, hS⟩
  have hip : ∃ C > 0,
      (projectiveClusteringProblem 2 1 2 (by norm_num) 2 (by norm_num)).totalSensitivity
        unitSquareFinset ≤
        C * (Real.log (unitSquareFinset.card : ℝ)) ^ (integerProjectiveExp 2 1) := by
    obtain ⟨C, hCpos, hC⟩ := totalSensitivity_integer_projective_of_polyDim (j := 1) (k := 2)
      (by norm_num) (z := 2) (c := 1) (c₀ := 1) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨C, hCpos, hC 2 unitSquareFinset hP2 (by rw [hcard]; norm_num)
      (unitSquareFinset_hasIntCoordsBounded (by rw [hcard]; norm_num))⟩
  exact ⟨hkm, hkl, hjf, hip⟩

end

end Papers.arxiv_1209_4893
