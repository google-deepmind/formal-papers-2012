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

public import Papers.arxiv_1209_4893.CoresetSensitivity
public import Papers.arxiv_1209_4893.EdwardsVaradarajan
public import Papers.arxiv_1209_4893.WarrenShattering

import Papers.arxiv_1209_4893.DimensionReduction
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# High-Dimensional Integer $(j, k)$-Projective Clustering (Section 7, Theorem 12)

This module formalizes Section 7 (Theorem 12, `main.tex:670-679`) of Varadarajan and Xiao,
*On the Sensitivity of Shape Fitting Problems* (`arXiv:1209.4893`), together with the coordinate-
rounding reduction noted in the proof of Theorem 12:

1. **Scale invariance (`multisetTotalSensitivity_smul_projectiveClustering`)**: multiplying a point
   multiset by any nonzero scalar preserves its $(j, k)$-projective clustering sensitivities.
2. **Coordinate rounding + Theorem 3 & 4 reduction**
   (`totalSensitivity_integer_projective_general`): for `OPT = 0`, the unified integer-subspace
   dimension-free `O((log n)^{f(k, j)})` bound; for `OPT > 0`, projecting onto an optimal shape
   `F^*`, rounding in an orthonormal basis of `W ⊇ F^*` to grid resolution
   `δ = h_opt / (n^{1/z} √(r_W + 1))` (with dimension-free `h_opt` from `IntegerGeometry.lean`),
   extending to an orthonormal basis of `G ⊇ W` of dimension `min (2k(j+1)) d` via Theorem 4, and
   rescaling by `δ⁻¹` yields `O((log ((d + 2) n))^{f(k, j)})` for all `d` with constant independent
   of `d` and exponent `f(k, j) = k^2 (2k(j+1) + 1) + 1` depending only on `k` and `j`.
3. **Theorem 12 — Total Sensitivity** (`totalSensitivity_integer_projective_of_polyDim` under
   `d ≤ n^{c₀}` with `C` independent of `d`, and `totalSensitivity_integer_projective` matching the
   exact quantifier order of `main.tex:671-673` for arbitrary fixed `d` with exponent `f(k, j)`
   independent of `d`).
4. **Theorem 12 — Unconditional $\varepsilon$-Coreset (`exists_epsCoreset_integer_projective`)**:
   for ALL `d : ℕ` (with `C` independent of `d`, `P`, and `ε`), every `P ⊂ [-n^c, n^c]^d ∩ ℤ^d`
   (`n ≥ 2`) admits an `ε`-coreset of size `≤ C * (log n)^{2 f(k, j)} * k * (j + 1) * d / ε^2`.
-/

open scoped InnerProductSpace

namespace Papers.arxiv_1209_4893

public section

/-- Explicit polylogarithmic sensitivity exponent `f(k, j)` for Theorem 12, depending only on the
number of flats `k` and flat dimension `j` (completely independent of ambient dimension `d`). -/
def integerProjectiveExp (k j : ℕ) : ℕ := k ^ 2 * (2 * k * (j + 1) + 1) + 1

/-! ### Scale Invariance and Auxiliary Orthonormal Basis Extension -/

section ScaleAndBasis

private lemma smul_map_isKFlat {d j : ℕ} {c : ℝ} (hc : c ≠ 0)
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) (hH : H.IsKFlat j) :
    (H.map (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d))
      c hc).toLinearMap.toAffineMap).IsKFlat j := by
  let e := LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d)) c hc
  rw [AffineSubspace.isKFlat_iff_finrank] at hH ⊢
  refine ⟨hH.1.image _, ?_⟩
  rw [AffineSubspace.map_direction]
  exact (LinearEquiv.finrank_map_eq e H.direction).trans hH.2

private lemma infDist_smul_image {d : ℕ} {c : ℝ}
    (p : EuclideanSpace ℝ (Fin d)) (S : Set (EuclideanSpace ℝ (Fin d))) (hS : S.Nonempty) :
    Metric.infDist (c • p) ((fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) '' S) =
      |c| * Metric.infDist p S := by
  have hS_img : ((fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) '' S).Nonempty := hS.image _
  let _ : Nonempty S := hS.to_subtype
  let _ : Nonempty ((fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) '' S : Set _) := hS_img.to_subtype
  apply le_antisymm
  · rw [Metric.infDist_eq_iInf (s := S), Real.mul_iInf_of_nonneg (abs_nonneg c)]
    refine le_ciInf fun y ↦ ?_
    have hmem : c • y.1 ∈ (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) '' S := ⟨y.1, y.2, rfl⟩
    have hd : dist (c • p) (c • y.1) = |c| * dist p y.1 := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact hd ▸ Metric.infDist_le_dist_of_mem hmem
  · rw [Metric.infDist_eq_iInf (s := (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) '' S)]
    refine le_ciInf fun z ↦ ?_
    rcases z.2 with ⟨y, hyS, hyz⟩
    have hd : dist (c • p) z.1 = |c| * dist p y := by
      rw [← hyz, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
    rw [hd]
    exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hyS) (abs_nonneg c)

/-- **Scale invariance**: multiplying every point in a multiset `P` by any nonzero scalar `c ≠ 0`
preserves its $(j, k)$-projective clustering total sensitivity. -/
theorem multisetTotalSensitivity_smul_projectiveClustering {d j k : ℕ} (hk : 1 ≤ k)
    {z c : ℝ} (hz : 0 < z) (hc : c ≠ 0) (P : Multiset (EuclideanSpace ℝ (Fin d))) :
    (projectiveClusteringProblem d j k hk z hz).multisetTotalSensitivity (P.map (c • ·)) =
      (projectiveClusteringProblem d j k hk z hz).multisetTotalSensitivity P := by
  set prob := projectiveClusteringProblem d j k hk z hz
  have hscale_shape : ∀ {t : ℝ} (ht : t ≠ 0), ∀ F ∈ projectiveShapes d j k,
      ((fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) '' F) ∈ projectiveShapes d j k ∧
      ∀ p : EuclideanSpace ℝ (Fin d),
        prob.pointShapeDist (t • p) ((fun x ↦ t • x) '' F) = |t| ^ z * prob.pointShapeDist p F := by
    intro t ht F hF
    rcases mem_projectiveShapes_iff.mp hF with ⟨H, hH, rfl⟩
    let e := LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d)) t ht
    have himg : ((fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) ''
        ⋃ s : Fin k, (H s : Set (EuclideanSpace ℝ (Fin d)))) =
        ⋃ s : Fin k, ((H s).map e.toLinearMap.toAffineMap : Set _) := by
      ext y
      simp only [Set.mem_image, Set.mem_iUnion, SetLike.mem_coe, AffineSubspace.mem_map]
      constructor
      · rintro ⟨x, ⟨s, hxs⟩, rfl⟩; exact ⟨s, x, hxs, rfl⟩
      · rintro ⟨s, x, hxs, rfl⟩; exact ⟨x, ⟨s, hxs⟩, rfl⟩
    have hmem_t : ((fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) ''
        ⋃ s : Fin k, (H s : Set (EuclideanSpace ℝ (Fin d)))) ∈ projectiveShapes d j k := by
      rw [himg]
      exact mem_projectiveShapes_iff.mpr
        ⟨fun s ↦ (H s).map e.toLinearMap.toAffineMap, fun s ↦ smul_map_isKFlat ht (H s) (hH s), rfl⟩
    refine ⟨hmem_t, fun p ↦ ?_⟩
    rw [pointShapeDist_projectiveClustering_eq hk hz (t • p) hmem_t,
      pointShapeDist_projectiveClustering_eq hk hz p hF]
    have hne : (⋃ s : Fin k, (H s : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := by
      obtain ⟨x, hx⟩ := (hH ⟨0, hk⟩).nonempty
      exact ⟨x, Set.mem_iUnion.mpr ⟨⟨0, hk⟩, hx⟩⟩
    rw [infDist_smul_image p _ hne, Real.mul_rpow (abs_nonneg t) Metric.infDist_nonneg]
  have hle_mem : ∀ {t : ℝ} (ht : t ≠ 0) (Q : Multiset (EuclideanSpace ℝ (Fin d)))
      {p : EuclideanSpace ℝ (Fin d)}, p ∈ Q →
      prob.multisetSensitivity (Q.map (t • ·)) (t • p) ≤ prob.multisetSensitivity Q p := by
    intro t ht Q p hpQ
    have ht_pos : 0 < |t| ^ z := Real.rpow_pos_of_pos (abs_pos.mpr ht) z
    refine prob.multisetSensitivity_le (prob.multisetSensitivity_nonneg Q p) fun F hF ↦ ?_
    rw [projectiveClusteringProblem_shapes] at hF
    obtain ⟨hFinv, _⟩ := hscale_shape (inv_ne_zero ht) F hF
    set F₀ := (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x) '' F
    have hF_back : ((fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) '' F₀) = F := by
      ext y; simp only [F₀, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hxF, rfl⟩, rfl⟩; rwa [smul_inv_smul₀ ht]
      · intro hyF; exact ⟨t⁻¹ • y, ⟨y, hyF, rfl⟩, smul_inv_smul₀ ht y⟩
    obtain ⟨_, hscale_F₀⟩ := hscale_shape ht F₀ hFinv
    have hpt_eq : ∀ q : EuclideanSpace ℝ (Fin d),
        prob.pointShapeDist (t • q) F = |t| ^ z * prob.pointShapeDist q F₀ := fun q ↦ by
      have := hscale_F₀ q; rwa [hF_back] at this
    have hcost_eq : prob.multisetCost (Q.map (t • ·)) F = |t| ^ z * prob.multisetCost Q F₀ := by
      rw [prob.multisetCost_eq_sum, prob.multisetCost_eq_sum, Multiset.map_map]
      have hmap : (Q.map (fun q ↦ prob.pointShapeDist (t • q) F)) =
          (Q.map fun q ↦ |t| ^ z * prob.pointShapeDist q F₀) :=
        Multiset.map_congr rfl fun q _ ↦ hpt_eq q
      change (Q.map (fun q ↦ prob.pointShapeDist (t • q) F)).sum = _
      rw [hmap]
      clear hpQ hmap
      induction Q using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add]
    rw [hpt_eq p, hcost_eq, ← mul_assoc, mul_comm (prob.multisetSensitivity Q p), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
    exact prob.pointShapeDist_le_multisetSensitivity_mul hpQ
      (by rw [projectiveClusteringProblem_shapes]; exact hFinv)
  have hpt_eq : ∀ p ∈ P,
      prob.multisetSensitivity (P.map (c • ·)) (c • p) = prob.multisetSensitivity P p := by
    intro p hp
    apply le_antisymm (hle_mem hc P hp)
    have hback := hle_mem (inv_ne_zero hc) (P.map (c • ·)) (Multiset.mem_map.mpr ⟨p, hp, rfl⟩)
    have hPback : (P.map (c • ·)).map (c⁻¹ • ·) = P := by
      rw [Multiset.map_map]
      simpa only [Multiset.map_id', Function.comp_def] using
        Multiset.map_congr rfl fun q _ ↦ inv_smul_smul₀ hc q
    rw [hPback, inv_smul_smul₀ hc p] at hback
    exact hback
  rw [prob.multisetTotalSensitivity_eq_sum, prob.multisetTotalSensitivity_eq_sum, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl hpt_eq)

/-- Extend a subspace `W` of dimension `rW ≤ m` and its orthonormal basis `bW` to a subspace
`G ≥ W` of dimension `m ≤ d` with an orthonormal basis `bG` whose first `rW` vectors agree with
`bW` and whose remaining vectors lie in `Wᗮ`. -/
private lemma exists_extending_orthonormalBasis {d m : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hWm : Module.finrank ℝ W ≤ m) (hmd : m ≤ d) :
    ∃ (G : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (bG : OrthonormalBasis (Fin m) ℝ G),
      W ≤ G ∧ Module.finrank ℝ G = m ∧
      ∀ (w : W) (t : Fin m),
        (bG.repr (G.orthogonalProjectionOnto w.1)).ofLp t =
          if ht : t.val < Module.finrank ℝ W then
            ((stdOrthonormalBasis ℝ W).repr w).ofLp ⟨t.val, ht⟩
          else 0 := by
  set rW := Module.finrank ℝ W
  let bW := stdOrthonormalBasis ℝ W
  have hsum := W.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hsum
  set rE := m - rW
  have hrE_le : rE ≤ Module.finrank ℝ (Wᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by omega
  let bPerp := stdOrthonormalBasis ℝ (Wᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
  let Eext : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range fun l : Fin rE ↦
      (bPerp (Fin.castLE hrE_le l) : EuclideanSpace ℝ (Fin d)))
  let G : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := W ⊔ Eext
  have hWleG : W ≤ G := le_sup_left
  have hEleG : Eext ≤ G := le_sup_right
  have hEleOrth : Eext ≤ Wᗮ := Submodule.span_le.mpr (by
    rintro _ ⟨l, rfl⟩; exact (bPerp (Fin.castLE hrE_le l)).2)
  have hdisj : W ⊓ Eext = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxW, hxE⟩
    exact (Submodule.mem_bot ℝ).mpr
      (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hxW (hEleOrth hxE)))
  have hE_orth : Orthonormal ℝ
      (fun l : Fin rE ↦ (bPerp (Fin.castLE hrE_le l) : EuclideanSpace ℝ (Fin d))) :=
    bPerp.orthonormal.comp (Fin.castLE hrE_le) (Fin.castLE_injective hrE_le)
  have hEdim : Module.finrank ℝ Eext = rE := by
    simpa only [Eext, Fintype.card_fin] using finrank_span_eq_card hE_orth.linearIndependent
  have hGdim : Module.finrank ℝ G = m := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W Eext
    rw [hdisj, finrank_bot ℝ, add_zero, hEdim] at h1
    change Module.finrank ℝ ↥(W ⊔ Eext) = m
    omega
  -- Explicit orthonormal vector family `vG : Fin m → G` extending `bW`.
  let vG : Fin m → G := fun t ↦
    if ht : t.val < rW then ⟨(bW ⟨t.val, ht⟩ : EuclideanSpace ℝ (Fin d)), hWleG (bW _).2⟩
    else ⟨(bPerp (Fin.castLE hrE_le ⟨t.val - rW, by omega⟩) : EuclideanSpace ℝ (Fin d)),
      hEleG (Submodule.subset_span ⟨⟨t.val - rW, by omega⟩, rfl⟩)⟩
  have hvG_orth : Orthonormal ℝ vG := by
    rw [orthonormal_iff_ite]
    intro t₁ t₂
    by_cases h1 : t₁.val < rW <;> by_cases h2 : t₂.val < rW
    · simp only [vG, h1, h2, ↓reduceDIte]
      change ⟪(bW ⟨t₁.val, h1⟩ : EuclideanSpace ℝ (Fin d)),
        (bW ⟨t₂.val, h2⟩ : EuclideanSpace ℝ (Fin d))⟫_ℝ = _
      have hbw := (orthonormal_iff_ite.mp bW.orthonormal) ⟨t₁.val, h1⟩ ⟨t₂.val, h2⟩
      change ⟪(bW ⟨t₁.val, h1⟩ : EuclideanSpace ℝ (Fin d)),
        (bW ⟨t₂.val, h2⟩ : EuclideanSpace ℝ (Fin d))⟫_ℝ = _ at hbw
      rw [hbw]
      by_cases heq : t₁ = t₂
      · subst heq; simp
      · have hne : (⟨t₁.val, h1⟩ : Fin rW) ≠ ⟨t₂.val, h2⟩ := fun h ↦
          heq (Fin.ext (congrArg (fun x : Fin rW ↦ x.val) h))
        simp [heq, hne]
    · simp only [vG, h1, h2, ↓reduceDIte]
      have hne : t₁ ≠ t₂ := fun h ↦ by subst h; exact h2 h1
      rw [ite_eq_right (fun h ↦ absurd h hne)]
      change ⟪(bW ⟨t₁.val, h1⟩ : EuclideanSpace ℝ (Fin d)),
        (bPerp (Fin.castLE hrE_le ⟨t₂.val - rW, by omega⟩) : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0
      exact Submodule.inner_right_of_mem_orthogonal (bW ⟨t₁.val, h1⟩).2
        (bPerp (Fin.castLE hrE_le ⟨t₂.val - rW, by omega⟩)).2
    · simp only [vG, h1, h2, ↓reduceDIte]
      have hne : t₁ ≠ t₂ := fun h ↦ by subst h; exact h1 h2
      rw [ite_eq_right (fun h ↦ absurd h hne)]
      change ⟪(bPerp (Fin.castLE hrE_le ⟨t₁.val - rW, by omega⟩) : EuclideanSpace ℝ (Fin d)),
        (bW ⟨t₂.val, h2⟩ : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0
      exact Submodule.inner_left_of_mem_orthogonal (bW ⟨t₂.val, h2⟩).2
        (bPerp (Fin.castLE hrE_le ⟨t₁.val - rW, by omega⟩)).2
    · simp only [vG, h1, h2, ↓reduceDIte]
      have hbp := (orthonormal_iff_ite.mp hE_orth) ⟨t₁.val - rW, by omega⟩ ⟨t₂.val - rW, by omega⟩
      change ⟪(bPerp (Fin.castLE hrE_le ⟨t₁.val - rW, by omega⟩) : EuclideanSpace ℝ (Fin d)),
        (bPerp (Fin.castLE hrE_le ⟨t₂.val - rW, by omega⟩) : EuclideanSpace ℝ (Fin d))⟫_ℝ = _
      rw [hbp]
      by_cases heq : t₁ = t₂
      · subst heq; simp
      · have hne : (⟨t₁.val - rW, by omega⟩ : Fin rE) ≠ ⟨t₂.val - rW, by omega⟩ := fun h ↦ by
          have hv := congrArg (fun x : Fin rE ↦ x.val) h
          dsimp only at hv; exact heq (Fin.ext (by omega))
        simp [heq, hne]
  have hvG_span : ⊤ ≤ Submodule.span ℝ (Set.range vG) := by
    have htop : Submodule.span ℝ (Set.range vG) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hvG_orth.linearIndependent, Fintype.card_fin, hGdim])
    exact htop.ge
  let bG : OrthonormalBasis (Fin m) ℝ G := OrthonormalBasis.mk hvG_orth hvG_span
  refine ⟨G, bG, hWleG, hGdim, fun w t ↦ ?_⟩
  have hproj_eq : G.orthogonalProjectionOnto w.1 = ⟨w.1, hWleG w.2⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w.1, hWleG w.2⟩
  rw [hproj_eq, bG.repr_apply_apply]
  have hbG_apply : bG t = vG t := by simp [bG]
  rw [hbG_apply]
  by_cases ht : t.val < rW
  · simp only [vG, ht, ↓reduceDIte]
    have hlt : t.val < Module.finrank ℝ W := ht
    simp only [hlt, ↓reduceDIte]
    change ⟪(bW ⟨t.val, ht⟩ : EuclideanSpace ℝ (Fin d)), w.1⟫_ℝ = _
    rw [bW.repr_apply_apply]
    rfl
  · simp only [vG, ht, ↓reduceDIte]
    have hnot : ¬ t.val < Module.finrank ℝ W := ht
    simp only [hnot, ↓reduceDIte]
    change ⟪(bPerp (Fin.castLE hrE_le ⟨t.val - rW, by omega⟩) : EuclideanSpace ℝ (Fin d)),
      w.1⟫_ℝ = 0
    exact Submodule.inner_left_of_mem_orthogonal w.2
      (bPerp (Fin.castLE hrE_le ⟨t.val - rW, by omega⟩)).2

end ScaleAndBasis

/-! ### High-Dimensional Coordinate Rounding and Theorem 12 Sensitivity Bounds -/

section Theorem12Sensitivity

private lemma exists_isProjection_projectiveShape {d j k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : F ∈ projectiveShapes d j k) :
    ∃ proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (projectiveClusteringProblem d j k hk z hz).IsProjection F proj := by
  set prob := projectiveClusteringProblem d j k hk z hz
  have hFne : F.Nonempty :=
    prob.shapes_nonempty F (by rw [projectiveClusteringProblem_shapes]; exact hF)
  have hFcl : IsClosed F :=
    prob.shapes_closed F (by rw [projectiveClusteringProblem_shapes]; exact hF)
  have hex : ∀ p : EuclideanSpace ℝ (Fin d),
      ∃ q ∈ F, prob.dist p q = prob.pointShapeDist p F := fun p ↦ by
    obtain ⟨q, hqF, _, hqd⟩ := exists_nearest_powEuclideanDist hz p hFne hFcl
    refine ⟨q, hqF, ?_⟩
    rw [projectiveClusteringProblem_dist, powEuclideanDist_apply,
      pointShapeDist_projectiveClustering_eq hk hz p hF, hqd]
  choose proj hprojF hprojDist using hex
  exact ⟨proj, (prob.isProjection_iff).mpr fun p ↦ ⟨hprojF p, hprojDist p⟩⟩

private lemma exists_zero_containing_projectiveShape {d j k : ℕ} (hk : 1 ≤ k) (hjd : j ≤ d) :
    ∃ F₀ ∈ projectiveShapes d j k, (0 : EuclideanSpace ℝ (Fin d)) ∈ F₀ := by
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range fun i : Fin j ↦
      EuclideanSpace.single (Fin.castLE hjd i) (1 : ℝ))
  have horth : Orthonormal ℝ (fun i : Fin j ↦
      EuclideanSpace.single (Fin.castLE hjd i) (1 : ℝ)) := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [EuclideanSpace.inner_single_left]
    simp only [RCLike.conj_to_real, one_mul, EuclideanSpace.single]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : Fin.castLE hjd a ≠ Fin.castLE hjd b := fun h ↦ hab (Fin.castLE_injective hjd h)
      simp [hab, hne]
  let H₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' 0 U
  have hH₀_flat : H₀.IsKFlat j := by
    rw [AffineSubspace.isKFlat_iff_finrank]
    refine ⟨AffineSubspace.mk'_nonempty _ _, ?_⟩
    rw [AffineSubspace.direction_mk']
    simpa only [Fintype.card_fin] using finrank_span_eq_card horth.linearIndependent
  refine ⟨⋃ _ : Fin k, (H₀ : Set (EuclideanSpace ℝ (Fin d))),
    mem_projectiveShapes_iff.mpr ⟨fun _ ↦ H₀, fun _ ↦ hH₀_flat, rfl⟩,
    Set.mem_iUnion.mpr ⟨⟨0, hk⟩, AffineSubspace.self_mem_mk' 0 U⟩⟩

private lemma abs_intFloor_le (x : ℝ) : |((Int.floor x : ℤ) : ℝ)| ≤ |x| + 1 := by
  have h1 : (Int.floor x : ℝ) ≤ x := Int.floor_le x
  have h2 : x < (Int.floor x : ℝ) + 1 := Int.lt_floor_add_one x
  rw [abs_le]
  constructor
  · linarith [neg_abs_le x]
  · linarith [le_abs_self x]

private lemma multiset_map_sum_le {α : Type*} (Q : Multiset α) (f g : α → ℝ)
    (h : ∀ x ∈ Q, f x ≤ g x) : (Q.map f).sum ≤ (Q.map g).sum := by
  induction Q using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    linarith [h a (Multiset.mem_cons_self a s), ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)]

/-- Standalone algebraic bound for the rounded integer coordinates in Theorem 12 (`OPT > 0`). -/
private lemma rounding_coord_algebra {d j k rW : ℕ} (hrW : rW ≤ k * (j + 1))
    {n z c y : ℝ} (hn2 : 2 ≤ n) (hz : 0 < z) (hc : 0 ≤ c)
    (hy : |y| ≤ 2 * n ^ (1 / z) * (n ^ c * Real.sqrt (d : ℝ))) :
    let B : ℝ := n ^ c
    let h_opt : ℝ := 1 / (((j + 2 : ℕ) : ℝ) * (2 * B * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j)
    let δ : ℝ := h_opt / (n ^ (1 / z) * Real.sqrt ((rW + 1 : ℕ) : ℝ))
    let X : ℝ := ((d + 2 : ℕ) : ℝ) * n
    let A_round : ℝ :=
      2 * Real.sqrt ((k * (j + 1) + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) *
        (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j + 1
    |((Int.floor (y / δ) : ℤ) : ℝ)| ≤ A_round * X ^ (c * ((j + 1 : ℕ) : ℝ) + 2 / z + 1) := by
  intro B h_opt δ X A_round
  have hn_pos : 0 < n := by linarith
  have hB1 : 1 ≤ B := Real.one_le_rpow (by linarith) hc
  have hX_ge_n : n ≤ X := by
    dsimp only [X]
    have hd2 : (1 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 2)
    nlinarith
  have hX2 : 2 ≤ X := by linarith
  have hδ_pos : 0 < δ := by dsimp only [δ, h_opt, B]; positivity
  have habs1 := abs_intFloor_le (y / δ)
  have hdiv_le : |y / δ| ≤
      2 * Real.sqrt ((rW + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) *
        (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j *
        (n ^ (2 / z) * B ^ (j + 1) * Real.sqrt (d : ℝ)) := by
    rw [abs_div, abs_of_pos hδ_pos]
    have hstep := div_le_div_of_nonneg_right hy hδ_pos.le
    refine hstep.trans (le_of_eq ?_)
    dsimp only [δ, h_opt]
    have hpow_add : n ^ (1 / z) * n ^ (1 / z) = n ^ (2 / z) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hBj : B * (2 * B * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j =
        (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j * B ^ (j + 1) := by
      have : (2 * B * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j =
          (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j * B ^ j := by
        rw [show 2 * B * Real.sqrt ((j + 1 : ℕ) : ℝ) =
          (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) * B by ring, mul_pow]
      rw [this, pow_succ]; ring
    have hdiv_simpl :
        2 * n ^ (1 / z) * (B * Real.sqrt (d : ℝ)) /
          (1 / (((j + 2 : ℕ) : ℝ) * (2 * B * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j) /
            (n ^ (1 / z) * Real.sqrt ((rW + 1 : ℕ) : ℝ))) =
        2 * Real.sqrt ((rW + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) *
          (B * (2 * B * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j) *
          (n ^ (1 / z) * n ^ (1 / z)) * Real.sqrt (d : ℝ) := by
      have h1 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) * (2 * B * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j := by
        positivity
      have h2 : (0 : ℝ) < n ^ (1 / z) * Real.sqrt ((rW + 1 : ℕ) : ℝ) := by positivity
      field_simp [h1.ne', h2.ne']
    rw [hdiv_simpl, hpow_add, hBj]
    ring
  have hsr_le : Real.sqrt ((rW + 1 : ℕ) : ℝ) ≤ Real.sqrt ((k * (j + 1) + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hrW 1)
  have hfactors_le : n ^ (2 / z) * B ^ (j + 1) * Real.sqrt (d : ℝ) ≤
      X ^ (c * ((j + 1 : ℕ) : ℝ) + 2 / z + 1) := by
    have h1 : n ^ (2 / z) ≤ X ^ (2 / z) := Real.rpow_le_rpow hn_pos.le hX_ge_n (by positivity)
    have h2 : B ^ (j + 1) ≤ X ^ (c * ((j + 1 : ℕ) : ℝ)) := by
      dsimp only [B]
      rw [← Real.rpow_natCast (n ^ c), ← Real.rpow_mul hn_pos.le]
      exact Real.rpow_le_rpow hn_pos.le hX_ge_n (by positivity)
    have h3 : Real.sqrt (d : ℝ) ≤ X ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have hsr : Real.sqrt (d : ℝ) ≤ (d : ℝ) + 1 := by
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sqrt_nonneg (d : ℝ)]
      have hd1_le : (d : ℝ) + 1 ≤ X := by
        dsimp only [X]
        have : (d : ℝ) + 1 ≤ ((d + 2 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      exact hsr.trans hd1_le
    have hprod : n ^ (2 / z) * B ^ (j + 1) * Real.sqrt (d : ℝ) ≤
        X ^ (2 / z) * X ^ (c * ((j + 1 : ℕ) : ℝ)) * X ^ (1 : ℝ) := by
      refine mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
        (Real.sqrt_nonneg _) (by positivity)
    refine hprod.trans (le_of_eq ?_)
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    congr 1; ring
  have hXexp_ge1 : 1 ≤ X ^ (c * ((j + 1 : ℕ) : ℝ) + 2 / z + 1) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hcoeff_le : 2 * Real.sqrt ((rW + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) *
      (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j ≤
      2 * Real.sqrt ((k * (j + 1) + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) *
        (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j := by
    have : 0 ≤ ((j + 2 : ℕ) : ℝ) * (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j := by positivity
    nlinarith
  have hmul_le := mul_le_mul hcoeff_le hfactors_le (by positivity) (by positivity)
  dsimp only [A_round]
  linarith

/-- Rounding-bound helper for the `OPT > 0` branch of Theorem 12. -/
private lemma totalSensitivity_integer_projective_opt_pos {d j k : ℕ} (hk : 1 ≤ k) (hjd : j ≤ d)
    {z c C₁ : ℝ} (hz : 0 < z) (hc : 0 ≤ c)
    (hC₁ : ∀ {X B : ℝ}, 2 ≤ X → 1 ≤ B →
      B ≤ (2 * Real.sqrt ((k * (j + 1) + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) *
            (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j + 1) *
            X ^ (c * ((j + 1 : ℕ) : ℝ) + 2 / z + 1) →
      let mMax := 2 * k * (j + 1)
      let L : ℕ :=
        mMax * (Nat.ceil (Real.logb 2 ((mMax : ℝ) * (Nat.factorial mMax : ℝ) *
          (2 * B) ^ mMax + 2)) + 2)
      ((2 * 3 ^ mMax : ℕ) : ℝ) ^ z *
        ((((k + 1) * (L + 1) ^ k) ^ (k * (mMax + 1)) : ℕ) : ℝ) * (1 + Real.log X) ≤
        C₁ * (Real.log X) ^ (integerProjectiveExp k j))
    (P : Finset (EuclideanSpace ℝ (Fin d))) (hP2 : 2 ≤ P.card)
    (hPint : ∀ p ∈ P, HasIntCoordsBounded ((P.card : ℝ) ^ c) p)
    {Fstar : Set (EuclideanSpace ℝ (Fin d))} (hFstar_mem : Fstar ∈ projectiveShapes d j k)
    (hFstar_opt : ∀ F ∈ projectiveShapes d j k,
      (projectiveClusteringProblem d j k hk z hz).multisetCost P.val Fstar ≤
        (projectiveClusteringProblem d j k hk z hz).multisetCost P.val F)
    (hOPT_pos : 0 < (projectiveClusteringProblem d j k hk z hz).multisetCost P.val Fstar) :
    let α : ℝ := if z ≤ 1 then 1 else 2 ^ (z - 1)
    let X : ℝ := ((d + 2 : ℕ) : ℝ) * (P.card : ℝ)
    (projectiveClusteringProblem d j k hk z hz).totalSensitivity P ≤
      (α ^ 2 * (1 + 2 * α) * C₁ + 2 * α ^ 2 / (Real.log 2) ^ (integerProjectiveExp k j)) *
        (Real.log X) ^ (integerProjectiveExp k j) := by
  classical
  intro α X
  set prob := projectiveClusteringProblem d j k hk z hz
  let mMax : ℕ := 2 * k * (j + 1)
  let A_round : ℝ :=
    2 * Real.sqrt ((k * (j + 1) + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) *
      (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j + 1
  have hA_ge1 : 1 ≤ A_round := by
    dsimp only [A_round]
    have hnn : 0 ≤ 2 * Real.sqrt ((k * (j + 1) + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) *
        (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j := by positivity
    linarith
  let expRound : ℝ := c * ((j + 1 : ℕ) : ℝ) + 2 / z + 1
  have hexpRound_nn : 0 ≤ expRound := by dsimp only [expRound]; positivity
  have hα1 : 1 ≤ α := by
    dsimp only [α]; split_ifs with hz1
    · exact le_rfl
    · exact Real.one_le_rpow (by norm_num) (by linarith)
  have hα_tri : prob.SatisfiesRelaxedTriangle α := by
    dsimp only [α]; split_ifs with hz1
    · exact powEuclideanDist_relaxedTriangle_lt_one hk hz hz1
    · exact powEuclideanDist_relaxedTriangle_one_le hk (le_of_not_ge hz1)
  have hP2r : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP2
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by linarith
  have hB1 : (1 : ℝ) ≤ (P.card : ℝ) ^ c := Real.one_le_rpow (by linarith) hc
  have hX_ge_P : (P.card : ℝ) ≤ X := by
    dsimp only [X]
    have hd2 : (1 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 2)
    nlinarith
  have hX2 : 2 ≤ X := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  obtain ⟨W, hFW, hWdim⟩ := exists_subspace_containing_projectiveShape hFstar_mem
  have hWdim_mMax : Module.finrank ℝ W ≤ mMax :=
    hWdim.trans (by dsimp only [mMax]; rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨proj, hproj⟩ := exists_isProjection_projectiveShape hk hz hFstar_mem
  have hproj' := (prob.isProjection_iff).mp hproj
  have hOPT_pos_set : 0 < prob.setCost P Fstar := by rwa [prob.setCost_eq_multisetCost]
  have hOPT_opt_set : ∀ F ∈ projectiveShapes d j k, prob.setCost P Fstar ≤ prob.setCost P F :=
    fun F hF ↦ by
      rw [prob.setCost_eq_multisetCost, prob.setCost_eq_multisetCost]
      exact hFstar_opt F hF
  have hOPT_lb :=
    opt_lower_bound_of_intCoords hk hz hB1 P hPint hFstar_mem hOPT_opt_set hOPT_pos_set
  set B := (P.card : ℝ) ^ c
  set OPT := prob.multisetCost P.val Fstar
  set h_opt : ℝ := 1 / (((j + 2 : ℕ) : ℝ) * (2 * B * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j)
  have hh_opt_pos : 0 < h_opt := by dsimp only [h_opt]; positivity
  have hh_opt_le : h_opt ≤ OPT ^ (1 / z) := by
    rw [prob.setCost_eq_multisetCost] at hOPT_lb; exact hOPT_lb
  obtain ⟨F₀, hF₀_mem, h0_F₀⟩ := exists_zero_containing_projectiveShape (d := d) (j := j) hk hjd
  have hOPT_ub : OPT ≤ (P.card : ℝ) * (B * Real.sqrt (d : ℝ)) ^ z := by
    have hle0 := hFstar_opt F₀ hF₀_mem
    have hcost0 : prob.multisetCost P.val F₀ ≤ (P.card : ℝ) * (B * Real.sqrt (d : ℝ)) ^ z := by
      rw [prob.multisetCost_eq_sum]
      have heach : ∀ p ∈ P.val, prob.pointShapeDist p F₀ ≤ (B * Real.sqrt (d : ℝ)) ^ z := by
        intro p hp
        rw [pointShapeDist_projectiveClustering_eq hk hz p hF₀_mem]
        have hinf_le : Metric.infDist p F₀ ≤ B * Real.sqrt (d : ℝ) := by
          calc Metric.infDist p F₀ ≤ dist p 0 := Metric.infDist_le_dist_of_mem h0_F₀
            _ = ‖p‖ := dist_zero_right p
            _ ≤ B * Real.sqrt (d : ℝ) := (hPint p hp).norm_le (zero_le_one.trans hB1)
        exact Real.rpow_le_rpow Metric.infDist_nonneg hinf_le hz.le
      have hsum_le := multiset_map_sum_le P.val (fun p ↦ prob.pointShapeDist p F₀)
        (fun _ ↦ (B * Real.sqrt (d : ℝ)) ^ z) heach
      simpa using hsum_le
    exact hle0.trans hcost0
  have hproj_norm_le : ∀ p ∈ P,
      ‖proj p‖ ≤ 2 * (P.card : ℝ) ^ (1 / z) * (B * Real.sqrt (d : ℝ)) := by
    intro p hp
    have hdist_le : ‖p - proj p‖ ^ z ≤ OPT := by
      have h1 : prob.dist p (proj p) = prob.pointShapeDist p Fstar := (hproj' p).2
      have h2 : prob.pointShapeDist p Fstar ≤ OPT := prob.pointShapeDist_le_multisetCost hp Fstar
      rw [← h1, projectiveClusteringProblem_dist, powEuclideanDist_apply, dist_eq_norm] at h2
      exact h2
    have hdiff_le : ‖p - proj p‖ ≤ (P.card : ℝ) ^ (1 / z) * (B * Real.sqrt (d : ℝ)) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) z) (hdist_le.trans hOPT_ub)
        (by positivity : 0 ≤ 1 / z)
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hz.ne', Real.rpow_one,
        Real.mul_rpow hP_pos.le (Real.rpow_nonneg (by positivity) z),
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hz.ne', Real.rpow_one] at h1
      exact h1
    have hp_norm : ‖p‖ ≤ B * Real.sqrt (d : ℝ) := (hPint p hp).norm_le (zero_le_one.trans hB1)
    have h1_le : (1 : ℝ) ≤ (P.card : ℝ) ^ (1 / z) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have htri : ‖proj p‖ ≤ ‖p‖ + ‖p - proj p‖ := by
      conv_lhs => rw [show proj p = p - (p - proj p) by abel]
      exact norm_sub_le p (p - proj p)
    nlinarith [show 0 ≤ B * Real.sqrt (d : ℝ) by positivity]
  set rW := Module.finrank ℝ W
  let bW := stdOrthonormalBasis ℝ W
  let δ : ℝ := h_opt / ((P.card : ℝ) ^ (1 / z) * Real.sqrt ((rW + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hprojW : ∀ p : EuclideanSpace ℝ (Fin d), proj p ∈ W := fun p ↦ hFW (hproj' p).1
  let u (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin rW) :=
    bW.repr ⟨proj p, hprojW p⟩
  let qInt (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin rW) :=
    WithLp.toLp 2 fun t : Fin rW ↦ (Int.floor ((u p).ofLp t / δ) : ℝ)
  let fW (p : EuclideanSpace ℝ (Fin d)) : W := bW.repr.symm (δ • qInt p)
  let f (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    (fW p : EuclideanSpace ℝ (Fin d))
  have hf_close : ∀ p : EuclideanSpace ℝ (Fin d),
      prob.dist (proj p) (f p) ≤ OPT / (P.card : ℝ) := by
    intro p
    have hnorm_eq : ‖proj p - f p‖ = ‖u p - δ • qInt p‖ := by
      have hsub : (⟨proj p, hprojW p⟩ : W) - fW p = bW.repr.symm (u p - δ • qInt p) := by
        rw [map_sub]; simp [u, fW]
      calc ‖proj p - f p‖ = ‖(⟨proj p, hprojW p⟩ : W) - fW p‖ := rfl
        _ = ‖bW.repr.symm (u p - δ • qInt p)‖ := by rw [hsub]
        _ = ‖u p - δ • qInt p‖ := bW.repr.symm.norm_map _
    have hsq : ‖u p - δ • qInt p‖ ^ 2 ≤ ((rW + 1 : ℕ) : ℝ) * δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ t : Fin rW, ‖(u p - δ • qInt p).ofLp t‖ ^ 2 ≤ δ ^ 2 := fun t ↦ by
        have hcoord : (u p - δ • qInt p).ofLp t =
            δ * ((u p).ofLp t / δ - (Int.floor ((u p).ofLp t / δ) : ℝ)) := by
          change (u p).ofLp t - δ * (Int.floor ((u p).ofLp t / δ) : ℝ) = _
          field_simp [hδ_pos.ne']
        rw [Real.norm_eq_abs, hcoord, abs_mul, abs_of_pos hδ_pos]
        have hfrac_le : |(u p).ofLp t / δ - (Int.floor ((u p).ofLp t / δ) : ℝ)| ≤ 1 := by
          rw [abs_le]
          constructor
          · linarith [Int.floor_le ((u p).ofLp t / δ)]
          · linarith [Int.lt_floor_add_one ((u p).ofLp t / δ)]
        have habs_le : δ * |(u p).ofLp t / δ - (Int.floor ((u p).ofLp t / δ) : ℝ)| ≤ δ := by
          nlinarith
        exact pow_le_pow_left₀ (by positivity) habs_le 2
      calc ∑ t : Fin rW, ‖(u p - δ • qInt p).ofLp t‖ ^ 2
          ≤ ∑ _t : Fin rW, δ ^ 2 := Finset.sum_le_sum fun t _ ↦ hterm t
        _ = (rW : ℝ) * δ ^ 2 := by simp
        _ ≤ ((rW + 1 : ℕ) : ℝ) * δ ^ 2 := by push_cast; nlinarith [sq_nonneg δ]
    have hnorm_le : ‖proj p - f p‖ ≤ h_opt / (P.card : ℝ) ^ (1 / z) := by
      rw [hnorm_eq]
      have h1 : ‖u p - δ • qInt p‖ ≤ Real.sqrt ((rW + 1 : ℕ) : ℝ) * δ := by
        have hsq' : (Real.sqrt ((rW + 1 : ℕ) : ℝ) * δ) ^ 2 = ((rW + 1 : ℕ) : ℝ) * δ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        nlinarith [norm_nonneg (u p - δ • qInt p), show 0 ≤ Real.sqrt ((rW + 1 : ℕ) : ℝ) * δ by
          positivity]
      have h2 : Real.sqrt ((rW + 1 : ℕ) : ℝ) * δ = h_opt / (P.card : ℝ) ^ (1 / z) := by
        dsimp only [δ]
        have hsr : Real.sqrt ((rW + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hsr]
      exact h1.trans (le_of_eq h2)
    have hnorm_opt : ‖proj p - f p‖ ≤ (OPT / (P.card : ℝ)) ^ (1 / z) := by
      rw [Real.div_rpow hOPT_pos.le hP_pos.le]
      exact hnorm_le.trans (div_le_div_of_nonneg_right hh_opt_le (by positivity))
    rw [projectiveClusteringProblem_dist, powEuclideanDist_apply, dist_eq_norm]
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hnorm_opt hz.le
    rwa [← Real.rpow_mul (div_nonneg hOPT_pos.le hP_pos.le),
      one_div_mul_cancel hz.ne', Real.rpow_one] at hpow
  have hmove : (P.val.map fun p ↦ prob.dist p (f p)).sum ≤ (2 * α) * OPT := by
    have htri_each : ∀ p ∈ P.val,
        prob.dist p (f p) ≤ α * (prob.pointShapeDist p Fstar + OPT / (P.card : ℝ)) := by
      intro p _
      have h1 := (prob.satisfiesRelaxedTriangle_iff.mp hα_tri).2 p (f p) (proj p)
      have h2 : prob.dist p (proj p) = prob.pointShapeDist p Fstar := (hproj' p).2
      have h3 := hf_close p
      have hα_nn : 0 ≤ α := by linarith
      nlinarith
    have hsum_le := multiset_map_sum_le P.val (fun p ↦ prob.dist p (f p))
      (fun p ↦ α * (prob.pointShapeDist p Fstar + OPT / (P.card : ℝ))) htri_each
    have hsum_eq :
        (P.val.map fun p ↦ α * (prob.pointShapeDist p Fstar + OPT / (P.card : ℝ))).sum =
          α * (OPT + (P.card : ℝ) * (OPT / (P.card : ℝ))) := by
      have h1 : ∀ (Q : Multiset (EuclideanSpace ℝ (Fin d))),
          (Q.map fun p ↦ α * (prob.pointShapeDist p Fstar + OPT / (P.card : ℝ))).sum =
            α * ((Q.map fun p ↦ prob.pointShapeDist p Fstar).sum +
              (Q.card : ℝ) * (OPT / (P.card : ℝ))) := by
        intro Q
        induction Q using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
            Nat.cast_one, ih]
          ring
      simpa only [OPT, prob.multisetCost_eq_sum, Finset.card_val] using h1 P.val
    rw [hsum_eq, mul_div_cancel₀ OPT hP_pos.ne'] at hsum_le
    linarith
  have happrox := (sensitivity_le_of_approxProj prob hα_tri (by linarith) hOPT_pos P.val f
    (fun F hF ↦ hFstar_opt F (by rwa [projectiveClusteringProblem_shapes] at hF)) hmove).2
  set m := min mMax d
  have hWm : rW ≤ m := le_min hWdim_mMax
    (by simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le W)
  obtain ⟨G, bG, hWleG, hGdim, hbG_repr⟩ :=
    exists_extending_orthonormalBasis W hWm (min_le_right _ _)
  have hdim_eq : m = min (k * (j + 1) + k * (j + 1)) d := by
    dsimp only [m, mMax]; congr 1; ring
  have hPround_W : ∀ x ∈ P.val.map f, x ∈ W := by
    intro x hx; rcases Multiset.mem_map.mp hx with ⟨p, _, rfl⟩; exact (fW p).2
  have hPround_G : ∀ x ∈ P.val.map f, x ∈ G := fun x hx ↦ hWleG (hPround_W x hx)
  have hthm4 := (sensitivity_eq_coord_projective (m₁ := k * (j + 1)) hk hz (P.val.map f) W
    hPround_W hWdim G hPround_G (hdim_eq ▸ hGdim) (bG.reindex (finCongr hdim_eq))).2
  let bG' := bG.reindex (finCongr hdim_eq)
  let P'' := (P.val.map f).map fun x ↦ bG'.repr (G.orthogonalProjectionOnto x)
  let Pint := P''.map (δ⁻¹ • ·)
  set probM := projectiveClusteringProblem (min (k * (j + 1) + k * (j + 1)) d) j k hk z hz
  have hscale_eq : probM.multisetTotalSensitivity P'' = probM.multisetTotalSensitivity Pint :=
    (multisetTotalSensitivity_smul_projectiveClustering hk hz (inv_ne_zero hδ_pos.ne') P'').symm
  let M : ℝ := A_round * X ^ expRound
  have hM1 : 1 ≤ M := by
    have hXpow : 1 ≤ X ^ expRound := Real.one_le_rpow (by linarith) hexpRound_nn
    dsimp only [M]; nlinarith
  have hPint_int : ∀ y ∈ Pint, HasIntCoordsBounded M y := by
    intro y hy
    rcases Multiset.mem_map.mp hy with ⟨zvec, hzvec, rfl⟩
    rcases Multiset.mem_map.mp hzvec with ⟨x, hx, rfl⟩
    rcases Multiset.mem_map.mp hx with ⟨p, hpP, rfl⟩
    rw [hasIntCoordsBounded_iff]
    intro t
    let t' : Fin m := (finCongr hdim_eq).symm t
    have hrepr_eq : (bG'.repr (G.orthogonalProjectionOnto (f p))).ofLp t =
        (bG.repr (G.orthogonalProjectionOnto (fW p).1)).ofLp t' := by
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
      dsimp only [bG', f]
      rw [OrthonormalBasis.reindex_apply]
    have hval : (δ⁻¹ • bG'.repr (G.orthogonalProjectionOnto (f p))).ofLp t =
        if ht : t'.val < rW then (Int.floor ((u p).ofLp ⟨t'.val, ht⟩ / δ) : ℝ) else 0 := by
      change δ⁻¹ * (bG'.repr (G.orthogonalProjectionOnto (f p))).ofLp t = _
      rw [hrepr_eq, hbG_repr (fW p) t']
      by_cases ht : t'.val < rW
      · have hlt : t'.val < Module.finrank ℝ W := ht
        simp only [ht, hlt, ↓reduceDIte]
        have hback : ((stdOrthonormalBasis ℝ W).repr (fW p)).ofLp ⟨t'.val, ht⟩ =
            δ * (Int.floor ((u p).ofLp ⟨t'.val, ht⟩ / δ) : ℝ) := by
          dsimp only [fW, bW]
          rw [LinearIsometryEquiv.apply_symm_apply]
          rfl
        rw [hback]
        field_simp [hδ_pos.ne']
      · have hnot : ¬ t'.val < Module.finrank ℝ W := ht
        simp only [ht, hnot, ↓reduceDIte, mul_zero]
    by_cases ht : t'.val < rW
    · refine ⟨Int.floor ((u p).ofLp ⟨t'.val, ht⟩ / δ),
        by simp only [hval, ht, ↓reduceDIte], ?_⟩
      have hcoord_le : |(u p).ofLp ⟨t'.val, ht⟩| ≤ ‖proj p‖ := by
        have h1 := PiLp.norm_apply_le (u p) ⟨t'.val, ht⟩
        rw [Real.norm_eq_abs] at h1
        have h2 : ‖u p‖ = ‖proj p‖ := by
          dsimp only [u]; exact bW.repr.norm_map ⟨proj p, hprojW p⟩
        linarith
      have hu_le : |(u p).ofLp ⟨t'.val, ht⟩| ≤
          2 * (P.card : ℝ) ^ (1 / z) * ((P.card : ℝ) ^ c * Real.sqrt (d : ℝ)) :=
        hcoord_le.trans (hproj_norm_le p hpP)
      exact rounding_coord_algebra (d := d) (j := j) (k := k) hWdim hP2r hz hc hu_le
    · refine ⟨0, by simp [hval, ht], by simp; linarith⟩
  have htop_dim : Module.finrank ℝ (⊤ : Submodule ℝ
      (EuclideanSpace ℝ (Fin (min (k * (j + 1) + k * (j + 1)) d)))) ≤ mMax := by
    rw [finrank_top, finrank_euclideanSpace_fin, ← hdim_eq]
    exact min_le_left _ _
  have hts_int := multisetTotalSensitivity_projective_of_intSubspace (j := j) hk hz hM1 Pint ⊤
    (fun _ _ ↦ Submodule.mem_top) htop_dim hPint_int
  have hPint_card : Pint.card = P.card := by simp [Pint, P'']
  have hPcard_ne : P.card ≠ 0 := by omega
  dsimp only at hts_int
  simp only [hPint_card, hPcard_ne, ↓reduceIte] at hts_int
  have hlog_mono : 1 + Real.log (P.card : ℝ) ≤ 1 + Real.log X := by
    linarith [Real.log_le_log hP_pos hX_ge_P]
  have hts_int_le : probM.multisetTotalSensitivity Pint ≤
      C₁ * (Real.log X) ^ (integerProjectiveExp k j) :=
    hts_int.trans ((mul_le_mul_of_nonneg_left hlog_mono (by positivity)).trans
      (hC₁ hX2 hM1 le_rfl))
  have hts_f : prob.multisetTotalSensitivity (P.val.map f) ≤
      C₁ * (Real.log X) ^ (integerProjectiveExp k j) := by
    rw [hthm4, hscale_eq]; exact hts_int_le
  have hlog_pow_ge : (Real.log 2) ^ (integerProjectiveExp k j) ≤
      (Real.log X) ^ (integerProjectiveExp k j) :=
    pow_le_pow_left₀ hlog2_pos.le hlog_ge2 _
  have hconst_le : 2 * α ^ 2 ≤
      (2 * α ^ 2 / (Real.log 2) ^ (integerProjectiveExp k j)) *
        (Real.log X) ^ (integerProjectiveExp k j) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2_pos _)]
    exact mul_le_mul_of_nonneg_left hlog_pow_ge (by positivity)
  rw [prob.totalSensitivity_eq_multisetTotalSensitivity]
  have hcoeff_nn : 0 ≤ α ^ 2 * (1 + 2 * α) := by positivity
  have hmul_f : α ^ 2 * (1 + 2 * α) * prob.multisetTotalSensitivity (P.val.map f) ≤
      α ^ 2 * (1 + 2 * α) * (C₁ * (Real.log X) ^ (integerProjectiveExp k j)) :=
    mul_le_mul_of_nonneg_left hts_f hcoeff_nn
  have hterm2 : α * (2 * α) = 2 * α ^ 2 := by ring
  rw [hterm2] at happrox
  linarith only [happrox, hmul_f, hconst_le]

/-- **Theorem 12 (General High-Dimensional Sensitivity Bound)**: for every `j, k ≥ 1`, `z > 0`,
`c ≥ 0`, there exists a constant `C > 0` (independent of the ambient dimension `d`) such that for
ALL `d : ℕ` and every `P ⊂ [-|P|^c, |P|^c]^d ∩ ℤ^d` with `|P| ≥ 2`,
`totalSensitivity P ≤ C * (Real.log ((d + 2) * |P|)) ^ (integerProjectiveExp k j)`. -/
theorem totalSensitivity_integer_projective_general {j k : ℕ} (hk : 1 ≤ k) {z c : ℝ}
    (hz : 0 < z) (hc : 0 ≤ c) :
    ∃ C > 0, ∀ (d : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))), 2 ≤ P.card →
      (∀ p ∈ P, HasIntCoordsBounded ((P.card : ℝ) ^ c) p) →
      (projectiveClusteringProblem d j k hk z hz).totalSensitivity P ≤
        C * (Real.log (((d + 2 : ℕ) : ℝ) * (P.card : ℝ))) ^ (integerProjectiveExp k j) := by
  classical
  let mMax : ℕ := 2 * k * (j + 1)
  let α : ℝ := if z ≤ 1 then 1 else 2 ^ (z - 1)
  let A_round : ℝ :=
    2 * Real.sqrt ((k * (j + 1) + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) *
      (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j + 1
  have hA_ge1 : 1 ≤ A_round := by
    dsimp only [A_round]
    have hnn : 0 ≤ 2 * Real.sqrt ((k * (j + 1) + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) *
        (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ j := by positivity
    linarith
  let expRound : ℝ := c * ((j + 1 : ℕ) : ℝ) + 2 / z + 1
  have hexpRound_nn : 0 ≤ expRound := by dsimp only [expRound]; positivity
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    edwardsVaradarajan_polylog_bound (k := k) (m := mMax) (z := z) (A₀ := 1) (α := c) le_rfl hc
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    edwardsVaradarajan_polylog_bound (k := k) (m := mMax) (z := z) (A₀ := A_round) (α := expRound)
      hA_ge1 hexpRound_nn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := max C₀
    (α ^ 2 * (1 + 2 * α) * C₁ + 2 * α ^ 2 / (Real.log 2) ^ (integerProjectiveExp k j))
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun d P hP2 hPint ↦ ?_⟩
  set prob := projectiveClusteringProblem d j k hk z hz
  have hP2r : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP2
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by linarith
  have hB1 : (1 : ℝ) ≤ (P.card : ℝ) ^ c := Real.one_le_rpow (by linarith) hc
  let X : ℝ := ((d + 2 : ℕ) : ℝ) * (P.card : ℝ)
  have hX_ge_P : (P.card : ℝ) ≤ X := by
    dsimp only [X]
    have hd2 : (1 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 2)
    nlinarith
  have hX2 : 2 ≤ X := by linarith
  have hlog_ge2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hlog_pos : 0 < Real.log X := lt_of_lt_of_le hlog2_pos hlog_ge2
  by_cases hjd : j ≤ d
  · obtain ⟨Fstar, hFstar_mem, hFstar_opt⟩ := exists_optimal_projectiveShape hjd hk hz P.val
    obtain ⟨W, hFW, hWdim⟩ := exists_subspace_containing_projectiveShape hFstar_mem
    have hWdim_mMax : Module.finrank ℝ W ≤ mMax :=
      hWdim.trans (by
        dsimp only [mMax]; rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    rcases eq_or_lt_of_le (prob.multisetCost_nonneg P.val Fstar) with hOPT0 | hOPT_pos
    · -- Subcase A (`OPT = 0`): `P ⊆ Fstar ⊆ W`, apply unified integer-subspace bound directly.
      have hPW : ∀ p ∈ P.val, p ∈ W := by
        intro p hp
        have hd0 : prob.pointShapeDist p Fstar = 0 :=
          le_antisymm (hOPT0.symm ▸ prob.pointShapeDist_le_multisetCost hp Fstar)
            (prob.pointShapeDist_nonneg p Fstar)
        rw [pointShapeDist_projectiveClustering_eq hk hz p hFstar_mem] at hd0
        have hinf0 : Metric.infDist p Fstar = 0 := by
          by_contra hne
          have hpos : 0 < Metric.infDist p Fstar :=
            lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne)
          exact (Real.rpow_pos_of_pos hpos z).ne' hd0
        have hFcl : IsClosed Fstar :=
          prob.shapes_closed Fstar (by rw [projectiveClusteringProblem_shapes]; exact hFstar_mem)
        have hFne : Fstar.Nonempty :=
          prob.shapes_nonempty Fstar (by rw [projectiveClusteringProblem_shapes]; exact hFstar_mem)
        exact hFW ((hFcl.mem_iff_infDist_zero hFne).mpr hinf0)
      have hts := multisetTotalSensitivity_projective_of_intSubspace (j := j) hk hz hB1 P.val W
        hPW hWdim_mMax (fun p hp ↦ hPint p hp)
      have hcard_ne : P.card ≠ 0 := by omega
      rw [prob.totalSensitivity_eq_multisetTotalSensitivity]
      dsimp only at hts
      simp only [Finset.card_val, hcard_ne, ↓reduceIte] at hts
      have hB_le_X : (P.card : ℝ) ^ c ≤ 1 * X ^ c := by
        rw [one_mul]; exact Real.rpow_le_rpow hP_pos.le hX_ge_P hc
      have hlog_mono : 1 + Real.log (P.card : ℝ) ≤ 1 + Real.log X := by
        linarith [Real.log_le_log hP_pos hX_ge_P]
      have hts_X : prob.multisetTotalSensitivity P.val ≤
          C₀ * (Real.log X) ^ (integerProjectiveExp k j) :=
        hts.trans ((mul_le_mul_of_nonneg_left hlog_mono (by positivity)).trans
          (hC₀ hX2 hB1 hB_le_X))
      exact hts_X.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hlog_pos.le _))
    · -- Subcase B (`OPT > 0`): delegate to the coordinate-rounding lemma.
      have hpos_bd := totalSensitivity_integer_projective_opt_pos hk hjd hz hc hC₁ P hP2 hPint
        hFstar_mem hFstar_opt hOPT_pos
      exact hpos_bd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hlog_pos.le _))
  · -- Case `j > d`: `projectiveShapes d j k = ∅`, so `totalSensitivity P = 0`.
    have hempty : projectiveShapes d j k = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro F hF
      rcases mem_projectiveShapes_iff.mp hF with ⟨H, hH, _⟩
      have h1 := (AffineSubspace.isKFlat_iff_finrank.mp (hH ⟨0, hk⟩)).2
      have h2 : Module.finrank ℝ (H ⟨0, hk⟩).direction ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
      rw [finrank_euclideanSpace_fin] at h2
      omega
    have hts0 : prob.totalSensitivity P = 0 := by
      rw [prob.totalSensitivity_eq_sum]
      refine Finset.sum_eq_zero fun p _ ↦ le_antisymm ?_ (prob.sensitivity_nonneg P p)
      rw [prob.sensitivity_eq_multisetSensitivity]
      refine prob.multisetSensitivity_le le_rfl fun F hF ↦ ?_
      rw [projectiveClusteringProblem_shapes, hempty] at hF
      exact False.elim hF
    rw [hts0]
    positivity

/-- **Theorem 12 (Polynomial-Dimension Sensitivity Bound)**: whenever the ambient dimension
satisfies `d ≤ |P| ^ c₀` for a constant `c₀ ≥ 0`, every `P ⊂ [-|P|^c, |P|^c]^d ∩ ℤ^d` (`|P| ≥ 2`)
has total sensitivity at most `C * (Real.log |P|) ^ (integerProjectiveExp k j)`, where `C > 0`
depends only on `j, k, z, c, c₀` (independent of `d`). -/
theorem totalSensitivity_integer_projective_of_polyDim {j k : ℕ} (hk : 1 ≤ k) {z c c₀ : ℝ}
    (hz : 0 < z) (hc : 0 ≤ c) (hc₀ : 0 ≤ c₀) :
    ∃ C > 0, ∀ (d : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))), 2 ≤ P.card →
      (d : ℝ) ≤ (P.card : ℝ) ^ c₀ →
      (∀ p ∈ P, HasIntCoordsBounded ((P.card : ℝ) ^ c) p) →
      (projectiveClusteringProblem d j k hk z hz).totalSensitivity P ≤
        C * (Real.log (P.card : ℝ)) ^ (integerProjectiveExp k j) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := totalSensitivity_integer_projective_general (j := j) hk hz hc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let κ : ℝ := Real.log 3 / Real.log 2 + c₀ + 1
  have hκ_pos : 0 < κ := by
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    dsimp only [κ]; positivity
  refine ⟨C₁ * κ ^ (integerProjectiveExp k j), by positivity, fun d P hP2 hd_le hPint ↦ ?_⟩
  have hP2r : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP2
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by linarith
  have hlogP_ge : Real.log 2 ≤ Real.log (P.card : ℝ) := Real.log_le_log (by norm_num) hP2r
  have hlog_le : Real.log (((d + 2 : ℕ) : ℝ) * (P.card : ℝ)) ≤ κ * Real.log (P.card : ℝ) := by
    have hPc₀ : (1 : ℝ) ≤ (P.card : ℝ) ^ c₀ := Real.one_le_rpow (by linarith) hc₀
    have harg : ((d + 2 : ℕ) : ℝ) * (P.card : ℝ) ≤ 3 * (P.card : ℝ) ^ (c₀ + 1) := by
      have hd2 : ((d + 2 : ℕ) : ℝ) ≤ 3 * (P.card : ℝ) ^ c₀ := by push_cast; linarith
      calc ((d + 2 : ℕ) : ℝ) * (P.card : ℝ)
          ≤ (3 * (P.card : ℝ) ^ c₀) * (P.card : ℝ) := mul_le_mul_of_nonneg_right hd2 hP_pos.le
        _ = 3 * ((P.card : ℝ) ^ c₀ * (P.card : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 3 * (P.card : ℝ) ^ (c₀ + 1) := by rw [← Real.rpow_add hP_pos]
    have h1 := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hP_pos _).ne', Real.log_rpow hP_pos] at h1
    have hlog3 : Real.log 3 ≤ Real.log 3 / Real.log 2 * Real.log (P.card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlogP_ge (Real.log_nonneg (by norm_num))
    dsimp only [κ]
    linarith
  have hpow := pow_le_pow_left₀ (Real.log_nonneg (by
    have : (1 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 2)
    nlinarith)) hlog_le (integerProjectiveExp k j)
  rw [mul_pow] at hpow
  calc (projectiveClusteringProblem d j k hk z hz).totalSensitivity P
      ≤ C₁ * (Real.log (((d + 2 : ℕ) : ℝ) * (P.card : ℝ))) ^ (integerProjectiveExp k j) :=
        hC₁ d P hP2 hPint
    _ ≤ C₁ * (κ ^ (integerProjectiveExp k j) *
          (Real.log (P.card : ℝ)) ^ (integerProjectiveExp k j)) :=
        mul_le_mul_of_nonneg_left hpow hC₁_pos.le
    _ = (C₁ * κ ^ (integerProjectiveExp k j)) *
          (Real.log (P.card : ℝ)) ^ (integerProjectiveExp k j) := by ring

/-- **Theorem 12 (Part 1 — Total Sensitivity of Integer $(j, k)$-Projective Clustering)**
(`main.tex:670-673`): there exists `f : ℕ → ℕ → ℕ` depending ONLY on `k` and `j` (independent of
`d`) such that for every ambient dimension `d`, flat dimension `j`, number of flats `k ≥ 1`,
exponent `z > 0`, and coordinate exponent `c ≥ 0`, there exists `C > 0` such that every
`P ⊂ [-|P|^c, |P|^c]^d ∩ ℤ^d` with `|P| ≥ 2` has total sensitivity at most
`C * (Real.log |P|) ^ (f k j)`. -/
theorem totalSensitivity_integer_projective :
    ∃ f : ℕ → ℕ → ℕ, ∀ (d j k : ℕ) (hk : 1 ≤ k) {z c : ℝ} (hz : 0 < z), 0 ≤ c →
      ∃ C > 0, ∀ (P : Finset (EuclideanSpace ℝ (Fin d))), 2 ≤ P.card →
        (∀ p ∈ P, HasIntCoordsBounded ((P.card : ℝ) ^ c) p) →
        (projectiveClusteringProblem d j k hk z hz).totalSensitivity P ≤
          C * (Real.log (P.card : ℝ)) ^ (f k j) := by
  refine ⟨integerProjectiveExp, fun d j k hk z c hz hc ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := totalSensitivity_integer_projective_general (j := j) hk hz hc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let κ : ℝ := Real.log ((d + 2 : ℕ) : ℝ) / Real.log 2 + 1
  have hκ_pos : 0 < κ := by
    have : 0 ≤ Real.log ((d + 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d + 2))
    dsimp only [κ]; positivity
  refine ⟨C₁ * κ ^ (integerProjectiveExp k j), by positivity, fun P hP2 hPint ↦ ?_⟩
  have hP2r : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP2
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by linarith
  have hlogP_ge : Real.log 2 ≤ Real.log (P.card : ℝ) := Real.log_le_log (by norm_num) hP2r
  have hlog_le : Real.log (((d + 2 : ℕ) : ℝ) * (P.card : ℝ)) ≤ κ * Real.log (P.card : ℝ) := by
    rw [Real.log_mul (by positivity) hP_pos.ne']
    have hlogd : Real.log ((d + 2 : ℕ) : ℝ) ≤
        Real.log ((d + 2 : ℕ) : ℝ) / Real.log 2 * Real.log (P.card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlogP_ge
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d + 2)))
    dsimp only [κ]
    linarith
  have hpow := pow_le_pow_left₀ (Real.log_nonneg (by
    have : (1 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 2)
    nlinarith)) hlog_le (integerProjectiveExp k j)
  rw [mul_pow] at hpow
  calc (projectiveClusteringProblem d j k hk z hz).totalSensitivity P
      ≤ C₁ * (Real.log (((d + 2 : ℕ) : ℝ) * (P.card : ℝ))) ^ (integerProjectiveExp k j) :=
        hC₁ d P hP2 hPint
    _ ≤ C₁ * (κ ^ (integerProjectiveExp k j) *
          (Real.log (P.card : ℝ)) ^ (integerProjectiveExp k j)) :=
        mul_le_mul_of_nonneg_left hpow hC₁_pos.le
    _ = (C₁ * κ ^ (integerProjectiveExp k j)) *
          (Real.log (P.card : ℝ)) ^ (integerProjectiveExp k j) := by ring

end Theorem12Sensitivity

/-! ### Theorem 12 (Part 2): Unconditional $\varepsilon$-Coreset Bound for All `d` -/

section Theorem12Coreset

/-- **Theorem 12 (Part 2 — Unconditional $\varepsilon$-Coreset for Integer $(j, k)$-Projective
Clustering)** (`main.tex:673-674`): with the same `f(k, j) = integerProjectiveExp k j` depending
only on `k` and `j`, for every `j, k ≥ 1`, `z > 0`, `c ≥ 0`, there exists `C > 0` (independent of
`d`, `P`, and `ε`) such that for ALL ambient dimensions `d`, ALL `P ⊂ [-|P|^c, |P|^c]^d ∩ ℤ^d` with
`|P| ≥ 2`, and ALL `ε > 0`, there exists an `ε`-coreset `(S, w)` for `P` of size at most
`C * (Real.log |P|) ^ (2 * f k j) * k * (j + 1) * d / ε ^ 2`. -/
theorem exists_epsCoreset_integer_projective :
    ∃ f : ℕ → ℕ → ℕ, ∀ (j k : ℕ) (hk : 1 ≤ k) {z c : ℝ} (hz : 0 < z), 0 ≤ c →
      ∃ C > 0, ∀ (d : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))) {ε : ℝ},
        2 ≤ P.card → (∀ p ∈ P, HasIntCoordsBounded ((P.card : ℝ) ^ c) p) →
        0 < ε →
        ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ),
          (projectiveClusteringProblem d j k hk z hz).IsEpsCoreset P ε S w ∧
            (S.card : ℝ) ≤
              C * (Real.log (P.card : ℝ)) ^ (2 * f k j) *
                (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) / ε ^ 2 := by
  refine ⟨integerProjectiveExp, fun j k hk z c hz hc ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    totalSensitivity_integer_projective_of_polyDim (j := j) hk hz hc zero_le_one
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let logPow2 : ℝ := (Real.log 2) ^ (2 * integerProjectiveExp k j)
  have hlogPow2_pos : 0 < logPow2 := pow_pos hlog2_pos _
  let C_triv : ℝ := 1 / logPow2
  let C_vc : ℝ := (16384 * (164 * Real.log (4 * (k : ℝ))) + 96) * C₁ ^ 2 + C_triv
  have hlog4k_pos : 0 < Real.log (4 * (k : ℝ)) := by
    refine Real.log_pos ?_
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hC_vc_pos : 0 < C_vc := by dsimp only [C_vc, C_triv]; positivity
  refine ⟨C_vc, hC_vc_pos, fun d P ε hP2 hPint hε0 ↦ ?_⟩
  set prob := projectiveClusteringProblem d j k hk z hz
  -- `1 ≤ d` is automatic from `2 ≤ P.card` (`EuclideanSpace ℝ (Fin 0)` is a subsingleton).
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
      ⟨fun x y ↦ by ext i; exact Fin.elim0 i⟩
    have hle1 : P.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
    omega
  have hP2r : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP2
  have hlogP_ge : Real.log 2 ≤ Real.log (P.card : ℝ) := Real.log_le_log (by norm_num) hP2r
  have hlogP_pow_ge : logPow2 ≤ (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) :=
    pow_le_pow_left₀ hlog2_pos.le hlogP_ge _
  by_cases hε_gt1 : 1 < ε
  · refine ⟨∅, fun _ ↦ 0, ?_, ?_⟩
    · rw [prob.isEpsCoreset_iff]
      refine ⟨Finset.empty_subset P, fun _ h ↦ absurd h (Finset.notMem_empty _), fun F _ ↦ ?_⟩
      have hcost_nn : 0 ≤ prob.setCost P F := prob.setCost_nonneg P F
      have hw0 : prob.weightedCost ∅ (fun _ ↦ 0) F = 0 := by
        rw [prob.weightedCost_eq_sum]; simp
      rw [hw0, sub_zero, abs_of_nonneg hcost_nn]
      nlinarith
    · simp only [Finset.card_empty, Nat.cast_zero]
      have hlogP_nn : 0 ≤ Real.log (P.card : ℝ) := hlog2_pos.le.trans hlogP_ge
      positivity
  have hε1 : ε ≤ 1 := not_lt.mp hε_gt1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hj_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
  have h1_le_term : (d : ℝ) ≤ C_triv * (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) *
      (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) / ε ^ 2 := by
    have h1 : (1 : ℝ) ≤ C_triv * (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) := by
      dsimp only [C_triv]
      rw [one_div_mul_eq_div, one_le_div hlogPow2_pos]
      exact hlogP_pow_ge
    have hprod_ge : (d : ℝ) ≤
        C_triv * (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) *
          (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) := by
      have hkj : (1 : ℝ) ≤ (k : ℝ) * ((j + 1 : ℕ) : ℝ) := by nlinarith
      have h1kj : (1 : ℝ) ≤
          C_triv * (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) *
            ((k : ℝ) * ((j + 1 : ℕ) : ℝ)) := by nlinarith
      nlinarith
    rw [le_div_iff₀ (sq_pos_of_pos hε0)]
    nlinarith
  by_cases hsmall : P.card ≤ d
  · -- High-dimension case `P.card ≤ d`: the trivial full-set coreset `(P, 1)` has size `≤ d`.
    refine ⟨P, fun _ ↦ 1, ?_, ?_⟩
    · rw [prob.isEpsCoreset_iff]
      refine ⟨Finset.Subset.refl P, fun _ _ ↦ zero_le_one, fun F _ ↦ ?_⟩
      have hcost_eq : prob.weightedCost P (fun _ ↦ 1) F = prob.setCost P F := by
        rw [prob.weightedCost_eq_sum, prob.setCost_eq_sum]
        simp only [one_mul]
      rw [hcost_eq, sub_self, abs_zero]
      exact mul_nonneg hε0.le (prob.setCost_nonneg P F)
    · have hP_le_d : (P.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsmall
      have hC_le : C_triv ≤ C_vc := by
        dsimp only [C_vc]
        have : 0 ≤ (16384 * (164 * Real.log (4 * (k : ℝ))) + 96) * C₁ ^ 2 := by positivity
        linarith
      have hC_mono :
          C_triv * (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) *
              (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) / ε ^ 2 ≤
            C_vc * (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) *
              (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) / ε ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
        have hfac_nn : 0 ≤ (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) *
            (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_right hC_le hfac_nn
        linarith
      exact hP_le_d.trans (h1_le_term.trans hC_mono)
  · -- Polynomial-dimension case `d < P.card`: `(d : ℝ) ≤ (P.card : ℝ) ^ 1`, apply Theorem 1.
    have hd_le_P : (d : ℝ) ≤ (P.card : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]; exact_mod_cast (by omega : d ≤ P.card)
    have hts := hC₁ d P hP2 hd_le_P hPint
    have hvc := rangeVCDim_projectiveClustering_le (d := d) (j := j) hk hz P
    have hvc_le : (prob.rangeVCDim P : ℝ) ≤
        164 * Real.log (4 * (k : ℝ)) * (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) := by
      have hinner : ((20 * ((j + 1) * d + j + 1) + 1 : ℕ) : ℝ) ≤
          41 * ((j + 1 : ℕ) : ℝ) * (d : ℝ) := by
        push_cast; nlinarith
      calc (prob.rangeVCDim P : ℝ)
          ≤ 4 * (k : ℝ) * ((20 * ((j + 1) * d + j + 1) + 1 : ℕ) : ℝ) * Real.log (4 * (k : ℝ)) := hvc
        _ ≤ 4 * (k : ℝ) * (41 * ((j + 1 : ℕ) : ℝ) * (d : ℝ)) * Real.log (4 * (k : ℝ)) := by
            have : 0 ≤ 4 * (k : ℝ) := by positivity
            have h1 := mul_le_mul_of_nonneg_left hinner this
            exact mul_le_mul_of_nonneg_right h1 hlog4k_pos.le
        _ = 164 * Real.log (4 * (k : ℝ)) * (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) := by ring
    obtain ⟨S, w, hcore, hScard⟩ := exists_epsCoreset_of_vcDim prob P hε0
    refine ⟨S, w, hcore, ?_⟩
    have hts_nn : 0 ≤ prob.totalSensitivity P := by
      rw [prob.totalSensitivity_eq_multisetTotalSensitivity]
      exact prob.multisetTotalSensitivity_nonneg P.val
    have hsq_ts : (prob.totalSensitivity P / ε) ^ 2 ≤
        C₁ ^ 2 * (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) / ε ^ 2 := by
      rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
      have h1 := pow_le_pow_left₀ hts_nn hts 2
      rw [mul_pow, ← pow_mul, mul_comm (integerProjectiveExp k j) 2] at h1
      exact h1
    have hpre : 16384 * (prob.rangeVCDim P : ℝ) + 96 ≤
        (16384 * (164 * Real.log (4 * (k : ℝ))) + 96) *
          (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) := by
      have hkj_ge1 : (1 : ℝ) ≤ (k : ℝ) * ((j + 1 : ℕ) : ℝ) := by nlinarith
      have hkjd_ge1 : (1 : ℝ) ≤ (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) := by nlinarith
      nlinarith
    have hmain_term :
        (16384 * (prob.rangeVCDim P : ℝ) + 96) * (prob.totalSensitivity P / ε) ^ 2 ≤
          ((16384 * (164 * Real.log (4 * (k : ℝ))) + 96) * C₁ ^ 2) *
            (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) *
            (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) / ε ^ 2 := by
      calc (16384 * (prob.rangeVCDim P : ℝ) + 96) * (prob.totalSensitivity P / ε) ^ 2
          ≤ ((16384 * (164 * Real.log (4 * (k : ℝ))) + 96) *
              (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ)) *
              (C₁ ^ 2 * (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) / ε ^ 2) :=
            mul_le_mul hpre hsq_ts (sq_nonneg _) (by positivity)
        _ = ((16384 * (164 * Real.log (4 * (k : ℝ))) + 96) * C₁ ^ 2) *
              (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) *
              (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) / ε ^ 2 := by ring
    have h1_le_d : (1 : ℝ) ≤ C_triv * (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) *
        (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) / ε ^ 2 := hd_ge1.trans h1_le_term
    have hsum_eq :
        ((16384 * (164 * Real.log (4 * (k : ℝ))) + 96) * C₁ ^ 2) *
            (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) *
            (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) / ε ^ 2 +
          C_triv * (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) *
            (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) / ε ^ 2 =
        C_vc * (Real.log (P.card : ℝ)) ^ (2 * integerProjectiveExp k j) *
          (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (d : ℝ) / ε ^ 2 := by
      dsimp only [C_vc]; ring
    linarith

end Theorem12Coreset

end

end Papers.arxiv_1209_4893
