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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Euclidean.Projection
import Papers.arxiv_1209_4893.CoresetSensitivity
import Papers.arxiv_1209_4893.DimensionReduction
import Papers.arxiv_1209_4893.LInftyCoreset
import Papers.arxiv_1209_4893.SubspaceApprox
import Papers.arxiv_1209_4893.WarrenShattering

/-!
# Total Sensitivity, Tightness, and Coresets for $k$-Line Clustering (Section 6)

This module formalizes Section 6 and Theorem 2(a) of Varadarajan and Xiao, *On the Sensitivity of
Shape Fitting Problems* (`arXiv:1209.4893`, `main.tex:262-271, 422-456`):

1. **1D $k$-line $L_\infty$-coreset (`exists_lInftyCoreset_line_kLines`)**: every finite point set
   lying on a single affine line admits a $k$-line $L_\infty$-coreset of size at most $2^k$ and
   Euclidean approximation factor $4 k + 2$.
2. **Theorem 2(a) & Theorem 7** (`thm:tsklinecenter`, `main.tex:267, 424-428`): the total
   sensitivity for $(1, k)$-projective clustering in $\mathbb{R}^d$ is
   $O_z(k^{f(k)} \log n)$ (with $f(k) = 2 k + 1$, independent of $d$ and $z$).
3. **Theorem 8** (`main.tex:438-440`):
   - **Case-1 counterexample at $k = 1$ (`kLine_tightness_counterexample_k_one`)**: in
     $\mathbb{R}^2$ ($z = 1$), a single line is a hyperplane, so total sensitivity is uniformly
     bounded by $3^{3/2}$ for all $n$ (no $\Omega(\log n)$ lower bound holds at $k = 1$).
   - **Sharp repair for all $k \ge 2$ (`kLine_totalSensitivity_lower_bound`)**: for every
     $k \ge 2$ and $n \ge 2$, the construction $p_i = (2^{-(i - 1)}, 0)$ in $\mathbb{R}^2$
     achieves $\mathfrak{S}_P > \sum_{i = 1}^n \frac{1}{2 + i} > \frac{1}{3} \ln n$.
4. **Theorem 9** (`main.tex:451-453`): $\epsilon$-coresets of size
   $O_z(k^{f(k)} d (\log n)^2 \epsilon^{-2})$ for $k$-line clustering.
-/

namespace Papers.arxiv_1209_4893

open scoped InnerProductSpace

public section

/-! ### 1D $k$-Line $L_\infty$-Coreset -/

section OneDimKLine

/-- Affine interpolation inequality for distance from points on a line `x ↦ a₀ + x • e` to any
affine subspace `ℓ`: for any `x₁ ≠ x₂` and `y ∈ ℝ`, setting `t = (y - x₁) / (x₂ - x₁)`,
`infDist (a₀ + y • e) ℓ ≤ (|1 - t| + |t|) * max (infDist x₁) (infDist x₂)`. -/
private lemma infDist_line_interp {d : ℕ} (a₀ e : EuclideanSpace ℝ (Fin d))
    (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hℓ : (ℓ : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {x₁ x₂ y : ℝ} (hne : x₁ ≠ x₂) :
    let t : ℝ := (y - x₁) / (x₂ - x₁)
    Metric.infDist (a₀ + y • e) (ℓ : Set (EuclideanSpace ℝ (Fin d))) ≤
      (|1 - t| + |t|) *
        max (Metric.infDist (a₀ + x₁ • e) (ℓ : Set (EuclideanSpace ℝ (Fin d))))
            (Metric.infDist (a₀ + x₂ • e) (ℓ : Set (EuclideanSpace ℝ (Fin d)))) := by
  intro t
  obtain ⟨b, hb⟩ := hℓ
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := ℓ.direction
  let Porth : EuclideanSpace ℝ (Fin d) →L[ℝ] Wᗮ := Wᗮ.orthogonalProjectionOnto
  -- For any `p`, `infDist p ℓ = ‖Porth (p - b)‖`.
  have hinf_eq : ∀ p : EuclideanSpace ℝ (Fin d),
      Metric.infDist p (ℓ : Set _) = ‖Porth (p - b)‖ := by
    intro p
    set u : EuclideanSpace ℝ (Fin d) :=
      (W.orthogonalProjectionOnto (p - b) : EuclideanSpace ℝ (Fin d))
    set v : EuclideanSpace ℝ (Fin d) := (Porth (p - b) : EuclideanSpace ℝ (Fin d))
    have hdecomp : p - b = u + v :=
      (Submodule.starProjection_add_starProjection_orthogonal (K := W) (p - b)).symm
    let q₀ : EuclideanSpace ℝ (Fin d) := b + u
    have hq₀_mem : q₀ ∈ (ℓ : Set (EuclideanSpace ℝ (Fin d))) := by
      have h1 : u +ᵥ b ∈ ℓ :=
        AffineSubspace.vadd_mem_of_mem_direction (W.orthogonalProjectionOnto (p - b)).2 hb
      simpa only [q₀, SetLike.mem_coe, vadd_eq_add, add_comm] using h1
    apply le_antisymm
    · calc Metric.infDist p (ℓ : Set _)
          ≤ dist p q₀ := Metric.infDist_le_dist_of_mem hq₀_mem
        _ = ‖p - q₀‖ := dist_eq_norm p q₀
        _ = ‖Porth (p - b)‖ := by
            have heq : p - q₀ = v := by
              have hsub : p - q₀ = (p - b) - u := by dsimp only [q₀]; abel
              rw [hsub, hdecomp]; abel
            rw [heq]; rfl
    · have : Nonempty (ℓ : Set (EuclideanSpace ℝ (Fin d))) := ⟨⟨b, hb⟩⟩
      rw [Metric.infDist_eq_iInf]
      refine le_ciInf fun q ↦ ?_
      have hqb : q.1 - b ∈ W := by
        simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction q.2 hb
      have horth : ⟪v, u - (q.1 - b)⟫_ℝ = 0 :=
        Submodule.inner_left_of_mem_orthogonal
          (W.sub_mem (W.orthogonalProjectionOnto (p - b)).2 hqb) (Porth (p - b)).2
      have hpq : p - q.1 = v + (u - (q.1 - b)) := by
        have h1 : p - q.1 = (p - b) - (q.1 - b) := by abel
        rw [h1, hdecomp]; abel
      have hsq : ‖v‖ ^ 2 ≤ ‖p - q.1‖ ^ 2 := by
        rw [hpq, norm_add_sq_real, horth, mul_zero, add_zero]
        linarith [sq_nonneg ‖u - (q.1 - b)‖]
      rw [dist_eq_norm]
      change ‖v‖ ≤ ‖p - q.1‖
      nlinarith [norm_nonneg v, norm_nonneg (p - q.1)]
  rw [hinf_eq, hinf_eq, hinf_eq]
  have hdiff : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have h1mt : (1 - t) + t = 1 := by ring
  have hcomb : y = (1 - t) * x₁ + t * x₂ := by
    dsimp only [t]; field_simp [hdiff]; ring
  have hvec : Porth ((a₀ + y • e) - b) =
      (1 - t) • Porth ((a₀ + x₁ • e) - b) + t • Porth ((a₀ + x₂ • e) - b) := by
    have hinner : (a₀ + y • e) - b =
        (1 - t) • ((a₀ + x₁ • e) - b) + t • ((a₀ + x₂ • e) - b) := by
      rw [hcomb, smul_sub, smul_sub, smul_add, smul_add, smul_smul, smul_smul, add_smul]
      have h1 : (1 - t) • a₀ + t • a₀ = a₀ := by rw [← add_smul, h1mt, one_smul]
      have h2 : (1 - t) • b + t • b = b := by rw [← add_smul, h1mt, one_smul]
      calc a₀ + (((1 - t) * x₁) • e + (t * x₂) • e) - b
          = ((1 - t) • a₀ + t • a₀) + (((1 - t) * x₁) • e + (t * x₂) • e) -
              ((1 - t) • b + t • b) := by rw [h1, h2]
        _ = ((1 - t) • a₀ + ((1 - t) * x₁) • e - (1 - t) • b) +
              (t • a₀ + (t * x₂) • e - t • b) := by abel
    rw [hinner, map_add, map_smul, map_smul]
  rw [hvec]
  calc ‖(1 - t) • Porth ((a₀ + x₁ • e) - b) + t • Porth ((a₀ + x₂ • e) - b)‖
      ≤ ‖(1 - t) • Porth ((a₀ + x₁ • e) - b)‖ + ‖t • Porth ((a₀ + x₂ • e) - b)‖ := norm_add_le _ _
    _ = |1 - t| * ‖Porth ((a₀ + x₁ • e) - b)‖ + |t| * ‖Porth ((a₀ + x₂ • e) - b)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |1 - t| * max ‖Porth ((a₀ + x₁ • e) - b)‖ ‖Porth ((a₀ + x₂ • e) - b)‖ +
        |t| * max ‖Porth ((a₀ + x₁ • e) - b)‖ ‖Porth ((a₀ + x₂ • e) - b)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
    _ = (|1 - t| + |t|) * max ‖Porth ((a₀ + x₁ • e) - b)‖ ‖Porth ((a₀ + x₂ • e) - b)‖ := by ring

/-- **1D $k$-line $L_\infty$-coreset**: every nonempty finite set `Q` lying on a single affine line
`{a₀ + x • e | x ∈ ℝ}` (`‖e‖ = 1`) admits a nonempty subset `C ⊆ Q` of size at most `2 ^ k` such
that for every `k`-tuple of `1`-flats and every `p ∈ Q`, some `q ∈ C` satisfies
`infDist p F ≤ (4 k + 2) * infDist q F`. -/
private lemma exists_lInftyCoreset_line_kLines {d : ℕ} (a₀ e : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (Q : Finset (EuclideanSpace ℝ (Fin d))),
      Q.Nonempty → (∀ p ∈ Q, ∃ x : ℝ, p = a₀ + x • e) →
      ∃ C : Finset (EuclideanSpace ℝ (Fin d)), C.Nonempty ∧ C ⊆ Q ∧ C.card ≤ 2 ^ k ∧
        ∀ (H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
          (∀ r, (H r).IsKFlat 1) → ∀ p ∈ Q, ∃ q ∈ C,
            Metric.infDist p (⋃ r : Fin k, (H r : Set _)) ≤
              ((4 * k + 2 : ℕ) : ℝ) * Metric.infDist q (⋃ r : Fin k, (H r : Set _)) := by
  classical
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro _ Q hQne hQline
    -- Parameterize `p ∈ Q` uniquely by `coord p = ⟪e, p - a₀⟫_ℝ`.
    let coord (p : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪e, p - a₀⟫_ℝ
    have hcoord_eq : ∀ p ∈ Q, p = a₀ + coord p • e := fun p hp ↦ by
      rcases hQline p hp with ⟨x, rfl⟩
      have hx : coord (a₀ + x • e) = x := by
        dsimp only [coord]
        rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
      rw [hx]
    have hinf_fin : ∀ {r : ℕ} (hr : 1 ≤ r) (H : Fin r → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
        (hH : ∀ i, (H i).IsKFlat 1) (p : EuclideanSpace ℝ (Fin d)),
        ∃ i : Fin r,
          Metric.infDist p (⋃ j : Fin r, (H j : Set _)) = Metric.infDist p (H i : Set _) ∧
          ∀ j : Fin r,
            Metric.infDist p (⋃ l : Fin r, (H l : Set _)) ≤ Metric.infDist p (H j : Set _) := by
      intro r hr H hH p
      have hne_u : (Finset.univ : Finset (Fin r)).Nonempty :=
        ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ
        (fun i : Fin r ↦ Metric.infDist p (H i : Set _)) hne_u
      have hle_j : ∀ j : Fin r,
          Metric.infDist p (⋃ l : Fin r, (H l : Set (EuclideanSpace ℝ (Fin d)))) ≤
          Metric.infDist p (H j : Set (EuclideanSpace ℝ (Fin d))) := fun j ↦
        Metric.infDist_le_infDist_of_subset
          (Set.subset_iUnion (fun l : Fin r ↦ (H l : Set (EuclideanSpace ℝ (Fin d)))) j)
          (hH j).nonempty
      have hge : Metric.infDist p (H i₀ : Set (EuclideanSpace ℝ (Fin d))) ≤
          Metric.infDist p (⋃ l : Fin r, (H l : Set (EuclideanSpace ℝ (Fin d)))) := by
        let U : Set (EuclideanSpace ℝ (Fin d)) :=
          ⋃ l : Fin r, (H l : Set (EuclideanSpace ℝ (Fin d)))
        have hUne : U.Nonempty :=
          (hH ⟨0, hr⟩).nonempty.mono
            (Set.subset_iUnion (fun l : Fin r ↦ (H l : Set (EuclideanSpace ℝ (Fin d)))) ⟨0, hr⟩)
        have : Nonempty U := ⟨⟨hUne.some, hUne.some_mem⟩⟩
        change Metric.infDist p (H i₀ : Set (EuclideanSpace ℝ (Fin d))) ≤ Metric.infDist p U
        rw [Metric.infDist_eq_iInf (s := U)]
        refine le_ciInf fun y ↦ ?_
        rcases Set.mem_iUnion.mp y.2 with ⟨j, hj⟩
        exact (hi₀_min j (Finset.mem_univ j)).trans (Metric.infDist_le_dist_of_mem hj)
      exact ⟨i₀, le_antisymm (hle_j i₀) hge, hle_j⟩
    cases m with
    | zero =>
      -- Base case `k = 1`: take `C = {qmin, qmax}`.
      obtain ⟨qmin, hqminQ, hqmin_le⟩ := Finset.exists_min_image Q coord hQne
      obtain ⟨qmax, hqmaxQ, hqmax_ge⟩ := Finset.exists_max_image Q coord hQne
      let C : Finset (EuclideanSpace ℝ (Fin d)) := {qmin, qmax}
      have hCne : C.Nonempty := ⟨qmin, Finset.mem_insert_self _ _⟩
      have hCsub : C ⊆ Q := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq2
        · exact hqminQ
        · exact Finset.mem_singleton.mp hq2 ▸ hqmaxQ
      have hCcard : C.card ≤ 2 ^ 1 := by
        calc C.card ≤ ({qmax} : Finset _).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp
      refine ⟨C, hCne, hCsub, hCcard, fun H hH p hp ↦ ?_⟩
      have hUnion : (⋃ r : Fin 1, (H r : Set (EuclideanSpace ℝ (Fin d)))) =
          (H 0 : Set (EuclideanSpace ℝ (Fin d))) := by
        ext x; simp [Fin.exists_fin_one]
      rw [hUnion]
      by_cases heq : coord qmin = coord qmax
      · have hpmin : p = qmin := by
          have h1 := hqmin_le p hp
          have h2 := hqmax_ge p hp
          rw [hcoord_eq p hp, hcoord_eq qmin hqminQ]
          have : coord p = coord qmin := by linarith
          rw [this]
        refine ⟨qmin, Finset.mem_insert_self _ _, ?_⟩
        rw [hpmin]
        have : (1 : ℝ) ≤ ((4 * 1 + 2 : ℕ) : ℝ) := by norm_num
        nlinarith [Metric.infDist_nonneg (x := qmin) (s := (H 0 : Set _))]
      · have hinterp := infDist_line_interp a₀ e (H 0) (hH 0).nonempty heq (y := coord p)
        rw [← hcoord_eq p hp, ← hcoord_eq qmin hqminQ, ← hcoord_eq qmax hqmaxQ] at hinterp
        have hlt : coord qmin < coord qmax := lt_of_le_of_ne (hqmin_le qmax hqmaxQ) heq
        have ht0 : 0 ≤ (coord p - coord qmin) / (coord qmax - coord qmin) :=
          div_nonneg (sub_nonneg.mpr (hqmin_le p hp)) (sub_pos.mpr hlt).le
        have ht1 : (coord p - coord qmin) / (coord qmax - coord qmin) ≤ 1 :=
          (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hqmax_ge p hp])
        have hsum_t : |1 - (coord p - coord qmin) / (coord qmax - coord qmin)| +
            |(coord p - coord qmin) / (coord qmax - coord qmin)| = 1 := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg ht0]; ring
        dsimp only at hinterp
        rw [hsum_t, one_mul] at hinterp
        have h6 : (1 : ℝ) ≤ ((4 * 1 + 2 : ℕ) : ℝ) := by norm_num
        rcases le_total (Metric.infDist qmin (H 0 : Set _)) (Metric.infDist qmax (H 0 : Set _)) with
          hle | hle
        · rw [max_eq_right hle] at hinterp
          refine ⟨qmax, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
          nlinarith [Metric.infDist_nonneg (x := qmax) (s := (H 0 : Set _))]
        · rw [max_eq_left hle] at hinterp
          refine ⟨qmin, Finset.mem_insert_self _ _, ?_⟩
          nlinarith [Metric.infDist_nonneg (x := qmin) (s := (H 0 : Set _))]
    | succ r =>
      -- Inductive step: `k = r + 2 ≥ 2`, IH available for `r + 1 ≥ 1`.
      let k' : ℕ := r + 1
      have hk' : 1 ≤ k' := Nat.succ_pos r
      by_cases hsmall : Q.card ≤ 2 ^ (k' + 1)
      · refine ⟨Q, hQne, Finset.Subset.refl Q, hsmall, fun H _ p hp ↦ ⟨p, hp, ?_⟩⟩
        have hge1 : (1 : ℝ) ≤ ((4 * (k' + 1) + 2 : ℕ) : ℝ) := by norm_cast; omega
        nlinarith [Metric.infDist_nonneg (x := p) (s := ⋃ l : Fin (k' + 1), (H l : Set _))]
      obtain ⟨qmin, hqminQ, hqmin_le⟩ := Finset.exists_min_image Q coord hQne
      obtain ⟨qmax, hqmaxQ, hqmax_ge⟩ := Finset.exists_max_image Q coord hQne
      let xmin : ℝ := coord qmin
      let xmax : ℝ := coord qmax
      let D : ℝ := xmax - xmin
      have hD_pos : 0 < D := by
        by_contra hD0
        have heq : xmin = xmax := le_antisymm (hqmin_le qmax hqmaxQ) (by linarith)
        have hQsub1 : Q ⊆ {qmin} := fun q hq ↦ by
          rw [Finset.mem_singleton, hcoord_eq q hq, hcoord_eq qmin hqminQ]
          have : coord q = xmin := le_antisymm (heq ▸ hqmax_ge q hq) (hqmin_le q hq)
          rw [this]
        have hcard1 : Q.card ≤ 1 := (Finset.card_le_card hQsub1).trans (by simp)
        have h2pow : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow _ _ (by norm_num)
        omega
      let w : ℝ := D / ((2 * k' + 3 : ℕ) : ℝ)
      have hw_pos : 0 < w := div_pos hD_pos (by positivity)
      let I (m : Fin (k' + 2)) : Set ℝ :=
        Set.Icc (xmin + ((2 * m.val : ℕ) : ℝ) * w) (xmin + ((2 * m.val + 1 : ℕ) : ℝ) * w)
      -- Helper: any two points in `Q` separated by `≥ w` sharing closest line `ℓ` give a
      -- `(4 (k' + 1) + 2)`-approximation for ALL `p ∈ Q`.
      have hpair_approx : ∀ (H : Fin (k' + 1) → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
          (∀ j, (H j).IsKFlat 1) →
          ∀ {q₁ q₂ : EuclideanSpace ℝ (Fin d)}, q₁ ∈ Q → q₂ ∈ Q → w ≤ |coord q₂ - coord q₁| →
          ∀ (j₀ : Fin (k' + 1)),
            Metric.infDist q₁ (⋃ j, (H j : Set _)) = Metric.infDist q₁ (H j₀ : Set _) →
            Metric.infDist q₂ (⋃ j, (H j : Set _)) = Metric.infDist q₂ (H j₀ : Set _) →
            ∀ p ∈ Q, Metric.infDist p (⋃ j, (H j : Set _)) ≤
              ((4 * (k' + 1) + 2 : ℕ) : ℝ) *
                max (Metric.infDist q₁ (⋃ j, (H j : Set _)))
                    (Metric.infDist q₂ (⋃ j, (H j : Set _))) := by
        intro H hH q₁ q₂ hq₁ hq₂ hsep j₀ hj₁ hj₂ p hp
        have hne : coord q₁ ≠ coord q₂ := fun h ↦ by
          rw [h, sub_self, abs_zero] at hsep; linarith
        have hinterp := infDist_line_interp a₀ e (H j₀) (hH j₀).nonempty hne (y := coord p)
        rw [← hcoord_eq p hp, ← hcoord_eq q₁ hq₁, ← hcoord_eq q₂ hq₂, ← hj₁, ← hj₂] at hinterp
        have hdenom_pos : 0 < |coord q₂ - coord q₁| := lt_of_lt_of_le hw_pos hsep
        have hnum1 : |coord p - coord q₁| ≤ D := by
          rw [abs_le]
          exact ⟨by linarith [hqmin_le p hp, hqmax_ge q₁ hq₁],
            by linarith [hqmax_ge p hp, hqmin_le q₁ hq₁]⟩
        have hnum2 : |coord q₂ - coord p| ≤ D := by
          rw [abs_le]
          exact ⟨by linarith [hqmin_le q₂ hq₂, hqmax_ge p hp],
            by linarith [hqmax_ge q₂ hq₂, hqmin_le p hp]⟩
        have ht_le : |(coord p - coord q₁) / (coord q₂ - coord q₁)| ≤ ((2 * k' + 3 : ℕ) : ℝ) := by
          rw [abs_div, div_le_iff₀ hdenom_pos]
          have hDw : D = ((2 * k' + 3 : ℕ) : ℝ) * w := by
            dsimp only [w]; field_simp [(by positivity : ((2 * k' + 3 : ℕ) : ℝ) ≠ 0)]
          nlinarith
        have h1mt_eq : 1 - (coord p - coord q₁) / (coord q₂ - coord q₁) =
            (coord q₂ - coord p) / (coord q₂ - coord q₁) := by
          field_simp [sub_ne_zero.mpr hne.symm]; ring
        have h1mt_le : |1 - (coord p - coord q₁) / (coord q₂ - coord q₁)| ≤
            ((2 * k' + 3 : ℕ) : ℝ) := by
          rw [h1mt_eq, abs_div, div_le_iff₀ hdenom_pos]
          have hDw : D = ((2 * k' + 3 : ℕ) : ℝ) * w := by
            dsimp only [w]; field_simp [(by positivity : ((2 * k' + 3 : ℕ) : ℝ) ≠ 0)]
          nlinarith
        have hsum_le : |1 - (coord p - coord q₁) / (coord q₂ - coord q₁)| +
            |(coord p - coord q₁) / (coord q₂ - coord q₁)| ≤ ((4 * (k' + 1) + 2 : ℕ) : ℝ) := by
          push_cast at ht_le h1mt_le ⊢; linarith
        have hmax_nn : 0 ≤ max (Metric.infDist q₁ (⋃ j, (H j : Set _)))
            (Metric.infDist q₂ (⋃ j, (H j : Set _))) :=
          le_max_of_le_left Metric.infDist_nonneg
        calc Metric.infDist p (⋃ j, (H j : Set (EuclideanSpace ℝ (Fin d))))
            ≤ Metric.infDist p (H j₀ : Set (EuclideanSpace ℝ (Fin d))) :=
              Metric.infDist_le_infDist_of_subset
                (Set.subset_iUnion (fun l : Fin (k' + 1) ↦ (H l : Set (EuclideanSpace ℝ (Fin d))))
                  j₀) (hH j₀).nonempty
          _ ≤ (|1 - (coord p - coord q₁) / (coord q₂ - coord q₁)| +
                |(coord p - coord q₁) / (coord q₂ - coord q₁)|) *
                max (Metric.infDist q₁ (⋃ j, (H j : Set _)))
                    (Metric.infDist q₂ (⋃ j, (H j : Set _))) := hinterp
          _ ≤ ((4 * (k' + 1) + 2 : ℕ) : ℝ) *
                max (Metric.infDist q₁ (⋃ j, (H j : Set _)))
                    (Metric.infDist q₂ (⋃ j, (H j : Set _))) :=
              mul_le_mul_of_nonneg_right hsum_le hmax_nn
      -- Case split: either every even interval `I m` hits `Q`, or some `I m` is empty.
      by_cases hall : ∀ m : Fin (k' + 2), ∃ q ∈ Q, coord q ∈ I m
      · choose qf hqfQ hqfI using hall
        let C : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image qf
        have hCne : C.Nonempty := ⟨qf ⟨0, by omega⟩, Finset.mem_image_of_mem qf (Finset.mem_univ _)⟩
        have hCsub : C ⊆ Q := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨m, _, rfl⟩
          exact hqfQ m
        have hCcard : C.card ≤ 2 ^ (k' + 1) := by
          have hpow : k' + 2 ≤ 2 ^ (k' + 1) := by
            clear hsmall hQline hQne hqfQ hqfI hCne hCsub hpair_approx
            induction k' with
            | zero => norm_num
            | succ t iht =>
              have h1 : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by ring
              omega
          calc C.card ≤ (Finset.univ : Finset (Fin (k' + 2))).card := Finset.card_image_le
            _ = k' + 2 := Fintype.card_fin _
            _ ≤ 2 ^ (k' + 1) := hpow
        refine ⟨C, hCne, hCsub, hCcard, fun H hH p hp ↦ ?_⟩
        have hbest : ∀ m : Fin (k' + 2), ∃ j : Fin (k' + 1),
            Metric.infDist (qf m) (⋃ l, (H l : Set _)) = Metric.infDist (qf m) (H j : Set _) :=
          fun m ↦ let ⟨j, hj, _⟩ := hinf_fin (Nat.succ_pos k') H hH (qf m); ⟨j, hj⟩
        choose idxF hidxF using hbest
        have hcard_lt : Fintype.card (Fin (k' + 1)) < Fintype.card (Fin (k' + 2)) := by
          simp
        obtain ⟨m₁, m₂, hne_m, heq_idx⟩ := Fintype.exists_ne_map_eq_of_card_lt idxF hcard_lt
        have hsep : w ≤ |coord (qf m₂) - coord (qf m₁)| := by
          have h1 := hqfI m₁
          have h2 := hqfI m₂
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_m) with hlt | hgt
          · have h2m : ((2 * m₁.val + 1 : ℕ) : ℝ) + 1 ≤ ((2 * m₂.val : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 2 * m₁.val + 2 ≤ 2 * m₂.val)
            have hdiff : w ≤ coord (qf m₂) - coord (qf m₁) := by
              have hle1 := h1.2
              have hge2 := h2.1
              nlinarith
            exact hdiff.trans (le_abs_self _)
          · have h2m : ((2 * m₂.val + 1 : ℕ) : ℝ) + 1 ≤ ((2 * m₁.val : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 2 * m₂.val + 2 ≤ 2 * m₁.val)
            have hdiff : w ≤ coord (qf m₁) - coord (qf m₂) := by
              have hle2 := h2.2
              have hge1 := h1.1
              nlinarith
            rw [abs_sub_comm]
            exact hdiff.trans (le_abs_self _)
        have hbound := hpair_approx H hH (hqfQ m₁) (hqfQ m₂) hsep (idxF m₁) (hidxF m₁)
          (heq_idx ▸ hidxF m₂) p hp
        rcases le_total (Metric.infDist (qf m₁) (⋃ l, (H l : Set _)))
            (Metric.infDist (qf m₂) (⋃ l, (H l : Set _))) with hle | hle
        · rw [max_eq_right hle] at hbound
          exact ⟨qf m₂, Finset.mem_image_of_mem qf (Finset.mem_univ m₂), hbound⟩
        · rw [max_eq_left hle] at hbound
          exact ⟨qf m₁, Finset.mem_image_of_mem qf (Finset.mem_univ m₁), hbound⟩
      · -- Some interval `I m₀` misses `Q`: split into `Q_L` and `Q_R` and recurse on `k'`.
        push Not at hall
        rcases hall with ⟨m₀, hm₀⟩
        let a_cut : ℝ := xmin + ((2 * m₀.val : ℕ) : ℝ) * w
        let b_cut : ℝ := xmin + ((2 * m₀.val + 1 : ℕ) : ℝ) * w
        let Q_L : Finset (EuclideanSpace ℝ (Fin d)) := Q.filter fun q ↦ coord q < a_cut
        let Q_R : Finset (EuclideanSpace ℝ (Fin d)) := Q.filter fun q ↦ b_cut < coord q
        have hm₀_gt0 : 0 < m₀.val := by
          by_contra h0
          have hm0 : m₀.val = 0 := by omega
          apply hm₀ qmin hqminQ
          refine ⟨by simp [hm0, xmin], by simp [hm0, xmin]; linarith⟩
        have hm₀_lt : m₀.val < k' + 1 := by
          by_contra hge
          have hmeq : m₀.val = k' + 1 := by omega
          apply hm₀ qmax hqmaxQ
          have hxmax_eq : xmin + ((2 * (k' + 1) + 1 : ℕ) : ℝ) * w = xmax := by
            have heq_n : (2 * (k' + 1) + 1 : ℕ) = 2 * k' + 3 := by omega
            rw [heq_n]
            dsimp only [w, D]
            field_simp [(by positivity : ((2 * k' + 3 : ℕ) : ℝ) ≠ 0)]
            ring
          refine ⟨?_, ?_⟩
          · rw [hmeq]
            have hstep : ((2 * (k' + 1) : ℕ) : ℝ) ≤ ((2 * (k' + 1) + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 2 * (k' + 1) ≤ 2 * (k' + 1) + 1)
            nlinarith
          · rw [hmeq, hxmax_eq]
        have hQL_ne : Q_L.Nonempty := by
          refine ⟨qmin, Finset.mem_filter.mpr ⟨hqminQ, ?_⟩⟩
          dsimp only [a_cut, xmin]
          have : (0 : ℝ) < ((2 * m₀.val : ℕ) : ℝ) := by positivity
          nlinarith
        have hQR_ne : Q_R.Nonempty := by
          refine ⟨qmax, Finset.mem_filter.mpr ⟨hqmaxQ, ?_⟩⟩
          dsimp only [b_cut]
          have hlt_n : ((2 * m₀.val + 1 : ℕ) : ℝ) < ((2 * k' + 3 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * m₀.val + 1 < 2 * k' + 3)
          have hDw : ((2 * k' + 3 : ℕ) : ℝ) * w = xmax - xmin := by
            dsimp only [w, D]
            field_simp [(by positivity : ((2 * k' + 3 : ℕ) : ℝ) ≠ 0)]
          nlinarith
        have hQ_cover : ∀ q ∈ Q, q ∈ Q_L ∨ q ∈ Q_R := fun q hq ↦ by
          by_cases hlt : coord q < a_cut
          · exact Or.inl (Finset.mem_filter.mpr ⟨hq, hlt⟩)
          · right
            refine Finset.mem_filter.mpr ⟨hq, ?_⟩
            by_contra hle
            exact hm₀ q hq ⟨not_lt.mp hlt, not_lt.mp hle⟩
        obtain ⟨C_L, hCL_ne, hCL_sub, hCL_card, hCL_prop⟩ :=
          ih hk' Q_L hQL_ne fun q hq ↦ hQline q (Finset.mem_filter.mp hq).1
        obtain ⟨C_R, hCR_ne, hCR_sub, hCR_card, hCR_prop⟩ :=
          ih hk' Q_R hQR_ne fun q hq ↦ hQline q (Finset.mem_filter.mp hq).1
        let C : Finset (EuclideanSpace ℝ (Fin d)) := C_L ∪ C_R
        have hCne : C.Nonempty := hCL_ne.mono Finset.subset_union_left
        have hCsub : C ⊆ Q := Finset.union_subset
          (hCL_sub.trans (Finset.filter_subset _ Q)) (hCR_sub.trans (Finset.filter_subset _ Q))
        have hCcard : C.card ≤ 2 ^ (k' + 1) := by
          have h1 := Finset.card_union_le C_L C_R
          have h2 : 2 ^ (k' + 1) = 2 ^ (r + 1) + 2 ^ (r + 1) := by dsimp only [k']; ring
          have hCeq : C.card = (C_L ∪ C_R).card := rfl
          omega
        refine ⟨C, hCne, hCsub, hCcard, fun H hH p hp ↦ ?_⟩
        -- Choose closest line index in `Fin (k' + 1)` for every point in `C`.
        have hbest : ∀ q : EuclideanSpace ℝ (Fin d), ∃ j : Fin (k' + 1),
            Metric.infDist q (⋃ l, (H l : Set _)) = Metric.infDist q (H j : Set _) :=
          fun q ↦ let ⟨j, hj, _⟩ := hinf_fin (Nat.succ_pos k') H hH q; ⟨j, hj⟩
        choose idxF hidxF using hbest
        let R_L : Finset (Fin (k' + 1)) := C_L.image idxF
        let R_R : Finset (Fin (k' + 1)) := C_R.image idxF
        by_cases hshared : (R_L ∩ R_R).Nonempty
        · -- Subcase 2a: a common line `j₀` serves both some `q_L ∈ C_L` and some `q_R ∈ C_R`.
          rcases hshared with ⟨j₀, hj₀⟩
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hj₀).1 with ⟨q_L, hqL_CL, hidxL⟩
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hj₀).2 with ⟨q_R, hqR_CR, hidxR⟩
          have hqL_QL : q_L ∈ Q_L := hCL_sub hqL_CL
          have hqR_QR : q_R ∈ Q_R := hCR_sub hqR_CR
          have hsep : w ≤ |coord q_R - coord q_L| := by
            have h1 := (Finset.mem_filter.mp hqL_QL).2
            have h2 := (Finset.mem_filter.mp hqR_QR).2
            have hba : b_cut - a_cut = w := by dsimp only [a_cut, b_cut]; push_cast; ring
            have hdiff : w ≤ coord q_R - coord q_L := by linarith
            exact hdiff.trans (le_abs_self _)
          have hbound := hpair_approx H hH (Finset.mem_filter.mp hqL_QL).1
            (Finset.mem_filter.mp hqR_QR).1 hsep j₀ (hidxL ▸ hidxF q_L) (hidxR ▸ hidxF q_R) p hp
          rcases le_total (Metric.infDist q_L (⋃ l, (H l : Set _)))
              (Metric.infDist q_R (⋃ l, (H l : Set _))) with hle | hle
          · rw [max_eq_right hle] at hbound
            exact ⟨q_R, Finset.mem_union_right _ hqR_CR, hbound⟩
          · rw [max_eq_left hle] at hbound
            exact ⟨q_L, Finset.mem_union_left _ hqL_CL, hbound⟩
        · -- Subcase 2b: `R_L` and `R_R` are disjoint nonempty subsets of `Fin (k' + 1)`, so
          -- each has cardinality `≤ k'`; apply the `k'`-line coreset property on `C_L` or `C_R`.
          have hdisj : Disjoint R_L R_R :=
            Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hshared)
          have hRL_ne : R_L.Nonempty := hCL_ne.image idxF
          have hRR_ne : R_R.Nonempty := hCR_ne.image idxF
          have hsum_card : R_L.card + R_R.card ≤ k' + 1 := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact (Finset.card_le_univ _).trans (by simp)
          have hRL_le : R_L.card ≤ k' := by
            have := Finset.card_pos.mpr hRR_ne; omega
          have hRR_le : R_R.card ≤ k' := by
            have := Finset.card_pos.mpr hRL_ne; omega
          -- Helper: pack any nonempty `R ⊆ Fin (k' + 1)` with `R.card ≤ k'` into a `Fin k'` tuple
          -- with the exact same union of flats.
          have hpack : ∀ (R : Finset (Fin (k' + 1))), R.Nonempty → R.card ≤ k' →
              ∃ H' : Fin k' → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                (∀ i, (H' i).IsKFlat 1) ∧
                (⋃ i : Fin k', (H' i : Set (EuclideanSpace ℝ (Fin d)))) =
                  ⋃ j ∈ R, (H j : Set (EuclideanSpace ℝ (Fin d))) := by
            intro R hRne hRle
            obtain ⟨j₀, hj₀R⟩ := hRne
            let eR : Fin R.card ≃ R := (Fintype.equivFin R).symm.trans
              (Equiv.refl R) |> fun e ↦ (finCongr (Fintype.card_coe R)).symm.trans
                (Fintype.equivFin R).symm
            let idxR (i : Fin k') : Fin (k' + 1) :=
              if hi : i.val < R.card then (eR ⟨i.val, hi⟩).1 else j₀
            refine ⟨fun i ↦ H (idxR i), fun i ↦ hH (idxR i), ?_⟩
            ext x
            simp only [Set.mem_iUnion]
            constructor
            · rintro ⟨i, hx⟩
              refine ⟨idxR i, ?_, hx⟩
              dsimp only [idxR]
              split_ifs with hi
              · exact (eR ⟨i.val, hi⟩).2
              · exact hj₀R
            · rintro ⟨j, hjR, hx⟩
              let t := eR.symm ⟨j, hjR⟩
              refine ⟨⟨t.val, lt_of_lt_of_le t.isLt hRle⟩, ?_⟩
              dsimp only [idxR]
              rw [dite_eq_left t.isLt]
              have heq : (eR ⟨t.val, t.isLt⟩).1 = j := by
                have := eR.apply_symm_apply ⟨j, hjR⟩
                exact congrArg Subtype.val this
              rwa [heq]
          have hfac_le : ((4 * k' + 2 : ℕ) : ℝ) ≤ ((4 * (k' + 1) + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 4 * k' + 2 ≤ 4 * (k' + 1) + 2)
          rcases hQ_cover p hp with hpL | hpR
          · obtain ⟨H_L, hHL_flat, hHL_union⟩ := hpack R_L hRL_ne hRL_le
            obtain ⟨q, hqCL, hqbound⟩ := hCL_prop H_L hHL_flat p hpL
            have hsub_union : (⋃ i : Fin k', (H_L i : Set (EuclideanSpace ℝ (Fin d)))) ⊆
                ⋃ j : Fin (k' + 1), (H j : Set (EuclideanSpace ℝ (Fin d))) := by
              rw [hHL_union]; intro x hx
              rcases Set.mem_iUnion₂.mp hx with ⟨j, _, hj⟩
              exact Set.mem_iUnion.mpr ⟨j, hj⟩
            have hHL_ne : (⋃ i : Fin k', (H_L i : Set (EuclideanSpace ℝ (Fin d)))).Nonempty :=
              (hHL_flat ⟨0, hk'⟩).nonempty.mono
                (Set.subset_iUnion (fun i : Fin k' ↦ (H_L i : Set (EuclideanSpace ℝ (Fin d))))
                  ⟨0, hk'⟩)
            have hp_le : Metric.infDist p (⋃ j, (H j : Set _)) ≤
                Metric.infDist p (⋃ i, (H_L i : Set _)) :=
              Metric.infDist_le_infDist_of_subset hsub_union hHL_ne
            have hq_eq : Metric.infDist q (⋃ i, (H_L i : Set _)) =
                Metric.infDist q (⋃ j, (H j : Set _)) := by
              apply le_antisymm
              · rw [hidxF q, hHL_union]
                exact Metric.infDist_le_infDist_of_subset
                  (Set.subset_biUnion_of_mem
                    (u := fun j : Fin (k' + 1) ↦ (H j : Set (EuclideanSpace ℝ (Fin d))))
                    (Finset.mem_image_of_mem idxF hqCL))
                  (hH (idxF q)).nonempty
              · exact Metric.infDist_le_infDist_of_subset hsub_union hHL_ne
            refine ⟨q, Finset.mem_union_left _ hqCL, ?_⟩
            rw [hq_eq] at hqbound
            exact hp_le.trans (hqbound.trans (mul_le_mul_of_nonneg_right hfac_le
              Metric.infDist_nonneg))
          · obtain ⟨H_R, hHR_flat, hHR_union⟩ := hpack R_R hRR_ne hRR_le
            obtain ⟨q, hqCR, hqbound⟩ := hCR_prop H_R hHR_flat p hpR
            have hsub_union : (⋃ i : Fin k', (H_R i : Set (EuclideanSpace ℝ (Fin d)))) ⊆
                ⋃ j : Fin (k' + 1), (H j : Set (EuclideanSpace ℝ (Fin d))) := by
              rw [hHR_union]; intro x hx
              rcases Set.mem_iUnion₂.mp hx with ⟨j, _, hj⟩
              exact Set.mem_iUnion.mpr ⟨j, hj⟩
            have hHR_ne : (⋃ i : Fin k', (H_R i : Set (EuclideanSpace ℝ (Fin d)))).Nonempty :=
              (hHR_flat ⟨0, hk'⟩).nonempty.mono
                (Set.subset_iUnion (fun i : Fin k' ↦ (H_R i : Set (EuclideanSpace ℝ (Fin d))))
                  ⟨0, hk'⟩)
            have hp_le : Metric.infDist p (⋃ j, (H j : Set _)) ≤
                Metric.infDist p (⋃ i, (H_R i : Set _)) :=
              Metric.infDist_le_infDist_of_subset hsub_union hHR_ne
            have hq_eq : Metric.infDist q (⋃ i, (H_R i : Set _)) =
                Metric.infDist q (⋃ j, (H j : Set _)) := by
              apply le_antisymm
              · rw [hidxF q, hHR_union]
                exact Metric.infDist_le_infDist_of_subset
                  (Set.subset_biUnion_of_mem
                    (u := fun j : Fin (k' + 1) ↦ (H j : Set (EuclideanSpace ℝ (Fin d))))
                    (Finset.mem_image_of_mem idxF hqCR))
                  (hH (idxF q)).nonempty
              · exact Metric.infDist_le_infDist_of_subset hsub_union hHR_ne
            refine ⟨q, Finset.mem_union_right _ hqCR, ?_⟩
            rw [hq_eq] at hqbound
            exact hp_le.trans (hqbound.trans (mul_le_mul_of_nonneg_right hfac_le
              Metric.infDist_nonneg))

end OneDimKLine

/-! ### Theorem 2(a) and Theorem 7: Total Sensitivity for $k$-Line Clustering -/

section Theorem7

/-- Absorbing `k^z` into a `z`-dependent constant times `k^k` for all `k ≥ 1`. -/
private lemma nat_rpow_le_const_mul_self_pow {z : ℝ} (hz : 0 < z) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ z ≤ (max (Nat.ceil z : ℝ) 1) ^ z * (k : ℝ) ^ k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hpow1 : (1 : ℝ) ≤ (k : ℝ) ^ k := one_le_pow₀ hk1
  have hmax1 : (1 : ℝ) ≤ max (Nat.ceil z : ℝ) 1 := le_max_right _ _
  have hmaxz1 : (1 : ℝ) ≤ (max (Nat.ceil z : ℝ) 1) ^ z := Real.one_le_rpow hmax1 hz.le
  by_cases hkle : k ≤ Nat.ceil z
  · have hkr : (k : ℝ) ≤ max (Nat.ceil z : ℝ) 1 :=
      (Nat.cast_le.mpr hkle).trans (le_max_left _ _)
    calc (k : ℝ) ^ z
        ≤ (max (Nat.ceil z : ℝ) 1) ^ z := Real.rpow_le_rpow (by positivity) hkr hz.le
      _ ≤ (max (Nat.ceil z : ℝ) 1) ^ z * (k : ℝ) ^ k :=
          le_mul_of_one_le_right (by positivity) hpow1
  · have hzle : z ≤ (k : ℝ) := (Nat.le_ceil z).trans (Nat.cast_le.mpr (not_le.mp hkle).le)
    calc (k : ℝ) ^ z
        ≤ (k : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 hzle
      _ = (k : ℝ) ^ k := Real.rpow_natCast (k : ℝ) k
      _ ≤ (max (Nat.ceil z : ℝ) 1) ^ z * (k : ℝ) ^ k :=
          le_mul_of_one_le_left (by positivity) hmaxz1

/-- Explicit multiset total-sensitivity bound for $k$-line clustering in $\mathbb{R}^d$:
$\mathfrak{S}_P \le 2 \alpha^2 k \cdot 2^k (4 k + 2)^z (1 + \ln |P|) + \alpha$ for $P \neq 0$,
where $\alpha = \max(1, 2^{z - 1})$. -/
theorem multisetTotalSensitivity_kLine_explicit {d k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z)
    (P : Multiset (EuclideanSpace ℝ (Fin d))) :
    let prob := projectiveClusteringProblem d 1 k hk z hz
    let α : ℝ := if z ≤ 1 then 1 else (2 : ℝ) ^ (z - 1)
    prob.multisetTotalSensitivity P ≤
      if P.card = 0 then 0
      else 2 * α ^ 2 * (k : ℝ) * (2 : ℝ) ^ k * ((4 * k + 2 : ℕ) : ℝ) ^ z *
        (1 + Real.log (P.card : ℝ)) + α := by
  classical
  intro prob α
  by_cases hP0 : P.card = 0
  · rw [ite_eq_left hP0]
    have hPe : P = 0 := Multiset.card_eq_zero.mp hP0
    subst hPe
    rw [prob.multisetTotalSensitivity_eq_sum]; simp
  rw [ite_eq_right hP0]
  have hPpos : 1 ≤ P.card := Nat.one_le_iff_ne_zero.mpr hP0
  have hlog_nn : 0 ≤ Real.log (P.card : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hPpos)
  have hα1 : 1 ≤ α := by
    dsimp only [α]; split_ifs with h
    · exact le_rfl
    · exact Real.one_le_rpow (by norm_num) (by linarith)
  by_cases hd0 : d = 0
  · subst hd0
    -- In `ℝ^0`, every point equals `0`, so total sensitivity is `0`.
    have hts0 : prob.multisetTotalSensitivity P = 0 := by
      rw [prob.multisetTotalSensitivity_eq_sum]
      refine Multiset.sum_eq_zero fun x hx ↦ ?_
      rcases Multiset.mem_map.mp hx with ⟨p, _, rfl⟩
      refine le_antisymm ?_ (prob.multisetSensitivity_nonneg P p)
      refine prob.multisetSensitivity_le le_rfl fun F hF ↦ ?_
      rw [projectiveClusteringProblem_shapes] at hF
      rcases mem_projectiveShapes_iff.mp hF with ⟨H, hH, rfl⟩
      obtain ⟨q, hq⟩ := (hH ⟨0, hk⟩).nonempty
      have hpmem : p ∈ ⋃ r : Fin k, (H r : Set (EuclideanSpace ℝ (Fin 0))) :=
        Set.mem_iUnion.mpr ⟨⟨0, hk⟩, (Subsingleton.elim p q) ▸ hq⟩
      rw [prob.pointShapeDist_eq_zero_of_mem hpmem, zero_mul]
    rw [hts0]; positivity
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  -- Step 1: Project `P` onto an optimal `k`-tuple of lines `Fstar = ⋃ r, ℓ r`.
  obtain ⟨Fstar, hFstar_mem, hFstar_opt⟩ := exists_optimal_projectiveShape hd1 hk hz P
  obtain ⟨proj, hproj⟩ := exists_isProjection_projectiveClustering hk hz hFstar_mem
  have htri : prob.SatisfiesRelaxedTriangle α := by
    dsimp only [α]; split_ifs with hz1
    · exact powEuclideanDist_relaxedTriangle_lt_one hk hz hz1
    · exact powEuclideanDist_relaxedTriangle_one_le hk (not_le.mp hz1).le
  have hthm3 := totalSensitivity_le_of_proj prob htri
    (fun F hF ↦ hFstar_opt F (by rwa [projectiveClusteringProblem_shapes] at hF)) hproj
  let P' := ShapeFittingProblem.projectMultiset proj P
  -- Step 2: Partition `P'` across the `k` lines `ℓ r` of `Fstar`.
  rcases mem_projectiveShapes_iff.mp hFstar_mem with ⟨ℓ, hℓ, hFstar_eq⟩
  have hidx_ex : ∀ p' : EuclideanSpace ℝ (Fin d), p' ∈ Fstar → ∃ r : Fin k, p' ∈ (ℓ r : Set _) := by
    intro p' hp'
    rw [hFstar_eq] at hp'
    exact Set.mem_iUnion.mp hp'
  let idx (p' : EuclideanSpace ℝ (Fin d)) : Fin k :=
    if h : p' ∈ Fstar then (hidx_ex p' h).choose else ⟨0, hk⟩
  let P'_r (r : Fin k) : Multiset (EuclideanSpace ℝ (Fin d)) := P'.filter fun p' ↦ idx p' = r
  have hP'_sum : ∑ r : Fin k, P'_r r = P' := by
    ext x
    rw [Multiset.count_sum']
    have hsingle : ∑ r : Fin k, (P'_r r).count x = (P'_r (idx x)).count x := by
      rw [Finset.sum_eq_single (idx x)]
      · intro r _ hne
        exact Multiset.count_eq_zero_of_notMem fun hx ↦ hne (Multiset.mem_filter.mp hx).2.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle]
    dsimp only [P'_r]
    exact Multiset.count_filter_of_pos (p := fun p' ↦ idx p' = idx x) rfl
  -- Step 3: On each single line `ℓ r`, bound `multisetTotalSensitivity (P'_r r)` via peeling.
  have hline_bound : ∀ r : Fin k, prob.multisetTotalSensitivity (P'_r r) ≤
      (2 : ℝ) ^ k * ((4 * k + 2 : ℕ) : ℝ) ^ z * (1 + Real.log (P.card : ℝ)) := by
    intro r
    have hflat := hℓ r
    obtain ⟨a₀, ha₀⟩ := hflat.nonempty
    have hdim_le : Module.finrank ℝ (ℓ r).direction ≤ 1 :=
      (AffineSubspace.isKFlat_iff_finrank.mp hflat).2.le
    -- Find a unit vector `e` such that every point of `ℓ r` is `a₀ + x • e`.
    have he_ex : ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧
        ∀ p ∈ (ℓ r : Set _), ∃ x : ℝ, p = a₀ + x • e := by
      by_cases hdim0 : Module.finrank ℝ (ℓ r).direction = 0
      · let e₀ := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd1⟩
        refine ⟨e₀, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd1⟩, fun p hp ↦ ?_⟩
        have hsub0 : p - a₀ ∈ (ℓ r).direction := by
          simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hp ha₀
        have hbot : (ℓ r).direction = ⊥ :=
          Submodule.finrank_eq_zero.mp hdim0
        rw [hbot, Submodule.mem_bot] at hsub0
        exact ⟨0, by rw [zero_smul, add_zero]; exact sub_eq_zero.mp hsub0⟩
      · have hdim1 : Module.finrank ℝ (ℓ r).direction = 1 := by omega
        let b := (stdOrthonormalBasis ℝ (ℓ r).direction).reindex (finCongr hdim1)
        refine ⟨(b 0 : EuclideanSpace ℝ (Fin d)), b.orthonormal.1 0, fun p hp ↦ ?_⟩
        have hsub : p - a₀ ∈ (ℓ r).direction := by
          simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hp ha₀
        let v : (ℓ r).direction := ⟨p - a₀, hsub⟩
        have hsum := congrArg (ℓ r).direction.subtype (b.sum_repr v)
        simp only [Fin.sum_univ_one, map_smul] at hsum
        refine ⟨(b.repr v).ofLp 0, ?_⟩
        have hveq : p - a₀ = (b.repr v).ofLp 0 • (b 0 : EuclideanSpace ℝ (Fin d)) := hsum.symm
        calc p = a₀ + (p - a₀) := by abel
          _ = a₀ + (b.repr v).ofLp 0 • (b 0 : EuclideanSpace ℝ (Fin d)) := by rw [hveq]
    obtain ⟨e, he1, hline_param⟩ := he_ex
    have hΛ1 : (1 : ℝ) ≤ ((4 * k + 2 : ℕ) : ℝ) ^ z :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 4 * k + 2)) hz.le
    have hpeel := multisetTotalSensitivity_le_of_lInftyCoreset prob (P := P'_r r)
      (Λ := ((4 * k + 2 : ℕ) : ℝ) ^ z) hΛ1 (g := 2 ^ k) (fun A hAne hAsub ↦ by
        have hAline : ∀ p ∈ A, ∃ x : ℝ, p = a₀ + x • e := fun p hp ↦ by
          have hpP'r : p ∈ P'_r r := Multiset.mem_toFinset.mp (hAsub hp)
          have hpP' : p ∈ P' := (Multiset.mem_filter.mp hpP'r).1
          have hidx_eq : idx p = r := (Multiset.mem_filter.mp hpP'r).2
          have hpFstar : p ∈ Fstar := by
            dsimp only [P'] at hpP'
            rw [ShapeFittingProblem.projectMultiset_eq_map] at hpP'
            rcases Multiset.mem_map.mp hpP' with ⟨q, _, rfl⟩
            exact (prob.isProjection_iff.mp hproj q).1
          have hp_ell : p ∈ (ℓ r : Set _) := by
            rw [← hidx_eq]
            dsimp only [idx]
            rw [dite_eq_left hpFstar]
            exact (hidx_ex p hpFstar).choose_spec
          exact hline_param p hp_ell
        obtain ⟨C, _, hCsub, hCcard, hCprop⟩ :=
          exists_lInftyCoreset_line_kLines a₀ e he1 k hk A hAne hAline
        refine ⟨C, hCsub, hCcard, fun F hF p hp ↦ ?_⟩
        rw [projectiveClusteringProblem_shapes] at hF
        rcases mem_projectiveShapes_iff.mp hF with ⟨H, hH, rfl⟩
        obtain ⟨q, hqC, hqle⟩ := hCprop H hH p hp
        refine ⟨q, hqC, ?_⟩
        rw [pointShapeDist_projectiveClustering_eq hk hz p hF,
          pointShapeDist_projectiveClustering_eq hk hz q hF]
        calc (Metric.infDist p (⋃ j, (H j : Set _))) ^ z
            ≤ (((4 * k + 2 : ℕ) : ℝ) * Metric.infDist q (⋃ j, (H j : Set _))) ^ z :=
              Real.rpow_le_rpow Metric.infDist_nonneg hqle hz.le
          _ = ((4 * k + 2 : ℕ) : ℝ) ^ z * (Metric.infDist q (⋃ j, (H j : Set _))) ^ z :=
              Real.mul_rpow (by positivity) Metric.infDist_nonneg)
    by_cases hcard0 : (P'_r r).card = 0
    · rw [ite_eq_left hcard0] at hpeel
      exact hpeel.trans (by positivity)
    · rw [ite_eq_right hcard0] at hpeel
      have hcard_le : (P'_r r).card ≤ P.card := by
        calc (P'_r r).card ≤ P'.card := Multiset.card_le_card (Multiset.filter_le _ _)
          _ = P.card := by
              dsimp only [P']
              rw [ShapeFittingProblem.projectMultiset_eq_map, Multiset.card_map]
      have hlog_le : Real.log ((P'_r r).card : ℝ) ≤ Real.log (P.card : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)) (Nat.cast_le.mpr hcard_le)
      calc prob.multisetTotalSensitivity (P'_r r)
          ≤ ((4 * k + 2 : ℕ) : ℝ) ^ z * ((2 ^ k : ℕ) : ℝ) *
              (1 + Real.log ((P'_r r).card : ℝ)) := hpeel
        _ ≤ ((4 * k + 2 : ℕ) : ℝ) ^ z * (2 : ℝ) ^ k * (1 + Real.log (P.card : ℝ)) := by
            push_cast
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 : ℝ) ^ k * ((4 * k + 2 : ℕ) : ℝ) ^ z * (1 + Real.log (P.card : ℝ)) := by ring
  have hP'_ts : prob.multisetTotalSensitivity P' ≤
      (k : ℝ) * (2 : ℝ) ^ k * ((4 * k + 2 : ℕ) : ℝ) ^ z * (1 + Real.log (P.card : ℝ)) := by
    calc prob.multisetTotalSensitivity P'
        = prob.multisetTotalSensitivity (∑ r : Fin k, P'_r r) := by rw [hP'_sum]
      _ ≤ ∑ r : Fin k, prob.multisetTotalSensitivity (P'_r r) :=
          multisetTotalSensitivity_sum_le prob P'_r
      _ ≤ ∑ _r : Fin k, ((2 : ℝ) ^ k * ((4 * k + 2 : ℕ) : ℝ) ^ z *
            (1 + Real.log (P.card : ℝ))) := Finset.sum_le_sum fun r _ ↦ hline_bound r
      _ = (k : ℝ) * (2 : ℝ) ^ k * ((4 * k + 2 : ℕ) : ℝ) ^ z * (1 + Real.log (P.card : ℝ)) := by
          simp; ring
  have hmul := mul_le_mul_of_nonneg_left hP'_ts (by positivity : 0 ≤ 2 * α ^ 2)
  have hthm3' :
      prob.multisetTotalSensitivity P ≤ 2 * α ^ 2 * prob.multisetTotalSensitivity P' + α :=
    hthm3
  linarith

/-- **Theorem 2(a) & Theorem 7** (`thm:tsklinecenter`, `main.tex:267, 424-428`):
for $k$-line clustering in $\mathbb{R}^d$ with $z$-th power of Euclidean distance ($z > 0$),
there exists a constant $C(z) > 0$ and a function $f(k) = 2 k + 1$ depending only on $k$ such that
for all $d \ge 0$, $k \ge 1$, and $n \ge 2$, $\mathfrak{S}_n \le C(z) \cdot k^{f(k)} \ln n$
(dimension-independent). -/
theorem totalSensitivityFn_kLine_le {z : ℝ} (hz : 0 < z) :
    ∃ (f : ℕ → ℕ) (C : ℝ), 0 < C ∧ ∀ {d k : ℕ} (hk : 1 ≤ k) {n : ℕ}, 2 ≤ n →
      (projectiveClusteringProblem d 1 k hk z hz).totalSensitivityFn n ≤
        C * (k : ℝ) ^ (f k) * Real.log (n : ℝ) := by
  let α : ℝ := if z ≤ 1 then 1 else (2 : ℝ) ^ (z - 1)
  have hα1 : 1 ≤ α := by
    dsimp only [α]; split_ifs with h
    · exact le_rfl
    · exact Real.one_le_rpow (by norm_num) (by linarith)
  let Mz : ℝ := (max (Nat.ceil z : ℝ) 1) ^ z
  let C : ℝ := 12 * α ^ 2 * (6 : ℝ) ^ z * Mz + 2 * α
  refine ⟨fun k ↦ 2 * k + 1, C, by positivity, fun {d k} hk {n} hn ↦ ?_⟩
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) (hehalf.trans h2n)
  refine ShapeFittingProblem.totalSensitivityFn_le _ (by positivity) fun P hPcard ↦ ?_
  rw [ShapeFittingProblem.totalSensitivity_eq_multisetTotalSensitivity]
  have hbase := multisetTotalSensitivity_kLine_explicit hk hz P.val
  dsimp only at hbase
  have hcard_eq : P.val.card = n := hPcard
  rw [hcard_eq, ite_eq_right (by omega : n ≠ 0)] at hbase
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have h2pow : (2 : ℝ) ^ k ≤ 2 * (k : ℝ) ^ k := by
    by_cases hk1_eq : k = 1
    · subst hk1_eq; norm_num
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      calc (2 : ℝ) ^ k ≤ (k : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hk2 k
        _ ≤ 2 * (k : ℝ) ^ k := by linarith [one_le_pow₀ hk1 (n := k)]
  have h4k2 : ((4 * k + 2 : ℕ) : ℝ) ^ z ≤ (6 : ℝ) ^ z * Mz * (k : ℝ) ^ k := by
    have hle : ((4 * k + 2 : ℕ) : ℝ) ≤ 6 * (k : ℝ) := by
      exact_mod_cast (by omega : 4 * k + 2 ≤ 6 * k)
    calc ((4 * k + 2 : ℕ) : ℝ) ^ z
        ≤ (6 * (k : ℝ)) ^ z := Real.rpow_le_rpow (by positivity) hle hz.le
      _ = (6 : ℝ) ^ z * (k : ℝ) ^ z := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ (6 : ℝ) ^ z * (Mz * (k : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (nat_rpow_le_const_mul_self_pow hz hk) (by positivity)
      _ = (6 : ℝ) ^ z * Mz * (k : ℝ) ^ k := by ring
  have hone_log : 1 + Real.log (n : ℝ) ≤ 3 * Real.log (n : ℝ) := by linarith
  have hkpow : (k : ℝ) * (k : ℝ) ^ k * (k : ℝ) ^ k = (k : ℝ) ^ (2 * k + 1) := by
    rw [mul_assoc, ← pow_add, show k + k = 2 * k by omega, ← pow_succ']
  have hkpow1 : (1 : ℝ) ≤ (k : ℝ) ^ (2 * k + 1) := one_le_pow₀ hk1
  have hmain : 2 * α ^ 2 * (k : ℝ) * (2 : ℝ) ^ k * ((4 * k + 2 : ℕ) : ℝ) ^ z *
      (1 + Real.log (n : ℝ)) ≤ 12 * α ^ 2 * (6 : ℝ) ^ z * Mz * (k : ℝ) ^ (2 * k + 1) *
        Real.log (n : ℝ) := by
    calc 2 * α ^ 2 * (k : ℝ) * (2 : ℝ) ^ k * ((4 * k + 2 : ℕ) : ℝ) ^ z * (1 + Real.log (n : ℝ))
        ≤ 2 * α ^ 2 * (k : ℝ) * (2 * (k : ℝ) ^ k) * ((6 : ℝ) ^ z * Mz * (k : ℝ) ^ k) *
            (3 * Real.log (n : ℝ)) := by
          have h1 : (2 : ℝ) ^ k * ((4 * k + 2 : ℕ) : ℝ) ^ z ≤
              (2 * (k : ℝ) ^ k) * ((6 : ℝ) ^ z * Mz * (k : ℝ) ^ k) :=
            mul_le_mul h2pow h4k2 (by positivity) (by positivity)
          have h2 : 2 * α ^ 2 * (k : ℝ) * ((2 : ℝ) ^ k * ((4 * k + 2 : ℕ) : ℝ) ^ z) ≤
              2 * α ^ 2 * (k : ℝ) * ((2 * (k : ℝ) ^ k) * ((6 : ℝ) ^ z * Mz * (k : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 := mul_le_mul h2 hone_log (by linarith) (by positivity)
          linarith
      _ = 12 * α ^ 2 * (6 : ℝ) ^ z * Mz * ((k : ℝ) * (k : ℝ) ^ k * (k : ℝ) ^ k) *
            Real.log (n : ℝ) := by ring
      _ = 12 * α ^ 2 * (6 : ℝ) ^ z * Mz * (k : ℝ) ^ (2 * k + 1) * Real.log (n : ℝ) := by
          rw [hkpow]
  have hα_term : α ≤ 2 * α * (k : ℝ) ^ (2 * k + 1) * Real.log (n : ℝ) := by
    have h1 : α ≤ 2 * α * Real.log (n : ℝ) := by nlinarith
    have h2 : 2 * α * Real.log (n : ℝ) ≤ 2 * α * (k : ℝ) ^ (2 * k + 1) * Real.log (n : ℝ) := by
      nlinarith
    linarith
  calc (projectiveClusteringProblem d 1 k hk z hz).multisetTotalSensitivity P.val
      ≤ 2 * α ^ 2 * (k : ℝ) * (2 : ℝ) ^ k * ((4 * k + 2 : ℕ) : ℝ) ^ z *
          (1 + Real.log (n : ℝ)) + α := hbase
    _ ≤ 12 * α ^ 2 * (6 : ℝ) ^ z * Mz * (k : ℝ) ^ (2 * k + 1) * Real.log (n : ℝ) +
          2 * α * (k : ℝ) ^ (2 * k + 1) * Real.log (n : ℝ) := add_le_add hmain hα_term
    _ = C * (k : ℝ) ^ (2 * k + 1) * Real.log (n : ℝ) := by dsimp only [C]; ring

/-- **Theorem 7** (`thm:tsklinecenter`, `main.tex:424-428`, `Finset` form). -/
theorem totalSensitivity_kLine_le {z : ℝ} (hz : 0 < z) :
    ∃ (f : ℕ → ℕ) (C : ℝ), 0 < C ∧ ∀ {d k : ℕ} (hk : 1 ≤ k)
      (P : Finset (EuclideanSpace ℝ (Fin d))), 2 ≤ P.card →
        (projectiveClusteringProblem d 1 k hk z hz).totalSensitivity P ≤
          C * (k : ℝ) ^ (f k) * Real.log (P.card : ℝ) := by
  obtain ⟨f, C, hC, hfn⟩ := totalSensitivityFn_kLine_le hz
  exact ⟨f, C, hC, fun {d k} hk P hP ↦
    ((projectiveClusteringProblem d 1 k hk z hz).totalSensitivity_le_totalSensitivityFn P).trans
      (hfn hk hP)⟩

end Theorem7

/-! ### Theorem 8: Tightness of $k$-Line Total Sensitivity (Counterexample & Repair) -/

section Theorem8

/-- **Theorem 8 Case-1 counterexample at $k = 1$** (`main.tex:438-440`):
in $\mathbb{R}^2$ with Euclidean distance ($z = 1$), a single line is a hyperplane, so every
finite instance $P \subset \mathbb{R}^2$ satisfies $\mathfrak{S}_P \le 3^{3/2}$ uniformly in $|P|$.
In particular, no $\Omega(\log n)$ lower bound holds at $k = 1$. -/
theorem kLine_tightness_counterexample_k_one :
    (∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      (projectiveClusteringProblem 2 1 1 le_rfl 1 zero_lt_one).totalSensitivity P ≤
        (3 : ℝ) ^ ((3 : ℝ) / 2)) ∧
    (∀ c : ℝ, 0 < c → ∃ n : ℕ, 2 ≤ n ∧ ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n →
        (projectiveClusteringProblem 2 1 1 le_rfl 1 zero_lt_one).totalSensitivity P <
          c * Real.log (n : ℝ)) := by
  have hub : ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      (projectiveClusteringProblem 2 1 1 le_rfl 1 zero_lt_one).totalSensitivity P ≤
        (3 : ℝ) ^ ((3 : ℝ) / 2) := fun P ↦ by
    have h := (totalSensitivity_hyperplane (d := 2) (by norm_num) (z := 1) le_rfl P).1
      (by norm_num)
    simpa only [show 2 - 1 = 1 by rfl, show ((2 + 1 : ℕ) : ℝ) = (3 : ℝ) by norm_num,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using h
  refine ⟨hub, fun c hc ↦ ?_⟩
  let n : ℕ := max 2 (Nat.ceil (Real.exp (((3 : ℝ) ^ ((3 : ℝ) / 2) + 1) / c)))
  refine ⟨n, le_max_left _ _, fun P _ ↦ ?_⟩
  have hn_ge : Real.exp (((3 : ℝ) ^ ((3 : ℝ) / 2) + 1) / c) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hlog_ge : ((3 : ℝ) ^ ((3 : ℝ) / 2) + 1) / c ≤ Real.log (n : ℝ) := by
    calc ((3 : ℝ) ^ ((3 : ℝ) / 2) + 1) / c
        = Real.log (Real.exp (((3 : ℝ) ^ ((3 : ℝ) / 2) + 1) / c)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hn_ge
  have hmul := mul_le_mul_of_nonneg_left hlog_ge hc.le
  rw [mul_div_cancel₀ _ hc.ne'] at hmul
  linarith [hub P]

/-- **Theorem 8** (`main.tex:438-440`, sharp repair for all $k \ge 2$):
for every $k \ge 2$ and every $n \ge 2$, there exists an $n$-point instance $P \subset \mathbb{R}^2$
of the $k$-line clustering problem with Euclidean distance ($z = 1$) whose total sensitivity
satisfies $\mathfrak{S}_P > \sum_{i = 1}^n \frac{1}{2 + i} > \frac{1}{3} \ln n$. -/
theorem kLine_totalSensitivity_lower_bound {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 2 ≤ n) :
    let prob := projectiveClusteringProblem 2 1 k (by omega) 1 zero_lt_one
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧
      ∑ i : Fin n, (1 : ℝ) / ((i.val + 3 : ℕ) : ℝ) < prob.totalSensitivity P ∧
      (1 / 3 : ℝ) * Real.log (n : ℝ) < prob.totalSensitivity P := by
  classical
  intro prob
  have hk1 : 1 ≤ k := by omega
  let p (i : Fin n) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![((2 : ℝ)⁻¹) ^ i.val, 0]
  have hp_inj : Function.Injective p := by
    intro i j hij
    have h0 : ((2 : ℝ)⁻¹) ^ i.val = ((2 : ℝ)⁻¹) ^ j.val :=
      congrFun (congrArg WithLp.ofLp hij) 0
    have hval : i.val = j.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt).ne' h0
      · exact (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hgt).ne h0
    exact Fin.ext hval
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image p
  have hPcard : P.card = n := by
    rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  -- Unit basis vectors `e₀ = (1, 0)` and `e₁ = (0, 1)` in `ℝ^2`.
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  have he₁_norm : ‖e₁‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₁_norm; norm_num at he₁_norm
  -- Distance from `q` to `{x | ⟪u, x⟫ = c}` when `‖u‖ = 1` equals `|⟪u, q⟫ - c|`.
  have hinf_hyp : ∀ (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) (c : ℝ)
      (q : EuclideanSpace ℝ (Fin 2)),
      Metric.infDist q {x : EuclideanSpace ℝ (Fin 2) | ⟪u, x⟫_ℝ = c} = |⟪u, q⟫_ℝ - c| := by
    intro u hu c q
    let q₀ : EuclideanSpace ℝ (Fin 2) := q - (⟪u, q⟫_ℝ - c) • u
    have hq₀ : ⟪u, q₀⟫_ℝ = c := by
      dsimp only [q₀]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      ring
    apply le_antisymm
    · calc Metric.infDist q {x | ⟪u, x⟫_ℝ = c}
          ≤ dist q q₀ := Metric.infDist_le_dist_of_mem hq₀
        _ = ‖(⟪u, q⟫_ℝ - c) • u‖ := by rw [dist_eq_norm]; simp [q₀]
        _ = |⟪u, q⟫_ℝ - c| := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
    · have : Nonempty ({x : EuclideanSpace ℝ (Fin 2) | ⟪u, x⟫_ℝ = c} : Set _) := ⟨⟨q₀, hq₀⟩⟩
      rw [Metric.infDist_eq_iInf]
      refine le_ciInf fun x ↦ ?_
      have hcs := abs_real_inner_le_norm u (q - x.1)
      have hx : ⟪u, x.1⟫_ℝ = c := x.2
      rw [hu, one_mul, inner_sub_right, hx, ← dist_eq_norm] at hcs
      exact hcs
  -- For each `i : Fin n`, define the `k`-tuple of lines `H_i`: `y`-axis plus `y = 2^{-(i+1)}`.
  have hsens_gt : ∀ i : Fin n, (1 : ℝ) / ((i.val + 3 : ℕ) : ℝ) < prob.sensitivity P (p i) := by
    intro i
    let hV : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      AffineSubspace.hyperplaneOfNormal e₀ 0
    let hH : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      AffineSubspace.hyperplaneOfNormal e₁ (((2 : ℝ)⁻¹) ^ (i.val + 1))
    have hV_flat : hV.IsKFlat 1 := by
      have h := AffineSubspace.isAffineHyperplane_hyperplaneOfNormal he₀_ne 0
      rw [AffineSubspace.isAffineHyperplane_iff_isKFlat_pred
        (by rw [finrank_euclideanSpace_fin]; norm_num), finrank_euclideanSpace_fin] at h
      exact h
    have hH_flat : hH.IsKFlat 1 := by
      have h :=
        AffineSubspace.isAffineHyperplane_hyperplaneOfNormal he₁_ne (((2 : ℝ)⁻¹) ^ (i.val + 1))
      rw [AffineSubspace.isAffineHyperplane_iff_isKFlat_pred
        (by rw [finrank_euclideanSpace_fin]; norm_num), finrank_euclideanSpace_fin] at h
      exact h
    let H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun r ↦ if r.val = 0 then hV else hH
    have hH_all : ∀ r : Fin k, (H r).IsKFlat 1 := fun r ↦ by
      dsimp only [H]; split_ifs
      · exact hV_flat
      · exact hH_flat
    let F : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ r : Fin k, (H r : Set _)
    have hF_proj : F ∈ projectiveShapes 2 1 k := mem_projectiveShapes_iff.mpr ⟨H, hH_all, rfl⟩
    have hF_mem : F ∈ prob.shapes := by rw [projectiveClusteringProblem_shapes]; exact hF_proj
    have hF_eq : F = (hV : Set _) ∪ (hH : Set _) := by
      ext x
      simp only [F, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨r, hr⟩
        dsimp only [H] at hr
        split_ifs at hr
        · exact Or.inl hr
        · exact Or.inr hr
      · rintro (hx | hx)
        · exact ⟨⟨0, hk1⟩, by simp [H, hx]⟩
        · exact ⟨⟨1, hk⟩, by simp [H, hx]⟩
    have hdist_V : ∀ j : Fin n,
        Metric.infDist (p j) (hV : Set _) = ((2 : ℝ)⁻¹) ^ j.val := fun j ↦ by
      rw [AffineSubspace.coe_hyperplaneOfNormal he₀_ne, hinf_hyp e₀ he₀_norm]
      have hinner : ⟪e₀, p j⟫_ℝ = ((2 : ℝ)⁻¹) ^ j.val := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [e₀, p, EuclideanSpace.basisFun_apply, dotProduct, Fin.sum_univ_two]
      rw [hinner, sub_zero, abs_of_nonneg (by positivity)]
    have hdist_H : ∀ j : Fin n,
        Metric.infDist (p j) (hH : Set _) = ((2 : ℝ)⁻¹) ^ (i.val + 1) := fun j ↦ by
      rw [AffineSubspace.coe_hyperplaneOfNormal he₁_ne, hinf_hyp e₁ he₁_norm]
      have hinner : ⟪e₁, p j⟫_ℝ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [e₁, p, EuclideanSpace.basisFun_apply, dotProduct, Fin.sum_univ_two]
      rw [hinner, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have hdist_F : ∀ j : Fin n,
        prob.pointShapeDist (p j) F = min (((2 : ℝ)⁻¹) ^ j.val) (((2 : ℝ)⁻¹) ^ (i.val + 1)) := by
      intro j
      rw [pointShapeDist_projectiveClustering_eq hk1 zero_lt_one (p j) hF_proj, Real.rpow_one,
        hF_eq, ← hdist_V j, ← hdist_H j]
      apply le_antisymm
      · exact le_min
          (Metric.infDist_le_infDist_of_subset Set.subset_union_left hV_flat.nonempty)
          (Metric.infDist_le_infDist_of_subset Set.subset_union_right hH_flat.nonempty)
      · let U : Set (EuclideanSpace ℝ (Fin 2)) :=
          (hV : Set (EuclideanSpace ℝ (Fin 2))) ∪ (hH : Set (EuclideanSpace ℝ (Fin 2)))
        have hUne : U.Nonempty := hV_flat.nonempty.mono Set.subset_union_left
        have : Nonempty U := ⟨⟨hUne.some, hUne.some_mem⟩⟩
        change min (Metric.infDist (p j) (hV : Set (EuclideanSpace ℝ (Fin 2))))
            (Metric.infDist (p j) (hH : Set (EuclideanSpace ℝ (Fin 2)))) ≤ Metric.infDist (p j) U
        rw [Metric.infDist_eq_iInf (s := U)]
        refine le_ciInf fun y ↦ ?_
        rcases y.2 with hyV | hyH
        · exact (min_le_left _ _).trans (Metric.infDist_le_dist_of_mem hyV)
        · exact (min_le_right _ _).trans (Metric.infDist_le_dist_of_mem hyH)
    have hdist_pi : prob.pointShapeDist (p i) F = ((2 : ℝ)⁻¹) ^ (i.val + 1) := by
      rw [hdist_F i]
      exact min_eq_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ i.val))
    -- Compute `setCost P F < (i.val + 3) * (1 / 2)^(i.val + 1)`.
    have hcost_lt : prob.setCost P F < ((i.val + 3 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (i.val + 1) := by
      rw [prob.setCost_eq_sum, Finset.sum_image (fun a _ b _ h ↦ hp_inj h)]
      simp_rw [hdist_F]
      let S₁ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val ≤ i.val
      let S₂ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ i.val < j.val
      have hpart : ∑ j : Fin n, min (((2 : ℝ)⁻¹) ^ j.val) (((2 : ℝ)⁻¹) ^ (i.val + 1)) =
          (∑ j ∈ S₁, min (((2 : ℝ)⁻¹) ^ j.val) (((2 : ℝ)⁻¹) ^ (i.val + 1))) +
          (∑ j ∈ S₂, min (((2 : ℝ)⁻¹) ^ j.val) (((2 : ℝ)⁻¹) ^ (i.val + 1))) := by
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j h1 h2 ↦
          not_lt.mpr (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hunion : S₁ ∪ S₂ = Finset.univ := by
          ext j
          simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact le_or_gt j.val i.val
        rw [← Finset.sum_union hdisj, hunion]
      rw [hpart]
      have hsum1 : ∑ j ∈ S₁, min (((2 : ℝ)⁻¹) ^ j.val) (((2 : ℝ)⁻¹) ^ (i.val + 1)) =
          ((i.val + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (i.val + 1) := by
        have hcongr : ∑ j ∈ S₁, min (((2 : ℝ)⁻¹) ^ j.val) (((2 : ℝ)⁻¹) ^ (i.val + 1)) =
            ∑ _j ∈ S₁, ((2 : ℝ)⁻¹) ^ (i.val + 1) :=
          Finset.sum_congr rfl fun j hj ↦ min_eq_right
            (pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (Nat.le_succ_of_le (Finset.mem_filter.mp hj).2))
        have hcard1 : S₁.card = i.val + 1 := by
          have hi_lt : i.val < n := i.isLt
          have himg : S₁.image Fin.val = Finset.range (i.val + 1) := by
            ext k
            simp only [S₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨j, hj, rfl⟩; omega
            · intro hk'; exact ⟨⟨k, by omega⟩, by dsimp only; omega, rfl⟩
          rw [← Finset.card_image_of_injective S₁ Fin.val_injective, himg, Finset.card_range]
        rw [hcongr, Finset.sum_const, hcard1, nsmul_eq_mul]
      have hsum2 : ∑ j ∈ S₂, min (((2 : ℝ)⁻¹) ^ j.val) (((2 : ℝ)⁻¹) ^ (i.val + 1)) <
          2 * ((2 : ℝ)⁻¹) ^ (i.val + 1) := by
        have hcongr : ∑ j ∈ S₂, min (((2 : ℝ)⁻¹) ^ j.val) (((2 : ℝ)⁻¹) ^ (i.val + 1)) =
            ∑ j ∈ S₂, ((2 : ℝ)⁻¹) ^ j.val :=
          Finset.sum_congr rfl fun j hj ↦ min_eq_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_filter.mp hj).2)
        rw [hcongr]
        have hgeom : ∑ j ∈ S₂, ((2 : ℝ)⁻¹) ^ j.val =
            ((2 : ℝ)⁻¹) ^ (i.val + 1) * ∑ m ∈ Finset.range (n - (i.val + 1)), ((2 : ℝ)⁻¹) ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun j _ ↦ j.val - (i.val + 1)) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hj).2; omega
          · intro a ha b hb hab
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega)
          · intro m hm
            rw [Finset.mem_range] at hm
            refine ⟨⟨m + (i.val + 1), by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              by dsimp only; omega⟩
          · intro j hj
            have hj' := (Finset.mem_filter.mp hj).2
            rw [← pow_add, show i.val + 1 + (j.val - (i.val + 1)) = j.val by omega]
        rw [hgeom]
        have hsum_lt2 : ∑ m ∈ Finset.range (n - (i.val + 1)), ((2 : ℝ)⁻¹) ^ m < 2 := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
          have hpow_pos : 0 < ((2 : ℝ)⁻¹) ^ (n - (i.val + 1)) := by positivity
          have heq_geom : (((2 : ℝ)⁻¹) ^ (n - (i.val + 1)) - 1) / ((2 : ℝ)⁻¹ - 1) =
              2 * (1 - ((2 : ℝ)⁻¹) ^ (n - (i.val + 1))) := by ring
          linarith
        have hfac_pos : 0 < ((2 : ℝ)⁻¹) ^ (i.val + 1) := by positivity
        nlinarith
      rw [hsum1]
      have hcast : ((i.val + 3 : ℕ) : ℝ) = ((i.val + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      linarith
    have hcost_pos : 0 < prob.setCost P F := by
      have h1 : prob.pointShapeDist (p i) F ≤ prob.setCost P F := by
        rw [prob.setCost_eq_sum]
        exact Finset.single_le_sum (f := fun q ↦ prob.pointShapeDist q F)
          (fun q _ ↦ prob.pointShapeDist_nonneg q F) (Finset.mem_image_of_mem p (Finset.mem_univ i))
      rw [hdist_pi] at h1
      exact lt_of_lt_of_le (by positivity) h1
    have hsens_ge : prob.pointShapeDist (p i) F / prob.setCost P F ≤ prob.sensitivity P (p i) := by
      rw [div_le_iff₀ hcost_pos, prob.sensitivity_eq_multisetSensitivity,
        prob.setCost_eq_multisetCost]
      exact prob.pointShapeDist_le_multisetSensitivity_mul
        (Finset.mem_val.mpr (Finset.mem_image_of_mem p (Finset.mem_univ i))) hF_mem
    have hfrac_gt : (1 : ℝ) / ((i.val + 3 : ℕ) : ℝ) <
        prob.pointShapeDist (p i) F / prob.setCost P F := by
      rw [hdist_pi, div_lt_div_iff₀ (by positivity) hcost_pos]
      linarith
    exact hfrac_gt.trans_le hsens_ge
  refine ⟨P, hPcard, ?_, ?_⟩
  · rw [prob.totalSensitivity_eq_sum, Finset.sum_image (fun a _ b _ h ↦ hp_inj h)]
    exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ ↦ hsens_gt i
  · -- Show `(1 / 3) * log n < ∑ i : Fin n, 1 / (i + 3) < totalSensitivity P`.
    have hsum_ge_log : Real.log (((n + 3 : ℕ) : ℝ) / 3) ≤
        ∑ i : Fin n, (1 : ℝ) / ((i.val + 3 : ℕ) : ℝ) := by
      have hstep : ∀ i : Fin n,
          Real.log ((i.val + 4 : ℕ) : ℝ) - Real.log ((i.val + 3 : ℕ) : ℝ) ≤
            (1 : ℝ) / ((i.val + 3 : ℕ) : ℝ) := fun i ↦ by
        have ha : (0 : ℝ) < ((i.val + 4 : ℕ) : ℝ) := by positivity
        have hb : (0 : ℝ) < ((i.val + 3 : ℕ) : ℝ) := by positivity
        have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
        rw [Real.log_div ha.ne' hb.ne'] at h1
        have hdiff : ((i.val + 4 : ℕ) : ℝ) / ((i.val + 3 : ℕ) : ℝ) - 1 =
            (1 : ℝ) / ((i.val + 3 : ℕ) : ℝ) := by
          push_cast; field_simp [hb.ne']; ring
        linarith
      have htel : ∑ i : Fin n,
          (Real.log ((i.val + 4 : ℕ) : ℝ) - Real.log ((i.val + 3 : ℕ) : ℝ)) =
          Real.log (((n + 3 : ℕ) : ℝ) / 3) := by
        rw [Real.log_div (by positivity) (by norm_num)]
        have hrange : ∀ m : ℕ, ∑ t ∈ Finset.range m,
            (Real.log ((t + 4 : ℕ) : ℝ) - Real.log ((t + 3 : ℕ) : ℝ)) =
            Real.log ((m + 3 : ℕ) : ℝ) - Real.log (3 : ℝ) := by
          intro m
          induction m with
          | zero => simp
          | succ r ihr =>
            rw [Finset.sum_range_succ, ihr]
            have h4 : r + 4 = r + 1 + 3 := by omega
            rw [h4]; ring
        have hsr := Finset.sum_range (n := n)
          (fun t ↦ Real.log ((t + 4 : ℕ) : ℝ) - Real.log ((t + 3 : ℕ) : ℝ))
        rw [← hsr, hrange n]
      rw [← htel]
      exact Finset.sum_le_sum fun i _ ↦ hstep i
    have hlog_lt : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (((n + 3 : ℕ) : ℝ) / 3) := by
      have hcube : (n : ℝ) ≤ (((n + 3 : ℕ) : ℝ) / 3) ^ 3 := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast
        nlinarith [sq_nonneg (n : ℝ)]
      have h1 := Real.log_le_log (by positivity) hcube
      rw [Real.log_pow] at h1
      have hcast : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [hcast] at h1
      linarith
    have hgt : ∑ i : Fin n, (1 : ℝ) / ((i.val + 3 : ℕ) : ℝ) < prob.totalSensitivity P := by
      rw [prob.totalSensitivity_eq_sum, Finset.sum_image (fun a _ b _ h ↦ hp_inj h)]
      exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ ↦ hsens_gt i
    exact (hlog_lt.trans hsum_ge_log).trans_lt hgt

end Theorem8

/-! ### Theorem 9: $\epsilon$-Coreset for $k$-Line Clustering -/

section Theorem9

/-- **Theorem 9** (`main.tex:451-453`, $\epsilon$-coreset for $k$-line clustering):
for every $z > 0$, there exists a function $f : \mathbb{N} \to \mathbb{N}$ depending only on $k$
and a constant $C(z) > 0$ such that for all $d \ge 1, k \ge 1$, every finite instance
$P \subset \mathbb{R}^d$ with $|P| \ge 2$, and every $\epsilon > 0$, there exists a
positively-weighted $\epsilon$-coreset $(S, w)$ of $P$ of size at most
$C(z) \cdot k^{f(k)} d (\ln |P|)^2 \epsilon^{-2}$. -/
theorem exists_epsCoreset_kLine {z : ℝ} (hz : 0 < z) :
    ∃ (f : ℕ → ℕ) (C : ℝ), 0 < C ∧ ∀ {d k : ℕ}, 1 ≤ d → ∀ (hk : 1 ≤ k)
      (P : Finset (EuclideanSpace ℝ (Fin d))), 2 ≤ P.card → ∀ {ε : ℝ}, 0 < ε →
      ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ),
        (projectiveClusteringProblem d 1 k hk z hz).IsEpsCoreset P ε S w ∧
          (S.card : ℝ) ≤ C * (k : ℝ) ^ (f k) * (d : ℝ) * (Real.log (P.card : ℝ)) ^ 2 / ε ^ 2 := by
  obtain ⟨f_ts, C_ts, hCts_pos, hts_bound⟩ := totalSensitivity_kLine_le hz
  let C : ℝ := 55000000 * C_ts ^ 2 + 4
  refine ⟨fun k ↦ 2 * f_ts k + 2, C, by positivity, fun {d k} hd hk P hP {ε} hε ↦ ?_⟩
  set prob := projectiveClusteringProblem d 1 k hk z hz
  -- Handle `1 ≤ ε` via empty coreset of size `0`.
  by_cases hε1 : 1 ≤ ε
  · refine ⟨∅, fun _ ↦ 0, (prob.isEpsCoreset_iff).mpr
      ⟨Finset.empty_subset P, fun _ h ↦ absurd h (Finset.notMem_empty _), fun F _ ↦ ?_⟩,
      by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity⟩
    rw [prob.weightedCost_eq_sum, Finset.sum_empty, sub_zero,
      abs_of_nonneg (prob.setCost_nonneg P F)]
    nlinarith [prob.setCost_nonneg P F]
  have hεlt1 : ε < 1 := not_le.mp hε1
  obtain ⟨S, w, hcore, hScard⟩ := exists_epsCoreset_of_vcDim prob P hε
  refine ⟨S, w, hcore, ?_⟩
  have hts := hts_bound hk P hP
  have hvc := rangeVCDim_projectiveClustering_le (j := 1) hk hz P
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (P.card : ℝ) := by
    have h2n : (2 : ℝ) ≤ (P.card : ℝ) := Nat.ofNat_le_cast.mpr hP
    have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log (P.card : ℝ) := Real.log_le_log (Real.exp_pos _) (hehalf.trans h2n)
  have hlog4k : Real.log (4 * (k : ℝ)) ≤ 4 * (k : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 4 * (k : ℝ))]
  -- Bound `16384 * rangeVCDim P + 96 ≤ 55000000 * k^2 * d`.
  have hvc_num : ((20 * ((1 + 1) * d + 1 + 1) + 1 : ℕ) : ℝ) ≤ 81 * (d : ℝ) := by
    push_cast; linarith
  have hvc_le : (prob.rangeVCDim P : ℝ) ≤ 1296 * (k : ℝ) ^ 2 * (d : ℝ) := by
    calc (prob.rangeVCDim P : ℝ)
        ≤ 4 * (k : ℝ) * ((20 * ((1 + 1) * d + 1 + 1) + 1 : ℕ) : ℝ) *
            Real.log (4 * (k : ℝ)) := hvc
      _ ≤ 4 * (k : ℝ) * (81 * (d : ℝ)) * (4 * (k : ℝ)) := by
          have h1 : 4 * (k : ℝ) * ((20 * ((1 + 1) * d + 1 + 1) + 1 : ℕ) : ℝ) ≤
              4 * (k : ℝ) * (81 * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hvc_num (by positivity)
          have hlog_nn : 0 ≤ Real.log (4 * (k : ℝ)) :=
            Real.log_nonneg (by linarith)
          exact mul_le_mul h1 hlog4k hlog_nn (by positivity)
      _ = 1296 * (k : ℝ) ^ 2 * (d : ℝ) := by ring
  have hk2d : 1 ≤ (k : ℝ) ^ 2 * (d : ℝ) := by
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
    nlinarith
  have hvc_big : 16384 * (prob.rangeVCDim P : ℝ) + 96 ≤ 55000000 * (k : ℝ) ^ 2 * (d : ℝ) := by
    linarith
  have hts_sq : (prob.totalSensitivity P / ε) ^ 2 ≤
      C_ts ^ 2 * ((k : ℝ) ^ (f_ts k)) ^ 2 * (Real.log (P.card : ℝ)) ^ 2 / ε ^ 2 := by
    have h1 : prob.totalSensitivity P / ε ≤
        C_ts * (k : ℝ) ^ (f_ts k) * Real.log (P.card : ℝ) / ε :=
      div_le_div_of_nonneg_right hts hε.le
    have hts_nn : 0 ≤ prob.totalSensitivity P := by
      rw [prob.totalSensitivity_eq_multisetTotalSensitivity]
      exact prob.multisetTotalSensitivity_nonneg P.val
    have h2 := pow_le_pow_left₀ (div_nonneg hts_nn hε.le) h1 2
    calc (prob.totalSensitivity P / ε) ^ 2
        ≤ (C_ts * (k : ℝ) ^ (f_ts k) * Real.log (P.card : ℝ) / ε) ^ 2 := h2
      _ = C_ts ^ 2 * ((k : ℝ) ^ (f_ts k)) ^ 2 * (Real.log (P.card : ℝ)) ^ 2 / ε ^ 2 := by ring
  have hpow_comb : (k : ℝ) ^ 2 * ((k : ℝ) ^ (f_ts k)) ^ 2 = (k : ℝ) ^ (2 * f_ts k + 2) := by
    rw [← pow_mul, ← pow_add, show 2 + f_ts k * 2 = 2 * f_ts k + 2 by omega]
  have hmain : (16384 * (prob.rangeVCDim P : ℝ) + 96) * (prob.totalSensitivity P / ε) ^ 2 ≤
      55000000 * C_ts ^ 2 * (k : ℝ) ^ (2 * f_ts k + 2) * (d : ℝ) *
        (Real.log (P.card : ℝ)) ^ 2 / ε ^ 2 := by
    calc (16384 * (prob.rangeVCDim P : ℝ) + 96) * (prob.totalSensitivity P / ε) ^ 2
        ≤ (55000000 * (k : ℝ) ^ 2 * (d : ℝ)) *
            (C_ts ^ 2 * ((k : ℝ) ^ (f_ts k)) ^ 2 * (Real.log (P.card : ℝ)) ^ 2 / ε ^ 2) :=
          mul_le_mul hvc_big hts_sq (sq_nonneg _) (by positivity)
      _ = 55000000 * C_ts ^ 2 * ((k : ℝ) ^ 2 * ((k : ℝ) ^ (f_ts k)) ^ 2) * (d : ℝ) *
            (Real.log (P.card : ℝ)) ^ 2 / ε ^ 2 := by ring
      _ = 55000000 * C_ts ^ 2 * (k : ℝ) ^ (2 * f_ts k + 2) * (d : ℝ) *
            (Real.log (P.card : ℝ)) ^ 2 / ε ^ 2 := by rw [hpow_comb]
  have hone_le : (1 : ℝ) ≤
      4 * (k : ℝ) ^ (2 * f_ts k + 2) * (d : ℝ) * (Real.log (P.card : ℝ)) ^ 2 / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε)]
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hlog2_sq : (1 / 4 : ℝ) ≤ (Real.log (P.card : ℝ)) ^ 2 := by nlinarith
    have hkd : (1 : ℝ) ≤ (k : ℝ) ^ (2 * f_ts k + 2) * (d : ℝ) := by
      have hkpow : (1 : ℝ) ≤ (k : ℝ) ^ (2 * f_ts k + 2) := one_le_pow₀ hk1
      nlinarith
    nlinarith
  calc (S.card : ℝ)
      ≤ (16384 * (prob.rangeVCDim P : ℝ) + 96) * (prob.totalSensitivity P / ε) ^ 2 + 1 := hScard
    _ ≤ 55000000 * C_ts ^ 2 * (k : ℝ) ^ (2 * f_ts k + 2) * (d : ℝ) *
          (Real.log (P.card : ℝ)) ^ 2 / ε ^ 2 +
        4 * (k : ℝ) ^ (2 * f_ts k + 2) * (d : ℝ) * (Real.log (P.card : ℝ)) ^ 2 / ε ^ 2 :=
        add_le_add hmain hone_le
    _ = C * (k : ℝ) ^ (2 * f_ts k + 2) * (d : ℝ) * (Real.log (P.card : ℝ)) ^ 2 / ε ^ 2 := by
        dsimp only [C]; ring

end Theorem9

end

end Papers.arxiv_1209_4893
