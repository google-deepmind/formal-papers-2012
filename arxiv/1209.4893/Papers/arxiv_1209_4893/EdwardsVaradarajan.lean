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

public import Papers.arxiv_1209_4893.IntegerGeometry
public import Papers.arxiv_1209_4893.LInftyCoreset

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Edwards–Varadarajan $L_\infty$-Coresets and Fixed-Dimension Integer Sensitivity (Theorem 2(b))

This module formalizes the Edwards–Varadarajan $L_\infty$-coreset construction for
$(j, k)$-projective clustering on bounded-bit-length integer grids, together with its
sensitivity consequences for Varadarajan and Xiao, *On the Sensitivity of Shape Fitting Problems*
(`arXiv:1209.4893`):

1. **Barycentric interpolation lemma (`infDist_le_of_barycentric_seq`)**: if `v_0, …, v_t` is an
   affinely independent sequence in `ℝ^d` where each `v_i` (`i ≥ 1`) achieves at least half the
   maximum distance from `aff(v_0, …, v_{i-1})` among `{p, v_{i+1}, …, v_t}`, and `p ∈ aff(v)`,
   then `p`'s barycentric coordinates satisfy `∑ |λ_r| ≤ 2 * 3^t`, so for every nonempty affine
   subspace `H`, `dist(p, H) ≤ (2 * 3^t) * max_r dist(v_r, H)`.
2. **Edwards–Varadarajan $L_\infty$-coreset (`exists_lInftyCoreset_of_dyadicBound`)**: for any
   point set `Q` lying in an `m`-dimensional affine subspace whose positive affine-hull distances
   fall in at most `L` dyadic shells, there exists a subset `C ⊆ Q` of size at most
   `((k + 1) * (L + 1)^k)^(k * (m + 1))` that is a `(2 * 3^m)^z`-approximate $L_\infty$-coreset
   for all $(j, k)$-projective shapes.
3. **Unified integer-subspace sensitivity bound**
   (`multisetTotalSensitivity_projective_of_intSubspace`) and **Theorem 2, Part (b)**
   (`thm:tsklinecenterintegerjkprojectiveclustering`, `main.tex:268-269`,
   `totalSensitivity_integer_projective_fixedDim`): total sensitivity `O((log n)^{f(d, j, k)})` on
   `[-n^c, n^c]^d ∩ ℤ^d` in fixed dimension `d`, plus a dimension-free version when `P` lies inside
   an `m`-dimensional subspace `W ⊆ ℝ^d`.
-/

open scoped InnerProductSpace

namespace Papers.arxiv_1209_4893

public section

/-! ### Barycentric Interpolation Lemma -/

section BarycentricInterpolation

/-- **Barycentric interpolation lemma**: if `v : Fin (t + 1) → ℝ^d` is affinely independent,
`p ∈ affineSpan ℝ (Set.range v)`, and for each `i : Fin t`, the distance from `p` and from every
later vertex `v l` (`i.succ < l`) to `aff(v_0, …, v_i)` is at most twice the distance from
`v i.succ` to `aff(v_0, …, v_i)`, then for every nonempty affine subspace `H`, there exists
`r : Fin (t + 1)` with `Metric.infDist p H ≤ (2 * 3 ^ t) * Metric.infDist (v r) H`. -/
theorem infDist_le_of_barycentric_seq {d t : ℕ}
    (v : Fin (t + 1) → EuclideanSpace ℝ (Fin d))
    (haff : AffineIndependent ℝ v)
    (p : EuclideanSpace ℝ (Fin d))
    (hp_span : p ∈ (affineSpan ℝ (Set.range v) : Set (EuclideanSpace ℝ (Fin d))))
    (hp_max : ∀ i : Fin t,
      let pref : Fin (i.val + 1) → EuclideanSpace ℝ (Fin d) :=
        fun a ↦ v ⟨a.val, by omega⟩
      Metric.infDist p (affineSpan ℝ (Set.range pref) : Set (EuclideanSpace ℝ (Fin d))) ≤
        2 * Metric.infDist (v i.succ)
          (affineSpan ℝ (Set.range pref) : Set (EuclideanSpace ℝ (Fin d))))
    (hv_max : ∀ (i : Fin t) (l : Fin (t + 1)), i.succ.val < l.val →
      let pref : Fin (i.val + 1) → EuclideanSpace ℝ (Fin d) :=
        fun a ↦ v ⟨a.val, by omega⟩
      Metric.infDist (v l) (affineSpan ℝ (Set.range pref) : Set (EuclideanSpace ℝ (Fin d))) ≤
        2 * Metric.infDist (v i.succ)
          (affineSpan ℝ (Set.range pref) : Set (EuclideanSpace ℝ (Fin d))))
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hH : (H : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ r : Fin (t + 1),
      Metric.infDist p (H : Set (EuclideanSpace ℝ (Fin d))) ≤
        ((2 * 3 ^ t : ℕ) : ℝ) * Metric.infDist (v r) (H : Set (EuclideanSpace ℝ (Fin d))) := by
  -- Express `p - v 0` as a linear combination of `v i.succ - v 0`.
  have hp_dir : p - v 0 ∈ Submodule.span ℝ (Set.range fun i : Fin t ↦ v i.succ - v 0) := by
    have hmem : p -ᵥ v 0 ∈ (affineSpan ℝ (Set.range v)).direction :=
      AffineSubspace.vsub_mem_direction hp_span (subset_affineSpan ℝ _ ⟨0, rfl⟩)
    rw [direction_affineSpan] at hmem
    have hle : vectorSpan ℝ (Set.range v) ≤
        Submodule.span ℝ (Set.range fun i : Fin t ↦ v i.succ - v 0) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      have hv_mem : ∀ idx : Fin (t + 1),
          v idx - v 0 ∈ Submodule.span ℝ (Set.range fun i : Fin t ↦ v i.succ - v 0) := fun idx ↦ by
        cases idx using Fin.cases with
        | zero => simp
        | succ i => exact Submodule.subset_span ⟨i, rfl⟩
      have hsub : v a -ᵥ v b = (v a - v 0) - (v b - v 0) := by simp [vsub_eq_sub]
      dsimp only
      rw [hsub]
      exact Submodule.sub_mem _ (hv_mem a) (hv_mem b)
    exact hle (by simpa only [vsub_eq_sub] using hmem)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp_dir
  let lam : Fin (t + 1) → ℝ := Fin.cons (1 - ∑ i : Fin t, μ i) μ
  have hlam_sum : ∑ r : Fin (t + 1), lam r = 1 := by
    rw [Fin.sum_univ_succ]
    simp [lam]
  have hlam_vec : ∑ r : Fin (t + 1), lam r • (v r - v 0) = p - v 0 := by
    rw [Fin.sum_univ_succ]
    simpa [lam] using hμ
  have hlam_p : ∑ r : Fin (t + 1), lam r • v r = p := by
    have h1 : ∑ r : Fin (t + 1), lam r • (v r - v 0) =
        (∑ r : Fin (t + 1), lam r • v r) - (∑ r : Fin (t + 1), lam r) • v 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [h1, hlam_sum, one_smul] at hlam_vec
    exact sub_left_injective hlam_vec
  -- Step 1: for each `i : Fin t`, `|lam i.succ| ≤ 2 * (1 + ∑_{l > i.succ} |lam l|)`.
  have hstep : ∀ i : Fin t,
      |lam i.succ| ≤ 2 * (1 + ∑ l ∈ Finset.univ.filter (fun l : Fin (t + 1) ↦ i.succ.val < l.val),
        |lam l|) := by
    intro i
    let pref : Fin (i.val + 1) → EuclideanSpace ℝ (Fin d) := fun a ↦ v ⟨a.val, by omega⟩
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ (Set.range fun s : Fin i.val ↦ pref s.succ - pref 0)
    let proj : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      Wᗮ.subtype.comp Wᗮ.orthogonalProjectionOnto.toLinearMap
    have hproj_norm : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖proj (x - v 0)‖ =
          Metric.infDist x (affineSpan ℝ (Set.range pref) : Set (EuclideanSpace ℝ (Fin d))) := by
      intro x
      exact (infDist_affineSpan_eq_norm_orthogonalProjection x pref).symm
    have hproj_zero : ∀ r : Fin (t + 1), r.val ≤ i.val → proj (v r - v 0) = 0 := by
      intro r hr
      have hmemW : v r - v 0 ∈ W := by
        cases hrv : r.val with
        | zero =>
          have hr0 : r = 0 := Fin.ext hrv
          rw [hr0, sub_self]; exact W.zero_mem
        | succ m =>
          have hm : m < i.val := by omega
          have heq : v r - v 0 = pref (⟨m, hm⟩ : Fin i.val).succ - pref 0 := by
            simp only [pref, Fin.val_succ]
            congr 1
            exact congrArg v (Fin.ext hrv)
          rw [heq]
          exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
      have h0 : Wᗮ.orthogonalProjectionOnto (v r - v 0) = 0 :=
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
          (by rw [Submodule.orthogonal_orthogonal]; exact hmemW)
      simp [proj, h0]
    -- `‖proj (v i.succ - v 0)‖ > 0` by affine independence of `v`.
    have hvi_pos : 0 < ‖proj (v i.succ - v 0)‖ := by
      rw [norm_pos_iff]
      intro h0
      have horth0 : Wᗮ.orthogonalProjectionOnto (v i.succ - v 0) = 0 :=
        Subtype.ext h0
      have hmemW : v i.succ - v 0 ∈ W := by
        have := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp horth0
        rwa [Submodule.orthogonal_orthogonal] at this
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmemW
      have hli := (affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp haff
      let g : {x : Fin (t + 1) // x ≠ 0} → ℝ := fun x ↦
        if hx : x.1 = i.succ then -1
        else if hlt : x.1.val ≤ i.val then
          c ⟨x.1.val - 1, by
            have hne0 : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
            omega⟩
        else 0
      have hg_sum : ∑ x : {x : Fin (t + 1) // x ≠ 0}, g x • (v x.1 -ᵥ v 0) = 0 := by
        let gFull : Fin (t + 1) → ℝ := fun x ↦
          if hx : x = 0 then 0 else g ⟨x, hx⟩
        have hsub : ∑ x : {x : Fin (t + 1) // x ≠ 0}, g x • (v x.1 -ᵥ v 0) =
            ∑ x : Fin (t + 1), gFull x • (v x - v 0) := by
          have hgx : ∀ x : {x : Fin (t + 1) // x ≠ 0}, g x = gFull x.1 := fun x ↦ by
            simp [gFull, x.2]
          simp only [vsub_eq_sub, hgx]
          rw [← Finset.sum_subtype (Finset.univ.erase (0 : Fin (t + 1)))
            (fun x ↦ by simp [Finset.mem_erase]) (fun x ↦ gFull x • (v x - v 0))]
          conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (t + 1)))]
          simp [gFull]
        rw [hsub]
        have hsplit : ∑ x : Fin (t + 1), gFull x • (v x - v 0) =
            -(v i.succ - v 0) + ∑ s : Fin i.val, c s • (pref s.succ - pref 0) := by
          have h1 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin (t + 1))))
            (f := fun x ↦ gFull x • (v x - v 0)) (a := i.succ) (Finset.mem_univ _)
          rw [← h1]
          have hgi : gFull i.succ = -1 := by simp [gFull, g, Fin.succ_ne_zero]
          rw [hgi, neg_one_smul]
          congr 1
          have hfilter : ∑ x ∈ Finset.univ.erase i.succ, gFull x • (v x - v 0) =
              ∑ x ∈ (Finset.univ.erase i.succ).filter (fun x : Fin (t + 1) ↦ x ≠ 0 ∧ x.val ≤ i.val),
                gFull x • (v x - v 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hne : x ≠ i.succ := (Finset.mem_erase.mp hx).1
            by_cases h0x : x = 0
            · simp [h0x, gFull]
            · by_cases hle : x.val ≤ i.val
              · simp [h0x, hle]
              · simp [h0x, hle, gFull, g, hne]
          rw [hfilter]
          refine Finset.sum_bij
            (fun x hx ↦ ⟨x.val - 1, by
              have hle := (Finset.mem_filter.mp hx).2.2
              have h0x : x.val ≠ 0 := fun h ↦ (Finset.mem_filter.mp hx).2.1 (Fin.ext h)
              omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun x₁ hx₁ x₂ hx₂ h ↦ by
              have h1v := congrArg Fin.val h
              dsimp only at h1v
              have h01 : x₁.val ≠ 0 := fun h0 ↦ (Finset.mem_filter.mp hx₁).2.1 (Fin.ext h0)
              have h02 : x₂.val ≠ 0 := fun h0 ↦ (Finset.mem_filter.mp hx₂).2.1 (Fin.ext h0)
              exact Fin.ext (by omega))
            (fun s _ ↦ ⟨⟨s.val + 1, by omega⟩, by
              refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_, ?_⟩
              · intro heq
                have := congrArg Fin.val heq
                simp at this; omega
              · intro heq
                have := congrArg Fin.val heq
                simp at this
              · exact Nat.succ_le_of_lt s.isLt, Fin.ext (by simp)⟩)
            (fun x hx ↦ by
              have hne : x ≠ i.succ := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
              have h0x : x ≠ 0 := (Finset.mem_filter.mp hx).2.1
              have hle : x.val ≤ i.val := (Finset.mem_filter.mp hx).2.2
              have h0xv : x.val ≠ 0 := fun h0 ↦ h0x (Fin.ext h0)
              have hgx : gFull x = c ⟨x.val - 1, by omega⟩ := by
                simp [gFull, g, h0x, hne, hle]
              rw [hgx]
              congr 1
              simp only [pref, Fin.val_succ]
              have hvx : (⟨x.val - 1 + 1, by omega⟩ : Fin (t + 1)) = x := by
                apply Fin.ext; dsimp only; omega
              rw [hvx]
              congr 2)
        rw [hsplit, hc, neg_add_cancel]
      have hcoeff0 := Fintype.linearIndependent_iff.mp hli g hg_sum ⟨i.succ, Fin.succ_ne_zero i⟩
      have : g ⟨i.succ, Fin.succ_ne_zero i⟩ = -1 := by simp [g]
      linarith
    -- Project `hlam_vec` onto `Wᗮ`.
    have hproj_eq : proj (p - v 0) =
        lam i.succ • proj (v i.succ - v 0) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin (t + 1) ↦ i.succ.val < l.val),
            lam l • proj (v l - v 0) := by
      rw [← hlam_vec, map_sum]
      simp_rw [map_smul]
      have hsplit1 : ∑ r : Fin (t + 1), lam r • proj (v r - v 0) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (t + 1) ↦ i.val < r.val),
            lam r • proj (v r - v 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : i.val < r.val
        · simp [hr]
        · rw [ite_eq_right (fun h ↦ absurd h hr), hproj_zero r (by omega), smul_zero]
      rw [hsplit1]
      have hmem_i : i.succ ∈ Finset.univ.filter (fun r : Fin (t + 1) ↦ i.val < r.val) := by
        simp
      rw [← Finset.add_sum_erase _ _ hmem_i]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext l
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
      constructor
      · rintro ⟨hne, hgt⟩
        have : l.val ≠ i.val + 1 := fun hv ↦ hne (Fin.ext hv)
        omega
      · intro hgt
        exact ⟨fun heq ↦ by have := congrArg Fin.val heq; simp at this; omega, by omega⟩
    have hlead : lam i.succ • proj (v i.succ - v 0) =
        proj (p - v 0) -
          ∑ l ∈ Finset.univ.filter (fun l : Fin (t + 1) ↦ i.succ.val < l.val),
            lam l • proj (v l - v 0) := by
      rw [hproj_eq]; abel
    have hnorm_le : |lam i.succ| * ‖proj (v i.succ - v 0)‖ ≤
        2 * (1 + ∑ l ∈ Finset.univ.filter (fun l : Fin (t + 1) ↦ i.succ.val < l.val), |lam l|) *
          ‖proj (v i.succ - v 0)‖ := by
      calc |lam i.succ| * ‖proj (v i.succ - v 0)‖
          = ‖lam i.succ • proj (v i.succ - v 0)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖proj (p - v 0) -
              ∑ l ∈ Finset.univ.filter (fun l : Fin (t + 1) ↦ i.succ.val < l.val),
                lam l • proj (v l - v 0)‖ := by rw [hlead]
        _ ≤ ‖proj (p - v 0)‖ +
              ‖∑ l ∈ Finset.univ.filter (fun l : Fin (t + 1) ↦ i.succ.val < l.val),
                lam l • proj (v l - v 0)‖ := norm_sub_le _ _
        _ ≤ ‖proj (p - v 0)‖ +
              ∑ l ∈ Finset.univ.filter (fun l : Fin (t + 1) ↦ i.succ.val < l.val),
                |lam l| * ‖proj (v l - v 0)‖ := by
            refine add_le_add le_rfl ?_
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun l _ ↦ norm_smul _ _
        _ ≤ 2 * ‖proj (v i.succ - v 0)‖ +
              ∑ l ∈ Finset.univ.filter (fun l : Fin (t + 1) ↦ i.succ.val < l.val),
                |lam l| * (2 * ‖proj (v i.succ - v 0)‖) := by
            refine add_le_add ?_ (Finset.sum_le_sum fun l hl ↦ ?_)
            · rw [hproj_norm p, hproj_norm (v i.succ)]; exact hp_max i
            · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              rw [hproj_norm (v l), hproj_norm (v i.succ)]
              exact hv_max i l (Finset.mem_filter.mp hl).2
        _ = 2 * (1 + ∑ l ∈ Finset.univ.filter (fun l : Fin (t + 1) ↦ i.succ.val < l.val), |lam l|) *
              ‖proj (v i.succ - v 0)‖ := by
            rw [← Finset.sum_mul]; ring
    exact le_of_mul_le_mul_right hnorm_le hvi_pos
  -- Step 2: backward induction `1 + ∑_{l > t - a} |lam l| ≤ 3 ^ a` for `a ≤ t`.
  have htail_bd : ∀ a : ℕ, a ≤ t →
      1 + ∑ l ∈ Finset.univ.filter (fun l : Fin (t + 1) ↦ t - a < l.val), |lam l| ≤
        (3 : ℝ) ^ a := by
    intro a
    induction a with
    | zero =>
      intro _
      have hempty : Finset.univ.filter (fun l : Fin (t + 1) ↦ t - 0 < l.val) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro l _; omega
      rw [hempty]; simp
    | succ a ih =>
      intro hat
      have hiha := ih (by omega)
      let i : Fin t := ⟨t - (a + 1), by omega⟩
      have hisucc : i.succ.val = t - a := by simp [i]; omega
      have hfilt_eq : Finset.univ.filter (fun l : Fin (t + 1) ↦ t - (a + 1) < l.val) =
          insert i.succ (Finset.univ.filter (fun l : Fin (t + 1) ↦ t - a < l.val)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hgt
          by_cases heq : l.val = t - a
          · exact Or.inl (Fin.ext (by omega))
          · exact Or.inr (by omega)
        · rintro (rfl | hgt) <;> omega
      have hnotmem : i.succ ∉ Finset.univ.filter (fun l : Fin (t + 1) ↦ t - a < l.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hisucc]
        omega
      rw [hfilt_eq, Finset.sum_insert hnotmem]
      have hsi := hstep i
      have hset_eq : Finset.univ.filter (fun l : Fin (t + 1) ↦ i.succ.val < l.val) =
          Finset.univ.filter (fun l : Fin (t + 1) ↦ t - a < l.val) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hisucc]
      rw [hset_eq] at hsi
      rw [pow_succ']
      linarith
  have ht_tail := htail_bd t le_rfl
  have hnonzero_sum : 1 + ∑ i : Fin t, |lam i.succ| ≤ (3 : ℝ) ^ t := by
    have hsum_eq : ∑ l ∈ Finset.univ.filter (fun l : Fin (t + 1) ↦ t - t < l.val), |lam l| =
        ∑ i : Fin t, |lam i.succ| := by
      have hsub : t - t = 0 := Nat.sub_self t
      rw [hsub]
      refine Finset.sum_bij
        (fun l hl ↦ ⟨l.val - 1, by
          have hgt := (Finset.mem_filter.mp hl).2
          omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          have h1 := congrArg Fin.val h
          dsimp only at h1
          have hg1 := (Finset.mem_filter.mp hl₁).2
          have hg2 := (Finset.mem_filter.mp hl₂).2
          exact Fin.ext (by omega))
        (fun i _ ↦ ⟨i.succ, by simp, Fin.ext (by simp)⟩)
        (fun l hl ↦ by
          have hgt := (Finset.mem_filter.mp hl).2
          congr 1; exact congrArg lam (Fin.ext (by simp; omega)))
    rwa [hsum_eq] at ht_tail
  have hlam0_le : |lam 0| ≤ (3 : ℝ) ^ t := by
    have h0eq : lam 0 = 1 - ∑ i : Fin t, lam i.succ := by
      rw [Fin.sum_univ_succ] at hlam_sum; linarith
    calc |lam 0|
        = |1 - ∑ i : Fin t, lam i.succ| := by rw [h0eq]
      _ ≤ |1| + |∑ i : Fin t, lam i.succ| := abs_sub _ _
      _ ≤ 1 + ∑ i : Fin t, |lam i.succ| := by
          rw [abs_one]; exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (3 : ℝ) ^ t := hnonzero_sum
  have hsum_abs_le : ∑ r : Fin (t + 1), |lam r| ≤ ((2 * 3 ^ t : ℕ) : ℝ) := by
    rw [Fin.sum_univ_succ]
    push_cast
    linarith
  -- Step 3: nearest points `y r ∈ H` to `v r`; affine combination `∑ lam r • y r ∈ H`.
  have hy_ex : ∀ r : Fin (t + 1), ∃ y ∈ (H : Set (EuclideanSpace ℝ (Fin d))),
      dist (v r) y = Metric.infDist (v r) (H : Set (EuclideanSpace ℝ (Fin d))) := fun r ↦ by
    obtain ⟨y, hyH, _, hyd⟩ := exists_nearest_powEuclideanDist zero_lt_one (v r) hH
      (AffineSubspace.isClosed_of_finiteDimensional H)
    exact ⟨y, hyH, hyd⟩
  choose y hyH hydist using hy_ex
  let yComb : EuclideanSpace ℝ (Fin d) := ∑ r : Fin (t + 1), lam r • y r
  have hyComb_mem : yComb ∈ (H : Set (EuclideanSpace ℝ (Fin d))) := by
    have hdir : ∑ r : Fin (t + 1), lam r • (y r - y 0) ∈ H.direction :=
      Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
        (by simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hyH r) (hyH 0))
    have heq : yComb = (∑ r : Fin (t + 1), lam r • (y r - y 0)) +ᵥ y 0 := by
      simp only [vadd_eq_add, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hlam_sum,
        one_smul, yComb]
      abel
    rw [heq]
    exact AffineSubspace.vadd_mem_of_mem_direction hdir (hyH 0)
  obtain ⟨rStar, _, hrStar_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (t + 1)))
    (fun r ↦ Metric.infDist (v r) (H : Set (EuclideanSpace ℝ (Fin d)))) ⟨0, Finset.mem_univ 0⟩
  refine ⟨rStar, ?_⟩
  calc Metric.infDist p (H : Set (EuclideanSpace ℝ (Fin d)))
      ≤ dist p yComb := Metric.infDist_le_dist_of_mem hyComb_mem
    _ = ‖∑ r : Fin (t + 1), lam r • (v r - y r)‖ := by
        rw [dist_eq_norm, ← hlam_p]
        dsimp only [yComb]
        congr 1
        simp_rw [smul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ r : Fin (t + 1), ‖lam r • (v r - y r)‖ := norm_sum_le _ _
    _ = ∑ r : Fin (t + 1), |lam r| * Metric.infDist (v r) (H : Set _) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, hydist r]
    _ ≤ ∑ r : Fin (t + 1), |lam r| * Metric.infDist (v rStar) (H : Set _) :=
        Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (hrStar_max r (Finset.mem_univ r)) (abs_nonneg _)
    _ = (∑ r : Fin (t + 1), |lam r|) * Metric.infDist (v rStar) (H : Set _) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ ((2 * 3 ^ t : ℕ) : ℝ) * Metric.infDist (v rStar) (H : Set _) :=
        mul_le_mul_of_nonneg_right hsum_abs_le Metric.infDist_nonneg

end BarycentricInterpolation

/-! ### Edwards–Varadarajan $L_\infty$-Coreset Construction -/

section EdwardsVaradarajanCoreset

/-- Appending a point `q ∉ affineSpan ℝ (Set.range v)` to an affinely independent `r`-tuple
preserves affine independence. -/
private lemma affineIndependent_snoc {d r : ℕ}
    (v : Fin r → EuclideanSpace ℝ (Fin d)) (haff : AffineIndependent ℝ v)
    (q : EuclideanSpace ℝ (Fin d))
    (hq : q ∉ (affineSpan ℝ (Set.range v) : Set (EuclideanSpace ℝ (Fin d)))) :
    AffineIndependent ℝ (Fin.snoc v q) := by
  cases r with
  | zero =>
    let _ : Subsingleton (Fin (0 + 1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    exact affineIndependent_of_subsingleton ℝ _
  | succ m =>
    rw [affineIndependent_iff_of_fintype]
    intro w hw_sum hw_comb
    have hwlast : w (Fin.last (m + 1)) = 0 := by
      by_contra hne
      let μ : Fin (m + 1) → ℝ := fun i ↦ -(w i.castSucc / w (Fin.last (m + 1)))
      have hμ_sum : ∑ i : Fin (m + 1), μ i = 1 := by
        rw [Fin.sum_univ_castSucc] at hw_sum
        simp only [μ, Finset.sum_neg_distrib, ← Finset.sum_div]
        have h1 : ∑ i : Fin (m + 1), w i.castSucc = -w (Fin.last (m + 1)) := by linarith
        rw [h1, neg_div, neg_neg, div_self hne]
      have hq_eq : Finset.univ.affineCombination ℝ v μ = q := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ_sum]
        have hcomb0 : Finset.univ.weightedVSub (Fin.snoc v q) w = 0 := hw_comb
        rw [Finset.weightedVSub_eq_linear_combination (s := Finset.univ) hw_sum,
          Fin.sum_univ_castSucc] at hcomb0
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hcomb0
        have hscale : ∑ i : Fin (m + 1), μ i • v i =
            -(w (Fin.last (m + 1)))⁻¹ • (∑ i : Fin (m + 1), w i.castSucc • v i) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul]; congr 1; dsimp only [μ]; ring
        rw [hscale]
        have hsum_eq : ∑ i : Fin (m + 1), w i.castSucc • v i = -(w (Fin.last (m + 1)) • q) :=
          eq_neg_of_add_eq_zero_left hcomb0
        rw [hsum_eq, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
      exact hq (hq_eq ▸ affineCombination_mem_affineSpan hμ_sum v)
    have hinit_sum : ∑ i : Fin (m + 1), w i.castSucc = 0 := by
      rw [Fin.sum_univ_castSucc, hwlast, add_zero] at hw_sum; exact hw_sum
    have hinit_comb : Finset.univ.weightedVSub v (fun i ↦ w i.castSucc) = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination (s := Finset.univ) hinit_sum]
      rw [Finset.weightedVSub_eq_linear_combination (s := Finset.univ) hw_sum,
        Fin.sum_univ_castSucc, hwlast, zero_smul, add_zero] at hw_comb
      simpa only [Fin.snoc_castSucc] using hw_comb
    have hinit0 := (affineIndependent_iff_of_fintype ℝ v).mp haff (fun i ↦ w i.castSucc)
      hinit_sum hinit_comb
    intro i
    cases i using Fin.lastCases with
    | last => exact hwlast
    | cast j => exact hinit0 j

private lemma le_two_mul_of_floor_logb_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (heq : Int.floor (Real.logb 2 x) = Int.floor (Real.logb 2 y)) : x ≤ 2 * y := by
  have hx_lt : Real.logb 2 x < (Int.floor (Real.logb 2 x) : ℝ) + 1 := Int.lt_floor_add_one _
  have hy_ge : (Int.floor (Real.logb 2 y) : ℝ) ≤ Real.logb 2 y := Int.floor_le _
  have hlog : Real.logb 2 x ≤ Real.logb 2 y + 1 := by rw [heq] at hx_lt; linarith
  have hx_eq : (2 : ℝ) ^ Real.logb 2 x = x := Real.rpow_logb (by norm_num) (by norm_num) hx
  have hy_eq : (2 : ℝ) ^ Real.logb 2 y = y := Real.rpow_logb (by norm_num) (by norm_num) hy
  calc x = (2 : ℝ) ^ Real.logb 2 x := hx_eq.symm
    _ ≤ (2 : ℝ) ^ (Real.logb 2 y + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    _ = (2 : ℝ) ^ Real.logb 2 y * 2 := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
    _ = 2 * y := by rw [hy_eq, mul_comm]

/-- A finite tuple of points in `ℝ^d` used as an affine seed for one of the `k` flats in the
Edwards–Varadarajan recursion. -/
private abbrev AffSeed (d : ℕ) := (r : ℕ) × (Fin r → EuclideanSpace ℝ (Fin d))

private def ValidSeed {d : ℕ} (Q₀ : Finset (EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (u : AffSeed d) : Prop :=
  u.1 ≤ m + 1 ∧
  (∀ i : Fin u.1, u.2 i ∈ Q₀) ∧
  AffineIndependent ℝ u.2 ∧
  (∀ (i l : Fin u.1), 0 < i.val → i.val < l.val →
    let pref : Fin i.val → EuclideanSpace ℝ (Fin d) := fun a ↦ u.2 ⟨a.val, by omega⟩
    Metric.infDist (u.2 l) (affineSpan ℝ (Set.range pref) : Set (EuclideanSpace ℝ (Fin d))) ≤
      2 * Metric.infDist (u.2 i) (affineSpan ℝ (Set.range pref) : Set (EuclideanSpace ℝ (Fin d))))

private def SeedCompat {d : ℕ} (u : AffSeed d) (p : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin u.1, 0 < i.val →
    let pref : Fin i.val → EuclideanSpace ℝ (Fin d) := fun a ↦ u.2 ⟨a.val, by omega⟩
    Metric.infDist p (affineSpan ℝ (Set.range pref) : Set (EuclideanSpace ℝ (Fin d))) ≤
      2 * Metric.infDist (u.2 i) (affineSpan ℝ (Set.range pref) : Set (EuclideanSpace ℝ (Fin d)))

private noncomputable def seedSig {d : ℕ} (u : AffSeed d) (p : EuclideanSpace ℝ (Fin d)) :
    Option ℤ :=
  if u.1 = 0 then some 0
  else
    let dist := Metric.infDist p (affineSpan ℝ (Set.range u.2) : Set (EuclideanSpace ℝ (Fin d)))
    if dist = 0 then none
    else some (Int.floor (Real.logb 2 dist))

private noncomputable def seedUsed {d k : ℕ} (S : Fin k → AffSeed d) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.biUnion fun s : Fin k ↦ Finset.univ.image (S s).2

/-- Shared barycentric-interpolation step: for a nonempty valid seed `u` (`0 < u.1 ≤ m + 1`),
if `p` is compatible with `u` and `p ∈ aff(u)`, some vertex of `u` approximates `infDist p H` within
factor `2 * 3 ^ m`. -/
private lemma seed_barycentric_interp {d m : ℕ}
    {Q₀ : Finset (EuclideanSpace ℝ (Fin d))} {u : AffSeed d}
    (hvalid : ValidSeed Q₀ m u) (hlen_pos : 0 < u.1)
    {p : EuclideanSpace ℝ (Fin d)} (hcompat : SeedCompat u p)
    (hp_span : p ∈ (affineSpan ℝ (Set.range u.2) : Set (EuclideanSpace ℝ (Fin d))))
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hH : (H : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ i : Fin u.1,
      Metric.infDist p (H : Set (EuclideanSpace ℝ (Fin d))) ≤
        ((2 * 3 ^ m : ℕ) : ℝ) * Metric.infDist (u.2 i) (H : Set (EuclideanSpace ℝ (Fin d))) := by
  let t : ℕ := u.1 - 1
  have ht_eq : t + 1 = u.1 := Nat.sub_add_cancel hlen_pos
  have ht_le_m : t ≤ m := by have := hvalid.1; omega
  let v : Fin (t + 1) → EuclideanSpace ℝ (Fin d) := u.2 ∘ finCongr ht_eq
  have hv_aff : AffineIndependent ℝ v :=
    hvalid.2.2.1.comp_embedding (finCongr ht_eq).toEmbedding
  have hrange_eq : Set.range v = Set.range u.2 := by
    ext x; simp only [Set.mem_range, v, Function.comp_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨finCongr ht_eq a, ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨(finCongr ht_eq).symm a, by simpa using ha⟩⟩
  have hp_v : p ∈ (affineSpan ℝ (Set.range v) : Set (EuclideanSpace ℝ (Fin d))) := by
    rwa [hrange_eq]
  have hstep_p : ∀ i : Fin t,
      let pref : Fin (i.val + 1) → EuclideanSpace ℝ (Fin d) := fun a ↦ v ⟨a.val, by omega⟩
      Metric.infDist p (affineSpan ℝ (Set.range pref) : Set _) ≤
        2 * Metric.infDist (v i.succ) (affineSpan ℝ (Set.range pref) : Set _) := fun i ↦ by
    have hc := hcompat ⟨i.val + 1, by omega⟩ (by simp)
    have hidx : finCongr ht_eq i.succ = ⟨i.val + 1, by omega⟩ := Fin.ext rfl
    have hpref : (fun a : Fin (i.val + 1) ↦ v ⟨a.val, by omega⟩) =
        (fun a : Fin (i.val + 1) ↦ u.2 ⟨a.val, by omega⟩) := by funext a; rfl
    change Metric.infDist p
        (affineSpan ℝ (Set.range fun a : Fin (i.val + 1) ↦ v ⟨a.val, by omega⟩) : Set _) ≤
      2 * Metric.infDist (u.2 (finCongr ht_eq i.succ))
        (affineSpan ℝ (Set.range fun a : Fin (i.val + 1) ↦ v ⟨a.val, by omega⟩) : Set _)
    rw [hpref, hidx]
    exact hc
  have hstep_v : ∀ (i : Fin t) (l : Fin (t + 1)), i.succ.val < l.val →
      let pref : Fin (i.val + 1) → EuclideanSpace ℝ (Fin d) := fun a ↦ v ⟨a.val, by omega⟩
      Metric.infDist (v l) (affineSpan ℝ (Set.range pref) : Set _) ≤
        2 * Metric.infDist (v i.succ) (affineSpan ℝ (Set.range pref) : Set _) := fun i l hlt ↦ by
    have hc := hvalid.2.2.2 ⟨i.val + 1, by omega⟩ ⟨l.val, by omega⟩ (by simp) (by simpa using hlt)
    have hidx : finCongr ht_eq i.succ = ⟨i.val + 1, by omega⟩ := Fin.ext rfl
    have hlidx : finCongr ht_eq l = ⟨l.val, by omega⟩ := Fin.ext rfl
    have hpref : (fun a : Fin (i.val + 1) ↦ v ⟨a.val, by omega⟩) =
        (fun a : Fin (i.val + 1) ↦ u.2 ⟨a.val, by omega⟩) := by funext a; rfl
    change Metric.infDist (u.2 (finCongr ht_eq l))
        (affineSpan ℝ (Set.range fun a : Fin (i.val + 1) ↦ v ⟨a.val, by omega⟩) : Set _) ≤
      2 * Metric.infDist (u.2 (finCongr ht_eq i.succ))
        (affineSpan ℝ (Set.range fun a : Fin (i.val + 1) ↦ v ⟨a.val, by omega⟩) : Set _)
    rw [hpref, hidx, hlidx]
    exact hc
  obtain ⟨r, hr⟩ := infDist_le_of_barycentric_seq v hv_aff p hp_v hstep_p hstep_v H hH
  have h3_le : ((2 * 3 ^ t : ℕ) : ℝ) ≤ ((2 * 3 ^ m : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) ht_le_m)
  refine ⟨finCongr ht_eq r, hr.trans (mul_le_mul_of_nonneg_right h3_le Metric.infDist_nonneg)⟩

private lemma infDist_iUnion_le {d k : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (s : Fin k) (hs : (H s : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    Metric.infDist p (⋃ r : Fin k, (H r : Set (EuclideanSpace ℝ (Fin d)))) ≤
      Metric.infDist p (H s : Set (EuclideanSpace ℝ (Fin d))) := by
  let _ : Nonempty (H s : Set (EuclideanSpace ℝ (Fin d))) := hs.to_subtype
  rw [Metric.infDist_eq_iInf (s := (H s : Set (EuclideanSpace ℝ (Fin d))))]
  exact le_ciInf fun y ↦ Metric.infDist_le_dist_of_mem (Set.mem_iUnion.mpr ⟨s, y.2⟩)

private lemma validSeed_snoc {d m : ℕ} {Q₀ : Finset (EuclideanSpace ℝ (Fin d))}
    {u : AffSeed d} (hvalid : ValidSeed Q₀ m u)
    {q : EuclideanSpace ℝ (Fin d)} (hqQ₀ : q ∈ Q₀)
    (hq_compat : SeedCompat u q)
    (haff : AffineIndependent ℝ (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) u.2 q))
    (hlen : u.1 + 1 ≤ m + 1) :
    ValidSeed Q₀ m ⟨u.1 + 1, Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) u.2 q⟩ := by
  refine ⟨hlen, fun i ↦ ?_, haff, fun i l hi hlt ↦ ?_⟩
  · cases i using Fin.lastCases with
    | last => simpa using hqQ₀
    | cast j => simpa using hvalid.2.1 j
  · have hpref_eq : ∀ (n : ℕ) (hn : n ≤ u.1),
        (fun a : Fin n ↦ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) u.2 q
          ⟨a.val, by omega⟩) =
        (fun a : Fin n ↦ u.2 ⟨a.val, by omega⟩) := fun n hn ↦ by
      funext a
      have : (⟨a.val, by omega⟩ : Fin (u.1 + 1)) = (⟨a.val, by omega⟩ : Fin u.1).castSucc := rfl
      rw [this]; exact Fin.snoc_castSucc _ _ _
    cases i using Fin.lastCases with
    | last =>
      exfalso
      have := l.isLt
      simp only [Fin.val_last] at hlt
      omega
    | cast i' =>
      have hi' : 0 < i'.val := by simpa using hi
      cases l using Fin.lastCases with
      | last =>
        have hc := hq_compat i' hi'
        simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castSucc,
          hpref_eq i'.val (le_of_lt i'.isLt)] using hc
      | cast l' =>
        have hlt' : i'.val < l'.val := by simpa using hlt
        have hc := hvalid.2.2.2 i' l' hi' hlt'
        simpa only [Fin.snoc_castSucc, Fin.val_castSucc,
          hpref_eq i'.val (le_of_lt i'.isLt)] using hc

private lemma seedCompat_snoc {d : ℕ} {u : AffSeed d} {q p : EuclideanSpace ℝ (Fin d)}
    (hp_compat : SeedCompat u p)
    (hlast : 0 < u.1 →
      Metric.infDist p (affineSpan ℝ (Set.range u.2) : Set (EuclideanSpace ℝ (Fin d))) ≤
        2 * Metric.infDist q (affineSpan ℝ (Set.range u.2) : Set (EuclideanSpace ℝ (Fin d)))) :
    SeedCompat ⟨u.1 + 1, Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) u.2 q⟩ p := by
  intro i hi
  cases i using Fin.lastCases with
  | last =>
    have hpos : 0 < u.1 := by simpa using hi
    have hpref : (fun a : Fin (Fin.last u.1).val ↦
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) u.2 q
          ⟨a.val, Nat.lt_succ_of_lt (by simpa only [Fin.val_last] using a.isLt)⟩) = u.2 := by
      funext a
      have ha : a.val < u.1 := by simpa only [Fin.val_last] using a.isLt
      have : (⟨a.val, Nat.lt_succ_of_lt ha⟩ : Fin (u.1 + 1)) =
          (⟨a.val, ha⟩ : Fin u.1).castSucc := rfl
      rw [this]; exact Fin.snoc_castSucc _ _ _
    simpa only [Fin.snoc_last, hpref] using hlast hpos
  | cast i' =>
    have hi' : 0 < i'.val := by simpa using hi
    have hpref : (fun a : Fin i'.castSucc.val ↦
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) u.2 q
          ⟨a.val, Nat.lt_succ_of_lt
            ((by simpa only [Fin.val_castSucc] using a.isLt : a.val < i'.val).trans i'.isLt)⟩) =
        (fun a : Fin i'.val ↦ u.2 ⟨a.val, by omega⟩) := by
      funext a
      have ha : a.val < i'.val := by simpa only [Fin.val_castSucc] using a.isLt
      have : (⟨a.val, Nat.lt_succ_of_lt (ha.trans i'.isLt)⟩ : Fin (u.1 + 1)) =
          (⟨a.val, ha.trans i'.isLt⟩ : Fin u.1).castSucc := rfl
      rw [this]; exact Fin.snoc_castSucc _ _ _
    simpa only [Fin.snoc_castSucc, hpref] using hp_compat i' hi'

/-- Base case (`Φ = 0`) of the Edwards–Varadarajan recursion. -/
private lemma exists_lInftyCoreset_base {d k m : ℕ} (hk : 1 ≤ k)
    (Q₀ : Finset (EuclideanSpace ℝ (Fin d)))
    (hdim : ∀ (t : ℕ) (v : Fin (t + 1) → EuclideanSpace ℝ (Fin d)),
      (∀ i, v i ∈ Q₀) → AffineIndependent ℝ v → t ≤ m)
    (Q : Finset (EuclideanSpace ℝ (Fin d))) (S : Fin k → AffSeed d)
    (hQQ₀ : Q ⊆ Q₀) (hvalid : ∀ s, ValidSeed Q₀ m (S s))
    (hcompat : ∀ p ∈ Q, ∀ s, SeedCompat (S s) p)
    (hΦ : ∑ s : Fin k, (m + 1 - (S s).1) ≤ 0) :
    ∀ (H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
      (∀ s, (H s : Set (EuclideanSpace ℝ (Fin d))).Nonempty) →
      (∀ s (i : Fin (S s).1),
        Metric.infDist ((S s).2 i) (H s : Set _) =
          Metric.infDist ((S s).2 i) (⋃ r : Fin k, (H r : Set _))) →
      ∀ p ∈ Q, ∃ q ∈ (∅ : Finset (EuclideanSpace ℝ (Fin d))) ∪ seedUsed S,
        Metric.infDist p (⋃ r : Fin k, (H r : Set _)) ≤
          ((2 * 3 ^ m : ℕ) : ℝ) * Metric.infDist q (⋃ r : Fin k, (H r : Set _)) := by
  intro H hH hassign p hpQ
  let s₀ : Fin k := ⟨0, hk⟩
  have hs₀_len : (S s₀).1 = m + 1 := by
    have h0 : m + 1 - (S s₀).1 = 0 := by
      have hle := Finset.single_le_sum (f := fun r : Fin k ↦ m + 1 - (S r).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s₀)
      omega
    have hle := (hvalid s₀).1
    omega
  have hp_mem_span : p ∈ (affineSpan ℝ (Set.range (S s₀).2) : Set (EuclideanSpace ℝ (Fin d))) := by
    by_contra hnot
    let w : Fin ((S s₀).1 + 1) → EuclideanSpace ℝ (Fin d) :=
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) (S s₀).2 p
    have hw_aff : AffineIndependent ℝ w :=
      affineIndependent_snoc (S s₀).2 (hvalid s₀).2.2.1 p hnot
    have hmemQ₀ : ∀ i : Fin ((S s₀).1 + 1), w i ∈ Q₀ := fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa [w] using hQQ₀ hpQ
      | cast j => simpa [w] using (hvalid s₀).2.1 j
    have hle := hdim (S s₀).1 w hmemQ₀ hw_aff
    omega
  obtain ⟨r', hr'⟩ := seed_barycentric_interp (hvalid s₀) (by omega) (hcompat p hpQ s₀)
    hp_mem_span (H s₀) (hH s₀)
  refine ⟨(S s₀).2 r', Finset.mem_union_right _ ?_, ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨s₀, Finset.mem_univ s₀,
      Finset.mem_image.mpr ⟨r', Finset.mem_univ r', rfl⟩⟩
  · calc Metric.infDist p (⋃ s : Fin k, (H s : Set _))
        ≤ Metric.infDist p (H s₀ : Set _) := infDist_iUnion_le p H s₀ (hH s₀)
      _ ≤ ((2 * 3 ^ m : ℕ) : ℝ) * Metric.infDist ((S s₀).2 r') (H s₀ : Set _) := hr'
      _ = ((2 * 3 ^ m : ℕ) : ℝ) * Metric.infDist ((S s₀).2 r') (⋃ s : Fin k, (H s : Set _)) := by
          rw [hassign s₀ r']

/-- Recursive core of the Edwards–Varadarajan $L_\infty$-coreset construction, by induction on
remaining affine capacity `Φ = ∑ s : Fin k, (m + 1 - (S s).1)`. -/
private lemma exists_lInftyCoreset_aux {d k m L : ℕ} (hk : 1 ≤ k)
    (Q₀ : Finset (EuclideanSpace ℝ (Fin d)))
    (hdim : ∀ (t : ℕ) (v : Fin (t + 1) → EuclideanSpace ℝ (Fin d)),
      (∀ i, v i ∈ Q₀) → AffineIndependent ℝ v → t ≤ m)
    (hdyadic : ∀ (r : ℕ) (v : Fin (r + 1) → EuclideanSpace ℝ (Fin d)),
      (∀ i, v i ∈ Q₀) →
      let A : Set (EuclideanSpace ℝ (Fin d)) := (affineSpan ℝ (Set.range v) : Set _)
      let vals : Finset ℝ := (Q₀.image fun p ↦ Metric.infDist p A).filter fun x ↦ 0 < x
      (vals.image fun x ↦ Int.floor (Real.logb 2 x)).card ≤ L) :
    ∀ (Φ : ℕ) (Q : Finset (EuclideanSpace ℝ (Fin d))) (S : Fin k → AffSeed d),
      Q ⊆ Q₀ →
      (∀ s, ValidSeed Q₀ m (S s)) →
      (∀ p ∈ Q, ∀ s, SeedCompat (S s) p) →
      ∑ s : Fin k, (m + 1 - (S s).1) ≤ Φ →
      ∃ C : Finset (EuclideanSpace ℝ (Fin d)), C ⊆ Q ∧
        C.card ≤ ((k + 1) * (L + 1) ^ k) ^ Φ ∧
        ∀ (H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
          (∀ s, (H s : Set (EuclideanSpace ℝ (Fin d))).Nonempty) →
          (∀ s (i : Fin (S s).1),
            Metric.infDist ((S s).2 i) (H s : Set _) =
              Metric.infDist ((S s).2 i) (⋃ r : Fin k, (H r : Set _))) →
          ∀ p ∈ Q, ∃ q ∈ C ∪ seedUsed S,
            Metric.infDist p (⋃ r : Fin k, (H r : Set _)) ≤
              ((2 * 3 ^ m : ℕ) : ℝ) * Metric.infDist q (⋃ r : Fin k, (H r : Set _)) := by
  classical
  intro Φ
  induction Φ with
  | zero =>
    intro Q S hQQ₀ hvalid hcompat hΦ
    exact ⟨∅, Finset.empty_subset Q, by simp,
      exists_lInftyCoreset_base hk Q₀ hdim Q S hQQ₀ hvalid hcompat hΦ⟩
  | succ Φ' ih =>
    intro Q S hQQ₀ hvalid hcompat hΦ
    let sig : EuclideanSpace ℝ (Fin d) → Fin k → Option ℤ := fun p s ↦ seedSig (S s) p
    let sigs : Finset (Fin k → Option ℤ) := Q.image sig
    -- Bound the number of distinct signatures `sigs.card ≤ (L + 1) ^ k`.
    have hsigs_card : sigs.card ≤ (L + 1) ^ k := by
      let T (s : Fin k) : Finset (Option ℤ) := Q.image fun p ↦ seedSig (S s) p
      have hT_card : ∀ s : Fin k, (T s).card ≤ L + 1 := fun s ↦ by
        by_cases h0 : (S s).1 = 0
        · have hsub : T s ⊆ {some 0} := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
            simp [seedSig, h0]
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hpos : 0 < (S s).1 := Nat.pos_of_ne_zero h0
          let r : ℕ := (S s).1 - 1
          have hr_eq : r + 1 = (S s).1 := Nat.sub_add_cancel hpos
          let v : Fin (r + 1) → EuclideanSpace ℝ (Fin d) := (S s).2 ∘ finCongr hr_eq
          have hrange : Set.range v = Set.range (S s).2 := by
            ext x; simp only [Set.mem_range, v, Function.comp_apply]
            exact ⟨fun ⟨a, ha⟩ ↦ ⟨finCongr hr_eq a, ha⟩,
              fun ⟨a, ha⟩ ↦ ⟨(finCongr hr_eq).symm a, by simpa using ha⟩⟩
          let A : Set (EuclideanSpace ℝ (Fin d)) := (affineSpan ℝ (Set.range v) : Set _)
          let vals : Finset ℝ := (Q₀.image fun p ↦ Metric.infDist p A).filter fun x ↦ 0 < x
          let buckets : Finset ℤ := vals.image fun x ↦ Int.floor (Real.logb 2 x)
          have hsub : T s ⊆ insert none (buckets.image some) := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨p, hpQ, rfl⟩
            simp only [seedSig, h0, ↓reduceIte, ← hrange]
            by_cases hd0 : Metric.infDist p A = 0
            · simp [A, hd0]
            · simp only [A, hd0, ↓reduceIte]
              refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, ?_, rfl⟩)
              refine Finset.mem_image.mpr ⟨Metric.infDist p A, ?_, rfl⟩
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨p, hQQ₀ hpQ, rfl⟩,
                  lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hd0)⟩
          have hbd : buckets.card ≤ L := hdyadic r v (fun i ↦ (hvalid s).2.1 _)
          calc (T s).card
              ≤ (insert none (buckets.image some)).card := Finset.card_le_card hsub
            _ ≤ (buckets.image some).card + 1 := Finset.card_insert_le _ _
            _ ≤ buckets.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
            _ ≤ L + 1 := Nat.add_le_add_right hbd 1
      have hsub_pi : sigs ⊆ Fintype.piFinset T := by
        intro τ hτ
        rcases Finset.mem_image.mp hτ with ⟨p, hpQ, rfl⟩
        exact Fintype.mem_piFinset.mpr fun s ↦ Finset.mem_image.mpr ⟨p, hpQ, rfl⟩
      calc sigs.card
          ≤ (Fintype.piFinset T).card := Finset.card_le_card hsub_pi
        _ = ∏ s : Fin k, (T s).card := Fintype.card_piFinset T
        _ ≤ ∏ _s : Fin k, (L + 1) := Finset.prod_le_prod fun s _ ↦ hT_card s
        _ = (L + 1) ^ k := by simp
    -- For each cell `τ ∈ sigs`, pick `q_τ ∈ Q_τ` and recurse on each active coordinate `s`.
    have hcell : ∀ τ ∈ sigs, ∃ Cτ : Finset (EuclideanSpace ℝ (Fin d)),
        Cτ ⊆ Q.filter (fun p ↦ sig p = τ) ∧
        Cτ.card ≤ (k + 1) * ((k + 1) * (L + 1) ^ k) ^ Φ' ∧
        ∀ (H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
          (∀ s, (H s : Set (EuclideanSpace ℝ (Fin d))).Nonempty) →
          (∀ s (i : Fin (S s).1),
            Metric.infDist ((S s).2 i) (H s : Set _) =
              Metric.infDist ((S s).2 i) (⋃ r : Fin k, (H r : Set _))) →
          ∀ p ∈ Q.filter (fun p ↦ sig p = τ), ∃ q ∈ Cτ ∪ seedUsed S,
            Metric.infDist p (⋃ r : Fin k, (H r : Set _)) ≤
              ((2 * 3 ^ m : ℕ) : ℝ) * Metric.infDist q (⋃ r : Fin k, (H r : Set _)) := by
      intro τ hτ
      let Qτ : Finset (EuclideanSpace ℝ (Fin d)) := Q.filter fun p ↦ sig p = τ
      have hQτ_sub : Qτ ⊆ Q := Finset.filter_subset _ _
      have hQτ_ne : Qτ.Nonempty := by
        rcases Finset.mem_image.mp hτ with ⟨p₀, hp₀, rfl⟩
        exact ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩⟩
      obtain ⟨qτ, hqτ_mem⟩ := hQτ_ne
      have hqτQ : qτ ∈ Q := hQτ_sub hqτ_mem
      have hqτ_sig : sig qτ = τ := (Finset.mem_filter.mp hqτ_mem).2
      -- For each `s : Fin k`, build `Cs` (empty if inactive, recursive if active).
      have hbranch : ∀ s : Fin k, ∃ Cs : Finset (EuclideanSpace ℝ (Fin d)),
          Cs ⊆ Qτ ∧
          Cs.card ≤ ((k + 1) * (L + 1) ^ k) ^ Φ' ∧
          (((S s).1 = 0 ∨ τ s ≠ none) →
            ∀ (H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
              (∀ r, (H r : Set (EuclideanSpace ℝ (Fin d))).Nonempty) →
              (∀ r (i : Fin (S r).1),
                Metric.infDist ((S r).2 i) (H r : Set _) =
                  Metric.infDist ((S r).2 i) (⋃ u : Fin k, (H u : Set _))) →
              Metric.infDist qτ (H s : Set _) =
                Metric.infDist qτ (⋃ u : Fin k, (H u : Set _)) →
              ∀ p ∈ Qτ, ∃ q ∈ Cs ∪ insert qτ (seedUsed S),
                Metric.infDist p (⋃ u : Fin k, (H u : Set _)) ≤
                  ((2 * 3 ^ m : ℕ) : ℝ) * Metric.infDist q (⋃ u : Fin k, (H u : Set _))) := by
        intro s
        by_cases hact : (S s).1 = 0 ∨ τ s ≠ none
        · have hqτ_not_span : qτ ∉ (affineSpan ℝ (Set.range (S s).2) :
              Set (EuclideanSpace ℝ (Fin d))) := by
            rcases hact with h0 | hne
            · have hempty : Set.range (S s).2 = ∅ := by
                rw [Set.range_eq_empty_iff]
                exact ⟨fun i ↦ absurd i.isLt (by omega)⟩
              simp [hempty, AffineSubspace.span_empty]
            · intro hmem
              have h0 : (S s).1 ≠ 0 := by
                intro hz
                have hempty : Set.range (S s).2 = ∅ := by
                  rw [Set.range_eq_empty_iff]
                  exact ⟨fun i ↦ absurd i.isLt (by omega)⟩
                simp [hempty, AffineSubspace.span_empty] at hmem
              have hd0 : Metric.infDist qτ (affineSpan ℝ (Set.range (S s).2) : Set _) = 0 :=
                Metric.infDist_zero_of_mem hmem
              have hnone : τ s = none := by
                rw [← hqτ_sig]
                simp [sig, seedSig, h0, hd0]
              exact hne hnone
          let newSeed : AffSeed d :=
            ⟨(S s).1 + 1, Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) (S s).2 qτ⟩
          have hsnoc_aff : AffineIndependent ℝ newSeed.2 :=
            affineIndependent_snoc (S s).2 (hvalid s).2.2.1 qτ hqτ_not_span
          have hnew_le : (S s).1 + 1 ≤ m + 1 := by
            have hmemQ₀ : ∀ i : Fin ((S s).1 + 1), newSeed.2 i ∈ Q₀ := fun i ↦ by
              cases i using Fin.lastCases with
              | last => simpa [newSeed] using hQQ₀ hqτQ
              | cast j => simpa [newSeed] using (hvalid s).2.1 j
            have hle := hdim (S s).1 newSeed.2 hmemQ₀ hsnoc_aff
            omega
          let S' : Fin k → AffSeed d := Function.update S s newSeed
          have hS'_valid : ∀ r : Fin k, ValidSeed Q₀ m (S' r) := fun r ↦ by
            by_cases hr : r = s
            · subst hr
              dsimp only [S']
              rw [Function.update_self]
              exact validSeed_snoc (hvalid r) (hQQ₀ hqτQ) (hcompat qτ hqτQ r) hsnoc_aff hnew_le
            · dsimp only [S']
              rw [Function.update_of_ne hr]; exact hvalid r
          have hS'_compat : ∀ p ∈ Qτ, ∀ r : Fin k, SeedCompat (S' r) p := fun p hpQτ r ↦ by
            by_cases hr : r = s
            · subst hr
              dsimp only [S']
              rw [Function.update_self]
              refine seedCompat_snoc (hcompat p (hQτ_sub hpQτ) r) fun hpos_len ↦ ?_
              have hne0 : (S r).1 ≠ 0 := hpos_len.ne'
              have hp_sig : seedSig (S r) p = seedSig (S r) qτ := by
                have h1 := (Finset.mem_filter.mp hpQτ).2
                exact congrFun (h1.trans hqτ_sig.symm) r
              have hq_dist_pos : 0 < Metric.infDist qτ (affineSpan ℝ (Set.range (S r).2) :
                  Set (EuclideanSpace ℝ (Fin d))) := by
                have hcl : IsClosed (affineSpan ℝ (Set.range (S r).2) :
                    Set (EuclideanSpace ℝ (Fin d))) :=
                  AffineSubspace.isClosed_of_finiteDimensional _
                have hne_s : (affineSpan ℝ (Set.range (S r).2) :
                    Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
                  ⟨(S r).2 ⟨0, hpos_len⟩, subset_affineSpan ℝ _ ⟨⟨0, hpos_len⟩, rfl⟩⟩
                by_contra hle0
                have hd0 : Metric.infDist qτ (affineSpan ℝ (Set.range (S r).2) : Set _) = 0 :=
                  le_antisymm (not_lt.mp hle0) Metric.infDist_nonneg
                exact hqτ_not_span ((hcl.mem_iff_infDist_zero hne_s).mpr hd0)
              by_cases hp_d0 : Metric.infDist p (affineSpan ℝ (Set.range (S r).2) : Set _) = 0
              · rw [hp_d0]; linarith
              · have hp_pos : 0 < Metric.infDist p
                    (affineSpan ℝ (Set.range (S r).2) : Set _) :=
                  lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hp_d0)
                simp only [seedSig, hne0, ↓reduceIte, hp_d0, hq_dist_pos.ne', Option.some.injEq]
                  at hp_sig
                exact le_two_mul_of_floor_logb_eq hp_pos hq_dist_pos hp_sig
            · dsimp only [S']
              rw [Function.update_of_ne hr]; exact hcompat p (hQτ_sub hpQτ) r
          have hΦ' : ∑ r : Fin k, (m + 1 - (S' r).1) ≤ Φ' := by
            have hdiff : ∑ r : Fin k, (m + 1 - (S' r).1) + 1 = ∑ r : Fin k, (m + 1 - (S r).1) := by
              rw [← Finset.add_sum_erase (s := (Finset.univ : Finset (Fin k)))
                  (f := fun r ↦ m + 1 - (S' r).1) (a := s) (Finset.mem_univ s),
                ← Finset.add_sum_erase (s := (Finset.univ : Finset (Fin k)))
                  (f := fun r ↦ m + 1 - (S r).1) (a := s) (Finset.mem_univ s)]
              have hrest : ∑ r ∈ Finset.univ.erase s, (m + 1 - (S' r).1) =
                  ∑ r ∈ Finset.univ.erase s, (m + 1 - (S r).1) :=
                Finset.sum_congr rfl fun r hr ↦ by
                  simp [S', Function.update_of_ne (Finset.mem_erase.mp hr).1]
              rw [hrest]
              simp only [S', Function.update_self, newSeed]
              omega
            omega
          obtain ⟨Cs, hCs_sub, hCs_card, hCs_prop⟩ :=
            ih Qτ S' (hQτ_sub.trans hQQ₀) hS'_valid hS'_compat hΦ'
          refine ⟨Cs, hCs_sub, hCs_card, fun _ H hH hassign hq_assign p hpQτ ↦ ?_⟩
          have hassign' : ∀ r (i : Fin (S' r).1),
              Metric.infDist ((S' r).2 i) (H r : Set _) =
                Metric.infDist ((S' r).2 i) (⋃ u : Fin k, (H u : Set _)) := fun r ↦ by
            by_cases hr : r = s
            · subst hr
              have hEq : S' r = newSeed := Function.update_self r newSeed S
              rw [hEq]
              intro i
              cases i using Fin.lastCases with
              | last => simpa [newSeed] using hq_assign
              | cast j => simpa [newSeed] using hassign r j
            · have hEq : S' r = S r := Function.update_of_ne hr newSeed S
              rw [hEq]
              exact hassign r
          obtain ⟨q, hq_mem, hq_le⟩ := hCs_prop H hH hassign' p hpQτ
          refine ⟨q, ?_, hq_le⟩
          rcases Finset.mem_union.mp hq_mem with hqC | hqU
          · exact Finset.mem_union_left _ hqC
          · refine Finset.mem_union_right _ ?_
            rcases Finset.mem_biUnion.mp hqU with ⟨r, _, hqr⟩
            by_cases hr : r = s
            · subst hr
              have hEq : S' r = newSeed := Function.update_self r newSeed S
              rw [hEq] at hqr
              rcases Finset.mem_image.mp hqr with ⟨i, _, rfl⟩
              cases i using Fin.lastCases with
              | last => simp [newSeed]
              | cast j =>
                exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
                  Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by simp [newSeed]⟩⟩)
            · have hEq : S' r = S r := Function.update_of_ne hr newSeed S
              rw [hEq] at hqr
              exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hqr⟩)
        · refine ⟨∅, Finset.empty_subset Qτ, by simp, fun h ↦ absurd h hact⟩
      choose Cbranch hCb_sub hCb_card hCb_prop using hbranch
      let Cτ : Finset (EuclideanSpace ℝ (Fin d)) := insert qτ (Finset.univ.biUnion Cbranch)
      have hCτ_sub : Cτ ⊆ Qτ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxb
        · exact hqτ_mem
        · rcases Finset.mem_biUnion.mp hxb with ⟨s, _, hxs⟩
          exact hCb_sub s hxs
      have hCτ_card : Cτ.card ≤ (k + 1) * ((k + 1) * (L + 1) ^ k) ^ Φ' := by
        have hpos1 : 1 ≤ ((k + 1) * (L + 1) ^ k) ^ Φ' :=
          Nat.one_le_pow _ _ (Nat.mul_pos (Nat.succ_pos k) (Nat.pow_pos (Nat.succ_pos L)))
        calc Cτ.card
            ≤ (Finset.univ.biUnion Cbranch).card + 1 := Finset.card_insert_le _ _
          _ ≤ (∑ s : Fin k, (Cbranch s).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le 1
          _ ≤ (∑ _s : Fin k, ((k + 1) * (L + 1) ^ k) ^ Φ') + 1 :=
              Nat.add_le_add_right (Finset.sum_le_sum fun s _ ↦ hCb_card s) 1
          _ = k * ((k + 1) * (L + 1) ^ k) ^ Φ' + 1 := by simp
          _ ≤ k * ((k + 1) * (L + 1) ^ k) ^ Φ' + ((k + 1) * (L + 1) ^ k) ^ Φ' :=
              Nat.add_le_add_left hpos1 _
          _ = (k + 1) * ((k + 1) * (L + 1) ^ k) ^ Φ' := by ring
      refine ⟨Cτ, hCτ_sub, hCτ_card, fun H hH hassign p hpQτ ↦ ?_⟩
      -- Pick `s₀ : Fin k` minimizing `Metric.infDist qτ (H s)`.
      obtain ⟨s₀, _, hs₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k))
        (fun s ↦ Metric.infDist qτ (H s : Set _)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
      have hq_assign : Metric.infDist qτ (H s₀ : Set _) =
          Metric.infDist qτ (⋃ u : Fin k, (H u : Set _)) := by
        apply le_antisymm
        · have hne_u : (⋃ u : Fin k, (H u : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := by
            obtain ⟨x, hx⟩ := hH s₀; exact ⟨x, Set.mem_iUnion.mpr ⟨s₀, hx⟩⟩
          let _ : Nonempty (⋃ u : Fin k, (H u : Set (EuclideanSpace ℝ (Fin d)))) := hne_u.to_subtype
          rw [Metric.infDist_eq_iInf (s := ⋃ u : Fin k, (H u : Set (EuclideanSpace ℝ (Fin d))))]
          refine le_ciInf fun y ↦ ?_
          rcases Set.mem_iUnion.mp y.2 with ⟨s, hys⟩
          exact (hs₀_min s (Finset.mem_univ s)).trans (Metric.infDist_le_dist_of_mem hys)
        · exact infDist_iUnion_le qτ H s₀ (hH s₀)
      by_cases hact : (S s₀).1 = 0 ∨ τ s₀ ≠ none
      · obtain ⟨q, hq_mem, hq_le⟩ := hCb_prop s₀ hact H hH hassign hq_assign p hpQτ
        refine ⟨q, ?_, hq_le⟩
        rcases Finset.mem_union.mp hq_mem with hqC | hqI
        · exact Finset.mem_union_left _
            (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨s₀, Finset.mem_univ s₀, hqC⟩))
        · rcases Finset.mem_insert.mp hqI with rfl | hqU
          · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
          · exact Finset.mem_union_right _ hqU
      · -- Inactive case: `(S s₀).1 > 0` and `τ s₀ = none`, so `p ∈ aff(S s₀)`!
        push Not at hact
        have hpos_len : 0 < (S s₀).1 := Nat.pos_of_ne_zero hact.1
        have hp_mem_span : p ∈ (affineSpan ℝ (Set.range (S s₀).2) :
            Set (EuclideanSpace ℝ (Fin d))) := by
          have hp_sig : seedSig (S s₀) p = none := by
            have h1 := (Finset.mem_filter.mp hpQτ).2
            exact (congrFun h1 s₀).trans hact.2
          simp only [seedSig, hact.1, ↓reduceIte] at hp_sig
          have hd0 : Metric.infDist p (affineSpan ℝ (Set.range (S s₀).2) : Set _) = 0 := by
            by_contra hne
            simp only [hne, ↓reduceIte] at hp_sig
            cases hp_sig
          have hcl : IsClosed (affineSpan ℝ (Set.range (S s₀).2) :
              Set (EuclideanSpace ℝ (Fin d))) :=
            AffineSubspace.isClosed_of_finiteDimensional _
          have hne_s : (affineSpan ℝ (Set.range (S s₀).2) :
              Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
            ⟨(S s₀).2 ⟨0, hpos_len⟩, subset_affineSpan ℝ _ ⟨⟨0, hpos_len⟩, rfl⟩⟩
          exact (hcl.mem_iff_infDist_zero hne_s).mpr hd0
        obtain ⟨r', hr'⟩ := seed_barycentric_interp (hvalid s₀) hpos_len
          (hcompat p (hQτ_sub hpQτ) s₀) hp_mem_span (H s₀) (hH s₀)
        refine ⟨(S s₀).2 r', Finset.mem_union_right _ ?_, ?_⟩
        · exact Finset.mem_biUnion.mpr ⟨s₀, Finset.mem_univ s₀,
            Finset.mem_image.mpr ⟨r', Finset.mem_univ r', rfl⟩⟩
        · calc Metric.infDist p (⋃ u : Fin k, (H u : Set _))
              ≤ Metric.infDist p (H s₀ : Set _) := infDist_iUnion_le p H s₀ (hH s₀)
            _ ≤ ((2 * 3 ^ m : ℕ) : ℝ) * Metric.infDist ((S s₀).2 r') (H s₀ : Set _) := hr'
            _ = ((2 * 3 ^ m : ℕ) : ℝ) *
                  Metric.infDist ((S s₀).2 r') (⋃ u : Fin k, (H u : Set _)) := by
                rw [hassign s₀ r']
    -- Take the union over all `τ ∈ sigs`.
    choose Ccell hCc_sub hCc_card hCc_prop using hcell
    let C : Finset (EuclideanSpace ℝ (Fin d)) := sigs.attach.biUnion fun τ ↦ Ccell τ.1 τ.2
    refine ⟨C, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨τ, _, hxτ⟩
      exact (Finset.filter_subset _ _) (hCc_sub τ.1 τ.2 hxτ)
    · calc C.card
          ≤ ∑ τ ∈ sigs.attach, (Ccell τ.1 τ.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _τ ∈ sigs.attach, (k + 1) * ((k + 1) * (L + 1) ^ k) ^ Φ' :=
            Finset.sum_le_sum fun τ _ ↦ hCc_card τ.1 τ.2
        _ = sigs.card * ((k + 1) * ((k + 1) * (L + 1) ^ k) ^ Φ') := by simp
        _ ≤ (L + 1) ^ k * ((k + 1) * ((k + 1) * (L + 1) ^ k) ^ Φ') :=
            Nat.mul_le_mul_right _ hsigs_card
        _ = ((k + 1) * (L + 1) ^ k) ^ (Φ' + 1) := by rw [pow_succ']; ring
    · intro H hH hassign p hpQ
      have hτ : sig p ∈ sigs := Finset.mem_image.mpr ⟨p, hpQ, rfl⟩
      have hpτ : p ∈ Q.filter (fun x ↦ sig x = sig p) := Finset.mem_filter.mpr ⟨hpQ, rfl⟩
      obtain ⟨q, hq_mem, hq_le⟩ := hCc_prop (sig p) hτ H hH hassign p hpτ
      refine ⟨q, ?_, hq_le⟩
      rcases Finset.mem_union.mp hq_mem with hqC | hqU
      · exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨⟨sig p, hτ⟩, Finset.mem_attach _ _, hqC⟩)
      · exact Finset.mem_union_right _ hqU

/-- **Edwards–Varadarajan $L_\infty$-Coreset Theorem**: if a finite set `Q ⊆ ℝ^d` has affine
dimension at most `m` (every affinely independent tuple in `Q` has length at most `m + 1`) and
for every nonempty tuple in `Q`, the positive distances from `Q` to its affine hull occupy at most
`L` dyadic shells `⌊log_2 dist⌋`, then `Q` admits a subset `C ⊆ Q` of size at most
`((k + 1) * (L + 1) ^ k) ^ (k * (m + 1))` that is a `(2 * 3 ^ m) ^ z`-approximate $L_\infty$-coreset
for the $(j, k)$-projective clustering problem. -/
theorem exists_lInftyCoreset_of_dyadicBound {d j k m L : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z)
    (Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hdim : ∀ (t : ℕ) (v : Fin (t + 1) → EuclideanSpace ℝ (Fin d)),
      (∀ i, v i ∈ Q) → AffineIndependent ℝ v → t ≤ m)
    (hdyadic : ∀ (r : ℕ) (v : Fin (r + 1) → EuclideanSpace ℝ (Fin d)),
      (∀ i, v i ∈ Q) →
      let A : Set (EuclideanSpace ℝ (Fin d)) := (affineSpan ℝ (Set.range v) : Set _)
      let vals : Finset ℝ := (Q.image fun p ↦ Metric.infDist p A).filter fun x ↦ 0 < x
      (vals.image fun x ↦ Int.floor (Real.logb 2 x)).card ≤ L) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)), C ⊆ Q ∧
      C.card ≤ ((k + 1) * (L + 1) ^ k) ^ (k * (m + 1)) ∧
      ∀ F ∈ (projectiveClusteringProblem d j k hk z hz).shapes, ∀ p ∈ Q,
        ∃ q ∈ C,
          (projectiveClusteringProblem d j k hk z hz).pointShapeDist p F ≤
            ((2 * 3 ^ m : ℕ) : ℝ) ^ z *
              (projectiveClusteringProblem d j k hk z hz).pointShapeDist q F := by
  let S₀ : Fin k → AffSeed d := fun _ ↦ ⟨0, Fin.elim0⟩
  have hvalid0 : ∀ s : Fin k, ValidSeed Q m (S₀ s) := fun _ ↦
    ⟨Nat.zero_le _, fun i ↦ Fin.elim0 i, affineIndependent_of_subsingleton ℝ _,
      fun i ↦ Fin.elim0 i⟩
  have hcompat0 : ∀ p ∈ Q, ∀ s : Fin k, SeedCompat (S₀ s) p := fun _ _ _ i ↦ Fin.elim0 i
  have hΦ0 : ∑ s : Fin k, (m + 1 - (S₀ s).1) ≤ k * (m + 1) := by simp [S₀]
  obtain ⟨C, hCsub, hCcard, hCprop⟩ :=
    exists_lInftyCoreset_aux hk Q hdim hdyadic (k * (m + 1)) Q S₀ (Finset.Subset.refl Q)
      hvalid0 hcompat0 hΦ0
  have hused0 : seedUsed S₀ = ∅ := by
    ext x; simp [seedUsed, S₀]
  refine ⟨C, hCsub, hCcard, fun F hF p hpQ ↦ ?_⟩
  rw [projectiveClusteringProblem_shapes] at hF
  rcases mem_projectiveShapes_iff.mp hF with ⟨H, hH, rfl⟩
  have hFmem : (⋃ s : Fin k, (H s : Set _)) ∈ projectiveShapes d j k :=
    mem_projectiveShapes_iff.mpr ⟨H, hH, rfl⟩
  obtain ⟨q, hqU, hq_le⟩ := hCprop H (fun s ↦ (hH s).nonempty) (fun _ i ↦ Fin.elim0 i) p hpQ
  rw [hused0, Finset.union_empty] at hqU
  refine ⟨q, hqU, ?_⟩
  rw [pointShapeDist_projectiveClustering_eq hk hz p hFmem,
    pointShapeDist_projectiveClustering_eq hk hz q hFmem]
  have hpow := Real.rpow_le_rpow Metric.infDist_nonneg hq_le hz.le
  rwa [Real.mul_rpow (Nat.cast_nonneg _) Metric.infDist_nonneg] at hpow

end EdwardsVaradarajanCoreset

/-! ### Unified Integer-Subspace Sensitivity Bound and Theorem 2(b) -/

section IntegerSubspaceSensitivity

/-- **Unified integer-subspace sensitivity bound**: if a multiset `P` in `ℝ^d` lies inside a
subspace `W` of dimension `≤ m` and every `p ∈ P` has integer coordinates in `[-B, B]`
(`B ≥ 1`), then the total sensitivity of `P` for $(j, k)$-projective clustering is bounded by
`(2 * 3^m)^z * ((k + 1) * (L + 1)^k)^(k * (m + 1)) * (1 + log |P|)`, where
`L = m * (⌈log_2 (m * m! * (2 * B)^m + 2)⌉₊ + 2)` depends ONLY on `m` and `B` (completely
independent of the ambient dimension `d`). -/
theorem multisetTotalSensitivity_projective_of_intSubspace {d j k m : ℕ} (hk : 1 ≤ k)
    {z B : ℝ} (hz : 0 < z) (hB : 1 ≤ B)
    (P : Multiset (EuclideanSpace ℝ (Fin d)))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hPW : ∀ p ∈ P, p ∈ W) (hWdim : Module.finrank ℝ W ≤ m)
    (hPint : ∀ p ∈ P, HasIntCoordsBounded B p) :
    let L : ℕ :=
      m * (Nat.ceil (Real.logb 2 ((m : ℝ) * (Nat.factorial m : ℝ) * (2 * B) ^ m + 2)) + 2)
    (projectiveClusteringProblem d j k hk z hz).multisetTotalSensitivity P ≤
      if P.card = 0 then 0
      else ((2 * 3 ^ m : ℕ) : ℝ) ^ z *
        ((((k + 1) * (L + 1) ^ k) ^ (k * (m + 1)) : ℕ) : ℝ) * (1 + Real.log (P.card : ℝ)) := by
  classical
  intro L
  set prob := projectiveClusteringProblem d j k hk z hz
  have hΛ : 1 ≤ ((2 * 3 ^ m : ℕ) : ℝ) ^ z := by
    have h1 : (1 : ℝ) ≤ ((2 * 3 ^ m : ℕ) : ℝ) := by
      have : 1 ≤ 2 * 3 ^ m := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
      exact_mod_cast this
    exact Real.one_le_rpow h1 hz.le
  refine multisetTotalSensitivity_le_of_lInftyCoreset prob hΛ ?_
  intro A _ hAP
  -- Basis of `W` and coordinate isomorphism `eW : W ≃ₗ[ℝ] (Fin rW → ℝ)`.
  set rW := Module.finrank ℝ W
  have hrW_le : rW ≤ m := hWdim
  let bW := stdOrthonormalBasis ℝ W
  have hbu_li : LinearIndependent ℝ (fun i : Fin rW ↦ (bW i : EuclideanSpace ℝ (Fin d))) :=
    bW.orthonormal.linearIndependent.map' W.subtype W.ker_subtype
  obtain ⟨coords, _, hproj_li⟩ := exists_coords_linearIndependent hbu_li
  let projW : W →ₗ[ℝ] (Fin rW → ℝ) :=
    { toFun := fun w t ↦ w.1.ofLp (coords t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hprojW_inj : Function.Injective projW := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hw_exp : w = ∑ i : Fin rW, bW.repr w i • bW i := (bW.sum_repr w).symm
    have hsum0 : ∑ i : Fin rW, (bW.repr w i) •
        (WithLp.toLp 2 (fun t : Fin rW ↦ (bW i : EuclideanSpace ℝ (Fin d)).ofLp (coords t)) :
          EuclideanSpace ℝ (Fin rW)) = 0 := by
      ext t
      have ht : w.1.ofLp (coords t) = 0 := congrFun (LinearMap.mem_ker.mp hw) t
      have hw1 : w.1 = ∑ i : Fin rW, bW.repr w i • (bW i : EuclideanSpace ℝ (Fin d)) := by
        simpa only [map_sum, map_smul, Submodule.coe_subtype] using congrArg W.subtype hw_exp
      rw [hw1] at ht
      simpa [WithLp.ofLp_sum, WithLp.ofLp_smul] using ht
    have hcoeff0 := Fintype.linearIndependent_iff.mp hproj_li (fun i ↦ bW.repr w i) hsum0
    rw [hw_exp]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoeff0 i, zero_smul]
  have hprojW_bij : Function.Bijective projW := by
    refine ⟨hprojW_inj, ?_⟩
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [LinearMap.finrank_range_of_inj hprojW_inj, Module.finrank_pi, Fintype.card_fin]
  let eW : W ≃ₗ[ℝ] (Fin rW → ℝ) := LinearEquiv.ofBijective projW hprojW_bij
  refine exists_lInftyCoreset_of_dyadicBound hk hz A ?_ ?_
  · -- Affine dimension of `A ⊆ W` is at most `m`.
    intro t v hvA hv_aff
    have hv_li := (affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hv_aff
    let diff : Fin t → W := fun i ↦
      ⟨v i.succ - v 0, W.sub_mem (hPW _ (Multiset.mem_toFinset.mp (hAP (hvA i.succ))))
        (hPW _ (Multiset.mem_toFinset.mp (hAP (hvA 0))))⟩
    have hdiff_li : LinearIndependent ℝ diff := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      have hsub_sum : ∑ x : {x : Fin (t + 1) // x ≠ 0},
          a ⟨x.1.val - 1, by
            have h0 : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
            omega⟩ • (v x.1 -ᵥ v 0) = 0 := by
        have h1 : ∑ j : Fin t, a j • (v j.succ - v 0) = 0 := by
          simpa only [map_sum, map_smul, map_zero, Submodule.coe_subtype, diff] using
            congrArg W.subtype ha
        rw [← h1]
        refine Finset.sum_bij
          (fun x _ ↦ ⟨x.1.val - 1, by
            have h0 : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
            omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun x₁ _ x₂ _ h ↦ by
            have hv1 := congrArg Fin.val h
            dsimp only at hv1
            have h01 : x₁.1.val ≠ 0 := fun h0 ↦ x₁.2 (Fin.ext h0)
            have h02 : x₂.1.val ≠ 0 := fun h0 ↦ x₂.2 (Fin.ext h0)
            exact Subtype.ext (Fin.ext (by omega)))
          (fun j _ ↦ ⟨⟨j.succ, Fin.succ_ne_zero j⟩, Finset.mem_univ _, Fin.ext (by simp)⟩)
          (fun x _ ↦ by
            have h0 : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
            have hx_eq : (⟨x.1.val - 1, by omega⟩ : Fin t).succ = x.1 := Fin.ext (by simp; omega)
            simp only [vsub_eq_sub, hx_eq])
      have hc := Fintype.linearIndependent_iff.mp hv_li _ hsub_sum ⟨i.succ, Fin.succ_ne_zero i⟩
      simpa using hc
    have hcard := hdiff_li.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  · -- Uniform dyadic-shell bound via Cramer Dyadic-Band Lemma on `eW`.
    intro r v hvA
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ (Set.range fun i : Fin r ↦ v i.succ - v 0)
    let linMap : (Fin rW → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      Uᗮ.subtype.comp (Uᗮ.orthogonalProjectionOnto.toLinearMap.comp
        (W.subtype.comp eW.symm.toLinearMap))
    let S : Finset (Fin rW → ℝ) := A.attach.image fun x ↦
      eW ⟨x.1 - v 0, W.sub_mem (hPW _ (Multiset.mem_toFinset.mp (hAP x.2)))
        (hPW _ (Multiset.mem_toFinset.mp (hAP (hvA 0))))⟩
    have hS_int : ∀ y ∈ S, ∀ t : Fin rW, ∃ c : ℤ, y t = (c : ℝ) ∧ |(c : ℝ)| ≤ 2 * B := by
      intro y hy t
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      have hdiff_int : HasIntCoordsBounded (2 * B) (x.1 - v 0) :=
        (hPint _ (Multiset.mem_toFinset.mp (hAP x.2))).sub
          (hPint _ (Multiset.mem_toFinset.mp (hAP (hvA 0))))
      exact hasIntCoordsBounded_iff.mp hdiff_int (coords t)
    have hvals_eq :
        ((A.image fun p ↦ Metric.infDist p (affineSpan ℝ (Set.range v) : Set _)).filter (0 < ·)) =
        ((S.image fun y ↦ ‖linMap y‖).filter (0 < ·)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, S]
      constructor
      · rintro ⟨⟨p, hpA, rfl⟩, hpos⟩
        refine ⟨⟨eW ⟨p - v 0, W.sub_mem (hPW _ (Multiset.mem_toFinset.mp (hAP hpA)))
            (hPW _ (Multiset.mem_toFinset.mp (hAP (hvA 0))))⟩,
          ⟨⟨p, hpA⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩, hpos⟩
        simp only [linMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply, Submodule.coe_subtype,
          ContinuousLinearMap.coe_coe]
        exact (infDist_affineSpan_eq_norm_orthogonalProjection p v).symm
      · rintro ⟨⟨_, ⟨⟨p, hpA⟩, _, rfl⟩, rfl⟩, hpos⟩
        refine ⟨⟨p, hpA, ?_⟩, hpos⟩
        simp only [linMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply, Submodule.coe_subtype,
          ContinuousLinearMap.coe_coe]
        exact infDist_affineSpan_eq_norm_orthogonalProjection p v
    dsimp only
    rw [hvals_eq]
    have hcr :=
      card_dyadic_buckets_le_of_linearMap_intCoords linMap (by linarith : 1 ≤ 2 * B) S hS_int
    dsimp only at hcr
    refine hcr.trans ?_
    refine Nat.mul_le_mul hrW_le (Nat.add_le_add_right (Nat.ceil_mono ?_) 2)
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    have h1 : (rW : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrW_le
    have h2 : (Nat.factorial rW : ℝ) ≤ (Nat.factorial m : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le hrW_le)
    have h3 : (2 * B) ^ rW ≤ (2 * B) ^ m := pow_le_pow_right₀ (by linarith) hrW_le
    have hprod : (rW : ℝ) * (Nat.factorial rW : ℝ) * (2 * B) ^ rW ≤
        (m : ℝ) * (Nat.factorial m : ℝ) * (2 * B) ^ m := by
      refine mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h3
        (by positivity) (by positivity)
    linarith

/-- Helper algebraic bound turning the explicit Edwards–Varadarajan bound into
`C * (Real.log X) ^ (k ^ 2 * (m + 1) + 1)` whenever `2 ≤ X` and `1 ≤ B ≤ A₀ * X ^ α`. -/
lemma edwardsVaradarajan_polylog_bound {k m : ℕ} {z A₀ α : ℝ}
    (hA₀ : 1 ≤ A₀) (hα : 0 ≤ α) :
    ∃ C > 0, ∀ {X B : ℝ}, 2 ≤ X → 1 ≤ B → B ≤ A₀ * X ^ α →
      let L : ℕ :=
        m * (Nat.ceil (Real.logb 2 ((m : ℝ) * (Nat.factorial m : ℝ) * (2 * B) ^ m + 2)) + 2)
      ((2 * 3 ^ m : ℕ) : ℝ) ^ z *
        ((((k + 1) * (L + 1) ^ k) ^ (k * (m + 1)) : ℕ) : ℝ) * (1 + Real.log X) ≤
        C * (Real.log X) ^ (k ^ 2 * (m + 1) + 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K₀ : ℝ := (m : ℝ) * (Nat.factorial m : ℝ) * (2 * A₀) ^ m + 2
  have hK₀_ge2 : 2 ≤ K₀ := by
    dsimp only [K₀]; have : 0 ≤ (m : ℝ) * (Nat.factorial m : ℝ) * (2 * A₀) ^ m := by positivity
    linarith
  let c₁ : ℝ := ((m : ℝ) * (Real.logb 2 K₀ + 3) + 1) / Real.log 2 +
    (m : ℝ) * ((m : ℝ) * α / Real.log 2)
  have hc₁_pos : 0 < c₁ := by
    have hlogK_nn : 0 ≤ Real.logb 2 K₀ :=
      Real.logb_nonneg (by norm_num) (by linarith)
    dsimp only [c₁]; positivity
  let C : ℝ := ((2 * 3 ^ m : ℕ) : ℝ) ^ z *
    (((k + 1 : ℕ) : ℝ) * c₁ ^ k) ^ (k * (m + 1)) * (1 / Real.log 2 + 1)
  have hC_pos : 0 < C := by
    have h3pos : (0 : ℝ) < ((2 * 3 ^ m : ℕ) : ℝ) := by positivity
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun {X B} hX2 hB1 hB_le ↦ ?_⟩
  intro L
  have hX_pos : 0 < X := by linarith
  have hlogX_ge : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le hlog2_pos hlogX_ge
  have hone_le_ratio : 1 ≤ Real.log X / Real.log 2 := (one_le_div hlog2_pos).mpr hlogX_ge
  -- Upper bound `(L + 1 : ℝ) ≤ c₁ * Real.log X`.
  have harg_le : (m : ℝ) * (Nat.factorial m : ℝ) * (2 * B) ^ m + 2 ≤ K₀ * X ^ (m * α) := by
    have hBm : (2 * B) ^ m ≤ (2 * A₀) ^ m * X ^ (m * α) := by
      calc (2 * B) ^ m
          ≤ (2 * (A₀ * X ^ α)) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
        _ = (2 * A₀) ^ m * (X ^ α) ^ m := by rw [← mul_assoc, mul_pow]
        _ = (2 * A₀) ^ m * X ^ (m * α) := by
            rw [← Real.rpow_natCast (X ^ α) m, ← Real.rpow_mul hX_pos.le, mul_comm α (m : ℝ)]
    have hXpow_ge1 : 1 ≤ X ^ (m * α) := Real.one_le_rpow (by linarith) (by positivity)
    have hfac_nn : 0 ≤ (m : ℝ) * (Nat.factorial m : ℝ) := by positivity
    calc (m : ℝ) * (Nat.factorial m : ℝ) * (2 * B) ^ m + 2
        ≤ (m : ℝ) * (Nat.factorial m : ℝ) * ((2 * A₀) ^ m * X ^ (m * α)) + 2 * X ^ (m * α) := by
          have h1 := mul_le_mul_of_nonneg_left hBm hfac_nn
          linarith
      _ = K₀ * X ^ (m * α) := by dsimp only [K₀]; ring
  have hlogb_le : Real.logb 2 ((m : ℝ) * (Nat.factorial m : ℝ) * (2 * B) ^ m + 2) ≤
      Real.logb 2 K₀ + (m : ℝ) * α * Real.log X / Real.log 2 := by
    have hpos_arg : 0 < (m : ℝ) * (Nat.factorial m : ℝ) * (2 * B) ^ m + 2 := by positivity
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos_arg harg_le
    rw [Real.logb_mul (by linarith) (Real.rpow_pos_of_pos hX_pos _).ne'] at h1
    have hlogpow : Real.logb 2 (X ^ ((m : ℝ) * α)) = (m : ℝ) * α * Real.log X / Real.log 2 := by
      rw [Real.logb, Real.log_rpow hX_pos]
    linarith
  have hceil_le : (Nat.ceil (Real.logb 2 ((m : ℝ) * (Nat.factorial m : ℝ) * (2 * B) ^ m + 2)) : ℝ) ≤
      Real.logb 2 K₀ + (m : ℝ) * α * Real.log X / Real.log 2 + 1 := by
    have hnn : 0 ≤ Real.logb 2 ((m : ℝ) * (Nat.factorial m : ℝ) * (2 * B) ^ m + 2) := by
      refine Real.logb_nonneg (by norm_num) ?_
      have : 0 ≤ (m : ℝ) * (Nat.factorial m : ℝ) * (2 * B) ^ m := by positivity
      linarith
    have hlt := Nat.ceil_lt_add_one hnn
    linarith
  have hL1_le : ((L + 1 : ℕ) : ℝ) ≤ c₁ * Real.log X := by
    have hlogK_nn : 0 ≤ Real.logb 2 K₀ := Real.logb_nonneg (by norm_num) (by linarith)
    have hconst_nn : 0 ≤ (m : ℝ) * (Real.logb 2 K₀ + 3) + 1 := by positivity
    have hconst_le : (m : ℝ) * (Real.logb 2 K₀ + 3) + 1 ≤
        ((m : ℝ) * (Real.logb 2 K₀ + 3) + 1) / Real.log 2 * Real.log X := by
      calc (m : ℝ) * (Real.logb 2 K₀ + 3) + 1
          = ((m : ℝ) * (Real.logb 2 K₀ + 3) + 1) * 1 := (mul_one _).symm
        _ ≤ ((m : ℝ) * (Real.logb 2 K₀ + 3) + 1) * (Real.log X / Real.log 2) :=
            mul_le_mul_of_nonneg_left hone_le_ratio hconst_nn
        _ = ((m : ℝ) * (Real.logb 2 K₀ + 3) + 1) / Real.log 2 * Real.log X := by ring
    have hLcast : ((L + 1 : ℕ) : ℝ) =
        (m : ℝ) * ((Nat.ceil (Real.logb 2 ((m : ℝ) * (Nat.factorial m : ℝ) * (2 * B) ^ m + 2)) : ℝ)
          + 2) + 1 := by
      dsimp only [L]; push_cast; ring
    rw [hLcast]
    have hstep1 : (m : ℝ) *
        ((Nat.ceil (Real.logb 2 ((m : ℝ) * (Nat.factorial m : ℝ) * (2 * B) ^ m + 2)) : ℝ) + 2) + 1 ≤
        ((m : ℝ) * (Real.logb 2 K₀ + 3) + 1) +
          (m : ℝ) * ((m : ℝ) * α * Real.log X / Real.log 2) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have := mul_le_mul_of_nonneg_left (add_le_add_right hceil_le 2) hm_nn
      linarith
    have hc1_expand : c₁ * Real.log X =
        ((m : ℝ) * (Real.logb 2 K₀ + 3) + 1) / Real.log 2 * Real.log X +
          (m : ℝ) * ((m : ℝ) * α * Real.log X / Real.log 2) := by
      dsimp only [c₁]; ring
    linarith
  have h1log_le : 1 + Real.log X ≤ (1 / Real.log 2 + 1) * Real.log X := by
    have : 1 ≤ 1 / Real.log 2 * Real.log X := by
      rw [one_div_mul_eq_div]; exact hone_le_ratio
    linarith
  have hpow_le : ((((k + 1) * (L + 1) ^ k) ^ (k * (m + 1)) : ℕ) : ℝ) ≤
      (((k + 1 : ℕ) : ℝ) * c₁ ^ k) ^ (k * (m + 1)) * (Real.log X) ^ (k ^ 2 * (m + 1)) := by
    have hbase : ((k + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ k ≤
        (((k + 1 : ℕ) : ℝ) * c₁ ^ k) * (Real.log X) ^ k := by
      calc ((k + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ k
          ≤ ((k + 1 : ℕ) : ℝ) * (c₁ * Real.log X) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hL1_le k)
              (Nat.cast_nonneg _)
        _ = (((k + 1 : ℕ) : ℝ) * c₁ ^ k) * (Real.log X) ^ k := by rw [mul_pow]; ring
    have hcast : ((((k + 1) * (L + 1) ^ k) ^ (k * (m + 1)) : ℕ) : ℝ) =
        (((k + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ k) ^ (k * (m + 1)) := by
      push_cast; rfl
    rw [hcast]
    calc (((k + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ k) ^ (k * (m + 1))
        ≤ ((((k + 1 : ℕ) : ℝ) * c₁ ^ k) * (Real.log X) ^ k) ^ (k * (m + 1)) :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = (((k + 1 : ℕ) : ℝ) * c₁ ^ k) ^ (k * (m + 1)) *
            ((Real.log X) ^ k) ^ (k * (m + 1)) := mul_pow _ _ _
      _ = (((k + 1 : ℕ) : ℝ) * c₁ ^ k) ^ (k * (m + 1)) *
            (Real.log X) ^ (k ^ 2 * (m + 1)) := by
          rw [← pow_mul]
          congr 2; ring
  calc ((2 * 3 ^ m : ℕ) : ℝ) ^ z *
        ((((k + 1) * (L + 1) ^ k) ^ (k * (m + 1)) : ℕ) : ℝ) * (1 + Real.log X)
      ≤ ((2 * 3 ^ m : ℕ) : ℝ) ^ z *
          ((((k + 1 : ℕ) : ℝ) * c₁ ^ k) ^ (k * (m + 1)) * (Real.log X) ^ (k ^ 2 * (m + 1))) *
          ((1 / Real.log 2 + 1) * Real.log X) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) h1log_le
          (by linarith) (by positivity)
    _ = C * (Real.log X) ^ (k ^ 2 * (m + 1) + 1) := by
        dsimp only [C]; rw [pow_succ]; ring

/-- **Theorem 2, Part (b)** (`thm:tsklinecenterintegerjkprojectiveclustering`, `main.tex:268-269`):
for fixed ambient dimension `d`, flat dimension `j`, number of flats `k ≥ 1`, exponent `z > 0`, and
coordinate exponent `c ≥ 0`, there exists a constant `C > 0` such that every finite point set
`P ⊂ [-|P|^c, |P|^c]^d ∩ ℤ^d` with `|P| ≥ 2` has total sensitivity at most
`C * (Real.log |P|) ^ (f d j k)`, where `f d j k` depends only on `d`, `j`, and `k`. -/
theorem totalSensitivity_integer_projective_fixedDim :
    ∃ f : ℕ → ℕ → ℕ → ℕ, ∀ (d j k : ℕ) (hk : 1 ≤ k) {z c : ℝ} (hz : 0 < z), 0 ≤ c →
      ∃ C > 0, ∀ (P : Finset (EuclideanSpace ℝ (Fin d))), 2 ≤ P.card →
        (∀ p ∈ P, HasIntCoordsBounded ((P.card : ℝ) ^ c) p) →
        (projectiveClusteringProblem d j k hk z hz).totalSensitivity P ≤
          C * (Real.log (P.card : ℝ)) ^ (f d j k) := by
  refine ⟨fun d _j k ↦ k ^ 2 * (d + 1) + 1, fun d j k hk z c hz hc ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ :=
    edwardsVaradarajan_polylog_bound (k := k) (m := d) (z := z) (A₀ := 1) (α := c) le_rfl hc
  refine ⟨C, hC_pos, fun P hP2 hPint ↦ ?_⟩
  have hP_pos : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP2
  have hB1 : (1 : ℝ) ≤ (P.card : ℝ) ^ c := Real.one_le_rpow (by linarith) hc
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≤ d := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  have hts := multisetTotalSensitivity_projective_of_intSubspace (j := j) hk hz hB1 P.val ⊤
    (fun _ _ ↦ Submodule.mem_top) htop (fun p hp ↦ hPint p hp)
  have hcard_ne : P.card ≠ 0 := by omega
  rw [ShapeFittingProblem.totalSensitivity_eq_multisetTotalSensitivity]
  dsimp only at hts
  simp only [Finset.card_val, hcard_ne, ↓reduceIte] at hts
  exact hts.trans (hC hP_pos hB1 (by rw [one_mul]))

end IntegerSubspaceSensitivity

end

end Papers.arxiv_1209_4893
