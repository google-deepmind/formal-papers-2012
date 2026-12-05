module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, Artur Sahakian, "On the
   convergence of multiple Fourier series of functions of bounded partial generalized
   variation", arXiv:1210.4440v1, https://arxiv.org/abs/1210.4440v1. Original paper copyright (c)
   2012 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Papers.arxiv_1210_4440.Defs
public import Papers.arxiv_1210_4440.DivergenceSpace
public import Papers.arxiv_1210_4440.DivergenceTestFunction
public import Papers.arxiv_1210_4440.FourierDivergence

/-!
# Uniform $PBV_\Lambda$ Norm Bound for Multidimensional Test Functions $f_N$

Building on `DivergenceTestFunction`, this module proves the coordinatewise variation bound and
uniform $PBV_\Lambda$ norm bound (`main.tex`, lines 593–629) for the multidimensional
test-function family `periodicTestFunction`:

* `indexSetVariation_periodicTestFunction_le`: $V^{\{k\}}_\Lambda(f_N) \le 8$ for every
  coordinate $k \in \mathrm{Fin}\, d$ (`main.tex`, lines 593–625).
* `mem_pbvLambda_periodicTestFunction` and `pbvNorm_periodicTestFunction_le`:
  $\|f_N\|_{PBV_\Lambda} \le \lambda_1 + 8 d$ (`main.tex`, lines 626–629).
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset MeasureTheory LambdaVariation MultipleFourier
open scoped ENNReal

/-! ### Part 3: 1D Sine Variation and Finite Rearrangement Cap -/

private theorem disjoint_Ioo_right_lt_left {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (hdisj : Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂)) :
    b₁ ≤ a₂ ∨ b₂ ≤ a₁ := by
  by_contra h
  push Not at h
  obtain ⟨u, hu1, hu2⟩ := exists_between (lt_min (max_lt h1 h.1) (max_lt h.2 h2))
  exact Set.disjoint_left.mp hdisj
    ⟨(le_max_left a₁ a₂).trans_lt hu1, hu2.trans_le (min_le_left b₁ b₂)⟩
    ⟨(le_max_right a₁ a₂).trans_lt hu1, hu2.trans_le (min_le_right b₁ b₂)⟩

private theorem sum_abs_sub_le_of_monotoneOn_Icc {m : ℕ} {a b : Fin m → ℝ}
    (hab : IsTorusIntervalFamily m a b) {lo hi : ℝ} (hlo_hi : lo ≤ hi)
    {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Icc lo hi))
    (S : Finset (Fin m)) (hS : ∀ r ∈ S, lo ≤ a r ∧ b r ≤ hi) :
    (∑ r ∈ S, |g (b r) - g (a r)|) ≤ g hi - g lo := by
  have hfam := (isTorusIntervalFamily_iff).mp hab
  suffices h : ∀ (T : Finset (Fin m)) (lo' hi' : ℝ), lo ≤ lo' → hi' ≤ hi → lo' ≤ hi' →
      (∀ r ∈ T, lo' ≤ a r ∧ b r ≤ hi') →
      (∑ r ∈ T, |g (b r) - g (a r)|) ≤ g hi' - g lo' from
    h S lo hi le_rfl le_rfl hlo_hi hS
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro lo' hi' hlo hhi hle hT
    by_cases hne : T.Nonempty
    · rcases hne with ⟨r₀, hr₀⟩
      let T' : Finset (Fin m) := T.erase r₀
      have hr₀_not : r₀ ∉ T' := Finset.notMem_erase r₀ T
      rw [← Finset.insert_erase hr₀, Finset.sum_insert hr₀_not]
      have hr₀_mem := hT r₀ hr₀
      have hr₀_lt : a r₀ < b r₀ := (hfam.1 r₀).2.1
      let T₁ : Finset (Fin m) := T'.filter fun r ↦ b r ≤ a r₀
      let T₂ : Finset (Fin m) := T' \ T₁
      have hT'_sub : T' ⊆ T₁ ∪ T₂ := fun r hr ↦ by
        by_cases h1 : r ∈ T₁
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, h1⟩)
      have hsum_T' : (∑ r ∈ T', |g (b r) - g (a r)|) ≤
          (∑ r ∈ T₁, |g (b r) - g (a r)|) + (∑ r ∈ T₂, |g (b r) - g (a r)|) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hT'_sub fun _ _ _ ↦ abs_nonneg _).trans_eq
          (Finset.sum_union disjoint_sdiff_self_right)
      have h1 : (∑ r ∈ T₁, |g (b r) - g (a r)|) ≤ g (a r₀) - g lo' :=
        ih T₁ (lt_of_le_of_lt (Finset.filter_subset _ T') (Finset.erase_ssubset hr₀))
          lo' (a r₀) hlo (hr₀_mem.2.trans' hr₀_lt.le |>.trans hhi) hr₀_mem.1 fun r hr ↦ by
            rw [Finset.mem_filter] at hr
            exact ⟨(hT r (Finset.erase_subset r₀ T hr.1)).1, hr.2⟩
      have h2 : (∑ r ∈ T₂, |g (b r) - g (a r)|) ≤ g hi' - g (b r₀) :=
        ih T₂ (lt_of_le_of_lt Finset.sdiff_subset (Finset.erase_ssubset hr₀))
          (b r₀) hi' (hlo.trans (hr₀_mem.1.trans hr₀_lt.le)) hhi hr₀_mem.2 fun r hr ↦ by
            rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hr
            have hrT : r ∈ T := Finset.erase_subset r₀ T hr.1
            rcases disjoint_Ioo_right_lt_left (hfam.1 r).2.1 hr₀_lt
              (hfam.2 (Finset.ne_of_mem_erase hr.1)) with hba | hab'
            · exact absurd hba (hr.2 hr.1)
            · exact ⟨hab', (hT r hrT).2⟩
      have hg_r₀ : 0 ≤ g (b r₀) - g (a r₀) := sub_nonneg.mpr
        (hg ⟨hlo.trans hr₀_mem.1, (hr₀_lt.le.trans hr₀_mem.2).trans hhi⟩
          ⟨hlo.trans (hr₀_mem.1.trans hr₀_lt.le), hr₀_mem.2.trans hhi⟩ hr₀_lt.le)
      rw [abs_of_nonneg hg_r₀]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; simp only [Finset.sum_empty]
      exact sub_nonneg.mpr (hg ⟨hlo, hle.trans hhi⟩ ⟨hlo.trans hle, hhi⟩ hle)

private theorem sum_abs_sub_le_of_antitoneOn_Icc {m : ℕ} {a b : Fin m → ℝ}
    (hab : IsTorusIntervalFamily m a b) {lo hi : ℝ} (hlo_hi : lo ≤ hi)
    {g : ℝ → ℝ} (hg : AntitoneOn g (Set.Icc lo hi))
    (S : Finset (Fin m)) (hS : ∀ r ∈ S, lo ≤ a r ∧ b r ≤ hi) :
    (∑ r ∈ S, |g (b r) - g (a r)|) ≤ g lo - g hi := by
  have h := sum_abs_sub_le_of_monotoneOn_Icc hab hlo_hi
    (fun x hx y hy hxy ↦ neg_le_neg (hg hx hy hxy)) S hS
  have heq : (∑ r ∈ S, |(-g (b r)) - (-g (a r))|) = ∑ r ∈ S, |g (b r) - g (a r)| :=
    Finset.sum_congr rfl fun r _ ↦ by rw [← abs_neg]; congr 1; ring
  rw [heq] at h; linarith

private theorem sum_abs_sin_half_period_le {m : ℕ} {a b : Fin m → ℝ}
    (hab : IsTorusIntervalFamily m a b) (N c : ℕ)
    (S : Finset (Fin m)) (hS : ∀ r ∈ S,
      Real.pi * (c : ℝ) / ((N : ℝ) + 1 / 2) ≤ a r ∧
      b r ≤ Real.pi * ((c : ℝ) + 1) / ((N : ℝ) + 1 / 2)) :
    (∑ r ∈ S,
      |Real.sin (((N : ℝ) + 1 / 2) * b r) - Real.sin (((N : ℝ) + 1 / 2) * a r)|) ≤ 2 := by
  have hfam := (isTorusIntervalFamily_iff).mp hab
  have hpos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  let lo : ℝ := Real.pi * (c : ℝ) / ((N : ℝ) + 1 / 2)
  let mid : ℝ := Real.pi * ((c : ℝ) + 1 / 2) / ((N : ℝ) + 1 / 2)
  let hi : ℝ := Real.pi * ((c : ℝ) + 1) / ((N : ℝ) + 1 / 2)
  have hlo_mid : lo ≤ mid := by dsimp [lo, mid]; gcongr; linarith
  have hmid_hi : mid ≤ hi := by dsimp [mid, hi]; gcongr; linarith
  let g : ℝ → ℝ := fun u ↦ (-1 : ℝ) ^ c * Real.sin (((N : ℝ) + 1 / 2) * u)
  have hg_mono : MonotoneOn g (Set.Icc lo mid) := fun u hu v hv huv ↦ by
    dsimp [g]
    have hθu : (c : ℝ) * Real.pi ≤ ((N : ℝ) + 1 / 2) * u := by
      have := hu.1; dsimp [lo] at this; rw [div_le_iff₀ hpos] at this; linarith
    have hθv : ((N : ℝ) + 1 / 2) * v ≤ (c : ℝ) * Real.pi + Real.pi / 2 := by
      have := hv.2; dsimp [mid] at this; rw [le_div_iff₀ hpos] at this; linarith
    have hθuv : ((N : ℝ) + 1 / 2) * u ≤ ((N : ℝ) + 1 / 2) * v := by gcongr
    have hsin_le : Real.sin (((N : ℝ) + 1 / 2) * u - (c : ℝ) * Real.pi) ≤
        Real.sin (((N : ℝ) + 1 / 2) * v - (c : ℝ) * Real.pi) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    rw [Real.sin_sub_nat_mul_pi, Real.sin_sub_nat_mul_pi] at hsin_le
    simpa [mul_comm] using hsin_le
  have hg_anti : AntitoneOn g (Set.Icc mid hi) := fun u hu v hv huv ↦ by
    dsimp [g]
    have hθu : (c : ℝ) * Real.pi + Real.pi / 2 ≤ ((N : ℝ) + 1 / 2) * u := by
      have := hu.1; dsimp [mid] at this; rw [div_le_iff₀ hpos] at this; linarith
    have hθv : ((N : ℝ) + 1 / 2) * v ≤ (c : ℝ) * Real.pi + Real.pi := by
      have := hv.2; dsimp [hi] at this; rw [le_div_iff₀ hpos] at this; linarith
    have hθuv : ((N : ℝ) + 1 / 2) * u ≤ ((N : ℝ) + 1 / 2) * v := by gcongr
    have hcos_le : Real.cos (((N : ℝ) + 1 / 2) * v - (c : ℝ) * Real.pi - Real.pi / 2) ≤
        Real.cos (((N : ℝ) + 1 / 2) * u - (c : ℝ) * Real.pi - Real.pi / 2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
    have htrig : ∀ w : ℝ, Real.cos (w - (c : ℝ) * Real.pi - Real.pi / 2) =
        (-1 : ℝ) ^ c * Real.sin w :=
          fun w ↦ by rw [Real.cos_sub_pi_div_two, Real.sin_sub_nat_mul_pi]
    rwa [htrig, htrig] at hcos_le
  have hg_eq : ∀ r : Fin m,
      |Real.sin (((N : ℝ) + 1 / 2) * b r) - Real.sin (((N : ℝ) + 1 / 2) * a r)| =
        |g (b r) - g (a r)| := fun r ↦ by
    dsimp [g]; rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  simp_rw [hg_eq]
  have hg_lo : g lo = 0 := by
    dsimp [g, lo]
    rw [show ((N : ℝ) + 1 / 2) * (Real.pi * (c : ℝ) / ((N : ℝ) + 1 / 2)) = (c : ℝ) * Real.pi by
      field_simp [hpos.ne'], Real.sin_nat_mul_pi, mul_zero]
  have hg_hi : g hi = 0 := by
    dsimp [g, hi]
    rw [show ((N : ℝ) + 1 / 2) * (Real.pi * ((c : ℝ) + 1) / ((N : ℝ) + 1 / 2)) =
      (((c + 1 : ℕ) : ℝ) * Real.pi) by push_cast; field_simp [hpos.ne'], Real.sin_nat_mul_pi,
        mul_zero]
  have hg_mid : g mid = 1 := by
    dsimp [g, mid]
    rw [show ((N : ℝ) + 1 / 2) * (Real.pi * ((c : ℝ) + 1 / 2) / ((N : ℝ) + 1 / 2)) =
      Real.pi / 2 + (c : ℝ) * Real.pi by field_simp [hpos.ne']; ring,
      Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
    simpa [mul_one] using (show (-1 : ℝ) ^ c * (-1 : ℝ) ^ c = 1 by rw [← mul_pow]; norm_num)
  by_cases hmid : ∃ r₀ ∈ S, a r₀ < mid ∧ mid < b r₀
  · rcases hmid with ⟨r₀, hr₀, ha₀, hb₀⟩
    let S₁ : Finset (Fin m) := (S.erase r₀).filter fun r ↦ b r ≤ a r₀
    let S₂ : Finset (Fin m) := (S.erase r₀).filter fun r ↦ b r₀ ≤ a r
    have hsub : S ⊆ insert r₀ (S₁ ∪ S₂) := by
      intro r hr
      by_cases hrr₀ : r = r₀
      · subst hrr₀; exact Finset.mem_insert_self r _
      · refine Finset.mem_insert_of_mem ?_
        have hrer : r ∈ S.erase r₀ := Finset.mem_erase.mpr ⟨hrr₀, hr⟩
        rcases disjoint_Ioo_right_lt_left (hfam.1 r).2.1 (hfam.1 r₀).2.1 (hfam.2 hrr₀) with
          hba | hab'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrer, hba⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrer, hab'⟩)
    have hsum1 : (∑ r ∈ S₁, |g (b r) - g (a r)|) ≤ g (a r₀) - g lo := by
      have hg1 : MonotoneOn g (Set.Icc lo (a r₀)) :=
        hg_mono.mono (Set.Icc_subset_Icc_right ha₀.le)
      refine sum_abs_sub_le_of_monotoneOn_Icc hab (hS r₀ hr₀).1 hg1 S₁ fun r hr ↦ ?_
      rw [Finset.mem_filter, Finset.mem_erase] at hr
      exact ⟨(hS r hr.1.2).1, hr.2⟩
    have hsum2 : (∑ r ∈ S₂, |g (b r) - g (a r)|) ≤ g (b r₀) - g hi := by
      have hg2 : AntitoneOn g (Set.Icc (b r₀) hi) :=
        hg_anti.mono (Set.Icc_subset_Icc_left hb₀.le)
      refine sum_abs_sub_le_of_antitoneOn_Icc hab (hS r₀ hr₀).2 hg2 S₂ fun r hr ↦ ?_
      rw [Finset.mem_filter, Finset.mem_erase] at hr
      exact ⟨hr.2, (hS r hr.1.2).2⟩
    have hr₀_term : |g (b r₀) - g (a r₀)| ≤ (g mid - g (a r₀)) + (g mid - g (b r₀)) := by
      have ha_le : g (a r₀) ≤ g mid :=
        hg_mono ⟨(hS r₀ hr₀).1, ha₀.le⟩ ⟨hlo_mid, le_rfl⟩ ha₀.le
      have hb_le : g (b r₀) ≤ g mid :=
        hg_anti ⟨le_rfl, hmid_hi⟩ ⟨hb₀.le, (hS r₀ hr₀).2⟩ hb₀.le
      rcases le_total (g (a r₀)) (g (b r₀)) with hab_g | hba_g
      · rw [abs_of_nonneg (sub_nonneg.mpr hab_g)]; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hba_g)]; linarith
    have hS₁₂_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      rw [Finset.mem_filter] at hr₁ hr₂
      linarith [(hfam.1 r).2.1]
    have hr₀_not_mem : r₀ ∉ S₁ ∪ S₂ := by
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, ne_eq,
        not_true_eq_false, false_and, or_self, not_false_eq_true]
    calc
      ∑ r ∈ S, |g (b r) - g (a r)|
        ≤ ∑ r ∈ insert r₀ (S₁ ∪ S₂), |g (b r) - g (a r)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
      _ = |g (b r₀) - g (a r₀)| + ∑ r ∈ S₁ ∪ S₂, |g (b r) - g (a r)| :=
          Finset.sum_insert hr₀_not_mem
      _ = |g (b r₀) - g (a r₀)| +
            ((∑ r ∈ S₁, |g (b r) - g (a r)|) + (∑ r ∈ S₂, |g (b r) - g (a r)|)) := by
          rw [Finset.sum_union hS₁₂_disj]
      _ ≤ ((g mid - g (a r₀)) + (g mid - g (b r₀))) +
            ((g (a r₀) - g lo) + (g (b r₀) - g hi)) :=
          add_le_add hr₀_term (add_le_add hsum1 hsum2)
      _ = 2 := by rw [hg_mid, hg_lo, hg_hi]; ring
  · push Not at hmid
    let S₁ : Finset (Fin m) := S.filter fun r ↦ b r ≤ mid
    let S₂ : Finset (Fin m) := S \ S₁
    have hsub : S ⊆ S₁ ∪ S₂ := fun r hr ↦ by
      by_cases h1 : r ∈ S₁
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, h1⟩)
    have hsum1 : (∑ r ∈ S₁, |g (b r) - g (a r)|) ≤ g mid - g lo := by
      refine sum_abs_sub_le_of_monotoneOn_Icc hab hlo_mid hg_mono S₁ fun r hr ↦ ?_
      rw [Finset.mem_filter] at hr
      exact ⟨(hS r hr.1).1, hr.2⟩
    have hsum2 : (∑ r ∈ S₂, |g (b r) - g (a r)|) ≤ g mid - g hi := by
      refine sum_abs_sub_le_of_antitoneOn_Icc hab hmid_hi hg_anti S₂ fun r hr ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hr
      have hlt_b : mid < b r := lt_of_not_ge (hr.2 hr.1)
      have ha_ge : mid ≤ a r := by
        by_contra ha_lt
        exact absurd (hmid r hr.1 (lt_of_not_ge ha_lt)) (not_le_of_gt hlt_b)
      exact ⟨ha_ge, (hS r hr.1).2⟩
    have hS₁₂_disj : Disjoint S₁ S₂ := disjoint_sdiff_self_right
    calc
      ∑ r ∈ S, |g (b r) - g (a r)|
        ≤ ∑ r ∈ S₁ ∪ S₂, |g (b r) - g (a r)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
      _ = (∑ r ∈ S₁, |g (b r) - g (a r)|) + (∑ r ∈ S₂, |g (b r) - g (a r)|) :=
          Finset.sum_union hS₁₂_disj
      _ ≤ (g mid - g lo) + (g mid - g hi) := add_le_add hsum1 hsum2
      _ = 2 := by rw [hg_mid, hg_lo, hg_hi]; ring

/-! ### Part 4: Coordinatewise $V^{\{k\}}_\Lambda(f_N) \le 8$ and $PBV_\Lambda$ Norm Bound -/

/-- General finite rearrangement-cap inequality without sorting `u`: if `w : ℕ → ℝ` is antitone
and nonnegative, `0 ≤ u r ≤ A` for all `r : Fin m`, and `∑ r, u r ≤ K * A`, then
`∑ r : Fin m, u r * w r.val ≤ A * ∑ j ∈ Finset.range K, w j`. -/
private theorem sum_mul_le_of_antitone_cap {m K : ℕ} {w : ℕ → ℝ} (hw_anti : Antitone w)
    (hw_nn : ∀ n : ℕ, 0 ≤ w n) {u : Fin m → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hu_nn : ∀ r : Fin m, 0 ≤ u r) (hu_le : ∀ r : Fin m, u r ≤ A)
    (hu_sum : ∑ r : Fin m, u r ≤ (K : ℝ) * A) :
    ∑ r : Fin m, u r * w r.val ≤ A * ∑ j ∈ Finset.range K, w j := by
  have hsum_diff :
      ∑ r : Fin m, u r * (w r.val - w K) ≤
        ∑ r : Fin m, (if r.val < K then A * (w r.val - w K) else 0) :=
    Finset.sum_le_sum fun r _ ↦ by
      split_ifs with hr
      · exact mul_le_mul_of_nonneg_right (hu_le r) (sub_nonneg.mpr (hw_anti hr.le))
      · exact mul_nonpos_of_nonneg_of_nonpos (hu_nn r)
          (sub_nonpos.mpr (hw_anti (Nat.le_of_not_lt hr)))
  have hsum_lhs :
      ∑ r : Fin m, u r * (w r.val - w K) =
        (∑ r : Fin m, u r * w r.val) - (∑ r : Fin m, u r) * w K := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ r.val < K
  have hsum_rhs :
      ∑ r : Fin m, (if r.val < K then A * (w r.val - w K) else 0) ≤
        A * ∑ j ∈ Finset.range K, w j - ((K : ℝ) * A) * w K := by
    rw [← Finset.sum_filter]
    have hsub_sum : ∑ r ∈ S, A * (w r.val - w K) ≤ ∑ j ∈ Finset.range K, A * (w j - w K) :=
      (Finset.sum_image (f := fun j ↦ A * (w j - w K)) (g := Fin.val)
        (fun _ _ _ _ h ↦ Fin.ext h)).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
          fun j hj _ ↦ mul_nonneg hA (sub_nonneg.mpr (hw_anti (Finset.mem_range.mp hj).le)))
    refine hsub_sum.trans_eq ?_
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  have hcap : ((K : ℝ) * A) * w K ≥ (∑ r : Fin m, u r) * w K :=
    mul_le_mul_of_nonneg_right hu_sum (hw_nn K)
  linarith

private theorem sum_range_two_mul_inv_lambda_le {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (K₀ : ℕ) :
    ∑ j ∈ Finset.range (2 * K₀), (1 : ℝ) / Λ (j + 1) ≤
      2 * ∑ j ∈ Finset.range K₀, (1 : ℝ) / Λ (j + 1) := by
  have hΛpos : ∀ n ≥ 1, 0 < Λ n := fun n hn ↦ hΛ.pos hn
  have hΛmono : MonotoneOn Λ (Set.Ici 1) := (isProperLambdaSeq_iff Λ).mp hΛ |>.2.1
  have hsplit : Finset.range (2 * K₀) = Finset.range K₀ ∪ Finset.Ico K₀ (2 * K₀) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range K₀) (Finset.Ico K₀ (2 * K₀)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Ico] at hj2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail :
      ∑ j ∈ Finset.Ico K₀ (2 * K₀), (1 : ℝ) / Λ (j + 1) ≤
        ∑ j ∈ Finset.range K₀, (1 : ℝ) / Λ (j + 1) := by
    have himg : Finset.Ico K₀ (2 * K₀) = (Finset.range K₀).image (fun j ↦ K₀ + j) := by
      ext y
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hy
        exact ⟨y - K₀, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hΛ_le : Λ (j + 1) ≤ Λ (K₀ + j + 1) :=
      hΛmono (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    exact one_div_le_one_div_of_le (hΛpos _ (by omega)) hΛ_le
  linarith

private theorem exists_active_bounds_coord_lt {d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ : 1 < δ) (N : ℕ)
    (x : Fin d → ℝ) (k : Fin d) (hk : k.val + 1 ≠ d)
    (hex : ∃ idx : Fin d → ℕ, idx ∈ testIndexSet d δ N ∧
      ∀ s : Fin d, s ≠ k → boxCoordIndex N (x s) = idx s) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧
      (∀ idx : Fin d → ℕ, (idx ∈ testIndexSet d δ N ∧
        ∀ s : Fin d, s ≠ k → boxCoordIndex N (x s) = idx s) →
        lastCoord idx = j₀ ∧ j₀ < idx k ∧ idx k < j₀ + testM δ j₀) := by
  rcases hex with ⟨idx₀, hidx₀, hother₀⟩
  have hd1 : 1 ≤ d := by omega
  let j₀ : ℕ := lastCoord idx₀
  have hj₀_ge : 1 ≤ j₀ := (mem_testIndexSet_bounds hd1 hδ hidx₀).1
  refine ⟨j₀, hj₀_ge, fun idx ⟨hidx, hother⟩ ↦ ?_⟩
  have hd_last_ne : (⟨d - 1, Nat.sub_lt hd1 zero_lt_one⟩ : Fin d) ≠ k := by
    intro heq
    apply hk
    have hval : (⟨d - 1, Nat.sub_lt hd1 zero_lt_one⟩ : Fin d).val = k.val := congrArg Fin.val heq
    dsimp at hval
    omega
  have hlast_eq : lastCoord idx = j₀ := by
    dsimp only [j₀]
    have hd0 : 0 < d := by omega
    rw [lastCoord_def, lastCoord_def]
    simp only [hd0, ↓reduceDIte]
    have h1 := hother ⟨d - 1, Nat.sub_lt hd1 zero_lt_one⟩ hd_last_ne
    have h2 := hother₀ ⟨d - 1, Nat.sub_lt hd1 zero_lt_one⟩ hd_last_ne
    exact h1.symm.trans h2
  rw [testIndexSet_def, Finset.mem_biUnion] at hidx
  rcases hidx with ⟨j, _, hjFib⟩
  have hlast_j : lastCoord idx = j := lastCoord_of_mem_testIndexFiber hd1 hjFib
  have hj_eq : j = j₀ := hlast_j.symm.trans hlast_eq
  subst hj_eq
  have hmem_fib := (mem_testIndexFiber_iff.mp hjFib).2 k hk
  exact ⟨hlast_eq, hmem_fib.1, hmem_fib.2⟩

private theorem exists_active_bounds_coord_last {d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (N : ℕ)
    (x : Fin d → ℝ) (k : Fin d) (hk : k.val + 1 = d)
    (hex : ∃ idx : Fin d → ℕ, idx ∈ testIndexSet d δ N ∧
      ∀ s : Fin d, s ≠ k → boxCoordIndex N (x s) = idx s) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧
      (∀ idx : Fin d → ℕ, (idx ∈ testIndexSet d δ N ∧
        ∀ s : Fin d, s ≠ k → boxCoordIndex N (x s) = idx s) →
        lastCoord idx = idx k ∧ j₀ ≤ idx k ∧ idx k < j₀ + testM δ j₀) := by
  have hd1 : 1 ≤ d := by omega
  have h0_ne : (⟨0, hd1⟩ : Fin d) ≠ k := by
    intro heq
    have hval : (⟨0, hd1⟩ : Fin d).val = k.val := congrArg Fin.val heq
    dsimp at hval
    omega
  let c₀ : ℕ := boxCoordIndex N (x ⟨0, hd1⟩)
  let S : Finset ℕ := (Finset.Icc 1 (testNDelta δ N)).filter fun j ↦ j < c₀ ∧ c₀ < j + testM δ j
  have hS_ne : S.Nonempty := by
    rcases hex with ⟨idx₀, hidx₀, hother₀⟩
    rw [testIndexSet_def, Finset.mem_biUnion] at hidx₀
    rcases hidx₀ with ⟨j, hjIcc, hjFib⟩
    have hc₀ : c₀ = idx₀ ⟨0, hd1⟩ := hother₀ ⟨0, hd1⟩ h0_ne
    have h0_fib := (mem_testIndexFiber_iff.mp hjFib).2 ⟨0, hd1⟩ (by dsimp; omega)
    refine ⟨j, Finset.mem_filter.mpr ⟨hjIcc, ?_⟩⟩
    rw [hc₀]
    exact h0_fib
  let j₀ : ℕ := S.min' hS_ne
  have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hS_ne
  rw [Finset.mem_filter, Finset.mem_Icc] at hj₀_mem
  refine ⟨j₀, hj₀_mem.1.1, fun idx ⟨hidx, hother⟩ ↦ ?_⟩
  rw [testIndexSet_def, Finset.mem_biUnion] at hidx
  rcases hidx with ⟨j, hjIcc, hjFib⟩
  have hlast_j : lastCoord idx = j := lastCoord_of_mem_testIndexFiber hd1 hjFib
  have hk_j : idx k = j := (mem_testIndexFiber_iff.mp hjFib).1 k hk
  have hc₀_eq : idx ⟨0, hd1⟩ = c₀ := (hother ⟨0, hd1⟩ h0_ne).symm
  have h0_fib := (mem_testIndexFiber_iff.mp hjFib).2 ⟨0, hd1⟩ (by dsimp; omega)
  rw [hc₀_eq] at h0_fib
  have hj_mem_S : j ∈ S := Finset.mem_filter.mpr ⟨hjIcc, h0_fib.1, h0_fib.2⟩
  have hj₀_le_j : j₀ ≤ j := Finset.min'_le S j hj_mem_S
  have hj_lt : j < j₀ + testM δ j₀ := by
    calc
      j < c₀ := h0_fib.1
      _ < j₀ + testM δ j₀ := hj₀_mem.2.2
  rw [hlast_j, hk_j]
  exact ⟨rfl, hj₀_le_j, hj_lt⟩

private theorem sum_range_inv_lambda_eq_inv_testWeight (Λ : ℕ → ℝ) (δ : ℝ) (j₀ : ℕ) :
    ∑ j ∈ Finset.range (testM δ j₀), (1 : ℝ) / Λ (j + 1) = (testWeight Λ δ j₀)⁻¹ := by
  rw [testWeight_def, inv_inv]
  have himg : Finset.Icc 1 (testM δ j₀) = (Finset.range (testM δ j₀)).image (fun j ↦ j + 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨j, _, rfl⟩; omega
  rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]

private theorem sameBox_variation_le {d mk : ℕ} (hd1 : 1 ≤ d)
    {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ)
    {x : Fin d → ℝ} (k : Fin d) {ak bk : Fin mk → ℝ} (habk : IsTorusIntervalFamily mk ak bk)
    (ha_mem : ∀ r : Fin mk, Function.update x k (ak r) ∈ torusCube d)
    (hb_mem : ∀ r : Fin mk, Function.update x k (bk r) ∈ torusCube d)
    {j₀ base : ℕ} (hj₀_ge : 1 ≤ j₀)
    (hspec : ∀ idx : Fin d → ℕ, (idx ∈ testIndexSet d δ N ∧
      ∀ s : Fin d, s ≠ k → boxCoordIndex N (x s) = idx s) →
      testWeight Λ δ (lastCoord idx) ≤ testWeight Λ δ j₀ ∧
      base ≤ idx k ∧ idx k < base + testM δ j₀) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin mk ↦ ∃ idx,
        activeBoxAt δ N (Function.update x k (ak r)) = some idx ∧
        activeBoxAt δ N (Function.update x k (bk r)) = some idx),
      |periodicTestFunction Λ δ N (Function.update x k (bk r)) -
          periodicTestFunction Λ δ N (Function.update x k (ak r))| / Λ (r.val + 1)) ≤ 4 := by
  have hΛpos : ∀ n ≥ 1, 0 < Λ n := fun n hn ↦ hΛ.pos hn
  have hΛmono : MonotoneOn Λ (Set.Ici 1) := (isProperLambdaSeq_iff Λ).mp hΛ |>.2.1
  have hfamk := (isTorusIntervalFamily_iff).mp habk
  have hw_j₀_pos : 0 < testWeight Λ δ j₀ := testWeight_pos (by linarith) hΛpos hj₀_ge
  let SameBox := Finset.univ.filter (fun r : Fin mk ↦ ∃ idx,
    activeBoxAt δ N (Function.update x k (ak r)) = some idx ∧
    activeBoxAt δ N (Function.update x k (bk r)) = some idx)
  let u : Fin mk → ℝ := fun r ↦ if r ∈ SameBox then
    |Real.sin (((N : ℝ) + 1 / 2) * bk r) - Real.sin (((N : ℝ) + 1 / 2) * ak r)| else 0
  have hu_nn : ∀ r : Fin mk, 0 ≤ u r := fun r ↦ by dsimp [u]; split_ifs <;> positivity
  have hu_le : ∀ r : Fin mk, u r ≤ 2 := fun r ↦ by
    dsimp [u]; split_ifs
    · have h1 := Real.abs_sin_le_one (((N : ℝ) + 1 / 2) * bk r)
      have h2 := Real.abs_sin_le_one (((N : ℝ) + 1 / 2) * ak r)
      exact (abs_sub _ _).trans (by linarith)
    · norm_num
  have hSame_c : ∀ r ∈ SameBox, ∃ c ∈ Finset.Ico base (base + testM δ j₀),
      Real.pi * (c : ℝ) / ((N : ℝ) + 1 / 2) ≤ ak r ∧
      bk r ≤ Real.pi * ((c : ℝ) + 1) / ((N : ℝ) + 1 / 2) := fun r hr ↦ by
    rcases (Finset.mem_filter.mp hr).2 with ⟨idx, hA, hB⟩
    have hA' := (activeBoxAt_update_eq_some_iff N x k (ak r) idx).mp hA
    have hB' := (activeBoxAt_update_eq_some_iff N x k (bk r) idx).mp hB
    have hs := hspec idx ⟨hA'.1, hA'.2.1⟩
    have ha_sub := (mem_testSubInterval_iff_boxCoordIndex (hfamk.1 r).1).mpr hA'.2.2
    have hb_sub := (mem_testSubInterval_iff_boxCoordIndex
      ((hfamk.1 r).1.trans (hfamk.1 r).2.1.le)).mpr hB'.2.2
    rw [testSubInterval_def, Set.mem_Ico] at ha_sub hb_sub
    exact ⟨idx k, Finset.mem_Ico.mpr ⟨hs.2.1, hs.2.2⟩, ha_sub.1, hb_sub.2.le⟩
  have hu_sum : ∑ r : Fin mk, u r ≤ ((2 * testM δ j₀ : ℕ) : ℝ) * 2 := by
    have hu_split : ∑ r : Fin mk, u r = ∑ r ∈ SameBox,
        |Real.sin (((N : ℝ) + 1 / 2) * bk r) - Real.sin (((N : ℝ) + 1 / 2) * ak r)| := by
      dsimp [u]; rw [← Finset.sum_filter]; congr 1; ext r; simp
    rw [hu_split]
    let filtC : ℕ → Finset (Fin mk) := fun c ↦ SameBox.filter fun r ↦
      Real.pi * (c : ℝ) / ((N : ℝ) + 1 / 2) ≤ ak r ∧
      bk r ≤ Real.pi * ((c : ℝ) + 1) / ((N : ℝ) + 1 / 2)
    have hcov : SameBox ⊆ (Finset.Ico base (base + testM δ j₀)).biUnion filtC := fun r hr ↦ by
      rcases hSame_c r hr with ⟨c, hc, hb⟩
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hr, hb⟩⟩
    have hbiU_le : ∀ (T : Finset ℕ) (f : Fin mk → ℝ), (∀ r, 0 ≤ f r) →
        ∑ r ∈ T.biUnion filtC, f r ≤ ∑ c ∈ T, ∑ r ∈ filtC c, f r := fun T f hf ↦ by
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | @insert c T hc ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hc]
        have hun : ∑ r ∈ filtC c ∪ T.biUnion filtC, f r ≤
            ∑ r ∈ filtC c, f r + ∑ r ∈ T.biUnion filtC, f r := by
          have hsub : filtC c ∪ T.biUnion filtC ⊆ filtC c ∪ (T.biUnion filtC \ filtC c) :=
            fun r hr ↦ by
              rcases Finset.mem_union.mp hr with h1 | h2
              · exact Finset.mem_union_left _ h1
              · by_cases h1 : r ∈ filtC c
                · exact Finset.mem_union_left _ h1
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h2, h1⟩)
          calc ∑ r ∈ filtC c ∪ T.biUnion filtC, f r
              ≤ ∑ r ∈ filtC c ∪ (T.biUnion filtC \ filtC c), f r :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf _
            _ = ∑ r ∈ filtC c, f r + ∑ r ∈ T.biUnion filtC \ filtC c, f r :=
                Finset.sum_union disjoint_sdiff_self_right
            _ ≤ ∑ r ∈ filtC c, f r + ∑ r ∈ T.biUnion filtC, f r :=
                add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
                  Finset.sdiff_subset fun _ _ _ ↦ hf _) _
        exact hun.trans (add_le_add_right ih _)
    calc ∑ r ∈ SameBox, |Real.sin (((N : ℝ) + 1 / 2) * bk r) - Real.sin (((N : ℝ) + 1 / 2) * ak r)|
        ≤ ∑ r ∈ (Finset.Ico base (base + testM δ j₀)).biUnion filtC,
            |Real.sin (((N : ℝ) + 1 / 2) * bk r) - Real.sin (((N : ℝ) + 1 / 2) * ak r)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ abs_nonneg _
      _ ≤ ∑ c ∈ Finset.Ico base (base + testM δ j₀), ∑ r ∈ filtC c,
            |Real.sin (((N : ℝ) + 1 / 2) * bk r) - Real.sin (((N : ℝ) + 1 / 2) * ak r)| :=
          hbiU_le _ _ (fun _ ↦ abs_nonneg _)
      _ ≤ ∑ _c ∈ Finset.Ico base (base + testM δ j₀), (2 : ℝ) :=
          Finset.sum_le_sum fun c _ ↦ sum_abs_sin_half_period_le habk N c (filtC c)
            fun r hr ↦ (Finset.mem_filter.mp hr).2
      _ = ((testM δ j₀ : ℕ) : ℝ) * 2 := by
          simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
      _ ≤ ((2 * testM δ j₀ : ℕ) : ℝ) * 2 := by gcongr; omega
  have hSame_term :
      (∑ r ∈ SameBox,
        |periodicTestFunction Λ δ N (Function.update x k (bk r)) -
            periodicTestFunction Λ δ N (Function.update x k (ak r))| / Λ (r.val + 1)) ≤
      testWeight Λ δ j₀ * ∑ r : Fin mk, u r * ((1 : ℝ) / Λ (r.val + 1)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun r hr ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ)
        fun r _ _ ↦ mul_nonneg hw_j₀_pos.le
          (mul_nonneg (hu_nn r) (one_div_nonneg.mpr (hΛpos _ (Nat.succ_pos _)).le)))
    rcases (Finset.mem_filter.mp hr).2 with ⟨idx, hA, hB⟩
    have hA' := (activeBoxAt_update_eq_some_iff N x k (ak r) idx).mp hA
    have hs := hspec idx ⟨hA'.1, hA'.2.1⟩
    have hdiff := abs_diff_box_le_of_same_box hd1 hΛ hδ N k (ha_mem r) (hb_mem r) hA hB
    have hur : u r = |Real.sin (((N : ℝ) + 1 / 2) * bk r) -
        Real.sin (((N : ℝ) + 1 / 2) * ak r)| := by dsimp [u]; simp [hr]
    have hΛr_pos : 0 < Λ (r.val + 1) := hΛpos _ (Nat.succ_pos _)
    rw [div_eq_mul_one_div, hur, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hdiff.trans (mul_le_mul_of_nonneg_right hs.1 (abs_nonneg _))) (by positivity)
  have hw_anti : Antitone (fun n : ℕ ↦ (1 : ℝ) / Λ (n + 1)) := fun m n hmn ↦
    one_div_le_one_div_of_le (hΛpos _ (Nat.succ_pos m))
      (hΛmono (Set.mem_Ici.mpr (Nat.succ_pos m)) (Set.mem_Ici.mpr (Nat.succ_pos n))
        (Nat.succ_le_succ hmn))
  have hcap := sum_mul_le_of_antitone_cap hw_anti
    (fun n ↦ one_div_nonneg.mpr (hΛpos _ (Nat.succ_pos n)).le)
    (by norm_num : (0 : ℝ) ≤ 2) hu_nn hu_le hu_sum
  calc ∑ r ∈ SameBox,
        |periodicTestFunction Λ δ N (Function.update x k (bk r)) -
            periodicTestFunction Λ δ N (Function.update x k (ak r))| / Λ (r.val + 1)
      ≤ testWeight Λ δ j₀ * ∑ r : Fin mk, u r * ((1 : ℝ) / Λ (r.val + 1)) := hSame_term
    _ ≤ testWeight Λ δ j₀ * (2 * ∑ j ∈ Finset.range (2 * testM δ j₀), (1 : ℝ) / Λ (j + 1)) :=
        mul_le_mul_of_nonneg_left hcap hw_j₀_pos.le
    _ ≤ testWeight Λ δ j₀ * (2 * (2 * ∑ j ∈ Finset.range (testM δ j₀), (1 : ℝ) / Λ (j + 1))) := by
        gcongr; exact sum_range_two_mul_inv_lambda_le hΛ (testM δ j₀)
    _ = testWeight Λ δ j₀ * (4 * (testWeight Λ δ j₀)⁻¹) := by
        rw [sum_range_inv_lambda_eq_inv_testWeight]; ring
    _ = 4 := by field_simp [hw_j₀_pos.ne']

private theorem cross_variation_le {d mk : ℕ} (hd1 : 1 ≤ d)
    {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ)
    {x : Fin d → ℝ} (k : Fin d) {ak bk : Fin mk → ℝ} (habk : IsTorusIntervalFamily mk ak bk)
    (ha_mem : ∀ r : Fin mk, Function.update x k (ak r) ∈ torusCube d)
    (hb_mem : ∀ r : Fin mk, Function.update x k (bk r) ∈ torusCube d)
    {j₀ base : ℕ} (hj₀_ge : 1 ≤ j₀)
    (hspec : ∀ idx : Fin d → ℕ, (idx ∈ testIndexSet d δ N ∧
      ∀ s : Fin d, s ≠ k → boxCoordIndex N (x s) = idx s) →
      testWeight Λ δ (lastCoord idx) ≤ testWeight Λ δ j₀ ∧
      base ≤ idx k ∧ idx k < base + testM δ j₀) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin mk ↦
        activeBoxAt δ N (Function.update x k (ak r)) ≠
        activeBoxAt δ N (Function.update x k (bk r))),
      |periodicTestFunction Λ δ N (Function.update x k (bk r)) -
          periodicTestFunction Λ δ N (Function.update x k (ak r))| / Λ (r.val + 1)) ≤ 4 := by
  have hΛpos : ∀ n ≥ 1, 0 < Λ n := fun n hn ↦ hΛ.pos hn
  have hΛmono : MonotoneOn Λ (Set.Ici 1) := (isProperLambdaSeq_iff Λ).mp hΛ |>.2.1
  have hfamk := (isTorusIntervalFamily_iff).mp habk
  have hw_j₀_pos : 0 < testWeight Λ δ j₀ := testWeight_pos (by linarith) hΛpos hj₀_ge
  let actA : Fin mk → Option (Fin d → ℕ) := fun r ↦ activeBoxAt δ N (Function.update x k (ak r))
  let actB : Fin mk → Option (Fin d → ℕ) := fun r ↦ activeBoxAt δ N (Function.update x k (bk r))
  let Cross : Finset (Fin mk) := Finset.univ.filter fun r ↦ actA r ≠ actB r
  let u : Fin mk → ℝ := fun r ↦ if r ∈ Cross then
    (if (actA r).isSome then (1 : ℝ) else 0) + (if (actB r).isSome then (1 : ℝ) else 0) else 0
  have hu_nn : ∀ r : Fin mk, 0 ≤ u r := fun r ↦ by dsimp [u]; split_ifs <;> norm_num
  have hu_le : ∀ r : Fin mk, u r ≤ 2 := fun r ↦ by dsimp [u]; split_ifs <;> norm_num
  have hCross_term :
      (∑ r ∈ Cross,
        |periodicTestFunction Λ δ N (Function.update x k (bk r)) -
            periodicTestFunction Λ δ N (Function.update x k (ak r))| / Λ (r.val + 1)) ≤
      testWeight Λ δ j₀ * ∑ r : Fin mk, u r * ((1 : ℝ) / Λ (r.val + 1)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun r hr ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ)
        fun r _ _ ↦ mul_nonneg hw_j₀_pos.le
          (mul_nonneg (hu_nn r) (one_div_nonneg.mpr (hΛpos _ (Nat.succ_pos _)).le)))
    have hval_A : |periodicTestFunction Λ δ N (Function.update x k (ak r))| ≤
        testWeight Λ δ j₀ * (if (actA r).isSome then (1 : ℝ) else 0) := by
      cases hA : actA r with
      | none =>
        rw [periodicTestFunction_eq_zero_of_activeBoxAt_none hd1 Λ hδ N (ha_mem r) hA]; simp
      | some idxA =>
        have hA' := (activeBoxAt_update_eq_some_iff N x k (ak r) idxA).mp hA
        have hs := hspec idxA ⟨hA'.1, hA'.2.1⟩
        have hle := abs_periodicTestFunction_le_weight_of_mem_box hd1 hΛ hδ N hA'.1
          ((mem_testBox_iff_activeBoxAt (ha_mem r) idxA).mpr hA).2
        simpa using hle.trans hs.1
    have hval_B : |periodicTestFunction Λ δ N (Function.update x k (bk r))| ≤
        testWeight Λ δ j₀ * (if (actB r).isSome then (1 : ℝ) else 0) := by
      cases hB : actB r with
      | none =>
        rw [periodicTestFunction_eq_zero_of_activeBoxAt_none hd1 Λ hδ N (hb_mem r) hB]; simp
      | some idxB =>
        have hB' := (activeBoxAt_update_eq_some_iff N x k (bk r) idxB).mp hB
        have hs := hspec idxB ⟨hB'.1, hB'.2.1⟩
        have hle := abs_periodicTestFunction_le_weight_of_mem_box hd1 hΛ hδ N hB'.1
          ((mem_testBox_iff_activeBoxAt (hb_mem r) idxB).mpr hB).2
        simpa using hle.trans hs.1
    have hur : u r = (if (actA r).isSome then (1 : ℝ) else 0) +
        (if (actB r).isSome then (1 : ℝ) else 0) := by dsimp [u]; simp [hr]
    have habs_diff : |periodicTestFunction Λ δ N (Function.update x k (bk r)) -
        periodicTestFunction Λ δ N (Function.update x k (ak r))| ≤ testWeight Λ δ j₀ * u r := by
      calc |periodicTestFunction Λ δ N (Function.update x k (bk r)) -
              periodicTestFunction Λ δ N (Function.update x k (ak r))|
          ≤ |periodicTestFunction Λ δ N (Function.update x k (bk r))| +
              |periodicTestFunction Λ δ N (Function.update x k (ak r))| := abs_sub _ _
        _ ≤ testWeight Λ δ j₀ * (if (actB r).isSome then (1 : ℝ) else 0) +
              testWeight Λ δ j₀ * (if (actA r).isSome then (1 : ℝ) else 0) :=
            add_le_add hval_B hval_A
        _ = testWeight Λ δ j₀ * u r := by rw [hur]; ring
    have hΛr_pos : 0 < Λ (r.val + 1) := hΛpos _ (Nat.succ_pos _)
    rw [div_eq_mul_one_div, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right habs_diff (by positivity)
  let CrossA : Finset (Fin mk) := Cross.filter fun r ↦ (actA r).isSome
  let CrossB : Finset (Fin mk) := Cross.filter fun r ↦ (actB r).isSome
  have hCrossA_card : CrossA.card ≤ testM δ j₀ := by
    have hinj : ∀ r₁ ∈ CrossA, ∀ r₂ ∈ CrossA,
        boxCoordIndex N (ak r₁) = boxCoordIndex N (ak r₂) → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ heq; by_contra hne
      rw [Finset.mem_filter, Finset.mem_filter] at hr₁ hr₂
      rcases Option.isSome_iff_exists.mp hr₁.2 with ⟨idx₁, hA₁⟩
      rcases Option.isSome_iff_exists.mp hr₂.2 with ⟨idx₂, hA₂⟩
      have hA₁' := (activeBoxAt_update_eq_some_iff N x k (ak r₁) idx₁).mp hA₁
      have hA₂' := (activeBoxAt_update_eq_some_iff N x k (ak r₂) idx₂).mp hA₂
      let c : ℕ := boxCoordIndex N (ak r₁)
      have ha₁_sub := (mem_testSubInterval_iff_boxCoordIndex (N := N) (k := c)
        (hfamk.1 r₁).1).mpr rfl
      have ha₂_sub := (mem_testSubInterval_iff_boxCoordIndex (N := N) (k := c)
        (hfamk.1 r₂).1).mpr heq.symm
      have hb₁_not : bk r₁ ∉ testSubInterval N c := fun hb₁_sub ↦ by
        have hb₁_idx := ((mem_testSubInterval_iff_boxCoordIndex
          ((hfamk.1 r₁).1.trans (hfamk.1 r₁).2.1.le)).mp hb₁_sub).trans hA₁'.2.2
        exact hr₁.1.2 (hA₁.trans ((activeBoxAt_update_eq_some_iff N x k (bk r₁) idx₁).mpr
          ⟨hA₁'.1, hA₁'.2.1, hb₁_idx⟩).symm)
      have hb₂_not : bk r₂ ∉ testSubInterval N c := fun hb₂_sub ↦ by
        have hb₂_idx : boxCoordIndex N (bk r₂) = idx₂ k :=
          ((mem_testSubInterval_iff_boxCoordIndex
            ((hfamk.1 r₂).1.trans (hfamk.1 r₂).2.1.le)).mp hb₂_sub).trans
            (heq.trans hA₂'.2.2)
        exact hr₂.1.2 (hA₂.trans ((activeBoxAt_update_eq_some_iff N x k (bk r₂) idx₂).mpr
          ⟨hA₂'.1, hA₂'.2.1, hb₂_idx⟩).symm)
      rw [testSubInterval_def, Set.mem_Ico] at ha₁_sub ha₂_sub hb₁_not hb₂_not
      have hR₁ : Real.pi * ((c : ℝ) + 1) / ((N : ℝ) + 1 / 2) ≤ bk r₁ := by
        by_contra hlt; exact hb₁_not ⟨ha₁_sub.1.trans (hfamk.1 r₁).2.1.le, lt_of_not_ge hlt⟩
      have hR₂ : Real.pi * ((c : ℝ) + 1) / ((N : ℝ) + 1 / 2) ≤ bk r₂ := by
        by_contra hlt; exact hb₂_not ⟨ha₂_sub.1.trans (hfamk.1 r₂).2.1.le, lt_of_not_ge hlt⟩
      obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt ha₁_sub.2 ha₂_sub.2)
      have ha₁_lt_max : ak r₁ ≤ max (ak r₁) (ak r₂) := le_max_left (ak r₁) (ak r₂)
      have ha₂_lt_max : ak r₂ ≤ max (ak r₁) (ak r₂) := le_max_right (ak r₁) (ak r₂)
      exact Set.disjoint_left.mp (hfamk.2 hne)
        ⟨by linarith [ha₁_sub.1], hu2.trans_le hR₁⟩
        ⟨by linarith [ha₂_sub.1], hu2.trans_le hR₂⟩
    have himg : CrossA.image (fun r ↦ boxCoordIndex N (ak r)) ⊆
        Finset.Ico base (base + testM δ j₀) := fun c hc ↦ by
      rw [Finset.mem_image] at hc; rcases hc with ⟨r, hr, rfl⟩
      rw [Finset.mem_filter] at hr
      rcases Option.isSome_iff_exists.mp hr.2 with ⟨idx, hA⟩
      have hA' := (activeBoxAt_update_eq_some_iff N x k (ak r) idx).mp hA
      have hs := hspec idx ⟨hA'.1, hA'.2.1⟩
      rw [hA'.2.2, Finset.mem_Ico]; exact ⟨hs.2.1, hs.2.2⟩
    calc CrossA.card = (CrossA.image (fun r ↦ boxCoordIndex N (ak r))).card :=
          (Finset.card_image_of_injOn (fun r₁ hr₁ r₂ hr₂ h ↦ hinj r₁ hr₁ r₂ hr₂ h)).symm
      _ ≤ (Finset.Ico base (base + testM δ j₀)).card := Finset.card_le_card himg
      _ = testM δ j₀ := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  have hCrossB_card : CrossB.card ≤ testM δ j₀ := by
    have hinj : ∀ r₁ ∈ CrossB, ∀ r₂ ∈ CrossB,
        boxCoordIndex N (bk r₁) = boxCoordIndex N (bk r₂) → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ heq; by_contra hne
      rw [Finset.mem_filter, Finset.mem_filter] at hr₁ hr₂
      rcases Option.isSome_iff_exists.mp hr₁.2 with ⟨idx₁, hB₁⟩
      rcases Option.isSome_iff_exists.mp hr₂.2 with ⟨idx₂, hB₂⟩
      have hB₁' := (activeBoxAt_update_eq_some_iff N x k (bk r₁) idx₁).mp hB₁
      have hB₂' := (activeBoxAt_update_eq_some_iff N x k (bk r₂) idx₂).mp hB₂
      let c : ℕ := boxCoordIndex N (bk r₁)
      have hb₁_sub := (mem_testSubInterval_iff_boxCoordIndex (N := N) (k := c)
        ((hfamk.1 r₁).1.trans (hfamk.1 r₁).2.1.le)).mpr rfl
      have hb₂_sub := (mem_testSubInterval_iff_boxCoordIndex (N := N) (k := c)
        ((hfamk.1 r₂).1.trans (hfamk.1 r₂).2.1.le)).mpr heq.symm
      have ha₁_not : ak r₁ ∉ testSubInterval N c := fun ha₁_sub ↦ by
        have ha₁_idx := ((mem_testSubInterval_iff_boxCoordIndex (hfamk.1 r₁).1).mp ha₁_sub).trans
          hB₁'.2.2
        exact hr₁.1.2 (((activeBoxAt_update_eq_some_iff N x k (ak r₁) idx₁).mpr
          ⟨hB₁'.1, hB₁'.2.1, ha₁_idx⟩).trans hB₁.symm)
      have ha₂_not : ak r₂ ∉ testSubInterval N c := fun ha₂_sub ↦ by
        have ha₂_idx : boxCoordIndex N (ak r₂) = idx₂ k :=
          ((mem_testSubInterval_iff_boxCoordIndex (hfamk.1 r₂).1).mp ha₂_sub).trans
            (heq.trans hB₂'.2.2)
        exact hr₂.1.2 (((activeBoxAt_update_eq_some_iff N x k (ak r₂) idx₂).mpr
          ⟨hB₂'.1, hB₂'.2.1, ha₂_idx⟩).trans hB₂.symm)
      rw [testSubInterval_def, Set.mem_Ico] at hb₁_sub hb₂_sub ha₁_not ha₂_not
      have hL₁ : ak r₁ < Real.pi * (c : ℝ) / ((N : ℝ) + 1 / 2) := by
        by_contra hge; exact ha₁_not ⟨le_of_not_gt hge, (hfamk.1 r₁).2.1.trans hb₁_sub.2⟩
      have hL₂ : ak r₂ < Real.pi * (c : ℝ) / ((N : ℝ) + 1 / 2) := by
        by_contra hge; exact ha₂_not ⟨le_of_not_gt hge, (hfamk.1 r₂).2.1.trans hb₂_sub.2⟩
      obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hL₁ hL₂)
      exact Set.disjoint_left.mp (hfamk.2 hne)
        ⟨(le_max_left _ _).trans_lt hu1, hu2.trans_le hb₁_sub.1⟩
        ⟨(le_max_right _ _).trans_lt hu1, hu2.trans_le hb₂_sub.1⟩
    have himg : CrossB.image (fun r ↦ boxCoordIndex N (bk r)) ⊆
        Finset.Ico base (base + testM δ j₀) := fun c hc ↦ by
      rw [Finset.mem_image] at hc; rcases hc with ⟨r, hr, rfl⟩
      rw [Finset.mem_filter] at hr
      rcases Option.isSome_iff_exists.mp hr.2 with ⟨idx, hB⟩
      have hB' := (activeBoxAt_update_eq_some_iff N x k (bk r) idx).mp hB
      have hs := hspec idx ⟨hB'.1, hB'.2.1⟩
      rw [hB'.2.2, Finset.mem_Ico]; exact ⟨hs.2.1, hs.2.2⟩
    calc CrossB.card = (CrossB.image (fun r ↦ boxCoordIndex N (bk r))).card :=
          (Finset.card_image_of_injOn (fun r₁ hr₁ r₂ hr₂ h ↦ hinj r₁ hr₁ r₂ hr₂ h)).symm
      _ ≤ (Finset.Ico base (base + testM δ j₀)).card := Finset.card_le_card himg
      _ = testM δ j₀ := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  have hu_sum : ∑ r : Fin mk, u r ≤ ((testM δ j₀ : ℕ) : ℝ) * 2 := by
    have hu_pt : ∀ r : Fin mk, u r =
        (if r ∈ CrossA then (1 : ℝ) else 0) + (if r ∈ CrossB then (1 : ℝ) else 0) := fun r ↦ by
      dsimp [u, CrossA, CrossB]
      by_cases hr : r ∈ Cross <;> by_cases hA : (actA r).isSome <;>
        by_cases hB : (actB r).isSome <;> simp [hr, hA, hB]
    have hu_eq : ∑ r : Fin mk, u r = (CrossA.card : ℝ) + (CrossB.card : ℝ) := by
      simp_rw [hu_pt, Finset.sum_add_distrib]; simp
    rw [hu_eq]
    have hA_real : (CrossA.card : ℝ) ≤ (testM δ j₀ : ℝ) := by exact_mod_cast hCrossA_card
    have hB_real : (CrossB.card : ℝ) ≤ (testM δ j₀ : ℝ) := by exact_mod_cast hCrossB_card
    linarith
  have hw_anti : Antitone (fun n : ℕ ↦ (1 : ℝ) / Λ (n + 1)) := fun m n hmn ↦
    one_div_le_one_div_of_le (hΛpos _ (Nat.succ_pos m))
      (hΛmono (Set.mem_Ici.mpr (Nat.succ_pos m)) (Set.mem_Ici.mpr (Nat.succ_pos n))
        (Nat.succ_le_succ hmn))
  have hcap := sum_mul_le_of_antitone_cap hw_anti
    (fun n ↦ one_div_nonneg.mpr (hΛpos _ (Nat.succ_pos n)).le)
    (by norm_num : (0 : ℝ) ≤ 2) hu_nn hu_le hu_sum
  calc ∑ r ∈ Cross,
        |periodicTestFunction Λ δ N (Function.update x k (bk r)) -
            periodicTestFunction Λ δ N (Function.update x k (ak r))| / Λ (r.val + 1)
      ≤ testWeight Λ δ j₀ * ∑ r : Fin mk, u r * ((1 : ℝ) / Λ (r.val + 1)) := hCross_term
    _ ≤ testWeight Λ δ j₀ * (2 * ∑ j ∈ Finset.range (testM δ j₀), (1 : ℝ) / Λ (j + 1)) :=
        mul_le_mul_of_nonneg_left hcap hw_j₀_pos.le
    _ = testWeight Λ δ j₀ * (2 * (testWeight Λ δ j₀)⁻¹) := by
        rw [sum_range_inv_lambda_eq_inv_testWeight]
    _ = 2 := by field_simp [hw_j₀_pos.ne']
    _ ≤ 4 := by norm_num

private theorem sliceVariation_periodicTestFunction_le {d : ℕ} (hd : 2 ≤ d)
    {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ)
    (k : Fin d) {x : Fin d → ℝ} (hx : x ∈ torusCube d) :
    LambdaVariation.sliceVariation (fun _ ↦ Λ) {k} (periodicTestFunction (d := d) Λ δ N) x ≤
      ENNReal.ofReal 8 := by
  have hd1 : 1 ≤ d := by omega
  have hΛpos : ∀ n ≥ 1, 0 < Λ n := fun n hn ↦ hΛ.pos hn
  rw [LambdaVariation.sliceVariation_def]
  refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
  rw [LambdaVariation.variationFiniteSum_def]
  let mk : ℕ := m k; let ak : Fin mk → ℝ := a k; let bk : Fin mk → ℝ := b k
  have habk : IsTorusIntervalFamily mk ak bk := hab k
  have hfamk := (isTorusIntervalFamily_iff).mp habk
  let emb : Fin mk → (Fin d → ℕ) := fun r j ↦ if j = k then r.val else 0
  have hemb_inj : Function.Injective emb := fun r₁ r₂ h ↦
    Fin.ext (by simpa [emb] using congrFun h k)
  have hbox_eq : LambdaVariation.boxIndexFinset ({k} : Finset (Fin d)) m =
      Finset.univ.image emb := by
    ext g; simp only [mem_boxIndexFinset_iff, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨g k, h1 k rfl⟩, ?_⟩
      ext j
      by_cases hjk : j = k <;> simp [emb, hjk, h2]
    · rintro ⟨r, rfl⟩
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · subst hj
        have h : emb r j = r.val := by dsimp [emb]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        rw [h]; exact r.isLt
      · simp [emb, hj]
  rw [hbox_eq, Finset.sum_image (fun r₁ _ r₂ _ h ↦ hemb_inj h)]
  have hterm_eq : ∀ r : Fin mk,
      ENNReal.ofReal (|mixedDiff (periodicTestFunction Λ δ N) {k}
          (selectEndpoint a (emb r)) (selectEndpoint b (emb r)) x| /
        ∏ j ∈ ({k} : Finset (Fin d)), |Λ (emb r j + 1)|) =
      ENNReal.ofReal (|periodicTestFunction Λ δ N (Function.update x k (bk r)) -
          periodicTestFunction Λ δ N (Function.update x k (ak r))| / Λ (r.val + 1)) := fun r ↦ by
    have hprod_den : ∏ j ∈ ({k} : Finset (Fin d)), |Λ (emb r j + 1)| = Λ (r.val + 1) := by
      rw [Finset.prod_singleton]; simp only [emb, ↓reduceIte]
      exact abs_of_pos (hΛpos (r.val + 1) (Nat.succ_pos r.val))
    have hlt_k : emb r k < m k := by
      change (if k = k then r.val else 0) < m k
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact r.isLt
    have ha_sel : LambdaVariation.selectEndpoint a (emb r) k = ak r := by
      rw [LambdaVariation.selectEndpoint_apply_of_lt a (emb r) hlt_k]
      congr 1; exact Fin.ext (ite_eq_left_iff.mpr (fun h ↦ absurd rfl h))
    have hb_sel : LambdaVariation.selectEndpoint b (emb r) k = bk r := by
      rw [LambdaVariation.selectEndpoint_apply_of_lt b (emb r) hlt_k]
      congr 1; exact Fin.ext (ite_eq_left_iff.mpr (fun h ↦ absurd rfl h))
    have hmixed : mixedDiff (periodicTestFunction Λ δ N) {k}
        (selectEndpoint a (emb r)) (selectEndpoint b (emb r)) x =
        periodicTestFunction Λ δ N (Function.update x k (bk r)) -
          periodicTestFunction Λ δ N (Function.update x k (ak r)) := by
      change LambdaVariation.mixedDiff (periodicTestFunction Λ δ N) {k}
        (LambdaVariation.selectEndpoint a (emb r)) (LambdaVariation.selectEndpoint b (emb r)) x = _
      rw [LambdaVariation.mixedDiff_singleton, ha_sel, hb_sel]
    rw [hprod_den, hmixed]
  simp_rw [hterm_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦
    div_nonneg (abs_nonneg _) (hΛpos (r.val + 1) (Nat.succ_pos r.val)).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmem_cube : ∀ u : ℝ, 0 ≤ u → u ≤ 2 * Real.pi → Function.update x k u ∈ torusCube d :=
    fun u hu0 hu2pi ↦ (mem_torusCube_iff).mpr fun s ↦ by
      by_cases hsk : s = k
      · subst hsk; rw [Function.update_self]; exact ⟨hu0, hu2pi⟩
      · rw [Function.update_of_ne hsk]; exact (mem_torusCube_iff.mp hx) s
  have ha_mem : ∀ r : Fin mk, Function.update x k (ak r) ∈ torusCube d := fun r ↦
    hmem_cube (ak r) (hfamk.1 r).1 ((hfamk.1 r).2.1.le.trans (hfamk.1 r).2.2)
  have hb_mem : ∀ r : Fin mk, Function.update x k (bk r) ∈ torusCube d := fun r ↦
    hmem_cube (bk r) ((hfamk.1 r).1.trans (hfamk.1 r).2.1.le) (hfamk.1 r).2.2
  by_cases hex : ∃ idx : Fin d → ℕ, idx ∈ testIndexSet d δ N ∧
      ∀ s : Fin d, s ≠ k → boxCoordIndex N (x s) = idx s
  · have hsplit_main : ∃ (j₀ : ℕ) (base : ℕ), 1 ≤ j₀ ∧
        (∀ idx : Fin d → ℕ, (idx ∈ testIndexSet d δ N ∧
          ∀ s : Fin d, s ≠ k → boxCoordIndex N (x s) = idx s) →
          testWeight Λ δ (lastCoord idx) ≤ testWeight Λ δ j₀ ∧
          base ≤ idx k ∧ idx k < base + testM δ j₀) := by
      by_cases hk_last : k.val + 1 = d
      · rcases exists_active_bounds_coord_last hd N x k hk_last hex with ⟨j₀, hj₀, hspec⟩
        refine ⟨j₀, j₀, hj₀, fun idx hidx ↦ ?_⟩
        rcases hspec idx hidx with ⟨hlast, hlo, hhi⟩; rw [hlast]
        exact ⟨testWeight_anti (by linarith) hΛpos hj₀ hlo, hlo, hhi⟩
      · rcases exists_active_bounds_coord_lt hd hδ N x k hk_last hex with ⟨j₀, hj₀, hspec⟩
        refine ⟨j₀, j₀ + 1, hj₀, fun idx hidx ↦ ?_⟩
        rcases hspec idx hidx with ⟨hlast, hlo, hhi⟩; rw [hlast]
        exact ⟨le_rfl, hlo, by omega⟩
    rcases hsplit_main with ⟨j₀, base, hj₀_ge, hspec⟩
    let actA : Fin mk → Option (Fin d → ℕ) := fun r ↦ activeBoxAt δ N (Function.update x k (ak r))
    let actB : Fin mk → Option (Fin d → ℕ) := fun r ↦ activeBoxAt δ N (Function.update x k (bk r))
    let SameBox : Finset (Fin mk) := Finset.univ.filter fun r ↦
      ∃ idx, actA r = some idx ∧ actB r = some idx
    let Cross : Finset (Fin mk) := Finset.univ.filter fun r ↦ actA r ≠ actB r
    have hdisj_SC : Disjoint SameBox Cross := Finset.disjoint_left.mpr fun r hrS hrC ↦ by
      rw [Finset.mem_filter] at hrS hrC; rcases hrS.2 with ⟨idx, hA,
        hB⟩; exact hrC.2 (hA.trans hB.symm)
    let NZ : Finset (Fin mk) := Finset.univ.filter fun r ↦
      |periodicTestFunction Λ δ N (Function.update x k (bk r)) -
          periodicTestFunction Λ δ N (Function.update x k (ak r))| / Λ (r.val + 1) ≠ 0
    have hsum_split :
        (∑ r : Fin mk, |periodicTestFunction Λ δ N (Function.update x k (bk r)) -
            periodicTestFunction Λ δ N (Function.update x k (ak r))| / Λ (r.val + 1)) ≤
        (∑ r ∈ SameBox, |periodicTestFunction Λ δ N (Function.update x k (bk r)) -
            periodicTestFunction Λ δ N (Function.update x k (ak r))| / Λ (r.val + 1)) +
        (∑ r ∈ Cross, |periodicTestFunction Λ δ N (Function.update x k (bk r)) -
            periodicTestFunction Λ δ N (Function.update x k (ak r))| / Λ (r.val + 1)) := by
      have hNZ_eq :
          (∑ r : Fin mk, |periodicTestFunction Λ δ N (Function.update x k (bk r)) -
              periodicTestFunction Λ δ N (Function.update x k (ak r))| / Λ (r.val + 1)) =
          ∑ r ∈ NZ, |periodicTestFunction Λ δ N (Function.update x k (bk r)) -
              periodicTestFunction Λ δ N (Function.update x k (ak r))| / Λ (r.val + 1) := by
        rw [Finset.sum_filter_ne_zero]
      rw [hNZ_eq]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun r hrNZ ↦ ?_)
        fun r _ _ ↦ div_nonneg (abs_nonneg _) (hΛpos _ (Nat.succ_pos _)).le).trans_eq
        (Finset.sum_union hdisj_SC)
      have hne0 : |periodicTestFunction Λ δ N (Function.update x k (bk r)) -
          periodicTestFunction Λ δ N (Function.update x k (ak r))| / Λ (r.val + 1) ≠ 0 :=
        (Finset.mem_filter.mp hrNZ).2
      by_cases hAB : actA r = actB r
      · cases hA : actA r with
        | none =>
          exfalso
          apply hne0
          rw [periodicTestFunction_eq_zero_of_activeBoxAt_none hd1 Λ hδ N (ha_mem r) hA,
            periodicTestFunction_eq_zero_of_activeBoxAt_none hd1 Λ hδ N (hb_mem r)
              (hAB.symm.trans hA), sub_self, abs_zero, zero_div]
        | some idx =>
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ r, idx, hA, hAB.symm.trans hA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hAB⟩)
    have hSame := sameBox_variation_le hd1 hΛ hδ N k habk ha_mem hb_mem hj₀_ge hspec
    have hCross := cross_variation_le hd1 hΛ hδ N k habk ha_mem hb_mem hj₀_ge hspec
    linarith
  · have hzero : ∀ r : Fin mk,
        periodicTestFunction Λ δ N (Function.update x k (bk r)) -
          periodicTestFunction Λ δ N (Function.update x k (ak r)) = 0 := fun r ↦ by
      have hA_none : activeBoxAt δ N (Function.update x k (ak r)) = none := by
        by_contra hne; obtain ⟨idx, hidx⟩ := Option.ne_none_iff_exists'.mp hne
        have h' := (activeBoxAt_update_eq_some_iff N x k (ak r) idx).mp hidx
        exact hex ⟨idx, h'.1, h'.2.1⟩
      have hB_none : activeBoxAt δ N (Function.update x k (bk r)) = none := by
        by_contra hne; obtain ⟨idx, hidx⟩ := Option.ne_none_iff_exists'.mp hne
        have h' := (activeBoxAt_update_eq_some_iff N x k (bk r) idx).mp hidx
        exact hex ⟨idx, h'.1, h'.2.1⟩
      rw [periodicTestFunction_eq_zero_of_activeBoxAt_none hd1 Λ hδ N (hb_mem r) hB_none,
        periodicTestFunction_eq_zero_of_activeBoxAt_none hd1 Λ hδ N (ha_mem r) hA_none, sub_zero]
    simp_rw [hzero, abs_zero, zero_div, Finset.sum_const_zero]; norm_num

/-- Uniform coordinatewise variation bound $V^{\{k\}}_\Lambda(f_N) \le 8$
(`main.tex`, lines 593–625). -/
theorem indexSetVariation_periodicTestFunction_le {d : ℕ} (hd : 2 ≤ d)
    {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ) (k : Fin d) :
    LambdaVariation.indexSetVariation (fun _ ↦ Λ) {k} (periodicTestFunction (d := d) Λ δ N) ≤
      ENNReal.ofReal 8 :=
  (LambdaVariation.indexSetVariation_def _ _ _).trans_le
    (iSup₂_le fun _ hx ↦ sliceVariation_periodicTestFunction_le hd hΛ hδ N k hx)

/-- Membership of the test function $f_N$ in $PBV_\Lambda(T^d)$ (`main.tex`, line 626). -/
theorem mem_pbvLambda_periodicTestFunction {d : ℕ} (hd : 2 ≤ d)
    {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ) :
    periodicTestFunction (d := d) Λ δ N ∈ PBVLambda d Λ :=
  (mem_pbvLambda_iff_forall (d := d) (Λ := Λ)).mpr fun k ↦
    (indexSetVariation_periodicTestFunction_le hd hΛ hδ N k).trans_lt ENNReal.ofReal_lt_top

/-- Uniform $PBV_\Lambda$ norm bound $\|f_N\|_{PBV_\Lambda} \le \lambda_1 + 8 d$
(`main.tex`, lines 626–629). -/
theorem pbvNorm_periodicTestFunction_le {d : ℕ} (hd : 2 ≤ d)
    {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ) :
    pbvNorm Λ (periodicTestFunction (d := d) Λ δ N) ≤ Λ 1 + (d : ℝ) * 8 := by
  have hd1 : 1 ≤ d := by omega
  change MultipleFourier.pbvNorm Λ (periodicTestFunction (d := d) Λ δ N) ≤ Λ 1 + (d : ℝ) * 8
  rw [MultipleFourier.pbvNorm_def]
  have hsup : MultipleFourier.supNormTorus (periodicTestFunction (d := d) Λ δ N) ≤ Λ 1 :=
    supNormTorus_periodicTestFunction_le hd1 hΛ hδ N
  have hvar_enn : LambdaVariation.partialVariationIso d Λ (periodicTestFunction (d := d) Λ δ N) ≤
      ENNReal.ofReal ((d : ℝ) * 8) := by
    rw [LambdaVariation.partialVariationIso_def, LambdaVariation.partialVariation_def]
    calc ∑ k : Fin d, LambdaVariation.indexSetVariation (fun _ ↦ Λ) {k}
          (periodicTestFunction (d := d) Λ δ N)
        ≤ ∑ _k : Fin d, ENNReal.ofReal 8 :=
          Finset.sum_le_sum fun k _ ↦ indexSetVariation_periodicTestFunction_le hd hΛ hδ N k
      _ = ENNReal.ofReal ((d : ℝ) * 8) := by
          simp [ENNReal.ofReal_mul (Nat.cast_nonneg d)]
  have hvar : (LambdaVariation.partialVariationIso d Λ
      (periodicTestFunction (d := d) Λ δ N)).toReal ≤ (d : ℝ) * 8 := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hvar_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at hle
  linarith

end Papers.arxiv_1210_4440

end
end
