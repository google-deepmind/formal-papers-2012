module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Branko Sari\', "Cauchy's residue theorem
   for a class of real valued functions", arXiv:1203.2322, https://arxiv.org/abs/1203.2322, DOI:
   https://doi.org/10.1007/s10587-010-0068-5. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Cauchy's residue theorem for a class of real valued functions
Authors: Branko Sarić
Source: https://arxiv.org/abs/1203.2322 (arXiv:1203.2322v1, 2012-03-11;
  Czechoslovak Mathematical Journal, 2010, Vol. 60, No. 4, pp. 1043–1048,
  DOI: 10.1007/s10587-010-0068-5)
Copyright © 2012 Branko Sarić.
License: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
  https://creativecommons.org/licenses/by/3.0/
  (legal code: https://creativecommons.org/licenses/by/3.0/legalcode).
Disclaimer of warranties: Provided as-is without warranties of any kind
  (see CC BY 3.0 Section 5).
Modifications: This Lean 4 formalization is an AI-generated adapted work
  derived from the source preprint.
Non-endorsement: The original author does not endorse this adaptation.
-/

public import Papers.arxiv_1203_2322.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Main Theorems for the Total Kurzweil–Henstock Integral

Formalizes Lemma 1 (Equation (5)), Theorem 1 (Equations (3)–(4)), the $R = 0$ negligible-variation
remark, and Equations (6)–(7) of Branko Sarić, *Cauchy's residue theorem for a class of real
valued functions* (`arXiv:1203.2322v1`).

## Main declarations

- `Papers.arxiv_1203_2322.hasHenstockIntervalIntegral_sub_of_hasTotalKHIntegralWith`: Lemma 1
  and Eq. (5) in sharp form sharing the interval function $\Phi$ between Definition 1 and
  Definition 2.
- `Papers.arxiv_1203_2322.hasTotalKHIntegralWith_extDeriv`,
  `Papers.arxiv_1203_2322.hasTotalKHIntegral_extDeriv`: Theorem 1 and Eq. (3) under the sharp
  closedness hypothesis `IsClosed E` (with `a ∉ E`, `b ∉ E`), handling constant `extFun F E`
  via a nontrivial auxiliary interval function vanishing on sufficiently fine partitions.
- `Papers.arxiv_1203_2322.extFun_sub_eq_of_isBasicallySummable`: Theorem 1 and Eq. (4) combining
  Theorem 1 (Eq. (3)) with Lemma 1 when `assocIntervalFun (extFun F E)` is basically summable
  on `E`.
- `Papers.arxiv_1203_2322.hasHenstockIntervalIntegral_extDeriv_of_isBasicallySummable_zero`: the
  negligible-variation ($R = 0$) consequence (`main.tex` L329–331).
- `Papers.arxiv_1203_2322.isBasicallySummable_extFun_iff`: under `IsClosed E` with `a ∉ E` and
  `b ∉ E`, basic summability on `E` of `assocIntervalFun (extFun F E)` is equivalent to basic
  summability on `E` of `assocIntervalFun F`.
- `Papers.arxiv_1203_2322.extFun_sub_eq_of_isStraddlingBSResidual`,
  `Papers.arxiv_1203_2322.extFun_sub_eq_residual_of_deriv_eq_zero`: Equations (6) and (7)
  expressing $F(b) - F(a)$ as the Kurzweil–Henstock integral plus the basic sum of residues of `F`
  on `E`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1203.2322v1`):
- Theorem 1 & Equations `\eqref{3}`–`\eqref{4}` (`L206-L224`, proof `L286-L327`):
  `hasTotalKHIntegralWith_extDeriv`, `hasTotalKHIntegral_extDeriv`,
  `extFun_sub_eq_of_isBasicallySummable`.
- Lemma 1 & Equation `\eqref{5}` (`L228-L238`, proof `L240-L282`):
  `hasHenstockIntervalIntegral_sub_of_hasTotalKHIntegralWith`.
- Negligible-variation remark (`L329-L331`):
  `hasHenstockIntervalIntegral_extDeriv_of_isBasicallySummable_zero`.
- Equations `\eqref{6}`–`\eqref{7}` (`L369-L379`):
  `extFun_sub_eq_of_isStraddlingBSResidual`, `extFun_sub_eq_residual_of_deriv_eq_zero`
  (via `isBasicallySummable_extFun_iff`).
-/

public section

noncomputable section

open Set Filter Metric Finset
open scoped Topology NNReal BoxIntegral

namespace Papers.arxiv_1203_2322

open BoxIntegral TauCeti.BoxIntegral

/-! ### Auxiliary nontrivial box function vanishing on fine partitions -/

private def zeroTotalBoxFun (a b : ℝ) (J : Box (Fin 1)) : ℝ :=
  if J.upper 0 - J.lower 0 = b - a then 1 else 0

private lemma zeroTotalBoxFun_nontrivial {a b : ℝ} (hab : a < b) :
    ∃ J : Box (Fin 1), J ≤ intervalBox a b hab ∧ zeroTotalBoxFun a b J ≠ 0 :=
  ⟨intervalBox a b hab, le_rfl, by simp [zeroTotalBoxFun]⟩

private lemma zeroTotalBoxFun_eq_zero_of_subordinate {a b : ℝ} (hab : a < b)
    {π : TaggedPrepartition (intervalBox a b hab)}
    (hsub : π.IsSubordinate (fun _ ↦ ⟨(b - a) / 3, div_pos (sub_pos.mpr hab) (by norm_num)⟩))
    {J : Box (Fin 1)} (hJ : J ∈ π) :
    zeroTotalBoxFun a b J = 0 := by
  have hmem := hsub J hJ
  have hlo : J.lower ∈ closedBall (π.tag J) ((b - a) / 3) := hmem J.lower_mem_Icc
  have hup : J.upper ∈ closedBall (π.tag J) ((b - a) / 3) := hmem J.upper_mem_Icc
  have hdist : dist (J.lower 0) (J.upper 0) ≤ 2 * ((b - a) / 3) := by
    have h1 : dist (J.lower 0) (π.tag J 0) ≤ (b - a) / 3 :=
      (dist_le_pi_dist J.lower (π.tag J) 0).trans (Metric.mem_closedBall.mp hlo)
    have h2 : dist (J.upper 0) (π.tag J 0) ≤ (b - a) / 3 :=
      (dist_le_pi_dist J.upper (π.tag J) 0).trans (Metric.mem_closedBall.mp hup)
    linarith [dist_triangle_right (J.lower 0) (J.upper 0) (π.tag J 0)]
  have hlen : J.upper 0 - J.lower 0 < b - a := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (J.lower_lt_upper 0)), neg_sub] at hdist
    linarith
  simp [zeroTotalBoxFun, hlen.ne]

/-! ### Lemma 1 and Equation (5) -/

/-- Sharp total-to-ordinary Kurzweil–Henstock integration bridge sharing the witnessing interval
function `Φ`: if `f` has total Kurzweil–Henstock integral `Im` on `[a, b]` with respect to `Φ`
and exceptional set `E`, and `Φ` is basically summable to `Re` on `E`, then `f` is
Kurzweil–Henstock integrable on `[a, b]` to `Im - Re`. -/
theorem hasHenstockIntervalIntegral_sub_of_hasTotalKHIntegralWith
    {f : ℝ → ℝ} {Φ : Box (Fin 1) → ℝ} {a b : ℝ} (hab : a < b) {E : Set ℝ} {Im Re : ℝ}
    (hf : HasTotalKHIntegralWith f Φ hab E Im)
    (hΦ : IsBasicallySummable Φ hab E Re) :
    HasHenstockIntervalIntegral f a b (Im - Re) := by
  rw [hasHenstockIntervalIntegral_iff_riemannSum hab]
  rw [hasTotalKHIntegralWith_def] at hf
  rw [isBasicallySummable_def] at hΦ
  intro ε hε
  obtain ⟨r₁, hr₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨r₂, hr₂⟩ := hΦ (ε / 2) (half_pos hε)
  let r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ) := fun x ↦ min (r₁ x) (r₂ x)
  refine ⟨r, fun π hπ hπp ↦ ?_⟩
  have hπ₁ : IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r₁ π :=
    hπ.mono _ le_rfl le_rfl fun x _ ↦ min_le_left _ _
  have hπ₂ : IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r₂ π :=
    hπ.mono _ le_rfl le_rfl fun x _ ↦ min_le_right _ _
  obtain ⟨hdiff, hsum⟩ := hr₁ π hπ₁ hπp
  have hbs := hr₂ π hπ₂ hπp
  have hsplit : intervalSum Φ (restrictTags π E) + intervalSum Φ (restrictTags π (Icc a b \ E)) =
      Im := by
    rw [intervalSum_restrictTags_add_sdiff Φ (hπ.isHenstock rfl) E, hsum]
  have hid : riemannSum f π - (Im - Re) =
      (riemannSum f π - intervalSum Φ (restrictTags π (Icc a b \ E))) -
        (intervalSum Φ (restrictTags π E) - Re) := by
    linarith
  rw [hid]
  exact (abs_sub _ _).trans_lt (by linarith)

/-! ### Theorem 1 and Equations (3)–(4) -/

/-- Fundamental theorem for the total Kurzweil–Henstock integral with explicit witnessing box
function `assocIntervalFun (extFun F E)`: if `E` is closed with `a ∉ E`, `b ∉ E`, and `F` is
differentiable on `[a, b] \ E` with derivative `f`, then `extDeriv f E` has total
Kurzweil–Henstock integral `F b - F a` with respect to `assocIntervalFun (extFun F E)`. -/
theorem hasTotalKHIntegralWith_extDeriv
    {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b) {E : Set ℝ}
    (hE_closed : IsClosed E) (haE : a ∉ E) (hbE : b ∉ E)
    (hf : ∀ x ∈ Icc a b \ E, HasDerivWithinAt F (f x) (Icc a b \ E) x) :
    HasTotalKHIntegralWith (extDeriv f E) (assocIntervalFun (extFun F E)) hab E (F b - F a) := by
  classical
  rw [hasTotalKHIntegralWith_def]
  intro ε hε
  set η : ℝ := ε / (b - a)
  have hη : 0 < η := div_pos hε (sub_pos.mpr hab)
  have hgauge_notMem : ∀ x : ℝ, x ∈ Icc a b \ E →
      ∃ δ : ℝ, 0 < δ ∧
        (∀ y, dist y x ≤ δ → y ∉ E) ∧
        ∀ y ∈ Icc a b \ E, dist y x ≤ δ →
          |F y - F x - f x * (y - x)| ≤ (η / 2) * |y - x| := by
    intro x hx
    obtain ⟨δ₁, hδ₁, hcompl⟩ :=
      Metric.isOpen_iff.mp hE_closed.isOpen_compl x hx.2
    have hsub : ∀ᶠ y in 𝓝[Icc a b \ E] x,
        |F y - F x - f x * (y - x)| ≤ (η / 2) * |y - x| := by
      have ht : ∀ᶠ y in 𝓝[Icc a b \ E] x,
          ‖y - x‖⁻¹ * ‖F y - F x - (y - x) • f x‖ < η / 2 := by
        have hlim := hasDerivWithinAt_iff_tendsto.mp (hf x hx)
        rw [Metric.tendsto_nhds] at hlim
        exact (hlim (η / 2) (half_pos hη)).mono fun y hy ↦ by
          simpa [dist_zero_right] using hy
      filter_upwards [ht] with y hy
      by_cases hyx : y = x
      · simp [hyx]
      · have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
        have hnorm : ‖F y - F x - (y - x) • f x‖ = |F y - F x - f x * (y - x)| := by
          simp [smul_eq_mul, mul_comm, Real.norm_eq_abs]
        rw [hnorm, Real.norm_eq_abs, inv_mul_lt_iff₀ hpos] at hy
        linarith [mul_comm (η / 2) |y - x|]
    rw [eventually_nhdsWithin_iff] at hsub
    obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.mp hsub
    refine ⟨min (δ₁ / 2) (δ₂ / 2), lt_min (half_pos hδ₁) (half_pos hδ₂), ?_, ?_⟩
    · intro y hy
      exact hcompl ((hy.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁))
    · intro y hyS hy
      exact hball ((hy.trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂)) hyS
  choose δ hδ_pos hδ_notE hδ_diff using fun x (hx : x ∈ Icc a b \ E) ↦ hgauge_notMem x hx
  let r : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ) := fun x ↦
    if hx : x 0 ∈ Icc a b \ E then ⟨δ (x 0) hx, hδ_pos (x 0) hx⟩ else ⟨1, zero_lt_one⟩
  refine ⟨r, fun π hπ hπp ↦ ?_⟩
  have hH : π.IsHenstock := hπ.isHenstock rfl
  have hS : π.IsSubordinate r := hπ.isSubordinate
  constructor
  · rw [riemannSum_extDeriv_eq_restrictTags_compl f E π,
      ← restrictTags_sdiff_eq_compl hH E,
      riemannSum_eq_sum, intervalSum_def, restrictTags_boxes]
    simp only [tag_restrictTags]
    rw [← Finset.sum_sub_distrib]
    have hbox_bound : ∀ J ∈ π.boxes.filter (fun J ↦ π.tag J 0 ∈ Icc a b \ E),
        |f (π.tag J 0) * (J.upper 0 - J.lower 0) -
          assocIntervalFun (extFun F E) J| ≤ (η / 2) * (J.upper 0 - J.lower 0) := by
      intro J hJ
      rw [Finset.mem_filter] at hJ
      rcases hJ with ⟨hJmem, hx⟩
      set x : ℝ := π.tag J 0
      have hr_eq : (r (π.tag J) : ℝ) = δ x hx := by
        change ((if hx' : x ∈ Icc a b \ E then (⟨δ x hx', hδ_pos x hx'⟩ : Set.Ioi (0 : ℝ))
          else ⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ)) : ℝ) = δ x hx
        rw [dite_eq_left hx]
      have hlo_ball : dist (J.lower 0) x ≤ δ x hx := by
        have h1 := Metric.mem_closedBall.mp (hS J hJmem J.lower_mem_Icc)
        rw [hr_eq] at h1
        exact (dist_le_pi_dist J.lower (π.tag J) 0).trans h1
      have hup_ball : dist (J.upper 0) x ≤ δ x hx := by
        have h1 := Metric.mem_closedBall.mp (hS J hJmem J.upper_mem_Icc)
        rw [hr_eq] at h1
        exact (dist_le_pi_dist J.upper (π.tag J) 0).trans h1
      have hJle : J ≤ intervalBox a b hab := π.le_of_mem' J hJmem
      have hlo_Icc : J.lower 0 ∈ Icc a b :=
        mem_Icc_intervalBox.mp (Box.le_iff_Icc.mp hJle J.lower_mem_Icc)
      have hup_Icc : J.upper 0 ∈ Icc a b :=
        mem_Icc_intervalBox.mp (Box.le_iff_Icc.mp hJle J.upper_mem_Icc)
      have hlo_notE : J.lower 0 ∉ E := hδ_notE x hx (J.lower 0) hlo_ball
      have hup_notE : J.upper 0 ∉ E := hδ_notE x hx (J.upper 0) hup_ball
      have hassoc : assocIntervalFun (extFun F E) J = F (J.upper 0) - F (J.lower 0) := by
        simp [assocIntervalFun_apply, hup_notE, hlo_notE]
      rw [hassoc]
      have htag_Icc : J.lower 0 ≤ x ∧ x ≤ J.upper 0 := by
        have htagJ : π.tag J ∈ Box.Icc J := hH J hJmem
        exact ⟨htagJ.1 0, htagJ.2 0⟩
      have hlo_err := hδ_diff x hx (J.lower 0) ⟨hlo_Icc, hlo_notE⟩ hlo_ball
      have hup_err := hδ_diff x hx (J.upper 0) ⟨hup_Icc, hup_notE⟩ hup_ball
      rw [abs_of_nonpos (sub_nonpos.mpr htag_Icc.1), neg_sub] at hlo_err
      rw [abs_of_nonneg (sub_nonneg.mpr htag_Icc.2)] at hup_err
      have hsplit_eq : f x * (J.upper 0 - J.lower 0) - (F (J.upper 0) - F (J.lower 0)) =
          -(F (J.upper 0) - F x - f x * (J.upper 0 - x)) +
            (F (J.lower 0) - F x - f x * (J.lower 0 - x)) := by
        ring
      rw [hsplit_eq]
      calc
        |-(F (J.upper 0) - F x - f x * (J.upper 0 - x)) +
            (F (J.lower 0) - F x - f x * (J.lower 0 - x))|
          ≤ |-(F (J.upper 0) - F x - f x * (J.upper 0 - x))| +
            |F (J.lower 0) - F x - f x * (J.lower 0 - x)| := abs_add_le _ _
        _ = |F (J.upper 0) - F x - f x * (J.upper 0 - x)| +
            |F (J.lower 0) - F x - f x * (J.lower 0 - x)| := by rw [abs_neg]
        _ ≤ (η / 2) * (J.upper 0 - x) + (η / 2) * (x - J.lower 0) := add_le_add hup_err hlo_err
        _ = (η / 2) * (J.upper 0 - J.lower 0) := by ring
    have hlen_sum : ∑ J ∈ π.boxes.filter (fun J ↦ π.tag J 0 ∈ Icc a b \ E),
        (J.upper 0 - J.lower 0) ≤ b - a := by
      calc
        ∑ J ∈ π.boxes.filter (fun J ↦ π.tag J 0 ∈ Icc a b \ E), (J.upper 0 - J.lower 0)
          ≤ ∑ J ∈ π.boxes, (J.upper 0 - J.lower 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun J _ _ ↦ sub_nonneg.mpr (J.lower_le_upper 0)
        _ = b - a := by
            simpa only [intervalSum_def, assocIntervalFun_apply, id_eq] using
              intervalSum_assocIntervalFun_eq_sub hab id hπp
    calc
      |∑ J ∈ π.boxes.filter (fun J ↦ π.tag J 0 ∈ Icc a b \ E),
          (f (π.tag J 0) * (J.upper 0 - J.lower 0) - assocIntervalFun (extFun F E) J)|
        ≤ ∑ J ∈ π.boxes.filter (fun J ↦ π.tag J 0 ∈ Icc a b \ E),
            |f (π.tag J 0) * (J.upper 0 - J.lower 0) - assocIntervalFun (extFun F E) J| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ J ∈ π.boxes.filter (fun J ↦ π.tag J 0 ∈ Icc a b \ E),
            (η / 2) * (J.upper 0 - J.lower 0) :=
          Finset.sum_le_sum hbox_bound
      _ = (η / 2) * ∑ J ∈ π.boxes.filter (fun J ↦ π.tag J 0 ∈ Icc a b \ E),
            (J.upper 0 - J.lower 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ (η / 2) * (b - a) := mul_le_mul_of_nonneg_left hlen_sum (half_pos hη).le
      _ = ε / 2 := by
          dsimp only [η]
          field_simp [sub_ne_zero.mpr hab.ne']
      _ < ε := half_lt_self hε
  · rw [intervalSum_assocIntervalFun_eq_sub hab (extFun F E) hπp,
      extFun_of_notMem hbE, extFun_of_notMem haE]

/-- Fundamental theorem for the literal total Kurzweil–Henstock integral (`HasTotalKHIntegral`):
if `E` is closed with `a ∉ E`, `b ∉ E`, and `F` is differentiable on `[a, b] \ E` with derivative
`f`, then `extDeriv f E` is totally Kurzweil–Henstock integrable to `F b - F a` on `[a, b]`. -/
theorem hasTotalKHIntegral_extDeriv
    {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b) {E : Set ℝ}
    (hE_closed : IsClosed E) (haE : a ∉ E) (hbE : b ∉ E)
    (hf : ∀ x ∈ Icc a b \ E, HasDerivWithinAt F (f x) (Icc a b \ E) x) :
    HasTotalKHIntegral (extDeriv f E) hab E (F b - F a) := by
  rw [hasTotalKHIntegral_def]
  by_cases hnt : ∃ J : Box (Fin 1), J ≤ intervalBox a b hab ∧ assocIntervalFun (extFun F E) J ≠ 0
  · exact ⟨assocIntervalFun (extFun F E), hnt,
      hasTotalKHIntegralWith_extDeriv hab hE_closed haE hbE hf⟩
  · push Not at hnt
    have hsub0 : F b - F a = 0 := by
      have h0 := hnt (intervalBox a b hab) le_rfl
      simpa only [assocIntervalFun_apply, intervalBox_upper, intervalBox_lower,
        extFun_of_notMem hbE, extFun_of_notMem haE] using h0
    have hf0 : ∀ x ∈ Icc a b \ E, f x = 0 := by
      intro x hx
      obtain ⟨δ, hδ, hcompl⟩ := Metric.isOpen_iff.mp hE_closed.isOpen_compl x hx.2
      have hconst : ∀ y ∈ Icc a b ∩ Metric.ball x δ, F y = F x := by
        intro y hy
        have hy_notE : y ∉ E := hcompl hy.2
        rcases lt_trichotomy x y with hxy | rfl | hyx
        · let J : Box (Fin 1) := intervalBox x y hxy
          have hJle : J ≤ intervalBox a b hab :=
            (intervalBox_le_intervalBox_iff hab hxy).mpr ⟨hx.1.1, hy.1.2⟩
          have h0 := hnt J hJle
          simp only [J, assocIntervalFun_apply, intervalBox_upper, intervalBox_lower,
            extFun_of_notMem hy_notE, extFun_of_notMem hx.2, sub_eq_zero] at h0
          exact h0
        · rfl
        · let J : Box (Fin 1) := intervalBox y x hyx
          have hJle : J ≤ intervalBox a b hab :=
            (intervalBox_le_intervalBox_iff hab hyx).mpr ⟨hy.1.1, hx.1.2⟩
          have h0 := hnt J hJle
          simp only [J, assocIntervalFun_apply, intervalBox_upper, intervalBox_lower,
            extFun_of_notMem hx.2, extFun_of_notMem hy_notE, sub_eq_zero] at h0
          exact h0.symm
      have hzero_deriv : HasDerivWithinAt F 0 (Icc a b \ E) x := by
        refine (hasDerivWithinAt_const x (Icc a b \ E) (F x)).congr_of_eventuallyEq ?_ rfl
        rw [EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds x hδ] with y hyB hyS
        exact hconst y ⟨hyS.1, hyB⟩
      have huniq : UniqueDiffWithinAt ℝ (Icc a b \ E) x := by
        have hIcc : UniqueDiffWithinAt ℝ (Icc a b) x := uniqueDiffOn_Icc hab x hx.1
        exact hIcc.inter (hE_closed.isOpen_compl.mem_nhds hx.2)
      exact ContinuousLinearMap.toSpanSingleton_inj.mp
        (huniq.eq (hf x hx).hasFDerivWithinAt hzero_deriv.hasFDerivWithinAt)
    refine ⟨zeroTotalBoxFun a b, zeroTotalBoxFun_nontrivial hab, ?_⟩
    rw [hasTotalKHIntegralWith_def]
    intro ε hε
    refine ⟨fun _ ↦ ⟨(b - a) / 3, div_pos (sub_pos.mpr hab) (by norm_num)⟩, fun π hπ _ ↦ ?_⟩
    have hrie0 : riemannSum (extDeriv f E) π = 0 := by
      rw [riemannSum_eq_sum]
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      by_cases hxE : π.tag J 0 ∈ E
      · simp [hxE]
      · have htag_Icc : π.tag J 0 ∈ Icc a b := by
          have hmem := Box.le_iff_Icc.mp (π.le_of_mem' J hJ) (hπ.isHenstock rfl J hJ)
          exact mem_Icc_intervalBox.mp hmem
        simp [hxE, hf0 (π.tag J 0) ⟨htag_Icc, hxE⟩]
    have hsum0 : intervalSum (zeroTotalBoxFun a b) π = 0 := by
      rw [intervalSum_def]
      exact Finset.sum_eq_zero fun J hJ ↦
        zeroTotalBoxFun_eq_zero_of_subordinate hab hπ.isSubordinate hJ
    have hrest0 : intervalSum (zeroTotalBoxFun a b) (restrictTags π (Icc a b \ E)) = 0 := by
      rw [intervalSum_def]
      exact Finset.sum_eq_zero fun J hJ ↦
        zeroTotalBoxFun_eq_zero_of_subordinate hab hπ.isSubordinate (mem_restrictTags.mp hJ).1
    rw [hrie0, hrest0, hsum0, hsub0, sub_zero, abs_zero]
    exact ⟨hε, rfl⟩

/-- If `E` is closed with `a ∉ E`, `b ∉ E`, `F` is differentiable on `[a, b] \ E` with derivative
`f`, and `assocIntervalFun (extFun F E)` is basically summable to `Re` on `E`, then
`extDeriv f E` is Kurzweil–Henstock integrable on `[a, b]` to `(F b - F a) - Re`. -/
theorem extFun_sub_eq_of_isBasicallySummable
    {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b) {E : Set ℝ}
    (hE_closed : IsClosed E) (haE : a ∉ E) (hbE : b ∉ E)
    (hf : ∀ x ∈ Icc a b \ E, HasDerivWithinAt F (f x) (Icc a b \ E) x)
    {Re : ℝ} (hBS : IsBasicallySummable (assocIntervalFun (extFun F E)) hab E Re) :
    HasHenstockIntervalIntegral (extDeriv f E) a b ((F b - F a) - Re) :=
  hasHenstockIntervalIntegral_sub_of_hasTotalKHIntegralWith hab
    (hasTotalKHIntegralWith_extDeriv hab hE_closed haE hbE hf) hBS

/-- When `assocIntervalFun (extFun F E)` is basically summable to `0` on a closed set `E`
avoiding `a` and `b`, the Kurzweil–Henstock integral of `extDeriv f E` on `[a, b]` equals
`F b - F a`. -/
theorem hasHenstockIntervalIntegral_extDeriv_of_isBasicallySummable_zero
    {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b) {E : Set ℝ}
    (hE_closed : IsClosed E) (haE : a ∉ E) (hbE : b ∉ E)
    (hf : ∀ x ∈ Icc a b \ E, HasDerivWithinAt F (f x) (Icc a b \ E) x)
    (hBS : IsBasicallySummable (assocIntervalFun (extFun F E)) hab E 0) :
    HasHenstockIntervalIntegral (extDeriv f E) a b (F b - F a) := by
  simpa only [sub_zero] using extFun_sub_eq_of_isBasicallySummable hab hE_closed haE hbE hf hBS

/-! ### Cauchy's residue theorem in $\mathbb{R}$ (Equations (6)–(7)) -/

/-- Under `IsClosed E` with `a ∉ E` and `b ∉ E`, basic summability on `E` of
`assocIntervalFun (extFun F E)` is equivalent to basic summability on `E` of
`assocIntervalFun F`. -/
theorem isBasicallySummable_extFun_iff {F : ℝ → ℝ} {a b : ℝ} (hab : a < b) {E : Set ℝ}
    (hE_closed : IsClosed E) (haE : a ∉ E) (hbE : b ∉ E) {Re : ℝ} :
    IsBasicallySummable (assocIntervalFun (extFun F E)) hab E Re ↔
      IsBasicallySummable (assocIntervalFun F) hab E Re := by
  classical
  have havoid : ∃ r₀ : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ),
      ∀ {π : TaggedPrepartition (intervalBox a b hab)},
        IntegrationParams.Henstock.MemBaseSet (intervalBox a b hab) 0 r₀ π →
        π.IsPartition →
        intervalSum (assocIntervalFun (extFun F E)) (restrictTags π E) =
          intervalSum (assocIntervalFun F) (restrictTags π E) := by
    have hnotE : ∀ x : ℝ, x ∈ Eᶜ → ∃ δ : ℝ, 0 < δ ∧ ∀ y, dist y x ≤ δ → y ∉ E := by
      intro x hx
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hE_closed.isOpen_compl x hx
      exact ⟨δ / 2, half_pos hδ, fun y hy ↦ hball (hy.trans_lt (half_lt_self hδ))⟩
    choose δ hδ_pos hδ_notE using hnotE
    let r₀ : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ) := fun x ↦
      if hx : x 0 ∈ Eᶜ then ⟨δ (x 0) hx, hδ_pos (x 0) hx⟩ else ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩
    refine ⟨r₀, fun {π} hπ hπp ↦ ?_⟩
    have hH : π.IsHenstock := hπ.isHenstock rfl
    have hS : π.IsSubordinate r₀ := hπ.isSubordinate
    have hsdiff_eq :
        intervalSum (assocIntervalFun (extFun F E)) (restrictTags π (Icc a b \ E)) =
          intervalSum (assocIntervalFun F) (restrictTags π (Icc a b \ E)) := by
      rw [restrictTags_sdiff_eq_compl hH E, intervalSum_def, intervalSum_def, restrictTags_boxes]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [Finset.mem_filter] at hJ
      have hx : π.tag J 0 ∈ Eᶜ := hJ.2
      have hr_eq : (r₀ (π.tag J) : ℝ) = δ (π.tag J 0) hx := by
        change ((if hx' : π.tag J 0 ∈ Eᶜ then
          (⟨δ (π.tag J 0) hx', hδ_pos (π.tag J 0) hx'⟩ : Set.Ioi (0 : ℝ))
          else ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ)) : ℝ) = δ (π.tag J 0) hx
        rw [dite_eq_left hx]
      have hlo : J.lower 0 ∉ E := by
        refine hδ_notE _ hx _ ?_
        have h1 := Metric.mem_closedBall.mp (hS J hJ.1 J.lower_mem_Icc)
        rw [hr_eq] at h1
        exact (dist_le_pi_dist J.lower (π.tag J) 0).trans h1
      have hup : J.upper 0 ∉ E := by
        refine hδ_notE _ hx _ ?_
        have h1 := Metric.mem_closedBall.mp (hS J hJ.1 J.upper_mem_Icc)
        rw [hr_eq] at h1
        exact (dist_le_pi_dist J.upper (π.tag J) 0).trans h1
      simp [assocIntervalFun_apply, hlo, hup]
    have h1 := intervalSum_restrictTags_add_sdiff (assocIntervalFun (extFun F E)) hH E (π := π)
    have h2 := intervalSum_restrictTags_add_sdiff (assocIntervalFun F) hH E (π := π)
    rw [intervalSum_assocIntervalFun_eq_sub hab (extFun F E) hπp,
      extFun_of_notMem hbE, extFun_of_notMem haE] at h1
    rw [intervalSum_assocIntervalFun_eq_sub hab F hπp] at h2
    linarith
  obtain ⟨r₀, hr₀⟩ := havoid
  rw [isBasicallySummable_def, isBasicallySummable_def]
  constructor <;> intro h ε hε <;> obtain ⟨r₁, hr₁⟩ := h ε hε <;>
    refine ⟨fun x ↦ min (r₀ x) (r₁ x), fun π hπ hπp ↦ ?_⟩
  · have hπ₀ := hπ.mono _ le_rfl le_rfl fun x _ ↦ min_le_left _ _
    have hπ₁ := hπ.mono _ le_rfl le_rfl fun x _ ↦ min_le_right _ _
    rw [← hr₀ hπ₀ hπp]
    exact hr₁ π hπ₁ hπp
  · have hπ₀ := hπ.mono _ le_rfl le_rfl fun x _ ↦ min_le_left _ _
    have hπ₁ := hπ.mono _ le_rfl le_rfl fun x _ ↦ min_le_right _ _
    rw [hr₀ hπ₀ hπp]
    exact hr₁ π hπ₁ hπp

/-- Real Cauchy residue formula: when `F` has a straddling $\mathrm{BS}$-residual sum `Re` on a
closed exceptional set `E` (`a, b ∉ E`) and is differentiable on `[a, b] \ E` with derivative `f`,
`extDeriv f E` is Kurzweil–Henstock integrable on `[a, b]` to `(F b - F a) - Re`, i.e.,
$F(b) - F(a) = \mathcal{KH-}\int_a^b D_{ex} F + \sum_{x \in E} \mathcal{R}(x)$. -/
theorem extFun_sub_eq_of_isStraddlingBSResidual
    {F f R : ℝ → ℝ} {a b : ℝ} (hab : a < b) {E : Set ℝ} {Re : ℝ}
    (hE_closed : IsClosed E) (haE : a ∉ E) (hbE : b ∉ E)
    (hf : ∀ x ∈ Icc a b \ E, HasDerivWithinAt F (f x) (Icc a b \ E) x)
    (hRes : IsStraddlingBSResidual F hab E R Re) :
    HasHenstockIntervalIntegral (extDeriv f E) a b ((F b - F a) - Re) := by
  rw [isStraddlingBSResidual_def] at hRes
  exact extFun_sub_eq_of_isBasicallySummable hab hE_closed haE hbE hf
    ((isBasicallySummable_extFun_iff hab hE_closed haE hbE).mpr hRes.2)

/-- Zero-derivative specialization of the real Cauchy residue formula: if in addition `f` vanishes
identically on `[a, b] \ E`, then $F(b) - F(a) = \mathfrak{R} = \sum_{x \in E} \mathcal{R}(x)$
and the Kurzweil–Henstock integral of `extDeriv f E` is `0`. -/
theorem extFun_sub_eq_residual_of_deriv_eq_zero
    {F f R : ℝ → ℝ} {a b : ℝ} (hab : a < b) {E : Set ℝ} {Re : ℝ}
    (hE_closed : IsClosed E) (haE : a ∉ E) (hbE : b ∉ E)
    (hf : ∀ x ∈ Icc a b \ E, HasDerivWithinAt F (f x) (Icc a b \ E) x)
    (hf0 : ∀ x ∈ Icc a b \ E, f x = 0)
    (hRes : IsStraddlingBSResidual F hab E R Re) :
    F b - F a = Re ∧ HasHenstockIntervalIntegral (extDeriv f E) a b 0 := by
  have hKH : HasHenstockIntervalIntegral (extDeriv f E) a b ((F b - F a) - Re) :=
    extFun_sub_eq_of_isStraddlingBSResidual hab hE_closed haE hbE hf hRes
  have hZero : HasHenstockIntervalIntegral (extDeriv f E) a b 0 := by
    refine (hasHenstockIntervalIntegral_zero a b).congr fun x hx ↦ ?_
    rw [uIcc_of_le hab.le] at hx
    by_cases hxE : x ∈ E
    · simp [hxE]
    · simp [hxE, hf0 x ⟨hx, hxE⟩]
  have heq : (F b - F a) - Re = 0 := hKH.unique hZero
  exact ⟨sub_eq_zero.mp heq, hZero⟩

end Papers.arxiv_1203_2322

end
