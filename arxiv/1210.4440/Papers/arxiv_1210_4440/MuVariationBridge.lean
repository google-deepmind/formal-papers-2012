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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_1210_4440.Defs
public import Papers.arxiv_1210_4440.MuVariationMajorants
public import Papers.arxiv_1210_4440.MuVariationRearrangement
public import Papers.arxiv_1210_4440.VariationInclusions

/-!
# Mean Harmonic Weight Bridge for Partial $\Lambda$-Variation on $T^d$

This module proves that for any proper weight sequence $\Lambda = \{\lambda_n\}_{n=1}^\infty$
and any dimension $d \ge 2$, the weighted harmonic summability condition
$\sum_{m=1}^\infty \mu_m \log^{d-1} m / m^2 < \infty$ for the mean harmonic weights
$\mu_m = m / \sum_{s=1}^m \lambda_s^{-1}$ implies $PBV_\Lambda \subseteq CV_H$ on $T^d$
without assuming monotonicity of $\lambda_n / n$ (`pbvLambda_subset_cvH_of_mu_summable`,
U. Goginava and A. Sahakian, *"On the convergence of multiple Fourier series of functions
of bounded partial generalized variation"*, `arXiv:1210.4440v1`).
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset LambdaVariation
open scoped ENNReal

private theorem fin_prod_le_prod :
    ∀ {n : ℕ} (f g : Fin n → ℝ), (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) →
      ∏ i : Fin n, f i ≤ ∏ i : Fin n, g i
  | 0, _, _, _, _ => by simp
  | n + 1, f, g, hf, hfg => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    exact mul_le_mul (fin_prod_le_prod _ _ (fun i ↦ hf _) (fun i ↦ hfg _))
      (hfg _) (hf _) (Finset.prod_nonneg fun i _ ↦ (hf _).trans (hfg _))

private theorem shifted_perm_inner_le {d : ℕ} {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (f : (Fin d → ℝ) → ℝ) (M : ℝ) (hM_nn : 0 ≤ M)
    (hM : ∀ i : Fin d, indexSetVariation (fun _ ↦ Λ) {i} f ≤ ENNReal.ofReal M)
    (α : Finset (Fin d)) (q : ℕ) (hcard_eq : q + 2 = α.card)
    (π : Fin (q + 2) ≃ α) (k : Fin d) {n : ℕ} (hn : 1 ≤ n)
    (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ)
    (hab : ∀ j, IsTorusIntervalFamily (m j) (a j) (b j))
    {x : Fin d → ℝ} (hx : x ∈ torusCube d)
    (tuple : Fin (q + 1) → ℕ) (htuple_box : ∀ r : Fin (q + 1), tuple r < m (π r.castSucc).1) :
    let k_last : Fin d := (π (Fin.last (q + 1))).1
    let Λ_shift : Fin d → ℕ → ℝ :=
      Function.update (fun _ : Fin d ↦ harmonicSeq) k (shiftSeq harmonicSeq n)
    let baseG : Fin d → ℕ :=
      fun j ↦ ∑ r : Fin (q + 1), if (π r.castSucc).1 = j then tuple r else 0
    let tupleWeight : ℝ := ∏ r : Fin (q + 1), (1 / |Λ_shift (π r.castSucc).1 (tuple r + 1)|)
    let n_last : ℕ := if k = k_last then n else 1
    ∑ s ∈ (Finset.range (m k_last)).filter (fun s ↦ tuple (Fin.last q) ≤ s),
      ENNReal.ofReal
        (|mixedDiff f α (selectEndpoint a (Function.update baseG k_last s))
            (selectEndpoint b (Function.update baseG k_last s)) x| /
          ∏ j ∈ α, |Λ_shift j (Function.update baseG k_last s j + 1)|) ≤
      ENNReal.ofReal ((2 ^ (q + 1) * M) * tupleWeight *
        ∑ r ∈ Finset.range (m k_last - tuple (Fin.last q)),
          (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
            (1 / ((n_last + tuple (Fin.last q) + r : ℕ) : ℝ))) := by
  intro k_last Λ_shift baseG tupleWeight n_last
  have hk_last : k_last ∈ α := (π (Fin.last (q + 1))).2
  have hn_last : 1 ≤ n_last := by by_cases h : k = k_last <;> simp [n_last, h, hn]
  have hbaseG_apply : ∀ r : Fin (q + 1), baseG (π r.castSucc).1 = tuple r := fun r ↦ by
    dsimp [baseG]; rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'
      have hne : (π r'.castSucc).1 ≠ (π r.castSucc).1 :=
        fun h ↦ hr' (Fin.castSucc_injective _ (π.injective (Subtype.ext h)))
      simp [hne]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have htupleW_nn : 0 ≤ tupleWeight := Finset.prod_nonneg fun _ _ ↦ by positivity
  have hΛ_last_eq : ∀ s : ℕ, |Λ_shift k_last (s + 1)| = ((n_last + s : ℕ) : ℝ) := fun s ↦ by
    by_cases h : k = k_last
    · subst h
      simp only [Λ_shift, Function.update_self, shiftSeq_apply, harmonicSeq_apply, n_last,
        ↓reduceIte]
      have hnat : n + (s + 1) - 1 = n + s := by omega
      rw [hnat]; exact abs_of_pos (by positivity)
    · simp only [Λ_shift, Function.update_of_ne (Ne.symm h), harmonicSeq_apply, n_last, h,
        ↓reduceIte]
      have hnat : 1 + s = s + 1 := by omega
      rw [hnat]; exact abs_of_pos (by positivity)
  let y : Finset (Fin d) → Fin d → ℝ := fun β ↦
    cornerPoint (α.erase k_last) β (selectEndpoint a baseG) (selectEndpoint b baseG) x
  have hbase_lt : ∀ j ∈ α.erase k_last, baseG j < m j := fun j hj ↦ by
    obtain ⟨r, hr⟩ := π.surjective ⟨j, (Finset.mem_erase.mp hj).2⟩
    induction r using Fin.lastCases with
    | last => exact absurd (congrArg Subtype.val hr).symm (Finset.mem_erase.mp hj).1
    | cast r' =>
      have hrj : (π r'.castSucc).1 = j := congrArg Subtype.val hr
      rw [← hrj, hbaseG_apply]; exact htuple_box r'
  have hab_mem : ∀ j ∈ α.erase k_last, selectEndpoint a baseG j ∈ torusInterval ∧
      selectEndpoint b baseG j ∈ torusInterval := fun j hj ↦ by
    have hlt := hbase_lt j hj
    change LambdaVariation.selectEndpoint a baseG j ∈ torusInterval ∧
      LambdaVariation.selectEndpoint b baseG j ∈ torusInterval
    rw [selectEndpoint_apply_of_lt _ _ hlt, selectEndpoint_apply_of_lt _ _ hlt,
      mem_torusInterval_iff, mem_torusInterval_iff]
    have h := ((isTorusIntervalFamily_iff).mp (hab j)).1 ⟨baseG j, hlt⟩
    exact ⟨⟨h.1, h.2.1.le.trans h.2.2⟩, ⟨h.1.trans h.2.1.le, h.2.2⟩⟩
  have hy_mem : ∀ β ∈ (α.erase k_last).powerset, y β ∈ torusCube d := fun β _ ↦
    cornerPoint_mem_torusCube (α.erase k_last) β
      (fun j hj ↦ (hab_mem j hj).1) (fun j hj ↦ (hab_mem j hj).2) hx
  let term1D : ℕ → Finset (Fin d) → ℝ := fun s β ↦
    |mixedDiff f {k_last} (fun _ ↦ if h : s < m k_last then a k_last ⟨s, h⟩ else 0)
        (fun _ ↦ if h : s < m k_last then b k_last ⟨s, h⟩ else 0) (y β)| /
      ((n_last + s : ℕ) : ℝ)
  have hterm_s : ∀ s ∈ (Finset.range (m k_last)).filter (fun s ↦ tuple (Fin.last q) ≤ s),
      ENNReal.ofReal
        (|mixedDiff f α (selectEndpoint a (Function.update baseG k_last s))
            (selectEndpoint b (Function.update baseG k_last s)) x| /
          ∏ j ∈ α, |Λ_shift j (Function.update baseG k_last s j + 1)|) ≤
        ENNReal.ofReal (tupleWeight * ∑ β ∈ (α.erase k_last).powerset, term1D s β) := by
    intro s hs; have hs_lt := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    let g := Function.update baseG k_last s
    have hcorner_eq : ∀ β ∈ (α.erase k_last).powerset,
        cornerPoint (α.erase k_last) β (selectEndpoint a g) (selectEndpoint b g) x = y β := by
      intro β _
      change LambdaVariation.cornerPoint (α.erase k_last) β
        (selectEndpoint a g) (selectEndpoint b g) x = y β
      refine cornerPoint_congr_on (α.erase k_last) β (fun j hj ↦ ?_) x
      have hne : j ≠ k_last := (Finset.mem_erase.mp hj).1
      have hlt := hbase_lt j hj; have hlt_g : g j < m j := by simpa [g, hne] using hlt
      change LambdaVariation.selectEndpoint a g j = LambdaVariation.selectEndpoint a baseG j ∧
        LambdaVariation.selectEndpoint b g j = LambdaVariation.selectEndpoint b baseG j
      rw [selectEndpoint_apply_of_lt _ _ hlt_g, selectEndpoint_apply_of_lt _ _ hlt,
        selectEndpoint_apply_of_lt _ _ hlt_g, selectEndpoint_apply_of_lt _ _ hlt]
      simp [g, hne]
    have hlast_g : g k_last < m k_last := by simpa [g] using hs_lt
    have ha_g : selectEndpoint a g k_last = a k_last ⟨s, hs_lt⟩ := by
      change LambdaVariation.selectEndpoint a g k_last = _
      rw [LambdaVariation.selectEndpoint_apply_of_lt a g hlast_g]; simp [g]
    have hb_g : selectEndpoint b g k_last = b k_last ⟨s, hs_lt⟩ := by
      change LambdaVariation.selectEndpoint b g k_last = _
      rw [LambdaVariation.selectEndpoint_apply_of_lt b g hlast_g]; simp [g]
    have hmixed_le : |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| ≤
        ∑ β ∈ (α.erase k_last).powerset,
          |mixedDiff f {k_last} (fun _ ↦ if h : s < m k_last then a k_last ⟨s, h⟩ else 0)
              (fun _ ↦ if h : s < m k_last then b k_last ⟨s, h⟩ else 0) (y β)| := by
      refine (abs_mixedDiff_le_sum_abs_singleton_erase f hk_last _ _ x).trans_eq ?_
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hc := hcorner_eq β hβ
      change |LambdaVariation.mixedDiff f {k_last} (selectEndpoint a g) (selectEndpoint b g)
        (cornerPoint (α.erase k_last) β (selectEndpoint a g) (selectEndpoint b g) x)| = _
      rw [hc]
      have hmd1 : LambdaVariation.mixedDiff f {k_last} (selectEndpoint a g) (selectEndpoint b g)
          (y β) =
          f (Function.update (y β) k_last (selectEndpoint b g k_last)) -
          f (Function.update (y β) k_last (selectEndpoint a g k_last)) :=
        LambdaVariation.mixedDiff_singleton f k_last (selectEndpoint a g) (selectEndpoint b g) (y β)
      have hmd2 : mixedDiff f {k_last}
          (fun _ ↦ if h : s < m k_last then a k_last ⟨s, h⟩ else 0)
          (fun _ ↦ if h : s < m k_last then b k_last ⟨s, h⟩ else 0) (y β) =
          f (Function.update (y β) k_last (if h : s < m k_last then b k_last ⟨s, h⟩ else 0)) -
          f (Function.update (y β) k_last (if h : s < m k_last then a k_last ⟨s, h⟩ else 0)) :=
        LambdaVariation.mixedDiff_singleton f k_last _ _ (y β)
      rw [hmd1, hmd2, ha_g, hb_g]
      simp only [hs_lt, ↓reduceDIte]
    have hinv_prod : (∏ j ∈ α, |Λ_shift j (g j + 1)|)⁻¹ =
        tupleWeight * (((n_last + s : ℕ) : ℝ)⁻¹) := by
      have hidx_bij : ∏ j ∈ α, |Λ_shift j (g j + 1)| =
          ∏ r : Fin (q + 2), |Λ_shift (π r).1 (g (π r).1 + 1)| :=
        (Finset.prod_coe_sort α (fun j ↦ |Λ_shift j (g j + 1)|)).symm.trans
          ((Fintype.prod_equiv π (fun r : Fin (q + 2) ↦ |Λ_shift (π r).1 (g (π r).1 + 1)|)
            (fun j : α ↦ |Λ_shift j.1 (g j.1 + 1)|) (fun _ ↦ rfl)).symm)
      rw [hidx_bij, Fin.prod_univ_castSucc]
      have hlast_eq : g (π (Fin.last (q + 1))).1 = s := by simp [g, k_last]
      have hcast_eq : ∀ r : Fin (q + 1), g (π r.castSucc).1 = tuple r := fun r ↦ by
        have hne : (π r.castSucc).1 ≠ k_last :=
          fun h ↦ Fin.castSucc_ne_last r (π.injective (Subtype.ext h))
        simp [g, hne, hbaseG_apply]
      rw [hlast_eq]; simp_rw [hcast_eq]
      rw [mul_inv, hΛ_last_eq s, ← Finset.prod_inv_distrib]
      have htw : (∏ x : Fin (q + 1), (|Λ_shift (π x.castSucc).1 (tuple x + 1)|)⁻¹) =
          tupleWeight := by
        dsimp [tupleWeight]
        refine Finset.prod_congr rfl fun r _ ↦ (one_div _).symm
      rw [htw]
    have hdiv_le : |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| /
        ∏ j ∈ α, |Λ_shift j (g j + 1)| ≤
        tupleWeight * ∑ β ∈ (α.erase k_last).powerset, term1D s β := by
      rw [div_eq_mul_inv, hinv_prod]
      calc |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| *
            (tupleWeight * ((n_last + s : ℕ) : ℝ)⁻¹)
          ≤ (∑ β ∈ (α.erase k_last).powerset,
              |mixedDiff f {k_last} (fun _ ↦ if h : s < m k_last then a k_last ⟨s, h⟩ else 0)
                  (fun _ ↦ if h : s < m k_last then b k_last ⟨s, h⟩ else 0) (y β)|) *
                (tupleWeight * ((n_last + s : ℕ) : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hmixed_le (mul_nonneg htupleW_nn (by positivity))
        _ = tupleWeight * ∑ β ∈ (α.erase k_last).powerset, term1D s β := by
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun β _ ↦ by dsimp [term1D]; rw [div_eq_mul_inv]; ring
    exact ENNReal.ofReal_le_ofReal hdiv_le
  have hsum_real_s :
      ∑ s ∈ (Finset.range (m k_last)).filter (fun s ↦ tuple (Fin.last q) ≤ s),
          tupleWeight * ∑ β ∈ (α.erase k_last).powerset, term1D s β ≤
        (2 ^ (q + 1) * M) * tupleWeight *
          ∑ r ∈ Finset.range (m k_last - tuple (Fin.last q)),
            (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
              (1 / ((n_last + tuple (Fin.last q) + r : ℕ) : ℝ)) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hβ_le : ∑ β ∈ (α.erase k_last).powerset,
        ∑ s ∈ (Finset.range (m k_last)).filter (fun s ↦ tuple (Fin.last q) ≤ s), term1D s β ≤
        ∑ _β ∈ (α.erase k_last).powerset,
          M * ∑ r ∈ Finset.range (m k_last - tuple (Fin.last q)),
            (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
              (1 / ((n_last + tuple (Fin.last q) + r : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun β hβ ↦
        slice_tail_inv_sum_le hΛ f k_last (hy_mem β hβ) hM_nn (hM k_last) (hab k_last)
          (tuple (Fin.last q)) n_last hn_last
    have hcard_erase : (α.erase k_last).card = q + 1 := by
      rw [Finset.card_erase_of_mem hk_last, ← hcard_eq]; omega
    calc tupleWeight * ∑ β ∈ (α.erase k_last).powerset,
            ∑ s ∈ (Finset.range (m k_last)).filter (fun s ↦ tuple (Fin.last q) ≤ s), term1D s β
        ≤ tupleWeight * ∑ _β ∈ (α.erase k_last).powerset,
            M * ∑ r ∈ Finset.range (m k_last - tuple (Fin.last q)),
              (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
                (1 / ((n_last + tuple (Fin.last q) + r : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hβ_le htupleW_nn
      _ = (2 ^ (q + 1) * M) * tupleWeight *
            ∑ r ∈ Finset.range (m k_last - tuple (Fin.last q)),
              (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
                (1 / ((n_last + tuple (Fin.last q) + r : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_powerset, hcard_erase, nsmul_eq_mul]
          push_cast; ring
  calc ∑ s ∈ (Finset.range (m k_last)).filter (fun s ↦ tuple (Fin.last q) ≤ s),
          ENNReal.ofReal
            (|mixedDiff f α (selectEndpoint a (Function.update baseG k_last s))
                (selectEndpoint b (Function.update baseG k_last s)) x| /
              ∏ j ∈ α, |Λ_shift j (Function.update baseG k_last s j + 1)|)
      ≤ ∑ s ∈ (Finset.range (m k_last)).filter (fun s ↦ tuple (Fin.last q) ≤ s),
          ENNReal.ofReal (tupleWeight * ∑ β ∈ (α.erase k_last).powerset, term1D s β) :=
        Finset.sum_le_sum hterm_s
    _ = ENNReal.ofReal (∑ s ∈ (Finset.range (m k_last)).filter (fun s ↦ tuple (Fin.last q) ≤ s),
          tupleWeight * ∑ β ∈ (α.erase k_last).powerset, term1D s β) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg htupleW_nn
          (Finset.sum_nonneg fun _ _ ↦ by dsimp [term1D]; positivity)]
    _ ≤ ENNReal.ofReal ((2 ^ (q + 1) * M) * tupleWeight *
          ∑ r ∈ Finset.range (m k_last - tuple (Fin.last q)),
            (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
              (1 / ((n_last + tuple (Fin.last q) + r : ℕ) : ℝ))) :=
        ENNReal.ofReal_le_ofReal hsum_real_s

private theorem tuple_majorant_cutoff_le {d q : ℕ} {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (α : Finset (Fin d)) (_hcard_eq : q + 2 = α.card) (π : Fin (q + 2) ≃ α)
    (k : Fin d) (hk : k ∈ α) {n : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (tuple : Fin (q + 1) → ℕ) (htuple_mono : Monotone tuple) (r : ℕ) :
    let Λ_shift : Fin d → ℕ → ℝ :=
      Function.update (fun _ : Fin d ↦ harmonicSeq) k (shiftSeq harmonicSeq n)
    let k_last : Fin d := (π (Fin.last (q + 1))).1
    let n_last : ℕ := if k = k_last then n else 1
    let tupleWeight : ℝ := ∏ r' : Fin (q + 1), (1 / |Λ_shift (π r'.castSucc).1 (tuple r' + 1)|)
    tupleWeight * ((meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
        (1 / ((n_last + tuple (Fin.last q) + r : ℕ) : ℝ))) ≤
      ((∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ))) *
        majorantTerm Λ 0 r (tuple (Fin.last q)) 1) *
          (if r < K ∧ tuple (Fin.last q) < K then (2 * (K : ℝ)) / (n : ℝ) else 1) := by
  intro Λ_shift k_last n_last tupleWeight
  have hΛ_shift_lb : ∀ j : Fin d, ∀ t : ℕ, ((t + 1 : ℕ) : ℝ) ≤ |Λ_shift j (t + 1)| := fun j t ↦ by
    by_cases hjk : j = k
    · subst hjk; simp only [Λ_shift, Function.update_self, shiftSeq_apply, harmonicSeq_apply]
      have hnat : t + 1 ≤ n + (t + 1) - 1 := by omega
      have hpos : (0 : ℝ) < ((n + (t + 1) - 1 : ℕ) : ℝ) := by
        have : 1 ≤ n + (t + 1) - 1 := by omega
        positivity
      rw [abs_of_pos hpos]
      exact_mod_cast hnat
    · simp only [Λ_shift, Function.update_of_ne hjk, harmonicSeq_apply]
      rw [abs_of_pos (by positivity : (0 : ℝ) < ((t + 1 : ℕ) : ℝ))]
  have h_split_prod : tupleWeight =
      (1 / |Λ_shift (π (Fin.last q).castSucc).1 (tuple (Fin.last q) + 1)|) *
        ∏ r' : Fin q, (1 / |Λ_shift (π r'.castSucc.castSucc).1 (tuple r'.castSucc + 1)|) := by
    dsimp [tupleWeight]
    rw [Fin.prod_univ_castSucc, mul_comm]
  have h_rest_le :
      (∏ r' : Fin q, (1 / |Λ_shift (π r'.castSucc.castSucc).1 (tuple r'.castSucc + 1)|)) ≤
        ∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ)) :=
    fin_prod_le_prod _ _ (fun _ ↦ by positivity) fun r' ↦
      one_div_le_one_div_of_le (by positivity)
        (hΛ_shift_lb (π r'.castSucc.castSucc).1 (tuple r'.castSucc))
  have hk_prod_le : tupleWeight ≤
      (1 / ((tuple (Fin.last q) + 1 : ℕ) : ℝ)) *
        ∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ)) := by
    rw [h_split_prod]
    exact mul_le_mul (one_div_le_one_div_of_le (by positivity)
      (hΛ_shift_lb (π (Fin.last q).castSucc).1 (tuple (Fin.last q))))
      h_rest_le (by positivity) (by positivity)
  have hbase_le :
      tupleWeight * ((meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
          (1 / ((n_last + tuple (Fin.last q) + r : ℕ) : ℝ))) ≤
        (∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ))) *
          majorantTerm Λ 0 r (tuple (Fin.last q)) 1 := by
    have hn_last : 1 ≤ n_last := by by_cases h : k = k_last <;> simp [n_last, h, hn]
    have hden_le : 1 / ((n_last + tuple (Fin.last q) + r : ℕ) : ℝ) ≤
        1 / ((1 + tuple (Fin.last q) + r : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (by omega : 1 + tuple (Fin.last q) + r ≤
          n_last + tuple (Fin.last q) + r))
    have hμ_div : 0 ≤ meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ) :=
      div_nonneg (meanHarmonicWeight_pos hΛ (Nat.succ_pos r)).le (by positivity)
    calc tupleWeight * ((meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
            (1 / ((n_last + tuple (Fin.last q) + r : ℕ) : ℝ)))
        ≤ ((1 / ((tuple (Fin.last q) + 1 : ℕ) : ℝ)) *
            ∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ))) *
          ((meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
            (1 / ((1 + tuple (Fin.last q) + r : ℕ) : ℝ))) :=
          mul_le_mul hk_prod_le (mul_le_mul_of_nonneg_left hden_le hμ_div)
            (by positivity) (by positivity)
      _ = (∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ))) *
            majorantTerm Λ 0 r (tuple (Fin.last q)) 1 := by
          rw [majorantTerm_def]; simp only [pow_zero]; ring
  by_cases hcut : r < K ∧ tuple (Fin.last q) < K
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcut h)]
    have hμ_div : 0 ≤ meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ) :=
      div_nonneg (meanHarmonicWeight_pos hΛ (Nat.succ_pos r)).le (by positivity)
    have hK2 : ((1 + tuple (Fin.last q) + r : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
      exact_mod_cast (by omega : 1 + tuple (Fin.last q) + r ≤ 2 * K)
    by_cases hk_eq : k = k_last
    · have hn_eq : n_last = n := ite_eq_left_iff.mpr (fun h ↦ absurd hk_eq h)
      have hn_den : 1 / ((n + tuple (Fin.last q) + r : ℕ) : ℝ) ≤
          (2 * (K : ℝ) / (n : ℝ)) * (1 / ((1 + tuple (Fin.last q) + r : ℕ) : ℝ)) := by
        have h1 : 1 / ((n + tuple (Fin.last q) + r : ℕ) : ℝ) ≤ 1 / (n : ℝ) :=
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (by omega : n ≤ n + tuple (Fin.last q) + r))
        have h2 : 1 / (n : ℝ) ≤ (2 * (K : ℝ) / (n : ℝ)) *
            (1 / ((1 + tuple (Fin.last q) + r : ℕ) : ℝ)) := by
          rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact h1.trans h2
      rw [hn_eq]
      calc tupleWeight * ((meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
              (1 / ((n + tuple (Fin.last q) + r : ℕ) : ℝ)))
          ≤ ((1 / ((tuple (Fin.last q) + 1 : ℕ) : ℝ)) *
              ∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ))) *
            ((meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
              ((2 * (K : ℝ) / (n : ℝ)) * (1 / ((1 + tuple (Fin.last q) + r : ℕ) : ℝ)))) :=
            mul_le_mul hk_prod_le (mul_le_mul_of_nonneg_left hn_den hμ_div)
              (by positivity) (by positivity)
        _ = ((∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ))) *
              majorantTerm Λ 0 r (tuple (Fin.last q)) 1) * ((2 * (K : ℝ)) / (n : ℝ)) := by
            rw [majorantTerm_def]; simp only [pow_zero]; ring
    · obtain ⟨r₀, hr₀⟩ := π.surjective ⟨k, hk⟩
      have hr₀_ne_last : r₀ ≠ Fin.last (q + 1) :=
        fun h ↦ hk_eq (by simpa [h, k_last] using (congrArg Subtype.val hr₀).symm)
      obtain ⟨r₁, rfl⟩ := Fin.exists_castSucc_eq.mpr hr₀_ne_last
      have hr₁_eq : (π r₁.castSucc).1 = k := congrArg Subtype.val hr₀
      have hn_eq : n_last = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hk_eq
      have h_single_k :
          1 / |Λ_shift (π r₁.castSucc).1 (tuple r₁ + 1)| ≤
            (2 * (K : ℝ) / (n : ℝ)) * (1 / ((tuple r₁ + 1 : ℕ) : ℝ)) := by
        rw [hr₁_eq]; simp only [Λ_shift, Function.update_self, shiftSeq_apply, harmonicSeq_apply]
        have hnat : n + (tuple r₁ + 1) - 1 = n + tuple r₁ := by omega
        rw [hnat, abs_of_pos (by positivity : (0 : ℝ) < ((n + tuple r₁ : ℕ) : ℝ))]
        have h1 : 1 / ((n + tuple r₁ : ℕ) : ℝ) ≤ 1 / (n : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : n ≤ n + tuple r₁))
        have hK_r1 : ((tuple r₁ + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
          have := htuple_mono (Fin.le_last r₁)
          exact_mod_cast (by omega : tuple r₁ + 1 ≤ 2 * K)
        have h2 : 1 / (n : ℝ) ≤ (2 * (K : ℝ) / (n : ℝ)) * (1 / ((tuple r₁ + 1 : ℕ) : ℝ)) := by
          rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact h1.trans h2
      have hk_prod_cut : tupleWeight ≤
          (2 * (K : ℝ) / (n : ℝ)) * ((1 / ((tuple (Fin.last q) + 1 : ℕ) : ℝ)) *
            ∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ))) := by
        dsimp [tupleWeight]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁)]
        have h_erase_le :
            ∏ r' ∈ Finset.univ.erase r₁, (1 / |Λ_shift (π r'.castSucc).1 (tuple r' + 1)|) ≤
              ∏ r' ∈ Finset.univ.erase r₁, (1 / ((tuple r' + 1 : ℕ) : ℝ)) := by
          gcongr with r' _
          exact hΛ_shift_lb (π r'.castSucc).1 (tuple r')
        have hprod_eq : (1 / ((tuple r₁ + 1 : ℕ) : ℝ)) *
            ∏ r' ∈ Finset.univ.erase r₁, (1 / ((tuple r' + 1 : ℕ) : ℝ)) =
              ∏ r' : Fin (q + 1), (1 / ((tuple r' + 1 : ℕ) : ℝ)) :=
          Finset.mul_prod_erase Finset.univ (fun r' ↦ (1 / ((tuple r' + 1 : ℕ) : ℝ)))
            (Finset.mem_univ r₁)
        have hprod_split :
            ∏ r' : Fin (q + 1), (1 / ((tuple r' + 1 : ℕ) : ℝ)) =
              (1 / ((tuple (Fin.last q) + 1 : ℕ) : ℝ)) *
                ∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ)) := by
          rw [Fin.prod_univ_castSucc, mul_comm]
        calc (1 / |Λ_shift (π r₁.castSucc).1 (tuple r₁ + 1)|) *
              ∏ r' ∈ Finset.univ.erase r₁, (1 / |Λ_shift (π r'.castSucc).1 (tuple r' + 1)|)
            ≤ ((2 * (K : ℝ) / (n : ℝ)) * (1 / ((tuple r₁ + 1 : ℕ) : ℝ))) *
                ∏ r' ∈ Finset.univ.erase r₁, (1 / ((tuple r' + 1 : ℕ) : ℝ)) :=
              mul_le_mul h_single_k h_erase_le (Finset.prod_nonneg fun _ _ ↦ by positivity)
                (by positivity)
          _ = (2 * (K : ℝ) / (n : ℝ)) *
                ((1 / ((tuple (Fin.last q) + 1 : ℕ) : ℝ)) *
                  ∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ))) := by
              rw [mul_assoc, hprod_eq, hprod_split]
      rw [hn_eq]
      calc tupleWeight * ((meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
              (1 / ((1 + tuple (Fin.last q) + r : ℕ) : ℝ)))
          ≤ ((2 * (K : ℝ) / (n : ℝ)) * ((1 / ((tuple (Fin.last q) + 1 : ℕ) : ℝ)) *
              ∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ)))) *
            ((meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
              (1 / ((1 + tuple (Fin.last q) + r : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hk_prod_cut (by positivity)
        _ = ((∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ))) *
              majorantTerm Λ 0 r (tuple (Fin.last q)) 1) * ((2 * (K : ℝ)) / (n : ℝ)) := by
            rw [majorantTerm_def]; simp only [pow_zero]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcut), mul_one]; exact hbase_le

private theorem shifted_perm_sum_le {d : ℕ} {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (f : (Fin d → ℝ) → ℝ) (M : ℝ) (hM_nn : 0 ≤ M)
    (hM : ∀ i : Fin d, indexSetVariation (fun _ ↦ Λ) {i} f ≤ ENNReal.ofReal M)
    (α : Finset (Fin d)) (hp : 2 ≤ α.card) (k : Fin d) (hk : k ∈ α)
    {n : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ)
    (hab : ∀ j, IsTorusIntervalFamily (m j) (a j) (b j))
    {x : Fin d → ℝ} (hx : x ∈ torusCube d)
    (σ : Equiv.Perm (Fin α.card))
    (hb_prod : Summable (fun p : ℕ × ℕ ↦ majorantTerm Λ (α.card - 2) p.1 p.2 1)) :
    let Λ_shift : Fin d → ℕ → ℝ :=
      Function.update (fun _ : Fin d ↦ harmonicSeq) k (shiftSeq harmonicSeq n)
    let e : Fin α.card ≃ α := α.equivFin.symm
    let idx : Fin α.card → Fin d := fun r ↦ (e (σ r)).1
    let S_σ : Finset (Fin d → ℕ) :=
      (boxIndexFinset α m).filter (fun g ↦ Monotone (fun r : Fin α.card ↦ g (idx r)))
    ∑ g ∈ S_σ, ENNReal.ofReal
      (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| /
        ∏ j ∈ α, |Λ_shift j (g j + 1)|) ≤
      ENNReal.ofReal ((2 ^ (α.card - 1) * M) *
        ((((2 * (K : ℝ)) / (n : ℝ)) *
          ∑' p : ℕ × ℕ, majorantTerm Λ (α.card - 2) p.1 p.2 1) +
         ∑' p : ℕ × ℕ,
           if p ∈ Finset.range K ×ˢ Finset.range K then 0
           else majorantTerm Λ (α.card - 2) p.1 p.2 1)) := by
  intro Λ_shift e idx S_σ
  let q : ℕ := α.card - 2
  have hcard_eq : q + 2 = α.card := by omega
  let π : Fin (q + 2) ≃ α := (finCongr hcard_eq).trans (σ.trans e)
  let k_last : Fin d := (π (Fin.last (q + 1))).1
  have hk_last : k_last ∈ α := (π (Fin.last (q + 1))).2
  let r_prev : Fin (q + 1) := Fin.last q
  let k_prev : Fin d := (π r_prev.castSucc).1
  let baseG : (Fin (q + 1) → ℕ) → Fin d → ℕ :=
    fun tuple j ↦ ∑ r : Fin (q + 1), if (π r.castSucc).1 = j then tuple r else 0
  have hbaseG_apply : ∀ (tuple : Fin (q + 1) → ℕ) (r : Fin (q + 1)),
      baseG tuple (π r.castSucc).1 = tuple r := fun tuple r ↦ by
    dsimp [baseG]; rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'
      have hne : (π r'.castSucc).1 ≠ (π r.castSucc).1 :=
        fun h ↦ hr' (Fin.castSucc_injective _ (π.injective (Subtype.ext h)))
      simp [hne]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hbaseG_notMem : ∀ (tuple : Fin (q + 1) → ℕ) {j : Fin d}, j ∉ α → baseG tuple j = 0 :=
    fun tuple j hj ↦ Finset.sum_eq_zero fun r _ ↦ by
      have hne : (π r.castSucc).1 ≠ j := fun h ↦ hj (h ▸ (π r.castSucc).2)
      simp [hne]
  let T_σ : Finset (Fin (q + 1) → ℕ) :=
    (Fintype.piFinset fun r : Fin (q + 1) ↦ Finset.range (m (π r.castSucc).1)).filter
      (fun tuple ↦ Monotone tuple)
  let Φ : (Fin d → ℕ) → Σ _ : (Fin (q + 1) → ℕ), ℕ :=
    fun g ↦ ⟨fun r : Fin (q + 1) ↦ g (π r.castSucc).1, g k_last⟩
  have hΦ_inj : Set.InjOn Φ (boxIndexFinset α m) := fun g₁ hg₁ g₂ hg₂ heq ↦ by
    rw [Finset.mem_coe, mem_boxIndexFinset_iff] at hg₁ hg₂
    ext j; by_cases hj : j ∈ α
    · obtain ⟨r, hr⟩ := π.surjective ⟨j, hj⟩
      have hrj : (π r).1 = j := congrArg Subtype.val hr; rw [← hrj]
      induction r using Fin.lastCases with
      | last => exact congrArg Sigma.snd heq
      | cast r' => exact congrFun (congrArg Sigma.fst heq) r'
    · rw [hg₁.2 j hj, hg₂.2 j hj]
  have hg_eq : ∀ g ∈ S_σ, g = Function.update (baseG (Φ g).1) k_last (Φ g).2 := fun g hg ↦ by
    have hg_box := (Finset.mem_filter.mp hg).1; rw [mem_boxIndexFinset_iff] at hg_box
    ext j; by_cases hjk : j = k_last
    · subst hjk; simp [Φ]
    · rw [Function.update_of_ne hjk]
      by_cases hj : j ∈ α
      · obtain ⟨r, hr⟩ := π.surjective ⟨j, hj⟩
        have hrj : (π r).1 = j := congrArg Subtype.val hr; rw [← hrj]
        induction r using Fin.lastCases with
        | last => exact absurd hrj.symm hjk
        | cast r' => simp [Φ, hbaseG_apply]
      · rw [hg_box.2 j hj, hbaseG_notMem _ hj]
  have hΦ_mem : ∀ g ∈ S_σ, (Φ g).1 ∈ T_σ ∧
      (Φ g).2 ∈ (Finset.range (m k_last)).filter (fun s ↦ (Φ g).1 r_prev ≤ s) := fun g hg ↦ by
    rcases Finset.mem_filter.mp hg with ⟨hg_box, hg_mono⟩; rw [mem_boxIndexFinset_iff] at hg_box
    exact ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦
      Finset.mem_range.mpr (hg_box.1 _ (π r.castSucc).2),
      fun r₁ r₂ hr ↦ hg_mono (Fin.le_def.mpr hr)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hg_box.1 k_last hk_last),
        hg_mono (Fin.le_def.mpr (by simp [r_prev]))⟩⟩
  let term : (Fin d → ℕ) → ℝ≥0∞ := fun g ↦ ENNReal.ofReal
    (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| / ∏ j ∈ α, |Λ_shift j (g j + 1)|)
  have hS_le : ∑ g ∈ S_σ, term g ≤ ∑ tuple ∈ T_σ,
      ∑ s ∈ (Finset.range (m k_last)).filter (fun s ↦ tuple r_prev ≤ s),
        term (Function.update (baseG tuple) k_last s) := by
    have h1 : ∑ g ∈ S_σ, term g =
        ∑ p ∈ S_σ.image Φ, term (Function.update (baseG p.1) k_last p.2) := by
      rw [Finset.sum_image (f := fun p : Σ _ : (Fin (q + 1) → ℕ), ℕ ↦
        term (Function.update (baseG p.1) k_last p.2))
        (fun g₁ hg₁ g₂ hg₂ ↦ hΦ_inj (Finset.mem_filter.mp hg₁).1 (Finset.mem_filter.mp hg₂).1)]
      exact Finset.sum_congr rfl fun g hg ↦ by rw [← hg_eq g hg]
    rw [h1, Finset.sum_sigma' T_σ
      (fun tuple ↦ (Finset.range (m k_last)).filter (fun s ↦ tuple r_prev ≤ s))
      (fun tuple s ↦ term (Function.update (baseG tuple) k_last s))]
    refine Finset.sum_le_sum_of_subset fun p hp ↦ ?_
    rcases Finset.mem_image.mp hp with ⟨g, hg, rfl⟩
    rw [Finset.mem_sigma]; exact hΦ_mem g hg
  let tupleWeight : (Fin (q + 1) → ℕ) → ℝ := fun tuple ↦
    ∏ r : Fin (q + 1), (1 / |Λ_shift (π r.castSucc).1 (tuple r + 1)|)
  let n_last : ℕ := if k = k_last then n else 1
  have hinner : ∑ tuple ∈ T_σ,
      ∑ s ∈ (Finset.range (m k_last)).filter (fun s ↦ tuple r_prev ≤ s),
        term (Function.update (baseG tuple) k_last s) ≤
      ENNReal.ofReal ((2 ^ (q + 1) * M) * ∑ tuple ∈ T_σ, tupleWeight tuple *
        ∑ r ∈ Finset.range (m k_last - tuple r_prev),
          (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
            (1 / ((n_last + tuple r_prev + r : ℕ) : ℝ))) := by
    have hsum_step : ∑ tuple ∈ T_σ,
        ∑ s ∈ (Finset.range (m k_last)).filter (fun s ↦ tuple r_prev ≤ s),
          term (Function.update (baseG tuple) k_last s) ≤
        ∑ tuple ∈ T_σ, ENNReal.ofReal ((2 ^ (q + 1) * M) * tupleWeight tuple *
          ∑ r ∈ Finset.range (m k_last - tuple r_prev),
            (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
              (1 / ((n_last + tuple r_prev + r : ℕ) : ℝ))) :=
      Finset.sum_le_sum fun tuple htuple ↦ by
        have hbox := Fintype.mem_piFinset.mp (Finset.mem_filter.mp htuple).1
        exact shifted_perm_inner_le hΛ f M hM_nn hM α q hcard_eq π k hn m a b hab hx tuple
          fun r ↦ Finset.mem_range.mp (hbox r)
    refine hsum_step.trans_eq ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun tuple _ ↦ by
      have hW : 0 ≤ tupleWeight tuple := Finset.prod_nonneg fun _ _ ↦ by positivity
      have hs : 0 ≤ ∑ r ∈ Finset.range (m k_last - tuple r_prev),
          (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
            (1 / ((n_last + tuple r_prev + r : ℕ) : ℝ)) :=
        Finset.sum_nonneg fun r _ ↦
          mul_nonneg (div_nonneg (meanHarmonicWeight_pos hΛ (Nat.succ_pos r)).le (by positivity))
            (by positivity)
      positivity]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun tuple _ ↦ by ring
  let Ψ : (Fin (q + 1) → ℕ) → Σ _ : ℕ, (Fin q → ℕ) :=
    fun tuple ↦ ⟨tuple r_prev, fun r' : Fin q ↦ tuple r'.castSucc⟩
  have hΨ_inj : Function.Injective Ψ := fun t₁ t₂ heq ↦ by
    have h1 : t₁ r_prev = t₂ r_prev := congrArg Sigma.fst heq
    have h2 : (fun r' : Fin q ↦ t₁ r'.castSucc) = (fun r' : Fin q ↦ t₂ r'.castSucc) :=
      eq_of_heq (Sigma.mk.inj heq).2
    ext r; induction r using Fin.lastCases with
    | last => exact h1
    | cast r' => exact congrFun h2 r'
  have hΨ_mem : ∀ tuple ∈ T_σ, (Ψ tuple).1 ∈ Finset.range (m k_prev) ∧
      (Ψ tuple).2 ∈ Fintype.piFinset (fun _ : Fin q ↦ Finset.Icc 0 (Ψ tuple).1) :=
    fun tuple htuple ↦ by
      rcases Finset.mem_filter.mp htuple with ⟨htuple_box, htuple_mono⟩
      rw [Fintype.mem_piFinset] at htuple_box
      exact ⟨by simpa [Ψ, k_prev, r_prev] using htuple_box r_prev,
        Fintype.mem_piFinset.mpr fun r' ↦
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, htuple_mono (Fin.le_last r'.castSucc)⟩⟩
  let cutFactor : ℕ × ℕ → ℝ := fun p ↦
    if p ∈ Finset.range K ×ˢ Finset.range K then (2 * (K : ℝ)) / (n : ℝ) else 1
  have hcut_nn : ∀ p : ℕ × ℕ, 0 ≤ cutFactor p := fun p ↦ by
    dsimp [cutFactor]; split_ifs <;> positivity
  have hcut_le : ∀ p : ℕ × ℕ, majorantTerm Λ q p.1 p.2 1 * cutFactor p ≤
      ((2 * (K : ℝ)) / (n : ℝ)) * majorantTerm Λ q p.1 p.2 1 +
        (if p ∈ Finset.range K ×ˢ Finset.range K then 0 else majorantTerm Λ q p.1 p.2 1) := by
    intro p; dsimp [cutFactor]
    have h_nn := majorantTerm_nonneg hΛ q p.1 p.2 1
    by_cases hp_mem : p ∈ Finset.range K ×ˢ Finset.range K
    · simp only [hp_mem, ↓reduceIte, add_zero]; ring_nf; exact le_rfl
    · simp only [hp_mem, ↓reduceIte, mul_one]
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) h_nn)
  have hsum_T_le :
      ∑ tuple ∈ T_σ, tupleWeight tuple *
        ∑ r ∈ Finset.range (m k_last - tuple r_prev),
          (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
            (1 / ((n_last + tuple r_prev + r : ℕ) : ℝ)) ≤
      ∑ p ∈ Finset.range (m k_last) ×ˢ Finset.range (m k_prev),
        majorantTerm Λ q p.1 p.2 1 * cutFactor p := by
    have h1 :
        ∑ tuple ∈ T_σ, tupleWeight tuple *
          ∑ r ∈ Finset.range (m k_last - tuple r_prev),
            (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
              (1 / ((n_last + tuple r_prev + r : ℕ) : ℝ)) ≤
        ∑ tuple ∈ T_σ, (∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ))) *
          ∑ r ∈ Finset.range (m k_last),
            majorantTerm Λ 0 r (tuple r_prev) 1 * cutFactor (r, tuple r_prev) := by
      refine Finset.sum_le_sum fun tuple htuple ↦ ?_
      have htuple_mono := (Finset.mem_filter.mp htuple).2
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ r ∈ Finset.range (m k_last - tuple r_prev),
              tupleWeight tuple *
                ((meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
                  (1 / ((n_last + tuple r_prev + r : ℕ) : ℝ)))
          ≤ ∑ r ∈ Finset.range (m k_last - tuple r_prev),
              (∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ))) *
                (majorantTerm Λ 0 r (tuple r_prev) 1 * cutFactor (r, tuple r_prev)) :=
            Finset.sum_le_sum fun r _ ↦ by
              have hcut_eq := tuple_majorant_cutoff_le hΛ α hcard_eq π k hk hn K tuple htuple_mono r
              simpa [tupleWeight, n_last, r_prev, mul_assoc, cutFactor,
                Finset.mem_product, Finset.mem_range] using hcut_eq
        _ ≤ ∑ r ∈ Finset.range (m k_last),
              (∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ))) *
                (majorantTerm Λ 0 r (tuple r_prev) 1 * cutFactor (r, tuple r_prev)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.sub_le (m k_last) (tuple r_prev)))
              fun r _ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
                (mul_nonneg (majorantTerm_nonneg hΛ 0 r (tuple r_prev) 1) (hcut_nn _))
    have hsigma_eq :
        (∑ p ∈ (Finset.range (m k_prev)).sigma
            (fun s ↦ Fintype.piFinset (fun _ : Fin q ↦ Finset.Icc 0 s)),
          (∏ r' : Fin q, (1 / ((p.2 r' + 1 : ℕ) : ℝ))) *
            ∑ r ∈ Finset.range (m k_last), majorantTerm Λ 0 r p.1 1 * cutFactor (r, p.1)) =
        ∑ s ∈ Finset.range (m k_prev),
          (∑ τ ∈ Fintype.piFinset (fun _ : Fin q ↦ Finset.Icc 0 s),
            ∏ r' : Fin q, (1 / ((τ r' + 1 : ℕ) : ℝ))) *
            ∑ r ∈ Finset.range (m k_last), majorantTerm Λ 0 r s 1 * cutFactor (r, s) := by
      have hsig :
          (∑ p ∈ (Finset.range (m k_prev)).sigma
              (fun s ↦ Fintype.piFinset (fun _ : Fin q ↦ Finset.Icc 0 s)),
            (∏ r' : Fin q, (1 / ((p.2 r' + 1 : ℕ) : ℝ))) *
              ∑ r ∈ Finset.range (m k_last), majorantTerm Λ 0 r p.1 1 * cutFactor (r, p.1)) =
          ∑ s ∈ Finset.range (m k_prev),
            ∑ τ ∈ Fintype.piFinset (fun _ : Fin q ↦ Finset.Icc 0 s),
              (∏ r' : Fin q, (1 / ((τ r' + 1 : ℕ) : ℝ))) *
                ∑ r ∈ Finset.range (m k_last), majorantTerm Λ 0 r s 1 * cutFactor (r, s) :=
        (Finset.sum_sigma' (Finset.range (m k_prev))
          (fun s ↦ Fintype.piFinset (fun _ : Fin q ↦ Finset.Icc 0 s))
          (fun s τ ↦ (∏ r' : Fin q, (1 / ((τ r' + 1 : ℕ) : ℝ))) *
            ∑ r ∈ Finset.range (m k_last), majorantTerm Λ 0 r s 1 * cutFactor (r, s))).symm
      rw [hsig]
      exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
    have h2 :
        ∑ tuple ∈ T_σ, (∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ))) *
          ∑ r ∈ Finset.range (m k_last),
            majorantTerm Λ 0 r (tuple r_prev) 1 * cutFactor (r, tuple r_prev) ≤
        ∑ s ∈ Finset.range (m k_prev),
          (1 + Real.log ((s + 1 : ℕ) : ℝ)) ^ q *
            ∑ r ∈ Finset.range (m k_last), majorantTerm Λ 0 r s 1 * cutFactor (r, s) := by
      calc ∑ tuple ∈ T_σ, (∏ r' : Fin q, (1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ))) *
              ∑ r ∈ Finset.range (m k_last),
                majorantTerm Λ 0 r (tuple r_prev) 1 * cutFactor (r, tuple r_prev)
          = ∑ p ∈ T_σ.image Ψ, (∏ r' : Fin q, (1 / ((p.2 r' + 1 : ℕ) : ℝ))) *
              ∑ r ∈ Finset.range (m k_last), majorantTerm Λ 0 r p.1 1 * cutFactor (r, p.1) := by
            rw [Finset.sum_image (f := fun p : Σ _ : ℕ, (Fin q → ℕ) ↦
              (∏ r' : Fin q, (1 / ((p.2 r' + 1 : ℕ) : ℝ))) *
                ∑ r ∈ Finset.range (m k_last), majorantTerm Λ 0 r p.1 1 * cutFactor (r, p.1))
              (fun t₁ _ t₂ _ h ↦ hΨ_inj h)]
        _ ≤ ∑ p ∈ (Finset.range (m k_prev)).sigma
                (fun s ↦ Fintype.piFinset (fun _ : Fin q ↦ Finset.Icc 0 s)),
              (∏ r' : Fin q, (1 / ((p.2 r' + 1 : ℕ) : ℝ))) *
                ∑ r ∈ Finset.range (m k_last), majorantTerm Λ 0 r p.1 1 * cutFactor (r, p.1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
              rcases Finset.mem_image.mp hp with ⟨tuple, htuple, rfl⟩
              rw [Finset.mem_sigma]; exact hΨ_mem tuple htuple) fun p _ _ ↦
              mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
                (Finset.sum_nonneg fun r _ ↦
                  mul_nonneg (majorantTerm_nonneg hΛ 0 r p.1 1) (hcut_nn _))
        _ = ∑ s ∈ Finset.range (m k_prev),
              (∑ τ ∈ Fintype.piFinset (fun _ : Fin q ↦ Finset.Icc 0 s),
                ∏ r' : Fin q, (1 / ((τ r' + 1 : ℕ) : ℝ))) *
                ∑ r ∈ Finset.range (m k_last), majorantTerm Λ 0 r s 1 * cutFactor (r, s) :=
            hsigma_eq
        _ = ∑ s ∈ Finset.range (m k_prev),
              (∑ j ∈ Finset.Icc 0 s, (1 / ((j + 1 : ℕ) : ℝ))) ^ q *
                ∑ r ∈ Finset.range (m k_last), majorantTerm Λ 0 r s 1 * cutFactor (r, s) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← Finset.sum_pow' (Finset.Icc 0 s) (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) q]
        _ ≤ ∑ s ∈ Finset.range (m k_prev),
              (1 + Real.log ((s + 1 : ℕ) : ℝ)) ^ q *
                ∑ r ∈ Finset.range (m k_last), majorantTerm Λ 0 r s 1 * cutFactor (r, s) := by
            refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
                (harmonic_Icc_le_one_add_log s) q)
              (Finset.sum_nonneg fun r _ ↦
                mul_nonneg (majorantTerm_nonneg hΛ 0 r s 1) (hcut_nn _))
    have h3 :
        ∑ s ∈ Finset.range (m k_prev),
          (1 + Real.log ((s + 1 : ℕ) : ℝ)) ^ q *
            ∑ r ∈ Finset.range (m k_last), majorantTerm Λ 0 r s 1 * cutFactor (r, s) =
        ∑ p ∈ Finset.range (m k_last) ×ˢ Finset.range (m k_prev),
          majorantTerm Λ q p.1 p.2 1 * cutFactor p := by
      rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [majorantTerm_def, majorantTerm_def]; simp only [pow_zero]; ring
    exact h1.trans (h2.trans_eq h3)
  have hsum_tail_le :
      ∑ p ∈ Finset.range (m k_last) ×ˢ Finset.range (m k_prev),
        majorantTerm Λ q p.1 p.2 1 * cutFactor p ≤
      ((2 * (K : ℝ)) / (n : ℝ)) * ∑' p : ℕ × ℕ, majorantTerm Λ q p.1 p.2 1 +
        ∑' p : ℕ × ℕ,
          if p ∈ Finset.range K ×ˢ Finset.range K then 0 else majorantTerm Λ q p.1 p.2 1 := by
    have h_tail_sum : Summable (fun p : ℕ × ℕ ↦
        if p ∈ Finset.range K ×ˢ Finset.range K then 0 else majorantTerm Λ q p.1 p.2 1) :=
      Summable.of_nonneg_of_le
        (fun p ↦ by split_ifs <;> [exact le_rfl; exact majorantTerm_nonneg hΛ q p.1 p.2 1])
        (fun p ↦ by split_ifs <;> [exact majorantTerm_nonneg hΛ q p.1 p.2 1; exact le_rfl])
        hb_prod
    have h_sum_split :
        ∑ p ∈ Finset.range (m k_last) ×ˢ Finset.range (m k_prev),
          majorantTerm Λ q p.1 p.2 1 * cutFactor p ≤
        ∑ p ∈ Finset.range (m k_last) ×ˢ Finset.range (m k_prev),
          (((2 * (K : ℝ)) / (n : ℝ)) * majorantTerm Λ q p.1 p.2 1 +
            (if p ∈ Finset.range K ×ˢ Finset.range K then 0 else majorantTerm Λ q p.1 p.2 1)) :=
      Finset.sum_le_sum fun p _ ↦ hcut_le p
    refine h_sum_split.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (hb_prod.sum_le_tsum _ fun p _ ↦ majorantTerm_nonneg hΛ q p.1 p.2 1) (by positivity))
      (h_tail_sum.sum_le_tsum _ fun p _ ↦ by
        split_ifs <;> [exact le_rfl; exact majorantTerm_nonneg hΛ q p.1 p.2 1])
  have hpow_eq : q + 1 = α.card - 1 := by omega
  calc ∑ g ∈ S_σ, term g
      ≤ ENNReal.ofReal ((2 ^ (q + 1) * M) * ∑ tuple ∈ T_σ, tupleWeight tuple *
          ∑ r ∈ Finset.range (m k_last - tuple r_prev),
            (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) *
              (1 / ((n_last + tuple r_prev + r : ℕ) : ℝ))) := hS_le.trans hinner
    _ ≤ ENNReal.ofReal ((2 ^ (α.card - 1) * M) *
          ((((2 * (K : ℝ)) / (n : ℝ)) * ∑' p : ℕ × ℕ, majorantTerm Λ q p.1 p.2 1) +
           ∑' p : ℕ × ℕ,
             if p ∈ Finset.range K ×ˢ Finset.range K then 0 else majorantTerm Λ q p.1 p.2 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← hpow_eq]
        exact mul_le_mul_of_nonneg_left (hsum_T_le.trans hsum_tail_le) (by positivity)

private theorem shifted_indexSetVariation_cutoff_le {d : ℕ} {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (f : (Fin d → ℝ) → ℝ) (M : ℝ) (hM_nn : 0 ≤ M)
    (hM : ∀ i : Fin d, indexSetVariation (fun _ ↦ Λ) {i} f ≤ ENNReal.ofReal M)
    (α : Finset (Fin d)) (hp : 2 ≤ α.card) (k : Fin d) (hk : k ∈ α)
    {n : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (hb_prod : Summable (fun p : ℕ × ℕ ↦ majorantTerm Λ (α.card - 2) p.1 p.2 1)) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k n f ≤
      ENNReal.ofReal (((Nat.factorial α.card : ℝ) * (2 ^ (α.card - 1) * M)) *
        ((((2 * (K : ℝ)) / (n : ℝ)) *
          ∑' p : ℕ × ℕ, majorantTerm Λ (α.card - 2) p.1 p.2 1) +
         ∑' p : ℕ × ℕ,
           if p ∈ Finset.range K ×ˢ Finset.range K then 0
           else majorantTerm Λ (α.card - 2) p.1 p.2 1)) := by
  change LambdaVariation.shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k n f ≤ _
  rw [LambdaVariation.shiftedIndexSetVariation_def, LambdaVariation.indexSetVariation_def]
  refine iSup₂_le fun x hx ↦ ?_
  rw [LambdaVariation.sliceVariation_def]
  refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
  rw [LambdaVariation.variationFiniteSum_def]
  let Λ_shift : Fin d → ℕ → ℝ :=
    Function.update (fun _ : Fin d ↦ harmonicSeq) k (shiftSeq harmonicSeq n)
  let e : Fin α.card ≃ α := α.equivFin.symm
  let idx : Equiv.Perm (Fin α.card) → Fin α.card → Fin d := fun σ r ↦ (e (σ r)).1
  let S_σ : Equiv.Perm (Fin α.card) → Finset (Fin d → ℕ) := fun σ ↦
    (boxIndexFinset α m).filter (fun g ↦ Monotone (fun r : Fin α.card ↦ g (idx σ r)))
  have hcov : boxIndexFinset α m ⊆ Finset.univ.biUnion S_σ := fun g hg ↦ by
    obtain ⟨σ, hσ⟩ := exists_perm_monotone (fun r : Fin α.card ↦ g (e r).1)
    exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ σ,
      Finset.mem_filter.mpr ⟨hg, fun _ _ hr ↦ hσ hr⟩⟩
  let term : (Fin d → ℕ) → ℝ≥0∞ := fun g ↦ ENNReal.ofReal
    (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| / ∏ j ∈ α, |Λ_shift j (g j + 1)|)
  let tailSum : ℝ := (((2 * (K : ℝ)) / (n : ℝ)) *
      ∑' p : ℕ × ℕ, majorantTerm Λ (α.card - 2) p.1 p.2 1) +
    ∑' p : ℕ × ℕ,
      if p ∈ Finset.range K ×ˢ Finset.range K then 0 else majorantTerm Λ (α.card - 2) p.1 p.2 1
  calc ∑ g ∈ boxIndexFinset α m, term g
      ≤ ∑ g ∈ Finset.univ.biUnion S_σ, term g := Finset.sum_le_sum_of_subset hcov
    _ ≤ ∑ σ : Equiv.Perm (Fin α.card), ∑ g ∈ S_σ σ, term g :=
        sum_biUnion_le_sum Finset.univ S_σ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin α.card), ENNReal.ofReal ((2 ^ (α.card - 1) * M) * tailSum) :=
        Finset.sum_le_sum fun σ _ ↦
          shifted_perm_sum_le hΛ f M hM_nn hM α hp k hk hn K m a b hab hx σ hb_prod
    _ = ENNReal.ofReal (((Nat.factorial α.card : ℝ) * (2 ^ (α.card - 1) * M)) * tailSum) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc]

private theorem exists_cutoff_tail_lt (b : ℕ × ℕ → ℝ) (hb_nn : ∀ p, 0 ≤ b p)
    (hb_sum : Summable b) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, (∑' p : ℕ × ℕ, if p ∈ Finset.range K ×ˢ Finset.range K then 0 else b p) < ε := by
  have hhas : Tendsto (fun F : Finset (ℕ × ℕ) ↦ ∑ p ∈ F, b p) atTop (𝓝 (∑' p, b p)) :=
    hb_sum.hasSum
  obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.1 hhas).1 (∑' p, b p - ε) (by linarith))
  let K : ℕ := F₀.sup (fun p ↦ max p.1 p.2) + 1
  have hF₀_sub : F₀ ⊆ Finset.range K ×ˢ Finset.range K := fun p hp ↦ by
    have hle := Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨lt_of_le_of_lt ((le_max_left _ _).trans hle) (Nat.lt_succ_self _),
      lt_of_le_of_lt ((le_max_right _ _).trans hle) (Nat.lt_succ_self _)⟩
  have hsum_le : ∑ p ∈ F₀, b p ≤ ∑ p ∈ Finset.range K ×ˢ Finset.range K, b p :=
    Finset.sum_le_sum_of_subset_of_nonneg hF₀_sub fun p _ _ ↦ hb_nn p
  have hK_gt : ∑' p, b p - ε < ∑ p ∈ Finset.range K ×ˢ Finset.range K, b p :=
    (hF₀ F₀ le_rfl).trans_le hsum_le
  let g : ℕ × ℕ → ℝ := fun p ↦ if p ∈ Finset.range K ×ˢ Finset.range K then 0 else b p
  let fK : ℕ × ℕ → ℝ := fun p ↦ if p ∈ Finset.range K ×ˢ Finset.range K then b p else 0
  have hfK_sum : Summable fK :=
    Summable.of_nonneg_of_le (fun p ↦ by dsimp [fK]; split_ifs <;> [exact hb_nn p; exact le_rfl])
      (fun p ↦ by dsimp [fK]; split_ifs <;> [exact le_rfl; exact hb_nn p]) hb_sum
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le (fun p ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; exact hb_nn p])
      (fun p ↦ by dsimp [g]; split_ifs <;> [exact hb_nn p; exact le_rfl]) hb_sum
  have hfg_eq : ∀ p, fK p + g p = b p := fun p ↦ by
    dsimp [fK, g]; split_ifs <;> ring
  have hfK_tsum : ∑' p, fK p = ∑ p ∈ Finset.range K ×ˢ Finset.range K, b p := by
    rw [tsum_eq_sum (s := Finset.range K ×ˢ Finset.range K)
      (fun p hp ↦ by dsimp [fK]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hp)]
    exact Finset.sum_congr rfl fun p hp ↦ by
      dsimp [fK]; exact ite_eq_left_iff.mpr fun h ↦ absurd hp h
  have hadd : ∑' p, fK p + ∑' p, g p = ∑' p, b p := by
    rw [← hfK_sum.tsum_add hg_sum]; exact tsum_congr hfg_eq
  refine ⟨K, by linarith⟩

/-- **Main Bridge Theorem** (`arXiv:1210.4440v1`):
For any dimension $d \ge 2$ and any proper weight sequence $\Lambda = \{\lambda_n\}_{n=1}^\infty$
with mean harmonic weights $\mu_m = m / \sum_{s=1}^m \lambda_s^{-1}$, if
$\sum_{m=1}^\infty \mu_m \log^{d-1} m / m^2 < \infty$, then $PBV_\Lambda \subseteq CV_H$ on $T^d$
without assuming monotonicity of $\lambda_n / n$. -/
theorem pbvLambda_subset_cvH_of_mu_summable {d : ℕ} (hd : 2 ≤ d) {Λ : ℕ → ℝ}
    (hΛ : IsProperLambdaSeq Λ)
    (hmu : Summable (fun m : ℕ ↦
      meanHarmonicWeight Λ (m + 1) * Real.log ((m + 1 : ℕ) : ℝ) ^ (d - 1) /
        ((m + 1 : ℕ) : ℝ) ^ 2)) :
    PBVLambda d Λ ⊆ CVH d := by
  intro f hf
  rw [mem_pbvLambda_iff_forall] at hf
  let M : ℝ := ∑ i : Fin d, (indexSetVariation (fun _ ↦ Λ) {i} f).toReal
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hM : ∀ i : Fin d, indexSetVariation (fun _ ↦ Λ) {i} f ≤ ENNReal.ofReal M := fun i ↦ by
    change LambdaVariation.indexSetVariation (fun _ ↦ Λ) {i} f ≤ ENNReal.ofReal M
    rw [← ENNReal.ofReal_toReal (hf i).ne]
    exact ENNReal.ofReal_le_ofReal
      (Finset.single_le_sum (f := fun j : Fin d ↦ (indexSetVariation (fun _ ↦ Λ) {j} f).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i))
  have h_tend : ∀ (α : Finset (Fin d)), α.Nonempty → ∀ k ∈ α,
      Tendsto (fun n : ℕ ↦ shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k n f)
        atTop (𝓝 0) := by
    intro α hα k hk
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    let δ₀ : ℝ := (min 1 δ).toReal
    have hδ₀_pos : 0 < δ₀ :=
      ENNReal.toReal_pos (lt_min zero_lt_one hδ).ne'
        (min_lt_iff.mpr (Or.inl ENNReal.one_lt_top)).ne
    have hδ₀_le : ENNReal.ofReal δ₀ ≤ δ := by
      calc ENNReal.ofReal δ₀ = min 1 δ :=
            ENNReal.ofReal_toReal (min_lt_iff.mpr (Or.inl ENNReal.one_lt_top)).ne
        _ ≤ δ := min_le_right 1 δ
    rcases Nat.lt_trichotomy α.card 1 with h0 | h1 | hp2
    · have hc0 : α.card = 0 := by omega
      rw [Finset.card_eq_zero] at hc0; subst hc0; exact absurd hα Finset.not_nonempty_empty
    · obtain ⟨k₀, rfl⟩ := Finset.card_eq_one.mp h1
      have hk_eq : k = k₀ := Finset.mem_singleton.mp hk; subst hk_eq
      obtain ⟨hb_sum, htend_s⟩ := singleton_majorant_summable_and_tendsto hΛ hmu
      have hmul_tend : Tendsto (fun n : ℕ ↦ M * ∑' r : ℕ,
          (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) * (1 / ((n + r : ℕ) : ℝ)))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul htend_s
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.1 hmul_tend).2 δ₀ hδ₀_pos)
      refine ⟨max 1 N₁, fun n hn ↦ ?_⟩
      have hvar_le :=
        shifted_singleton_le hΛ f k hM_nn (hM k) (le_max_left 1 N₁ |>.trans hn) hb_sum
      refine hvar_le.trans ?_
      exact (ENNReal.ofReal_le_ofReal (hN₁ n (le_max_right 1 N₁ |>.trans hn)).le).trans hδ₀_le
    · have hq_le : α.card - 2 ≤ d - 2 := by
        have := (Finset.card_le_univ α).trans_eq (Fintype.card_fin d); omega
      have hb_prod := majorant_double_summable hd hq_le hΛ hmu
      let Cα : ℝ := (Nat.factorial α.card : ℝ) * (2 ^ (α.card - 1) * M) + 1
      have hCα_pos : 0 < Cα := by positivity
      have hCα_le : (Nat.factorial α.card : ℝ) * (2 ^ (α.card - 1) * M) ≤ Cα := by linarith
      obtain ⟨K, hK⟩ := exists_cutoff_tail_lt
        (fun p : ℕ × ℕ ↦ majorantTerm Λ (α.card - 2) p.1 p.2 1)
        (fun p ↦ majorantTerm_nonneg hΛ _ p.1 p.2 1) hb_prod (by positivity : 0 < δ₀ / (2 * Cα))
      let S_all : ℝ := ∑' p : ℕ × ℕ, majorantTerm Λ (α.card - 2) p.1 p.2 1
      have hS_nn : 0 ≤ S_all := tsum_nonneg fun p ↦ majorantTerm_nonneg hΛ _ p.1 p.2 1
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (4 * Cα * (K : ℝ) * S_all / δ₀ + 1)
      refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
      have hn_real : 4 * Cα * (K : ℝ) * S_all / δ₀ < (n : ℝ) := by
        have h1 : 4 * Cα * (K : ℝ) * S_all / δ₀ + 1 ≤ (n : ℝ) :=
          hN₀.trans (by exact_mod_cast (le_max_right 1 N₀).trans hn)
        linarith
      have hfirst : ((2 * (K : ℝ)) / (n : ℝ)) * S_all ≤ δ₀ / (2 * Cα) := by
        by_cases hKS : (K : ℝ) * S_all = 0
        · have : ((2 * (K : ℝ)) / (n : ℝ)) * S_all = 0 := by
            calc ((2 * (K : ℝ)) / (n : ℝ)) * S_all = (2 / (n : ℝ)) * ((K : ℝ) * S_all) := by ring
              _ = 0 := by rw [hKS, mul_zero]
          rw [this]; positivity
        · have hKS_pos : 0 < (K : ℝ) * S_all :=
            lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg K) hS_nn) (Ne.symm hKS)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hn_pos (by positivity)]
          have h1 : 4 * Cα * (K : ℝ) * S_all < (n : ℝ) * δ₀ := (div_lt_iff₀ hδ₀_pos).mp hn_real
          calc (2 * (K : ℝ)) * S_all * (2 * Cα) = 4 * Cα * (K : ℝ) * S_all := by ring
            _ ≤ (n : ℝ) * δ₀ := h1.le
            _ = δ₀ * (n : ℝ) := mul_comm (n : ℝ) δ₀
      have hvar_le := shifted_indexSetVariation_cutoff_le hΛ f M hM_nn hM α hp2 k hk hn1 K hb_prod
      have hbound : ((Nat.factorial α.card : ℝ) * (2 ^ (α.card - 1) * M)) *
          ((((2 * (K : ℝ)) / (n : ℝ)) * S_all) +
           ∑' p : ℕ × ℕ,
             if p ∈ Finset.range K ×ˢ Finset.range K then 0
             else majorantTerm Λ (α.card - 2) p.1 p.2 1) ≤ δ₀ := by
        have htail_nn : 0 ≤ ∑' p : ℕ × ℕ,
            if p ∈ Finset.range K ×ˢ Finset.range K then 0
            else majorantTerm Λ (α.card - 2) p.1 p.2 1 :=
          tsum_nonneg fun p ↦ by
            split_ifs <;> [exact le_rfl; exact majorantTerm_nonneg hΛ _ p.1 p.2 1]
        calc ((Nat.factorial α.card : ℝ) * (2 ^ (α.card - 1) * M)) *
              ((((2 * (K : ℝ)) / (n : ℝ)) * S_all) +
               ∑' p : ℕ × ℕ,
                 if p ∈ Finset.range K ×ˢ Finset.range K then 0
                 else majorantTerm Λ (α.card - 2) p.1 p.2 1)
            ≤ Cα * (δ₀ / (2 * Cα) + δ₀ / (2 * Cα)) := by
              refine mul_le_mul hCα_le (add_le_add hfirst hK.le) (by positivity) hCα_pos.le
          _ = δ₀ := by field_simp [hCα_pos.ne']; ring
      exact hvar_le.trans ((ENNReal.ofReal_le_ofReal hbound).trans hδ₀_le)
  have h_bvh : f ∈ BVH d := by
    rw [mem_bvH_iff, mem_bvLambda_iff_forall_nonempty]
    intro α hα
    obtain ⟨k, hk⟩ := hα
    have hk_tend := h_tend α ⟨k, hk⟩ k hk
    rw [ENNReal.tendsto_atTop_zero] at hk_tend
    obtain ⟨N, hN⟩ := hk_tend 1 zero_lt_one
    have hshift_fin : shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k (max 1 N) f ≤ 1 :=
      hN (max 1 N) (le_max_right 1 N)
    have hcomp := indexSetVariation_le_of_inv_le
      (Λ := fun _ : Fin d ↦ harmonicSeq)
      (Γ := Function.update (fun _ : Fin d ↦ harmonicSeq) k (shiftSeq harmonicSeq (max 1 N)))
      (α := α)
      (c := fun j ↦ if j = k then ((max 1 N : ℕ) : ℝ) else 1)
      (fun j _ ↦ by split_ifs <;> positivity)
      (fun j _ s hs ↦ by
        by_cases hjk : j = k
        · subst hjk
          simp only [Function.update_self, shiftSeq_apply, harmonicSeq_apply, ↓reduceIte]
          have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
          have hns_pos : (0 : ℝ) < ((max 1 N + s - 1 : ℕ) : ℝ) := by
            have : 1 ≤ max 1 N + s - 1 := by omega
            positivity
          rw [abs_of_pos hs_pos, abs_of_pos hns_pos, inv_le_iff_one_le_mul₀ hs_pos]
          have hnat : max 1 N + s - 1 ≤ max 1 N * s := by
            let M₁ := max 1 N
            change M₁ + s - 1 ≤ M₁ * s
            have h1 : 1 ≤ M₁ := le_max_left 1 N
            rcases Nat.eq_or_lt_of_le h1 with hm1 | hm2
            · rw [← hm1]; omega
            · rcases Nat.eq_or_lt_of_le hs with hs1 | hs2
              · rw [← hs1]; omega
              · have hmax_le : M₁ + s ≤ 2 * max M₁ s := by omega
                have h2max : 2 * max M₁ s ≤ M₁ * s := by
                  rcases le_total M₁ s with hms | hsm
                  · rw [max_eq_right hms]; exact Nat.mul_le_mul_right s hm2
                  · rw [max_eq_left hsm, mul_comm 2 M₁]; exact Nat.mul_le_mul_left M₁ hs2
                omega
          have hcast : ((max 1 N + s - 1 : ℕ) : ℝ) ≤ ((max 1 N : ℕ) : ℝ) * (s : ℝ) := by
            exact_mod_cast hnat
          calc (1 : ℝ) = ((max 1 N + s - 1 : ℕ) : ℝ)⁻¹ * ((max 1 N + s - 1 : ℕ) : ℝ) :=
                (inv_mul_cancel₀ hns_pos.ne').symm
            _ ≤ ((max 1 N + s - 1 : ℕ) : ℝ)⁻¹ * (((max 1 N : ℕ) : ℝ) * (s : ℝ)) :=
                mul_le_mul_of_nonneg_left hcast (by positivity)
            _ = ((max 1 N : ℕ) : ℝ) * ((max 1 N + s - 1 : ℕ) : ℝ)⁻¹ * (s : ℝ) := by ring
        · simp only [Function.update_of_ne hjk, hjk, ↓reduceIte, one_mul, le_refl]) f
    change LambdaVariation.indexSetVariation (fun _ ↦ harmonicSeq) α f < ⊤
    have hcomp' : LambdaVariation.indexSetVariation (fun _ ↦ harmonicSeq) α f ≤
        (∏ j ∈ α, ENNReal.ofReal (if j = k then ((max 1 N : ℕ) : ℝ) else 1)) *
          shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k (max 1 N) f := by
      change LambdaVariation.indexSetVariation (fun _ ↦ harmonicSeq) α f ≤
        (∏ j ∈ α, ENNReal.ofReal (if j = k then ((max 1 N : ℕ) : ℝ) else 1)) *
          LambdaVariation.shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k (max 1 N) f
      rw [LambdaVariation.shiftedIndexSetVariation_def]
      exact hcomp
    refine lt_of_le_of_lt hcomp' (ENNReal.mul_lt_top ?_ (hshift_fin.trans_lt ENNReal.one_lt_top))
    exact ENNReal.prod_lt_top (fun _ _ ↦ ENNReal.ofReal_lt_top)
  rw [mem_cvH_iff, mem_cvLambda_iff]
  exact ⟨mem_bvH_iff.mp h_bvh, h_tend⟩

end Papers.arxiv_1210_4440

end
end
