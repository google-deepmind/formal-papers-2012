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

import PaperLib.Analysis.Fourier.MultipleFourier.LambdaConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1210_4440.Defs
public import Papers.arxiv_1210_4440.VariationInclusions

/-!
# Harmonic Variation Bridges and Partial-to-Total Variation Embeddings on $T^d$

Formalization of Remark 1, Theorem A, Theorem 1, and Corollary 1 from Section 1 of
U. Goginava and A. Sahakian, *"On the convergence of multiple Fourier series of functions
of bounded partial generalized variation"* (`arXiv:1210.4440v1`):

* **Remark 1** (`remark_1_totalVariation_count`, `remark_1_partialVariation_count`,
  `main.tex`, lines 207–209)
* **Theorem A(1)–(3)** (`theorem_A_1`, `cvH_subset_iUnion_bvLambda_isLittleOHarmonic`,
  `theorem_A_2`, `theorem_A_3`, `main.tex`, lines 214–228)
* **Theorem 1** (`theorem_1`, `main.tex`, lines 236–247) and **Corollary 1**
  (`corollary_1`, `main.tex`, lines 312–315)
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset LambdaVariation
open scoped ENNReal

/-! ## Remark 1 and Theorem A(1) -/

/-- **Remark 1** (total variation index count, `main.tex`, lines 207–209):
the number of nonempty coordinate subsets $\alpha \subseteq \{1, \ldots, d\}$ is $2^d - 1$. -/
theorem remark_1_totalVariation_count (d : ℕ) : (nonemptyIndexSets d).card = 2 ^ d - 1 :=
  card_nonemptyIndexSets_eq d

/-- **Remark 1** (partial variation index count, `main.tex`, lines 207–209):
the number of singleton coordinate subsets $\{i\} \subseteq \{1, \ldots, d\}$ is $d$. -/
theorem remark_1_partialVariation_count (d : ℕ) :
    ((Finset.univ : Finset (Fin d)).image (fun i : Fin d ↦ ({i} : Finset (Fin d)))).card = d :=
  card_singleton_indexSets_eq d

/-- **Theorem A(1)** (Dragoshanskiĭ, `main.tex`, lines 215–216):
in dimension $d = 2$, $BV_H = CV_H$. -/
theorem theorem_A_1 : BVH 2 = CVH 2 :=
  MultipleFourier.dragoshanskii_bvH_eq_cvH_two

/-! ## Theorem A(2): Converse Bakhvalov Embedding -/

private theorem nat_add_one_le_of_strictMono {N : ℕ → ℕ} (hN0 : N 0 = 1)
    (hN : StrictMono N) : ∀ r : ℕ, r + 1 ≤ N r
  | 0 => hN0.ge
  | r + 1 => Nat.succ_le_of_lt
      ((nat_add_one_le_of_strictMono hN0 hN r).trans_lt (hN (Nat.lt_succ_self r)))

private def bucketIdx (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun r ↦ N r ≤ n)).sup id

private theorem bucketIdx_spec {N : ℕ → ℕ} (hN0 : N 0 = 1) (hN : StrictMono N)
    {n : ℕ} (hn : 1 ≤ n) : N (bucketIdx N n) ≤ n ∧ n < N (bucketIdx N n + 1) := by
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun r ↦ N r ≤ n)
  obtain ⟨r₀, hr₀, hsup⟩ := Finset.exists_mem_eq_sup S
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hN0.trans_le hn⟩⟩ id
  refine ⟨by rw [show bucketIdx N n = r₀ from hsup]; exact (Finset.mem_filter.mp hr₀).2, ?_⟩
  by_contra hnot; push Not at hnot
  have h1 := nat_add_one_le_of_strictMono hN0 hN (bucketIdx N n + 1)
  have hle : bucketIdx N n + 1 ≤ bucketIdx N n := Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩ : bucketIdx N n + 1 ∈ S)
  omega

private theorem bucketIdx_mono (N : ℕ → ℕ) : Monotone (bucketIdx N) := fun _ _ hmn ↦
  Finset.sup_mono fun _ hr ↦ by
    rw [Finset.mem_filter, Finset.mem_range] at hr ⊢; exact ⟨by omega, hr.2.trans hmn⟩

private theorem bucketIdx_self {N : ℕ → ℕ} (hN0 : N 0 = 1) (hN : StrictMono N) (k : ℕ) :
    bucketIdx N (N k) = k := by
  have h1 := nat_add_one_le_of_strictMono hN0 hN k
  exact le_antisymm (hN.le_iff_le.mp (bucketIdx_spec hN0 hN (by omega : 1 ≤ N k)).1)
    (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl⟩))

private theorem tendsto_bucketIdx {N : ℕ → ℕ} (hN0 : N 0 = 1) (hN : StrictMono N) :
    Tendsto (bucketIdx N) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨N b, fun _ hn ↦ (bucketIdx_self hN0 hN b) ▸ bucketIdx_mono N hn⟩

private theorem exists_strictMono_shift_bound {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : f ∈ CVH d) :
    ∃ N : ℕ → ℕ, N 0 = 1 ∧ StrictMono N ∧ ∀ r ≥ 1, ∀ α : Finset (Fin d), α.Nonempty → ∀ k ∈ α,
      shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k (N r) f ≤
        ENNReal.ofReal (1 / (((r + 1 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ r)) := by
  classical
  let pairs : Finset (Σ _ : Finset (Fin d), Fin d) := (nonemptyIndexSets d).sigma fun α ↦ α
  have hex : ∀ r : ℕ, ∃ M : ℕ, ∀ n ≥ M, ∀ α : Finset (Fin d), α.Nonempty → ∀ k ∈ α,
      shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k n f ≤
        ENNReal.ofReal (1 / (((r + 1 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ r)) := fun r ↦ by
    let ε : ℝ≥0∞ := ENNReal.ofReal (1 / (((r + 1 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ r))
    have hp : ∀ p : Σ _ : Finset (Fin d), Fin d, p ∈ pairs → ∃ M : ℕ,
        ∀ n ≥ M, shiftedIndexSetVariation (fun _ ↦ harmonicSeq) p.1 p.2 n f ≤ ε := fun p hp ↦ by
      rw [Finset.mem_sigma, mem_nonemptyIndexSets_iff] at hp
      exact ENNReal.tendsto_atTop_zero.mp ((mem_cvLambda_iff.mp (mem_cvH_iff.mp hf)).2
        p.1 hp.1 p.2 hp.2) ε (ENNReal.ofReal_pos.mpr (by positivity))
    refine ⟨pairs.attach.sup fun p ↦ Classical.choose (hp p.1 p.2), fun n hn α hα k hk ↦ ?_⟩
    have hmem : (⟨α, k⟩ : Σ _ : Finset (Fin d), Fin d) ∈ pairs :=
      Finset.mem_sigma.mpr ⟨mem_nonemptyIndexSets_iff.mpr hα, hk⟩
    exact Classical.choose_spec (hp _ hmem) n ((Finset.le_sup
      (f := fun p : {x // x ∈ pairs} ↦ Classical.choose (hp p.1 p.2))
      (Finset.mem_attach pairs ⟨⟨α, k⟩, hmem⟩)).trans hn)
  let N : ℕ → ℕ := Nat.rec 1 (fun r acc ↦ max (acc + 1) (Classical.choose (hex (r + 1))))
  refine ⟨N, rfl, strictMono_nat_of_lt_succ fun r ↦ by change N r < max (N r + 1) _; omega,
    fun r _ α hα k hk ↦ ?_⟩
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact Classical.choose_spec (hex (r' + 1)) (N (r' + 1)) (le_max_right _ _) α hα k hk

private theorem sum_biUnion_le_sum {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ≥0∞) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion_le : ∑ x ∈ t i ∪ s.biUnion t, f x ≤ ∑ x ∈ t i, f x + ∑ x ∈ s.biUnion t, f x := by
      have h1 := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      exact (le_add_of_le_of_nonneg le_rfl bot_le).trans_eq h1
    exact hunion_le.trans (add_le_add le_rfl ih)

private theorem cornerPoint_congr_on {d : ℕ} (α β : Finset (Fin d))
    {u₁ u₂ v₁ v₂ : Fin d → ℝ} (huv : ∀ j ∈ α, u₁ j = u₂ j ∧ v₁ j = v₂ j) (x : Fin d → ℝ) :
    cornerPoint α β u₁ v₁ x = cornerPoint α β u₂ v₂ x := by
  change LambdaVariation.cornerPoint α β u₁ v₁ x = LambdaVariation.cornerPoint α β u₂ v₂ x
  ext j; by_cases hjα : j ∈ α
  · by_cases hjβ : j ∈ β
    · rw [LambdaVariation.cornerPoint_apply_of_mem_of_mem hjα hjβ,
        LambdaVariation.cornerPoint_apply_of_mem_of_mem hjα hjβ, (huv j hjα).2]
    · rw [LambdaVariation.cornerPoint_apply_of_mem_of_notMem hjα hjβ,
        LambdaVariation.cornerPoint_apply_of_mem_of_notMem hjα hjβ, (huv j hjα).1]
  · rw [LambdaVariation.cornerPoint_apply_of_notMem hjα,
      LambdaVariation.cornerPoint_apply_of_notMem hjα]

private theorem mixedDiff_congr_on {d : ℕ} (f : (Fin d → ℝ) → ℝ) (α : Finset (Fin d))
    {u₁ u₂ v₁ v₂ : Fin d → ℝ} (huv : ∀ j ∈ α, u₁ j = u₂ j ∧ v₁ j = v₂ j) (x : Fin d → ℝ) :
    mixedDiff f α u₁ v₁ x = mixedDiff f α u₂ v₂ x := by
  change LambdaVariation.mixedDiff f α u₁ v₁ x = LambdaVariation.mixedDiff f α u₂ v₂ x
  rw [LambdaVariation.mixedDiff_def, LambdaVariation.mixedDiff_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [show LambdaVariation.cornerPoint α β u₁ v₁ x = cornerPoint α β u₁ v₁ x from rfl,
    show LambdaVariation.cornerPoint α β u₂ v₂ x = cornerPoint α β u₂ v₂ x from rfl,
    cornerPoint_congr_on α β huv x]

private theorem mixedDiff_selectEndpoint_congr {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (α : Finset (Fin d)) (m₁ m₂ : Fin d → ℕ)
    (a₁ : ∀ j : Fin d, Fin (m₁ j) → ℝ) (b₁ : ∀ j : Fin d, Fin (m₁ j) → ℝ)
    (a₂ : ∀ j : Fin d, Fin (m₂ j) → ℝ) (b₂ : ∀ j : Fin d, Fin (m₂ j) → ℝ)
    (g₁ g₂ : Fin d → ℕ) (hg₁ : ∀ j ∈ α, g₁ j < m₁ j) (hg₂ : ∀ j ∈ α, g₂ j < m₂ j)
    (hab : ∀ (j : Fin d) (hj : j ∈ α), a₁ j ⟨g₁ j, hg₁ j hj⟩ = a₂ j ⟨g₂ j, hg₂ j hj⟩ ∧
      b₁ j ⟨g₁ j, hg₁ j hj⟩ = b₂ j ⟨g₂ j, hg₂ j hj⟩) (x : Fin d → ℝ) :
    mixedDiff f α (selectEndpoint a₁ g₁) (selectEndpoint b₁ g₁) x =
      mixedDiff f α (selectEndpoint a₂ g₂) (selectEndpoint b₂ g₂) x := by
  refine mixedDiff_congr_on f α (fun j hj ↦ ?_) x
  change LambdaVariation.selectEndpoint a₁ g₁ j = LambdaVariation.selectEndpoint a₂ g₂ j ∧
    LambdaVariation.selectEndpoint b₁ g₁ j = LambdaVariation.selectEndpoint b₂ g₂ j
  rw [LambdaVariation.selectEndpoint_apply_of_lt _ _ (hg₁ j hj),
    LambdaVariation.selectEndpoint_apply_of_lt _ _ (hg₂ j hj),
    LambdaVariation.selectEndpoint_apply_of_lt _ _ (hg₁ j hj),
    LambdaVariation.selectEndpoint_apply_of_lt _ _ (hg₂ j hj)]
  exact hab j hj

private theorem cvH_bucket_pos_coord_le {d : ℕ} {N : ℕ → ℕ}
    (hN0 : N 0 = 1) (hN : StrictMono N) (f : (Fin d → ℝ) → ℝ) (α : Finset (Fin d))
    (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ)
    (hab : ∀ j, IsTorusIntervalFamily (m j) (a j) (b j))
    {x : Fin d → ℝ} (hx : x ∈ torusCube d) {r : ℕ} (hr : 1 ≤ r) {k : Fin d} (hk : k ∈ α)
    (hshift_var : shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k (N r) f ≤
      ENNReal.ofReal (1 / (((r + 1 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ r))) :
    let Γ : ℕ → ℝ := fun n ↦ (n : ℝ) / ((bucketIdx N n + 1 : ℕ) : ℝ)
    let rOf : (Fin d → ℕ) → ℕ := fun g ↦ bucketIdx N (α.sup fun j ↦ g j + 1)
    ∑ g ∈ (boxIndexFinset α m).filter (fun g ↦ rOf g = r ∧ N r - 1 ≤ g k), ENNReal.ofReal
      (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| / ∏ j ∈ α, |Γ (g j + 1)|) ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ r) := by
  intro Γ rOf; have hNr_ge : 2 ≤ N r := by have := nat_add_one_le_of_strictMono hN0 hN r; omega
  let shift : ℕ := N r - 1; let m' : Fin d → ℕ := fun j ↦ if j = k then m k - shift else m j
  let idxMap : ∀ j : Fin d, Fin (m' j) → Fin (m j) := fun j s ↦
    have hlt : s.val < m' j := s.isLt
    if h : j = k then ⟨s.val + shift, by simp only [m', h, ↓reduceIte] at hlt; subst h; omega⟩
    else ⟨s.val, by simp only [m', h, ↓reduceIte] at hlt; exact hlt⟩
  have hidx_inj : ∀ j : Fin d, Function.Injective (idxMap j) := fun j s₁ s₂ hs ↦ by
    ext; by_cases h : j = k
    · subst h; simpa [idxMap] using congrArg Fin.val hs
    · simpa [idxMap, h] using congrArg Fin.val hs
  let a' : ∀ j : Fin d, Fin (m' j) → ℝ := fun j s ↦ a j (idxMap j s)
  let b' : ∀ j : Fin d, Fin (m' j) → ℝ := fun j s ↦ b j (idxMap j s)
  have hab' : ∀ j : Fin d, IsTorusIntervalFamily (m' j) (a' j) (b' j) := fun j ↦
    isTorusIntervalFamily_iff.mpr ⟨fun s ↦ (isTorusIntervalFamily_iff.mp (hab j)).1 _,
      fun _ _ hs ↦ (isTorusIntervalFamily_iff.mp (hab j)).2 (fun h ↦ hs (hidx_inj j h))⟩
  let gMap : (Fin d → ℕ) → (Fin d → ℕ) := fun g j ↦ if j = k then g k - shift else g j
  let S : Finset (Fin d → ℕ) := (boxIndexFinset α m).filter (fun g ↦ rOf g = r ∧ shift ≤ g k)
  have hgMap_mem : ∀ g ∈ S, gMap g ∈ boxIndexFinset α m' := fun g hg ↦ by
    rw [Finset.mem_filter, mem_boxIndexFinset_iff] at hg; rw [mem_boxIndexFinset_iff]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · by_cases hjk : j = k
      · subst hjk; have := hg.1.1 j hj; have := hg.2.2; simp [gMap, m']; omega
      · simp [gMap, m', hjk, hg.1.1 j hj]
    · have hjk : j ≠ k := fun h ↦ hj (h ▸ hk); simp [gMap, hjk, hg.1.2 j hj]
  have hgMap_inj : Set.InjOn gMap S := fun g₁ hg₁ g₂ hg₂ heq ↦ by
    have h1 := (Finset.mem_filter.mp hg₁).2.2; have h2 := (Finset.mem_filter.mp hg₂).2.2
    ext j; by_cases hjk : j = k
    · subst hjk; have := congrFun heq j; simp [gMap] at this; omega
    · simpa [gMap, hjk] using congrFun heq j
  let Λ_shift : Fin d → ℕ → ℝ :=
    Function.update (fun _ : Fin d ↦ harmonicSeq) k (shiftSeq harmonicSeq (N r))
  let term' : (Fin d → ℕ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal
    (|mixedDiff f α (selectEndpoint a' y) (selectEndpoint b' y) x| /
      ∏ j ∈ α, |Λ_shift j (y j + 1)|)
  have hterm_le : ∀ g ∈ S, ENNReal.ofReal
      (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| / ∏ j ∈ α, |Γ (g j + 1)|) ≤
      ENNReal.ofReal (((r + 1 : ℕ) : ℝ) ^ d) * term' (gMap g) := fun g hg ↦ by
    have hg_box := (mem_boxIndexFinset_iff.mp (Finset.mem_filter.mp hg).1).1
    have hg'_box := (mem_boxIndexFinset_iff.mp (hgMap_mem g hg)).1
    have hle_shift := (Finset.mem_filter.mp hg).2.2; have hr_eq := (Finset.mem_filter.mp hg).2.1
    have hmixed_eq := mixedDiff_selectEndpoint_congr f α m' m a' b' a b (gMap g) g
      hg'_box hg_box (fun j hj ↦ by
        have hidx_eq : idxMap j ⟨gMap g j, hg'_box j hj⟩ = ⟨g j, hg_box j hj⟩ := by
          ext; by_cases hjk : j = k
          · subst hjk; simp [idxMap, gMap]; omega
          · simp [idxMap, gMap, hjk]
        simp [a', b', hidx_eq]) x
    dsimp only [term']; rw [hmixed_eq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard_le : ((r + 1 : ℕ) : ℝ) ^ α.card ≤ ((r + 1 : ℕ) : ℝ) ^ d :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r + 1))
        ((Finset.card_le_univ α).trans_eq (Fintype.card_fin d))
    have hprod_card : (∏ j ∈ α, |Γ (g j + 1)|)⁻¹ ≤
        ((r + 1 : ℕ) : ℝ) ^ α.card * (∏ j ∈ α, |Λ_shift j (gMap g j + 1)|)⁻¹ := by
      rw [(Finset.prod_const ((r + 1 : ℕ) : ℝ)).symm, ← Finset.prod_inv_distrib,
        ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]; gcongr with j hj
      have hb_real : ((bucketIdx N (g j + 1) + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
        have := (bucketIdx_mono N (Finset.le_sup (f := fun i ↦ g i + 1) hj)).trans_eq hr_eq
        exact_mod_cast (by omega : bucketIdx N (g j + 1) + 1 ≤ r + 1)
      have hΛ_eq : |Λ_shift j (gMap g j + 1)| = ((g j + 1 : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < ((g j + 1 : ℕ) : ℝ) := by positivity
        by_cases hjk : j = k
        · subst hjk; have hnat : N r + ((g j - shift) + 1) - 1 = g j + 1 := by omega
          simp only [Λ_shift, Function.update_self, shiftSeq_apply, harmonicSeq_apply, gMap,
            ↓reduceIte, hnat, abs_of_pos hpos]
        · simp only [Λ_shift, Function.update_of_ne hjk, harmonicSeq_apply, gMap, hjk,
            ↓reduceIte, abs_of_pos hpos]
      rw [abs_of_pos (by dsimp [Γ]; positivity), hΛ_eq]; dsimp [Γ]; rw [inv_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hb_real (by positivity)
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (hprod_card.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))) (abs_nonneg _)
  have hsum_img : ∑ g ∈ S, term' (gMap g) ≤ variationFiniteSum Λ_shift α f m' a' b' x := by
    rw [← Finset.sum_image hgMap_inj]
    change ∑ y ∈ S.image gMap, term' y ≤ LambdaVariation.variationFiniteSum Λ_shift α f m' a' b' x
    rw [LambdaVariation.variationFiniteSum_def]
    exact Finset.sum_le_sum_of_subset fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨g, hg, rfl⟩; exact hgMap_mem g hg
  have hshift_var' :
      LambdaVariation.shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k (N r) f ≤
        ENNReal.ofReal (1 / (((r + 1 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ r)) := hshift_var
  rw [LambdaVariation.shiftedIndexSetVariation_def] at hshift_var'
  refine ((Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left ((hsum_img.trans
      (variationFiniteSum_le_indexSetVariation Λ_shift α f hab' hx)).trans hshift_var')
      bot_le).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
  have hpos : (((r + 1 : ℕ) : ℝ) ^ d) ≠ 0 := by positivity
  field_simp [hpos]

/-- **Theorem A(2)** ($\subseteq$ direction, Bakhvalov, `main.tex`, lines 218–220):
for every dimension $d \in \mathbb{N}$, $CV_H \subseteq \bigcup_{\gamma_n = o(n)} BV_\Gamma$. -/
theorem cvH_subset_iUnion_bvLambda_isLittleOHarmonic (d : ℕ) :
    CVH d ⊆ ⋃ (Γ : ℕ → ℝ) (_ : IsLittleOHarmonic Γ), BVLambda d Γ := by
  intro f hf; obtain ⟨N, hN0, hN_strict, hN_bound⟩ := exists_strictMono_shift_bound hf
  let Γ : ℕ → ℝ := fun n ↦ (n : ℝ) / ((bucketIdx N n + 1 : ℕ) : ℝ)
  have hΓ_littleO : IsLittleOHarmonic Γ := by
    rw [isLittleOHarmonic_def]; refine ⟨fun n _ ↦ by positivity, ?_⟩
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((bucketIdx N n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
        ((tendsto_add_atTop_nat 1).comp (tendsto_bucketIdx hN0 hN_strict)))
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    dsimp [Γ]; field_simp [hn_ne]
  refine Set.mem_iUnion.mpr ⟨Γ, Set.mem_iUnion.mpr ⟨hΓ_littleO, ?_⟩⟩
  rw [mem_bvLambda_iff_forall_nonempty]; intro α hα
  have hf_bvh := (mem_bvLambda_iff_forall_nonempty.mp (mem_bvH_iff.mp (cvH_subset_bvH d hf))) α hα
  let rOf : (Fin d → ℕ) → ℕ := fun g ↦ bucketIdx N (α.sup fun j ↦ g j + 1)
  have hslice_le : ∀ x ∈ torusCube d, sliceVariation (fun _ ↦ Γ) α f x ≤
      indexSetVariation (fun _ ↦ harmonicSeq) α f + (d : ℝ≥0∞) * ENNReal.ofReal 2 := fun x hx ↦ by
    change LambdaVariation.sliceVariation (fun _ ↦ Γ) α f x ≤ _
    rw [LambdaVariation.sliceVariation_def]
    refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
    rw [LambdaVariation.variationFiniteSum_def]
    let term : (Fin d → ℕ) → ℝ≥0∞ := fun g ↦ ENNReal.ofReal
      (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| / ∏ j ∈ α, |Γ (g j + 1)|)
    let filt : ℕ → Finset (Fin d → ℕ) := fun r ↦ (boxIndexFinset α m).filter (fun g ↦ rOf g = r)
    let R : ℕ := (boxIndexFinset α m).sup rOf + 1
    have hpart : boxIndexFinset α m = filt 0 ∪ (Finset.Ico 1 R).biUnion filt := by
      ext g; simp only [filt, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_Ico]
      refine ⟨fun hg ↦ ?_, by rintro (⟨hg, _⟩ | ⟨_, _, hg, _⟩) <;> exact hg⟩
      rcases Nat.eq_zero_or_pos (rOf g) with h0 | hpos
      · exact Or.inl ⟨hg, h0⟩
      · exact Or.inr ⟨rOf g, ⟨hpos, Nat.lt_succ_of_le (Finset.le_sup (f := rOf) hg)⟩, hg, rfl⟩
    have hzero_le : ∑ g ∈ filt 0, term g ≤ indexSetVariation (fun _ ↦ harmonicSeq) α f := by
      have hcongr : ∑ g ∈ filt 0, term g = ∑ g ∈ filt 0, ENNReal.ofReal
          (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| /
            ∏ j ∈ α, |harmonicSeq (g j + 1)|) :=
        Finset.sum_congr rfl fun g hg ↦ congrArg ENNReal.ofReal (congrArg (_ / ·)
          (Finset.prod_congr rfl fun j hj ↦ by
            have hb0 : bucketIdx N (g j + 1) = 0 := by
              have := (bucketIdx_mono N (Finset.le_sup (f := fun i ↦ g i + 1) hj)).trans_eq
                (Finset.mem_filter.mp hg).2; omega
            simp [Γ, hb0, harmonicSeq_apply]))
      rw [hcongr]
      have hsub_le : (∑ x_1 ∈ filt 0, ENNReal.ofReal
          (|mixedDiff f α (selectEndpoint a x_1) (selectEndpoint b x_1) x| /
            ∏ j ∈ α, |harmonicSeq (x_1 j + 1)|)) ≤
          LambdaVariation.variationFiniteSum (fun _ ↦ harmonicSeq) α f m a b x := by
        rw [LambdaVariation.variationFiniteSum_def]
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      exact hsub_le.trans (variationFiniteSum_le_indexSetVariation _ α f hab hx)
    have hr_le : ∀ r ∈ Finset.Ico 1 R, ∑ g ∈ filt r, term g ≤
        (d : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ r) := fun r hr_mem ↦ by
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr_mem).1
      let filtPos (k : Fin d) :=
        (boxIndexFinset α m).filter (fun g ↦ rOf g = r ∧ N r - 1 ≤ g k)
      have hsub : filt r ⊆ α.biUnion filtPos := fun g hg ↦ by
        rw [Finset.mem_filter] at hg
        obtain ⟨k, hk, hsup⟩ := Finset.exists_mem_eq_sup α hα (fun j ↦ g j + 1)
        have hpos : 1 ≤ α.sup (fun j ↦ g j + 1) := by
          have := Finset.le_sup (f := fun j ↦ g j + 1) hk; omega
        have hNr : N r ≤ α.sup (fun j ↦ g j + 1) := by
          have h1 := (bucketIdx_spec hN0 hN_strict hpos).1
          change N (rOf g) ≤ _ at h1; rw [hg.2] at h1; exact h1
        rw [hsup] at hNr
        exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hg.1, hg.2, by omega⟩⟩
      refine (Finset.sum_le_sum_of_subset hsub).trans ((sum_biUnion_le_sum α filtPos _).trans
        ((Finset.sum_le_sum fun k hk ↦ cvH_bucket_pos_coord_le hN0 hN_strict f α m a b hab hx
          hr1 hk (hN_bound r hr1 α hα k hk)).trans ?_))
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr; exact (Finset.card_le_univ α).trans_eq (Fintype.card_fin d)
    have hgeom : ∑ r ∈ Finset.Ico 1 R, (d : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ r) ≤
        (d : ℝ≥0∞) * ENNReal.ofReal 2 := by
      rw [← Finset.mul_sum]; gcongr
      have hreal_sum : ∑ r ∈ Finset.Ico 1 R, (1 : ℝ) / (2 : ℝ) ^ r ≤ 2 := by
        have hfun : (fun r : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ r) = fun r : ℕ ↦ (1 / 2 : ℝ) ^ r := by
          ext r; simp
        rw [hfun]
        have hs : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r) :=
          summable_geometric_of_lt_one (by positivity) (by norm_num)
        exact (hs.sum_le_tsum (Finset.Ico 1 R) fun _ _ ↦ by positivity).trans_eq
          (by rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal_sum
    have hunion : ∑ g ∈ boxIndexFinset α m, term g ≤
        ∑ g ∈ filt 0, term g + ∑ g ∈ (Finset.Ico 1 R).biUnion filt, term g := by
      rw [hpart]
      have h1 := Finset.sum_union_inter (s₁ := filt 0) (s₂ := (Finset.Ico 1 R).biUnion filt)
        (f := term)
      exact (le_add_of_le_of_nonneg le_rfl bot_le).trans_eq h1
    have htail : ∑ g ∈ (Finset.Ico 1 R).biUnion filt, term g ≤
        (d : ℝ≥0∞) * ENNReal.ofReal 2 :=
      (sum_biUnion_le_sum (Finset.Ico 1 R) filt _).trans
        ((Finset.sum_le_sum hr_le).trans hgeom)
    exact hunion.trans (add_le_add hzero_le htail)
  change LambdaVariation.indexSetVariation (fun _ ↦ Γ) α f < ⊤
  rw [LambdaVariation.indexSetVariation_def]
  exact lt_of_le_of_lt (iSup₂_le hslice_le) (ENNReal.add_lt_top.mpr
    ⟨hf_bvh, ENNReal.mul_lt_top (ENNReal.natCast_lt_top d) ENNReal.ofReal_lt_top⟩)

/-- **Theorem A(2)** (Bakhvalov's characterization, `main.tex`, lines 218–220):
for every dimension $d \in \mathbb{N}$,
$CV_H = \bigcup_{\gamma_n = o(n)} BV_\Gamma$. -/
theorem theorem_A_2 (d : ℕ) :
    CVH d = ⋃ (Γ : ℕ → ℝ) (_ : IsLittleOHarmonic Γ), BVLambda d Γ :=
  Set.Subset.antisymm (cvH_subset_iUnion_bvLambda_isLittleOHarmonic d)
    (iUnion_bvLambda_isLittleOHarmonic_subset_cvH d)

/-! ## Theorem 1, Theorem A(3), and Corollary 1 -/

private theorem exists_tail_rpow_bound {s : ℕ → ℝ} (hs_nonneg : ∀ n, 0 ≤ s n)
    (hsum : Summable s) {d : ℕ} (hd : 1 ≤ d) :
    ∃ B : ℕ → ℝ, (∀ n : ℕ, 1 ≤ B n) ∧ Monotone B ∧ Tendsto B atTop atTop ∧
      Summable (fun k : ℕ ↦ s k * B (k + 1) ^ d) := by
  let t : ℕ → ℝ := fun n ↦ s n + (1 / 2 : ℝ) ^ n
  have ht_sum : Summable t :=
    hsum.add (summable_geometric_of_lt_one (by positivity) (by norm_num))
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by have := hs_nonneg n; dsimp [t]; positivity
  let R : ℕ → ℝ := fun n ↦ ∑' k : ℕ, t (k + n)
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦ by
    have hle := ((summable_nat_add_iff n).mpr ht_sum).le_tsum 0 fun k _ ↦ (ht_pos (k + n)).le
    rw [zero_add] at hle; exact (ht_pos n).trans_le hle
  have hR_step : ∀ n : ℕ, R n = t n + R (n + 1) := fun n ↦ by
    have hsplit := ((summable_nat_add_iff n).mpr ht_sum).sum_add_tsum_nat_add 1
    simp only [Finset.range_one, Finset.sum_singleton, zero_add] at hsplit
    have hshift : (∑' k : ℕ, t (k + 1 + n)) = R (n + 1) := tsum_congr fun k ↦ by ring_nf
    linarith
  have hR_anti : Antitone R := antitone_nat_of_succ_le fun n ↦ by linarith [hR_step n, ht_pos n]
  have hR_tend : Tendsto R atTop (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := ∑' k : ℕ, t k)).sub ht_sum.hasSum.tendsto_sum_nat
    rw [sub_self] at hlim
    exact hlim.congr fun n ↦ by have h := ht_sum.sum_add_tsum_nat_add n; dsimp [R]; linarith
  let p : ℝ := -(1 : ℝ) / (2 * (d : ℝ))
  have hp_neg : p < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  let B₀ : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | k + 1 => (R k) ^ p
  have hB₀_mono : Monotone B₀ := monotone_nat_of_le_succ fun n ↦ by
    rcases n with _ | k
    · exact Real.rpow_nonneg (hR_pos 0).le p
    · exact Real.rpow_le_rpow_of_nonpos (hR_pos (k + 1)) (hR_anti (Nat.le_succ k)) hp_neg.le
  have hB₀_tend : Tendsto B₀ atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    by_cases hM : M ≤ 0
    · exact ⟨1, fun n _ ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        exact hM.trans (Real.rpow_nonneg (hR_pos k).le p)⟩
    · push Not at hM
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.1 hR_tend).2 (M ^ (-(2 * (d : ℝ)))) (Real.rpow_pos_of_pos hM _))
      refine ⟨K + 1, fun n _ ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hMp : (M ^ (-(2 * (d : ℝ)))) ^ p = M := by
        dsimp [p]; rw [← Real.rpow_mul hM.le]; have hd_ne : (d : ℝ) ≠ 0 := by positivity
        rw [show -(2 * (d : ℝ)) * (-(1 : ℝ) / (2 * (d : ℝ))) = 1 by field_simp [hd_ne],
          Real.rpow_one]
      simpa [B₀, hMp] using Real.rpow_le_rpow_of_nonpos (hR_pos k) (hK k (by omega)).le hp_neg.le
  have hB₀_sum : Summable (fun k : ℕ ↦ s k * B₀ (k + 1) ^ d) := by
    have htele : ∀ k : ℕ,
        s k * B₀ (k + 1) ^ d ≤ 2 * (Real.sqrt (R k) - Real.sqrt (R (k + 1))) := fun k ↦ by
      have hRk_pos := hR_pos k; have hsqrt_k := Real.sqrt_pos.mpr hRk_pos
      have hpow_eq : B₀ (k + 1) ^ d = (Real.sqrt (R k))⁻¹ := by
        dsimp [B₀, p]; rw [← Real.rpow_natCast, ← Real.rpow_mul hRk_pos.le, Real.sqrt_eq_rpow,
          ← Real.rpow_neg hRk_pos.le]; have hd_ne : (d : ℝ) ≠ 0 := by positivity
        rw [show -(1 : ℝ) / (2 * (d : ℝ)) * (d : ℝ) = -(1 / 2) by field_simp [hd_ne]]
      have htk_le : t k ≤ (Real.sqrt (R k) - Real.sqrt (R (k + 1))) * (2 * Real.sqrt (R k)) := by
        have h1 := Real.mul_self_sqrt hRk_pos.le
        have h2 := Real.mul_self_sqrt (hR_pos (k + 1)).le
        have htk_eq : t k = (Real.sqrt (R k) - Real.sqrt (R (k + 1))) *
            (Real.sqrt (R k) + Real.sqrt (R (k + 1))) := by linarith [hR_step k]
        rw [htk_eq]; exact mul_le_mul_of_nonneg_left
          (by linarith [Real.sqrt_le_sqrt (hR_anti (Nat.le_succ k))])
          (sub_nonneg.mpr (Real.sqrt_le_sqrt (hR_anti (Nat.le_succ k))))
      have hsk_le : s k * B₀ (k + 1) ^ d ≤ t k * (Real.sqrt (R k))⁻¹ := by
        rw [hpow_eq]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp [t]; linarith [show 0 ≤ (1 / 2 : ℝ) ^ k by positivity]
      refine hsk_le.trans ?_
      exact (mul_le_mul_of_nonneg_right htk_le (by positivity)).trans_eq
        (by field_simp [hsqrt_k.ne'])
    refine summable_of_sum_range_le (c := 2 * Real.sqrt (R 0))
      (fun k ↦ mul_nonneg (hs_nonneg k) (pow_nonneg (Real.rpow_nonneg (hR_pos k).le p) d))
      fun N ↦ by
        have h1 := (Finset.sum_le_sum fun k _ ↦ htele k).trans_eq
          (by rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ Real.sqrt (R k)) N])
        linarith [Real.sqrt_nonneg (R N)]
  let B : ℕ → ℝ := fun n ↦ max 1 (B₀ n)
  refine ⟨B, fun n ↦ le_max_left 1 (B₀ n), fun m n hmn ↦ max_le_max_left 1 (hB₀_mono hmn),
    tendsto_atTop_mono (fun n ↦ le_max_right 1 (B₀ n)) hB₀_tend, ?_⟩
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hB₀_tend 1)
  rw [← summable_nat_add_iff K]
  exact (hB₀_sum.comp_injective (add_left_injective K)).congr fun k ↦ by
    simp [B, max_eq_right (hK (k + K + 1) (by omega))]

private theorem exists_seq_of_theorem_1 {d : ℕ} (hd : 1 ≤ d) {Λ : ℕ → ℝ}
    (hΛ : IsProperLambdaSeq Λ) (hmono : AntitoneOn (fun n : ℕ ↦ Λ n / (n : ℝ)) (Set.Ici 1))
    (htend : Tendsto (fun n : ℕ ↦ Λ n / (n : ℝ)) atTop (𝓝 0))
    (hsum : Summable (fun n : ℕ ↦
      Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2)) :
    ∃ A : ℕ → ℝ, (∀ n : ℕ, 1 ≤ A n) ∧ Monotone A ∧ Tendsto A atTop atTop ∧
      AntitoneOn (fun n : ℕ ↦ (Λ n / (n : ℝ)) * A n) (Set.Ici 1) ∧
      Summable (fun n : ℕ ↦
        (Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2) *
          A (n + 1) ^ d) := by
  let u : ℕ → ℝ := fun n ↦ Λ n / (n : ℝ)
  let s : ℕ → ℝ := fun n ↦
    Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2
  have hs_nonneg : ∀ n : ℕ, 0 ≤ s n := fun n ↦ by
    have := hΛ.pos (Nat.succ_pos n)
    have := Real.log_nonneg (by exact_mod_cast Nat.succ_pos n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
    dsimp [s]; positivity
  obtain ⟨B, hB_ge, hB_mono, hB_tend, hB_sum⟩ := exists_tail_rpow_bound hs_nonneg hsum hd
  have hu_pos : ∀ n ≥ 1, 0 < u n := fun n hn ↦ div_pos (hΛ.pos hn) (by positivity)
  let C : ℕ → ℝ := fun n ↦ max 1 (min (B n) (1 / Real.sqrt (u n)))
  have hC_ge : ∀ n : ℕ, 1 ≤ C n := fun n ↦ le_max_left 1 _
  have hC_le_B : ∀ n : ℕ, C n ≤ B n := fun n ↦ max_le (hB_ge n) (min_le_left _ _)
  have hC_mono : MonotoneOn C (Set.Ici 1) := fun _ hm _ hn hmn ↦ max_le_max_left 1
    (min_le_min (hB_mono hmn) (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hu_pos _ hn))
      (Real.sqrt_le_sqrt (hmono hm hn hmn))))
  have hinv_tend : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (u n)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ by
      by_cases hM : M ≤ 0
      · exact ⟨1, fun _ _ ↦ hM.trans (by positivity)⟩
      · push Not at hM
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
          ((tendsto_order.1 htend).2 (1 / M ^ 2) (by positivity))
        refine ⟨max 1 K, fun n hn ↦ ?_⟩
        have hsqrt_lt : Real.sqrt (u n) < 1 / M := by
          rw [Real.sqrt_lt' (by positivity)]
          simpa [one_div, inv_pow] using hK n ((le_max_right 1 K).trans hn)
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (hu_pos n ((le_max_left 1 K).trans hn)))]
        exact ((lt_div_iff₀' hM).mp hsqrt_lt).le
  have hC_tend : Tendsto C atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hB_tend M)
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hinv_tend M)
    exact ⟨max N₁ N₂, fun n hn ↦ (le_min (hN₁ n ((le_max_left _ _).trans hn))
      (hN₂ n ((le_max_right _ _).trans hn))).trans (le_max_right 1 _)⟩
  let A_pos : ℕ → ℝ := Nat.rec (C 1) (fun k acc ↦ min (C (k + 2)) (acc * u (k + 1) / u (k + 2)))
  let A : ℕ → ℝ := fun n ↦ match n with | 0 => 1 | k + 1 => A_pos k
  have hu_step : ∀ k : ℕ, 0 < u (k + 2) ∧ u (k + 2) ≤ u (k + 1) := fun k ↦
    ⟨hu_pos (k + 2) (Nat.le_add_left 1 (k + 1)),
     hmono (Set.mem_Ici.mpr (Nat.succ_pos k)) (Set.mem_Ici.mpr (Nat.le_add_left 1 (k + 1)))
       (Nat.le_succ (k + 1))⟩
  have hA_pos_ge : ∀ k : ℕ, 1 ≤ A_pos k := by
    intro k
    induction k with
    | zero => exact hC_ge 1
    | succ k ih =>
      refine le_min (hC_ge (k + 2)) ((le_div_iff₀ (hu_step k).1).mpr ?_)
      rw [one_mul]
      exact (hu_step k).2.trans (le_mul_of_one_le_left (hu_pos (k + 1) (Nat.succ_pos k)).le ih)
  have hA_ge : ∀ n : ℕ, 1 ≤ A n
    | 0 => le_rfl
    | k + 1 => hA_pos_ge k
  have hA_le_C : ∀ n ≥ 1, A n ≤ C n
    | 0, h => absurd h (by omega)
    | 1, _ => le_rfl
    | k + 2, _ => min_le_left _ _
  have hA_mono : Monotone A := monotone_nat_of_le_succ fun n ↦ by
    rcases n with _ | k
    · exact hA_pos_ge 0
    · refine le_min ((hA_le_C (k + 1) (Nat.succ_pos k)).trans
        (hC_mono (Set.mem_Ici.mpr (Nat.succ_pos k))
          (Set.mem_Ici.mpr (Nat.le_add_left 1 (k + 1))) (Nat.le_succ (k + 1)))) ?_
      rw [le_div_iff₀ (hu_step k).1]
      exact mul_le_mul_of_nonneg_left (hu_step k).2 (by linarith [hA_pos_ge k])
  have huA_anti : AntitoneOn (fun n : ℕ ↦ u n * A n) (Set.Ici 1) := by
    have hstep : ∀ k : ℕ, u (k + 2) * A (k + 2) ≤ u (k + 1) * A (k + 1) := fun k ↦
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (hu_step k).1.le).trans_eq
        (by change u (k + 2) * (A_pos k * u (k + 1) / u (k + 2)) = u (k + 1) * A_pos k
            field_simp [(hu_step k).1.ne'])
    intro m hm n hn hmn
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by have := Set.mem_Ici.mp hm; omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by have := Set.mem_Ici.mp hn; omega⟩
    exact antitone_nat_of_succ_le (f := fun k : ℕ ↦ u (k + 1) * A (k + 1)) hstep
      (Nat.succ_le_succ_iff.mp hmn)
  have huA_tend : Tendsto (fun n : ℕ ↦ u n * A n) atTop (𝓝 0) := by
    have hsqrt_tend : Tendsto (fun n : ℕ ↦ Real.sqrt (u n)) atTop (𝓝 0) := by
      have h0 : Real.sqrt 0 = 0 := Real.sqrt_zero
      rw [← h0]
      exact Real.continuous_sqrt.continuousAt.tendsto.comp htend
    have hmax_tend : Tendsto (fun n : ℕ ↦ max (u n) (Real.sqrt (u n))) atTop (𝓝 0) := by
      simpa using htend.max hsqrt_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax_tend
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦
        mul_nonneg (hu_pos n hn).le (by linarith [hA_ge n])⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hun_pos := hu_pos n hn
    have hle_max : C n ≤ max 1 (1 / Real.sqrt (u n)) :=
      max_le (le_max_left 1 _) ((min_le_right _ _).trans (le_max_right 1 _))
    have hdiv : u n / Real.sqrt (u n) = Real.sqrt (u n) := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hun_pos).ne', Real.mul_self_sqrt hun_pos.le]
    exact (mul_le_mul_of_nonneg_left ((hA_le_C n hn).trans hle_max) hun_pos.le).trans_eq
      (by rw [mul_max_of_nonneg _ _ hun_pos.le, mul_one, mul_one_div, hdiv])
  have hA_sum : Summable (fun k : ℕ ↦ s k * A (k + 1) ^ d) := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (hs_nonneg k) (pow_nonneg (by linarith [hA_ge (k + 1)]) d))
    (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hA_ge (k + 1)])
      ((hA_le_C (k + 1) (Nat.succ_pos k)).trans (hC_le_B (k + 1))) d) (hs_nonneg k)) hB_sum
  have hA_tend : Tendsto A atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    by_contra hnot; push Not at hnot
    have hA_lt_M : ∀ n : ℕ, A n < M := fun n ↦ by
      obtain ⟨a, ha, haM⟩ := hnot n; exact (hA_mono ha).trans_lt haM
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hC_tend M)
    let N₀ : ℕ := max 1 N₁
    have hconst : ∀ k : ℕ, u (N₀ + k) * A (N₀ + k) = u N₀ * A N₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hlt_C := (hA_lt_M (N₀ + k + 1)).trans_le (hN₁ (N₀ + k + 1) (by omega))
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N₀ + k ≠ 0)
        have hdef : A (N₀ + k + 1) =
            min (C (N₀ + k + 1)) (A (N₀ + k) * u (N₀ + k) / u (N₀ + k + 1)) := by rw [hm]
        have heq_min := hdef.trans (min_eq_right_of_lt
          ((min_lt_iff.mp (hdef ▸ hlt_C)).resolve_left (lt_irrefl _)))
        have hu_ne := (hu_pos (N₀ + k + 1) (by omega)).ne'
        rw [show N₀ + (k + 1) = N₀ + k + 1 by omega, heq_min]
        exact (by field_simp [hu_ne] :
          u (N₀ + k + 1) * (A (N₀ + k) * u (N₀ + k) / u (N₀ + k + 1)) =
            u (N₀ + k) * A (N₀ + k)).trans ih
    have hzero : u N₀ * A N₀ = 0 := tendsto_nhds_unique
      (by simp_rw [add_comm _ N₀, hconst]; exact tendsto_const_nhds)
      ((tendsto_add_atTop_iff_nat N₀).mpr huA_tend)
    linarith [mul_pos (hu_pos N₀ (le_max_left 1 _)) (by linarith [hA_ge N₀])]
  exact ⟨A, hA_ge, hA_mono, hA_tend, huA_anti, hA_sum⟩

private def liftPermSucc {p : ℕ} (σ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (p + 1)) where
  toFun := Fin.cases 0 (fun k ↦ (σ k).succ)
  invFun := Fin.cases 0 (fun k ↦ (σ.symm k).succ)
  left_inv i := by induction i using Fin.cases <;> simp
  right_inv i := by induction i using Fin.cases <;> simp

private theorem exists_perm_monotone :
    ∀ {p : ℕ} (v : Fin p → ℕ), ∃ σ : Equiv.Perm (Fin p), Monotone (v ∘ σ)
  | 0, _ => ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | p + 1, v => by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
    let τ : Equiv.Perm (Fin (p + 1)) := Equiv.swap 0 i₀
    obtain ⟨σ', hσ'⟩ := exists_perm_monotone (fun k : Fin p ↦ v (τ k.succ))
    refine ⟨τ * liftPermSucc σ', fun a b hab ↦ ?_⟩
    induction a using Fin.cases with
    | zero => simpa [liftPermSucc, τ] using hi₀ _
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd hab (by exact_mod_cast Nat.not_succ_le_zero a.val)
      | succ b => simpa [liftPermSucc] using hσ' (by exact_mod_cast Nat.succ_le_succ_iff.mp hab)

private theorem harmonic_Icc_le_one_add_log (k : ℕ) :
    ∑ j ∈ Finset.Icc 0 k, (1 / ((j + 1 : ℕ) : ℝ)) ≤ 1 + Real.log ((k + 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 0 ≤ k + 1)]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk2_pos hk1_pos)
    rw [Real.log_div hk2_pos.ne' hk1_pos.ne', inv_div] at hlog
    have heq : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ) =
        1 / ((k + 1 + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
    linarith

private theorem harmonic_pow_term_le {d p q' k : ℕ} (hk1 : 1 ≤ k) (hq' : q' ≤ d - 2)
    (hp : p ≤ d) {Λ A : ℕ → ℝ} (hΛ : 0 < Λ (k + 1)) (hA : 1 ≤ A (k + 1)) :
    (Λ (k + 1) * A (k + 1) ^ p / ((k + 1 : ℕ) : ℝ) ^ 2) *
        (∑ j ∈ Finset.Icc 0 k, (1 / ((j + 1 : ℕ) : ℝ))) ^ q' ≤
      6 ^ d * ((Λ (k + 1) * Real.log ((k + 1 : ℕ) : ℝ) ^ (d - 2) / ((k + 1 : ℕ) : ℝ) ^ 2) *
        A (k + 1) ^ d) := by
  let L : ℝ := Real.log ((k + 1 : ℕ) : ℝ)
  have hlog2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlog_mono : (2 : ℝ).log ≤ L :=
    Real.log_le_log (by norm_num) (by exact_mod_cast Nat.succ_le_succ hk1)
  have hlog_ge_half : (1 / 2 : ℝ) ≤ L := by linarith
  have hH_le : ∑ j ∈ Finset.Icc 0 k, (1 / ((j + 1 : ℕ) : ℝ)) ≤ 3 * L := by
    linarith [harmonic_Icc_le_one_add_log k]
  have hH_nonneg : 0 ≤ ∑ j ∈ Finset.Icc 0 k, (1 / ((j + 1 : ℕ) : ℝ)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have h2 : L ^ q' ≤ 2 ^ ((d - 2) - q') * L ^ (d - 2) := by
    calc L ^ q' = 2 ^ ((d - 2) - q') * (L ^ q' * (1 / 2 : ℝ) ^ ((d - 2) - q')) := by
          rw [mul_left_comm, ← mul_pow]; norm_num
      _ ≤ 2 ^ ((d - 2) - q') * (L ^ q' * L ^ ((d - 2) - q')) := by gcongr
      _ = 2 ^ ((d - 2) - q') * L ^ (d - 2) := by rw [← pow_add, Nat.add_sub_cancel' hq']
  have h3 : (3 : ℝ) ^ q' * 2 ^ ((d - 2) - q') ≤ (6 : ℝ) ^ d := by
    have hpow : (3 : ℝ) ^ q' * 2 ^ ((d - 2) - q') ≤ (3 : ℝ) ^ d * 2 ^ d := by
      gcongr <;> norm_num <;> omega
    exact hpow.trans_eq (by rw [← mul_pow]; norm_num)
  have hH_pow : (∑ j ∈ Finset.Icc 0 k, (1 / ((j + 1 : ℕ) : ℝ))) ^ q' ≤ 6 ^ d * L ^ (d - 2) := by
    have h1 : (∑ j ∈ Finset.Icc 0 k, (1 / ((j + 1 : ℕ) : ℝ))) ^ q' ≤ (3 : ℝ) ^ q' * L ^ q' := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hH_nonneg hH_le q'
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans
      ((by rw [mul_assoc] : (3 : ℝ) ^ q' * (2 ^ ((d - 2) - q') * L ^ (d - 2)) =
        ((3 : ℝ) ^ q' * 2 ^ ((d - 2) - q')) * L ^ (d - 2)).le.trans (by gcongr)))
  have hA_pow : A (k + 1) ^ p ≤ A (k + 1) ^ d := pow_le_pow_right₀ hA hp
  have hfirst_le : Λ (k + 1) * A (k + 1) ^ p / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
      Λ (k + 1) * A (k + 1) ^ d / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    gcongr
  exact (mul_le_mul hfirst_le hH_pow (by positivity) (by positivity)).trans_eq (by ring)

private theorem singleton_variation_filter_le {d : ℕ} {Λ : ℕ → ℝ} (f : (Fin d → ℝ) → ℝ)
    (k : Fin d) (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ)
    (hab : ∀ j, IsTorusIntervalFamily (m j) (a j) (b j))
    (g₀ : Fin d → ℕ) {y : Fin d → ℝ} (hy : y ∈ torusCube d)
    (P : ℕ → Prop) [DecidablePred P]
    {M : ℝ} (hM : indexSetVariation (fun _ ↦ Λ) {k} f ≤ ENNReal.ofReal M) :
    ∑ s ∈ (Finset.range (m k)).filter P, ENNReal.ofReal
      (|mixedDiff f {k} (selectEndpoint a (Function.update g₀ k s))
          (selectEndpoint b (Function.update g₀ k s)) y| / |Λ (s + 1)|) ≤
      ENNReal.ofReal M := by
  let embS : ℕ → (Fin d → ℕ) := fun s j ↦ if j = k then s else 0
  have hembS_inj : Function.Injective embS := fun s₁ s₂ h ↦ by simpa [embS] using congrFun h k
  have hboxS : boxIndexFinset ({k} : Finset (Fin d)) m = (Finset.range (m k)).image embS := by
    ext g'
    simp only [mem_boxIndexFinset_iff, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨g' k, h1 k rfl, ?_⟩,
      fun ⟨s, hs, h⟩ ↦ h ▸ ⟨fun j hj ↦ by subst hj; simp [embS, hs],
        fun j hj ↦ by simp [embS, hj]⟩⟩
    ext j; by_cases hj : j = k <;> simp [embS, hj, h2]
  let term0 : ℕ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal
    (|mixedDiff f {k} (selectEndpoint a (Function.update g₀ k s))
        (selectEndpoint b (Function.update g₀ k s)) y| / |Λ (s + 1)|)
  let term1 : (Fin d → ℕ) → ℝ≥0∞ := fun g ↦ ENNReal.ofReal
    (|mixedDiff f {k} (selectEndpoint a g) (selectEndpoint b g) y| /
      ∏ j ∈ ({k} : Finset (Fin d)), |Λ (g j + 1)|)
  have hcongr_s : ∀ s ∈ Finset.range (m k), term0 s = term1 (embS s) := fun s hs ↦ by
    have hs_lt := Finset.mem_range.mp hs; dsimp only [term0, term1]; rw [Finset.prod_singleton]
    have hmixed := mixedDiff_selectEndpoint_congr f {k} m m a b a b (Function.update g₀ k s)
      (embS s) (fun j hj ↦ by rw [Finset.mem_singleton] at hj; subst hj; simp [hs_lt])
      (fun j hj ↦ by rw [Finset.mem_singleton] at hj; subst hj; simp [embS, hs_lt])
      (fun j hj ↦ by rw [Finset.mem_singleton] at hj; subst hj; simp [embS]) y
    rw [hmixed]; simp [embS]
  refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
  rw [Finset.sum_congr rfl hcongr_s]
  have hle_sum : ∑ s ∈ Finset.range (m k), term1 (embS s) ≤
      LambdaVariation.variationFiniteSum (fun _ ↦ Λ) {k} f m a b y := by
    rw [← Finset.sum_image (fun _ _ _ _ h ↦ hembS_inj h), ← hboxS,
      LambdaVariation.variationFiniteSum_def]
  exact hle_sum.trans ((variationFiniteSum_le_indexSetVariation _ {k} f hab hy).trans hM)

private theorem fin_prod_le_prod :
    ∀ {n : ℕ} (f g : Fin n → ℝ), (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) →
      ∏ i : Fin n, f i ≤ ∏ i : Fin n, g i
  | 0, _, _, _, _ => by simp
  | n + 1, f, g, hf, hfg => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    exact mul_le_mul (fin_prod_le_prod _ _ (fun i ↦ hf _) (fun i ↦ hfg _))
      (hfg _) (hf _) (Finset.prod_nonneg fun i _ ↦ (hf _).trans (hfg _))

private theorem theorem_1_perm_sum_le {d : ℕ} {Λ A : ℕ → ℝ}
    (hΛ : IsProperLambdaSeq Λ) (hA_ge : ∀ n : ℕ, 1 ≤ A n) (hA_mono : Monotone A)
    (huA_anti : AntitoneOn (fun n : ℕ ↦ (Λ n / (n : ℝ)) * A n) (Set.Ici 1))
    (hA_sum : Summable (fun n : ℕ ↦
      (Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2) *
        A (n + 1) ^ d))
    (f : (Fin d → ℝ) → ℝ) (M : ℝ) (hM_nonneg : 0 ≤ M)
    (hM : ∀ i : Fin d, indexSetVariation (fun _ ↦ Λ) {i} f ≤ ENNReal.ofReal M)
    (α : Finset (Fin d)) (hp : 2 ≤ α.card)
    (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ)
    (hab : ∀ j, IsTorusIntervalFamily (m j) (a j) (b j))
    {x : Fin d → ℝ} (hx : x ∈ torusCube d) (σ : Equiv.Perm (Fin α.card)) :
    let Γ : ℕ → ℝ := fun n ↦ (n : ℝ) / A n
    let e : Fin α.card ≃ α := α.equivFin.symm
    let idx : Fin α.card → Fin d := fun r ↦ (e (σ r)).1
    let S_σ : Finset (Fin d → ℕ) :=
      (boxIndexFinset α m).filter (fun g ↦ Monotone (fun r : Fin α.card ↦ g (idx r)))
    ∑ g ∈ S_σ, ENNReal.ofReal
      (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| / ∏ j ∈ α, |Γ (g j + 1)|) ≤
      ENNReal.ofReal ((2 ^ (α.card - 1) * M) * (Λ 1 * A 1 ^ α.card + 6 ^ d * ∑' k : ℕ,
        (Λ (k + 1) * Real.log ((k + 1 : ℕ) : ℝ) ^ (d - 2) / ((k + 1 : ℕ) : ℝ) ^ 2) *
          A (k + 1) ^ d)) := by
  intro Γ e idx S_σ
  let q' : ℕ := α.card - 2
  have hp_le_d : α.card ≤ d := (Finset.card_le_univ α).trans_eq (Fintype.card_fin d)
  have hq'_le : q' ≤ d - 2 := by omega
  have hcard_eq : q' + 2 = α.card := by omega
  let π : Fin (q' + 2) ≃ α := (finCongr hcard_eq).trans (σ.trans e)
  let k_last : Fin d := (π (Fin.last (q' + 1))).1
  have hk_last : k_last ∈ α := (π (Fin.last (q' + 1))).2
  let r_prev : Fin (q' + 1) := Fin.last q'; let k_prev : Fin d := (π r_prev.castSucc).1
  let baseG : (Fin (q' + 1) → ℕ) → Fin d → ℕ :=
    fun tuple j ↦ ∑ r : Fin (q' + 1), if (π r.castSucc).1 = j then tuple r else 0
  have hbaseG_apply : ∀ (tuple : Fin (q' + 1) → ℕ) (r : Fin (q' + 1)),
      baseG tuple (π r.castSucc).1 = tuple r := fun tuple r ↦ by
    dsimp [baseG]
    rw [Finset.sum_eq_single r
      (fun r' _ hr' ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.castSucc_injective _ (π.injective (Subtype.ext h))) hr')
      (fun hr ↦ absurd (Finset.mem_univ r) hr), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hbaseG_notMem : ∀ (tuple : Fin (q' + 1) → ℕ) {j : Fin d}, j ∉ α → baseG tuple j = 0 :=
    fun tuple j hj ↦ Finset.sum_eq_zero fun r _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ (π r.castSucc).2) hj
  let T_σ : Finset (Fin (q' + 1) → ℕ) :=
    (Fintype.piFinset fun r : Fin (q' + 1) ↦ Finset.range (m (π r.castSucc).1)).filter
      (fun tuple ↦ Monotone tuple)
  let Φ : (Fin d → ℕ) → Σ _ : (Fin (q' + 1) → ℕ), ℕ :=
    fun g ↦ ⟨fun r : Fin (q' + 1) ↦ g (π r.castSucc).1, g k_last⟩
  have hg_eq : ∀ g ∈ boxIndexFinset α m,
      g = Function.update (baseG (Φ g).1) k_last (Φ g).2 := fun g hg ↦ by
    have hg_box := mem_boxIndexFinset_iff.mp hg
    ext j; by_cases hjk : j = k_last
    · subst hjk; simp [Φ]
    · rw [Function.update_of_ne hjk]; by_cases hj : j ∈ α
      · obtain ⟨r, hr⟩ := π.surjective ⟨j, hj⟩
        have hrj : (π r).1 = j := congrArg Subtype.val hr; rw [← hrj]
        induction r using Fin.lastCases with
        | last => exact absurd hrj.symm hjk
        | cast r' => simp [Φ, hbaseG_apply]
      · rw [hg_box.2 j hj, hbaseG_notMem _ hj]
  have hΦ_inj : Set.InjOn Φ (boxIndexFinset α m) := fun g₁ hg₁ g₂ hg₂ heq ↦ by
    rw [hg_eq g₁ hg₁, hg_eq g₂ hg₂, heq]
  let S_last : (Fin (q' + 1) → ℕ) → Finset ℕ :=
    fun tuple ↦ (Finset.range (m k_last)).filter (fun s ↦ tuple r_prev ≤ s)
  have hΦ_mem : ∀ g ∈ S_σ, (Φ g).1 ∈ T_σ ∧ (Φ g).2 ∈ S_last (Φ g).1 := fun g hg ↦ by
    rcases Finset.mem_filter.mp hg with ⟨hg_box, hg_mono⟩; rw [mem_boxIndexFinset_iff] at hg_box
    exact ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦
      Finset.mem_range.mpr (hg_box.1 _ (π r.castSucc).2),
      fun r₁ r₂ hr ↦ hg_mono (Fin.le_def.mpr hr)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hg_box.1 k_last hk_last),
        hg_mono (Fin.le_def.mpr (by simp [r_prev]))⟩⟩
  let term : (Fin d → ℕ) → ℝ≥0∞ := fun g ↦ ENNReal.ofReal
    (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| / ∏ j ∈ α, |Γ (g j + 1)|)
  have hS_le : ∑ g ∈ S_σ, term g ≤
      ∑ tuple ∈ T_σ, ∑ s ∈ S_last tuple, term (Function.update (baseG tuple) k_last s) := by
    have h1 : ∑ g ∈ S_σ, term g =
        ∑ p ∈ S_σ.image Φ, term (Function.update (baseG p.1) k_last p.2) := by
      rw [Finset.sum_image (f := fun p : Σ _ : (Fin (q' + 1) → ℕ), ℕ ↦
        term (Function.update (baseG p.1) k_last p.2))
        (fun g₁ hg₁ g₂ hg₂ ↦ hΦ_inj (Finset.mem_filter.mp hg₁).1 (Finset.mem_filter.mp hg₂).1)]
      exact Finset.sum_congr rfl fun g hg ↦ by rw [← hg_eq g (Finset.mem_filter.mp hg).1]
    rw [h1, Finset.sum_sigma' T_σ S_last
      (fun tuple s ↦ term (Function.update (baseG tuple) k_last s))]
    exact Finset.sum_le_sum_of_subset fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨g, hg, rfl⟩; exact Finset.mem_sigma.mpr (hΦ_mem g hg)
  let outerTerm : (Fin (q' + 1) → ℕ) → ℝ := fun tuple ↦
    ((Λ (tuple r_prev + 1) / ((tuple r_prev + 1 : ℕ) : ℝ)) * A (tuple r_prev + 1)) *
      ∏ r : Fin (q' + 1), (A (tuple r + 1) / ((tuple r + 1 : ℕ) : ℝ))
  have houter_nonneg : ∀ tuple, 0 ≤ outerTerm tuple := fun tuple ↦ mul_nonneg
    (mul_nonneg (div_nonneg (hΛ.pos (Nat.succ_pos _)).le (by positivity))
      (by linarith [hA_ge (tuple r_prev + 1)]))
    (Finset.prod_nonneg fun r _ ↦ div_nonneg (by linarith [hA_ge (tuple r + 1)]) (by positivity))
  let P_erase : Finset (Finset (Fin d)) := (α.erase k_last).powerset
  have hinner_le : ∀ tuple ∈ T_σ,
      ∑ s ∈ S_last tuple, term (Function.update (baseG tuple) k_last s) ≤
      ENNReal.ofReal ((2 ^ (q' + 1) * M) * outerTerm tuple) := fun tuple htuple ↦ by
    have htuple_box := Fintype.mem_piFinset.mp (Finset.mem_filter.mp htuple).1
    let y : Finset (Fin d) → Fin d → ℝ := fun β ↦ cornerPoint (α.erase k_last) β
      (selectEndpoint a (baseG tuple)) (selectEndpoint b (baseG tuple)) x
    have hbase_lt : ∀ j ∈ α.erase k_last, baseG tuple j < m j := fun j hj ↦ by
      obtain ⟨r, hr⟩ := π.surjective ⟨j, (Finset.mem_erase.mp hj).2⟩
      induction r using Fin.lastCases with
      | last => exact absurd (congrArg Subtype.val hr).symm (Finset.mem_erase.mp hj).1
      | cast r' =>
        have hrj : (π r'.castSucc).1 = j := congrArg Subtype.val hr
        rw [← hrj, hbaseG_apply]; exact Finset.mem_range.mp (htuple_box r')
    have hab_mem : ∀ j ∈ α.erase k_last, selectEndpoint a (baseG tuple) j ∈ torusInterval ∧
        selectEndpoint b (baseG tuple) j ∈ torusInterval := fun j hj ↦ by
      have hlt := hbase_lt j hj
      change LambdaVariation.selectEndpoint a (baseG tuple) j ∈ torusInterval ∧
        LambdaVariation.selectEndpoint b (baseG tuple) j ∈ torusInterval
      rw [LambdaVariation.selectEndpoint_apply_of_lt _ _ hlt,
        LambdaVariation.selectEndpoint_apply_of_lt _ _ hlt,
        mem_torusInterval_iff, mem_torusInterval_iff]
      have h := ((isTorusIntervalFamily_iff).mp (hab j)).1 ⟨baseG tuple j, hlt⟩
      exact ⟨⟨h.1, h.2.1.le.trans h.2.2⟩, ⟨h.1.trans h.2.1.le, h.2.2⟩⟩
    have hy_mem : ∀ β ∈ P_erase, y β ∈ torusCube d := fun β _ ↦ cornerPoint_mem_torusCube
      (α.erase k_last) β (fun j hj ↦ (hab_mem j hj).1) (fun j hj ↦ (hab_mem j hj).2) hx
    let n_prev : ℕ := tuple r_prev + 1
    let term1D : ℕ → Finset (Fin d) → ℝ≥0∞ := fun s β ↦ ENNReal.ofReal
      (|mixedDiff f {k_last} (selectEndpoint a (Function.update (baseG tuple) k_last s))
          (selectEndpoint b (Function.update (baseG tuple) k_last s)) (y β)| / |Λ (s + 1)|)
    have hterm_s : ∀ s ∈ S_last tuple, term (Function.update (baseG tuple) k_last s) ≤
        ENNReal.ofReal (outerTerm tuple) * ∑ β ∈ P_erase, term1D s β := fun s hs ↦ by
      have hs_ge := (Finset.mem_filter.mp hs).2; let g := Function.update (baseG tuple) k_last s
      have hmixed_le : |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| ≤
          ∑ β ∈ P_erase,
            |mixedDiff f {k_last} (selectEndpoint a g) (selectEndpoint b g) (y β)| :=
        (abs_mixedDiff_le_sum_abs_singleton_erase f hk_last _ _ x).trans_eq
          (Finset.sum_congr rfl fun β _ ↦
            congrArg (fun z ↦ |mixedDiff f {k_last} (selectEndpoint a g) (selectEndpoint b g) z|)
              (cornerPoint_congr_on (α.erase k_last) β (fun j hj ↦ by
                have hne : j ≠ k_last := (Finset.mem_erase.mp hj).1
                have hlt := hbase_lt j hj; have hlt_g : g j < m j := by simpa [g, hne] using hlt
                change LambdaVariation.selectEndpoint a g j =
                  LambdaVariation.selectEndpoint a (baseG tuple) j ∧
                  LambdaVariation.selectEndpoint b g j =
                    LambdaVariation.selectEndpoint b (baseG tuple) j
                rw [LambdaVariation.selectEndpoint_apply_of_lt _ _ hlt_g,
                  LambdaVariation.selectEndpoint_apply_of_lt _ _ hlt,
                  LambdaVariation.selectEndpoint_apply_of_lt _ _ hlt_g,
                  LambdaVariation.selectEndpoint_apply_of_lt _ _ hlt]
                simp [g, hne]) x))
      have hinv_prod : (∏ j ∈ α, |Γ (g j + 1)|)⁻¹ ≤ outerTerm tuple * |Λ (s + 1)|⁻¹ := by
        have hidx_bij : ∏ j ∈ α, |Γ (g j + 1)| = ∏ r : Fin (q' + 2), |Γ (g (π r).1 + 1)| :=
          (Finset.prod_coe_sort α (fun j ↦ |Γ (g j + 1)|)).symm.trans
            ((Fintype.prod_equiv π (fun r : Fin (q' + 2) ↦ |Γ (g (π r).1 + 1)|)
              (fun j : α ↦ |Γ (g j.1 + 1)|) (fun _ ↦ rfl)).symm)
        rw [hidx_bij, Fin.prod_univ_castSucc,
          show g (π (Fin.last (q' + 1))).1 = s by simp [g, k_last]]
        have hcast_g : ∀ r : Fin (q' + 1), g (π r.castSucc).1 = tuple r := fun r ↦ by
          have hne : (π r.castSucc).1 ≠ k_last :=
            fun h ↦ Fin.castSucc_ne_last r (π.injective (Subtype.ext h))
          simp [g, hne, hbaseG_apply]
        simp_rw [hcast_g]
        have hΛs_pos := hΛ.pos (Nat.succ_pos s)
        have hAs_pos : 0 < A (s + 1) := by linarith [hA_ge (s + 1)]
        have hΓ_s : |Γ (s + 1)|⁻¹ =
            ((Λ (s + 1) / ((s + 1 : ℕ) : ℝ)) * A (s + 1)) * |Λ (s + 1)|⁻¹ := by
          rw [abs_of_pos (div_pos (by positivity) hAs_pos), abs_of_pos hΛs_pos]
          dsimp [Γ]; field_simp [hΛs_pos.ne', hAs_pos.ne']
        have huA_le := huA_anti (Set.mem_Ici.mpr (by omega : 1 ≤ n_prev))
          (Set.mem_Ici.mpr (by omega : 1 ≤ s + 1)) (by omega : n_prev ≤ s + 1)
        have hΓ_tuple : (∏ r : Fin (q' + 1), |Γ (tuple r + 1)|)⁻¹ =
            ∏ r : Fin (q' + 1), (A (tuple r + 1) / ((tuple r + 1 : ℕ) : ℝ)) := by
          rw [← Finset.prod_inv_distrib]; refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [abs_of_pos (div_pos (by positivity) (by linarith [hA_ge (tuple r + 1)]))]
          dsimp [Γ]; rw [inv_div]
        rw [mul_inv, hΓ_s, hΓ_tuple]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huA_le (by positivity))
          (Finset.prod_nonneg fun r _ ↦ div_nonneg (by linarith [hA_ge (tuple r + 1)])
            (by positivity))).trans_eq (by dsimp [outerTerm, n_prev]; ring)
      have hdiv_le : |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| /
          ∏ j ∈ α, |Γ (g j + 1)| ≤ outerTerm tuple * ∑ β ∈ P_erase,
            (|mixedDiff f {k_last} (selectEndpoint a g) (selectEndpoint b g) (y β)| /
              |Λ (s + 1)|) := by
        rw [div_eq_mul_inv, ← Finset.sum_div, ← div_eq_mul_inv]
        exact (mul_le_mul hmixed_le hinv_prod (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq (by rw [div_eq_mul_inv]; ring)
      exact (ENNReal.ofReal_le_ofReal hdiv_le).trans_eq
        (by rw [ENNReal.ofReal_mul (houter_nonneg tuple),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)])
    refine (Finset.sum_le_sum hterm_s).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β hβ ↦
      singleton_variation_filter_le f k_last m a b hab (baseG tuple) (hy_mem β hβ)
        (fun s ↦ tuple r_prev ≤ s) (hM k_last)) bot_le).trans_eq ?_
    have hcard_erase : (α.erase k_last).card = q' + 1 := by
      rw [Finset.card_erase_of_mem hk_last, ← hcard_eq]; omega
    rw [Finset.sum_const, Finset.card_powerset, hcard_erase, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (houter_nonneg tuple)]; congr 1; push_cast; ring
  let Ψ : (Fin (q' + 1) → ℕ) → Σ _ : ℕ, (Fin q' → ℕ) :=
    fun tuple ↦ ⟨tuple r_prev, fun r' : Fin q' ↦ tuple r'.castSucc⟩
  have hΨ_inj : Function.Injective Ψ := fun t₁ t₂ heq ↦ by
    ext r; induction r using Fin.lastCases with
    | last => exact congrArg Sigma.fst heq
    | cast r' => exact congrFun (eq_of_heq (Sigma.mk.inj heq).2) r'
  have hΨ_mem : ∀ tuple ∈ T_σ, (Ψ tuple).1 ∈ Finset.range (m k_prev) ∧
      (Ψ tuple).2 ∈ Fintype.piFinset (fun _ : Fin q' ↦ Finset.Icc 0 (Ψ tuple).1) :=
    fun tuple htuple ↦ by
      rcases Finset.mem_filter.mp htuple with ⟨htuple_box, htuple_mono⟩
      rw [Fintype.mem_piFinset] at htuple_box
      exact ⟨by simpa [Ψ, k_prev, r_prev] using htuple_box r_prev,
        Fintype.mem_piFinset.mpr fun r' ↦
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, htuple_mono (Fin.le_last r'.castSucc)⟩⟩
  let kTerm : ℕ → ℝ := fun k ↦ Λ (k + 1) * A (k + 1) ^ α.card / ((k + 1 : ℕ) : ℝ) ^ 2
  let fΨ : ℕ → (Fin q' → ℕ) → ℝ :=
    fun k τ ↦ kTerm k * ∏ r' : Fin q', (1 / ((τ r' + 1 : ℕ) : ℝ))
  have houter_le : ∀ tuple ∈ T_σ,
      outerTerm tuple ≤ fΨ (tuple r_prev) (fun r' ↦ tuple r'.castSucc) := fun tuple htuple ↦ by
    have htuple_mono := (Finset.mem_filter.mp htuple).2; let k : ℕ := tuple r_prev
    have hA_prod_le : (∏ r : Fin (q' + 1), (A (tuple r + 1) / ((tuple r + 1 : ℕ) : ℝ))) ≤
        A (k + 1) ^ (q' + 1) * ∏ r : Fin (q' + 1), (1 / ((tuple r + 1 : ℕ) : ℝ)) := by
      have hconst_prod : (∏ _r : Fin (q' + 1), A (k + 1)) = A (k + 1) ^ (q' + 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← hconst_prod, ← Finset.prod_mul_distrib]
      refine fin_prod_le_prod
        (fun r : Fin (q' + 1) ↦ A (tuple r + 1) / ((tuple r + 1 : ℕ) : ℝ))
        (fun r : Fin (q' + 1) ↦ A (k + 1) * (1 / ((tuple r + 1 : ℕ) : ℝ)))
        (fun r ↦ div_nonneg (by linarith [hA_ge (tuple r + 1)]) (by positivity))
        (fun r ↦ by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right
            (hA_mono (Nat.succ_le_succ (htuple_mono (Fin.le_last r)))) (by positivity))
    have hΛ_nonneg : 0 ≤ (Λ (k + 1) / ((k + 1 : ℕ) : ℝ)) * A (k + 1) :=
      mul_nonneg (div_nonneg (hΛ.pos (Nat.succ_pos k)).le (by positivity))
        (by linarith [hA_ge (k + 1)])
    refine (mul_le_mul_of_nonneg_left hA_prod_le hΛ_nonneg).trans_eq ?_
    dsimp [fΨ, kTerm]
    rw [Fin.prod_univ_castSucc]
    have hpow_card : A (k + 1) * A (k + 1) ^ (q' + 1) = A (k + 1) ^ α.card := by
      rw [← pow_succ', show q' + 1 + 1 = α.card by omega]
    have hr_prev_eq : tuple (Fin.last q') = k := rfl
    rw [hr_prev_eq]
    calc
      Λ (k + 1) / ((k + 1 : ℕ) : ℝ) * A (k + 1) *
          (A (k + 1) ^ (q' + 1) *
            ((∏ i : Fin q', 1 / ((tuple i.castSucc + 1 : ℕ) : ℝ)) *
              (1 / ((k + 1 : ℕ) : ℝ))))
        = (Λ (k + 1) * (A (k + 1) * A (k + 1) ^ (q' + 1)) / ((k + 1 : ℕ) : ℝ) ^ 2) *
            ∏ i : Fin q', 1 / ((tuple i.castSucc + 1 : ℕ) : ℝ) := by ring
      _ = (Λ (k + 1) * A (k + 1) ^ α.card / ((k + 1 : ℕ) : ℝ) ^ 2) *
            ∏ r' : Fin q', 1 / ((tuple r'.castSucc + 1 : ℕ) : ℝ) := by rw [hpow_card]
  let sTerm : ℕ → ℝ := fun k ↦
    (Λ (k + 1) * Real.log ((k + 1 : ℕ) : ℝ) ^ (d - 2) / ((k + 1 : ℕ) : ℝ) ^ 2) * A (k + 1) ^ d
  have hsTerm_nonneg : ∀ k : ℕ, 0 ≤ sTerm k := fun k ↦ by
    have := hΛ.pos (Nat.succ_pos k)
    have := Real.log_nonneg (by exact_mod_cast Nat.succ_pos k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
    have := hA_ge (k + 1); dsimp [sTerm]; positivity
  let termK : ℕ → ℝ := fun k ↦ kTerm k * (∑ j ∈ Finset.Icc 0 k, (1 / ((j + 1 : ℕ) : ℝ))) ^ q'
  have hT_sum : ∑ tuple ∈ T_σ, outerTerm tuple ≤
      Λ 1 * A 1 ^ α.card + 6 ^ d * ∑' k : ℕ, sTerm k := by
    have h1 : ∑ tuple ∈ T_σ, outerTerm tuple ≤ ∑ k ∈ Finset.range (m k_prev), termK k := by
      refine (Finset.sum_le_sum houter_le).trans ?_
      rw [← Finset.sum_image (f := fun p : Σ _ : ℕ, (Fin q' → ℕ) ↦ fΨ p.1 p.2)
        (fun t₁ _ t₂ _ h ↦ hΨ_inj h)]
      let targetSigma : Finset (Σ k : ℕ, Fin q' → ℕ) :=
        (Finset.range (m k_prev)).sigma (fun k ↦ Fintype.piFinset (fun _ : Fin q' ↦ Finset.Icc 0 k))
      have himg_sub : T_σ.image Ψ ⊆ targetSigma := fun p hp_mem ↦ by
        rcases Finset.mem_image.mp hp_mem with ⟨tuple, htuple, rfl⟩
        exact Finset.mem_sigma.mpr (hΨ_mem tuple htuple)
      have hnonneg_p : ∀ p : Σ _ : ℕ, Fin q' → ℕ, p ∈ targetSigma → 0 ≤ fΨ p.1 p.2 := fun p _ ↦ by
        have := hΛ.pos (Nat.succ_pos p.1); have := hA_ge (p.1 + 1)
        exact mul_nonneg (by dsimp [kTerm]; positivity)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
      refine (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
        (fun p hp _ ↦ hnonneg_p p hp)).trans_eq ?_
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [fΨ, termK]
      rw [Finset.sum_pow' (Finset.Icc 0 k) (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) q',
        Finset.mul_sum]
    refine h1.trans ?_
    by_cases hm0 : m k_prev = 0
    · simp only [hm0, Finset.range_zero, Finset.sum_empty]
      have := hΛ.pos le_rfl; have := hA_ge 1
      have htsum : 0 ≤ ∑' k : ℕ, sTerm k := tsum_nonneg hsTerm_nonneg; positivity
    · have hm_pos := Nat.pos_of_ne_zero hm0
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm_pos]; simp only [zero_add]
      have hterm0 : termK 0 = Λ 1 * A 1 ^ α.card := by simp [termK, kTerm]
      have hIco_le : ∑ k ∈ Finset.Ico 1 (m k_prev), termK k ≤ 6 ^ d * ∑' k : ℕ, sTerm k := by
        refine (Finset.sum_le_sum fun k hk ↦ harmonic_pow_term_le
          (Finset.mem_Ico.mp hk).1 hq'_le hp_le_d (hΛ.pos (Nat.succ_pos k))
          (hA_ge (k + 1))).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (hA_sum.sum_le_tsum (Finset.Ico 1 (m k_prev)) fun k _ ↦ hsTerm_nonneg k) (by positivity)
      rw [hterm0]; gcongr
  refine (hS_le.trans (Finset.sum_le_sum hinner_le)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun tuple _ ↦
    mul_nonneg (by positivity) (houter_nonneg tuple), ← Finset.mul_sum]
  have hpow_eq : (2 : ℝ) ^ (q' + 1) = 2 ^ (α.card - 1) := by congr 1; omega
  rw [hpow_eq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hT_sum (by positivity))

/-- **Theorem 1** (`main.tex`, lines 236–247):
for $d \ge 2$, if $\Lambda = \{\lambda_n\}_{n=1}^\infty$ is a proper weight sequence with
$\lambda_n / n \downarrow 0$ and $\sum_{n=1}^\infty \lambda_n \log^{d-2} n / n^2 < \infty$, then
there exists a positive sequence $\Gamma = \{\gamma_n\}_{n=1}^\infty$ with $\gamma_n = o(n)$ such
that $PBV_\Lambda \subseteq BV_\Gamma$. -/
theorem theorem_1 {d : ℕ} (hd : 2 ≤ d) {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (hmono : AntitoneOn (fun n : ℕ ↦ Λ n / (n : ℝ)) (Set.Ici 1))
    (htend : Tendsto (fun n : ℕ ↦ Λ n / (n : ℝ)) atTop (𝓝 0))
    (hsum : Summable (fun n : ℕ ↦
      Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2)) :
    ∃ Γ : ℕ → ℝ, IsLittleOHarmonic Γ ∧ PBVLambda d Λ ⊆ BVLambda d Γ := by
  obtain ⟨A, hA_ge, hA_mono, hA_tend, huA_anti, hA_sum⟩ :=
    exists_seq_of_theorem_1 (by omega : 1 ≤ d) hΛ hmono htend hsum
  let Γ : ℕ → ℝ := fun n ↦ (n : ℝ) / A n
  have hΓ_littleO : IsLittleOHarmonic Γ := by
    rw [isLittleOHarmonic_def]
    refine ⟨fun n hn ↦ div_pos (by positivity) (by linarith [hA_ge n]), ?_⟩
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hA_tend).congr'
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    dsimp [Γ]; field_simp [hn_ne]
  refine ⟨Γ, hΓ_littleO, fun f hf ↦ ?_⟩
  rw [mem_pbvLambda_iff_forall] at hf; rw [mem_bvLambda_iff_forall_nonempty]; intro α hα
  rcases Nat.lt_trichotomy α.card 1 with h0 | h1 | hp2
  · have hcard0 : α.card = 0 := by omega
    rw [Finset.card_eq_zero] at hcard0; subst hcard0; exact absurd hα Finset.not_nonempty_empty
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1
    have hle := indexSetVariation_le_of_inv_le (Λ := fun _ : Fin d ↦ Γ) (Γ := fun _ : Fin d ↦ Λ)
      (α := {k}) (c := fun _ ↦ (Λ 1 / 1) * A 1)
      (fun _ _ ↦ by have := hΛ.pos le_rfl; have := hA_ge 1; positivity)
      (fun _ _ s hs ↦ by
        have hΛs_pos := hΛ.pos hs
        have hΓs_pos : 0 < Γ s := div_pos (by positivity) (by linarith [hA_ge s])
        rw [abs_of_pos hΓs_pos, abs_of_pos hΛs_pos]; dsimp [Γ]
        have huA_le := huA_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
        simp only [Nat.cast_one] at huA_le
        rw [inv_div, show A s / (s : ℝ) = ((Λ s / (s : ℝ)) * A s) * (Λ s)⁻¹ by
          field_simp [hΛs_pos.ne']]
        exact mul_le_mul_of_nonneg_right huA_le (by positivity)) f
    rw [Finset.prod_singleton] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf k))
  · let M : ℝ := ∑ i : Fin d, (indexSetVariation (fun _ ↦ Λ) {i} f).toReal
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hM_bound : ∀ i : Fin d, indexSetVariation (fun _ ↦ Λ) {i} f ≤ ENNReal.ofReal M :=
      fun i ↦ (ENNReal.ofReal_toReal (hf i).ne).symm.trans_le (ENNReal.ofReal_le_ofReal
        (Finset.single_le_sum (f := fun j : Fin d ↦ (indexSetVariation (fun _ ↦ Λ) {j} f).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i)))
    let innerC : ℝ := (2 ^ (α.card - 1) * M) * (Λ 1 * A 1 ^ α.card + 6 ^ d * ∑' k : ℕ,
      (Λ (k + 1) * Real.log ((k + 1 : ℕ) : ℝ) ^ (d - 2) / ((k + 1 : ℕ) : ℝ) ^ 2) *
        A (k + 1) ^ d)
    let C_bound : ℝ := (Nat.factorial α.card : ℝ) * innerC
    have hslice : ∀ x ∈ torusCube d, sliceVariation (fun _ ↦ Γ) α f x ≤ ENNReal.ofReal C_bound :=
      fun x hx ↦ by
        change LambdaVariation.sliceVariation (fun _ ↦ Γ) α f x ≤ ENNReal.ofReal C_bound
        rw [LambdaVariation.sliceVariation_def]
        refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
        rw [LambdaVariation.variationFiniteSum_def]
        let e : Fin α.card ≃ α := α.equivFin.symm
        let idx : Equiv.Perm (Fin α.card) → Fin α.card → Fin d := fun σ r ↦ (e (σ r)).1
        let S_σ : Equiv.Perm (Fin α.card) → Finset (Fin d → ℕ) := fun σ ↦
          (boxIndexFinset α m).filter (fun g ↦ Monotone (fun r : Fin α.card ↦ g (idx σ r)))
        have hcov : boxIndexFinset α m ⊆ Finset.univ.biUnion S_σ := fun g hg ↦ by
          obtain ⟨σ, hσ⟩ := exists_perm_monotone (fun r : Fin α.card ↦ g (e r).1)
          exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ σ,
            Finset.mem_filter.mpr ⟨hg, fun _ _ hr ↦ hσ hr⟩⟩
        let term : (Fin d → ℕ) → ℝ≥0∞ := fun g ↦ ENNReal.ofReal
          (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| / ∏ j ∈ α, |Γ (g j + 1)|)
        refine (Finset.sum_le_sum_of_subset hcov).trans
          ((sum_biUnion_le_sum Finset.univ S_σ _).trans ((Finset.sum_le_sum fun σ _ ↦
            theorem_1_perm_sum_le hΛ hA_ge hA_mono huA_anti hA_sum f M hM_nonneg hM_bound
              α hp2 m a b hab hx σ).trans_eq ?_))
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    change LambdaVariation.indexSetVariation (fun _ ↦ Γ) α f < ⊤
    rw [LambdaVariation.indexSetVariation_def]
    exact lt_of_le_of_lt (iSup₂_le hslice) ENNReal.ofReal_lt_top

/-- **Corollary 1** (`main.tex`, lines 312–315):
for $d \ge 2$, if $\Lambda = \{\lambda_n\}_{n=1}^\infty$ is a proper weight sequence with
$\lambda_n / n \downarrow 0$ and $\sum_{n=1}^\infty \lambda_n \log^{d-2} n / n^2 < \infty$, then
$PBV_\Lambda \subseteq CV_H$. -/
theorem corollary_1 {d : ℕ} (hd : 2 ≤ d) {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (hmono : AntitoneOn (fun n : ℕ ↦ Λ n / (n : ℝ)) (Set.Ici 1))
    (htend : Tendsto (fun n : ℕ ↦ Λ n / (n : ℝ)) atTop (𝓝 0))
    (hsum : Summable (fun n : ℕ ↦
      Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2)) :
    PBVLambda d Λ ⊆ CVH d := by
  obtain ⟨Γ, hΓ, hsub⟩ := theorem_1 hd hΛ hmono htend hsum
  exact fun _ hf ↦ iUnion_bvLambda_isLittleOHarmonic_subset_cvH d
    (Set.mem_iUnion.mpr ⟨Γ, Set.mem_iUnion.mpr ⟨hΓ, hsub hf⟩⟩)

/-- **Theorem A(3)** (Goginava–Sahakian, `main.tex`, lines 222–227):
in dimension $d = 2$, if $\Lambda = \{\lambda_n\}_{n=1}^\infty$ is a proper weight sequence with
$\lambda_n / n \downarrow 0$ and $\sum_{n=1}^\infty \lambda_n / n^2 < \infty$, then
$PBV_\Lambda \subseteq BV_H$. -/
theorem theorem_A_3 {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (hmono : AntitoneOn (fun n : ℕ ↦ Λ n / (n : ℝ)) (Set.Ici 1))
    (htend : Tendsto (fun n : ℕ ↦ Λ n / (n : ℝ)) atTop (𝓝 0))
    (hsum : Summable (fun n : ℕ ↦ Λ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2)) :
    PBVLambda 2 Λ ⊆ BVH 2 := by
  have hsum2 : Summable (fun n : ℕ ↦
      Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (2 - 2) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    simpa using hsum
  exact (corollary_1 (d := 2) le_rfl hΛ hmono htend hsum2).trans (cvH_subset_bvH 2)

end Papers.arxiv_1210_4440

end
end
