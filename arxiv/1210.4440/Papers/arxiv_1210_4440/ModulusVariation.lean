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

public import PaperLib.Analysis.Fourier.MultipleFourier.LambdaConvergence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_1210_4440.Defs
public import Papers.arxiv_1210_4440.VariationInclusions

/-!
# Partial Modulus of Variation and Convergence of Multiple Fourier Series

This module formalizes Theorem 2, Theorem 4, and Corollary 4 of U. Goginava and A. Sahakian,
*"On the convergence of multiple Fourier series of functions of bounded partial generalized
variation"* (`arXiv:1210.4440v1`):

* **Theorem 2** (`theorem_2`, `main.tex`, lines 330–341): For every dimension
  $d \ge 1$, if $\sum_{j=1}^\infty v_i(2^j, f)^{1/d} / 2^{j/d} < \infty$ for all $i \in
  \{1, \ldots, d\}$, then $f \in BV_\Delta$ for some $\Delta = \{\delta_n\}$ with
  $\delta_n = o(n)$, proved directly under standard Lean axioms via dyadic shell decomposition.
* **Theorem 4** (`summable_modulus_dyadic_iff_from_zero`, `ModulusConvergenceClass`, `theorem_4`,
  `main.tex`, lines 698–705): The class of torus functions satisfying
  $\sum_{j=0}^\infty v_i(2^j, f)^{1/d} / 2^{j/d} < \infty$ for all $i$ is a class of convergence
  on $T^d$.
* **Corollary 4** (`ModulusBigOClass`, `corollary_4`, `main.tex`, lines 707–714): For any
  $\alpha \in (0, 1)$, the class of torus functions with $v_i(n, f) = O(n^\alpha)$ is a class of
  convergence on $T^d$.
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset LambdaVariation MultipleFourier
open scoped ENNReal

/-! ## Abel–Dini Weight Sequence Construction -/

private theorem abel_dini_summable {a : ℕ → ℝ} (hpos : ∀ j : ℕ, 0 < a j) (ha : Summable a) :
    ∃ B : ℕ → ℝ, B 0 = 1 ∧ Monotone B ∧ (∀ j : ℕ, 1 ≤ B j) ∧
      Tendsto B atTop atTop ∧ Summable (fun j : ℕ ↦ B j * a j) := by
  let R : ℕ → ℝ := fun j ↦ ∑' m : ℕ, a (j + m)
  have hsum_tail : ∀ j : ℕ, Summable (fun m : ℕ ↦ a (j + m)) := fun j ↦ by
    simpa [add_comm j] using (summable_nat_add_iff j).mpr ha
  have hR_step : ∀ j : ℕ, R j = a j + R (j + 1) := fun j ↦ by
    dsimp [R]; rw [(hsum_tail j).tsum_eq_zero_add]; simp only [add_zero]
    rw [show (fun m : ℕ ↦ a (j + (m + 1))) = fun m : ℕ ↦ a (j + 1 + m) from
      funext fun m ↦ by rw [add_assoc, add_comm 1 m]]
  have hR_pos : ∀ j : ℕ, 0 < R j := fun j ↦ by
    have hnn : 0 ≤ R (j + 1) := tsum_nonneg fun m ↦ (hpos _).le
    linarith [hR_step j, hpos j]
  have hR_anti : Antitone R := antitone_nat_of_succ_le fun j ↦ by linarith [hR_step j, hpos j]
  have hR_tendsto : Tendsto R atTop (𝓝 0) := by
    have hEq : R = fun j ↦ (∑' k : ℕ, a k) - ∑ k ∈ Finset.range j, a k := funext fun j ↦ by
      have hsum_j := ha.sum_add_tsum_nat_add j
      have htail : (∑' i : ℕ, a (i + j)) = R j := tsum_congr fun i ↦ by rw [add_comm i j]
      rw [htail] at hsum_j
      exact eq_sub_of_add_eq' hsum_j
    rw [hEq]
    have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, a k)).sub ha.hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  have hdiv_sum : Summable (fun j : ℕ ↦ a j / Real.sqrt (R j)) := by
    refine summable_of_sum_range_le (c := 2 * Real.sqrt (R 0))
      (fun j ↦ div_nonneg (hpos j).le (Real.sqrt_nonneg _)) fun N ↦ ?_
    have hstep_le : ∀ j : ℕ,
        a j / Real.sqrt (R j) ≤ 2 * (Real.sqrt (R j) - Real.sqrt (R (j + 1))) := fun j ↦ by
      have hsj : 0 < Real.sqrt (R j) := Real.sqrt_pos.mpr (hR_pos j)
      have hsj1 : Real.sqrt (R (j + 1)) ≤ Real.sqrt (R j) :=
        Real.sqrt_le_sqrt (hR_anti (Nat.le_succ j))
      have hdiff_sq : a j = (Real.sqrt (R j) - Real.sqrt (R (j + 1))) *
          (Real.sqrt (R j) + Real.sqrt (R (j + 1))) := by
        have h1 : R j = Real.sqrt (R j) ^ 2 := (Real.sq_sqrt (hR_pos j).le).symm
        have h2 : R (j + 1) = Real.sqrt (R (j + 1)) ^ 2 :=
          (Real.sq_sqrt (hR_pos (j + 1)).le).symm
        linarith [hR_step j]
      rw [hdiff_sq, mul_div_assoc]
      have hdiv_2 : (Real.sqrt (R j) + Real.sqrt (R (j + 1))) / Real.sqrt (R j) ≤ 2 :=
        (div_le_iff₀ hsj).mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hdiv_2 (sub_nonneg.mpr hsj1)
      linarith
    calc ∑ j ∈ Finset.range N, a j / Real.sqrt (R j)
        ≤ ∑ j ∈ Finset.range N, 2 * (Real.sqrt (R j) - Real.sqrt (R (j + 1))) :=
          Finset.sum_le_sum fun j _ ↦ hstep_le j
      _ = 2 * (Real.sqrt (R 0) - Real.sqrt (R N)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j ↦ Real.sqrt (R j)) N]
      _ ≤ 2 * Real.sqrt (R 0) := by linarith [Real.sqrt_nonneg (R N)]
  let B : ℕ → ℝ := fun j ↦ Real.sqrt (R 0) / Real.sqrt (R j)
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · simp [B, (Real.sqrt_pos.mpr (hR_pos 0)).ne']
  · exact fun i j hij ↦ div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
      (Real.sqrt_pos.mpr (hR_pos j)) (Real.sqrt_le_sqrt (hR_anti hij))
  · exact fun j ↦ (one_le_div (Real.sqrt_pos.mpr (hR_pos j))).mpr
      (Real.sqrt_le_sqrt (hR_anti (Nat.zero_le j)))
  · have hsqrt : Tendsto (fun j : ℕ ↦ Real.sqrt (R j)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hR_tendsto
    have hinv := Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsqrt
        (Filter.Eventually.of_forall fun j ↦ Real.sqrt_pos.mpr (hR_pos j)))
    rw [show B = fun j : ℕ ↦ Real.sqrt (R 0) * (Real.sqrt (R j))⁻¹ from
      funext fun j ↦ by simp [B, div_eq_mul_inv]]
    exact Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (hR_pos 0)) hinv
  · rw [show (fun j : ℕ ↦ B j * a j) = fun j : ℕ ↦ Real.sqrt (R 0) * (a j / Real.sqrt (R j))
      from funext fun j ↦ by dsimp [B]; ring]
    exact hdiv_sum.mul_left _

private theorem isLittleOHarmonic_of_monotone_tendsto {B : ℕ → ℝ}
    (hB_ge : ∀ j : ℕ, 1 ≤ B j) (hB_tend : Tendsto B atTop atTop) :
    IsLittleOHarmonic (fun n : ℕ ↦ if n = 0 then 1 else (n : ℝ) / B (Nat.log 2 (max 1 n))) := by
  rw [isLittleOHarmonic_def]
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte]
    exact div_pos (by positivity) (lt_of_lt_of_le zero_lt_one (hB_ge _))
  · have hlog_tend : Tendsto (fun n : ℕ ↦ Nat.log 2 (max 1 n)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro k
      refine ⟨2 ^ k, fun n hn ↦ (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) ?_).mpr
        (hn.trans (le_max_right 1 n))⟩
      exact Nat.pos_iff_ne_zero.mp
        (lt_of_lt_of_le (Nat.one_le_pow k 2 (by norm_num)) (hn.trans (le_max_right 1 n)))
    refine (tendsto_inv_atTop_zero.comp (hB_tend.comp hlog_tend)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    dsimp only [Function.comp_def]
    simp only [hn0, ↓reduceIte]
    field_simp [hn_ne]

/-! ## Dyadic Shell Bounds for Mixed Differences -/

private theorem mem_Ico_of_log_eq {t r : ℕ} (h : Nat.log 2 (t + 1) = r) :
    t ∈ Finset.Ico (2 ^ r - 1) (2 ^ (r + 1) - 1) := by
  have h1 : 2 ^ r ≤ t + 1 := h ▸ Nat.pow_log_le_self 2 (Nat.succ_ne_zero t)
  have h2 : t + 1 < 2 ^ (r + 1) := h ▸ Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (t + 1)
  rw [Finset.mem_Ico]; omega

private theorem card_Ico_dyadic (r : ℕ) :
    (Finset.Ico (2 ^ r - 1) (2 ^ (r + 1) - 1)).card = 2 ^ r := by
  rw [Nat.card_Ico]
  have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
  have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
  omega

private theorem card_log_fiber_le {m r : ℕ} :
    ((Finset.range m).filter (fun t ↦ Nat.log 2 (t + 1) = r)).card ≤ 2 ^ r := by
  calc ((Finset.range m).filter (fun t ↦ Nat.log 2 (t + 1) = r)).card
      ≤ (Finset.Ico (2 ^ r - 1) (2 ^ (r + 1) - 1)).card :=
        Finset.card_le_card fun t ht ↦ mem_Ico_of_log_eq (Finset.mem_filter.mp ht).2
    _ = 2 ^ r := card_Ico_dyadic r

private theorem card_box_filter_le {d : ℕ} (β : Finset (Fin d)) (m s : Fin d → ℕ) :
    ((boxIndexFinset β m).filter (fun h ↦ ∀ j ∈ β, Nat.log 2 (h j + 1) = s j)).card ≤
      ∏ j ∈ β, 2 ^ (s j) := by
  let T : Finset (∀ j ∈ β, ℕ) :=
    Finset.pi β fun j ↦ Finset.Ico (2 ^ (s j) - 1) (2 ^ (s j + 1) - 1)
  have hcard_T : T.card = ∏ j ∈ β, 2 ^ (s j) := by
    rw [Finset.card_pi]
    exact Finset.prod_congr rfl fun j _ ↦ card_Ico_dyadic (s j)
  rw [← hcard_T]
  refine Finset.card_le_card_of_injOn (fun h j _ ↦ h j) (fun h hh ↦ ?_) (fun h₁ hh₁ h₂ hh₂ heq ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_pi]
    intro j hj
    exact mem_Ico_of_log_eq ((Finset.mem_filter.mp hh).2 j hj)
  · rw [Finset.mem_coe, Finset.mem_filter, mem_boxIndexFinset_iff] at hh₁ hh₂
    ext j
    by_cases hj : j ∈ β
    · exact congrFun (congrFun heq j) hj
    · rw [hh₁.1.2 j hj, hh₂.1.2 j hj]

private theorem prod_rpow_of_nonneg {ι : Type*} (α : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ α, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ α, f i) ^ p = ∏ i ∈ α, (f i) ^ p := by
  classical
  induction α using Finset.induction_on with
  | empty => simp
  | insert a β ha ih =>
    have hf_a : 0 ≤ f a := hf a (Finset.mem_insert_self a β)
    have hf_β : ∀ i ∈ β, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Real.mul_rpow hf_a (Finset.prod_nonneg hf_β),
      ih hf_β, Finset.prod_insert ha]

private theorem box_shell_eq_image {d : ℕ} {α : Finset (Fin d)} (m s : Fin d → ℕ)
    {k : Fin d} (hk : k ∈ α) :
    (boxIndexFinset α m).filter (fun g ↦ ∀ j ∈ α, Nat.log 2 (g j + 1) = s j) =
      (((boxIndexFinset (α.erase k) m).filter
          (fun h ↦ ∀ j ∈ α.erase k, Nat.log 2 (h j + 1) = s j)) ×ˢ
        ((Finset.range (m k)).filter (fun t ↦ Nat.log 2 (t + 1) = s k))).image
        (fun p ↦ Function.update p.1 k p.2) ∧
      Set.InjOn (fun p : (Fin d → ℕ) × ℕ ↦ Function.update p.1 k p.2)
        ↑(((boxIndexFinset (α.erase k) m).filter
            (fun h ↦ ∀ j ∈ α.erase k, Nat.log 2 (h j + 1) = s j)) ×ˢ
          ((Finset.range (m k)).filter (fun t ↦ Nat.log 2 (t + 1) = s k))) := by
  refine ⟨?_, ?_⟩
  · ext g
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter,
      mem_boxIndexFinset_iff, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hm, h0⟩, hlog⟩
      refine ⟨(Function.update g k 0, g k), ⟨⟨⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, fun j hj ↦ ?_⟩,
        ⟨hm k hk, hlog k hk⟩⟩, ?_⟩
      · simpa [hj.1] using hm j hj.2
      · by_cases hjk : j = k
        · simp [hjk]
        · simp [hjk, h0 j fun h ↦ hj ⟨hjk, h⟩]
      · simpa [hj.1] using hlog j hj.2
      · ext j; by_cases hjk : j = k <;> simp [hjk]
    · rintro ⟨⟨h, t⟩, ⟨⟨⟨hmh, h0h⟩, hlogh⟩, ⟨hmk, hlogk⟩⟩, rfl⟩
      refine ⟨⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, fun j hj ↦ ?_⟩
      · by_cases hjk : j = k
        · subst hjk; simpa using hmk
        · simpa [hjk] using hmh j ⟨hjk, hj⟩
      · have hjk : j ≠ k := fun heq ↦ hj (heq ▸ hk)
        simpa [hjk] using h0h j fun h' ↦ hj h'.2
      · by_cases hjk : j = k
        · subst hjk; simpa using hlogk
        · simpa [hjk] using hlogh j ⟨hjk, hj⟩
  · rintro ⟨h₁, t₁⟩ hh₁ ⟨h₂, t₂⟩ hh₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at hh₁ hh₂
    have ht : t₁ = t₂ := by simpa using congrFun heq k
    subst ht
    ext j
    · by_cases hjk : j = k
      · rw [Finset.mem_filter, mem_boxIndexFinset_iff] at hh₁ hh₂
        rw [hjk, hh₁.1.1.2 k (Finset.notMem_erase k α), hh₂.1.1.2 k (Finset.notMem_erase k α)]
      · simpa [hjk] using congrFun heq j
    · rfl

private theorem sum_k_mixedDiff_le_modulus {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    {m : Fin d → ℕ} {a b : ∀ j : Fin d, Fin (m j) → ℝ} (k : Fin d)
    (habk : IsTorusIntervalFamily (m k) (a k) (b k))
    {y : Fin d → ℝ} (hy : y ∈ torusCube d) (h : Fin d → ℕ)
    {Kk : Finset ℕ} (hKk_sub : ∀ t ∈ Kk, t < m k) {N : ℕ} (hKk_card : Kk.card ≤ N)
    (hfin : partialModulusOfVariation k N f < ⊤) :
    ∑ t ∈ Kk, |mixedDiff f {k} (selectEndpoint a (Function.update h k t))
        (selectEndpoint b (Function.update h k t)) y| ≤
      (partialModulusOfVariation k N f).toReal := by
  let L := Kk.card
  let e := Kk.equivFin
  have ht_lt : ∀ u : Fin L, (e.symm u).1 < m k := fun u ↦ hKk_sub _ (e.symm u).2
  let a' : Fin L → ℝ := fun u ↦ a k ⟨(e.symm u).1, ht_lt u⟩
  let b' : Fin L → ℝ := fun u ↦ b k ⟨(e.symm u).1, ht_lt u⟩
  have hab' : IsTorusIntervalFamily L a' b' := by
    change LambdaVariation.IsTorusIntervalFamily L a' b'
    rw [LambdaVariation.isTorusIntervalFamily_iff]
    have hfamk := (LambdaVariation.isTorusIntervalFamily_iff).mp habk
    refine ⟨fun u ↦ hfamk.1 ⟨(e.symm u).1, ht_lt u⟩, fun u₁ u₂ hu ↦ hfamk.2 fun heq ↦ hu ?_⟩
    apply e.symm.injective; ext; exact congrArg Fin.val heq
  have hsum_eq :
      ∑ t ∈ Kk, |mixedDiff f {k} (selectEndpoint a (Function.update h k t))
          (selectEndpoint b (Function.update h k t)) y| =
        ∑ u : Fin L, |f (Function.update y k (b' u)) - f (Function.update y k (a' u))| := by
    rw [← Finset.sum_coe_sort Kk]
    refine Fintype.sum_equiv e _ _ fun t ↦ ?_
    have ht_mem : t.1 < m k := hKk_sub t.1 t.2
    have he_symm : (e.symm (e t)).1 = t.1 := congrArg Subtype.val (e.symm_apply_apply t)
    change |LambdaVariation.mixedDiff f {k}
        (LambdaVariation.selectEndpoint a (Function.update h k t.1))
        (LambdaVariation.selectEndpoint b (Function.update h k t.1)) y| = _
    rw [LambdaVariation.mixedDiff_singleton,
      LambdaVariation.selectEndpoint_apply_of_lt _ _ (by simpa using ht_mem),
      LambdaVariation.selectEndpoint_apply_of_lt _ _ (by simpa using ht_mem)]
    simp only [Function.update_self, a', b', he_symm]
  rw [hsum_eq]
  have hle_enn : ∑ u : Fin L, ENNReal.ofReal
        |f (Function.update y k (b' u)) - f (Function.update y k (a' u))| ≤
      partialModulusOfVariation k N f := by
    change _ ≤ LambdaVariation.partialModulusOfVariation k N f
    rw [LambdaVariation.partialModulusOfVariation_def]
    exact le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le L (le_iSup_of_le hKk_card
      (le_iSup_of_le a' (le_iSup_of_le b' (le_iSup_of_le hab' le_rfl))))))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hle_enn
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hle_enn

private theorem sum_shell_mixedDiff_le_coord {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    {α : Finset (Fin d)} {m s : Fin d → ℕ} {a b : ∀ j : Fin d, Fin (m j) → ℝ}
    (hab : ∀ j : Fin d, IsTorusIntervalFamily (m j) (a j) (b j))
    {x : Fin d → ℝ} (hx : x ∈ torusCube d)
    (hfin : ∀ (i : Fin d) (r : ℕ), partialModulusOfVariation i (2 ^ r) f < ⊤)
    {k : Fin d} (hk : k ∈ α) :
    ∑ g ∈ (boxIndexFinset α m).filter (fun g ↦ ∀ j ∈ α, Nat.log 2 (g j + 1) = s j),
        |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| ≤
      (2 : ℝ) ^ (α.card - 1) * (∏ j ∈ α.erase k, (2 : ℝ) ^ (s j)) *
        (partialModulusOfVariation k (2 ^ (s k)) f).toReal := by
  let Hs := (boxIndexFinset (α.erase k) m).filter
    (fun h ↦ ∀ j ∈ α.erase k, Nat.log 2 (h j + 1) = s j)
  let Kk := (Finset.range (m k)).filter (fun t ↦ Nat.log 2 (t + 1) = s k)
  obtain ⟨hbij, hinj⟩ := box_shell_eq_image m s hk
  rw [hbij, Finset.sum_image hinj, Finset.sum_product]
  change ∑ h ∈ Hs, ∑ t ∈ Kk, _ ≤ _
  have hinner : ∀ h ∈ Hs,
      ∑ t ∈ Kk, |mixedDiff f α (selectEndpoint a (Function.update h k t))
          (selectEndpoint b (Function.update h k t)) x| ≤
        (2 : ℝ) ^ (α.card - 1) * (partialModulusOfVariation k (2 ^ (s k)) f).toReal := by
    intro h hh
    have hh_mem : ∀ j ∈ α.erase k, h j < m j :=
      (mem_boxIndexFinset_iff.mp (Finset.mem_filter.mp hh).1).1
    have hstep_t : ∀ t ∈ Kk,
        |mixedDiff f α (selectEndpoint a (Function.update h k t))
            (selectEndpoint b (Function.update h k t)) x| ≤
          ∑ β ∈ (α.erase k).powerset,
            |mixedDiff f {k} (selectEndpoint a (Function.update h k t))
              (selectEndpoint b (Function.update h k t))
              (cornerPoint (α.erase k) β (selectEndpoint a h) (selectEndpoint b h) x)| := by
      intro t _
      have hcp_eq : ∀ β ∈ (α.erase k).powerset,
          cornerPoint (α.erase k) β (selectEndpoint a (Function.update h k t))
            (selectEndpoint b (Function.update h k t)) x =
          cornerPoint (α.erase k) β (selectEndpoint a h) (selectEndpoint b h) x := by
        intro β _
        ext j
        change LambdaVariation.cornerPoint (α.erase k) β
            (LambdaVariation.selectEndpoint a (Function.update h k t))
            (LambdaVariation.selectEndpoint b (Function.update h k t)) x j =
          LambdaVariation.cornerPoint (α.erase k) β
            (LambdaVariation.selectEndpoint a h)
            (LambdaVariation.selectEndpoint b h) x j
        by_cases hj : j ∈ α.erase k
        · have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          have hlt : h j < m j := hh_mem j hj
          by_cases hjβ : j ∈ β
          · rw [LambdaVariation.cornerPoint_apply_of_mem_of_mem hj hjβ,
              LambdaVariation.cornerPoint_apply_of_mem_of_mem hj hjβ,
              LambdaVariation.selectEndpoint_apply_of_lt _ _ (by simpa [hjk] using hlt),
              LambdaVariation.selectEndpoint_apply_of_lt _ _ hlt]
            simp [hjk]
          · rw [LambdaVariation.cornerPoint_apply_of_mem_of_notMem hj hjβ,
              LambdaVariation.cornerPoint_apply_of_mem_of_notMem hj hjβ,
              LambdaVariation.selectEndpoint_apply_of_lt _ _ (by simpa [hjk] using hlt),
              LambdaVariation.selectEndpoint_apply_of_lt _ _ hlt]
            simp [hjk]
        · rw [LambdaVariation.cornerPoint_apply_of_notMem hj,
            LambdaVariation.cornerPoint_apply_of_notMem hj]
      refine (abs_mixedDiff_le_sum_abs_singleton_erase f hk _ _ x).trans_eq ?_
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      change |LambdaVariation.mixedDiff f {k}
          (LambdaVariation.selectEndpoint a (Function.update h k t))
          (LambdaVariation.selectEndpoint b (Function.update h k t))
          (LambdaVariation.cornerPoint (α.erase k) β
            (LambdaVariation.selectEndpoint a (Function.update h k t))
            (LambdaVariation.selectEndpoint b (Function.update h k t)) x)| = _
      rw [show LambdaVariation.cornerPoint (α.erase k) β
          (LambdaVariation.selectEndpoint a (Function.update h k t))
          (LambdaVariation.selectEndpoint b (Function.update h k t)) x =
        LambdaVariation.cornerPoint (α.erase k) β
          (LambdaVariation.selectEndpoint a h)
          (LambdaVariation.selectEndpoint b h) x from hcp_eq β hβ]
    refine (Finset.sum_le_sum hstep_t).trans ?_
    rw [Finset.sum_comm]
    have hsum_β : ∀ β ∈ (α.erase k).powerset,
        ∑ t ∈ Kk, |mixedDiff f {k} (selectEndpoint a (Function.update h k t))
            (selectEndpoint b (Function.update h k t))
            (cornerPoint (α.erase k) β (selectEndpoint a h) (selectEndpoint b h) x)| ≤
          (partialModulusOfVariation k (2 ^ (s k)) f).toReal := fun β _ ↦ by
      refine sum_k_mixedDiff_le_modulus f k (hab k) ?_ h
        (fun t ht ↦ Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
        card_log_fiber_le (hfin k (s k))
      refine cornerPoint_mem_torusCube (α.erase k) β (fun j hj ↦ ?_) (fun j hj ↦ ?_) hx
      · change LambdaVariation.selectEndpoint a h j ∈ torusInterval
        rw [LambdaVariation.selectEndpoint_apply_of_lt _ _ (hh_mem j hj), mem_torusInterval_iff]
        have hf := ((LambdaVariation.isTorusIntervalFamily_iff).mp (hab j)).1 ⟨h j, hh_mem j hj⟩
        exact ⟨hf.1, hf.2.1.le.trans hf.2.2⟩
      · change LambdaVariation.selectEndpoint b h j ∈ torusInterval
        rw [LambdaVariation.selectEndpoint_apply_of_lt _ _ (hh_mem j hj), mem_torusInterval_iff]
        have hf := ((LambdaVariation.isTorusIntervalFamily_iff).mp (hab j)).1 ⟨h j, hh_mem j hj⟩
        exact ⟨hf.1.trans hf.2.1.le, hf.2.2⟩
    calc ∑ β ∈ (α.erase k).powerset, ∑ t ∈ Kk,
          |mixedDiff f {k} (selectEndpoint a (Function.update h k t))
            (selectEndpoint b (Function.update h k t))
            (cornerPoint (α.erase k) β (selectEndpoint a h) (selectEndpoint b h) x)|
        ≤ ∑ _β ∈ (α.erase k).powerset, (partialModulusOfVariation k (2 ^ (s k)) f).toReal :=
          Finset.sum_le_sum hsum_β
      _ = (2 : ℝ) ^ (α.card - 1) * (partialModulusOfVariation k (2 ^ (s k)) f).toReal := by
          rw [Finset.sum_const, Finset.card_powerset, Finset.card_erase_of_mem hk, nsmul_eq_mul]
          norm_cast
  have hHs_card : (Hs.card : ℝ) ≤ ∏ j ∈ α.erase k, (2 : ℝ) ^ (s j) := by
    exact_mod_cast card_box_filter_le (α.erase k) m s
  calc ∑ h ∈ Hs, ∑ t ∈ Kk, |mixedDiff f α (selectEndpoint a (Function.update h k t))
        (selectEndpoint b (Function.update h k t)) x|
      ≤ ∑ _h ∈ Hs, ((2 : ℝ) ^ (α.card - 1) *
          (partialModulusOfVariation k (2 ^ (s k)) f).toReal) := Finset.sum_le_sum hinner
    _ = (Hs.card : ℝ) * ((2 : ℝ) ^ (α.card - 1) *
          (partialModulusOfVariation k (2 ^ (s k)) f).toReal) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∏ j ∈ α.erase k, (2 : ℝ) ^ (s j)) * ((2 : ℝ) ^ (α.card - 1) *
          (partialModulusOfVariation k (2 ^ (s k)) f).toReal) :=
        mul_le_mul_of_nonneg_right hHs_card (by positivity)
    _ = (2 : ℝ) ^ (α.card - 1) * (∏ j ∈ α.erase k, (2 : ℝ) ^ (s j)) *
          (partialModulusOfVariation k (2 ^ (s k)) f).toReal := by ring

private theorem sum_shell_mixedDiff_le_geom_mean {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    {α : Finset (Fin d)} (hα : α.Nonempty) {m s : Fin d → ℕ}
    {a b : ∀ j : Fin d, Fin (m j) → ℝ}
    (hab : ∀ j : Fin d, IsTorusIntervalFamily (m j) (a j) (b j))
    {x : Fin d → ℝ} (hx : x ∈ torusCube d)
    (hfin : ∀ (i : Fin d) (r : ℕ), partialModulusOfVariation i (2 ^ r) f < ⊤) :
    ∑ g ∈ (boxIndexFinset α m).filter (fun g ↦ ∀ j ∈ α, Nat.log 2 (g j + 1) = s j),
        |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| ≤
      (2 : ℝ) ^ (α.card - 1) *
        ∏ k ∈ α, ((2 : ℝ) ^ (s k)) ^ (((α.card : ℝ) - 1) / (α.card : ℝ)) *
          ((partialModulusOfVariation k (2 ^ (s k)) f).toReal) ^ (1 / (α.card : ℝ)) := by
  let S : ℝ := ∑ g ∈ (boxIndexFinset α m).filter (fun g ↦ ∀ j ∈ α, Nat.log 2 (g j + 1) = s j),
    |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x|
  let p : ℕ := α.card
  have hp_pos : 0 < p := hα.card_pos
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by positivity
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let v : Fin d → ℝ := fun k ↦ (partialModulusOfVariation k (2 ^ (s k)) f).toReal
  let c : Fin d → ℝ := fun k ↦ (2 : ℝ) ^ (s k)
  let P : ℝ := ∏ j ∈ α, c j
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ by positivity
  have hpow_le : S ^ p ≤ ((2 : ℝ) ^ (p - 1)) ^ p * P ^ (p - 1) * ∏ k ∈ α, v k := by
    have hcoord : ∀ k ∈ α, S ≤ (2 : ℝ) ^ (p - 1) * (P / c k) * v k := fun k hk ↦ by
      have hdiv : ∏ j ∈ α.erase k, c j = P / c k := by
        rw [eq_div_iff (by positivity : c k ≠ 0), mul_comm, Finset.mul_prod_erase α c hk]
      simpa [S, c, v, p, hdiv] using sum_shell_mixedDiff_le_coord (s := s) f hab hx hfin hk
    have hprod_le := Finset.prod_le_prod₀ (fun _ _ ↦ hS_nn) hcoord
    rw [Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const] at hprod_le
    have hP_div : ∏ k ∈ α, (P / c k) = P ^ (p - 1) := by
      rw [Finset.prod_div_distrib, Finset.prod_const]
      change P ^ p / P = P ^ (p - 1)
      have h1 : P ^ p = P ^ (p - 1) * P := by
        conv_lhs => rw [← Nat.sub_add_cancel hp_pos, pow_succ]
      rw [h1, mul_div_cancel_right₀ _ hP_pos.ne']
    simpa [p, hP_div] using hprod_le
  have hrpow_le := Real.rpow_le_rpow (pow_nonneg hS_nn p) hpow_le (by positivity : 0 ≤ 1 / (p : ℝ))
  have hlhs : (S ^ p) ^ (1 / (p : ℝ)) = S := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS_nn, mul_one_div_cancel hp_rpos.ne', Real.rpow_one]
  have h1 : (((2 : ℝ) ^ (p - 1)) ^ p) ^ (1 / (p : ℝ)) = (2 : ℝ) ^ (p - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hp_rpos.ne', Real.rpow_one]
  have h2 : (P ^ (p - 1)) ^ (1 / (p : ℝ)) =
      ∏ k ∈ α, (c k) ^ (((p : ℝ) - 1) / (p : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le, Nat.cast_pred hp_pos, mul_one_div]
    exact prod_rpow_of_nonneg α c (fun k _ ↦ by positivity) _
  have h3 : (∏ k ∈ α, v k) ^ (1 / (p : ℝ)) = ∏ k ∈ α, (v k) ^ (1 / (p : ℝ)) :=
    prod_rpow_of_nonneg α v (fun k _ ↦ ENNReal.toReal_nonneg) _
  rw [hlhs, Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
    Real.mul_rpow (by positivity) (pow_nonneg hP_pos.le _), h1, h2, h3, mul_assoc,
    ← Finset.prod_mul_distrib] at hrpow_le
  exact hrpow_le

private theorem sum_box_prod_le_prod_tsum {d : ℕ} (α : Finset (Fin d)) (R : ℕ)
    {c : Fin d → ℕ → ℝ} (hc_nn : ∀ j ∈ α, ∀ r : ℕ, 0 ≤ c j r)
    (hc_sum : ∀ j ∈ α, Summable (c j)) :
    ∑ s ∈ boxIndexFinset α (fun _ ↦ R), (∏ k ∈ α, c k (s k)) ≤
      ∏ k ∈ α, ∑' r : ℕ, c k r := by
  induction α using Finset.induction_on with
  | empty =>
    have hbox : boxIndexFinset (∅ : Finset (Fin d)) (fun _ ↦ R) = {0} := by
      ext g; simp only [mem_boxIndexFinset_iff, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun j ↦ h j id, fun h j _ ↦ congrFun h j⟩
    rw [hbox, Finset.sum_singleton, Finset.prod_empty, Finset.prod_empty]
  | insert a β ha ih =>
    have hc_nn' : ∀ j ∈ β, ∀ r : ℕ, 0 ≤ c j r :=
      fun j hj r ↦ hc_nn j (Finset.mem_insert_of_mem hj) r
    have hc_sum' : ∀ j ∈ β, Summable (c j) :=
      fun j hj ↦ hc_sum j (Finset.mem_insert_of_mem hj)
    have hbox : boxIndexFinset (insert a β) (fun _ ↦ R) =
        ((Finset.range R) ×ˢ boxIndexFinset β (fun _ ↦ R)).image
          (fun p ↦ Function.update p.2 a p.1) := by
      ext g
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range,
        mem_boxIndexFinset_iff, Finset.mem_insert]
      constructor
      · rintro ⟨hm, h0⟩
        refine ⟨(g a, Function.update g a 0), ⟨hm a (Or.inl rfl), fun j hj ↦ ?_, fun j hj ↦ ?_⟩, ?_⟩
        · simpa [show j ≠ a from fun h ↦ ha (h ▸ hj)] using hm j (Or.inr hj)
        · by_cases hja : j = a
          · simp [hja]
          · simp [hja, h0 j (by tauto)]
        · ext j; by_cases hja : j = a <;> simp [hja]
      · rintro ⟨⟨r, h⟩, ⟨hr, hmh, h0h⟩, rfl⟩
        refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · rcases hj with rfl | hj
          · simpa using hr
          · simpa [show j ≠ a from fun heq ↦ ha (heq ▸ hj)] using hmh j hj
        · simpa [show j ≠ a from fun heq ↦ hj (Or.inl heq)] using h0h j fun h' ↦ hj (Or.inr h')
    have hinj : Set.InjOn (fun p : ℕ × (Fin d → ℕ) ↦ Function.update p.2 a p.1)
        ↑((Finset.range R) ×ˢ boxIndexFinset β (fun _ ↦ R)) := by
      rintro ⟨r₁, h₁⟩ hh₁ ⟨r₂, h₂⟩ hh₂ heq
      rw [Finset.mem_coe, Finset.mem_product, mem_boxIndexFinset_iff] at hh₁ hh₂
      have hr : r₁ = r₂ := by simpa using congrFun heq a
      subst hr
      ext j
      · rfl
      · by_cases hja : j = a
        · rw [hja, hh₁.2.2 a ha, hh₂.2.2 a ha]
        · simpa [hja] using congrFun heq j
    rw [hbox, Finset.sum_image hinj, Finset.sum_product]
    have hsplit : ∀ r ∈ Finset.range R, ∀ h ∈ boxIndexFinset β (fun _ ↦ R),
        (∏ k ∈ insert a β, c k (Function.update h a r k)) =
          c a r * ∏ k ∈ β, c k (h k) := fun r _ _ _ ↦ by
      rw [Finset.prod_insert ha, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hka : k ≠ a := fun heq ↦ ha (heq ▸ hk)
      rw [Function.update_of_ne hka]
    calc ∑ r ∈ Finset.range R, ∑ h ∈ boxIndexFinset β (fun _ ↦ R),
          ∏ k ∈ insert a β, c k (Function.update h a r k)
        = ∑ r ∈ Finset.range R, ∑ h ∈ boxIndexFinset β (fun _ ↦ R),
            c a r * ∏ k ∈ β, c k (h k) :=
          Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun h hh ↦ hsplit r hr h hh
      _ = (∑ r ∈ Finset.range R, c a r) *
            ∑ h ∈ boxIndexFinset β (fun _ ↦ R), ∏ k ∈ β, c k (h k) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (∑' r : ℕ, c a r) * (∏ k ∈ β, ∑' r : ℕ, c k r) :=
          mul_le_mul ((hc_sum a (Finset.mem_insert_self a β)).sum_le_tsum _
            (fun r _ ↦ hc_nn a (Finset.mem_insert_self a β) r)) (ih hc_nn' hc_sum')
            (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun k hk ↦ hc_nn' k hk _)
            (tsum_nonneg fun r ↦ hc_nn a (Finset.mem_insert_self a β) r)
      _ = ∏ k ∈ insert a β, ∑' r : ℕ, c k r := by
          rw [← Finset.prod_insert (f := fun k ↦ ∑' r : ℕ, c k r) ha]

private theorem summable_shell_weights {d : ℕ} (hd : 1 ≤ d) (p : ℕ) (hp_pos : 1 ≤ p)
    (hp_le_d : p ≤ d) {f : (Fin d → ℝ) → ℝ} {B : ℕ → ℝ} (hB_nn : ∀ r : ℕ, 0 ≤ B r)
    (hu_sum : ∀ i : Fin d, Summable (fun j : ℕ ↦
      ((partialModulusOfVariation i (2 ^ j) f).toReal) ^ (1 / (d : ℝ)) /
        (2 : ℝ) ^ ((j : ℝ) / (d : ℝ))))
    (hBu_sum : ∀ i : Fin d, Summable (fun j : ℕ ↦ B j *
      (((partialModulusOfVariation i (2 ^ j) f).toReal) ^ (1 / (d : ℝ)) /
        (2 : ℝ) ^ ((j : ℝ) / (d : ℝ)))))
    (k : Fin d) :
    Summable (fun r : ℕ ↦
      B r * ((partialModulusOfVariation k (2 ^ r) f).toReal / (2 : ℝ) ^ r) ^ (1 / (p : ℝ))) := by
  let u : ℕ → ℝ := fun j ↦
    ((partialModulusOfVariation k (2 ^ j) f).toReal) ^ (1 / (d : ℝ)) /
      (2 : ℝ) ^ ((j : ℝ) / (d : ℝ))
  let w : ℕ → ℝ := fun r ↦ (partialModulusOfVariation k (2 ^ r) f).toReal / (2 : ℝ) ^ r
  have hw_eq : ∀ r : ℕ, (w r) ^ (1 / (d : ℝ)) = u r := fun r ↦ by
    dsimp [w, u]
    rw [Real.div_rpow ENNReal.toReal_nonneg (by positivity), ← Real.rpow_natCast (2 : ℝ) r,
      ← Real.rpow_mul (by positivity), mul_one_div]
  rcases Filter.eventually_atTop.mp ((hu_sum k).tendsto_atTop_zero.eventually_le_const
    zero_lt_one) with ⟨R₀, hR₀⟩
  rw [← summable_nat_add_iff R₀]
  refine Summable.of_nonneg_of_le
    (fun r ↦ mul_nonneg (hB_nn _) (Real.rpow_nonneg (by positivity) _))
    (fun r ↦ ?_) ((summable_nat_add_iff R₀).mpr (hBu_sum k))
  have hw_rpow_le : (w (r + R₀)) ^ (1 / (d : ℝ)) ≤ 1 :=
    (hw_eq (r + R₀)).symm ▸ hR₀ (r + R₀) (Nat.le_add_left R₀ r)
  have hw_le_one : w (r + R₀) ≤ 1 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hw_rpow_le d
    rwa [← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hd_pos.ne', Real.rpow_one, one_pow] at h1
  have hc_le : (w (r + R₀)) ^ (1 / (p : ℝ)) ≤ u (r + R₀) :=
    (hw_eq (r + R₀)) ▸ Real.rpow_le_rpow_of_exponent_ge' (by positivity) hw_le_one
      (by positivity) (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp_le_d))
  exact mul_le_mul_of_nonneg_left hc_le (hB_nn _)

private theorem shell_weight_mul_eq {p : ℕ} (hp : 1 ≤ p) (B : ℕ → ℝ) (s : ℕ) (v : ℝ)
    (hv : 0 ≤ v) :
    (B s / (2 : ℝ) ^ s) * (((2 : ℝ) ^ s) ^ (((p : ℝ) - 1) / (p : ℝ)) * v ^ (1 / (p : ℝ))) =
      B s * (v / (2 : ℝ) ^ s) ^ (1 / (p : ℝ)) := by
  have hp_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  rw [Real.div_rpow hv h2pos.le]
  have hpow_eq : ((2 : ℝ) ^ s)⁻¹ * ((2 : ℝ) ^ s) ^ (((p : ℝ) - 1) / (p : ℝ)) =
      (((2 : ℝ) ^ s) ^ (1 / (p : ℝ)))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_neg h2pos.le, ← Real.rpow_add h2pos]
    congr 1; field_simp [hp_r.ne']; ring
  calc (B s / (2 : ℝ) ^ s) * (((2 : ℝ) ^ s) ^ (((p : ℝ) - 1) / (p : ℝ)) * v ^ (1 / (p : ℝ)))
      = B s * ((((2 : ℝ) ^ s)⁻¹ * ((2 : ℝ) ^ s) ^ (((p : ℝ) - 1) / (p : ℝ))) *
          v ^ (1 / (p : ℝ))) := by rw [div_eq_mul_inv]; ring
    _ = B s * (v ^ (1 / (p : ℝ)) / ((2 : ℝ) ^ s) ^ (1 / (p : ℝ))) := by
        rw [hpow_eq, ← div_eq_inv_mul]

/-- **Theorem 2** (`main.tex`, lines 330–341):
For every dimension $d \ge 1$, if $f : \mathbb{R}^d \to \mathbb{R}$ satisfies
$\sum_{j=1}^\infty v_i(2^j, f)^{1/d} / 2^{j/d} < \infty$ for every coordinate $i \in \{1, \ldots,
d\}$,
then there exists a positive weight sequence $\Delta = \{\delta_n\}_{n=1}^\infty$ with
$\delta_n = o(n)$ such that $f \in BV_\Delta$. -/
theorem theorem_2 {d : ℕ} (hd : 1 ≤ d) {f : (Fin d → ℝ) → ℝ}
    (hfin : ∀ (i : Fin d) (j : ℕ), 1 ≤ j → partialModulusOfVariation i (2 ^ j) f < ⊤)
    (hsum : ∀ i : Fin d, Summable (fun j : ℕ ↦
      ((partialModulusOfVariation i (2 ^ (j + 1)) f).toReal) ^ (1 / (d : ℝ)) /
        (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / (d : ℝ)))) :
    ∃ Δ : ℕ → ℝ, IsLittleOHarmonic Δ ∧ f ∈ BVLambda d Δ := by
  have hfin_all : ∀ (i : Fin d) (j : ℕ), partialModulusOfVariation i (2 ^ j) f < ⊤ := fun i j ↦ by
    rcases j with _ | j
    · exact (partialModulusOfVariation_mono i (by norm_num : 2 ^ 0 ≤ 2 ^ 1) f).trans_lt
        (hfin i 1 le_rfl)
    · exact hfin i (j + 1) (Nat.succ_pos _)
  let u : Fin d → ℕ → ℝ := fun i j ↦
    ((partialModulusOfVariation i (2 ^ j) f).toReal) ^ (1 / (d : ℝ)) /
      (2 : ℝ) ^ ((j : ℝ) / (d : ℝ))
  have hu_sum : ∀ i : Fin d, Summable (u i) := fun i ↦ (summable_nat_add_iff 1).mp (hsum i)
  let a : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ j + ∑ i : Fin d, u i j
  have ha_pos : ∀ j : ℕ, 0 < a j :=
    fun j ↦ add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by positivity)
  have ha_sum : Summable a := (summable_geometric_two).add (summable_sum fun i _ ↦ hu_sum i)
  rcases abel_dini_summable ha_pos ha_sum with ⟨B, _, _, hB_ge, hB_tend, hBa_sum⟩
  have hB_nn : ∀ r : ℕ, 0 ≤ B r := fun r ↦ zero_le_one.trans (hB_ge r)
  let Δ : ℕ → ℝ := fun n ↦ if n = 0 then 1 else (n : ℝ) / B (Nat.log 2 (max 1 n))
  refine ⟨Δ, isLittleOHarmonic_of_monotone_tendsto hB_ge hB_tend, ?_⟩
  rw [mem_bvLambda_iff_forall_nonempty]
  intro α hα
  let p : ℕ := α.card
  have hp_pos : 1 ≤ p := hα.card_pos
  have hp_le_d : p ≤ d := by simpa [p] using Finset.card_le_univ α
  have hBu_sum : ∀ i : Fin d, Summable (fun j : ℕ ↦ B j * u i j) := fun i ↦ by
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hB_nn j) (by positivity))
      (fun j ↦ mul_le_mul_of_nonneg_left ?_ (hB_nn j)) hBa_sum
    linarith [Finset.single_le_sum (f := fun k ↦ u k j) (fun k _ ↦ by positivity)
      (Finset.mem_univ i), (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j)]
  let c : Fin d → ℕ → ℝ := fun k r ↦
    B r * ((partialModulusOfVariation k (2 ^ r) f).toReal / (2 : ℝ) ^ r) ^ (1 / (p : ℝ))
  have hc_sum : ∀ k : Fin d, Summable (c k) :=
    fun k ↦ summable_shell_weights hd p hp_pos hp_le_d hB_nn hu_sum hBu_sum k
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r :=
    (2 : ℝ) ^ (p - 1) * ∏ k ∈ α, ∑' r : ℕ, c k r))
  rw [indexSetVariation_def]
  refine iSup₂_le fun x hx ↦ ?_
  rw [sliceVariation_def]
  refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
  rw [variationFiniteSum_def, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  let Rmax : ℕ := α.sup (fun j ↦ Nat.log 2 (m j + 1)) + 1
  let shellMap : (Fin d → ℕ) → (Fin d → ℕ) := fun g j ↦ if j ∈ α then Nat.log 2 (g j + 1) else 0
  have hmaps : ∀ g ∈ boxIndexFinset α m, shellMap g ∈ boxIndexFinset α (fun _ ↦ Rmax) := by
    intro g hg; rw [mem_boxIndexFinset_iff] at hg ⊢
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ by simp [shellMap, hj]⟩
    simp only [shellMap, hj, ↓reduceIte]
    exact Nat.lt_succ_of_le ((Nat.log_mono_right (b := 2) (Nat.le_trans (Nat.succ_le_of_lt
      (hg.1 j hj)) (Nat.le_succ _))).trans (Finset.le_sup (f := fun j ↦ Nat.log 2 (m j + 1)) hj))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hshell_le : ∀ s ∈ boxIndexFinset α (fun _ ↦ Rmax),
      ∑ g ∈ (boxIndexFinset α m).filter (fun g ↦ shellMap g = s),
          |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| / ∏ j ∈ α, |Δ (g j + 1)| ≤
        (2 : ℝ) ^ (p - 1) * ∏ k ∈ α, c k (s k) := fun s _ ↦ by
    have hfilt : (boxIndexFinset α m).filter (fun g ↦ shellMap g = s) ⊆
        (boxIndexFinset α m).filter (fun g ↦ ∀ j ∈ α, Nat.log 2 (g j + 1) = s j) := fun g hg ↦ by
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨hg.1, fun j hj ↦ by simpa [shellMap, hj] using congrFun hg.2 j⟩
    have hterm_le : ∀ g ∈ (boxIndexFinset α m).filter (fun g ↦ shellMap g = s),
        |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| / ∏ j ∈ α, |Δ (g j + 1)| ≤
          (∏ j ∈ α, B (s j) / (2 : ℝ) ^ (s j)) *
            |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| := fun g hg ↦ by
      rw [Finset.mem_filter] at hg; rw [div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _)) fun j hj ↦ ?_
      have hlog : Nat.log 2 (g j + 1) = s j := by simpa [shellMap, hj] using congrFun hg.2 j
      have hBpos : 0 < B (s j) := lt_of_lt_of_le zero_lt_one (hB_ge (s j))
      have hpow_le : (2 : ℝ) ^ (s j) ≤ ((g j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (hlog ▸ Nat.pow_log_le_self 2 (Nat.succ_ne_zero (g j)))
      have hΔ_ge : (2 : ℝ) ^ (s j) / B (s j) ≤ |Δ (g j + 1)| := by
        have hpos_Δ : 0 < ((g j + 1 : ℕ) : ℝ) / B (s j) := div_pos (by positivity) hBpos
        simp only [Δ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.max_eq_right (Nat.succ_pos _), hlog, abs_of_pos hpos_Δ]
        exact div_le_div_of_nonneg_right hpow_le hBpos.le
      simpa [inv_div] using inv_anti₀ (div_pos (by positivity) hBpos) hΔ_ge
    have hsum1 :
        ∑ g ∈ (boxIndexFinset α m).filter (fun g ↦ shellMap g = s),
            |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| / ∏ j ∈ α, |Δ (g j + 1)| ≤
          (∏ j ∈ α, B (s j) / (2 : ℝ) ^ (s j)) *
            ∑ g ∈ (boxIndexFinset α m).filter (fun g ↦ ∀ j ∈ α, Nat.log 2 (g j + 1) = s j),
              |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| :=
      ((Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum _ _ _).symm).trans
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hfilt fun _ _ _ ↦ abs_nonneg _)
          (Finset.prod_nonneg fun j _ ↦ div_nonneg (hB_nn (s j)) (by positivity)))
    refine hsum1.trans ?_
    refine (mul_le_mul_of_nonneg_left (sum_shell_mixedDiff_le_geom_mean f hα hab hx hfin_all (s :=
      s))
      (Finset.prod_nonneg fun j _ ↦ div_nonneg (hB_nn (s j)) (by positivity))).trans_eq ?_
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun k _ ↦ shell_weight_mul_eq hp_pos B (s k) _ ENNReal.toReal_nonneg
  calc ∑ s ∈ boxIndexFinset α (fun _ ↦ Rmax),
        ∑ g ∈ (boxIndexFinset α m).filter (fun g ↦ shellMap g = s),
          |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| / ∏ j ∈ α, |Δ (g j + 1)|
      ≤ ∑ s ∈ boxIndexFinset α (fun _ ↦ Rmax), (2 : ℝ) ^ (p - 1) * ∏ k ∈ α, c k (s k) :=
        Finset.sum_le_sum hshell_le
    _ = (2 : ℝ) ^ (p - 1) * ∑ s ∈ boxIndexFinset α (fun _ ↦ Rmax), ∏ k ∈ α, c k (s k) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ (p - 1) * ∏ k ∈ α, ∑' r : ℕ, c k r :=
        mul_le_mul_of_nonneg_left (sum_box_prod_le_prod_tsum α Rmax
          (fun k _ r ↦ mul_nonneg (hB_nn r) (Real.rpow_nonneg (by positivity) _))
          (fun k _ ↦ hc_sum k)) (by positivity)

/-! ## Theorem 4 and Corollary 4: Convergence Classes via Partial Modulus of Variation -/

/-- Shifting the dyadic index in the partial modulus summability condition from $j \ge 0$ to
$j \ge 1$ is equivalent whenever $v_i(2^j, f) < \infty$ for all $j \ge 0$. -/
theorem summable_modulus_dyadic_iff_from_zero {d : ℕ} {f : (Fin d → ℝ) → ℝ} (i : Fin d)
    (_hfin : ∀ j, partialModulusOfVariation i (2 ^ j) f < ⊤) :
    Summable (fun j : ℕ ↦
      ((partialModulusOfVariation i (2 ^ j) f).toReal) ^ (1 / (d : ℝ)) /
        (2 : ℝ) ^ ((j : ℝ) / (d : ℝ))) ↔
    Summable (fun j : ℕ ↦
      ((partialModulusOfVariation i (2 ^ (j + 1)) f).toReal) ^ (1 / (d : ℝ)) /
        (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / (d : ℝ))) :=
  (summable_nat_add_iff 1).symm

/-- The class of measurable coordinatewise $2\pi$-periodic functions on $\mathbb{R}^d$ satisfying
$\sum_{j=0}^\infty v_i(2^j, f)^{1/d} / 2^{j/d} < \infty$ for every coordinate $i$ (`main.tex`,
lines 699–703). -/
def ModulusConvergenceClass (d : ℕ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | IsTorusFunction f ∧
    (∀ (i : Fin d) (j : ℕ), partialModulusOfVariation i (2 ^ j) f < ⊤) ∧
    (∀ i : Fin d, Summable (fun j : ℕ ↦
      ((partialModulusOfVariation i (2 ^ j) f).toReal) ^ (1 / (d : ℝ)) /
        (2 : ℝ) ^ ((j : ℝ) / (d : ℝ))))}

@[simp]
theorem mem_modulusConvergenceClass_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ ModulusConvergenceClass d ↔
      IsTorusFunction f ∧
      (∀ (i : Fin d) (j : ℕ), partialModulusOfVariation i (2 ^ j) f < ⊤) ∧
      (∀ i : Fin d, Summable (fun j : ℕ ↦
        ((partialModulusOfVariation i (2 ^ j) f).toReal) ^ (1 / (d : ℝ)) /
          (2 : ℝ) ^ ((j : ℝ) / (d : ℝ)))) :=
  Iff.rfl

private theorem isClassOfConvergence_mono {d : ℕ} {V W : Set ((Fin d → ℝ) → ℝ)}
    (hVW : V ⊆ W) (hW : IsClassOfConvergence W) : IsClassOfConvergence V := by
  rw [isClassOfConvergence_def] at hW ⊢
  exact fun f hf ↦ hW f (hVW hf)

/-- **Theorem 4** (`main.tex`, lines 698–705):
For every $d \ge 1$, `ModulusConvergenceClass d` is a class of convergence on $T^d$. -/
theorem theorem_4 {d : ℕ} (hd : 1 ≤ d) :
    IsClassOfConvergence (ModulusConvergenceClass d) := by
  refine isClassOfConvergence_mono ?_ (MultipleFourier.bakhvalov_cvH_isClassOfConvergence hd)
  rintro f ⟨hf_torus, hf_fin, hf_sum⟩
  rcases theorem_2 hd (fun i j _ ↦ hf_fin i j)
    (fun i ↦ (summable_modulus_dyadic_iff_from_zero i (hf_fin i)).mp (hf_sum i)) with
    ⟨Δ, hΔ, hfΔ⟩
  refine mem_torusClass_iff.mpr ⟨iUnion_bvLambda_isLittleOHarmonic_subset_cvH d ?_, hf_torus⟩
  simp only [Set.mem_iUnion]; exact ⟨Δ, hΔ, hfΔ⟩

/-- The class of measurable coordinatewise $2\pi$-periodic functions on $\mathbb{R}^d$ satisfying
$v_i(n, f) = O(n^\alpha)$ as $n \to \infty$ for every coordinate $i$ (`main.tex`,
lines 708–713). -/
def ModulusBigOClass (d : ℕ) (α : ℝ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | IsTorusFunction f ∧
    (∀ (i : Fin d) (n : ℕ), partialModulusOfVariation i n f < ⊤) ∧
    (∀ i : Fin d, (fun n : ℕ ↦ (partialModulusOfVariation i n f).toReal) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ α))}

@[simp]
theorem mem_modulusBigOClass_iff {d : ℕ} {α : ℝ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ ModulusBigOClass d α ↔
      IsTorusFunction f ∧
      (∀ (i : Fin d) (n : ℕ), partialModulusOfVariation i n f < ⊤) ∧
      (∀ i : Fin d, (fun n : ℕ ↦ (partialModulusOfVariation i n f).toReal) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ α)) :=
  Iff.rfl

/-- **Corollary 4** (`main.tex`, lines 707–714):
For every dimension $d \ge 1$ and every $\alpha \in (0, 1)$, `ModulusBigOClass d α` is a class
of convergence on $T^d$. -/
theorem corollary_4 {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsClassOfConvergence (ModulusBigOClass d α) := by
  refine isClassOfConvergence_mono ?_ (theorem_4 hd)
  rintro f ⟨hf_torus, hf_fin, hf_bigO⟩
  refine ⟨hf_torus, fun i j ↦ hf_fin i (2 ^ j), fun i ↦ ?_⟩
  rcases (hf_bigO i).bound with ⟨C, hC⟩
  rcases Filter.eventually_atTop.mp hC with ⟨N, hN⟩
  let C₀ : ℝ := max 1 C
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  let r : ℝ := (2 : ℝ) ^ ((α - 1) / (d : ℝ))
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (sub_neg.mpr hα.2) (Nat.cast_pos.mpr hd))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
    ((summable_nat_add_iff N).mpr ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left
      (C₀ ^ (1 / (d : ℝ)))))
  have hbound := hN (2 ^ (j + N)) ((Nat.le_add_left N j).trans (Nat.lt_pow_self (by norm_num)).le)
  have hv_nn : 0 ≤ (partialModulusOfVariation i (2 ^ (j + N)) f).toReal := ENNReal.toReal_nonneg
  have hpow_nn : 0 ≤ ((2 ^ (j + N) : ℕ) : ℝ) ^ α := by positivity
  rw [Real.norm_of_nonneg hv_nn, Real.norm_of_nonneg hpow_nn] at hbound
  have hv_le : (partialModulusOfVariation i (2 ^ (j + N)) f).toReal ≤
      C₀ * ((2 : ℝ) ^ (j + N : ℕ)) ^ α := by
    simpa using hbound.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) hpow_nn)
  have hrpow_le : ((partialModulusOfVariation i (2 ^ (j + N)) f).toReal) ^ (1 / (d : ℝ)) ≤
      C₀ ^ (1 / (d : ℝ)) * ((2 : ℝ) ^ (j + N : ℕ)) ^ (α / (d : ℝ)) := by
    have h1 := Real.rpow_le_rpow hv_nn hv_le (by positivity : 0 ≤ 1 / (d : ℝ))
    rwa [Real.mul_rpow hC₀_pos.le (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div] at h1
  refine (div_le_div_of_nonneg_right hrpow_le (by positivity)).trans_eq ?_
  rw [mul_div_assoc]; congr 1
  rw [← Real.rpow_natCast (2 : ℝ) (j + N), ← Real.rpow_mul (by positivity)]
  have hrpow_n : r ^ (j + N) = (2 : ℝ) ^ (((j + N : ℕ) : ℝ) * ((α - 1) / (d : ℝ))) := by
    dsimp [r]; rw [← Real.rpow_natCast _ (j + N), ← Real.rpow_mul (by positivity), mul_comm]
  rw [hrpow_n, ← Real.rpow_sub (by positivity)]; congr 1; ring

end Papers.arxiv_1210_4440

end
end
