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

import CslibFrontier.MachineLearning.PACLearning.AgnosticVCSharp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Sensitivity-to-Coreset Reduction and Theorem 1 Analysis (Section 2)

This module formalizes the connection between total sensitivity and $\epsilon$-coresets
(Theorem `ts:connectionbetweentotalsensitivityandcoreset`, `main.tex:244-248`, citing
Feldman–Langberg, STOC 2011) and establishes three main results:

1. **Sharp VC-dimension coreset theorem (`exists_epsCoreset_of_sensitivity_vcDim`,
   `exists_epsCoreset_of_vcDim`)**: using sharp chaining uniform convergence from
   `CslibFrontier.MachineLearning.PACLearning.AgnosticVCSharp` together with a discrete
   layer-cake summation lemma (`discrete_layer_cake_bound`), any instance $P$ with sensitivity
   upper bounds $s$ summing to $T$ and weighted-range VC dimension at most $v$ admits a
   positively-weighted $\epsilon$-coreset $S \subseteq P$ of size at most
   $\lceil (16384 v + 96) (T / \epsilon)^2 \rceil$.
2. **Sharp shattering-dimension coreset theorem (`exists_epsCoreset_of_shatteringDim`)**:
   using `rangeVCDim_le_shatteringDim_mul_log` ($v \le 4 m \ln(4 m)$ for
   $m = \mathrm{dim}(P) \ge 1$), any instance $P$ admits an $\epsilon$-coreset of size
   $O((\mathfrak{S}_P / \epsilon)^2 \cdot \mathrm{dim}(P) \cdot \log(\mathrm{dim}(P) + 2))$.
3. **Counterexample to the literal shattering-dimension statement
   (`feldman_langberg_shatteringDim_counterexample`)**: for every constant $C > 0$, there exists
   a genuine shape fitting problem $(\mathbb{R}^2, \mathcal{F}, \mathrm{dist})$ (finite family of
   singletons with continuous symmetric distance), an $n$-point instance $P$, and $\epsilon = 1/8$
   such that $\mathfrak{S}_n \le 5$ and every $(1/8)$-coreset of $P$ has size strictly greater than
   $C (\mathfrak{S}_n / \epsilon)^2 \mathrm{dim}(P)$ (growing as $\Omega(m \log m)$).
-/

public section

open MeasureTheory Cslib.MachineLearning.PACLearning
open scoped ENNReal

namespace Papers.arxiv_1209_4893

/-! ### Sharp $\epsilon$-Approximations and Discrete Layer-Cake Summation -/

/-- Sharp $\epsilon$-approximation on a countable domain with measurable singletons, derived
directly from `CslibFrontier.MachineLearning.PACLearning.AgnosticVCSharp`: whenever
$16384 d + 96 \le m \epsilon^2$, there exists a sample $S : \mathrm{Fin}\, m \to Z$ whose
empirical frequencies approximate $\mu$ within $\epsilon$ on every $g \in G$. -/
theorem exists_isEpsApprox_sharp {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Countable Z] (μ : Measure Z) [IsProbabilityMeasure μ] {G : ConceptClass Z Bool} {v : ℕ}
    (hG : ∀ W : Finset Z, SetShatters G ↑W → W.card ≤ v) {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hm : 16384 * (v : ℝ) + 96 ≤ (m : ℝ) * ε ^ 2) :
    ∃ S : Fin m → Z, ∀ g ∈ G,
      |((Finset.univ.filter fun i ↦ g (S i) = true).card : ℝ) / m -
        (μ {z | g z = true}).toReal| < ε := by
  by_contra hno
  push Not at hno
  have h16384 : 16384 * (v : ℝ) ≤ (m : ℝ) * ε ^ 2 := by linarith
  have hbad := measure_pi_exists_le_abs_card_filter_div_sub_measure_le_exp μ hG hε.le h16384
  have huniv : Measure.pi (fun _ : Fin m ↦ μ)
      {S | ∃ g ∈ G, ε ≤ |((Finset.univ.filter fun i ↦ g (S i) = true).card : ℝ) / m -
        (μ {z | g z = true}).toReal|} = 1 := by
    have heq : {S : Fin m → Z | ∃ g ∈ G,
        ε ≤ |((Finset.univ.filter fun i ↦ g (S i) = true).card : ℝ) / m -
          (μ {z | g z = true}).toReal|} = Set.univ :=
      Set.eq_univ_iff_forall.mpr hno
    rw [heq, measure_univ]
  rw [huniv] at hbad
  have hexp_lt : 4 * Real.exp (-((m : ℝ) * ε ^ 2 / 32)) < 1 := by
    have h3 : (3 : ℝ) ≤ (m : ℝ) * ε ^ 2 / 32 := by
      have : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
      linarith
    have hle : Real.exp (-((m : ℝ) * ε ^ 2 / 32)) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8e : (8 : ℝ) ≤ Real.exp 3 := by
      have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      nlinarith [sq_nonneg (Real.exp 1 - 2)]
    have hexp3 : Real.exp (-3) = (Real.exp 3)⁻¹ := Real.exp_neg 3
    have hpos3 : (0 : ℝ) < Real.exp 3 := Real.exp_pos 3
    have hinv : Real.exp (-3) ≤ 1 / 8 := by
      rw [hexp3, one_div]
      exact inv_anti₀ (by norm_num) h8e
    linarith
  exact not_lt_of_ge hbad (ENNReal.ofReal_lt_one.mpr hexp_lt)

/-- Telescoping representation of a finite monotone array of reals: for every index `t : Fin (K+1)`,
`e t - e 0 = ∑ j : Fin K, (e j.succ - e j.castSucc) * (1 - if t ≤ j.castSucc then 1 else 0)`. -/
private lemma orderEmb_sub_zero_eq_sum {K : ℕ} (e : Fin (K + 1) → ℝ) (t : Fin (K + 1)) :
    e t - e 0 =
      ∑ j : Fin K, (e j.succ - e j.castSucc) * (1 - if t.val ≤ j.val then (1 : ℝ) else 0) := by
  rcases t with ⟨n, hn⟩
  induction n with
  | zero =>
    have hzero : (⟨0, hn⟩ : Fin (K + 1)) = 0 := rfl
    rw [hzero, sub_self]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp
  | succ n ih =>
    have hn' : n < K + 1 := Nat.lt_of_succ_lt hn
    have hstep : e ⟨n + 1, hn⟩ - e 0 = (e ⟨n, hn'⟩ - e 0) + (e ⟨n + 1, hn⟩ - e ⟨n, hn'⟩) := by
      ring
    rw [hstep, ih hn']
    have hdiff : ∑ j : Fin K,
        (e j.succ - e j.castSucc) * (1 - if n + 1 ≤ j.val then (1 : ℝ) else 0) -
        ∑ j : Fin K,
          (e j.succ - e j.castSucc) * (1 - if n ≤ j.val then (1 : ℝ) else 0) =
        e ⟨n + 1, hn⟩ - e ⟨n, hn'⟩ := by
      rw [← Finset.sum_sub_distrib]
      have hnK : n < K := Nat.lt_of_succ_lt_succ hn
      rw [Finset.sum_eq_single ⟨n, hnK⟩]
      · simp [Fin.succ, Fin.castSucc]
      · intro j _ hj
        have hjne : j.val ≠ n := fun h ↦ hj (Fin.ext h)
        by_cases hlt : j.val < n
        · have h1 : ¬ (n + 1 ≤ j.val) := by omega
          have h2 : ¬ (n ≤ j.val) := by omega
          simp [h1, h2]
        · have h1 : n + 1 ≤ j.val := by omega
          have h2 : n ≤ j.val := by omega
          simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith

/-- **Discrete layer-cake summation inequality**: if a sample `S : Fin m → α` approximates the
cumulative distribution function of `g : α → [L, M]` under a finite probability distribution `q`
to within `η` at every threshold `r ≥ L`, then the sample mean of `g` approximates its expectation
to within `η * (M - L)`. -/
theorem discrete_layer_cake_bound {α : Type*} [Fintype α]
    (q : α → ℝ) (hq_sum : ∑ a : α, q a = 1)
    (g : α → ℝ) {L M η : ℝ} (hLM : L ≤ M)
    (hg : ∀ a : α, L ≤ g a ∧ g a ≤ M)
    {m : ℕ} (hm : 0 < m) (S : Fin m → α)
    (happrox : ∀ r : ℝ, L ≤ r →
      |((Finset.univ.filter fun i : Fin m ↦ g (S i) ≤ r).card : ℝ) / m -
        ∑ a : α, if g a ≤ r then q a else 0| ≤ η) :
    |(∑ i : Fin m, g (S i)) / m - ∑ a : α, q a * g a| ≤ η * (M - L) := by
  classical
  let V : Finset ℝ := insert L (insert M (Finset.univ.image g))
  have hLV : L ∈ V := Finset.mem_insert_self L _
  have hMV : M ∈ V := Finset.mem_insert_of_mem (Finset.mem_insert_self M _)
  have hgV : ∀ a : α, g a ∈ V := fun a ↦
    Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ a)))
  have hV_pos : 0 < V.card := Finset.card_pos.mpr ⟨L, hLV⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, V.card = K + 1 := ⟨V.card - 1, (Nat.sub_add_cancel hV_pos).symm⟩
  let e : Fin (K + 1) ↪o ℝ := V.orderEmbOfFin hK
  have he0 : e 0 = L := by
    have h0 := Finset.orderEmbOfFin_zero hK (Nat.succ_pos K)
    change e 0 = V.min' _ at h0
    rw [h0]
    refine le_antisymm (Finset.min'_le V L hLV) (Finset.le_min' V _ L fun x hx ↦ ?_)
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hLM
      · rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        exact (hg a).1
  have heK : e ⟨K, Nat.lt_succ_self K⟩ = M := by
    have hlast := Finset.orderEmbOfFin_last hK (Nat.succ_pos K)
    change e ⟨K, Nat.lt_succ_self K⟩ = V.max' _ at hlast
    rw [hlast]
    refine le_antisymm (Finset.max'_le V _ M fun x hx ↦ ?_) (Finset.le_max' V M hMV)
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hLM
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        exact (hg a).2
  have he_mem : ∀ x ∈ V, ∃ t : Fin (K + 1), e t = x := fun x hx ↦ by
    have hrange : Set.range e = (V : Set ℝ) := Finset.range_orderEmbOfFin V hK
    have : x ∈ Set.range e := hrange.symm ▸ Finset.mem_coe.mpr hx
    exact this
  have hrep : ∀ a : α, g a - L =
      ∑ j : Fin K, (e j.succ - e j.castSucc) * (1 - if g a ≤ e j.castSucc then (1 : ℝ) else 0) := by
    intro a
    obtain ⟨t, ht⟩ := he_mem (g a) (hgV a)
    rw [← ht, ← he0, orderEmb_sub_zero_eq_sum e t]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : t.val ≤ j.val ↔ e t ≤ e j.castSucc := by
      rw [e.le_iff_le]
      rfl
    simp [hiff]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  -- Express both the sample mean and true expectation in terms of `g a - L`.
  have hshift : (∑ i : Fin m, g (S i)) / m - ∑ a : α, q a * g a =
      (∑ i : Fin m, (g (S i) - L)) / m - ∑ a : α, q a * (g a - L) := by
    have h1 : (∑ i : Fin m, (g (S i) - L)) / m = (∑ i : Fin m, g (S i)) / m - L := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ L hmR]
    have h2 : ∑ a : α, q a * (g a - L) = (∑ a : α, q a * g a) - L := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]
    linarith
  rw [hshift]
  have hsample : (∑ i : Fin m, (g (S i) - L)) / m =
      ∑ j : Fin K, (e j.succ - e j.castSucc) *
        (1 - ((Finset.univ.filter fun i : Fin m ↦ g (S i) ≤ e j.castSucc).card : ℝ) / m) := by
    simp_rw [hrep, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sub_div, div_self hmR, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hexp : ∑ a : α, q a * (g a - L) =
      ∑ j : Fin K, (e j.succ - e j.castSucc) *
        (1 - ∑ a : α, if g a ≤ e j.castSucc then q a else 0) := by
    simp_rw [hrep, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfact : ∑ a : α, q a *
        ((e j.succ - e j.castSucc) * (1 - if g a ≤ e j.castSucc then (1 : ℝ) else 0)) =
        (e j.succ - e j.castSucc) *
          ∑ a : α, (q a - if g a ≤ e j.castSucc then q a else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> ring
    rw [hfact, Finset.sum_sub_distrib, hq_sum]
  rw [hsample, hexp, ← Finset.sum_sub_distrib]
  have htel : ∑ j : Fin K, (e j.succ - e j.castSucc) = M - L := by
    rw [← he0, ← heK]
    have := orderEmb_sub_zero_eq_sum e ⟨K, Nat.lt_succ_self K⟩
    rw [this]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjlt : ¬ (K ≤ j.val) := not_le.mpr j.isLt
    simp [hjlt]
  calc |∑ j : Fin K,
        ((e j.succ - e j.castSucc) *
            (1 - ((Finset.univ.filter fun i : Fin m ↦ g (S i) ≤ e j.castSucc).card : ℝ) / m) -
          (e j.succ - e j.castSucc) *
            (1 - ∑ a : α, if g a ≤ e j.castSucc then q a else 0))|
      ≤ ∑ j : Fin K,
          |(e j.succ - e j.castSucc) *
            ((∑ a : α, if g a ≤ e j.castSucc then q a else 0) -
              ((Finset.univ.filter fun i : Fin m ↦ g (S i) ≤ e j.castSucc).card : ℝ) / m)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun j _ ↦ by congr 1; ring
    _ ≤ ∑ j : Fin K, (e j.succ - e j.castSucc) * η := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hstep_nonneg : 0 ≤ e j.succ - e j.castSucc :=
          sub_nonneg.mpr (e.monotone (Fin.castSucc_le_succ j))
        have hL_le : L ≤ e j.castSucc := he0 ▸ e.monotone (Fin.zero_le j.castSucc)
        rw [abs_mul, abs_of_nonneg hstep_nonneg, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (happrox (e j.castSucc) hL_le) hstep_nonneg
    _ = (∑ j : Fin K, (e j.succ - e j.castSucc)) * η := (Finset.sum_mul _ _ _).symm
    _ = η * (M - L) := by rw [htel, mul_comm]

/-! ### Sensitivity-Sampling Coreset Theorems (Sharp Repairs of Theorem 1) -/

/-- **General Sensitivity-Sampling Coreset Theorem** (Feldman–Langberg STOC 2011 sharp form):
given any sensitivity upper-bound function `s : ℝ^d → ℝ_{\ge 0}` on `P` summing to `T`, and a
VC-dimension bound `v` for the weighted range concept class of `P` with weight `w₀(p) = 1/s(p)`,
there exists a positively-weighted $\epsilon$-coreset `(S, w)` of `P` of size at most
`⌈(16384 * v + 96) * (T / ε)^2⌉` (bounded by `(16384 * v + 96) * (T / ε)^2 + 1`). -/
theorem exists_epsCoreset_of_sensitivity_vcDim {d : ℕ} (prob : ShapeFittingProblem d)
    (P : Finset (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d) → ℝ) (hs_nonneg : ∀ p ∈ P, 0 ≤ s p)
    (hs_bound : ∀ p ∈ P, ∀ F ∈ prob.shapes, prob.pointShapeDist p F ≤ s p * prob.setCost P F)
    {v : ℕ}
    (hv : ∀ W : Finset P, SetShatters
      (prob.rangeConceptClass P (fun p ↦ if s p = 0 then 0 else (s p)⁻¹)) ↑W → W.card ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ),
      prob.IsEpsCoreset P ε S w ∧
        (S.card : ℝ) ≤ (16384 * (v : ℝ) + 96) * ((∑ p ∈ P, s p) / ε) ^ 2 + 1 := by
  classical
  set T : ℝ := ∑ p ∈ P, s p
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg hs_nonneg
  rcases eq_or_lt_of_le hT_nonneg with hT0 | hTpos
  · -- Degenerate case `T = 0`: every `s p = 0`, so `setCost P F = 0` for all `F ∈ prob.shapes`.
    have hs0 : ∀ p ∈ P, s p = 0 := fun p hp ↦
      (Finset.sum_eq_zero_iff_of_nonneg hs_nonneg).mp hT0.symm p hp
    refine ⟨∅, fun _ ↦ 0, (prob.isEpsCoreset_iff).mpr
      ⟨Finset.empty_subset P, fun _ h ↦ absurd h (Finset.notMem_empty _), fun F hF ↦ ?_⟩, ?_⟩
    · have hcost0 : prob.setCost P F = 0 := by
        rw [prob.setCost_eq_sum]
        refine Finset.sum_eq_zero fun p hp ↦ le_antisymm ?_ (prob.pointShapeDist_nonneg p F)
        have h1 := hs_bound p hp F hF
        rw [hs0 p hp, zero_mul] at h1
        exact h1
      rw [prob.weightedCost_eq_sum, Finset.sum_empty, hcost0, sub_self, abs_zero, mul_zero]
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  · -- Main case `T > 0`: sample from the probability distribution `q(p) = s(p) / T` on `P`.
    let w₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ if s p = 0 then 0 else (s p)⁻¹
    let q : P → ℝ := fun p ↦ s p.1 / T
    have hq_nonneg : ∀ p : P, 0 ≤ q p := fun p ↦ div_nonneg (hs_nonneg p.1 p.2) hTpos.le
    have hq_sum : ∑ p : P, q p = 1 := by
      simp only [q, ← Finset.sum_div]
      have hsum : ∑ p : P, s p.1 = T := Finset.sum_coe_sort P s
      rw [hsum, div_self hTpos.ne']
    have hq_enn_sum : ∑ p : P, ENNReal.ofReal (q p) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hq_nonneg p), hq_sum, ENNReal.ofReal_one]
    let _ : MeasurableSpace P := ⊤
    have _ : MeasurableSingletonClass P := ⟨fun _ ↦ trivial⟩
    let μ : Measure P := (PMF.ofFintype (fun p : P ↦ ENNReal.ofReal (q p)) hq_enn_sum).toMeasure
    have _ : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
    let m : ℕ := Nat.ceil ((16384 * (v : ℝ) + 96) * (T / ε) ^ 2)
    have htarget_pos : 0 < (16384 * (v : ℝ) + 96) * (T / ε) ^ 2 := by positivity
    have hm_pos : 0 < m := Nat.ceil_pos.mpr htarget_pos
    have hm_ge : (16384 * (v : ℝ) + 96) * (T / ε) ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
    have hm_le : (m : ℝ) ≤ (16384 * (v : ℝ) + 96) * (T / ε) ^ 2 + 1 :=
      (Nat.ceil_lt_add_one htarget_pos.le).le
    have hεT_pos : 0 < ε / T := div_pos hε hTpos
    have hm_cond : 16384 * (v : ℝ) + 96 ≤ (m : ℝ) * (ε / T) ^ 2 := by
      have h1 : (16384 * (v : ℝ) + 96) =
          ((16384 * (v : ℝ) + 96) * (T / ε) ^ 2) * (ε / T) ^ 2 := by
        field_simp [hTpos.ne', hε.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_right hm_ge (sq_nonneg _)
    obtain ⟨sample, hsample⟩ := exists_isEpsApprox_sharp μ hv hεT_pos hm_cond
    -- Build the weighted coreset `(S, w)` from `sample : Fin m → P`.
    let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image (fun i : Fin m ↦ (sample i).1)
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      (T / (m : ℝ)) * w₀ p * ((Finset.univ.filter fun i : Fin m ↦ (sample i).1 = p).card : ℝ)
    have hS_sub : S ⊆ P := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact (sample i).2
    have hw_nonneg : ∀ p ∈ S, 0 ≤ w p := fun p hp ↦ by
      have hpP : p ∈ P := hS_sub hp
      have hw0 : 0 ≤ w₀ p := by
        dsimp only [w₀]
        split_ifs
        · exact le_rfl
        · exact inv_nonneg.mpr (hs_nonneg p hpP)
      positivity
    have hS_card : (S.card : ℝ) ≤ (16384 * (v : ℝ) + 96) * (T / ε) ^ 2 + 1 :=
      le_trans (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))) hm_le
    refine ⟨S, w, (prob.isEpsCoreset_iff).mpr ⟨hS_sub, hw_nonneg, fun F hF ↦ ?_⟩, hS_card⟩
    -- Apply discrete layer-cake to `g p = w₀ p.1 * pointShapeDist p.1 F` on `P`.
    let g : P → ℝ := fun p ↦ w₀ p.1 * prob.pointShapeDist p.1 F
    have hg_bounds : ∀ p : P, 0 ≤ g p ∧ g p ≤ prob.setCost P F := fun p ↦ by
      dsimp only [g, w₀]
      split_ifs with hs0
      · exact ⟨by simp, by simpa using prob.setCost_nonneg P F⟩
      · have hspos : 0 < s p.1 := lt_of_le_of_ne (hs_nonneg p.1 p.2) (Ne.symm hs0)
        refine ⟨mul_nonneg (inv_nonneg.mpr hspos.le) (prob.pointShapeDist_nonneg p.1 F), ?_⟩
        rw [inv_mul_le_iff₀ hspos]
        exact hs_bound p.1 p.2 F hF
    have hμ_eval : ∀ r : ℝ,
        (μ {p : P | g p ≤ r}).toReal = ∑ p : P, if g p ≤ r then q p else 0 := by
      intro r
      rw [PMF.toMeasure_apply_fintype]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, PMF.ofFintype_apply]
      have hcast : ∑ p : P, (if g p ≤ r then ENNReal.ofReal (q p) else 0) =
          ∑ p : P, ENNReal.ofReal (if g p ≤ r then q p else 0) :=
        Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
      rw [hcast, ← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ by
        split_ifs
        · exact hq_nonneg p
        · exact le_rfl)]
      exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun p _ ↦ by
        split_ifs
        · exact hq_nonneg p
        · exact le_rfl)
    have happrox : ∀ r : ℝ, 0 ≤ r →
        |((Finset.univ.filter fun i : Fin m ↦ g (sample i) ≤ r).card : ℝ) / m -
          ∑ p : P, if g p ≤ r then q p else 0| ≤ ε / T := by
      intro r hr
      let c : P → Bool := fun p ↦ decide (g p ≤ r)
      have hc_mem : c ∈ prob.rangeConceptClass P w₀ :=
        (prob.mem_rangeConceptClass_iff).mpr ⟨F, hF, r, hr, fun p ↦ by simp [c, g]⟩
      have h1 := (hsample c hc_mem).le
      have hset : {z : P | c z = true} = {p : P | g p ≤ r} := by
        ext p; simp [c]
      have hfilt : (Finset.univ.filter fun i : Fin m ↦ c (sample i) = true) =
          (Finset.univ.filter fun i : Fin m ↦ g (sample i) ≤ r) := by
        ext i; simp [c]
      rw [hset, hfilt, hμ_eval r] at h1
      exact h1
    have hlc := discrete_layer_cake_bound q hq_sum g (prob.setCost_nonneg P F)
      hg_bounds hm_pos sample happrox
    rw [sub_zero] at hlc
    -- Relate `∑ a, q a * g a` to `setCost P F / T` and sample mean to `weightedCost S w F / T`.
    have hexp_eq : ∑ p : P, q p * g p = prob.setCost P F / T := by
      rw [prob.setCost_eq_sum, ← Finset.sum_coe_sort P (fun p ↦ prob.pointShapeDist p F),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [q, g, w₀]
      split_ifs with hs0
      · have hd0 : prob.pointShapeDist p.1 F = 0 := by
          refine le_antisymm ?_ (prob.pointShapeDist_nonneg p.1 F)
          have h1 := hs_bound p.1 p.2 F hF
          rw [hs0, zero_mul] at h1
          exact h1
        rw [hd0, mul_zero, mul_zero, zero_div]
      · field_simp [hs0, hTpos.ne']
    have hsample_eq : (∑ i : Fin m, g (sample i)) / m = prob.weightedCost S w F / T := by
      rw [prob.weightedCost_eq_sum]
      have hgroup : ∑ p ∈ S, w p * prob.pointShapeDist p F =
          (T / (m : ℝ)) * ∑ i : Fin m, g (sample i) := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin m)))
          (t := S) (g := fun i : Fin m ↦ (sample i).1)
          (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
          (fun i : Fin m ↦ g (sample i))
        rw [← hfib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (sample i).1 = p), g (sample i) =
            ((Finset.univ.filter fun i : Fin m ↦ (sample i).1 = p).card : ℝ) *
              (w₀ p * prob.pointShapeDist p F) := by
          have heq : ∀ i ∈ Finset.univ.filter (fun i : Fin m ↦ (sample i).1 = p),
              g (sample i) = w₀ p * prob.pointShapeDist p F := fun i hi ↦ by
            have hip : (sample i).1 = p := (Finset.mem_filter.mp hi).2
            simp [g, hip]
          rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        dsimp only [w]
        ring
      rw [hgroup]
      field_simp [hTpos.ne']
    rw [hsample_eq, hexp_eq, ← sub_div, abs_div, abs_of_pos hTpos, div_le_iff₀ hTpos] at hlc
    rw [abs_sub_comm]
    calc |prob.weightedCost S w F - prob.setCost P F|
        ≤ ε / T * prob.setCost P F * T := hlc
      _ = ε * prob.setCost P F := by field_simp [hTpos.ne']

/-- **Theorem 1 (Sharp VC-Dimension Repair)** (`ts:connectionbetweentotalsensitivityandcoreset`,
`main.tex:244-248`): every instance $P$ admits an $\epsilon$-coreset of size at most
$(16384 \cdot \mathrm{vcDim}(P) + 96) (\mathfrak{S}_P / \epsilon)^2 + 1$. -/
theorem exists_epsCoreset_of_vcDim {d : ℕ} (prob : ShapeFittingProblem d)
    (P : Finset (EuclideanSpace ℝ (Fin d))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ),
      prob.IsEpsCoreset P ε S w ∧
        (S.card : ℝ) ≤ (16384 * (prob.rangeVCDim P : ℝ) + 96) *
          (prob.totalSensitivity P / ε) ^ 2 + 1 := by
  have hs_nonneg : ∀ p ∈ P, 0 ≤ prob.sensitivity P p := fun p _ ↦ prob.sensitivity_nonneg P p
  have hs_bound : ∀ p ∈ P, ∀ F ∈ prob.shapes,
      prob.pointShapeDist p F ≤ prob.sensitivity P p * prob.setCost P F := fun p hp F hF ↦ by
    rw [prob.sensitivity_eq_multisetSensitivity, prob.setCost_eq_multisetCost]
    exact prob.pointShapeDist_le_multisetSensitivity_mul hp hF
  let w₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    if prob.sensitivity P p = 0 then 0 else (prob.sensitivity P p)⁻¹
  have hw₀_nonneg : ∀ p ∈ P, 0 ≤ w₀ p := fun p hp ↦ by
    dsimp only [w₀]; split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (hs_nonneg p hp)
  have hv : ∀ W : Finset P, SetShatters (prob.rangeConceptClass P w₀) ↑W →
      W.card ≤ prob.rangeVCDim P := fun _ hW ↦
    prob.card_le_rangeVCDim_of_setShatters P hw₀_nonneg hW
  simpa only [← prob.totalSensitivity_eq_sum] using
    exists_epsCoreset_of_sensitivity_vcDim prob P (prob.sensitivity P) hs_nonneg hs_bound hv hε

/-- Elementary relation between shattering dimension and VC dimension:
if $2^a \le a^m$ with $a \ge 2$ and $m \ge 1$, then $a \le 4 m \ln(4 m)$. -/
lemma nat_le_four_mul_log_of_two_pow_le_pow {a m : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m)
    (hle : 2 ^ a ≤ a ^ m) : (a : ℝ) ≤ 4 * (m : ℝ) * Real.log (4 * (m : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hreal : (2 : ℝ) ^ a ≤ (a : ℝ) ^ m := by exact_mod_cast hle
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : Real.exp (1 / 2) ≤ 2 := by
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have := Real.log_le_log (Real.exp_pos (1 / 2)) hexp
    rwa [Real.log_exp] at this
  have hlog_a : Real.log (a : ℝ) ≤ (a : ℝ) / (4 * (m : ℝ)) - 1 + Real.log (4 * (m : ℝ)) := by
    have hdiv : (a : ℝ) = ((a : ℝ) / (4 * (m : ℝ))) * (4 * (m : ℝ)) := by
      field_simp [hm_pos.ne']
    conv_lhs => rw [hdiv]
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (a : ℝ) / (4 * (m : ℝ)) by positivity)]
  have h1 : (a : ℝ) * (1 / 2) ≤ (m : ℝ) * Real.log (a : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hlog2 ha_pos.le) hlog
  have h2 : (m : ℝ) * Real.log (a : ℝ) ≤
      (m : ℝ) * ((a : ℝ) / (4 * (m : ℝ)) - 1 + Real.log (4 * (m : ℝ))) :=
    mul_le_mul_of_nonneg_left hlog_a hm_pos.le
  have h3 : (m : ℝ) * ((a : ℝ) / (4 * (m : ℝ)) - 1 + Real.log (4 * (m : ℝ))) =
      (a : ℝ) / 4 - (m : ℝ) + (m : ℝ) * Real.log (4 * (m : ℝ)) := by
    field_simp [hm_pos.ne']
  linarith

/-- Worst-case VC dimension is bounded by $O(\mathrm{dim}(P) \log(\mathrm{dim}(P) + 2))$. -/
theorem rangeVCDim_le_shatteringDim_mul_log {d : ℕ} (prob : ShapeFittingProblem d)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    (prob.rangeVCDim P : ℝ) ≤
      4 * (max (prob.shatteringDim P) 1 : ℝ) * Real.log (4 * (max (prob.shatteringDim P) 1 : ℝ)) +
        1 := by
  classical
  set m := prob.shatteringDim P
  suffices h : ∀ (w : EuclideanSpace ℝ (Fin d) → ℝ), (∀ p ∈ P, 0 ≤ w p) →
      ∀ W : Finset P, SetShatters (prob.rangeConceptClass P w) ↑W →
        (W.card : ℝ) ≤ 4 * (max m 1 : ℝ) * Real.log (4 * (max m 1 : ℝ)) + 1 by
    have hnat : prob.rangeVCDim P ≤
        Nat.floor (4 * (max m 1 : ℝ) * Real.log (4 * (max m 1 : ℝ)) + 1) := by
      refine prob.rangeVCDim_le P fun w hw W hW ↦ ?_
      exact Nat.le_floor (h w hw W hW)
    have hnonneg : 0 ≤ 4 * (max m 1 : ℝ) * Real.log (4 * (max m 1 : ℝ)) + 1 := by
      have h1 : (1 : ℝ) ≤ 4 * (max m 1 : ℝ) := by
        have : (1 : ℝ) ≤ (max m 1 : ℝ) := by exact_mod_cast le_max_right m 1
        linarith
      have := Real.log_nonneg h1
      positivity
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hnonneg)
  intro w hw W hW
  by_cases hW2 : W.card < 2
  · have h1 : (1 : ℝ) ≤ 4 * (max m 1 : ℝ) := by
      have : (1 : ℝ) ≤ (max m 1 : ℝ) := by exact_mod_cast le_max_right m 1
      linarith
    have hlog_nonneg : 0 ≤ Real.log (4 * (max m 1 : ℝ)) := Real.log_nonneg h1
    have hcard_le : (W.card : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hW2
    have hprod_nonneg : 0 ≤ 4 * (max m 1 : ℝ) * Real.log (4 * (max m 1 : ℝ)) := by positivity
    linarith
  · push Not at hW2
    let A : Finset (EuclideanSpace ℝ (Fin d)) := W.image Subtype.val
    have hAP : A ⊆ P := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
      exact p.2
    have hAcard : A.card = W.card :=
      Finset.card_image_of_injective W Subtype.val_injective
    have hshat := prob.shatteringDim_spec P w hw A hAP (hAcard ▸ hW2)
    -- Every subset of `A` is realized as `A ∩ weightedRange P w F r`.
    have hpow_sub : (A.powerset : Set (Finset (EuclideanSpace ℝ (Fin d)))) ⊆
        {S : Finset (EuclideanSpace ℝ (Fin d)) |
          ∃ F ∈ prob.shapes, ∃ r : ℝ, 0 ≤ r ∧ S = A ∩ prob.weightedRange P w F r} := by
      intro S hS
      have hSA : S ⊆ A := Finset.mem_powerset.mp (Finset.mem_coe.mp hS)
      let T : Set P := {p : P | p.1 ∈ S}
      have hTW : T ⊆ (W : Set P) := fun p hp ↦ by
        have hpA : p.1 ∈ A := hSA hp
        rcases Finset.mem_image.mp hpA with ⟨q, hqW, hqp⟩
        have : p = q := Subtype.ext hqp.symm
        exact this ▸ Finset.mem_coe.mpr hqW
      obtain ⟨c, hc_mem, hc_eq⟩ := hW T hTW
      rcases (prob.mem_rangeConceptClass_iff).mp hc_mem with ⟨F, hF, r, hr, hcr⟩
      refine ⟨F, hF, r, hr, ?_⟩
      ext x
      simp only [Finset.mem_inter, prob.mem_weightedRange_iff]
      constructor
      · intro hxS
        have hxA : x ∈ A := hSA hxS
        have hxP : x ∈ P := hAP hxA
        have hmemT : (⟨x, hxP⟩ : P) ∈ T := hxS
        have hmem_lhs : (⟨x, hxP⟩ : P) ∈ c ⁻¹' {true} ∩ (W : Set P) := hc_eq.symm ▸ hmemT
        exact ⟨hxA, hxP, (hcr ⟨x, hxP⟩).mp hmem_lhs.1⟩
      · rintro ⟨hxA, hxP, hle⟩
        rcases Finset.mem_image.mp hxA with ⟨q, hqW, hqx⟩
        have hqeq : q = ⟨x, hxP⟩ := Subtype.ext hqx
        have hmem_lhs : (⟨x, hxP⟩ : P) ∈ c ⁻¹' {true} ∩ (W : Set P) :=
          ⟨(hcr ⟨x, hxP⟩).mpr hle, hqeq ▸ Finset.mem_coe.mpr hqW⟩
        have hmemT : (⟨x, hxP⟩ : P) ∈ T := hc_eq ▸ hmem_lhs
        exact hmemT
    have hfin_ranges : {S : Finset (EuclideanSpace ℝ (Fin d)) |
        ∃ F ∈ prob.shapes, ∃ r : ℝ, 0 ≤ r ∧ S = A ∩ prob.weightedRange P w F r}.Finite :=
      (Finset.finite_toSet A.powerset).subset fun S ⟨_, _, _, _, hS⟩ ↦
        Finset.mem_coe.mpr (Finset.mem_powerset.mpr (hS ▸ Finset.inter_subset_left))
    have hpow_le : 2 ^ W.card ≤ W.card ^ m := by
      calc 2 ^ W.card = 2 ^ A.card := by rw [hAcard]
        _ = A.powerset.card := (Finset.card_powerset A).symm
        _ = Set.ncard (A.powerset : Set (Finset (EuclideanSpace ℝ (Fin d)))) :=
            (Set.ncard_coe_finset _).symm
        _ ≤ Set.ncard {S : Finset (EuclideanSpace ℝ (Fin d)) |
              ∃ F ∈ prob.shapes, ∃ r : ℝ, 0 ≤ r ∧ S = A ∩ prob.weightedRange P w F r} :=
            Set.ncard_le_ncard hpow_sub hfin_ranges
        _ ≤ A.card ^ m := hshat
        _ = W.card ^ m := by rw [hAcard]
    have hpow_le' : 2 ^ W.card ≤ W.card ^ max m 1 :=
      hpow_le.trans (Nat.pow_le_pow_right (by omega) (le_max_left m 1))
    have hbound := nat_le_four_mul_log_of_two_pow_le_pow hW2 (le_max_right m 1) hpow_le'
    have hcast : (max m 1 : ℝ) = ((max m 1 : ℕ) : ℝ) := by simp
    rw [hcast]
    linarith

/-- **Theorem 1 (Sharp Shattering-Dimension Repair)**
(`ts:connectionbetweentotalsensitivityandcoreset`, `main.tex:244-248`): every instance $P$ admits
an $\epsilon$-coreset of size
$O((\mathfrak{S}_P / \epsilon)^2 \cdot \max(\mathrm{dim}(P), 1) \cdot
\log(\mathrm{dim}(P) + 2))$. -/
theorem exists_epsCoreset_of_shatteringDim {d : ℕ} (prob : ShapeFittingProblem d)
    (P : Finset (EuclideanSpace ℝ (Fin d))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ),
      prob.IsEpsCoreset P ε S w ∧
        (S.card : ℝ) ≤
          (65536 * (max (prob.shatteringDim P) 1 : ℝ) *
              Real.log (4 * (max (prob.shatteringDim P) 1 : ℝ)) + 16480) *
            (prob.totalSensitivity P / ε) ^ 2 + 1 := by
  obtain ⟨S, w, hcore, hcard⟩ := exists_epsCoreset_of_vcDim prob P hε
  refine ⟨S, w, hcore, hcard.trans ?_⟩
  have hvc := rangeVCDim_le_shatteringDim_mul_log prob P
  have hsq : 0 ≤ (prob.totalSensitivity P / ε) ^ 2 := sq_nonneg _
  have hmul : 16384 * (prob.rangeVCDim P : ℝ) + 96 ≤
      65536 * (max (prob.shatteringDim P) 1 : ℝ) *
        Real.log (4 * (max (prob.shatteringDim P) 1 : ℝ)) + 16480 := by linarith
  nlinarith

/-! ### Counterexample to the Literal Shattering-Dimension Form of Theorem 1 -/

section Theorem1Counterexample

/-- Point `p_i = (i, 0)` in `ℝ²` for the Theorem 1 counterexample. -/
private noncomputable def cePoint (i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(i : ℝ), 0]

/-- Shape center `c_A = (idx, 1)` in `ℝ²` for a subset `A` indexed by `idx : ℕ`. -/
private noncomputable def ceCenter (idx : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(idx : ℝ), 1]

/-- Continuous piecewise-linear bump `max 0 (1 - 4 * ‖x - y‖)` supported on the `1/4`-ball. -/
private noncomputable def ceBump (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max 0 (1 - 4 * dist x y)

private lemma ceBump_nonneg (x y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ceBump x y :=
  le_max_left _ _

private lemma ceBump_le_one (x y : EuclideanSpace ℝ (Fin 2)) : ceBump x y ≤ 1 :=
  max_le zero_le_one (by linarith [dist_nonneg (x := x) (y := y)])

private lemma ceBump_self (x : EuclideanSpace ℝ (Fin 2)) : ceBump x x = 1 := by
  simp [ceBump]

private lemma ceBump_eq_zero_of_dist_ge {x y : EuclideanSpace ℝ (Fin 2)}
    (h : (1 / 4 : ℝ) ≤ dist x y) : ceBump x y = 0 := by
  simp only [ceBump, max_eq_left_iff]
  linarith

private lemma dist_cePoint_ceCenter_ge_one (i idx : ℕ) :
    (1 : ℝ) ≤ dist (cePoint i) (ceCenter idx) := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]
  have h1 : (1 : ℝ) ≤ ∑ j : Fin 2, ‖(cePoint i - ceCenter idx) j‖ ^ 2 := by
    rw [Fin.sum_univ_two]
    simp only [cePoint, ceCenter, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ((i : ℝ) - (idx : ℝ))]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (∑ j : Fin 2, ‖(cePoint i - ceCenter idx) j‖ ^ 2) := Real.sqrt_le_sqrt h1

private lemma dist_cePoint_cePoint_ge_one {i j : ℕ} (hij : i ≠ j) :
    (1 : ℝ) ≤ dist (cePoint i) (cePoint j) := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]
  have h1 : (1 : ℝ) ≤ ∑ k : Fin 2, ‖(cePoint i - cePoint j) k‖ ^ 2 := by
    rw [Fin.sum_univ_two]
    simp only [cePoint, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_self, norm_zero, Real.norm_eq_abs, sq_abs]
    have hdiff : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      have : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := by
        have hne : (i : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
        exact Int.one_le_abs hne
      exact_mod_cast this
    nlinarith [sq_abs ((i : ℝ) - (j : ℝ))]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (∑ k : Fin 2, ‖(cePoint i - cePoint j) k‖ ^ 2) := Real.sqrt_le_sqrt h1

private lemma dist_ceCenter_ceCenter_ge_one {i j : ℕ} (hij : i ≠ j) :
    (1 : ℝ) ≤ dist (ceCenter i) (ceCenter j) := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]
  have h1 : (1 : ℝ) ≤ ∑ k : Fin 2, ‖(ceCenter i - ceCenter j) k‖ ^ 2 := by
    rw [Fin.sum_univ_two]
    simp only [ceCenter, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_self, norm_zero, Real.norm_eq_abs, sq_abs]
    have hdiff : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      have : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := by
        have hne : (i : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
        exact Int.one_le_abs hne
      exact_mod_cast this
    nlinarith [sq_abs ((i : ℝ) - (j : ℝ))]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (∑ k : Fin 2, ‖(ceCenter i - ceCenter j) k‖ ^ 2) := Real.sqrt_le_sqrt h1

private lemma cePoint_injective : Function.Injective cePoint := by
  intro i j hij
  by_contra hne
  have h1 := dist_cePoint_cePoint_ge_one hne
  rw [hij, dist_self] at h1
  linarith

private lemma ceCenter_injective : Function.Injective ceCenter := by
  intro i j hij
  by_contra hne
  have h1 := dist_ceCenter_ceCenter_ge_one hne
  rw [hij, dist_self] at h1
  linarith

private lemma four_mul_le_two_pow {n : ℕ} (hn : 4 ≤ n) : 4 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    omega

private lemma two_pow_succ_mul_le {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    2 ^ (j + 1) * n ≤ j * 2 ^ (n + 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hjn with rfl | hlt
    · ring_nf; exact le_rfl
    · have hjm : j ≤ m := Nat.le_of_lt_succ hlt
      have hm1 : 1 ≤ m := le_trans hj1 hjm
      have hih := ih hjm
      have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
      have hle : m + 1 ≤ 2 * m := by omega
      calc 2 ^ (j + 1) * (m + 1)
          ≤ 2 ^ (j + 1) * (2 * m) := Nat.mul_le_mul_left _ hle
        _ = 2 * (2 ^ (j + 1) * m) := by ring
        _ ≤ 2 * (j * 2 ^ (m + 1)) := Nat.mul_le_mul_left 2 hih
        _ = j * 2 ^ (m + 2) := by rw [hpow]; ring

private lemma continuous_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_ce_params (C : ℝ) :
    ∃ k₀ m : ℕ, 1 ≤ k₀ ∧
      (∀ a : ℕ, 2 ≤ a → a ≤ 2 * k₀ → 2 ^ a ≤ a ^ m) ∧
      (1600 : ℝ) * (max C 0 + 1) * (m : ℝ) < (k₀ : ℝ) := by
  obtain ⟨C₁, hC₁_eq⟩ : ∃ C₁ : ℕ, C₁ = Nat.ceil (max C 0) + 1 := ⟨_, rfl⟩
  have hC₁_pos : 1 ≤ C₁ := by omega
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = 12800 * C₁ + 10 := ⟨_, rfl⟩
  have hN_ge : 10 ≤ N := by omega
  obtain ⟨k₀, hk₀_eq⟩ : ∃ k₀ : ℕ, k₀ = 2 ^ (N - 1) := ⟨_, rfl⟩
  have hk₀_pos : 1 ≤ k₀ := by rw [hk₀_eq]; exact Nat.one_le_two_pow
  have hv_eq : 2 * k₀ = 2 ^ N := by
    rw [hk₀_eq, ← pow_succ', Nat.sub_add_cancel (by omega)]
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, m = 2 ^ (N + 1) / N + 1 := ⟨_, rfl⟩
  have hm_mul : 2 ^ (N + 1) ≤ m * N := by
    have hlt := Nat.lt_div_mul_add (a := 2 ^ (N + 1)) (b := N) (by omega)
    rw [hm_eq, add_mul, one_mul]
    omega
  have h2pow : ∀ a : ℕ, 2 ≤ a → a ≤ 2 * k₀ → 2 ^ a ≤ a ^ m := by
    intro a ha2 hav
    rcases Nat.eq_or_lt_of_le hav with rfl | hlt
    · rw [hv_eq, ← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have h1 : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (N + 1) ≤ N * m := by rw [mul_comm]; exact hm_mul
      exact le_trans h1 h2
    · set j := Nat.log 2 a
      have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have hjN : j < N := by
        rw [hv_eq] at hlt
        exact Nat.log_lt_of_lt_pow (by omega) hlt
      have h2j_le : 2 ^ j ≤ a := Nat.pow_log_le_self 2 (by omega)
      have ha_lt : a < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
      have hstep := two_pow_succ_mul_le hj1 (le_of_lt hjN)
      have hmul_le : 2 ^ (j + 1) * N ≤ (j * m) * N := by
        calc 2 ^ (j + 1) * N ≤ j * 2 ^ (N + 1) := hstep
          _ ≤ j * (m * N) := Nat.mul_le_mul_left j hm_mul
          _ = (j * m) * N := by ring
      have ha_le_jm : a ≤ j * m :=
        le_trans (le_of_lt ha_lt) (Nat.le_of_mul_le_mul_right hmul_le (by omega))
      calc 2 ^ a ≤ 2 ^ (j * m) := Nat.pow_le_pow_right (by norm_num) ha_le_jm
        _ = (2 ^ j) ^ m := pow_mul 2 j m
        _ ≤ a ^ m := Nat.pow_le_pow_left h2j_le m
  have hk₀_gt : 1600 * C₁ * m < k₀ := by
    have h4k₀ : 4 * k₀ = 2 ^ (N + 1) := by
      rw [hk₀_eq]
      have hsub : N + 1 = (N - 1) + 2 := by omega
      rw [hsub, pow_add]
      ring
    have hmN_le : m * N ≤ 4 * k₀ + N := by
      have hdiv := Nat.div_mul_le_self (2 ^ (N + 1)) N
      rw [hm_eq, add_mul, one_mul]
      rw [← h4k₀] at hdiv ⊢
      exact Nat.add_le_add_right hdiv N
    have hN_le_k₀ : N ≤ k₀ := by
      have h4 := four_mul_le_two_pow (n := N - 1) (by omega)
      rw [hk₀_eq]
      omega
    have hprod_lt : (1600 * C₁ * m) * N < k₀ * N := by
      calc (1600 * C₁ * m) * N = 1600 * C₁ * (m * N) := by ring
        _ ≤ 1600 * C₁ * (4 * k₀ + N) := Nat.mul_le_mul_left _ hmN_le
        _ = 6400 * C₁ * k₀ + 1600 * C₁ * N := by ring
        _ ≤ 6400 * C₁ * k₀ + 1600 * C₁ * k₀ :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hN_le_k₀) _
        _ < (12800 * C₁ + 10) * k₀ := by
            have h8 : 6400 * C₁ * k₀ + 1600 * C₁ * k₀ = 8000 * C₁ * k₀ := by ring
            have h12 : (12800 * C₁ + 10) * k₀ = 8000 * C₁ * k₀ + (4800 * C₁ + 10) * k₀ := by ring
            have hpos : 0 < (4800 * C₁ + 10) * k₀ := Nat.mul_pos (by omega) hk₀_pos
            omega
        _ = k₀ * N := by rw [hN_eq]; ring
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  refine ⟨k₀, m, hk₀_pos, h2pow, ?_⟩
  have hC_le : max C 0 + 1 ≤ (C₁ : ℝ) := by
    have h1 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have h2 : (C₁ : ℝ) = (Nat.ceil (max C 0) : ℝ) + 1 := by rw [hC₁_eq]; push_cast; rfl
    linarith
  have hk₀_gt_r : (1600 : ℝ) * (C₁ : ℝ) * (m : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀_gt
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

/-- **Counterexample to the literal shattering-dimension statement of Theorem 1**
(`ts:connectionbetweentotalsensitivityandcoreset`, `main.tex:244-248`):
for every constant $C \in \mathbb{R}$, there exists a valid shape fitting problem
$(\mathbb{R}^2, \mathcal{F}, \mathrm{dist})$ (satisfying all Section 1 axioms) and a finite
$n$-point instance $P \subset \mathbb{R}^2$ ($n \ge 2$) such that $\mathfrak{S}_n \le 5$,
yet every $(1/8)$-coreset $(S, w)$ of $P$ satisfies
$C \cdot (\mathfrak{S}_n / (1/8))^2 \cdot \mathrm{dim}(P) < |S|$. -/
theorem feldman_langberg_shatteringDim_counterexample (C : ℝ) :
    ∃ (prob : ShapeFittingProblem 2) (P : Finset (EuclideanSpace ℝ (Fin 2))),
      2 ≤ P.card ∧
      prob.totalSensitivityFn P.card ≤ 5 ∧
      ∀ (S : Finset (EuclideanSpace ℝ (Fin 2))) (w : EuclideanSpace ℝ (Fin 2) → ℝ),
        prob.IsEpsCoreset P (1 / 8) S w →
          C * (prob.totalSensitivityFn P.card / (1 / 8)) ^ 2 * (prob.shatteringDim P : ℝ) <
            (S.card : ℝ) := by
  classical
  obtain ⟨k₀, m, hk₀_pos, h2pow, hk₀_gt⟩ := exists_ce_params C
  let v : ℕ := 2 * k₀
  let 𝒜 : Finset (Finset (Fin v)) := Finset.powersetCard k₀ (Finset.univ : Finset (Fin v))
  let e𝒜 : 𝒜 ≃ Fin (Fintype.card 𝒜) := Fintype.equivFin 𝒜
  let idx : 𝒜 → ℕ := fun A ↦ (e𝒜 A).val
  have hidx_inj : Function.Injective idx := fun A B hAB ↦
    e𝒜.injective (Fin.ext hAB)
  let ceG (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    1 + ∑ A : 𝒜, ∑ i : Fin v,
      if i ∈ A.1 then 0
      else ceBump x (cePoint i.val) * ceBump y (ceCenter (idx A)) +
           ceBump y (cePoint i.val) * ceBump x (ceCenter (idx A))
  have hceG_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ceG p.1 p.2) := by
    have hbump_cont : ∀ z : EuclideanSpace ℝ (Fin 2),
        Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ceBump x z) := fun z ↦
      continuous_const.max
        (continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const)))
    refine continuous_const.add (continuous_sum_real Finset.univ _ fun A _ ↦
      continuous_sum_real Finset.univ _ fun i _ ↦ ?_)
    split_ifs
    · exact continuous_const
    · exact (((hbump_cont _).comp continuous_fst).mul ((hbump_cont _).comp continuous_snd)).add
        (((hbump_cont _).comp continuous_snd).mul ((hbump_cont _).comp continuous_fst))
  have hceG_comm : ∀ x y, ceG x y = ceG y x := fun x y ↦ by
    dsimp only [ceG]
    congr 1
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hceG_ge_one : ∀ x y, 1 ≤ ceG x y := fun x y ↦ by
    have hsum : 0 ≤ ∑ A : 𝒜, ∑ i : Fin v,
        if i ∈ A.1 then (0 : ℝ)
        else ceBump x (cePoint i.val) * ceBump y (ceCenter (idx A)) +
             ceBump y (cePoint i.val) * ceBump x (ceCenter (idx A)) :=
      Finset.sum_nonneg fun A _ ↦ Finset.sum_nonneg fun i _ ↦ by
        split_ifs
        · exact le_rfl
        · exact add_nonneg (mul_nonneg (ceBump_nonneg _ _) (ceBump_nonneg _ _))
            (mul_nonneg (ceBump_nonneg _ _) (ceBump_nonneg _ _))
    dsimp only [ceG]
    linarith
  have hceG_le_two : ∀ x y, ceG x y ≤ 2 := fun x y ↦ by
    let term (A : 𝒜) (i : Fin v) : ℝ :=
      if i ∈ A.1 then 0
      else ceBump x (cePoint i.val) * ceBump y (ceCenter (idx A)) +
           ceBump y (cePoint i.val) * ceBump x (ceCenter (idx A))
    have hterm_le : ∀ A i, term A i ≤ 1 := fun A i ↦ by
      dsimp only [term]
      split_ifs
      · exact zero_le_one
      · by_cases h1 : dist x (cePoint i.val) < 1 / 4
        · have h2 : (1 / 4 : ℝ) ≤ dist x (ceCenter (idx A)) := by
            have hpc := dist_cePoint_ceCenter_ge_one i.val (idx A)
            have htri := dist_triangle (cePoint i.val) x (ceCenter (idx A))
            rw [dist_comm (cePoint i.val) x] at htri
            linarith
          rw [ceBump_eq_zero_of_dist_ge h2, mul_zero, add_zero]
          calc ceBump x (cePoint i.val) * ceBump y (ceCenter (idx A))
              ≤ 1 * 1 := mul_le_mul (ceBump_le_one _ _) (ceBump_le_one _ _)
                (ceBump_nonneg _ _) zero_le_one
            _ = 1 := one_mul 1
        · rw [ceBump_eq_zero_of_dist_ge (not_lt.mp h1), zero_mul, zero_add]
          calc ceBump y (cePoint i.val) * ceBump x (ceCenter (idx A))
              ≤ 1 * 1 := mul_le_mul (ceBump_le_one _ _) (ceBump_le_one _ _)
                (ceBump_nonneg _ _) zero_le_one
            _ = 1 := one_mul 1
    have huniq : ∀ A₁ A₂ : 𝒜, ∀ i₁ i₂ : Fin v,
        term A₁ i₁ ≠ 0 → term A₂ i₂ ≠ 0 → A₁ = A₂ ∧ i₁ = i₂ := by
      intro A₁ A₂ i₁ i₂ hne₁ hne₂
      have hact : ∀ (A : 𝒜) (i : Fin v), term A i ≠ 0 →
          (dist x (cePoint i.val) < 1 / 4 ∧ dist y (ceCenter (idx A)) < 1 / 4) ∨
          (dist y (cePoint i.val) < 1 / 4 ∧ dist x (ceCenter (idx A)) < 1 / 4) := by
        intro A i hne
        dsimp only [term] at hne
        split_ifs at hne with hmem
        · exact absurd rfl hne
        · by_contra hboth
          push Not at hboth
          have hzero1 : ceBump x (cePoint i.val) * ceBump y (ceCenter (idx A)) = 0 := by
            by_cases hx : dist x (cePoint i.val) < 1 / 4
            · rw [ceBump_eq_zero_of_dist_ge (hboth.1 hx), mul_zero]
            · rw [ceBump_eq_zero_of_dist_ge (not_lt.mp hx), zero_mul]
          have hzero2 : ceBump y (cePoint i.val) * ceBump x (ceCenter (idx A)) = 0 := by
            by_cases hy : dist y (cePoint i.val) < 1 / 4
            · rw [ceBump_eq_zero_of_dist_ge (hboth.2 hy), mul_zero]
            · rw [ceBump_eq_zero_of_dist_ge (not_lt.mp hy), zero_mul]
          rw [hzero1, hzero2, add_zero] at hne
          exact hne rfl
      have hc1 := hact A₁ i₁ hne₁
      have hc2 := hact A₂ i₂ hne₂
      have hcontra_pc : ∀ (z : EuclideanSpace ℝ (Fin 2)) (i : Fin v) (A : 𝒜),
          dist z (cePoint i.val) < 1 / 4 → dist z (ceCenter (idx A)) < 1 / 4 → False := by
        intro z i A h1 h2
        have hpc := dist_cePoint_ceCenter_ge_one i.val (idx A)
        have htri := dist_triangle (cePoint i.val) z (ceCenter (idx A))
        rw [dist_comm (cePoint i.val) z] at htri
        linarith
      have hpt_eq : ∀ (z : EuclideanSpace ℝ (Fin 2)) (i₁ i₂ : Fin v),
          dist z (cePoint i₁.val) < 1 / 4 → dist z (cePoint i₂.val) < 1 / 4 → i₁ = i₂ := by
        intro z a b h1 h2
        by_contra hab
        have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
        have hpp := dist_cePoint_cePoint_ge_one hne
        have htri := dist_triangle (cePoint a.val) z (cePoint b.val)
        rw [dist_comm (cePoint a.val) z] at htri
        linarith
      have hctr_eq : ∀ (z : EuclideanSpace ℝ (Fin 2)) (A₁ A₂ : 𝒜),
          dist z (ceCenter (idx A₁)) < 1 / 4 → dist z (ceCenter (idx A₂)) < 1 / 4 → A₁ = A₂ := by
        intro z a b h1 h2
        by_contra hab
        have hne : idx a ≠ idx b := fun h ↦ hab (hidx_inj h)
        have hcc := dist_ceCenter_ceCenter_ge_one hne
        have htri := dist_triangle (ceCenter (idx a)) z (ceCenter (idx b))
        rw [dist_comm (ceCenter (idx a)) z] at htri
        linarith
      rcases hc1 with ⟨hx1, hy1⟩ | ⟨hy1, hx1⟩ <;> rcases hc2 with ⟨hx2, hy2⟩ | ⟨hy2, hx2⟩
      · exact ⟨hctr_eq y A₁ A₂ hy1 hy2, hpt_eq x i₁ i₂ hx1 hx2⟩
      · exact False.elim (hcontra_pc x i₁ A₂ hx1 hx2)
      · exact False.elim (hcontra_pc x i₂ A₁ hx2 hx1)
      · exact ⟨hctr_eq x A₁ A₂ hx1 hx2, hpt_eq y i₁ i₂ hy1 hy2⟩
    have hsum_le : ∑ A : 𝒜, ∑ i : Fin v, term A i ≤ 1 := by
      by_cases hex : ∃ A : 𝒜, ∃ i : Fin v, term A i ≠ 0
      · rcases hex with ⟨A₀, i₀, hne₀⟩
        have hsum_eq : ∑ A : 𝒜, ∑ i : Fin v, term A i = term A₀ i₀ := by
          rw [Finset.sum_eq_single A₀]
          · rw [Finset.sum_eq_single i₀]
            · intro i _ hi
              by_contra hne
              exact hi (huniq A₀ A₀ i i₀ hne hne₀).2
            · intro hi; exact absurd (Finset.mem_univ i₀) hi
          · intro A _ hA
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            by_contra hne
            exact hA (huniq A A₀ i i₀ hne hne₀).1
          · intro hA; exact absurd (Finset.mem_univ A₀) hA
        rw [hsum_eq]
        exact hterm_le A₀ i₀
      · push Not at hex
        have hzero : ∑ A : 𝒜, ∑ i : Fin v, term A i = 0 :=
          Finset.sum_eq_zero fun A _ ↦ Finset.sum_eq_zero fun i _ ↦ hex A i
        rw [hzero]
        exact zero_le_one
    dsimp only [ceG]
    linarith
  have hceG_eval : ∀ (i : Fin v) (A : 𝒜),
      ceG (cePoint i.val) (ceCenter (idx A)) = if i ∈ A.1 then 1 else 2 := by
    intro i A
    dsimp only [ceG]
    have hterm_eval : ∀ (A' : 𝒜) (i' : Fin v),
        (if i' ∈ A'.1 then (0 : ℝ)
         else ceBump (cePoint i.val) (cePoint i'.val) *
                ceBump (ceCenter (idx A)) (ceCenter (idx A')) +
              ceBump (ceCenter (idx A)) (cePoint i'.val) *
                ceBump (cePoint i.val) (ceCenter (idx A'))) =
        if A' = A ∧ i' = i ∧ i ∉ A.1 then 1 else 0 := by
      intro A' i'
      have hcross : ceBump (cePoint i.val) (ceCenter (idx A')) = 0 :=
        ceBump_eq_zero_of_dist_ge (by linarith [dist_cePoint_ceCenter_ge_one i.val (idx A')])
      rw [hcross, mul_zero, add_zero]
      by_cases hAeq : A' = A
      · subst hAeq
        by_cases hieq : i' = i
        · subst hieq
          by_cases hmem : i' ∈ A'.1
          · simp [hmem]
          · simp [hmem, ceBump_self]
        · have hpp : ceBump (cePoint i.val) (cePoint i'.val) = 0 :=
            ceBump_eq_zero_of_dist_ge
              (by linarith [dist_cePoint_cePoint_ge_one (fun h ↦ hieq (Fin.ext h.symm))])
          simp [hieq, hpp]
      · have hcc : ceBump (ceCenter (idx A)) (ceCenter (idx A')) = 0 :=
          ceBump_eq_zero_of_dist_ge
            (by linarith [dist_ceCenter_ceCenter_ge_one (fun h ↦ hAeq (hidx_inj h.symm))])
        simp [hAeq, hcc]
    simp_rw [hterm_eval]
    by_cases hmem : i ∈ A.1
    · simp [hmem]
    · have hsum : ∑ A' : 𝒜, ∑ i' : Fin v,
          (if A' = A ∧ i' = i ∧ i ∉ A.1 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single A]
        · rw [Finset.sum_eq_single i]
          · simp [hmem]
          · intro i' _ hi'; simp [hi']
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro A' _ hA'
          refine Finset.sum_eq_zero fun i' _ ↦ ?_
          simp [hA']
        · intro hA; exact absurd (Finset.mem_univ A) hA
      rw [hsum]
      simp [hmem]
      norm_num
  let ceDist (x y : EuclideanSpace ℝ (Fin 2)) : ℝ := min (4 * dist x y) 1 * ceG x y
  let prob : ShapeFittingProblem 2 :=
    { shapes := Set.range fun A : 𝒜 ↦ ({ceCenter (idx A)} : Set (EuclideanSpace ℝ (Fin 2)))
      dist := ceDist
      dist_nonneg := fun x y ↦ by
        dsimp only [ceDist]
        have h1 : 0 ≤ min (4 * dist x y) 1 := le_min (by positivity) zero_le_one
        have h2 : 0 ≤ ceG x y := le_trans zero_le_one (hceG_ge_one x y)
        exact mul_nonneg h1 h2
      dist_symm := fun x y ↦ by
        dsimp only [ceDist]
        rw [dist_comm, hceG_comm]
      dist_eq_zero_iff := fun x y ↦ by
        dsimp only [ceDist]
        have hgpos : 0 < ceG x y := lt_of_lt_of_le zero_lt_one (hceG_ge_one x y)
        rw [mul_eq_zero, or_iff_left hgpos.ne', min_eq_iff]
        constructor
        · rintro (⟨h4, _⟩ | ⟨h1, _⟩)
          · have hd : dist x y = 0 := by linarith
            exact dist_eq_zero.mp hd
          · norm_num at h1
        · intro hxy
          left
          refine ⟨by rw [hxy, dist_self, mul_zero],
            by rw [hxy, dist_self, mul_zero]; exact zero_le_one⟩
      dist_continuous :=
        ((continuous_const.mul continuous_dist).min continuous_const).mul hceG_cont
      shapes_nonempty := by
        rintro _ ⟨A, rfl⟩
        exact Set.singleton_nonempty _
      shapes_closed := by
        rintro _ ⟨A, rfl⟩
        exact isClosed_singleton }
  have hptDist_singleton : ∀ (x : EuclideanSpace ℝ (Fin 2)) (A : 𝒜),
      prob.pointShapeDist x {ceCenter (idx A)} = ceDist x (ceCenter (idx A)) := fun x A ↦
    prob.pointShapeDist_singleton x (ceCenter (idx A))
  have hceDist_le_two : ∀ x y, ceDist x y ≤ 2 := fun x y ↦ by
    dsimp only [ceDist]
    calc min (4 * dist x y) 1 * ceG x y
        ≤ 1 * 2 := mul_le_mul (min_le_right _ _) (hceG_le_two x y)
          (le_trans zero_le_one (hceG_ge_one x y)) zero_le_one
      _ = 2 := one_mul 2
  have hceDist_ge_one : ∀ x y, (1 / 4 : ℝ) ≤ dist x y → 1 ≤ ceDist x y := fun x y h ↦ by
    dsimp only [ceDist]
    have hmin : min (4 * dist x y) 1 = 1 := min_eq_right (by linarith)
    rw [hmin, one_mul]
    exact hceG_ge_one x y
  have hceDist_eval : ∀ (i : Fin v) (A : 𝒜),
      ceDist (cePoint i.val) (ceCenter (idx A)) = if i ∈ A.1 then 1 else 2 := fun i A ↦ by
    dsimp only [ceDist]
    have hmin : min (4 * dist (cePoint i.val) (ceCenter (idx A))) 1 = 1 :=
      min_eq_right (by linarith [dist_cePoint_ceCenter_ge_one i.val (idx A)])
    rw [hmin, one_mul, hceG_eval]
  let P : Finset (EuclideanSpace ℝ (Fin 2)) :=
    Finset.univ.image (fun i : Fin v ↦ cePoint i.val)
  have hP_card : P.card = v := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (cePoint_injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hP_ge2 : 2 ≤ P.card := by rw [hP_card]; change 2 ≤ 2 * k₀; omega
  have hts_le : prob.totalSensitivityFn P.card ≤ 5 := by
    rw [hP_card]
    refine prob.totalSensitivityFn_le (by norm_num) fun Q hQcard ↦ ?_
    let B (A : 𝒜) : Finset (EuclideanSpace ℝ (Fin 2)) :=
      Q.filter (fun q ↦ dist q (ceCenter (idx A)) < 1 / 4)
    have hB_uniq : ∀ A₁ A₂ : 𝒜, k₀ < (B A₁).card → k₀ < (B A₂).card → A₁ = A₂ := by
      intro A₁ A₂ h1 h2
      by_contra hne
      have hdisj : Disjoint (B A₁) (B A₂) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have hd1 : dist q (ceCenter (idx A₁)) < 1 / 4 := (Finset.mem_filter.mp hq1).2
        have hd2 : dist q (ceCenter (idx A₂)) < 1 / 4 := (Finset.mem_filter.mp hq2).2
        have hcc := dist_ceCenter_ceCenter_ge_one (fun h ↦ hne (hidx_inj h))
        have htri := dist_triangle (ceCenter (idx A₁)) q (ceCenter (idx A₂))
        rw [dist_comm (ceCenter (idx A₁)) q] at htri
        linarith
      have hsub : B A₁ ∪ B A₂ ⊆ Q :=
        Finset.union_subset (Finset.filter_subset _ Q) (Finset.filter_subset _ Q)
      have hcard_le : (B A₁).card + (B A₂).card ≤ Q.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub
      have hv_def : Q.card = 2 * k₀ := hQcard
      omega
    let β (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
      (4 : ℝ) / (v : ℝ) +
        if h : ∃ A : 𝒜, k₀ < (B A).card then
          ceDist q (ceCenter (idx h.choose)) / prob.setCost Q {ceCenter (idx h.choose)}
        else 0
    have hsens_le : ∀ q ∈ Q, prob.sensitivity Q q ≤ β q := fun q hq ↦ by
      rw [prob.sensitivity_eq_multisetSensitivity]
      have hβ_nonneg : 0 ≤ β q := by
        dsimp only [β]
        have h1 : (0 : ℝ) ≤ (4 : ℝ) / (v : ℝ) := by positivity
        split_ifs with hex
        · have h2 : 0 ≤ ceDist q (ceCenter (idx hex.choose)) := prob.dist_nonneg _ _
          have h3 : 0 ≤ prob.setCost Q {ceCenter (idx hex.choose)} := prob.setCost_nonneg Q _
          exact add_nonneg h1 (div_nonneg h2 h3)
        · linarith
      refine prob.multisetSensitivity_le hβ_nonneg fun F hF ↦ ?_
      rcases hF with ⟨A, rfl⟩
      rw [← prob.setCost_eq_multisetCost, hptDist_singleton]
      by_cases hbig : k₀ < (B A).card
      · have hex : ∃ A' : 𝒜, k₀ < (B A').card := ⟨A, hbig⟩
        have hAeq : A = hex.choose := hB_uniq A hex.choose hbig hex.choose_spec
        have hβ_ge : ceDist q (ceCenter (idx A)) / prob.setCost Q {ceCenter (idx A)} ≤ β q := by
          dsimp only [β]
          rw [dite_eq_left hex, ← hAeq]
          have : (0 : ℝ) ≤ (4 : ℝ) / (v : ℝ) := by positivity
          linarith
        rcases eq_or_lt_of_le (prob.setCost_nonneg Q {ceCenter (idx A)}) with h0 | hpos
        · have h0' : prob.setCost Q {ceCenter (idx A)} = 0 := h0.symm
          have hq0 : ceDist q (ceCenter (idx A)) = 0 := by
            have hle := prob.pointShapeDist_le_multisetCost (P := Q.val) hq {ceCenter (idx A)}
            rw [hptDist_singleton, ← prob.setCost_eq_multisetCost, h0'] at hle
            exact le_antisymm hle (prob.dist_nonneg _ _)
          rw [hq0, h0', mul_zero]
        · calc ceDist q (ceCenter (idx A))
              = (ceDist q (ceCenter (idx A)) / prob.setCost Q {ceCenter (idx A)}) *
                  prob.setCost Q {ceCenter (idx A)} := (div_mul_cancel₀ _ hpos.ne').symm
            _ ≤ β q * prob.setCost Q {ceCenter (idx A)} :=
                mul_le_mul_of_nonneg_right hβ_ge hpos.le
      · push Not at hbig
        let Bout : Finset (EuclideanSpace ℝ (Fin 2)) :=
          Q.filter (fun r ↦ ¬ dist r (ceCenter (idx A)) < 1 / 4)
        have hBout_card : k₀ ≤ Bout.card := by
          have htot : (B A).card + Bout.card = Q.card := by
            rw [← Finset.card_union_of_disjoint
              (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
            congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          have hv_def : Q.card = 2 * k₀ := hQcard
          omega
        have hcost_ge : (k₀ : ℝ) ≤ prob.setCost Q {ceCenter (idx A)} := by
          rw [prob.setCost_eq_sum]
          calc (k₀ : ℝ) ≤ (Bout.card : ℝ) := by exact_mod_cast hBout_card
            _ = ∑ _r ∈ Bout, (1 : ℝ) := by simp
            _ ≤ ∑ r ∈ Bout, prob.pointShapeDist r {ceCenter (idx A)} :=
                Finset.sum_le_sum fun r hr ↦ by
                  rw [hptDist_singleton]
                  exact hceDist_ge_one _ _ (not_lt.mp (Finset.mem_filter.mp hr).2)
            _ ≤ ∑ r ∈ Q, prob.pointShapeDist r {ceCenter (idx A)} :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Q)
                  (fun r _ _ ↦ prob.pointShapeDist_nonneg r _)
        have hβ_ge4 : (4 : ℝ) / (v : ℝ) ≤ β q := by
          dsimp only [β]
          split_ifs with hex
          · have h2 : 0 ≤ ceDist q (ceCenter (idx hex.choose)) := prob.dist_nonneg _ _
            have h3 : 0 ≤ prob.setCost Q {ceCenter (idx hex.choose)} := prob.setCost_nonneg Q _
            linarith [div_nonneg h2 h3]
          · linarith
        have h4k : (4 : ℝ) / (v : ℝ) * (k₀ : ℝ) = 2 := by
          have hv2 : (v : ℝ) = 2 * (k₀ : ℝ) := by dsimp only [v]; push_cast; ring
          rw [hv2]
          have hk0_ne : (k₀ : ℝ) ≠ 0 := by positivity
          field_simp [hk0_ne]
          norm_num
        calc ceDist q (ceCenter (idx A))
            ≤ 2 := hceDist_le_two _ _
          _ = (4 : ℝ) / (v : ℝ) * (k₀ : ℝ) := h4k.symm
          _ ≤ (4 : ℝ) / (v : ℝ) * prob.setCost Q {ceCenter (idx A)} :=
              mul_le_mul_of_nonneg_left hcost_ge (by positivity)
          _ ≤ β q * prob.setCost Q {ceCenter (idx A)} :=
              mul_le_mul_of_nonneg_right hβ_ge4 (prob.setCost_nonneg Q _)
    rw [prob.totalSensitivity_eq_sum]
    calc ∑ q ∈ Q, prob.sensitivity Q q
        ≤ ∑ q ∈ Q, β q := Finset.sum_le_sum fun q hq ↦ hsens_le q hq
      _ = (Q.card : ℝ) * ((4 : ℝ) / (v : ℝ)) +
            ∑ q ∈ Q, if h : ∃ A : 𝒜, k₀ < (B A).card then
              ceDist q (ceCenter (idx h.choose)) / prob.setCost Q {ceCenter (idx h.choose)}
            else 0 := by
          simp only [β, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 := by
          have hfirst : (Q.card : ℝ) * ((4 : ℝ) / (v : ℝ)) = 4 := by
            rw [hQcard]
            have hv_ne : (v : ℝ) ≠ 0 := by
              have : 0 < v := by change 0 < 2 * k₀; omega
              positivity
            field_simp [hv_ne]
          rw [hfirst]
          by_cases hex : ∃ A : 𝒜, k₀ < (B A).card
          · simp only [dite_eq_left hex, ← Finset.sum_div]
            have hnum : ∑ q ∈ Q, ceDist q (ceCenter (idx hex.choose)) =
                prob.setCost Q {ceCenter (idx hex.choose)} := by
              rw [prob.setCost_eq_sum]
              exact Finset.sum_congr rfl fun q _ ↦ (hptDist_singleton q _).symm
            rw [hnum]
            have hdiv_le : prob.setCost Q {ceCenter (idx hex.choose)} /
                prob.setCost Q {ceCenter (idx hex.choose)} ≤ 1 := by
              by_cases h0 : prob.setCost Q {ceCenter (idx hex.choose)} = 0
              · rw [h0, div_zero]; exact zero_le_one
              · rw [div_self h0]
            linarith
          · simp only [dite_eq_right hex, Finset.sum_const_zero, add_zero]
            norm_num
  have hdim_le : prob.shatteringDim P ≤ m := by
    refine prob.shatteringDim_le P fun w _ A hAP hA2 ↦ ?_
    have hsub : {S : Finset (EuclideanSpace ℝ (Fin 2)) |
        ∃ F ∈ prob.shapes, ∃ r : ℝ, 0 ≤ r ∧ S = A ∩ prob.weightedRange P w F r} ⊆
        (A.powerset : Set (Finset (EuclideanSpace ℝ (Fin 2)))) := by
      rintro S ⟨_, _, _, _, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr Finset.inter_subset_left)
    calc Set.ncard _
        ≤ Set.ncard (A.powerset : Set (Finset (EuclideanSpace ℝ (Fin 2)))) :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = A.powerset.card := Set.ncard_coe_finset _
      _ = 2 ^ A.card := Finset.card_powerset A
      _ ≤ A.card ^ m := h2pow A.card hA2 (le_trans (Finset.card_le_card hAP) (le_of_eq hP_card))
  refine ⟨prob, P, hP_ge2, hts_le, fun S w hcore ↦ ?_⟩
  rcases (prob.isEpsCoreset_iff).mp hcore with ⟨hS_sub, _, hcore_bound⟩
  have hS_gt : k₀ < S.card := by
    by_contra hSle
    push Not at hSle
    let I_S : Finset (Fin v) := Finset.univ.filter (fun i : Fin v ↦ cePoint i.val ∈ S)
    have hIS_card : I_S.card = S.card := by
      have himg : I_S.image (fun i : Fin v ↦ cePoint i.val) = S := by
        ext x
        simp only [I_S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hxS
          have hxP : x ∈ P := hS_sub hxS
          rcases Finset.mem_image.mp hxP with ⟨i, _, rfl⟩
          exact ⟨i, hxS, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (cePoint_injective h))]
    have hIS_le : I_S.card ≤ k₀ := hIS_card ▸ hSle
    obtain ⟨A₁_set, hIS_sub, hA₁_card⟩ :=
      Finset.exists_superset_card_eq hIS_le
        (by rw [Fintype.card_fin]; change k₀ ≤ 2 * k₀; omega)
    have hA₁_mem : A₁_set ∈ 𝒜 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA₁_card⟩
    let A₁ : 𝒜 := ⟨A₁_set, hA₁_mem⟩
    have hcompl_card : k₀ ≤ (Finset.univ \ I_S).card := by
      have hsd := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin v)) I_S
      simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hsd
      change (Finset.univ \ I_S).card + I_S.card = 2 * k₀ at hsd
      omega
    obtain ⟨A₂_set, hA₂_sub, hA₂_card⟩ := Finset.exists_subset_card_eq hcompl_card
    have hA₂_mem : A₂_set ∈ 𝒜 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA₂_card⟩
    let A₂ : 𝒜 := ⟨A₂_set, hA₂_mem⟩
    have hcostP : ∀ A : 𝒜, prob.setCost P {ceCenter (idx A)} = 3 * (k₀ : ℝ) := fun A ↦ by
      rw [prob.setCost_eq_sum]
      dsimp only [P]
      rw [Finset.sum_image (fun a _ b _ h ↦ Fin.ext (cePoint_injective h))]
      have hterm : ∀ i : Fin v,
          prob.pointShapeDist (cePoint i.val) {ceCenter (idx A)} = if i ∈ A.1 then 1 else 2 :=
        fun i ↦ by rw [hptDist_singleton, hceDist_eval]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hf1 : (Finset.univ.filter fun i : Fin v ↦ i ∈ A.1) = A.1 := by
        ext i; simp
      have hf2 : (Finset.univ.filter fun i : Fin v ↦ i ∉ A.1).card = k₀ := by
        have htot : (Finset.univ.filter fun i : Fin v ↦ i ∈ A.1).card +
            (Finset.univ.filter fun i : Fin v ↦ i ∉ A.1).card =
            (Finset.univ : Finset (Fin v)).card := by
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
          congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        rw [hf1, (Finset.mem_powersetCard.mp A.2).2, Finset.card_univ, Fintype.card_fin] at htot
        change k₀ + _ = 2 * k₀ at htot
        omega
      rw [hf1, (Finset.mem_powersetCard.mp A.2).2, hf2]
      ring
    let W : ℝ := ∑ p ∈ S, w p
    have hcostS1 : prob.weightedCost S w {ceCenter (idx A₁)} = W := by
      rw [prob.weightedCost_eq_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases Finset.mem_image.mp (hS_sub hp) with ⟨i, _, rfl⟩
      have hi_mem : i ∈ A₁.1 := hIS_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      rw [hptDist_singleton, hceDist_eval]
      simp [hi_mem]
    have hcostS2 : prob.weightedCost S w {ceCenter (idx A₂)} = 2 * W := by
      rw [prob.weightedCost_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases Finset.mem_image.mp (hS_sub hp) with ⟨i, _, rfl⟩
      have hi_not : i ∉ A₂.1 := fun hi2 ↦
        (Finset.mem_sdiff.mp (hA₂_sub hi2)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      rw [hptDist_singleton, hceDist_eval]
      simp [hi_not]
      ring
    have h1 := hcore_bound {ceCenter (idx A₁)} ⟨A₁, rfl⟩
    have h2 := hcore_bound {ceCenter (idx A₂)} ⟨A₂, rfl⟩
    rw [hcostS1, hcostP A₁, abs_le] at h1
    rw [hcostS2, hcostP A₂, abs_le] at h2
    have hk0_pos_r : (0 : ℝ) < (k₀ : ℝ) := by positivity
    linarith
  have hts_nonneg : 0 ≤ prob.totalSensitivityFn P.card := by
    have h1 : 0 ≤ prob.totalSensitivity P := by
      rw [prob.totalSensitivity_eq_multisetTotalSensitivity]
      exact prob.multisetTotalSensitivity_nonneg P.val
    exact le_trans h1 (prob.totalSensitivity_le_totalSensitivityFn P)
  have hsq_le : (prob.totalSensitivityFn P.card / (1 / 8)) ^ 2 ≤ 1600 := by
    have hdiv : prob.totalSensitivityFn P.card / (1 / 8) ≤ 40 := by linarith
    have hdiv_nn : 0 ≤ prob.totalSensitivityFn P.card / (1 / 8) := by linarith
    nlinarith
  have hdim_le_r : (prob.shatteringDim P : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdim_le
  have hprod_nn :
      0 ≤ (prob.totalSensitivityFn P.card / (1 / 8)) ^ 2 * (prob.shatteringDim P : ℝ) := by
    positivity
  have hC_le : C ≤ max C 0 + 1 := by linarith [le_max_left C 0]
  have hC_nn : 0 ≤ max C 0 + 1 := by linarith [le_max_right C 0]
  have hS_gt_r : (k₀ : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_gt
  calc C * (prob.totalSensitivityFn P.card / (1 / 8)) ^ 2 * (prob.shatteringDim P : ℝ)
      = C * ((prob.totalSensitivityFn P.card / (1 / 8)) ^ 2 * (prob.shatteringDim P : ℝ)) := by
          ring
    _ ≤ (max C 0 + 1) *
          ((prob.totalSensitivityFn P.card / (1 / 8)) ^ 2 * (prob.shatteringDim P : ℝ)) :=
        mul_le_mul_of_nonneg_right hC_le hprod_nn
    _ ≤ (max C 0 + 1) * (1600 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsq_le hdim_le_r (Nat.cast_nonneg _) (by norm_num)) hC_nn
    _ = 1600 * (max C 0 + 1) * (m : ℝ) := by ring
    _ < (k₀ : ℝ) := hk₀_gt
    _ < (S.card : ℝ) := hS_gt_r

end Theorem1Counterexample

end Papers.arxiv_1209_4893
