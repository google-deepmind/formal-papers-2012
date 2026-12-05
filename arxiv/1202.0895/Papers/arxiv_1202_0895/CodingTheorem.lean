module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Photios A. Stavrou, Charalambos D.
   Charalambous, Christos K. Kourtellaris, "Causal Rate Distortion Function on Abstract
   Alphabets: Optimal Reconstruction and Properties", arXiv:1202.0895 (v1),
   https://arxiv.org/abs/1202.0895. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Papers.arxiv_1202_0895.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Lemma 2.10, Neuhoff–Gilbert Causal Lower Bound, and Counterexample to Theorem 2.11

This module formalizes Section 2.2 of Stavrou, Charalambous, and Kourtellaris
(`arXiv:1202.0895v1`):

* **Lemma 2.10** (`helpful_lemma_part1`, `helpful_lemma_part2`): asymptotic typicality of the
  directed information density and normalized distortion for stable sources, and the exponential
  upper bound on the Radon–Nikodym derivative $dP_{0,n} / d\pi_{0,n}$ on the directed-information
  typical set $\mathcal{T}_\epsilon^{(n)}$.
* **Neuhoff–Gilbert Lower Bound** (`neuhoff_gilbert_causal_code_distortion_lower_bound`): the
  causal tree-counting converse (Neuhoff & Gilbert 1982, Theorem 1) showing that any causal
  source code of rate $R$ for an i.i.d. uniform binary source under Hamming distortion incurs
  expected distortion at least $(1 - R / \log 2) / 2$.
* **Disproof of Theorem 2.11** (`uniformBool_hamming_isStableSource`, `sourceCodingTheorem_false`):
  verification that the i.i.d. uniform binary source with bounded Hamming distortion is stable
  (`IsStableSource`), yielding a counterexample to the universal causal source coding claim of
  Theorem 2.11 at $D = 1/4$.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Real Set
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_1202_0895

section HelpfulLemma

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

/-- **Lemma 2.10(1)** (`helpful_lemma`): For a stable source $\{\mu_{0,n}\}$ and any $D > 0$,
$\epsilon > 0$, there exists a sequence of causal channels
$\overrightarrow{q}_{0,n} \in \overrightarrow{\mathcal{Q}}(\mathcal{Y}_{0,n}; \mathcal{X}_{0,n})$
such that $P_{0,n}(\mathcal{T}_\delta^{(n)}) \to 1$ and
$P_{0,n}(\mathcal{D}_\delta^{(n)}) \to 1$ for every $\delta > 0$. -/
theorem helpful_lemma_part1 {μ : ∀ n, Measure (PrefixSpace 𝒳 n)}
    {ρ : ∀ n, DistortionSeq 𝒳 𝒴 n} (hstable : IsStableSource μ ρ)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∃ κ : ∀ n, ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n),
      (∀ n, κ n ∈ CausalChannelSet 𝒳 𝒴 n) ∧
      (∀ δ > 0, Tendsto (fun n => jointMeasure (μ n) (κ n) (dirInfoTypicalSet (μ n) (κ n) δ))
        atTop (nhds 1)) ∧
      (∀ δ > 0, Tendsto (fun n => jointMeasure (μ n) (κ n)
        (distortionTypicalSet (μ n) (κ n) (ρ n) δ)) atTop (nhds 1)) := by
  rcases (isStableSource_def μ ρ).mp hstable D hD ε hε with ⟨κ, hκ, hids, _, _⟩
  exact ⟨κ, hκ, fun δ hδ => ((isInfoDistortionStable_def μ κ ρ).mp hids δ hδ).1,
    fun δ hδ => ((isInfoDistortionStable_def μ κ ρ).mp hids δ hδ).2⟩

/-- **Lemma 2.10(2)** (`helpful_lemma`): On the directed-information typical set
$\mathcal{T}_\epsilon^{(n)}$, the log-likelihood ratio $\log(dP_{0,n}/d\pi_{0,n})(z)$ is bounded
above by $\mathbb{I}_{X^n \to Y^n} + (n+1)\epsilon$, and the Radon–Nikodym derivative satisfies
$(dP_{0,n}/d\pi_{0,n})(z) \le \exp(\mathbb{I}_{X^n \to Y^n} + (n+1)\epsilon)$ (and for $n \ge 1$,
also $\le \exp(n(\mathbb{I}_{X^n \to Y^n} + 3\epsilon))$). -/
theorem helpful_lemma_part2 {n : ℕ} {μ : Measure (PrefixSpace 𝒳 n)}
    {κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)}
    {ε : ℝ} {z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n}
    (hz : z ∈ dirInfoTypicalSet μ κ ε) :
    MeasureTheory.llr (jointMeasure μ κ) (productMeasure μ κ) z ≤
      (causalMutualInfo μ κ).toReal + (n + 1 : ℝ) * ε ∧
    ((jointMeasure μ κ).rnDeriv (productMeasure μ κ) z).toReal ≤
      Real.exp ((causalMutualInfo μ κ).toReal + (n + 1 : ℝ) * ε) ∧
    (1 ≤ n → ((jointMeasure μ κ).rnDeriv (productMeasure μ κ) z).toReal ≤
      Real.exp ((n : ℝ) * ((causalMutualInfo μ κ).toReal + 3 * ε))) := by
  have habs :
      |MeasureTheory.llr (jointMeasure μ κ) (productMeasure μ κ) z / (n + 1 : ℝ) -
        (causalMutualInfo μ κ).toReal / (n + 1 : ℝ)| < ε := (mem_dirInfoTypicalSet_iff).mp hz
  have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg _) habs
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hllr : MeasureTheory.llr (jointMeasure μ κ) (productMeasure μ κ) z ≤
      (causalMutualInfo μ κ).toReal + (n + 1 : ℝ) * ε := by
    have hmul := (div_lt_iff₀ hn1).mp
      ((div_sub_div_same _ _ _).symm.trans_lt (abs_lt.mp habs).2)
    linarith
  have hrn : ((jointMeasure μ κ).rnDeriv (productMeasure μ κ) z).toReal ≤
      Real.exp ((causalMutualInfo μ κ).toReal + (n + 1 : ℝ) * ε) := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg :
        0 ≤ ((jointMeasure μ κ).rnDeriv (productMeasure μ κ) z).toReal) with hr | hr
    · rw [← hr]; exact Real.exp_nonneg _
    · rw [← Real.exp_log hr]
      exact Real.exp_le_exp.mpr (by simpa only [MeasureTheory.llr_def] using hllr)
  refine ⟨hllr, hrn, fun hn => hrn.trans (Real.exp_le_exp.mpr ?_)⟩
  nlinarith [(Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n),
    (ENNReal.toReal_nonneg : 0 ≤ (causalMutualInfo μ κ).toReal)]

end HelpfulLemma

section NeuhoffGilbert

/-- Finite-horizon i.i.d. uniform Bernoulli source measure on `Bool^{n+1}`. -/
noncomputable def uniformBoolPrefixMeasure (n : ℕ) :
    Measure (PrefixSpace (fun _ => Bool) n) :=
  Measure.pi (fun _ : Fin (n + 1) => InformationTheory.uniformBoolMeasure)

theorem uniformBoolPrefixMeasure_def (n : ℕ) :
    uniformBoolPrefixMeasure n =
      Measure.pi (fun _ : Fin (n + 1) => InformationTheory.uniformBoolMeasure) := by
  unfold uniformBoolPrefixMeasure; rfl

instance instIsProbabilityMeasure_uniformBoolPrefixMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformBoolPrefixMeasure n) := by
  rw [uniformBoolPrefixMeasure_def]; infer_instance

/-- Per-step Hamming distortion $\rho_i(x^i, y^i) = \mathbf{1}_{x_i \ne y_i}$ on `Bool`. -/
def hammingDistortionSeq (n : ℕ) :
    DistortionSeq (fun _ => Bool) (fun _ => Bool) n :=
  fun i x y => if x (Fin.last i.val) = y (Fin.last i.val) then 0 else 1

@[simp]
theorem hammingDistortionSeq_apply (n : ℕ) (i : Fin (n + 1))
    (x y : PrefixSpace (fun _ => Bool) i.val) :
    hammingDistortionSeq n i x y = if x (Fin.last i.val) = y (Fin.last i.val) then 0 else 1 := by
  unfold hammingDistortionSeq; rfl

private abbrev BoolPrefix (n : ℕ) := PrefixSpace (fun _ => Bool) n

private theorem uniformBoolPrefixMeasure_singleton (n : ℕ) (x : BoolPrefix n) :
    uniformBoolPrefixMeasure n {x} = ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
  rw [uniformBoolPrefixMeasure_def, Measure.pi_singleton]
  simp [InformationTheory.uniformBoolMeasure_singleton]

private theorem integral_uniformBoolPrefixMeasure (n : ℕ) (f : BoolPrefix n → ℝ) :
    ∫ x, f x ∂(uniformBoolPrefixMeasure n) = (1 / 2 : ℝ) ^ (n + 1) * ∑ x : BoolPrefix n, f x := by
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Measure.real, uniformBoolPrefixMeasure_singleton, smul_eq_mul]; simp [ENNReal.toReal_pow]

private theorem avgDistortion_hammingDistortionSeq (n : ℕ) (x y : BoolPrefix n) :
    avgDistortion (hammingDistortionSeq n) x y =
      (∑ i : Fin (n + 1), if x i = y i then (0 : ℝ) else 1) / (n + 1 : ℝ) := by
  rw [avgDistortion_def, totalDistortion_def]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [hammingDistortionSeq_apply, prefixTrunc_apply, prefixTrunc_apply]; rfl

private def pastOf {m : ℕ} (i : Fin (m + 1)) (x : BoolPrefix m) :
    PastSpace (fun _ => Bool) i.val :=
  fun k => x ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩

private theorem pastOf_update {m : ℕ} (i : Fin (m + 1)) (x : BoolPrefix m) (b : Bool) :
    pastOf i (Function.update x i b) = pastOf i x :=
  funext fun k => by
    simp [pastOf, Function.update_of_ne
      (fun h => Nat.ne_of_lt k.isLt (congrArg Fin.val h) : (⟨k.val, _⟩ : Fin (m + 1)) ≠ i)]

private def extendPast {n : ℕ} (i : Fin (n + 1))
    (u : PastSpace (fun _ => Bool) i.val) (b : Bool) : BoolPrefix n :=
  fun k => if hk : k.val < i.val then u ⟨k.val, hk⟩ else if k.val = i.val then b else false

private theorem prefixTrunc_eq_extendPast {n : ℕ} (i : Fin (n + 1)) (x : BoolPrefix n) :
    prefixTrunc (Nat.le_of_lt_succ i.isLt) x =
      prefixTrunc (Nat.le_of_lt_succ i.isLt) (extendPast i (pastOf i x) (x i)) := by
  funext j; simp only [prefixTrunc_apply, extendPast, pastOf]
  split_ifs with h1 h2 <;> [rfl; (congr 1; exact Fin.ext h2); omega]

private def nodeOut {n M : ℕ} (c : CausalCode (fun _ => Bool) (fun _ => Bool) n M)
    (i : Fin (n + 1)) (u : PastSpace (fun _ => Bool) i.val) (b : Bool) : Bool :=
  c.reproduction (extendPast i u b) i

private theorem reproduction_eq_nodeOut {n M : ℕ}
    (c : CausalCode (fun _ => Bool) (fun _ => Bool) n M) (x : BoolPrefix n) (i : Fin (n + 1)) :
    c.reproduction x i = nodeOut c i (pastOf i x) (x i) := by
  simp only [nodeOut, CausalCode.reproduction_apply]
  exact (isCausalCoder_def n _).mp c.causal i x (extendPast i (pastOf i x) (x i))
    (prefixTrunc_eq_extendPast i x)

private def bitInfo {n M : ℕ} (c : CausalCode (fun _ => Bool) (fun _ => Bool) n M)
    (i : Fin (n + 1)) (u : PastSpace (fun _ => Bool) i.val) : ℝ :=
  if nodeOut c i u false = nodeOut c i u true then 0 else 1

private noncomputable def branchFactor {n M : ℕ}
    (c : CausalCode (fun _ => Bool) (fun _ => Bool) n M)
    (i : Fin (n + 1)) (u : PastSpace (fun _ => Bool) i.val) : ℝ :=
  if nodeOut c i u false = nodeOut c i u true then 1 else 2

private theorem branchFactor_div_two_eq_exp {n M : ℕ}
    (c : CausalCode (fun _ => Bool) (fun _ => Bool) n M)
    (i : Fin (n + 1)) (u : PastSpace (fun _ => Bool) i.val) :
    branchFactor c i u / 2 = (1 / 2 : ℝ) * Real.exp (Real.log 2 * bitInfo c i u) := by
  unfold branchFactor bitInfo
  split_ifs <;> [simp; (rw [mul_one, Real.exp_log (by norm_num)]; ring)]

private theorem sum_nodeOut_fiber_le {n M : ℕ}
    (c : CausalCode (fun _ => Bool) (fun _ => Bool) n M)
    (i : Fin (n + 1)) (u : PastSpace (fun _ => Bool) i.val) (y : Bool) :
    (∑ b : Bool, if nodeOut c i u b = y then branchFactor c i u / 2 else 0) ≤ 1 := by
  unfold branchFactor; rw [Fintype.sum_bool]
  cases y <;> cases h0 : nodeOut c i u false <;> cases h1 : nodeOut c i u true <;> simp <;> norm_num

private theorem one_sub_bitInfo_le_sum_mismatch {n M : ℕ}
    (c : CausalCode (fun _ => Bool) (fun _ => Bool) n M)
    (i : Fin (n + 1)) (u : PastSpace (fun _ => Bool) i.val) :
    1 - bitInfo c i u ≤ ∑ b : Bool, if b = nodeOut c i u b then (0 : ℝ) else 1 := by
  unfold bitInfo; rw [Fintype.sum_bool]
  cases h0 : nodeOut c i u false <;> cases h1 : nodeOut c i u true <;> simp

private def prefixSnocEquiv (m : ℕ) : (BoolPrefix m × Bool) ≃ BoolPrefix (m + 1) where
  toFun := snocPrefix
  invFun x := (prefixPrev x, x (Fin.last (m + 1)))
  left_inv p := by ext k <;> simp
  right_inv x := by funext k; refine Fin.lastCases ?_ ?_ k <;> simp

private def reprodPrefix {n M : ℕ} (c : CausalCode (fun _ => Bool) (fun _ => Bool) n M)
    {m : ℕ} (hm : m ≤ n) (x : BoolPrefix m) : BoolPrefix m :=
  fun i => nodeOut c ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hm)⟩
    (pastOf i x) (x i)

private noncomputable def prefixWeight {n M : ℕ}
    (c : CausalCode (fun _ => Bool) (fun _ => Bool) n M)
    {m : ℕ} (hm : m ≤ n) (x : BoolPrefix m) : ℝ :=
  ∏ i : Fin (m + 1),
    branchFactor c ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hm)⟩
      (pastOf i x) / 2

private theorem reprodPrefix_snocPrefix {n M : ℕ}
    (c : CausalCode (fun _ => Bool) (fun _ => Bool) n M)
    {m : ℕ} (hm : m + 1 ≤ n) (x' : BoolPrefix m) (b : Bool) :
    reprodPrefix c hm (snocPrefix (x', b)) =
      snocPrefix (reprodPrefix c (Nat.le_of_succ_le hm) x',
        nodeOut c ⟨m + 1, Nat.lt_succ_of_le hm⟩ x' b) := by
  funext k; refine Fin.lastCases ?_ ?_ k
  · simp only [reprodPrefix, snocPrefix_apply_last, Fin.val_last]
    congr 1; funext j; exact snocPrefix_apply_castSucc (x', b) j
  · intro j; simp only [reprodPrefix, snocPrefix_apply_castSucc, Fin.val_castSucc]
    congr 1; funext l; exact snocPrefix_apply_castSucc (x', b) ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩

private theorem prefixWeight_snocPrefix {n M : ℕ}
    (c : CausalCode (fun _ => Bool) (fun _ => Bool) n M)
    {m : ℕ} (hm : m + 1 ≤ n) (x' : BoolPrefix m) (b : Bool) :
    prefixWeight c hm (snocPrefix (x', b)) =
      prefixWeight c (Nat.le_of_succ_le hm) x' *
        (branchFactor c ⟨m + 1, Nat.lt_succ_of_le hm⟩ x' / 2) := by
  unfold prefixWeight; rw [Fin.prod_univ_castSucc]; congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Fin.val_castSucc]; congr 2; funext l
    exact snocPrefix_apply_castSucc (x', b) ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩
  · simp only [Fin.val_last]; congr 2; funext j; exact snocPrefix_apply_castSucc (x', b) j

private theorem sum_prefixWeight_fiber_le {n M : ℕ}
    (c : CausalCode (fun _ => Bool) (fun _ => Bool) n M) :
    ∀ {m : ℕ} (hm : m ≤ n) (y : BoolPrefix m),
      (∑ x : BoolPrefix m, if reprodPrefix c hm x = y then prefixWeight c hm x else 0) ≤ 1
  | 0, hm, y => by
      let u0 : PastSpace (fun _ => Bool) 0 := fun k => Fin.elim0 k
      let i0 : Fin (n + 1) := ⟨0, Nat.lt_succ_of_le hm⟩
      let e : Bool ≃ BoolPrefix 0 := ⟨fun b _ => b, fun x => x 0, fun _ => rfl,
        fun x => funext fun k => by rcases Fin.eq_zero k with rfl; rfl⟩
      rw [← Equiv.sum_comp e]
      have hsub : ∀ b : Bool,
          (if reprodPrefix c hm (e b) = y then prefixWeight c hm (e b) else 0) =
            if nodeOut c i0 u0 b = y 0 then branchFactor c i0 u0 / 2 else 0 := by
        intro b
        have hpast : pastOf (0 : Fin 1) (e b) = u0 := funext fun k => Fin.elim0 k
        have heq : reprodPrefix c hm (e b) = y ↔ nodeOut c i0 u0 b = y 0 :=
          ⟨fun h => by have h0 := congrFun h 0; dsimp only [reprodPrefix] at h0; rwa [hpast] at h0,
           fun h => funext fun k => by
             rcases Fin.eq_zero k with rfl; dsimp only [reprodPrefix]; rwa [hpast]⟩
        have hw : prefixWeight c hm (e b) = branchFactor c i0 u0 / 2 := by
          unfold prefixWeight; rw [Fin.prod_univ_one]; congr 2
        split_ifs with h1 h2 h2 <;>
          [exact hw; exact absurd (heq.mp h1) h2; exact absurd (heq.mpr h2) h1; rfl]
      simp_rw [hsub]; exact sum_nodeOut_fiber_le c i0 u0 (y 0)
  | m + 1, hm, y => by
      let idx : Fin (n + 1) := ⟨m + 1, Nat.lt_succ_of_le hm⟩
      rw [← Equiv.sum_comp (prefixSnocEquiv m), Fintype.sum_prod_type]
      have hy : y = snocPrefix (prefixPrev y, y (Fin.last (m + 1))) :=
        ((prefixSnocEquiv m).right_inv y).symm
      have hterm : ∀ (x' : BoolPrefix m) (b : Bool),
          (if reprodPrefix c hm (snocPrefix (x', b)) = y then
              prefixWeight c hm (snocPrefix (x', b)) else 0) =
            (if reprodPrefix c (Nat.le_of_succ_le hm) x' = prefixPrev y then
              prefixWeight c (Nat.le_of_succ_le hm) x' else 0) *
            (if nodeOut c idx x' b = y (Fin.last (m + 1)) then
              branchFactor c idx x' / 2 else 0) := by
        intro x' b
        have hcond : reprodPrefix c hm (snocPrefix (x', b)) = y ↔
            reprodPrefix c (Nat.le_of_succ_le hm) x' = prefixPrev y ∧
              nodeOut c idx x' b = y (Fin.last (m + 1)) := by
          rw [reprodPrefix_snocPrefix]; conv_lhs => rw [hy]
          exact (prefixSnocEquiv m).injective.eq_iff.trans (Iff.of_eq (Prod.mk.injEq _ _ _ _))
        split_ifs with h0 h1 h2 h2 h1 h2 h2 <;>
          [exact prefixWeight_snocPrefix c hm x' b; exact absurd (hcond.mp h0).2 h2;
           exact absurd (hcond.mp h0).1 h1; exact absurd (hcond.mp h0).1 h1;
           exact absurd (hcond.mpr ⟨h1, h2⟩) h0; ring; ring; ring]
      let w' : BoolPrefix m → ℝ := fun x' =>
        if reprodPrefix c (Nat.le_of_succ_le hm) x' = prefixPrev y then
          prefixWeight c (Nat.le_of_succ_le hm) x' else 0
      calc
        ∑ x' : BoolPrefix m, ∑ b : Bool,
            (if reprodPrefix c hm (snocPrefix (x', b)) = y then
              prefixWeight c hm (snocPrefix (x', b)) else 0)
          = ∑ x' : BoolPrefix m, w' x' *
              ∑ b : Bool, (if nodeOut c idx x' b = y (Fin.last (m + 1)) then
                branchFactor c idx x' / 2 else 0) :=
            Finset.sum_congr rfl fun x' _ => by simp_rw [hterm]; exact (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ x' : BoolPrefix m, w' x' * 1 :=
            Finset.sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left
              (sum_nodeOut_fiber_le c idx x' (y (Fin.last (m + 1)))) (by
                dsimp only [w']; split_ifs
                · exact Finset.prod_nonneg fun _ _ => by unfold branchFactor; split_ifs <;> norm_num
                · exact le_rfl)
        _ ≤ 1 := by
            simpa only [mul_one] using
              sum_prefixWeight_fiber_le c (Nat.le_of_succ_le hm) (prefixPrev y)

private theorem sum_prefixWeight_le_card {n M : ℕ}
    (c : CausalCode (fun _ => Bool) (fun _ => Bool) n M) :
    (∑ x : BoolPrefix n, prefixWeight c (le_refl n) x) ≤ (M : ℝ) := by
  let S := Finset.univ.image c.reproduction
  have hpart : ∀ x : BoolPrefix n, prefixWeight c (le_refl n) x =
      ∑ y ∈ S, if reprodPrefix c (le_refl n) x = y then prefixWeight c (le_refl n) x else 0 := by
    intro x
    rw [show reprodPrefix c (le_refl n) x = c.reproduction x from
      funext fun i => (reproduction_eq_nodeOut c x i).symm, Finset.sum_eq_single (c.reproduction x)]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro hnot; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ x)) hnot
  calc
    (∑ x : BoolPrefix n, prefixWeight c (le_refl n) x)
      = ∑ y ∈ S, ∑ x : BoolPrefix n,
          if reprodPrefix c (le_refl n) x = y then prefixWeight c (le_refl n) x else 0 :=
        (Finset.sum_congr rfl fun x _ => hpart x).trans Finset.sum_comm
    _ ≤ ∑ _y ∈ S, (1 : ℝ) := Finset.sum_le_sum fun y _ => sum_prefixWeight_fiber_le c (le_refl n) y
    _ = (S.card : ℝ) := by simp
    _ ≤ (M : ℝ) := by
        have hsub : S ⊆
            Finset.univ.image (fun m : Fin M => fun i : Fin (n + 1) => c.decode i m) := by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
          exact Finset.mem_image.mpr ⟨c.encode x, Finset.mem_univ _,
            funext fun i => (CausalCode.reproduction_apply c x i).symm⟩
        exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans
          (Finset.card_image_le.trans (by simp)))

private theorem sum_update_bool_eq {n : ℕ} (i : Fin (n + 1)) (g : BoolPrefix n → ℝ) :
    (∑ x : BoolPrefix n, (g (Function.update x i false) + g (Function.update x i true))) =
      2 * ∑ x : BoolPrefix n, g x := by
  have hflip_inv : Function.Involutive (fun x : BoolPrefix n => Function.update x i (!x i)) :=
    fun x => by simp [Function.update_self]
  let flip : BoolPrefix n ≃ BoolPrefix n :=
    ⟨fun x => Function.update x i (!x i), fun x => Function.update x i (!x i),
      hflip_inv, hflip_inv⟩
  have hflip_apply : ∀ y : BoolPrefix n, flip y = Function.update y i (!y i) := fun _ => rfl
  have hpt : ∀ x : BoolPrefix n,
      g (Function.update x i false) + g (Function.update x i true) = g x + g (flip x) := by
    intro x; cases hx : x i
    · rw [(by rw [← hx]; exact Function.update_eq_self i x : Function.update x i false = x),
        (by rw [hflip_apply, hx]; rfl : flip x = Function.update x i true)]
    · rw [(by rw [← hx]; exact Function.update_eq_self i x : Function.update x i true = x),
        (by rw [hflip_apply, hx]; rfl : flip x = Function.update x i false), add_comm]
  simp_rw [hpt, Finset.sum_add_distrib, Equiv.sum_comp flip]; ring

private theorem sum_coord_mismatch_ge {n M : ℕ}
    (c : CausalCode (fun _ => Bool) (fun _ => Bool) n M) (i : Fin (n + 1)) :
    (2 : ℝ) ^ (n + 1) - (∑ x : BoolPrefix n, bitInfo c i (pastOf i x)) ≤
      2 * ∑ x : BoolPrefix n, if x i = nodeOut c i (pastOf i x) (x i) then (0 : ℝ) else 1 := by
  let g : BoolPrefix n → ℝ := fun x => if x i = nodeOut c i (pastOf i x) (x i) then 0 else 1
  have hsum_le : ∑ x : BoolPrefix n, (1 - bitInfo c i (pastOf i x)) ≤
      2 * ∑ x : BoolPrefix n, g x := by
    rw [← sum_update_bool_eq i g]; refine Finset.sum_le_sum fun x _ => ?_
    have hstep := one_sub_bitInfo_le_sum_mismatch c i (pastOf i x); rw [Fintype.sum_bool] at hstep
    simp only [g, Function.update_self, pastOf_update] at hstep ⊢; linarith
  have hcard : (∑ _x : BoolPrefix n, (1 : ℝ)) = (2 : ℝ) ^ (n + 1) := by simp [Fintype.card_pi]
  rwa [Finset.sum_sub_distrib, hcard] at hsum_le

/-- **Neuhoff–Gilbert Causal Source Coding Lower Bound** (Neuhoff & Gilbert 1982, Theorem 1):
For an i.i.d. uniform binary source on `Bool^{n+1}` under Hamming distortion, any causal code
with $M \le \exp((n+1)R)$ incurs expected normalized distortion at least
$(1 - R / \log 2) / 2$. -/
theorem neuhoff_gilbert_causal_code_distortion_lower_bound {n M : ℕ}
    (c : CausalCode (fun _ => Bool) (fun _ => Bool) n M)
    {R : ℝ} (hMR : (M : ℝ) ≤ Real.exp ((n + 1 : ℝ) * R)) :
    (1 - R / Real.log 2) / 2 ≤
      ∫ x, avgDistortion (hammingDistortionSeq n) x (c.reproduction x)
        ∂(uniformBoolPrefixMeasure n) := by
  let S : BoolPrefix n → ℝ := fun x => ∑ i : Fin (n + 1), bitInfo c i (pastOf i x)
  let avgP : ℝ := ((1 / 2 : ℝ) ^ (n + 1) * ∑ x : BoolPrefix n, S x) / (n + 1 : ℝ)
  have hw_eq : ∀ x : BoolPrefix n,
      prefixWeight c (le_refl n) x = ((1 / 2 : ℝ) ^ (n + 1)) * Real.exp (Real.log 2 * S x) := by
    intro x; unfold prefixWeight
    simp_rw [branchFactor_div_two_eq_exp, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_fin, ← Real.exp_sum, ← Finset.mul_sum]; rfl
  have hsum_w : (∑ _x : BoolPrefix n, ((1 / 2 : ℝ) ^ (n + 1))) = 1 := by simp [Fintype.card_pi]
  have hjensen := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := fun _ : BoolPrefix n => (1 / 2 : ℝ) ^ (n + 1)) (p := fun x => Real.log 2 * S x)
    (fun _ _ => by positivity) hsum_w (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen
  have hexp_le : Real.exp (Real.log 2 * ((1 / 2 : ℝ) ^ (n + 1) * ∑ x, S x)) ≤
      Real.exp ((n + 1 : ℝ) * R) := by
    have hleft : ∑ x : BoolPrefix n, (1 / 2 : ℝ) ^ (n + 1) * (Real.log 2 * S x) =
        Real.log 2 * ((1 / 2 : ℝ) ^ (n + 1) * ∑ x, S x) := by
      simp_rw [← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ (n + 1)) (Real.log 2), mul_assoc,
        ← Finset.mul_sum]
    have hright : ∑ x : BoolPrefix n, (1 / 2 : ℝ) ^ (n + 1) * Real.exp (Real.log 2 * S x) =
        ∑ x : BoolPrefix n, prefixWeight c (le_refl n) x :=
      Finset.sum_congr rfl fun x _ => (hw_eq x).symm
    rw [hleft, hright] at hjensen; exact hjensen.trans ((sum_prefixWeight_le_card c).trans hMR)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have havgP : avgP ≤ R / Real.log 2 := by
    have hlin := Real.exp_le_exp.mp hexp_le; dsimp only [avgP]
    rw [div_le_div_iff₀ hn1 hlog2]; nlinarith
  let totMis : ℝ := ∑ i : Fin (n + 1), ∑ x : BoolPrefix n,
    if x i = nodeOut c i (pastOf i x) (x i) then (0 : ℝ) else 1
  have hdist_eq : ∫ x, avgDistortion (hammingDistortionSeq n) x (c.reproduction x)
        ∂(uniformBoolPrefixMeasure n) = ((1 / 2 : ℝ) ^ (n + 1) * totMis) / (n + 1 : ℝ) := by
    rw [integral_uniformBoolPrefixMeasure]
    simp_rw [avgDistortion_hammingDistortionSeq, reproduction_eq_nodeOut c]
    rw [← Finset.sum_div, Finset.sum_comm]; dsimp only [totMis]; ring
  have hsum_dist : (n + 1 : ℝ) * (1 - avgP) ≤ 2 * ((1 / 2 : ℝ) ^ (n + 1) * totMis) := by
    have hcoord := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => sum_coord_mismatch_ge c i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_add_one, ← Finset.mul_sum] at hcoord
    have hpow : (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    have hswap : ∑ i : Fin (n + 1), ∑ x : BoolPrefix n, bitInfo c i (pastOf i x) =
        ∑ x : BoolPrefix n, S x := Finset.sum_comm
    dsimp only [avgP]; rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hn1), ← hswap]
    have hscaled := mul_le_mul_of_nonneg_left hcoord
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1))
    have hpow' : (1 / 2 : ℝ) ^ (n + 1) * ((n + 1 : ℝ) * (2 : ℝ) ^ (n + 1)) = (n + 1 : ℝ) := by
      linear_combination (n + 1 : ℝ) * hpow
    linarith [hscaled, hpow']
  rw [hdist_eq, le_div_iff₀ hn1]; nlinarith

end NeuhoffGilbert

section StabilityOfUniformBoolSource

private theorem ite_of_ne {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp => absurd hp h

private theorem measure_finset_eq_sum {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) (t : Finset α) : μ (t : Set α) = ∑ x ∈ t, μ {x} := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.coe_insert, Set.insert_eq,
        measure_union (Set.disjoint_singleton_left.mpr (by simpa using ha))
          (Finset.measurableSet s), Finset.sum_insert ha, ih]

private theorem instIsProbabilityMeasure_jointMeasure {n : ℕ}
    (μ : Measure (BoolPrefix n)) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel (BoolPrefix n) (BoolPrefix n)) [IsMarkovKernel κ] :
    IsProbabilityMeasure (jointMeasure μ κ) := by rw [jointMeasure_def]; infer_instance

private theorem instIsProbabilityMeasure_productMeasure {n : ℕ}
    (μ : Measure (BoolPrefix n)) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel (BoolPrefix n) (BoolPrefix n)) [IsMarkovKernel κ] :
    IsProbabilityMeasure (productMeasure μ κ) := by
  have : IsProbabilityMeasure (marginalMeasure μ κ) := by rw [marginalMeasure_def]; infer_instance
  rw [productMeasure_def]; infer_instance

private noncomputable def bscMeasure (p : ℝ) (b : Bool) : Measure Bool :=
  ENNReal.ofReal (1 - p) • Measure.dirac b + ENNReal.ofReal p • Measure.dirac (!b)

private noncomputable def bscKernel (p : ℝ) : ProbabilityTheory.Kernel Bool Bool where
  toFun := bscMeasure p
  measurable' := measurable_of_finite _

private theorem bscKernel_apply_singleton (p : ℝ) (a b : Bool) :
    bscKernel p a {b} = if a = b then ENNReal.ofReal (1 - p) else ENNReal.ofReal p := by
  change (ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac (!a)) {b} = _
  cases a <;> cases b <;> simp

private theorem instIsMarkovKernel_bscKernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsMarkovKernel (bscKernel p) where
  isProbabilityMeasure b := by
    refine ⟨?_⟩; have huniv : (Set.univ : Set Bool) = {false} ∪ {true} := by ext x; cases x <;> simp
    rw [huniv, measure_union (by simp) (measurableSet_singleton true),
      bscKernel_apply_singleton, bscKernel_apply_singleton]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    · rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]
    · rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

private theorem bscKernel_comp_uniformBoolMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bscKernel p) ∘ₘ InformationTheory.uniformBoolMeasure =
      InformationTheory.uniformBoolMeasure := by
  have := instIsMarkovKernel_bscKernel hp0 hp1; refine Measure.ext_of_singleton fun y => ?_
  rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _),
    lintegral_fintype, Fintype.sum_bool]
  simp only [InformationTheory.uniformBoolMeasure_singleton, bscKernel_apply_singleton]
  cases y <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  · rw [← add_mul, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel,
      ENNReal.ofReal_one, one_mul]
  · rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel,
      ENNReal.ofReal_one, one_mul]

private noncomputable def bscCausalKernelSeq (p : ℝ) (n : ℕ) :
    CausalKernelSeq (fun _ => Bool) (fun _ => Bool) n :=
  fun i => (bscKernel p).comap
    (fun z : PastSpace (fun _ => Bool) i.val × BoolPrefix i.val => z.2 (Fin.last i.val))
    Measurable.of_discrete

private theorem instIsMarkovKernel_bscCausalKernelSeq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) (i : Fin (n + 1)) : IsMarkovKernel (bscCausalKernelSeq p n i) := by
  have := instIsMarkovKernel_bscKernel hp0 hp1; exact Kernel.IsMarkovKernel.comap _ _

private noncomputable def bscCausalChannel (p : ℝ) (n : ℕ) :
    ProbabilityTheory.Kernel (BoolPrefix n) (BoolPrefix n) :=
  causalConvolve (bscCausalKernelSeq p n)

private theorem bscCausalChannel_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    bscCausalChannel p n ∈ CausalChannelSet (fun _ => Bool) (fun _ => Bool) n := by
  have := instIsMarkovKernel_bscCausalKernelSeq hp0 hp1 n
  exact causalConvolve_mem_causalChannelSet (bscCausalKernelSeq p n)

private theorem instIsMarkovKernel_bscCausalChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) : IsMarkovKernel (bscCausalChannel p n) :=
  isMarkovKernel_of_mem_causalChannelSet (bscCausalChannel_mem hp0 hp1 n)

private noncomputable abbrev bscJoint (p : ℝ) (n : ℕ) : Measure (BoolPrefix n × BoolPrefix n) :=
  jointMeasure (uniformBoolPrefixMeasure n) (bscCausalChannel p n)

private theorem instIsProbabilityMeasure_bscJoint {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    IsProbabilityMeasure (bscJoint p n) := by
  have := instIsMarkovKernel_bscCausalChannel hp0 hp1 n
  exact instIsProbabilityMeasure_jointMeasure (uniformBoolPrefixMeasure n) (bscCausalChannel p n)

private theorem causalConvolveAux_bsc_apply {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ∀ {m : ℕ} (hm : m ≤ n) (x : BoolPrefix m),
      causalConvolveAux (bscCausalKernelSeq p n) m hm x =
        Measure.pi (fun i : Fin (m + 1) => bscKernel p (x i))
  | 0, hm, x => by
      have := instIsMarkovKernel_bscKernel hp0 hp1
      have := instIsMarkovKernel_bscCausalKernelSeq hp0 hp1 n
      refine Measure.ext_of_singleton fun y => ?_
      rw [causalConvolveAux_zero, Kernel.map_apply _ (by fun_prop),
        Measure.map_apply (by fun_prop) (measurableSet_singleton y),
        Kernel.comap_apply, Measure.pi_singleton, Fin.prod_univ_one]
      have hpre : ((fun y₀ : Bool => fun k : Fin 1 => (Fin.eq_zero k) ▸ y₀) ⁻¹' {y}) = {y 0} := by
        ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h => congrFun h 0,
          fun h => funext fun k => by rcases Fin.eq_zero k with rfl; exact h⟩
      rw [hpre]; rfl
  | m + 1, hm, x => by
      have := instIsMarkovKernel_bscKernel hp0 hp1
      have := instIsMarkovKernel_bscCausalKernelSeq hp0 hp1 n
      refine Measure.ext_of_singleton fun y => ?_
      rw [causalConvolveAux_succ, Kernel.map_apply _ (measurable_snocPrefix (𝒴 := fun _ => Bool)),
        Measure.map_apply (measurable_snocPrefix (𝒴 := fun _ => Bool)) (measurableSet_singleton y),
        Kernel.compProd_apply
          ((measurable_snocPrefix (𝒴 := fun _ => Bool)) (measurableSet_singleton y)),
        lintegral_fintype, Measure.pi_singleton, Fin.prod_univ_castSucc, Kernel.comap_apply,
        causalConvolveAux_bsc_apply hp0 hp1 n (Nat.le_of_succ_le hm)]
      have hpre : snocPrefix (𝒴 := fun _ => Bool) ⁻¹' {y} =
          {(prefixPrev y, y (Fin.last (m + 1)))} := by
        ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h => by subst h; ext k <;> simp,
          fun h => by rw [h]; exact (prefixSnocEquiv m).right_inv y⟩
      rw [hpre, Finset.sum_eq_single (prefixPrev y)]
      · have hslice : Prod.mk (prefixPrev y) ⁻¹'
            ({(prefixPrev y, y (Fin.last (m + 1)))} : Set (BoolPrefix m × Bool)) =
            {y (Fin.last (m + 1))} := by ext z; simp
        simp only [hslice, bscCausalKernelSeq, Kernel.comap_apply, Measure.pi_singleton,
          prefixPrev_apply]; rw [mul_comm]
      · intro y' _ hy'
        have hslice : Prod.mk y' ⁻¹'
            ({(prefixPrev y, y (Fin.last (m + 1)))} : Set (BoolPrefix m × Bool)) = ∅ := by
          ext z; simp [hy']
        rw [hslice, measure_empty, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot

private theorem bscCausalChannel_apply {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (x : BoolPrefix n) :
    bscCausalChannel p n x = Measure.pi (fun i : Fin (n + 1) => bscKernel p (x i)) := by
  rw [bscCausalChannel, causalConvolve_def]
  exact causalConvolveAux_bsc_apply hp0 hp1 n (le_refl n) x

private theorem jointMeasure_bsc_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (x y : BoolPrefix n) :
    bscJoint p n {(x, y)} =
      ∏ i : Fin (n + 1),
        (InformationTheory.uniformBoolMeasure {x i} * bscKernel p (x i) {y i}) := by
  have := instIsMarkovKernel_bscKernel hp0 hp1
  have := instIsMarkovKernel_bscCausalChannel hp0 hp1 n
  rw [bscJoint, jointMeasure_def, Measure.compProd_apply (measurableSet_singleton (x, y)),
    lintegral_fintype, Finset.sum_eq_single x]
  · rw [show (Prod.mk x ⁻¹' ({(x, y)} : Set (BoolPrefix n × BoolPrefix n))) = {y} by ext b; simp,
      bscCausalChannel_apply hp0 hp1 n x, Measure.pi_singleton,
      uniformBoolPrefixMeasure_def, Measure.pi_singleton, mul_comm, Finset.prod_mul_distrib]
  · intro x' _ hx'
    rw [show (Prod.mk x' ⁻¹' ({(x, y)} : Set (BoolPrefix n × BoolPrefix n))) = ∅ by
          ext b; simp [hx'],
      measure_empty, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ x) hnot

private theorem marginalMeasure_bsc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    marginalMeasure (uniformBoolPrefixMeasure n) (bscCausalChannel p n) =
      uniformBoolPrefixMeasure n := by
  have := instIsMarkovKernel_bscKernel hp0 hp1
  have := instIsMarkovKernel_bscCausalChannel hp0 hp1 n
  refine Measure.ext_of_singleton fun y => ?_
  have hsum : (∑ x : BoolPrefix n, bscCausalChannel p n x {y} * uniformBoolPrefixMeasure n {x}) =
      ∑ x : BoolPrefix n, ∏ i : Fin (n + 1),
        (InformationTheory.uniformBoolMeasure {x i} * bscKernel p (x i) {y i}) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [bscCausalChannel_apply hp0 hp1 n x, Measure.pi_singleton,
      uniformBoolPrefixMeasure_def, Measure.pi_singleton, mul_comm, Finset.prod_mul_distrib]
  rw [marginalMeasure_def, Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _),
    lintegral_fintype, hsum,
    (Fintype.prod_sum (fun i (a : Bool) =>
      InformationTheory.uniformBoolMeasure {a} * bscKernel p a {y i})).symm,
    uniformBoolPrefixMeasure_def, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hcomp := congrArg (fun m : Measure Bool => m {y i})
    (bscKernel_comp_uniformBoolMeasure hp0 hp1)
  rw [Measure.bind_apply (measurableSet_singleton (y i)) (Kernel.aemeasurable _),
    lintegral_fintype] at hcomp; simpa only [mul_comm] using hcomp

private theorem productMeasure_bsc_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (x y : BoolPrefix n) :
    productMeasure (uniformBoolPrefixMeasure n) (bscCausalChannel p n) {(x, y)} =
      ∏ i : Fin (n + 1),
        (InformationTheory.uniformBoolMeasure {x i} *
          InformationTheory.uniformBoolMeasure {y i}) := by
  rw [productMeasure_def, marginalMeasure_bsc hp0 hp1 n, ← Set.singleton_prod_singleton,
    Measure.prod_prod, uniformBoolPrefixMeasure_def, Measure.pi_singleton, Measure.pi_singleton,
    Finset.prod_mul_distrib]

private theorem productMeasure_bsc_ne_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (w : BoolPrefix n × BoolPrefix n) :
    productMeasure (uniformBoolPrefixMeasure n) (bscCausalChannel p n) {w} ≠ 0 := by
  rw [productMeasure_bsc_singleton hp0 hp1 n w.1 w.2]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => by
    simp [InformationTheory.uniformBoolMeasure_singleton]

private noncomputable def bscPairWeight (p : ℝ) (a b : Bool) : ℝ :=
  if a = b then (1 / 2 : ℝ) * (1 - p) else (1 / 2 : ℝ) * p

private theorem sum_bscPairWeight (p : ℝ) : (∑ a : Bool, ∑ b : Bool, bscPairWeight p a b) = 1 := by
  unfold bscPairWeight; rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; simp; ring

private theorem sum_prod_pair_weights (n : ℕ) (w : Fin (n + 1) → Bool → Bool → ℝ) :
    (∑ z : BoolPrefix n × BoolPrefix n, ∏ k : Fin (n + 1), w k (z.1 k) (z.2 k)) =
      ∏ k : Fin (n + 1), ∑ a : Bool, ∑ b : Bool, w k a b := by
  rw [← Equiv.sum_comp
    (Equiv.arrowProdEquivProdArrow (Fin (n + 1)) (fun _ => Bool) (fun _ => Bool))]
  change (∑ i : Fin (n + 1) → Bool × Bool, ∏ k : Fin (n + 1), w k (i k).1 (i k).2) = _
  rw [(Fintype.prod_sum (fun k (p : Bool × Bool) => w k p.1 p.2)).symm]
  exact Finset.prod_congr rfl fun k _ => Fintype.sum_prod_type _

private theorem jointMeasure_bsc_real_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (x y : BoolPrefix n) :
    (bscJoint p n).real {(x, y)} = ∏ i : Fin (n + 1), bscPairWeight p (x i) (y i) := by
  rw [Measure.real, jointMeasure_bsc_singleton hp0 hp1 n x y, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul, InformationTheory.uniformBoolMeasure_singleton, bscKernel_apply_singleton]
  unfold bscPairWeight; split_ifs <;>
    [simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]; simp [ENNReal.toReal_ofReal hp0]]

private theorem sum_bsc_real_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (f : BoolPrefix n × BoolPrefix n → ℝ) :
    (∑ z, (bscJoint p n).real {z} * f z) = ∫ z, f z ∂(bscJoint p n) := by
  have := instIsProbabilityMeasure_bscJoint hp0 hp1 n; rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul]

private theorem integral_jointMeasure_bsc_coord {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (h : Bool → Bool → ℝ) (i : Fin (n + 1)) :
    ∫ z : BoolPrefix n × BoolPrefix n, h (z.1 i) (z.2 i) ∂(bscJoint p n) =
      ∑ a : Bool, ∑ b : Bool, bscPairWeight p a b * h a b := by
  rw [← sum_bsc_real_mul hp0 hp1 n]; simp_rw [jointMeasure_bsc_real_singleton hp0 hp1 n]
  let w : Fin (n + 1) → Bool → Bool → ℝ := fun k a b =>
    if k = i then bscPairWeight p a b * h a b else bscPairWeight p a b
  have hprod : ∀ z : BoolPrefix n × BoolPrefix n,
      (∏ k : Fin (n + 1), bscPairWeight p (z.1 k) (z.2 k)) * h (z.1 i) (z.2 i) =
        ∏ k : Fin (n + 1), w k (z.1 k) (z.2 k) := fun z => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [w, ↓reduceIte]
    have hrest : ∏ k ∈ Finset.univ.erase i, bscPairWeight p (z.1 k) (z.2 k) =
        ∏ k ∈ Finset.univ.erase i, w k (z.1 k) (z.2 k) :=
      Finset.prod_congr rfl fun k hk => (ite_of_ne (Finset.ne_of_mem_erase hk) _ _).symm
    rw [hrest]; ring
  simp_rw [hprod]
  rw [sum_prod_pair_weights, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∀ k ∈ Finset.univ.erase i, (∑ a : Bool, ∑ b : Bool, w k a b) = 1 := fun k hk => by
    simp only [w, ite_of_ne (Finset.ne_of_mem_erase hk)]; exact sum_bscPairWeight p
  rw [Finset.prod_eq_one hrest, mul_one]; simp only [w, ↓reduceIte]

private theorem integral_jointMeasure_bsc_coord_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (h₁ h₂ : Bool → Bool → ℝ) {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∫ z : BoolPrefix n × BoolPrefix n, h₁ (z.1 i) (z.2 i) * h₂ (z.1 j) (z.2 j) ∂(bscJoint p n) =
      (∑ a : Bool, ∑ b : Bool, bscPairWeight p a b * h₁ a b) *
      (∑ a : Bool, ∑ b : Bool, bscPairWeight p a b * h₂ a b) := by
  rw [← sum_bsc_real_mul hp0 hp1 n]; simp_rw [jointMeasure_bsc_real_singleton hp0 hp1 n]
  let w : Fin (n + 1) → Bool → Bool → ℝ := fun k a b =>
    if k = i then bscPairWeight p a b * h₁ a b
    else if k = j then bscPairWeight p a b * h₂ a b else bscPairWeight p a b
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hprod : ∀ z : BoolPrefix n × BoolPrefix n,
      (∏ k : Fin (n + 1), bscPairWeight p (z.1 k) (z.2 k)) *
        (h₁ (z.1 i) (z.2 i) * h₂ (z.1 j) (z.2 j)) = ∏ k : Fin (n + 1), w k (z.1 k) (z.2 k) :=
    fun z => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hjmem]
      conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hjmem]
      simp only [w, ↓reduceIte, ite_of_ne hij.symm]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, bscPairWeight p (z.1 k) (z.2 k) =
          ∏ k ∈ (Finset.univ.erase i).erase j, w k (z.1 k) (z.2 k) :=
        Finset.prod_congr rfl fun k hk => by
          simp only [w, ite_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
            ite_of_ne (Finset.mem_erase.mp hk).1]
      rw [hrest]; ring
  simp_rw [hprod]
  rw [sum_prod_pair_weights, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hjmem]
  have hrest : ∀ k ∈ (Finset.univ.erase i).erase j, (∑ a : Bool, ∑ b : Bool, w k a b) = 1 :=
    fun k hk => by
      simp only [w, ite_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
        ite_of_ne (Finset.mem_erase.mp hk).1]; exact sum_bscPairWeight p
  rw [Finset.prod_eq_one hrest, mul_one]; simp only [w, ↓reduceIte, ite_of_ne hij.symm]

private theorem tendsto_jointMeasure_bsc_avg_typical {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : Bool → Bool → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let m := ∑ a : Bool, ∑ b : Bool, bscPairWeight p a b * g a b
    Tendsto
      (fun n => bscJoint p n {z | |(∑ i : Fin (n + 1), g (z.1 i) (z.2 i)) / (n + 1 : ℝ) - m| < δ})
      atTop (nhds 1) := by
  intro m; let h : Bool → Bool → ℝ := fun a b => g a b - m
  let dev (n : ℕ) (z : BoolPrefix n × BoolPrefix n) : ℝ :=
    (∑ i : Fin (n + 1), g (z.1 i) (z.2 i)) / (n + 1 : ℝ) - m
  have hm0 : (∑ a : Bool, ∑ b : Bool, bscPairWeight p a b * h a b) = 0 := by
    simp only [h, mul_sub, Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_mul]; rw [sum_bscPairWeight, one_mul]; dsimp only [m]; ring
  let v : ℝ := ∑ a : Bool, ∑ b : Bool, bscPairWeight p a b * (h a b) ^ 2
  have hvar : ∀ n : ℕ, ∫ z, (dev n z) ^ 2 ∂(bscJoint p n) = v / (n + 1 : ℝ) := by
    intro n; have := instIsProbabilityMeasure_bscJoint hp0 hp1 n
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hdiff : ∀ z, (dev n z) ^ 2 =
        ((∑ i : Fin (n + 1), h (z.1 i) (z.2 i)) ^ 2) / (n + 1 : ℝ) ^ 2 := fun z => by
      have hsum : (∑ i : Fin (n + 1), h (z.1 i) (z.2 i)) =
          (∑ i : Fin (n + 1), g (z.1 i) (z.2 i)) - (n + 1 : ℝ) * m := by
        dsimp only [h]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, Nat.cast_add_one]
      dsimp only [dev]; rw [hsum]; field_simp [ne_of_gt hn1]
    simp_rw [hdiff, integral_div]
    have hsq_exp : ∀ z : BoolPrefix n × BoolPrefix n,
        (∑ i : Fin (n + 1), h (z.1 i) (z.2 i)) ^ 2 =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), h (z.1 i) (z.2 i) * h (z.1 j) (z.2 j) := fun z => by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp_rw [hsq_exp, integral_fintype Integrable.of_finite, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrow : ∀ i : Fin (n + 1),
        (∑ z, ∑ j : Fin (n + 1), (bscJoint p n).real {z} *
          (h (z.1 i) (z.2 i) * h (z.1 j) (z.2 j))) = v := by
      intro i; rw [Finset.sum_comm, Finset.sum_eq_single i]
      · simp_rw [← sq]; rw [sum_bsc_real_mul hp0 hp1 n]
        exact integral_jointMeasure_bsc_coord hp0 hp1 n (fun a b => (h a b) ^ 2) i
      · intro j _ hji; rw [sum_bsc_real_mul hp0 hp1 n,
          integral_jointMeasure_bsc_coord_mul hp0 hp1 n h h hji.symm, hm0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add_one]
    field_simp [ne_of_gt hn1]
  have hcompl_le : ∀ n : ℕ,
      bscJoint p n {z | δ ≤ |dev n z|} ≤ ENNReal.ofReal (v / ((n + 1 : ℝ) * δ ^ 2)) := by
    intro n; have := instIsProbabilityMeasure_bscJoint hp0 hp1 n
    set S : Set (BoolPrefix n × BoolPrefix n) := {z | δ ≤ |dev n z|}
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hpt : ∀ z ∈ S, ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal ((dev n z) ^ 2) := fun z hz =>
      ENNReal.ofReal_le_ofReal (by
        have habs : δ ≤ |dev n z| := hz; nlinarith [sq_abs (dev n z), abs_nonneg (dev n z)])
    have hlint : ENNReal.ofReal (δ ^ 2) * bscJoint p n S ≤
        ∫⁻ z, ENNReal.ofReal ((dev n z) ^ 2) ∂(bscJoint p n) := by
      calc ENNReal.ofReal (δ ^ 2) * bscJoint p n S
          = ∫⁻ _z in S, ENNReal.ofReal (δ ^ 2) ∂(bscJoint p n) := by
              rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ z in S, ENNReal.ofReal ((dev n z) ^ 2) ∂(bscJoint p n) :=
            setLIntegral_mono' MeasurableSet.of_discrete hpt
        _ ≤ ∫⁻ z, ENNReal.ofReal ((dev n z) ^ 2) ∂(bscJoint p n) := setLIntegral_le_lintegral _ _
    rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Eventually.of_forall fun _ => sq_nonneg _), hvar n] at hlint
    rw [← ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr hδ2))
      ENNReal.ofReal_ne_top]
    refine hlint.trans ?_; rw [← ENNReal.ofReal_mul (le_of_lt hδ2)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp [ne_of_gt hδ2, ne_of_gt (by positivity : (0 : ℝ) < n + 1)]
  have htendsto_compl :
      Tendsto (fun n => bscJoint p n {z | δ ≤ |dev n z|}) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ?_ (fun _ => bot_le) hcompl_le
    rw [← ENNReal.ofReal_zero]; refine ENNReal.tendsto_ofReal ?_
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      (Tendsto.atTop_mul_const (sq_pos_of_pos hδ)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  have hprob_eq : ∀ n : ℕ,
      bscJoint p n {z | |dev n z| < δ} = 1 - bscJoint p n {z | δ ≤ |dev n z|} := by
    intro n; have := instIsProbabilityMeasure_bscJoint hp0 hp1 n
    set A : Set (BoolPrefix n × BoolPrefix n) := {z | |dev n z| < δ}
    have hcompl_set : Aᶜ = {z | δ ≤ |dev n z|} := by ext z; simp [A]
    rw [← hcompl_set]; exact ENNReal.eq_sub_of_add_eq (measure_ne_top (bscJoint p n) Aᶜ)
      (by rw [measure_add_measure_compl MeasurableSet.of_discrete, measure_univ])
  change Tendsto (fun n => bscJoint p n {z | |dev n z| < δ}) atTop (nhds 1)
  simp_rw [hprob_eq]; simpa using ENNReal.Tendsto.sub tendsto_const_nhds htendsto_compl (by simp)

private theorem expectedDistortion_bsc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    expectedDistortion (uniformBoolPrefixMeasure n) (bscCausalChannel p n)
      (hammingDistortionSeq n) = p := by
  have := instIsProbabilityMeasure_bscJoint hp0 hp1 n
  rw [expectedDistortion_def]; simp_rw [avgDistortion_hammingDistortionSeq]
  rw [integral_div, integral_fintype Integrable.of_finite]; simp_rw [smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin (n + 1),
      (∑ z : BoolPrefix n × BoolPrefix n,
        (bscJoint p n).real {z} * (if z.1 i = z.2 i then (0 : ℝ) else 1)) = p := fun i => by
    rw [sum_bsc_real_mul hp0 hp1 n,
      integral_jointMeasure_bsc_coord hp0 hp1 n (fun a b => if a = b then (0 : ℝ) else 1) i]
    unfold bscPairWeight; rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; simp; ring
  simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add_one]
  field_simp [ne_of_gt (by positivity : (0 : ℝ) < n + 1)]

private noncomputable def binaryMutualInfoNat (p : ℝ) : ℝ :=
  Real.log 2 * (1 - Real.qaryEntropyBase 2 p)

private theorem binaryMutualInfoNat_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryMutualInfoNat p := by
  unfold binaryMutualInfoNat
  nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
    Real.qaryEntropyBase_le_one (by norm_num : 2 ≤ 2) hp0 hp1]

private theorem binaryMutualInfoNat_half : binaryMutualInfoNat (1 / 2) = 0 := by
  unfold binaryMutualInfoNat; rw [Real.qaryEntropyBase_eq_logb]; norm_num [Real.logb_one]
  rw [(by norm_num : (1 / 2 : ℝ) = (2 : ℝ)⁻¹), Real.logb_inv,
    Real.logb_self_eq_one (by norm_num)]; ring

private theorem binaryMutualInfoNat_eq_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑ a : Bool, ∑ b : Bool, bscPairWeight p a b *
      (if a = b then Real.log (2 * (1 - p)) else Real.log (2 * p))) = binaryMutualInfoNat p := by
  unfold binaryMutualInfoNat bscPairWeight
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  rw [Real.qaryEntropyBase_eq_logb]; norm_num [Real.logb_one]
  rw [Real.log_mul (by norm_num) (ne_of_gt (sub_pos.mpr hp1)),
    Real.log_mul (by norm_num) (ne_of_gt hp0), Real.logb, Real.logb]
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]; ring

private theorem sum_measure_real_univ {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    (∑ x : α, μ.real {x}) = 1 := by
  have h := integral_fintype (μ := μ) (f := fun _ : α => (1 : ℝ)) Integrable.of_finite
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h; exact h.symm

private theorem llr_fintype_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (x : α) (hνx : ν {x} ≠ 0) :
    MeasureTheory.llr μ ν x = Real.log (μ.real {x} / ν.real {x}) :=
  Measure.llr_eq_log_real_div_real_singleton μ ν x hνx (measure_ne_top ν _)

private theorem klDiv_fintype_eq_ofReal_sum_log {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hdom : ∀ x : α, ν {x} = 0 → μ {x} = 0) :
    klDiv μ ν = ENNReal.ofReal (∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) := by
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    have hsfin := Set.toFinite s; rw [← Set.Finite.coe_toFinset hsfin, measure_finset_eq_sum]
    exact Finset.sum_eq_zero fun x hx =>
      hdom x (measure_mono_null (Set.singleton_subset_iff.mpr (hsfin.mem_toFinset.mp hx)) hs)
  rw [InformationTheory.klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype Integrable.of_finite]
  simp only [probReal_univ, add_sub_cancel_right]; congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hμx : μ {x} = 0
  · dsimp only [Measure.real]; simp [hμx]
  · simp only [smul_eq_mul]; rw [llr_fintype_singleton μ ν x (fun h0 => hμx (hdom x h0))]

private theorem sum_log_ratio_nonneg {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hdom : ∀ x : α, ν {x} = 0 → μ {x} = 0) :
    0 ≤ ∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x}) := by
  have hle : (∑ x : α, μ.real {x} * (-Real.log (μ.real {x} / ν.real {x}))) ≤
      ∑ x : α, (ν.real {x} - μ.real {x}) := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hμx : μ {x} = 0
    · dsimp only [Measure.real]; simp [hμx]
    · have hνx : ν {x} ≠ 0 := fun h0 => hμx (hdom x h0)
      have hμpos : 0 < μ.real {x} := ENNReal.toReal_pos hμx (measure_ne_top μ _)
      have hνpos : 0 < ν.real {x} := ENNReal.toReal_pos hνx (measure_ne_top ν _)
      rw [← Real.log_inv, inv_div]
      calc μ.real {x} * Real.log (ν.real {x} / μ.real {x})
          ≤ μ.real {x} * (ν.real {x} / μ.real {x} - 1) :=
              mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hνpos hμpos))
                (le_of_lt hμpos)
        _ = ν.real {x} - μ.real {x} := by field_simp [ne_of_gt hμpos]
  simp_rw [mul_neg] at hle
  rw [Finset.sum_sub_distrib, sum_measure_real_univ ν, sum_measure_real_univ μ, sub_self,
    Finset.sum_neg_distrib] at hle; linarith

private theorem llr_bsc_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ)
    (z : BoolPrefix n × BoolPrefix n) :
    MeasureTheory.llr (bscJoint p n)
      (productMeasure (uniformBoolPrefixMeasure n) (bscCausalChannel p n)) z =
      ∑ i : Fin (n + 1),
        (if z.1 i = z.2 i then Real.log (2 * (1 - p)) else Real.log (2 * p)) := by
  have := instIsMarkovKernel_bscCausalChannel (le_of_lt hp0) (le_of_lt hp1) n
  have := instIsProbabilityMeasure_bscJoint (le_of_lt hp0) (le_of_lt hp1) n
  set Q := productMeasure (uniformBoolPrefixMeasure n) (bscCausalChannel p n)
  have := instIsProbabilityMeasure_productMeasure
    (uniformBoolPrefixMeasure n) (bscCausalChannel p n)
  rw [llr_fintype_singleton (bscJoint p n) Q z
    (productMeasure_bsc_ne_zero (le_of_lt hp0) (le_of_lt hp1) n z)]
  have hQz : Q.real {z} = ∏ _i : Fin (n + 1), (1 / 4 : ℝ) := by
    dsimp only [Q]
    rw [Measure.real, productMeasure_bsc_singleton (le_of_lt hp0) (le_of_lt hp1) n z.1 z.2,
      ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun _ _ => by
      simp [InformationTheory.uniformBoolMeasure_singleton]; norm_num
  have hPz : (bscJoint p n).real {z} = ∏ i : Fin (n + 1), bscPairWeight p (z.1 i) (z.2 i) :=
    jointMeasure_bsc_real_singleton (le_of_lt hp0) (le_of_lt hp1) n z.1 z.2
  rw [hPz, hQz, ← Finset.prod_div_distrib, Real.log_prod]
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold bscPairWeight; split_ifs <;> · congr 1; ring
  · intro i _; unfold bscPairWeight; split_ifs <;> positivity

private theorem causalMutualInfo_bsc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    causalMutualInfo (uniformBoolPrefixMeasure n) (bscCausalChannel p n) =
      ENNReal.ofReal ((n + 1 : ℝ) * binaryMutualInfoNat p) := by
  have := instIsMarkovKernel_bscCausalChannel (le_of_lt hp0) (le_of_lt hp1) n
  have := instIsProbabilityMeasure_bscJoint (le_of_lt hp0) (le_of_lt hp1) n
  set Q := productMeasure (uniformBoolPrefixMeasure n) (bscCausalChannel p n)
  have := instIsProbabilityMeasure_productMeasure
    (uniformBoolPrefixMeasure n) (bscCausalChannel p n)
  have hQ_pos := productMeasure_bsc_ne_zero (le_of_lt hp0) (le_of_lt hp1) n
  rw [causalMutualInfo_def]; change klDiv (bscJoint p n) Q = _
  rw [klDiv_fintype_eq_ofReal_sum_log (bscJoint p n) Q (fun w h0 => absurd h0 (hQ_pos w))]; congr 1
  have hterm : ∀ z, (bscJoint p n).real {z} * Real.log ((bscJoint p n).real {z} / Q.real {z}) =
      (bscJoint p n).real {z} * ∑ i : Fin (n + 1),
        (if z.1 i = z.2 i then Real.log (2 * (1 - p)) else Real.log (2 * p)) := fun z => by
    rw [← llr_fintype_singleton (bscJoint p n) Q z (hQ_pos z)]
    exact congrArg ((bscJoint p n).real {z} * ·) (llr_bsc_apply hp0 hp1 n z)
  simp_rw [hterm, Finset.mul_sum]; rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin (n + 1),
      (∑ z, (bscJoint p n).real {z} *
        (if z.1 i = z.2 i then Real.log (2 * (1 - p)) else Real.log (2 * p))) =
        binaryMutualInfoNat p := fun i => by
    rw [sum_bsc_real_mul (le_of_lt hp0) (le_of_lt hp1) n,
      integral_jointMeasure_bsc_coord (le_of_lt hp0) (le_of_lt hp1) n
        (fun a b => if a = b then Real.log (2 * (1 - p)) else Real.log (2 * p)) i,
      binaryMutualInfoNat_eq_sum hp0 hp1]
  simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add_one]

private theorem ofReal_div_natCast_add_one {x : ℝ} (n : ℕ) :
    ENNReal.ofReal ((n + 1 : ℝ) * x) / (n + 1 : ℝ≥0∞) = ENNReal.ofReal x := by
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hcast : (n + 1 : ℝ≥0∞) = ENNReal.ofReal (n + 1 : ℝ) := by
    rw [← Nat.cast_add_one (R := ℝ≥0∞), ← Nat.cast_add_one (R := ℝ), ENNReal.ofReal_natCast]
  rw [hcast, ← ENNReal.ofReal_div_of_pos hn1]
  congr 1; field_simp [ne_of_gt hn1]

private theorem asymptoticCausalInfoRDF_uniformBool_le {D : ℝ} (hD : 0 < D) :
    asymptoticCausalInfoRDF uniformBoolPrefixMeasure hammingDistortionSeq D ≤
      ENNReal.ofReal (binaryMutualInfoNat (min D (1 / 2))) := by
  set p := min D (1 / 2 : ℝ)
  have hp0 : 0 < p := lt_min hD (by norm_num)
  have hp1 : p < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hfin : ∀ n : ℕ, causalInfoRateDistortion (uniformBoolPrefixMeasure n)
      (hammingDistortionSeq n) D ≤ ENNReal.ofReal (binaryMutualInfoNat p) := fun n => by
    have := instIsProbabilityMeasure_bscJoint (le_of_lt hp0) (le_of_lt hp1) n
    have hfeas : bscCausalChannel p n ∈
        feasibleCausalKernels (uniformBoolPrefixMeasure n) (hammingDistortionSeq n) D := by
      rw [mem_feasibleCausalKernels_iff]
      refine ⟨bscCausalChannel_mem (le_of_lt hp0) (le_of_lt hp1) n, Integrable.of_finite, ?_⟩
      rw [expectedDistortion_bsc (le_of_lt hp0) (le_of_lt hp1) n]; exact min_le_left _ _
    rw [causalInfoRateDistortion_def]; refine (iInf_le _ (bscCausalChannel p n)).trans ?_
    rw [iInf_pos hfeas, causalMutualInfo_bsc hp0 hp1 n, ofReal_div_natCast_add_one n]
  rw [asymptoticCausalInfoRDF_def]
  exact liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall hfin))

private theorem entropy_two_terms_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log (a / (a + b)) + b * Real.log (b / (a + b)) =
      -(a + b) * (Real.log 2 * Real.qaryEntropyBase 2 (a / (a + b))) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hs0 | hspos
  · simp [(by linarith : a = 0), (by linarith : b = 0)]
  · have h1sub : 1 - a / (a + b) = b / (a + b) := by field_simp [ne_of_gt hspos]; ring
    rw [Real.qaryEntropyBase_eq_logb, h1sub]; norm_num [Real.logb_one]; rw [Real.logb, Real.logb]
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)), ne_of_gt hspos]; ring

private theorem bool_prod_fst_real (P : Measure (Bool × Bool)) [IsFiniteMeasure P] (a : Bool) :
    P.fst.real {a} = P.real {(a, false)} + P.real {(a, true)} := by
  rw [Measure.real, Measure.real, Measure.real, Measure.fst_apply (measurableSet_singleton a),
    show (Prod.fst ⁻¹' {a} : Set (Bool × Bool)) = {(a, false)} ∪ {(a, true)} by
      ext ⟨x, y⟩; cases y <;> simp,
    measure_union (by simp) (measurableSet_singleton _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

private theorem bool_prod_snd_real (P : Measure (Bool × Bool)) [IsFiniteMeasure P] (b : Bool) :
    P.snd.real {b} = P.real {(false, b)} + P.real {(true, b)} := by
  rw [Measure.real, Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton b),
    show (Prod.snd ⁻¹' {b} : Set (Bool × Bool)) = {(false, b)} ∪ {(true, b)} by
      ext ⟨x, y⟩; cases x <;> simp,
    measure_union (by simp) (measurableSet_singleton _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

private theorem dom_of_prod_fst_uniformBool (P : Measure (Bool × Bool))
    (hfst : P.fst = InformationTheory.uniformBoolMeasure) :
    ∀ w : Bool × Bool, (P.fst.prod P.snd) {w} = 0 → P {w} = 0 := by
  intro w hQw
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, hfst,
    InformationTheory.uniformBoolMeasure_singleton, mul_eq_zero] at hQw
  have hsnd : P.snd {w.2} = 0 := hQw.resolve_left (by simp)
  have hle : P {w} ≤ P.snd {w.2} := by
    rw [Measure.snd_apply (measurableSet_singleton w.2)]; exact measure_mono fun z hz => by simp_all
  exact nonpos_iff_eq_zero.mp (hle.trans (le_of_eq hsnd))

private theorem binary_single_letter_shannon_lower_bound
    (P : Measure (Bool × Bool)) [IsProbabilityMeasure P]
    (hfst : P.fst = InformationTheory.uniformBoolMeasure) :
    ENNReal.ofReal (binaryMutualInfoNat
      (P.real {(false, true)} + P.real {(true, false)})) ≤
      klDiv P (P.fst.prod P.snd) := by
  rw [klDiv_fintype_eq_ofReal_sum_log P (P.fst.prod P.snd) (dom_of_prod_fst_uniformBool P hfst)]
  refine ENNReal.ofReal_le_ofReal ?_
  set p00 := P.real {(false, false)}; set p01 := P.real {(false, true)}
  set p10 := P.real {(true, false)}; set p11 := P.real {(true, true)}
  have hp00 : 0 ≤ p00 := ENNReal.toReal_nonneg; have hp01 : 0 ≤ p01 := ENNReal.toReal_nonneg
  have hp10 : 0 ≤ p10 := ENNReal.toReal_nonneg; have hp11 : 0 ≤ p11 := ENNReal.toReal_nonneg
  have hrow : ∀ a : Bool, P.real {(a, false)} + P.real {(a, true)} = 1 / 2 := fun a => by
    have h := congrArg (fun m : Measure Bool => m.real {a}) hfst
    rw [bool_prod_fst_real] at h
    simp only [Measure.real, InformationTheory.uniformBoolMeasure_singleton] at h
    simpa [Measure.real] using h
  have hrow0 : p00 + p01 = 1 / 2 := hrow false; have hrow1 : p10 + p11 = 1 / 2 := hrow true
  have hprod_eq : ∀ a b : Bool, (P.fst.prod P.snd).real {(a, b)} =
      (1 / 2) * (P.real {(false, b)} + P.real {(true, b)}) := fun a b => by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul, hfst,
      InformationTheory.uniformBoolMeasure_singleton, ← Measure.real, bool_prod_snd_real]; simp
  have hsum_expand :
      (∑ w : Bool × Bool, P.real {w} * Real.log (P.real {w} / (P.fst.prod P.snd).real {w})) =
        Real.log 2 + (p10 * Real.log (p10 / (p10 + p00)) + p00 * Real.log (p00 / (p10 + p00))) +
          (p01 * Real.log (p01 / (p01 + p11)) + p11 * Real.log (p11 / (p01 + p11))) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [hprod_eq]
    have hterm : ∀ (a c : ℝ), 0 ≤ a → 0 ≤ c →
        a * Real.log (a / ((1 / 2) * (a + c))) = a * Real.log 2 + a * Real.log (a / (a + c)) := by
      intro a c ha hc; rcases eq_or_lt_of_le ha with rfl | hapos
      · simp
      · have hspos : 0 < a + c := by linarith
        have hdiv : a / ((1 / 2) * (a + c)) = 2 * (a / (a + c)) := by field_simp [ne_of_gt hspos]
        rw [hdiv, Real.log_mul (by norm_num) (ne_of_gt (div_pos hapos hspos))]; ring
    have h00 : p00 * Real.log (p00 / ((1 / 2) * (p00 + p10))) =
        p00 * Real.log 2 + p00 * Real.log (p00 / (p10 + p00)) := by
      simpa only [add_comm p00 p10] using hterm p00 p10 hp00 hp10
    have h10 : p10 * Real.log (p10 / ((1 / 2) * (p00 + p10))) =
        p10 * Real.log 2 + p10 * Real.log (p10 / (p10 + p00)) := by
      simpa only [add_comm p10 p00] using hterm p10 p00 hp10 hp00
    have h01 : p01 * Real.log (p01 / ((1 / 2) * (p01 + p11))) =
        p01 * Real.log 2 + p01 * Real.log (p01 / (p01 + p11)) := hterm p01 p11 hp01 hp11
    have h11 : p11 * Real.log (p11 / ((1 / 2) * (p01 + p11))) =
        p11 * Real.log 2 + p11 * Real.log (p11 / (p01 + p11)) := by
      simpa only [add_comm p11 p01] using hterm p11 p01 hp11 hp01
    change (p11 * _ + p10 * _) + (p01 * _ + p00 * _) = _; rw [h00, h10, h01, h11]
    linear_combination Real.log 2 * (by linarith [hrow0, hrow1] : p00 + p10 + p01 + p11 = 1)
  rw [hsum_expand, entropy_two_terms_eq hp10 hp00, entropy_two_terms_eq hp01 hp11]
  have hjensen := (Real.strictConcaveOn_qaryEntropyBase (by norm_num : 2 ≤ 2)).concaveOn.2
    ⟨div_nonneg hp10 (add_nonneg hp10 hp00), div_le_one_of_le₀ (by linarith) (add_nonneg hp10 hp00)⟩
    ⟨div_nonneg hp01 (add_nonneg hp01 hp11), div_le_one_of_le₀ (by linarith) (add_nonneg hp01 hp11)⟩
    (add_nonneg hp00 hp10) (add_nonneg hp01 hp11) (by linarith [hrow0, hrow1])
  simp only [smul_eq_mul] at hjensen
  have hmul_div : ∀ (a c : ℝ), 0 ≤ a → 0 ≤ c → (a + c) * (a / (a + c)) = a := fun a c ha hc => by
    rcases eq_or_lt_of_le (add_nonneg ha hc) with hs0 | hspos
    · simp [(by linarith : a = 0)]
    · field_simp [ne_of_gt hspos]
  rw [show (p00 + p10) * (p10 / (p10 + p00)) + (p01 + p11) * (p01 / (p01 + p11)) = p01 + p10 by
        rw [add_comm p00 p10, hmul_div p10 p00 hp10 hp00, hmul_div p01 p11 hp01 hp11]; ring,
      add_comm p00 p10] at hjensen
  unfold binaryMutualInfoNat
  nlinarith [hjensen, Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private theorem jointMeasure_uniformBool_coord_fst (n : ℕ)
    (κ : ProbabilityTheory.Kernel (BoolPrefix n) (BoolPrefix n)) [IsMarkovKernel κ]
    (i : Fin (n + 1)) :
    ((jointMeasure (uniformBoolPrefixMeasure n) κ).map (fun z => (z.1 i, z.2 i))).fst =
      InformationTheory.uniformBoolMeasure := by
  refine Measure.ext_of_singleton fun a => ?_
  rw [Measure.fst_apply (measurableSet_singleton a),
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hpre : ((fun z : BoolPrefix n × BoolPrefix n => (z.1 i, z.2 i)) ⁻¹' (Prod.fst ⁻¹' {a})) =
      Prod.fst ⁻¹' ({x : Fin (n + 1) → Bool | x i = a}) := by ext z; simp
  rw [hpre, ← Measure.fst_apply MeasurableSet.of_discrete, jointMeasure_fst,
    uniformBoolPrefixMeasure_def]
  have hset : ({x : Fin (n + 1) → Bool | x i = a} : Set (Fin (n + 1) → Bool)) =
      Set.univ.pi (fun k => if k = i then {a} else Set.univ) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hx k => by by_cases hk : k = i <;> simp [hk, hx], fun hx => by simpa using hx i⟩
  rw [hset, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  rw [Finset.prod_eq_one (fun k hk => by
    rw [ite_of_ne (Finset.ne_of_mem_erase hk), measure_univ]), mul_one]

private theorem isProbabilityMeasure_map_discrete {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private theorem map_coord_real_singleton (n : ℕ)
    (P : Measure (BoolPrefix n × BoolPrefix n)) [IsProbabilityMeasure P]
    (i : Fin (n + 1)) (w : Bool × Bool) :
    (P.map (fun z => (z.1 i, z.2 i))).real {w} =
      ∑ z : BoolPrefix n × BoolPrefix n, if (z.1 i, z.2 i) = w then P.real {z} else 0 := by
  rw [Measure.real, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  set T : Finset (BoolPrefix n × BoolPrefix n) := Finset.univ.filter (fun z => (z.1 i, z.2 i) = w)
  have hpre : ((fun z : BoolPrefix n × BoolPrefix n => (z.1 i, z.2 i)) ⁻¹' {w}) = (T : Set _) := by
    ext z; simp [T]
  rw [hpre, measure_finset_eq_sum, ENNReal.toReal_sum (fun _ _ => measure_ne_top P _),
    Finset.sum_filter]; rfl

private theorem causalMutualInfo_tensorize_ge_sum_coords (n : ℕ)
    (κ : ProbabilityTheory.Kernel (BoolPrefix n) (BoolPrefix n)) [IsMarkovKernel κ] :
    (∑ i : Fin (n + 1),
      let Pi := (jointMeasure (uniformBoolPrefixMeasure n) κ).map (fun z => (z.1 i, z.2 i))
      klDiv Pi (Pi.fst.prod Pi.snd)) ≤
      causalMutualInfo (uniformBoolPrefixMeasure n) κ := by
  set X := BoolPrefix n; set P := jointMeasure (uniformBoolPrefixMeasure n) κ
  set Q := productMeasure (uniformBoolPrefixMeasure n) κ
  have := instIsProbabilityMeasure_jointMeasure (uniformBoolPrefixMeasure n) κ
  have := instIsProbabilityMeasure_productMeasure (uniformBoolPrefixMeasure n) κ
  let Pi : Fin (n + 1) → Measure (Bool × Bool) := fun i => P.map (fun z => (z.1 i, z.2 i))
  have : ∀ i, IsProbabilityMeasure (Pi i) :=
    fun _ => isProbabilityMeasure_map_discrete P Measurable.of_discrete
  have hPi_fst : ∀ i, (Pi i).fst = InformationTheory.uniformBoolMeasure :=
    jointMeasure_uniformBool_coord_fst n κ
  have hdom_Pi : ∀ i (w : Bool × Bool), ((Pi i).fst.prod (Pi i).snd) {w} = 0 → (Pi i) {w} = 0 :=
    fun i => dom_of_prod_fst_uniformBool (Pi i) (hPi_fst i)
  have hdom_PQ : ∀ z : X × X, Q {z} = 0 → P {z} = 0 := by
    intro z hQz; dsimp only [Q] at hQz
    rw [productMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
      uniformBoolPrefixMeasure_def, Measure.pi_singleton, mul_eq_zero] at hQz
    have hunif_ne : (∏ _i : Fin (n + 1), InformationTheory.uniformBoolMeasure {z.1 _i}) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => by
        simp [InformationTheory.uniformBoolMeasure_singleton]
    have hmarg : marginalMeasure (uniformBoolPrefixMeasure n) κ {z.2} = 0 :=
      hQz.resolve_left hunif_ne
    rw [← jointMeasure_snd] at hmarg
    have hle : P {z} ≤ P.snd {z.2} := by
      rw [Measure.snd_apply (measurableSet_singleton z.2)]
      exact measure_mono fun w hw => by simp_all
    exact nonpos_iff_eq_zero.mp (hle.trans (le_of_eq hmarg))
  let rCoord : Fin (n + 1) → Bool × Bool → ℝ :=
    fun i w => (Pi i).real {w} / ((Pi i).fst.prod (Pi i).snd).real {w}
  let I_coord : Fin (n + 1) → ℝ :=
    fun i => ∑ w : Bool × Bool, (Pi i).real {w} * Real.log (rCoord i w)
  let I_joint : ℝ := ∑ z : X × X, P.real {z} * Real.log (P.real {z} / Q.real {z})
  have hLHS_eq : (∑ i : Fin (n + 1), klDiv (Pi i) ((Pi i).fst.prod (Pi i).snd)) =
      ENNReal.ofReal (∑ i : Fin (n + 1), I_coord i) := by
    simp_rw [fun i =>
      klDiv_fintype_eq_ofReal_sum_log (Pi i) ((Pi i).fst.prod (Pi i).snd) (hdom_Pi i)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      sum_log_ratio_nonneg (Pi i) ((Pi i).fst.prod (Pi i).snd) (hdom_Pi i))]
  rw [causalMutualInfo_def]
  change (∑ i : Fin (n + 1), klDiv (Pi i) ((Pi i).fst.prod (Pi i).snd)) ≤ _
  rw [klDiv_fintype_eq_ofReal_sum_log P Q hdom_PQ, hLHS_eq]; refine ENNReal.ofReal_le_ofReal ?_
  have hI_coord_eq : ∀ i : Fin (n + 1),
      I_coord i = ∑ z : X × X, P.real {z} * Real.log (rCoord i (z.1 i, z.2 i)) := fun i => by
    dsimp only [I_coord, Pi]
    simp_rw [map_coord_real_singleton n P i, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single (z.1 i, z.2 i) (fun _ _ hw => by simp [hw.symm])
      (fun hnot => absurd (Finset.mem_univ _) hnot)]
    simp
  simp_rw [hI_coord_eq]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  let wCond : Fin (n + 1) → Bool → Bool → ℝ := fun i a b =>
    if (Pi i).snd.real {b} = 0 then 1 / 2 else (Pi i).real {(a, b)} / (Pi i).snd.real {b}
  have hwCond_nonneg : ∀ i a b, 0 ≤ wCond i a b := fun i a b => by
    dsimp only [wCond]; split_ifs <;>
      [norm_num; exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  have hwCond_sum : ∀ i b, (∑ a : Bool, wCond i a b) = 1 := fun i b => by
    dsimp only [wCond]; split_ifs with h0
    · rw [Fintype.sum_bool]; norm_num
    · rw [Fintype.sum_bool, ← add_div, add_comm, ← bool_prod_snd_real (Pi i) b, div_self h0]
  let qChain : X × X → ℝ := fun z => P.snd.real {z.2} * ∏ i : Fin (n + 1), wCond i (z.1 i) (z.2 i)
  have hqChain_nonneg : ∀ z : X × X, 0 ≤ qChain z := fun z =>
    mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun i _ => hwCond_nonneg i (z.1 i) (z.2 i))
  have hqChain_sum : (∑ z : X × X, qChain z) = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ y : X, (∑ x : X, qChain (x, y)) = P.snd.real {y} := fun y => by
      dsimp only [qChain]; rw [← Finset.mul_sum]
      change P.snd.real {y} * (∑ x : Fin (n + 1) → Bool, ∏ i, wCond i (x i) (y i)) = _
      rw [(Fintype.prod_sum (fun i (a : Bool) => wCond i a (y i))).symm]
      simp_rw [hwCond_sum, Finset.prod_const_one, mul_one]
    simp_rw [hinner]; exact sum_measure_real_univ P.snd
  set S : Finset (X × X) := Finset.univ.filter (fun z : X × X => 0 < P.real {z})
  have hPz_zero : ∀ z ∉ S, P.real {z} = 0 := fun z hzS =>
    le_antisymm (not_lt.mp fun hp => hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hp⟩))
      ENNReal.toReal_nonneg
  have h_restrict_LHS :
      (∑ z : X × X, P.real {z} * ∑ i : Fin (n + 1), Real.log (rCoord i (z.1 i, z.2 i))) =
      ∑ z ∈ S, P.real {z} * ∑ i : Fin (n + 1), Real.log (rCoord i (z.1 i, z.2 i)) :=
    (Finset.sum_subset (Finset.subset_univ S) fun z _ hz => by simp [hPz_zero z hz]).symm
  have h_restrict_RHS : I_joint = ∑ z ∈ S, P.real {z} * Real.log (P.real {z} / Q.real {z}) :=
    (Finset.sum_subset (Finset.subset_univ S) fun z _ hz => by simp [hPz_zero z hz]).symm
  rw [h_restrict_LHS]; change ∑ z ∈ S, _ ≤ I_joint; rw [h_restrict_RHS]
  have hterm_le : ∀ z ∈ S, P.real {z} * ∑ i : Fin (n + 1), Real.log (rCoord i (z.1 i, z.2 i)) ≤
      P.real {z} * Real.log (P.real {z} / Q.real {z}) + (qChain z - P.real {z}) := by
    intro z hz
    have hPz_pos : 0 < P.real {z} := (Finset.mem_filter.mp hz).2
    have hPz_ne : P {z} ≠ 0 := fun h0 => by simp [Measure.real, h0] at hPz_pos
    have hQz_ne : Q {z} ≠ 0 := fun h0 => hPz_ne (hdom_PQ z h0)
    have hQz_pos : 0 < Q.real {z} := ENNReal.toReal_pos hQz_ne (measure_ne_top Q _)
    have hQz_eq : Q.real {z} = (1 / 2 : ℝ) ^ (n + 1) * P.snd.real {z.2} := by
      dsimp only [Q]
      rw [Measure.real, productMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
        ENNReal.toReal_mul, uniformBoolPrefixMeasure_def, Measure.pi_singleton, ENNReal.toReal_prod,
        jointMeasure_snd]
      congr 1; simp [InformationTheory.uniformBoolMeasure_singleton]
    have hPi_pos : ∀ i : Fin (n + 1), 0 < (Pi i).real {(z.1 i, z.2 i)} := fun i =>
      lt_of_lt_of_le hPz_pos (by
        rw [Measure.real, Measure.real,
          Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun w hw => by simp_all))
    have hPisnd_pos : ∀ i : Fin (n + 1), 0 < (Pi i).snd.real {z.2 i} := fun i =>
      lt_of_lt_of_le (hPi_pos i) (by
        rw [Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton (z.2 i))]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun w hw => by simp_all))
    have hPiprod_eq : ∀ i : Fin (n + 1),
        ((Pi i).fst.prod (Pi i).snd).real {(z.1 i, z.2 i)} =
          (1 / 2 : ℝ) * (Pi i).snd.real {z.2 i} := fun i => by
      rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
        hPi_fst i, InformationTheory.uniformBoolMeasure_singleton]; simp [Measure.real]
    have hr_pos : ∀ i : Fin (n + 1), 0 < rCoord i (z.1 i, z.2 i) := fun i => by
      dsimp only [rCoord]; rw [hPiprod_eq i]
      exact div_pos (hPi_pos i) (mul_pos (by norm_num) (hPisnd_pos i))
    have hqChain_eq : qChain z = Q.real {z} * ∏ i : Fin (n + 1), rCoord i (z.1 i, z.2 i) := by
      dsimp only [qChain]; rw [hQz_eq]
      have hfactor : ∀ i : Fin (n + 1),
          wCond i (z.1 i) (z.2 i) = (1 / 2 : ℝ) * rCoord i (z.1 i, z.2 i) := fun i => by
        dsimp only [wCond, rCoord]; rw [ite_of_ne (ne_of_gt (hPisnd_pos i)), hPiprod_eq i]
        field_simp [ne_of_gt (hPisnd_pos i)]
      simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; ring
    have hqChain_pos : 0 < qChain z := by
      rw [hqChain_eq]; exact mul_pos hQz_pos (Finset.prod_pos fun i _ => hr_pos i)
    have hlog_id : (∑ i : Fin (n + 1), Real.log (rCoord i (z.1 i, z.2 i))) -
        Real.log (P.real {z} / Q.real {z}) = Real.log (qChain z / P.real {z}) := by
      rw [sub_eq_add_neg, ← Real.log_prod (fun i _ => ne_of_gt (hr_pos i)), ← Real.log_inv,
        inv_div, ← Real.log_mul (ne_of_gt (Finset.prod_pos fun i _ => hr_pos i))
          (ne_of_gt (div_pos hQz_pos hPz_pos))]
      congr 1; rw [hqChain_eq]; ring
    have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hqChain_pos hPz_pos)) (le_of_lt hPz_pos)
    rw [← hlog_id, mul_sub] at hmul
    have hrhs : P.real {z} * (qChain z / P.real {z} - 1) = qChain z - P.real {z} := by
      field_simp [ne_of_gt hPz_pos]
    linarith
  have hsum_le := Finset.sum_le_sum hterm_le; rw [Finset.sum_add_distrib] at hsum_le
  have hdiff_le : (∑ z ∈ S, (qChain z - P.real {z})) ≤ ∑ z : X × X, (qChain z - P.real {z}) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun z _ hz => by
      linarith [hqChain_nonneg z, hPz_zero z hz]
  conv_rhs at hdiff_le =>
    rw [Finset.sum_sub_distrib, hqChain_sum, sum_measure_real_univ P, sub_self]
  linarith

private theorem asymptoticCausalInfoRDF_uniformBool_ge {D : ℝ} (hD0 : 0 < D) (hDhalf : D ≤ 1 / 2) :
    ENNReal.ofReal (binaryMutualInfoNat D) ≤
      asymptoticCausalInfoRDF uniformBoolPrefixMeasure hammingDistortionSeq D := by
  rw [asymptoticCausalInfoRDF_def]
  refine Filter.le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
  rw [causalInfoRateDistortion_def]; refine le_iInf fun κ => le_iInf fun hκ => ?_
  rw [mem_feasibleCausalKernels_iff] at hκ; rcases hκ with ⟨hκ_mem, _, hexp⟩
  have := isMarkovKernel_of_mem_causalChannelSet hκ_mem
  set X := BoolPrefix n; set P := jointMeasure (uniformBoolPrefixMeasure n) κ
  have := instIsProbabilityMeasure_jointMeasure (uniformBoolPrefixMeasure n) κ
  let Pi : Fin (n + 1) → Measure (Bool × Bool) := fun i => P.map (fun z => (z.1 i, z.2 i))
  have : ∀ i, IsProbabilityMeasure (Pi i) :=
    fun _ => isProbabilityMeasure_map_discrete P Measurable.of_discrete
  have hPi_fst : ∀ i, (Pi i).fst = InformationTheory.uniformBoolMeasure :=
    jointMeasure_uniformBool_coord_fst n κ
  let pi : Fin (n + 1) → ℝ := fun i => (Pi i).real {(false, true)} + (Pi i).real {(true, false)}
  have hpi_nonneg : ∀ i, 0 ≤ pi i := fun _ => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hpi_le_one : ∀ i, pi i ≤ 1 := fun i => by
    dsimp only [pi]; rw [Measure.real, Measure.real,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measure_union (by simp) (measurableSet_singleton _)]
    have hle1 : (Pi i) ({(false, true)} ∪ {(true, false)}) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans (le_of_eq measure_univ)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)
  have hsum_pi : (∑ i : Fin (n + 1), pi i) / (n + 1 : ℝ) =
      expectedDistortion (uniformBoolPrefixMeasure n) κ (hammingDistortionSeq n) := by
    rw [expectedDistortion_def]; simp_rw [avgDistortion_hammingDistortionSeq]
    rw [integral_div, integral_fintype Integrable.of_finite]; simp_rw [smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [pi, Pi]; rw [map_coord_real_singleton n P i (false, true),
      map_coord_real_singleton n P i (true, false), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases z with ⟨x, y⟩; cases hxi : x i <;> cases hyi : y i <;> simp [hxi, hyi, P]
  set avgP : ℝ := (∑ i : Fin (n + 1), pi i) / (n + 1 : ℝ)
  have havgP_nonneg : 0 ≤ avgP :=
    div_nonneg (Finset.sum_nonneg fun i _ => hpi_nonneg i) (by positivity)
  have havgP_le_D : avgP ≤ D := by rw [hsum_pi]; exact hexp
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hjensen := (Real.strictConcaveOn_qaryEntropyBase (by norm_num : 2 ≤ 2)).concaveOn.le_map_sum
    (t := Finset.univ) (w := fun _ : Fin (n + 1) => (1 / (n + 1 : ℝ))) (p := pi)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add_one]
        field_simp [ne_of_gt hn1])
    (fun i _ => ⟨hpi_nonneg i, hpi_le_one i⟩)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hmono : Real.qaryEntropyBase 2 avgP ≤ Real.qaryEntropyBase 2 D := by
    have hmon := (Real.qaryEntropyBase_strictMonoOn (by norm_num : 2 ≤ 2)).monotoneOn
    rw [(by norm_num : (1 : ℝ) - 1 / (2 : ℕ) = 1 / 2)] at hmon
    exact hmon ⟨havgP_nonneg, le_trans havgP_le_D hDhalf⟩ ⟨le_of_lt hD0, hDhalf⟩ havgP_le_D
  have hI_le_sum : (n + 1 : ℝ) * binaryMutualInfoNat D ≤
      ∑ i : Fin (n + 1), binaryMutualInfoNat (pi i) := by
    unfold binaryMutualInfoNat
    have hsum_q : (∑ i : Fin (n + 1), Real.qaryEntropyBase 2 (pi i)) ≤
        (n + 1 : ℝ) * Real.qaryEntropyBase 2 avgP := by
      rw [one_div, inv_mul_le_iff₀ hn1,
        show (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), pi i = avgP by
          dsimp only [avgP]; ring] at hjensen
      exact hjensen
    simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, Nat.cast_add_one]
    have h1 : (n + 1 : ℝ) * (1 - Real.qaryEntropyBase 2 D) ≤
        (n + 1 : ℝ) * 1 - ∑ i : Fin (n + 1), Real.qaryEntropyBase 2 (pi i) := by
      nlinarith [hmono, hsum_q, hn1]
    exact (by ring : (n + 1 : ℝ) * (Real.log 2 * (1 - Real.qaryEntropyBase 2 D)) =
      Real.log 2 * ((n + 1 : ℝ) * (1 - Real.qaryEntropyBase 2 D))).trans_le
      (mul_le_mul_of_nonneg_left h1 (Real.log_nonneg (by norm_num)))
  have hsum_kl : ENNReal.ofReal ((n + 1 : ℝ) * binaryMutualInfoNat D) ≤
      causalMutualInfo (uniformBoolPrefixMeasure n) κ :=
    (ENNReal.ofReal_le_ofReal hI_le_sum).trans
      ((ENNReal.ofReal_sum_of_nonneg fun i _ =>
          binaryMutualInfoNat_nonneg (hpi_nonneg i) (hpi_le_one i)).trans_le
        ((Finset.sum_le_sum fun i _ =>
          binary_single_letter_shannon_lower_bound (Pi i) (hPi_fst i)).trans
          (causalMutualInfo_tensorize_ge_sum_coords n κ)))
  have hcast : (n + 1 : ℝ≥0∞) = ENNReal.ofReal (n + 1 : ℝ) := by
    rw [← Nat.cast_add_one (R := ℝ≥0∞), ← Nat.cast_add_one (R := ℝ), ENNReal.ofReal_natCast]
  rwa [hcast, ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hn1)))
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul
    (binaryMutualInfoNat_nonneg (le_of_lt hD0) (le_trans hDhalf (by norm_num))),
    mul_comm (binaryMutualInfoNat D)]

/-- **Stability of the Uniform Binary Source under Hamming Distortion**:
The i.i.d. uniform Bernoulli source `uniformBoolPrefixMeasure` equipped with Hamming distortion
`hammingDistortionSeq` is stable in the sense of Definition 2.9 (`IsStableSource`). -/
theorem uniformBool_hamming_isStableSource :
    IsStableSource uniformBoolPrefixMeasure hammingDistortionSeq := by
  rw [isStableSource_def]; intro D hD ε hε
  set p := min D (1 / 2 : ℝ)
  have hp0 : 0 < p := lt_min hD (by norm_num)
  have hp1 : p < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨fun n => bscCausalChannel p n,
    fun n => bscCausalChannel_mem (le_of_lt hp0) (le_of_lt hp1) n, ?_, ?_, ?_⟩
  · rw [isInfoDistortionStable_def]; intro δ hδ
    refine ⟨?_, ?_⟩
    · have hdir_eq : ∀ n : ℕ,
          dirInfoTypicalSet (uniformBoolPrefixMeasure n) (bscCausalChannel p n) δ =
            {z | |(∑ i : Fin (n + 1),
              (if z.1 i = z.2 i then Real.log (2 * (1 - p)) else Real.log (2 * p))) /
              (n + 1 : ℝ) - binaryMutualInfoNat p| < δ} := fun n => by
        ext z
        simp only [mem_dirInfoTypicalSet_iff, Set.mem_ofPred_eq, llr_bsc_apply hp0 hp1 n z,
          causalMutualInfo_bsc hp0 hp1 n]
        rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity)
          (binaryMutualInfoNat_nonneg (le_of_lt hp0) (le_of_lt hp1)))]
        have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hdiv : (n + 1 : ℝ) * binaryMutualInfoNat p / (n + 1 : ℝ) = binaryMutualInfoNat p := by
          field_simp [ne_of_gt hn1]
        rw [hdiv]
      simp_rw [hdir_eq]; have hm_eq := binaryMutualInfoNat_eq_sum hp0 hp1
      simpa only [hm_eq] using tendsto_jointMeasure_bsc_avg_typical (le_of_lt hp0) (le_of_lt hp1)
        (fun a b => if a = b then Real.log (2 * (1 - p)) else Real.log (2 * p)) hδ
    · have hdist_eq : ∀ n : ℕ, distortionTypicalSet (uniformBoolPrefixMeasure n)
          (bscCausalChannel p n) (hammingDistortionSeq n) δ =
          {z | |(∑ i : Fin (n + 1), (if z.1 i = z.2 i then (0 : ℝ) else 1)) /
            (n + 1 : ℝ) - p| < δ} := fun n => by
        ext z; simp only [mem_distortionTypicalSet_iff, Set.mem_ofPred_eq,
          avgDistortion_hammingDistortionSeq,
          expectedDistortion_bsc (le_of_lt hp0) (le_of_lt hp1) n]
      simp_rw [hdist_eq]
      have hm_dist : (∑ a : Bool, ∑ b : Bool, bscPairWeight p a b *
          (if a = b then (0 : ℝ) else 1)) = p := by
        unfold bscPairWeight; rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; simp; ring
      simpa only [hm_dist] using tendsto_jointMeasure_bsc_avg_typical (le_of_lt hp0) (le_of_lt hp1)
        (fun a b => if a = b then (0 : ℝ) else 1) hδ
  · have hexp_const : ∀ n : ℕ, ENNReal.ofReal (expectedDistortion (uniformBoolPrefixMeasure n)
        (bscCausalChannel p n) (hammingDistortionSeq n)) = ENNReal.ofReal p :=
      fun n => by rw [expectedDistortion_bsc (le_of_lt hp0) (le_of_lt hp1) n]
    simp_rw [hexp_const]; rw [limsup_const]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · have hrate_const : ∀ n : ℕ,
        causalMutualInfo (uniformBoolPrefixMeasure n) (bscCausalChannel p n) / (n + 1 : ℝ≥0∞) =
          ENNReal.ofReal (binaryMutualInfoNat p) :=
      fun n => by rw [causalMutualInfo_bsc hp0 hp1 n, ofReal_div_natCast_add_one n]
    simp_rw [hrate_const]; rw [limsup_const]; dsimp only [p]
    rcases le_or_gt D (1 / 2 : ℝ) with hDhalf | hDgt
    · rw [min_eq_left hDhalf]
      exact (asymptoticCausalInfoRDF_uniformBool_ge hD hDhalf).trans le_self_add
    · rw [min_eq_right (le_of_lt hDgt), binaryMutualInfoNat_half, ENNReal.ofReal_zero]
      exact bot_le

end StabilityOfUniformBoolSource

section SourceCodingCounterexample

private theorem binaryMutualInfoNat_quarter_lt :
    binaryMutualInfoNat (1 / 4) < (1 / 2) * Real.log 2 := by
  unfold binaryMutualInfoNat
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hq : 1 / 2 < Real.qaryEntropyBase 2 (1 / 4) := by
    rw [Real.qaryEntropyBase_eq_logb]; norm_num [Real.logb_one]
    rw [(by norm_num : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹), Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num),
      (by norm_num : (3 / 4 : ℝ) = 3 * ((2 : ℝ) ^ (2 : ℕ))⁻¹),
      Real.logb_mul (by norm_num) (by norm_num), Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), Real.logb]
    have hlog3_lt : Real.log 3 < 2 * Real.log 2 := by
      rw [(by rw [Real.log_pow]; norm_num : (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)))]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hdiv_lt : Real.log 3 / Real.log 2 < 2 := by rw [div_lt_iff₀ hlog2_pos]; linarith
    linarith
  nlinarith

/-- **Disproof of Theorem 2.11 (`Source Coding Theorem`)**:
The universal direct causal source coding statement of Theorem 2.11 in `arXiv:1202.0895v1`
(claiming that every stable source with uniformly bounded distortion admits causal codes of
asymptotic rate $R > R^c(D)$ achieving expected distortion $\le D + \delta$) is false.
For an i.i.d. uniform binary source with Hamming distortion at $D = 1/4$, the source is
stable (`uniformBool_hamming_isStableSource`) and $R^c(1/4) \le I(1/4) < \frac{1}{2}\log 2$,
whereas by the Neuhoff–Gilbert causal lower bound
(`neuhoff_gilbert_causal_code_distortion_lower_bound`) any causal code with rate
$R \in (R^c(1/4), \frac{1}{2}\log 2)$ has expected distortion bounded strictly away from $1/4$. -/
theorem sourceCodingTheorem_false :
    ¬ (∀ (𝒳 𝒴 : ℕ → Type) [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]
      [∀ t, TopologicalSpace (𝒳 t)] [∀ t, TopologicalSpace (𝒴 t)]
      [∀ t, PolishSpace (𝒳 t)] [∀ t, PolishSpace (𝒴 t)]
      [∀ t, BorelSpace (𝒳 t)] [∀ t, BorelSpace (𝒴 t)]
      (μ : ∀ n, Measure (PrefixSpace 𝒳 n)) [∀ n, IsProbabilityMeasure (μ n)]
      (ρ : ∀ n, DistortionSeq 𝒳 𝒴 n),
      (∀ n i x y, 0 ≤ ρ n i x y) →
      (∃ k : ℝ, ∀ n i x y, ρ n i x y < k) →
      IsStableSource μ ρ →
      ∀ (D R δ : ℝ), 0 < D → 0 < δ →
        asymptoticCausalInfoRDF μ ρ D < ENNReal.ofReal R →
        ∀ᶠ n in atTop, ∃ (M : ℕ) (c : CausalCode 𝒳 𝒴 n M),
          0 < M ∧ (M : ℝ) ≤ Real.exp ((n + 1 : ℝ) * R) ∧
          ∫ x, avgDistortion (ρ n) x (c.reproduction x) ∂(μ n) ≤ D + δ) := by
  intro hthm
  have := instIsProbabilityMeasure_uniformBoolPrefixMeasure
  have : ∀ t : ℕ, PolishSpace ((fun _ : ℕ => Bool) t) := fun _ => inferInstance
  have hnonneg : ∀ n i (x y : BoolPrefix i.val), 0 ≤ hammingDistortionSeq n i x y :=
    fun n i x y => by rw [hammingDistortionSeq_apply]; split_ifs <;> norm_num
  have hbdd : ∃ k : ℝ, ∀ n i (x y : BoolPrefix i.val), hammingDistortionSeq n i x y < k :=
    ⟨2, fun n i x y => by rw [hammingDistortionSeq_apply]; split_ifs <;> norm_num⟩
  set I₀ : ℝ := binaryMutualInfoNat (1 / 4)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hI₀_nonneg : 0 ≤ I₀ := binaryMutualInfoNat_nonneg (by norm_num) (by norm_num)
  have hI₀_lt : I₀ < (1 / 2) * Real.log 2 := binaryMutualInfoNat_quarter_lt
  set R : ℝ := (I₀ + (1 / 2) * Real.log 2) / 2
  have hI₀_lt_R : I₀ < R := by dsimp only [R]; linarith
  have hR_lt_half : R < (1 / 2) * Real.log 2 := by dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_of_le_of_lt hI₀_nonneg hI₀_lt_R
  have hrdf_lt : asymptoticCausalInfoRDF uniformBoolPrefixMeasure hammingDistortionSeq (1 / 4) <
      ENNReal.ofReal R :=
    (asymptoticCausalInfoRDF_uniformBool_le (by norm_num)).trans_lt
      (by rw [(by norm_num : min (1 / 4 : ℝ) (1 / 2) = 1 / 4)]
          exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hI₀_lt_R)
  set δ : ℝ := ((1 / 2) * Real.log 2 - R) / (4 * Real.log 2)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  have hev := hthm (fun _ => Bool) (fun _ => Bool) uniformBoolPrefixMeasure hammingDistortionSeq
    hnonneg hbdd uniformBool_hamming_isStableSource (1 / 4) R δ (by norm_num) hδ_pos hrdf_lt
  rcases hev.exists with ⟨n, M, c, _, hM_le, hdist_le⟩
  have hlb := neuhoff_gilbert_causal_code_distortion_lower_bound (n := n) (M := M) (R := R) c hM_le
  have hdiff : (1 - R / Real.log 2) / 2 - ((1 / 4 : ℝ) + δ) = δ := by
    dsimp only [δ]; field_simp [ne_of_gt hlog2_pos]; ring
  linarith

end SourceCodingCounterexample

end Papers.arxiv_1202_0895
