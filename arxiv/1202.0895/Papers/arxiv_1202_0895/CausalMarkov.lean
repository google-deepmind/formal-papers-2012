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

public import Papers.arxiv_1202_0895.ChainRuleAndMarkov

import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Causal Markov Characterization (Lemma 2.3)

This module formalizes **Lemma 2.3** (`\label{lem1}`, Section 2.1) of Stavrou, Charalambous, and
Kourtellaris (`arXiv:1202.0895v1`), establishing the equivalence between causal kernel factorization
and conditional independence / directed-information conditions:

1. Almost-sure causal convolution factorization $q_{0,n}(dy^n; x^n) =
   \overrightarrow{q}_{0,n}(dy^n; x^n)$ $\mu_{0,n}$-a.s.
   (`ae_eq_causalConvolve_iff_jointMeasure_eq`).
2. Future-source conditional independence $Y_i \leftrightarrow (X^i, Y^{i-1}) \leftrightarrow
   X_{i+1}^n$ for $i = 0, \ldots, n - 1$.
3. Equality $I(X^n; Y^n) = I(X^n \to Y^n)$ (equivalent to (1), (2), (4) unconditionally when
   $I(X^n \to Y^n) < \infty$, and implied by (1), (2), (4) unconditionally).
4. Stepwise Markov chains $Y^i \leftrightarrow X^i \leftrightarrow X_{i+1}$ for
   $i = 0, \ldots, n - 1$ (`condMutualInfoRV_future_eq_zero_iff_past_markov`).

The unconditional equivalence `(1) ↔ (2) ↔ (4)` together with `(2) → (3)` is provided by
`causalChannel_equiv_uncond`, and the full four-way `List.TFAE` equivalence under
$I(X^n \to Y^n) \ne \infty$ is given by `causalMarkov_tfae_of_directedInfo_ne_top` (and
`causalMarkov_tfae_measure_of_directedInfo_ne_top` for general joint measures).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_1202_0895

section PrivateHelpers

private lemma condMutualInfoRV_comp_left_right_equiv {α α' β β' γ Ω : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β']
    [MeasurableSpace γ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (e₁ : α ≃ᵐ α') (e₂ : β ≃ᵐ β') :
    condMutualInfoRV (fun ω => e₁ (X ω)) (fun ω => e₂ (Y ω)) Z P =
      condMutualInfoRV X Y Z P := by
  have hle1 : condMutualInfoRV (fun ω => e₁ (X ω)) (fun ω => e₂ (Y ω)) Z P ≤
      condMutualInfoRV X Y Z P := by
    have h1 := condMutualInfoRV_comp_right_le (P := P) (g := fun p : β × γ => e₂ p.1)
      hX.aemeasurable hY.aemeasurable hZ.aemeasurable (e₂.measurable.comp measurable_fst)
    have h2 := condMutualInfoRV_comp_left_le (P := P) (f := fun p : α × γ => e₁ p.1)
      hX.aemeasurable (e₂.measurable.comp hY).aemeasurable hZ.aemeasurable
      (e₁.measurable.comp measurable_fst)
    exact h2.trans h1
  have hle2 : condMutualInfoRV X Y Z P ≤
      condMutualInfoRV (fun ω => e₁ (X ω)) (fun ω => e₂ (Y ω)) Z P := by
    have h1 := condMutualInfoRV_comp_right_le (P := P) (g := fun p : β' × γ => e₂.symm p.1)
      (e₁.measurable.comp hX).aemeasurable (e₂.measurable.comp hY).aemeasurable
      hZ.aemeasurable (e₂.symm.measurable.comp measurable_fst)
    have h2 := condMutualInfoRV_comp_left_le (P := P) (f := fun p : α' × γ => e₁.symm p.1)
      (e₁.measurable.comp hX).aemeasurable
      (e₂.symm.measurable.comp (e₂.measurable.comp hY)).aemeasurable hZ.aemeasurable
      (e₁.symm.measurable.comp measurable_fst)
    simpa [Function.comp_def] using h2.trans h1
  exact le_antisymm hle1 hle2

private lemma condMutualInfoRV_comp_cond_equiv {α β γ γ' Ω : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSpace γ'] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (e₃ : γ ≃ᵐ γ') :
    condMutualInfoRV X Y (fun ω => e₃ (Z ω)) P = condMutualInfoRV X Y Z P := by
  let ρ := P.map fun ω => (Z ω, (X ω, Y ω))
  let ρ' := P.map fun ω => (e₃ (Z ω), (X ω, Y ω))
  have hρ_meas : Measurable fun ω => (Z ω, (X ω, Y ω)) := hZ.prodMk (hX.prodMk hY)
  have hρ'_meas : Measurable fun ω => (e₃ (Z ω), (X ω, Y ω)) :=
    (e₃.measurable.comp hZ).prodMk (hX.prodMk hY)
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hρ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ρ' :=
    ⟨by rw [Measure.map_apply hρ'_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hρ' : ρ' = ρ.map (Prod.map e₃ id) := by
    rw [Measure.map_map (e₃.measurable.prodMap measurable_id) hρ_meas]
    rfl
  have hfst : ρ'.fst = ρ.fst.map e₃ := by
    rw [hρ', Measure.fst, Measure.map_map measurable_fst (e₃.measurable.prodMap measurable_id),
      Measure.fst, Measure.map_map e₃.measurable measurable_fst]
    rfl
  let κ' : ProbabilityTheory.Kernel γ' (α × β) :=
    ProbabilityTheory.Kernel.comap ρ.condKernel e₃.symm e₃.symm.measurable
  have hcomp : ρ' = ρ'.fst ⊗ₘ κ' := by
    rw [hfst, hρ']
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    ext s hs
    rw [Measure.map_apply (e₃.measurable.prodMap measurable_id) hs,
      Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs)
        e₃.measurable, Measure.compProd_apply ((e₃.measurable.prodMap measurable_id) hs)]
    refine lintegral_congr fun z => ?_
    rw [Kernel.comap_apply]
    simp only [MeasurableEquiv.symm_apply_apply]
    rfl
  have hae := eq_condKernel_of_measure_eq_compProd κ' hcomp
  have hmeas_mi : Measurable fun z : γ => mutualInfo (ρ.condKernel z) := by
    have heq : (fun z : γ => mutualInfo (ρ.condKernel z)) =
        fun z => klDiv (ρ.condKernel z)
          (ProbabilityTheory.Kernel.prod (ProbabilityTheory.Kernel.fst ρ.condKernel)
            (ProbabilityTheory.Kernel.snd ρ.condKernel) z) := by
      ext z
      rw [mutualInfo_def, ProbabilityTheory.Kernel.prod_apply,
        ProbabilityTheory.Kernel.fst_apply, ProbabilityTheory.Kernel.snd_apply]
      rfl
    rw [heq]
    exact ProbabilityTheory.Kernel.measurable_klDiv _ _
  have h1 : ∫⁻ z', mutualInfo (ρ'.condKernel z') ∂ρ'.fst =
      ∫⁻ z', mutualInfo (κ' z') ∂ρ'.fst :=
    lintegral_congr_ae (hae.mono fun z' hz' => congrArg mutualInfo hz'.symm)
  have h2 : ∫⁻ z', mutualInfo (κ' z') ∂ρ'.fst = ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst := by
    rw [hfst, lintegral_map (f := fun z' => mutualInfo (κ' z'))
      (hmeas_mi.comp e₃.symm.measurable) e₃.measurable]
    refine lintegral_congr fun z => ?_
    simp [κ']
  exact h1.trans h2

private lemma condMutualInfoRV_eq_zero_of_subsingleton_left {α β γ Ω : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Subsingleton α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hY : Measurable Y) (hZ : Measurable Z) :
    condMutualInfoRV X Y Z P = 0 := by
  let x₀ : α := Classical.arbitrary α
  have hX_eq : X = fun _ => x₀ := funext fun ω => Subsingleton.elim (X ω) x₀
  have hX_meas : Measurable X := by rw [hX_eq]; exact measurable_const
  refine condMutualInfoRV_eq_zero_of_indepFun hX_meas.aemeasurable hY.aemeasurable
    hZ.aemeasurable ?_
  rw [hX_eq]
  exact indepFun_const_left x₀ (fun ω => (Y ω, Z ω))

private def castIndex {𝒳 : ℕ → Type*} {a b : ℕ} (h : a = b) (x : 𝒳 a) : 𝒳 b := h ▸ x

private lemma castIndex_castIndex {𝒳 : ℕ → Type*} {a b c : ℕ} (h₁ : a = b) (h₂ : b = c)
    (x : 𝒳 a) :
    castIndex h₂ (castIndex h₁ x) = castIndex (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private lemma castIndex_rfl {𝒳 : ℕ → Type*} {a : ℕ} (x : 𝒳 a) :
    castIndex rfl x = x := rfl

private lemma castIndex_apply {𝒳 : ℕ → Type*} {ι : Type*} {idx : ι → ℕ}
    (f : ∀ j : ι, 𝒳 (idx j)) {j₁ j₂ : ι} (hj : j₁ = j₂) (h : idx j₁ = idx j₂) :
    castIndex h (f j₁) = f j₂ := by
  subst hj; rfl

private lemma castIndex_apply₂ {𝒳 : ℕ → Type*} {ι : Type*} {idx : ι → ℕ}
    (f : ∀ j : ι, 𝒳 (idx j)) {j₁ j₂ : ι} (hj : j₁ = j₂) {a : ℕ}
    (h₁ : idx j₁ = a) (h₂ : a = idx j₂) :
    castIndex h₂ (castIndex h₁ (f j₁)) = f j₂ := by
  subst hj; rw [castIndex_castIndex, castIndex_rfl]

private lemma measurable_castIndex {𝒳 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)]
    {a b : ℕ} (h : a = b) :
    Measurable (castIndex (𝒳 := 𝒳) h) := by
  subst h; exact measurable_id

private lemma finCastVal {n : ℕ} (j : Fin n) {k : ℕ} (hk : k = j.val) :
    Fin.mk k (hk ▸ j.isLt) = j :=
  Fin.ext hk

private abbrev SuffixSpace (𝒳 : ℕ → Type*) (i n : ℕ) : Type _ :=
  ∀ j : Fin (n - i), 𝒳 (i + 1 + j.val)

private def suffixProj {𝒳 : ℕ → Type*} {i n : ℕ} (x : PrefixSpace 𝒳 n) : SuffixSpace 𝒳 i n :=
  fun j => x ⟨i + 1 + j.val, by omega⟩

private lemma measurable_suffixProj {𝒳 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)]
    {i n : ℕ} :
    Measurable (suffixProj (𝒳 := 𝒳) (i := i) (n := n)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private def suffixSingleEquiv (𝒳 : ℕ → Type*) [∀ t, MeasurableSpace (𝒳 t)] (m : ℕ) :
    SuffixSpace 𝒳 m (m + 1) ≃ᵐ 𝒳 (m + 1) :=
  MeasurableEquiv.mk
    { toFun := fun s => castIndex (by omega : m + 1 + 0 = m + 1) (s (Fin.mk 0 (by omega)))
      invFun := fun x_last j => castIndex (by omega : m + 1 = m + 1 + j.val) x_last
      left_inv := fun s => by
        ext j; exact castIndex_apply₂ s (finCastVal j (by omega : 0 = j.val)) _ _
      right_inv := fun x_last => by
        dsimp only; rw [castIndex_castIndex, castIndex_rfl] }
    (by
      dsimp only [Equiv.coe_fn_mk]
      exact (measurable_castIndex (𝒳 := 𝒳) _).comp (measurable_pi_apply _))
    (by
      dsimp only [Equiv.coe_fn_symm_mk]
      exact Measurable.of_eval fun _ => (measurable_castIndex (𝒳 := 𝒳) _).comp measurable_id)

private def suffixSuccEquiv (𝒳 : ℕ → Type*) [∀ t, MeasurableSpace (𝒳 t)]
    {i m : ℕ} (hi : i ≤ m) :
    SuffixSpace 𝒳 i (m + 1) ≃ᵐ SuffixSpace 𝒳 i m × 𝒳 (m + 1) :=
  MeasurableEquiv.mk
    { toFun := fun s =>
        (fun j : Fin (m - i) => s (Fin.mk j.val (by omega)),
          castIndex (by omega : i + 1 + (m - i) = m + 1) (s (Fin.mk (m - i) (by omega))))
      invFun := fun p j =>
        if hj : j.val < m - i then p.1 (Fin.mk j.val hj)
        else castIndex (by omega : m + 1 = i + 1 + j.val) p.2
      left_inv := fun s => by
        ext j; dsimp only; split_ifs with hj
        · rfl
        · exact castIndex_apply₂ s (finCastVal j (by omega : m - i = j.val)) _ _
      right_inv := fun ⟨s', x_last⟩ => by
        ext j
        · simp [j.isLt]
        · dsimp only
          rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl _)),
            castIndex_castIndex, castIndex_rfl] }
    (by
      dsimp only [Equiv.coe_fn_mk]
      exact (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
        ((measurable_castIndex (𝒳 := 𝒳) _).comp (measurable_pi_apply _)))
    (by
      dsimp only [Equiv.coe_fn_symm_mk]
      refine Measurable.of_eval fun j => ?_
      split_ifs with hj
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact (measurable_castIndex (𝒳 := 𝒳) _).comp measurable_snd)

private def prefixSuffixEquiv (𝒳 : ℕ → Type*) [∀ t, MeasurableSpace (𝒳 t)]
    {i m : ℕ} (hi : i ≤ m) :
    PrefixSpace 𝒳 i × SuffixSpace 𝒳 i m ≃ᵐ PrefixSpace 𝒳 m :=
  MeasurableEquiv.mk
    { toFun := fun p k =>
        if hk : k.val ≤ i then p.1 (Fin.mk k.val (Nat.lt_succ_of_le hk))
        else castIndex (by omega : i + 1 + (k.val - (i + 1)) = k.val)
          (p.2 (Fin.mk (k.val - (i + 1)) (by omega)))
      invFun := fun x => (prefixTrunc hi x, suffixProj x)
      left_inv := fun ⟨u, s⟩ => by
        ext j
        · have hj : j.val ≤ i := Nat.le_of_lt_succ j.isLt
          simp [prefixTrunc_apply, hj]
        · dsimp only [suffixProj]; split_ifs with hk
          · omega
          · exact castIndex_apply s (finCastVal j (by omega : i + 1 + j.val - (i + 1) = j.val)) _
      right_inv := fun x => by
        ext k; dsimp only [suffixProj]; split_ifs with hk
        · simp [prefixTrunc_apply]
        · exact castIndex_apply x (finCastVal k (by omega : i + 1 + (k.val - (i + 1)) = k.val)) _ }
    (by
      dsimp only [Equiv.coe_fn_mk]
      refine Measurable.of_eval fun k => ?_; split_ifs with hk
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact (measurable_castIndex (𝒳 := 𝒳) _).comp
          ((measurable_pi_apply _).comp measurable_snd))
    ((measurable_prefixTrunc hi).prodMk measurable_suffixProj)

private def suffixSplitEquiv (𝒳 : ℕ → Type*) [∀ t, MeasurableSpace (𝒳 t)]
    {k i m : ℕ} (hk : k ≤ i) (hi : i < m) :
    SuffixSpace 𝒳 k m ≃ᵐ (SuffixSpace 𝒳 k i × 𝒳 (i + 1)) × SuffixSpace 𝒳 (i + 1) m :=
  MeasurableEquiv.mk
    { toFun := fun s =>
        ((fun j : Fin (i - k) => s (Fin.mk j.val (by omega)),
          castIndex (by omega : k + 1 + (i - k) = i + 1) (s (Fin.mk (i - k) (by omega)))),
          fun j : Fin (m - (i + 1)) =>
            castIndex (by omega : k + 1 + (i - k + 1 + j.val) = i + 1 + 1 + j.val)
              (s (Fin.mk (i - k + 1 + j.val) (by omega))))
      invFun := fun p j =>
        if h1 : j.val < i - k then p.1.1 (Fin.mk j.val h1)
        else if h2 : j.val = i - k then castIndex (by omega : i + 1 = k + 1 + j.val) p.1.2
        else castIndex (by omega : i + 1 + 1 + (j.val - (i - k + 1)) = k + 1 + j.val)
          (p.2 (Fin.mk (j.val - (i - k + 1)) (by omega)))
      left_inv := fun s => by
        ext j; dsimp only; split_ifs with h1 h2
        · rfl
        · exact castIndex_apply₂ s (finCastVal j h2.symm) _ _
        · exact castIndex_apply₂ s
            (finCastVal j (by omega : i - k + 1 + (j.val - (i - k + 1)) = j.val)) _ _
      right_inv := fun ⟨⟨s₁, x_mid⟩, s₂⟩ => by
        ext j
        · simp [j.isLt]
        · dsimp only
          rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl _)),
            dite_eq_left_of_eq_true (eq_true rfl), castIndex_castIndex, castIndex_rfl]
        · dsimp only
          have h1 : ¬ (i - k + 1 + j.val < i - k) := by omega
          have h2 : ¬ (i - k + 1 + j.val = i - k) := by omega
          rw [dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_right_of_eq_false (eq_false h2)]
          exact castIndex_apply₂ s₂
            (finCastVal j (by omega : i - k + 1 + j.val - (i - k + 1) = j.val)) _ _ }
    (by
      dsimp only [Equiv.coe_fn_mk]
      exact ((Measurable.of_eval fun _ =>
          measurable_pi_apply (X := fun j : Fin (m - k) => 𝒳 (k + 1 + j.val)) _).prodMk
        ((measurable_castIndex (𝒳 := 𝒳) _).comp
          (measurable_pi_apply (X := fun j : Fin (m - k) => 𝒳 (k + 1 + j.val)) _))).prodMk
        (Measurable.of_eval fun _ =>
          (measurable_castIndex (𝒳 := 𝒳) _).comp
            (measurable_pi_apply (X := fun j : Fin (m - k) => 𝒳 (k + 1 + j.val)) _)))
    (by
      dsimp only [Equiv.coe_fn_symm_mk]
      refine Measurable.of_eval fun j => ?_; split_ifs with h1 h2
      · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
      · exact (measurable_castIndex (𝒳 := 𝒳) _).comp (measurable_snd.comp measurable_fst)
      · exact (measurable_castIndex (𝒳 := 𝒳) _).comp ((measurable_pi_apply _).comp measurable_snd))

private def pastSuccEquiv (𝒴 : ℕ → Type*) [∀ t, MeasurableSpace (𝒴 t)] (r : ℕ) :
    PastSpace 𝒴 (r + 1) ≃ᵐ PastSpace 𝒴 r × 𝒴 r :=
  MeasurableEquiv.mk
    { toFun := fun y => (fun k : Fin r => y k.castSucc, y (Fin.last r))
      invFun := fun p => Fin.snoc (α := fun k : Fin (r + 1) => 𝒴 k.val) p.1 p.2
      left_inv := fun y => by
        ext k; refine Fin.lastCases ?_ ?_ k
        · exact Fin.snoc_last (α := fun j : Fin (r + 1) => 𝒴 j.val)
            (y (Fin.last r)) (fun j : Fin r => y j.castSucc)
        · intro j
          exact Fin.snoc_castSucc (α := fun j : Fin (r + 1) => 𝒴 j.val)
            (y (Fin.last r)) (fun j : Fin r => y j.castSucc) j
      right_inv := fun ⟨u, y_last⟩ => by
        ext k
        · exact Fin.snoc_castSucc (α := fun j : Fin (r + 1) => 𝒴 j.val) y_last u k
        · exact Fin.snoc_last (α := fun j : Fin (r + 1) => 𝒴 j.val) y_last u }
    ((Measurable.of_eval fun _ => measurable_pi_apply _).prodMk (measurable_pi_apply _))
    (Measurable.of_eval fun k => by
      dsimp only [Equiv.coe_fn_symm_mk]
      refine Fin.lastCases ?_ ?_ k
      · rw [show (fun p : PastSpace 𝒴 r × 𝒴 r =>
            Fin.snoc (α := fun j : Fin (r + 1) => 𝒴 j.val) p.1 p.2 (Fin.last r)) = Prod.snd from
          funext fun p => Fin.snoc_last (α := fun j : Fin (r + 1) => 𝒴 j.val) p.2 p.1]
        exact measurable_snd
      · intro j
        rw [show (fun p : PastSpace 𝒴 r × 𝒴 r =>
            Fin.snoc (α := fun l : Fin (r + 1) => 𝒴 l.val) p.1 p.2 j.castSucc) =
            fun p => p.1 j from
          funext fun p => Fin.snoc_castSucc (α := fun l : Fin (r + 1) => 𝒴 l.val) p.2 p.1 j]
        exact (measurable_pi_apply j).comp measurable_fst)

end PrivateHelpers

section CausalMarkovEquivalence

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

instance instIsProbabilityMeasure_jointMeasure_markov
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q₀ₙ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) [IsMarkovKernel q₀ₙ] :
    IsProbabilityMeasure (jointMeasure μ q₀ₙ) := by
  rw [jointMeasure_def]; infer_instance

private lemma condMutualInfoRV_congr_measure {α β γ Ω : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSpace Ω]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P₁ P₂ : Measure Ω} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂] (h : P₁ = P₂) :
    condMutualInfoRV X Y Z P₁ = condMutualInfoRV X Y Z P₂ := by
  subst h; rfl

private lemma directedInfo_congr_measure
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)] {n : ℕ}
    {P₁ P₂ : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)}
    [IsFiniteMeasure P₁] [IsFiniteMeasure P₂] (h : P₁ = P₂) :
    directedInfo P₁ = directedInfo P₂ := by
  subst h; rfl

private lemma causalMutualInfo_eq_mutualInfo_jointMeasure
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q₀ₙ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) [IsMarkovKernel q₀ₙ] :
    causalMutualInfo μ q₀ₙ = mutualInfo (jointMeasure μ q₀ₙ) := by
  rw [causalMutualInfo_def, mutualInfo_def, productMeasure_def,
    jointMeasure_fst μ q₀ₙ, jointMeasure_snd μ q₀ₙ]

/-- **Lemma 2.3(1) joint-measure characterization**: Under a source probability measure $\mu$
and Markov channel $q_{0,n}$, $q_{0,n}(dy^n; x^n) = \overrightarrow{q}_{0,n}(dy^n; x^n)$
$\mu$-a.s. if and only if the induced joint probability measures coincide:
$\mu \otimes_m q_{0,n} = \mu \otimes_m \overrightarrow{q}_{0,n}$. -/
theorem ae_eq_causalConvolve_iff_jointMeasure_eq
    [∀ t, StandardBorelSpace (𝒴 t)] [∀ t, Nonempty (𝒴 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q₀ₙ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) [IsMarkovKernel q₀ₙ]
    (q : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)] :
    (∀ᵐ x ∂μ, q₀ₙ x = causalConvolve q x) ↔
      jointMeasure μ q₀ₙ = jointMeasure μ (causalConvolve q) := by
  rw [jointMeasure_def, jointMeasure_def]
  refine ⟨fun hae => ?_, fun hjoint => ?_⟩
  · ext s hs
    rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  · have h1 := ProbabilityTheory.condKernel_compProd μ q₀ₙ
    have h2 := ProbabilityTheory.condKernel_compProd μ (causalConvolve q)
    have hcond : ∀ (ρ₁ ρ₂ : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)),
        [IsFiniteMeasure ρ₁] → [IsFiniteMeasure ρ₂] → ρ₁ = ρ₂ →
          ρ₁.condKernel = ρ₂.condKernel := by
      rintro ρ₁ _ _ _ rfl; rfl
    have hck := hcond (μ ⊗ₘ q₀ₙ) (μ ⊗ₘ causalConvolve q) hjoint
    filter_upwards [h1, h2] with x hx1 hx2
    rw [← hx1, hck, hx2]

/-- **Lemma 2.3(2) $\leftrightarrow$ (4)**: For any joint probability measure $P$ on
$\mathcal{X}_{0,n} \times \mathcal{Y}_{0,n}$, the future-input conditional independence
$Y_i \leftrightarrow (X^i, Y^{i-1}) \leftrightarrow X_{i+1}^n$ holds for all
$i = 0, \ldots, n - 1$ if and only if the stepwise Markov chain
$Y^i \leftrightarrow X^i \leftrightarrow X_{i+1}$ holds for all $i = 0, \ldots, n - 1$. -/
theorem condMutualInfoRV_future_eq_zero_iff_past_markov
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)] {n : ℕ}
    (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) [IsProbabilityMeasure P] :
    (∀ i : Fin n,
      condMutualInfoRV
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          z.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          fun j : Fin (n - i.val) => z.1 ⟨i.val + 1 + j.val, by omega⟩)
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          (prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1,
            fun k : Fin i.val => z.2 ⟨k.val, by omega⟩))
        P = 0) ↔
    (∀ i : Fin n,
      condMutualInfoRV
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2)
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => z.1 ⟨i.val + 1, by omega⟩)
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1)
        P = 0) := by
  refine ⟨fun h2 i => ?_, fun h4 i => ?_⟩
  · have hind : ∀ (r : ℕ) (hr : r ≤ i.val + 1),
        condMutualInfoRV (fun z => fun k : Fin r => z.2 ⟨k.val, by omega⟩)
          (fun z => z.1 ⟨i.val + 1, by omega⟩)
          (fun z => prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1) P = 0 := by
      intro r
      induction r with
      | zero =>
          intro _
          exact condMutualInfoRV_eq_zero_of_subsingleton_left
            ((measurable_pi_apply _).comp measurable_fst)
            ((measurable_prefixTrunc _).comp measurable_fst)
      | succ r ih =>
          intro hr1
          have hj : r ≤ i.val := by omega
          let Ypast : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PastSpace 𝒴 r :=
            fun z k => z.2 ⟨k.val, by omega⟩
          let Yr : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → 𝒴 r := fun z => z.2 ⟨r, by omega⟩
          let Xnext : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → 𝒳 (i.val + 1) :=
            fun z => z.1 ⟨i.val + 1, by omega⟩
          let Xi : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒳 i.val :=
            fun z => prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1
          have hYpast : Measurable Ypast :=
            Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd
          have hYr : Measurable Yr := (measurable_pi_apply _).comp measurable_snd
          have hXnext : Measurable Xnext := (measurable_pi_apply _).comp measurable_fst
          have hXi : Measurable Xi := (measurable_prefixTrunc _).comp measurable_fst
          have hYpast1 : Measurable
              (fun (z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) (k : Fin (r + 1)) =>
                z.2 ⟨k.val, by omega⟩) :=
            Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd
          have heq1 := condMutualInfoRV_comp_left_right_equiv (P := P)
            hYpast1 hXnext hXi (pastSuccEquiv 𝒴 r) (MeasurableEquiv.refl (𝒳 (i.val + 1)))
          have hleft1 : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
              (pastSuccEquiv 𝒴 r) (fun k : Fin (r + 1) => z.2 ⟨k.val, by omega⟩)) =
              fun z => (Ypast z, Yr z) := by
            funext z; ext <;> rfl
          rw [hleft1] at heq1
          simp only [MeasurableEquiv.refl_apply] at heq1
          rw [← heq1, condMutualInfoRV_comm (hYpast.prodMk hYr).aemeasurable
            hXnext.aemeasurable hXi.aemeasurable,
            condMutualInfoRV_prod_right_eq_add hXnext.aemeasurable
              hYpast.aemeasurable hYr.aemeasurable hXi.aemeasurable,
            condMutualInfoRV_comm hXnext.aemeasurable hYpast.aemeasurable hXi.aemeasurable,
            ih (by omega), zero_add,
            condMutualInfoRV_comm hXnext.aemeasurable hYr.aemeasurable
              (hYpast.prodMk hXi).aemeasurable]
          let j : Fin n := ⟨r, by omega⟩
          let Xr : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒳 r :=
            fun z => prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt j.isLt)) z.1
          let Xsuf_mid : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → SuffixSpace 𝒳 r i.val :=
            fun z s => z.1 ⟨r + 1 + s.val, by omega⟩
          let Xsuf_tail : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → SuffixSpace 𝒳 (i.val + 1) n :=
            fun z s => z.1 ⟨i.val + 1 + 1 + s.val, by omega⟩
          have hXr : Measurable Xr := (measurable_prefixTrunc _).comp measurable_fst
          have hXsuf_mid : Measurable Xsuf_mid :=
            Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst
          have hXsuf_tail : Measurable Xsuf_tail :=
            Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst
          have hXsuf_all : Measurable
              (fun (z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) (s : Fin (n - r)) =>
                z.1 ⟨r + 1 + s.val, by omega⟩) :=
            Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst
          have hstep_split :
              condMutualInfoRV Yr Xnext (fun z => (Xsuf_mid z, (Xr z, Ypast z))) P = 0 := by
            have h2j := h2 j
            have heq2 := condMutualInfoRV_comp_left_right_equiv (P := P) hYr
              hXsuf_all (hXr.prodMk hYpast) (MeasurableEquiv.refl (𝒴 r))
              (suffixSplitEquiv 𝒳 hj i.isLt)
            have hright2 : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
                (suffixSplitEquiv 𝒳 hj i.isLt)
                  (fun s : Fin (n - r) => z.1 ⟨r + 1 + s.val, by omega⟩)) =
                fun z => ((Xsuf_mid z, Xnext z), Xsuf_tail z) := by
              funext z
              dsimp only [suffixSplitEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
                Xsuf_mid, Xnext, Xsuf_tail]
              refine Prod.ext (Prod.ext rfl ?_) ?_
              · exact castIndex_apply (ι := Fin (n + 1)) (idx := Fin.val) z.1
                  (finCastVal ⟨i.val + 1, by omega⟩ (by omega : r + 1 + (i.val - r) = i.val + 1)) _
              · funext s
                exact castIndex_apply (ι := Fin (n + 1)) (idx := Fin.val) z.1
                  (finCastVal ⟨i.val + 1 + 1 + s.val, by omega⟩
                    (by omega : r + 1 + (i.val - r + 1 + s.val) = i.val + 1 + 1 + s.val)) _
            rw [hright2] at heq2
            have h2j' : condMutualInfoRV Yr
                (fun z => ((Xsuf_mid z, Xnext z), Xsuf_tail z))
                (fun z => (Xr z, Ypast z)) P = 0 := heq2.trans h2j
            rw [condMutualInfoRV_prod_right_eq_add hYr.aemeasurable
                (hXsuf_mid.prodMk hXnext).aemeasurable hXsuf_tail.aemeasurable
                (hXr.prodMk hYpast).aemeasurable,
              condMutualInfoRV_prod_right_eq_add hYr.aemeasurable
                hXsuf_mid.aemeasurable hXnext.aemeasurable
                (hXr.prodMk hYpast).aemeasurable] at h2j'
            exact (add_eq_zero.mp (add_eq_zero.mp h2j').1).2
          let eCond : (SuffixSpace 𝒳 r i.val × (PrefixSpace 𝒳 r × PastSpace 𝒴 r)) ≃ᵐ
              (PastSpace 𝒴 r × PrefixSpace 𝒳 i.val) :=
            MeasurableEquiv.mk
              { toFun := fun p => (p.2.2, prefixSuffixEquiv 𝒳 hj (p.2.1, p.1))
                invFun := fun q =>
                  (((prefixSuffixEquiv 𝒳 hj).symm q.2).2,
                    (((prefixSuffixEquiv 𝒳 hj).symm q.2).1, q.1))
                left_inv := fun ⟨s, ⟨u, y⟩⟩ => by
                  dsimp only
                  have hl := (prefixSuffixEquiv 𝒳 hj).symm_apply_apply (u, s)
                  exact Prod.ext
                    (congrArg (Prod.snd : PrefixSpace 𝒳 r × SuffixSpace 𝒳 r i.val → _) hl)
                    (Prod.ext
                      (congrArg (Prod.fst : PrefixSpace 𝒳 r × SuffixSpace 𝒳 r i.val → _) hl) rfl)
                right_inv := fun ⟨y, x⟩ => by
                  dsimp only
                  exact Prod.ext rfl ((prefixSuffixEquiv 𝒳 hj).right_inv x) }
              ((measurable_snd.comp measurable_snd).prodMk
                ((prefixSuffixEquiv 𝒳 hj).measurable.comp
                  ((measurable_fst.comp measurable_snd).prodMk measurable_fst)))
              (((measurable_snd.comp ((prefixSuffixEquiv 𝒳 hj).symm.measurable.comp
                measurable_snd)).prodMk
                ((measurable_fst.comp ((prefixSuffixEquiv 𝒳 hj).symm.measurable.comp
                  measurable_snd)).prodMk measurable_fst)))
          have heq3 := condMutualInfoRV_comp_cond_equiv (P := P) hYr hXnext
            (hXsuf_mid.prodMk (hXr.prodMk hYpast)) eCond
          have hZ3 : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
              eCond (Xsuf_mid z, (Xr z, Ypast z))) =
              fun z => (Ypast z, Xi z) := by
            funext z
            simp only [eCond, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
              prefixSuffixEquiv, Xsuf_mid, Xr, Xi, Ypast]
            refine Prod.ext rfl ?_
            ext k
            dsimp only
            split_ifs with hk
            · simp [prefixTrunc_apply]
            · rw [prefixTrunc_apply]
              exact castIndex_apply (ι := Fin (n + 1)) (idx := Fin.val)
                (j₁ := ⟨r + 1 + (k.val - (r + 1)), by omega⟩) (j₂ := ⟨k.val, by omega⟩) z.1
                (Fin.ext (show r + 1 + (k.val - (r + 1)) = k.val by omega)) _
          rw [hZ3] at heq3
          exact heq3.trans hstep_split
    have hfinal := hind (i.val + 1) (le_refl _)
    have hYeq : (fun (z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) (k : Fin (i.val + 1)) =>
        z.2 ⟨k.val, by omega⟩) =
        fun z => prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2 := by
      ext z k; simp [prefixTrunc_apply]
    rw [hYeq] at hfinal
    exact hfinal
  · have hind : ∀ (m : ℕ) (hm0 : i.val + 1 ≤ m) (hmn : m ≤ n),
        condMutualInfoRV (fun z => prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2)
          (fun z => fun s : Fin (m - i.val) =>
            z.1 ⟨i.val + 1 + s.val, by have := s.isLt; omega⟩)
          (fun z => prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1) P = 0 := by
      intro m
      induction m with
      | zero => intro h0; omega
      | succ m ih =>
          intro hm1 hmn
          let Yi : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒴 i.val :=
            fun z => prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2
          let Xi : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒳 i.val :=
            fun z => prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1
          have hYi : Measurable Yi := (measurable_prefixTrunc _).comp measurable_snd
          have hXi : Measurable Xi := (measurable_prefixTrunc _).comp measurable_fst
          by_cases hbase : m = i.val
          · subst hbase
            have hSuf1 : Measurable
                (fun (z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) (s : Fin (i.val + 1 - i.val)) =>
                  z.1 ⟨i.val + 1 + s.val, by have := s.isLt; omega⟩) :=
              Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst
            have heq := condMutualInfoRV_comp_left_right_equiv (P := P) hYi
              hSuf1 hXi (MeasurableEquiv.refl (PrefixSpace 𝒴 i.val))
              (suffixSingleEquiv 𝒳 i.val)
            have hright : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
                (suffixSingleEquiv 𝒳 i.val)
                  (fun s : Fin (i.val + 1 - i.val) =>
                    z.1 ⟨i.val + 1 + s.val, by have := s.isLt; omega⟩)) =
                fun z => z.1 ⟨i.val + 1, by omega⟩ := by
              funext z
              dsimp only [suffixSingleEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
              exact castIndex_apply (ι := Fin (n + 1)) (idx := Fin.val) z.1
                (finCastVal ⟨i.val + 1, by omega⟩ (by omega : i.val + 1 + 0 = i.val + 1)) _
            rw [hright] at heq
            exact heq.symm.trans (h4 i)
          · have him : i.val + 1 ≤ m := by omega
            have hi_le_m : i.val ≤ m := Nat.le_of_succ_le him
            let Xsuf : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → SuffixSpace 𝒳 i.val m :=
              fun z s => z.1 ⟨i.val + 1 + s.val, by have := s.isLt; omega⟩
            let Xnext : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → 𝒳 (m + 1) :=
              fun z => z.1 ⟨m + 1, by omega⟩
            have hXsuf : Measurable Xsuf :=
              Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst
            have hXnext : Measurable Xnext := (measurable_pi_apply _).comp measurable_fst
            have hSufm1 : Measurable
                (fun (z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) (s : Fin (m + 1 - i.val)) =>
                  z.1 ⟨i.val + 1 + s.val, by have := s.isLt; omega⟩) :=
              Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst
            have heq := condMutualInfoRV_comp_left_right_equiv (P := P) hYi
              hSufm1 hXi (MeasurableEquiv.refl (PrefixSpace 𝒴 i.val))
              (suffixSuccEquiv 𝒳 hi_le_m)
            have hright : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
                (suffixSuccEquiv 𝒳 hi_le_m)
                  (fun s : Fin (m + 1 - i.val) =>
                    z.1 ⟨i.val + 1 + s.val, by have := s.isLt; omega⟩)) =
                fun z => (Xsuf z, Xnext z) := by
              funext z
              dsimp only [suffixSuccEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
                Xsuf, Xnext]
              refine Prod.ext rfl ?_
              exact castIndex_apply (ι := Fin (n + 1)) (idx := Fin.val) z.1
                (finCastVal ⟨m + 1, by omega⟩ (by omega : i.val + 1 + (m - i.val) = m + 1)) _
            rw [hright] at heq
            simp only [MeasurableEquiv.refl_apply] at heq
            rw [← heq, condMutualInfoRV_prod_right_eq_add hYi.aemeasurable
              hXsuf.aemeasurable hXnext.aemeasurable hXi.aemeasurable,
              ih him (Nat.le_of_succ_le hmn), zero_add]
            let j : Fin n := ⟨m, hmn⟩
            let Xm : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒳 m :=
              fun z => prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt j.isLt)) z.1
            let Ym : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒴 m :=
              fun z => prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt j.isLt)) z.2
            have hXm : Measurable Xm := (measurable_prefixTrunc _).comp measurable_fst
            have hYm : Measurable Ym := (measurable_prefixTrunc _).comp measurable_snd
            have heq_cond := condMutualInfoRV_comp_cond_equiv (P := P) hYi hXnext
              (hXsuf.prodMk hXi) (MeasurableEquiv.prodComm.trans (prefixSuffixEquiv 𝒳 hi_le_m))
            have hZ_cond : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
                (MeasurableEquiv.prodComm.trans (prefixSuffixEquiv 𝒳 hi_le_m))
                  (Xsuf z, Xi z)) =
                fun z => Xm z := by
              funext z
              dsimp only [MeasurableEquiv.coe_trans, Function.comp_apply,
                MeasurableEquiv.prodComm, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
                Equiv.prodComm_apply, prefixSuffixEquiv, Xsuf, Xi, Xm]
              ext k
              split_ifs with hk
              · simp [prefixTrunc_apply]
              · rw [prefixTrunc_apply]
                exact castIndex_apply (ι := Fin (n + 1)) (idx := Fin.val)
                  (j₁ := ⟨i.val + 1 + (k.val - (i.val + 1)), by omega⟩)
                  (j₂ := ⟨k.val, by omega⟩) z.1
                  (Fin.ext (show i.val + 1 + (k.val - (i.val + 1)) = k.val by omega)) _
            rw [hZ_cond] at heq_cond
            rw [← heq_cond]
            have hle := condMutualInfoRV_comp_left_le (P := P)
              hYm.aemeasurable hXnext.aemeasurable hXm.aemeasurable
              (f := fun p : PrefixSpace 𝒴 m × PrefixSpace 𝒳 m => prefixTrunc hi_le_m p.1)
              ((measurable_prefixTrunc hi_le_m).comp measurable_fst)
            have hYi_eq : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
                prefixTrunc hi_le_m (Ym z)) = Yi := by
              ext z k; simp [Ym, Yi, prefixTrunc_apply]
            rw [hYi_eq, h4 j] at hle
            exact le_zero_iff.mp hle
    have hfull := hind n i.isLt (le_refl n)
    let Ypast : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PastSpace 𝒴 i.val :=
      fun z k => z.2 ⟨k.val, by omega⟩
    let Yi_sym : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → 𝒴 i.val :=
      fun z => z.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let Xsuf : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → SuffixSpace 𝒳 i.val n :=
      fun z j => z.1 ⟨i.val + 1 + j.val, by omega⟩
    let Xi : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒳 i.val :=
      fun z => prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1
    have hYpast : Measurable Ypast :=
      Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd
    have hYi_sym : Measurable Yi_sym := (measurable_pi_apply _).comp measurable_snd
    have hXsuf : Measurable Xsuf :=
      Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst
    have hXi : Measurable Xi := (measurable_prefixTrunc _).comp measurable_fst
    let Yi_pref : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒴 i.val :=
      fun z => prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2
    have hYi_pref : Measurable Yi_pref := (measurable_prefixTrunc _).comp measurable_snd
    have heq := condMutualInfoRV_comp_left_right_equiv (P := P)
      hYi_pref hXsuf hXi
      (pastSuccEquiv 𝒴 i.val) (MeasurableEquiv.refl (SuffixSpace 𝒳 i.val n))
    have hleft : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        (pastSuccEquiv 𝒴 i.val) (Yi_pref z)) =
        fun z => (Ypast z, Yi_sym z) := by
      funext z; ext <;> simp [pastSuccEquiv, Ypast, Yi_sym, Yi_pref, prefixTrunc_apply]
    rw [hleft] at heq
    have hfull' : condMutualInfoRV (fun z => (Ypast z, Yi_sym z)) Xsuf Xi P = 0 :=
      heq.trans hfull
    have hcond_swap : condMutualInfoRV Xsuf Yi_sym (fun z => (Ypast z, Xi z)) P =
        condMutualInfoRV Yi_sym Xsuf (fun z => (Xi z, Ypast z)) P := by
      rw [condMutualInfoRV_comm hXsuf.aemeasurable hYi_sym.aemeasurable
        (hYpast.prodMk hXi).aemeasurable]
      exact condMutualInfoRV_comp_cond_equiv (P := P) hYi_sym hXsuf
        (hXi.prodMk hYpast) MeasurableEquiv.prodComm
    rw [condMutualInfoRV_comm (hYpast.prodMk hYi_sym).aemeasurable
        hXsuf.aemeasurable hXi.aemeasurable,
      condMutualInfoRV_prod_right_eq_add hXsuf.aemeasurable
        hYpast.aemeasurable hYi_sym.aemeasurable hXi.aemeasurable,
      hcond_swap] at hfull'
    exact (add_eq_zero.mp hfull').2

private lemma condMutualInfoRV_eq_zero_iff_ae_condKernel_eq_prod
    {α β γ Ω : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    condMutualInfoRV X Y Z P = 0 ↔
      let ρ := P.map fun ω => (Z ω, (X ω, Y ω))
      ∀ᵐ z ∂ρ.fst, ρ.condKernel z = (ρ.condKernel z).fst.prod (ρ.condKernel z).snd := by
  dsimp only
  let ρ := P.map fun ω => (Z ω, (X ω, Y ω))
  have hρ_meas : Measurable fun ω => (Z ω, (X ω, Y ω)) := hZ.prodMk (hX.prodMk hY)
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hρ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmeas_mi : Measurable fun z : γ => mutualInfo (ρ.condKernel z) := by
    have heq : (fun z : γ => mutualInfo (ρ.condKernel z)) =
        fun z => klDiv (ρ.condKernel z)
          (ProbabilityTheory.Kernel.prod (ProbabilityTheory.Kernel.fst ρ.condKernel)
            (ProbabilityTheory.Kernel.snd ρ.condKernel) z) := by
      ext z
      rw [mutualInfo_def, ProbabilityTheory.Kernel.prod_apply,
        ProbabilityTheory.Kernel.fst_apply, ProbabilityTheory.Kernel.snd_apply]
      rfl
    rw [heq]
    exact ProbabilityTheory.Kernel.measurable_klDiv _ _
  rw [condMutualInfoRV_def]
  change (∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst) = 0 ↔ _
  rw [lintegral_eq_zero_iff hmeas_mi]
  refine ⟨fun hae => ?_, fun hae => ?_⟩
  · filter_upwards [hae] with z hz
    exact (mutualInfo_eq_zero_iff (ρ := ρ.condKernel z)).mp hz
  · filter_upwards [hae] with z hz
    exact (mutualInfo_eq_zero_iff (ρ := ρ.condKernel z)).mpr hz

omit [∀ t, MeasurableSpace (𝒳 t)] in
private lemma prefixTrunc_le_refl_id {n : ℕ} : prefixTrunc (𝒳 := 𝒳) (le_refl n) = id := by
  ext x i; simp [prefixTrunc_apply]

omit [∀ t, MeasurableSpace (𝒳 t)] in
private lemma prefixPrev_comp_prefixTrunc {m n : ℕ} (hm : m + 1 ≤ n) :
    prefixPrev (𝒳 := 𝒳) ∘ prefixTrunc hm = prefixTrunc (Nat.le_of_succ_le hm) := by
  ext x i; simp [prefixPrev_apply, prefixTrunc_apply]

omit [∀ t, MeasurableSpace (𝒳 t)] in
private lemma prefixPrev_comp_snocPrefix {m : ℕ} :
    (prefixPrev (𝒳 := 𝒳) (m := m)) ∘ (snocPrefix (𝒴 := 𝒳) (m := m)) = Prod.fst := by
  ext p k
  simp only [Function.comp_apply, prefixPrev_apply, snocPrefix_apply_castSucc]

omit [∀ t, MeasurableSpace (𝒴 t)] in
private lemma snocPrefix_prefixPrev_last {m : ℕ} (y : PrefixSpace 𝒴 (m + 1)) :
    snocPrefix (prefixPrev y, y (Fin.last (m + 1))) = y := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · exact snocPrefix_apply_last _
  · intro j; rw [snocPrefix_apply_castSucc]; simp [prefixPrev_apply]

private lemma compProd_comap_swap_arrangement {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    (η : Kernel (β × α) γ) [IsSFiniteKernel η] :
    (μ ⊗ₘ (κ ⊗ₖ (η.comap Prod.swap measurable_swap))).map
        (fun p : α × (β × γ) => ((p.2.1, p.1), p.2.2)) =
      ((μ ⊗ₘ κ).map Prod.swap) ⊗ₘ η := by
  have hmeas : Measurable (fun p : α × (β × γ) => ((p.2.1, p.1), p.2.2)) :=
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)
  ext st hst
  rw [Measure.map_apply hmeas hst, Measure.compProd_apply (hmeas hst), Measure.compProd_apply hst]
  simp_rw [Kernel.compProd_apply ((hmeas hst).preimage measurable_prodMk_left),
    Kernel.comap_apply, Prod.swap_prod_mk]
  have hmeas_fun : Measurable (fun q : β × α => η q (Prod.mk q ⁻¹' st)) :=
    Kernel.measurable_kernel_prodMk_left hst
  rw [lintegral_map hmeas_fun measurable_swap]
  exact (Measure.lintegral_compProd (hmeas_fun.comp measurable_swap)).symm

private lemma map_causalConvolveAux_prefixPrev {n m : ℕ} (q : CausalKernelSeq 𝒳 𝒴 n)
    [hq : ∀ i, IsMarkovKernel (q i)] (hm : m + 1 ≤ n) :
    (causalConvolveAux q (m + 1) hm).map (prefixPrev (𝒳 := 𝒴)) =
      (causalConvolveAux q m (Nat.le_of_succ_le hm)).comap
        (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev := by
  rw [causalConvolveAux_succ,
    ← Kernel.map_comp_right _ measurable_snocPrefix measurable_prefixPrev,
    prefixPrev_comp_snocPrefix]
  have : IsMarkovKernel (q ⟨m + 1, Nat.lt_succ_of_le hm⟩) := hq _
  rw [← Kernel.fst_eq]
  exact Kernel.fst_compProd
    ((causalConvolveAux q m (Nat.le_of_succ_le hm)).comap
      (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev)
    ((q ⟨m + 1, Nat.lt_succ_of_le hm⟩).comap
      (fun p : PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m => (p.2, p.1)) measurable_swap)

private lemma causalConvolve_eq_condDistrib_prod
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) [IsProbabilityMeasure P]
    (hfst : P.fst = μ)
    (h2 : ∀ i : Fin n,
      condMutualInfoRV
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          z.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          fun j : Fin (n - i.val) => z.1 ⟨i.val + 1 + j.val, by omega⟩)
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          (prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1,
            fun k : Fin i.val => z.2 ⟨k.val, by omega⟩))
        P = 0) :
    ∃ q : CausalKernelSeq 𝒳 𝒴 n, (∀ i, IsMarkovKernel (q i)) ∧
      P = jointMeasure μ (causalConvolve q) := by
  let U : ∀ (i : Fin (n + 1)),
      PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val :=
    fun i z =>
      ((fun k : Fin i.val => z.2 ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩),
        prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
  let V : ∀ (i : Fin (n + 1)), PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → 𝒴 i.val :=
    fun i z => z.2 i
  have hU_meas : ∀ i, Measurable (U i) := fun i =>
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd).prodMk
      ((measurable_prefixTrunc _).comp measurable_fst)
  have hV_meas : ∀ i, Measurable (V i) := fun i => (measurable_pi_apply i).comp measurable_snd
  let q : CausalKernelSeq 𝒳 𝒴 n := fun i => condDistrib (V i) (U i) P
  have hq_markov : ∀ i, IsMarkovKernel (q i) := fun _ => inferInstance
  have h4 := (condMutualInfoRV_future_eq_zero_iff_past_markov P).mp h2
  have hind : ∀ (m : ℕ) (hm : m ≤ n),
      P.map (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          (prefixTrunc hm z.1, prefixTrunc hm z.2)) =
        (μ.map (prefixTrunc hm)) ⊗ₘ causalConvolveAux q m hm := by
    intro m
    induction m with
    | zero =>
      intro hm
      let i0 : Fin (n + 1) := ⟨0, Nat.lt_succ_of_le hm⟩
      have hcd := compProd_map_condDistrib (μ := P) (hU_meas i0).aemeasurable
        (hV_meas i0).aemeasurable
      let g0 : PrefixSpace 𝒳 0 → PastSpace 𝒴 0 × PrefixSpace 𝒳 0 :=
        fun x => ((fun k : Fin 0 => Fin.elim0 k), x)
      have hg0 : Measurable g0 :=
        Measurable.prodMk (Measurable.of_eval fun k => Fin.elim0 k) measurable_id
      let f0 : 𝒴 0 → PrefixSpace 𝒴 0 := fun y₀ k => (Fin.eq_zero k) ▸ y₀
      have hf0 : Measurable f0 := by
        refine Measurable.of_eval fun k => ?_
        rcases Fin.eq_zero k with rfl; exact measurable_id
      let φ : (PastSpace 𝒴 0 × PrefixSpace 𝒳 0) × 𝒴 0 → PrefixSpace 𝒳 0 × PrefixSpace 𝒴 0 :=
        fun p => (p.1.2, f0 p.2)
      have hφ : Measurable φ :=
        (measurable_snd.comp measurable_fst).prodMk (hf0.comp measurable_snd)
      have hU0 : P.map (U i0) = (μ.map (prefixTrunc hm)).map g0 := by
        have h1 : (μ.map (prefixTrunc hm)).map g0 =
            P.map (g0 ∘ prefixTrunc hm ∘ Prod.fst) := by
          rw [← hfst, Measure.fst, Measure.map_map (measurable_prefixTrunc hm) measurable_fst,
            Measure.map_map hg0 ((measurable_prefixTrunc hm).comp measurable_fst)]
        rw [h1]
        congr 1; ext z
        · exact Fin.elim0 ‹_›
        · rfl
      have hφ_comp : φ ∘ Prod.map g0 id = Prod.map id f0 := by ext p <;> rfl
      have hφ_UV : φ ∘ (fun z => (U i0 z, V i0 z)) =
          fun z => (prefixTrunc hm z.1, prefixTrunc hm z.2) := by
        ext z
        · rfl
        · rcases Fin.eq_zero ‹_› with rfl
          simp only [Function.comp_apply, prefixTrunc_apply, φ, f0, V, i0]
          rfl
      rw [causalConvolveAux_zero, Measure.compProd_map hf0, ← hφ_comp,
        ← Measure.map_map hφ (hg0.prodMap measurable_id),
        Measure.map_prodMap_compProd_comap _ _ hg0, ← hU0, hcd,
        Measure.map_map hφ ((hU_meas i0).prodMk (hV_meas i0)), hφ_UV]
    | succ m ih =>
      intro hm
      have hm' : m ≤ n := Nat.le_of_succ_le hm
      let i' : Fin (n + 1) := ⟨m + 1, Nat.lt_succ_of_le hm⟩
      let i : Fin n := ⟨m, hm⟩
      have hcd := compProd_map_condDistrib (μ := P) (hU_meas i').aemeasurable
        (hV_meas i').aemeasurable
      let Xm : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒳 m := fun z => prefixTrunc hm' z.1
      let Ym : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒴 m := fun z => prefixTrunc hm' z.2
      let Xnext : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → 𝒳 (m + 1) :=
        fun z => z.1 ⟨m + 1, Nat.lt_succ_of_le hm⟩
      let Xm1 : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒳 (m + 1) :=
        fun z => prefixTrunc hm z.1
      let Ym1 : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒴 (m + 1) :=
        fun z => prefixTrunc hm z.2
      have hXm : Measurable Xm := (measurable_prefixTrunc hm').comp measurable_fst
      have hYm : Measurable Ym := (measurable_prefixTrunc hm').comp measurable_snd
      have hXnext : Measurable Xnext := (measurable_pi_apply _).comp measurable_fst
      have hXm1 : Measurable Xm1 := (measurable_prefixTrunc hm).comp measurable_fst
      have hYm1 : Measurable Ym1 := (measurable_prefixTrunc hm).comp measurable_snd
      have h_prev : P.map (fun z => (Xm1 z, Ym z)) =
          (μ.map (prefixTrunc hm)) ⊗ₘ
            ((causalConvolveAux q m hm').comap (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev) := by
        have h4i : condMutualInfoRV Ym Xnext Xm P = 0 := h4 i
        have hae_prod := (condMutualInfoRV_eq_zero_iff_ae_condKernel_eq_prod hYm hXnext hXm).mp h4i
        let ρ := P.map fun z => (Xm z, (Ym z, Xnext z))
        have hρ_meas : Measurable fun z => (Xm z, (Ym z, Xnext z)) := hXm.prodMk (hYm.prodMk hXnext)
        have : IsProbabilityMeasure ρ :=
          ⟨by rw [Measure.map_apply hρ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
        have hρ_fst : ρ.fst = P.map Xm := by
          rw [Measure.fst, Measure.map_map measurable_fst hρ_meas]; rfl
        have hρ_fst_μ : ρ.fst = μ.map (prefixTrunc hm') := by
          rw [hρ_fst, ← hfst, Measure.fst,
            Measure.map_map (measurable_prefixTrunc hm') measurable_fst]
          rfl
        let κY : Kernel (PrefixSpace 𝒳 m) (PrefixSpace 𝒴 m) := Kernel.fst ρ.condKernel
        have hXYm_1 : P.map (fun z => (Xm z, Ym z)) = ρ.fst ⊗ₘ κY := by
          have hm1 : P.map (fun z => (Xm z, Ym z)) = ρ.map (Prod.map id Prod.fst) := by
            rw [Measure.map_map (measurable_id.prodMap measurable_fst) hρ_meas]; rfl
          rw [hm1]; conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
          ext s hs
          rw [Measure.map_apply (measurable_id.prodMap measurable_fst) hs,
            Measure.compProd_apply hs,
            Measure.compProd_apply ((measurable_id.prodMap measurable_fst) hs)]
          refine lintegral_congr fun x => ?_
          rw [Kernel.fst_apply, Measure.map_apply measurable_fst (measurable_prodMk_left hs)]
          rfl
        have hXYm_2 : P.map (fun z => (Xm z, Ym z)) = ρ.fst ⊗ₘ causalConvolveAux q m hm' := by
          rw [hρ_fst_μ]; exact ih hm'
        have hκY_ae : κY =ᵐ[ρ.fst] causalConvolveAux q m hm' := by
          set M := P.map fun z => (Xm z, Ym z)
          have hM_meas : Measurable fun z => (Xm z, Ym z) := hXm.prodMk hYm
          have : IsProbabilityMeasure M :=
            ⟨by rw [Measure.map_apply hM_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
          have hMfst : M.fst = ρ.fst := by
            rw [show M = ρ.fst ⊗ₘ κY from hXYm_1, Measure.fst_compProd]
          have hM1 : M = M.fst ⊗ₘ κY := by rw [hMfst]; exact hXYm_1
          have hM2 : M = M.fst ⊗ₘ causalConvolveAux q m hm' := by rw [hMfst]; exact hXYm_2
          have hae1 := eq_condKernel_of_measure_eq_compProd κY hM1
          have hae2 := eq_condKernel_of_measure_eq_compProd (causalConvolveAux q m hm') hM2
          rw [← hMfst]
          filter_upwards [hae1, hae2] with x hx1 hx2
          exact hx1.trans hx2.symm
        have hZX_eq : P.map (fun z => (Xm z, Xnext z)) = ρ.fst ⊗ₘ Kernel.snd ρ.condKernel := by
          have hm1 : P.map (fun z => (Xm z, Xnext z)) = ρ.map (Prod.map id Prod.snd) := by
            rw [Measure.map_map (measurable_id.prodMap measurable_snd) hρ_meas]; rfl
          rw [hm1]; conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
          ext s hs
          rw [Measure.map_apply (measurable_id.prodMap measurable_snd) hs,
            Measure.compProd_apply hs,
            Measure.compProd_apply ((measurable_id.prodMap measurable_snd) hs)]
          refine lintegral_congr fun x => ?_
          rw [Kernel.snd_apply, Measure.map_apply measurable_snd (measurable_prodMk_left hs)]
          rfl
        have hLHS_eq : P.map (fun z => ((Xm z, Xnext z), Ym z)) =
            (P.map (fun z => (Xm z, Xnext z))) ⊗ₘ (κY.comap Prod.fst measurable_fst) := by
          have hm1 : P.map (fun z => ((Xm z, Xnext z), Ym z)) =
              ρ.map (fun t => ((t.1, t.2.2), t.2.1)) := by
            rw [Measure.map_map
              ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst) hρ_meas]
            rfl
          rw [hm1, hZX_eq]; conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
          ext s hs
          rw [Measure.map_apply
              ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst) hs,
            Measure.compProd_apply
              (((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst) hs),
            Measure.compProd_apply hs, Measure.lintegral_compProd]
          · refine lintegral_congr_ae ?_
            filter_upwards [hae_prod] with x hx
            have hfst_x : (ρ.condKernel x).fst = κY x := rfl
            have hprod : ρ.condKernel x = (κY x).prod ((Kernel.snd ρ.condKernel) x) := by
              rw [hx, hfst_x]; rfl
            have hpre_s : MeasurableSet
                (Prod.mk x ⁻¹' ((fun t : PrefixSpace 𝒳 m × (PrefixSpace 𝒴 m × 𝒳 (m + 1)) =>
                  ((t.1, t.2.2), t.2.1)) ⁻¹' s)) :=
              (hs.preimage ((measurable_fst.prodMk measurable_snd.snd).prodMk
                measurable_snd.fst)).preimage measurable_prodMk_left
            rw [hprod, Measure.prod_apply_symm hpre_s]
            refine lintegral_congr fun x' => ?_
            rw [Kernel.comap_apply]; rfl
          · exact Kernel.measurable_kernel_prodMk_left hs
        have hcongr_comap :
            (κY.comap Prod.fst measurable_fst :
              Kernel (PrefixSpace 𝒳 m × 𝒳 (m + 1)) (PrefixSpace 𝒴 m)) =ᵐ[
              P.map (fun z => (Xm z, Xnext z))]
            ((causalConvolveAux q m hm').comap Prod.fst measurable_fst :
              Kernel (PrefixSpace 𝒳 m × 𝒳 (m + 1)) (PrefixSpace 𝒴 m)) := by
          have hmap_fst : (P.map (fun z => (Xm z, Xnext z))).map Prod.fst = ρ.fst := by
            rw [Measure.map_map measurable_fst (hXm.prodMk hXnext), hρ_fst]; rfl
          rw [← hmap_fst] at hκY_ae
          filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hκY_ae] with p hp
          rw [Kernel.comap_apply, Kernel.comap_apply, hp]
        have hpair_eq := hLHS_eq.trans (Measure.compProd_congr hcongr_comap)
        have hsnoc_eq : snocPrefix (𝒴 := 𝒳) ∘ (fun z => (Xm z, Xnext z)) = Xm1 := by
          ext z k; refine Fin.lastCases ?_ ?_ k
          · simp [snocPrefix_apply_last, Xnext, Xm1, prefixTrunc_apply]
          · intro j; simp [snocPrefix_apply_castSucc, Xm, Xm1, prefixTrunc_apply]
        have hcomap_eq :
            (causalConvolveAux q m hm').comap Prod.fst measurable_fst =
              ((causalConvolveAux q m hm').comap (prefixPrev (𝒳 := 𝒳))
                measurable_prefixPrev).comap
                (snocPrefix (𝒴 := 𝒳)) measurable_snocPrefix := by
          ext p s hs
          simp only [Kernel.comap_apply]
          rw [show prefixPrev (snocPrefix p) = p.1 from congrFun prefixPrev_comp_snocPrefix p]
        have hμm1 : (P.map (fun z => (Xm z, Xnext z))).map (snocPrefix (𝒴 := 𝒳)) =
            μ.map (prefixTrunc hm) := by
          rw [Measure.map_map measurable_snocPrefix (hXm.prodMk hXnext), hsnoc_eq,
            ← hfst, Measure.fst, Measure.map_map (measurable_prefixTrunc hm) measurable_fst]
          rfl
        have hsnoc_pair :
            Prod.map (snocPrefix (𝒴 := 𝒳)) id ∘ (fun z => ((Xm z, Xnext z), Ym z)) =
              fun z => (Xm1 z, Ym z) := by
          ext z k
          · exact congrFun (congrFun hsnoc_eq z) k
          · rfl
        have hmapped := congrArg (Measure.map (Prod.map (snocPrefix (𝒴 := 𝒳)) id)) hpair_eq
        rw [Measure.map_map (measurable_snocPrefix.prodMap measurable_id)
            ((hXm.prodMk hXnext).prodMk hYm),
          hsnoc_pair, hcomap_eq,
          Measure.map_prodMap_compProd_comap _ _ measurable_snocPrefix, hμm1] at hmapped
        exact hmapped
      have hUi : P.map (U i') =
          ((μ.map (prefixTrunc hm)) ⊗ₘ
            ((causalConvolveAux q m hm').comap (prefixPrev (𝒳 := 𝒳))
              measurable_prefixPrev)).map Prod.swap := by
        have hUi_eq : U i' = Prod.swap ∘ (fun z => (Xm1 z, Ym z)) := by
          ext z k <;> simp [U, Ym, Xm1, prefixTrunc_apply]
        rw [hUi_eq, ← Measure.map_map measurable_swap (hXm1.prodMk hYm), h_prev]
      let ψ : (PastSpace 𝒴 (m + 1) × PrefixSpace 𝒳 (m + 1)) × 𝒴 (m + 1) →
          PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 (m + 1) :=
        fun p => (p.1.2, snocPrefix (𝒴 := 𝒴) (p.1.1, p.2))
      have hψ : Measurable ψ :=
        (measurable_snd.comp measurable_fst).prodMk
          (measurable_snocPrefix.comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      let σ : PrefixSpace 𝒳 (m + 1) × (PrefixSpace 𝒴 m × 𝒴 (m + 1)) →
          (PastSpace 𝒴 (m + 1) × PrefixSpace 𝒳 (m + 1)) × 𝒴 (m + 1) :=
        fun p => ((p.2.1, p.1), p.2.2)
      have hσ : Measurable σ := by fun_prop
      have hψ_comp : ψ ∘ σ = Prod.map id (snocPrefix (𝒴 := 𝒴)) := by ext p <;> rfl
      have hψ_UV : ψ ∘ (fun z => (U i' z, V i' z)) = fun z => (Xm1 z, Ym1 z) := by
        ext z k
        · rfl
        · refine Fin.lastCases ?_ ?_ k
          · simp [ψ, U, V, i', Ym1, prefixTrunc_apply]
          · intro j; simp [ψ, U, V, i', Ym1, prefixTrunc_apply]
      have hswap_eq : (fun p : PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m => (p.2, p.1)) = Prod.swap :=
        rfl
      rw [causalConvolveAux_succ, Measure.compProd_map measurable_snocPrefix, ← hψ_comp,
        ← Measure.map_map hψ hσ]
      dsimp only [σ]
      simp_rw [hswap_eq]
      rw [compProd_comap_swap_arrangement, ← hUi, hcd,
        Measure.map_map hψ ((hU_meas i').prodMk (hV_meas i')), hψ_UV]
  have hfull := hind n (le_refl n)
  have hid_eq : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
      (prefixTrunc (le_refl n) z.1, prefixTrunc (le_refl n) z.2)) = id := by
    ext z k <;> simp [prefixTrunc_apply]
  have hμ_eq : μ.map (prefixTrunc (le_refl n)) = μ := by
    rw [prefixTrunc_le_refl_id, Measure.map_id]
  rw [hid_eq, Measure.map_id, hμ_eq, ← causalConvolve_def, ← jointMeasure_def] at hfull
  exact ⟨q, hq_markov, hfull⟩

private lemma map_jointMeasure_causalConvolve_prefixTrunc {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)] :
    ∀ (d m : ℕ) (hdm : m + d = n),
      (jointMeasure μ (causalConvolve q)).map (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          (prefixTrunc (by omega : m ≤ n) z.1, prefixTrunc (by omega : m ≤ n) z.2)) =
        (μ.map (prefixTrunc (by omega : m ≤ n))) ⊗ₘ causalConvolveAux q m (by omega) := by
  intro d
  induction d with
  | zero =>
      intro m hdm
      have h0 : m = n := by omega
      subst h0
      have hid : (fun z : PrefixSpace 𝒳 m × PrefixSpace 𝒴 m =>
          (prefixTrunc (le_refl m) z.1, prefixTrunc (le_refl m) z.2)) = id := by
        ext z k <;> simp [prefixTrunc_apply]
      rw [hid, Measure.map_id, prefixTrunc_le_refl_id, Measure.map_id,
        jointMeasure_def, causalConvolve_def]
  | succ d ih =>
      intro m hdm
      have hm1 : m + 1 ≤ n := by omega
      have hm : m ≤ n := by omega
      have hsucc := ih (m + 1) (by omega)
      have hprev_y :
          (jointMeasure μ (causalConvolve q)).map (fun z =>
              (prefixTrunc hm1 z.1, prefixTrunc hm z.2)) =
            (μ.map (prefixTrunc hm1)) ⊗ₘ
              ((causalConvolveAux q m hm).comap (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev) := by
        have hcomp :
            Prod.map (id : PrefixSpace 𝒳 (m + 1) → PrefixSpace 𝒳 (m + 1)) (prefixPrev (𝒳 := 𝒴)) ∘
              (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
                (prefixTrunc hm1 z.1, prefixTrunc hm1 z.2)) =
              fun z => (prefixTrunc hm1 z.1, prefixTrunc hm z.2) := by
          ext z k <;> simp [prefixPrev_apply, prefixTrunc_apply]
        have hm1_pair : Measurable fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            (prefixTrunc hm1 z.1, prefixTrunc hm1 z.2) :=
          ((measurable_prefixTrunc hm1).comp measurable_fst).prodMk
            ((measurable_prefixTrunc hm1).comp measurable_snd)
        have hmp := congrArg (Measure.map (Prod.map id (prefixPrev (𝒳 := 𝒴)))) hsucc
        rw [Measure.map_map (measurable_id.prodMap measurable_prefixPrev) hm1_pair,
          hcomp, ← Measure.compProd_map measurable_prefixPrev,
          map_causalConvolveAux_prefixPrev q hm1] at hmp
        exact hmp
      have hcomp_x :
          Prod.map (prefixPrev (𝒳 := 𝒳)) (id : PrefixSpace 𝒴 m → PrefixSpace 𝒴 m) ∘
            (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
              (prefixTrunc hm1 z.1, prefixTrunc hm z.2)) =
            fun z => (prefixTrunc hm z.1, prefixTrunc hm z.2) := by
        ext z k <;> simp [prefixPrev_apply, prefixTrunc_apply]
      have hm_pair : Measurable fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          (prefixTrunc hm1 z.1, prefixTrunc hm z.2) :=
        ((measurable_prefixTrunc hm1).comp measurable_fst).prodMk
          ((measurable_prefixTrunc hm).comp measurable_snd)
      have hmp2 := congrArg (Measure.map (Prod.map (prefixPrev (𝒳 := 𝒳)) id)) hprev_y
      rw [Measure.map_map (measurable_prefixPrev.prodMap measurable_id) hm_pair,
        hcomp_x, Measure.map_prodMap_compProd_comap _ _ measurable_prefixPrev,
        Measure.map_map measurable_prefixPrev (measurable_prefixTrunc hm1),
        prefixPrev_comp_prefixTrunc hm1] at hmp2
      exact hmp2

private lemma condMutualInfoRV_past_markov_of_causalConvolve
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)] :
    ∀ i : Fin n,
      condMutualInfoRV
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2)
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => z.1 ⟨i.val + 1, by omega⟩)
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1)
        (jointMeasure μ (causalConvolve q)) = 0 := by
  intro i
  set P := jointMeasure μ (causalConvolve q)
  have hm1 : i.val + 1 ≤ n := i.isLt
  have hm : i.val ≤ n := Nat.le_of_succ_le hm1
  have hsucc := map_jointMeasure_causalConvolve_prefixTrunc μ q (n - (i.val + 1)) (i.val + 1)
    (by omega)
  let Xi : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒳 i.val := fun z => prefixTrunc hm z.1
  let Yi : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒴 i.val := fun z => prefixTrunc hm z.2
  let Xnext : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → 𝒳 (i.val + 1) :=
    fun z => z.1 ⟨i.val + 1, by omega⟩
  let Xm1 : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒳 (i.val + 1) :=
    fun z => prefixTrunc hm1 z.1
  have hXi : Measurable Xi := (measurable_prefixTrunc hm).comp measurable_fst
  have hYi : Measurable Yi := (measurable_prefixTrunc hm).comp measurable_snd
  have hXnext : Measurable Xnext := (measurable_pi_apply _).comp measurable_fst
  have hXm1 : Measurable Xm1 := (measurable_prefixTrunc hm1).comp measurable_fst
  have hprev_y :
      P.map (fun z => (Xm1 z, Yi z)) =
        (μ.map (prefixTrunc hm1)) ⊗ₘ
          ((causalConvolveAux q i.val hm).comap (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev) := by
    have hcomp :
        Prod.map (id : PrefixSpace 𝒳 (i.val + 1) → PrefixSpace 𝒳 (i.val + 1))
            (prefixPrev (𝒳 := 𝒴)) ∘
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            (prefixTrunc hm1 z.1, prefixTrunc hm1 z.2)) =
          fun z => (Xm1 z, Yi z) := by
      ext z k <;> simp [Xm1, Yi, prefixPrev_apply, prefixTrunc_apply]
    have hm1_pair : Measurable fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        (prefixTrunc hm1 z.1, prefixTrunc hm1 z.2) :=
      ((measurable_prefixTrunc hm1).comp measurable_fst).prodMk
        ((measurable_prefixTrunc hm1).comp measurable_snd)
    have hmp := congrArg (Measure.map (Prod.map id (prefixPrev (𝒳 := 𝒴)))) hsucc
    rw [Measure.map_map (measurable_id.prodMap measurable_prefixPrev) hm1_pair,
      hcomp, ← Measure.compProd_map measurable_prefixPrev,
      map_causalConvolveAux_prefixPrev q hm1] at hmp
    exact hmp
  let eSplit : PrefixSpace 𝒳 (i.val + 1) → PrefixSpace 𝒳 i.val × 𝒳 (i.val + 1) :=
    fun x => (prefixPrev x, x (Fin.last (i.val + 1)))
  have heSplit : Measurable eSplit := measurable_prefixPrev.prodMk (measurable_pi_apply _)
  have heSplit_Xm1 : eSplit ∘ Xm1 = fun z => (Xi z, Xnext z) := by
    ext z k
    · simp [eSplit, Xm1, Xi, prefixPrev_apply, prefixTrunc_apply]
    · simp [eSplit, Xm1, Xnext, prefixTrunc_apply]
  have heSplit_snoc : eSplit ∘ snocPrefix (𝒴 := 𝒳) = id := by
    ext p k
    · simp [eSplit, prefixPrev_apply, snocPrefix_apply_castSucc]
    · simp [eSplit, snocPrefix_apply_last]
  have hcomap_prev :
      (causalConvolveAux q i.val hm).comap (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev =
        ((causalConvolveAux q i.val hm).comap Prod.fst measurable_fst).comap eSplit heSplit := by
    rw [← Kernel.comap_comp_right]; rfl
  have hpair_split :
      P.map (fun z => ((Xi z, Xnext z), Yi z)) =
        (P.map (fun z => (Xi z, Xnext z))) ⊗ₘ
          ((causalConvolveAux q i.val hm).comap Prod.fst measurable_fst) := by
    have hmp := congrArg (Measure.map (Prod.map eSplit id)) hprev_y
    have hcomp1 : Prod.map eSplit (id : PrefixSpace 𝒴 i.val → PrefixSpace 𝒴 i.val) ∘
        (fun z => (Xm1 z, Yi z)) = fun z => ((Xi z, Xnext z), Yi z) :=
      funext fun z => Prod.ext (congrFun heSplit_Xm1 z) rfl
    have hcomp2 : (μ.map (prefixTrunc hm1)).map eSplit = P.map (fun z => (Xi z, Xnext z)) := by
      rw [Measure.map_map heSplit (measurable_prefixTrunc hm1)]
      have hμ_eq : μ = P.fst := (jointMeasure_fst μ (causalConvolve q)).symm
      rw [hμ_eq, Measure.fst, Measure.map_map (heSplit.comp (measurable_prefixTrunc hm1))
        measurable_fst]
      congr 1
    rw [Measure.map_map (heSplit.prodMap measurable_id) (hXm1.prodMk hYi), hcomp1,
      hcomap_prev, Measure.map_prodMap_compProd_comap _ _ heSplit, hcomp2] at hmp
    exact hmp
  let ρ := P.map fun z => (Xi z, (Yi z, Xnext z))
  let κY := causalConvolveAux q i.val hm
  let κX := condDistrib Xnext Xi P
  have hρ_meas : Measurable fun z => (Xi z, (Yi z, Xnext z)) := hXi.prodMk (hYi.prodMk hXnext)
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hρ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hρ_fst : ρ.fst = P.map Xi := by
    rw [Measure.fst, Measure.map_map measurable_fst hρ_meas]; rfl
  have hcdX : (P.map Xi) ⊗ₘ κX = P.map (fun z => (Xi z, Xnext z)) :=
    compProd_map_condDistrib (μ := P) hXi.aemeasurable hXnext.aemeasurable
  have hρ_comp : ρ = ρ.fst ⊗ₘ (κY.prod κX) := by
    rw [hρ_fst]
    ext st hst
    have hm_arr : Measurable (fun q : (PrefixSpace 𝒳 i.val × 𝒳 (i.val + 1)) × PrefixSpace 𝒴 i.val =>
        (q.1.1, (q.2, q.1.2))) :=
      measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
    have hρ_arr : ρ = (P.map (fun z => ((Xi z, Xnext z), Yi z))).map
        (fun q => (q.1.1, (q.2, q.1.2))) := by
      rw [Measure.map_map hm_arr ((hXi.prodMk hXnext).prodMk hYi)]; rfl
    rw [hρ_arr, Measure.map_apply hm_arr hst, hpair_split, ← hcdX,
      Measure.compProd_apply (hm_arr hst), Measure.lintegral_compProd,
      Measure.compProd_apply hst]
    · refine lintegral_congr fun x => ?_
      rw [ProbabilityTheory.Kernel.prod_apply, Measure.prod_apply_symm (measurable_prodMk_left hst)]
      refine lintegral_congr fun x' => ?_
      rw [Kernel.comap_apply]; rfl
    · exact Kernel.measurable_kernel_prodMk_left (hm_arr hst)
  have hae := eq_condKernel_of_measure_eq_compProd (κY.prod κX) hρ_comp
  rw [condMutualInfoRV_def]
  change (∫⁻ x, mutualInfo (ρ.condKernel x) ∂ρ.fst) = 0
  have hae0 : ∀ᵐ x ∂ρ.fst, mutualInfo (ρ.condKernel x) = 0 := by
    filter_upwards [hae] with x hx
    rw [← hx, ProbabilityTheory.Kernel.prod_apply, mutualInfo_prod]
  simp [lintegral_congr_ae hae0]

/-- **Lemma 2.3 (unconditional part)**: For any source probability measure
$\mu_{0,n}$ and Markov channel $q_{0,n}$, conditions (1), (2), and (4) are unconditionally
equivalent, and each implies (3) $I(X^n; Y^n) = I(X^n \to Y^n)$. -/
theorem causalChannel_equiv_uncond
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)] {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q₀ₙ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) [IsMarkovKernel q₀ₙ] :
    let P := jointMeasure μ q₀ₙ
    List.TFAE
      [∃ q : CausalKernelSeq 𝒳 𝒴 n, (∀ i, IsMarkovKernel (q i)) ∧
         ∀ᵐ x ∂μ, q₀ₙ x = causalConvolve q x,
       ∀ i : Fin n,
         condMutualInfoRV
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
             z.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
             fun j : Fin (n - i.val) => z.1 ⟨i.val + 1 + j.val, by omega⟩)
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
             (prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1,
               fun k : Fin i.val => z.2 ⟨k.val, by omega⟩))
           P = 0,
       ∀ i : Fin n,
         condMutualInfoRV
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
             prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2)
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => z.1 ⟨i.val + 1, by omega⟩)
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
             prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1)
           P = 0] ∧
      ((∀ i : Fin n,
          condMutualInfoRV
            (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
              z.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
              fun j : Fin (n - i.val) => z.1 ⟨i.val + 1 + j.val, by omega⟩)
            (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
              (prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1,
                fun k : Fin i.val => z.2 ⟨k.val, by omega⟩))
            P = 0) →
        causalMutualInfo μ q₀ₙ = directedInfo P) := by
  dsimp only
  set P := jointMeasure μ q₀ₙ
  have h14 : (∃ q : CausalKernelSeq 𝒳 𝒴 n,
        (∀ i, IsMarkovKernel (q i)) ∧ ∀ᵐ x ∂μ, q₀ₙ x = causalConvolve q x) →
      (∀ i : Fin n,
        condMutualInfoRV
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2)
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => z.1 ⟨i.val + 1, by omega⟩)
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1)
          P = 0) := by
    rintro ⟨q, hq, hae⟩
    have hP : P = jointMeasure μ (causalConvolve q) :=
      (ae_eq_causalConvolve_iff_jointMeasure_eq μ q₀ₙ q).mp hae
    intro i
    rw [condMutualInfoRV_congr_measure hP]
    exact condMutualInfoRV_past_markov_of_causalConvolve μ q i
  have h42 := (condMutualInfoRV_future_eq_zero_iff_past_markov P).mpr
  have h21 : (∀ i : Fin n,
        condMutualInfoRV
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            z.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            fun j : Fin (n - i.val) => z.1 ⟨i.val + 1 + j.val, by omega⟩)
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            (prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1,
              fun k : Fin i.val => z.2 ⟨k.val, by omega⟩))
          P = 0) →
      (∃ q : CausalKernelSeq 𝒳 𝒴 n,
        (∀ i, IsMarkovKernel (q i)) ∧ ∀ᵐ x ∂μ, q₀ₙ x = causalConvolve q x) := by
    intro h2
    rcases causalConvolve_eq_condDistrib_prod μ P (jointMeasure_fst μ q₀ₙ) h2 with ⟨q, hq, hP⟩
    exact ⟨q, hq, (ae_eq_causalConvolve_iff_jointMeasure_eq μ q₀ₙ q).mpr hP⟩
  refine ⟨?_, fun h2 => ?_⟩
  · tfae_have 1 → 3 := h14
    tfae_have 3 → 2 := h42
    tfae_have 2 → 1 := h21
    tfae_finish
  · rw [causalMutualInfo_eq_mutualInfo_jointMeasure μ q₀ₙ,
      mutualInfo_eq_directedInfo_add_sum_condMutualInfoRV P]
    rw [Finset.sum_eq_zero (fun i _ => h2 i), add_zero]

/-- **Lemma 2.3** (`\label{lem1}`, kernel form): When $I(X^n \to Y^n) \ne \infty$, all four
characterizations of causal reconstruction channels are equivalent:
(1) $q_{0,n} = \overrightarrow{q}_{0,n}$ $\mu$-a.s.,
(2) $Y_i \leftrightarrow (X^i, Y^{i-1}) \leftrightarrow X_{i+1}^n$ for all $i < n$,
(3) $\mathbb{I}(\mu_{0,n}, q_{0,n}) = I(X^n \to Y^n)$, and
(4) $Y^i \leftrightarrow X^i \leftrightarrow X_{i+1}$ for all $i < n$. -/
theorem causalMarkov_tfae_of_directedInfo_ne_top
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)] {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q₀ₙ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) [IsMarkovKernel q₀ₙ]
    (hfin : directedInfo (jointMeasure μ q₀ₙ) ≠ ∞) :
    let P := jointMeasure μ q₀ₙ
    List.TFAE
      [∃ q : CausalKernelSeq 𝒳 𝒴 n, (∀ i, IsMarkovKernel (q i)) ∧
         ∀ᵐ x ∂μ, q₀ₙ x = causalConvolve q x,
       ∀ i : Fin n,
         condMutualInfoRV
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
             z.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
             fun j : Fin (n - i.val) => z.1 ⟨i.val + 1 + j.val, by omega⟩)
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
             (prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1,
               fun k : Fin i.val => z.2 ⟨k.val, by omega⟩))
           P = 0,
       causalMutualInfo μ q₀ₙ = directedInfo P,
       ∀ i : Fin n,
         condMutualInfoRV
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
             prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2)
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => z.1 ⟨i.val + 1, by omega⟩)
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
             prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1)
           P = 0] := by
  dsimp only
  set P := jointMeasure μ q₀ₙ
  have hu := causalChannel_equiv_uncond μ q₀ₙ
  tfae_have 1 ↔ 2 := hu.1.out 1 2
  tfae_have 2 ↔ 4 := hu.1.out 2 3
  tfae_have 2 → 3 := hu.2
  tfae_have 3 → 2 := by
    intro h3
    rw [causalMutualInfo_eq_mutualInfo_jointMeasure μ q₀ₙ,
      mutualInfo_eq_directedInfo_add_sum_condMutualInfoRV P, add_comm] at h3
    have hsum0 : (∑ i : Fin n,
        condMutualInfoRV
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            z.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            fun j : Fin (n - i.val) => z.1 ⟨i.val + 1 + j.val, by omega⟩)
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            (prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1,
              fun k : Fin i.val => z.2 ⟨k.val, by omega⟩))
          P) = 0 := by
      have hsub := ENNReal.eq_sub_of_add_eq' hfin h3
      simpa [P] using hsub
    exact fun i => Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
  tfae_finish

/-- **Lemma 2.3** (`\label{lem1}`, joint-measure form): For any joint probability measure $P$ on
$\mathcal{X}_{0,n} \times \mathcal{Y}_{0,n}$ with $I(X^n \to Y^n) \ne \infty$, causal kernel
disintegration $P = P_{X^n} \otimes_m \overrightarrow{q}_{0,n}$, future-source conditional
independence, $I(X^n; Y^n) = I(X^n \to Y^n)$, and stepwise Markov chains are all equivalent. -/
theorem causalMarkov_tfae_measure_of_directedInfo_ne_top
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)] {n : ℕ}
    (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) [IsProbabilityMeasure P]
    (hfin : directedInfo P ≠ ∞) :
    List.TFAE
      [∃ q : CausalKernelSeq 𝒳 𝒴 n, (∀ i, IsMarkovKernel (q i)) ∧
         P = jointMeasure P.fst (causalConvolve q),
       ∀ i : Fin n,
         condMutualInfoRV
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
             z.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
             fun j : Fin (n - i.val) => z.1 ⟨i.val + 1 + j.val, by omega⟩)
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
             (prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1,
               fun k : Fin i.val => z.2 ⟨k.val, by omega⟩))
           P = 0,
       mutualInfo P = directedInfo P,
       ∀ i : Fin n,
         condMutualInfoRV
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
             prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2)
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => z.1 ⟨i.val + 1, by omega⟩)
           (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
             prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1)
           P = 0] := by
  have hdis : jointMeasure P.fst P.condKernel = P := by
    rw [jointMeasure_def, Measure.disintegrate]
  have hfin' : directedInfo (jointMeasure P.fst P.condKernel) ≠ ∞ := by
    rwa [directedInfo_congr_measure hdis]
  have htfae := causalMarkov_tfae_of_directedInfo_ne_top P.fst P.condKernel hfin'
  have heq1 : (∃ q : CausalKernelSeq 𝒳 𝒴 n, (∀ i, IsMarkovKernel (q i)) ∧
        P = jointMeasure P.fst (causalConvolve q)) ↔
      (∃ q : CausalKernelSeq 𝒳 𝒴 n, (∀ i, IsMarkovKernel (q i)) ∧
        ∀ᵐ x ∂P.fst, P.condKernel x = causalConvolve q x) := by
    refine ⟨fun ⟨q, hq, hP⟩ => ?_, fun ⟨q, hq, hae⟩ => ?_⟩
    · exact ⟨q, hq, (ae_eq_causalConvolve_iff_jointMeasure_eq P.fst P.condKernel q).mpr
        (hdis.trans hP)⟩
    · have h := (ae_eq_causalConvolve_iff_jointMeasure_eq P.fst P.condKernel q).mp hae
      exact ⟨q, hq, hdis.symm.trans h⟩
  have heq2 := forall_congr' fun (i : Fin n) =>
    Eq.to_iff (congrArg (· = 0) (condMutualInfoRV_congr_measure
      (X := fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        z.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (Y := fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        fun j : Fin (n - i.val) => z.1 ⟨i.val + 1 + j.val, by omega⟩)
      (Z := fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        (prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1,
          fun k : Fin i.val => z.2 ⟨k.val, by omega⟩)) hdis))
  have heq3 : (mutualInfo P = directedInfo P) ↔
      (causalMutualInfo P.fst P.condKernel = directedInfo (jointMeasure P.fst P.condKernel)) := by
    rw [causalMutualInfo_eq_mutualInfo_jointMeasure P.fst P.condKernel,
      directedInfo_congr_measure hdis, hdis]
  have heq4 := forall_congr' fun (i : Fin n) =>
    Eq.to_iff (congrArg (· = 0) (condMutualInfoRV_congr_measure
      (X := fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2)
      (Y := fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => z.1 ⟨i.val + 1, by omega⟩)
      (Z := fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1) hdis))
  tfae_have 1 ↔ 2 := (heq1.trans (htfae.out 1 2)).trans heq2
  tfae_have 2 ↔ 3 := heq2.symm.trans ((htfae.out 2 3).trans heq3.symm)
  tfae_have 2 ↔ 4 := heq2.symm.trans ((htfae.out 2 4).trans heq4)
  tfae_finish

end CausalMarkovEquivalence

end Papers.arxiv_1202_0895
