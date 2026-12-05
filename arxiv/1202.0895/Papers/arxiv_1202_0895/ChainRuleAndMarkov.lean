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

public import Papers.arxiv_1202_0895.Defs

import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Directed Information Chain Rule and Causal Mutual Information Identities

This module formalizes the foundational information-theoretic identities of Sections 1 and 2.1 of
Stavrou, Charalambous, and Kourtellaris (`arXiv:1202.0895v1`):

* **Prefix factorization of causal reproduction coders** (**Definition 1.1**, `causal_coder`):
  `isCausalCoder_iff_exists_prefixMap` and its measurable counterpart
  `isCausalCoder_measurable_iff_exists_measurable_prefixMap`.
* **Causal mutual information identities** (**Equations (1)–(3)**, `eq1`, `exis6`, `re3`):
  conditional relative-entropy representation `causalMutualInfo_eq_lintegral_klDiv`,
  Radon–Nikodym log-likelihood integral `toReal_causalMutualInfo_eq_integral_llr`, and
  vanishing characterization `causalMutualInfo_eq_zero_iff`.
* **Exact directed information chain rule and data processing**:
  `mutualInfo_eq_directedInfo_add_sum_condMutualInfoRV` decomposing $I(X^n; Y^n)$ into
  Massey's directed information $I(X^n \to Y^n)$ plus $\sum_{i=0}^{n-1} I(Y_i; X_{i+1}^n \mid
  X^i, Y^{i-1})$, together with `directedInfo_le_mutualInfo`.

The four-way causal Markov characterization (**Lemma 2.3**, `lem1`) builds on this module in
`Papers.arxiv_1202_0895.CausalMarkov`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_1202_0895

section CausalCoderPrefix

variable {𝒳 𝒴 : ℕ → Type*}

private def prefixExtend {m n : ℕ} (x₀ : PrefixSpace 𝒳 n)
    (u : PrefixSpace 𝒳 m) : PrefixSpace 𝒳 n :=
  fun k => if hk : k.val ≤ m then u ⟨k.val, Nat.lt_succ_of_le hk⟩ else x₀ k

private lemma prefixTrunc_prefixExtend {m n : ℕ} (h : m ≤ n) (x₀ : PrefixSpace 𝒳 n)
    (u : PrefixSpace 𝒳 m) :
    prefixTrunc h (prefixExtend x₀ u) = u := by
  ext j
  have hj : j.val ≤ m := Nat.le_of_lt_succ j.isLt
  simp [prefixTrunc_apply, prefixExtend, hj]

private lemma measurable_prefixExtend [∀ t, MeasurableSpace (𝒳 t)] {m n : ℕ}
    (x₀ : PrefixSpace 𝒳 n) :
    Measurable (prefixExtend (m := m) x₀) := by
  refine Measurable.of_eval fun k => ?_
  dsimp only [prefixExtend]
  split_ifs with hk
  · exact measurable_pi_apply _
  · exact measurable_const

/-- **Definition 1.1** (`causal_coder`): A reproduction coder $\{f_i\}_{i=0}^n$ is causal if and
only if each $f_i$ factors through the prefix projection $x^n \mapsto x^i$. -/
theorem isCausalCoder_iff_exists_prefixMap [∀ t, Nonempty (𝒳 t)] (n : ℕ)
    (f : ∀ i : Fin (n + 1), PrefixSpace 𝒳 n → 𝒴 i.val) :
    IsCausalCoder n f ↔
      ∀ i : Fin (n + 1), ∃ g : PrefixSpace 𝒳 i.val → 𝒴 i.val,
        ∀ x : PrefixSpace 𝒳 n, f i x = g (prefixTrunc (Nat.le_of_lt_succ i.isLt) x) := by
  rw [isCausalCoder_def]
  constructor
  · intro hf i
    let x₀ : PrefixSpace 𝒳 n := fun t => Classical.arbitrary (𝒳 t.val)
    refine ⟨fun u => f i (prefixExtend x₀ u), fun x => ?_⟩
    refine hf i x (prefixExtend x₀ (prefixTrunc (Nat.le_of_lt_succ i.isLt) x)) ?_
    exact (prefixTrunc_prefixExtend (Nat.le_of_lt_succ i.isLt) x₀ _).symm
  · intro hg i x x' hxx'
    rcases hg i with ⟨g, hg_eq⟩
    rw [hg_eq x, hg_eq x', hxx']

/-- Measurable prefix factorization of a causal reproduction coder (**Definition 1.1**):
each $f_i$ is causal and measurable if and only if $f_i(x^n) = g_i(x^i)$ for a measurable
prefix map $g_i : \mathcal{X}_{0,i} \to \mathcal{Y}_i$. -/
theorem isCausalCoder_measurable_iff_exists_measurable_prefixMap
    [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)] [∀ t, Nonempty (𝒳 t)]
    (n : ℕ) (f : ∀ i : Fin (n + 1), PrefixSpace 𝒳 n → 𝒴 i.val) :
    (IsCausalCoder n f ∧ ∀ i, Measurable (f i)) ↔
      ∀ i : Fin (n + 1), ∃ g : PrefixSpace 𝒳 i.val → 𝒴 i.val,
        Measurable g ∧
          ∀ x : PrefixSpace 𝒳 n, f i x = g (prefixTrunc (Nat.le_of_lt_succ i.isLt) x) := by
  constructor
  · rintro ⟨hf, hf_meas⟩ i
    let x₀ : PrefixSpace 𝒳 n := fun t => Classical.arbitrary (𝒳 t.val)
    refine ⟨fun u => f i (prefixExtend x₀ u), (hf_meas i).comp (measurable_prefixExtend x₀), ?_⟩
    intro x
    rw [isCausalCoder_def] at hf
    refine hf i x (prefixExtend x₀ (prefixTrunc (Nat.le_of_lt_succ i.isLt) x)) ?_
    exact (prefixTrunc_prefixExtend (Nat.le_of_lt_succ i.isLt) x₀ _).symm
  · intro hg
    refine ⟨(isCausalCoder_iff_exists_prefixMap n f).2 fun i => ?_, fun i => ?_⟩
    · rcases hg i with ⟨g, _, h⟩
      exact ⟨g, h⟩
    · rcases hg i with ⟨g, hg_meas, h⟩
      have heq : f i = fun x => g (prefixTrunc (Nat.le_of_lt_succ i.isLt) x) := funext h
      rw [heq]
      exact hg_meas.comp (measurable_prefixTrunc _)

end CausalCoderPrefix

section CausalMutualInfoIdentities

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

private instance instIsProbabilityMeasure_jointMeasure {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) [IsMarkovKernel κ] :
    IsProbabilityMeasure (jointMeasure μ κ) := by
  rw [jointMeasure_def]
  infer_instance

private instance instIsProbabilityMeasure_productMeasure {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) [IsMarkovKernel κ] :
    IsProbabilityMeasure (productMeasure μ κ) := by
  rw [productMeasure_def, marginalMeasure_def]
  infer_instance

/-- **Equations (1)–(3)** (`eq1`, `exis6`, `re3`): Conditioning representation of causal mutual
information $\mathbb{I}_{X^n \to Y^n}(\mu_{0,n}, \kappa) = \int_{\mathcal{X}_{0,n}}
\mathbb{D}(\kappa(\cdot; x^n) \parallel \nu_{0,n})\,\mu_{0,n}(dx^n)$. -/
theorem causalMutualInfo_eq_lintegral_klDiv
    [∀ t, StandardBorelSpace (𝒴 t)] {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) [IsMarkovKernel κ] :
    causalMutualInfo μ κ = ∫⁻ x, klDiv (κ x) (marginalMeasure μ κ) ∂μ := by
  rw [causalMutualInfo_eq_channelMutualInfo, marginalMeasure_def,
    channelMutualInfo_eq_lintegral_klDiv]

/-- **Equations (1)–(3)** (`eq1`, `exis6`, `re3`): Real-valued Radon–Nikodym log-likelihood
integral identity for causal mutual information. -/
theorem toReal_causalMutualInfo_eq_integral_llr {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) [IsMarkovKernel κ]
    (hac : jointMeasure μ κ ≪ productMeasure μ κ)
    (hint : Integrable (llr (jointMeasure μ κ) (productMeasure μ κ)) (jointMeasure μ κ)) :
    (causalMutualInfo μ κ).toReal =
      ∫ z, llr (jointMeasure μ κ) (productMeasure μ κ) z ∂(jointMeasure μ κ) := by
  rw [causalMutualInfo_def, toReal_klDiv hac hint]
  simp

/-- Causal mutual information vanishes if and only if the induced joint measure equals the
product of source and output marginals. -/
theorem causalMutualInfo_eq_zero_iff {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) [IsMarkovKernel κ] :
    causalMutualInfo μ κ = 0 ↔ jointMeasure μ κ = productMeasure μ κ := by
  rw [causalMutualInfo_eq_channelMutualInfo, jointMeasure_def, productMeasure_def,
    marginalMeasure_def, channelMutualInfo_eq_zero_iff]

end CausalMutualInfoIdentities

section DirectedInfoChainRule

section EquivHelpers

private lemma mutualInfoRV_comp_equiv {α α' β β' Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace α'] [MeasurableSpace β] [MeasurableSpace β']
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (e₁ : α ≃ᵐ α') (e₂ : β ≃ᵐ β') :
    mutualInfoRV (fun ω => e₁ (X ω)) (fun ω => e₂ (Y ω)) P = mutualInfoRV X Y P := by
  refine le_antisymm
    (mutualInfoRV_comp_le (P := P) (f := e₁) (g := e₂) hX.aemeasurable hY.aemeasurable
      e₁.measurable e₂.measurable) ?_
  have h := mutualInfoRV_comp_le (P := P) (f := e₁.symm) (g := e₂.symm)
    (e₁.measurable.comp hX).aemeasurable (e₂.measurable.comp hY).aemeasurable
    e₁.symm.measurable e₂.symm.measurable
  simpa [Function.comp_def] using h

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

private lemma condMutualInfoRV_eq_mutualInfoRV_of_subsingleton {α β γ Ω : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [Subsingleton γ] [Nonempty γ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (Z : Ω → γ) (hX : Measurable X) (hY : Measurable Y) :
    condMutualInfoRV X Y Z P = mutualInfoRV X Y P := by
  let z₀ : γ := Classical.arbitrary γ
  have hZ_eq : Z = fun _ => z₀ := funext fun ω => Subsingleton.elim (Z ω) z₀
  have hZ_meas : Measurable Z := by
    rw [hZ_eq]
    exact measurable_const
  let e : β × γ ≃ᵐ β := MeasurableEquiv.mk
    { toFun := Prod.fst
      invFun := fun b => (b, z₀)
      left_inv := fun ⟨b, z⟩ => by rw [Subsingleton.elim z z₀]
      right_inv := fun _ => rfl }
    measurable_fst
    (measurable_id.prodMk measurable_const)
  have hchain := mutualInfoRV_prod_right_eq_add (P := P) hX.aemeasurable hY.aemeasurable
    hZ_meas.aemeasurable
  have h0 : mutualInfoRV X Z P = 0 := by
    have hprod : P.map (fun ω => (X ω, Z ω)) = (P.map X).prod (Measure.dirac z₀) := by
      ext s hs
      rw [Measure.map_apply (hX.prodMk hZ_meas) hs, Measure.prod_apply_symm hs,
        lintegral_dirac' z₀ (measurable_measure_prodMk_right hs),
        Measure.map_apply hX (measurable_prodMk_right hs)]
      congr 1
      ext ω
      simp [hZ_eq]
    have : IsProbabilityMeasure (P.map X) :=
      ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    rw [mutualInfoRV_def, hprod, mutualInfo_prod]
  have hleft : mutualInfoRV (fun ω => (MeasurableEquiv.refl α) (X ω))
      (fun ω => e (Y ω, Z ω)) P = mutualInfoRV X Y P := rfl
  have hleft' := mutualInfoRV_comp_equiv (P := P) hX (hY.prodMk hZ_meas) (MeasurableEquiv.refl α) e
  rw [← hleft', hleft, h0, zero_add] at hchain
  exact hchain.symm

end EquivHelpers

section SpaceEquivs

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
  subst hj
  rw [castIndex_castIndex, castIndex_rfl]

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

private def prefixZeroEquiv (𝒳 : ℕ → Type*) [∀ t, MeasurableSpace (𝒳 t)] :
    PrefixSpace 𝒳 0 ≃ᵐ 𝒳 0 :=
  MeasurableEquiv.mk
    { toFun := fun x => x 0
      invFun := fun x₀ k => castIndex (congrArg Fin.val (Fin.eq_zero k)).symm x₀
      left_inv := fun x => by
        ext k
        rcases Fin.eq_zero k with rfl
        rfl
      right_inv := fun _ => rfl }
    (measurable_pi_apply 0)
    (Measurable.of_eval fun k => (measurable_castIndex _).comp measurable_id)

private def prefixSuccEquiv (𝒳 : ℕ → Type*) [∀ t, MeasurableSpace (𝒳 t)] (m : ℕ) :
    PrefixSpace 𝒳 (m + 1) ≃ᵐ PrefixSpace 𝒳 m × 𝒳 (m + 1) :=
  MeasurableEquiv.mk
    { toFun := fun x => (prefixPrev x, x (Fin.last (m + 1)))
      invFun := snocPrefix
      left_inv := fun x => by
        ext k
        refine Fin.lastCases ?_ ?_ k
        · simp
        · intro j
          simp
      right_inv := fun ⟨u, x_last⟩ => by
        ext <;> simp }
    (measurable_prefixPrev.prodMk (measurable_pi_apply _))
    measurable_snocPrefix

private def suffixSingleEquiv (𝒳 : ℕ → Type*) [∀ t, MeasurableSpace (𝒳 t)] (m : ℕ) :
    SuffixSpace 𝒳 m (m + 1) ≃ᵐ 𝒳 (m + 1) :=
  MeasurableEquiv.mk
    { toFun := fun s => castIndex (by omega : m + 1 + 0 = m + 1) (s (Fin.mk 0 (by omega)))
      invFun := fun x_last j => castIndex (by omega : m + 1 = m + 1 + j.val) x_last
      left_inv := fun s => by
        ext j
        exact castIndex_apply₂ s (finCastVal j (by omega : 0 = j.val)) _ _
      right_inv := fun x_last => by
        dsimp only
        rw [castIndex_castIndex, castIndex_rfl] }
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
        ext j
        dsimp only
        split_ifs with hj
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
        · dsimp only [suffixProj]
          split_ifs with hk
          · omega
          · exact castIndex_apply s (finCastVal j (by omega : i + 1 + j.val - (i + 1) = j.val)) _
      right_inv := fun x => by
        ext k
        dsimp only [suffixProj]
        split_ifs with hk
        · simp [prefixTrunc_apply]
        · exact castIndex_apply x (finCastVal k (by omega : i + 1 + (k.val - (i + 1)) = k.val)) _ }
    (by
      dsimp only [Equiv.coe_fn_mk]
      refine Measurable.of_eval fun k => ?_
      split_ifs with hk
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
        ext j
        dsimp only
        split_ifs with h1 h2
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
      refine Measurable.of_eval fun j => ?_
      split_ifs with h1 h2
      · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
      · exact (measurable_castIndex (𝒳 := 𝒳) _).comp (measurable_snd.comp measurable_fst)
      · exact (measurable_castIndex (𝒳 := 𝒳) _).comp ((measurable_pi_apply _).comp measurable_snd))

end SpaceEquivs

section ChainRuleProof

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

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
  have hX_meas : Measurable X := by
    rw [hX_eq]
    exact measurable_const
  refine condMutualInfoRV_eq_zero_of_indepFun hX_meas.aemeasurable hY.aemeasurable
    hZ.aemeasurable ?_
  rw [hX_eq]
  exact indepFun_const_left x₀ (fun ω => (Y ω, Z ω))

private def pastSuccEquiv (𝒴 : ℕ → Type*) [∀ t, MeasurableSpace (𝒴 t)] (r : ℕ) :
    PastSpace 𝒴 (r + 1) ≃ᵐ PastSpace 𝒴 r × 𝒴 r :=
  MeasurableEquiv.mk
    { toFun := fun y => (fun k : Fin r => y k.castSucc, y (Fin.last r))
      invFun := fun p => Fin.snoc (α := fun k : Fin (r + 1) => 𝒴 k.val) p.1 p.2
      left_inv := fun y => by
        ext k
        refine Fin.lastCases ?_ ?_ k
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

private lemma condMutualInfoRV_past_expand
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)] {n m : ℕ} (hm1 : m + 1 ≤ n)
    (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) [IsProbabilityMeasure P] :
    ∀ (r : ℕ) (hr : r ≤ m + 1),
      condMutualInfoRV (fun z => fun k : Fin r => z.2 ⟨k.val, by omega⟩)
        (fun z => z.1 ⟨m + 1, by omega⟩)
        (fun z => prefixTrunc (Nat.le_of_succ_le hm1) z.1) P =
      ∑ i : Fin r,
        condMutualInfoRV (fun z => z.2 ⟨i.val, by omega⟩)
          (fun z => z.1 ⟨m + 1, by omega⟩)
          (fun z => (prefixTrunc (Nat.le_of_succ_le hm1) z.1,
            fun k : Fin i.val => z.2 ⟨k.val, by omega⟩)) P
  | 0, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact condMutualInfoRV_eq_zero_of_subsingleton_left
        ((measurable_pi_apply _).comp measurable_fst)
        ((measurable_prefixTrunc _).comp measurable_fst)
  | r + 1, hr1 => by
      have hr : r ≤ m + 1 := Nat.le_of_succ_le hr1
      let Xm : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒳 m :=
        fun z => prefixTrunc (Nat.le_of_succ_le hm1) z.1
      let Xnext : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → 𝒳 (m + 1) :=
        fun z => z.1 ⟨m + 1, by omega⟩
      let Ypast : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PastSpace 𝒴 r :=
        fun z k => z.2 ⟨k.val, by omega⟩
      let Yr : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → 𝒴 r := fun z => z.2 ⟨r, by omega⟩
      let Ypast1 : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PastSpace 𝒴 (r + 1) :=
        fun z k => z.2 ⟨k.val, by omega⟩
      have hXm : Measurable Xm := (measurable_prefixTrunc _).comp measurable_fst
      have hXnext : Measurable Xnext := (measurable_pi_apply _).comp measurable_fst
      have hYpast : Measurable Ypast :=
        Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd
      have hYr : Measurable Yr := (measurable_pi_apply _).comp measurable_snd
      have hYpast1 : Measurable Ypast1 :=
        Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd
      have h1 : condMutualInfoRV Ypast1 Xnext Xm P =
          condMutualInfoRV (fun z => (Ypast z, Yr z)) Xnext Xm P :=
        (condMutualInfoRV_comp_left_right_equiv (P := P) hYpast1 hXnext hXm
          (pastSuccEquiv 𝒴 r) (MeasurableEquiv.refl (𝒳 (m + 1)))).symm
      have h2 : condMutualInfoRV (fun z => (Ypast z, Yr z)) Xnext Xm P =
          condMutualInfoRV Ypast Xnext Xm P +
            condMutualInfoRV Yr Xnext (fun z => (Xm z, Ypast z)) P := by
        rw [condMutualInfoRV_comm (hYpast.prodMk hYr).aemeasurable hXnext.aemeasurable
          hXm.aemeasurable,
          condMutualInfoRV_prod_right_eq_add (P := P) hXnext.aemeasurable hYpast.aemeasurable
            hYr.aemeasurable hXm.aemeasurable,
          condMutualInfoRV_comm hXnext.aemeasurable hYpast.aemeasurable hXm.aemeasurable,
          condMutualInfoRV_comm hXnext.aemeasurable hYr.aemeasurable
            (hYpast.prodMk hXm).aemeasurable]
        congr 1
        exact (condMutualInfoRV_comp_cond_equiv (P := P) hYr hXnext
          (hYpast.prodMk hXm) MeasurableEquiv.prodComm).symm
      change condMutualInfoRV Ypast1 Xnext Xm P = _
      rw [h1, h2, condMutualInfoRV_past_expand hm1 P r hr, Fin.sum_univ_castSucc]
      rfl

private lemma mutualInfoRV_prefix_eq_sum
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)] {n : ℕ}
    (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) [IsProbabilityMeasure P] :
    ∀ (m : ℕ) (hm : m ≤ n),
      mutualInfoRV
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => prefixTrunc hm z.1)
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => prefixTrunc hm z.2) P =
      (∑ i : Fin (m + 1),
        condMutualInfoRV
          (fun z => prefixTrunc (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hm) z.1)
          (fun z => z.2 ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hm)⟩)
          (fun z => fun k : Fin i.val => z.2 ⟨k.val, by omega⟩) P) +
      (∑ i : Fin m,
        condMutualInfoRV
          (fun z => z.2 ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt i.isLt) hm)⟩)
          (fun z => fun j : Fin (m - i.val) => z.1 ⟨i.val + 1 + j.val, by omega⟩)
          (fun z => (prefixTrunc (Nat.le_trans (Nat.le_of_lt i.isLt) hm) z.1,
            fun k : Fin i.val => z.2 ⟨k.val, by omega⟩)) P)
  | 0, h0 => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [Fin.sum_univ_one]
      have hX0 : Measurable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => prefixTrunc h0 z.1) :=
        (measurable_prefixTrunc h0).comp measurable_fst
      have hY0 : Measurable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => prefixTrunc h0 z.2) :=
        (measurable_prefixTrunc h0).comp measurable_snd
      have heq := mutualInfoRV_comp_equiv (P := P) hX0 hY0
        (MeasurableEquiv.refl (PrefixSpace 𝒳 0)) (prefixZeroEquiv 𝒴)
      have hY0_apply : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          (prefixZeroEquiv 𝒴) (prefixTrunc h0 z.2)) =
          fun z => z.2 ⟨0, Nat.lt_succ_of_le h0⟩ := by
        funext z
        change (prefixTrunc h0 z.2) 0 = z.2 ⟨0, Nat.lt_succ_of_le h0⟩
        rw [prefixTrunc_apply]
        rfl
      rw [hY0_apply] at heq
      change mutualInfoRV (fun z => prefixTrunc h0 z.1)
        (fun z => z.2 ⟨0, Nat.lt_succ_of_le h0⟩) P = _ at heq
      rw [← heq]
      symm
      exact condMutualInfoRV_eq_mutualInfoRV_of_subsingleton (P := P)
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => fun k : Fin 0 => z.2 ⟨k.val, by omega⟩)
        hX0 ((measurable_pi_apply _).comp measurable_snd)
  | m + 1, hm1 => by
      have hm : m ≤ n := Nat.le_of_succ_le hm1
      let Xm : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒳 m :=
        fun z => prefixTrunc hm z.1
      let Ym : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒴 m :=
        fun z => prefixTrunc hm z.2
      let Xm1 : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒳 (m + 1) :=
        fun z => prefixTrunc hm1 z.1
      let Ym1 : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒴 (m + 1) :=
        fun z => prefixTrunc hm1 z.2
      let Xnext : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → 𝒳 (m + 1) :=
        fun z => z.1 ⟨m + 1, Nat.lt_succ_of_le hm1⟩
      let Ynext : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → 𝒴 (m + 1) :=
        fun z => z.2 ⟨m + 1, Nat.lt_succ_of_le hm1⟩
      have hXm : Measurable Xm := (measurable_prefixTrunc hm).comp measurable_fst
      have hYm : Measurable Ym := (measurable_prefixTrunc hm).comp measurable_snd
      have hXm1 : Measurable Xm1 := (measurable_prefixTrunc hm1).comp measurable_fst
      have hYm1 : Measurable Ym1 := (measurable_prefixTrunc hm1).comp measurable_snd
      have hXnext : Measurable Xnext := (measurable_pi_apply _).comp measurable_fst
      have hYnext : Measurable Ynext := (measurable_pi_apply _).comp measurable_snd
      have hprevX : (fun z => prefixPrev (Xm1 z)) = Xm := by
        ext z k; simp [Xm1, Xm, prefixPrev_apply, prefixTrunc_apply]
      have hprevY : (fun z => prefixPrev (Ym1 z)) = Ym := by
        ext z k; simp [Ym1, Ym, prefixPrev_apply, prefixTrunc_apply]
      have hlastX : (fun z => Xm1 z (Fin.last (m + 1))) = Xnext := by
        ext z; simp [Xm1, Xnext, prefixTrunc_apply]
      have hlastY : (fun z => Ym1 z (Fin.last (m + 1))) = Ynext := by
        ext z; simp [Ym1, Ynext, prefixTrunc_apply]
      have hstep1 : mutualInfoRV Xm1 Ym1 P =
          mutualInfoRV Xm1 Ym P + condMutualInfoRV Xm1 Ynext Ym P := by
        have heq := mutualInfoRV_comp_equiv (P := P) hXm1 hYm1
          (MeasurableEquiv.refl (PrefixSpace 𝒳 (m + 1)))
          ((prefixSuccEquiv 𝒴 m).trans MeasurableEquiv.prodComm)
        have hright : (fun z => ((prefixSuccEquiv 𝒴 m).trans MeasurableEquiv.prodComm) (Ym1 z)) =
            fun z => (Ynext z, Ym z) := by
          rw [← hlastY, ← hprevY]; ext z <;> rfl
        rw [hright] at heq
        change mutualInfoRV Xm1 (fun z => (Ynext z, Ym z)) P = mutualInfoRV Xm1 Ym1 P at heq
        rw [← heq]
        exact mutualInfoRV_prod_right_eq_add (P := P) hXm1.aemeasurable hYnext.aemeasurable
          hYm.aemeasurable
      have hstep2 : mutualInfoRV Xm1 Ym P =
          mutualInfoRV Xm Ym P + condMutualInfoRV Ym Xnext Xm P := by
        rw [mutualInfoRV_comm hXm1.aemeasurable hYm.aemeasurable]
        have heq := mutualInfoRV_comp_equiv (P := P) hYm hXm1
          (MeasurableEquiv.refl (PrefixSpace 𝒴 m))
          ((prefixSuccEquiv 𝒳 m).trans MeasurableEquiv.prodComm)
        have hright : (fun z => ((prefixSuccEquiv 𝒳 m).trans MeasurableEquiv.prodComm) (Xm1 z)) =
            fun z => (Xnext z, Xm z) := by
          rw [← hlastX, ← hprevX]; ext z <;> rfl
        rw [hright] at heq
        change mutualInfoRV Ym (fun z => (Xnext z, Xm z)) P = mutualInfoRV Ym Xm1 P at heq
        rw [← heq, mutualInfoRV_prod_right_eq_add (P := P) hYm.aemeasurable hXnext.aemeasurable
          hXm.aemeasurable, mutualInfoRV_comm hYm.aemeasurable hXm.aemeasurable]
      have hexp := condMutualInfoRV_past_expand hm1 P (m + 1) (le_refl _)
      have hYm_eq : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          fun k : Fin (m + 1) => z.2 ⟨k.val, by omega⟩) = Ym := by
        ext z k; simp [Ym, prefixTrunc_apply]
      rw [hYm_eq, Fin.sum_univ_castSucc (n := m)] at hexp
      dsimp only [Fin.val_last] at hexp
      change condMutualInfoRV Ym Xnext Xm P = _ at hexp
      change mutualInfoRV Xm1 Ym1 P = _
      rw [hstep1, hstep2, hexp, mutualInfoRV_prefix_eq_sum P m hm,
        Fin.sum_univ_castSucc (n := m + 1)]
      have hlast : condMutualInfoRV (fun z => z.2 ⟨m, by omega⟩) Xnext
          (fun z => (Xm z, fun k : Fin m => z.2 ⟨k.val, by omega⟩)) P =
        condMutualInfoRV
          (fun z => z.2 ⟨m, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (Fin.last m).isLt) hm1)⟩)
          (fun z => fun j : Fin (m + 1 - m) => z.1 ⟨m + 1 + j.val, by omega⟩)
          (fun z => (prefixTrunc (Nat.le_trans (Nat.le_of_lt (Fin.last m).isLt) hm1) z.1,
            fun k : Fin m => z.2 ⟨k.val, by omega⟩)) P := by
        have hYm_meas :
            Measurable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => z.2 ⟨m, by omega⟩) :=
          (measurable_pi_apply _).comp measurable_snd
        have hcond_meas : Measurable
            (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
              (Xm z, fun k : Fin m => z.2 ⟨k.val, by omega⟩)) :=
          hXm.prodMk (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd)
        have heq := condMutualInfoRV_comp_left_right_equiv (P := P) hYm_meas hXnext hcond_meas
          (MeasurableEquiv.refl (𝒴 m)) (suffixSingleEquiv 𝒳 m).symm
        have hright : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            (suffixSingleEquiv 𝒳 m).symm (Xnext z)) =
            fun z (j : Fin (m + 1 - m)) => z.1 ⟨m + 1 + j.val, by omega⟩ := by
          funext z j
          dsimp only [suffixSingleEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
            Equiv.coe_fn_symm_mk, castIndex, Xnext]
          have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
          subst hj; rfl
        rw [hright] at heq
        exact heq.symm
      have hmid :
          (∑ i : Fin m,
            condMutualInfoRV
              (fun z => z.2 ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt i.isLt) hm)⟩)
              (fun z => fun j : Fin (m - i.val) => z.1 ⟨i.val + 1 + j.val, by omega⟩)
              (fun z => (prefixTrunc (Nat.le_trans (Nat.le_of_lt i.isLt) hm) z.1,
                fun k : Fin i.val => z.2 ⟨k.val, by omega⟩)) P) +
          (∑ i : Fin m,
            condMutualInfoRV (fun z => z.2 ⟨i.castSucc.val, by omega⟩)
              (fun z => z.1 ⟨m + 1, by omega⟩)
              (fun z => (Xm z, fun k : Fin i.castSucc.val => z.2 ⟨k.val, by omega⟩)) P) =
          ∑ i : Fin m,
            condMutualInfoRV
              (fun z => z.2 ⟨i.val, Nat.lt_succ_of_le
                (Nat.le_trans (Nat.le_of_lt i.castSucc.isLt) hm1)⟩)
              (fun z => fun j : Fin (m + 1 - i.val) => z.1 ⟨i.val + 1 + j.val, by omega⟩)
              (fun z => (prefixTrunc (Nat.le_trans (Nat.le_of_lt i.castSucc.isLt) hm1) z.1,
                fun k : Fin i.val => z.2 ⟨k.val, by omega⟩)) P := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.val ≤ m := Nat.le_of_lt i.isLt
        let Yi : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → 𝒴 i.val := fun z => z.2 ⟨i.val, by omega⟩
        let Xsuf : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → SuffixSpace 𝒳 i.val m :=
          fun z j => z.1 ⟨i.val + 1 + j.val, by omega⟩
        let Zi : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → PrefixSpace 𝒳 i.val × PastSpace 𝒴 i.val :=
          fun z =>
            (prefixTrunc (Nat.le_trans hi hm) z.1, fun k : Fin i.val => z.2 ⟨k.val, by omega⟩)
        have hYi : Measurable Yi := (measurable_pi_apply _).comp measurable_snd
        have hXsuf : Measurable Xsuf :=
          Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst
        have hZi : Measurable Zi :=
          ((measurable_prefixTrunc _).comp measurable_fst).prodMk
            (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd)
        let eCond : (PrefixSpace 𝒳 i.val × SuffixSpace 𝒳 i.val m) × PastSpace 𝒴 i.val ≃ᵐ
            SuffixSpace 𝒳 i.val m × (PrefixSpace 𝒳 i.val × PastSpace 𝒴 i.val) :=
          MeasurableEquiv.mk
            { toFun := fun p => (p.1.2, (p.1.1, p.2))
              invFun := fun p => ((p.2.1, p.1), p.2.2)
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
            ((measurable_snd.comp measurable_fst).prodMk
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
            (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
              (measurable_snd.comp measurable_snd))
        have hcond_eq :
            condMutualInfoRV Yi Xnext
              (fun z => (Xm z, fun k : Fin i.val => z.2 ⟨k.val, by omega⟩)) P =
            condMutualInfoRV Yi Xnext (fun z => (Xsuf z, Zi z)) P := by
          have hPast_meas : Measurable
              (fun (z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) (k : Fin i.val) =>
                z.2 ⟨k.val, by omega⟩) :=
            Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd
          have heq := condMutualInfoRV_comp_cond_equiv (P := P) hYi hXnext
            (hXm.prodMk hPast_meas)
            (((prefixSuffixEquiv 𝒳 hi).symm.prodCongr
              (MeasurableEquiv.refl (PastSpace 𝒴 i.val))).trans eCond)
          have hZ : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
              (((prefixSuffixEquiv 𝒳 hi).symm.prodCongr
                (MeasurableEquiv.refl (PastSpace 𝒴 i.val))).trans eCond)
                (Xm z, fun k : Fin i.val => z.2 ⟨k.val, by omega⟩)) =
              fun z => (Xsuf z, Zi z) := by
            funext z
            dsimp only [MeasurableEquiv.coe_trans, Function.comp_apply,
              MeasurableEquiv.prodCongr, MeasurableEquiv.refl_apply, prefixSuffixEquiv,
              MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk,
              Equiv.prodCongr_apply, Prod.map_apply, eCond, Xsuf, Zi, Xm, suffixProj]
            ext k <;> simp [suffixProj, prefixTrunc_apply]
          rw [hZ] at heq
          exact heq.symm
        change _ + condMutualInfoRV Yi Xnext
          (fun z => (Xm z, fun k : Fin i.val => z.2 ⟨k.val, by omega⟩)) P = _
        rw [hcond_eq, ← condMutualInfoRV_prod_right_eq_add (P := P) hYi.aemeasurable
          hXsuf.aemeasurable hXnext.aemeasurable hZi.aemeasurable]
        have heq := condMutualInfoRV_comp_left_right_equiv (P := P) hYi
          (hXsuf.prodMk hXnext) hZi (MeasurableEquiv.refl (𝒴 i.val))
          (suffixSuccEquiv 𝒳 hi).symm
        have hright : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            (suffixSuccEquiv 𝒳 hi).symm (Xsuf z, Xnext z)) =
            fun z (j : Fin (m + 1 - i.val)) => z.1 ⟨i.val + 1 + j.val, by omega⟩ := by
          funext z j
          dsimp only [suffixSuccEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
            Equiv.coe_fn_symm_mk, Xsuf, Xnext]
          split_ifs with hj
          · rfl
          · exact castIndex_apply (ι := Fin (n + 1)) (idx := Fin.val) z.1
              (finCastVal ⟨i.val + 1 + j.val, by omega⟩ (by omega : m + 1 = i.val + 1 + j.val)) _
        rw [hright] at heq
        exact heq.symm
      have hsum_split :
          (∑ i : Fin (m + 1),
            condMutualInfoRV
              (fun z => z.2 ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt i.isLt) hm1)⟩)
              (fun z => fun j : Fin (m + 1 - i.val) => z.1 ⟨i.val + 1 + j.val, by omega⟩)
              (fun z => (prefixTrunc (Nat.le_trans (Nat.le_of_lt i.isLt) hm1) z.1,
                fun k : Fin i.val => z.2 ⟨k.val, by omega⟩)) P) =
          (∑ i : Fin m,
            condMutualInfoRV
              (fun z => z.2 ⟨i.castSucc.val, Nat.lt_succ_of_le
                (Nat.le_trans (Nat.le_of_lt i.castSucc.isLt) hm1)⟩)
              (fun z => fun j : Fin (m + 1 - i.castSucc.val) =>
                z.1 ⟨i.castSucc.val + 1 + j.val, by omega⟩)
              (fun z => (prefixTrunc (Nat.le_trans (Nat.le_of_lt i.castSucc.isLt) hm1) z.1,
                fun k : Fin i.castSucc.val => z.2 ⟨k.val, by omega⟩)) P) +
          condMutualInfoRV
            (fun z => z.2 ⟨(Fin.last m).val, Nat.lt_succ_of_le
              (Nat.le_trans (Nat.le_of_lt (Fin.last m).isLt) hm1)⟩)
            (fun z => fun j : Fin (m + 1 - (Fin.last m).val) =>
              z.1 ⟨(Fin.last m).val + 1 + j.val, by omega⟩)
            (fun z => (prefixTrunc (Nat.le_trans (Nat.le_of_lt (Fin.last m).isLt) hm1) z.1,
              fun k : Fin (Fin.last m).val => z.2 ⟨k.val, by omega⟩)) P :=
        Fin.sum_univ_castSucc _
      rw [hlast, hsum_split]
      have hYm_last :
          (fun (z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) (k : Fin (Fin.last (m + 1)).val) =>
            z.2 ⟨k.val, by omega⟩) = Ym := hYm_eq
      rw [hYm_last]
      simp only [add_assoc]
      conv_lhs =>
        rhs
        rw [← add_assoc]
      rw [hmid]
      ac_rfl

/-- **Exact directed information chain rule** (Section 2.1): For any joint probability measure $P$
on $\mathcal{X}_{0,n} \times \mathcal{Y}_{0,n}$,
$$I(X^n; Y^n) = I(X^n \to Y^n) + \sum_{i=0}^{n-1} I(Y_i; X_{i+1}^n \mid X^i, Y^{i-1}).$$ -/
theorem mutualInfo_eq_directedInfo_add_sum_condMutualInfoRV
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)] {n : ℕ}
    (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) [IsProbabilityMeasure P] :
    mutualInfo P = directedInfo P +
      ∑ i : Fin n,
        condMutualInfoRV
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            z.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            fun j : Fin (n - i.val) => z.1 ⟨i.val + 1 + j.val, by omega⟩)
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            (prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1,
              fun k : Fin i.val => z.2 ⟨k.val, by omega⟩))
          P := by
  have h := mutualInfoRV_prefix_eq_sum P n (le_refl n)
  have hmap : P.map (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
      (prefixTrunc (le_refl n) z.1, prefixTrunc (le_refl n) z.2)) = P := by
    have hid : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        (prefixTrunc (le_refl n) z.1, prefixTrunc (le_refl n) z.2)) = id := by
      ext z k <;> simp [prefixTrunc_apply]
    rw [hid, Measure.map_id]
  rw [mutualInfoRV_def, hmap] at h
  rw [directedInfo_def]
  exact h

/-- **Directed information data processing bound** (Section 2.1): $I(X^n \to Y^n) \le I(X^n; Y^n)$
for every joint probability measure $P$ on $\mathcal{X}_{0,n} \times \mathcal{Y}_{0,n}$. -/
theorem directedInfo_le_mutualInfo
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)] {n : ℕ}
    (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) [IsProbabilityMeasure P] :
    directedInfo P ≤ mutualInfo P := by
  rw [mutualInfo_eq_directedInfo_add_sum_condMutualInfoRV P]
  exact le_self_add

end ChainRuleProof

end DirectedInfoChainRule

end Papers.arxiv_1202_0895
