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

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Mathlib.Probability.Kernel.Composition.CompProd

/-!
# Core Definitions for Causal Rate Distortion on Abstract Alphabets

This module formalizes the foundational definitions of Sections 1, 2, and 4.1 of
Stavrou, Charalambous, and Kourtellaris (`arXiv:1202.0895v1`):

* Finite-horizon product alphabets `PrefixSpace` ($\mathcal{X}_{0,n}, \mathcal{Y}_{0,n}$) and
  past-symbol spaces `PastSpace` ($\mathcal{Y}_{0,i-1}$).
* Causal reproduction coders (`IsCausalCoder`, Definition 1.1).
* Stochastic kernels (`StochasticKernel`, Definition 2.1), non-causal data compression channels,
  causal kernel sequences (`CausalKernelSeq`), causal convolution (`causalConvolve`), and the
  family of causal product data compression channels (`CausalChannelSet`, Definition 2.2).
* Induced joint (`jointMeasure`, **P1**), output marginal (`marginalMeasure`, **P2**), and
  reference product (`productMeasure`, **P3**) probability measures, together with the causal
  mutual information functional `causalMutualInfo` ($\mathbb{I}_{X^n \to Y^n}$) and Massey's
  directed information `directedInfo` ($I(X^n \to Y^n)$).
* Distortion functions (`totalDistortion`, `avgDistortion`, `expectedDistortion`), feasible
  causal kernels (`feasibleCausalKernels`, $\overrightarrow{Q}_{0,n}(D)$), finite-horizon
  causal information rate-distortion function (`causalInfoRateDistortion`, $R_{0,n}^c(D)$), and
  asymptotic causal information rate-distortion function (`asymptoticCausalInfoRDF`, $R^c(D)$)
  (Definition 2.4).
* Operational causal source codes (`CausalCode`, Definition 2.5), achievable rate-distortion
  pairs (`IsAchievableRateDistortion`, Definition 2.6), operational causal rate-distortion
  function (`operationalCausalRDF`, Definition 2.7), directed-information and distortion typical
  sets (`dirInfoTypicalSet`, `distortionTypicalSet`, Definition 2.8), stable sources
  (`IsStableSource`, Definition 2.9), and stationarity (`IsStationaryCausalSeq`,
  Assumption 4.1).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_1202_0895

section Alphabets

variable {𝒳 𝒴 : ℕ → Type*}

/-- Finite-horizon product alphabet $\mathcal{X}_{0,n} = \prod_{k=0}^n \mathcal{X}_k$. -/
abbrev PrefixSpace (𝒳 : ℕ → Type*) (n : ℕ) : Type _ :=
  ∀ i : Fin (n + 1), 𝒳 i.val

/-- Past-symbol product alphabet $\mathcal{Y}_{0,i-1} = \prod_{k=0}^{i-1} \mathcal{Y}_k$
(a singleton `Fin 0`-indexed product when `i = 0`). -/
abbrev PastSpace (𝒴 : ℕ → Type*) (i : ℕ) : Type _ :=
  ∀ k : Fin i, 𝒴 k.val

/-- Truncation of an $n$-horizon sequence $x^n \in \mathcal{X}_{0,n}$ to $x^m \in \mathcal{X}_{0,m}$
for $m \le n$. -/
def prefixTrunc {m n : ℕ} (h : m ≤ n) (x : PrefixSpace 𝒳 n) : PrefixSpace 𝒳 m :=
  fun i => x ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.isLt) h)⟩

@[simp]
theorem prefixTrunc_apply {m n : ℕ} (h : m ≤ n) (x : PrefixSpace 𝒳 n) (i : Fin (m + 1)) :
    prefixTrunc h x i =
      x ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.isLt) h)⟩ := by
  unfold prefixTrunc
  rfl

/-- One-step prefix projection $x^{m+1} \mapsto x^m$. -/
def prefixPrev {m : ℕ} (x : PrefixSpace 𝒳 (m + 1)) : PrefixSpace 𝒳 m :=
  fun k => x k.castSucc

@[simp]
theorem prefixPrev_apply {m : ℕ} (x : PrefixSpace 𝒳 (m + 1)) (k : Fin (m + 1)) :
    prefixPrev x k = x k.castSucc := by
  unfold prefixPrev
  rfl

/-- Appending a new symbol $y_{m+1}$ to a prefix $y^m \in \mathcal{Y}_{0,m}$. -/
def snocPrefix {m : ℕ} (p : PrefixSpace 𝒴 m × 𝒴 (m + 1)) : PrefixSpace 𝒴 (m + 1) :=
  Fin.snoc (α := fun k : Fin (m + 2) => 𝒴 k.val) p.1 p.2

@[simp]
theorem snocPrefix_apply_castSucc {m : ℕ} (p : PrefixSpace 𝒴 m × 𝒴 (m + 1)) (k : Fin (m + 1)) :
    snocPrefix p k.castSucc = p.1 k := by
  unfold snocPrefix
  exact Fin.snoc_castSucc (α := fun j : Fin (m + 2) => 𝒴 j.val) p.2 p.1 k

@[simp]
theorem snocPrefix_apply_last {m : ℕ} (p : PrefixSpace 𝒴 m × 𝒴 (m + 1)) :
    snocPrefix p (Fin.last (m + 1)) = p.2 := by
  unfold snocPrefix
  exact Fin.snoc_last (α := fun j : Fin (m + 2) => 𝒴 j.val) p.2 p.1

theorem measurable_prefixTrunc [∀ t, MeasurableSpace (𝒳 t)] {m n : ℕ} (h : m ≤ n) :
    Measurable (prefixTrunc (𝒳 := 𝒳) h) := by
  refine Measurable.of_eval fun i => ?_
  exact measurable_pi_apply _

theorem measurable_prefixPrev [∀ t, MeasurableSpace (𝒳 t)] {m : ℕ} :
    Measurable (prefixPrev (𝒳 := 𝒳) (m := m)) := by
  refine Measurable.of_eval fun k => ?_
  exact measurable_pi_apply _

theorem measurable_snocPrefix [∀ t, MeasurableSpace (𝒴 t)] {m : ℕ} :
    Measurable (snocPrefix (𝒴 := 𝒴) (m := m)) := by
  refine Measurable.of_eval fun k => ?_
  refine Fin.lastCases ?_ ?_ k
  · simp only [snocPrefix_apply_last]
    exact measurable_snd
  · intro j
    simp only [snocPrefix_apply_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- One-step left shift $x^{m+1} \mapsto (x_1, \ldots, x_{m+1})$ on homogeneous alphabets. -/
def shiftPrefix {X₀ : Type*} {m : ℕ} (x : PrefixSpace (fun _ => X₀) (m + 1)) :
    PrefixSpace (fun _ => X₀) m :=
  fun k => x k.succ

@[simp]
theorem shiftPrefix_apply {X₀ : Type*} {m : ℕ} (x : PrefixSpace (fun _ => X₀) (m + 1))
    (k : Fin (m + 1)) :
    shiftPrefix x k = x k.succ := by
  unfold shiftPrefix
  rfl

theorem measurable_shiftPrefix {X₀ : Type*} [MeasurableSpace X₀] {m : ℕ} :
    Measurable (shiftPrefix (X₀ := X₀) (m := m)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- Contiguous window slice $x^n \mapsto (x_k, x_{k+1}, \ldots, x_{k+m})$ on homogeneous
alphabets for $k + m \le n$. -/
def windowSlice {X₀ : Type*} {n : ℕ} (k m : ℕ) (hk : k + m ≤ n)
    (x : PrefixSpace (fun _ => X₀) n) : PrefixSpace (fun _ => X₀) m :=
  fun j => x ⟨k + j.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.add_le_add_left
    (Nat.le_of_lt_succ j.isLt) k) hk)⟩

@[simp]
theorem windowSlice_apply {X₀ : Type*} {n : ℕ} (k m : ℕ) (hk : k + m ≤ n)
    (x : PrefixSpace (fun _ => X₀) n) (j : Fin (m + 1)) :
    windowSlice k m hk x j =
      x ⟨k + j.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.add_le_add_left
        (Nat.le_of_lt_succ j.isLt) k) hk)⟩ := by
  unfold windowSlice
  rfl

theorem measurable_windowSlice {X₀ : Type*} [MeasurableSpace X₀] {n : ℕ} (k m : ℕ)
    (hk : k + m ≤ n) :
    Measurable (windowSlice (X₀ := X₀) k m hk) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- **Definition 1.1** (`causal_coder`): A sequence of reproduction functions $\{f_i\}_{i=0}^n$ is
causal if $f_i(x^n) = f_i(\tilde{x}^n)$ whenever $x^i = \tilde{x}^i$ for all $i \le n$. -/
def IsCausalCoder (n : ℕ) (f : ∀ i : Fin (n + 1), PrefixSpace 𝒳 n → 𝒴 i.val) : Prop :=
  ∀ (i : Fin (n + 1)) (x x' : PrefixSpace 𝒳 n),
    prefixTrunc (Nat.le_of_lt_succ i.isLt) x = prefixTrunc (Nat.le_of_lt_succ i.isLt) x' →
      f i x = f i x'

theorem isCausalCoder_def (n : ℕ) (f : ∀ i : Fin (n + 1), PrefixSpace 𝒳 n → 𝒴 i.val) :
    IsCausalCoder n f ↔
      ∀ (i : Fin (n + 1)) (x x' : PrefixSpace 𝒳 n),
        prefixTrunc (Nat.le_of_lt_succ i.isLt) x = prefixTrunc (Nat.le_of_lt_succ i.isLt) x' →
          f i x = f i x' := by
  unfold IsCausalCoder
  rfl

end Alphabets

section Kernels

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

/-- **Definition 2.1** (`stochastic kernel`): A stochastic kernel on $Y$ given $X$ is a
measurable transition kernel `ProbabilityTheory.Kernel X Y` (equipped with
`ProbabilityTheory.IsMarkovKernel` for probability kernels). -/
abbrev StochasticKernel (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] : Type _ :=
  ProbabilityTheory.Kernel X Y

/-- Sequence of causal transition kernels $q_i(dy_i; y^{i-1}, x^i)$ for $i = 0, \ldots, n$
(**Definition 2.2**). -/
abbrev CausalKernelSeq (𝒳 𝒴 : ℕ → Type*) [∀ t, MeasurableSpace (𝒳 t)]
    [∀ t, MeasurableSpace (𝒴 t)] (n : ℕ) : Type _ :=
  ∀ i : Fin (n + 1),
    ProbabilityTheory.Kernel (PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) (𝒴 i.val)

/-- Auxiliary inductive causal convolution $\otimes_{i=0}^m q_i(dy_i; y^{i-1}, x^i)$ for
$m \le n$. -/
noncomputable def causalConvolveAux {n : ℕ} (q : CausalKernelSeq 𝒳 𝒴 n) :
    ∀ (m : ℕ), m ≤ n → ProbabilityTheory.Kernel (PrefixSpace 𝒳 m) (PrefixSpace 𝒴 m)
  | 0, hm =>
      let q0 := (q ⟨0, Nat.lt_succ_of_le hm⟩).comap
        (fun x : PrefixSpace 𝒳 0 => ((fun k : Fin 0 => Fin.elim0 k), x))
        (Measurable.prodMk (Measurable.of_eval fun k => Fin.elim0 k) measurable_id)
      q0.map (fun y₀ : 𝒴 0 => fun k : Fin 1 => (Fin.eq_zero k) ▸ y₀)
  | m + 1, hm =>
      let prev := (causalConvolveAux q m (Nat.le_of_succ_le hm)).comap
        (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev
      let step := (q ⟨m + 1, Nat.lt_succ_of_le hm⟩).comap
        (fun p : PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m => (p.2, p.1))
        measurable_swap
      (prev ⊗ₖ step).map (snocPrefix (𝒴 := 𝒴))

instance instIsMarkovKernel_causalConvolveAux {n : ℕ} (q : CausalKernelSeq 𝒳 𝒴 n)
    [hq : ∀ i, IsMarkovKernel (q i)] :
    ∀ (m : ℕ) (hm : m ≤ n), IsMarkovKernel (causalConvolveAux q m hm)
  | 0, hm => by
      dsimp only [causalConvolveAux]
      have : IsMarkovKernel (q ⟨0, Nat.lt_succ_of_le hm⟩) := hq _
      refine Kernel.IsMarkovKernel.map _ ?_
      refine Measurable.of_eval fun k => ?_
      rcases Fin.eq_zero k with rfl
      exact measurable_id
  | m + 1, hm => by
      dsimp only [causalConvolveAux]
      have : IsMarkovKernel (causalConvolveAux q m (Nat.le_of_succ_le hm)) :=
        instIsMarkovKernel_causalConvolveAux q m (Nat.le_of_succ_le hm)
      have : IsMarkovKernel (q ⟨m + 1, Nat.lt_succ_of_le hm⟩) := hq _
      exact Kernel.IsMarkovKernel.map _ measurable_snocPrefix

theorem causalConvolveAux_zero {n : ℕ} (q : CausalKernelSeq 𝒳 𝒴 n) (hm : 0 ≤ n) :
    causalConvolveAux q 0 hm =
      ((q ⟨0, Nat.lt_succ_of_le hm⟩).comap
        (fun x : PrefixSpace 𝒳 0 => ((fun k : Fin 0 => Fin.elim0 k), x))
        (Measurable.prodMk (Measurable.of_eval fun k => Fin.elim0 k) measurable_id)).map
        (fun y₀ : 𝒴 0 => fun k : Fin 1 => (Fin.eq_zero k) ▸ y₀) := by
  unfold causalConvolveAux
  rfl

theorem causalConvolveAux_succ {n m : ℕ} (q : CausalKernelSeq 𝒳 𝒴 n) (hm : m + 1 ≤ n) :
    causalConvolveAux q (m + 1) hm =
      (((causalConvolveAux q m (Nat.le_of_succ_le hm)).comap
        (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev) ⊗ₖ
        ((q ⟨m + 1, Nat.lt_succ_of_le hm⟩).comap
          (fun p : PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m => (p.2, p.1))
          measurable_swap)).map (snocPrefix (𝒴 := 𝒴)) := by
  conv_lhs => unfold causalConvolveAux

/-- **Definition 2.2(2)**: Causal product data compression channel
$\overrightarrow{q}_{0,n}(dy^n; x^n) \triangleq \otimes_{i=0}^n q_i(dy_i; y^{i-1}, x^i)$. -/
noncomputable def causalConvolve {n : ℕ} (q : CausalKernelSeq 𝒳 𝒴 n) :
    ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n) :=
  causalConvolveAux q n (le_refl n)

theorem causalConvolve_def {n : ℕ} (q : CausalKernelSeq 𝒳 𝒴 n) :
    causalConvolve q = causalConvolveAux q n (le_refl n) := by
  unfold causalConvolve
  rfl

instance instIsMarkovKernel_causalConvolve {n : ℕ} (q : CausalKernelSeq 𝒳 𝒴 n)
    [∀ i, IsMarkovKernel (q i)] :
    IsMarkovKernel (causalConvolve q) :=
  instIsMarkovKernel_causalConvolveAux q n (le_refl n)

/-- The set $\overrightarrow{\mathcal{Q}}(\mathcal{Y}_{0,n}; \mathcal{X}_{0,n})$ of causal
product data compression channels (**Definition 2.2**). -/
def CausalChannelSet (𝒳 𝒴 : ℕ → Type*) [∀ t, MeasurableSpace (𝒳 t)]
    [∀ t, MeasurableSpace (𝒴 t)] (n : ℕ) :
    Set (ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) :=
  {κ | ∃ q : CausalKernelSeq 𝒳 𝒴 n, (∀ i, IsMarkovKernel (q i)) ∧ κ = causalConvolve q}

theorem mem_causalChannelSet_iff {n : ℕ}
    {κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)} :
    κ ∈ CausalChannelSet 𝒳 𝒴 n ↔
      ∃ q : CausalKernelSeq 𝒳 𝒴 n, (∀ i, IsMarkovKernel (q i)) ∧ κ = causalConvolve q := by
  unfold CausalChannelSet
  rfl

theorem causalConvolve_mem_causalChannelSet {n : ℕ} (q : CausalKernelSeq 𝒳 𝒴 n)
    [hq : ∀ i, IsMarkovKernel (q i)] :
    causalConvolve q ∈ CausalChannelSet 𝒳 𝒴 n :=
  ⟨q, hq, rfl⟩

theorem isMarkovKernel_of_mem_causalChannelSet {n : ℕ}
    {κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)}
    (hκ : κ ∈ CausalChannelSet 𝒳 𝒴 n) :
    IsMarkovKernel κ := by
  rcases hκ with ⟨q, hq, rfl⟩
  exact instIsMarkovKernel_causalConvolve q

/-- **P1**: The joint probability measure $P_{0,n} = \mu_{0,n} \otimes_m \kappa$ on
$\mathcal{X}_{0,n} \times \mathcal{Y}_{0,n}$. -/
noncomputable def jointMeasure {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) :
    Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) :=
  μ ⊗ₘ κ

theorem jointMeasure_def {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) :
    jointMeasure μ κ = μ ⊗ₘ κ := by
  unfold jointMeasure
  rfl

/-- **P2**: The output marginal probability measure $\nu_{0,n} = \kappa \circ_m \mu_{0,n}$ on
$\mathcal{Y}_{0,n}$. -/
noncomputable def marginalMeasure {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) :
    Measure (PrefixSpace 𝒴 n) :=
  κ ∘ₘ μ

theorem marginalMeasure_def {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) :
    marginalMeasure μ κ = κ ∘ₘ μ := by
  unfold marginalMeasure
  rfl

/-- **P3**: The product measure $\pi_{0,n} = \mu_{0,n} \times \nu_{0,n}$ of source and output
marginals. -/
noncomputable def productMeasure {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) :
    Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) :=
  μ.prod (marginalMeasure μ κ)

theorem productMeasure_def {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) :
    productMeasure μ κ = μ.prod (marginalMeasure μ κ) := by
  unfold productMeasure
  rfl

theorem jointMeasure_fst {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) [IsMarkovKernel κ] :
    (jointMeasure μ κ).fst = μ :=
  Measure.fst_compProd μ κ

theorem jointMeasure_snd {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [SFinite μ]
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) [IsSFiniteKernel κ] :
    (jointMeasure μ κ).snd = marginalMeasure μ κ :=
  Measure.snd_compProd μ κ

/-- **Equations (1)–(3)**: Causal mutual information functional
$\mathbb{I}_{X^n \to Y^n}(\mu_{0,n}, \kappa) = \mathbb{D}(P_{0,n} \parallel \pi_{0,n})$. -/
noncomputable def causalMutualInfo {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) : ℝ≥0∞ :=
  klDiv (jointMeasure μ κ) (productMeasure μ κ)

theorem causalMutualInfo_def {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) :
    causalMutualInfo μ κ = klDiv (jointMeasure μ κ) (productMeasure μ κ) := by
  unfold causalMutualInfo
  rfl

theorem causalMutualInfo_eq_channelMutualInfo {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) [IsMarkovKernel κ] :
    causalMutualInfo μ κ = channelMutualInfo μ κ :=
  (channelMutualInfo_eq_klDiv_compProd_prod μ κ).symm

/-- Massey's directed information $I(X^n \to Y^n) \triangleq \sum_{i=0}^n I(X^i; Y_i \mid Y^{i-1})$
evaluated on a joint measure $P$ on $\mathcal{X}_{0,n} \times \mathcal{Y}_{0,n}$. -/
noncomputable def directedInfo [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)] {n : ℕ}
    (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) [IsFiniteMeasure P] : ℝ≥0∞ :=
  ∑ i : Fin (n + 1),
    condMutualInfoRV
      (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
      (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => z.2 i)
      (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => fun k : Fin i.val =>
        z.2 ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩)
      P

theorem directedInfo_def [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)] {n : ℕ}
    (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) [IsFiniteMeasure P] :
    directedInfo P =
      ∑ i : Fin (n + 1),
        condMutualInfoRV
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
            prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => z.2 i)
          (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => fun k : Fin i.val =>
            z.2 ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩)
          P := by
  unfold directedInfo
  rfl

end Kernels

section RateDistortion

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

/-- Sequence of per-step distortion functions $\rho_i : \mathcal{X}_{0,i} \times \mathcal{Y}_{0,i}
\to \mathbb{R}$ for $i = 0, \ldots, n$. -/
abbrev DistortionSeq (𝒳 𝒴 : ℕ → Type*) (n : ℕ) : Type _ :=
  ∀ i : Fin (n + 1), PrefixSpace 𝒳 i.val → PrefixSpace 𝒴 i.val → ℝ

/-- Unnormalized cumulative distortion $\sum_{i=0}^n \rho_i(x^i, y^i)$. -/
def totalDistortion {n : ℕ} (ρ : DistortionSeq 𝒳 𝒴 n)
    (x : PrefixSpace 𝒳 n) (y : PrefixSpace 𝒴 n) : ℝ :=
  ∑ i : Fin (n + 1),
    ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) x) (prefixTrunc (Nat.le_of_lt_succ i.isLt) y)

omit [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)] in
theorem totalDistortion_def {n : ℕ} (ρ : DistortionSeq 𝒳 𝒴 n)
    (x : PrefixSpace 𝒳 n) (y : PrefixSpace 𝒴 n) :
    totalDistortion ρ x y =
      ∑ i : Fin (n + 1),
        ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) x)
          (prefixTrunc (Nat.le_of_lt_succ i.isLt) y) := by
  unfold totalDistortion
  rfl

/-- Normalized block distortion $d_{0,n}(x^n, y^n) = \frac{1}{n+1} \sum_{i=0}^n \rho_i(x^i, y^i)$.
-/
noncomputable def avgDistortion {n : ℕ} (ρ : DistortionSeq 𝒳 𝒴 n)
    (x : PrefixSpace 𝒳 n) (y : PrefixSpace 𝒴 n) : ℝ :=
  totalDistortion ρ x y / (n + 1 : ℝ)

omit [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)] in
theorem avgDistortion_def {n : ℕ} (ρ : DistortionSeq 𝒳 𝒴 n)
    (x : PrefixSpace 𝒳 n) (y : PrefixSpace 𝒴 n) :
    avgDistortion ρ x y = totalDistortion ρ x y / (n + 1 : ℝ) := by
  unfold avgDistortion
  rfl

/-- Expected block distortion $\mathbb{E}_{\mu_{0,n} \otimes \kappa}[d_{0,n}(X^n, Y^n)]$. -/
noncomputable def expectedDistortion {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) : ℝ :=
  ∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, avgDistortion ρ z.1 z.2 ∂(jointMeasure μ κ)

theorem expectedDistortion_def {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) :
    expectedDistortion μ κ ρ =
      ∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, avgDistortion ρ z.1 z.2 ∂(jointMeasure μ κ) := by
  unfold expectedDistortion
  rfl

/-- **Definition 2.4** (`def1`, eq. (4)): Distortion-feasible causal kernel set
$\overrightarrow{Q}_{0,n}(D) = \{\overrightarrow{q}_{0,n} \in \overrightarrow{\mathcal{Q}} :
\mathbb{E}[d_{0,n}(X^n, Y^n)] \le D\}$. -/
def feasibleCausalKernels {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (D : ℝ) :
    Set (ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) :=
  {κ ∈ CausalChannelSet 𝒳 𝒴 n |
    Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2)
      (jointMeasure μ κ) ∧
    expectedDistortion μ κ ρ ≤ D}

theorem mem_feasibleCausalKernels_iff {n : ℕ} {μ : Measure (PrefixSpace 𝒳 n)}
    {ρ : DistortionSeq 𝒳 𝒴 n} {D : ℝ}
    {κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)} :
    κ ∈ feasibleCausalKernels μ ρ D ↔
      κ ∈ CausalChannelSet 𝒳 𝒴 n ∧
        Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2)
          (jointMeasure μ κ) ∧
        expectedDistortion μ κ ρ ≤ D := by
  unfold feasibleCausalKernels
  rfl

/-- **Definition 2.4** (`def1`, eq. (5)): Finite-horizon causal information rate-distortion
function $R_{0,n}^c(D) \triangleq \inf_{\overrightarrow{q}_{0,n} \in \overrightarrow{Q}_{0,n}(D)}
\frac{1}{n+1} \mathbb{I}_{X^n \to Y^n}(\mu_{0,n}, \overrightarrow{q}_{0,n})$. -/
noncomputable def causalInfoRateDistortion {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (D : ℝ) : ℝ≥0∞ :=
  ⨅ κ ∈ feasibleCausalKernels μ ρ D, causalMutualInfo μ κ / (n + 1 : ℝ≥0∞)

theorem causalInfoRateDistortion_def {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (D : ℝ) :
    causalInfoRateDistortion μ ρ D =
      ⨅ κ ∈ feasibleCausalKernels μ ρ D, causalMutualInfo μ κ / (n + 1 : ℝ≥0∞) := by
  unfold causalInfoRateDistortion
  rfl

/-- **Definition 2.4** (`def1`): Asymptotic causal information rate-distortion function
$R^c(D) \triangleq \lim_{n \to \infty} R_{0,n}^c(D)$ (formalized via `liminf` so it is well-defined
for all processes and coincides with the limit whenever it exists). -/
noncomputable def asymptoticCausalInfoRDF (μ : ∀ n, Measure (PrefixSpace 𝒳 n))
    (ρ : ∀ n, DistortionSeq 𝒳 𝒴 n) (D : ℝ) : ℝ≥0∞ :=
  liminf (fun n => causalInfoRateDistortion (μ n) (ρ n) D) atTop

theorem asymptoticCausalInfoRDF_def (μ : ∀ n, Measure (PrefixSpace 𝒳 n))
    (ρ : ∀ n, DistortionSeq 𝒳 𝒴 n) (D : ℝ) :
    asymptoticCausalInfoRDF μ ρ D =
      liminf (fun n => causalInfoRateDistortion (μ n) (ρ n) D) atTop := by
  unfold asymptoticCausalInfoRDF
  rfl

end RateDistortion

section CodingAndStability

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

/-- **Definition 2.5** (`causal_code`): An $(n, M, D)$ causal source code of block length $n$
with index alphabet `Fin M`, measurable encoder $e : \mathcal{X}_{0,n} \to \text{Fin } M$, and
measurable decoders $g_i : \text{Fin } M \to \mathcal{Y}_i$ whose induced reproduction coder
$f_i = g_i \circ e$ is causal. -/
structure CausalCode (𝒳 𝒴 : ℕ → Type*) [∀ t, MeasurableSpace (𝒳 t)]
    [∀ t, MeasurableSpace (𝒴 t)] (n M : ℕ) where
  /-- Encoder mapping source blocks to code indices. -/
  encode : PrefixSpace 𝒳 n → Fin M
  /-- Measurability of the encoder. -/
  measurable_encode : Measurable encode
  /-- Per-symbol decoders. -/
  decode : ∀ i : Fin (n + 1), Fin M → 𝒴 i.val
  /-- Measurability of each decoder. -/
  measurable_decode : ∀ i, Measurable (decode i)
  /-- Causality of the induced reproduction coder $f_i = g_i \circ e$. -/
  causal : IsCausalCoder n (fun i x => decode i (encode x))

/-- Reproduction coder $f_i(x^n) = g_i(e(x^n))$ induced by a `CausalCode`. -/
def CausalCode.reproduction {n M : ℕ} (c : CausalCode 𝒳 𝒴 n M)
    (x : PrefixSpace 𝒳 n) : PrefixSpace 𝒴 n :=
  fun i => c.decode i (c.encode x)

@[simp]
theorem CausalCode.reproduction_apply {n M : ℕ} (c : CausalCode 𝒳 𝒴 n M)
    (x : PrefixSpace 𝒳 n) (i : Fin (n + 1)) :
    c.reproduction x i = c.decode i (c.encode x) := by
  unfold CausalCode.reproduction
  rfl

theorem CausalCode.measurable_reproduction {n M : ℕ} (c : CausalCode 𝒳 𝒴 n M) :
    Measurable c.reproduction :=
  Measurable.of_eval fun i => (c.measurable_decode i).comp c.measurable_encode

/-- **Definition 2.6** (`achievable_rate`): A rate-distortion pair $(R, D)$ is achievable if for
every $\epsilon > 0$ and all sufficiently large $n$, there exists a causal code with codebook size
$M \le \exp((n+1)R)$ (in nats, matching natural logarithms in $\mathbb{I}_{X^n \to Y^n}$) whose
expected normalized distortion satisfies $\mathbb{E}[d_{0,n}(X^n, Y^n)] \le D + \epsilon$. -/
def IsAchievableRateDistortion (μ : ∀ n, Measure (PrefixSpace 𝒳 n))
    (ρ : ∀ n, DistortionSeq 𝒳 𝒴 n) (R D : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∃ (M : ℕ) (c : CausalCode 𝒳 𝒴 n M),
    0 < M ∧ (M : ℝ) ≤ Real.exp ((n + 1 : ℝ) * R) ∧
    ∫ x : PrefixSpace 𝒳 n, avgDistortion (ρ n) x (c.reproduction x) ∂(μ n) ≤ D + ε

theorem isAchievableRateDistortion_def (μ : ∀ n, Measure (PrefixSpace 𝒳 n))
    (ρ : ∀ n, DistortionSeq 𝒳 𝒴 n) (R D : ℝ) :
    IsAchievableRateDistortion μ ρ R D ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∃ (M : ℕ) (c : CausalCode 𝒳 𝒴 n M),
        0 < M ∧ (M : ℝ) ≤ Real.exp ((n + 1 : ℝ) * R) ∧
        ∫ x : PrefixSpace 𝒳 n, avgDistortion (ρ n) x (c.reproduction x) ∂(μ n) ≤ D + ε := by
  unfold IsAchievableRateDistortion
  rfl

/-- **Definition 2.7** (`CRDF`): Operational causal rate-distortion function
$R(D) \triangleq \inf \{R \ge 0 : (R, D) \text{ is achievable}\}$. -/
noncomputable def operationalCausalRDF (μ : ∀ n, Measure (PrefixSpace 𝒳 n))
    (ρ : ∀ n, DistortionSeq 𝒳 𝒴 n) (D : ℝ) : ℝ :=
  sInf {R : ℝ | 0 ≤ R ∧ IsAchievableRateDistortion μ ρ R D}

theorem operationalCausalRDF_def (μ : ∀ n, Measure (PrefixSpace 𝒳 n))
    (ρ : ∀ n, DistortionSeq 𝒳 𝒴 n) (D : ℝ) :
    operationalCausalRDF μ ρ D = sInf {R : ℝ | 0 ≤ R ∧ IsAchievableRateDistortion μ ρ R D} := by
  unfold operationalCausalRDF
  rfl

/-- **Definition 2.8** (`stable`, part 1): The $\epsilon$-typical set $\mathcal{T}_\epsilon^{(n)}$
of normalized directed information density
$\left|\frac{1}{n+1} \log \frac{d(\mu_{0,n} \otimes_m \kappa)}{d(\mu_{0,n} \times \nu_{0,n})}
- \frac{1}{n+1} \mathbb{I}_{X^n \to Y^n}\right| < \epsilon$. -/
def dirInfoTypicalSet {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) (ε : ℝ) :
    Set (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) :=
  {z | |MeasureTheory.llr (jointMeasure μ κ) (productMeasure μ κ) z / (n + 1 : ℝ) -
      (causalMutualInfo μ κ).toReal / (n + 1 : ℝ)| < ε}

theorem mem_dirInfoTypicalSet_iff {n : ℕ} {μ : Measure (PrefixSpace 𝒳 n)}
    {κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)} {ε : ℝ}
    {z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n} :
    z ∈ dirInfoTypicalSet μ κ ε ↔
      |MeasureTheory.llr (jointMeasure μ κ) (productMeasure μ κ) z / (n + 1 : ℝ) -
        (causalMutualInfo μ κ).toReal / (n + 1 : ℝ)| < ε := by
  unfold dirInfoTypicalSet
  rfl

/-- **Definition 2.8** (`stable`, part 2): The $\epsilon$-typical set $\mathcal{D}_\epsilon^{(n)}$
of normalized distortion $|d_{0,n}(x^n, y^n) - \mathbb{E}[d_{0,n}(X^n, Y^n)]| < \epsilon$. -/
def distortionTypicalSet {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (ε : ℝ) :
    Set (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) :=
  {z | |avgDistortion ρ z.1 z.2 - expectedDistortion μ κ ρ| < ε}

theorem mem_distortionTypicalSet_iff {n : ℕ} {μ : Measure (PrefixSpace 𝒳 n)}
    {κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)}
    {ρ : DistortionSeq 𝒳 𝒴 n} {ε : ℝ} {z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n} :
    z ∈ distortionTypicalSet μ κ ρ ε ↔
      |avgDistortion ρ z.1 z.2 - expectedDistortion μ κ ρ| < ε := by
  unfold distortionTypicalSet
  rfl

/-- **Definition 2.8** (`stable`): A sequence of source measures and causal kernels is directed
information and distortion stable if $\lim_{n \to \infty} P_{0,n}(\mathcal{T}_\epsilon^{(n)}) = 1$
and $\lim_{n \to \infty} P_{0,n}(\mathcal{D}_\epsilon^{(n)}) = 1$ for every $\epsilon > 0$. -/
def IsInfoDistortionStable (μ : ∀ n, Measure (PrefixSpace 𝒳 n))
    (κ : ∀ n, ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n))
    (ρ : ∀ n, DistortionSeq 𝒳 𝒴 n) : Prop :=
  ∀ ε > 0,
    Tendsto (fun n => jointMeasure (μ n) (κ n) (dirInfoTypicalSet (μ n) (κ n) ε))
      atTop (nhds 1) ∧
    Tendsto (fun n => jointMeasure (μ n) (κ n) (distortionTypicalSet (μ n) (κ n) (ρ n) ε))
      atTop (nhds 1)

theorem isInfoDistortionStable_def (μ : ∀ n, Measure (PrefixSpace 𝒳 n))
    (κ : ∀ n, ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n))
    (ρ : ∀ n, DistortionSeq 𝒳 𝒴 n) :
    IsInfoDistortionStable μ κ ρ ↔
      ∀ ε > 0,
        Tendsto (fun n => jointMeasure (μ n) (κ n) (dirInfoTypicalSet (μ n) (κ n) ε))
          atTop (nhds 1) ∧
        Tendsto (fun n => jointMeasure (μ n) (κ n) (distortionTypicalSet (μ n) (κ n) (ρ n) ε))
          atTop (nhds 1) := by
  unfold IsInfoDistortionStable
  rfl

/-- **Definition 2.9** (`source_stable`): A source $\{\mu_{0,n}\}_{n \in \mathbb{N}}$ is stable
if for every $D > 0$ and $\epsilon > 0$, there exists a sequence of causal kernels
$\overrightarrow{q}_{0,n} \in \overrightarrow{\mathcal{Q}}(\mathcal{Y}_{0,n}; \mathcal{X}_{0,n})$
that is directed information and distortion stable, with asymptotic distortion $\le D$ and
asymptotic directed information rate $\le R^c(D) + \epsilon$. -/
def IsStableSource (μ : ∀ n, Measure (PrefixSpace 𝒳 n))
    (ρ : ∀ n, DistortionSeq 𝒳 𝒴 n) : Prop :=
  ∀ D > 0, ∀ ε > 0, ∃ κ : ∀ n, ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n),
    (∀ n, κ n ∈ CausalChannelSet 𝒳 𝒴 n) ∧
    IsInfoDistortionStable μ κ ρ ∧
    limsup (fun n => ENNReal.ofReal (expectedDistortion (μ n) (κ n) (ρ n))) atTop ≤
      ENNReal.ofReal D ∧
    limsup (fun n => causalMutualInfo (μ n) (κ n) / (n + 1 : ℝ≥0∞)) atTop ≤
      asymptoticCausalInfoRDF μ ρ D + ENNReal.ofReal ε

theorem isStableSource_def (μ : ∀ n, Measure (PrefixSpace 𝒳 n))
    (ρ : ∀ n, DistortionSeq 𝒳 𝒴 n) :
    IsStableSource μ ρ ↔
      ∀ D > 0, ∀ ε > 0, ∃ κ : ∀ n, ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n),
        (∀ n, κ n ∈ CausalChannelSet 𝒳 𝒴 n) ∧
        IsInfoDistortionStable μ κ ρ ∧
        limsup (fun n => ENNReal.ofReal (expectedDistortion (μ n) (κ n) (ρ n))) atTop ≤
          ENNReal.ofReal D ∧
        limsup (fun n => causalMutualInfo (μ n) (κ n) / (n + 1 : ℝ≥0∞)) atTop ≤
          asymptoticCausalInfoRDF μ ρ D + ENNReal.ofReal ε := by
  unfold IsStableSource
  rfl

/-- Projective consistency of finite-dimensional source marginals:
$(\mu_{0,n+1})|_{0,n} = \mu_{0,n}$ for all $n$. -/
def IsProjectiveSource {𝒳 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)]
    (μ : ∀ n, Measure (PrefixSpace 𝒳 n)) : Prop :=
  ∀ n : ℕ, (μ (n + 1)).map (prefixPrev (𝒳 := 𝒳)) = μ n

theorem isProjectiveSource_def {𝒳 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)]
    (μ : ∀ n, Measure (PrefixSpace 𝒳 n)) :
    IsProjectiveSource μ ↔ ∀ n : ℕ, (μ (n + 1)).map (prefixPrev (𝒳 := 𝒳)) = μ n := by
  unfold IsProjectiveSource
  rfl

/-- Strict-sense stationarity of a source process $\{\mu_{0,n}\}$ on homogeneous alphabet
$\mathcal{X}_t = \mathcal{X}_0$: projective consistency together with one-step left-shift
invariance. -/
def IsStationarySource {X₀ : Type*} [MeasurableSpace X₀]
    (μ : ∀ n, Measure (PrefixSpace (fun _ => X₀) n)) : Prop :=
  IsProjectiveSource μ ∧
    ∀ n : ℕ, (μ (n + 1)).map (shiftPrefix (X₀ := X₀)) = μ n

theorem isStationarySource_def {X₀ : Type*} [MeasurableSpace X₀]
    (μ : ∀ n, Measure (PrefixSpace (fun _ => X₀) n)) :
    IsStationarySource μ ↔
      IsProjectiveSource μ ∧
        ∀ n : ℕ, (μ (n + 1)).map (shiftPrefix (X₀ := X₀)) = μ n := by
  unfold IsStationarySource
  rfl

/-- Single-letter time-invariant distortion criterion: $\rho_i(x^i, y^i) = \rho_0(x_i, y_i)$ for
all horizons $n$ and steps $i \le n$. -/
def IsSingleLetterDistortion {X₀ Y₀ : Type*}
    (ρ : ∀ n, DistortionSeq (fun _ => X₀) (fun _ => Y₀) n) : Prop :=
  ∃ ρ₀ : X₀ → Y₀ → ℝ, ∀ (n : ℕ) (i : Fin (n + 1)) (x : PrefixSpace (fun _ => X₀) i.val)
    (y : PrefixSpace (fun _ => Y₀) i.val),
    ρ n i x y = ρ₀ (x (Fin.last i.val)) (y (Fin.last i.val))

theorem isSingleLetterDistortion_def {X₀ Y₀ : Type*}
    (ρ : ∀ n, DistortionSeq (fun _ => X₀) (fun _ => Y₀) n) :
    IsSingleLetterDistortion ρ ↔
      ∃ ρ₀ : X₀ → Y₀ → ℝ, ∀ (n : ℕ) (i : Fin (n + 1)) (x : PrefixSpace (fun _ => X₀) i.val)
        (y : PrefixSpace (fun _ => Y₀) i.val),
        ρ n i x y = ρ₀ (x (Fin.last i.val)) (y (Fin.last i.val)) := by
  unfold IsSingleLetterDistortion
  rfl

/-- **Assumption 4.1** (`stationarity`): Strict-sense finite-horizon stationarity of the induced
joint process $\{(X_t, Y_t)\}_{t=0}^n$ under source $\mu_{0,n}$ and causal kernel sequence $q$:
all contiguous length-$(m+1)$ window marginals $(X_k^{k+m}, Y_k^{k+m})$ coincide in law with the
initial prefix $(X^m, Y^m)$. -/
def IsStationaryCausalSeq {X₀ Y₀ : Type*} [MeasurableSpace X₀] [MeasurableSpace Y₀]
    {n : ℕ} (μ : Measure (PrefixSpace (fun _ => X₀) n))
    (q : CausalKernelSeq (fun _ => X₀) (fun _ => Y₀) n) : Prop :=
  ∀ (k m : ℕ) (hk : k + m ≤ n),
    (jointMeasure μ (causalConvolve q)).map
        (Prod.map (windowSlice k m hk) (windowSlice k m hk)) =
      (jointMeasure μ (causalConvolve q)).map
        (Prod.map (prefixTrunc (Nat.le_trans (Nat.le_add_left m k) hk))
          (prefixTrunc (Nat.le_trans (Nat.le_add_left m k) hk)))

theorem isStationaryCausalSeq_def {X₀ Y₀ : Type*} [MeasurableSpace X₀] [MeasurableSpace Y₀]
    {n : ℕ} (μ : Measure (PrefixSpace (fun _ => X₀) n))
    (q : CausalKernelSeq (fun _ => X₀) (fun _ => Y₀) n) :
    IsStationaryCausalSeq μ q ↔
      ∀ (k m : ℕ) (hk : k + m ≤ n),
        (jointMeasure μ (causalConvolve q)).map
            (Prod.map (windowSlice k m hk) (windowSlice k m hk)) =
          (jointMeasure μ (causalConvolve q)).map
            (Prod.map (prefixTrunc (Nat.le_trans (Nat.le_add_left m k) hk))
              (prefixTrunc (Nat.le_trans (Nat.le_add_left m k) hk))) := by
  unfold IsStationaryCausalSeq
  rfl

end CodingAndStability

end Papers.arxiv_1202_0895
