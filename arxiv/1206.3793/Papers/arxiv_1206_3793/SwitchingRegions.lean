module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Fagnani, Sophie M. Fosson, Chiara
   Ravazzi, "A distributed classification/estimation algorithm for sensor networks",
   arXiv:1206.3793 (v1), https://arxiv.org/abs/1206.3793. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1206_3793.Consensus
public import Papers.arxiv_1206_3793.ProfileLikelihood

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Switching Regions, Tube Decomposition, and Asymptotic Invariance/Transitivity

Formalizes Appendix A of Fagnani, Fosson, and Ravazzi (`arXiv:1206.3793v1`) under standard Lean
axioms: `AugLabel`, `thetaRegion`, `(C1)`/`(C2)`, `IsFutureFollower`, `MRegion`/`LRegion`,
`parallel_mean_step`, `eventually_invariant_MRegion`, `thetaHat_gt_diagSet_of_isFutureFollower`,
`eventually_notMem_MRegion`, and `eventually_notMem_thetaTubeRegion_of_notMem_LRegion`.

## Formalization notes
* Diagonal closure adjacency `(closure (diagSet y δ ω) ∩ closure (diagSet y δ ω')).Nonempty`
  in `IsFutureFollower` (Definition A.6) rules out non-adjacent `(β-, β+)` jumps along `Λ`.
* In `parallel_mean_step` (Lemma A.7), the first displayed denominator is `ν̄^{(t)}`, and
  `c^{(t)} ≥ α² / β²` for `t ≥ 1` while `c^{(t)} ≤ 2 β² / α²` holds eventually (`t ≥ T_c`).
* Proposition A.10 is factored into two steps: unconditional transitivity
  (`eventually_notMem_MRegion`) exits `MRegion y δ ε ω` (and the forward `LRegion`); combining
  with eventual exit from all `LRegion`s via Proposition A.12 (`limbo1`) yields eventual exit
  from `thetaTubeRegion y δ ε ω` (`eventually_notMem_thetaTubeRegion_of_notMem_LRegion`). -/

public section

namespace Papers.arxiv_1206_3793
open Asymptotics Filter ProbabilityTheory Real Set
open scoped Matrix InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Augmented state space and switching regions -/
/-- Augmented three-state label `{α, β+, β-}` splitting `|x_i - y_i| ≥ δ` into half-lines. -/
inductive AugLabel : Type | alpha | betaPlus | betaMinus deriving DecidableEq, Repr
/-- Explicit equivalence between `AugLabel` and `Fin 3`. -/
def AugLabel.equivFin3 : AugLabel ≃ Fin 3 where
  toFun | .alpha => 0 | .betaPlus => 1 | .betaMinus => 2
  invFun | ⟨0, _⟩ => .alpha | ⟨1, _⟩ => .betaPlus | ⟨2, _⟩ => .betaMinus
  left_inv l := by cases l <;> rfl
  right_inv k := by fin_cases k <;> rfl
instance instFintypeAugLabel : Fintype AugLabel := Fintype.ofEquiv (Fin 3) AugLabel.equivFin3.symm
/-- Order-reversing involution on `AugLabel` swapping `.betaPlus` and `.betaMinus`. -/
def AugLabel.flip : AugLabel → AugLabel
  | .alpha => .alpha | .betaPlus => .betaMinus | .betaMinus => .betaPlus
theorem AugLabel.flip_def (l : AugLabel) : l.flip = match l with
    | .alpha => .alpha | .betaPlus => .betaMinus | .betaMinus => .betaPlus := by cases l <;> rfl
@[simp] theorem AugLabel.flip_alpha : AugLabel.alpha.flip = .alpha := by rfl
@[simp] theorem AugLabel.flip_betaPlus : AugLabel.betaPlus.flip = .betaMinus := by rfl
@[simp] theorem AugLabel.flip_betaMinus : AugLabel.betaMinus.flip = .betaPlus := by rfl
@[simp] theorem AugLabel.flip_flip (l : AugLabel) : l.flip.flip = l := by cases l <;> rfl
/-- Scale parameter attached to an augmented label (`α` for `.alpha`, `β` otherwise). -/
def AugLabel.toScale (α β : ℝ) : AugLabel → ℝ | .alpha => α | .betaPlus => β | .betaMinus => β
theorem AugLabel.toScale_def (α β : ℝ) (l : AugLabel) : l.toScale α β =
    match l with | .alpha => α | .betaPlus => β | .betaMinus => β := by cases l <;> rfl
@[simp] theorem AugLabel.toScale_alpha (α β : ℝ) : AugLabel.alpha.toScale α β = α := by rfl
@[simp] theorem AugLabel.toScale_betaPlus (α β : ℝ) : AugLabel.betaPlus.toScale α β = β := by rfl
@[simp] theorem AugLabel.toScale_betaMinus (α β : ℝ) : AugLabel.betaMinus.toScale α β = β := by
  rfl
@[simp] theorem AugLabel.toScale_flip (α β : ℝ) (l : AugLabel) : l.flip.toScale α β = l.toScale α
    β := by cases l <;> rfl
theorem AugLabel.toScale_mem (α β : ℝ) (l : AugLabel) : l.toScale α β = α ∨ l.toScale α β = β :=
    by cases l <;> simp
/-- Nodewise scale vector `ω_i ↦ (ω_i).toScale α β` in `{α, β}^V`. -/
def augToScaleVec {V : Type*} (α β : ℝ) (ω : V → AugLabel) : V → ℝ := fun i ↦ (ω i).toScale α β
theorem augToScaleVec_def {V : Type*} (α β : ℝ) (ω : V → AugLabel) : augToScaleVec α β ω = fun i ↦
    (ω i).toScale α β := by rfl
@[simp] theorem augToScaleVec_apply {V : Type*} (α β : ℝ) (ω : V → AugLabel) (i : V) :
    augToScaleVec α β ω i = (ω i).toScale α β := by rfl
@[simp] theorem augToScaleVec_comp_flip {V : Type*} (α β : ℝ) (ω : V → AugLabel) : augToScaleVec α
    β (AugLabel.flip ∘ ω) = augToScaleVec α β ω := by ext i; simp
theorem augToScaleVec_mem {V : Type*} (α β : ℝ) (ω : V → AugLabel) (i : V) : augToScaleVec α β ω i
    = α ∨ augToScaleVec α β ω i = β := AugLabel.toScale_mem α β (ω i)
theorem augToScaleVec_pos {V : Type*} {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (ω : V → AugLabel) (i :
    V) : 0 < augToScaleVec α β ω i := (augToScaleVec_mem α β ω i).elim (fun h ↦ h.symm ▸ hα) (fun
    h ↦ h.symm ▸ hα.trans hαβ)
/-- Single-coordinate membership predicate defining the switching cell `Θ_ω`. -/
def coordInRegion (yi δ : ℝ) : AugLabel → ℝ → Prop
  | .alpha, xi => |xi - yi| < δ | .betaPlus, xi => yi + δ ≤ xi | .betaMinus, xi => xi ≤ yi - δ
theorem coordInRegion_def (yi δ : ℝ) (l : AugLabel) (xi : ℝ) : coordInRegion yi δ l xi = match l
    with | .alpha => |xi - yi| < δ | .betaPlus => yi + δ ≤ xi | .betaMinus => xi ≤ yi - δ := by
  cases l <;> rfl
@[simp] theorem coordInRegion_alpha (yi δ xi : ℝ) : coordInRegion yi δ .alpha xi ↔ |xi - yi| < δ
    := by rfl
@[simp] theorem coordInRegion_betaPlus (yi δ xi : ℝ) : coordInRegion yi δ .betaPlus xi ↔ yi + δ ≤
    xi := by rfl
@[simp] theorem coordInRegion_betaMinus (yi δ xi : ℝ) : coordInRegion yi δ .betaMinus xi ↔ xi ≤ yi
    - δ := by rfl
private lemma coordInRegion_convex (yi δ : ℝ) (l : AugLabel) : Convex ℝ {xi : ℝ | coordInRegion yi
    δ l xi} := by
  cases l; exacts [(show {xi : ℝ | coordInRegion yi δ .alpha xi} = Ioo (yi - δ) (yi + δ) by
    ext; simp only [mem_ofPred_eq, coordInRegion_alpha, abs_lt, mem_Ioo]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩) ▸
    convex_Ioo _ _, convex_Ici _, convex_Iic _]
/-- Switching cell `Θ_ω ⊆ ℝ^V` associated with an augmented configuration `ω : V → AugLabel`. -/
def thetaRegion {V : Type*} (y : V → ℝ) (δ : ℝ) (ω : V → AugLabel) : Set (V → ℝ) := {x | ∀ i,
    coordInRegion (y i) δ (ω i) (x i)}
theorem thetaRegion_def {V : Type*} (y : V → ℝ) (δ : ℝ) (ω : V → AugLabel) : thetaRegion y δ ω =
    {x | ∀ i, coordInRegion (y i) δ (ω i) (x i)} := by rfl
@[simp] theorem mem_thetaRegion {V : Type*} {y : V → ℝ} {δ : ℝ} {ω : V → AugLabel} {x : V → ℝ} : x
    ∈ thetaRegion y δ ω ↔ ∀ i, coordInRegion (y i) δ (ω i) (x i) := by rfl
/-- Augmented classifier assigning to `x : V → ℝ` its coordinatewise label in `AugLabel`. -/
noncomputable def augClassify {V : Type*} (y : V → ℝ) (δ : ℝ) (x : V → ℝ) (i : V) : AugLabel := if
    |x i - y i| < δ then .alpha else if y i + δ ≤ x i then .betaPlus else .betaMinus
theorem augClassify_def {V : Type*} (y : V → ℝ) (δ : ℝ) (x : V → ℝ) : augClassify y δ x = fun i ↦
    if |x i - y i| < δ then .alpha else if y i + δ ≤ x i then .betaPlus else .betaMinus := by rfl
@[simp] theorem augClassify_apply {V : Type*} (y : V → ℝ) (δ : ℝ) (x : V → ℝ) (i : V) :
    augClassify y δ x i = if |x i - y i| < δ then .alpha else if y i + δ ≤ x i then .betaPlus else
    .betaMinus := by rfl
theorem mem_thetaRegion_augClassify {V : Type*} (y : V → ℝ) (δ : ℝ) (x : V → ℝ) : x ∈ thetaRegion
    y δ (augClassify y δ x) := fun i ↦ by
  rw [augClassify_apply]; split_ifs with h1 h2; exacts [h1, h2, by
    rw [coordInRegion_betaMinus]; rcases le_abs.mp (not_lt.mp h1) with _ | _ <;> linarith]
theorem iUnion_thetaRegion_eq_univ {V : Type*} (y : V → ℝ) (δ : ℝ) : (⋃ ω : V → AugLabel,
    thetaRegion y δ ω) = Set.univ := Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨_,
    mem_thetaRegion_augClassify y δ x⟩
theorem eq_augClassify_of_mem_thetaRegion {V : Type*} {y : V → ℝ} {δ : ℝ} (hδ : 0 < δ) {ω : V →
    AugLabel} {x : V → ℝ} (hx : x ∈ thetaRegion y δ ω) : ω = augClassify y δ x := by
  ext i; have h1 := hx i; have h2 := mem_thetaRegion_augClassify y δ x i
  cases hω : ω i <;> cases hc : augClassify y δ x i <;> simp only [hω, hc, coordInRegion_alpha,
    coordInRegion_betaPlus, coordInRegion_betaMinus, abs_lt] at h1 h2 <;> first | rfl | linarith
private lemma eq_of_mem_thetaRegion {V : Type*} {y : V → ℝ} {δ : ℝ} (hδ : 0 < δ) {ω ω' : V →
    AugLabel} {x : V → ℝ} (h1 : x ∈ thetaRegion y δ ω) (h2 : x ∈ thetaRegion y δ ω') : ω = ω' :=
    (eq_augClassify_of_mem_thetaRegion hδ h1).trans (eq_augClassify_of_mem_thetaRegion hδ h2).symm
theorem thetaRegion_disjoint {V : Type*} {y : V → ℝ} {δ : ℝ} (hδ : 0 < δ) {ω ω' : V → AugLabel}
    (hne : ω ≠ ω') : Disjoint (thetaRegion y δ ω) (thetaRegion y δ ω') := Set.disjoint_left.mpr
    fun _ hx hx' ↦ hne (eq_of_mem_thetaRegion hδ hx hx')
private lemma ite_abs_sub_lt_eq_toScale {yi α β δ xi : ℝ} {l : AugLabel} (h : coordInRegion yi δ l
    xi) : (if |yi - xi| < δ then α else β) = l.toScale α β := by
  cases l <;> simp only [coordInRegion_alpha, coordInRegion_betaPlus, coordInRegion_betaMinus,
    AugLabel.toScale_alpha, AugLabel.toScale_betaPlus, AugLabel.toScale_betaMinus] at h ⊢
  · exact ite_eq_left_iff.mpr fun hn ↦ absurd h (by rwa [abs_sub_comm])
  all_goals exact ite_eq_right_iff.mpr fun hlt ↦ by rw [abs_lt] at hlt; linarith
theorem omegaHat_eq_augToScaleVec_of_mem_thetaRegion {V : Type*} (y : V → ℝ) (α β δ θ : ℝ) {ω : V
    → AugLabel} (hθ : (fun _ : V ↦ θ) ∈ thetaRegion y δ ω) : omegaHat y α β δ θ = augToScaleVec α
    β ω := funext fun i ↦ (omegaHat_apply y α β δ θ i).trans (ite_abs_sub_lt_eq_toScale (hθ i))
theorem omegaHatSeq_eq_augToScaleVec_of_mem_thetaRegion {V : Type*} [Fintype V] (P : Matrix V V ℝ)
    (γ : ℕ → ℝ) (y : V → ℝ) (α β δ : ℝ) (s : ℕ) {ω : V → AugLabel} (hmem : thetaHatSeq P γ y α β δ
    (s + 1) ∈ thetaRegion y δ ω) : omegaHatSeq P γ y α β δ (s + 1) = augToScaleVec α β ω := funext
    fun i ↦ (omegaHatSeq_succ P γ y α β δ s i).trans (ite_abs_sub_lt_eq_toScale (hmem i))

/-! ### 2. Diagonal line `Λ`, active set `Γ`, generic data, `(C1)`, and `(C2)` -/
/-- Constant consensus vector `c • 1 : V → ℝ` parameterizing the consensus line `Λ`. -/
def constVec {V : Type*} (c : ℝ) : V → ℝ := fun _ ↦ c
theorem constVec_def {V : Type*} (c : ℝ) : constVec (V := V) c = fun _ ↦ c := by rfl
@[simp] theorem constVec_apply {V : Type*} (c : ℝ) (i : V) : constVec c i = c := by rfl
/-- Diagonal slice `diagSet y δ ω = {c ∈ ℝ | c • 1 ∈ Θ_ω}` representing `Θ_ω ∩ Λ`. -/
def diagSet {V : Type*} (y : V → ℝ) (δ : ℝ) (ω : V → AugLabel) : Set ℝ := {c : ℝ | constVec c ∈
    thetaRegion y δ ω}
theorem diagSet_def {V : Type*} (y : V → ℝ) (δ : ℝ) (ω : V → AugLabel) : diagSet y δ ω = {c : ℝ |
    constVec c ∈ thetaRegion y δ ω} := by rfl
@[simp] theorem mem_diagSet {V : Type*} {y : V → ℝ} {δ : ℝ} {ω : V → AugLabel} {c : ℝ} : c ∈
    diagSet y δ ω ↔ constVec c ∈ thetaRegion y δ ω := by rfl
theorem convex_diagSet {V : Type*} (y : V → ℝ) (δ : ℝ) (ω : V → AugLabel) : Convex ℝ (diagSet y δ
    ω) := (show diagSet y δ ω = ⋂ i : V, {c : ℝ | coordInRegion (y i) δ (ω i) c} by ext; simp) ▸
    convex_iInter fun i ↦ coordInRegion_convex (y i) δ (ω i)
private lemma diagSet_neg_eq {V : Type*} (y : V → ℝ) (δ : ℝ) (ω : V → AugLabel) : diagSet (-y) δ
    (AugLabel.flip ∘ ω) = Neg.neg ⁻¹' diagSet y δ ω := by
  ext c; simp only [mem_preimage, mem_diagSet, mem_thetaRegion, constVec_apply, Pi.neg_apply,
    Function.comp_apply]; refine forall_congr' fun i ↦ ?_
  cases ω i <;> simp only [AugLabel.flip_alpha, AugLabel.flip_betaPlus, AugLabel.flip_betaMinus,
    coordInRegion_alpha, coordInRegion_betaPlus, coordInRegion_betaMinus]
  exacts [by rw [show c - -y i = -(-c - y i) by ring, abs_neg],
    ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩]
/-- Active augmented configurations `ω ∈ Γ ↔ Θ_ω ∩ Λ ≠ ∅`. -/
def inGamma {V : Type*} (y : V → ℝ) (δ : ℝ) (ω : V → AugLabel) : Prop := (diagSet y δ ω).Nonempty
theorem inGamma_def {V : Type*} (y : V → ℝ) (δ : ℝ) (ω : V → AugLabel) : inGamma y δ ω = (diagSet
    y δ ω).Nonempty := by rfl
@[simp] theorem inGamma_iff {V : Type*} {y : V → ℝ} {δ : ℝ} {ω : V → AugLabel} : inGamma y δ ω ↔
    (diagSet y δ ω).Nonempty := by rfl
/-- Generic-data assumption separating observations, differences, and partial maximizers. -/
structure IsGenericData {V : Type*} [Fintype V] (y : V → ℝ) (α β δ : ℝ) : Prop where
  diff_ne : ∀ i j : V, i ≠ j → y i ≠ y j ∧ |y i - y j| ≠ δ ∧ |y i - y j| ≠ 2 * δ
  thetaHat_dist_ne : ∀ (ω : V → AugLabel) (i : V), |thetaHat y (augToScaleVec α β ω) - y i| ≠ δ
private lemma thetaHat_neg {V : Type*} [Fintype V] (y ω : V → ℝ) : thetaHat (-y) ω = -thetaHat y ω
    := by simp [thetaHat_def, neg_div, Finset.sum_neg_distrib]
private lemma IsGenericData.neg {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ} (hgen :
    IsGenericData y α β δ) : IsGenericData (-y) α β δ := ⟨fun i j hij ↦ by
  obtain ⟨h0, h1, h2⟩ := hgen.diff_ne i j hij; refine ⟨fun h ↦ h0 (neg_inj.mp h), ?_, ?_⟩ <;>
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm] <;> assumption, fun ω i ↦ by
  rw [thetaHat_neg, Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hgen.thetaHat_dist_ne ω i⟩
/-- Critical threshold endpoints `y_i - δ` (`false`) and `y_i + δ` (`true`) along `Λ`. -/
def criticalThreshold {V : Type*} (y : V → ℝ) (δ : ℝ) : V × Bool → ℝ
  | (i, false) => y i - δ | (i, true) => y i + δ
theorem criticalThreshold_def {V : Type*} (y : V → ℝ) (δ : ℝ) (p : V × Bool) : criticalThreshold y
    δ p = if p.2 then y p.1 + δ else y p.1 - δ := by rcases p with ⟨_, _ | _⟩ <;> rfl
@[simp] theorem criticalThreshold_false {V : Type*} (y : V → ℝ) (δ : ℝ) (i : V) :
    criticalThreshold y δ (i, false) = y i - δ := by rfl
@[simp] theorem criticalThreshold_true {V : Type*} (y : V → ℝ) (δ : ℝ) (i : V) : criticalThreshold
    y δ (i, true) = y i + δ := by rfl
theorem criticalThreshold_injective {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ} (hδ : 0 < δ)
    (hgen : IsGenericData y α β δ) : Function.Injective (criticalThreshold y δ) := by
  rintro ⟨i, b₁⟩ ⟨j, b₂⟩ heq; by_cases hij : i = j
  · subst hij; cases b₁ <;> cases b₂ <;> simp_all <;> linarith
  · obtain ⟨h0, _, h2⟩ := hgen.diff_ne i j hij; exfalso
    cases b₁ <;> cases b₂ <;> simp only [criticalThreshold_false, criticalThreshold_true] at heq
    exacts [h0 (by linarith), h2 ((abs_eq (by positivity)).mpr (Or.inl (by linarith))),
      h2 ((abs_eq (by positivity)).mpr (Or.inr (by linarith))), h0 (by linarith)]
theorem card_image_criticalThreshold {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ} (hδ : 0 < δ)
    (hgen : IsGenericData y α β δ) : (Finset.univ.image (criticalThreshold y δ)).card = 2 *
    Fintype.card V := by
  rw [Finset.card_image_of_injective _ (criticalThreshold_injective hδ hgen), Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, mul_comm]
/-- Minimum separation between distinct critical thresholds `{y_i - δ, y_i + δ}`. -/
noncomputable def criticalGap {V : Type*} [Fintype V] (y : V → ℝ) (δ : ℝ) : ℝ := by
  classical
  let p := (Finset.univ ×ˢ Finset.univ).filter fun pq : (V × Bool) × (V × Bool) ↦ pq.1 ≠ pq.2
  exact if hne : p.Nonempty then
    p.inf' hne fun pq ↦ |criticalThreshold y δ pq.1 - criticalThreshold y δ pq.2| else 1
theorem criticalGap_pos {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ} (hδ : 0 < δ) (hgen :
    IsGenericData y α β δ) : 0 < criticalGap y δ := by
  classical
  unfold criticalGap; dsimp only; split_ifs with hne <;> [skip; exact zero_lt_one]
  exact (Finset.lt_inf'_iff _).mpr fun pq hpq ↦ abs_sub_pos.mpr fun h ↦
    (Finset.mem_filter.mp hpq).2 (criticalThreshold_injective hδ hgen h)
theorem criticalGap_le_abs_sub {V : Type*} [Fintype V] (y : V → ℝ) (δ : ℝ) {p q : V × Bool} (hne :
    p ≠ q) : criticalGap y δ ≤ |criticalThreshold y δ p - criticalThreshold y δ q| := by
  classical
  unfold criticalGap; dsimp only; split_ifs with hne_set
  · exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (p, q), hne⟩)
  · exact absurd ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ (p, q), hne⟩⟩ hne_set
private def coordClosed (yi δ : ℝ) : AugLabel → ℝ → Prop
  | .alpha, xi => |xi - yi| ≤ δ | .betaPlus, xi => yi + δ ≤ xi | .betaMinus, xi => xi ≤ yi - δ
private lemma isClosed_coordClosed (yi δ : ℝ) (l : AugLabel) : IsClosed {xi : ℝ | coordClosed yi δ
    l xi} := by
  cases l; exacts [isClosed_le (continuous_sub_right yi).abs continuous_const, isClosed_Ici,
    isClosed_Iic]
private lemma coordInRegion_imp_coordClosed {yi δ xi : ℝ} {l : AugLabel} (h : coordInRegion yi δ l
    xi) : coordClosed yi δ l xi := by cases l <;> [exact h.le; exact h; exact h]
private lemma closure_diagSet_subset {V : Type*} (y : V → ℝ) (δ : ℝ) (ω : V → AugLabel) : closure
    (diagSet y δ ω) ⊆ {c : ℝ | ∀ i, coordClosed (y i) δ (ω i) c} :=
  closure_minimal (fun _ hc i ↦ coordInRegion_imp_coordClosed (hc i)) <| by
    simpa [Set.ofPred_forall] using isClosed_iInter fun i ↦ isClosed_coordClosed (y i) δ (ω i)
private lemma mem_interior_of_dist_ne {V : Type*} [Finite V] {y : V → ℝ} {δ c : ℝ} (hδ : 0 < δ)
    (hne : ∀ i : V, |c - y i| ≠ δ) : c ∈ interior (diagSet y δ (augClassify y δ (constVec c))) ∧
    constVec c ∈ interior (thetaRegion y δ (augClassify y δ (constVec c))) := by
  set ω := augClassify y δ (constVec c); let U (i : V) : Set ℝ := match ω i with
    | .alpha => Ioo (y i - δ) (y i + δ) | .betaPlus => Ioi (y i + δ) | _ => Iio (y i - δ)
  have hU (i : V) : IsOpen (U i) ∧ c ∈ U i ∧ ∀ u ∈ U i, coordInRegion (y i) δ (ω i) u := by
    have hr : coordInRegion (y i) δ (ω i) c := mem_thetaRegion_augClassify y δ (constVec c) i
    dsimp only [U]; cases hω : ω i <;> rw [hω] at hr <;> dsimp only
    · rw [coordInRegion_alpha, abs_lt] at hr; exact ⟨isOpen_Ioo, ⟨by linarith, by linarith⟩,
        fun _ ⟨_, _⟩ ↦ (coordInRegion_alpha _ _ _).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
    · exact ⟨isOpen_Ioi, lt_of_le_of_ne hr fun _ ↦ hne i (by rw [abs_eq hδ.le]; left; linarith),
        fun _ hu ↦ hu.le⟩
    · exact ⟨isOpen_Iio, lt_of_le_of_ne hr fun _ ↦ hne i (by rw [abs_eq hδ.le]; right; linarith),
        fun _ hu ↦ hu.le⟩
  exact ⟨mem_interior.mpr ⟨⋂ i, U i, fun _ hu i ↦ (hU i).2.2 _ (mem_iInter.mp hu i),
      isOpen_iInter_of_finite fun i ↦ (hU i).1, mem_iInter.mpr fun i ↦ (hU i).2.1⟩,
    mem_interior.mpr ⟨Set.univ.pi U, fun _ hx i ↦ (hU i).2.2 _ (hx i trivial),
      isOpen_set_pi Set.finite_univ fun i _ ↦ (hU i).1, fun i _ ↦ (hU i).2.1⟩⟩
/-- Interior coverage of partial maximizers `θ̂(ω)` along the consensus line. -/
theorem thetaHat_mem_iUnion_interior_diagSet {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ} (hδ :
    0 < δ) (hgen : IsGenericData y α β δ) (ω₀ : V → AugLabel) : thetaHat y (augToScaleVec α β ω₀)
    ∈ ⋃ ω : V → AugLabel, interior (diagSet y δ ω) ∧ constVec (thetaHat y (augToScaleVec α β ω₀))
    ∈ ⋃ ω : V → AugLabel, interior (thetaRegion y δ ω) :=
  let ⟨h1, h2⟩ := mem_interior_of_dist_ne hδ (hgen.thetaHat_dist_ne ω₀)
  ⟨mem_iUnion.mpr ⟨_, h1⟩, mem_iUnion.mpr ⟨_, h2⟩⟩
/-- Interior coverage of sensor observations `y_i` along the consensus line. -/
theorem obs_mem_iUnion_interior_diagSet {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ} (hδ : 0 <
    δ) (hgen : IsGenericData y α β δ) (i₀ : V) : y i₀ ∈ ⋃ ω : V → AugLabel, interior (diagSet y δ
    ω) ∧ constVec (y i₀) ∈ ⋃ ω : V → AugLabel, interior (thetaRegion y δ ω) := by
  obtain ⟨h1, h2⟩ := mem_interior_of_dist_ne hδ fun j ↦ (eq_or_ne i₀ j).elim
    (fun h ↦ h ▸ by simp [hδ.ne]) fun hij ↦ (hgen.diff_ne i₀ j hij).2.1
  exact ⟨mem_iUnion.mpr ⟨_, h1⟩, mem_iUnion.mpr ⟨_, h2⟩⟩
private lemma abs_sub_eq_delta_of_coordClosed_ne {yi δ c : ℝ} (hδ : 0 < δ) {l l' : AugLabel} (hne
    : l ≠ l') (hl : coordClosed yi δ l c) (hl' : coordClosed yi δ l' c) : |c - yi| = δ := by
  rw [abs_eq hδ.le]; cases l <;> cases l' <;> simp only [coordClosed, abs_le] at hl hl' <;>
    first | exact absurd rfl hne | linarith | (left; linarith) | (right; linarith)
private lemma coordClosed_triple_false {yi δ c : ℝ} (hδ : 0 < δ) {l1 l2 l3 : AugLabel}
    (h12 : l1 ≠ l2) (h23 : l2 ≠ l3) (h13 : l1 ≠ l3) (hc1 : coordClosed yi δ l1 c)
    (hc2 : coordClosed yi δ l2 c) (hc3 : coordClosed yi δ l3 c) : False := by
  cases l1 <;> cases l2 <;> cases l3 <;> simp_all [coordClosed, abs_le] <;> linarith
/-- Along `Λ`, closures of any three pairwise distinct switching cells have empty intersection. -/
theorem diag_inter_closure_triple_eq_empty {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ} (hδ : 0
    < δ) (hgen : IsGenericData y α β δ) {ω ω' ω'' : V → AugLabel} (h12 : ω ≠ ω') (h23 : ω' ≠ ω'')
    (h13 : ω ≠ ω'') : {c : ℝ | constVec c ∈ closure (thetaRegion y δ ω) ∩ closure (thetaRegion y δ
    ω') ∩ closure (thetaRegion y δ ω'')} = ∅ := by
  ext c; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_empty_iff_false, iff_false]
  rintro ⟨⟨hc1, hc2⟩, hc3⟩; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h12
  have cs (ν) (h : constVec c ∈ closure (thetaRegion y δ ν)) (i) : coordClosed (y i) δ (ν i) c :=
    closure_minimal (s := thetaRegion y δ ν)
      (t := (fun p : V → ℝ ↦ p i) ⁻¹' {xi | coordClosed (y i) δ (ν i) xi}) (fun _ hx ↦
      coordInRegion_imp_coordClosed (hx i)) ((isClosed_coordClosed _ _ _).preimage
      (continuous_apply i)) h
  have hd0 := abs_sub_eq_delta_of_coordClosed_ne hδ hi₀ (cs ω hc1 i₀) (cs ω' hc2 i₀)
  have huniq {j : V} (hdj : |c - y j| = δ) : j = i₀ := by_contra fun hj ↦ by
    obtain ⟨hne0, _, hne2⟩ := hgen.diff_ne j i₀ hj
    rcases eq_or_eq_neg_of_abs_eq hd0 with _ | _ <;> rcases eq_or_eq_neg_of_abs_eq hdj with _ | _
    exacts [hne0 (by linarith), hne2 ((abs_eq (by positivity)).mpr (Or.inl (by linarith))),
      hne2 ((abs_eq (by positivity)).mpr (Or.inr (by linarith))), hne0 (by linarith)]
  have hne_i0 {ν ν'} (hν : constVec c ∈ closure (thetaRegion y δ ν))
      (hν' : constVec c ∈ closure (thetaRegion y δ ν')) (hne : ν ≠ ν') : ν i₀ ≠ ν' i₀ :=
    fun he ↦ hne <| funext fun j ↦ (eq_or_ne j i₀).elim (fun hj ↦ hj ▸ he) fun hj ↦
      by_contra fun hij ↦ hj <| huniq
        (abs_sub_eq_delta_of_coordClosed_ne hδ hij (cs ν hν j) (cs ν' hν' j))
  exact coordClosed_triple_false hδ hi₀ (hne_i0 hc2 hc3 h23) (hne_i0 hc1 hc3 h13)
    (cs ω hc1 i₀) (cs ω' hc2 i₀) (cs ω'' hc3 i₀)

/-! ### 3. Adjacent future-followers (`IsFutureFollower`, Definition A.6) -/
/-- Adjacent future-follower relation `ω' = ω^+` along `Λ` (Definition A.6). -/
def IsFutureFollower {V : Type*} [Fintype V] (y : V → ℝ) (δ : ℝ) (ω ω' : V → AugLabel) : Prop :=
  inGamma y δ ω ∧ inGamma y δ ω' ∧ hammingDist ω ω' = 1 ∧ (∀ a ∈ diagSet y δ ω, ∀ b ∈ diagSet
  y δ ω', a < b) ∧ (closure (diagSet y δ ω) ∩ closure (diagSet y δ ω')).Nonempty
theorem isFutureFollower_def {V : Type*} [Fintype V] (y : V → ℝ) (δ : ℝ) (ω ω' : V → AugLabel) :
    IsFutureFollower y δ ω ω' = (inGamma y δ ω ∧ inGamma y δ ω' ∧ hammingDist ω ω' = 1 ∧ (∀ a ∈
    diagSet y δ ω, ∀ b ∈ diagSet y δ ω', a < b) ∧ (closure (diagSet y δ ω) ∩ closure (diagSet y δ
    ω')).Nonempty) := by rfl
@[simp] theorem isFutureFollower_iff {V : Type*} [Fintype V] {y : V → ℝ} {δ : ℝ} {ω ω' : V →
    AugLabel} : IsFutureFollower y δ ω ω' ↔ inGamma y δ ω ∧ inGamma y δ ω' ∧ hammingDist ω ω' = 1
    ∧ (∀ a ∈ diagSet y δ ω, ∀ b ∈ diagSet y δ ω', a < b) ∧ (closure (diagSet y δ ω) ∩ closure
    (diagSet y δ ω')).Nonempty := by rfl
private lemma flip_comp_flip {V : Type*} (ν : V → AugLabel) : AugLabel.flip ∘ (AugLabel.flip ∘ ν)
    = ν := funext fun i ↦ AugLabel.flip_flip (ν i)
private lemma isFutureFollower_neg_iff {V : Type*} [Fintype V] (y : V → ℝ) (δ : ℝ) (ω ω' : V →
    AugLabel) : IsFutureFollower (-y) δ (AugLabel.flip ∘ ω') (AugLabel.flip ∘ ω) ↔
    IsFutureFollower y δ ω ω' := by
  have hdir {z : V → ℝ} {ν ν' : V → AugLabel} (h : IsFutureFollower z δ ν ν') :
      IsFutureFollower (-z) δ (AugLabel.flip ∘ ν') (AugLabel.flip ∘ ν) := by
    obtain ⟨⟨a, _⟩, ⟨b, _⟩, hh, hlt, ⟨p, hp1, hp2⟩⟩ := h
    have hinj : Function.Injective AugLabel.flip := fun u v ↦ by cases u <;> cases v <;> simp
    have hcl (μ) := (diagSet_neg_eq z δ μ ▸ ((Homeomorph.neg ℝ).preimage_closure _)).symm
    refine ⟨⟨-b, by rwa [diagSet_neg_eq, mem_preimage, neg_neg]⟩,
      ⟨-a, by rwa [diagSet_neg_eq, mem_preimage, neg_neg]⟩,
      by rw [hammingDist_comm]; unfold _root_.hammingDist at hh ⊢; simpa [hinj.eq_iff] using hh,
      fun u hu v hv ↦ by rw [diagSet_neg_eq] at hu hv; linarith [hlt (-v) hv (-u) hu],
      ⟨-p, by simpa [hcl] using hp2, by simpa [hcl] using hp1⟩⟩
  exact ⟨fun h ↦ by simpa [neg_neg, flip_comp_flip] using hdir h, hdir⟩
private lemma closure_diagSet_le_of_lt {s t : Set ℝ} (hlt : ∀ a ∈ s, ∀ b ∈ t, a < b) {a b : ℝ} (ha
    : a ∈ closure s) (hb : b ∈ closure t) : a ≤ b := closure_minimal (fun x hx ↦
  closure_minimal (fun y hy ↦ (hlt x hx y hy).le) (isClosed_Ici (a := x)) hb) isClosed_Iic ha
/-- Local coordinate characterization of `IsFutureFollower`. -/
theorem isFutureFollower_coord_cases {V : Type*} [Fintype V] {y : V → ℝ} {δ : ℝ} (hδ : 0 < δ) {ω
    ω' : V → AugLabel} (hff : IsFutureFollower y δ ω ω') : ∃! i₀ : V, ω i₀ ≠ ω' i₀ ∧ (∀ j : V, j ≠
    i₀ → ω j = ω' j) ∧ ((ω i₀ = .alpha ∧ ω' i₀ = .betaPlus ∧ y i₀ + δ ∈ closure (diagSet y δ ω) ∩
    closure (diagSet y δ ω')) ∨ (ω i₀ = .betaMinus ∧ ω' i₀ = .alpha ∧ y i₀ - δ ∈ closure (diagSet
    y δ ω) ∩ closure (diagSet y δ ω'))) := by
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hham, hlt, ⟨p₀, hp₀_L, hp₀_R⟩⟩ := hff
  obtain ⟨i₀, hi₀_mem⟩ := Finset.card_eq_one.mp (by unfold _root_.hammingDist at hham; exact hham)
  have hi₀_iff (j : V) : ω j ≠ ω' j ↔ j = i₀ := by
    simpa [Finset.mem_filter, Finset.mem_singleton] using Finset.ext_iff.mp hi₀_mem j
  have hne := (hi₀_iff i₀).mpr rfl; have ha := ha₀ i₀; have hb := hb₀ i₀
  have hclL := closure_diagSet_subset y δ ω hp₀_L i₀
  have hclR := closure_diagSet_subset y δ ω' hp₀_R i₀; have hab := hlt a₀ ha₀ b₀ hb₀
  refine ⟨i₀, ⟨hne, fun j hj ↦ not_imp_comm.mp (hi₀_iff j).mp hj, ?_⟩,
    fun j ⟨hj, _⟩ ↦ (hi₀_iff j).mp hj⟩
  cases h1 : ω i₀ <;> cases h2 : ω' i₀ <;> simp only [h1, h2, constVec_apply, coordClosed,
    coordInRegion_alpha, coordInRegion_betaPlus, coordInRegion_betaMinus, abs_le, abs_lt]
    at ha hb hclL hclR hne <;> first | exact absurd rfl hne | linarith |
      exact Or.inl ⟨rfl, rfl, (show y i₀ + δ = p₀ by linarith) ▸ ⟨hp₀_L, hp₀_R⟩⟩ |
      exact Or.inr ⟨rfl, rfl, (show y i₀ - δ = p₀ by linarith) ▸ ⟨hp₀_L, hp₀_R⟩⟩
/-- Uniqueness of the future-follower `ω^+` under generic data. -/
theorem isFutureFollower_unique_right {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ} (hδ : 0 < δ)
    (hgen : IsGenericData y α β δ) {ω ω₁ ω₂ : V → AugLabel} (h1 : IsFutureFollower y δ ω ω₁) (h2 :
    IsFutureFollower y δ ω ω₂) : ω₁ = ω₂ := by
  by_contra hne12; obtain ⟨_, _, hham1, hlt1, ⟨p₁, hp₁L, hp₁R⟩⟩ := h1
  obtain ⟨_, _, hham2, hlt2, ⟨p₂, hp₂L, hp₂R⟩⟩ := h2
  obtain rfl : p₁ = p₂ := le_antisymm (closure_diagSet_le_of_lt hlt2 hp₁L hp₂R)
    (closure_diagSet_le_of_lt hlt1 hp₂L hp₁R)
  have toC {μ} (hc : p₁ ∈ closure (diagSet y δ μ)) : constVec p₁ ∈ closure (thetaRegion y δ μ) :=
    closure_mono (Set.image_subset_iff.mpr fun _ h ↦ h) <|
      image_closure_subset_closure_image (continuous_pi fun _ ↦ continuous_id) ⟨p₁, hc, rfl⟩
  exact Set.eq_empty_iff_forall_notMem.mp (diag_inter_closure_triple_eq_empty hδ hgen
    (fun h ↦ by subst h; simp at hham1) hne12 (fun h ↦ by subst h; simp at hham2)) p₁
    ⟨⟨toC hp₁L, toC hp₁R⟩, toC hp₂R⟩
/-- Uniqueness of the past-follower `ω^-` under generic data. -/
theorem isFutureFollower_unique_left {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ} (hδ : 0 < δ)
    (hgen : IsGenericData y α β δ) {ω₁ ω₂ ω' : V → AugLabel} (h1 : IsFutureFollower y δ ω₁ ω') (h2
    : IsFutureFollower y δ ω₂ ω') : ω₁ = ω₂ := by
  have h := isFutureFollower_unique_right hδ hgen.neg
    ((isFutureFollower_neg_iff y δ ω₁ ω').mpr h1) ((isFutureFollower_neg_iff y δ ω₂ ω').mpr h2)
  funext i; simpa using congrArg AugLabel.flip (congrFun h i)
private def isLThresh (b : Bool) : AugLabel → Prop
  | .alpha => b = false | .betaPlus => b = true | .betaMinus => False
private def isUThresh (b : Bool) : AugLabel → Prop
  | .alpha => b = true | .betaPlus => False | .betaMinus => b = false
private lemma strict_lower_lt_upper_of_inGamma {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ} (hδ
    : 0 < δ) (hgen : IsGenericData y α β δ) {ω : V → AugLabel} (hω : inGamma y δ ω) {pL pU : V ×
    Bool} (hL : isLThresh pL.2 (ω pL.1)) (hU : isUThresh pU.2 (ω pU.1)) : criticalThreshold y δ pL
    < criticalThreshold y δ pU := by
  obtain ⟨c₀, hc₀⟩ := hω; have hleL : criticalThreshold y δ pL ≤ c₀ := by
    have hc := hc₀ pL.1; rcases pL with ⟨i, _ | _⟩ <;> cases hωi : ω i <;>
      simp_all [isLThresh, abs_lt]; linarith
  have hleU : c₀ ≤ criticalThreshold y δ pU := by
    have hc := hc₀ pU.1; rcases pU with ⟨i, _ | _⟩ <;> cases hωi : ω i <;>
      simp_all [isUThresh, abs_lt]; linarith
  refine lt_of_le_of_ne (hleL.trans hleU) fun heq ↦ ?_
  rcases criticalThreshold_injective hδ hgen heq with ⟨⟩
  cases hωp : ω pL.1 <;> cases hb : pL.2 <;> simp_all [isLThresh, isUThresh]
/-- Existence of the future-follower `ω^+` when `ω ∈ Γ` and `diagSet y δ ω` is bounded above. -/
theorem exists_isFutureFollower_of_bddAbove {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ} (hδ :
    0 < δ) (hgen : IsGenericData y α β δ) {ω : V → AugLabel} (hω : inGamma y δ ω) (hbdd : BddAbove
    (diagSet y δ ω)) : ∃ ω' : V → AugLabel, IsFutureFollower y δ ω ω' := by
  classical
  let ct := criticalThreshold y δ
  let U := Finset.univ.filter fun p : V × Bool ↦ isUThresh p.2 (ω p.1)
  have mf {q : V × Bool} (hq : isUThresh q.2 (ω q.1)) : q ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
  have hU_ne : U.Nonempty := by_contra fun hUe ↦ by
    obtain ⟨B, hB⟩ := hbdd; obtain ⟨c₀, hc₀⟩ := hω
    refine not_lt_of_ge (hB fun i ↦ ?_) (by linarith [le_max_left B c₀] : B < max B c₀ + 1)
    have := hc₀ i; rw [constVec_apply] at this; cases h : ω i; exacts [
      (hUe ⟨(i, true), mf (h.symm ▸ rfl)⟩).elim,
      (by simp [h] at this ⊢; linarith [le_max_right B c₀]),
      (hUe ⟨(i, false), mf (h.symm ▸ rfl)⟩).elim]
  obtain ⟨p₀, hp₀, hp₀_min⟩ := U.exists_min_image ct hU_ne
  let x₀ := ct p₀; let η := min δ (criticalGap y δ / 2)
  have hη : 0 < η := lt_min hδ (half_pos (criticalGap_pos hδ hgen))
  have hη_lt (q : V × Bool) (hq : q ≠ p₀) : η < |ct q - x₀| :=
    (by linarith [min_le_right δ (criticalGap y δ / 2), criticalGap_pos hδ hgen] :
      η < criticalGap y δ).trans_le (criticalGap_le_abs_sub y δ hq)
  have hL_lt (q : V × Bool) (hqL : isLThresh q.2 (ω q.1)) : ct q ≤ x₀ - η := by
    have hlt := strict_lower_lt_upper_of_inGamma hδ hgen hω hqL (Finset.mem_filter.mp hp₀).2
    linarith [(abs_of_neg (sub_neg.mpr hlt)).symm ▸ hη_lt q (ne_of_apply_ne ct hlt.ne)]
  let ω' := Function.update ω p₀.1 (if p₀.2 then .betaPlus else .alpha)
  have hother {i : V} {c lb ub : ℝ} (hL : lb < c) (hU : c < ub)
      (hlb : ∀ q : V × Bool, isLThresh q.2 (ω q.1) → ct q ≤ lb)
      (hub : ∀ q : V × Bool, q.1 = i → isUThresh q.2 (ω q.1) → ub ≤ ct q) :
      coordInRegion (y i) δ (ω i) c := by
    cases hωi : ω i <;>
      simp only [coordInRegion_alpha, coordInRegion_betaPlus, coordInRegion_betaMinus, abs_lt]
    exacts [⟨by linarith [show y i - δ ≤ lb from hlb (i, false) (hωi.symm ▸ rfl)],
        by linarith [show ub ≤ y i + δ from hub (i, true) rfl (hωi.symm ▸ rfl)]⟩,
      by linarith [show y i + δ ≤ lb from hlb (i, true) (hωi.symm ▸ rfl)],
      by linarith [show ub ≤ y i - δ from hub (i, false) rfl (hωi.symm ▸ rfl)]]
  have hleft : Set.Ioo (x₀ - η) x₀ ⊆ diagSet y δ ω := fun c ⟨hc1, hc2⟩ i ↦
    hother hc1 hc2 hL_lt fun q _ hq ↦ hp₀_min q (mf hq)
  have hright : Set.Ioo x₀ (x₀ + η) ⊆ diagSet y δ ω' := fun c ⟨hc1, hc2⟩ i ↦ by
    rw [constVec_apply]; by_cases hi : i = p₀.1
    · subst hi; have : η ≤ δ := min_le_left _ _
      rcases p₀ with ⟨i, _ | _⟩ <;> simp only [ω', Function.update_self, x₀, ct,
        criticalThreshold_false, criticalThreshold_true, Bool.false_eq_true, ↓reduceIte,
        coordInRegion_alpha, coordInRegion_betaPlus, abs_lt] at hc1 hc2 ⊢ <;>
        first | exact ⟨by linarith, by linarith⟩ | linarith
    · rw [show ω' i = ω i from Function.update_of_ne hi _ ω]
      refine hother (by linarith) hc2 hL_lt fun q hqi hq ↦ ?_
      have hne : q ≠ p₀ := fun h ↦ hi (hqi.symm.trans (congrArg Prod.fst h))
      have hlt := lt_of_le_of_ne (hp₀_min q (mf hq))
        fun h ↦ hne (criticalThreshold_injective hδ hgen h.symm)
      have hd := hη_lt q hne; rw [abs_of_pos (sub_pos.mpr hlt)] at hd; linarith
  have hcases : (p₀.2 = false ∧ ω p₀.1 = .betaMinus ∧ ω' p₀.1 = .alpha) ∨
      (p₀.2 = true ∧ ω p₀.1 = .alpha ∧ ω' p₀.1 = .betaPlus) := by
    have := (Finset.mem_filter.mp hp₀).2
    rcases hp2 : p₀.2 <;> cases hωp : ω p₀.1 <;> simp_all [ω', isUThresh]
  refine ⟨ω', hω, ⟨x₀ + η / 2, hright ⟨by linarith, by linarith⟩⟩, ?_, fun a ha b hb ↦ ?_,
    ⟨x₀, closure_mono hleft (by rw [closure_Ioo (by linarith)]; exact ⟨by linarith, by linarith⟩),
      closure_mono hright (by rw [closure_Ioo (by linarith)]; exact ⟨by linarith, by linarith⟩)⟩⟩
  · unfold _root_.hammingDist; rw [show (Finset.univ.filter fun i ↦ ω i ≠ ω' i) = {p₀.1} by
      ext i; rcases hcases with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> by_cases hi : i = p₀.1 <;>
        simp_all [ω'], Finset.card_singleton]
  · have ha0 := ha p₀.1; have hb0 := hb p₀.1; rcases hcases with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;>
      simp [h1, h2, abs_lt] at ha0 hb0 <;> linarith
/-- Existence of the past-follower `ω^-` whenever `ω ∈ Γ` and `diagSet y δ ω` is bounded below. -/
theorem exists_isPastFollower_of_bddBelow {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ} (hδ : 0
    < δ) (hgen : IsGenericData y α β δ) {ω : V → AugLabel} (hω : inGamma y δ ω) (hbdd : BddBelow
    (diagSet y δ ω)) : ∃ ωp : V → AugLabel, IsFutureFollower y δ ωp ω := by
  obtain ⟨c₀, hc₀⟩ := hω; obtain ⟨B, hB⟩ := hbdd
  obtain ⟨ν, hν⟩ := exists_isFutureFollower_of_bddAbove hδ hgen.neg
    ⟨-c₀, by rwa [diagSet_neg_eq, mem_preimage, neg_neg]⟩
    ⟨-B, fun u hu ↦ by rw [diagSet_neg_eq, mem_preimage] at hu; linarith [hB hu]⟩
  exact ⟨AugLabel.flip ∘ ν, (isFutureFollower_neg_iff y δ _ ω).mp <| by rwa [flip_comp_flip]⟩

/-! ### 4. Consensus tube, `MRegion`, `LRegion`, `epsilonZero`, and `cTildeVal` -/
/-- Coordinatewise projection norm factor `r_V = √(1 - |V|⁻¹)`. -/
noncomputable def tubeFactor (V : Type*) [Fintype V] : ℝ := Real.sqrt (1 - (Fintype.card V : ℝ)⁻¹)
theorem tubeFactor_def (V : Type*) [Fintype V] : tubeFactor V = Real.sqrt (1 - (Fintype.card V :
    ℝ)⁻¹) := by rfl
theorem tubeFactor_pos {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) : 0 < tubeFactor V :=
    Real.sqrt_pos.mpr <| sub_pos.mpr <| inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (by omega))
theorem tubeFactor_lt_one {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) : tubeFactor V < 1 :=
  (Real.sqrt_lt_sqrt (Real.sqrt_pos.mp (tubeFactor_pos hV2)).le
    (sub_lt_self 1 (inv_pos.mpr (Nat.cast_pos.mpr (by omega))))).trans_eq Real.sqrt_one
theorem sq_tubeFactor {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) : tubeFactor V ^ 2 = 1 -
    (Fintype.card V : ℝ)⁻¹ := Real.sq_sqrt (Real.sqrt_pos.mp (tubeFactor_pos hV2)).le
private lemma sum_centered_indicator_sq {V : Type*} [Fintype V] [DecidableEq V] (hV2 : 2 ≤
    Fintype.card V) (i : V) : ∑ j : V, ((if j = i then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹) ^
    2 = tubeFactor V ^ 2 := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, sq_tubeFactor hV2, show ∑ j : V, (if j = i then (1 : ℝ) else
    0) ^ 2 = 1 by simp [ite_pow], show ∑ j : V, 2 * (if j = i then (1 : ℝ) else 0) *
    (Fintype.card V : ℝ)⁻¹ = 2 * (Fintype.card V : ℝ)⁻¹ by simp]; field_simp [hc]; ring
theorem abs_centerVec_apply_le_tubeFactor_mul_norm {V : Type*} [Fintype V] (hV2 : 2 ≤
    Fintype.card V) (z : V → ℝ) (i : V) : |centerVec z i| ≤ tubeFactor V * ‖WithLp.toLp 2 z‖ := by
  classical
  let e : V → ℝ := fun j ↦ (if j = i then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ e z
  have hez : ∑ j : V, e j * z j = centerVec z i := by
    simp [e, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, centerVec_apply,
      sampleMean_apply, div_eq_inv_mul]
  rw [hez, sum_centered_indicator_sq hV2 i, ← EuclideanSpace.real_norm_sq_eq] at hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by simpa [mul_pow] using hcs)
    (mul_nonneg (tubeFactor_pos hV2).le (norm_nonneg _)))
theorem exists_norm_lt_and_centerVec_apply_eq {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V)
    {ε : ℝ} (hε : 0 < ε) (i : V) {t : ℝ} (ht : |t| < tubeFactor V * ε) : ∃ z : V → ℝ,
    ‖WithLp.toLp 2 z‖ < ε ∧ centerVec z i = t := by
  classical
  have hr := tubeFactor_pos hV2
  let e : V → ℝ := fun j ↦ (if j = i then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹
  refine ⟨fun j ↦ (t / tubeFactor V ^ 2) * e j, ?_, ?_⟩
  · rw [← sq_lt_sq₀ (norm_nonneg _) hε.le, EuclideanSpace.real_norm_sq_eq, show ∑ j : V,
        ((t / tubeFactor V ^ 2) * e j) ^ 2 = (t / tubeFactor V) ^ 2 by
      simp_rw [mul_pow, ← Finset.mul_sum]; dsimp only [e]
      rw [sum_centered_indicator_sq hV2 i]; field_simp [hr.ne'], sq_lt_sq, abs_of_pos hε,
      abs_div, abs_of_pos hr, div_lt_iff₀' hr]; exact ht
  · have hsum_e : ∑ j : V, e j = 0 := by
      simp [e, Finset.sum_sub_distrib, Nat.cast_ne_zero.mpr (by omega : Fintype.card V ≠ 0)]
    have hei : e i = tubeFactor V ^ 2 := by simp [e, sq_tubeFactor hV2]
    rw [centerVec_apply, sampleMean_apply, ← Finset.mul_sum, hsum_e, mul_zero,
      zero_div, sub_zero, hei, div_mul_cancel₀ _ (sq_pos_of_pos hr).ne']
/-- Consensus tube `Θ^ε = {x ∈ ℝ^V | ‖Ω x‖_2 < ε}`. -/
def consensusTube {V : Type*} [Fintype V] (ε : ℝ) : Set (V → ℝ) := {x | ‖WithLp.toLp 2
    (centerVec x)‖ < ε}
theorem consensusTube_def {V : Type*} [Fintype V] (ε : ℝ) : consensusTube (V := V) ε = {x |
    ‖WithLp.toLp 2 (centerVec x)‖ < ε} := by rfl
@[simp] theorem mem_consensusTube {V : Type*} [Fintype V] {ε : ℝ} {x : V → ℝ} : x ∈ consensusTube
    ε ↔ ‖WithLp.toLp 2 (centerVec x)‖ < ε := by rfl
/-- Restricted switching tube cell `Θ_ω^ε = Θ^ε ∩ Θ_ω`. -/
def thetaTubeRegion {V : Type*} [Fintype V] (y : V → ℝ) (δ ε : ℝ) (ω : V → AugLabel) : Set (V → ℝ)
    := consensusTube ε ∩ thetaRegion y δ ω
theorem thetaTubeRegion_def {V : Type*} [Fintype V] (y : V → ℝ) (δ ε : ℝ) (ω : V → AugLabel) :
    thetaTubeRegion y δ ε ω = consensusTube ε ∩ thetaRegion y δ ω := by rfl
@[simp] theorem mem_thetaTubeRegion {V : Type*} [Fintype V] {y : V → ℝ} {δ ε : ℝ} {ω : V →
    AugLabel} {x : V → ℝ} : x ∈ thetaTubeRegion y δ ε ω ↔ x ∈ consensusTube ε ∧ x ∈ thetaRegion y
    δ ω := by rfl
/-- Core cylindrical region `M_ω^ε = {x ∈ Θ_ω^ε | ∀ z, ‖z‖_2 < ε → x̄ • 1 + Ω z ∈ Θ_ω^ε}`. -/
def MRegion {V : Type*} [Fintype V] (y : V → ℝ) (δ ε : ℝ) (ω : V → AugLabel) : Set (V → ℝ) :=
  {x ∈ thetaTubeRegion y δ ε ω | ∀ z : V → ℝ, ‖WithLp.toLp 2 z‖ < ε →
    (fun i ↦ sampleMean x + centerVec z i) ∈ thetaTubeRegion y δ ε ω}
theorem MRegion_def {V : Type*} [Fintype V] (y : V → ℝ) (δ ε : ℝ) (ω : V → AugLabel) : MRegion y δ
    ε ω = {x ∈ thetaTubeRegion y δ ε ω | ∀ z : V → ℝ, ‖WithLp.toLp 2 z‖ < ε → (fun i ↦ sampleMean x
    + centerVec z i) ∈ thetaTubeRegion y δ ε ω} := by rfl
@[simp] theorem mem_MRegion {V : Type*} [Fintype V] {y : V → ℝ} {δ ε : ℝ} {ω : V → AugLabel} {x :
    V → ℝ} : x ∈ MRegion y δ ε ω ↔ x ∈ thetaTubeRegion y δ ε ω ∧ ∀ z : V → ℝ, ‖WithLp.toLp 2 z‖ <
    ε → (fun i ↦ sampleMean x + centerVec z i) ∈ thetaTubeRegion y δ ε ω := by rfl
theorem MRegion_subset_thetaTubeRegion {V : Type*} [Fintype V] (y : V → ℝ) (δ ε : ℝ) (ω : V →
    AugLabel) : MRegion y δ ε ω ⊆ thetaTubeRegion y δ ε ω := fun _ hx ↦ hx.1
/-- Diagonal slice `MDiagSet y δ ε ω = {u ∈ ℝ | u • 1 ∈ M_ω^ε}` identifying `M_ω^ε ∩ Λ`. -/
def MDiagSet {V : Type*} [Fintype V] (y : V → ℝ) (δ ε : ℝ) (ω : V → AugLabel) : Set ℝ := {u : ℝ |
    constVec u ∈ MRegion y δ ε ω}
theorem MDiagSet_def {V : Type*} [Fintype V] (y : V → ℝ) (δ ε : ℝ) (ω : V → AugLabel) : MDiagSet y
    δ ε ω = {u : ℝ | constVec u ∈ MRegion y δ ε ω} := by rfl
@[simp] theorem mem_MDiagSet {V : Type*} [Fintype V] {y : V → ℝ} {δ ε : ℝ} {ω : V → AugLabel} {u :
    ℝ} : u ∈ MDiagSet y δ ε ω ↔ constVec u ∈ MRegion y δ ε ω := by rfl
/-- Transition layer `L_{ω, ω^+}^ε` between consecutive core slices `M_ω^ε` and `M_{ω^+}^ε`. -/
def LRegion {V : Type*} [Fintype V] (y : V → ℝ) (δ ε : ℝ) (ω ω' : V → AugLabel) : Set (V → ℝ) :=
  {x ∈ consensusTube ε | IsFutureFollower y δ ω ω' ∧
    (∀ c ∈ MDiagSet y δ ε ω, c < sampleMean x) ∧ (∀ c ∈ MDiagSet y δ ε ω', sampleMean x < c)}
theorem LRegion_def {V : Type*} [Fintype V] (y : V → ℝ) (δ ε : ℝ) (ω ω' : V → AugLabel) : LRegion
    y δ ε ω ω' = {x ∈ consensusTube ε | IsFutureFollower y δ ω ω' ∧ (∀ c ∈ MDiagSet y δ ε ω, c <
    sampleMean x) ∧ (∀ c ∈ MDiagSet y δ ε ω', sampleMean x < c)} := by rfl
@[simp] theorem mem_LRegion {V : Type*} [Fintype V] {y : V → ℝ} {δ ε : ℝ} {ω ω' : V → AugLabel} {x
    : V → ℝ} : x ∈ LRegion y δ ε ω ω' ↔ x ∈ consensusTube ε ∧ IsFutureFollower y δ ω ω' ∧ (∀ c ∈
    MDiagSet y δ ε ω, c < sampleMean x) ∧ (∀ c ∈ MDiagSet y δ ε ω', sampleMean x < c) := by rfl
private lemma centerVec_const_add_centerVec {V : Type*} [Fintype V] (c : ℝ) (z : V → ℝ) :
    centerVec (fun i ↦ c + centerVec z i) = centerVec z := by
  ext i; have : Nonempty V := ⟨i⟩; rw [centerVec_apply]
  rw [show (fun j : V ↦ c + centerVec z j) = (fun _ ↦ c) + centerVec z from rfl, sampleMean_add,
    sampleMean_const, sampleMean_centerVec, add_zero]; ring
private lemma norm_toLp_centerVec_le {V : Type*} [Fintype V] (z : V → ℝ) :
    ‖WithLp.toLp 2 (centerVec z)‖ ≤ ‖WithLp.toLp 2 z‖ := by
  classical
  simpa only [← consensusProjMatrix_mulVec_eq_centerVec] using
    norm_toLp_consensusProjMatrix_mulVec_le z
theorem mem_MRegion_iff_mem_consensusTube_and_sampleMean {V : Type*} [Fintype V] [Nonempty V]
    {y : V → ℝ} {δ ε : ℝ} (hε : 0 < ε) {ω : V → AugLabel} {x : V → ℝ} :
    x ∈ MRegion y δ ε ω ↔ x ∈ consensusTube ε ∧ sampleMean x ∈ MDiagSet y δ ε ω := by
  have hcz : centerVec (0 : V → ℝ) = 0 := by ext i; simp [centerVec_apply]
  have hcm (c : ℝ) : sampleMean (constVec (V := V) c) = c := sampleMean_const c
  have hc0 (c : ℝ) : centerVec (constVec (V := V) c) = 0 := by
    ext i; simp [centerVec_apply, constVec_def]
  refine ⟨fun ⟨⟨ht, _⟩, ha⟩ ↦ ⟨ht, ⟨⟨by simp [hc0, hε], fun i ↦ by
      have hi := (ha 0 (by simpa using hε)).2 i; dsimp only at hi
      rwa [hcz, Pi.zero_apply, add_zero] at hi⟩,
    fun z hz ↦ by simpa only [hcm] using ha z hz⟩⟩, fun ⟨ht, ⟨_, hm⟩⟩ ↦ ⟨⟨ht, fun i ↦ by
      have hi := (hm (centerVec x) ht).2 i
      simpa only [hcm, centerVec_apply, sampleMean_centerVec, sub_zero,
        add_sub_cancel] using hi⟩, fun z hz ↦ by simpa only [hcm] using hm z hz⟩⟩
theorem convex_MDiagSet {V : Type*} [Fintype V] (y : V → ℝ) (δ ε : ℝ) (ω : V → AugLabel) : Convex
    ℝ (MDiagSet y δ ε ω) := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦
  ⟨⟨by rw [mem_consensusTube, show centerVec (constVec (V := V) (a • u₁ + b • u₂)) = 0 by
          ext i; have : Nonempty V := ⟨i⟩
          rw [centerVec_apply, constVec_def, sampleMean_const, sub_self, Pi.zero_apply],
        WithLp.toLp_zero, norm_zero]; exact (norm_nonneg _).trans_lt hu₁.1.1, fun i ↦
      coordInRegion_convex (y i) δ (ω i) (hu₁.1.2 i) (hu₂.1.2 i) ha hb hab⟩, fun z hz ↦
    ⟨by rw [mem_consensusTube, centerVec_const_add_centerVec]
        exact (norm_toLp_centerVec_le z).trans_lt hz, fun i ↦ by
      have : Nonempty V := ⟨i⟩; have h := coordInRegion_convex (y i) δ (ω i) ((hu₁.2 z hz).2 i)
        ((hu₂.2 z hz).2 i) ha hb hab; simp only [constVec_def, sampleMean_const] at h ⊢
      rwa [show a • u₁ + b • u₂ + centerVec z i = a • (u₁ + centerVec z i) +
        b • (u₂ + centerVec z i) by
          simp only [smul_eq_mul]; linear_combination -centerVec z i * hab]⟩⟩
/-- Coordinatewise interval condition characterizing `MDiagSet y δ ε ω` with half-width `h`. -/
def coordInMDiag (yi δ h : ℝ) : AugLabel → ℝ → Prop
  | .alpha, u => yi - δ + h ≤ u ∧ u ≤ yi + δ - h
  | .betaPlus, u => yi + δ + h ≤ u | .betaMinus, u => u ≤ yi - δ - h
theorem coordInMDiag_def (yi δ h : ℝ) (l : AugLabel) (u : ℝ) : coordInMDiag yi δ h l u =
    match l with
    | .alpha => yi - δ + h ≤ u ∧ u ≤ yi + δ - h
    | .betaPlus => yi + δ + h ≤ u | .betaMinus => u ≤ yi - δ - h := by cases l <;> rfl
@[simp] theorem coordInMDiag_alpha (yi δ h u : ℝ) : coordInMDiag yi δ h .alpha u ↔ yi - δ + h ≤ u
    ∧ u ≤ yi + δ - h := by rfl
@[simp] theorem coordInMDiag_betaPlus (yi δ h u : ℝ) : coordInMDiag yi δ h .betaPlus u ↔ yi + δ +
    h ≤ u := by rfl
@[simp] theorem coordInMDiag_betaMinus (yi δ h u : ℝ) : coordInMDiag yi δ h .betaMinus u ↔ u ≤ yi
    - δ - h := by rfl
private lemma coordInRegion_of_coordInMDiag_add {yi δ h z u : ℝ} {l : AugLabel} (hz : |z| < h) (hl
    : coordInMDiag yi δ h l u) : coordInRegion yi δ l (u + z) := by
  rw [abs_lt] at hz; cases l <;> simp only [coordInMDiag_alpha, coordInMDiag_betaPlus,
    coordInMDiag_betaMinus, coordInRegion_alpha, coordInRegion_betaPlus, coordInRegion_betaMinus,
    abs_lt] at hl ⊢ <;> first | exact ⟨by linarith, by linarith⟩ | linarith
/-- Exact interval characterization of `{u | constVec u ∈ MRegion y δ ε ω}`. -/
theorem mem_MDiagSet_iff {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) {y : V → ℝ} {δ ε : ℝ}
    (hε : 0 < ε) {ω : V → AugLabel} {u : ℝ} : u ∈ MDiagSet y δ ε ω ↔ ∀ i : V, coordInMDiag (y i) δ
    (tubeFactor V * ε) (ω i) u := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set h := tubeFactor V * ε; have hh : 0 < h := mul_pos (tubeFactor_pos hV2) hε
  have hc0 (c : ℝ) : centerVec (constVec (V := V) c) = 0 := by
    ext i; simp [centerVec_apply, constVec_def]
  refine ⟨fun hu i ↦ ?_, fun hall ↦ ⟨⟨by simp [hc0, hε], fun i ↦ by
      simpa using coordInRegion_of_coordInMDiag_add (abs_lt.mpr ⟨by linarith, hh⟩) (hall i)⟩,
    fun z hz ↦ ⟨by rw [mem_consensusTube, centerVec_const_add_centerVec]
                   exact (norm_toLp_centerVec_le z).trans_lt hz, fun i ↦ by
      dsimp only; rw [constVec_def, sampleMean_const]
      exact coordInRegion_of_coordInMDiag_add ((abs_centerVec_apply_le_tubeFactor_mul_norm hV2
        z i).trans_lt (mul_lt_mul_of_pos_left hz (tubeFactor_pos hV2))) (hall i)⟩⟩⟩
  have hcl : Set.Icc (u - h) (u + h) ⊆ {x : ℝ | coordClosed (y i) δ (ω i) x} := by
    rw [← closure_Ioo (by linarith : u - h ≠ u + h)]
    refine (closure_mono (s := Set.Ioo (u - h) (u + h))
      (t := {x : ℝ | coordInRegion (y i) δ (ω i) x}) fun x ⟨_, _⟩ ↦ ?_).trans
      (closure_minimal (fun _ ↦ coordInRegion_imp_coordClosed) (isClosed_coordClosed _ _ _))
    obtain ⟨z, hzn, hze⟩ := exists_norm_lt_and_centerVec_apply_eq hV2 hε i (t := x - u)
      (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hm := (hu.2 z hzn).2 i; dsimp only at hm
    rwa [constVec_def, sampleMean_const, hze, add_sub_cancel] at hm
  have hL := hcl ⟨le_rfl, by linarith⟩; have hR := hcl ⟨by linarith, le_rfl⟩
  cases hω : ω i <;> simp only [mem_ofPred_eq, hω, coordClosed, coordInMDiag_alpha,
    coordInMDiag_betaPlus, coordInMDiag_betaMinus] at hL hR ⊢
  exacts [by rw [abs_le] at hL hR; exact ⟨by linarith, by linarith⟩, by linarith, by linarith]
private lemma mem_MDiagSet_of_bounds {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) {y : V →
    ℝ} {δ ε u : ℝ} (hε : 0 < ε) {ω : V → AugLabel} (hL : ∀ p : V × Bool, isLThresh p.2 (ω p.1) →
    criticalThreshold y δ p + tubeFactor V * ε ≤ u) (hU : ∀ q : V × Bool, isUThresh q.2 (ω q.1) →
    u ≤ criticalThreshold y δ q - tubeFactor V * ε) : u ∈ MDiagSet y δ ε ω := (mem_MDiagSet_iff
    hV2 hε).mpr fun i ↦ by
  cases hωi : ω i; exacts [⟨hL (i, false) (by simp [isLThresh, hωi]), hU (i, true)
    (by simp [isUThresh, hωi])⟩, hL (i, true) (by simp [isLThresh, hωi]),
    hU (i, false) (by simp [isUThresh, hωi])]
private lemma MDiagSet_bounds_of_mem {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) {y : V →
    ℝ} {δ ε u : ℝ} (hε : 0 < ε) {ω : V → AugLabel} (hu : u ∈ MDiagSet y δ ε ω) : (∀ p : V × Bool,
    isLThresh p.2 (ω p.1) → criticalThreshold y δ p + tubeFactor V * ε ≤ u) ∧ (∀ q : V × Bool,
    isUThresh q.2 (ω q.1) → u ≤ criticalThreshold y δ q - tubeFactor V * ε) := by
  have hm := (mem_MDiagSet_iff hV2 hε).mp hu; refine ⟨fun ⟨i, b⟩ hp ↦ ?_, fun ⟨i, b⟩ hq ↦ ?_⟩ <;>
    have hi := hm i <;> cases hωi : ω i <;> cases b <;> simp_all [isLThresh, isUThresh]
private lemma coordInMDiag_of_coordInRegion_dist {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card
    V) {y : V → ℝ} {δ ε r x₀ u : ℝ} (hε : 0 < ε) (hr : |u - x₀| ≤ r) {ω : V → AugLabel} (hx₀ : ∀
    i, coordInRegion (y i) δ (ω i) x₀) (hdist : ∀ p : V × Bool, tubeFactor V * ε + r ≤ |x₀ -
    criticalThreshold y δ p|) : u ∈ MDiagSet y δ ε ω := (mem_MDiagSet_iff hV2 hε).mpr fun i ↦ by
  have hi := hx₀ i; have hdf := hdist (i, false); have hdt := hdist (i, true)
  simp only [criticalThreshold_false, criticalThreshold_true] at hdf hdt; rw [abs_le] at hr
  cases hωi : ω i <;> simp only [hωi, coordInRegion_alpha, coordInRegion_betaPlus,
    coordInRegion_betaMinus, coordInMDiag_alpha, coordInMDiag_betaPlus,
    coordInMDiag_betaMinus] at hi ⊢
  · rw [abs_lt] at hi; rw [abs_of_pos (by linarith)] at hdf; rw [abs_of_neg (by linarith)] at hdt
    exact ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg (by linarith)] at hdt; linarith
  · rw [abs_of_nonpos (by linarith)] at hdf; linarith
private lemma MDiagSet_neg_eq {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) {y : V → ℝ} {δ ε
    : ℝ} (hε : 0 < ε) (ω : V → AugLabel) : MDiagSet (-y) δ ε (AugLabel.flip ∘ ω) = Neg.neg ⁻¹'
    MDiagSet y δ ε ω := by
  ext u; rw [mem_preimage, mem_MDiagSet_iff hV2 hε, mem_MDiagSet_iff hV2 hε]
  refine forall_congr' fun i ↦ ?_; cases h : ω i <;> simp only [Function.comp_apply, h,
    AugLabel.flip_alpha, AugLabel.flip_betaPlus, AugLabel.flip_betaMinus, Pi.neg_apply,
    coordInMDiag_alpha, coordInMDiag_betaPlus, coordInMDiag_betaMinus]
  exacts [⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩,
    ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩]
private lemma sampleMean_neg_eq {V : Type*} [Fintype V] (x : V → ℝ) :
    sampleMean (-x) = -sampleMean x := by simpa using sampleMean_smul_eq (-1 : ℝ) x
private lemma norm_centerVec_neg_eq {V : Type*} [Fintype V] (x : V → ℝ) :
    ‖WithLp.toLp 2 (centerVec (-x))‖ = ‖WithLp.toLp 2 (centerVec x)‖ := by
  rw [show centerVec (-x) = -centerVec x by
    ext i; simp [centerVec_apply]; ring, WithLp.toLp_neg, norm_neg]
private lemma mem_LRegion_neg_iff {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) {y : V → ℝ}
    {δ ε : ℝ} (hε : 0 < ε) {ω ω' : V → AugLabel} {x : V → ℝ} : -x ∈ LRegion (-y) δ ε
    (AugLabel.flip ∘ ω') (AugLabel.flip ∘ ω) ↔ x ∈ LRegion y δ ε ω ω' := by
  simp only [mem_LRegion, isFutureFollower_neg_iff, MDiagSet_neg_eq hV2 hε, mem_consensusTube,
    norm_centerVec_neg_eq, sampleMean_neg_eq, mem_preimage]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨fun c hc ↦ by linarith [h2 (-c) (by simpa using hc)],
    fun c hc ↦ by linarith [h1 (-c) (by simpa using hc)]⟩
/-- Minimum distance from all `{θ̂(ω), y_i}` to all critical thresholds `{y_j - δ, y_j + δ}`. -/
noncomputable def targetThresholdDist {V : Type*} [Fintype V] (y : V → ℝ) (α β δ : ℝ) : ℝ := by
  classical
  exact if _hV : Nonempty V then
    have : Nonempty (V → AugLabel) := ⟨fun _ ↦ .alpha⟩
    min ((Finset.univ ×ˢ Finset.univ).inf' (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun p : (V → AugLabel) × (V × Bool) ↦
          |thetaHat y (augToScaleVec α β p.1) - criticalThreshold y δ p.2|)
      ((Finset.univ ×ˢ Finset.univ).inf' (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun p : V × (V × Bool) ↦ |y p.1 - criticalThreshold y δ p.2|) else 1
theorem targetThresholdDist_pos {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ} (hδ : 0 < δ) (hgen
    : IsGenericData y α β δ) : 0 < targetThresholdDist y α β δ := by
  classical
  unfold targetThresholdDist; split_ifs with hV <;> [skip; exact zero_lt_one]
  refine lt_min ((Finset.lt_inf'_iff _).mpr ?_) ((Finset.lt_inf'_iff _).mpr ?_)
  · rintro ⟨ω, j, _ | _⟩ _ <;> simp only [criticalThreshold_false, criticalThreshold_true,
      abs_sub_pos] <;> exact fun _ ↦ hgen.thetaHat_dist_ne ω j
      ((abs_eq hδ.le).mpr (by first | left; linarith | right; linarith))
  · rintro ⟨i, j, b⟩ _; rcases eq_or_ne i j with rfl | hij
    · cases b <;> simp [hδ.ne']
    · cases b <;> simp only [criticalThreshold_false, criticalThreshold_true, abs_sub_pos] <;>
        exact fun _ ↦ (hgen.diff_ne i j hij).2.1
          ((abs_eq hδ.le).mpr (by first | left; linarith | right; linarith))
theorem targetThresholdDist_le_thetaHat {V : Type*} [Fintype V] [Nonempty V] (y : V → ℝ) (α β δ :
    ℝ) (ω : V → AugLabel) (p : V × Bool) : targetThresholdDist y α β δ ≤ |thetaHat y
    (augToScaleVec α β ω) - criticalThreshold y δ p| := by
  classical
  unfold targetThresholdDist; split_ifs
  exact (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ (ω, p)))
theorem targetThresholdDist_le_obs {V : Type*} [Fintype V] [Nonempty V] (y : V → ℝ) (α β δ : ℝ) (i
    : V) (p : V × Bool) : targetThresholdDist y α β δ ≤ |y i - criticalThreshold y δ p| := by
  classical
  unfold targetThresholdDist; split_ifs
  exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (i, p)))
/-- Margin constant `c̃ > 0` separating `{θ̂(ω), y_i}` from all endpoints of `M_ω^ε ∩ Λ`. -/
noncomputable def cTildeVal {V : Type*} [Fintype V] (y : V → ℝ) (α β δ : ℝ) : ℝ := min
    (targetThresholdDist y α β δ / 2) (criticalGap y δ / 4)
theorem cTildeVal_def {V : Type*} [Fintype V] (y : V → ℝ) (α β δ : ℝ) : cTildeVal y α β δ = min
    (targetThresholdDist y α β δ / 2) (criticalGap y δ / 4) := by rfl
/-- Maximum admissible tube radius `ε₀ > 0`. -/
noncomputable def epsilonZero {V : Type*} [Fintype V] (y : V → ℝ) (α β δ : ℝ) : ℝ := min
    (cTildeVal y α β δ / 2) (δ / 4)
theorem epsilonZero_def {V : Type*} [Fintype V] (y : V → ℝ) (α β δ : ℝ) : epsilonZero y α β δ =
    min (cTildeVal y α β δ / 2) (δ / 4) := by rfl
theorem cTildeVal_pos {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ} (hδ : 0 < δ) (hgen :
    IsGenericData y α β δ) : 0 < cTildeVal y α β δ := lt_min (half_pos (targetThresholdDist_pos hδ
    hgen)) (by linarith [criticalGap_pos hδ hgen])
theorem epsilonZero_pos {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ} (hδ : 0 < δ) (hgen :
    IsGenericData y α β δ) : 0 < epsilonZero y α β δ := lt_min (half_pos (cTildeVal_pos hδ hgen))
    (by linarith)
private lemma two_mul_cTildeVal_le_targetThresholdDist {V : Type*} [Fintype V] (y : V → ℝ) (α β δ
    : ℝ) : 2 * cTildeVal y α β δ ≤ targetThresholdDist y α β δ :=
  (le_div_iff₀' (by norm_num)).mp <| (cTildeVal_def y α β δ).symm ▸ min_le_left _ _
private lemma four_mul_cTildeVal_le_criticalGap {V : Type*} [Fintype V] (y : V → ℝ) (α β δ : ℝ) :
    4 * cTildeVal y α β δ ≤ criticalGap y δ :=
  (le_div_iff₀' (by norm_num)).mp <| (cTildeVal_def y α β δ).symm ▸ min_le_right _ _
private lemma four_mul_eps_lt_criticalGap {V : Type*} [Fintype V] {y : V → ℝ} {α β δ ε : ℝ} (hδ :
    0 < δ) (hgen : IsGenericData y α β δ) (hε : ε ≤ epsilonZero y α β δ) : 4 * ε < criticalGap y δ
    := by
  linarith [hε.trans (min_le_left (cTildeVal y α β δ / 2) (δ / 4)),
    four_mul_cTildeVal_le_criticalGap y α β δ, cTildeVal_pos hδ hgen]
private lemma criticalThreshold_neg {V : Type*} (z : V → ℝ) (δ : ℝ) (p : V × Bool) :
    criticalThreshold z δ (p.1, !p.2) = -criticalThreshold (-z) δ p := by
  rcases p with ⟨i, _ | _⟩ <;> simp [Pi.neg_apply] <;> ring
private lemma criticalGap_le_neg {V : Type*} [Fintype V] (y : V → ℝ) (δ : ℝ) :
    criticalGap y δ ≤ criticalGap (-y) δ := by
  classical
  unfold criticalGap; dsimp only; split_ifs with hne <;> [skip; exact le_rfl]
  rw [Finset.le_inf'_iff]; rintro ⟨p, q⟩ hpq
  have hne' : (p.1, !p.2) ≠ (q.1, !q.2) := fun h ↦ (Finset.mem_filter.mp hpq).2 <| by
    rcases p with ⟨_, _ | _⟩ <;> rcases q with ⟨_, _ | _⟩ <;> simp_all
  exact (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ((p.1, !p.2), (q.1, !q.2)),
    hne'⟩)).trans_eq <| by rw [criticalThreshold_neg, criticalThreshold_neg, neg_sub_neg,
      abs_sub_comm]
private lemma targetThresholdDist_le_neg {V : Type*} [Fintype V] (y : V → ℝ) (α β δ : ℝ) :
    targetThresholdDist y α β δ ≤ targetThresholdDist (-y) α β δ := by
  classical
  unfold targetThresholdDist; split_ifs with hV <;> [skip; exact le_rfl]
  refine min_le_min ?_ ?_ <;> rw [Finset.le_inf'_iff] <;> rintro ⟨a, p⟩ _
  · exact (Finset.inf'_le _ (Finset.mem_univ (AugLabel.flip ∘ a, (p.1, !p.2)))).trans_eq <| by
      rw [augToScaleVec_comp_flip, ← neg_neg (thetaHat y _), ← thetaHat_neg,
        criticalThreshold_neg, neg_sub_neg, abs_sub_comm]
  · exact (Finset.inf'_le _ (Finset.mem_univ (a, (p.1, !p.2)))).trans_eq <| by
      rw [show y a = -((-y) a) by simp, criticalThreshold_neg, neg_sub_neg, abs_sub_comm]
/-- For every `ω ∈ Γ` and `0 < ε ≤ epsilonZero`, `MDiagSet y δ ε ω` is nonempty. -/
theorem MDiagSet_nonempty_of_inGamma {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) {y : V →
    ℝ} {α β δ ε : ℝ} (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤
    epsilonZero y α β δ) {ω : V → AugLabel} (hω : inGamma y δ ω) : (MDiagSet y δ ε ω).Nonempty
    := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega); set h := tubeFactor V * ε
  have h2h_lt : 2 * h < criticalGap y δ := by
    linarith [mul_lt_of_lt_one_left hε0 (tubeFactor_lt_one hV2),
      four_mul_eps_lt_criticalGap hδ hgen hε]
  let L := Finset.univ.filter fun p : V × Bool ↦ isLThresh p.2 (ω p.1)
  let U := Finset.univ.filter fun p : V × Bool ↦ isUThresh p.2 (ω p.1)
  have mf {f : V × Bool → Prop} [DecidablePred f] {q : V × Bool} (hq : f q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
  let ct := criticalThreshold y δ; by_cases hL : L.Nonempty <;> by_cases hU : U.Nonempty
  · obtain ⟨pL, hpL_m, hpL_max⟩ := L.exists_max_image ct hL
    obtain ⟨pU, hpU_m, hpU_min⟩ := U.exists_min_image ct hU
    have hlt := strict_lower_lt_upper_of_inGamma hδ hgen hω (Finset.mem_filter.mp hpL_m).2
      (Finset.mem_filter.mp hpU_m).2
    have hgap := criticalGap_le_abs_sub y δ (ne_of_apply_ne ct hlt.ne')
    rw [abs_of_pos (sub_pos.mpr hlt)] at hgap
    exact ⟨(ct pL + ct pU) / 2, mem_MDiagSet_of_bounds hV2 hε0
      (fun p hp ↦ by linarith [hpL_max p (mf hp)]) fun q hq ↦ by linarith [hpU_min q (mf hq)]⟩
  · obtain ⟨pL, _, hpL_max⟩ := L.exists_max_image ct hL; exact ⟨ct pL + h, mem_MDiagSet_of_bounds
      hV2 hε0 (fun p hp ↦ by linarith [hpL_max p (mf hp)]) fun q hq ↦ (hU ⟨q, mf hq⟩).elim⟩
  · obtain ⟨pU, _, hpU_min⟩ := U.exists_min_image ct hU; exact ⟨ct pU - h, mem_MDiagSet_of_bounds
      hV2 hε0 (fun p hp ↦ (hL ⟨p, mf hp⟩).elim) fun q hq ↦ by linarith [hpU_min q (mf hq)]⟩
  · exfalso; let i := Classical.arbitrary V; cases h' : ω i <;> first
      | exact hU ⟨(i, true), mf (by rw [h']; rfl)⟩ | exact hL ⟨(i, true), mf (by rw [h']; rfl)⟩
      | exact hU ⟨(i, false), mf (by rw [h']; rfl)⟩
theorem MRegion_inter_range_constVec_nonempty {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V)
    {y : V → ℝ} {α β δ ε : ℝ} (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤
    epsilonZero y α β δ) {ω : V → AugLabel} (hω : inGamma y δ ω) : (MRegion y δ ε ω ∩ Set.range
    constVec).Nonempty := let ⟨u, hu⟩ := MDiagSet_nonempty_of_inGamma hV2 hδ hgen hε0 hε hω;
    ⟨constVec u, hu, u, rfl⟩
private lemma non_switching_coordInMDiag {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) {y : V
    → ℝ} {α β δ ε : ℝ} (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤
    epsilonZero y α β δ) {p₀ : V × Bool} {ω : V → AugLabel} (hp_cl : criticalThreshold y δ p₀ ∈
    closure (diagSet y δ ω)) {j : V} (hj : j ≠ p₀.1) {u : ℝ} (hu : |u - criticalThreshold y δ p₀|
    ≤ ε) : coordInMDiag (y j) δ (tubeFactor V * ε) (ω j) u := by
  have hh_lt : tubeFactor V * ε < ε := mul_lt_of_lt_one_left hε0 (tubeFactor_lt_one hV2)
  have h4ε_lt := four_mul_eps_lt_criticalGap hδ hgen hε; rw [abs_le] at hu
  have hcl_j := closure_diagSet_subset y δ ω hp_cl j
  have hgap (b : Bool) :=
    criticalGap_le_abs_sub y δ fun heq : p₀ = (j, b) ↦ hj (congrArg Prod.fst heq).symm
  cases hωj : ω j <;> simp only [hωj, coordClosed, coordInMDiag_alpha, coordInMDiag_betaPlus,
    coordInMDiag_betaMinus] at hcl_j ⊢
  · rw [abs_le] at hcl_j
    have h1 := hgap false; rw [criticalThreshold_false, abs_of_nonneg (by linarith)] at h1
    have h2 := hgap true; rw [criticalThreshold_true, abs_of_nonpos (by linarith)] at h2
    exact ⟨by linarith, by linarith⟩
  · have h := hgap true; rw [criticalThreshold_true, abs_of_nonneg (by linarith)] at h; linarith
  · have h := hgap false; rw [criticalThreshold_false, abs_of_nonpos (by linarith)] at h; linarith
/-- Critical-threshold midpoint, adjacency, and `MDiagSet` boundary separation on `LRegion`. -/
theorem LRegion_threshold_bounds {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) {y : V →
    ℝ} {α β δ ε : ℝ} (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤
    epsilonZero y α β δ) {ω ω' : V → AugLabel} (hff : IsFutureFollower y δ ω ω') : ∃ p₀ : V ×
    Bool, let x₀ := criticalThreshold y δ p₀; let h := tubeFactor V * ε
      ω p₀.1 ≠ ω' p₀.1 ∧ (∀ j : V, j ≠ p₀.1 → ω j = ω' j) ∧ x₀ ∈ closure (diagSet y δ ω) ∩
      closure (diagSet y δ ω') ∧ x₀ - h ∈ MDiagSet y δ ε ω ∧ x₀ + h ∈ MDiagSet y δ ε ω' ∧
      (∀ c ∈ MDiagSet y δ ε ω, c ≤ x₀ - h) ∧ (∀ c ∈ MDiagSet y δ ε ω', x₀ + h ≤ c) ∧
      (∀ x ∈ LRegion y δ ε ω ω', x₀ - h < sampleMean x ∧ sampleMean x < x₀ + h) ∧ ((p₀.2 = true ∧
      ω p₀.1 = .alpha ∧ ω' p₀.1 = .betaPlus) ∨ (p₀.2 = false ∧ ω p₀.1 = .betaMinus ∧
      ω' p₀.1 = .alpha)) := by
  obtain ⟨i₀, ⟨hi₀_ne, hag, hcases⟩, _⟩ := isFutureFollower_coord_cases hδ hff
  let ct := criticalThreshold y δ; set h := tubeFactor V * ε
  have hh_lt : h < ε := mul_lt_of_lt_one_left hε0 (tubeFactor_lt_one hV2)
  have hhab_le : |h| ≤ ε := (abs_of_pos (mul_pos (tubeFactor_pos hV2) hε0)).symm ▸ hh_lt.le
  have hb : ∃ b : Bool, ct (i₀, b) ∈ closure (diagSet y δ ω) ∩ closure (diagSet y δ ω') ∧
      coordInMDiag (y i₀) δ h (ω i₀) (ct (i₀, b) - h) ∧ coordInMDiag (y i₀) δ h (ω' i₀)
      (ct (i₀, b) + h) ∧ (∀ c, coordInMDiag (y i₀) δ h (ω i₀) c → c ≤ ct (i₀, b) - h) ∧
      (∀ c, coordInMDiag (y i₀) δ h (ω' i₀) c → ct (i₀, b) + h ≤ c) ∧ ((b = true ∧ ω i₀ =
      .alpha ∧ ω' i₀ = .betaPlus) ∨ (b = false ∧ ω i₀ = .betaMinus ∧ ω' i₀ = .alpha)) := by
    rcases hcases with ⟨hω0, hω'0, hpL, hpR⟩ | ⟨hω0, hω'0, hpL, hpR⟩
    · exact ⟨true, ⟨hpL, hpR⟩, (by simp [ct, hω0]; linarith [hh_lt, hε.trans (min_le_right _ _)]),
        by simp [ct, hω'0], fun c hc ↦ by rw [hω0, coordInMDiag_alpha] at hc; exact hc.2,
        fun c hc ↦ by simpa [ct, hω'0] using hc, Or.inl ⟨rfl, hω0, hω'0⟩⟩
    · exact ⟨false, ⟨hpL, hpR⟩, by simp [ct, hω0], (by
          simp [ct, hω'0]; linarith [hh_lt, hε.trans (min_le_right _ _)]),
        fun c hc ↦ by simpa [ct, hω0] using hc,
        fun c hc ↦ by rw [hω'0, coordInMDiag_alpha] at hc; exact hc.1, Or.inr ⟨rfl, hω0, hω'0⟩⟩
  obtain ⟨b, hp_cl, hl0, hr0, hLu, hRl, hcs⟩ := hb
  let hns {j : V} (hj : j ≠ i₀) {u : ℝ} (hu : |u - ct (i₀, b)| ≤ ε) :=
    non_switching_coordInMDiag hV2 hδ hgen hε0 hε hp_cl.1 hj hu
  have hl : ct (i₀, b) - h ∈ MDiagSet y δ ε ω := (mem_MDiagSet_iff hV2 hε0).mpr fun j ↦
    (eq_or_ne j i₀).elim (fun hj ↦ hj ▸ hl0) fun hj ↦ hns hj (by simpa using hhab_le)
  have hr : ct (i₀, b) + h ∈ MDiagSet y δ ε ω' := (mem_MDiagSet_iff hV2 hε0).mpr fun j ↦
    (eq_or_ne j i₀).elim (fun hj ↦ hj ▸ hr0) fun hj ↦ hag j hj ▸ hns hj (by simpa using hhab_le)
  exact ⟨(i₀, b), hi₀_ne, hag, hp_cl, hl, hr, fun c hc ↦ hLu c ((mem_MDiagSet_iff hV2 hε0).mp hc
    i₀), fun c hc ↦ hRl c ((mem_MDiagSet_iff hV2 hε0).mp hc i₀), fun x ⟨_, _, hxL, hxR⟩ ↦
    ⟨hxL _ hl, hxR _ hr⟩, hcs⟩
/-- `LRegion y δ ε ω ω' ⊆ thetaTubeRegion y δ ε ω ∪ thetaTubeRegion y δ ε ω'` and bounds. -/
theorem LRegion_subset_and_coord_bounds {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) {y : V
    → ℝ} {α β δ ε : ℝ} (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤
    epsilonZero y α β δ) {ω ω' : V → AugLabel} (hff : IsFutureFollower y δ ω ω') : LRegion y δ ε ω
    ω' ⊆ thetaTubeRegion y δ ε ω ∪ thetaTubeRegion y δ ε ω' ∧ ∃ i₀ : V, ω i₀ ≠ ω' i₀ ∧ (∀ j : V, j
    ≠ i₀ → ω j = ω' j) ∧ ((ω i₀ = .betaMinus ∧ ω' i₀ = .alpha ∧ ∀ x ∈ LRegion y δ ε ω ω',
    sampleMean x < y i₀ - δ / 2 ∧ y i₀ - δ / 2 < y i₀ ∧ x i₀ < y i₀ + δ) ∨ (ω i₀ = .alpha ∧ ω' i₀
    = .betaPlus ∧ ∀ x ∈ LRegion y δ ε ω ω', y i₀ < y i₀ + δ / 2 ∧ y i₀ + δ / 2 < sampleMean x ∧
    y i₀ - δ < x i₀)) := by
  obtain ⟨⟨i₀, b₀⟩, hi₀_ne, hag, ⟨hpL, _⟩, _, _, _, _, hIoo, hcases⟩ :=
    LRegion_threshold_bounds hV2 hδ hgen hε0 hε hff
  set h := tubeFactor V * ε; have hε_le_δ4 : ε ≤ δ / 4 := hε.trans (min_le_right _ _)
  have hh_lt : h < ε := mul_lt_of_lt_one_left hε0 (tubeFactor_lt_one hV2)
  have hsub {x : V → ℝ} (hx : x ∈ LRegion y δ ε ω ω')
      (hp : coordInRegion (y i₀) δ (ω i₀) (x i₀) ∨ coordInRegion (y i₀) δ (ω' i₀) (x i₀)) :
      x ∈ thetaTubeRegion y δ ε ω ∪ thetaTubeRegion y δ ε ω' := by
    obtain ⟨hm1, hm2⟩ := hIoo x hx
    have hns (j : V) (hj : j ≠ i₀) : coordInRegion (y j) δ (ω j) (x j) := by
      have hb := abs_centerVec_apply_le_tubeFactor_mul_norm hV2 (centerVec x) j
      rw [centerVec_apply, sampleMean_centerVec, sub_zero, centerVec_apply] at hb
      simpa [sub_add_cancel] using coordInRegion_of_coordInMDiag_add
        (hb.trans_lt (mul_lt_mul_of_pos_left hx.1 (tubeFactor_pos hV2)))
        (non_switching_coordInMDiag hV2 hδ hgen hε0 hε hpL hj (u := sampleMean x)
          (abs_le.mpr ⟨by linarith, by linarith⟩))
    exact hp.imp (fun h ↦ ⟨hx.1, fun j ↦ (eq_or_ne j i₀).elim (· ▸ h) (hns j)⟩)
      fun h ↦ ⟨hx.1, fun j ↦ (eq_or_ne j i₀).elim (· ▸ h) fun hj ↦ hag j hj ▸ hns j hj⟩
  have hbd {x : V → ℝ} (hx : x ∈ LRegion y δ ε ω ω') {a : ℝ} (ha : criticalThreshold y δ
      (i₀, b₀) = a) : a - h < sampleMean x ∧ sampleMean x < a + h ∧ -ε < x i₀ - sampleMean x ∧
      x i₀ - sampleMean x < ε := ⟨ha ▸ (hIoo x hx).1, ha ▸ (hIoo x hx).2, abs_lt.mp <| by
    simpa [centerVec_apply] using (abs_apply_le_norm_toLp (centerVec x) i₀).trans_lt hx.1⟩
  rcases hcases with ⟨rfl, hω0, hω'0⟩ | ⟨rfl, hω0, hω'0⟩
  · have hs {x} (hx : x ∈ LRegion y δ ε ω ω') := hbd hx (criticalThreshold_true y δ i₀)
    refine ⟨fun x hx ↦ hsub hx ?_, i₀, hi₀_ne, hag, Or.inr ⟨hω0, hω'0, fun x hx ↦ ?_⟩⟩
    · obtain ⟨hm1, hm2, hx1, hx2⟩ := hs hx; exact (lt_or_ge (x i₀) (y i₀ + δ)).imp
        (fun _ ↦ hω0 ▸ abs_lt.mpr ⟨by linarith, by linarith⟩) fun hge ↦ hω'0 ▸ hge
    · obtain ⟨hm1, hm2, hx1, hx2⟩ := hs hx; exact ⟨by linarith, by linarith, by linarith⟩
  · have hs {x} (hx : x ∈ LRegion y δ ε ω ω') := hbd hx (criticalThreshold_false y δ i₀)
    refine ⟨fun x hx ↦ hsub hx ?_, i₀, hi₀_ne, hag, Or.inl ⟨hω0, hω'0, fun x hx ↦ ?_⟩⟩
    · obtain ⟨hm1, hm2, hx1, hx2⟩ := hs hx; exact (le_or_gt (x i₀) (y i₀ - δ)).imp
        (fun hle ↦ hω0 ▸ hle) fun _ ↦ hω'0 ▸ abs_lt.mpr ⟨by linarith, by linarith⟩
    · obtain ⟨hm1, hm2, hx1, hx2⟩ := hs hx; exact ⟨by linarith, by linarith, by linarith⟩
/-- `consensusTube ε` decomposes into the union of `MRegion` and `LRegion` across all labels. -/
theorem consensusTube_eq_iUnion_MRegion_union_LRegion {V : Type*} [Fintype V] (hV2 : 2 ≤
    Fintype.card V) {y : V → ℝ} {α β δ ε : ℝ} (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0
    < ε) (hε : ε ≤ epsilonZero y α β δ) : consensusTube ε = (⋃ ω : V → AugLabel, MRegion y δ ε ω)
    ∪ (⋃ ω : V → AugLabel, ⋃ ω' : V → AugLabel, LRegion y δ ε ω ω') := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega); set h := tubeFactor V * ε
  have hh : 0 < h := mul_pos (tubeFactor_pos hV2) hε0
  have hh_lt : h < ε := mul_lt_of_lt_one_left hε0 (tubeFactor_lt_one hV2)
  have h4ε_lt := four_mul_eps_lt_criticalGap hδ hgen hε
  refine Set.Subset.antisymm (fun x hx_tube ↦ ?_) ?_
  · by_cases hall : ∀ p : V × Bool, h ≤ |sampleMean x - criticalThreshold y δ p|
    · exact Or.inl <| mem_iUnion.mpr ⟨_, (mem_MRegion_iff_mem_consensusTube_and_sampleMean hε0).mpr
        ⟨hx_tube, coordInMDiag_of_coordInRegion_dist hV2 hε0 (r := 0) (x₀ := sampleMean x)
          (by simp) (mem_thetaRegion_augClassify _ _ _) fun p ↦ by simpa using hall p⟩⟩
    · push Not at hall; obtain ⟨p₀, hp₀_lt⟩ := hall
      set x₀ := criticalThreshold y δ p₀; let ω := augClassify y δ (constVec (x₀ - h))
      have hx₀_M : x₀ - h ∈ MDiagSet y δ ε ω :=
        coordInMDiag_of_coordInRegion_dist hV2 hε0 (r := 0) (x₀ := x₀ - h) (by simp)
          (mem_thetaRegion_augClassify _ _ _) fun q ↦ by
          rw [add_zero]; by_cases hq : q = p₀
          · subst hq; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh]
          · rw [sub_right_comm]; linarith [(criticalGap_le_abs_sub y δ hq).trans
              (abs_sub_comm _ _).le, abs_sub_abs_le_abs_sub (x₀ - criticalThreshold y δ q) h,
              abs_of_pos hh]
      have hIoo_sub : Set.Ioo (x₀ - h - h) (x₀ - h + h) ⊆ diagSet y δ ω := fun u ⟨_, _⟩ i ↦ by
        simpa [constVec_apply, add_sub_cancel] using coordInRegion_of_coordInMDiag_add
          (z := u - (x₀ - h)) (abs_lt.mpr ⟨by linarith, by linarith⟩)
          ((mem_MDiagSet_iff hV2 hε0).mp hx₀_M i)
      have hbdd : ∀ a ∈ diagSet y δ ω, a ≤ x₀ := fun a ha ↦ by
        have h1 := hx₀_M.1.2 p₀.1; have h2 := ha p₀.1
        rcases p₀ with ⟨i₀, _ | _⟩ <;> cases hωi : ω i₀ <;>
          simp [x₀, hωi, abs_lt] at h1 h2 ⊢ <;> linarith
      obtain ⟨ω', hff⟩ := exists_isFutureFollower_of_bddAbove hδ hgen ⟨x₀ - h, hx₀_M.1.2⟩
        ⟨x₀, hbdd⟩; obtain ⟨p₁, _, _, hp₁_cl, _, _, hcL, hcR, _, _⟩ :=
        LRegion_threshold_bounds hV2 hδ hgen hε0 hε hff
      have hp_eq : criticalThreshold y δ p₁ = x₀ := le_antisymm (closure_minimal (fun _ h ↦
        hbdd _ h) isClosed_Iic hp₁_cl.1) (closure_diagSet_le_of_lt hff.2.2.2.1 (closure_mono
        hIoo_sub (closure_Ioo (by linarith : x₀ - h - h ≠ x₀ - h + h) ▸ ⟨by linarith,
        by linarith⟩)) hp₁_cl.2)
      rw [abs_lt] at hp₀_lt; exact Or.inr <| mem_iUnion.mpr ⟨ω, mem_iUnion.mpr ⟨ω', hx_tube, hff,
        fun c hc ↦ by linarith [hcL c hc], fun c hc ↦ by linarith [hcR c hc]⟩⟩
  · rintro x (hx | hx); exacts [(mem_iUnion.mp hx).choose_spec.1.1,
      (mem_iUnion.mp (mem_iUnion.mp hx).choose_spec).choose_spec.1]
theorem MRegion_disjoint {V : Type*} [Fintype V] {y : V → ℝ} {δ ε : ℝ} (hδ : 0 < δ) {ω ω' : V →
    AugLabel} (hne : ω ≠ ω') : Disjoint (MRegion y δ ε ω) (MRegion y δ ε ω') :=
    (thetaRegion_disjoint hδ hne).mono (fun _ hx ↦ hx.1.2) (fun _ hx ↦ hx.1.2)
theorem MRegion_disjoint_LRegion {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) {y : V → ℝ} {α
    β δ ε : ℝ} (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤ epsilonZero y α
    β δ) (ω₁ ω ω' : V → AugLabel) : Disjoint (MRegion y δ ε ω₁) (LRegion y δ ε ω ω') :=
    Set.disjoint_left.mpr fun x hxM hxL ↦ by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hm := ((mem_MRegion_iff_mem_consensusTube_and_sampleMean hε0).mp hxM).2
  rcases (LRegion_subset_and_coord_bounds hV2 hδ hgen hε0 hε hxL.2.1).1 hxL with hx1 | hx2
  exacts [(hxL.2.2.1 _ (eq_of_mem_thetaRegion hδ hxM.1.2 hx1.2 ▸ hm)).false,
    (hxL.2.2.2 _ (eq_of_mem_thetaRegion hδ hxM.1.2 hx2.2 ▸ hm)).false]
/-- Distinct transition layers `LRegion` have `sampleMean` values separated by `2 * cTildeVal`. -/
theorem two_mul_cTildeVal_lt_abs_sampleMean_sub_of_mem_ne_LRegion {V : Type*} [Fintype V] (hV2 : 2
    ≤ Fintype.card V) {y : V → ℝ} {α β δ ε : ℝ} (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 :
    0 < ε) (hε : ε ≤ epsilonZero y α β δ) {ω₁ ω₁' ω₂ ω₂' : V → AugLabel} (hne : (ω₁, ω₁') ≠ (ω₂,
    ω₂')) {x₁ x₂ : V → ℝ} (hx₁ : x₁ ∈ LRegion y δ ε ω₁ ω₁') (hx₂ : x₂ ∈ LRegion y δ ε ω₂ ω₂') : 2
    * cTildeVal y α β δ < |sampleMean x₁ - sampleMean x₂| := by
  have hh_lt : tubeFactor V * ε < ε := mul_lt_of_lt_one_left hε0 (tubeFactor_lt_one hV2)
  have hε_le : ε ≤ cTildeVal y α β δ / 2 := hε.trans (min_le_left _ _)
  have hc_le := four_mul_cTildeVal_le_criticalGap y α β δ
  obtain ⟨p₁, _, _, _, hL₁, hR₁, _, _, hIoo₁, _⟩ := LRegion_threshold_bounds hV2 hδ hgen hε0 hε
    hx₁.2.1; obtain ⟨p₂, _, _, _, hL₂, hR₂, _, _, hIoo₂, _⟩ := LRegion_threshold_bounds hV2 hδ
    hgen hε0 hε hx₂.2.1
  have hp_ne : p₁ ≠ p₂ := fun hp_eq ↦ hne <| Prod.ext (eq_of_mem_thetaRegion hδ hL₁.1.2
    (hp_eq ▸ hL₂.1.2)) (eq_of_mem_thetaRegion hδ hR₁.1.2 (hp_eq ▸ hR₂.1.2))
  have hgap := criticalGap_le_abs_sub y δ hp_ne
  obtain ⟨hm1L, hm1R⟩ := hIoo₁ x₁ hx₁; obtain ⟨hm2L, hm2R⟩ := hIoo₂ x₂ hx₂
  rcases le_total (criticalThreshold y δ p₁) (criticalThreshold y δ p₂) with hle | hle
  · rw [abs_of_nonpos (by linarith)] at hgap; rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)] at hgap; rw [abs_of_pos (by linarith)]; linarith
theorem LRegion_disjoint {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) {y : V → ℝ} {α β δ ε :
    ℝ} (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤ epsilonZero y α β δ)
    {ω₁ ω₁' ω₂ ω₂' : V → AugLabel} (hne : (ω₁, ω₁') ≠ (ω₂, ω₂')) : Disjoint (LRegion y δ ε ω₁ ω₁')
    (LRegion y δ ε ω₂ ω₂') := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
  have := two_mul_cTildeVal_lt_abs_sampleMean_sub_of_mem_ne_LRegion hV2 hδ hgen hε0 hε hne hx₁ hx₂
  rw [sub_self, abs_zero] at this; linarith [cTildeVal_pos hδ hgen]
theorem thetaTubeRegion_subset_MRegion_union_LRegion {V : Type*} [Fintype V] (hV2 : 2 ≤
    Fintype.card V) {y : V → ℝ} {α β δ ε : ℝ} (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0
    < ε) (hε : ε ≤ epsilonZero y α β δ) (ω : V → AugLabel) : thetaTubeRegion y δ ε ω ⊆ MRegion y δ
    ε ω ∪ (⋃ ω', LRegion y δ ε ω ω') ∪ (⋃ ωp, LRegion y δ ε ωp ω) := fun x ⟨hx_tube, hx_reg⟩ ↦ by
  rw [consensusTube_eq_iUnion_MRegion_union_LRegion hV2 hδ hgen hε0 hε] at hx_tube
  rcases hx_tube with hxM | hxL
  · obtain ⟨ν, hxν⟩ := mem_iUnion.mp hxM
    exact Or.inl (Or.inl (eq_of_mem_thetaRegion hδ hxν.1.2 hx_reg ▸ hxν))
  · obtain ⟨ν, h1⟩ := mem_iUnion.mp hxL; obtain ⟨ν', h2⟩ := mem_iUnion.mp h1
    rcases (LRegion_subset_and_coord_bounds hV2 hδ hgen hε0 hε h2.2.1).1 h2 with hν | hν'
    exacts [Or.inl (Or.inr (mem_iUnion.mpr ⟨ν', eq_of_mem_thetaRegion hδ hν.2 hx_reg ▸ h2⟩)),
      Or.inr (mem_iUnion.mpr ⟨ν, eq_of_mem_thetaRegion hδ hν'.2 hx_reg ▸ h2⟩)]
theorem thetaTubeRegion_eq_empty_of_not_inGamma {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V)
    {y : V → ℝ} {α β δ ε : ℝ} (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤
    epsilonZero y α β δ) {ω : V → AugLabel} (hnot : ¬inGamma y δ ω) : thetaTubeRegion y δ ε ω = ∅
    := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega); refine Set.eq_empty_of_forall_notMem
    fun x hx ↦ ?_; rcases thetaTubeRegion_subset_MRegion_union_LRegion hV2 hδ hgen hε0 hε ω hx
    with (hxM | hxR) | hxL
  exacts [hnot ⟨sampleMean x, ((mem_MRegion_iff_mem_consensusTube_and_sampleMean hε0).mp
    hxM).2.1.2⟩, hnot (mem_iUnion.mp hxR).choose_spec.2.1.1,
    hnot (mem_iUnion.mp hxL).choose_spec.2.1.2.1]
private lemma Icc_subset_MDiagSet_of_forall_dist {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card
    V) {y : V → ℝ} {α β δ ε x₀ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ epsilonZero y α β δ) {ω : V →
    AugLabel} (hx₀ : x₀ ∈ diagSet y δ ω) (hdist : ∀ p : V × Bool, 2 * cTildeVal y α β δ ≤ |x₀ -
    criticalThreshold y δ p|) : Set.Icc (x₀ - cTildeVal y α β δ) (x₀ + cTildeVal y α β δ) ⊆
    MDiagSet y δ ε ω := fun _ ⟨_, _⟩ ↦
  coordInMDiag_of_coordInRegion_dist hV2 hε0 (r := cTildeVal y α β δ)
    (abs_le.mpr ⟨by linarith, by linarith⟩) hx₀ fun p ↦ by
      linarith [hdist p, mul_lt_of_lt_one_left hε0 (tubeFactor_lt_one hV2),
        hε.trans (min_le_left (cTildeVal y α β δ / 2) (δ / 4))]
theorem Icc_thetaHat_subset_MDiagSet {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) {y : V →
    ℝ} {α β δ ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ epsilonZero y α β δ) {ω₀ ω : V → AugLabel} (hmem :
    thetaHat y (augToScaleVec α β ω₀) ∈ diagSet y δ ω) : Set.Icc (thetaHat y (augToScaleVec α β
    ω₀) - cTildeVal y α β δ) (thetaHat y (augToScaleVec α β ω₀) + cTildeVal y α β δ) ⊆ MDiagSet y
    δ ε ω := have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  Icc_subset_MDiagSet_of_forall_dist hV2 hε0 hε hmem fun p ↦
    (two_mul_cTildeVal_le_targetThresholdDist y α β δ).trans
      (targetThresholdDist_le_thetaHat y α β δ ω₀ p)
theorem constVec_thetaHat_mem_MRegion_iff {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) {y :
    V → ℝ} {α β δ ε : ℝ} (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤
    epsilonZero y α β δ) (ω₀ ω : V → AugLabel) : constVec (thetaHat y (augToScaleVec α β ω₀)) ∈
    MRegion y δ ε ω ↔ constVec (thetaHat y (augToScaleVec α β ω₀)) ∈ thetaRegion y δ ω :=
  ⟨fun h ↦ h.1.2, fun h ↦ Icc_thetaHat_subset_MDiagSet hV2 hε0 hε h
    ⟨by linarith [cTildeVal_pos hδ hgen], by linarith [cTildeVal_pos hδ hgen]⟩⟩
/-- Every point of `frontier (MDiagSet y δ ε ω)` is `≥ cTildeVal` from `{θ̂(ω₀), y_i}`. -/
theorem dist_frontier_MDiagSet_ge_cTildeVal {V : Type*} [Fintype V] (hV2 : 2 ≤ Fintype.card V) {y
    : V → ℝ} {α β δ ε : ℝ} (hδ : 0 < δ) (_hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤
    epsilonZero y α β δ) (ω : V → AugLabel) {b : ℝ} (hb : b ∈ frontier (MDiagSet y δ ε ω)) (ω₀ : V
    → AugLabel) (i : V) : cTildeVal y α β δ ≤ |thetaHat y (augToScaleVec α β ω₀) - b| ∧ cTildeVal
    y α β δ ≤ |y i - b| := by
  have : Nonempty V := ⟨i⟩; set cT := cTildeVal y α β δ
  have hpt (x₀ : ℝ) (hd : ∀ p : V × Bool, 2 * cT ≤ |x₀ - criticalThreshold y δ p|) :
      cT ≤ |x₀ - b| := by
    by_contra hlt; push Not at hlt; rw [abs_lt] at hlt; let ν := augClassify y δ (constVec x₀)
    have hIoo : Set.Ioo (x₀ - cT) (x₀ + cT) ⊆ MDiagSet y δ ε ν := Set.Ioo_subset_Icc_self.trans
      (Icc_subset_MDiagSet_of_forall_dist hV2 hε0 hε (mem_thetaRegion_augClassify _ _ _) hd)
    have hb_in : b ∈ Set.Ioo (x₀ - cT) (x₀ + cT) := ⟨by linarith, by linarith⟩
    exact if heq : ω = ν then hb.2 (heq ▸ mem_interior.mpr ⟨_, hIoo, isOpen_Ioo, hb_in⟩) else
      let ⟨_, hw1, hw2⟩ := mem_closure_iff.mp hb.1 _ isOpen_Ioo hb_in
      Set.disjoint_left.mp (MRegion_disjoint hδ heq) hw2 (hIoo hw1)
  have hc_le := two_mul_cTildeVal_le_targetThresholdDist y α β δ
  exact ⟨hpt _ fun p ↦ hc_le.trans (targetThresholdDist_le_thetaHat y α β δ ω₀ p),
    hpt _ fun p ↦ hc_le.trans (targetThresholdDist_le_obs y α β δ i p)⟩
/-- Any `ω` with `constVec (θ̂(ω)) ∈ thetaRegion y δ ω` yields a local maximum of `L_N`. -/
theorem thetaHat_mem_mlLocalMaxSet_of_mem_thetaRegion {V : Type*} [Fintype V] [Nonempty V] {y : V
    → ℝ} {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1) (hgen : IsGenericData
    y α β (thresholdDelta α β p)) {ω : V → AugLabel} (hmem : constVec (thetaHat y (augToScaleVec α
    β ω)) ∈ thetaRegion y (thresholdDelta α β p) ω) : thetaHat y (augToScaleVec α β ω) ∈
    mlLocalMaxSet y α β p := by
  refine mem_mlLocalMaxSet_of_stationary_nonboundary y hα hαβ hp0 hp1 ?_ fun i ↦ ?_
  · rw [mem_stationaryThetaSet_iff_fixed y hαβ,
      omegaHat_eq_augToScaleVec_of_mem_thetaRegion y α β _ _ hmem]
  · rw [abs_sub_comm]; exact hgen.thetaHat_dist_ne ω i

/-! ### 5. Parallel mean motion and asymptotic invariance -/
/-- Effective step coefficient `c^{(t)} = (N⁻¹ ∑_i ω̂_i^{(t) -2}) / ν̄^{(t+1)}`. -/
noncomputable def parallelStepCoeff {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ) (y : V
    → ℝ) (α β δ : ℝ) (t : ℕ) : ℝ := sampleMean (fun i ↦ 1 / omegaHatSeq P γ y α β δ t i ^ 2) /
    sampleMean (nuSeq P γ y α β δ (t + 1))
theorem parallelStepCoeff_def {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ) (y : V → ℝ)
    (α β δ : ℝ) (t : ℕ) : parallelStepCoeff P γ y α β δ t = sampleMean (fun i ↦ 1 / omegaHatSeq P
    γ y α β δ t i ^ 2) / sampleMean (nuSeq P γ y α β δ (t + 1)) := by rfl
/-- Parallel mean dynamics along `Λ` with universal `o(γ^{(t)})` remainder. -/
theorem parallel_mean_step {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {P : Matrix V V ℝ}
    (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm) (hPrim : P.IsPrimitive) {γ : ℕ → ℝ}
    (hγ : IsAdmissibleStepSize γ) (y : V → ℝ) {α β δ : ℝ} (hα : 0 < α) (hαβ : α < β) : ∃ (rSeq : ℕ
    → ℝ) (T_c : ℕ), rSeq =o[atTop] γ ∧ (∀ t : ℕ, α ^ 2 / β ^ 2 ≤ parallelStepCoeff P γ y α β δ t)
    ∧ (∀ t ≥ T_c, parallelStepCoeff P γ y α β δ t ≤ 2 * (β ^ 2 / α ^ 2)) ∧ ∀ (t : ℕ) (ω : V →
    AugLabel), 1 ≤ t → thetaHatSeq P γ y α β δ t ∈ thetaRegion y δ ω → parallelStepCoeff P γ y α β
    δ t = sampleMean (fun i ↦ 1 / (augToScaleVec α β ω i) ^ 2) / sampleMean (nuSeq P γ y α β δ
    (t + 1)) ∧ sampleMean (thetaHatSeq P γ y α β δ (t + 1)) = sampleMean (thetaHatSeq P γ y α β δ t)
    + parallelStepCoeff P γ y α β δ t * γ t * (thetaHat y (augToScaleVec α β ω) - sampleMean
    (thetaHatSeq P γ y α β δ t)) + rSeq t := by
  have hβ : 0 < β := hα.trans hαβ; let νs := nuSeq P γ y α β δ; let μs := muSeq P γ y α β δ
  let ωs := omegaHatSeq P γ y α β δ; let cs := parallelStepCoeff P γ y α β δ
  let R t := sampleMean (μs t) / sampleMean (νs t)
  let e t := sampleMean (thetaHatSeq P γ y α β δ t) - R t
  have he := sampleMean_thetaHatSeq_isLittleO hPs hPsym hPrim hγ y hα hαβ δ
  let rSeq t := e (t + 1) - e t + cs t * γ t * e t; have hle_sq : β⁻¹ ^ 2 ≤ α⁻¹ ^ 2 :=
    sq_le_sq' (by linarith [inv_pos.mpr hα, inv_pos.mpr hβ]) ((inv_le_inv₀ hβ hα).mpr hαβ.le)
  have hmean {f g : V → ℝ} (h : ∀ i, f i ≤ g i) : sampleMean f ≤ sampleMean g := by
    rw [sampleMean_apply, sampleMean_apply]; gcongr; exact h ‹_›
  have hω_bd (t i) : β⁻¹ ^ 2 ≤ 1 / ωs t i ^ 2 ∧ 1 / ωs t i ^ 2 ≤ α⁻¹ ^ 2 := by
    rcases omegaHatSeq_mem P γ y α β δ t i with h | h <;> (dsimp only [ωs]; rw [h, one_div,
      ← inv_pow]); exacts [⟨hle_sq, le_rfl⟩, ⟨le_rfl, hle_sq⟩]
  have hν_pos (t : ℕ) : 0 < sampleMean (νs (t + 1)) := (lt_min (mul_pos (hγ.pos 0)
    (sq_pos_of_pos (inv_pos.mpr hα))) (sq_pos_of_pos (inv_pos.mpr hβ))).trans_le
    (sampleMean_nuSeq_ge_min_pos hPs hγ.mem_Ioo y hα hαβ δ t)
  have hc_ge (t : ℕ) : α ^ 2 / β ^ 2 ≤ cs t := by
    have hg := (sampleMean_const (ι := V) (β⁻¹ ^ 2)).symm.trans_le (hmean fun i ↦ (hω_bd t i).1)
    exact (show α ^ 2 / β ^ 2 = β⁻¹ ^ 2 / α⁻¹ ^ 2 by field_simp) ▸ div_le_div₀
      ((sq_nonneg _).trans hg) hg (hν_pos t) ((hmean (nuSeq_le_inv_sq hPs hγ.mem_Ioo y hα
      hαβ δ (t + 1))).trans_eq (sampleMean_const (ι := V) _))
  obtain ⟨T_c, hTc⟩ := eventually_atTop.mp (eventually_half_inv_sq_le_sampleMean_nuSeq hPs hPsym hγ
    y hα hαβ δ); have hc_le (t : ℕ) (ht : T_c ≤ t) : cs t ≤ 2 * (β ^ 2 / α ^ 2) := (show 2 *
    (β ^ 2 / α ^ 2) = α⁻¹ ^ 2 / (β⁻¹ ^ 2 / 2) by field_simp) ▸ div_le_div₀ (sq_nonneg α⁻¹)
    ((hmean fun i ↦ (hω_bd t i).2).trans_eq (sampleMean_const (ι := V) (α⁻¹ ^ 2)))
    (half_pos (sq_pos_of_pos (inv_pos.mpr hβ))) (hTc (t + 1) (by omega))
  have hγ_O : (fun t ↦ γ (t + 1)) =O[atTop] γ := IsBigO.of_bound 2 <|
    (hγ.tendsto_ratio.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun t ht ↦ by
      simpa [Real.norm_of_nonneg (hγ.pos _).le] using (div_le_iff₀ (hγ.pos t)).mp ht
  have hcγ_zero : Tendsto (fun t ↦ cs t * γ t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ <| by
      simpa [mul_zero] using Filter.Tendsto.const_mul (2 * (β ^ 2 / α ^ 2)) hγ.tendsto_zero
    filter_upwards [eventually_ge_atTop T_c] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (le_trans (by positivity) (hc_ge t)) (hγ.pos t).le)]
    exact mul_le_mul_of_nonneg_right (hc_le t ht) (hγ.pos t).le
  refine ⟨rSeq, T_c, (((he.comp_tendsto (tendsto_add_atTop_nat 1)).trans_isBigO hγ_O).sub
    he).add (by simpa only [one_mul] using ((isLittleO_one_iff ℝ).mpr hcγ_zero).mul he), hc_ge,
    hc_le, fun t ω ht1 hmem ↦ ?_⟩; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hω_eq := omegaHatSeq_eq_augToScaleVec_of_mem_thetaRegion P γ y α β δ s hmem
  have htheta_eq : sampleMean (fun i ↦ y i / (augToScaleVec α β ω i) ^ 2) =
      sampleMean (fun i ↦ 1 / (augToScaleVec α β ω i) ^ 2) * thetaHat y (augToScaleVec α β ω) := by
    have hden : ∑ j : V, 1 / augToScaleVec α β ω j ^ 2 ≠ 0 := (Finset.sum_pos (fun j _ ↦
      one_div_pos.mpr (sq_pos_of_pos (augToScaleVec_pos hα hαβ ω j))) Finset.univ_nonempty).ne'
    rw [thetaHat_def, sampleMean_apply, sampleMean_apply]
    field_simp [hden, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  have hR_step : R (s + 2) = R (s + 1) + cs (s + 1) * γ (s + 1) *
      (thetaHat y (augToScaleVec α β ω) - R (s + 1)) := by
    dsimp only [R, cs, μs, νs]
    rw [parallelStepCoeff_def]
    have hμ2 := sampleMean_muSeq_succ hPs hPsym γ y α β δ (s + 1) (P := P)
    have hν2 := sampleMean_nuSeq_succ hPs hPsym γ y α β δ (s + 1) (P := P)
    rw [hω_eq] at hμ2 hν2
    have hn1 : sampleMean (nuSeq P γ y α β δ (s + 1)) ≠ 0 := (hν_pos s).ne'
    have hden' : (1 - γ (s + 1)) * sampleMean (nuSeq P γ y α β δ (s + 1)) +
        γ (s + 1) * sampleMean (fun i ↦ 1 / augToScaleVec α β ω i ^ 2) ≠ 0 :=
      hν2 ▸ (hν_pos (s + 1)).ne'
    rw [show s + 2 = (s + 1) + 1 from rfl, hμ2, hν2, htheta_eq, hω_eq]
    generalize sampleMean (muSeq P γ y α β δ (s + 1)) = m1 at *
    generalize sampleMean (nuSeq P γ y α β δ (s + 1)) = n1 at *
    generalize sampleMean (fun i ↦ 1 / augToScaleVec α β ω i ^ 2) = s2 at *
    field_simp [hn1, hden']; ring
  refine ⟨by simp only [parallelStepCoeff_def, hω_eq], ?_⟩
  dsimp only [rSeq, e, cs] at *; rw [hR_step]; ring
/-- Single-step variation of `sampleMean (thetaHatSeq ... t)` is `O(γ^{(t)})`. -/
theorem sampleMean_thetaHatSeq_succ_sub_isBigO {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm) (hPrim :
    P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (y : V → ℝ) {α β δ : ℝ} (hα : 0 < α)
    (hαβ : α < β) : (fun t : ℕ ↦ sampleMean (thetaHatSeq P γ y α β δ (t + 1)) - sampleMean
    (thetaHatSeq P γ y α β δ t)) =O[atTop] γ := by
  let xs := thetaHatSeq P γ y α β δ; let μs := muSeq P γ y α β δ; let νs := nuSeq P γ y α β δ
  obtain ⟨rSeq, T_c, hr_o, hc_ge, hc_le, hstep⟩ := parallel_mean_step (δ := δ) hPs hPsym hPrim
    hγ y hα hαβ; set Y := Finset.univ.sup' Finset.univ_nonempty fun j ↦ |y j|
  have hY j : |y j| ≤ Y := Finset.le_sup' (fun k ↦ |y k|) (Finset.mem_univ j)
  have hθ_bd (ω : V → AugLabel) : |thetaHat y (augToScaleVec α β ω)| ≤ Y := by
    obtain ⟨hl, hu⟩ := thetaHat_mem_range y (fun j ↦ (augToScaleVec_pos hα hαβ ω j).ne')
    exact abs_le.mpr ⟨(Finset.le_inf' _ _ fun j _ ↦ by linarith [abs_le.mp (hY j)]).trans hl,
      hu.trans (Finset.sup'_le _ _ fun j _ ↦ (abs_le.mp (hY j)).2)⟩
  have he0 := (sampleMean_thetaHatSeq_isLittleO hPs hPsym hPrim hγ y hα hαβ δ).trans_tendsto
    hγ.tendsto_zero; set C_R := Y * α⁻¹ ^ 2 / (β⁻¹ ^ 2 / 2)
  have hmean_ev : ∀ᶠ t : ℕ in atTop, |sampleMean (xs t)| ≤ C_R + 1 := by
    filter_upwards [eventually_half_inv_sq_le_sampleMean_nuSeq hPs hPsym hγ y hα hαβ δ,
      he0.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with t hνt het
    have hc : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcν : 0 < β⁻¹ ^ 2 / 2 := half_pos (sq_pos_of_pos (inv_pos.mpr (hα.trans hαβ)))
    have hμ : |sampleMean (μs t)| ≤ Y * α⁻¹ ^ 2 := by
      rw [sampleMean_apply, abs_div, abs_of_pos hc, div_le_iff₀ hc]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
        abs_muSeq_le hPs hγ.mem_Ioo y hα hαβ δ t i).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hR : |sampleMean (μs t) / sampleMean (νs t)| ≤ C_R := (abs_div _ _).trans_le <|
      (abs_of_pos (hcν.trans_le hνt)).symm ▸ div_le_div₀ ((abs_nonneg _).trans hμ) hμ hcν hνt
    rw [dist_zero_right, Real.norm_eq_abs] at het
    linarith [abs_sub_abs_le_abs_sub (sampleMean (xs t)) (sampleMean (μs t) / sampleMean (νs t))]
  have hmain_O : (fun t : ℕ ↦ sampleMean (xs (t + 1)) - sampleMean (xs t) - rSeq t) =O[atTop] γ :=
    IsBigO.of_bound (2 * (β ^ 2 / α ^ 2) * (Y + (C_R + 1))) <| by
    filter_upwards [eventually_ge_atTop (max 1 T_c), hmean_ev] with t ht hmt
    let ω := augClassify y δ (xs t); set ct := parallelStepCoeff P γ y α β δ t
    rw [show sampleMean (xs (t + 1)) - sampleMean (xs t) - rSeq t = ct * γ t *
        (thetaHat y (augToScaleVec α β ω) - sampleMean (xs t)) by linarith [(hstep t ω
          ((le_max_left _ _).trans ht) (mem_thetaRegion_augClassify _ _ _)).2], Real.norm_eq_abs,
      Real.norm_of_nonneg (hγ.pos t).le, abs_mul, abs_mul,
      abs_of_nonneg ((by positivity : 0 ≤ α ^ 2 / β ^ 2).trans (hc_ge t)), abs_of_pos (hγ.pos t)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (hc_le t ((le_max_right _ _).trans ht))
      (hγ.pos t).le) ((abs_sub _ _).trans (add_le_add (hθ_bd ω) hmt)) (abs_nonneg _)
      (mul_nonneg (by positivity) (hγ.pos t).le)).trans_eq (by ring)
  simpa [sub_add_cancel] using hmain_O.add hr_o.isBigO
theorem tendsto_sampleMean_thetaHatSeq_succ_sub_zero {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (y : V → ℝ) {α β δ : ℝ} (hα
    : 0 < α) (hαβ : α < β) : Tendsto (fun t : ℕ ↦ sampleMean (thetaHatSeq P γ y α β δ (t + 1)) -
    sampleMean (thetaHatSeq P γ y α β δ t)) atTop (𝓝 0) :=
  (sampleMean_thetaHatSeq_succ_sub_isBigO hPs hPsym hPrim hγ y hα hαβ).trans_tendsto hγ.tendsto_zero
/-- Asymptotic positive invariance of `MRegion y δ ε ω` when `constVec (θ̂(ω)) ∈ thetaRegion`. -/
theorem eventually_invariant_MRegion {V : Type*} [Fintype V] [DecidableEq V] (hV2 : 2 ≤
    Fintype.card V) {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {y : V → ℝ} {α β δ ε : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤
    epsilonZero y α β δ) {ω : V → AugLabel} (hθ : constVec (thetaHat y (augToScaleVec α β ω)) ∈
    thetaRegion y δ ω) : ∃ t' : ℕ, ∀ t ≥ t', thetaHatSeq P γ y α β δ t ∈ MRegion y δ ε ω →
    thetaHatSeq P γ y α β δ (t + 1) ∈ MRegion y δ ε ω := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega); have hβ : 0 < β := hα.trans hαβ
  let xs := thetaHatSeq P γ y α β δ; let θ := thetaHat y (augToScaleVec α β ω)
  obtain ⟨rSeq, T_c, hr_o, hc_ge, hc_le, hstep⟩ := parallel_mean_step (δ := δ) hPs hPsym hPrim
    hγ y hα hαβ; set cT := cTildeVal y α β δ; have hcT : 0 < cT := cTildeVal_pos hδ hgen
  have htend_c : Tendsto (fun t ↦ ‖WithLp.toLp 2 (centerVec (xs t))‖) atTop (𝓝 0) :=
    (tendsto_norm_consensusProjMatrix_thetaHatSeq hPs hPsym hPrim hγ y hα hαβ δ).congr fun t ↦ by
      rw [consensusProjMatrix_mulVec_eq_centerVec]
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp <| (htend_c.eventually (gt_mem_nhds hε0)).and <|
    (eventually_ge_atTop (max 1 T_c)).and <| (hγ.tendsto_zero.eventually (gt_mem_nhds
      (by positivity : 0 < (4 * (β ^ 2 / α ^ 2))⁻¹))).and
      (hr_o.bound (by positivity : 0 < (α ^ 2 / β ^ 2) * (cT / 2)))
  refine ⟨t₁, fun t ht hxM ↦ ?_⟩; obtain ⟨_, ht_ge, hγ_lt, hr_le⟩ := ht₁ t ht
  have hst := (hstep t ω ((le_max_left _ _).trans ht_ge) hxM.1.2).2
  rw [mem_MRegion_iff_mem_consensusTube_and_sampleMean hε0] at hxM ⊢
  set ct := parallelStepCoeff P γ y α β δ t
  have hct : 0 < ct := (div_pos (sq_pos_of_pos hα) (sq_pos_of_pos hβ)).trans_le (hc_ge t)
  have hctγ : 0 < ct * γ t := mul_pos hct (hγ.pos t)
  have hctγ_le : ct * γ t ≤ 1 := (mul_le_mul (hc_le t ((le_max_right _ _).trans ht_ge))
    hγ_lt.le (hγ.pos t).le (by positivity)).trans (by field_simp; norm_num)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (hγ.pos t).le] at hr_le
  have habs : |rSeq t / (ct * γ t)| ≤ cT / 2 := (abs_div _ _).trans_le <| (abs_of_pos hctγ).symm ▸
    (div_le_iff₀ hctγ).mpr (hr_le.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hc_ge t) (half_pos hcT).le) (hγ.pos t).le).trans_eq (by ring))
  rw [abs_le] at habs; exact ⟨(ht₁ (t + 1) (by omega)).1, (show sampleMean (xs (t + 1)) =
    (1 - ct * γ t) • sampleMean (xs t) + (ct * γ t) • (θ + rSeq t / (ct * γ t)) by
      rw [hst]; simp only [xs, θ, smul_eq_mul]; field_simp [hct.ne', (hγ.pos t).ne']; ring) ▸
    convex_MDiagSet y δ ε ω hxM.2 (Icc_thetaHat_subset_MDiagSet hV2 hε0 hε hθ
      ⟨by linarith, by linarith⟩) (by linarith) hctγ.le (by ring)⟩
/-! ### 6. Convexity lemma (`thetaHat_gt_diagSet_of_isFutureFollower`) and asymptotic exit -/
/-- If `IsFutureFollower y δ ω ω'` and `θ̂(ω) > diagSet y δ ω`, `θ̂(ω') > diagSet y δ ω`. -/
theorem thetaHat_gt_diagSet_of_isFutureFollower {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hδ : 0 < δ) {ω ω' : V → AugLabel} (hff : IsFutureFollower y δ ω
    ω') (hgt : ∀ c ∈ diagSet y δ ω, c < thetaHat y (augToScaleVec α β ω)) : ∀ c ∈ diagSet y δ ω, c
    < thetaHat y (augToScaleVec α β ω') := by
  classical
  obtain ⟨i₀, ⟨_, hag, hcases⟩, _⟩ := isFutureFollower_coord_cases hδ hff
  have : Nonempty V := ⟨i₀⟩; let S (ν) := ∑ j : V, 1 / (augToScaleVec α β ν j) ^ 2
  have hS_pos (ν) : 0 < S ν := Finset.sum_pos (fun j _ ↦
    one_div_pos.mpr (sq_pos_of_pos (augToScaleVec_pos hα hαβ ν j))) Finset.univ_nonempty
  have her (f : V → ℝ → ℝ) : (∑ j, f j (augToScaleVec α β ω j)) - f i₀ (augToScaleVec α β ω i₀) =
      (∑ j, f j (augToScaleVec α β ω' j)) - f i₀ (augToScaleVec α β ω' i₀) := by
    simp_rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_sub_cancel_left]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hag j (Finset.ne_of_mem_erase hj)]
  have hS_er := her (fun _ s ↦ 1 / s ^ 2); have hS_mul := her (fun j s ↦ y j / s ^ 2)
  let θ (ν) := thetaHat y (augToScaleVec α β ν)
  have hN (ν) : (∑ j : V, y j / (augToScaleVec α β ν j) ^ 2) = S ν * θ ν := by
    dsimp only [θ]; rw [thetaHat_def, mul_div_cancel₀ _ (hS_pos ν).ne']
  rw [hN ω, hN ω'] at hS_mul; set Δ := 1 / α ^ 2 - 1 / β ^ 2
  have hΔ : 0 < Δ := sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos hα) (by nlinarith))
  rcases hcases with ⟨hω0, hω'0, hpL, _⟩ | ⟨hω0, hω'0, _⟩
  · have hy_le : y i₀ + δ ≤ θ ω := closure_minimal (fun c hc ↦ (hgt c hc).le) isClosed_Iic hpL
    rw [augToScaleVec_apply, augToScaleVec_apply, hω0, hω'0, AugLabel.toScale_alpha,
      AugLabel.toScale_betaPlus] at hS_er hS_mul
    have hpos : 0 < S ω' * (θ ω' - θ ω) := (show S ω' * (θ ω' - θ ω) = Δ * (θ ω - y i₀) by
      dsimp only [Δ]; linear_combination -hS_mul + θ ω * hS_er) ▸ mul_pos hΔ (by linarith)
    exact fun c hc ↦ (hgt c hc).trans (by linarith [pos_of_mul_pos_right hpos (hS_pos ω').le])
  · intro c hc; have hc_lt : c < y i₀ := by
      have hci := hc i₀; rw [constVec_apply, hω0, coordInRegion_betaMinus] at hci; linarith
    rw [augToScaleVec_apply, augToScaleVec_apply, hω0, hω'0, AugLabel.toScale_betaMinus,
      AugLabel.toScale_alpha] at hS_er hS_mul
    have hpos : 0 < S ω' * (θ ω' - c) := (show S ω' * (θ ω' - c) = S ω * (θ ω - c) +
        Δ * (y i₀ - c) by dsimp only [Δ]; linear_combination -hS_mul + c * hS_er) ▸
      add_pos (mul_pos (hS_pos ω) (sub_pos.mpr (hgt c hc))) (mul_pos hΔ (sub_pos.mpr hc_lt))
    linarith [pos_of_mul_pos_right hpos (hS_pos ω').le]
/-- If `IsFutureFollower y δ ω ω'` and `θ̂(ω') < diagSet y δ ω'`, `θ̂(ω) < diagSet y δ ω'`. -/
theorem thetaHat_lt_diagSet_of_isFutureFollower {V : Type*} [Fintype V] {y : V → ℝ} {α β δ : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hδ : 0 < δ) {ω ω' : V → AugLabel} (hff : IsFutureFollower y δ ω
    ω') (hlt : ∀ c ∈ diagSet y δ ω', thetaHat y (augToScaleVec α β ω') < c) : ∀ c ∈ diagSet y δ
    ω', thetaHat y (augToScaleVec α β ω) < c := fun c hc ↦ by
  have h := thetaHat_gt_diagSet_of_isFutureFollower hα hαβ hδ
    ((isFutureFollower_neg_iff y δ ω ω').mpr hff) (fun u hu ↦ by
      rw [diagSet_neg_eq, mem_preimage] at hu; rw [thetaHat_neg, augToScaleVec_comp_flip]
      linarith [hlt (-u) hu]) (-c) (by rwa [diagSet_neg_eq, mem_preimage, neg_neg])
  rw [thetaHat_neg, augToScaleVec_comp_flip] at h; linarith
private lemma thetaHatSeq_neg {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ) (y : V → ℝ)
    (α β δ : ℝ) (t : ℕ) : thetaHatSeq P γ (-y) α β δ t = -thetaHatSeq P γ y α β δ t := by
  have hia (s) : muSeq P γ (-y) α β δ s = -muSeq P γ y α β δ s ∧ nuSeq P γ (-y) α β δ s =
      nuSeq P γ y α β δ s ∧ omegaHatSeq P γ (-y) α β δ s = omegaHatSeq P γ y α β δ s :=
    Nat.rec ⟨by ext; simp, by rw [nuSeq_zero, nuSeq_zero], by ext; simp⟩ (fun s ⟨hμ, hν, hω⟩ ↦ by
      have hμ' : muSeq P γ (-y) α β δ (s + 1) = -muSeq P γ y α β δ (s + 1) := by
        rw [muSeq_succ, muSeq_succ, hμ, hω, Matrix.mulVec_neg]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, neg_div]; ring
      exact ⟨hμ', by rw [nuSeq_succ, nuSeq_succ, hν, hω], funext fun i ↦ by
        simp only [omegaHatSeq_succ, thetaHatSeq_def, hμ', nuSeq_succ, hν, hω,
          Pi.neg_apply, neg_div, neg_sub_neg, abs_sub_comm]⟩) s
  obtain ⟨hμ, hν, _⟩ := hia t; ext i; simp only [thetaHatSeq_def, Pi.neg_apply, hμ, hν, neg_div]
/-- Rightward exit from `MRegion y δ ε ω` and `LRegion y δ ε ω ω'` if `θ̂(ω) > diagSet y δ ω`. -/
theorem eventually_notMem_MRegion_and_LRegion_right {V : Type*} [Fintype V] [DecidableEq V] (hV2 :
    2 ≤ Fintype.card V) {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {y : V → ℝ} {α β δ ε : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤
    epsilonZero y α β δ) {ω : V → AugLabel} (hω : inGamma y δ ω) (hgt : ∀ c ∈ diagSet y δ ω, c <
    thetaHat y (augToScaleVec α β ω)) : ∃ t'' : ℕ, ∀ t > t'', thetaHatSeq P γ y α β δ t ∉ MRegion
    y δ ε ω ∧ ∀ ω' : V → AugLabel, thetaHatSeq P γ y α β δ t ∉ LRegion y δ ε ω ω' := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega); have hβ : 0 < β := hα.trans hαβ
  let θ (ν) := thetaHat y (augToScaleVec α β ν); obtain ⟨ωp, hff⟩ :=
    exists_isFutureFollower_of_bddAbove hδ hgen hω ⟨θ ω, fun c hc ↦ (hgt c hc).le⟩
  obtain ⟨p₀, _, _, ⟨hpL, _⟩, hleft_M, hright_M, hcL, hcR, hIoo_L, _⟩ :=
    LRegion_threshold_bounds hV2 hδ hgen hε0 hε hff
  set p_c := criticalThreshold y δ p₀; set h := tubeFactor V * ε; set cT := cTildeVal y α β δ
  let xseq := thetaHatSeq P γ y α β δ; let mseq t := sampleMean (xseq t)
  have hcT : 0 < cT := cTildeVal_pos hδ hgen; have hh : 0 < h := mul_pos (tubeFactor_pos hV2) hε0
  have hh_lt : h < ε := mul_lt_of_lt_one_left hε0 (tubeFactor_lt_one hV2)
  have hε_le : ε ≤ cT / 2 := hε.trans (min_le_left _ _)
  have hc_gap := four_mul_cTildeVal_le_criticalGap y α β δ
  have hθ_ge {ν} (hν : ∀ c ∈ diagSet y δ ω, c < θ ν) : p_c + 2 * cT ≤ θ ν := by
    linarith [abs_of_nonneg (sub_nonneg.mpr <| closure_minimal (fun c hc ↦ (hν c hc).le)
      isClosed_Iic hpL) ▸ (two_mul_cTildeVal_le_targetThresholdDist y α β δ).trans
      (targetThresholdDist_le_thetaHat y α β δ ν p₀)]
  have hθω := hθ_ge hgt
  have hθωp := hθ_ge (thetaHat_gt_diagSet_of_isFutureFollower hα hαβ hδ hff hgt)
  obtain ⟨hL_m, hU_m⟩ := MDiagSet_bounds_of_mem hV2 hε0 hright_M
  have hIcc_Mp : Set.Icc (p_c + h) (p_c + 3 * cT) ⊆ MDiagSet y δ ε ωp := fun u ⟨_, _⟩ ↦
    mem_MDiagSet_of_bounds hV2 hε0 (fun p hp ↦ by linarith [hL_m p hp]) fun q hq ↦ by
      have hg := criticalGap_le_abs_sub y δ (fun he : q = p₀ ↦ by subst he; linarith [hU_m q hq])
      rw [abs_of_nonneg (by linarith [hU_m q hq])] at hg; linarith [hU_m q hq]
  obtain ⟨rSeq, T_c, hr_o, hc_ge, _, hstep⟩ :=
    parallel_mean_step (δ := δ) hPs hPsym hPrim hγ y hα hαβ
  set κ := (α ^ 2 / β ^ 2) * (cT / 4); have hκ : 0 < κ := by positivity
  have htend_c : Tendsto (fun t ↦ ‖WithLp.toLp 2 (centerVec (xseq t))‖) atTop (𝓝 0) :=
    (tendsto_norm_consensusProjMatrix_thetaHatSeq hPs hPsym hPrim hγ y hα hαβ δ).congr fun t ↦ by
      rw [consensusProjMatrix_mulVec_eq_centerVec]
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp <| (eventually_ge_atTop (max 1 T_c)).and <|
    (htend_c.eventually (gt_mem_nhds hε0)).and <|
    ((tendsto_sampleMean_thetaHatSeq_succ_sub_zero hPs hPsym hPrim hγ y (δ := δ) hα hαβ).eventually
      (Metric.ball_mem_nhds 0 (half_pos hcT))).and <| hγ.eventually_ge_inv.and (hr_o.bound hκ)
  set β_bar := p_c + (3 / 2) * cT
  have hdrift (t : ℕ) (ht : t₁ ≤ t) {c₀ : ℝ} (hc₀ : c₀ ∈ MDiagSet y δ ε ω) (hlo : c₀ ≤ mseq t)
      (hhi : mseq t ≤ β_bar) : mseq t + κ * γ t ≤ mseq (t + 1) := by
    obtain ⟨ht_ge, htube, _, _, hr_le⟩ := ht₁ t ht
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (hγ.pos t).le] at hr_le
    obtain ⟨ν, h_in, hν⟩ : ∃ ν, xseq t ∈ thetaRegion y δ ν ∧ p_c + 2 * cT ≤ θ ν :=
      if h1 : mseq t ≤ p_c - h then ⟨ω, ((mem_MRegion_iff_mem_consensusTube_and_sampleMean hε0).mpr
        ⟨htube, (convex_MDiagSet y δ ε ω).ordConnected.out hc₀ hleft_M ⟨hlo, h1⟩⟩).1.2, hθω⟩
      else if h2 : mseq t < p_c + h then
        ((LRegion_subset_and_coord_bounds hV2 hδ hgen hε0 hε hff).1 ⟨htube, hff, fun c hc ↦
          lt_of_le_of_lt (hcL c hc) (not_le.mp h1), fun c hc ↦ lt_of_lt_of_le h2 (hcR c hc)⟩).elim
          (⟨ω, ·.2, hθω⟩) (⟨ωp, ·.2, hθωp⟩)
      else ⟨ωp, ((mem_MRegion_iff_mem_consensusTube_and_sampleMean hε0).mpr
        ⟨htube, hIcc_Mp ⟨not_lt.mp h2, by dsimp [β_bar] at hhi; linarith⟩⟩).1.2, hθωp⟩
    have hst := (hstep t ν ((le_max_left _ _).trans ht_ge) h_in).2
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right (hc_ge t) (hγ.pos t).le)
      (show cT / 2 ≤ θ ν - sampleMean (xseq t) by dsimp [mseq, β_bar, θ] at hhi ⊢; linarith)
      (half_pos hcT).le (mul_nonneg (le_trans (by positivity) (hc_ge t)) (hγ.pos t).le)
    rw [abs_le] at hr_le; dsimp only [mseq, xseq, κ, β_bar, θ] at *; linarith
  by_cases hex : ∃ t₀ ≥ t₁, xseq t₀ ∈ MRegion y δ ε ω ∨ ∃ ω', xseq t₀ ∈ LRegion y δ ε ω ω'
  · obtain ⟨t₀, ht₀_ge, henter⟩ := hex
    obtain ⟨c₀, hc₀_mem, hc₀_le⟩ : ∃ c₀ ∈ MDiagSet y δ ε ω, c₀ ≤ mseq t₀ := henter.elim
      (fun hxM ↦ ⟨_, ((mem_MRegion_iff_mem_consensusTube_and_sampleMean hε0).mp hxM).2, le_rfl⟩)
      fun ⟨_, hxL⟩ ↦ by obtain rfl := isFutureFollower_unique_right hδ hgen hxL.2.1 hff
                        exact ⟨p_c - h, hleft_M, (hIoo_L _ hxL).1.le⟩
    obtain ⟨t₂, ht₂_ge, ht₂_gt⟩ : ∃ t₂ ≥ t₀, β_bar < mseq t₂ := by
      by_contra hall; push Not at hall; have hsum (t : ℕ) (ht : t₀ ≤ t) :
          c₀ ≤ mseq t ∧ mseq t₀ + κ * ∑ s ∈ Finset.Ico t₀ t, γ s ≤ mseq t :=
        Nat.le_induction (by simp [hc₀_le]) (fun t hle ih ↦ by
          have hup := hdrift t (ht₀_ge.trans hle) hc₀_mem ih.1 (hall t hle)
          rw [Finset.sum_Ico_succ_top hle, mul_add]
          exact ⟨by linarith [mul_nonneg hκ.le (hγ.pos t).le], by linarith⟩) t ht
      obtain ⟨N, hN_gt, hN_ge⟩ := ((Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
        (eventually_gt_atTop ((β_bar - mseq t₀) / κ + ∑ i ∈ Finset.range t₀,
          (1 / (i + 1) : ℝ)))).and (eventually_ge_atTop t₀)).exists
      rw [← Finset.sum_range_add_sum_Ico (fun i : ℕ ↦ (1 / (i + 1) : ℝ)) hN_ge] at hN_gt
      have hinv : ∑ s ∈ Finset.Ico t₀ N, (1 / (s + 1) : ℝ) ≤ ∑ s ∈ Finset.Ico t₀ N, γ s := by
        refine Finset.sum_le_sum fun s hs ↦ ?_; rw [one_div]
        exact (inv_anti₀ (Nat.cast_pos.mpr (Nat.le_trans ((le_max_left 1 T_c).trans
          (ht₁ t₀ ht₀_ge).1) (Finset.mem_Ico.mp hs).1)) (by linarith)).trans
          (ht₁ s (ht₀_ge.trans (Finset.mem_Ico.mp hs).1)).2.2.2.1
      linarith [(hsum N hN_ge).2, hall N hN_ge, mul_lt_mul_of_pos_left
        (lt_of_lt_of_le (by linarith : (β_bar - mseq t₀) / κ < _) hinv) hκ,
        mul_div_cancel₀ (β_bar - mseq t₀) hκ.ne']
    have hstay (t : ℕ) (ht : t₂ ≤ t) : p_c + cT < mseq t := Nat.le_induction
      (by dsimp [β_bar] at ht₂_gt; linarith) (fun t hle _ ↦ by
        have ht1 := ht₀_ge.trans (ht₂_ge.trans hle); by_cases hbar : mseq t ≤ β_bar
        · linarith [hdrift t ht1 hleft_M (by linarith) hbar, mul_pos hκ (hγ.pos t)]
        · have hv := (ht₁ t ht1).2.2.1; rw [dist_zero_right, Real.norm_eq_abs, abs_lt] at hv
          dsimp only [mseq, xseq, β_bar] at hbar ⊢; linarith [hv.1]) t ht
    refine ⟨t₂, fun t ht ↦ ⟨fun hxM ↦ ?_, fun ω' hxL ↦ ?_⟩⟩
    · linarith [hcL _ ((mem_MRegion_iff_mem_consensusTube_and_sampleMean hε0).mp hxM).2,
        hstay t ht.le]
    · obtain rfl := isFutureFollower_unique_right hδ hgen hxL.2.1 hff
      linarith [(hIoo_L _ hxL).2, hstay t ht.le]
  · push Not at hex; exact ⟨t₁, fun t ht ↦ hex t ht.le⟩
/-- Leftward exit from `MRegion y δ ε ω` and `LRegion y δ ε ωp ω` when `θ̂(ω) < diagSet y δ ω`. -/
theorem eventually_notMem_MRegion_and_LRegion_left {V : Type*} [Fintype V] [DecidableEq V] (hV2 :
    2 ≤ Fintype.card V) {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {y : V → ℝ} {α β δ ε : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤
    epsilonZero y α β δ) {ω : V → AugLabel} (hω : inGamma y δ ω) (hlt : ∀ c ∈ diagSet y δ ω,
    thetaHat y (augToScaleVec α β ω) < c) : ∃ t'' : ℕ, ∀ t > t'', thetaHatSeq P γ y α β δ t ∉
    MRegion y δ ε ω ∧ ∀ ωp : V → AugLabel, thetaHatSeq P γ y α β δ t ∉ LRegion y δ ε ωp ω := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega); obtain ⟨c₀, hc₀⟩ := hω
  obtain ⟨t'', ht''⟩ := eventually_notMem_MRegion_and_LRegion_right hV2 hPs hPsym hPrim hγ hα hαβ
    hδ hgen.neg hε0 (hε.trans <| by
      rw [epsilonZero_def, epsilonZero_def, cTildeVal_def, cTildeVal_def]; gcongr
      exacts [targetThresholdDist_le_neg _ _ _ _, criticalGap_le_neg _ _])
    ⟨-c₀, by rwa [diagSet_neg_eq, mem_preimage, neg_neg]⟩ fun u hu ↦ by
      rw [diagSet_neg_eq, mem_preimage] at hu; rw [thetaHat_neg, augToScaleVec_comp_flip]
      linarith [hlt (-u) hu]
  exact ⟨t'', fun t ht ↦ ⟨fun hxM ↦ (ht'' t ht).1 (by
      rwa [thetaHatSeq_neg, mem_MRegion_iff_mem_consensusTube_and_sampleMean hε0, mem_consensusTube,
        norm_centerVec_neg_eq, sampleMean_neg_eq, MDiagSet_neg_eq hV2 hε0, mem_preimage, neg_neg,
        ← mem_consensusTube, ← mem_MRegion_iff_mem_consensusTube_and_sampleMean hε0]),
    fun ωp hxL ↦ (ht'' t ht).2 (AugLabel.flip ∘ ωp)
      (by rw [thetaHatSeq_neg]; exact (mem_LRegion_neg_iff hV2 hε0).mpr hxL)⟩⟩
/-- If `constVec (θ̂(ω)) ∉ thetaRegion y δ ω`, `thetaHatSeq` exits `MRegion y δ ε ω`. -/
theorem eventually_notMem_MRegion {V : Type*} [Fintype V] [DecidableEq V] (hV2 : 2 ≤ Fintype.card
    V) {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm) (hPrim :
    P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {y : V → ℝ} {α β δ ε : ℝ} (hα : 0 <
    α) (hαβ : α < β) (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε) (hε : ε ≤
    epsilonZero y α β δ) {ω : V → AugLabel} (hnot : constVec (thetaHat y (augToScaleVec α β ω)) ∉
    thetaRegion y δ ω) : ∃ t'' : ℕ, ∀ t > t'', thetaHatSeq P γ y α β δ t ∉ MRegion y δ ε ω := by
  by_cases hω : inGamma y δ ω
  · by_cases hx : ∃ c₁ ∈ diagSet y δ ω, thetaHat y (augToScaleVec α β ω) ≤ c₁
    · obtain ⟨c₁, hc₁, hle₁⟩ := hx; exact Exists.imp (fun _ h t ht ↦ (h t ht).1) <|
        eventually_notMem_MRegion_and_LRegion_left hV2 hPs hPsym hPrim hγ hα hαβ hδ hgen hε0 hε
          hω fun c hc ↦ lt_of_not_ge fun hge ↦ hnot ((convex_diagSet y δ ω).ordConnected.out hc
            hc₁ ⟨hge, hle₁⟩)
    · push Not at hx; exact Exists.imp (fun _ h t ht ↦ (h t ht).1) <|
        eventually_notMem_MRegion_and_LRegion_right hV2 hPs hPsym hPrim hγ hα hαβ hδ hgen hε0 hε
          hω hx
  · exact ⟨0, fun _ _ hxM ↦ (thetaTubeRegion_eq_empty_of_not_inGamma hV2 hδ hgen hε0 hε hω ▸
      MRegion_subset_thetaTubeRegion y δ ε ω hxM).elim⟩
/-- Eventual exit from `MRegion` and `LRegion`s upgrades to `thetaTubeRegion y δ ε ω`. -/
theorem eventually_notMem_thetaTubeRegion_of_notMem_LRegion {V : Type*} [Fintype V] [DecidableEq
    V] (hV2 : 2 ≤ Fintype.card V) {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym :
    P.IsSymm) (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {y : V → ℝ} {α β δ
    ε : ℝ} (hα : 0 < α) (hαβ : α < β) (hδ : 0 < δ) (hgen : IsGenericData y α β δ) (hε0 : 0 < ε)
    (hε : ε ≤ epsilonZero y α β δ) (hF3 : ∀ᶠ t : ℕ in atTop, ∀ ω₁ ω₂ : V → AugLabel, thetaHatSeq P
    γ y α β δ t ∉ LRegion y δ ε ω₁ ω₂) {ω : V → AugLabel} (hnot : constVec (thetaHat y
    (augToScaleVec α β ω)) ∉ thetaRegion y δ ω) : ∃ t'' : ℕ, ∀ t > t'', thetaHatSeq P γ y α β δ t
    ∉ thetaTubeRegion y δ ε ω := by
  obtain ⟨t₁, ht₁⟩ := eventually_notMem_MRegion hV2 hPs hPsym hPrim hγ hα hαβ hδ hgen hε0 hε hnot
  obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp hF3; refine ⟨max t₁ t₂, fun t ht hx ↦ ?_⟩
  rcases thetaTubeRegion_subset_MRegion_union_LRegion hV2 hδ hgen hε0 hε ω hx with
    (hM | hR) | hL; exacts [ht₁ t ((le_max_left _ _).trans_lt ht) hM,
    ht₂ t ((le_max_right _ _).trans ht.le) ω _ (mem_iUnion.mp hR).choose_spec,
    ht₂ t ((le_max_right _ _).trans ht.le) _ ω (mem_iUnion.mp hL).choose_spec]
end Papers.arxiv_1206_3793
