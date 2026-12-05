module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua Zhou, Kenneth Lange, "Path Following in
   the Exact Penalty Method of Convex Programming", arXiv:1201.3593 (v1),
   https://arxiv.org/abs/1201.3593. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_1201_3593.PathAlgorithm
public import Papers.arxiv_1201_3593.PathODESpecializations
public import Papers.arxiv_1201_3593.PathSystem

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Path Following Differential Equation (Proposition 3.3)

Implicit-function proof of local active-set invariance, $C^1$ smoothness of `(x(ρ), λ(ρ), ω(ρ))`,
and the solution-path differential equation Eq. (8) (Proposition 3.3) in Section 3 of
Hua Zhou and Kenneth Lange, *Path Following in the Exact Penalty Method of Convex Programming*
(`arXiv:1201.3593`), re-exporting `PathSystem` and `PathODESpecializations`.

## Main declarations

* `Papers.arxiv_1201_3593.solutionPath_hasDerivAt_ode_of_isMinOn`
* `Papers.arxiv_1201_3593.solutionPath_hasDerivAt_ode`

## Source correspondence

Corresponds to `path-convprog.tex`, Section 3 (lines 302–311):
Proposition 3.3 (Eq. (8)).

## Formalization notes

See `Papers/arxiv-1201.3593/PathODESpecializations.lean` (`gradient_inactiveSum_comp_reparamY`)
for the line 353 extraneous `ρ` factor repair.
-/

@[expose] public section
noncomputable section

open Filter Matrix Metric Set Topology
open scoped BigOperators ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_1201_3593

/-! ### 3. Solution-Path Differential Equation (Proposition 3.3) -/

section SolutionPathODE

private lemma hasDerivAt_of_implicit_root
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {K : ℝ × W → W} {φ : ℝ → W} {ρ₀ : ℝ} {w₀ : W}
    (hK_diff : ContDiffAt ℝ 1 K (ρ₀, w₀))
    (hK_zero : K (ρ₀, w₀) = 0)
    (hi : (fderiv ℝ K (ρ₀, w₀) ∘L ContinuousLinearMap.inr ℝ ℝ W).IsInvertible)
    (hφ₀ : φ ρ₀ = w₀)
    (hφ_cont : ContinuousAt φ ρ₀)
    (hφ_root : ∀ᶠ ρ in 𝓝 ρ₀, K (ρ, φ ρ) = 0) :
    HasDerivAt φ
      (-((fderiv ℝ K (ρ₀, w₀) ∘L ContinuousLinearMap.inr ℝ ℝ W).inverse
        ((fderiv ℝ K (ρ₀, w₀) ∘L ContinuousLinearMap.inl ℝ ℝ W) 1)))
      ρ₀ := by
  let ψ := hK_diff.implicitFunction one_ne_zero hi
  have hψ_deriv : HasDerivAt ψ
      (-((fderiv ℝ K (ρ₀, w₀) ∘L ContinuousLinearMap.inr ℝ ℝ W).inverse
        ((fderiv ℝ K (ρ₀, w₀) ∘L ContinuousLinearMap.inl ℝ ℝ W) 1)))
      ρ₀ :=
    (hK_diff.hasStrictFDerivAt_implicitFunction one_ne_zero hi).hasFDerivAt.hasDerivAt
  have hev_iff : ∀ᶠ p in 𝓝 (ρ₀, w₀), K p = K (ρ₀, w₀) ↔ ψ p.1 = p.2 :=
    hK_diff.eventually_apply_eq_iff_implicitFunction one_ne_zero hi
  have hφ_tend : Tendsto (fun ρ ↦ (ρ, φ ρ)) (𝓝 ρ₀) (𝓝 (ρ₀, w₀)) := by
    have ht := (continuousAt_id.prodMk hφ_cont).tendsto
    rwa [hφ₀] at ht
  have hev_eq : φ =ᶠ[𝓝 ρ₀] ψ := by
    filter_upwards [hφ_root, hφ_tend.eventually hev_iff] with ρ hKρ hiff
    exact (hiff.mp (hKρ.trans hK_zero.symm)).symm
  exact hψ_deriv.congr_of_eventuallyEq hev_eq

private lemma eventually_finset_open_pred {α X : Type*} [TopologicalSpace X] {x₀ : X}
    (S : Finset α) (φ : α → X → ℝ) (hφ : ∀ a ∈ S, ContinuousAt (φ a) x₀)
    (p : ℝ → Prop) (hp : IsOpen {r : ℝ | p r}) (hS : ∀ a ∈ S, p (φ a x₀)) :
    ∀ᶠ x in 𝓝 x₀, ∀ a ∈ S, p (φ a x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)
  | insert a s ha ih =>
    filter_upwards [(hφ a (Finset.mem_insert_self a s)).eventually
        (hp.mem_nhds (hS a (Finset.mem_insert_self a s))),
      ih (fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hS b (Finset.mem_insert_of_mem hb))] with x hx hxs b hb
    rcases Finset.mem_insert.1 hb with rfl | hbs <;> [exact hx; exact hxs b hbs]

/-- **Path-following ODE in local minimizer form**: suppose `f, g, h` are convex on `ℝ^ι` with
`g_i` affine, `E_ρ` is strictly convex near `ρ₀ > 0`, `x` is continuous near `ρ₀` and minimizes
`E_ρ` near `ρ₀`, `f` and `h_j` are `C²` at `x(ρ₀)`, `pathJacobianMatrix` is nonsingular at `ρ₀`,
and the active stationary multipliers satisfy `-1 < s_i(ρ₀) < 1` (`i ∈ Z_E`) and `0 < t_j(ρ₀) < 1`
(`j ∈ Z_I`). Then on an open neighborhood `U ⊆ (0, ∞)` of `ρ₀`, the active/inactive index sets
stay constant, the multipliers stay unique and interior, `pathJacobianMatrix` stays invertible, and
`(x, λ_{Z_E}, ω_{Z_I})` is `C¹` on `U` and satisfies the path-following ODE
`d/dρ (x, λ_{Z_E}, ω_{Z_I}) = -(∂_{x,λ,ω} k)⁻¹ ∂_ρ k`. -/
theorem solutionPath_hasDerivAt_ode_of_isMinOn
    {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq] [Fintype ιIneq]
    [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {x : ℝ → EuclideanSpace ℝ ι} {V : Set ℝ} {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hV : V ∈ 𝓝 ρ₀) (hx_cont : ContinuousOn x V)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hh_conv : ∀ j, ConvexOn ℝ Set.univ (h j))
    (hf_c2 : ContDiffAt ℝ 2 f (x ρ₀)) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) (x ρ₀))
    (hh_c2 : ∀ j, ContDiffAt ℝ 2 (h j) (x ρ₀))
    (hstrict : ∀ᶠ ρ in 𝓝 ρ₀, StrictConvexOn ℝ Set.univ
      (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)))
    (hmin : ∀ᶠ ρ in 𝓝 ρ₀,
      IsMinOn (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) Set.univ (x ρ))
    {s₀ : ιEq → ℝ} {t₀ : ιIneq → ℝ}
    (hstat₀ : IsPathStationary f g h ρ₀ (x ρ₀) s₀ t₀)
    (hs₀_int : ∀ i ∈ zeroEqSet g (x ρ₀), s₀ i ∈ Set.Ioo (-1) 1)
    (ht₀_int : ∀ j ∈ zeroIneqSet h (x ρ₀), t₀ j ∈ Set.Ioo 0 1)
    (hJ₀ : IsUnit (pathJacobianMatrix (zeroEqSet g (x ρ₀)) (zeroIneqSet h (x ρ₀))
      (posIneqSet h (x ρ₀)) f g h ρ₀ (x ρ₀)
      (fun j : ↥(zeroIneqSet h (x ρ₀)) ↦ ρ₀ * t₀ j.1))) :
    let N_E := negEqSet g (x ρ₀)
    let Z_E := zeroEqSet g (x ρ₀)
    let P_E := posEqSet g (x ρ₀)
    let N_I := negIneqSet h (x ρ₀)
    let Z_I := zeroIneqSet h (x ρ₀)
    let P_I := posIneqSet h (x ρ₀)
    ∃ U : Set ℝ, IsOpen U ∧ ρ₀ ∈ U ∧ U ⊆ Set.Ioi 0 ∧
      ∃ (s : ℝ → ιEq → ℝ) (t : ℝ → ιIneq → ℝ),
        (∀ ρ ∈ U, IsPathStationary f g h ρ (x ρ) (s ρ) (t ρ) ∧
          (∀ s' t', IsPathStationary f g h ρ (x ρ) s' t' → s' = s ρ ∧ t' = t ρ) ∧
          negEqSet g (x ρ) = N_E ∧ zeroEqSet g (x ρ) = Z_E ∧ posEqSet g (x ρ) = P_E ∧
          negIneqSet h (x ρ) = N_I ∧ zeroIneqSet h (x ρ) = Z_I ∧ posIneqSet h (x ρ) = P_I ∧
          (∀ i : ↥Z_E, s ρ i.1 ∈ Set.Ioo (-1) 1) ∧
          (∀ j : ↥Z_I, t ρ j.1 ∈ Set.Ioo 0 1) ∧
          IsUnit (pathJacobianMatrix Z_E Z_I P_I f g h ρ (x ρ) (fun j : ↥Z_I ↦ ρ * t ρ j.1)) ∧
          HasDerivAt (fun r ↦ (x r, fun i : ↥Z_E ↦ r * s r i.1, fun j : ↥Z_I ↦ r * t r j.1))
            (pathODERHS N_E Z_E P_E Z_I P_I f g h ρ (x ρ) (fun j : ↥Z_I ↦ ρ * t ρ j.1)) ρ) ∧
        ContDiffOn ℝ 1
          (fun r ↦ (x r, fun i : ↥Z_E ↦ r * s r i.1, fun j : ↥Z_I ↦ r * t r j.1)) U := by
  classical
  intro N_E Z_E P_E N_I Z_I P_I
  have hrank₀ : (activeJacMatrix g h (x ρ₀)).HasFullRowRank :=
    hasFullRowRank_activeJacMatrixOn_of_isUnit_pathJacobianMatrix hJ₀
  have hf_c1 : ContDiffAt ℝ 1 f (x ρ₀) := hf_c2.of_le one_le_two
  have hh_c1 : ∀ j, ContDiffAt ℝ 1 (h j) (x ρ₀) := fun j ↦ (hh_c2 j).of_le one_le_two
  obtain ⟨U₀, hU₀_open, hρ₀_U₀, hU₀_pos, s, t, hs_cont, ht_cont, hstU₀⟩ :=
    existsUnique_continuousOn_coeffs_near hρ₀ hV hx_cont hf_conv hg_conv hg_conc hh_conv
      hf_c1 hg_diff hh_c1 hmin hrank₀
  have hst₀_eq : s₀ = s ρ₀ ∧ t₀ = t ρ₀ := (hstU₀ ρ₀ hρ₀_U₀).2 s₀ t₀ hstat₀
  let lam : ℝ → ↥Z_E → ℝ := fun r i ↦ r * s r i.1
  let omega : ℝ → ↥Z_I → ℝ := fun r j ↦ r * t r j.1
  let W := EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ)
  let Φ : ℝ → W := fun r ↦ (x r, lam r, omega r)
  let K : ℝ × W → W := pathSystemMap N_E Z_E P_E Z_I P_I f g h
  have hK_c1 : ContDiffAt ℝ 1 K (ρ₀, Φ ρ₀) :=
    contDiffAt_pathSystemMap hf_c2 hg_conv hg_conc hg_diff hh_c2 (lam ρ₀) (omega ρ₀)
  have hK_diff_nhds : ∀ᶠ p : ℝ × W in 𝓝 (ρ₀, Φ ρ₀), ContDiffAt ℝ 1 K p :=
    hK_c1.eventually (by simp)
  have hJ₀' : IsUnit (pathJacobianMatrix Z_E Z_I P_I f g h ρ₀ (x ρ₀) (omega ρ₀)) := by
    convert hJ₀ using 2
    ext j
    simp [omega, hst₀_eq.2]
  have hi₀ : (fderiv ℝ K (ρ₀, Φ ρ₀) ∘L ContinuousLinearMap.inr ℝ ℝ W).IsInvertible := by
    rw [fderiv_pathSystemMap_comp_inr hf_c2 hg_conv hg_conc hg_diff hh_c2 (lam ρ₀) (omega ρ₀)]
    exact isInvertible_matrixToPathCLM_of_isUnit hJ₀'
  have hpartEq : Disjoint N_E Z_E ∧ Disjoint (N_E ∪ Z_E) P_E ∧ (N_E ∪ Z_E) ∪ P_E = Finset.univ := by
    refine ⟨Finset.disjoint_left.2 fun i h1 h2 ↦ ?_,
      Finset.disjoint_left.2 fun i h1 h2 ↦ ?_, ?_⟩
    · have hlt : g i (x ρ₀) < 0 := mem_negEqSet_iff.1 h1
      have heq : g i (x ρ₀) = 0 := mem_zeroEqSet_iff.1 h2
      linarith
    · rw [Finset.mem_union] at h1
      have hgt : 0 < g i (x ρ₀) := mem_posEqSet_iff.1 h2
      rcases h1 with h1 | h1
      · have hlt : g i (x ρ₀) < 0 := mem_negEqSet_iff.1 h1; linarith
      · have heq : g i (x ρ₀) = 0 := mem_zeroEqSet_iff.1 h1; linarith
    · ext i
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases lt_trichotomy (g i (x ρ₀)) 0 with h' | h' | h'
      · exact Or.inl (Or.inl (mem_negEqSet_iff.2 h'))
      · exact Or.inl (Or.inr (mem_zeroEqSet_iff.2 h'))
      · exact Or.inr (mem_posEqSet_iff.2 h')
  have hpartIn : Disjoint N_I Z_I ∧ Disjoint (N_I ∪ Z_I) P_I ∧ (N_I ∪ Z_I) ∪ P_I = Finset.univ := by
    refine ⟨Finset.disjoint_left.2 fun j h1 h2 ↦ ?_,
      Finset.disjoint_left.2 fun j h1 h2 ↦ ?_, ?_⟩
    · have hlt : h j (x ρ₀) < 0 := mem_negIneqSet_iff.1 h1
      have heq : h j (x ρ₀) = 0 := mem_zeroIneqSet_iff.1 h2
      linarith
    · rw [Finset.mem_union] at h1
      have hgt : 0 < h j (x ρ₀) := mem_posIneqSet_iff.1 h2
      rcases h1 with h1 | h1
      · have hlt : h j (x ρ₀) < 0 := mem_negIneqSet_iff.1 h1; linarith
      · have heq : h j (x ρ₀) = 0 := mem_zeroIneqSet_iff.1 h1; linarith
    · ext j
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases lt_trichotomy (h j (x ρ₀)) 0 with h' | h' | h'
      · exact Or.inl (Or.inl (mem_negIneqSet_iff.2 h'))
      · exact Or.inl (Or.inr (mem_zeroIneqSet_iff.2 h'))
      · exact Or.inr (mem_posIneqSet_iff.2 h')
  have hK_root₀ : K (ρ₀, Φ ρ₀) = 0 :=
    pathSystemMap_eq_zero_of_isPathStationary (hstU₀ ρ₀ hρ₀_U₀).1 hpartEq hpartIn
      (fun i hi ↦ mem_negEqSet_iff.1 hi) (fun i hi ↦ mem_zeroEqSet_iff.1 hi)
      (fun i hi ↦ mem_posEqSet_iff.1 hi) (fun j hj ↦ mem_negIneqSet_iff.1 hj)
      (fun j hj ↦ mem_zeroIneqSet_iff.1 hj) (fun j hj ↦ mem_posIneqSet_iff.1 hj)
  let S_K : Set (ℝ × W) := {p | ContDiffAt ℝ 1 K p ∧
    ContDiffAt ℝ 2 f p.2.1 ∧ (∀ j, ContDiffAt ℝ 2 (h j) p.2.1)}
  have hS_K_nhds : S_K ∈ 𝓝 (ρ₀, Φ ρ₀) := by
    have hf2 : ∀ᶠ p : ℝ × W in 𝓝 (ρ₀, Φ ρ₀), ContDiffAt ℝ 2 f p.2.1 :=
      (continuousAt_fst.comp continuousAt_snd).eventually (hf_c2.eventually (by simp))
    have hh2 : ∀ᶠ p : ℝ × W in 𝓝 (ρ₀, Φ ρ₀), ∀ j, ContDiffAt ℝ 2 (h j) p.2.1 :=
      eventually_all.2 fun j ↦
        (continuousAt_fst.comp continuousAt_snd).eventually ((hh_c2 j).eventually (by simp))
    filter_upwards [hK_diff_nhds, hf2, hh2] with p hp1 hp2 hp3
    exact ⟨hp1, hp2, hp3⟩
  rcases _root_.mem_nhds_iff.1 hS_K_nhds with ⟨Ω, hΩ_sub, hΩ_open, hρ₀_Ω⟩
  have hK_on : ContDiffOn ℝ 1 K Ω := fun p hp ↦ (hΩ_sub hp).1.contDiffWithinAt
  obtain ⟨U₁, hU₁_open, hρ₀_U₁, hψ_c1⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hK_on hΩ_open hρ₀_Ω one_ne_zero hi₀
  let ψ : ℝ → W := (hK_on.contDiffAt (hΩ_open.mem_nhds hρ₀_Ω)).implicitFunction one_ne_zero hi₀
  have hψ_root : ∀ᶠ ρ in 𝓝 ρ₀, K (ρ, ψ ρ) = K (ρ₀, Φ ρ₀) :=
    (hK_on.contDiffAt (hΩ_open.mem_nhds hρ₀_Ω)).eventually_apply_implicitFunction one_ne_zero hi₀
  have hψ_self : ψ ρ₀ = Φ ρ₀ :=
    (hK_on.contDiffAt (hΩ_open.mem_nhds hρ₀_Ω)).implicitFunction_apply_self one_ne_zero hi₀
  have hψ_cont_at : ContinuousAt ψ ρ₀ := hψ_c1.continuousOn.continuousAt (hU₁_open.mem_nhds hρ₀_U₁)
  have hψ_tend : Tendsto (fun ρ ↦ (ρ, ψ ρ)) (𝓝 ρ₀) (𝓝 (ρ₀, Φ ρ₀)) := by
    have ht := (continuousAt_id.prodMk hψ_cont_at).tendsto
    rwa [hψ_self] at ht
  have hs_int₀ : ∀ i : ↥Z_E, s ρ₀ i.1 ∈ Set.Ioo (-1) 1 := fun i ↦ by
    rw [← hst₀_eq.1]; exact hs₀_int i.1 i.2
  have ht_int₀ : ∀ j : ↥Z_I, t ρ₀ j.1 ∈ Set.Ioo 0 1 := fun j ↦ by
    rw [← hst₀_eq.2]; exact ht₀_int j.1 j.2
  have hψ_lam_int : ∀ᶠ ρ in 𝓝 ρ₀, ∀ i : ↥Z_E, (ψ ρ).2.1 i / ρ ∈ Set.Ioo (-1) 1 ∧
      (ψ ρ).2.1 i ∈ Set.Ioo (-ρ) ρ := by
    refine eventually_all.2 fun i ↦ ?_
    have hcont : ContinuousAt (fun ρ ↦ (ψ ρ).2.1 i / ρ) ρ₀ :=
      ((continuousAt_apply i _).comp (continuousAt_fst.comp (continuousAt_snd.comp hψ_cont_at))).div
        continuousAt_id hρ₀.ne'
    have hev_div : ∀ᶠ ρ in 𝓝 ρ₀, (ψ ρ).2.1 i / ρ ∈ Set.Ioo (-1) 1 := by
      refine hcont.eventually (isOpen_Ioo.mem_nhds ?_)
      have hx0 : (ψ ρ₀).2.1 i = ρ₀ * s ρ₀ i.1 := by
        simpa [Φ, lam] using congrArg (fun p : W ↦ p.2.1 i) hψ_self
      change (ψ ρ₀).2.1 i / ρ₀ ∈ Set.Ioo (-1) 1
      rw [hx0, mul_div_cancel_left₀ _ hρ₀.ne']
      exact hs_int₀ i
    filter_upwards [hev_div, Ioi_mem_nhds hρ₀] with ρ hdiv hρpos
    exact ⟨hdiv, ⟨by linarith [(lt_div_iff₀ hρpos).1 hdiv.1],
      by linarith [(div_lt_iff₀ hρpos).1 hdiv.2]⟩⟩
  have hψ_omega_int : ∀ᶠ ρ in 𝓝 ρ₀, ∀ j : ↥Z_I, (ψ ρ).2.2 j / ρ ∈ Set.Ioo 0 1 ∧
      (ψ ρ).2.2 j ∈ Set.Ioo 0 ρ := by
    refine eventually_all.2 fun j ↦ ?_
    have hcont : ContinuousAt (fun ρ ↦ (ψ ρ).2.2 j / ρ) ρ₀ :=
      ((continuousAt_apply j _).comp (continuousAt_snd.comp (continuousAt_snd.comp hψ_cont_at))).div
        continuousAt_id hρ₀.ne'
    have hev_div : ∀ᶠ ρ in 𝓝 ρ₀, (ψ ρ).2.2 j / ρ ∈ Set.Ioo 0 1 := by
      refine hcont.eventually (isOpen_Ioo.mem_nhds ?_)
      have hx0 : (ψ ρ₀).2.2 j = ρ₀ * t ρ₀ j.1 := by
        simpa [Φ, omega] using congrArg (fun p : W ↦ p.2.2 j) hψ_self
      change (ψ ρ₀).2.2 j / ρ₀ ∈ Set.Ioo 0 1
      rw [hx0, mul_div_cancel_left₀ _ hρ₀.ne']
      exact ht_int₀ j
    filter_upwards [hev_div, Ioi_mem_nhds hρ₀] with ρ hdiv hρpos
    exact ⟨hdiv, ⟨(div_pos_iff_of_pos_right hρpos).1 hdiv.1, (div_lt_one hρpos).1 hdiv.2⟩⟩
  have hg_aff : ∀ i, ContDiff ℝ (ω : ℕ∞ω) (g i) ∧ (∀ y, fderiv ℝ (g i) y = fderiv ℝ (g i) (x ρ₀)) ∧
      ConvexOn ℝ Set.univ (fun y ↦ |g i y|) :=
    fun i ↦ affine_regularity_of_differentiableAt (hg_conv i) (hg_conc i) (hg_diff i)
  have hg_cont : ∀ i, Continuous (g i) := fun i ↦ (hg_aff i).1.continuous
  have hh_cont : ∀ j, ContinuousAt (h j) (x ρ₀) := fun j ↦ (hh_c2 j).continuousAt
  have hψ_x_at : ContinuousAt (fun ρ ↦ (ψ ρ).1) ρ₀ := continuousAt_fst.comp hψ_cont_at
  have hψ_x_eq₀ : (ψ ρ₀).1 = x ρ₀ := by simpa [Φ] using congrArg (fun p : W ↦ p.1) hψ_self
  have hψ_x_at' : Tendsto (fun ρ ↦ (ψ ρ).1) (𝓝 ρ₀) (𝓝 (x ρ₀)) := by
    simpa only [hψ_x_eq₀] using hψ_x_at.tendsto
  have hψ_NE : ∀ᶠ ρ in 𝓝 ρ₀, ∀ i ∈ N_E, g i (ψ ρ).1 < 0 := by
    refine eventually_finset_open_pred N_E (fun i ρ ↦ g i (ψ ρ).1)
      (fun i _ ↦ (hg_cont i).continuousAt.comp hψ_x_at) (· < 0) isOpen_Iio fun i hi ↦ ?_
    simpa [hψ_self, Φ] using mem_negEqSet_iff.1 hi
  have hψ_PE : ∀ᶠ ρ in 𝓝 ρ₀, ∀ i ∈ P_E, 0 < g i (ψ ρ).1 := by
    refine eventually_finset_open_pred P_E (fun i ρ ↦ g i (ψ ρ).1)
      (fun i _ ↦ (hg_cont i).continuousAt.comp hψ_x_at) (0 < ·) isOpen_Ioi fun i hi ↦ ?_
    simpa [hψ_self, Φ] using mem_posEqSet_iff.1 hi
  have hψ_NI : ∀ᶠ ρ in 𝓝 ρ₀, ∀ j ∈ N_I, h j (ψ ρ).1 < 0 := by
    refine eventually_finset_open_pred N_I (fun j ρ ↦ h j (ψ ρ).1)
      (fun j _ ↦ show Tendsto (fun ρ ↦ h j (ψ ρ).1) (𝓝 ρ₀) (𝓝 (h j (ψ ρ₀).1)) from
        by rw [hψ_x_eq₀]; exact (hh_cont j).tendsto.comp hψ_x_at')
      (· < 0) isOpen_Iio fun j hj ↦ ?_
    simpa [hψ_self, Φ] using mem_negIneqSet_iff.1 hj
  have hψ_PI : ∀ᶠ ρ in 𝓝 ρ₀, ∀ j ∈ P_I, 0 < h j (ψ ρ).1 := by
    refine eventually_finset_open_pred P_I (fun j ρ ↦ h j (ψ ρ).1)
      (fun j _ ↦ show Tendsto (fun ρ ↦ h j (ψ ρ).1) (𝓝 ρ₀) (𝓝 (h j (ψ ρ₀).1)) from
        by rw [hψ_x_eq₀]; exact (hh_cont j).tendsto.comp hψ_x_at')
      (0 < ·) isOpen_Ioi fun j hj ↦ ?_
    simpa [hψ_self, Φ] using mem_posIneqSet_iff.1 hj
  have hψ_J : ∀ᶠ ρ in 𝓝 ρ₀,
      IsUnit (pathJacobianMatrix Z_E Z_I P_I f g h ρ (ψ ρ).1 (ψ ρ).2.2) := by
    have hcont_hess : ∀ {φ : EuclideanSpace ℝ ι → ℝ}, ContDiffAt ℝ 2 φ (x ρ₀) →
        ContinuousAt (fun y ↦ Optimization.hessianMatrix φ y) (x ρ₀) := fun {φ} hφ ↦ by
      have hfd : ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ φ) y) (x ρ₀) :=
        (hφ.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
      refine continuousAt_pi.2 fun j ↦ continuousAt_pi.2 fun k ↦ ?_
      have h1 : ContinuousAt (fun L : EuclideanSpace ℝ ι →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ ι) ↦
          L (EuclideanSpace.single j (1 : ℝ))) (fderiv ℝ (fderiv ℝ φ) (x ρ₀)) :=
        (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single j (1 : ℝ))).continuous.continuousAt
      have h2 : ContinuousAt (fun L : StrongDual ℝ (EuclideanSpace ℝ ι) ↦
          L (EuclideanSpace.single k (1 : ℝ)))
          (fderiv ℝ (fderiv ℝ φ) (x ρ₀) (EuclideanSpace.single j (1 : ℝ))) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous.continuousAt
      have h1' : Tendsto (fun y ↦ fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single j (1 : ℝ)))
          (𝓝 (x ρ₀)) (𝓝 (fderiv ℝ (fderiv ℝ φ) (x ρ₀) (EuclideanSpace.single j (1 : ℝ)))) :=
        h1.tendsto.comp hfd.tendsto
      exact h2.tendsto.comp h1'
    have hcont_grad : ∀ {φ : EuclideanSpace ℝ ι → ℝ}, ContDiffAt ℝ 2 φ (x ρ₀) →
        ContinuousAt (fun y ↦ gradient φ y) (x ρ₀) := fun {φ} hφ ↦
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.continuousAt).comp
        (hφ.continuousAt_fderiv (by norm_num))
    have hω_at : ContinuousAt (fun ρ ↦ (ψ ρ).2.2) ρ₀ :=
      continuousAt_snd.comp (continuousAt_snd.comp hψ_cont_at)
    have hg_grad_const : ∀ i y, gradient (g i) y = gradient (g i) (x ρ₀) := fun i y ↦
      gradient_eq_of_affine (hg_conv i) (hg_conc i) (hg_diff i) y
    have hJ_cont : ContinuousAt
        (fun ρ ↦ pathJacobianMatrix Z_E Z_I P_I f g h ρ (ψ ρ).1 (ψ ρ).2.2) ρ₀ := by
      refine continuousAt_pi.2 fun r₁ ↦ continuousAt_pi.2 fun r₂ ↦ ?_
      rcases r₁ with i₁ | r₁ <;> rcases r₂ with i₂ | r₂
      · simp only [pathJacobianMatrix_def, Matrix.stabilizedSaddleMatrix_apply₁₁,
          pathHessianMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
          smul_eq_mul]
        have hf_entry : ContinuousAt
            (fun ρ ↦ Optimization.hessianMatrix f (ψ ρ).1 i₁ i₂) ρ₀ := by
          have ht : Tendsto (fun ρ ↦ Optimization.hessianMatrix f (ψ ρ).1) (𝓝 ρ₀)
              (𝓝 (Optimization.hessianMatrix f (ψ ρ₀).1)) := by
            rw [hψ_x_eq₀]; exact (hcont_hess hf_c2).tendsto.comp hψ_x_at'
          exact (continuousAt_apply i₂ _).comp ((continuousAt_apply i₁ _).comp ht)
        have hP_entry : ContinuousAt
            (fun ρ ↦ ∑ j ∈ P_I, Optimization.hessianMatrix (h j) (ψ ρ).1 i₁ i₂) ρ₀ :=
          Finset.induction_on P_I
            (by simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) ρ₀))
            fun j S hjS ih ↦ by
              simp_rw [Finset.sum_insert hjS]
              have ht : Tendsto (fun ρ ↦ Optimization.hessianMatrix (h j) (ψ ρ).1) (𝓝 ρ₀)
                  (𝓝 (Optimization.hessianMatrix (h j) (ψ ρ₀).1)) := by
                rw [hψ_x_eq₀]; exact (hcont_hess (hh_c2 j)).tendsto.comp hψ_x_at'
              exact ((continuousAt_apply i₂ _).comp ((continuousAt_apply i₁ _).comp ht)).add ih
        have hZ_entry : ContinuousAt
            (fun ρ ↦ ∑ j : ↥Z_I, (ψ ρ).2.2 j *
              Optimization.hessianMatrix (h j.1) (ψ ρ).1 i₁ i₂) ρ₀ :=
          Finset.induction_on (Finset.univ : Finset ↥Z_I)
            (by simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) ρ₀))
            fun j S hjS ih ↦ by
              simp_rw [Finset.sum_insert hjS]
              have ht : Tendsto (fun ρ ↦ Optimization.hessianMatrix (h j.1) (ψ ρ).1) (𝓝 ρ₀)
                  (𝓝 (Optimization.hessianMatrix (h j.1) (ψ ρ₀).1)) := by
                rw [hψ_x_eq₀]; exact (hcont_hess (hh_c2 j.1)).tendsto.comp hψ_x_at'
              have hj_at : ContinuousAt
                  (fun ρ ↦ (ψ ρ).2.2 j * Optimization.hessianMatrix (h j.1) (ψ ρ).1 i₁ i₂) ρ₀ :=
                ((continuousAt_apply j _).comp hω_at).mul
                  ((continuousAt_apply i₂ _).comp ((continuousAt_apply i₁ _).comp ht))
              exact hj_at.add ih
        exact (hf_entry.add (continuousAt_id.mul hP_entry)).add hZ_entry
      · rcases r₂ with i₂ | j₂
        · simp only [pathJacobianMatrix_def, Matrix.stabilizedSaddleMatrix_apply₁₂,
            activeJacMatrixOn_inl, hg_grad_const]
          exact continuousAt_const
        · simp only [pathJacobianMatrix_def, Matrix.stabilizedSaddleMatrix_apply₁₂,
            activeJacMatrixOn_inr]
          have ht : Tendsto (fun ρ ↦ gradient (h j₂.1) (ψ ρ).1) (𝓝 ρ₀)
              (𝓝 (gradient (h j₂.1) (ψ ρ₀).1)) := by
            rw [hψ_x_eq₀]; exact (hcont_grad (hh_c2 j₂.1)).tendsto.comp hψ_x_at'
          exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₁).continuousAt.tendsto.comp ht
      · rcases r₁ with i₁ | j₁
        · simp only [pathJacobianMatrix_def, Matrix.stabilizedSaddleMatrix_apply₂₁,
            activeJacMatrixOn_inl, hg_grad_const]
          exact continuousAt_const
        · simp only [pathJacobianMatrix_def, Matrix.stabilizedSaddleMatrix_apply₂₁,
            activeJacMatrixOn_inr]
          have ht : Tendsto (fun ρ ↦ gradient (h j₁.1) (ψ ρ).1) (𝓝 ρ₀)
              (𝓝 (gradient (h j₁.1) (ψ ρ₀).1)) := by
            rw [hψ_x_eq₀]; exact (hcont_grad (hh_c2 j₁.1)).tendsto.comp hψ_x_at'
          exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₂).continuousAt.tendsto.comp ht
      · simp only [pathJacobianMatrix_def, Matrix.stabilizedSaddleMatrix_apply₂₂,
          Matrix.zero_apply, neg_zero]
        exact continuousAt_const
    have hdet_cont : ContinuousAt
        (fun ρ ↦ (pathJacobianMatrix Z_E Z_I P_I f g h ρ (ψ ρ).1 (ψ ρ).2.2).det) ρ₀ := by
      simp_rw [Matrix.det_apply']
      refine Finset.induction_on (Finset.univ : Finset (Equiv.Perm _))
        (by simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) ρ₀))
        fun σ S hσS ih ↦ ?_
      simp_rw [Finset.sum_insert hσS]
      have hprod : ContinuousAt (fun ρ ↦ ∏ k,
          pathJacobianMatrix Z_E Z_I P_I f g h ρ (ψ ρ).1 (ψ ρ).2.2 (σ k) k) ρ₀ := by
        refine Finset.induction_on Finset.univ
          (by simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) ρ₀))
          fun k T hkT ihT ↦ ?_
        simp_rw [Finset.prod_insert hkT]
        exact ((continuousAt_apply k _).comp ((continuousAt_apply (σ k) _).comp hJ_cont)).mul ihT
      exact (continuousAt_const.mul hprod).add ih
    have hdet₀ : (pathJacobianMatrix Z_E Z_I P_I f g h ρ₀ (ψ ρ₀).1 (ψ ρ₀).2.2).det ≠ 0 := by
      have heq : (ψ ρ₀).1 = x ρ₀ ∧ (ψ ρ₀).2.2 = omega ρ₀ := by simp [hψ_self, Φ]
      rw [heq.1, heq.2]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 hJ₀').ne_zero
    filter_upwards [hdet_cont.eventually_ne hdet₀] with ρ hρdet
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hρdet)
  have hev_all : ∀ᶠ ρ in 𝓝 ρ₀, ρ ∈ U₀ ∧ ρ ∈ U₁ ∧ (ρ, ψ ρ) ∈ Ω ∧
      K (ρ, ψ ρ) = 0 ∧
      (∀ i : ↥Z_E, (ψ ρ).2.1 i / ρ ∈ Set.Ioo (-1) 1 ∧ (ψ ρ).2.1 i ∈ Set.Ioo (-ρ) ρ) ∧
      (∀ j : ↥Z_I, (ψ ρ).2.2 j / ρ ∈ Set.Ioo 0 1 ∧ (ψ ρ).2.2 j ∈ Set.Ioo 0 ρ) ∧
      (∀ i ∈ N_E, g i (ψ ρ).1 < 0) ∧ (∀ i ∈ P_E, 0 < g i (ψ ρ).1) ∧
      (∀ j ∈ N_I, h j (ψ ρ).1 < 0) ∧ (∀ j ∈ P_I, 0 < h j (ψ ρ).1) ∧
      IsUnit (pathJacobianMatrix Z_E Z_I P_I f g h ρ (ψ ρ).1 (ψ ρ).2.2) ∧
      StrictConvexOn ℝ Set.univ (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) ∧
      IsMinOn (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) Set.univ (x ρ) := by
    filter_upwards [hU₀_open.mem_nhds hρ₀_U₀, hU₁_open.mem_nhds hρ₀_U₁,
      hψ_tend.eventually (hΩ_open.mem_nhds hρ₀_Ω), hψ_root, hψ_lam_int, hψ_omega_int,
      hψ_NE, hψ_PE, hψ_NI, hψ_PI, hψ_J, hstrict, hmin]
      with ρ hU0 hU1 hOm hKr hl ho hNE hPE hNI hPI hJ hstr hm
    exact ⟨hU0, hU1, hOm, hKr.trans hK_root₀, hl, ho, hNE, hPE, hNI, hPI, hJ, hstr, hm⟩
  rcases _root_.mem_nhds_iff.1 hev_all with ⟨U, hU_sub, hU_open, hρ₀_U⟩
  have hx_eq_ψ : ∀ ρ ∈ U, (ψ ρ).1 = x ρ := fun ρ hρ ↦ by
    obtain ⟨hU0, _, hOm, hKr, hl, ho, hNE, hPE, hNI, hPI, _, hstr, hm⟩ := hU_sub hρ
    have hρpos : 0 < ρ := hU₀_pos hU0
    have hstat_ψ := isPathStationary_interior_of_pathSystemMap_eq_zero hρpos hpartEq hpartIn
      hNE hPE hNI hPI (fun i ↦ (hl i).2) (fun j ↦ (ho j).2) hKr
    have hmin_ψ : IsMinOn (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y))
        Set.univ (ψ ρ).1 :=
      (isMinOn_penalized_iff_exists_isPathStationary hρpos.le hf_conv hg_conv hg_conc hh_conv
        ((hΩ_sub hOm).2.1.differentiableAt (by norm_num))
        (fun i ↦ (hg_aff i).1.differentiable (by simp) (ψ ρ).1)
        (fun j ↦ ((hΩ_sub hOm).2.2 j).differentiableAt (by norm_num))).2
        ⟨_, _, hstat_ψ.1⟩
    exact hstr.eq_of_isMinOn hmin_ψ hm (mem_univ _) (mem_univ _)
  have hΦ_eq_ψ : ∀ ρ ∈ U, Φ ρ = ψ ρ := fun ρ hρ ↦ by
    obtain ⟨hU0, _, hOm, hKr, hl, ho, hNE, hPE, hNI, hPI, _, _, _⟩ := hU_sub hρ
    have hρpos : 0 < ρ := hU₀_pos hU0
    have hstat_ψ := isPathStationary_interior_of_pathSystemMap_eq_zero hρpos hpartEq hpartIn
      hNE hPE hNI hPI (fun i ↦ (hl i).2) (fun j ↦ (ho j).2) hKr
    have hxρ : (ψ ρ).1 = x ρ := hx_eq_ψ ρ hρ
    let s_ψ : ιEq → ℝ := fun i ↦
      if i ∈ N_E then -1 else if hi : i ∈ Z_E then (ψ ρ).2.1 ⟨i, hi⟩ / ρ else 1
    let t_ψ : ιIneq → ℝ := fun j ↦
      if j ∈ N_I then 0 else if hj : j ∈ Z_I then (ψ ρ).2.2 ⟨j, hj⟩ / ρ else 1
    have hstat_ψ' : IsPathStationary f g h ρ (x ρ) s_ψ t_ψ := hxρ ▸ hstat_ψ.1
    have hst_eq : s_ψ = s ρ ∧ t_ψ = t ρ := (hstU₀ ρ hU0).2 s_ψ t_ψ hstat_ψ'
    refine Prod.ext hxρ.symm (Prod.ext ?_ ?_)
    · ext i
      have hnotN : i.1 ∉ N_E := Finset.disjoint_right.1 hpartEq.1 i.2
      have hsi : s_ψ i.1 = s ρ i.1 := congr_fun hst_eq.1 i.1
      simp only [s_ψ, hnotN, ↓reduceIte, i.2, ↓reduceDIte] at hsi
      change ρ * s ρ i.1 = (ψ ρ).2.1 i
      rw [← hsi, mul_div_cancel₀ _ hρpos.ne']
    · ext j
      have hnotN : j.1 ∉ N_I := Finset.disjoint_right.1 hpartIn.1 j.2
      have hti : t_ψ j.1 = t ρ j.1 := congr_fun hst_eq.2 j.1
      simp only [t_ψ, hnotN, ↓reduceIte, j.2, ↓reduceDIte] at hti
      change ρ * t ρ j.1 = (ψ ρ).2.2 j
      rw [← hti, mul_div_cancel₀ _ hρpos.ne']
  have hU_sub_pos : U ⊆ Set.Ioi 0 := fun ρ hρ ↦ hU₀_pos (hU_sub hρ).1
  refine ⟨U, hU_open, hρ₀_U, hU_sub_pos, s, t, fun ρ hρ ↦ ?_, ?_⟩
  · obtain ⟨hU0, hU1, hOm, hKr, hl, ho, hNE, hPE, hNI, hPI, hJ, _, _⟩ := hU_sub hρ
    have hρpos : 0 < ρ := hU₀_pos hU0
    have hΦψ := hΦ_eq_ψ ρ hρ
    have hstat_ψ := isPathStationary_interior_of_pathSystemMap_eq_zero hρpos hpartEq hpartIn
      hNE hPE hNI hPI (fun i ↦ (hl i).2) (fun j ↦ (ho j).2) hKr
    have hxρ : (ψ ρ).1 = x ρ := hx_eq_ψ ρ hρ
    let s_ψ : ιEq → ℝ := fun i ↦
      if i ∈ N_E then -1 else if hi : i ∈ Z_E then (ψ ρ).2.1 ⟨i, hi⟩ / ρ else 1
    let t_ψ : ιIneq → ℝ := fun j ↦
      if j ∈ N_I then 0 else if hj : j ∈ Z_I then (ψ ρ).2.2 ⟨j, hj⟩ / ρ else 1
    have hst_eq : s_ψ = s ρ ∧ t_ψ = t ρ := (hstU₀ ρ hU0).2 s_ψ t_ψ (hxρ ▸ hstat_ψ.1)
    have hJρ : IsUnit (pathJacobianMatrix Z_E Z_I P_I f g h ρ (x ρ) (omega ρ)) := by
      have h22 : (ψ ρ).2.2 = omega ρ := by
        simpa [Φ] using (congrArg (fun p : W ↦ p.2.2) hΦψ).symm
      rwa [hxρ, h22] at hJ
    have hf_c2_ρ : ContDiffAt ℝ 2 f (x ρ) := hxρ ▸ (hΩ_sub hOm).2.1
    have hh_c2_ρ : ∀ j, ContDiffAt ℝ 2 (h j) (x ρ) := fun j ↦ hxρ ▸ (hΩ_sub hOm).2.2 j
    have hK_c1_Φ : ContDiffAt ℝ 1 K (ρ, Φ ρ) := by
      rw [hΦψ]; exact (hΩ_sub hOm).1
    have hi_ρ : (fderiv ℝ K (ρ, Φ ρ) ∘L ContinuousLinearMap.inr ℝ ℝ W).IsInvertible := by
      change (fderiv ℝ (pathSystemMap N_E Z_E P_E Z_I P_I f g h) (ρ, x ρ, lam ρ, omega ρ) ∘L
        ContinuousLinearMap.inr ℝ ℝ W).IsInvertible
      rw [fderiv_pathSystemMap_comp_inr hf_c2_ρ hg_conv hg_conc
        (fun i ↦ (hg_aff i).1.differentiable (by simp) (x ρ)) hh_c2_ρ (lam ρ) (omega ρ)]
      exact isInvertible_matrixToPathCLM_of_isUnit hJρ
    have hev_root_Φ : ∀ᶠ r in 𝓝 ρ, K (r, Φ r) = 0 := by
      filter_upwards [hU_open.mem_nhds hρ] with r hr
      rw [hΦ_eq_ψ r hr]
      exact (hU_sub hr).2.2.2.1
    have hΦ_deriv : HasDerivAt Φ (pathODERHS N_E Z_E P_E Z_I P_I f g h ρ (x ρ) (omega ρ)) ρ := by
      have hΦ_at : ContinuousAt Φ ρ :=
        (hψ_c1.continuousOn.continuousAt (hU₁_open.mem_nhds hU1)).congr_of_eventuallyEq
          (by filter_upwards [hU_open.mem_nhds hρ] with r hr; exact hΦ_eq_ψ r hr)
      have hderiv_raw := hasDerivAt_of_implicit_root hK_c1_Φ
        (by rw [hΦψ]; exact hKr) hi_ρ rfl hΦ_at hev_root_Φ
      convert hderiv_raw using 1
      change pathODERHS N_E Z_E P_E Z_I P_I f g h ρ (x ρ) (omega ρ) =
        -((fderiv ℝ (pathSystemMap N_E Z_E P_E Z_I P_I f g h) (ρ, x ρ, lam ρ, omega ρ) ∘L
            ContinuousLinearMap.inr ℝ ℝ W).inverse
          ((fderiv ℝ (pathSystemMap N_E Z_E P_E Z_I P_I f g h) (ρ, x ρ, lam ρ, omega ρ) ∘L
            ContinuousLinearMap.inl ℝ ℝ W) 1))
      rw [fderiv_pathSystemMap_comp_inl hf_c2_ρ hg_conv hg_conc
        (fun i ↦ (hg_aff i).1.differentiable (by simp) (x ρ)) hh_c2_ρ (lam ρ) (omega ρ),
        fderiv_pathSystemMap_comp_inr hf_c2_ρ hg_conv hg_conc
          (fun i ↦ (hg_aff i).1.differentiable (by simp) (x ρ)) hh_c2_ρ (lam ρ) (omega ρ),
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
      exact pathODERHS_eq_neg_inverse hJρ
    rcases hstat_ψ with ⟨_, hs_int_ψ, ht_int_ψ, hNE_ψ, hZE_ψ, hPE_ψ, hNI_ψ, hZI_ψ, hPI_ψ⟩
    refine ⟨(hstU₀ ρ hU0).1, (hstU₀ ρ hU0).2, hxρ ▸ hNE_ψ, hxρ ▸ hZE_ψ, hxρ ▸ hPE_ψ,
      hxρ ▸ hNI_ψ, hxρ ▸ hZI_ψ, hxρ ▸ hPI_ψ, ?_, ?_, hJρ, hΦ_deriv⟩
    · intro i; rw [← hst_eq.1]; exact hs_int_ψ i
    · intro j; rw [← hst_eq.2]; exact ht_int_ψ j
  · refine (hψ_c1.mono fun ρ hρ ↦ (hU_sub hρ).2.1).congr fun ρ hρ ↦ ?_
    exact hΦ_eq_ψ ρ hρ

/-- **Path-following ODE (global coercive / strictly convex form)**: when `E_ρ` is coercive and
strictly convex for every `ρ > 0`, the solution path `x : ℝ → EuclideanSpace ℝ ι` minimizing `E_ρ`
satisfies the path-following ODE `d/dρ (x, λ_{Z_E}, ω_{Z_I}) = -(∂_{x,λ,ω} k)⁻¹ ∂_ρ k` near any
`ρ₀ > 0` at which `f, h` are `C²`, `g` is affine, `pathJacobianMatrix` is nonsingular, and the
active multipliers lie in the interior of their subdifferentials. -/
theorem solutionPath_hasDerivAt_ode
    {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq] [Fintype ιIneq]
    [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {x : ℝ → EuclideanSpace ℝ ι} {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hh_conv : ∀ j, ConvexOn ℝ Set.univ (h j))
    (hf_c2 : ContDiffAt ℝ 2 f (x ρ₀)) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) (x ρ₀))
    (hh_c2 : ∀ j, ContDiffAt ℝ 2 (h j) (x ρ₀))
    (hcoerc : ∀ ρ > 0, Tendsto (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y))
      (cocompact (EuclideanSpace ℝ ι)) atTop)
    (hstrict : ∀ ρ > 0, StrictConvexOn ℝ Set.univ
      (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)))
    (hmin : ∀ ρ > 0,
      IsMinOn (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) Set.univ (x ρ))
    {s₀ : ιEq → ℝ} {t₀ : ιIneq → ℝ}
    (hstat₀ : IsPathStationary f g h ρ₀ (x ρ₀) s₀ t₀)
    (hs₀_int : ∀ i ∈ zeroEqSet g (x ρ₀), s₀ i ∈ Set.Ioo (-1) 1)
    (ht₀_int : ∀ j ∈ zeroIneqSet h (x ρ₀), t₀ j ∈ Set.Ioo 0 1)
    (hJ₀ : IsUnit (pathJacobianMatrix (zeroEqSet g (x ρ₀)) (zeroIneqSet h (x ρ₀))
      (posIneqSet h (x ρ₀)) f g h ρ₀ (x ρ₀)
      (fun j : ↥(zeroIneqSet h (x ρ₀)) ↦ ρ₀ * t₀ j.1))) :
    let N_E := negEqSet g (x ρ₀)
    let Z_E := zeroEqSet g (x ρ₀)
    let P_E := posEqSet g (x ρ₀)
    let N_I := negIneqSet h (x ρ₀)
    let Z_I := zeroIneqSet h (x ρ₀)
    let P_I := posIneqSet h (x ρ₀)
    ∃ U : Set ℝ, IsOpen U ∧ ρ₀ ∈ U ∧ U ⊆ Set.Ioi 0 ∧
      ∃ (s : ℝ → ιEq → ℝ) (t : ℝ → ιIneq → ℝ),
        (∀ ρ ∈ U, IsPathStationary f g h ρ (x ρ) (s ρ) (t ρ) ∧
          (∀ s' t', IsPathStationary f g h ρ (x ρ) s' t' → s' = s ρ ∧ t' = t ρ) ∧
          negEqSet g (x ρ) = N_E ∧ zeroEqSet g (x ρ) = Z_E ∧ posEqSet g (x ρ) = P_E ∧
          negIneqSet h (x ρ) = N_I ∧ zeroIneqSet h (x ρ) = Z_I ∧ posIneqSet h (x ρ) = P_I ∧
          (∀ i : ↥Z_E, s ρ i.1 ∈ Set.Ioo (-1) 1) ∧
          (∀ j : ↥Z_I, t ρ j.1 ∈ Set.Ioo 0 1) ∧
          IsUnit (pathJacobianMatrix Z_E Z_I P_I f g h ρ (x ρ) (fun j : ↥Z_I ↦ ρ * t ρ j.1)) ∧
          HasDerivAt (fun r ↦ (x r, fun i : ↥Z_E ↦ r * s r i.1, fun j : ↥Z_I ↦ r * t r j.1))
            (pathODERHS N_E Z_E P_E Z_I P_I f g h ρ (x ρ) (fun j : ↥Z_I ↦ ρ * t ρ j.1)) ρ) ∧
        ContDiffOn ℝ 1
          (fun r ↦ (x r, fun i : ↥Z_E ↦ r * s r i.1, fun j : ↥Z_I ↦ r * t r j.1)) U := by
  have hx_cont : ContinuousOn x (Set.Ioi 0) :=
    continuousOn_solutionPath_Ioi
      (continuousOn_univ.1 (by rw [← interior_univ]; exact hf_conv.continuousOn_interior))
      (fun i ↦
        (affine_regularity_of_differentiableAt (hg_conv i) (hg_conc i) (hg_diff i)).1.continuous)
      (fun j ↦ continuousOn_univ.1
        (by rw [← interior_univ]; exact (hh_conv j).continuousOn_interior))
      hcoerc hstrict hmin
  exact solutionPath_hasDerivAt_ode_of_isMinOn hρ₀ (isOpen_Ioi.mem_nhds hρ₀) hx_cont
    hf_conv hg_conv hg_conc hh_conv hf_c2 hg_diff hh_c2
    (Filter.Eventually.mono (Ioi_mem_nhds hρ₀) fun ρ hρ ↦ hstrict ρ hρ)
    (Filter.Eventually.mono (Ioi_mem_nhds hρ₀) fun ρ hρ ↦ hmin ρ hρ)
    hstat₀ hs₀_int ht₀_int hJ₀

end SolutionPathODE

end Papers.arxiv_1201_3593
