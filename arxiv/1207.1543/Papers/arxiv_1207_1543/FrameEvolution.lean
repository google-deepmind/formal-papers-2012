module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Önder Gökmen Yıldız, Murat Tosun, Sıddıka
   Özkaldı Karakuş, "A note on inextensible flows of curves in E^n", arXiv:1207.1543 (v1),
   https://arxiv.org/abs/1207.1543. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1207_1543.InextensibleFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Time Evolution of the Moving Frenet Frame under Inextensible Flows

This module formalizes Lemma 3.5 and equation (3.5) (`main.tex`, lines 340–475) of Yıldız,
Tosun, and Karakuş (`arXiv:1207.1543v1`), determining the time derivatives
$\frac{\partial V_i}{\partial t}$ of the moving Frenet frame $\{V_0, \dots, V_{n-1}\}$ along an
arclength-parametrized ($v = 1$) curve flow $\frac{\partial \alpha}{\partial t} =
\sum_{i=0}^{n-1} f_i V_i$ in $E^n$:

1. **Tangential-variation and frame-rotation coefficients**:
   - `frenetFlowCoeff f k i s t` ($A_i(s, t) = f_{i-1} k_{i-1} + \partial_s f_i - f_{i+1} k_i$
     for $1 \le i < n - 1$, and $A_{n-1}(s, t) = f_{n-2} k_{n-2} + \partial_s f_{n-1}$).
   - `frameRotationCoeff V k j s t` ($\Psi_{kj}(s, t) = \langle \partial_t V_j, V_k \rangle$),
     skew-symmetry $\Psi_{kj} = -\Psi_{jk}$, diagonal vanishing $\Psi_{jj} = 0$, and
     $\Psi_{0, j} = -A_j$ for $1 \le j < n$.
2. **Automatic unit-speed consequences**: `curveSpeed_eq_one_of_isMovingFrenetFrameOn`,
   `partialU_frenet_zero_eq_of_isMovingFrenetFrameOn`, and `differentiableAt_frenet_zero_t`,
   showing that unit speed on $I \times T$ automatically implies inextensibility
   $\partial_s f_0 = f_1 k_0$ and time-differentiability of $V_0$.
3. **Time derivatives of the moving Frenet frame (Lemma 3.5)**:
   - `partialT_frenet_zero`, `partialT_frenet_zero_split`, and expanded
     `partialT_frenet_zero_eq`.
   - `partialT_frenet_middle` and expanded `partialT_frenet_middle_eq` for $0 < j < n - 1$.
   - `partialT_frenet_last` and expanded `partialT_frenet_last_eq` for $V_{n-1}$.

## Main declarations

- `Papers.arxiv_1207_1543.frenetFlowCoeff`: tangential-variation coefficients $A_i$.
- `Papers.arxiv_1207_1543.frameRotationCoeff`,
  `Papers.arxiv_1207_1543.frameRotationCoeff_skew`: frame rotation coefficients $\Psi_{kj}$ and
  their skew-symmetry.
- `Papers.arxiv_1207_1543.partialT_frenet_zero`,
  `Papers.arxiv_1207_1543.partialT_frenet_zero_eq`: Lemma 3.5 formula for $\partial_t V_0$.
- `Papers.arxiv_1207_1543.partialT_frenet_middle`,
  `Papers.arxiv_1207_1543.partialT_frenet_middle_eq`: Lemma 3.5 formula for $\partial_t V_j$.
- `Papers.arxiv_1207_1543.partialT_frenet_last`,
  `Papers.arxiv_1207_1543.partialT_frenet_last_eq`: Lemma 3.5 formula for $\partial_t V_{n-1}$.

## Source correspondence

- `arXiv:1207.1543v1` (`main.tex`), Section 3 (`Lemma 3.5`, lines 344–450):
  - Equation (3.5) and orthogonality relations: `frameRotationCoeff`,
    `frameRotationCoeff_skew`, `frameRotationCoeff_self`, `frameRotationCoeff_zero_right`.
  - First Frenet frame time derivative $\partial_t V_1$: `partialT_frenet_zero`,
    `partialT_frenet_zero_split`, `partialT_frenet_zero_eq`.
  - Interior Frenet frame time derivative $\partial_t V_j$ ($1 < j < n$): `partialT_frenet_middle`,
    `partialT_frenet_middle_eq`.
  - Final Frenet frame time derivative $\partial_t V_n$: `partialT_frenet_last`,
    `partialT_frenet_last_eq`.

## Formalization notes

In `main.tex` line 359, the dummy summation index in the statement of Lemma 3.5 for $\partial_t V_j$
contains a typographical misprint $k \neq i$ where the proof (line 432) and mathematics require
$k \neq j$. All formulas in this module formalize the exact mathematical statement ($k \neq j$).
See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_1207_1543

section FrameCoefficients

/-- Tangential-variation coefficient $A_i(s, t)$ appearing in $\frac{\partial V_0}{\partial t}$
(in $1$-based notation $A_{i+1} = f_i k_i + \partial_s f_{i+1} - f_{i+2} k_{i+1}$ for
$1 \le i < n - 1$, and $A_n = f_{n-1} k_{n-1} + \partial_s f_n$ for $i = n - 1$, with $A_0 = 0$). -/
noncomputable def frenetFlowCoeff {n : ℕ} (f : Fin n → ℝ → ℝ → ℝ) (k : ℕ → ℝ → ℝ → ℝ)
    (i : Fin n) (s t : ℝ) : ℝ :=
  if _ : 0 < i.val then
    f ⟨i.val - 1, by omega⟩ s t * k (i.val - 1) s t + partialU (f i) s t -
      if hip : i.val + 1 < n then f ⟨i.val + 1, hip⟩ s t * k i.val s t else 0
  else 0

/-- Definitional unfolding of `frenetFlowCoeff`. -/
lemma frenetFlowCoeff_def {n : ℕ} (f : Fin n → ℝ → ℝ → ℝ) (k : ℕ → ℝ → ℝ → ℝ)
    (i : Fin n) (s t : ℝ) :
    frenetFlowCoeff f k i s t =
      if _ : 0 < i.val then
        f ⟨i.val - 1, by omega⟩ s t * k (i.val - 1) s t + partialU (f i) s t -
          if hip : i.val + 1 < n then f ⟨i.val + 1, hip⟩ s t * k i.val s t else 0
      else 0 :=
  rfl

/-- At index $0$ ($0 < n$), `frenetFlowCoeff` vanishes. -/
@[simp, grind =]
lemma frenetFlowCoeff_zero {n : ℕ} (h0 : 0 < n) (f : Fin n → ℝ → ℝ → ℝ) (k : ℕ → ℝ → ℝ → ℝ)
    (s t : ℝ) :
    frenetFlowCoeff f k ⟨0, h0⟩ s t = 0 := by
  simp [frenetFlowCoeff_def]

/-- Interior tangential-variation coefficient ($0 < i < n - 1$):
$A_i = f_{i-1} k_{i-1} + \partial_s f_i - f_{i+1} k_i$. -/
lemma frenetFlowCoeff_middle {n : ℕ} (f : Fin n → ℝ → ℝ → ℝ) (k : ℕ → ℝ → ℝ → ℝ)
    (i : Fin n) (hi0 : 0 < i.val) (hin : i.val + 1 < n) (s t : ℝ) :
    frenetFlowCoeff f k i s t =
      f ⟨i.val - 1, by omega⟩ s t * k (i.val - 1) s t + partialU (f i) s t -
        f ⟨i.val + 1, hin⟩ s t * k i.val s t := by
  simp [frenetFlowCoeff_def, hi0, hin]

/-- Final tangential-variation coefficient ($2 \le n$):
$A_{n-1} = f_{n-2} k_{n-2} + \partial_s f_{n-1}$. -/
lemma frenetFlowCoeff_last {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ → ℝ → ℝ) (k : ℕ → ℝ → ℝ → ℝ)
    (s t : ℝ) :
    frenetFlowCoeff f k ⟨n - 1, by omega⟩ s t =
      f ⟨n - 2, by omega⟩ s t * k (n - 2) s t + partialU (f ⟨n - 1, by omega⟩) s t := by
  have hi0 : 0 < (⟨n - 1, by omega⟩ : Fin n).val := by dsimp; omega
  have hin : ¬((⟨n - 1, by omega⟩ : Fin n).val + 1 < n) := by dsimp; omega
  have hval : (⟨n - 1, by omega⟩ : Fin n).val - 1 = n - 2 := by dsimp; omega
  simp [frenetFlowCoeff_def, hi0, hin, hval]

/-- Frame rotation coefficient
$\Psi_{k j}(s, t) = \left\langle \frac{\partial V_j}{\partial t}(s, t),
V_k(s, t) \right\rangle$. -/
noncomputable def frameRotationCoeff {n : ℕ}
    (V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (k j : Fin n) (s t : ℝ) : ℝ :=
  ⟪partialT (V j) s t, V k s t⟫

/-- Definitional unfolding of `frameRotationCoeff`. -/
lemma frameRotationCoeff_def {n : ℕ}
    (V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (k j : Fin n) (s t : ℝ) :
    frameRotationCoeff V k j s t = ⟪partialT (V j) s t, V k s t⟫ :=
  rfl

/-- Skew-symmetry of the frame rotation coefficients: $\Psi_{k j}(s, t) = -\Psi_{j k}(s, t)$
whenever $t' \mapsto V_j(s, t')$ and $t' \mapsto V_k(s, t')$ are differentiable at $t$ and
$\langle V_j(s, t'), V_k(s, t') \rangle$ is locally constant near $t$. -/
theorem frameRotationCoeff_skew {n : ℕ}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k j : Fin n} {s t : ℝ}
    (hj : DifferentiableAt ℝ (fun t' ↦ V j s t') t)
    (hk : DifferentiableAt ℝ (fun t' ↦ V k s t') t)
    (hconst : (fun t' ↦ ⟪V j s t', V k s t'⟫) =ᶠ[nhds t] fun _ ↦ ⟪V j s t, V k s t⟫) :
    frameRotationCoeff V k j s t = -frameRotationCoeff V j k s t := by
  have hd : HasDerivAt (fun t' ↦ ⟪V j s t', V k s t'⟫)
      (⟪V j s t, partialT (V k) s t⟫ + ⟪partialT (V j) s t, V k s t⟫) t :=
    hj.hasDerivAt.inner ℝ hk.hasDerivAt
  have h0 := hd.unique ((hasDerivAt_const t ⟪V j s t, V k s t⟫).congr_of_eventuallyEq hconst)
  rw [real_inner_comm (partialT (V k) s t) (V j s t)] at h0
  rw [frameRotationCoeff_def, frameRotationCoeff_def]
  linarith

/-- Diagonal frame rotation coefficients vanish: $\Psi_{j j}(s, t) = 0$. -/
theorem frameRotationCoeff_self {n : ℕ}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {j : Fin n} {s t : ℝ}
    (hj : DifferentiableAt ℝ (fun t' ↦ V j s t') t)
    (hconst : (fun t' ↦ ⟪V j s t', V j s t'⟫) =ᶠ[nhds t] fun _ ↦ ⟪V j s t, V j s t⟫) :
    frameRotationCoeff V j j s t = 0 := by
  have hskew := frameRotationCoeff_skew hj hj hconst
  linarith

end FrameCoefficients

section UnitSpeedConsequences

/-- Any curve family admitting a moving Frenet frame on $I$ at time $t$ has unit speed
`curveSpeed α s t = 1` at every $s \in I$. -/
theorem curveSpeed_eq_one_of_isMovingFrenetFrameOn {n : ℕ} (h0 : 0 < n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I : Set ℝ} {s t : ℝ} (hs : s ∈ I)
    (hF : IsMovingFrenetFrameOn (fun s' ↦ α s' t)
      (fun i s' ↦ V i s' t) (fun m s' ↦ k m s' t) I) :
    curveSpeed α s t = 1 := by
  rw [curveSpeed_def, partialU_def, ← hF.frenet_zero_eq_deriv h0 hs, hF.norm_eq_one ⟨0, h0⟩ hs]

/-- Along a $C^2$ family of unit-speed curves ($n > 0$) with a moving Frenet frame on $I \times T$,
the tangent vector $V_0(s, t)$ is time-differentiable at every $t \in \mathrm{interior}(T)$. -/
theorem differentiableAt_frenet_zero_t {n : ℕ} (h0 : 0 < n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I) :
    DifferentiableAt ℝ (fun t' ↦ V ⟨0, h0⟩ s t') t := by
  have hev : (fun t' ↦ partialU α s t') =ᶠ[nhds t] fun t' ↦ V ⟨0, h0⟩ s t' := by
    filter_upwards [isOpen_interior.mem_nhds ht] with t' ht'
    exact ((hF t' (interior_subset ht')).frenet_zero_eq_deriv h0 hs).symm
  exact (hasDerivAt_partialU_t hα).differentiableAt.congr_of_eventuallyEq hev.symm

/-- Along a $C^2$ family of unit-speed curves ($n \ge 2$) with a moving Frenet frame and flow
decomposition on $I \times T$, inextensibility holds automatically at $(s, t) \in
\mathrm{interior}(I) \times \mathrm{interior}(T)$ and yields
$\partial_s f_0(s, t) = f_1(s, t) k_0(s, t)$. -/
theorem partialU_frenet_zero_eq_of_isMovingFrenetFrameOn {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hflow : IsCurveFlowDecomposition α V f I T) :
    partialU (f ⟨0, by omega⟩) s t = f ⟨1, by omega⟩ s t * k 0 s t := by
  have hsI : s ∈ I := interior_subset hs
  have htT : t ∈ T := interior_subset ht
  have hv_one : ∀ u ∈ I, ∀ t' ∈ T, curveSpeed α u t' = 1 :=
    fun u hu t' ht' ↦ curveSpeed_eq_one_of_isMovingFrenetFrameOn (by omega) hu (hF t' ht')
  have hreparam : IsReparamFrenetFrameOn α V k I T :=
    (isReparamFrenetFrameOn_iff_isMovingFrenetFrameOn_of_speed_one hv_one).mpr hF
  have hdv : partialT (curveSpeed α) s t = 0 := by
    have hev : (fun t' ↦ curveSpeed α s t') =ᶠ[nhds t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_interior.mem_nhds ht] with t' ht'
      exact hv_one s hsI t' (interior_subset ht')
    rw [partialT_def, hev.deriv_eq, deriv_const]
  have hpos : 0 < curveSpeed α s t := by
    rw [hv_one s hsI t htT]
    exact one_pos
  have heq := partialT_curveSpeed_eq hn hs htT hα hpos hreparam hflow
  rw [hdv, hv_one s hsI t htT, mul_one] at heq
  linarith

/-- Differentiability of each scalar flow speed $s' \mapsto f_i(s', t)$ at an interior point
$s \in \mathrm{interior}(I)$ along a $C^2$ unit-speed flow. -/
theorem differentiableAt_coeff_of_isMovingFrenetFrameOn {n : ℕ} (h0 : 0 < n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ T)
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hflow : IsCurveFlowDecomposition α V f I T) :
    ∀ i : Fin n, DifferentiableAt ℝ (fun s' ↦ f i s' t) s := by
  have hv_one : ∀ u ∈ I, ∀ t' ∈ T, curveSpeed α u t' = 1 :=
    fun u hu t' ht' ↦ curveSpeed_eq_one_of_isMovingFrenetFrameOn h0 hu (hF t' ht')
  have hreparam : IsReparamFrenetFrameOn α V k I T :=
    (isReparamFrenetFrameOn_iff_isMovingFrenetFrameOn_of_speed_one hv_one).mpr hF
  exact differentiableAt_coeff_of_flow hs ht hα hreparam hflow

end UnitSpeedConsequences

section FrameTimeDerivatives

private lemma sum_frenetMatrix_col {n : ℕ} (f : Fin n → ℝ) (k : ℕ → ℝ) (r : Fin n) :
    ∑ i : Fin n, f i * frenetMatrix n k i r =
      (if hr0 : 0 < r.val then f ⟨r.val - 1, by omega⟩ * k (r.val - 1) else 0) -
        if hrn : r.val + 1 < n then f ⟨r.val + 1, hrn⟩ * k r.val else 0 := by
  by_cases hr0 : 0 < r.val <;> by_cases hrn : r.val + 1 < n
  · let rm : Fin n := ⟨r.val - 1, by omega⟩
    let rp : Fin n := ⟨r.val + 1, hrn⟩
    have hne : rm ≠ rp := by
      intro h
      have hv := congrArg Fin.val h
      simp only [rm, rp] at hv
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rm),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ rp⟩)]
    have hrem : ∑ i ∈ (Finset.univ.erase rm).erase rp, f i * frenetMatrix n k i r = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      have hi_rp : i.val ≠ r.val + 1 := fun hv ↦ hi.1 (Fin.ext hv)
      have hi_rm : i.val ≠ r.val - 1 := fun hv ↦ hi.2.1 (Fin.ext hv)
      rw [frenetMatrix_apply_of_ne n k i r (by omega) hi_rp, mul_zero]
    rw [hrem, add_zero, frenetMatrix_apply_succ_right n k rm r (by simp [rm]; omega),
      frenetMatrix_apply_succ_left n k rp r (by simp [rp])]
    simp only [hr0, hrn, ↓reduceDIte, rm, rp]
    ring
  · let rm : Fin n := ⟨r.val - 1, by omega⟩
    rw [Finset.sum_eq_single rm]
    · rw [frenetMatrix_apply_succ_right n k rm r (by simp [rm]; omega)]
      simp [rm, hr0, hrn]
    · intro i _ hi
      have hi_rm : i.val ≠ r.val - 1 := fun hv ↦ hi (Fin.ext hv)
      rw [frenetMatrix_apply_of_ne n k i r (by omega) (by omega), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · let rp : Fin n := ⟨r.val + 1, hrn⟩
    rw [Finset.sum_eq_single rp]
    · rw [frenetMatrix_apply_succ_left n k rp r (by simp [rp])]
      simp [rp, hr0, hrn]
    · intro i _ hi
      have hi_rp : i.val ≠ r.val + 1 := fun hv ↦ hi (Fin.ext hv)
      rw [frenetMatrix_apply_of_ne n k i r (by omega) hi_rp, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hzero : ∑ i : Fin n, f i * frenetMatrix n k i r = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [frenetMatrix_apply_of_ne n k i r (by omega) (by omega), mul_zero]
    rw [hzero]
    simp [hr0, hrn]

/-- Time derivative of the first Frenet vector along a $C^2$ unit-speed curve flow ($n \ge 2$):
$$\frac{\partial V_0}{\partial t}(s, t) = \sum_{i=0}^{n-1} A_i(s, t) V_i(s, t).$$ -/
theorem partialT_frenet_zero {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hflow : IsCurveFlowDecomposition α V f I T) :
    partialT (V ⟨0, by omega⟩) s t =
      ∑ i : Fin n, frenetFlowCoeff f k i s t • V i s t := by
  have hsI : s ∈ I := interior_subset hs
  have htT : t ∈ T := interior_subset ht
  have hf : ∀ i : Fin n, DifferentiableAt ℝ (fun s' ↦ f i s' t) s :=
    differentiableAt_coeff_of_isMovingFrenetFrameOn (by omega) hs htT hα hF hflow
  have hinext : partialU (f ⟨0, by omega⟩) s t = f ⟨1, by omega⟩ s t * k 0 s t :=
    partialU_frenet_zero_eq_of_isMovingFrenetFrameOn hn hs ht hα hF hflow
  have ht_ev : (fun t' ↦ V ⟨0, by omega⟩ s t') =ᶠ[nhds t] fun t' ↦ partialU α s t' := by
    filter_upwards [isOpen_interior.mem_nhds ht] with t' ht'
    exact (hF t' (interior_subset ht')).2.1 (by omega) s hsI
  have hT_V0 : partialT (V ⟨0, by omega⟩) s t = partialU (partialT α) s t := by
    rw [partialT_def, ht_ev.deriv_eq, ← partialT_def, partialT_partialU_eq_partialU_partialT hα]
  have hflow_ev : (fun s' ↦ partialT α s' t) =ᶠ[nhds s]
      fun s' ↦ ∑ i : Fin n, f i s' t • V i s' t := by
    filter_upwards [isOpen_interior.mem_nhds hs] with s' hs'
    exact hflow s' (interior_subset hs') t htT
  have hsum_deriv : HasDerivAt (fun s' ↦ ∑ i : Fin n, f i s' t • V i s' t)
      (∑ i : Fin n, (partialU (f i) s t • V i s t +
        f i s t • ∑ j : Fin n, frenetMatrix n (fun m ↦ k m s t) i j • V j s t)) s := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hf i).hasDerivAt.smul ((hF t htT).2.2.1 i s hsI)).congr_deriv (add_comm _ _)
  have hU_flow : partialU (partialT α) s t =
      ∑ i : Fin n, (partialU (f i) s t • V i s t +
        f i s t • ∑ j : Fin n, frenetMatrix n (fun m ↦ k m s t) i j • V j s t) := by
    rw [partialU_def, hflow_ev.deriv_eq, hsum_deriv.deriv]
  rw [hT_V0, (hF t htT).eq_sum_inner_smul hsI (partialU (partialT α) s t)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [hU_flow, inner_sum]
  have hterm : ∀ i : Fin n,
      ⟪V r s t, partialU (f i) s t • V i s t +
        f i s t • ∑ j : Fin n, frenetMatrix n (fun m ↦ k m s t) i j • V j s t⟫ =
      (if i = r then partialU (f r) s t else 0) +
        f i s t * frenetMatrix n (fun m ↦ k m s t) i r := by
    intro i
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sum]
    have h1 : partialU (f i) s t * ⟪V r s t, V i s t⟫ =
        if i = r then partialU (f r) s t else 0 := by
      split_ifs with hir
      · rw [hir, (hF t htT).inner_self r hsI, mul_one]
      · rw [(hF t htT).inner_of_ne (Ne.symm hir) hsI, mul_zero]
    have h2 : ∑ j : Fin n, ⟪V r s t, frenetMatrix n (fun m ↦ k m s t) i j • V j s t⟫ =
        frenetMatrix n (fun m ↦ k m s t) i r := by
      rw [Finset.sum_eq_single r]
      · rw [real_inner_smul_right, (hF t htT).inner_self r hsI, mul_one]
      · intro j _ hj
        rw [real_inner_smul_right, (hF t htT).inner_of_ne hj.symm hsI, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ r (fun _ ↦ partialU (f r) s t)]
  simp only [Finset.mem_univ, ↓reduceIte,
    sum_frenetMatrix_col (fun i ↦ f i s t) (fun m ↦ k m s t) r]
  by_cases hr0 : 0 < r.val
  · simp only [frenetFlowCoeff_def, hr0, ↓reduceDIte]
    ring
  · have hrv0 : r.val = 0 := Nat.eq_zero_of_not_pos hr0
    have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hrv0
    have h1n : 1 < n := by omega
    rw [hr_eq]
    simp [frenetFlowCoeff_def, hinext, h1n]

/-- Split form of the time derivative of $V_0$, separating the interior sum ($1 \le i < n - 1$)
from the terminal $V_{n-1}$ term ($n \ge 2$). -/
theorem partialT_frenet_zero_split {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hflow : IsCurveFlowDecomposition α V f I T) :
    partialT (V ⟨0, by omega⟩) s t =
      (∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨n - 1, by omega⟩,
        frenetFlowCoeff f k i s t • V i s t) +
      frenetFlowCoeff f k ⟨n - 1, by omega⟩ s t • V ⟨n - 1, by omega⟩ s t := by
  rw [partialT_frenet_zero hn hs ht hα hF hflow]
  let i0 : Fin n := ⟨0, by omega⟩
  let il : Fin n := ⟨n - 1, by omega⟩
  have h0l : i0 ≠ il := by
    intro h
    have hv := congrArg Fin.val h
    simp only [i0, il] at hv
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0l.symm, Finset.mem_univ il⟩)]
  simp only [i0, il, frenetFlowCoeff_zero, zero_smul, zero_add]
  rw [add_comm]

/-- Expanded-coefficient form of the time derivative of $V_0$ ($n \ge 2$):
$$\frac{\partial V_0}{\partial t}(s, t) =
  \sum_{m=0}^{n-3} \left(f_m k_m + \frac{\partial f_{m+1}}{\partial s}
    - f_{m+2} k_{m+1}\right) V_{m+1}
  + \left(f_{n-2} k_{n-2} + \frac{\partial f_{n-1}}{\partial s}\right) V_{n-1}.$$ -/
theorem partialT_frenet_zero_eq {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hflow : IsCurveFlowDecomposition α V f I T) :
    partialT (V ⟨0, by omega⟩) s t =
      (∑ m : Fin (n - 2),
        (f ⟨m.val, by omega⟩ s t * k m.val s t +
          arcLengthDeriv α (f ⟨m.val + 1, by omega⟩) s t -
          f ⟨m.val + 2, by omega⟩ s t * k (m.val + 1) s t) • V ⟨m.val + 1, by omega⟩ s t) +
      (f ⟨n - 2, by omega⟩ s t * k (n - 2) s t +
        arcLengthDeriv α (f ⟨n - 1, by omega⟩) s t) • V ⟨n - 1, by omega⟩ s t := by
  have hsI : s ∈ I := interior_subset hs
  have htT : t ∈ T := interior_subset ht
  have hv1 : curveSpeed α s t = 1 :=
    curveSpeed_eq_one_of_isMovingFrenetFrameOn (by omega) hsI (hF t htT)
  rw [partialT_frenet_zero_split hn hs ht hα hF hflow, frenetFlowCoeff_last hn]
  congr 1
  · let e : Fin (n - 2) → Fin n := fun m ↦ ⟨m.val + 1, by omega⟩
    have he_inj : Function.Injective e := by
      intro a b hab
      exact Fin.ext (by have := congrArg Fin.val hab; dsimp [e] at this; omega)
    have himg : Finset.univ.image e =
        (Finset.univ.erase ⟨0, by omega⟩).erase ⟨n - 1, by omega⟩ := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, e]
      constructor
      · rintro ⟨m, rfl⟩
        refine ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega), trivial⟩
      · rintro ⟨hnl, hn0, -⟩
        have hiv0 : i.val ≠ 0 := fun h ↦ hn0 (Fin.ext h)
        have hivl : i.val ≠ n - 1 := fun h ↦ hnl (Fin.ext h)
        refine ⟨⟨i.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [← himg, Finset.sum_image (fun a _ b _ h ↦ he_inj h)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm0 : 0 < (e m).val := by dsimp [e]; omega
    have hmn : (e m).val + 1 < n := by dsimp [e]; omega
    rw [frenetFlowCoeff_middle f k (e m) hm0 hmn s t]
    simp only [e, Nat.add_sub_cancel, arcLengthDeriv_of_curveSpeed_eq_one hv1]
  · simp [arcLengthDeriv_of_curveSpeed_eq_one hv1]

/-- Off-diagonal entry $\Psi_{0, j}(s, t) = -A_j(s, t)$ ($0 < j < n$) of the frame rotation
matrix along a $C^2$ unit-speed curve flow. -/
theorem frameRotationCoeff_zero_right {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hflow : IsCurveFlowDecomposition α V f I T)
    {j : Fin n} (hj_diff : DifferentiableAt ℝ (fun t' ↦ V j s t') t)
    (hj0 : 0 < j.val) :
    frameRotationCoeff V ⟨0, by omega⟩ j s t = -frenetFlowCoeff f k j s t := by
  have hsI : s ∈ I := interior_subset hs
  have htT : t ∈ T := interior_subset ht
  have hj0_ne : j ≠ ⟨0, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have h0_diff : DifferentiableAt ℝ (fun t' ↦ V ⟨0, by omega⟩ s t') t :=
    differentiableAt_frenet_zero_t (by omega) hsI ht hα hF
  have hconst : (fun t' ↦ ⟪V j s t', V ⟨0, by omega⟩ s t'⟫) =ᶠ[nhds t]
      fun _ ↦ ⟪V j s t, V ⟨0, by omega⟩ s t⟫ := by
    filter_upwards [isOpen_interior.mem_nhds ht] with t' ht'
    rw [(hF t' (interior_subset ht')).inner_of_ne hj0_ne hsI,
      (hF t htT).inner_of_ne hj0_ne hsI]
  rw [frameRotationCoeff_skew hj_diff h0_diff hconst, frameRotationCoeff_def,
    partialT_frenet_zero hn hs ht hα hF hflow, sum_inner, Finset.sum_eq_single j]
  · rw [real_inner_smul_left, (hF t htT).inner_self j hsI, mul_one]
  · intro i _ hi
    rw [real_inner_smul_left, (hF t htT).inner_of_ne hi hsI, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- General orthonormal frame expansion of $\frac{\partial V_j}{\partial t}(s, t)$ in terms of
$\Psi_{k j}(s, t) = \langle \partial_t V_j, V_k \rangle$. -/
theorem partialT_frenet_eq_sum {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I : Set ℝ} {s t : ℝ} (hs : s ∈ I)
    (hF : IsMovingFrenetFrameOn (fun s' ↦ α s' t) (fun i s' ↦ V i s' t) (fun m s' ↦ k m s' t) I)
    (j : Fin n) :
    partialT (V j) s t = ∑ r : Fin n, frameRotationCoeff V r j s t • V r s t := by
  rw [hF.eq_sum_inner_smul hs (partialT (V j) s t)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [frameRotationCoeff_def, real_inner_comm]

/-- Time derivative of an interior Frenet vector $V_j$ ($0 < j < n$) along a $C^2$ unit-speed
curve flow ($n \ge 2$):
$$\frac{\partial V_j}{\partial t}(s, t) = -A_j(s, t) V_0(s, t) +
  \sum_{\substack{k=1 \\ k \neq j}}^{n-1} \Psi_{k j}(s, t) V_k(s, t).$$ -/
theorem partialT_frenet_middle {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hflow : IsCurveFlowDecomposition α V f I T)
    {j : Fin n} (hj_diff : DifferentiableAt ℝ (fun t' ↦ V j s t') t) (hj0 : 0 < j.val) :
    partialT (V j) s t =
      (-frenetFlowCoeff f k j s t) • V ⟨0, by omega⟩ s t +
        ∑ r ∈ (Finset.univ.erase ⟨0, by omega⟩).erase j,
          frameRotationCoeff V r j s t • V r s t := by
  have hsI : s ∈ I := interior_subset hs
  have htT : t ∈ T := interior_subset ht
  let i0 : Fin n := ⟨0, by omega⟩
  have h0j : i0 ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    simp only [i0] at hv
    omega
  rw [partialT_frenet_eq_sum hsI (hF t htT) j,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0j.symm, Finset.mem_univ j⟩)]
  have hconst_jj : (fun t' ↦ ⟪V j s t', V j s t'⟫) =ᶠ[nhds t]
      fun _ ↦ ⟪V j s t, V j s t⟫ := by
    filter_upwards [isOpen_interior.mem_nhds ht] with t' ht'
    rw [(hF t' (interior_subset ht')).inner_self j hsI, (hF t htT).inner_self j hsI]
  rw [frameRotationCoeff_self hj_diff hconst_jj, zero_smul, zero_add,
    frameRotationCoeff_zero_right hn hs ht hα hF hflow hj_diff hj0]

/-- Expanded-coefficient form of the time derivative of an interior Frenet vector $V_j$
($0 < j < n - 1$):
$$\frac{\partial V_j}{\partial t}(s, t) =
  -\left(f_{j-1} k_{j-1} + \frac{\partial f_j}{\partial s} - f_{j+1} k_j\right) V_0 +
  \sum_{\substack{r=1 \\ r \neq j}}^{n-1} \Psi_{r j} V_r.$$ -/
theorem partialT_frenet_middle_eq {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hflow : IsCurveFlowDecomposition α V f I T)
    {j : Fin n} (hj_diff : DifferentiableAt ℝ (fun t' ↦ V j s t') t)
    (hj0 : 0 < j.val) (hjn : j.val + 1 < n) :
    partialT (V j) s t =
      (-(f ⟨j.val - 1, by omega⟩ s t * k (j.val - 1) s t +
          arcLengthDeriv α (f j) s t - f ⟨j.val + 1, hjn⟩ s t * k j.val s t)) •
        V ⟨0, by omega⟩ s t +
        ∑ r ∈ (Finset.univ.erase ⟨0, by omega⟩).erase j,
          frameRotationCoeff V r j s t • V r s t := by
  have hv1 : curveSpeed α s t = 1 :=
    curveSpeed_eq_one_of_isMovingFrenetFrameOn (by omega) (interior_subset hs)
      (hF t (interior_subset ht))
  rw [partialT_frenet_middle hn hs ht hα hF hflow hj_diff hj0,
    frenetFlowCoeff_middle f k j hj0 hjn s t, arcLengthDeriv_of_curveSpeed_eq_one hv1]

/-- Time derivative of the final Frenet vector $V_{n-1}$ along a $C^2$ unit-speed curve flow
($n \ge 2$):
$$\frac{\partial V_{n-1}}{\partial t}(s, t) = -A_{n-1}(s, t) V_0(s, t) +
  \sum_{k=1}^{n-2} \Psi_{k, n-1}(s, t) V_k(s, t).$$ -/
theorem partialT_frenet_last {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hflow : IsCurveFlowDecomposition α V f I T)
    (hlast_diff : DifferentiableAt ℝ (fun t' ↦ V ⟨n - 1, by omega⟩ s t') t) :
    partialT (V ⟨n - 1, by omega⟩) s t =
      (-frenetFlowCoeff f k ⟨n - 1, by omega⟩ s t) • V ⟨0, by omega⟩ s t +
        ∑ r ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨n - 1, by omega⟩,
          frameRotationCoeff V r ⟨n - 1, by omega⟩ s t • V r s t :=
  partialT_frenet_middle hn hs ht hα hF hflow hlast_diff (by dsimp; omega)

/-- Expanded-coefficient form of the time derivative of the final Frenet vector $V_{n-1}$
($n \ge 2$):
$$\frac{\partial V_{n-1}}{\partial t}(s, t) =
  -\left(f_{n-2} k_{n-2} + \frac{\partial f_{n-1}}{\partial s}\right) V_0 +
  \sum_{r=1}^{n-2} \Psi_{r, n-1} V_r.$$ -/
theorem partialT_frenet_last_eq {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hflow : IsCurveFlowDecomposition α V f I T)
    (hlast_diff : DifferentiableAt ℝ (fun t' ↦ V ⟨n - 1, by omega⟩ s t') t) :
    partialT (V ⟨n - 1, by omega⟩) s t =
      (-(f ⟨n - 2, by omega⟩ s t * k (n - 2) s t +
          arcLengthDeriv α (f ⟨n - 1, by omega⟩) s t)) • V ⟨0, by omega⟩ s t +
        ∑ r ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨n - 1, by omega⟩,
          frameRotationCoeff V r ⟨n - 1, by omega⟩ s t • V r s t := by
  have hv1 : curveSpeed α s t = 1 :=
    curveSpeed_eq_one_of_isMovingFrenetFrameOn (by omega) (interior_subset hs)
      (hF t (interior_subset ht))
  rw [partialT_frenet_last hn hs ht hα hF hflow hlast_diff, frenetFlowCoeff_last hn,
    arcLengthDeriv_of_curveSpeed_eq_one hv1]

end FrameTimeDerivatives

end Papers.arxiv_1207_1543
