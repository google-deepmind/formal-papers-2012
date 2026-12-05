module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Önder Gökmen Yıldız, Murat Tosun, Sıddıka
   Özkaldı Karakuş, "A note on inextensible flows of curves in E^n", arXiv:1207.1543 (v1),
   https://arxiv.org/abs/1207.1543. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1207_1543.FrameEvolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Curvature Evolution Equations under Inextensible Curve Flows

This module formalizes Theorem 3.6 (`main.tex`, lines 451–575) of Yıldız, Tosun, and Karakuş
(`arXiv:1207.1543v1`), deriving the system of partial differential equations satisfied by the
curvatures $k_0, \dots, k_{n-2}$ along an arclength-parametrized ($v = 1$) inextensible curve
flow $\frac{\partial \alpha}{\partial t} = \sum_{i=0}^{n-1} f_i V_i$ in $E^n$:

1. **Higher-regularity differentiability**: automatic spatial and temporal differentiability of
   the curvatures $k_m$, frame rotation coefficients $\Psi_{p j}$, and tangential-variation
   coefficients $A_i$ from $C^3$ regularity of $\alpha$ and $C^2$ regularity of $V_i$.
2. **Master zero-curvature compatibility equation**: from $\partial_s \partial_t V_j =
   \partial_t \partial_s V_j$, we establish
   $$\frac{\partial F_{j, p}}{\partial t} = \frac{\partial \Psi_{p, j}}{\partial s} +
     \sum_{r=0}^{n-1} \Psi_{r, j} F_{r, p} - \sum_{r=0}^{n-1} F_{j, r} \Psi_{p, r},$$
   and extract $\partial_t k_m$ at $(j, p) = (m, m + 1)$.
3. **Repaired curvature evolution PDEs (Theorem 3.6, equations 1–4)**:
   - Equation 1 ($\partial_t k_0$, i.e. $\partial_t k_1$ in $1$-based indexing): proved for
     $n \ge 4$ (`partialT_curvature_zero`, `partialT_curvature_zero_arcLength`), $n = 3$
     (`partialT_curvature_zero_three`), and $n = 2$ (`partialT_curvature_zero_two`).
   - Equation 2 ($\partial_t k_{i-1}$ for $1 \le i < n - 1$ in $0$-based indexing, corresponding
     to $1 < i < n$ in $1$-based indexing): proved in general (`partialT_curvature_pred`,
     `partialT_curvature_pred_arcLength`) and for $i = 1$ (`partialT_curvature_zero_of_pred`).
   - Equation 3 ($\partial_t k_i$ for $1 \le i < n - 1$ in $0$-based indexing): proved for
     $i + 2 < n$ (`partialT_curvature_succ`, `partialT_curvature_succ_arcLength`) and $i + 2 = n$
     (`partialT_curvature_penultimate`).
   - Equation 4 ($\partial_t k_{n-2}$, i.e. $\partial_t k_{n-1}$ in $1$-based indexing): proved for
     $n \ge 3$ (`partialT_curvature_last`, `partialT_curvature_last_arcLength`) and $n = 2$
     (`partialT_curvature_last_two`).

## Main declarations

- `Papers.arxiv_1207_1543.partialT_frenetMatrix_eq`: zero-curvature compatibility system for
  $\partial_t F_{j, p}$.
- `Papers.arxiv_1207_1543.partialT_curvature_eq_compatibility`: general formula for
  $\partial_t k_m$ in terms of $\Psi_{m+1, m}$ and neighboring curvatures.
- `Papers.arxiv_1207_1543.partialT_curvature_zero`,
  `Papers.arxiv_1207_1543.partialT_curvature_zero_arcLength`: Theorem 3.6 equation 1 for
  $n \ge 4$.
- `Papers.arxiv_1207_1543.partialT_curvature_pred`,
  `Papers.arxiv_1207_1543.partialT_curvature_pred_arcLength`: Theorem 3.6 equation 2 for
  $0 < i < n - 1$.
- `Papers.arxiv_1207_1543.partialT_curvature_succ`,
  `Papers.arxiv_1207_1543.partialT_curvature_succ_arcLength`: Theorem 3.6 equation 3 for
  $0 < i < n - 2$.
- `Papers.arxiv_1207_1543.partialT_curvature_last`,
  `Papers.arxiv_1207_1543.partialT_curvature_last_arcLength`: Theorem 3.6 equation 4 for
  $n \ge 3$.

## Source correspondence

- `arXiv:1207.1543v1` (`main.tex`), Section 3 (`Theorem 3.6`, lines 451–575):
  - Compatibility $\partial_s \partial_t V_1 = \partial_t \partial_s V_1$ and $\partial_t k_1$:
    `partialT_curvature_zero`, `partialT_curvature_zero_arcLength`,
    `partialT_curvature_zero_three`, `partialT_curvature_zero_two`.
  - Compatibility $\partial_s \partial_t V_i = \partial_t \partial_s V_i$ ($1 < i < n$),
    $\partial_t k_{i-1}$, and $\partial_t k_i$: `partialT_curvature_pred`,
    `partialT_curvature_pred_arcLength`, `partialT_curvature_zero_of_pred`,
    `partialT_curvature_succ`, `partialT_curvature_succ_arcLength`,
    `partialT_curvature_penultimate`.
  - Compatibility $\partial_s \partial_t V_n = \partial_t \partial_s V_n$ and $\partial_t k_{n-1}$:
    `partialT_curvature_last`, `partialT_curvature_last_arcLength`,
    `partialT_curvature_last_two`.

## Formalization notes

In `main.tex` lines 460–467, 519–522, 559–560, and 564–565, equations 1–3 of Theorem 3.6 contain
sign, index, and omitted-term discrepancies relative to $\partial_s \partial_t V_i =
\partial_t \partial_s V_i$:
1. Equation 1: statement writes $-2(\partial_s f_2)k_2$ instead of $-2(\partial_s f_3)k_2$, and
   both statement and proof write $-f_4 k_3 k_2$ instead of $+f_4 k_3 k_2$.
2. Equation 2: both statement and proof omit $+k_i \Psi_{(i-1)(i+1)}$ for $1 < i < n$.
3. Equation 3: statement writes $\Psi_{(i-1)i}$ and $k_{i+2}$ instead of $\Psi_{(i+1)i}$ and
   $k_{i+1}$, and both statement and proof omit $+k_{i-1} \Psi_{(i+1)(i-1)}$ for $1 < i < n$.
All theorems in this module prove the exact mathematical PDEs; see `README.md`
(`## Formalization Notes`) and `ErrataAndWitnesses.lean` for explicit counterexamples to the
unamended expressions.
-/

public section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_1207_1543

section RegularityAndDifferentiability

private lemma hasDerivAt_pair_left (u t : ℝ) :
    HasDerivAt (fun u' : ℝ ↦ (u', t)) ((1 : ℝ), (0 : ℝ)) u :=
  HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u t)

private lemma hasDerivAt_pair_right (u t : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ (u, t')) ((0 : ℝ), (1 : ℝ)) t :=
  HasDerivAt.prodMk (hasDerivAt_const t u) (hasDerivAt_id t)

/-- Along a $C^2$ family of moving Frenet frames $V_i(s, t)$ on $I \times T$, every curvature
$k_m(s, t)$ ($m + 1 < n$) is spatially differentiable at any $s \in \mathrm{interior}(I)$ and
temporally differentiable at any $t \in \mathrm{interior}(T)$. -/
theorem differentiableAt_curvature_u_and_t {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    {m : ℕ} (hm : m + 1 < n) :
    DifferentiableAt ℝ (fun s' ↦ k m s' t) s ∧ DifferentiableAt ℝ (fun t' ↦ k m s t') t := by
  have hsI : s ∈ I := interior_subset hs
  have htT : t ∈ T := interior_subset ht
  let im : Fin n := ⟨m, by omega⟩
  let imp : Fin n := ⟨m + 1, hm⟩
  have hU_s : DifferentiableAt ℝ (fun s' ↦ partialU (V im) s' t) s :=
    ((contDiffAt_partialU (m := 1) (hV im)).differentiableAt one_ne_zero).comp
      (f := fun s' ↦ (s', t)) (g := Function.uncurry (partialU (V im))) s
      (hasDerivAt_pair_left s t).differentiableAt
  have hU_t : DifferentiableAt ℝ (fun t' ↦ partialU (V im) s t') t :=
    (hasDerivAt_partialU_t (hV im)).differentiableAt
  have hVp_s : DifferentiableAt ℝ (fun s' ↦ V imp s' t) s :=
    ((hV imp).differentiableAt two_ne_zero).comp
      (f := fun s' ↦ (s', t)) (g := Function.uncurry (V imp)) s
      (hasDerivAt_pair_left s t).differentiableAt
  have hVp_t : DifferentiableAt ℝ (fun t' ↦ V imp s t') t :=
    ((hV imp).differentiableAt two_ne_zero).comp t (hasDerivAt_pair_right s t).differentiableAt
  have hinner_eq : ∀ s' ∈ I, ∀ t' ∈ T,
      ⟪partialU (V im) s' t', V imp s' t'⟫ = k m s' t' := by
    intro s' hs' t' ht'
    have hder : partialU (V im) s' t' =
        ∑ j : Fin n, frenetMatrix n (fun r ↦ k r s' t') im j • V j s' t' :=
      (hF t' ht').deriv_frenet im hs'
    rw [hder, sum_inner, Finset.sum_eq_single imp]
    · rw [real_inner_smul_left, (hF t' ht').inner_self imp hs', mul_one]
      exact frenetMatrix_apply_succ_right n (fun r ↦ k r s' t') im imp rfl
    · intro j _ hj
      rw [real_inner_smul_left, (hF t' ht').inner_of_ne hj hs', mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hev_s : (fun s' ↦ k m s' t) =ᶠ[nhds s] fun s' ↦ ⟪partialU (V im) s' t, V imp s' t⟫ := by
    filter_upwards [isOpen_interior.mem_nhds hs] with s' hs'
    exact (hinner_eq s' (interior_subset hs') t htT).symm
  have hev_t : (fun t' ↦ k m s t') =ᶠ[nhds t] fun t' ↦ ⟪partialU (V im) s t', V imp s t'⟫ := by
    filter_upwards [isOpen_interior.mem_nhds ht] with t' ht'
    exact (hinner_eq s hsI t' (interior_subset ht')).symm
  exact ⟨(hU_s.inner ℝ hVp_s).congr_of_eventuallyEq hev_s,
    (hU_t.inner ℝ hVp_t).congr_of_eventuallyEq hev_t⟩

/-- Along a $C^2$ family of moving Frenet frames $V_i(s, t)$ on $I \times T$, every entry of the
Frenet–Serret matrix $F_{j, p}(s, t)$ is temporally differentiable at $t \in \mathrm{interior}(T)$.
-/
theorem differentiableAt_frenetMatrix_t {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (j p : Fin n) :
    DifferentiableAt ℝ (fun t' ↦ frenetMatrix n (fun m ↦ k m s t') j p) t := by
  by_cases hjp : p.val = j.val + 1
  · have hm : j.val + 1 < n := hjp ▸ p.isLt
    have hk := (differentiableAt_curvature_u_and_t hs ht hF hV hm).2
    have heq : (fun t' ↦ frenetMatrix n (fun m ↦ k m s t') j p) = fun t' ↦ k j.val s t' := by
      ext t'
      exact frenetMatrix_apply_succ_right n (fun m ↦ k m s t') j p hjp
    rw [heq]
    exact hk
  · by_cases hpj : j.val = p.val + 1
    · have hm : p.val + 1 < n := hpj ▸ j.isLt
      have hk := (differentiableAt_curvature_u_and_t hs ht hF hV hm).2
      have heq : (fun t' ↦ frenetMatrix n (fun m ↦ k m s t') j p) =
          fun t' ↦ -k p.val s t' := by
        ext t'
        exact frenetMatrix_apply_succ_left n (fun m ↦ k m s t') j p hpj
      rw [heq]
      exact hk.neg
    · have heq : (fun t' ↦ frenetMatrix n (fun m ↦ k m s t') j p) = fun _ ↦ (0 : ℝ) := by
        ext t'
        exact frenetMatrix_apply_of_ne n (fun m ↦ k m s t') j p hjp hpj
      rw [heq]
      exact differentiableAt_const (0 : ℝ)

/-- Along a $C^2$ family of frame vectors $V_i(s, t)$, every frame rotation coefficient
$s' \mapsto \Psi_{p, j}(s', t)$ is spatially differentiable at $(s, t)$. -/
theorem differentiableAt_frameRotationCoeff_u {n : ℕ}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {s t : ℝ}
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (p j : Fin n) :
    DifferentiableAt ℝ (fun s' ↦ frameRotationCoeff V p j s' t) s := by
  have hT_s : DifferentiableAt ℝ (fun s' ↦ partialT (V j) s' t) s :=
    (hasDerivAt_partialT_u (hV j)).differentiableAt
  have hVp_s : DifferentiableAt ℝ (fun s' ↦ V p s' t) s :=
    ((hV p).differentiableAt two_ne_zero).comp
      (f := fun s' ↦ (s', t)) (g := Function.uncurry (V p)) s
      (hasDerivAt_pair_left s t).differentiableAt
  exact hT_s.inner ℝ hVp_s

/-- Along a $C^3$ curve family $\alpha$ with a $C^2$ moving Frenet frame $V_i$ and flow
decomposition $f_i$, each flow coefficient $f_i$ is $C^2$ at $(s, t) \in \mathrm{interior}(I)
\times \mathrm{interior}(T)$. -/
theorem contDiffAt_coeff_two {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 3 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (hflow : IsCurveFlowDecomposition α V f I T) (i : Fin n) :
    ContDiffAt ℝ 2 (Function.uncurry (f i)) (s, t) := by
  have hT_cd : ContDiffAt ℝ 2 (Function.uncurry (partialT α)) (s, t) :=
    contDiffAt_partialT (m := 2) hα
  have hinner_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ⟪partialT α q.1 q.2, V i q.1 q.2⟫) (s, t) :=
    hT_cd.inner ℝ (hV i)
  have heq : Function.uncurry (f i) =ᶠ[nhds (s, t)]
      fun q : ℝ × ℝ ↦ ⟪partialT α q.1 q.2, V i q.1 q.2⟫ := by
    have hmem : I ×ˢ T ∈ nhds (s, t) :=
      Filter.mem_of_superset ((isOpen_interior.prod isOpen_interior).mem_nhds ⟨hs, ht⟩)
        (Set.prod_mono interior_subset interior_subset)
    filter_upwards [hmem] with ⟨q1, q2⟩ ⟨hq1, hq2⟩
    have horth := (hF q2 hq2).1 q1 hq1
    rw [Function.uncurry_apply_pair, hflow q1 hq1 q2 hq2, sum_inner, Finset.sum_eq_single i]
    · have hself : ⟪V i q1 q2, V i q1 q2⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, horth.1 i, one_pow]
      rw [real_inner_smul_left, hself, mul_one]
    · intro j _ hj
      rw [real_inner_smul_left, horth.2 hj, mul_zero]
    · intro hmem'
      exact absurd (Finset.mem_univ _) hmem'
  exact hinner_cd.congr_of_eventuallyEq heq

/-- Spatial derivative of an interior tangential-variation coefficient $A_r$ ($0 < r < n - 1$)
along a $C^3$ curve family with $C^2$ moving Frenet frame:
$$\frac{\partial A_r}{\partial u} =
  \frac{\partial f_{r-1}}{\partial u} k_{r-1} + f_{r-1} \frac{\partial k_{r-1}}{\partial u}
  + \frac{\partial^2 f_r}{\partial u^2}
  - \frac{\partial f_{r+1}}{\partial u} k_r - f_{r+1} \frac{\partial k_r}{\partial u}.$$ -/
theorem partialU_frenetFlowCoeff_middle {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 3 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (hflow : IsCurveFlowDecomposition α V f I T)
    (r : Fin n) (hr0 : 0 < r.val) (hrn : r.val + 1 < n) :
    partialU (frenetFlowCoeff f k r) s t =
      partialU (f ⟨r.val - 1, by omega⟩) s t * k (r.val - 1) s t +
        f ⟨r.val - 1, by omega⟩ s t * partialU (k (r.val - 1)) s t +
        partialU (partialU (f r)) s t -
        partialU (f ⟨r.val + 1, hrn⟩) s t * k r.val s t -
        f ⟨r.val + 1, hrn⟩ s t * partialU (k r.val) s t := by
  have hcd_f : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (f i)) (s, t) :=
    contDiffAt_coeff_two hs ht hα hF hV hflow
  have hf_diff : ∀ i : Fin n, DifferentiableAt ℝ (fun s' ↦ f i s' t) s := fun i ↦
    ((hcd_f i).differentiableAt two_ne_zero).comp
      (f := fun s' ↦ (s', t)) (g := Function.uncurry (f i)) s
      (hasDerivAt_pair_left s t).differentiableAt
  have hUf_diff : DifferentiableAt ℝ (fun s' ↦ partialU (f r) s' t) s :=
    ((contDiffAt_partialU (m := 1) (hcd_f r)).differentiableAt one_ne_zero).comp
      (f := fun s' ↦ (s', t)) (g := Function.uncurry (partialU (f r))) s
      (hasDerivAt_pair_left s t).differentiableAt
  have hk_prev : DifferentiableAt ℝ (fun s' ↦ k (r.val - 1) s' t) s :=
    (differentiableAt_curvature_u_and_t hs ht hF hV (m := r.val - 1) (by omega)).1
  have hk_curr : DifferentiableAt ℝ (fun s' ↦ k r.val s' t) s :=
    (differentiableAt_curvature_u_and_t hs ht hF hV (m := r.val) hrn).1
  have h1 : HasDerivAt (fun s' ↦ f ⟨r.val - 1, by omega⟩ s' t * k (r.val - 1) s' t)
      (partialU (f ⟨r.val - 1, by omega⟩) s t * k (r.val - 1) s t +
        f ⟨r.val - 1, by omega⟩ s t * partialU (k (r.val - 1)) s t) s :=
    (hf_diff ⟨r.val - 1, by omega⟩).hasDerivAt.mul hk_prev.hasDerivAt
  have h2 : HasDerivAt (fun s' ↦ partialU (f r) s' t) (partialU (partialU (f r)) s t) s :=
    hUf_diff.hasDerivAt
  have h3 : HasDerivAt (fun s' ↦ f ⟨r.val + 1, hrn⟩ s' t * k r.val s' t)
      (partialU (f ⟨r.val + 1, hrn⟩) s t * k r.val s t +
        f ⟨r.val + 1, hrn⟩ s t * partialU (k r.val) s t) s :=
    (hf_diff ⟨r.val + 1, hrn⟩).hasDerivAt.mul hk_curr.hasDerivAt
  have htot := (h1.fun_add h2).fun_sub h3
  have heq : (fun s' ↦ frenetFlowCoeff f k r s' t) =
      fun s' ↦ f ⟨r.val - 1, by omega⟩ s' t * k (r.val - 1) s' t + partialU (f r) s' t -
        f ⟨r.val + 1, hrn⟩ s' t * k r.val s' t := by
    ext s'
    exact frenetFlowCoeff_middle f k r hr0 hrn s' t
  rw [partialU_def, heq, htot.deriv]
  ring

end RegularityAndDifferentiability

section ZeroCurvatureCompatibility

/-- **Master zero-curvature compatibility equation** from $\partial_s \partial_t V_j =
\partial_t \partial_s V_j$ along a $C^2$ family of moving Frenet frames $V_i(s, t)$:
$$\frac{\partial F_{j, p}}{\partial t}(s, t) =
  \frac{\partial \Psi_{p, j}}{\partial s}(s, t) +
  \sum_{r=0}^{n-1} \Psi_{r, j}(s, t) F_{r, p}(s, t) -
  \sum_{r=0}^{n-1} F_{j, r}(s, t) \Psi_{p, r}(s, t).$$ -/
theorem partialT_frenetMatrix_eq {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (j p : Fin n) :
    partialT (fun s' t' ↦ frenetMatrix n (fun m ↦ k m s' t') j p) s t =
      partialU (frameRotationCoeff V p j) s t +
        (∑ r : Fin n, frameRotationCoeff V r j s t * frenetMatrix n (fun m ↦ k m s t) r p) -
        (∑ r : Fin n, frenetMatrix n (fun m ↦ k m s t) j r * frameRotationCoeff V p r s t) := by
  have hsI : s ∈ I := interior_subset hs
  have htT : t ∈ T := interior_subset ht
  have hcomm : partialT (partialU (V j)) s t = partialU (partialT (V j)) s t :=
    partialT_partialU_eq_partialU_partialT (hV j)
  have hU_ev : (fun t' ↦ partialU (V j) s t') =ᶠ[nhds t]
      fun t' ↦ ∑ r : Fin n, frenetMatrix n (fun m ↦ k m s t') j r • V r s t' := by
    filter_upwards [isOpen_interior.mem_nhds ht] with t' ht'
    exact (hF t' (interior_subset ht')).deriv_frenet j hsI
  have hVr_t : ∀ r : Fin n, DifferentiableAt ℝ (fun t' ↦ V r s t') t := fun r ↦
    ((hV r).differentiableAt two_ne_zero).comp t (hasDerivAt_pair_right s t).differentiableAt
  have hF_t : ∀ r : Fin n, DifferentiableAt ℝ (fun t' ↦ frenetMatrix n (fun m ↦ k m s t') j r) t :=
    differentiableAt_frenetMatrix_t hs ht hF hV j
  have hTS_deriv : HasDerivAt
      (fun t' ↦ ∑ r : Fin n, frenetMatrix n (fun m ↦ k m s t') j r • V r s t')
      (∑ r : Fin n, (partialT (fun s' t' ↦ frenetMatrix n (fun m ↦ k m s' t') j r) s t • V r s t +
        frenetMatrix n (fun m ↦ k m s t) j r • partialT (V r) s t)) t := by
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    rw [partialT_def, partialT_def, add_comm]
    exact (hF_t r).hasDerivAt.smul (hVr_t r).hasDerivAt
  have hTS_Vj : partialT (partialU (V j)) s t =
      ∑ r : Fin n, (partialT (fun s' t' ↦ frenetMatrix n (fun m ↦ k m s' t') j r) s t • V r s t +
        frenetMatrix n (fun m ↦ k m s t) j r • partialT (V r) s t) := by
    rw [partialT_def, hU_ev.deriv_eq, hTS_deriv.deriv]
  have hT_ev : (fun s' ↦ partialT (V j) s' t) =ᶠ[nhds s]
      fun s' ↦ ∑ r : Fin n, frameRotationCoeff V r j s' t • V r s' t := by
    filter_upwards [isOpen_interior.mem_nhds hs] with s' hs'
    exact partialT_frenet_eq_sum (interior_subset hs') (hF t htT) j
  have hPsi_s : ∀ r : Fin n, DifferentiableAt ℝ (fun s' ↦ frameRotationCoeff V r j s' t) s :=
    fun r ↦ differentiableAt_frameRotationCoeff_u hV r j
  have hVr_s : ∀ r : Fin n, HasDerivAt (fun s' ↦ V r s' t)
      (∑ q : Fin n, frenetMatrix n (fun m ↦ k m s t) r q • V q s t) s :=
    fun r ↦ (hF t htT).hasDerivAt_frenet r hsI
  have hST_deriv : HasDerivAt
      (fun s' ↦ ∑ r : Fin n, frameRotationCoeff V r j s' t • V r s' t)
      (∑ r : Fin n, (partialU (frameRotationCoeff V r j) s t • V r s t +
        frameRotationCoeff V r j s t •
          ∑ q : Fin n, frenetMatrix n (fun m ↦ k m s t) r q • V q s t)) s := by
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    rw [partialU_def, add_comm]
    exact (hPsi_s r).hasDerivAt.smul (hVr_s r)
  have hST_Vj : partialU (partialT (V j)) s t =
      ∑ r : Fin n, (partialU (frameRotationCoeff V r j) s t • V r s t +
        frameRotationCoeff V r j s t •
          ∑ q : Fin n, frenetMatrix n (fun m ↦ k m s t) r q • V q s t) := by
    rw [partialU_def, hT_ev.deriv_eq, hST_deriv.deriv]
  have hinner_eq : ⟪V p s t, partialT (partialU (V j)) s t⟫ =
      ⟪V p s t, partialU (partialT (V j)) s t⟫ := by
    rw [hcomm]
  have hLHS : ⟪V p s t, partialT (partialU (V j)) s t⟫ =
      partialT (fun s' t' ↦ frenetMatrix n (fun m ↦ k m s' t') j p) s t +
        ∑ r : Fin n, frenetMatrix n (fun m ↦ k m s t) j r * frameRotationCoeff V p r s t := by
    rw [hTS_Vj, inner_sum]
    have hterm : ∀ r : Fin n,
        ⟪V p s t, partialT (fun s' t' ↦ frenetMatrix n (fun m ↦ k m s' t') j r) s t • V r s t +
          frenetMatrix n (fun m ↦ k m s t) j r • partialT (V r) s t⟫ =
        (if r = p then partialT (fun s' t' ↦ frenetMatrix n (fun m ↦ k m s' t') j p) s t else 0) +
          frenetMatrix n (fun m ↦ k m s t) j r * frameRotationCoeff V p r s t := by
      intro r
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      congr 1
      · split_ifs with hrp
        · rw [hrp, (hF t htT).inner_self p hsI, mul_one]
        · rw [(hF t htT).inner_of_ne (Ne.symm hrp) hsI, mul_zero]
      · rw [frameRotationCoeff_def, real_inner_comm]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p
      (fun _ ↦ partialT (fun s' t' ↦ frenetMatrix n (fun m ↦ k m s' t') j p) s t)]
    simp
  have hRHS : ⟪V p s t, partialU (partialT (V j)) s t⟫ =
      partialU (frameRotationCoeff V p j) s t +
        ∑ r : Fin n, frameRotationCoeff V r j s t * frenetMatrix n (fun m ↦ k m s t) r p := by
    rw [hST_Vj, inner_sum]
    have hterm : ∀ r : Fin n,
        ⟪V p s t, partialU (frameRotationCoeff V r j) s t • V r s t +
          frameRotationCoeff V r j s t •
            ∑ q : Fin n, frenetMatrix n (fun m ↦ k m s t) r q • V q s t⟫ =
        (if r = p then partialU (frameRotationCoeff V p j) s t else 0) +
          frameRotationCoeff V r j s t * frenetMatrix n (fun m ↦ k m s t) r p := by
      intro r
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sum]
      congr 1
      · split_ifs with hrp
        · rw [hrp, (hF t htT).inner_self p hsI, mul_one]
        · rw [(hF t htT).inner_of_ne (Ne.symm hrp) hsI, mul_zero]
      · congr 1
        rw [Finset.sum_eq_single p]
        · rw [real_inner_smul_right, (hF t htT).inner_self p hsI, mul_one]
        · intro q _ hq
          rw [real_inner_smul_right, (hF t htT).inner_of_ne hq.symm hsI, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p
      (fun _ ↦ partialU (frameRotationCoeff V p j) s t)]
    simp
  linarith

/-- Compatibility formula for the time derivative $\frac{\partial k_m}{\partial t}$ ($m + 1 < n$)
obtained from entry $(m, m + 1)$ of `partialT_frenetMatrix_eq`:
$$\frac{\partial k_m}{\partial t} = \frac{\partial \Psi_{m+1, m}}{\partial s} +
  \sum_{r=0}^{n-1} \Psi_{r, m} F_{r, m+1} - \sum_{r=0}^{n-1} F_{m, r} \Psi_{m+1, r}.$$ -/
theorem partialT_curvature_eq_compatibility {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    {m : ℕ} (hm : m + 1 < n) :
    partialT (k m) s t =
      partialU (frameRotationCoeff V ⟨m + 1, hm⟩ ⟨m, by omega⟩) s t +
        (∑ r : Fin n, frameRotationCoeff V r ⟨m, by omega⟩ s t *
          frenetMatrix n (fun q ↦ k q s t) r ⟨m + 1, hm⟩) -
        (∑ r : Fin n, frenetMatrix n (fun q ↦ k q s t) ⟨m, by omega⟩ r *
          frameRotationCoeff V ⟨m + 1, hm⟩ r s t) := by
  have heq : (fun t' ↦ frenetMatrix n (fun q ↦ k q s t') ⟨m, by omega⟩ ⟨m + 1, hm⟩) =
      fun t' ↦ k m s t' := by
    ext t'
    exact frenetMatrix_apply_succ_right n (fun q ↦ k q s t') ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl
  have hmat := partialT_frenetMatrix_eq hs ht hF hV ⟨m, by omega⟩ ⟨m + 1, hm⟩
  rw [partialT_def, heq, ← partialT_def] at hmat
  exact hmat

private lemma frameRotationCoeff_skew_of_contDiff {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (p q : Fin n) :
    frameRotationCoeff V p q s t = -frameRotationCoeff V q p s t := by
  have hsI : s ∈ I := interior_subset hs
  have htT : t ∈ T := interior_subset ht
  have hp_t : DifferentiableAt ℝ (fun t' ↦ V p s t') t :=
    ((hV p).differentiableAt two_ne_zero).comp t (hasDerivAt_pair_right s t).differentiableAt
  have hq_t : DifferentiableAt ℝ (fun t' ↦ V q s t') t :=
    ((hV q).differentiableAt two_ne_zero).comp t (hasDerivAt_pair_right s t).differentiableAt
  have hconst : (fun t' ↦ ⟪V q s t', V p s t'⟫) =ᶠ[nhds t] fun _ ↦ ⟪V q s t, V p s t⟫ := by
    filter_upwards [isOpen_interior.mem_nhds ht] with t' ht'
    rw [(hF t' (interior_subset ht')).inner_eq_ite q p hsI,
      (hF t htT).inner_eq_ite q p hsI]
  exact frameRotationCoeff_skew hq_t hp_t hconst

private lemma frameRotationCoeff_self_of_contDiff {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (p : Fin n) :
    frameRotationCoeff V p p s t = 0 := by
  have hskew := frameRotationCoeff_skew_of_contDiff hs ht hF hV p p
  linarith

private lemma frameRotationCoeff_zero_right_of_contDiff {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 3 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (hflow : IsCurveFlowDecomposition α V f I T)
    (j : Fin n) (hj0 : 0 < j.val) :
    frameRotationCoeff V ⟨0, by omega⟩ j s t = -frenetFlowCoeff f k j s t := by
  have hj_t : DifferentiableAt ℝ (fun t' ↦ V j s t') t :=
    ((hV j).differentiableAt two_ne_zero).comp t (hasDerivAt_pair_right s t).differentiableAt
  exact frameRotationCoeff_zero_right hn hs ht (hα.of_le (by norm_num)) hF hflow hj_t hj0

private lemma sum_psi_frenetMatrix_col {n : ℕ} (ψ : Fin n → ℝ) (k : ℕ → ℝ) (p : Fin n) :
    ∑ r : Fin n, ψ r * frenetMatrix n k r p =
      (if hp0 : 0 < p.val then ψ ⟨p.val - 1, by omega⟩ * k (p.val - 1) else 0) -
        if hpn : p.val + 1 < n then ψ ⟨p.val + 1, hpn⟩ * k p.val else 0 := by
  by_cases hp0 : 0 < p.val <;> by_cases hpn : p.val + 1 < n
  · let pm : Fin n := ⟨p.val - 1, by omega⟩
    let pp : Fin n := ⟨p.val + 1, hpn⟩
    have hne : pm ≠ pp := by
      intro h
      have hv := congrArg Fin.val h
      simp only [pm, pp] at hv
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pm),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ pp⟩)]
    have hrem : ∑ r ∈ (Finset.univ.erase pm).erase pp, ψ r * frenetMatrix n k r p = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hr
      have hr_pp : r.val ≠ p.val + 1 := fun hv ↦ hr.1 (Fin.ext hv)
      have hr_pm : r.val ≠ p.val - 1 := fun hv ↦ hr.2.1 (Fin.ext hv)
      rw [frenetMatrix_apply_of_ne n k r p (by omega) hr_pp, mul_zero]
    rw [hrem, add_zero, frenetMatrix_apply_succ_right n k pm p (by simp [pm]; omega),
      frenetMatrix_apply_succ_left n k pp p (by simp [pp])]
    simp only [hp0, hpn, ↓reduceDIte, pm, pp]
    ring
  · let pm : Fin n := ⟨p.val - 1, by omega⟩
    rw [Finset.sum_eq_single pm]
    · rw [frenetMatrix_apply_succ_right n k pm p (by simp [pm]; omega)]
      simp [pm, hp0, hpn]
    · intro r _ hr
      have hr_pm : r.val ≠ p.val - 1 := fun hv ↦ hr (Fin.ext hv)
      rw [frenetMatrix_apply_of_ne n k r p (by omega) (by omega), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · let pp : Fin n := ⟨p.val + 1, hpn⟩
    rw [Finset.sum_eq_single pp]
    · rw [frenetMatrix_apply_succ_left n k pp p (by simp [pp])]
      simp [pp, hp0, hpn]
    · intro r _ hr
      have hr_pp : r.val ≠ p.val + 1 := fun hv ↦ hr (Fin.ext hv)
      rw [frenetMatrix_apply_of_ne n k r p (by omega) hr_pp, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hzero : ∑ r : Fin n, ψ r * frenetMatrix n k r p = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [frenetMatrix_apply_of_ne n k r p (by omega) (by omega), mul_zero]
    rw [hzero]
    simp [hp0, hpn]

private lemma sum_frenetMatrix_row_psi {n : ℕ} (k : ℕ → ℝ) (j : Fin n) (ψ : Fin n → ℝ) :
    ∑ r : Fin n, frenetMatrix n k j r * ψ r =
      (if hjn : j.val + 1 < n then k j.val * ψ ⟨j.val + 1, hjn⟩ else 0) -
        if hj0 : 0 < j.val then k (j.val - 1) * ψ ⟨j.val - 1, by omega⟩ else 0 := by
  by_cases hjn : j.val + 1 < n <;> by_cases hj0 : 0 < j.val
  · let jp : Fin n := ⟨j.val + 1, hjn⟩
    let jm : Fin n := ⟨j.val - 1, by omega⟩
    have hne : jp ≠ jm := by
      intro h
      have hv := congrArg Fin.val h
      simp only [jp, jm] at hv
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jp),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ jm⟩)]
    have hrem : ∑ r ∈ (Finset.univ.erase jp).erase jm, frenetMatrix n k j r * ψ r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hr
      have hr_jm : r.val ≠ j.val - 1 := fun hv ↦ hr.1 (Fin.ext hv)
      have hr_jp : r.val ≠ j.val + 1 := fun hv ↦ hr.2.1 (Fin.ext hv)
      rw [frenetMatrix_apply_of_ne n k j r hr_jp (by omega), zero_mul]
    rw [hrem, add_zero, frenetMatrix_apply_succ_right n k j jp (by simp [jp]),
      frenetMatrix_apply_succ_left n k j jm (by simp [jm]; omega)]
    simp only [hjn, hj0, ↓reduceDIte, jp, jm]
    ring
  · let jp : Fin n := ⟨j.val + 1, hjn⟩
    rw [Finset.sum_eq_single jp]
    · rw [frenetMatrix_apply_succ_right n k j jp (by simp [jp])]
      simp [jp, hjn, hj0]
    · intro r _ hr
      have hr_jp : r.val ≠ j.val + 1 := fun hv ↦ hr (Fin.ext hv)
      rw [frenetMatrix_apply_of_ne n k j r hr_jp (by omega), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · let jm : Fin n := ⟨j.val - 1, by omega⟩
    rw [Finset.sum_eq_single jm]
    · rw [frenetMatrix_apply_succ_left n k j jm (by simp [jm]; omega)]
      simp [jm, hjn, hj0]
    · intro r _ hr
      have hr_jm : r.val ≠ j.val - 1 := fun hv ↦ hr (Fin.ext hv)
      rw [frenetMatrix_apply_of_ne n k j r (by omega) (by omega), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hzero : ∑ r : Fin n, frenetMatrix n k j r * ψ r = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [frenetMatrix_apply_of_ne n k j r (by omega) (by omega), zero_mul]
    rw [hzero]
    simp [hjn, hj0]

private lemma partialU_frameRotationCoeff_skew {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (p q : Fin n) :
    partialU (frameRotationCoeff V p q) s t =
      -partialU (frameRotationCoeff V q p) s t := by
  have hs_ev : ∀ᶠ s' in nhds s, ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s', t) :=
    Filter.eventually_all.mpr fun i ↦
      ((continuous_id.prodMk continuous_const).continuousAt (x := s)).eventually
        ((hV i).eventually (by simp))
  have hskew_ev : (fun s' ↦ frameRotationCoeff V p q s' t) =ᶠ[nhds s]
      fun s' ↦ -frameRotationCoeff V q p s' t := by
    filter_upwards [isOpen_interior.mem_nhds hs, hs_ev] with s' hs' hV'
    exact frameRotationCoeff_skew_of_contDiff hs' ht hF hV' p q
  rw [partialU_def, hskew_ev.deriv_eq]
  change deriv (-(fun s' ↦ frameRotationCoeff V q p s' t)) s =
    -deriv (fun s' ↦ frameRotationCoeff V q p s' t) s
  exact deriv.neg

private lemma partialU_frameRotationCoeff_one_zero {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 3 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (hflow : IsCurveFlowDecomposition α V f I T) :
    partialU (frameRotationCoeff V ⟨1, by omega⟩ ⟨0, by omega⟩) s t =
      partialU (frenetFlowCoeff f k ⟨1, by omega⟩) s t := by
  have hα_ev : ∀ᶠ s' in nhds s, ContDiffAt ℝ 3 (Function.uncurry α) (s', t) :=
    ((continuous_id.prodMk continuous_const).continuousAt (x := s)).eventually
      (hα.eventually (by simp))
  have hs_ev : ∀ᶠ s' in nhds s, ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s', t) :=
    Filter.eventually_all.mpr fun i ↦
      ((continuous_id.prodMk continuous_const).continuousAt (x := s)).eventually
        ((hV i).eventually (by simp))
  have hpsi10_ev : (fun s' ↦ frameRotationCoeff V ⟨1, by omega⟩ ⟨0, by omega⟩ s' t) =ᶠ[nhds s]
      fun s' ↦ frenetFlowCoeff f k ⟨1, by omega⟩ s' t := by
    filter_upwards [isOpen_interior.mem_nhds hs, hα_ev, hs_ev] with s' hs' hα' hV'
    have hskew := frameRotationCoeff_skew_of_contDiff hs' ht hF hV' ⟨1, by omega⟩ ⟨0, by omega⟩
    have hzr := frameRotationCoeff_zero_right_of_contDiff hn hs' ht hα' hF hV' hflow
      ⟨1, by omega⟩ (by dsimp; omega)
    change frameRotationCoeff V ⟨1, by omega⟩ ⟨0, by omega⟩ s' t =
      frenetFlowCoeff f k ⟨1, by omega⟩ s' t
    rw [hskew, hzr, neg_neg]
  rw [partialU_def, hpsi10_ev.deriv_eq, ← partialU_def]

private lemma sum_frenetMatrix_row_zero_psi {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t)) :
    ∑ r : Fin n, frenetMatrix n (fun q ↦ k q s t) ⟨0, by omega⟩ r *
      frameRotationCoeff V ⟨1, by omega⟩ r s t = 0 := by
  rw [sum_frenetMatrix_row_psi]
  have hj0 : ¬(0 < (⟨0, by omega⟩ : Fin n).val) := by simp
  have hjn : (⟨0, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
  simp only [hjn, hj0, ↓reduceDIte, sub_zero]
  have heq : (⟨(⟨0, by omega⟩ : Fin n).val + 1, hjn⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext rfl
  rw [heq, frameRotationCoeff_self_of_contDiff hs ht hF hV ⟨1, by omega⟩, mul_zero]

private lemma sum_psi_frenetMatrix_col_one {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t)) :
    ∑ r : Fin n, frameRotationCoeff V r ⟨0, by omega⟩ s t *
      frenetMatrix n (fun q ↦ k q s t) r ⟨1, by omega⟩ =
      -(if h2 : 2 < n then
        frameRotationCoeff V ⟨2, h2⟩ ⟨0, by omega⟩ s t * k 1 s t
      else 0) := by
  rw [sum_psi_frenetMatrix_col]
  have hp0 : 0 < (⟨1, by omega⟩ : Fin n).val := by simp
  simp only [hp0, ↓reduceDIte]
  have h00 : frameRotationCoeff V ⟨(⟨1, by omega⟩ : Fin n).val - 1, by omega⟩
      ⟨0, by omega⟩ s t = 0 := by
    have heq : (⟨(⟨1, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
      Fin.ext rfl
    rw [heq]
    exact frameRotationCoeff_self_of_contDiff hs ht hF hV ⟨0, by omega⟩
  rw [h00, zero_mul, zero_sub]

end ZeroCurvatureCompatibility

section CurvatureEvolutionPDEs

/-- **First curvature evolution PDE** for $n \ge 4$:
$$\frac{\partial k_0}{\partial t} = f_1 k_0^2 + f_0 \frac{\partial k_0}{\partial u}
  + \frac{\partial^2 f_1}{\partial u^2} - 2 \frac{\partial f_2}{\partial u} k_1
  - f_2 \frac{\partial k_1}{\partial u} - f_1 k_1^2 + f_3 k_2 k_1$$
(in $1$-based notation $\partial_t k_1 = f_2 k_1^2 + f_1 \partial_s k_1 + \partial_s^2 f_2
- 2(\partial_s f_3)k_2 - f_3 \partial_s k_2 - f_2 k_2^2 + f_4 k_3 k_2$). -/
theorem partialT_curvature_zero {n : ℕ} (hn : 4 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 3 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (hflow : IsCurveFlowDecomposition α V f I T) :
    partialT (k 0) s t =
      f ⟨1, by omega⟩ s t * (k 0 s t) ^ 2 +
        f ⟨0, by omega⟩ s t * partialU (k 0) s t +
        partialU (partialU (f ⟨1, by omega⟩)) s t -
        2 * partialU (f ⟨2, by omega⟩) s t * k 1 s t -
        f ⟨2, by omega⟩ s t * partialU (k 1) s t -
        f ⟨1, by omega⟩ s t * (k 1 s t) ^ 2 +
        f ⟨3, by omega⟩ s t * k 2 s t * k 1 s t := by
  have hcomp := partialT_curvature_eq_compatibility hs ht hF hV (m := 0) (by omega)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  have hdA1 : partialU (frameRotationCoeff V i1 i0) s t = partialU (frenetFlowCoeff f k i1) s t :=
    partialU_frameRotationCoeff_one_zero (by omega) hs ht hα hF hV hflow
  have hA1_u : partialU (frenetFlowCoeff f k i1) s t =
      partialU (f i0) s t * k 0 s t + f i0 s t * partialU (k 0) s t +
        partialU (partialU (f i1)) s t - partialU (f i2) s t * k 1 s t -
        f i2 s t * partialU (k 1) s t := by
    have h := partialU_frenetFlowCoeff_middle hs ht hα hF hV hflow i1
      (by dsimp [i1]; omega) (by dsimp [i1]; omega)
    simpa [i0, i1, i2] using h
  have hinext : partialU (f i0) s t = f i1 s t * k 0 s t :=
    partialU_frenet_zero_eq_of_isMovingFrenetFrameOn (by omega) hs ht
      (hα.of_le (by norm_num)) hF hflow
  have hcol : ∑ r : Fin n, frameRotationCoeff V r i0 s t *
      frenetMatrix n (fun q ↦ k q s t) r i1 =
      -(f i1 s t * k 1 s t + partialU (f i2) s t - f i3 s t * k 2 s t) * k 1 s t := by
    have h := sum_psi_frenetMatrix_col_one (n := n) (by omega) hs ht hF hV
    have h2 : 2 < n := by omega
    simp only [h2, ↓reduceDIte] at h
    have h20 : frameRotationCoeff V ⟨2, h2⟩ i0 s t = frenetFlowCoeff f k i2 s t := by
      have heq : (⟨2, h2⟩ : Fin n) = i2 := Fin.ext rfl
      rw [heq, frameRotationCoeff_skew_of_contDiff hs ht hF hV i2 i0,
        frameRotationCoeff_zero_right_of_contDiff (by omega) hs ht hα hF hV hflow i2
          (by dsimp [i2]; omega), neg_neg]
    have hA2 : frenetFlowCoeff f k i2 s t =
        f i1 s t * k 1 s t + partialU (f i2) s t - f i3 s t * k 2 s t := by
      have hm := frenetFlowCoeff_middle f k i2 (by dsimp [i2]; omega) (by dsimp [i2]; omega) s t
      simpa [i1, i2, i3] using hm
    change ∑ r : Fin n, frameRotationCoeff V r ⟨0, by omega⟩ s t *
      frenetMatrix n (fun q ↦ k q s t) r ⟨1, by omega⟩ = _
    rw [h, h20, hA2]
    ring
  have hrow : ∑ r : Fin n, frenetMatrix n (fun q ↦ k q s t) i0 r *
      frameRotationCoeff V i1 r s t = 0 :=
    sum_frenetMatrix_row_zero_psi (by omega) hs ht hF hV
  change partialT (k 0) s t =
    f i1 s t * (k 0 s t) ^ 2 + f i0 s t * partialU (k 0) s t +
      partialU (partialU (f i1)) s t - 2 * partialU (f i2) s t * k 1 s t -
      f i2 s t * partialU (k 1) s t - f i1 s t * (k 1 s t) ^ 2 +
      f i3 s t * k 2 s t * k 1 s t
  rw [hcomp]
  change partialU (frameRotationCoeff V i1 i0) s t +
    (∑ r : Fin n, frameRotationCoeff V r i0 s t * frenetMatrix n (fun q ↦ k q s t) r i1) -
    (∑ r : Fin n, frenetMatrix n (fun q ↦ k q s t) i0 r * frameRotationCoeff V i1 r s t) = _
  rw [hdA1, hA1_u, hinext, hcol, hrow]
  ring

/-- Arclength-derivative form of the first curvature evolution PDE ($n \ge 4$) using
`arcLengthDeriv`. -/
theorem partialT_curvature_zero_arcLength {n : ℕ} (hn : 4 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 3 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (hflow : IsCurveFlowDecomposition α V f I T) :
    partialT (k 0) s t =
      f ⟨1, by omega⟩ s t * (k 0 s t) ^ 2 +
        f ⟨0, by omega⟩ s t * arcLengthDeriv α (k 0) s t +
        arcLengthDeriv α (arcLengthDeriv α (f ⟨1, by omega⟩)) s t -
        2 * arcLengthDeriv α (f ⟨2, by omega⟩) s t * k 1 s t -
        f ⟨2, by omega⟩ s t * arcLengthDeriv α (k 1) s t -
        f ⟨1, by omega⟩ s t * (k 1 s t) ^ 2 +
        f ⟨3, by omega⟩ s t * k 2 s t * k 1 s t := by
  have hv_all : ∀ s' ∈ I, curveSpeed α s' t = 1 :=
    fun s' hs' ↦ curveSpeed_eq_one_of_isMovingFrenetFrameOn (by omega) hs'
      (hF t (interior_subset ht))
  have hv1 : curveSpeed α s t = 1 := hv_all s (interior_subset hs)
  rw [partialT_curvature_zero hn hs ht hα hF hV hflow,
    arcLengthDeriv_of_curveSpeed_eq_one hv1,
    arcLengthDeriv_arcLengthDeriv_of_speed_one hs hv_all,
    arcLengthDeriv_of_curveSpeed_eq_one hv1,
    arcLengthDeriv_of_curveSpeed_eq_one hv1]

/-- First curvature evolution PDE in $E^3$ ($n = 3$, where $f_3 = 0$ and $k_2 = 0$):
$$\frac{\partial k_0}{\partial t} = f_1 k_0^2 + f_0 \frac{\partial k_0}{\partial u}
  + \frac{\partial^2 f_1}{\partial u^2} - 2 \frac{\partial f_2}{\partial u} k_1
  - f_2 \frac{\partial k_1}{\partial u} - f_1 k_1^2.$$ -/
theorem partialT_curvature_zero_three
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {V : Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin 3 → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 3 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin 3, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (hflow : IsCurveFlowDecomposition α V f I T) :
    partialT (k 0) s t =
      f 1 s t * (k 0 s t) ^ 2 +
        f 0 s t * partialU (k 0) s t +
        partialU (partialU (f 1)) s t -
        2 * partialU (f 2) s t * k 1 s t -
        f 2 s t * partialU (k 1) s t -
        f 1 s t * (k 1 s t) ^ 2 := by
  have hcomp := partialT_curvature_eq_compatibility hs ht hF hV (m := 0) (by omega)
  have hdA1 : partialU (frameRotationCoeff V 1 0) s t = partialU (frenetFlowCoeff f k 1) s t :=
    partialU_frameRotationCoeff_one_zero (by omega) hs ht hα hF hV hflow
  have hA1_u : partialU (frenetFlowCoeff f k 1) s t =
      partialU (f 0) s t * k 0 s t + f 0 s t * partialU (k 0) s t +
        partialU (partialU (f 1)) s t - partialU (f 2) s t * k 1 s t -
        f 2 s t * partialU (k 1) s t := by
    have h := partialU_frenetFlowCoeff_middle hs ht hα hF hV hflow 1 (by decide) (by decide)
    simpa using h
  have hinext : partialU (f 0) s t = f 1 s t * k 0 s t :=
    partialU_frenet_zero_eq_of_isMovingFrenetFrameOn (by omega) hs ht
      (hα.of_le (by norm_num)) hF hflow
  have hcol : ∑ r : Fin 3, frameRotationCoeff V r 0 s t *
      frenetMatrix 3 (fun q ↦ k q s t) r 1 =
      -(f 1 s t * k 1 s t + partialU (f 2) s t) * k 1 s t := by
    have h := sum_psi_frenetMatrix_col_one (n := 3) (by omega) hs ht hF hV
    have h2 : (2 : ℕ) < 3 := by omega
    simp only [h2, ↓reduceDIte] at h
    have h20 : frameRotationCoeff V 2 0 s t = frenetFlowCoeff f k 2 s t := by
      rw [frameRotationCoeff_skew_of_contDiff hs ht hF hV 2 0]
      change -frameRotationCoeff V ⟨0, by omega⟩ 2 s t = frenetFlowCoeff f k 2 s t
      rw [frameRotationCoeff_zero_right_of_contDiff (by omega) hs ht hα hF hV hflow 2 (by decide),
        neg_neg]
    have hA2 : frenetFlowCoeff f k 2 s t = f 1 s t * k 1 s t + partialU (f 2) s t := by
      have hm := frenetFlowCoeff_last (n := 3) (by omega) f k s t
      simpa using hm
    change ∑ r : Fin 3, frameRotationCoeff V r ⟨0, by omega⟩ s t *
      frenetMatrix 3 (fun q ↦ k q s t) r ⟨1, by omega⟩ = _
    rw [h]
    change -(frameRotationCoeff V 2 0 s t * k 1 s t) = _
    rw [h20, hA2]
    ring
  have hrow : ∑ r : Fin 3, frenetMatrix 3 (fun q ↦ k q s t) 0 r *
      frameRotationCoeff V 1 r s t = 0 :=
    sum_frenetMatrix_row_zero_psi (by omega) hs ht hF hV
  rw [hcomp]
  change partialU (frameRotationCoeff V 1 0) s t +
    (∑ r : Fin 3, frameRotationCoeff V r 0 s t * frenetMatrix 3 (fun q ↦ k q s t) r 1) -
    (∑ r : Fin 3, frenetMatrix 3 (fun q ↦ k q s t) 0 r * frameRotationCoeff V 1 r s t) = _
  rw [hdA1, hA1_u, hinext, hcol, hrow]
  ring

/-- First curvature evolution PDE in $E^2$ ($n = 2$, planar curve flow where $f_2 = 0$ and
$k_1 = 0$):
$$\frac{\partial k_0}{\partial t} = f_1 k_0^2 + f_0 \frac{\partial k_0}{\partial u}
  + \frac{\partial^2 f_1}{\partial u^2}.$$ -/
theorem partialT_curvature_zero_two
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {V : Fin 2 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {k : ℕ → ℝ → ℝ → ℝ}
    {f : Fin 2 → ℝ → ℝ → ℝ} {I T : Set ℝ} {s t : ℝ}
    (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hα : ContDiffAt ℝ 3 (Function.uncurry α) (s, t))
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin 2, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (hflow : IsCurveFlowDecomposition α V f I T) :
    partialT (k 0) s t =
      f 1 s t * (k 0 s t) ^ 2 +
        f 0 s t * partialU (k 0) s t +
        partialU (partialU (f 1)) s t := by
  have hcomp := partialT_curvature_eq_compatibility hs ht hF hV (m := 0) (by omega)
  have hdA1 : partialU (frameRotationCoeff V 1 0) s t = partialU (frenetFlowCoeff f k 1) s t :=
    partialU_frameRotationCoeff_one_zero (by omega) hs ht hα hF hV hflow
  have hcd_f : ∀ i : Fin 2, ContDiffAt ℝ 2 (Function.uncurry (f i)) (s, t) :=
    contDiffAt_coeff_two hs ht hα hF hV hflow
  have hf0_diff : DifferentiableAt ℝ (fun s' ↦ f 0 s' t) s :=
    ((hcd_f 0).differentiableAt two_ne_zero).comp
      (f := fun s' ↦ (s', t)) (g := Function.uncurry (f 0)) s
      (hasDerivAt_pair_left s t).differentiableAt
  have hUf1_diff : DifferentiableAt ℝ (fun s' ↦ partialU (f 1) s' t) s :=
    ((contDiffAt_partialU (m := 1) (hcd_f 1)).differentiableAt one_ne_zero).comp
      (f := fun s' ↦ (s', t)) (g := Function.uncurry (partialU (f 1))) s
      (hasDerivAt_pair_left s t).differentiableAt
  have hk0_diff : DifferentiableAt ℝ (fun s' ↦ k 0 s' t) s :=
    (differentiableAt_curvature_u_and_t hs ht hF hV (m := 0) (by omega)).1
  have hA1_u : partialU (frenetFlowCoeff f k 1) s t =
      partialU (f 0) s t * k 0 s t + f 0 s t * partialU (k 0) s t +
        partialU (partialU (f 1)) s t := by
    have h1 : HasDerivAt (fun s' ↦ f 0 s' t * k 0 s' t + partialU (f 1) s' t)
        (partialU (f 0) s t * k 0 s t + f 0 s t * partialU (k 0) s t +
          partialU (partialU (f 1)) s t) s :=
      (hf0_diff.hasDerivAt.mul hk0_diff.hasDerivAt).add hUf1_diff.hasDerivAt
    have heq : (fun s' ↦ frenetFlowCoeff f k 1 s' t) =
        fun s' ↦ f 0 s' t * k 0 s' t + partialU (f 1) s' t := by
      ext s'
      have h := frenetFlowCoeff_last (n := 2) (by omega) f k s' t
      simpa using h
    rw [partialU_def, heq, h1.deriv]
  have hinext : partialU (f 0) s t = f 1 s t * k 0 s t :=
    partialU_frenet_zero_eq_of_isMovingFrenetFrameOn (by omega) hs ht
      (hα.of_le (by norm_num)) hF hflow
  have hcol : ∑ r : Fin 2, frameRotationCoeff V r 0 s t *
      frenetMatrix 2 (fun q ↦ k q s t) r 1 = 0 := by
    have h := sum_psi_frenetMatrix_col_one (n := 2) (by omega) hs ht hF hV
    simpa using h
  have hrow : ∑ r : Fin 2, frenetMatrix 2 (fun q ↦ k q s t) 0 r *
      frameRotationCoeff V 1 r s t = 0 :=
    sum_frenetMatrix_row_zero_psi (by omega) hs ht hF hV
  rw [hcomp]
  change partialU (frameRotationCoeff V 1 0) s t +
    (∑ r : Fin 2, frameRotationCoeff V r 0 s t * frenetMatrix 2 (fun q ↦ k q s t) r 1) -
    (∑ r : Fin 2, frenetMatrix 2 (fun q ↦ k q s t) 0 r * frameRotationCoeff V 1 r s t) = _
  rw [hdA1, hA1_u, hinext, hcol, hrow]
  ring

/-- **Second curvature evolution PDE** for $1 \le i < n - 1$ ($0$-based indexing, corresponding
to $1 < i < n$ in $1$-based indexing):
$$\frac{\partial k_{i-1}}{\partial t} = -\frac{\partial \Psi_{i-1, i}}{\partial u}
  - \Psi_{i-2, i} k_{i-2} + k_i \Psi_{i-1, i+1}.$$
(When $i = 1$, the $i - 2$ term vanishes since $\Psi_{0, 1}$ is not coupled to a lower curvature;
see `partialT_curvature_zero_of_pred`.) -/
theorem partialT_curvature_pred {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (i : Fin n) (hi0 : 0 < i.val) (hin : i.val + 1 < n) :
    partialT (k (i.val - 1)) s t =
      -partialU (frameRotationCoeff V ⟨i.val - 1, by omega⟩ i) s t -
        (if hi2 : 2 ≤ i.val then
          frameRotationCoeff V ⟨i.val - 2, by omega⟩ i s t * k (i.val - 2) s t
        else 0) +
        k i.val s t * frameRotationCoeff V ⟨i.val - 1, by omega⟩ ⟨i.val + 1, hin⟩ s t := by
  have hm : (i.val - 1) + 1 < n := by omega
  have hcomp := partialT_curvature_eq_compatibility hs ht hF hV (m := i.val - 1) hm
  let im : Fin n := ⟨i.val - 1, by omega⟩
  let ip : Fin n := ⟨i.val + 1, hin⟩
  have hsucc : (⟨(i.val - 1) + 1, hm⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  have hpred : (⟨i.val - 1, by omega⟩ : Fin n) = im := rfl
  rw [hsucc, hpred] at hcomp
  have hd_skew : partialU (frameRotationCoeff V i im) s t =
      -partialU (frameRotationCoeff V im i) s t :=
    partialU_frameRotationCoeff_skew hs ht hF hV i im
  have hcol : ∑ r : Fin n, frameRotationCoeff V r im s t *
      frenetMatrix n (fun q ↦ k q s t) r i =
      k i.val s t * frameRotationCoeff V im ip s t := by
    rw [sum_psi_frenetMatrix_col]
    simp only [hi0, hin, ↓reduceDIte]
    have hdiag : frameRotationCoeff V ⟨i.val - 1, by omega⟩ im s t = 0 :=
      frameRotationCoeff_self_of_contDiff hs ht hF hV im
    have hup : frameRotationCoeff V ⟨i.val + 1, hin⟩ im s t =
        -frameRotationCoeff V im ip s t :=
      frameRotationCoeff_skew_of_contDiff hs ht hF hV ip im
    rw [hdiag, zero_mul, zero_sub, hup]
    ring
  have hrow : ∑ r : Fin n, frenetMatrix n (fun q ↦ k q s t) im r *
      frameRotationCoeff V i r s t =
      (if hi2 : 2 ≤ i.val then
        frameRotationCoeff V ⟨i.val - 2, by omega⟩ i s t * k (i.val - 2) s t
      else 0) := by
    rw [sum_frenetMatrix_row_psi]
    have himn : im.val + 1 < n := by dsimp [im]; omega
    simp only [himn, ↓reduceDIte]
    have hdiag : frameRotationCoeff V i ⟨im.val + 1, himn⟩ s t = 0 := by
      have heq : (⟨im.val + 1, himn⟩ : Fin n) = i := Fin.ext (by dsimp [im]; omega)
      rw [heq]
      exact frameRotationCoeff_self_of_contDiff hs ht hF hV i
    rw [hdiag, mul_zero, zero_sub]
    by_cases hi2 : 2 ≤ i.val
    · have him0 : 0 < im.val := by dsimp [im]; omega
      simp only [hi2, him0, ↓reduceDIte]
      have hidx : (⟨im.val - 1, by omega⟩ : Fin n) = ⟨i.val - 2, by omega⟩ :=
        Fin.ext (by dsimp [im]; omega)
      have hval : im.val - 1 = i.val - 2 := by dsimp [im]; omega
      rw [hidx, hval, frameRotationCoeff_skew_of_contDiff hs ht hF hV i ⟨i.val - 2, by omega⟩]
      ring
    · have him0 : ¬(0 < im.val) := by dsimp [im]; omega
      simp only [hi2, him0, ↓reduceDIte, neg_zero]
  change partialT (k (i.val - 1)) s t =
    -partialU (frameRotationCoeff V im i) s t -
      (if hi2 : 2 ≤ i.val then
        frameRotationCoeff V ⟨i.val - 2, by omega⟩ i s t * k (i.val - 2) s t
      else 0) +
      k i.val s t * frameRotationCoeff V im ip s t
  rw [hcomp, hd_skew, hcol, hrow]
  split_ifs with hi2 <;> ring

/-- Arclength-derivative form of the second curvature evolution PDE ($0 < i < n - 1$) using
`arcLengthDeriv`. -/
theorem partialT_curvature_pred_arcLength {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (i : Fin n) (hi0 : 0 < i.val) (hin : i.val + 1 < n) :
    partialT (k (i.val - 1)) s t =
      -arcLengthDeriv α (frameRotationCoeff V ⟨i.val - 1, by omega⟩ i) s t -
        (if hi2 : 2 ≤ i.val then
          frameRotationCoeff V ⟨i.val - 2, by omega⟩ i s t * k (i.val - 2) s t
        else 0) +
        k i.val s t * frameRotationCoeff V ⟨i.val - 1, by omega⟩ ⟨i.val + 1, hin⟩ s t := by
  have hv1 : curveSpeed α s t = 1 :=
    curveSpeed_eq_one_of_isMovingFrenetFrameOn (by omega) (interior_subset hs)
      (hF t (interior_subset ht))
  rw [partialT_curvature_pred hs ht hF hV i hi0 hin, arcLengthDeriv_of_curveSpeed_eq_one hv1]

/-- Boundary specialization of `partialT_curvature_pred` at $i = 1$ ($n \ge 3$):
$$\frac{\partial k_0}{\partial t} = -\frac{\partial \Psi_{0, 1}}{\partial u}
  + k_1 \Psi_{0, 2}.$$ -/
theorem partialT_curvature_zero_of_pred {n : ℕ} (hn : 3 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t)) :
    partialT (k 0) s t =
      -partialU (frameRotationCoeff V ⟨0, by omega⟩ ⟨1, by omega⟩) s t +
        k 1 s t * frameRotationCoeff V ⟨0, by omega⟩ ⟨2, by omega⟩ s t := by
  have h := partialT_curvature_pred hs ht hF hV ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  simpa using h

/-- **Third curvature evolution PDE** for $1 \le i < n - 2$ ($0$-based indexing, where
$i + 2 < n$, so $k_{i+1}$ is an interior curvature):
$$\frac{\partial k_i}{\partial t} = \frac{\partial \Psi_{i+1, i}}{\partial u}
  - \Psi_{i+2, i} k_{i+1} + k_{i-1} \Psi_{i+1, i-1}.$$ -/
theorem partialT_curvature_succ {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (i : Fin n) (hi0 : 0 < i.val) (hin2 : i.val + 2 < n) :
    partialT (k i.val) s t =
      partialU (frameRotationCoeff V ⟨i.val + 1, by omega⟩ i) s t -
        frameRotationCoeff V ⟨i.val + 2, hin2⟩ i s t * k (i.val + 1) s t +
        k (i.val - 1) s t *
          frameRotationCoeff V ⟨i.val + 1, by omega⟩ ⟨i.val - 1, by omega⟩ s t := by
  have hm : i.val + 1 < n := by omega
  have hcomp := partialT_curvature_eq_compatibility hs ht hF hV (m := i.val) hm
  let im : Fin n := ⟨i.val - 1, by omega⟩
  let ip : Fin n := ⟨i.val + 1, hm⟩
  let ipp : Fin n := ⟨i.val + 2, hin2⟩
  have hcur : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
  rw [hcur] at hcomp
  have hcol : ∑ r : Fin n, frameRotationCoeff V r i s t *
      frenetMatrix n (fun q ↦ k q s t) r ip =
      -(frameRotationCoeff V ipp i s t * k (i.val + 1) s t) := by
    rw [sum_psi_frenetMatrix_col]
    have hip0 : 0 < ip.val := by dsimp [ip]; omega
    have hipn : ip.val + 1 < n := by dsimp [ip]; omega
    simp only [hip0, hipn, ↓reduceDIte]
    have hdiag : frameRotationCoeff V ⟨ip.val - 1, by omega⟩ i s t = 0 := by
      have heq : (⟨ip.val - 1, by omega⟩ : Fin n) = i := Fin.ext rfl
      rw [heq]
      exact frameRotationCoeff_self_of_contDiff hs ht hF hV i
    have hidx : (⟨ip.val + 1, hipn⟩ : Fin n) = ipp := Fin.ext rfl
    have hval : ip.val = i.val + 1 := rfl
    rw [hdiag, zero_mul, zero_sub, hidx, hval]
  have hrow : ∑ r : Fin n, frenetMatrix n (fun q ↦ k q s t) i r *
      frameRotationCoeff V ip r s t =
      -(k (i.val - 1) s t * frameRotationCoeff V ip im s t) := by
    rw [sum_frenetMatrix_row_psi]
    simp only [hm, hi0, ↓reduceDIte]
    have hdiag : frameRotationCoeff V ip ⟨i.val + 1, hm⟩ s t = 0 :=
      frameRotationCoeff_self_of_contDiff hs ht hF hV ip
    rw [hdiag, mul_zero, zero_sub]
  change partialT (k i.val) s t =
    partialU (frameRotationCoeff V ip i) s t -
      frameRotationCoeff V ipp i s t * k (i.val + 1) s t +
      k (i.val - 1) s t * frameRotationCoeff V ip im s t
  rw [hcomp, hcol, hrow]
  ring

/-- Arclength-derivative form of the third curvature evolution PDE ($0 < i < n - 2$) using
`arcLengthDeriv`. -/
theorem partialT_curvature_succ_arcLength {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (i : Fin n) (hi0 : 0 < i.val) (hin2 : i.val + 2 < n) :
    partialT (k i.val) s t =
      arcLengthDeriv α (frameRotationCoeff V ⟨i.val + 1, by omega⟩ i) s t -
        frameRotationCoeff V ⟨i.val + 2, hin2⟩ i s t * k (i.val + 1) s t +
        k (i.val - 1) s t *
          frameRotationCoeff V ⟨i.val + 1, by omega⟩ ⟨i.val - 1, by omega⟩ s t := by
  have hv1 : curveSpeed α s t = 1 :=
    curveSpeed_eq_one_of_isMovingFrenetFrameOn (by omega) (interior_subset hs)
      (hF t (interior_subset ht))
  rw [partialT_curvature_succ hs ht hF hV i hi0 hin2, arcLengthDeriv_of_curveSpeed_eq_one hv1]

/-- Boundary specialization of the third curvature evolution PDE at $i = n - 2$ ($i + 2 = n$,
$0 < i$), where $k_{i+1} = k_{n-1} = 0$:
$$\frac{\partial k_i}{\partial t} = \frac{\partial \Psi_{i+1, i}}{\partial u}
  + k_{i-1} \Psi_{i+1, i-1}.$$ -/
theorem partialT_curvature_penultimate {n : ℕ}
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t))
    (i : Fin n) (hi0 : 0 < i.val) (hin2 : i.val + 2 = n) :
    partialT (k i.val) s t =
      partialU (frameRotationCoeff V ⟨i.val + 1, by omega⟩ i) s t +
        k (i.val - 1) s t *
          frameRotationCoeff V ⟨i.val + 1, by omega⟩ ⟨i.val - 1, by omega⟩ s t := by
  have hm : i.val + 1 < n := by omega
  have hcomp := partialT_curvature_eq_compatibility hs ht hF hV (m := i.val) hm
  let im : Fin n := ⟨i.val - 1, by omega⟩
  let ip : Fin n := ⟨i.val + 1, hm⟩
  have hcur : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
  rw [hcur] at hcomp
  have hcol : ∑ r : Fin n, frameRotationCoeff V r i s t *
      frenetMatrix n (fun q ↦ k q s t) r ip = 0 := by
    rw [sum_psi_frenetMatrix_col]
    have hip0 : 0 < ip.val := by dsimp [ip]; omega
    have hipn : ¬(ip.val + 1 < n) := by dsimp [ip]; omega
    simp only [hip0, hipn, ↓reduceDIte, sub_zero]
    have hdiag : frameRotationCoeff V ⟨ip.val - 1, by omega⟩ i s t = 0 := by
      have heq : (⟨ip.val - 1, by omega⟩ : Fin n) = i := Fin.ext rfl
      rw [heq]
      exact frameRotationCoeff_self_of_contDiff hs ht hF hV i
    rw [hdiag, zero_mul]
  have hrow : ∑ r : Fin n, frenetMatrix n (fun q ↦ k q s t) i r *
      frameRotationCoeff V ip r s t =
      -(k (i.val - 1) s t * frameRotationCoeff V ip im s t) := by
    rw [sum_frenetMatrix_row_psi]
    simp only [hm, hi0, ↓reduceDIte]
    have hdiag : frameRotationCoeff V ip ⟨i.val + 1, hm⟩ s t = 0 :=
      frameRotationCoeff_self_of_contDiff hs ht hF hV ip
    rw [hdiag, mul_zero, zero_sub]
  change partialT (k i.val) s t =
    partialU (frameRotationCoeff V ip i) s t +
      k (i.val - 1) s t * frameRotationCoeff V ip im s t
  rw [hcomp, hcol, hrow]
  ring

/-- **Fourth curvature evolution PDE** for $n \ge 3$:
$$\frac{\partial k_{n-2}}{\partial t} = -\frac{\partial \Psi_{n-2, n-1}}{\partial u}
  - \Psi_{n-3, n-1} k_{n-3}$$
(in $1$-based notation $\partial_t k_{n-1} = -\partial_s \Psi_{(n-1)n} - \Psi_{(n-2)n} k_{n-2}$). -/
theorem partialT_curvature_last {n : ℕ} (hn : 3 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t)) :
    partialT (k (n - 2)) s t =
      -partialU (frameRotationCoeff V ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) s t -
        frameRotationCoeff V ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩ s t * k (n - 3) s t := by
  let ipen : Fin n := ⟨n - 2, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  let iprev : Fin n := ⟨n - 3, by omega⟩
  have hpen := partialT_curvature_penultimate hs ht hF hV ipen
    (by dsimp [ipen]; omega) (by dsimp [ipen]; omega)
  have hipen1 : ipen.val + 1 < n := by dsimp [ipen]; omega
  have hidx1 : (⟨ipen.val + 1, hipen1⟩ : Fin n) = ilast :=
    Fin.ext (by dsimp [ipen, ilast]; omega)
  have hidx2 : (⟨ipen.val - 1, by omega⟩ : Fin n) = iprev :=
    Fin.ext (by dsimp [ipen, iprev]; omega)
  have hval1 : ipen.val = n - 2 := rfl
  have hval2 : ipen.val - 1 = n - 3 := by dsimp [ipen]; omega
  rw [hidx1, hidx2, hval1, hval2] at hpen
  have hd_skew : partialU (frameRotationCoeff V ilast ipen) s t =
      -partialU (frameRotationCoeff V ipen ilast) s t :=
    partialU_frameRotationCoeff_skew hs ht hF hV ilast ipen
  have hskew2 : frameRotationCoeff V ilast iprev s t = -frameRotationCoeff V iprev ilast s t :=
    frameRotationCoeff_skew_of_contDiff hs ht hF hV ilast iprev
  change partialT (k (n - 2)) s t =
    -partialU (frameRotationCoeff V ipen ilast) s t -
      frameRotationCoeff V iprev ilast s t * k (n - 3) s t
  rw [hpen, hd_skew, hskew2]
  ring

/-- Arclength-derivative form of the fourth curvature evolution PDE ($n \ge 3$) using
`arcLengthDeriv`. -/
theorem partialT_curvature_last_arcLength {n : ℕ} (hn : 3 ≤ n)
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {V : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin n, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t)) :
    partialT (k (n - 2)) s t =
      -arcLengthDeriv α (frameRotationCoeff V ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) s t -
        frameRotationCoeff V ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩ s t * k (n - 3) s t := by
  have hv1 : curveSpeed α s t = 1 :=
    curveSpeed_eq_one_of_isMovingFrenetFrameOn (by omega) (interior_subset hs)
      (hF t (interior_subset ht))
  rw [partialT_curvature_last hn hs ht hF hV, arcLengthDeriv_of_curveSpeed_eq_one hv1]

/-- Boundary specialization of the fourth curvature evolution PDE in $E^2$ ($n = 2$), where
$k_{n-2} = k_0$:
$$\frac{\partial k_0}{\partial t} = -\frac{\partial \Psi_{0, 1}}{\partial u}.$$ -/
theorem partialT_curvature_last_two
    {α : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {V : Fin 2 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {k : ℕ → ℝ → ℝ → ℝ}
    {I T : Set ℝ} {s t : ℝ} (hs : s ∈ interior I) (ht : t ∈ interior T)
    (hF : ∀ t' ∈ T, IsMovingFrenetFrameOn (fun s' ↦ α s' t')
      (fun i s' ↦ V i s' t') (fun m s' ↦ k m s' t') I)
    (hV : ∀ i : Fin 2, ContDiffAt ℝ 2 (Function.uncurry (V i)) (s, t)) :
    partialT (k 0) s t = -partialU (frameRotationCoeff V 0 1) s t := by
  have hcomp := partialT_curvature_eq_compatibility hs ht hF hV (m := 0) (by omega)
  have hcol : ∑ r : Fin 2, frameRotationCoeff V r 0 s t *
      frenetMatrix 2 (fun q ↦ k q s t) r 1 = 0 := by
    have h := sum_psi_frenetMatrix_col_one (n := 2) (by omega) hs ht hF hV
    simpa using h
  have hrow : ∑ r : Fin 2, frenetMatrix 2 (fun q ↦ k q s t) 0 r *
      frameRotationCoeff V 1 r s t = 0 :=
    sum_frenetMatrix_row_zero_psi (by omega) hs ht hF hV
  have hd_skew : partialU (frameRotationCoeff V 1 0) s t =
      -partialU (frameRotationCoeff V 0 1) s t :=
    partialU_frameRotationCoeff_skew hs ht hF hV 1 0
  rw [hcomp]
  change partialU (frameRotationCoeff V 1 0) s t +
    (∑ r : Fin 2, frameRotationCoeff V r 0 s t * frenetMatrix 2 (fun q ↦ k q s t) r 1) -
    (∑ r : Fin 2, frenetMatrix 2 (fun q ↦ k q s t) 0 r * frameRotationCoeff V 1 r s t) = _
  rw [hd_skew, hcol, hrow]
  ring

end CurvatureEvolutionPDEs

end Papers.arxiv_1207_1543
