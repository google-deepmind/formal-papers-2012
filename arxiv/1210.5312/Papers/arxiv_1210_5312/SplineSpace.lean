module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Li, "On the dimension of splines spaces
   over T-meshes with smoothing cofactor-conformality method", arXiv:1210.5312v1,
   https://arxiv.org/abs/1210.5312v1. Original paper copyright (c) 2012 Xin Li, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_1210_5312.BiDegreePoly
public import Papers.arxiv_1210_5312.TMesh

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Analytic Spline Space over Regular Planar T-Meshes

Formalizes Section 2.2 of Xin Li (*"On the dimension of splines spaces over T-meshes with
smoothing cofactor-conformality method"*, `arXiv:1210.5312`) under standard Lean axioms, defining
the genuine anisotropic spline space `S(d₁, d₂, α, β, T)` on the planar domain
`T.domain ⊆ EuclideanSpace ℝ (Fin 2)` and establishing its exact `ℝ`-linear equivalence with
edge-divisible piecewise bi-degree polynomials.

## Main declarations

* **Zero extension and anisotropic smoothness**: `extendZero`, `IsCAlphaBeta`, `isCAlphaBeta_iff`.
* **Analytic spline space and algebraic cell-polynomial model**: `splineSpace`, `splineSpace_def`,
  `mem_splineSpace_iff`, `compatibleCellPolys`, `compatibleCellPolys_def`,
  `mem_compatibleCellPolys_iff`.
* **One-dimensional slice divisibility bridge**: `xFactor_pow_dvd_of_slice_contDiffOn`,
  `yFactor_pow_dvd_of_slice_contDiffOn`.
* **Pasting and linear equivalence**: `polyEval2_eq_on_closedRect_inter`,
  `splineSpaceEquivCompatible`, `splineSpaceEquivCompatible_apply_eval`,
  `splineSpaceEquivCompatible_symm_apply_eval`.

## Source correspondence

Corresponds to Section 2.2 (definition of the spline space `S(d₁, d₂, α, β, T)` on
`C^{α, β}(Ω)` and piecewise bi-degree polynomial representation across interior edges) of
`arXiv:1210.5312`.
-/

public section
noncomputable section

namespace Papers.arxiv_1210_5312

open scoped Polynomial

/-- Classical decidability of propositions inside `SplineSpace`. -/
local instance (priority := low) instPropDecidableSS (p : Prop) : Decidable p := Classical.dec p

private abbrev Mv2 := MvPolynomial (Fin 2) ℝ
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Zero Extension and Anisotropic Smoothness `C^{α, β}(Ω)` -/

/-- Extension by zero of a function `f : T.domain → ℝ` to the ambient plane
`EuclideanSpace ℝ (Fin 2)`. -/
def extendZero (T : RegularTMesh) (f : T.domain → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun z ↦ if hz : z ∈ T.domain then f ⟨z, hz⟩ else 0

theorem extendZero_def (T : RegularTMesh) (f : T.domain → ℝ) :
    extendZero T f = fun z ↦ if hz : z ∈ T.domain then f ⟨z, hz⟩ else 0 := by rfl

@[simp]
theorem extendZero_of_mem {T : RegularTMesh} {f : T.domain → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ T.domain) :
    extendZero T f z = f ⟨z, hz⟩ := by
  simp [extendZero_def, hz]

@[simp]
theorem extendZero_of_notMem {T : RegularTMesh} {f : T.domain → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ T.domain) :
    extendZero T f z = 0 := by
  simp [extendZero_def, hz]

@[simp]
theorem extendZero_zero (T : RegularTMesh) : extendZero T 0 = 0 := by
  funext z; by_cases hz : z ∈ T.domain <;> simp [hz]

@[simp]
theorem extendZero_add (T : RegularTMesh) (f g : T.domain → ℝ) :
    extendZero T (f + g) = extendZero T f + extendZero T g := by
  funext z; by_cases hz : z ∈ T.domain <;> simp [hz]

@[simp]
theorem extendZero_smul (T : RegularTMesh) (c : ℝ) (f : T.domain → ℝ) :
    extendZero T (c • f) = c • extendZero T f := by
  funext z; by_cases hz : z ∈ T.domain <;> simp [hz]

/-- Anisotropic smoothness `C^{α, β}(T.domain)`: continuity on `T.domain`, together with
`C^α` regularity along every horizontal slice and `C^β` regularity along every vertical slice
inside `T.openDomain`. -/
def IsCAlphaBeta (T : RegularTMesh) (α β : ℕ) (f : T.domain → ℝ) : Prop :=
  Continuous f ∧
    (∀ y : ℝ, ContDiffOn ℝ α
      (fun x ↦ extendZero T f (WithLp.toLp 2 ![x, y]))
      {x : ℝ | WithLp.toLp 2 ![x, y] ∈ T.openDomain}) ∧
    (∀ x : ℝ, ContDiffOn ℝ β
      (fun y ↦ extendZero T f (WithLp.toLp 2 ![x, y]))
      {y : ℝ | WithLp.toLp 2 ![x, y] ∈ T.openDomain})

theorem isCAlphaBeta_iff {T : RegularTMesh} {α β : ℕ} {f : T.domain → ℝ} :
    IsCAlphaBeta T α β f ↔
      Continuous f ∧
        (∀ y : ℝ, ContDiffOn ℝ α
          (fun x ↦ extendZero T f (WithLp.toLp 2 ![x, y]))
          {x : ℝ | WithLp.toLp 2 ![x, y] ∈ T.openDomain}) ∧
        (∀ x : ℝ, ContDiffOn ℝ β
          (fun y ↦ extendZero T f (WithLp.toLp 2 ![x, y]))
          {y : ℝ | WithLp.toLp 2 ![x, y] ∈ T.openDomain}) := by
  rfl

/-! ### 2. Analytic Spline Space and Compatible Cell Polynomials -/

/-- Analytic bi-degree `(d₁, d₂)` spline space `S(d₁, d₂, α, β, T)` over a regular T-mesh `T`:
functions in `C^{α, β}(T.domain)` whose restriction to every closed cell `c.closedRect` agrees
with a bivariate polynomial of bi-degree at most `(d₁, d₂)`. -/
def splineSpace (T : RegularTMesh) (d₁ d₂ α β : ℕ) : Submodule ℝ (T.domain → ℝ) where
  carrier :=
    {f | IsCAlphaBeta T α β f ∧
      ∀ c (hc : c ∈ T.cells), ∃ P ∈ biDegreeSubmodule d₁ d₂,
        ∀ p (hp : p ∈ c.closedRect),
          f ⟨p, T.mem_domain_iff.mpr ⟨c, hc, hp⟩⟩ = SimplexSpline.polyEval2 P p}
  zero_mem' := by
    refine ⟨⟨continuous_const, fun y ↦ ?_, fun x ↦ ?_⟩, fun c _ ↦
      ⟨0, (biDegreeSubmodule d₁ d₂).zero_mem, fun p _ ↦ by simp⟩⟩
    · simpa [extendZero_zero] using (contDiffOn_const (c := (0 : ℝ)))
    · simpa [extendZero_zero] using (contDiffOn_const (c := (0 : ℝ)))
  add_mem' {f g} hf hg := by
    refine ⟨⟨hf.1.1.add hg.1.1, fun y ↦ ?_, fun x ↦ ?_⟩, fun c hc ↦ ?_⟩
    · simpa [extendZero_add] using (hf.1.2.1 y).add (hg.1.2.1 y)
    · simpa [extendZero_add] using (hf.1.2.2 x).add (hg.1.2.2 x)
    · obtain ⟨P, hP, hfP⟩ := hf.2 c hc
      obtain ⟨Q, hQ, hgQ⟩ := hg.2 c hc
      refine ⟨P + Q, (biDegreeSubmodule d₁ d₂).add_mem hP hQ, fun p hp ↦ ?_⟩
      simp [hfP p hp, hgQ p hp]
  smul_mem' r {f} hf := by
    refine ⟨⟨hf.1.1.const_smul r, fun y ↦ ?_, fun x ↦ ?_⟩, fun c hc ↦ ?_⟩
    · simpa [extendZero_smul] using (hf.1.2.1 y).const_smul r
    · simpa [extendZero_smul] using (hf.1.2.2 x).const_smul r
    · obtain ⟨P, hP, hfP⟩ := hf.2 c hc
      refine ⟨r • P, (biDegreeSubmodule d₁ d₂).smul_mem r hP, fun p hp ↦ ?_⟩
      simp [hfP p hp]

theorem splineSpace_def (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    (splineSpace T d₁ d₂ α β : Set (T.domain → ℝ)) =
      {f | IsCAlphaBeta T α β f ∧
        ∀ c (hc : c ∈ T.cells), ∃ P ∈ biDegreeSubmodule d₁ d₂,
          ∀ p (hp : p ∈ c.closedRect),
            f ⟨p, T.mem_domain_iff.mpr ⟨c, hc, hp⟩⟩ = SimplexSpline.polyEval2 P p} := by
  rfl

@[simp]
theorem mem_splineSpace_iff {T : RegularTMesh} {d₁ d₂ α β : ℕ} {f : T.domain → ℝ} :
    f ∈ splineSpace T d₁ d₂ α β ↔
      IsCAlphaBeta T α β f ∧
        ∀ c (hc : c ∈ T.cells), ∃ P ∈ biDegreeSubmodule d₁ d₂,
          ∀ p (hp : p ∈ c.closedRect),
            f ⟨p, T.mem_domain_iff.mpr ⟨c, hc, hp⟩⟩ = SimplexSpline.polyEval2 P p := by
  rfl

/-- Submodule of per-cell bi-degree `(d₁, d₂)` polynomial assignments satisfying the algebraic
edge-divisibility conditions `(X₁ - y_e)^{β + 1} ∣ p_top - p_bot` across every horizontal interior
edge and `(X₀ - x_e)^{α + 1} ∣ p_right - p_left` across every vertical interior edge. -/
def compatibleCellPolys (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    Submodule ℝ ({c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂) where
  carrier :=
    {p | (∀ e : {e // e ∈ hEdges T.cells},
            yFactor e.1.y (β + 1) ∣
              (p ⟨e.1.topCell, (mem_hEdges_iff.mp e.2).2⟩ -
               p ⟨e.1.botCell, (mem_hEdges_iff.mp e.2).1⟩).1) ∧
         (∀ e : {e // e ∈ vEdges T.cells},
            xFactor e.1.x (α + 1) ∣
              (p ⟨e.1.rightCell, (mem_vEdges_iff.mp e.2).2⟩ -
               p ⟨e.1.leftCell, (mem_vEdges_iff.mp e.2).1⟩).1)}
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' {p q} hp hq := by
    refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · have h := dvd_add (hp.1 e) (hq.1 e); convert h using 1; simp [sub_eq_add_neg]; ring
    · have h := dvd_add (hp.2 e) (hq.2 e); convert h using 1; simp [sub_eq_add_neg]; ring
  smul_mem' r {p} hp := by
    refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · obtain ⟨Q, hQ⟩ := hp.1 e
      refine ⟨MvPolynomial.C r * Q, ?_⟩
      change r • (p ⟨e.1.topCell, _⟩).1 - r • (p ⟨e.1.botCell, _⟩).1 = _
      rw [← smul_sub, MvPolynomial.smul_eq_C_mul]
      have hQ' : (p ⟨e.1.topCell, (mem_hEdges_iff.mp e.2).2⟩).1 -
          (p ⟨e.1.botCell, (mem_hEdges_iff.mp e.2).1⟩).1 = yFactor e.1.y (β + 1) * Q := hQ
      rw [hQ']; ring
    · obtain ⟨Q, hQ⟩ := hp.2 e
      refine ⟨MvPolynomial.C r * Q, ?_⟩
      change r • (p ⟨e.1.rightCell, _⟩).1 - r • (p ⟨e.1.leftCell, _⟩).1 = _
      rw [← smul_sub, MvPolynomial.smul_eq_C_mul]
      have hQ' : (p ⟨e.1.rightCell, (mem_vEdges_iff.mp e.2).2⟩).1 -
          (p ⟨e.1.leftCell, (mem_vEdges_iff.mp e.2).1⟩).1 = xFactor e.1.x (α + 1) * Q := hQ
      rw [hQ']; ring

theorem compatibleCellPolys_def (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    (compatibleCellPolys T d₁ d₂ α β :
        Set ({c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂)) =
      {p | (∀ e : {e // e ∈ hEdges T.cells},
              yFactor e.1.y (β + 1) ∣
                (p ⟨e.1.topCell, (mem_hEdges_iff.mp e.2).2⟩ -
                 p ⟨e.1.botCell, (mem_hEdges_iff.mp e.2).1⟩).1) ∧
           (∀ e : {e // e ∈ vEdges T.cells},
              xFactor e.1.x (α + 1) ∣
                (p ⟨e.1.rightCell, (mem_vEdges_iff.mp e.2).2⟩ -
                 p ⟨e.1.leftCell, (mem_vEdges_iff.mp e.2).1⟩).1)} := by
  rfl

@[simp]
theorem mem_compatibleCellPolys_iff {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    {p : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂} :
    p ∈ compatibleCellPolys T d₁ d₂ α β ↔
      (∀ e : {e // e ∈ hEdges T.cells},
         yFactor e.1.y (β + 1) ∣
           (p ⟨e.1.topCell, (mem_hEdges_iff.mp e.2).2⟩ -
            p ⟨e.1.botCell, (mem_hEdges_iff.mp e.2).1⟩).1) ∧
      (∀ e : {e // e ∈ vEdges T.cells},
         xFactor e.1.x (α + 1) ∣
           (p ⟨e.1.rightCell, (mem_vEdges_iff.mp e.2).2⟩ -
            p ⟨e.1.leftCell, (mem_vEdges_iff.mp e.2).1⟩).1) := by
  rfl

/-! ### 3. One-Dimensional Slice Divisibility Bridge -/

private lemma monomial_fin2_eq (s : Fin 2 →₀ ℕ) (c : ℝ) :
    MvPolynomial.monomial s c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ (s 0) * MvPolynomial.X 1 ^ (s 1) := by
  have hs : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hs]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

private def toPoly0 : Mv2 →+* (ℝ[X])[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.X, Polynomial.C Polynomial.X]

private lemma eval_map_toPoly0 (P : Mv2) (u t : ℝ) :
    ((toPoly0 P).map (Polynomial.evalRingHom t)).eval u = MvPolynomial.eval ![u, t] P := by
  have h :
      ((Polynomial.evalRingHom u).comp (Polynomial.mapRingHom (Polynomial.evalRingHom t))).comp
        toPoly0 = MvPolynomial.eval ![u, t] := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp [toPoly0]) (fun i ↦ ?_)
    fin_cases i <;> simp [toPoly0]
  exact congrArg (fun f : Mv2 →+* ℝ ↦ f P) h

private lemma coeff_toPoly0 (P : Mv2) (k l : ℕ) :
    ((toPoly0 P).coeff k).coeff l = P.coeff (Finsupp.single 0 k + Finsupp.single 1 l) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have hm := monomial_fin2_eq d c
    rw [hm, map_mul, map_mul, map_pow, map_pow]
    simp only [toPoly0, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply]
    rw [← map_pow, mul_right_comm, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hk
    · subst hk
      simp only [Polynomial.coeff_C_mul_X_pow, ← hm, MvPolynomial.coeff_monomial]
      split_ifs with hl heq heq
      · rfl
      · subst hl; exact (heq (by ext i; fin_cases i <;> simp)).elim
      · exact (hl (by simpa using congrArg (fun q : Fin 2 →₀ ℕ ↦ q 1) heq.symm)).elim
      · rfl
    · simp only [Polynomial.coeff_zero, ← hm, MvPolynomial.coeff_monomial]
      symm; rw [ite_eq_right_iff]
      intro h; exact (hk (by simpa using congrArg (fun q : Fin 2 →₀ ℕ ↦ q 0) h.symm)).elim
  | add p q hp hq => simp [map_add, hp, hq]

private lemma coeff_eq_zero_of_slice_piecewise_zero {r : ℕ} {g : ℝ[X]} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContDiffOn ℝ r (fun u : ℝ ↦ if 0 ≤ u then g.eval u else 0) (Set.Ioo (-δ) δ)) :
    ∀ k ≤ r, g.coeff k = 0 := fun k hk ↦ by
  set h : ℝ → ℝ := fun u ↦ if 0 ≤ u then g.eval u else 0
  have hcontAt : ContinuousAt (iteratedDerivWithin k h (Set.Ioo (-δ) δ)) 0 :=
    (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hk)
      isOpen_Ioo.uniqueDiffOn).continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hδ⟩)
  have hleft : Filter.Tendsto (iteratedDerivWithin k h (Set.Ioo (-δ) δ))
      (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := tendsto_const_nhds.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (by linarith : -δ < 0)] with u hu
    have heq : h =ᶠ[nhds u] fun _ ↦ 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv; simp [h, not_le.mpr hv.2]
    have huI : u ∈ Set.Ioo (-δ) δ := ⟨hu.1, hu.2.trans hδ⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
          ((hf.contDiffAt (isOpen_Ioo.mem_nhds huI)).of_le (by exact_mod_cast hk)) huI,
        heq.iteratedDeriv_eq k, show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, iteratedDeriv_const_zero])
  have hright : Filter.Tendsto (iteratedDerivWithin k h (Set.Ioo (-δ) δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((k.factorial : ℝ) * g.coeff k)) := by
    have hval : (Polynomial.derivative^[k] g).eval 0 = (k.factorial : ℝ) * g.coeff k := by
      simpa [Polynomial.iteratedDeriv] using Polynomial.iteratedDeriv_eval_zero g k
    refine (hval ▸ (Polynomial.derivative^[k] g).differentiable.continuous.continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with u hu
    have heq : h =ᶠ[nhds u] fun v ↦ g.eval v := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv; simp [h, hv.1.le]
    have huI : u ∈ Set.Ioo (-δ) δ := ⟨by linarith [hu.1], hu.2⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
          ((hf.contDiffAt (isOpen_Ioo.mem_nhds huI)).of_le (by exact_mod_cast hk)) huI,
        heq.iteratedDeriv_eq k, Polynomial.iteratedDeriv]
  exact (mul_eq_zero.mp ((tendsto_nhds_unique (hcontAt.tendsto.mono_left nhdsWithin_le_nhds)
    hright).symm.trans (tendsto_nhds_unique (hcontAt.tendsto.mono_left nhdsWithin_le_nhds)
    hleft))).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

private lemma X_zero_pow_dvd_of_coeff_eq_zero {r : ℕ} {Q : Mv2}
    (hcoeff : ∀ m : Fin 2 →₀ ℕ, m 0 ≤ r → Q.coeff m = 0) :
    (MvPolynomial.X 0 : Mv2) ^ (r + 1) ∣ Q :=
  ⟨∑ m ∈ Q.support, MvPolynomial.monomial (m - Finsupp.single 0 (r + 1)) (Q.coeff m), by
    rw [Finset.mul_sum]; conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hlt : r < m 0 := by
      by_contra! h; exact (MvPolynomial.mem_support_iff.mp hm) (hcoeff m h)
    have hexp : Finsupp.single (0 : Fin 2) (r + 1) + (m - Finsupp.single 0 (r + 1)) = m := by
      ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      fin_cases i <;> simp; omega
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, hexp]⟩

/-- **Horizontal slice divisibility bridge**: if `x ↦ if x₀ ≤ x then polyEval2 P ![x, y] else 0`
is `C^α` on `(xL, xR)` crossing `x₀` for every `y ∈ (y₀, y₁)`, then `(X₀ - x₀)^{α + 1} ∣ P`. -/
theorem xFactor_pow_dvd_of_slice_contDiffOn {α : ℕ} {xL x₀ xR y₀ y₁ : ℝ}
    (hxL : xL < x₀) (hxR : x₀ < xR) (hy : y₀ < y₁) {P : MvPolynomial (Fin 2) ℝ}
    (hf : ∀ y ∈ Set.Ioo y₀ y₁, ContDiffOn ℝ α
      (fun x : ℝ ↦ if x₀ ≤ x then SimplexSpline.polyEval2 P (WithLp.toLp 2 ![x, y]) else 0)
      (Set.Ioo xL xR)) :
    xFactor x₀ (α + 1) ∣ P := by
  let τ := SimplexSpline.affineAlgEquiv2 x₀ 0 1 0 0 1 (by norm_num)
  let δ := min (x₀ - xL) (xR - x₀)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hxL) (sub_pos.mpr hxR)
  have hτ_xF : τ (xFactor x₀ (α + 1)) = (MvPolynomial.X 0 : Mv2) ^ (α + 1) := by
    apply MvPolynomial.funext; intro v
    rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl,
      SimplexSpline.eval_affineAlgEquiv2, xFactor_def]
    simp
  have hQ_dvd : (MvPolynomial.X 0 : Mv2) ^ (α + 1) ∣ τ P := by
    apply X_zero_pow_dvd_of_coeff_eq_zero; intro m hm
    rw [show m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) by ext i; fin_cases i <;> simp,
      ← coeff_toPoly0]
    have hcoeff0 : (toPoly0 (τ P)).coeff (m 0) = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite hy).mono fun y hyI ↦ by
        change ((toPoly0 (τ P)).coeff (m 0)).eval y = 0
        have hshift : ContDiffOn ℝ α
            (fun u : ℝ ↦ if 0 ≤ u then
              ((toPoly0 (τ P)).map (Polynomial.evalRingHom y)).eval u else 0) (Set.Ioo (-δ) δ) := by
          have hsub : Set.MapsTo (fun u : ℝ ↦ x₀ + u) (Set.Ioo (-δ) δ) (Set.Ioo xL xR) :=
            fun u hu ↦ ⟨by linarith [hu.1, min_le_left (x₀ - xL) (xR - x₀)],
              by linarith [hu.2, min_le_right (x₀ - xL) (xR - x₀)]⟩
          refine ((hf y hyI).comp (contDiff_const.add contDiff_id).contDiffOn hsub).congr
            fun u _ ↦ ?_
          dsimp only [Function.comp_apply, id_eq]
          rw [eval_map_toPoly0, SimplexSpline.eval_affineAlgEquiv2, SimplexSpline.polyEval2_apply]
          have hle : (x₀ ≤ x₀ + u) ↔ (0 ≤ u) := by constructor <;> intro h <;> linarith
          by_cases hu0 : 0 ≤ u
          · have hu' : x₀ ≤ x₀ + u := hle.mpr hu0
            simp only [hu0, hu', ↓reduceIte]
            refine congrArg (fun v ↦ MvPolynomial.eval v P) (funext fun i ↦ ?_)
            fin_cases i <;> simp
          · have hu' : ¬(x₀ ≤ x₀ + u) := fun h ↦ hu0 (hle.mp h)
            simp only [hu0, hu', ↓reduceIte]
        simpa [Polynomial.coeff_map] using
          coeff_eq_zero_of_slice_piecewise_zero hδ hshift (m 0) hm)
    rw [hcoeff0, Polynomial.coeff_zero]
  rw [← hτ_xF] at hQ_dvd; obtain ⟨Q, hQ⟩ := hQ_dvd
  exact ⟨τ.symm Q, τ.injective (by rw [map_mul, τ.apply_symm_apply, hQ])⟩

/-- **Vertical slice divisibility bridge**: if `y ↦ if y₀ ≤ y then polyEval2 P ![x, y] else 0`
is `C^β` on `(yB, yT)` crossing `y₀` for every `x ∈ (x₀, x₁)`, then `(X₁ - y₀)^{β + 1} ∣ P`. -/
theorem yFactor_pow_dvd_of_slice_contDiffOn {β : ℕ} {x₀ x₁ yB y₀ yT : ℝ}
    (hx : x₀ < x₁) (hyB : yB < y₀) (hyT : y₀ < yT) {P : MvPolynomial (Fin 2) ℝ}
    (hf : ∀ x ∈ Set.Ioo x₀ x₁, ContDiffOn ℝ β
      (fun y : ℝ ↦ if y₀ ≤ y then SimplexSpline.polyEval2 P (WithLp.toLp 2 ![x, y]) else 0)
      (Set.Ioo yB yT)) :
    yFactor y₀ (β + 1) ∣ P := by
  let σ := SimplexSpline.affineAlgEquiv2 0 0 0 1 1 0 (by norm_num)
  have hσ_yF : σ (yFactor y₀ (β + 1)) = xFactor y₀ (β + 1) := by
    apply MvPolynomial.funext; intro v
    rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl,
      SimplexSpline.eval_affineAlgEquiv2, yFactor_def, xFactor_def]
    simp
  have hdvd : xFactor y₀ (β + 1) ∣ σ P :=
    xFactor_pow_dvd_of_slice_contDiffOn hyB hyT hx fun x hxI ↦
      (hf x hxI).congr fun y _ ↦ by
        by_cases hy : y₀ ≤ y
        · simp only [hy, ↓reduceIte, SimplexSpline.polyEval2_apply]
          have h1 := SimplexSpline.eval_affineAlgEquiv2 0 0 0 1 1 0 (by norm_num) P y x
          have hv : (fun i : Fin 2 ↦ (WithLp.toLp 2 ![y, x] : E2) i) = ![y, x] := by
            ext i; fin_cases i <;> rfl
          have hw : (fun i : Fin 2 ↦ (WithLp.toLp 2 ![x, y] : E2) i) = ![x, y] := by
            ext i; fin_cases i <;> rfl
          rw [hv, hw]; simpa [σ] using h1
        · simp only [hy, ↓reduceIte]
  rw [← hσ_yF] at hdvd; obtain ⟨Q, hQ⟩ := hdvd
  exact ⟨σ.symm Q, σ.injective (by rw [map_mul, σ.apply_symm_apply, hQ])⟩

/-! ### 4. Pasting Compatible Cell Polynomials and Anisotropic Regularity -/

private lemma eq_of_max_min_eq {a₀ a₁ b₀ b₁ t : ℝ} (ha : a₀ < a₁) (hb : b₀ < b₁)
    (ha₀ : a₀ ≤ t) (ha₁ : t ≤ a₁) (hb₀ : b₀ ≤ t) (hb₁ : t ≤ b₁)
    (hnot : ¬(max a₀ b₀ < min a₁ b₁)) :
    (a₁ = t ∧ b₀ = t) ∨ (b₁ = t ∧ a₀ = t) := by
  have hmax : max a₀ b₀ = t :=
    le_antisymm (max_le ha₀ hb₀) ((le_min ha₁ hb₁).trans (le_of_not_gt hnot))
  have hmin : min a₁ b₁ = t :=
    le_antisymm ((le_of_not_gt hnot).trans (max_le ha₀ hb₀)) (le_min ha₁ hb₁)
  rcases le_total a₀ b₀ with h | h
  · left; refine ⟨?_, (max_eq_right h).symm.trans hmax⟩
    rcases lt_or_ge a₁ b₁ with hlt | hle
    · exact (min_eq_left hlt.le).symm.trans hmin
    · linarith [hb, (max_eq_right h).symm.trans hmax, (min_eq_right hle).symm.trans hmin]
  · right; refine ⟨?_, (max_eq_left h).symm.trans hmax⟩
    rcases lt_or_ge b₁ a₁ with hlt | hle
    · exact (min_eq_right hlt.le).symm.trans hmin
    · linarith [ha, (max_eq_left h).symm.trans hmax, (min_eq_left hle).symm.trans hmin]

private lemma not_both_overlaps_of_ne {T : RegularTMesh} {c₁ c₂ : RectCell}
    (hc₁ : c₁ ∈ T.cells) (hc₂ : c₂ ∈ T.cells) (hne : c₁ ≠ c₂) :
    ¬(max c₁.x₀ c₂.x₀ < min c₁.x₁ c₂.x₁ ∧ max c₁.y₀ c₂.y₀ < min c₁.y₁ c₂.y₁) := by
  rintro ⟨hx, hy⟩
  let q : E2 := WithLp.toLp 2
    ![(max c₁.x₀ c₂.x₀ + min c₁.x₁ c₂.x₁) / 2, (max c₁.y₀ c₂.y₀ + min c₁.y₁ c₂.y₁) / 2]
  have h1 : q ∈ c₁.openRect := by
    rw [RectCell.mem_openRect_iff]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith [le_max_left c₁.x₀ c₂.x₀], by linarith [min_le_left c₁.x₁ c₂.x₁],
      by linarith [le_max_left c₁.y₀ c₂.y₀], by linarith [min_le_left c₁.y₁ c₂.y₁]⟩
  have h2 : q ∈ c₂.openRect := by
    rw [RectCell.mem_openRect_iff]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith [le_max_right c₁.x₀ c₂.x₀], by linarith [min_le_right c₁.x₁ c₂.x₁],
      by linarith [le_max_right c₁.y₀ c₂.y₀], by linarith [min_le_right c₁.y₁ c₂.y₁]⟩
  exact Set.disjoint_left.mp (T.disjoint_open c₁ hc₁ c₂ hc₂ hne) h1 h2

private lemma polyEval2_eq_of_hEdge {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    {p : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂}
    (hp : p ∈ compatibleCellPolys T d₁ d₂ α β)
    (e : HEdge) (he : e ∈ hEdges T.cells) {z : E2} (hz : z 1 = e.y) :
    SimplexSpline.polyEval2 (p ⟨e.topCell, (mem_hEdges_iff.mp he).2⟩).1 z =
      SimplexSpline.polyEval2 (p ⟨e.botCell, (mem_hEdges_iff.mp he).1⟩).1 z := by
  obtain ⟨Q, hQ⟩ := (mem_compatibleCellPolys_iff.mp hp).1 ⟨e, he⟩
  have hsub : SimplexSpline.polyEval2 (p ⟨e.topCell, (mem_hEdges_iff.mp he).2⟩).1 z -
      SimplexSpline.polyEval2 (p ⟨e.botCell, (mem_hEdges_iff.mp he).1⟩).1 z = 0 := by
    have hdiff : (p ⟨e.topCell, (mem_hEdges_iff.mp he).2⟩ -
        p ⟨e.botCell, (mem_hEdges_iff.mp he).1⟩).1 =
        (p ⟨e.topCell, (mem_hEdges_iff.mp he).2⟩).1 -
        (p ⟨e.botCell, (mem_hEdges_iff.mp he).1⟩).1 := rfl
    rw [← Pi.sub_apply, ← map_sub, ← hdiff, hQ, SimplexSpline.polyEval2_mul,
      polyEval2_yFactor, hz, sub_self, zero_pow (Nat.succ_ne_zero β), zero_mul]
  exact sub_eq_zero.mp hsub

private lemma polyEval2_eq_of_vEdge {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    {p : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂}
    (hp : p ∈ compatibleCellPolys T d₁ d₂ α β)
    (e : VEdge) (he : e ∈ vEdges T.cells) {z : E2} (hz : z 0 = e.x) :
    SimplexSpline.polyEval2 (p ⟨e.rightCell, (mem_vEdges_iff.mp he).2⟩).1 z =
      SimplexSpline.polyEval2 (p ⟨e.leftCell, (mem_vEdges_iff.mp he).1⟩).1 z := by
  obtain ⟨Q, hQ⟩ := (mem_compatibleCellPolys_iff.mp hp).2 ⟨e, he⟩
  have hsub : SimplexSpline.polyEval2 (p ⟨e.rightCell, (mem_vEdges_iff.mp he).2⟩).1 z -
      SimplexSpline.polyEval2 (p ⟨e.leftCell, (mem_vEdges_iff.mp he).1⟩).1 z = 0 := by
    have hdiff : (p ⟨e.rightCell, (mem_vEdges_iff.mp he).2⟩ -
        p ⟨e.leftCell, (mem_vEdges_iff.mp he).1⟩).1 =
        (p ⟨e.rightCell, (mem_vEdges_iff.mp he).2⟩).1 -
        (p ⟨e.leftCell, (mem_vEdges_iff.mp he).1⟩).1 := rfl
    rw [← Pi.sub_apply, ← map_sub, ← hdiff, hQ, SimplexSpline.polyEval2_mul,
      polyEval2_xFactor, hz, sub_self, zero_pow (Nat.succ_ne_zero α), zero_mul]
  exact sub_eq_zero.mp hsub

private lemma polyEval2_eq_of_x_overlap {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    {p : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂}
    (hp : p ∈ compatibleCellPolys T d₁ d₂ α β)
    {c₁ c₂ : RectCell} (hc₁ : c₁ ∈ T.cells) (hc₂ : c₂ ∈ T.cells)
    {z : E2} (hz₁ : z ∈ c₁.closedRect) (hz₂ : z ∈ c₂.closedRect)
    (hx : max c₁.x₀ c₂.x₀ < min c₁.x₁ c₂.x₁) :
    SimplexSpline.polyEval2 (p ⟨c₁, hc₁⟩).1 z = SimplexSpline.polyEval2 (p ⟨c₂, hc₂⟩).1 z := by
  by_cases heq : c₁ = c₂
  · subst heq; rfl
  · rw [RectCell.mem_closedRect_iff] at hz₁ hz₂
    have hny : ¬(max c₁.y₀ c₂.y₀ < min c₁.y₁ c₂.y₁) := fun hy ↦
      not_both_overlaps_of_ne hc₁ hc₂ heq ⟨hx, hy⟩
    rcases eq_of_max_min_eq c₁.hy c₂.hy hz₁.2.2.1 hz₁.2.2.2 hz₂.2.2.1 hz₂.2.2.2 hny with
      ⟨h1, h2⟩ | ⟨h2, h1⟩
    · let e : HEdge := ⟨z 1, max c₁.x₀ c₂.x₀, min c₁.x₁ c₂.x₁, hx, c₁, c₂, h1, h2, rfl, rfl⟩
      exact (polyEval2_eq_of_hEdge hp e (mem_hEdges_iff.mpr ⟨hc₁, hc₂⟩) rfl).symm
    · let e : HEdge := ⟨z 1, max c₂.x₀ c₁.x₀, min c₂.x₁ c₁.x₁,
        by rwa [max_comm, min_comm], c₂, c₁, h2, h1, rfl, rfl⟩
      exact polyEval2_eq_of_hEdge hp e (mem_hEdges_iff.mpr ⟨hc₂, hc₁⟩) rfl

private lemma polyEval2_eq_of_y_overlap {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    {p : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂}
    (hp : p ∈ compatibleCellPolys T d₁ d₂ α β)
    {c₁ c₂ : RectCell} (hc₁ : c₁ ∈ T.cells) (hc₂ : c₂ ∈ T.cells)
    {z : E2} (hz₁ : z ∈ c₁.closedRect) (hz₂ : z ∈ c₂.closedRect)
    (hy : max c₁.y₀ c₂.y₀ < min c₁.y₁ c₂.y₁) :
    SimplexSpline.polyEval2 (p ⟨c₁, hc₁⟩).1 z = SimplexSpline.polyEval2 (p ⟨c₂, hc₂⟩).1 z := by
  by_cases heq : c₁ = c₂
  · subst heq; rfl
  · rw [RectCell.mem_closedRect_iff] at hz₁ hz₂
    have hnx : ¬(max c₁.x₀ c₂.x₀ < min c₁.x₁ c₂.x₁) := fun hx ↦
      not_both_overlaps_of_ne hc₁ hc₂ heq ⟨hx, hy⟩
    rcases eq_of_max_min_eq c₁.hx c₂.hx hz₁.1 hz₁.2.1 hz₂.1 hz₂.2.1 hnx with
      ⟨h1, h2⟩ | ⟨h2, h1⟩
    · let e : VEdge := ⟨z 0, max c₁.y₀ c₂.y₀, min c₁.y₁ c₂.y₁, hy, c₁, c₂, h1, h2, rfl, rfl⟩
      exact (polyEval2_eq_of_vEdge hp e (mem_vEdges_iff.mpr ⟨hc₁, hc₂⟩) rfl).symm
    · let e : VEdge := ⟨z 0, max c₂.y₀ c₁.y₀, min c₂.y₁ c₁.y₁,
        by rwa [max_comm, min_comm], c₂, c₁, h2, h1, rfl, rfl⟩
      exact polyEval2_eq_of_vEdge hp e (mem_vEdges_iff.mpr ⟨hc₂, hc₁⟩) rfl

/-- Compatible cell polynomials agree pointwise on every intersection of two closed cells
(shared edges and regular diagonal vertices). -/
theorem polyEval2_eq_on_closedRect_inter {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    {p : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂}
    (hp : p ∈ compatibleCellPolys T d₁ d₂ α β)
    {c₁ c₂ : RectCell} (hc₁ : c₁ ∈ T.cells) (hc₂ : c₂ ∈ T.cells)
    {z : EuclideanSpace ℝ (Fin 2)} (hz₁ : z ∈ c₁.closedRect) (hz₂ : z ∈ c₂.closedRect) :
    SimplexSpline.polyEval2 (p ⟨c₁, hc₁⟩).1 z = SimplexSpline.polyEval2 (p ⟨c₂, hc₂⟩).1 z := by
  by_cases hx : max c₁.x₀ c₂.x₀ < min c₁.x₁ c₂.x₁
  · exact polyEval2_eq_of_x_overlap hp hc₁ hc₂ hz₁ hz₂ hx
  · by_cases hy : max c₁.y₀ c₂.y₀ < min c₁.y₁ c₂.y₁
    · exact polyEval2_eq_of_y_overlap hp hc₁ hc₂ hz₁ hz₂ hy
    · have hz₁' := RectCell.mem_closedRect_iff.mp hz₁
      have hz₂' := RectCell.mem_closedRect_iff.mp hz₂
      have hxd := eq_of_max_min_eq c₁.hx c₂.hx hz₁'.1 hz₁'.2.1 hz₂'.1 hz₂'.2.1 hx
      have hyd := eq_of_max_min_eq c₁.hy c₂.hy hz₁'.2.2.1 hz₁'.2.2.2 hz₂'.2.2.1 hz₂'.2.2.2 hy
      have hv_corner : (z 0, z 1) ∈ c₁.corners := RectCell.mem_corners_iff.mpr
        ⟨hxd.elim (fun h ↦ Or.inr h.1.symm) (fun h ↦ Or.inl h.2.symm),
         hyd.elim (fun h ↦ Or.inr h.1.symm) (fun h ↦ Or.inl h.2.symm)⟩
      have hreg := T.regular_vertices (z 0, z 1) (Finset.mem_biUnion.mpr ⟨c₁, hc₁, hv_corner⟩)
      have hbridge_SW_NE {a b : RectCell} (ha : a ∈ T.cells) (hb : b ∈ T.cells)
          (hza : z ∈ a.closedRect) (hzb : z ∈ b.closedRect)
          (ha_sw : coversSW a (z 0, z 1)) (hb_ne : coversNE b (z 0, z 1)) :
          SimplexSpline.polyEval2 (p ⟨a, ha⟩).1 z = SimplexSpline.polyEval2 (p ⟨b, hb⟩).1 z := by
        have hor : hasNW T.cells (z 0, z 1) ∨ hasSE T.cells (z 0, z 1) := by
          by_contra hnot; push Not at hnot
          exact hreg.1 ⟨⟨b, hb, hb_ne⟩, ⟨a, ha, ha_sw⟩, hnot.1, hnot.2⟩
        rcases hor with ⟨c₃, hc₃, h3⟩ | ⟨c₃, hc₃, h3⟩
        · have hz₃ : z ∈ c₃.closedRect :=
            RectCell.mem_closedRect_iff.mpr ⟨h3.1.le, h3.2.1, h3.2.2.1, h3.2.2.2.le⟩
          exact (polyEval2_eq_of_x_overlap hp ha hc₃ hza hz₃
              (lt_of_lt_of_le (max_lt ha_sw.1 h3.1) (le_min ha_sw.2.1 h3.2.1))).trans
            (polyEval2_eq_of_y_overlap hp hc₃ hb hz₃ hzb
              (lt_of_le_of_lt (max_le h3.2.2.1 hb_ne.2.2.1) (lt_min h3.2.2.2 hb_ne.2.2.2)))
        · have hz₃ : z ∈ c₃.closedRect :=
            RectCell.mem_closedRect_iff.mpr ⟨h3.1, h3.2.1.le, h3.2.2.1.le, h3.2.2.2⟩
          exact (polyEval2_eq_of_y_overlap hp ha hc₃ hza hz₃
              (lt_of_lt_of_le (max_lt ha_sw.2.2.1 h3.2.2.1) (le_min ha_sw.2.2.2 h3.2.2.2))).trans
            (polyEval2_eq_of_x_overlap hp hc₃ hb hz₃ hzb
              (lt_of_le_of_lt (max_le h3.1 hb_ne.1) (lt_min h3.2.1 hb_ne.2.1)))
      have hbridge_NW_SE {a b : RectCell} (ha : a ∈ T.cells) (hb : b ∈ T.cells)
          (hza : z ∈ a.closedRect) (hzb : z ∈ b.closedRect)
          (ha_nw : coversNW a (z 0, z 1)) (hb_se : coversSE b (z 0, z 1)) :
          SimplexSpline.polyEval2 (p ⟨a, ha⟩).1 z = SimplexSpline.polyEval2 (p ⟨b, hb⟩).1 z := by
        have hor : hasNE T.cells (z 0, z 1) ∨ hasSW T.cells (z 0, z 1) := by
          by_contra hnot; push Not at hnot
          exact hreg.2 ⟨⟨a, ha, ha_nw⟩, ⟨b, hb, hb_se⟩, hnot.1, hnot.2⟩
        rcases hor with ⟨c₃, hc₃, h3⟩ | ⟨c₃, hc₃, h3⟩
        · have hz₃ : z ∈ c₃.closedRect :=
            RectCell.mem_closedRect_iff.mpr ⟨h3.1, h3.2.1.le, h3.2.2.1, h3.2.2.2.le⟩
          exact (polyEval2_eq_of_y_overlap hp ha hc₃ hza hz₃
              (lt_of_le_of_lt (max_le ha_nw.2.2.1 h3.2.2.1) (lt_min ha_nw.2.2.2 h3.2.2.2))).trans
            (polyEval2_eq_of_x_overlap hp hc₃ hb hz₃ hzb
              (lt_of_le_of_lt (max_le h3.1 hb_se.1) (lt_min h3.2.1 hb_se.2.1)))
        · have hz₃ : z ∈ c₃.closedRect :=
            RectCell.mem_closedRect_iff.mpr ⟨h3.1.le, h3.2.1, h3.2.2.1.le, h3.2.2.2⟩
          exact (polyEval2_eq_of_x_overlap hp ha hc₃ hza hz₃
              (lt_of_lt_of_le (max_lt ha_nw.1 h3.1) (le_min ha_nw.2.1 h3.2.1))).trans
            (polyEval2_eq_of_y_overlap hp hc₃ hb hz₃ hzb
              (lt_of_lt_of_le (max_lt h3.2.2.1 hb_se.2.2.1) (le_min h3.2.2.2 hb_se.2.2.2)))
      rcases hxd with ⟨hx1, hx2⟩ | ⟨hx2, hx1⟩ <;> rcases hyd with ⟨hy1, hy2⟩ | ⟨hy2, hy1⟩
      · exact hbridge_SW_NE hc₁ hc₂ hz₁ hz₂
          ⟨by linarith [c₁.hx], hx1.ge, by linarith [c₁.hy], hy1.ge⟩
          ⟨hx2.le, by linarith [c₂.hx], hy2.le, by linarith [c₂.hy]⟩
      · exact hbridge_NW_SE hc₁ hc₂ hz₁ hz₂
          ⟨by linarith [c₁.hx], hx1.ge, hy1.le, by linarith [c₁.hy]⟩
          ⟨hx2.le, by linarith [c₂.hx], by linarith [c₂.hy], hy2.ge⟩
      · exact (hbridge_NW_SE hc₂ hc₁ hz₂ hz₁
          ⟨by linarith [c₂.hx], hx2.ge, hy2.le, by linarith [c₂.hy]⟩
          ⟨hx1.le, by linarith [c₁.hx], by linarith [c₁.hy], hy1.ge⟩).symm
      · exact (hbridge_SW_NE hc₂ hc₁ hz₂ hz₁
          ⟨by linarith [c₂.hx], hx2.ge, by linarith [c₂.hy], hy2.ge⟩
          ⟨hx1.le, by linarith [c₁.hx], hy1.le, by linarith [c₁.hy]⟩).symm

private def pasteCellPolys {T : RegularTMesh} {d₁ d₂ : ℕ}
    (p : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂) (z : T.domain) : ℝ :=
  let h := T.mem_domain_iff.mp z.2
  SimplexSpline.polyEval2 (p ⟨h.choose, h.choose_spec.1⟩).1 z.1

private lemma pasteCellPolys_eval {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    {p : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂}
    (hp : p ∈ compatibleCellPolys T d₁ d₂ α β)
    {c : RectCell} (hc : c ∈ T.cells) {z : E2} (hz : z ∈ c.closedRect) :
    pasteCellPolys p ⟨z, T.mem_domain_iff.mpr ⟨c, hc, hz⟩⟩ =
      SimplexSpline.polyEval2 (p ⟨c, hc⟩).1 z := by
  dsimp only [pasteCellPolys]
  have hspec := (T.mem_domain_iff.mp (T.mem_domain_iff.mpr ⟨c, hc, hz⟩)).choose_spec
  exact polyEval2_eq_on_closedRect_inter hp hspec.1 hc hspec.2 hz

private lemma isClosed_closedRect (c : RectCell) : IsClosed c.closedRect := by
  have heq : c.closedRect =
      {z : E2 | c.x₀ ≤ (EuclideanSpace.proj (𝕜 := ℝ) 0) z} ∩
      {z : E2 | (EuclideanSpace.proj (𝕜 := ℝ) 0) z ≤ c.x₁} ∩
      {z : E2 | c.y₀ ≤ (EuclideanSpace.proj (𝕜 := ℝ) 1) z} ∩
      {z : E2 | (EuclideanSpace.proj (𝕜 := ℝ) 1) z ≤ c.y₁} := by
    ext z; simp only [RectCell.mem_closedRect_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    change _ ↔ ((c.x₀ ≤ z 0 ∧ z 0 ≤ c.x₁) ∧ c.y₀ ≤ z 1) ∧ z 1 ≤ c.y₁; tauto
  rw [heq]
  have hc0 : Continuous (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have hc1 : Continuous (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  exact (((isClosed_le continuous_const hc0).inter (isClosed_le hc0 continuous_const)).inter
    (isClosed_le continuous_const hc1)).inter (isClosed_le hc1 continuous_const)

private lemma continuous_pasteCellPolys {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    {p : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂}
    (hp : p ∈ compatibleCellPolys T d₁ d₂ α β) :
    Continuous (pasteCellPolys p) := by
  rw [continuous_iff_isClosed]; intro K hK
  have hpre : pasteCellPolys p ⁻¹' K =
      ⋃ c : {c // c ∈ T.cells},
        ({z : T.domain | z.1 ∈ c.1.closedRect} ∩
          ((fun z : T.domain ↦ SimplexSpline.polyEval2 (p c).1 z.1) ⁻¹' K)) := by
    ext z; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hz
      obtain ⟨c, hc, hzc⟩ := T.mem_domain_iff.mp z.2
      refine ⟨⟨c, hc⟩, hzc, ?_⟩
      rwa [← pasteCellPolys_eval hp hc hzc]
    · rintro ⟨⟨c, hc⟩, hzc, hzK⟩
      rwa [pasteCellPolys_eval hp hc hzc]
  rw [hpre]
  exact isClosed_iUnion_of_finite fun c ↦
    ((isClosed_closedRect c.1).preimage continuous_subtype_val).inter
      (hK.preimage ((SimplexSpline.contDiff_polyEval2 (p c).1).continuous.comp
        continuous_subtype_val))

private lemma exists_quadrant_cells_of_mem_openDomain {T : RegularTMesh} {v : ℝ × ℝ}
    (hv : (WithLp.toLp 2 ![v.1, v.2] : E2) ∈ T.openDomain) :
    hasNE T.cells v ∧ hasNW T.cells v ∧ hasSW T.cells v ∧ hasSE T.cells v := by
  rw [T.mem_openDomain_iff, mem_interior] at hv
  rcases hv with ⟨U, hUsub, hUopen, hvU⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUopen _ hvU
  let edgesOf (c : RectCell) : Finset ℝ :=
    {|c.x₀ - v.1|, |c.x₁ - v.1|, |c.y₀ - v.2|, |c.y₁ - v.2|}
  let posDists : Finset ℝ := (T.cells.biUnion edgesOf).filter (0 < ·)
  let r : ℝ := if h : posDists.Nonempty then min (δ / 4) (posDists.min' h / 2) else δ / 4
  have hr_pos : 0 < r := by
    dsimp only [r]; split_ifs with h
    · have := (Finset.mem_filter.mp (posDists.min'_mem h)).2; positivity
    · positivity
  have hbd (c : RectCell) (hc : c ∈ T.cells) (a b : ℝ) (hm : |a - b| ∈ edgesOf c)
      (hle : a - b ≤ r) : a ≤ b := by
    by_contra hgt; push Not at hgt
    have hd : |a - b| ∈ posDists := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨c, hc, hm⟩, abs_pos.mpr (sub_ne_zero.mpr hgt.ne')⟩
    have hrle : r ≤ posDists.min' ⟨_, hd⟩ / 2 := by
      dsimp only [r]; rw [dite_eq_left_of_eq_true (eq_true ⟨_, hd⟩)]; exact min_le_right _ _
    have hab : |a - b| = a - b := abs_of_pos (sub_pos.mpr hgt)
    linarith [Finset.min'_le _ _ hd]
  have hpt (sx sy : ℝ) (hsx : |sx| = 1) (hsy : |sy| = 1) : ∃ c ∈ T.cells,
      c.x₀ ≤ v.1 + sx * r ∧ v.1 + sx * r ≤ c.x₁ ∧
      c.y₀ ≤ v.2 + sy * r ∧ v.2 + sy * r ≤ c.y₁ := by
    have hr4 : 4 * r ≤ δ := by
      dsimp only [r]; split_ifs with h
      · linarith [min_le_left (δ / 4) (posDists.min' h / 2)]
      · linarith
    have hmem : (WithLp.toLp 2 ![v.1 + sx * r, v.2 + sy * r] : E2) ∈ T.domain := by
      apply hUsub; apply hball
      rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.dist_eq, add_sub_cancel_left, abs_mul, hsx, hsy, one_mul, abs_of_pos hr_pos]
      calc √(r ^ 2 + r ^ 2) ≤ √(2 * r ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ < δ := by rw [Real.sqrt_lt' hδ]; nlinarith [sq_pos_of_pos hr_pos]
    obtain ⟨c, hc, hm⟩ := T.mem_domain_iff.mp hmem
    exact ⟨c, hc, by simpa using RectCell.mem_closedRect_iff.mp hm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, _⟩ := hpt 1 1 (by norm_num) (by norm_num)
    exact ⟨c, hc, hbd c hc c.x₀ v.1 (by simp [edgesOf]) (by linarith), by linarith,
      hbd c hc c.y₀ v.2 (by simp [edgesOf]) (by linarith), by linarith⟩
  · obtain ⟨c, hc, _⟩ := hpt (-1) 1 (by norm_num) (by norm_num)
    exact ⟨c, hc, by linarith,
      hbd c hc v.1 c.x₁ (by rw [abs_sub_comm]; simp [edgesOf]) (by linarith),
      hbd c hc c.y₀ v.2 (by simp [edgesOf]) (by linarith), by linarith⟩
  · obtain ⟨c, hc, _⟩ := hpt (-1) (-1) (by norm_num) (by norm_num)
    exact ⟨c, hc, by linarith,
      hbd c hc v.1 c.x₁ (by rw [abs_sub_comm]; simp [edgesOf]) (by linarith), by linarith,
      hbd c hc v.2 c.y₁ (by rw [abs_sub_comm]; simp [edgesOf]) (by linarith)⟩
  · obtain ⟨c, hc, _⟩ := hpt 1 (-1) (by norm_num) (by norm_num)
    exact ⟨c, hc, hbd c hc c.x₀ v.1 (by simp [edgesOf]) (by linarith), by linarith, by linarith,
      hbd c hc v.2 c.y₁ (by rw [abs_sub_comm]; simp [edgesOf]) (by linarith)⟩

private lemma contDiff_toLp_left (y₀ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : ℝ ↦ (WithLp.toLp 2 ![x, y₀] : E2)) := by
  have heq : (fun x : ℝ ↦ (WithLp.toLp 2 ![x, y₀] : E2)) =
      fun x ↦ x • EuclideanSpace.single 0 1 + WithLp.toLp 2 ![0, y₀] := by
    ext x i; fin_cases i <;> simp
  rw [heq]; exact (contDiff_id.smul contDiff_const).add contDiff_const

private lemma contDiff_toLp_right (x₀ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun y : ℝ ↦ (WithLp.toLp 2 ![x₀, y] : E2)) := by
  have heq : (fun y : ℝ ↦ (WithLp.toLp 2 ![x₀, y] : E2)) =
      fun y ↦ y • EuclideanSpace.single 1 1 + WithLp.toLp 2 ![x₀, 0] := by
    ext y i; fin_cases i <;> simp
  rw [heq]; exact (contDiff_id.smul contDiff_const).add contDiff_const

private lemma pasteCellPolys_horiz_contDiffOn {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    {p : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂}
    (hp : p ∈ compatibleCellPolys T d₁ d₂ α β) (y₀ : ℝ) :
    ContDiffOn ℝ α
      (fun x ↦ extendZero T (pasteCellPolys p) (WithLp.toLp 2 ![x, y₀]))
      {x : ℝ | WithLp.toLp 2 ![x, y₀] ∈ T.openDomain} := by
  intro x₀ hx₀
  obtain ⟨⟨cNE, hcNE, hNE⟩, ⟨cNW, hcNW, hNW⟩, _, _⟩ :=
    exists_quadrant_cells_of_mem_openDomain (v := (x₀, y₀)) hx₀
  let δ := min (x₀ - cNW.x₀) (cNE.x₁ - x₀)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hNW.1) (sub_pos.mpr hNE.2.1)
  have hnhds : Set.Ioo (x₀ - δ) (x₀ + δ) ∈ nhds x₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hmem_NW : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), x ≤ x₀ →
      (WithLp.toLp 2 ![x, y₀] : E2) ∈ cNW.closedRect := fun x hx hle ↦
    RectCell.mem_closedRect_iff.mpr
      ⟨by simp; linarith [hx.1, min_le_left (x₀ - cNW.x₀) (cNE.x₁ - x₀)],
       by simp; linarith [hNW.2.1], by simp [hNW.2.2.1], by simp [hNW.2.2.2.le]⟩
  have hmem_NE : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), x₀ ≤ x →
      (WithLp.toLp 2 ![x, y₀] : E2) ∈ cNE.closedRect := fun x hx hge ↦
    RectCell.mem_closedRect_iff.mpr
      ⟨by simp; linarith [hNE.1],
       by simp; linarith [hx.2, min_le_right (x₀ - cNW.x₀) (cNE.x₁ - x₀)],
       by simp [hNE.2.2.1], by simp [hNE.2.2.2.le]⟩
  by_cases heq : cNW = cNE
  · subst heq
    have hsm : ContDiff ℝ α
        (fun x : ℝ ↦ SimplexSpline.polyEval2 (p ⟨cNW, hcNW⟩).1 (WithLp.toLp 2 ![x, y₀])) :=
      ((SimplexSpline.contDiff_polyEval2 (p ⟨cNW, hcNW⟩).1).comp
        (contDiff_toLp_left y₀)).of_le le_top
    refine (hsm.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hnhds] with x hx
    have hcell : (WithLp.toLp 2 ![x, y₀] : E2) ∈ cNW.closedRect :=
      (le_total x x₀).elim (hmem_NW x hx) (hmem_NE x hx)
    rw [extendZero_of_mem (T.mem_domain_iff.mpr ⟨cNW, hcNW, hcell⟩),
      pasteCellPolys_eval hp hcNW hcell]
  · have hy_ov : max cNW.y₀ cNE.y₀ < min cNW.y₁ cNE.y₁ :=
      lt_of_le_of_lt (max_le hNW.2.2.1 hNE.2.2.1) (lt_min hNW.2.2.2 hNE.2.2.2)
    have hnx : ¬(max cNW.x₀ cNE.x₀ < min cNW.x₁ cNE.x₁) := fun hx ↦
      not_both_overlaps_of_ne hcNW hcNE heq ⟨hx, hy_ov⟩
    have htouch : cNW.x₁ = x₀ ∧ cNE.x₀ = x₀ :=
      (eq_of_max_min_eq cNW.hx cNE.hx hNW.1.le hNW.2.1 hNE.1 hNE.2.1.le hnx).resolve_right
        fun h ↦ by linarith [hNW.1, h.2]
    let e : VEdge := ⟨x₀, max cNW.y₀ cNE.y₀, min cNW.y₁ cNE.y₁, hy_ov,
      cNW, cNE, htouch.1, htouch.2, rfl, rfl⟩
    have he : e ∈ vEdges T.cells := mem_vEdges_iff.mpr ⟨hcNW, hcNE⟩
    obtain ⟨Q, hQ⟩ := (mem_compatibleCellPolys_iff.mp hp).2 ⟨e, he⟩
    let h : ℝ → ℝ := fun x ↦
      SimplexSpline.polyEval2 (p ⟨cNW, hcNW⟩).1 (WithLp.toLp 2 ![x, y₀]) +
        SimplexSpline.polyEval2 Q (WithLp.toLp 2 ![x, y₀]) *
          SimplexSpline.posPow (α + 1) (x - x₀)
    have hsm : ContDiff ℝ α h :=
      (((SimplexSpline.contDiff_polyEval2 (p ⟨cNW, hcNW⟩).1).comp
          (contDiff_toLp_left y₀)).of_le le_top).add
        ((((SimplexSpline.contDiff_polyEval2 Q).comp (contDiff_toLp_left y₀)).of_le le_top).mul
          ((SimplexSpline.contDiff_posPow_succ α).comp (contDiff_id.sub contDiff_const)))
    refine (hsm.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hnhds] with x hx
    by_cases hx0 : x₀ ≤ x
    · have hcell := hmem_NE x hx hx0
      rw [extendZero_of_mem (T.mem_domain_iff.mpr ⟨cNE, hcNE, hcell⟩),
        pasteCellPolys_eval hp hcNE hcell]
      dsimp only [h]
      rw [SimplexSpline.posPow_of_nonneg (sub_nonneg.mpr hx0)]
      have hdiff : (p ⟨cNE, hcNE⟩).1 = (p ⟨cNW, hcNW⟩).1 + xFactor x₀ (α + 1) * Q := by
        have hQ' : (p ⟨cNE, hcNE⟩).1 - (p ⟨cNW, hcNW⟩).1 = xFactor x₀ (α + 1) * Q := hQ
        linear_combination hQ'
      rw [hdiff, map_add, Pi.add_apply, SimplexSpline.polyEval2_mul, polyEval2_xFactor]
      simp [mul_comm]
    · have hcell := hmem_NW x hx (le_of_not_ge hx0)
      rw [extendZero_of_mem (T.mem_domain_iff.mpr ⟨cNW, hcNW, hcell⟩),
        pasteCellPolys_eval hp hcNW hcell]
      dsimp only [h]
      rw [SimplexSpline.posPow_of_neg (sub_neg.mpr (lt_of_not_ge hx0)), mul_zero, add_zero]

private lemma pasteCellPolys_vert_contDiffOn {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    {p : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂}
    (hp : p ∈ compatibleCellPolys T d₁ d₂ α β) (x₀ : ℝ) :
    ContDiffOn ℝ β
      (fun y ↦ extendZero T (pasteCellPolys p) (WithLp.toLp 2 ![x₀, y]))
      {y : ℝ | WithLp.toLp 2 ![x₀, y] ∈ T.openDomain} := by
  intro y₀ hy₀
  obtain ⟨_, ⟨cNW, hcNW, hNW⟩, ⟨cSW, hcSW, hSW⟩, _⟩ :=
    exists_quadrant_cells_of_mem_openDomain (v := (x₀, y₀)) hy₀
  let δ := min (y₀ - cSW.y₀) (cNW.y₁ - y₀)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hSW.2.2.1) (sub_pos.mpr hNW.2.2.2)
  have hnhds : Set.Ioo (y₀ - δ) (y₀ + δ) ∈ nhds y₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hmem_SW : ∀ y ∈ Set.Ioo (y₀ - δ) (y₀ + δ), y ≤ y₀ →
      (WithLp.toLp 2 ![x₀, y] : E2) ∈ cSW.closedRect := fun y hy hle ↦
    RectCell.mem_closedRect_iff.mpr
      ⟨by simp [hSW.1.le], by simp [hSW.2.1],
       by simp; linarith [hy.1, min_le_left (y₀ - cSW.y₀) (cNW.y₁ - y₀)],
       by simp; linarith [hSW.2.2.2]⟩
  have hmem_NW : ∀ y ∈ Set.Ioo (y₀ - δ) (y₀ + δ), y₀ ≤ y →
      (WithLp.toLp 2 ![x₀, y] : E2) ∈ cNW.closedRect := fun y hy hge ↦
    RectCell.mem_closedRect_iff.mpr
      ⟨by simp [hNW.1.le], by simp [hNW.2.1],
       by simp; linarith [hNW.2.2.1],
       by simp; linarith [hy.2, min_le_right (y₀ - cSW.y₀) (cNW.y₁ - y₀)]⟩
  by_cases heq : cSW = cNW
  · subst heq
    have hsm : ContDiff ℝ β
        (fun y : ℝ ↦ SimplexSpline.polyEval2 (p ⟨cSW, hcSW⟩).1 (WithLp.toLp 2 ![x₀, y])) :=
      ((SimplexSpline.contDiff_polyEval2 (p ⟨cSW, hcSW⟩).1).comp
        (contDiff_toLp_right x₀)).of_le le_top
    refine (hsm.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hnhds] with y hy
    have hcell : (WithLp.toLp 2 ![x₀, y] : E2) ∈ cSW.closedRect :=
      (le_total y y₀).elim (hmem_SW y hy) (hmem_NW y hy)
    rw [extendZero_of_mem (T.mem_domain_iff.mpr ⟨cSW, hcSW, hcell⟩),
      pasteCellPolys_eval hp hcSW hcell]
  · have hx_ov : max cSW.x₀ cNW.x₀ < min cSW.x₁ cNW.x₁ :=
      lt_of_lt_of_le (max_lt hSW.1 hNW.1) (le_min hSW.2.1 hNW.2.1)
    have hny : ¬(max cSW.y₀ cNW.y₀ < min cSW.y₁ cNW.y₁) := fun hy ↦
      not_both_overlaps_of_ne hcSW hcNW heq ⟨hx_ov, hy⟩
    have htouch : cSW.y₁ = y₀ ∧ cNW.y₀ = y₀ :=
      (eq_of_max_min_eq cSW.hy cNW.hy hSW.2.2.1.le hSW.2.2.2 hNW.2.2.1 hNW.2.2.2.le
        hny).resolve_right fun h ↦ by linarith [hSW.2.2.1, h.2]
    let e : HEdge := ⟨y₀, max cSW.x₀ cNW.x₀, min cSW.x₁ cNW.x₁, hx_ov,
      cSW, cNW, htouch.1, htouch.2, rfl, rfl⟩
    have he : e ∈ hEdges T.cells := mem_hEdges_iff.mpr ⟨hcSW, hcNW⟩
    obtain ⟨Q, hQ⟩ := (mem_compatibleCellPolys_iff.mp hp).1 ⟨e, he⟩
    let h : ℝ → ℝ := fun y ↦
      SimplexSpline.polyEval2 (p ⟨cSW, hcSW⟩).1 (WithLp.toLp 2 ![x₀, y]) +
        SimplexSpline.polyEval2 Q (WithLp.toLp 2 ![x₀, y]) *
          SimplexSpline.posPow (β + 1) (y - y₀)
    have hsm : ContDiff ℝ β h :=
      (((SimplexSpline.contDiff_polyEval2 (p ⟨cSW, hcSW⟩).1).comp
          (contDiff_toLp_right x₀)).of_le le_top).add
        ((((SimplexSpline.contDiff_polyEval2 Q).comp (contDiff_toLp_right x₀)).of_le le_top).mul
          ((SimplexSpline.contDiff_posPow_succ β).comp (contDiff_id.sub contDiff_const)))
    refine (hsm.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hnhds] with y hy
    by_cases hy0 : y₀ ≤ y
    · have hcell := hmem_NW y hy hy0
      rw [extendZero_of_mem (T.mem_domain_iff.mpr ⟨cNW, hcNW, hcell⟩),
        pasteCellPolys_eval hp hcNW hcell]
      dsimp only [h]
      rw [SimplexSpline.posPow_of_nonneg (sub_nonneg.mpr hy0)]
      have hdiff : (p ⟨cNW, hcNW⟩).1 = (p ⟨cSW, hcSW⟩).1 + yFactor y₀ (β + 1) * Q := by
        have hQ' : (p ⟨cNW, hcNW⟩).1 - (p ⟨cSW, hcSW⟩).1 = yFactor y₀ (β + 1) * Q := hQ
        linear_combination hQ'
      rw [hdiff, map_add, Pi.add_apply, SimplexSpline.polyEval2_mul, polyEval2_yFactor]
      simp [mul_comm]
    · have hcell := hmem_SW y hy (le_of_not_ge hy0)
      rw [extendZero_of_mem (T.mem_domain_iff.mpr ⟨cSW, hcSW, hcell⟩),
        pasteCellPolys_eval hp hcSW hcell]
      dsimp only [h]
      rw [SimplexSpline.posPow_of_neg (sub_neg.mpr (lt_of_not_ge hy0)), mul_zero, add_zero]

private lemma pasteCellPolys_mem_splineSpace {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    {p : {c // c ∈ T.cells} → biDegreeSubmodule d₁ d₂}
    (hp : p ∈ compatibleCellPolys T d₁ d₂ α β) :
    pasteCellPolys p ∈ splineSpace T d₁ d₂ α β :=
  ⟨⟨continuous_pasteCellPolys hp, pasteCellPolys_horiz_contDiffOn hp,
    pasteCellPolys_vert_contDiffOn hp⟩,
   fun c hc ↦ ⟨(p ⟨c, hc⟩).1, (p ⟨c, hc⟩).2, fun _ hz ↦ pasteCellPolys_eval hp hc hz⟩⟩

/-! ### 5. Linear Equivalence `splineSpaceEquivCompatible` -/

private lemma cellPoly_unique {T : RegularTMesh} {c : RectCell} (hc : c ∈ T.cells)
    {f : T.domain → ℝ} {P Q : Mv2}
    (hP : ∀ z (hz : z ∈ c.closedRect),
      f ⟨z, T.mem_domain_iff.mpr ⟨c, hc, hz⟩⟩ = SimplexSpline.polyEval2 P z)
    (hQ : ∀ z (hz : z ∈ c.closedRect),
      f ⟨z, T.mem_domain_iff.mpr ⟨c, hc, hz⟩⟩ = SimplexSpline.polyEval2 Q z) : P = Q := by
  refine sub_eq_zero.mp (SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
    c.openRect.isOpen ?_ fun z hz ↦ ?_)
  · refine ⟨WithLp.toLp 2 ![(c.x₀ + c.x₁) / 2, (c.y₀ + c.y₁) / 2],
      RectCell.mem_openRect_iff.mpr ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith [c.hx], by linarith [c.hx], by linarith [c.hy], by linarith [c.hy]⟩
  · have hzc := c.openRect_subset_closedRect hz
    rw [map_sub, Pi.sub_apply, ← hP z hzc, ← hQ z hzc, sub_self]

private def cellPoly {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (f : splineSpace T d₁ d₂ α β) (c : {c // c ∈ T.cells}) : biDegreeSubmodule d₁ d₂ :=
  let h := f.2.2 c.1 c.2
  ⟨h.choose, h.choose_spec.1⟩

private lemma cellPoly_eval {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (f : splineSpace T d₁ d₂ α β) {c : RectCell} (hc : c ∈ T.cells)
    {z : E2} (hz : z ∈ c.closedRect) :
    f.1 ⟨z, T.mem_domain_iff.mpr ⟨c, hc, hz⟩⟩ =
      SimplexSpline.polyEval2 (cellPoly f ⟨c, hc⟩).1 z :=
  (f.2.2 c hc).choose_spec.2 z hz

private lemma eq_cellPoly {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (f : splineSpace T d₁ d₂ α β) {c : {c // c ∈ T.cells}} {P : biDegreeSubmodule d₁ d₂}
    (hP : ∀ z (hz : z ∈ c.1.closedRect),
      f.1 ⟨z, T.mem_domain_iff.mpr ⟨c.1, c.2, hz⟩⟩ = SimplexSpline.polyEval2 P.1 z) :
    P = cellPoly f c :=
  Subtype.ext (cellPoly_unique c.2 hP fun _ hz ↦ cellPoly_eval f c.2 hz)

private lemma cellPoly_mem_compatible {T : RegularTMesh} {d₁ d₂ α β : ℕ}
    (f : splineSpace T d₁ d₂ α β) :
    cellPoly f ∈ compatibleCellPolys T d₁ d₂ α β := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have hcB := (mem_hEdges_iff.mp he).1; have hcT := (mem_hEdges_iff.mp he).2
    have hyB : e.botCell.y₀ < e.y := e.botCell_y₁ ▸ e.botCell.hy
    have hyT : e.y < e.topCell.y₁ := e.topCell_y₀ ▸ e.topCell.hy
    let B := FiniteElement.openBox ![e.x₀, e.botCell.y₀] ![e.x₁, e.topCell.y₁]
    have hBsub : (B : Set E2) ⊆ T.openDomain := by
      rw [T.openDomain_def]; refine interior_maximal (fun z hz ↦ ?_) B.isOpen
      have hz' := FiniteElement.mem_openBox_iff.mp hz
      have h0 := hz' 0; have h1 := hz' 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      by_cases hy : e.y ≤ z 1
      · refine T.mem_domain_iff.mpr ⟨e.topCell, hcT, RectCell.mem_closedRect_iff.mpr
          ⟨(e.x₀_eq ▸ le_max_right _ _).trans h0.1.le,
           h0.2.le.trans (e.x₁_eq ▸ min_le_right _ _), e.topCell_y₀.symm ▸ hy, h1.2.le⟩⟩
      · refine T.mem_domain_iff.mpr ⟨e.botCell, hcB, RectCell.mem_closedRect_iff.mpr
          ⟨(e.x₀_eq ▸ le_max_left _ _).trans h0.1.le,
           h0.2.le.trans (e.x₁_eq ▸ min_le_left _ _), h1.1.le,
           e.botCell_y₁.symm ▸ le_of_not_ge hy⟩⟩
    refine yFactor_pow_dvd_of_slice_contDiffOn e.hx hyB hyT fun x hxI ↦ ?_
    have hsub : Set.Ioo e.botCell.y₀ e.topCell.y₁ ⊆
        {y : ℝ | WithLp.toLp 2 ![x, y] ∈ T.openDomain} := fun y hyI ↦
      hBsub (FiniteElement.mem_openBox_iff.mpr fun i ↦ by
        fin_cases i
        · simpa using hxI
        · simpa using hyI)
    have hsm : ContDiffOn ℝ β
        (fun y : ℝ ↦ extendZero T f.1 (WithLp.toLp 2 ![x, y]) -
          SimplexSpline.polyEval2 (cellPoly f ⟨e.botCell, hcB⟩).1 (WithLp.toLp 2 ![x, y]))
        (Set.Ioo e.botCell.y₀ e.topCell.y₁) :=
      ((f.2.1.2.2 x).mono hsub).sub
        (((SimplexSpline.contDiff_polyEval2 _).comp
          (contDiff_toLp_right x)).of_le le_top).contDiffOn
    refine hsm.congr fun y hyI ↦ ?_
    by_cases hy : e.y ≤ y
    · have hcell : (WithLp.toLp 2 ![x, y] : E2) ∈ e.topCell.closedRect :=
        RectCell.mem_closedRect_iff.mpr
          ⟨by simp only [Fin.isValue, Matrix.cons_val_zero]
              exact (e.x₀_eq ▸ le_max_right _ _).trans hxI.1.le,
           by simp only [Fin.isValue, Matrix.cons_val_zero]
              exact hxI.2.le.trans (e.x₁_eq ▸ min_le_right _ _),
           by simp [e.topCell_y₀, hy], by simp [hyI.2.le]⟩
      simp only [hy, ↓reduceIte]
      rw [extendZero_of_mem (T.mem_domain_iff.mpr ⟨e.topCell, hcT, hcell⟩),
        cellPoly_eval f hcT hcell]
      change SimplexSpline.polyEval2 ((cellPoly f ⟨e.topCell, hcT⟩).1 -
        (cellPoly f ⟨e.botCell, hcB⟩).1) _ = _
      rw [map_sub, Pi.sub_apply]
    · have hcell : (WithLp.toLp 2 ![x, y] : E2) ∈ e.botCell.closedRect :=
        RectCell.mem_closedRect_iff.mpr
          ⟨by simp only [Fin.isValue, Matrix.cons_val_zero]
              exact (e.x₀_eq ▸ le_max_left _ _).trans hxI.1.le,
           by simp only [Fin.isValue, Matrix.cons_val_zero]
              exact hxI.2.le.trans (e.x₁_eq ▸ min_le_left _ _),
           by simp [hyI.1.le], by simp [e.botCell_y₁, le_of_not_ge hy]⟩
      simp only [hy, ↓reduceIte]
      rw [extendZero_of_mem (T.mem_domain_iff.mpr ⟨e.botCell, hcB, hcell⟩),
        cellPoly_eval f hcB hcell, sub_self]
  · have hcL := (mem_vEdges_iff.mp he).1; have hcR := (mem_vEdges_iff.mp he).2
    have hxL : e.leftCell.x₀ < e.x := e.leftCell_x₁ ▸ e.leftCell.hx
    have hxR : e.x < e.rightCell.x₁ := e.rightCell_x₀ ▸ e.rightCell.hx
    let B := FiniteElement.openBox ![e.leftCell.x₀, e.y₀] ![e.rightCell.x₁, e.y₁]
    have hBsub : (B : Set E2) ⊆ T.openDomain := by
      rw [T.openDomain_def]; refine interior_maximal (fun z hz ↦ ?_) B.isOpen
      have hz' := FiniteElement.mem_openBox_iff.mp hz
      have h0 := hz' 0; have h1 := hz' 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      by_cases hx : e.x ≤ z 0
      · refine T.mem_domain_iff.mpr ⟨e.rightCell, hcR, RectCell.mem_closedRect_iff.mpr
          ⟨e.rightCell_x₀.symm ▸ hx, h0.2.le,
           (e.y₀_eq ▸ le_max_right _ _).trans h1.1.le,
           h1.2.le.trans (e.y₁_eq ▸ min_le_right _ _)⟩⟩
      · refine T.mem_domain_iff.mpr ⟨e.leftCell, hcL, RectCell.mem_closedRect_iff.mpr
          ⟨h0.1.le, e.leftCell_x₁.symm ▸ le_of_not_ge hx,
           (e.y₀_eq ▸ le_max_left _ _).trans h1.1.le,
           h1.2.le.trans (e.y₁_eq ▸ min_le_left _ _)⟩⟩
    refine xFactor_pow_dvd_of_slice_contDiffOn hxL hxR e.hy fun y hyI ↦ ?_
    have hsub : Set.Ioo e.leftCell.x₀ e.rightCell.x₁ ⊆
        {x : ℝ | WithLp.toLp 2 ![x, y] ∈ T.openDomain} := fun x hxI ↦
      hBsub (FiniteElement.mem_openBox_iff.mpr fun i ↦ by
        fin_cases i
        · simpa using hxI
        · simpa using hyI)
    have hsm : ContDiffOn ℝ α
        (fun x : ℝ ↦ extendZero T f.1 (WithLp.toLp 2 ![x, y]) -
          SimplexSpline.polyEval2 (cellPoly f ⟨e.leftCell, hcL⟩).1 (WithLp.toLp 2 ![x, y]))
        (Set.Ioo e.leftCell.x₀ e.rightCell.x₁) :=
      ((f.2.1.2.1 y).mono hsub).sub
        (((SimplexSpline.contDiff_polyEval2 _).comp (contDiff_toLp_left y)).of_le le_top).contDiffOn
    refine hsm.congr fun x hxI ↦ ?_
    by_cases hx : e.x ≤ x
    · have hcell : (WithLp.toLp 2 ![x, y] : E2) ∈ e.rightCell.closedRect :=
        RectCell.mem_closedRect_iff.mpr
          ⟨by simp [e.rightCell_x₀, hx], by simp [hxI.2.le],
           by simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              exact (e.y₀_eq ▸ le_max_right _ _).trans hyI.1.le,
           by simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              exact hyI.2.le.trans (e.y₁_eq ▸ min_le_right _ _)⟩
      simp only [hx, ↓reduceIte]
      rw [extendZero_of_mem (T.mem_domain_iff.mpr ⟨e.rightCell, hcR, hcell⟩),
        cellPoly_eval f hcR hcell]
      change SimplexSpline.polyEval2 ((cellPoly f ⟨e.rightCell, hcR⟩).1 -
        (cellPoly f ⟨e.leftCell, hcL⟩).1) _ = _
      rw [map_sub, Pi.sub_apply]
    · have hcell : (WithLp.toLp 2 ![x, y] : E2) ∈ e.leftCell.closedRect :=
        RectCell.mem_closedRect_iff.mpr
          ⟨by simp [hxI.1.le], by simp [e.leftCell_x₁, le_of_not_ge hx],
           by simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              exact (e.y₀_eq ▸ le_max_left _ _).trans hyI.1.le,
           by simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              exact hyI.2.le.trans (e.y₁_eq ▸ min_le_left _ _)⟩
      simp only [hx, ↓reduceIte]
      rw [extendZero_of_mem (T.mem_domain_iff.mpr ⟨e.leftCell, hcL, hcell⟩),
        cellPoly_eval f hcL hcell, sub_self]

/-- **Analytic-to-algebraic spline equivalence**: the `ℝ`-linear isomorphism identifying the
analytic anisotropic spline space `splineSpace T d₁ d₂ α β` with the submodule
`compatibleCellPolys T d₁ d₂ α β` of edge-divisible per-cell bi-degree polynomials. -/
def splineSpaceEquivCompatible (T : RegularTMesh) (d₁ d₂ α β : ℕ) :
    splineSpace T d₁ d₂ α β ≃ₗ[ℝ] compatibleCellPolys T d₁ d₂ α β where
  toFun f := ⟨cellPoly f, cellPoly_mem_compatible f⟩
  map_add' f g := by
    ext1; funext c
    refine (eq_cellPoly (f + g) (P := cellPoly f c + cellPoly g c) fun z hz ↦ ?_).symm
    change f.1 _ + g.1 _ = SimplexSpline.polyEval2 ((cellPoly f c).1 + (cellPoly g c).1) z
    rw [cellPoly_eval f c.2 hz, cellPoly_eval g c.2 hz, map_add, Pi.add_apply]
  map_smul' r f := by
    ext1; funext c
    refine (eq_cellPoly (r • f) (P := r • cellPoly f c) fun z hz ↦ ?_).symm
    change r • f.1 _ = SimplexSpline.polyEval2 (r • (cellPoly f c).1) z
    rw [cellPoly_eval f c.2 hz, map_smul, Pi.smul_apply]
  invFun p := ⟨pasteCellPolys p.1, pasteCellPolys_mem_splineSpace p.2⟩
  left_inv f := by
    ext z
    obtain ⟨c, hc, hzc⟩ := T.mem_domain_iff.mp z.2
    have hpaste := pasteCellPolys_eval (cellPoly_mem_compatible f) hc hzc
    have hcell := cellPoly_eval f hc hzc
    exact hpaste.trans hcell.symm
  right_inv p := by
    ext1; funext c
    exact (eq_cellPoly ⟨pasteCellPolys p.1, pasteCellPolys_mem_splineSpace p.2⟩ (P := p.1 c)
      fun _ hz ↦ pasteCellPolys_eval p.2 c.2 hz).symm

/-- Evaluation of an analytic spline on any closed cell equals evaluation of its corresponding
compatible cell polynomial under `splineSpaceEquivCompatible`. -/
theorem splineSpaceEquivCompatible_apply_eval (T : RegularTMesh) (d₁ d₂ α β : ℕ)
    (f : splineSpace T d₁ d₂ α β) {c : RectCell} (hc : c ∈ T.cells)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ c.closedRect) :
    f.1 ⟨p, T.mem_domain_iff.mpr ⟨c, hc, hp⟩⟩ =
      SimplexSpline.polyEval2 ((splineSpaceEquivCompatible T d₁ d₂ α β f).1 ⟨c, hc⟩).1 p :=
  cellPoly_eval f hc hp

/-- Evaluation of the inverse pasted spline on any closed cell recovers the assigned cell
polynomial. -/
theorem splineSpaceEquivCompatible_symm_apply_eval (T : RegularTMesh) (d₁ d₂ α β : ℕ)
    (p : compatibleCellPolys T d₁ d₂ α β) {c : RectCell} (hc : c ∈ T.cells)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ c.closedRect) :
    ((splineSpaceEquivCompatible T d₁ d₂ α β).symm p).1
        ⟨z, T.mem_domain_iff.mpr ⟨c, hc, hz⟩⟩ =
      SimplexSpline.polyEval2 (p.1 ⟨c, hc⟩).1 z :=
  pasteCellPolys_eval p.2 hc hz

end Papers.arxiv_1210_5312
end
