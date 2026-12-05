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

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Elementary Real Bézout Bound and Local Constraint Normal Form

This module provides two core real-algebraic and differential-topological ingredients used in
`WarrenTheorem.lean` to prove Warren's sign-pattern bound unconditionally under standard Lean
axioms:

1. **Elementary Real Bézout Bound (`card_regular_commonZeros_le`)**: any system of $N$ real
   polynomials in $N$ variables of total degree at most $D$ has at most $(D + 1)^N$ nondegenerate
   common real zeros (points where the Jacobian is surjective / invertible).
2. **Local Normal Form & Lagrange Multipliers (`local_orthants_and_lagrange`)**: near a regular
   point of $r$ smooth constraints $g(x) = 0$, the complement of the constraint locus splits into
   $2^r$ connected orthants and any boundary maximizer of a linear functional satisfies the
   Lagrange multiplier condition.
-/

namespace Papers.arxiv_1209_4893

public section

open Filter Topology
open scoped MvPolynomial

/-! ### Auxiliary Polynomial & Calculus Lemmas -/

section AuxPoly

/-- Partial derivative decreases total degree by at least 1 (or keeps it 0). -/
lemma totalDegree_pderiv_le {σ : Type*} (j : σ) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.pderiv j p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  have hmem : ∃ d ∈ p.support,
      s ∈ (MvPolynomial.pderiv j (MvPolynomial.monomial d (p.coeff d))).support := by
    by_contra hnone
    push Not at hnone
    have hcoeff : (MvPolynomial.pderiv j p).coeff s = 0 := by
      conv_lhs => rw [p.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      exact MvPolynomial.notMem_support_iff.mp (hnone d hd)
    exact MvPolynomial.mem_support_iff.mp hs hcoeff
  rcases hmem with ⟨d, hd, hsd⟩
  rw [MvPolynomial.pderiv_monomial] at hsd
  have hseq : s = d - Finsupp.single j 1 := by
    exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsd)
  have hdj : 1 ≤ d j := by
    by_contra h0
    have hdj0 : d j = 0 := by omega
    have : MvPolynomial.monomial (d - Finsupp.single j 1) (p.coeff d * (d j : ℝ)) = 0 := by
      simp [hdj0]
    rw [this] at hsd
    simp at hsd
  have hd_le : d.sum (fun _ e ↦ e) ≤ p.totalDegree :=
    Finset.le_sup (f := fun e : σ →₀ ℕ ↦ e.sum fun _ k ↦ k) hd
  have hsum_eq : (d - Finsupp.single j 1).sum (fun _ e ↦ e) + 1 = d.sum (fun _ e ↦ e) := by
    have hadd : (d - Finsupp.single j 1) + Finsupp.single j 1 = d := by
      ext i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hij
      · subst hij; omega
      · omega
    calc (d - Finsupp.single j 1).sum (fun _ e ↦ e) + 1
        = (d - Finsupp.single j 1).sum (fun _ e ↦ e) + (Finsupp.single j 1).sum (fun _ e ↦ e) := by
            simp
      _ = ((d - Finsupp.single j 1) + Finsupp.single j 1).sum (fun _ e ↦ e) := by
            rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      _ = d.sum (fun _ e ↦ e) := by rw [hadd]
  rw [hseq]
  omega

/-- Evaluation of a polynomial family is `ContDiff ℝ ⊤` (in fact real-analytic). -/
lemma contDiff_eval_family {σ ι : Type*} [Fintype σ] [Fintype ι]
    (p : ι → MvPolynomial σ ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : σ → ℝ ↦ fun i : ι ↦ MvPolynomial.eval x (p i)) := by
  have han : AnalyticOnNhd ℝ (fun x : σ → ℝ ↦ fun i : ι ↦ MvPolynomial.eval x (p i)) Set.univ :=
    TauCeti.analyticOnNhd_eval_family p
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : σ → ℝ ↦ fun i : ι ↦ MvPolynomial.eval x (p i)) Set.univ :=
    han.contDiffOn uniqueDiffOn_univ
  exact contDiffOn_univ.mp hcd

/-- Evaluation of a single polynomial is `ContDiff ℝ ⊤`. -/
lemma contDiff_eval_single {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : σ → ℝ ↦ MvPolynomial.eval x p) := by
  have h := contDiff_eval_family (fun _ : Unit ↦ p)
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()).contDiff.comp h

/-- Converting a surjective endomorphism of a finite-dimensional real vector space into a
continuous linear equivalence. -/
private noncomputable def continuousLinearEquivOfSurjective {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →L[ℝ] E) (hL : Function.Surjective L) : E ≃L[ℝ] E :=
  let hbij : Function.Bijective L.toLinearMap :=
    ⟨LinearMap.injective_iff_surjective.mpr hL, hL⟩
  (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv

/-- Block upper-triangular invertible continuous linear equivalence on `E × ℝ`. -/
private noncomputable def upperTriEquiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (w : E) : (E × ℝ) ≃L[ℝ] (E × ℝ) where
  toLinearMap :=
    { toFun := fun p ↦ (e p.1 + p.2 • w, p.2)
      map_add' := fun x y ↦ by ext <;> simp [add_smul]; abel
      map_smul' := fun c x ↦ by
        ext
        · simp [smul_add, smul_smul]
        · simp }
  invFun := fun q ↦ (e.symm (q.1 - q.2 • w), q.2)
  left_inv := fun p ↦ by ext <;> simp
  right_inv := fun q ↦ by ext <;> simp
  continuous_toFun :=
    ((e.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)).prodMk
      continuous_snd
  continuous_invFun :=
    (e.symm.continuous.comp (continuous_fst.sub (continuous_snd.smul continuous_const))).prodMk
      continuous_snd

end AuxPoly

/-! ### Elementary Real Bézout Bound -/

section RealBezout

/-- **Elementary Real Bézout Bound**: a system of $N$ real polynomials $f_1, \dots, f_N$ in $N$
variables of total degree at most $D$ has at most $(D + 1)^N$ nondegenerate common real zeros
(points where the Jacobian is surjective / invertible). -/
theorem card_regular_commonZeros_le {N D : ℕ}
    (f : Fin N → MvPolynomial (Fin N) ℝ) (hdeg : ∀ i, (f i).totalDegree ≤ D)
    (Z : Finset (Fin N → ℝ))
    (hzero : ∀ z ∈ Z, ∀ i, MvPolynomial.eval z (f i) = 0)
    (hreg : ∀ z ∈ Z,
      Function.Surjective (fderiv ℝ (fun x : Fin N → ℝ ↦ fun i ↦ MvPolynomial.eval x (f i)) z)) :
    Z.card ≤ (D + 1) ^ N := by
  classical
  by_cases hZempty : Z = ∅
  · simp [hZempty]
  -- Step 1: Define the perturbed map `F(x, t) = (f(x) + t * x^(D+1), t)`.
  let evalF : (Fin N → ℝ) → (Fin N → ℝ) := fun x i ↦ MvPolynomial.eval x (f i)
  let powVec : (Fin N → ℝ) → (Fin N → ℝ) := fun x i ↦ (x i) ^ (D + 1)
  let F : (Fin N → ℝ) × ℝ → (Fin N → ℝ) × ℝ := fun p ↦ (evalF p.1 + p.2 • powVec p.1, p.2)
  have hpow_smooth : ContDiff ℝ (⊤ : ℕ∞) powVec :=
    contDiff_pi.mpr fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).contDiff.pow (D + 1)
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F :=
    (((contDiff_eval_family f).comp contDiff_fst).add
      (contDiff_snd.smul (hpow_smooth.comp contDiff_fst))).prodMk contDiff_snd
  have hlocal : ∀ z : Z, ∃ γ : ℝ → (Fin N → ℝ),
      ContinuousAt γ 0 ∧ γ 0 = z.1 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin N,
        MvPolynomial.eval (γ t) (f i) + t * (γ t i) ^ (D + 1) = 0 := by
    intro z
    let e : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) :=
      continuousLinearEquivOfSurjective (fderiv ℝ evalF z.1) (hreg z.1 z.2)
    let L : ((Fin N → ℝ) × ℝ) ≃L[ℝ] ((Fin N → ℝ) × ℝ) := upperTriEquiv e (powVec z.1)
    have hderivF : HasFDerivAt F
        (L : ((Fin N → ℝ) × ℝ) →L[ℝ] ((Fin N → ℝ) × ℝ)) (z.1, (0 : ℝ)) := by
      have hf1 : HasFDerivAt (fun p : (Fin N → ℝ) × ℝ ↦ evalF p.1)
          ((fderiv ℝ evalF z.1).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ))
          (z.1, (0 : ℝ)) := by
        simpa [Function.comp_def] using
          ((contDiff_eval_family f).differentiable (by simp) z.1).hasFDerivAt.comp (z.1, (0 : ℝ))
            (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin N → ℝ) (F := ℝ))
      have hpow_diff : DifferentiableAt ℝ powVec z.1 :=
        hpow_smooth.differentiable (by simp) z.1
      have hf2 : HasFDerivAt (fun p : (Fin N → ℝ) × ℝ ↦ p.2 • powVec p.1)
          ((0 : ℝ) • (fderiv ℝ powVec z.1).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ) +
            (ContinuousLinearMap.snd ℝ (Fin N → ℝ) ℝ).smulRight (powVec z.1))
          (z.1, (0 : ℝ)) :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin N → ℝ) (F := ℝ)).smul
          (hpow_diff.hasFDerivAt.comp (z.1, (0 : ℝ))
            (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin N → ℝ) (F := ℝ)))
      rw [zero_smul, zero_add] at hf2
      have hprod := (hf1.add hf2).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin N → ℝ) (F := ℝ))
      have hderiv_eq :
          ((fderiv ℝ evalF z.1).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ) +
            (ContinuousLinearMap.snd ℝ (Fin N → ℝ) ℝ).smulRight (powVec z.1)).prod
            (ContinuousLinearMap.snd ℝ (Fin N → ℝ) ℝ) =
          L.toContinuousLinearMap :=
        ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
      rw [← hderiv_eq]
      exact hprod
    have hstrict : HasStrictFDerivAt F
        (L : ((Fin N → ℝ) × ℝ) →L[ℝ] ((Fin N → ℝ) × ℝ)) (z.1, (0 : ℝ)) :=
      (hF_smooth.contDiffAt).hasStrictFDerivAt hderivF (by simp)
    have hFz0 : F (z.1, (0 : ℝ)) = (0, 0) := by
      ext i
      · simp [F, evalF, hzero z.1 z.2 i]
      · rfl
    let g := hstrict.localInverse F L (z.1, (0 : ℝ))
    let γ : ℝ → (Fin N → ℝ) := fun t ↦ (g (0, t)).1
    refine ⟨γ, ?_, ?_, ?_⟩
    · have hgc : ContinuousAt g (0, (0 : ℝ)) := by
        simpa [hFz0] using hstrict.localInverse_continuousAt
      exact continuousAt_fst.comp (hgc.comp (continuousAt_const.prodMk continuousAt_id))
    · have hg0 : g (0, (0 : ℝ)) = (z.1, (0 : ℝ)) := by
        simpa [hFz0] using hstrict.localInverse_apply_image
      exact congrArg Prod.fst hg0
    · have hri : ∀ᶠ y in 𝓝 ((0 : Fin N → ℝ), (0 : ℝ)), F (g y) = y := by
        simpa [hFz0] using hstrict.eventually_right_inverse
      have hline : Tendsto (fun t : ℝ ↦ ((0 : Fin N → ℝ), t)) (𝓝 (0 : ℝ))
          (𝓝 ((0 : Fin N → ℝ), (0 : ℝ))) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      filter_upwards [hline.eventually hri] with t ht
      have hfst : (F (g (0, t))).1 = 0 := congrArg Prod.fst ht
      have hsnd : (F (g (0, t))).2 = t := congrArg Prod.snd ht
      have hgt2 : (g (0, t)).2 = t := hsnd
      intro i
      have hi := congrFun hfst i
      dsimp only [F, evalF, powVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      rw [hgt2] at hi
      exact hi
  choose γ hγ_cont hγ_zero hγ_eq using hlocal
  -- Step 2: Pick one `t > 0` where all `γ z t` are distinct and satisfy the perturbed system.
  have hsep : ∃ r : ℝ, 0 < r ∧ ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → 2 * r < dist z₁ z₂ := by
    let pairs := (Z ×ˢ Z).filter fun p ↦ p.1 ≠ p.2
    by_cases hp : pairs.Nonempty
    · let m := pairs.inf' hp fun p ↦ dist p.1 p.2
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro p hp'
        exact dist_pos.mpr (Finset.mem_filter.mp hp').2
      refine ⟨m / 3, by positivity, fun z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩
      have hle : m ≤ dist z₁ z₂ :=
        Finset.inf'_le (s := pairs) (b := (z₁, z₂))
          (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ dist p.1 p.2)
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hne⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩
      exact False.elim (hp ⟨(z₁, z₂), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hne⟩⟩)
  rcases hsep with ⟨r, hr_pos, hr_sep⟩
  have hball : ∀ z : Z, ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      (∀ i : Fin N, MvPolynomial.eval (γ z t) (f i) + t * (γ z t i) ^ (D + 1) = 0) ∧
      dist (γ z t) z.1 < r := by
    intro z
    have hdist : ∀ᶠ t in 𝓝 (0 : ℝ), dist (γ z t) z.1 < r := by
      have htend : Tendsto (γ z) (𝓝 (0 : ℝ)) (𝓝 (γ z 0)) := (hγ_cont z).tendsto
      rw [hγ_zero z] at htend
      exact htend (Metric.ball_mem_nhds z.1 hr_pos)
    rcases Metric.eventually_nhds_iff.mp ((hγ_eq z).and hdist) with ⟨δ, hδ_pos, hδ⟩
    exact ⟨δ, hδ_pos, fun t ht ↦ hδ (by simpa [Real.dist_eq] using ht)⟩
  choose δ hδ_pos hδ_spec using hball
  have hZne : (Finset.univ : Finset Z).Nonempty := by
    rcases Finset.nonempty_iff_ne_empty.mpr hZempty with ⟨z₀, hz₀⟩
    exact ⟨⟨z₀, hz₀⟩, Finset.mem_univ _⟩
  let δ₀ := (Finset.univ : Finset Z).inf' hZne δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hZne).mpr fun z _ ↦ hδ_pos z
  let t : ℝ := δ₀ / 2
  have ht_pos : 0 < t := by positivity
  have ht_spec : ∀ z : Z,
      (∀ i : Fin N, MvPolynomial.eval (γ z t) (f i) + t * (γ z t i) ^ (D + 1) = 0) ∧
      dist (γ z t) z.1 < r := fun z ↦ by
    have hle : δ₀ ≤ δ z := Finset.inf'_le δ (Finset.mem_univ z)
    exact hδ_spec z t (by rw [abs_of_pos ht_pos]; dsimp only [t]; linarith)
  let zTilde : Z → (Fin N → ℝ) := fun z ↦ γ z t
  have hzTilde_inj : Function.Injective zTilde := by
    intro z₁ z₂ heq
    by_contra hne
    have hval_ne : z₁.1 ≠ z₂.1 := fun h ↦ hne (Subtype.ext h)
    have hsep12 := hr_sep z₁.1 z₁.2 z₂.1 z₂.2 hval_ne
    have h1 : dist (zTilde z₁) z₁.1 < r := (ht_spec z₁).2
    have h2 : dist (zTilde z₂) z₂.1 < r := (ht_spec z₂).2
    have htri := dist_triangle z₁.1 (zTilde z₂) z₂.1
    rw [heq, dist_comm] at h1
    linarith
  -- Step 3: Build the quotient algebra `A = ℝ[X₁, ..., X_N] / (t⁻¹ f_i + X_i^{D+1})`.
  let fTilde : Fin N → MvPolynomial (Fin N) ℝ :=
    fun i ↦ MvPolynomial.C t⁻¹ * f i + (MvPolynomial.X i) ^ (D + 1)
  let I : Ideal (MvPolynomial (Fin N) ℝ) := Ideal.span (Set.range fTilde)
  let A := MvPolynomial (Fin N) ℝ ⧸ I
  let mk : MvPolynomial (Fin N) ℝ →ₐ[ℝ] A := Ideal.Quotient.mkₐ ℝ I
  let box : Finset (Fin N → Fin (D + 1)) := Finset.univ
  let toExp : (Fin N → Fin (D + 1)) → (Fin N →₀ ℕ) :=
    fun e ↦ Finsupp.equivFunOnFinite.symm fun i ↦ (e i).val
  let genSet : Finset A := box.image fun e ↦ mk (MvPolynomial.monomial (toExp e) 1)
  have hspan_monom : ∀ (k : ℕ) (e : Fin N →₀ ℕ), e.sum (fun _ n ↦ n) ≤ k →
      mk (MvPolynomial.monomial e 1) ∈ Submodule.span ℝ (genSet : Set A) := by
    intro k
    induction k with
    | zero =>
      intro e he
      have he0 : e = 0 := by
        ext i
        have hi : e i ≤ e.sum (fun _ n ↦ n) := by
          by_cases hmem : i ∈ e.support
          · exact Finset.single_le_sum (f := fun j ↦ e j) (fun _ _ ↦ Nat.zero_le _) hmem
          · simp [Finsupp.notMem_support_iff.mp hmem]
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      subst he0
      have hto0 : toExp (fun _ ↦ ⟨0, Nat.succ_pos D⟩) = 0 := by ext i; simp [toExp]
      refine Submodule.subset_span ?_
      refine Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨fun _ ↦ ⟨0, Nat.succ_pos D⟩, Finset.mem_univ _, by rw [hto0]⟩)
    | succ k ih =>
      intro e he
      by_cases hbox : ∀ i : Fin N, e i ≤ D
      · have htoe : toExp (fun i ↦ ⟨e i, Nat.lt_succ_of_le (hbox i)⟩) = e := by
          ext i; simp [toExp]
        refine Submodule.subset_span ?_
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨fun i ↦ ⟨e i, Nat.lt_succ_of_le (hbox i)⟩, Finset.mem_univ _, by rw [htoe]⟩)
      · push Not at hbox
        rcases hbox with ⟨i, hi_gt⟩
        let e' : Fin N →₀ ℕ := e - Finsupp.single i (D + 1)
        have he_eq : e = e' + Finsupp.single i (D + 1) := by
          ext j
          simp only [e', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hji
          · subst hji; omega
          · omega
        have hmon_eq : MvPolynomial.monomial e (1 : ℝ) =
            MvPolynomial.monomial e' 1 * (MvPolynomial.X i) ^ (D + 1) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, ← he_eq]
        have hfTilde_mem : fTilde i ∈ I := Ideal.subset_span ⟨i, rfl⟩
        have hmk_zero : mk (fTilde i) = 0 := by
          rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact hfTilde_mem
        have hXpow_eq : mk ((MvPolynomial.X i) ^ (D + 1)) = mk (-(MvPolynomial.C t⁻¹ * f i)) := by
          have h1 : mk (MvPolynomial.C t⁻¹ * f i) + mk ((MvPolynomial.X i) ^ (D + 1)) = 0 := by
            rw [← map_add]; exact hmk_zero
          rw [map_neg]
          exact eq_neg_of_add_eq_zero_right h1
        have hmk_mon : mk (MvPolynomial.monomial e 1) =
            mk (MvPolynomial.monomial e' 1 * (-(MvPolynomial.C t⁻¹ * f i))) := by
          rw [hmon_eq, map_mul, hXpow_eq, ← map_mul]
        rw [hmk_mon]
        have he'_sum : e'.sum (fun _ n ↦ n) + (D + 1) = e.sum (fun _ n ↦ n) := by
          conv_rhs => rw [he_eq]
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl]
        have hexpand : MvPolynomial.monomial e' (1 : ℝ) * (-(MvPolynomial.C t⁻¹ * f i)) =
            ∑ d ∈ (f i).support, (-t⁻¹ * (f i).coeff d) • MvPolynomial.monomial (e' + d) 1 := by
          conv_lhs => rw [(f i).as_sum]
          rw [mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
            ← mul_one (t⁻¹ * (f i).coeff d), ← smul_eq_mul, ← MvPolynomial.smul_monomial,
            ← neg_smul, ← neg_mul]
        rw [hexpand, map_sum]
        refine Submodule.sum_mem _ fun d hd ↦ ?_
        rw [map_smul]
        refine Submodule.smul_mem _ _ ?_
        have hd_le : d.sum (fun _ n ↦ n) ≤ D :=
          le_trans (Finset.le_sup (f := fun s : Fin N →₀ ℕ ↦ s.sum fun _ n ↦ n) hd) (hdeg i)
        have hsum_le : (e' + d).sum (fun _ n ↦ n) ≤ k := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
          omega
        exact ih (e' + d) hsum_le
  have hspan_top : Submodule.span ℝ (genSet : Set A) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ I a
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    have hsmul : MvPolynomial.monomial e (p.coeff e) = p.coeff e • MvPolynomial.monomial e 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul]
    exact Submodule.smul_mem _ _ (hspan_monom (e.sum fun _ n ↦ n) e le_rfl)
  have : FiniteDimensional ℝ A := by
    have : Module.Finite ℝ (⊤ : Submodule ℝ A) := by
      rw [← hspan_top]
      exact Module.Finite.span_of_finite ℝ (Finset.finite_toSet genSet)
    exact (Submodule.topEquiv (R := ℝ) (M := A)).finiteDimensional
  have hfinrank_A : Module.finrank ℝ A ≤ (D + 1) ^ N := by
    have h1 : Module.finrank ℝ A = Module.finrank ℝ (Submodule.span ℝ (genSet : Set A)) := by
      rw [hspan_top, finrank_top]
    rw [h1]
    calc Module.finrank ℝ (Submodule.span ℝ (genSet : Set A))
        ≤ (genSet : Set A).toFinset.card := finrank_span_le_card (genSet : Set A)
      _ = genSet.card := by simp
      _ ≤ box.card := Finset.card_image_le
      _ = (D + 1) ^ N := by simp [box]
  -- Step 4: Construct surjective evaluation `ev : A →ₐ[ℝ] (Z → ℝ)` at `{zTilde z | z ∈ Z}`.
  let evalAll : MvPolynomial (Fin N) ℝ →ₐ[ℝ] (Z → ℝ) :=
    AlgHom.pi fun z : Z ↦ MvPolynomial.aeval (zTilde z)
  have hker : ∀ p ∈ I, evalAll p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, rfl⟩
      ext z
      have htz := (ht_spec z).1 i
      change MvPolynomial.eval (zTilde z) (fTilde i) = 0
      simp only [fTilde, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have htne : t ≠ 0 := ht_pos.ne'
      have : t⁻¹ * MvPolynomial.eval (zTilde z) (f i) + (zTilde z i) ^ (D + 1) =
          t⁻¹ * (MvPolynomial.eval (zTilde z) (f i) + t * (zTilde z i) ^ (D + 1)) := by
        field_simp [htne]
      rw [this, htz, mul_zero]
    · exact map_zero evalAll
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  let ev : A →ₐ[ℝ] (Z → ℝ) := Ideal.Quotient.liftₐ I evalAll hker
  have hev_surj : Function.Surjective ev := by
    intro target
    let lag (z₀ : Z) : MvPolynomial (Fin N) ℝ :=
      ∏ z ∈ (Finset.univ : Finset Z).erase z₀,
        ∑ i : Fin N, (MvPolynomial.X i - MvPolynomial.C (zTilde z i)) *
          MvPolynomial.C (zTilde z₀ i - zTilde z i)
    have hlag_ne : ∀ z₀ : Z, MvPolynomial.eval (zTilde z₀) (lag z₀) ≠ 0 := fun z₀ ↦ by
      simp only [lag, map_prod, map_sum, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      refine Finset.prod_ne_zero_iff.mpr fun z hz ↦ ?_
      have hne : zTilde z₀ ≠ zTilde z := fun h ↦
        (Finset.ne_of_mem_erase hz) (hzTilde_inj h.symm)
      have hpos : 0 < ∑ i : Fin N, (zTilde z₀ i - zTilde z i) * (zTilde z₀ i - zTilde z i) := by
        have hex : ∃ i : Fin N, zTilde z₀ i ≠ zTilde z i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex with ⟨i₀, hi₀⟩
        refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ⟨i₀, Finset.mem_univ _, ?_⟩
        exact mul_self_pos.mpr (sub_ne_zero.mpr hi₀)
      exact hpos.ne'
    have hlag_zero : ∀ z₀ z : Z, z ≠ z₀ → MvPolynomial.eval (zTilde z) (lag z₀) = 0 := by
      intro z₀ z hne
      simp only [lag, map_prod, map_sum, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ z⟩) ?_
      simp
    let P : MvPolynomial (Fin N) ℝ :=
      ∑ z₀ : Z, MvPolynomial.C (target z₀ * (MvPolynomial.eval (zTilde z₀) (lag z₀))⁻¹) * lag z₀
    refine ⟨mk P, ?_⟩
    have hev_mk : ev (mk P) = evalAll P :=
      congrFun (congrArg DFunLike.coe (Ideal.Quotient.liftₐ_comp I evalAll hker)) P
    rw [hev_mk]
    ext z
    change MvPolynomial.eval (zTilde z) P = target z
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C]
    rw [Finset.sum_eq_single z]
    · rw [mul_assoc, inv_mul_cancel₀ (hlag_ne z), mul_one]
    · intro z₀ _ hne
      rw [hlag_zero z₀ z hne.symm, mul_zero]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  have hfin_le := LinearMap.finrank_le_finrank_of_surjective (f := ev.toLinearMap) hev_surj
  simpa only [Module.finrank_pi, Fintype.card_coe] using hfin_le.trans hfinrank_A

end RealBezout

/-! ### Local Orthant Decomposition and Lagrange Multipliers -/

section LocalNormalForm

/-- Local normal-form lemma for regular constraints: if `g : (Fin N → ℝ) → (I → ℝ)` is smooth
with surjective derivative at `x₀` (`g x₀ = 0`), then:
1. There is an open neighborhood `V` of `x₀` and a family of `2^|I|` connected orthants
   `O : (I → Bool) → Set (Fin N → ℝ)` inside `Ω` covering `V ∩ Ω` according to sign patterns of `g`.
2. Any boundary maximizer `x₀ ∈ closure U` of a linear functional `x ↦ ∑ j, v j * x j` on a
   connected component `U` of `Ω` satisfies the Lagrange multiplier condition
   `∃ lam : I → ℝ, ∀ w, ∑ i, lam i * (fderiv ℝ g x₀ w i) = ∑ j, v j * w j`. -/
lemma local_orthants_and_lagrange {N : ℕ} {I : Type*} [Fintype I]
    {g : (Fin N → ℝ) → (I → ℝ)} (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g)
    {x₀ : Fin N → ℝ} (hg₀ : g x₀ = 0)
    (hsurj : Function.Surjective (fderiv ℝ g x₀))
    {Ω : Set (Fin N → ℝ)} (hΩ_sub : Ω ⊆ {x | ∀ i : I, g x i ≠ 0})
    (hΩ_near : ∃ W : Set (Fin N → ℝ), IsOpen W ∧ x₀ ∈ W ∧ W ∩ {x | ∀ i : I, g x i ≠ 0} ⊆ Ω) :
    (∃ (V : Set (Fin N → ℝ)) (O : (I → Bool) → Set (Fin N → ℝ)),
      IsOpen V ∧ x₀ ∈ V ∧
      (∀ τ : I → Bool, (O τ).Nonempty ∧ IsPreconnected (O τ) ∧ O τ ⊆ Ω ∧
        ∀ x ∈ O τ, ∀ i : I, decide (g x i < 0) = τ i) ∧
      (∀ x ∈ V ∩ Ω, x ∈ O (fun i ↦ decide (g x i < 0)))) ∧
    (∀ (U : Set (Fin N → ℝ)),
      (∃ x ∈ Ω, U = connectedComponentIn Ω x) →
      x₀ ∈ closure U →
      ∀ (v : Fin N → ℝ), (∀ x ∈ closure U, ∑ j : Fin N, v j * x j ≤ ∑ j : Fin N, v j * x₀ j) →
      ∃ lam : I → ℝ, ∀ w : Fin N → ℝ,
        ∑ i : I, lam i * (fderiv ℝ g x₀ w i) = ∑ j : Fin N, v j * w j) := by
  classical
  let Dg : (Fin N → ℝ) →L[ℝ] (I → ℝ) := fderiv ℝ g x₀
  let K : Submodule ℝ (Fin N → ℝ) := LinearMap.ker Dg.toLinearMap
  obtain ⟨K', hK'⟩ := Submodule.exists_isCompl K
  let πlin : (Fin N → ℝ) →ₗ[ℝ] K := K.projectionOnto K' hK'
  let π : (Fin N → ℝ) →L[ℝ] K := πlin.toContinuousLinearMap
  let Ψ : (Fin N → ℝ) → (I → ℝ) × K := fun x ↦ (g x, π (x - x₀))
  let Lclm : (Fin N → ℝ) →L[ℝ] (I → ℝ) × K := Dg.prod π
  have hL_inj : Function.Injective Lclm := by
    intro u₁ u₂ h
    have hsub : Lclm (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
    have h1 : Dg (u₁ - u₂) = 0 := congrArg Prod.fst hsub
    have h2 : π (u₁ - u₂) = 0 := congrArg Prod.snd hsub
    have hmemK : u₁ - u₂ ∈ K := h1
    have hproj : π (u₁ - u₂) = ⟨u₁ - u₂, hmemK⟩ :=
      Submodule.projectionOnto_apply_left hK' ⟨u₁ - u₂, hmemK⟩
    rw [hproj] at h2
    exact sub_eq_zero.mp (congrArg Subtype.val h2)
  have hL_surj : Function.Surjective Lclm := by
    rintro ⟨y, w⟩
    obtain ⟨u, hu⟩ := hsurj y
    let x := u + (w.1 - (π u).1)
    have hdiffK : w.1 - (π u).1 ∈ K := K.sub_mem w.2 (π u).2
    refine ⟨x, Prod.ext ?_ ?_⟩
    · change Dg (u + (w.1 - (π u).1)) = y
      rw [map_add, hu]
      have h0 : Dg (w.1 - (π u).1) = 0 := hdiffK
      rw [h0, add_zero]
    · change π (u + (w.1 - (π u).1)) = w
      rw [map_add]
      have hproj : π (w.1 - (π u).1) = ⟨w.1 - (π u).1, hdiffK⟩ :=
        Submodule.projectionOnto_apply_left hK' ⟨w.1 - (π u).1, hdiffK⟩
      rw [hproj]
      ext
      simp
  let L : (Fin N → ℝ) ≃L[ℝ] ((I → ℝ) × K) :=
    (LinearEquiv.ofBijective Lclm.toLinearMap ⟨hL_inj, hL_surj⟩).toContinuousLinearEquiv
  have hΨ_deriv : HasFDerivAt Ψ (L : (Fin N → ℝ) →L[ℝ] ((I → ℝ) × K)) x₀ := by
    have h1 : HasFDerivAt g Dg x₀ := (hg_smooth.differentiable (by simp) x₀).hasFDerivAt
    have h2 : HasFDerivAt (fun x ↦ π (x - x₀)) π x₀ := by
      simpa [Function.comp_def] using π.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)
    exact h1.prodMk h2
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    hg_smooth.prodMk (π.contDiff.comp (contDiff_id.sub contDiff_const))
  have hΨ_strict : HasStrictFDerivAt Ψ (L : (Fin N → ℝ) →L[ℝ] ((I → ℝ) × K)) x₀ :=
    hΨ_smooth.contDiffAt.hasStrictFDerivAt hΨ_deriv (by simp)
  let hΨ := hΨ_strict.toOpenPartialHomeomorph Ψ
  have hΨ_x₀ : Ψ x₀ = (0, 0) := by simp [Ψ, hg₀]
  rcases hΩ_near with ⟨W, hW_open, hx₀W, hW_sub⟩
  have htarget_nhds : hΨ.target ∩ hΨ.symm ⁻¹' W ∈ 𝓝 ((0 : I → ℝ), (0 : K)) := by
    have h0t : ((0 : I → ℝ), (0 : K)) ∈ hΨ.target := by
      rw [← hΨ_x₀]
      exact hΨ_strict.image_mem_toOpenPartialHomeomorph_target
    have hsym0 : hΨ.symm (0, 0) = x₀ := by
      rw [← hΨ_x₀, ← hΨ_strict.toOpenPartialHomeomorph_coe]
      exact hΨ.left_inv hΨ_strict.mem_toOpenPartialHomeomorph_source
    have hopen1 : IsOpen hΨ.target := hΨ.open_target
    have hcont : ContinuousAt hΨ.symm (0, 0) := hΨ.continuousAt_symm h0t
    exact Filter.inter_mem (hopen1.mem_nhds h0t) (hcont (hW_open.mem_nhds (hsym0 ▸ hx₀W)))
  rcases Metric.mem_nhds_iff.mp htarget_nhds with ⟨δ, hδ_pos, hball_sub⟩
  let B : Set ((I → ℝ) × K) := Metric.ball (0 : I → ℝ) δ ×ˢ Metric.ball (0 : K) δ
  have hB_sub : B ⊆ hΨ.target ∩ hΨ.symm ⁻¹' W := by
    intro q hq
    apply hball_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hq.1, hq.2⟩
  let V : Set (Fin N → ℝ) := hΨ.symm '' B
  have hB_open : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hV_open : IsOpen V := by
    have hsub_t : B ⊆ hΨ.target := fun q hq ↦ (hB_sub hq).1
    have : V = hΨ.source ∩ hΨ ⁻¹' B := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨hΨ.map_target (hsub_t hq),
          Set.mem_preimage.mpr (by rw [hΨ.right_inv (hsub_t hq)]; exact hq)⟩
      · rintro ⟨hx, hqx⟩
        exact ⟨hΨ x, hqx, hΨ.left_inv hx⟩
    rw [this]
    exact hΨ.continuousOn.isOpen_inter_preimage hΨ.open_source hB_open
  have hx₀V : x₀ ∈ V := by
    refine ⟨(0, 0), ⟨Metric.mem_ball_self hδ_pos, Metric.mem_ball_self hδ_pos⟩, ?_⟩
    rw [← hΨ_x₀, ← hΨ_strict.toOpenPartialHomeomorph_coe]
    exact hΨ.left_inv hΨ_strict.mem_toOpenPartialHomeomorph_source
  let orthI (τ : I → Bool) : Set (I → ℝ) :=
    Set.univ.pi fun i : I ↦ if τ i then Set.Ioo (-δ) 0 else Set.Ioo 0 δ
  let Borth (τ : I → Bool) : Set ((I → ℝ) × K) := orthI τ ×ˢ Metric.ball (0 : K) δ
  let O (τ : I → Bool) : Set (Fin N → ℝ) := hΨ.symm '' Borth τ
  have hBorth_sub : ∀ τ : I → Bool, Borth τ ⊆ B := fun τ q hq ↦ by
    refine ⟨?_, hq.2⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro i
    have hi := hq.1 i (Set.mem_univ i)
    dsimp only at hi
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    split_ifs at hi with hτ
    · rw [abs_lt]; exact ⟨hi.1, lt_trans hi.2 hδ_pos⟩
    · rw [abs_lt]; exact ⟨lt_trans (neg_lt_zero.mpr hδ_pos) hi.1, hi.2⟩
  have hO_props : ∀ τ : I → Bool, (O τ).Nonempty ∧ IsPreconnected (O τ) ∧ O τ ⊆ Ω ∧
      ∀ x ∈ O τ, ∀ i : I, decide (g x i < 0) = τ i := by
    intro τ
    have horth_ne : (orthI τ).Nonempty := by
      refine ⟨fun i ↦ if τ i then -δ / 2 else δ / 2, fun i _ ↦ ?_⟩
      dsimp only
      split_ifs <;> constructor <;> linarith
    have horth_conv : Convex ℝ (orthI τ) :=
      convex_pi fun i _ ↦ by split_ifs <;> exact convex_Ioo _ _
    have hBorth_conv : Convex ℝ (Borth τ) := horth_conv.prod (convex_ball (0 : K) δ)
    refine ⟨(horth_ne.prod ⟨0, Metric.mem_ball_self hδ_pos⟩).image _, ?_, ?_, ?_⟩
    · exact hBorth_conv.isPreconnected.image _
        (hΨ.continuousOn_symm.mono fun q hq ↦ (hB_sub (hBorth_sub τ hq)).1)
    · rintro x ⟨q, hq, rfl⟩
      have hqt : q ∈ hΨ.target := (hB_sub (hBorth_sub τ hq)).1
      have hqW : hΨ.symm q ∈ W := (hB_sub (hBorth_sub τ hq)).2
      refine hW_sub ⟨hqW, fun i ↦ ?_⟩
      have hg_eq : g (hΨ.symm q) = q.1 := by
        have hr := hΨ.right_inv hqt
        rw [hΨ_strict.toOpenPartialHomeomorph_coe] at hr
        exact congrArg Prod.fst hr
      rw [hg_eq]
      have hi := hq.1 i (Set.mem_univ i)
      dsimp only at hi
      split_ifs at hi
      · exact hi.2.ne
      · exact hi.1.ne'
    · rintro x ⟨q, hq, rfl⟩ i
      have hqt : q ∈ hΨ.target := (hB_sub (hBorth_sub τ hq)).1
      have hg_eq : g (hΨ.symm q) = q.1 := by
        have hr := hΨ.right_inv hqt
        rw [hΨ_strict.toOpenPartialHomeomorph_coe] at hr
        exact congrArg Prod.fst hr
      rw [hg_eq]
      have hi := hq.1 i (Set.mem_univ i)
      dsimp only at hi
      cases hτ : τ i <;> simp only [hτ, Bool.false_eq_true, ↓reduceIte] at hi
      · exact decide_eq_false (not_lt.mpr hi.1.le)
      · exact decide_eq_true hi.2
  refine ⟨⟨V, O, hV_open, hx₀V, hO_props, ?_⟩, ?_⟩
  · intro x ⟨hxV, hxΩ⟩
    rcases hxV with ⟨q, hqB, rfl⟩
    have hqt : q ∈ hΨ.target := (hB_sub hqB).1
    have hg_eq : g (hΨ.symm q) = q.1 := by
      have hr := hΨ.right_inv hqt
      rw [hΨ_strict.toOpenPartialHomeomorph_coe] at hr
      exact congrArg Prod.fst hr
    refine ⟨q, ⟨fun i _ ↦ ?_, hqB.2⟩, rfl⟩
    have hqi_lt : |q.1 i| < δ := by
      have h1 := (dist_pi_lt_iff hδ_pos).mp (Metric.mem_ball.mp hqB.1) i
      simpa [Real.dist_eq] using h1
    have hne : q.1 i ≠ 0 := hg_eq ▸ hΩ_sub hxΩ i
    dsimp only
    simp only [hg_eq]
    by_cases hlt : q.1 i < 0
    · simp only [hlt, decide_true, ↓reduceIte]
      exact ⟨(abs_lt.mp hqi_lt).1, hlt⟩
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.symm, (abs_lt.mp hqi_lt).2⟩
  · rintro U ⟨xU, _, rfl⟩ hx₀_cl v hv_max
    have hVU : (V ∩ connectedComponentIn Ω xU).Nonempty :=
      mem_closure_iff.mp hx₀_cl V hV_open hx₀V
    rcases hVU with ⟨y, hyV, hyU⟩
    let τ : I → Bool := fun i ↦ decide (g y i < 0)
    have hyO : y ∈ O τ := by
      rcases hyV with ⟨q, hqB, rfl⟩
      have hqt : q ∈ hΨ.target := (hB_sub hqB).1
      have hg_eq : g (hΨ.symm q) = q.1 := by
        have hr := hΨ.right_inv hqt
        rw [hΨ_strict.toOpenPartialHomeomorph_coe] at hr
        exact congrArg Prod.fst hr
      refine ⟨q, ⟨fun i _ ↦ ?_, hqB.2⟩, rfl⟩
      have hqi_lt : |q.1 i| < δ := by
        have h1 := (dist_pi_lt_iff hδ_pos).mp (Metric.mem_ball.mp hqB.1) i
        simpa [Real.dist_eq] using h1
      have hyΩ : hΨ.symm q ∈ Ω := connectedComponentIn_subset Ω xU hyU
      have hne : q.1 i ≠ 0 := hg_eq ▸ hΩ_sub hyΩ i
      dsimp only [τ]
      simp only [hg_eq]
      by_cases hlt : q.1 i < 0
      · simp only [hlt, decide_true, ↓reduceIte]
        exact ⟨(abs_lt.mp hqi_lt).1, hlt⟩
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.symm, (abs_lt.mp hqi_lt).2⟩
    have hO_sub_U : O τ ⊆ connectedComponentIn Ω xU := by
      rw [connectedComponentIn_eq hyU]
      exact (hO_props τ).2.1.subset_connectedComponentIn hyO (hO_props τ).2.2.1
    have hslice_sub : ∀ w ∈ Metric.ball (0 : K) δ,
        hΨ.symm (0, w) ∈ closure (connectedComponentIn Ω xU) := by
      intro w hw
      have h0w_cl : ((0 : I → ℝ), w) ∈ closure (Borth τ) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let s := min (δ / 2) (ε / 2)
        have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
        refine ⟨(fun i ↦ if τ i then -s else s, w), ⟨fun i _ ↦ ?_, hw⟩, ?_⟩
        · dsimp only
          split_ifs
          · exact ⟨by linarith [min_le_left (δ / 2) (ε / 2)], by linarith⟩
          · exact ⟨hs_pos, by linarith [min_le_left (δ / 2) (ε / 2)]⟩
        · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_pi_lt_iff hε]
          intro i
          dsimp only
          rw [Real.dist_eq, Pi.zero_apply, zero_sub]
          split_ifs
          · rw [neg_neg, abs_of_pos hs_pos]; linarith [min_le_right (δ / 2) (ε / 2)]
          · rw [abs_neg, abs_of_pos hs_pos]; linarith [min_le_right (δ / 2) (ε / 2)]
      have h0w_t : ((0 : I → ℝ), w) ∈ hΨ.target := (hB_sub ⟨Metric.mem_ball_self hδ_pos, hw⟩).1
      have hcont : ContinuousAt hΨ.symm ((0 : I → ℝ), w) := hΨ.continuousAt_symm h0w_t
      have himg_cl : hΨ.symm ((0 : I → ℝ), w) ∈ closure (O τ) := by
        rw [mem_closure_iff]
        intro S hS hmemS
        have hpre : hΨ.symm ⁻¹' S ∈ 𝓝 ((0 : I → ℝ), w) := hcont (hS.mem_nhds hmemS)
        rcases mem_closure_iff.mp h0w_cl _ isOpen_interior
          (mem_interior_iff_mem_nhds.mpr hpre) with ⟨q, hq_int, hqB⟩
        have hqS : q ∈ hΨ.symm ⁻¹' S := interior_subset hq_int
        exact ⟨hΨ.symm q, hqS, ⟨q, hqB, rfl⟩⟩
      exact closure_mono hO_sub_U himg_cl
    let ℓ : (Fin N → ℝ) →L[ℝ] ℝ := ∑ j : Fin N, v j • ContinuousLinearMap.proj j
    have hℓ_apply : ∀ x : Fin N → ℝ, ℓ x = ∑ j : Fin N, v j * x j := fun x ↦ by simp [ℓ]
    let φ : K → ℝ := fun w ↦ ℓ (hΨ.symm (0, w))
    have hsym0 : hΨ.symm (0, 0) = x₀ := by
      rw [← hΨ_x₀, ← hΨ_strict.toOpenPartialHomeomorph_coe]
      exact hΨ.left_inv hΨ_strict.mem_toOpenPartialHomeomorph_source
    have hmax : IsLocalMax φ (0 : K) := by
      rw [IsLocalMax, IsMaxFilter]
      refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : K) hδ_pos) fun w hw ↦ ?_
      change ℓ (hΨ.symm (0, w)) ≤ ℓ (hΨ.symm (0, 0))
      rw [hsym0, hℓ_apply, hℓ_apply]
      exact hv_max _ (hslice_sub w hw)
    have hφ_deriv : HasFDerivAt φ
        (ℓ.comp ((L.symm : ((I → ℝ) × K) →L[ℝ] (Fin N → ℝ)).comp
          (ContinuousLinearMap.inr ℝ (I → ℝ) K))) (0 : K) := by
      have hinv : HasFDerivAt hΨ.symm (L.symm : ((I → ℝ) × K) →L[ℝ] (Fin N → ℝ)) (0, 0) := by
        simpa [hΨ_x₀, hΨ, HasStrictFDerivAt.localInverse_def] using
          (hΨ_strict.to_localInverse).hasFDerivAt
      have hinr : HasFDerivAt (fun w : K ↦ ((0 : I → ℝ), w))
          (ContinuousLinearMap.inr ℝ (I → ℝ) K) (0 : K) :=
        (hasFDerivAt_const (0 : I → ℝ) (0 : K)).prodMk (hasFDerivAt_id (0 : K))
      exact ℓ.hasFDerivAt.comp (0 : K) (hinv.comp (0 : K) hinr)
    have hfderiv_zero : fderiv ℝ φ (0 : K) = 0 := hmax.fderiv_eq_zero
    rw [hφ_deriv.fderiv] at hfderiv_zero
    have hker_le : K ≤ LinearMap.ker ℓ.toLinearMap := by
      intro w hw
      have hLw : L w = (0, ⟨w, hw⟩) := by
        apply Prod.ext
        · exact hw
        · exact Submodule.projectionOnto_apply_left hK' ⟨w, hw⟩
      have hLsym : L.symm (0, ⟨w, hw⟩) = w := by rw [← hLw, L.symm_apply_apply]
      have h0 := congrArg (fun f : K →L[ℝ] ℝ ↦ f ⟨w, hw⟩) hfderiv_zero
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, zero_apply] at h0
      change ℓ (L.symm (0, ⟨w, hw⟩)) = 0 at h0
      rw [hLsym] at h0
      exact h0
    let qEquiv : ((Fin N → ℝ) ⧸ K) ≃ₗ[ℝ] (I → ℝ) :=
      LinearEquiv.ofBijective (Submodule.liftQ K Dg.toLinearMap le_rfl)
        ⟨LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_liftQ, Submodule.mkQ_map_self]),
          fun y ↦ by obtain ⟨u, hu⟩ := hsurj y; exact ⟨Submodule.Quotient.mk u, hu⟩⟩
    let ψ : (I → ℝ) →ₗ[ℝ] ℝ :=
      (Submodule.liftQ K ℓ.toLinearMap hker_le).comp qEquiv.symm.toLinearMap
    refine ⟨fun i ↦ ψ (Pi.single i 1), fun w ↦ ?_⟩
    have hψ_Dg : ψ (Dg w) = ℓ w := by
      have h1 : qEquiv.symm (Dg w) = Submodule.Quotient.mk w := by
        apply qEquiv.injective
        rw [qEquiv.apply_symm_apply]
        rfl
      change Submodule.liftQ K ℓ.toLinearMap hker_le (qEquiv.symm (Dg w)) = ℓ w
      rw [h1]
      rfl
    have hdecomp : Dg w = ∑ i : I, (Dg w i) • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    calc ∑ i : I, ψ (Pi.single i 1) * Dg w i
        = ∑ i : I, Dg w i * ψ (Pi.single i 1) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = ψ (∑ i : I, (Dg w i) • Pi.single i (1 : ℝ)) := by
            rw [map_sum]; simp [map_smul, smul_eq_mul]
      _ = ψ (Dg w) := by rw [← hdecomp]
      _ = ℓ w := hψ_Dg
      _ = ∑ j : Fin N, v j * w j := hℓ_apply w

end LocalNormalForm

end

end Papers.arxiv_1209_4893
