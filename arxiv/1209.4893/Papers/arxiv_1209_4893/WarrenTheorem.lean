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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_1209_4893.RealBezout
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Warren's Sign-Pattern Theorem and Quadratic VC-Dimension Bound

This module proves Warren's sign-pattern theorem (`card_poly_signPatterns_le`) and its quadratic
VC-dimension corollary (`card_le_of_shatters_quadratic_poly`) unconditionally under standard Lean
axioms, combining:
- `card_regular_commonZeros_le` and `local_orthants_and_lagrange` from `RealBezout.lean`,
- Sard's theorem (`ContDiff.ae_forall_surjective_fderiv`) from
  `TauCeti.Analysis.Calculus.Sard.OutermostStratum`, and
- polynomial Jacobian formulas from `TauCeti.Analysis.MvPolynomial.Jacobian`.
-/

namespace Papers.arxiv_1209_4893

public section

open Filter Topology MeasureTheory
open scoped MvPolynomial

private lemma totalDegree_neg_le {σ : Type*} (q : MvPolynomial σ ℝ) :
    (-q).totalDegree ≤ q.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ Finset.le_sup (f := fun d : σ →₀ ℕ ↦ d.sum fun _ n ↦ n) ?_
  rw [MvPolynomial.mem_support_iff] at hs ⊢
  intro h0
  exact hs (by change -(q.coeff s) = 0; rw [h0, neg_zero])

private lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max le_rfl (totalDegree_neg_le q))

private lemma totalDegree_sum_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i ↦ (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

/-- **Warren's Sign-Pattern Theorem** (for non-strict `≤ 0` vs `> 0` sign patterns):
for any $N \ge 1$, $D$, and $m$ real polynomials $p_1, \dots, p_m \in \mathbb{R}[X_1, \dots, X_N]$
of total degree at most $D$, the number of realized sign patterns
$\sigma(x) = (\mathrm{decide}(p_i(x) \le 0))_{i \in \mathrm{Fin}\, m}$ is at most
$2^N (\max(D, 2) + 1)^{2 N} \sum_{r = 0}^N \binom{m + 1}{r}$. -/
theorem card_poly_signPatterns_le {N m D : ℕ} (hN : 1 ≤ N)
    (p : Fin m → MvPolynomial (Fin N) ℝ) (hdeg : ∀ i, (p i).totalDegree ≤ D) :
    Set.ncard {σ : Fin m → Bool |
        ∃ x : Fin N → ℝ, ∀ i, σ i = decide (MvPolynomial.eval x (p i) ≤ 0)} ≤
      2 ^ N * (max D 2 + 1) ^ (2 * N) * ∑ r ∈ Finset.range (N + 1), (m + 1).choose r := by
  classical
  let Sset : Set (Fin m → Bool) :=
    {σ : Fin m → Bool | ∃ x : Fin N → ℝ, ∀ i, σ i = decide (MvPolynomial.eval x (p i) ≤ 0)}
  let Sfin : Finset (Fin m → Bool) := Sset.toFinset
  have hncard_eq : Sset.ncard = Sfin.card := by
    rw [← Set.ncard_coe_finset Sfin]
    congr 1
    ext σ
    simp [Sfin]
  rw [hncard_eq]
  by_cases hSe : Sfin = ∅
  · simp [hSe]
  -- Step 1: Pick one witness `x_σ` per realized pattern `σ ∈ Sfin`.
  have hwit : ∀ σ ∈ Sfin, ∃ x : Fin N → ℝ, ∀ i, σ i = decide (MvPolynomial.eval x (p i) ≤ 0) :=
    fun σ hσ ↦ Set.mem_toFinset.mp hσ
  choose xWit hxWit using hwit
  let posPairs : Finset (Sfin × Fin m) :=
    Finset.univ.filter fun u ↦ 0 < MvPolynomial.eval (xWit u.1.1 u.1.2) (p u.2)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ σ (hσ : σ ∈ Sfin) (i : Fin m), 0 < MvPolynomial.eval (xWit σ hσ) (p i) →
        δ < MvPolynomial.eval (xWit σ hσ) (p i) := by
    by_cases hne : posPairs.Nonempty
    · let mv := posPairs.inf' hne fun u ↦ MvPolynomial.eval (xWit u.1.1 u.1.2) (p u.2)
      have hmv_pos : 0 < mv := by
        rw [Finset.lt_inf'_iff]
        intro u hu
        exact (Finset.mem_filter.mp hu).2
      refine ⟨mv / 2, by positivity, fun σ hσ i hpos ↦ ?_⟩
      have hle : mv ≤ MvPolynomial.eval (xWit σ hσ) (p i) :=
        Finset.inf'_le (s := posPairs) (b := (⟨σ, hσ⟩, i))
          (fun u : Sfin × Fin m ↦ MvPolynomial.eval (xWit u.1.1 u.1.2) (p u.2))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun σ hσ i hpos ↦ ?_⟩
      exact False.elim (hne ⟨(⟨σ, hσ⟩, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩)
  let R2 : ℝ := (∑ σ : Sfin, ∑ j : Fin N, (xWit σ.1 σ.2 j) ^ 2) + 1
  have hR2_pos : 0 < R2 := by
    have hnn : 0 ≤ ∑ σ : Sfin, ∑ j : Fin N, (xWit σ.1 σ.2 j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [R2]; linarith
  have hwit_in_ball : ∀ σ (hσ : σ ∈ Sfin), ∑ j : Fin N, (xWit σ hσ j) ^ 2 < R2 := fun σ hσ ↦ by
    have hle : ∑ j : Fin N, (xWit σ hσ j) ^ 2 ≤
        ∑ τ : Sfin, ∑ j : Fin N, (xWit τ.1 τ.2 j) ^ 2 :=
      Finset.single_le_sum (f := fun τ : Sfin ↦ ∑ j : Fin N, (xWit τ.1 τ.2 j) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ⟨σ, hσ⟩)
    dsimp only [R2]; linarith
  let q₀ : MvPolynomial (Fin N) ℝ := (∑ j : Fin N, (MvPolynomial.X j) ^ 2) - MvPolynomial.C R2
  let Q : Fin (m + 1) → MvPolynomial (Fin N) ℝ :=
    Fin.cases q₀ (fun i ↦ p i - MvPolynomial.C δ)
  let D' : ℕ := max D 2
  have hD'_ge2 : 2 ≤ D' := le_max_right D 2
  have hQ_deg : ∀ i : Fin (m + 1), (Q i).totalDegree ≤ D' := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · dsimp only [Q, Fin.cases_zero, q₀]
      refine le_trans (totalDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans (totalDegree_sum_le _ _) (Finset.sup_le fun k _ ↦ ?_)
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero,
          Finsupp.sum_single_index rfl]
        exact hD'_ge2
      · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
    · dsimp only [Q, Fin.cases_succ]
      refine le_trans (totalDegree_sub_le _ _) (max_le ?_ ?_)
      · exact (hdeg j).trans (le_max_left D 2)
      · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
  have hQ_strict : ∀ σ (hσ : σ ∈ Sfin),
      MvPolynomial.eval (xWit σ hσ) (Q 0) < 0 ∧
      ∀ i : Fin m, (σ i = true → MvPolynomial.eval (xWit σ hσ) (Q i.succ) < 0) ∧
                   (σ i = false → 0 < MvPolynomial.eval (xWit σ hσ) (Q i.succ)) := by
    intro σ hσ
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [Q, Fin.cases_zero, q₀, map_sub, map_sum, map_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_C]
      linarith [hwit_in_ball σ hσ]
    · simp only [Q, Fin.cases_succ, map_sub, MvPolynomial.eval_C]
      have hsi := hxWit σ hσ i
      constructor
      · intro htrue
        rw [htrue] at hsi
        have hle : MvPolynomial.eval (xWit σ hσ) (p i) ≤ 0 := of_decide_eq_true hsi.symm
        linarith
      · intro hfalse
        rw [hfalse] at hsi
        have hgt : 0 < MvPolynomial.eval (xWit σ hσ) (p i) :=
          not_le.mp (of_decide_eq_false hsi.symm)
        linarith [hδ_lt σ hσ i hgt]
  have hη_ex : ∃ η : ℝ, 0 < η ∧ ∀ σ (hσ : σ ∈ Sfin) (i : Fin (m + 1)),
      η < |MvPolynomial.eval (xWit σ hσ) (Q i)| := by
    have hne_all : (Finset.univ : Finset (Sfin × Fin (m + 1))).Nonempty := by
      rcases Finset.nonempty_iff_ne_empty.mpr hSe with ⟨σ₀, hσ₀⟩
      exact ⟨(⟨σ₀, hσ₀⟩, 0), Finset.mem_univ _⟩
    let mv := (Finset.univ : Finset (Sfin × Fin (m + 1))).inf' hne_all
      fun u ↦ |MvPolynomial.eval (xWit u.1.1 u.1.2) (Q u.2)|
    have hmv_pos : 0 < mv := by
      rw [Finset.lt_inf'_iff]
      intro u _
      rw [abs_pos]
      refine Fin.cases ?_ (fun j ↦ ?_) u.2
      · exact (hQ_strict u.1.1 u.1.2).1.ne
      · cases h : u.1.1 j
        · exact ((hQ_strict u.1.1 u.1.2).2 j).2 h |>.ne'
        · exact ((hQ_strict u.1.1 u.1.2).2 j).1 h |>.ne
    refine ⟨mv / 2, by positivity, fun σ hσ i ↦ ?_⟩
    have hle : mv ≤ |MvPolynomial.eval (xWit σ hσ) (Q i)| :=
      Finset.inf'_le (s := (Finset.univ : Finset (Sfin × Fin (m + 1))))
        (b := ((⟨σ, hσ⟩ : Sfin), i))
        (fun u : Sfin × Fin (m + 1) ↦ |MvPolynomial.eval (xWit u.1.1 u.1.2) (Q u.2)|)
        (Finset.mem_univ ((⟨σ, hσ⟩ : Sfin), i))
    linarith
  rcases hη_ex with ⟨η, hη_pos, hη_lt⟩
  -- Step 2: Apply Sard's theorem (`TauCeti`) to every subset `I ⊆ Fin (m + 1)` simultaneously.
  have _ : Measure.IsAddHaarMeasure (volume : Measure ((Fin N → ℝ) × (Fin (m + 1) → ℝ))) := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hSard_Q : ∀ I : Finset (Fin (m + 1)),
      ∀ᵐ q : (Fin N → ℝ) × (Fin (m + 1) → ℝ) ∂volume, ∀ x : Fin N → ℝ,
        (∀ i : I, MvPolynomial.eval x (Q i.1) = q.2 i.1) →
        Function.Surjective
          (fderiv ℝ (fun y : Fin N → ℝ ↦ fun i : I ↦ MvPolynomial.eval y (Q i.1)) x) := by
    intro I
    let G : (Fin N → ℝ) × (Fin N → ℝ) × ({j : Fin (m + 1) // j ∉ I} → ℝ) →
        (Fin N → ℝ) × (Fin (m + 1) → ℝ) :=
      fun u ↦ (u.1, fun j : Fin (m + 1) ↦
        if hj : j ∈ I then MvPolynomial.eval u.2.1 (Q j) else u.2.2 ⟨j, hj⟩)
    have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G := by
      refine contDiff_fst.prodMk (contDiff_pi.mpr fun j ↦ ?_)
      by_cases hj : j ∈ I
      · simp only [dite_eq_left hj]
        exact (contDiff_eval_single (Q j)).comp (contDiff_fst.comp contDiff_snd)
      · simp only [dite_eq_right hj]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {j : Fin (m + 1) // j ∉ I} ↦ ℝ)
          (⟨j, hj⟩ : {j : Fin (m + 1) // j ∉ I})).contDiff.comp (contDiff_snd.comp contDiff_snd)
    have hae := hG_smooth.ae_forall_surjective_fderiv
      (ν := (volume : Measure ((Fin N → ℝ) × (Fin (m + 1) → ℝ)))) (by simp)
    filter_upwards [hae] with q hq x hx
    let u0 : (Fin N → ℝ) × (Fin N → ℝ) × ({j : Fin (m + 1) // j ∉ I} → ℝ) :=
      (q.1, x, fun j ↦ q.2 j.1)
    have hGu0 : G u0 = q := by
      ext j
      · rfl
      · dsimp only [G, u0]
        split_ifs with hj
        · exact hx ⟨j, hj⟩
        · rfl
    have hsurjG := hq u0 hGu0
    let projI : ((Fin N → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ] (I → ℝ) :=
      (ContinuousLinearMap.pi fun i : I ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) i.1).comp
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (m + 1) → ℝ))
    have hcomp : projI ∘ G = (fun y : Fin N → ℝ ↦ fun i : I ↦ MvPolynomial.eval y (Q i.1)) ∘
        (fun u : (Fin N → ℝ) × (Fin N → ℝ) × ({j : Fin (m + 1) // j ∉ I} → ℝ) ↦ u.2.1) := by
      ext u i
      change (if hj : i.1 ∈ I then MvPolynomial.eval u.2.1 (Q i.1) else u.2.2 ⟨i.1, hj⟩) = _
      rw [dite_eq_left i.2]
      rfl
    have hfd : projI.comp (fderiv ℝ G u0) =
        (fderiv ℝ (fun y : Fin N → ℝ ↦ fun i : I ↦ MvPolynomial.eval y (Q i.1)) x).comp
          ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) _).comp
            (ContinuousLinearMap.snd ℝ (Fin N → ℝ) _)) := by
      have h1 : HasFDerivAt (projI ∘ G) (projI.comp (fderiv ℝ G u0)) u0 :=
        projI.hasFDerivAt.comp u0 ((hG_smooth.differentiable (by simp) u0).hasFDerivAt)
      have h2 : HasFDerivAt
          ((fun y : Fin N → ℝ ↦ fun i : I ↦ MvPolynomial.eval y (Q i.1)) ∘
            (fun u : (Fin N → ℝ) × (Fin N → ℝ) × ({j : Fin (m + 1) // j ∉ I} → ℝ) ↦ u.2.1))
          ((fderiv ℝ (fun y : Fin N → ℝ ↦ fun i : I ↦ MvPolynomial.eval y (Q i.1)) x).comp
            ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) _).comp
              (ContinuousLinearMap.snd ℝ (Fin N → ℝ) _))) u0 :=
        ((contDiff_eval_family fun i : I ↦ Q i.1).differentiable (by simp) x).hasFDerivAt.comp u0
          (hasFDerivAt_fst.comp u0 hasFDerivAt_snd)
      rw [hcomp] at h1
      exact h1.unique h2
    intro w
    let q' : (Fin N → ℝ) × (Fin (m + 1) → ℝ) := (0, fun j ↦ if hj : j ∈ I then w ⟨j, hj⟩ else 0)
    obtain ⟨du, hdu⟩ := hsurjG q'
    refine ⟨du.2.1, ?_⟩
    have h1 := congrArg (fun f ↦ f du) hfd
    change projI ((fderiv ℝ G u0) du) =
      (fderiv ℝ (fun y : Fin N → ℝ ↦ fun i : I ↦ MvPolynomial.eval y (Q i.1)) x) du.2.1 at h1
    rw [← h1, hdu]
    ext i
    change (if hj : i.1 ∈ I then w ⟨i.1, hj⟩ else 0) = w i
    rw [dite_eq_left i.2]
  let lagMap (I : Finset (Fin (m + 1))) :
      (Fin N → ℝ) × (I → ℝ) → (Fin N → ℝ) × (I → ℝ) :=
    fun u ↦ (fun j : Fin N ↦ ∑ i : I, u.2 i * MvPolynomial.eval u.1 (MvPolynomial.pderiv j (Q i.1)),
             fun i : I ↦ MvPolynomial.eval u.1 (Q i.1))
  have hSard_Lag : ∀ I : Finset (Fin (m + 1)),
      ∀ᵐ q : (Fin N → ℝ) × (Fin (m + 1) → ℝ) ∂volume, ∀ u : (Fin N → ℝ) × (I → ℝ),
        lagMap I u = (q.1, fun i : I ↦ q.2 i.1) →
        Function.Surjective (fderiv ℝ (lagMap I) u) := by
    intro I
    let H : ((Fin N → ℝ) × (I → ℝ)) × ({j : Fin (m + 1) // j ∉ I} → ℝ) →
        (Fin N → ℝ) × (Fin (m + 1) → ℝ) :=
      fun z ↦ ((lagMap I z.1).1,
        fun j : Fin (m + 1) ↦ if hj : j ∈ I then (lagMap I z.1).2 ⟨j, hj⟩ else z.2 ⟨j, hj⟩)
    have hlag_smooth : ContDiff ℝ (⊤ : ℕ∞) (lagMap I) := by
      refine (contDiff_pi.mpr fun j ↦ ?_).prodMk
        ((contDiff_eval_family fun i : I ↦ Q i.1).comp contDiff_fst)
      refine ContDiff.sum fun i _ ↦ ?_
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i).contDiff.comp
        contDiff_snd).mul
        ((contDiff_eval_single (MvPolynomial.pderiv j (Q i.1))).comp contDiff_fst)
    have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) H := by
      refine (contDiff_fst.comp (hlag_smooth.comp contDiff_fst)).prodMk (contDiff_pi.mpr fun j ↦ ?_)
      by_cases hj : j ∈ I
      · simp only [dite_eq_left hj]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) (⟨j, hj⟩ : I)).contDiff.comp
          (contDiff_snd.comp (hlag_smooth.comp contDiff_fst))
      · simp only [dite_eq_right hj]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {j : Fin (m + 1) // j ∉ I} ↦ ℝ)
          (⟨j, hj⟩ : {j : Fin (m + 1) // j ∉ I})).contDiff.comp contDiff_snd
    have hae := hH_smooth.ae_forall_surjective_fderiv
      (ν := (volume : Measure ((Fin N → ℝ) × (Fin (m + 1) → ℝ)))) (by simp)
    filter_upwards [hae] with q hq u hu
    let z0 : ((Fin N → ℝ) × (I → ℝ)) × ({j : Fin (m + 1) // j ∉ I} → ℝ) :=
      (u, fun j ↦ q.2 j.1)
    have hHz0 : H z0 = q := by
      ext j
      · exact congrFun (congrArg Prod.fst hu) j
      · dsimp only [H, z0]
        split_ifs with hj
        · exact congrFun (congrArg Prod.snd hu) ⟨j, hj⟩
        · rfl
    have hsurjH := hq z0 hHz0
    let projL : ((Fin N → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ] ((Fin N → ℝ) × (I → ℝ)) :=
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin (m + 1) → ℝ)).prod
        ((ContinuousLinearMap.pi fun i : I ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) i.1).comp
          (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (m + 1) → ℝ)))
    have hcomp : projL ∘ H = lagMap I ∘ Prod.fst := by
      ext z j
      · rfl
      · change (if hj : j.1 ∈ I then (lagMap I z.1).2 ⟨j.1, hj⟩ else z.2 ⟨j.1, hj⟩) = _
        rw [dite_eq_left j.2]
        rfl
    have hfd : projL.comp (fderiv ℝ H z0) =
        (fderiv ℝ (lagMap I) u).comp (ContinuousLinearMap.fst ℝ _ _) := by
      have h1 : HasFDerivAt (projL ∘ H) (projL.comp (fderiv ℝ H z0)) z0 :=
        projL.hasFDerivAt.comp z0 ((hH_smooth.differentiable (by simp) z0).hasFDerivAt)
      have h2 : HasFDerivAt (lagMap I ∘ Prod.fst)
          ((fderiv ℝ (lagMap I) u).comp (ContinuousLinearMap.fst ℝ _ _)) z0 :=
        (hlag_smooth.differentiable (by simp) u).hasFDerivAt.comp z0 hasFDerivAt_fst
      rw [hcomp] at h1
      exact h1.unique h2
    intro w
    let q' : (Fin N → ℝ) × (Fin (m + 1) → ℝ) :=
      (w.1, fun j ↦ if hj : j ∈ I then w.2 ⟨j, hj⟩ else 0)
    obtain ⟨dz, hdz⟩ := hsurjH q'
    refine ⟨dz.1, ?_⟩
    have h1 := congrArg (fun f ↦ f dz) hfd
    change projL ((fderiv ℝ H z0) dz) = (fderiv ℝ (lagMap I) u) dz.1 at h1
    rw [← h1, hdz]
    ext j
    · rfl
    · change (if hj : j.1 ∈ I then w.2 ⟨j.1, hj⟩ else 0) = w.2 j
      rw [dite_eq_left j.2]
  have hSard_all : ∀ᵐ q : (Fin N → ℝ) × (Fin (m + 1) → ℝ) ∂volume,
      (∀ I : Finset (Fin (m + 1)), ∀ x : Fin N → ℝ,
        (∀ i : I, MvPolynomial.eval x (Q i.1) = q.2 i.1) →
        Function.Surjective
          (fderiv ℝ (fun y : Fin N → ℝ ↦ fun i : I ↦ MvPolynomial.eval y (Q i.1)) x)) ∧
      (∀ I : Finset (Fin (m + 1)), ∀ u : (Fin N → ℝ) × (I → ℝ),
        lagMap I u = (q.1, fun i : I ↦ q.2 i.1) →
        Function.Surjective (fderiv ℝ (lagMap I) u)) :=
    (ae_all_iff.mpr hSard_Q).and (ae_all_iff.mpr hSard_Lag)
  let e₀ : Fin N → ℝ := Pi.single ⟨0, hN⟩ (1 : ℝ)
  let Bgood : Set ((Fin N → ℝ) × (Fin (m + 1) → ℝ)) :=
    Metric.ball e₀ (1 / 2) ×ˢ Metric.ball (0 : Fin (m + 1) → ℝ) η
  have hBgood_open : IsOpen Bgood := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hBgood_ne : Bgood.Nonempty :=
    ⟨(e₀, 0), Metric.mem_ball_self (by norm_num), Metric.mem_ball_self hη_pos⟩
  have hBgood_pos : 0 < (volume : Measure ((Fin N → ℝ) × (Fin (m + 1) → ℝ))) Bgood :=
    hBgood_open.measure_pos volume hBgood_ne
  obtain ⟨⟨v, ε⟩, hve_box, hregQ, hregLag⟩ : ∃ q ∈ Bgood,
      (∀ I : Finset (Fin (m + 1)), ∀ x : Fin N → ℝ,
        (∀ i : I, MvPolynomial.eval x (Q i.1) = q.2 i.1) →
        Function.Surjective
          (fderiv ℝ (fun y : Fin N → ℝ ↦ fun i : I ↦ MvPolynomial.eval y (Q i.1)) x)) ∧
      (∀ I : Finset (Fin (m + 1)), ∀ u : (Fin N → ℝ) × (I → ℝ),
        lagMap I u = (q.1, fun i : I ↦ q.2 i.1) →
        Function.Surjective (fderiv ℝ (lagMap I) u)) := by
    by_contra hnone
    push Not at hnone
    have hsub : Bgood ⊆ {q : (Fin N → ℝ) × (Fin (m + 1) → ℝ) | ¬ ((∀ I : Finset (Fin (m + 1)),
        ∀ x : Fin N → ℝ, (∀ i : I, MvPolynomial.eval x (Q i.1) = q.2 i.1) →
        Function.Surjective
          (fderiv ℝ (fun y : Fin N → ℝ ↦ fun i : I ↦ MvPolynomial.eval y (Q i.1)) x)) ∧
      (∀ I : Finset (Fin (m + 1)), ∀ u : (Fin N → ℝ) × (I → ℝ),
        lagMap I u = (q.1, fun i : I ↦ q.2 i.1) →
        Function.Surjective (fderiv ℝ (lagMap I) u)))} := by
      intro q hq ⟨h1, h2⟩
      rcases hnone q hq h1 with ⟨I, u, hu, hns⟩
      exact hns (h2 I u hu)
    have hzero : (volume : Measure ((Fin N → ℝ) × (Fin (m + 1) → ℝ))) Bgood = 0 :=
      measure_mono_null hsub (ae_iff.mp hSard_all)
    exact hBgood_pos.ne' hzero
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 := Metric.mem_ball.mp hve_box.1
    rw [hv0, dist_zero_left] at h1
    have hnorm_e0 : ‖e₀‖ = 1 := by
      rw [Pi.norm_def]
      have hmax : Finset.univ.sup (fun i : Fin N ↦ ‖e₀ i‖₊) = 1 := by
        apply le_antisymm
        · refine Finset.sup_le fun i _ ↦ ?_
          dsimp only [e₀]; rw [Pi.single_apply]; split_ifs <;> simp
        · exact le_trans (by simp [e₀])
            (Finset.le_sup (f := fun i : Fin N ↦ ‖e₀ i‖₊) (Finset.mem_univ ⟨0, hN⟩))
      rw [hmax]; norm_num
    rw [hnorm_e0] at h1
    norm_num at h1
  have hε_lt : ∀ i : Fin (m + 1), |ε i| < η := fun i ↦ by
    have h1 := (dist_pi_lt_iff hη_pos).mp (Metric.mem_ball.mp hve_box.2) i
    simpa [Real.dist_eq] using h1
  -- Step 3: Maximize `⟨v, ·⟩` on `closure (connectedComponentIn Ω x_σ)` for each `σ ∈ Sfin`.
  let Ω : Set (Fin N → ℝ) := {x : Fin N → ℝ | ∀ i : Fin (m + 1), MvPolynomial.eval x (Q i) ≠ ε i}
  have hΩ_open : IsOpen Ω := by
    have : Ω = ⋂ i : Fin (m + 1), {x : Fin N → ℝ | MvPolynomial.eval x (Q i) ≠ ε i} := by
      ext x; simp [Ω]
    rw [this]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_ne.preimage ((contDiff_eval_single (Q i)).continuous)
  have hwit_signs : ∀ σ (hσ : σ ∈ Sfin),
      MvPolynomial.eval (xWit σ hσ) (Q 0) < ε 0 ∧
      ∀ i : Fin m, (σ i = true → MvPolynomial.eval (xWit σ hσ) (Q i.succ) < ε i.succ) ∧
                   (σ i = false → ε i.succ < MvPolynomial.eval (xWit σ hσ) (Q i.succ)) := by
    intro σ hσ
    have h0 := hη_lt σ hσ 0
    have hε0 := abs_lt.mp (hε_lt 0)
    refine ⟨?_, fun i ↦ ?_⟩
    · have hlt0 := (hQ_strict σ hσ).1
      rw [abs_of_neg hlt0] at h0
      linarith
    · have hi := hη_lt σ hσ i.succ
      have hεi := abs_lt.mp (hε_lt i.succ)
      constructor
      · intro htrue
        have hlt := ((hQ_strict σ hσ).2 i).1 htrue
        rw [abs_of_neg hlt] at hi
        linarith
      · intro hfalse
        have hgt := ((hQ_strict σ hσ).2 i).2 hfalse
        rw [abs_of_pos hgt] at hi
        linarith
  have hwit_mem_Ω : ∀ σ (hσ : σ ∈ Sfin), xWit σ hσ ∈ Ω := fun σ hσ i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (hwit_signs σ hσ).1.ne
    · cases h : σ j
      · exact ((hwit_signs σ hσ).2 j).2 h |>.ne'
      · exact ((hwit_signs σ hσ).2 j).1 h |>.ne
  have hsign_const : ∀ (x y : Fin N → ℝ), y ∈ connectedComponentIn Ω x →
      ∀ i : Fin (m + 1), (MvPolynomial.eval x (Q i) < ε i ↔ MvPolynomial.eval y (Q i) < ε i) := by
    intro x y hy i
    have hxΩ : x ∈ Ω := (connectedComponentIn_nonempty_iff).mp ⟨y, hy⟩
    let f_i : (Fin N → ℝ) → ℝ := fun z ↦ MvPolynomial.eval z (Q i) - ε i
    have hf_cont : Continuous f_i := (contDiff_eval_single (Q i)).continuous.sub continuous_const
    have hconn : IsPreconnected (f_i '' connectedComponentIn Ω x) :=
      isPreconnected_connectedComponentIn.image f_i hf_cont.continuousOn
    have hne0 : ∀ z ∈ connectedComponentIn Ω x, f_i z ≠ 0 := fun z hz ↦
      sub_ne_zero.mpr (connectedComponentIn_subset Ω x hz i)
    have hxmem : x ∈ connectedComponentIn Ω x := mem_connectedComponentIn hxΩ
    constructor <;> intro hlt
    · by_contra hge
      have hgt : 0 < f_i y := lt_of_le_of_ne (sub_nonneg.mpr (not_lt.mp hge)) (hne0 y hy).symm
      have h0mem : (0 : ℝ) ∈ f_i '' connectedComponentIn Ω x :=
        hconn.Icc_subset ⟨x, hxmem, rfl⟩ ⟨y, hy, rfl⟩
          ⟨by linarith [show f_i x < 0 by linarith], hgt.le⟩
      rcases h0mem with ⟨z, hz, hfz⟩
      exact hne0 z hz hfz
    · by_contra hge
      have hgt : 0 < f_i x := lt_of_le_of_ne (sub_nonneg.mpr (not_lt.mp hge)) (hne0 x hxmem).symm
      have h0mem : (0 : ℝ) ∈ f_i '' connectedComponentIn Ω x :=
        hconn.Icc_subset ⟨y, hy, rfl⟩ ⟨x, hxmem, rfl⟩
          ⟨by linarith [show f_i y < 0 by linarith], hgt.le⟩
      rcases h0mem with ⟨z, hz, hfz⟩
      exact hne0 z hz hfz
  have hmax_ex : ∀ σ (hσ : σ ∈ Sfin),
      ∃ xStar ∈ closure (connectedComponentIn Ω (xWit σ hσ)),
        ∀ x ∈ closure (connectedComponentIn Ω (xWit σ hσ)),
          ∑ j : Fin N, v j * x j ≤ ∑ j : Fin N, v j * xStar j := by
    intro σ hσ
    let U := connectedComponentIn Ω (xWit σ hσ)
    have hU_sub_ball : U ⊆ Metric.closedBall (0 : Fin N → ℝ) (Real.sqrt (R2 + |ε 0|) + 1) := by
      intro y hy
      have hy0 : MvPolynomial.eval y (Q 0) < ε 0 :=
        (hsign_const (xWit σ hσ) y hy 0).mp (hwit_signs σ hσ).1
      simp only [Q, Fin.cases_zero, q₀, map_sub, map_sum, map_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_C] at hy0
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      have hj_sq : (y j) ^ 2 ≤ ∑ k : Fin N, (y k) ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin N ↦ (y k) ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ j)
      have hsum_le : ∑ k : Fin N, (y k) ^ 2 ≤ R2 + |ε 0| := by linarith [le_abs_self (ε 0)]
      have hsq_le : |y j| ^ 2 ≤ (Real.sqrt (R2 + |ε 0|)) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by linarith [abs_nonneg (ε 0)])]
        linarith
      have habs_le : |y j| ≤ Real.sqrt (R2 + |ε 0|) := by
        nlinarith [abs_nonneg (y j), Real.sqrt_nonneg (R2 + |ε 0|)]
      rw [Real.norm_eq_abs]
      linarith
    have hcl_compact : IsCompact (closure U) :=
      (isCompact_closedBall (0 : Fin N → ℝ) _).of_isClosed_subset isClosed_closure
        (closure_minimal hU_sub_ball Metric.isClosed_closedBall)
    have hcl_ne : (closure U).Nonempty :=
      ⟨xWit σ hσ, subset_closure (mem_connectedComponentIn (hwit_mem_Ω σ hσ))⟩
    have hlin_cont : Continuous fun x : Fin N → ℝ ↦ ∑ j : Fin N, v j * x j :=
      (ContDiff.sum fun j _ ↦ (contDiff_const (n := (⊤ : ℕ∞))).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).contDiff).continuous
    obtain ⟨xStar, hxStar_cl, hxStar_max⟩ :=
      hcl_compact.exists_isMaxOn hcl_ne hlin_cont.continuousOn
    exact ⟨xStar, hxStar_cl, fun x hx ↦ hxStar_max hx⟩
  choose xStar hxStar_cl hxStar_max using hmax_ex
  let activeI (σ : Sfin) : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun i : Fin (m + 1) ↦ MvPolynomial.eval (xStar σ.1 σ.2) (Q i) = ε i
  have hactive_card_le : ∀ σ : Sfin, (activeI σ).card ≤ N := fun σ ↦ by
    have hsurj := hregQ (activeI σ) (xStar σ.1 σ.2) fun i ↦ (Finset.mem_filter.mp i.2).2
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    simpa only [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] using hle
  -- Step 4: Bound regular solutions of `lagMap I = (v, ε|_I)` by `(D' + 1)^(N + |I|)`.
  let lagZeros (I : Finset (Fin (m + 1))) : Set ((Fin N → ℝ) × (I → ℝ)) :=
    {u | lagMap I u = (v, fun i : I ↦ ε i.1)}
  have hlagZeros_card : ∀ (I : Finset (Fin (m + 1))) (S : Finset ((Fin N → ℝ) × (I → ℝ))),
      (∀ u ∈ S, u ∈ lagZeros I) → S.card ≤ (D' + 1) ^ (N + I.card) := by
    intro I S hS
    let r := I.card
    let eI : I ≃ Fin r := (Fintype.equivFin I).trans (finCongr (Fintype.card_coe I))
    let eDom : Fin N ⊕ Fin r ≃ Fin (N + r) := finSumFinEquiv
    let eSpace : ((Fin N → ℝ) × (I → ℝ)) ≃L[ℝ] (Fin (N + r) → ℝ) :=
      { toFun := fun u k ↦ match eDom.symm k with
          | Sum.inl j => u.1 j
          | Sum.inr a => u.2 (eI.symm a)
        invFun := fun y ↦ (fun j ↦ y (eDom (Sum.inl j)), fun i ↦ y (eDom (Sum.inr (eI i))))
        map_add' := fun u₁ u₂ ↦ by
          ext k; dsimp only [Pi.add_apply]; cases eDom.symm k <;> rfl
        map_smul' := fun c u ↦ by
          ext k; dsimp only [Pi.smul_apply, RingHom.id_apply]; cases eDom.symm k <;> rfl
        left_inv := fun u ↦ by ext <;> simp
        right_inv := fun y ↦ by
          ext k
          dsimp only
          cases hk : eDom.symm k with
          | inl j =>
            have h1 : eDom (Sum.inl j) = k := by rw [← hk, eDom.apply_symm_apply]
            dsimp only
            rw [h1]
          | inr a =>
            have h1 : eDom (Sum.inr a) = k := by rw [← hk, eDom.apply_symm_apply]
            dsimp only
            rw [eI.apply_symm_apply, h1]
        continuous_toFun := continuous_pi fun k ↦ by
          cases eDom.symm k with
          | inl j => exact (continuous_apply j).comp continuous_fst
          | inr a => exact (continuous_apply (eI.symm a)).comp continuous_snd
        continuous_invFun :=
          (continuous_pi fun j ↦ continuous_apply _).prodMk
            (continuous_pi fun i ↦ continuous_apply _) }
    let liftX : MvPolynomial (Fin N) ℝ →ₐ[ℝ] MvPolynomial (Fin (N + r)) ℝ :=
      MvPolynomial.rename fun j : Fin N ↦ eDom (Sum.inl j)
    let sysP : Fin (N + r) → MvPolynomial (Fin (N + r)) ℝ := fun k ↦
      match eDom.symm k with
      | Sum.inl j =>
          (∑ a : Fin r, MvPolynomial.X (eDom (Sum.inr a)) *
            liftX (MvPolynomial.pderiv j (Q (eI.symm a).1))) - MvPolynomial.C (v j)
      | Sum.inr a =>
          liftX (Q (eI.symm a).1) - MvPolynomial.C (ε (eI.symm a).1)
    have hsysP_deg : ∀ k : Fin (N + r), (sysP k).totalDegree ≤ D' := by
      intro k
      dsimp only [sysP]
      cases eDom.symm k with
      | inl j =>
        refine le_trans (totalDegree_sub_le _ _) (max_le ?_ ?_)
        · refine le_trans (totalDegree_sum_le _ _) (Finset.sup_le fun a _ ↦ ?_)
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          have h1 :
              (MvPolynomial.X (eDom (Sum.inr a)) : MvPolynomial (Fin (N + r)) ℝ).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_X _).le
          have h2 : (liftX (MvPolynomial.pderiv j (Q (eI.symm a).1))).totalDegree ≤ D' - 1 := by
            refine le_trans (MvPolynomial.totalDegree_rename_le _ _) ?_
            exact (totalDegree_pderiv_le j _).trans (Nat.sub_le_sub_right (hQ_deg _) 1)
          omega
        · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
      | inr a =>
        refine le_trans (totalDegree_sub_le _ _) (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_rename_le _ _).trans (hQ_deg _)
        · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
    have hsysP_eval : ∀ y : Fin (N + r) → ℝ,
        (fun k ↦ MvPolynomial.eval y (sysP k)) =
          eSpace (lagMap I (eSpace.symm y) - (v, fun i : I ↦ ε i.1)) := by
      intro y
      have hsymm_y : eSpace.symm y =
          (fun j ↦ y (eDom (Sum.inl j)), fun i ↦ y (eDom (Sum.inr (eI i)))) := rfl
      ext k
      rw [hsymm_y]
      dsimp only [sysP, eSpace, LinearEquiv.coe_mk, ContinuousLinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk]
      cases hk : eDom.symm k with
      | inl j =>
        simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
          liftX, MvPolynomial.eval_rename, Prod.fst_sub, Pi.sub_apply, lagMap]
        congr 1
        rw [← Equiv.sum_comp eI.symm]
        simp
        rfl
      | inr a =>
        simp only [map_sub, MvPolynomial.eval_C, liftX, MvPolynomial.eval_rename,
          Prod.snd_sub, Pi.sub_apply, lagMap]
        rfl
    let Z : Finset (Fin (N + r) → ℝ) := S.image eSpace
    have hZ_card : Z.card = S.card := Finset.card_image_of_injective S eSpace.injective
    rw [← hZ_card]
    refine card_regular_commonZeros_le sysP hsysP_deg Z ?_ ?_
    · intro y hy k
      rcases Finset.mem_image.mp hy with ⟨u, huS, rfl⟩
      have heval := congrFun (hsysP_eval (eSpace u)) k
      rw [eSpace.symm_apply_apply, hS u huS, sub_self, map_zero] at heval
      exact heval
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨u, huS, rfl⟩
      have hreg_u := hregLag I u (hS u huS)
      have hfd_eq :
          fderiv ℝ (fun z : Fin (N + r) → ℝ ↦ fun k ↦ MvPolynomial.eval z (sysP k)) (eSpace u) =
          eSpace.toContinuousLinearMap.comp
            ((fderiv ℝ (lagMap I) u).comp eSpace.symm.toContinuousLinearMap) := by
        have hfun : (fun z : Fin (N + r) → ℝ ↦ fun k ↦ MvPolynomial.eval z (sysP k)) =
            fun z ↦ eSpace (lagMap I (eSpace.symm z) - (v, fun i : I ↦ ε i.1)) :=
          funext hsysP_eval
        rw [hfun]
        have hlag_sm : ContDiff ℝ (⊤ : ℕ∞) (lagMap I) := by
          refine (contDiff_pi.mpr fun j ↦ ?_).prodMk
            ((contDiff_eval_family fun i : I ↦ Q i.1).comp contDiff_fst)
          refine ContDiff.sum fun i _ ↦ ?_
          exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i).contDiff.comp
            contDiff_snd).mul
            ((contDiff_eval_single (MvPolynomial.pderiv j (Q i.1))).comp contDiff_fst)
        have h1 : HasFDerivAt
            (fun z ↦ eSpace (lagMap I (eSpace.symm z) - (v, fun i : I ↦ ε i.1)))
            (eSpace.toContinuousLinearMap.comp
              ((fderiv ℝ (lagMap I) u).comp eSpace.symm.toContinuousLinearMap))
            (eSpace u) := by
          have hsub : HasFDerivAt (fun w ↦ lagMap I w - (v, fun i : I ↦ ε i.1))
              (fderiv ℝ (lagMap I) u) u :=
            (hlag_sm.differentiable (by simp) u).hasFDerivAt.sub_const _
          have hsymm : HasFDerivAt eSpace.symm eSpace.symm.toContinuousLinearMap (eSpace u) :=
            eSpace.symm.toContinuousLinearMap.hasFDerivAt
          have hsub' : HasFDerivAt (fun w ↦ lagMap I w - (v, fun i : I ↦ ε i.1))
              (fderiv ℝ (lagMap I) u) (eSpace.symm (eSpace u)) := by
            simpa [eSpace.symm_apply_apply] using hsub
          have hcomp1 := hsub'.comp (eSpace u) hsymm
          exact eSpace.toContinuousLinearMap.hasFDerivAt.comp (eSpace u) hcomp1
        exact h1.fderiv
      rw [hfd_eq]
      exact eSpace.surjective.comp (hreg_u.comp eSpace.symm.surjective)
  -- Step 5: Obtain Lagrange multipliers and injectively assign each `σ` to `(activeI σ, u, τ)`.
  have hlag_ex : ∀ σ : Sfin,
      ∃ lam : activeI σ → ℝ, lagMap (activeI σ) (xStar σ.1 σ.2, lam) =
        (v, fun i : activeI σ ↦ ε i.1) := by
    intro σ
    let I := activeI σ
    let gI : (Fin N → ℝ) → (I → ℝ) := fun x i ↦ MvPolynomial.eval x (Q i.1) - ε i.1
    have hgI_smooth : ContDiff ℝ (⊤ : ℕ∞) gI :=
      (contDiff_eval_family fun i : I ↦ Q i.1).sub contDiff_const
    have hgI_zero : gI (xStar σ.1 σ.2) = 0 := by
      ext i; exact sub_eq_zero.mpr (Finset.mem_filter.mp i.2).2
    have hgI_fderiv : fderiv ℝ gI (xStar σ.1 σ.2) =
        fderiv ℝ (fun y : Fin N → ℝ ↦ fun i : I ↦ MvPolynomial.eval y (Q i.1))
          (xStar σ.1 σ.2) :=
      (((contDiff_eval_family fun i : I ↦ Q i.1).differentiable (by simp) _).hasFDerivAt.sub_const
        _).fderiv
    have hsurjI : Function.Surjective (fderiv ℝ gI (xStar σ.1 σ.2)) := by
      rw [hgI_fderiv]
      exact hregQ I (xStar σ.1 σ.2) fun i ↦ (Finset.mem_filter.mp i.2).2
    have hΩ_near : ∃ W : Set (Fin N → ℝ), IsOpen W ∧ xStar σ.1 σ.2 ∈ W ∧
        W ∩ {x | ∀ i : I, gI x i ≠ 0} ⊆ Ω := by
      let W := ⋂ j ∈ (Finset.univ \ I), {x : Fin N → ℝ | MvPolynomial.eval x (Q j) ≠ ε j}
      refine ⟨W, isOpen_biInter_finset fun j _ ↦
          isOpen_ne.preimage (contDiff_eval_single (Q j)).continuous, ?_, ?_⟩
      · simp only [W, Set.mem_iInter, Set.mem_ofPred_eq]
        intro j hj heq
        exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
      · rintro x ⟨hxW, hxg⟩ j
        by_cases hj : j ∈ I
        · exact sub_ne_zero.mp (hxg ⟨j, hj⟩)
        · exact Set.mem_iInter₂.mp hxW j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
    have hΩ_sub : ∀ x ∈ Ω, ∀ i : I, gI x i ≠ 0 := fun x hx i ↦ sub_ne_zero.mpr (hx i.1)
    have hloc := (local_orthants_and_lagrange hgI_smooth hgI_zero hsurjI hΩ_sub hΩ_near).2
    obtain ⟨lam, hlam⟩ := hloc (connectedComponentIn Ω (xWit σ.1 σ.2))
      ⟨xWit σ.1 σ.2, hwit_mem_Ω σ.1 σ.2, rfl⟩ (hxStar_cl σ.1 σ.2) v (hxStar_max σ.1 σ.2)
    refine ⟨lam, Prod.ext ?_ ?_⟩
    · ext j
      have hstep := hlam (Pi.single j (1 : ℝ))
      have hfd_apply : ∀ i : I, fderiv ℝ gI (xStar σ.1 σ.2) (Pi.single j 1) i =
          MvPolynomial.eval (xStar σ.1 σ.2) (MvPolynomial.pderiv j (Q i.1)) := fun i ↦ by
        rw [hgI_fderiv,
          (TauCeti.hasFDerivAt_eval_family (fun i : I ↦ Q i.1) (xStar σ.1 σ.2)).fderiv]
        simp [ContinuousLinearMap.pi_apply, Pi.single_apply]
      simp_rw [hfd_apply] at hstep
      have hrhs : ∑ k : Fin N, v k * (Pi.single (M := fun _ : Fin N ↦ ℝ) j (1 : ℝ) k) = v j := by
        simp [Pi.single_apply]
      rw [hrhs] at hstep
      exact hstep
    · ext i; exact (Finset.mem_filter.mp i.2).2
  choose lam hlam using hlag_ex
  have hfiber_card : ∀ I : Finset (Fin (m + 1)),
      (Finset.univ.filter fun σ : Sfin ↦ activeI σ = I).card ≤
        2 ^ I.card * (D' + 1) ^ (N + I.card) := by
    intro I
    let fib : Finset Sfin := Finset.univ.filter fun σ : Sfin ↦ activeI σ = I
    let uOf (σ : Sfin) : (Fin N → ℝ) × (I → ℝ) :=
      (xStar σ.1 σ.2, fun i : I ↦ if hi : i.1 ∈ activeI σ then lam σ ⟨i.1, hi⟩ else 0)
    let τOf (σ : Sfin) : I → Bool :=
      fun i : I ↦ decide (MvPolynomial.eval (xWit σ.1 σ.2) (Q i.1) < ε i.1)
    let zerosI : Finset ((Fin N → ℝ) × (I → ℝ)) := fib.image uOf
    have hzerosI_sub : ∀ u ∈ zerosI, u ∈ lagZeros I := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨σ, hσ, rfl⟩
      have hIeq : activeI σ = I := (Finset.mem_filter.mp hσ).2
      have hlamσ := hlam σ
      subst hIeq
      have hu_eq : uOf σ = (xStar σ.1 σ.2, lam σ) := by
        ext j
        · rfl
        · dsimp only [uOf]; simp [j.2]
      rw [hu_eq]
      exact hlamσ
    have hzerosI_card : zerosI.card ≤ (D' + 1) ^ (N + I.card) :=
      hlagZeros_card I zerosI hzerosI_sub
    let φ (σ : Sfin) : ((Fin N → ℝ) × (I → ℝ)) × (I → Bool) := (uOf σ, τOf σ)
    have hφ_maps : ∀ σ ∈ fib, φ σ ∈ zerosI ×ˢ (Finset.univ : Finset (I → Bool)) := fun σ hσ ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem uOf hσ, Finset.mem_univ _⟩
    have hφ_inj : Set.InjOn φ (fib : Set Sfin) := by
      intro σ₁ hσ₁ σ₂ hσ₂ hφeq
      have hI1 : activeI σ₁ = I := (Finset.mem_filter.mp hσ₁).2
      have hx0_eq : xStar σ₁.1 σ₁.2 = xStar σ₂.1 σ₂.2 := congrArg (fun z ↦ z.1.1) hφeq
      have hτ_eq : τOf σ₁ = τOf σ₂ := congrArg Prod.snd hφeq
      let x₀ := xStar σ₁.1 σ₁.2
      let gI : (Fin N → ℝ) → (I → ℝ) := fun x i ↦ MvPolynomial.eval x (Q i.1) - ε i.1
      have hgI_smooth : ContDiff ℝ (⊤ : ℕ∞) gI :=
        (contDiff_eval_family fun i : I ↦ Q i.1).sub contDiff_const
      have hgI_zero : gI x₀ = 0 := by
        ext i
        have hi1 : i.1 ∈ activeI σ₁ := by rw [hI1]; exact i.2
        exact sub_eq_zero.mpr (Finset.mem_filter.mp hi1).2
      have hsurjI : Function.Surjective (fderiv ℝ gI x₀) := by
        have hfd : fderiv ℝ gI x₀ =
            fderiv ℝ (fun y : Fin N → ℝ ↦ fun i : I ↦ MvPolynomial.eval y (Q i.1)) x₀ :=
          (((contDiff_eval_family fun i : I ↦ Q i.1).differentiable
            (by simp) x₀).hasFDerivAt.sub_const _).fderiv
        rw [hfd]
        exact hregQ I x₀ fun i ↦
          (Finset.mem_filter.mp (show i.1 ∈ activeI σ₁ by rw [hI1]; exact i.2)).2
      have hΩ_near : ∃ W : Set (Fin N → ℝ), IsOpen W ∧ x₀ ∈ W ∧
          W ∩ {x | ∀ i : I, gI x i ≠ 0} ⊆ Ω := by
        let W := ⋂ j ∈ (Finset.univ \ I), {x : Fin N → ℝ | MvPolynomial.eval x (Q j) ≠ ε j}
        refine ⟨W, isOpen_biInter_finset fun j _ ↦
            isOpen_ne.preimage (contDiff_eval_single (Q j)).continuous, ?_, ?_⟩
        · simp only [W, Set.mem_iInter, Set.mem_ofPred_eq]
          intro j hj heq
          have hj1 : j ∈ activeI σ₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩
          exact (Finset.mem_sdiff.mp hj).2 (hI1 ▸ hj1)
        · rintro x ⟨hxW, hxg⟩ j
          by_cases hj : j ∈ I
          · exact sub_ne_zero.mp (hxg ⟨j, hj⟩)
          · exact Set.mem_iInter₂.mp hxW j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
      have hΩ_sub2 : ∀ x ∈ Ω, ∀ i : I, gI x i ≠ 0 := fun x hx i ↦ sub_ne_zero.mpr (hx i.1)
      obtain ⟨V, O, hV_open, hx₀V, hO_props, hV_cover⟩ :=
        (local_orthants_and_lagrange hgI_smooth hgI_zero hsurjI hΩ_sub2 hΩ_near).1
      have hO_sub : ∀ (σ : Sfin), xStar σ.1 σ.2 = x₀ → τOf σ = τOf σ₁ →
          O (τOf σ₁) ⊆ connectedComponentIn Ω (xWit σ.1 σ.2) := by
        intro σ hx_eq hτ_eq'
        have hcl : x₀ ∈ closure (connectedComponentIn Ω (xWit σ.1 σ.2)) :=
          hx_eq ▸ hxStar_cl σ.1 σ.2
        rcases mem_closure_iff.mp hcl V hV_open hx₀V with ⟨y, hyV, hyU⟩
        have hyΩ : y ∈ Ω := connectedComponentIn_subset Ω _ hyU
        have hyO : y ∈ O (fun i ↦ decide (gI y i < 0)) := hV_cover y ⟨hyV, hyΩ⟩
        have hsign_y : (fun i : I ↦ decide (gI y i < 0)) = τOf σ₁ := by
          rw [← hτ_eq']
          ext i
          have hiff := hsign_const (xWit σ.1 σ.2) y hyU i.1
          simp only [gI, sub_lt_zero, τOf, decide_eq_decide]
          exact hiff.symm
        rw [hsign_y] at hyO
        rw [connectedComponentIn_eq hyU]
        exact (hO_props (τOf σ₁)).2.1.subset_connectedComponentIn hyO (hO_props (τOf σ₁)).2.2.1
      have hsub1 := hO_sub σ₁ rfl rfl
      have hsub2 := hO_sub σ₂ hx0_eq.symm hτ_eq.symm
      rcases (hO_props (τOf σ₁)).1 with ⟨z, hzO⟩
      have hz1 : z ∈ connectedComponentIn Ω (xWit σ₁.1 σ₁.2) := hsub1 hzO
      have hz2 : z ∈ connectedComponentIn Ω (xWit σ₂.1 σ₂.2) := hsub2 hzO
      apply Subtype.ext
      ext i
      have hiff1 := hsign_const (xWit σ₁.1 σ₁.2) z hz1 i.succ
      have hiff2 := hsign_const (xWit σ₂.1 σ₂.2) z hz2 i.succ
      cases h1 : σ₁.1 i <;> cases h2 : σ₂.1 i
      · rfl
      · exfalso
        have hlt2 := ((hwit_signs σ₂.1 σ₂.2).2 i).1 h2
        have hgt1 := ((hwit_signs σ₁.1 σ₁.2).2 i).2 h1
        have hlt1 : MvPolynomial.eval (xWit σ₁.1 σ₁.2) (Q i.succ) < ε i.succ :=
          hiff1.mpr (hiff2.mp hlt2)
        linarith
      · exfalso
        have hlt1 := ((hwit_signs σ₁.1 σ₁.2).2 i).1 h1
        have hgt2 := ((hwit_signs σ₂.1 σ₂.2).2 i).2 h2
        have hlt2 : MvPolynomial.eval (xWit σ₂.1 σ₂.2) (Q i.succ) < ε i.succ :=
          hiff2.mpr (hiff1.mp hlt1)
        linarith
      · rfl
    calc fib.card
        ≤ (zerosI ×ˢ (Finset.univ : Finset (I → Bool))).card :=
          Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
      _ = zerosI.card * 2 ^ I.card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_coe]
      _ = 2 ^ I.card * zerosI.card := mul_comm _ _
      _ ≤ 2 ^ I.card * (D' + 1) ^ (N + I.card) := Nat.mul_le_mul_left _ hzerosI_card
  -- Step 6: Sum over all subsets `I ⊆ Fin (m + 1)` of size `≤ N`.
  let smallSubsets : Finset (Finset (Fin (m + 1))) :=
    Finset.univ.filter fun I : Finset (Fin (m + 1)) ↦ I.card ≤ N
  have hpart : Sfin.card = ∑ I ∈ smallSubsets,
      (Finset.univ.filter fun σ : Sfin ↦ activeI σ = I).card := by
    have hcard_univ : Sfin.card = (Finset.univ : Finset Sfin).card := by
      rw [Finset.card_univ, Fintype.card_coe]
    rw [hcard_univ]
    exact Finset.card_eq_sum_card_fiberwise fun σ _ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hactive_card_le σ⟩
  have hsmall_card : smallSubsets.card = ∑ r ∈ Finset.range (N + 1), (m + 1).choose r := by
    have hpart_s : smallSubsets.card = ∑ r ∈ Finset.range (N + 1),
        (smallSubsets.filter fun I ↦ I.card = r).card :=
      Finset.card_eq_sum_card_fiberwise fun I hI ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hI).2)
    rw [hpart_s]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hfilt_eq : smallSubsets.filter (fun I ↦ I.card = r) =
        Finset.powersetCard r (Finset.univ : Finset (Fin (m + 1))) := by
      ext I
      simp only [smallSubsets, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hrle, h⟩⟩
    rw [hfilt_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc Sfin.card
      = ∑ I ∈ smallSubsets, (Finset.univ.filter fun σ : Sfin ↦ activeI σ = I).card := hpart
    _ ≤ ∑ I ∈ smallSubsets, 2 ^ I.card * (D' + 1) ^ (N + I.card) :=
        Finset.sum_le_sum fun I _ ↦ hfiber_card I
    _ ≤ ∑ _I ∈ smallSubsets, 2 ^ N * (D' + 1) ^ (2 * N) := by
        refine Finset.sum_le_sum fun I hI ↦ ?_
        have hIle : I.card ≤ N := (Finset.mem_filter.mp hI).2
        refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hIle)
          (Nat.pow_le_pow_right (by omega) (by omega))
    _ = smallSubsets.card * (2 ^ N * (D' + 1) ^ (2 * N)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = 2 ^ N * (max D 2 + 1) ^ (2 * N) * ∑ r ∈ Finset.range (N + 1), (m + 1).choose r := by
        rw [hsmall_card, mul_comm]

/-- Elementary binomial tail bound: $\sum_{r=0}^N \binom{M}{r} \le 4^N e^{M / 4}$. -/
private lemma sum_choose_le_four_pow_mul_exp (M N : ℕ) :
    ((∑ r ∈ Finset.range (N + 1), M.choose r : ℕ) : ℝ) ≤ 4 ^ N * Real.exp ((M : ℝ) / 4) := by
  have h1 : (1 / 4 : ℝ) ^ N * ((∑ r ∈ Finset.range (N + 1), M.choose r : ℕ) : ℝ) ≤
      (1 + 1 / 4 : ℝ) ^ M := by
    push_cast
    rw [Finset.mul_sum]
    have hsplit : (1 + 1 / 4 : ℝ) ^ M =
        ∑ r ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ r * (M.choose r : ℝ) := by
      have h := add_pow (1 / 4 : ℝ) (1 : ℝ) M
      rw [add_comm] at h
      rw [h]
      refine Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
    rw [hsplit]
    have hle_terms : ∀ r ∈ Finset.range (N + 1),
        (1 / 4 : ℝ) ^ N * (M.choose r : ℝ) ≤ (1 / 4 : ℝ) ^ r * (M.choose r : ℝ) := fun r hr ↦ by
      have hrN : r ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hrN
    calc ∑ r ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ N * (M.choose r : ℝ)
        ≤ ∑ r ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ r * (M.choose r : ℝ) :=
          Finset.sum_le_sum hle_terms
      _ ≤ ∑ r ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ r * (M.choose r : ℝ) := by
          by_cases hNM : N ≤ M
          · exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ hNM)) (fun _ _ _ ↦ by positivity)
          · have hMN : M + 1 ≤ N + 1 := by omega
            have hzero : ∀ r ∈ Finset.range (N + 1), r ∉ Finset.range (M + 1) →
                (1 / 4 : ℝ) ^ r * (M.choose r : ℝ) = 0 := fun r _ hrM ↦ by
              have hgt : M < r := by rw [Finset.mem_range] at hrM; omega
              rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
            exact le_of_eq (Finset.sum_subset (Finset.range_mono hMN) hzero).symm
  have hexp : (1 + 1 / 4 : ℝ) ^ M ≤ Real.exp ((M : ℝ) / 4) := by
    calc (1 + 1 / 4 : ℝ) ^ M
        ≤ (Real.exp (1 / 4)) ^ M :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]) M
      _ = Real.exp ((M : ℝ) * (1 / 4)) := (Real.exp_nat_mul (1 / 4) M).symm
      _ = Real.exp ((M : ℝ) / 4) := by ring_nf
  have hcomb : (1 / 4 : ℝ) ^ N * ((∑ r ∈ Finset.range (N + 1), M.choose r : ℕ) : ℝ) ≤
      Real.exp ((M : ℝ) / 4) := h1.trans hexp
  have h4pos : (0 : ℝ) < 4 ^ N := by positivity
  calc ((∑ r ∈ Finset.range (N + 1), M.choose r : ℕ) : ℝ)
      = 4 ^ N * ((1 / 4 : ℝ) ^ N * ((∑ r ∈ Finset.range (N + 1), M.choose r : ℕ) : ℝ)) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ 4 ^ N * Real.exp ((M : ℝ) / 4) := mul_le_mul_of_nonneg_left hcomb h4pos.le

/-- **Quadratic Polynomial VC-Dimension Bound**: if $m$ real polynomials of total degree at most
$2$ in $N \ge 1$ variables realize all $2^m$ sign patterns `x ↦ decide (p_i(x) ≤ 0)`, then
$m \le 20 N + 1$. -/
theorem card_le_of_shatters_quadratic_poly {N m : ℕ} (hN : 1 ≤ N)
    (p : Fin m → MvPolynomial (Fin N) ℝ) (hdeg : ∀ i, (p i).totalDegree ≤ 2)
    (hshat : ∀ σ : Fin m → Bool,
      ∃ x : Fin N → ℝ, ∀ i, σ i = decide (MvPolynomial.eval x (p i) ≤ 0)) :
    m ≤ 20 * N + 1 := by
  have huniv : {σ : Fin m → Bool | ∃ x : Fin N → ℝ,
      ∀ i, σ i = decide (MvPolynomial.eval x (p i) ≤ 0)} = Set.univ := by
    ext σ; simp [hshat σ]
  have hncard : Set.ncard {σ : Fin m → Bool | ∃ x : Fin N → ℝ,
      ∀ i, σ i = decide (MvPolynomial.eval x (p i) ≤ 0)} = 2 ^ m := by
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hwarren := card_poly_signPatterns_le hN p hdeg
  rw [hncard] at hwarren
  have hreal : (2 : ℝ) ^ m ≤
      (18 : ℝ) ^ N * ((∑ r ∈ Finset.range (N + 1), (m + 1).choose r : ℕ) : ℝ) := by
    have hnat : 2 ^ m ≤ 18 ^ N * ∑ r ∈ Finset.range (N + 1), (m + 1).choose r := by
      have h18 : 2 ^ N * (max 2 2 + 1) ^ (2 * N) = 18 ^ N := by
        have hmax : max 2 2 + 1 = 3 := by decide
        rw [hmax, pow_mul]
        norm_num
        rw [← mul_pow]
        norm_num
      rwa [h18] at hwarren
    exact_mod_cast hnat
  have hbound : (2 : ℝ) ^ m ≤ (72 : ℝ) ^ N * Real.exp (((m + 1 : ℕ) : ℝ) / 4) := by
    calc (2 : ℝ) ^ m
        ≤ (18 : ℝ) ^ N * ((∑ r ∈ Finset.range (N + 1), (m + 1).choose r : ℕ) : ℝ) := hreal
      _ ≤ (18 : ℝ) ^ N * (4 ^ N * Real.exp (((m + 1 : ℕ) : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (sum_choose_le_four_pow_mul_exp (m + 1) N) (by positivity)
      _ = (72 : ℝ) ^ N * Real.exp (((m + 1 : ℕ) : ℝ) / 4) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
  have hlog := Real.log_le_log (by positivity) hbound
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
    Real.log_exp] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : Real.exp (1 / 2) ≤ 2 := by
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have := Real.log_le_log (Real.exp_pos (1 / 2)) hexp
    rwa [Real.log_exp] at this
  have hlog72 : Real.log 72 ≤ 5 := by
    have hexp5 : (72 : ℝ) ≤ Real.exp 5 := by
      have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h5 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h5
      norm_num at h5
      linarith
    have := Real.log_le_log (by norm_num) hexp5
    rwa [Real.log_exp] at this
  have hm_real : (m : ℝ) ≤ 20 * (N : ℝ) + 1 := by
    have h1 : (m : ℝ) * (1 / 2) ≤ (m : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg m)
    have h2 : (N : ℝ) * Real.log 72 ≤ (N : ℝ) * 5 :=
      mul_le_mul_of_nonneg_left hlog72 (Nat.cast_nonneg N)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hlog
    linarith
  exact_mod_cast hm_real

end

end Papers.arxiv_1209_4893
