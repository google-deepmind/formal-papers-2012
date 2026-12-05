module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Lacruz, "Hardy-Littlewood
   inequalities for norms of positive operators on sequence spaces", arXiv:1208.3246,
   https://arxiv.org/abs/1208.3246. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1208_3246.Defs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Sequences
import Mathlib.Topology.Sion

/-!
# Maurey Factorization Theorem for Positive Sequence-Space Operators (Theorem 3)

This module proves Theorem 3 of Miguel Lacruz,
*Hardy-Littlewood inequalities for norms of positive operators on sequence spaces*
(`arXiv:1208.3246`), establishing Maurey's factorization $A = D B$ for every positive bounded
linear operator $A \in \mathcal{B}(\ell_p, \ell_q)$ ($0 < q \le p \le \infty$, $p \ge 1$) with
$\|A\|_{p,q} = \inf \|d\|_r \|B\|_{p,p}$, where $1/r = 1/q - 1/p$.

The core case $0 < q < p < \infty$ is proved self-containedly from Sion's minimax theorem
(`Sion.exists_isSaddlePointOn`) on finite-dimensional simplices followed by a diagonal
compactness extraction.

## Main definitions and results

- `Papers.arxiv_1208_3246.BoundedPositiveOp`: bounded positive matrix-represented linear
  operators $A : \ell_p \to \ell_q$ covering the full range $0 < q \le p \le \infty$, $p \ge 1$
  (including the quasi-Banach regime $0 < q < 1$).
- `Papers.arxiv_1208_3246.BoundedPositiveOp.opQuasiNorm`: operator quasi-norm $\|A\|_{p,q}$.
- `Papers.arxiv_1208_3246.MaureyFactorizationGeneral`: factorization $A = D B$ in the full
  range $0 < q \le p \le \infty$, $p \ge 1$.
- `Papers.arxiv_1208_3246.exists_maureyFactorizationGeneral_le` and
  `Papers.arxiv_1208_3246.maurey_factorization_general_inf`: Theorem 3 for all
  $0 < q \le p \le \infty$ with $p \ge 1$.
- `Papers.arxiv_1208_3246.exists_maureyFactorization_le`,
  `Papers.arxiv_1208_3246.maurey_factorization_nonempty`, and
  `Papers.arxiv_1208_3246.maurey_factorization_inf`: Theorem 3 specialized to Banach
  continuous linear operators $A \in \mathcal{B}(\ell_p, \ell_q)$ ($1 \le q \le p \le \infty$).
-/

public section

open Filter TopologicalSpace Function Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_1208_3246

/-! ### 1. Finite-Sum, Convexity, and Concavity Helpers -/

private theorem tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem continuousOn_sum_finset {ι X : Type*} [TopologicalSpace X] {t : Set X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) :=
  continuousOn_univ.1
    (continuousOn_sum_finset s fun i hi => (hf i hi).continuousOn)

private theorem sum_fin_eq_range {M : Type*} [AddCommMonoid M] {n : ℕ}
    (g : Fin n → M) (f : ℕ → M) (hfg : ∀ (i : ℕ) (hi : i < n), g ⟨i, hi⟩ = f i) :
    ∑ i : Fin n, g i = ∑ i ∈ Finset.range n, f i := by
  rw [← Fin.sum_univ_eq_sum_range f n]
  exact Finset.sum_congr rfl fun i _ => hfg i.1 i.2

private theorem convexOn_add_rpow_neg {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ => (t + ε) ^ (-α)) := by
  let f : ℝ → ℝ := fun t => (t + ε) ^ (-α)
  have hpos : ∀ t ∈ Ioi (-ε), 0 < t + ε := fun t ht => by
    have : -ε < t := ht
    linarith
  have hd1 : ∀ t ∈ Ioi (-ε), HasDerivAt f (-α * (t + ε) ^ (-α - 1)) t := fun t ht => by
    have h1 : HasDerivAt (fun x : ℝ => x + ε) 1 t := (hasDerivAt_id t).add_const ε
    have h2 := h1.rpow_const (p := -α) (Or.inl (hpos t ht).ne')
    simpa [f] using h2
  have hderiv : ∀ t ∈ Ioi (-ε), deriv f t = -α * (t + ε) ^ (-α - 1) := fun t ht =>
    (hd1 t ht).deriv
  have hd2 : ∀ t ∈ Ioi (-ε),
      HasDerivAt (deriv f) (α * (α + 1) * (t + ε) ^ (-α - 2)) t := fun t ht => by
    have h1 := ((hasDerivAt_id t).add_const ε).rpow_const (p := -α - 1) (Or.inl (hpos t ht).ne')
    have h4 := (h1.const_mul (-α)).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx; exact hderiv x hx
    have hring : -α * (1 * (-α - 1) * (t + ε) ^ (-α - 1 - 1)) =
        α * (α + 1) * (t + ε) ^ (-α - 2) := by
      rw [show -α - 1 - 1 = -α - 2 by ring]; ring
    simpa only [id_eq, hring] using h4
  have hconv : ConvexOn ℝ (Ioi (-ε)) f := by
    refine convexOn_of_deriv2_nonneg (convex_Ioi (-ε))
      (fun t ht => (hd1 t ht).continuousAt.continuousWithinAt)
      (by rw [interior_Ioi]; exact fun t ht => (hd1 t ht).differentiableAt.differentiableWithinAt)
      (by rw [interior_Ioi]; exact fun t ht => (hd2 t ht).differentiableAt.differentiableWithinAt)
      ?_
    rw [interior_Ioi]
    intro t ht
    change 0 ≤ deriv (deriv f) t
    rw [(hd2 t ht).deriv]
    have hp : 0 < t + ε := hpos t ht
    positivity
  exact hconv.subset (fun t ht => by have : 0 ≤ t := ht; change -ε < t; linarith) (convex_Ici 0)

private theorem minkowski_fin2_finset {p : ℝ} (hp : 1 ≤ p) {ι : Type*} (s : Finset ι)
    (x y : ι → ℝ) (hx : ∀ k ∈ s, 0 ≤ x k) (hy : ∀ k ∈ s, 0 ≤ y k) :
    ((∑ k ∈ s, x k) ^ p + (∑ k ∈ s, y k) ^ p) ^ (1 / p) ≤
      ∑ k ∈ s, (x k ^ p + y k ^ p) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
  | @insert a s has ih =>
    have hx_s : ∀ k ∈ s, 0 ≤ x k := fun k hk => hx k (Finset.mem_insert_of_mem hk)
    have hy_s : ∀ k ∈ s, 0 ≤ y k := fun k hk => hy k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert has, Finset.sum_insert has, Finset.sum_insert has]
    let u : Fin 2 → ℝ := ![x a, y a]
    let v : Fin 2 → ℝ := ![∑ k ∈ s, x k, ∑ k ∈ s, y k]
    have hu : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ u i := fun i _ => by
      fin_cases i
      · exact hx a (Finset.mem_insert_self a s)
      · exact hy a (Finset.mem_insert_self a s)
    have hv : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ v i := fun i _ => by
      fin_cases i
      · exact Finset.sum_nonneg hx_s
      · exact Finset.sum_nonneg hy_s
    have hmink := Real.Lp_add_le_of_nonneg (s := (Finset.univ : Finset (Fin 2))) hp hu hv
    simp only [Fin.sum_univ_two, u, v, Matrix.cons_val_zero, Matrix.cons_val_one] at hmink
    exact hmink.trans (add_le_add_right (ih hx_s hy_s) _)

private theorem concaveOn_sum_rpow_inv {p : ℝ} (hp : 1 ≤ p) {N : ℕ}
    (a : Fin N → ℝ) (ha : ∀ k, 0 ≤ a k) :
    ConcaveOn ℝ {u : Fin N → ℝ | ∀ k, 0 ≤ u k}
      (fun u => (∑ k : Fin N, a k * u k ^ (1 / p)) ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hconv : Convex ℝ {u : Fin N → ℝ | ∀ k, 0 ≤ u k} := by
    intro u hu v hv t₁ t₂ ht₁ ht₂ _ k
    exact add_nonneg (mul_nonneg ht₁ (hu k)) (mul_nonneg ht₂ (hv k))
  refine ⟨hconv, fun u hu v hv t₁ t₂ ht₁ ht₂ _ => ?_⟩
  let x : Fin N → ℝ := fun k => a k * (t₁ * u k) ^ (1 / p)
  let y : Fin N → ℝ := fun k => a k * (t₂ * v k) ^ (1 / p)
  have hx : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ x k := fun k _ => by
    dsimp [x]
    exact mul_nonneg (ha k) (Real.rpow_nonneg (mul_nonneg ht₁ (hu k)) _)
  have hy : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ y k := fun k _ => by
    dsimp [y]
    exact mul_nonneg (ha k) (Real.rpow_nonneg (mul_nonneg ht₂ (hv k)) _)
  have hmink := minkowski_fin2_finset hp Finset.univ x y hx hy
  have hscale : ∀ (t : ℝ) (w : Fin N → ℝ), 0 ≤ t → (∀ k, 0 ≤ w k) →
      (∑ k : Fin N, a k * (t * w k) ^ (1 / p)) ^ p =
        t * (∑ k : Fin N, a k * w k ^ (1 / p)) ^ p := fun t w ht hw => by
    have h1 : ∑ k : Fin N, a k * (t * w k) ^ (1 / p) =
        t ^ (1 / p) * ∑ k : Fin N, a k * w k ^ (1 / p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.mul_rpow ht (hw k)]; ring
    rw [h1, Real.mul_rpow (Real.rpow_nonneg ht _)
      (Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (Real.rpow_nonneg (hw k) _)),
      ← Real.rpow_mul ht, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hterm : ∀ k : Fin N,
      (x k ^ p + y k ^ p) ^ (1 / p) = a k * (t₁ * u k + t₂ * v k) ^ (1 / p) := fun k => by
    have hpow1 : ∀ (t s : ℝ), 0 ≤ t → 0 ≤ s → (a k * (t * s) ^ (1 / p)) ^ p = a k ^ p * (t * s) :=
      fun t s ht hs => by
        rw [Real.mul_rpow (ha k) (Real.rpow_nonneg (mul_nonneg ht hs) _),
          ← Real.rpow_mul (mul_nonneg ht hs), one_div_mul_cancel hp0.ne', Real.rpow_one]
    rw [hpow1 t₁ (u k) ht₁ (hu k), hpow1 t₂ (v k) ht₂ (hv k), ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg (ha k) _)
        (add_nonneg (mul_nonneg ht₁ (hu k)) (mul_nonneg ht₂ (hv k))),
      ← Real.rpow_mul (ha k), mul_one_div_cancel hp0.ne', Real.rpow_one]
  simp_rw [hterm] at hmink
  have hlhs_nonneg : 0 ≤ (∑ k : Fin N, x k) ^ p + (∑ k : Fin N, y k) ^ p :=
    add_nonneg (Real.rpow_nonneg (Finset.sum_nonneg hx) _)
      (Real.rpow_nonneg (Finset.sum_nonneg hy) _)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hlhs_nonneg _) hmink hp0.le
  rw [← Real.rpow_mul hlhs_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one,
    hscale t₁ u ht₁ hu, hscale t₂ v ht₂ hv] at hpow
  simpa only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using hpow

/-! ### 2. Finite Minimax Core and Compactness Passage (`0 < q < p < ∞`) -/

private theorem exists_finite_saddle_bound {p q C : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hqp : q < p)
    (hC : 0 ≤ C) (a : ℕ → ℕ → ℝ) (ha : ∀ j k, 0 ≤ a j k)
    (hbound : ∀ (N : ℕ) (x : Fin N → ℝ), (∀ k, 0 ≤ x k) →
      ∑ j : Fin N, (∑ k : Fin N, a j.1 k.1 * x k) ^ q ≤
        C ^ q * (∑ k : Fin N, x k ^ p) ^ (q / p))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Fin N → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j : Fin N, w j ≤ 1 ∧
      ∀ u : Fin N → ℝ, (∀ k, 0 ≤ u k) → ∑ k : Fin N, u k ≤ 1 →
        ∑ j : Fin N, (w j + ε) ^ (-(p / q - 1)) *
            (∑ k : Fin N, a j.1 k.1 * u k ^ (1 / p)) ^ p ≤ C ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set s : ℝ := p / q
  have hs1 : 1 < s := (one_lt_div hq).2 hqp
  have hs_sub : 0 < s - 1 := sub_pos.2 hs1
  let S : Set (Fin N → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin N, w i ≤ 1}
  have hS_ne : S.Nonempty := ⟨0, fun _ => le_rfl, by simp⟩
  have hS_conv : Convex ℝ S := by
    intro w₁ hw₁ w₂ hw₂ t₁ t₂ ht₁ ht₂ hsum
    refine ⟨fun i => add_nonneg (mul_nonneg ht₁ (hw₁.1 i)) (mul_nonneg ht₂ (hw₂.1 i)), ?_⟩
    calc
      ∑ i : Fin N, (t₁ * w₁ i + t₂ * w₂ i)
        = t₁ * (∑ i : Fin N, w₁ i) + t₂ * (∑ i : Fin N, w₂ i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ t₁ * 1 + t₂ * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hw₁.2 ht₁) (mul_le_mul_of_nonneg_left hw₂.2 ht₂)
      _ = 1 := by linarith
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {w : Fin N → ℝ | ∀ i, 0 ≤ w i} := by
      have : {w : Fin N → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i} := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {w : Fin N → ℝ | ∑ i : Fin N, w i ≤ 1} :=
      isClosed_le (continuous_sum_finset _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hS_sub : S ⊆ Set.univ.pi (fun _ : Fin N => Icc (0 : ℝ) 1) := by
    intro w hw i _
    exact ⟨hw.1 i, (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans hw.2⟩
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  let Φ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ := fun w u =>
    ∑ j : Fin N, (w j + ε) ^ (-(s - 1)) * (∑ k : Fin N, a j.1 k.1 * u k ^ (1 / p)) ^ p
  have hΦ_lsc : ∀ u ∈ S, LowerSemicontinuousOn (fun w => Φ w u) S := by
    intro u _
    refine ContinuousOn.lowerSemicontinuousOn ?_
    refine continuousOn_sum_finset _ fun j _ => ?_
    refine ContinuousOn.mul ?_ continuousOn_const
    refine ContinuousOn.rpow_const ?_ fun w hw => Or.inl (by linarith [hw.1 j])
    exact (continuous_apply j).continuousOn.add continuousOn_const
  have hΦ_qconv : ∀ u ∈ S, QuasiconvexOn ℝ S (fun w => Φ w u) := by
    intro u hu
    refine ConvexOn.quasiconvexOn ?_
    refine ⟨hS_conv, fun w₁ hw₁ w₂ hw₂ t₁ t₂ ht₁ ht₂ hsum => ?_⟩
    simp only [Φ, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hc : 0 ≤ (∑ k : Fin N, a j.1 k.1 * u k ^ (1 / p)) ^ p :=
      Real.rpow_nonneg
        (Finset.sum_nonneg fun k _ => mul_nonneg (ha j.1 k.1) (Real.rpow_nonneg (hu.1 k) _)) _
    have hcv := (convexOn_add_rpow_neg hs_sub hε).2 (hw₁.1 j) (hw₂.1 j) ht₁ ht₂ hsum
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at hcv ⊢
    nlinarith
  have hΦ_usc : ∀ w ∈ S, UpperSemicontinuousOn (fun u => Φ w u) S := by
    intro w _
    refine ContinuousOn.upperSemicontinuousOn ?_
    refine continuousOn_sum_finset _ fun j _ => ?_
    refine continuousOn_const.mul ?_
    refine ContinuousOn.rpow_const ?_ fun _ _ => Or.inr hp0.le
    refine continuousOn_sum_finset _ fun k _ => ?_
    refine continuousOn_const.mul ?_
    exact (continuous_apply k).continuousOn.rpow_const fun _ _ => Or.inr (one_div_nonneg.2 hp0.le)
  have hΦ_qconc : ∀ w ∈ S, QuasiconcaveOn ℝ S (fun u => Φ w u) := by
    intro w hw
    refine ConcaveOn.quasiconcaveOn ?_
    refine ⟨hS_conv, fun u₁ hu₁ u₂ hu₂ t₁ t₂ ht₁ ht₂ hsum => ?_⟩
    simp only [Φ, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hc : 0 ≤ (w j + ε) ^ (-(s - 1)) := Real.rpow_nonneg (by linarith [hw.1 j]) _
    have hcc := (concaveOn_sum_rpow_inv hp (fun k => a j.1 k.1) (fun k => ha j.1 k.1)).2
      hu₁.1 hu₂.1 ht₁ ht₂ hsum
    simp only [smul_eq_mul] at hcc ⊢
    nlinarith
  obtain ⟨w₀, hw₀, u₀, hu₀, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn hS_ne hS_conv hS_compact hΦ_lsc hΦ_qconv
      hS_conv hS_ne hS_compact hΦ_usc hΦ_qconc
  have hupper : ∃ w ∈ S, Φ w u₀ ≤ C ^ p := by
    let y : Fin N → ℝ := fun j => ∑ k : Fin N, a j.1 k.1 * u₀ k ^ (1 / p)
    have hy_nonneg : ∀ j, 0 ≤ y j := fun j =>
      Finset.sum_nonneg fun k _ => mul_nonneg (ha j.1 k.1) (Real.rpow_nonneg (hu₀.1 k) _)
    let T : ℝ := ∑ j : Fin N, y j ^ q
    have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hy_nonneg j) _
    rcases eq_or_lt_of_le hT_nonneg with hT0 | hTpos
    · refine ⟨0, ⟨fun _ => le_rfl, by simp⟩, ?_⟩
      have hzero : ∀ j : Fin N, y j = 0 := fun j => by
        have hjq : y j ^ q = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
            Real.rpow_nonneg (hy_nonneg i) q).1 hT0.symm j (Finset.mem_univ j)
        exact (Real.rpow_eq_zero (hy_nonneg j) hq.ne').1 hjq
      have hΦ0 : Φ 0 u₀ = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        change (0 + ε) ^ (-(s - 1)) * y j ^ p = 0
        rw [hzero j, Real.zero_rpow hp0.ne', mul_zero]
      rw [hΦ0]
      exact Real.rpow_nonneg hC p
    · let w : Fin N → ℝ := fun j => y j ^ q / T
      have hw_mem : w ∈ S := by
        refine ⟨fun j => div_nonneg (Real.rpow_nonneg (hy_nonneg j) _) hTpos.le, ?_⟩
        rw [← Finset.sum_div, div_self hTpos.ne']
      refine ⟨w, hw_mem, ?_⟩
      have hterm : ∀ j : Fin N,
          (w j + ε) ^ (-(s - 1)) * y j ^ p ≤ T ^ (s - 1) * y j ^ q := fun j => by
        rcases eq_or_lt_of_le (hy_nonneg j) with hy0 | hypos
        · rw [← hy0, Real.zero_rpow hp0.ne', Real.zero_rpow hq.ne', mul_zero, mul_zero]
        · have hwj_pos : 0 < w j := div_pos (Real.rpow_pos_of_pos hypos _) hTpos
          have hrpow_le : (w j + ε) ^ (-(s - 1)) ≤ w j ^ (-(s - 1)) :=
            Real.rpow_le_rpow_of_nonpos hwj_pos (by linarith) (by linarith)
          have hcalc : w j ^ (-(s - 1)) * y j ^ p = T ^ (s - 1) * y j ^ q := by
            dsimp [w]
            rw [Real.div_rpow (Real.rpow_nonneg hypos.le _) hTpos.le,
              ← Real.rpow_mul hypos.le, Real.rpow_neg hTpos.le, div_inv_eq_mul]
            have hexp : q * -(s - 1) + p = q := by
              dsimp [s]
              field_simp [hq.ne']
              ring
            calc
              y j ^ (q * -(s - 1)) * T ^ (s - 1) * y j ^ p
                = T ^ (s - 1) * (y j ^ (q * -(s - 1)) * y j ^ p) := by ring
              _ = T ^ (s - 1) * y j ^ (q * -(s - 1) + p) := by
                  rw [← Real.rpow_add hypos]
              _ = T ^ (s - 1) * y j ^ q := by rw [hexp]
          calc
            (w j + ε) ^ (-(s - 1)) * y j ^ p
              ≤ w j ^ (-(s - 1)) * y j ^ p := by gcongr
            _ = T ^ (s - 1) * y j ^ q := hcalc
      have hΦ_le_Ts : Φ w u₀ ≤ T ^ s := by
        calc
          Φ w u₀ = ∑ j : Fin N, (w j + ε) ^ (-(s - 1)) * y j ^ p := rfl
          _ ≤ ∑ j : Fin N, T ^ (s - 1) * y j ^ q := Finset.sum_le_sum fun j _ => hterm j
          _ = T ^ (s - 1) * T := by rw [← Finset.mul_sum]
          _ = T ^ (s - 1 + 1) := by rw [Real.rpow_add hTpos, Real.rpow_one]
          _ = T ^ s := by ring_nf
      have hT_le : T ≤ C ^ q := by
        let x : Fin N → ℝ := fun k => u₀ k ^ (1 / p)
        have hx_nonneg : ∀ k, 0 ≤ x k := fun k => Real.rpow_nonneg (hu₀.1 k) _
        have hbd := hbound N x hx_nonneg
        have hxp : ∑ k : Fin N, x k ^ p = ∑ k : Fin N, u₀ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [x]
          rw [← Real.rpow_mul (hu₀.1 k), one_div_mul_cancel hp0.ne', Real.rpow_one]
        rw [hxp] at hbd
        have h1 : (∑ k : Fin N, u₀ k) ^ (q / p) ≤ 1 := by
          calc
            (∑ k : Fin N, u₀ k) ^ (q / p)
              ≤ (1 : ℝ) ^ (q / p) :=
                Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => hu₀.1 k) hu₀.2
                  (div_nonneg hq.le hp0.le)
            _ = 1 := Real.one_rpow _
        calc
          T ≤ C ^ q * (∑ k : Fin N, u₀ k) ^ (q / p) := hbd
          _ ≤ C ^ q * 1 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hC _)
          _ = C ^ q := mul_one _
      calc
        Φ w u₀ ≤ T ^ s := hΦ_le_Ts
        _ ≤ (C ^ q) ^ s := Real.rpow_le_rpow hTpos.le hT_le (by linarith)
        _ = C ^ p := by
            rw [← Real.rpow_mul hC]
            dsimp [s]
            rw [mul_div_cancel₀ _ hq.ne']
  obtain ⟨w_best, hw_best, hbest⟩ := hupper
  refine ⟨w₀, hw₀.1, hw₀.2, fun u hu1 hu2 => ?_⟩
  exact (hsaddle w_best hw_best u ⟨hu1, hu2⟩).trans hbest

private theorem exists_matrix_factorization_of_lt {p q C : ℝ} (hp : 1 ≤ p) (hq : 0 < q)
    (hqp : q < p) (hC : 0 ≤ C) (a : ℕ → ℕ → ℝ) (ha : ∀ j k, 0 ≤ a j k)
    (hbound : ∀ (N : ℕ) (x : Fin N → ℝ), (∀ k, 0 ≤ x k) →
      ∑ j : Fin N, (∑ k : Fin N, a j.1 k.1 * x k) ^ q ≤
        C ^ q * (∑ k : Fin N, x k ^ p) ^ (q / p)) :
    ∃ (d : ℕ → ℝ) (b : ℕ → ℕ → ℝ),
      (∀ j, 0 ≤ d j) ∧
      (∀ j k, 0 ≤ b j k) ∧
      (∀ j k, d j * b j k = a j k) ∧
      Summable (fun j => d j ^ (q⁻¹ - p⁻¹)⁻¹) ∧
      (∑' j, d j ^ (q⁻¹ - p⁻¹)⁻¹) ≤ 1 ∧
      ∀ (J K : Finset ℕ) (x : ℕ → ℝ), (∀ k, 0 ≤ x k) →
        ∑ j ∈ J, (∑ k ∈ K, b j k * x k) ^ p ≤ C ^ p * ∑ k ∈ K, x k ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set s : ℝ := p / q
  have hs1 : 1 < s := (one_lt_div hq).2 hqp
  have hs_sub : 0 < s - 1 := sub_pos.2 hs1
  set r : ℝ := (q⁻¹ - p⁻¹)⁻¹
  have hinv_pos : 0 < q⁻¹ - p⁻¹ := sub_pos.2 ((inv_lt_inv₀ hp0 hq).2 hqp)
  have hr_pos : 0 < r := inv_pos.2 hinv_pos
  have hp_div_r : p / r = s - 1 := by
    dsimp [r, s]
    rw [div_inv_eq_mul]
    field_simp [hq.ne', hp0.ne']
  have hchoose : ∀ N : ℕ, ∃ w : Fin N → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j : Fin N, w j ≤ 1 ∧
      ∀ u : Fin N → ℝ, (∀ k, 0 ≤ u k) → ∑ k : Fin N, u k ≤ 1 →
        ∑ j : Fin N, (w j + ((N : ℝ) + 1)⁻¹) ^ (-(s - 1)) *
            (∑ k : Fin N, a j.1 k.1 * u k ^ (1 / p)) ^ p ≤ C ^ p := fun N =>
    exists_finite_saddle_bound hp hq hqp hC a ha hbound N (inv_pos.2 (by positivity))
  choose wN hwN_nonneg hwN_sum hwN_bd using hchoose
  let wSeq : ℕ → ℕ → Icc (0 : ℝ) 1 := fun N j =>
    if hj : j < N then
      ⟨wN N ⟨j, hj⟩, hwN_nonneg N ⟨j, hj⟩,
        (Finset.single_le_sum (fun i _ => hwN_nonneg N i) (Finset.mem_univ ⟨j, hj⟩)).trans
          (hwN_sum N)⟩
    else ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨wLim, φ, hφ_mono, hφ_tendsto⟩ := CompactSpace.tendsto_subseq wSeq
  let w : ℕ → ℝ := fun j => (wLim j : ℝ)
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j => (wLim j).2.1
  have hw_tendsto : ∀ j : ℕ, Tendsto (fun m => (wSeq (φ m) j : ℝ)) atTop (𝓝 (w j)) := fun j =>
    continuous_subtype_val.continuousAt.tendsto.comp
      ((continuous_apply j).continuousAt.tendsto.comp hφ_tendsto)
  have hε_tendsto : Tendsto (fun m : ℕ => ((φ m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (φ m : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp h1
  have hw_sum_le : ∀ J : Finset ℕ, ∑ j ∈ J, w j ≤ 1 := by
    intro J
    have hlim : Tendsto (fun m => ∑ j ∈ J, (wSeq (φ m) j : ℝ)) atTop (𝓝 (∑ j ∈ J, w j)) :=
      tendsto_sum_finset J fun j _ => hw_tendsto j
    refine le_of_tendsto hlim ?_
    let M := J.sup id + 1
    filter_upwards [Filter.eventually_ge_atTop M] with m hm
    have hM : M ≤ φ m := hm.trans (hφ_mono.id_le m)
    have hJlt : ∀ j ∈ J, j < φ m := fun j hj =>
      Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)) hM
    let f : ℕ → ℝ := fun j => (wSeq (φ m) j : ℝ)
    calc
      ∑ j ∈ J, f j
        ≤ ∑ j ∈ Finset.range (φ m), f j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => Finset.mem_range.2 (hJlt j hj))
            (fun j _ _ => (wSeq (φ m) j).2.1)
      _ = ∑ j : Fin (φ m), wN (φ m) j := by
          symm
          exact sum_fin_eq_range (wN (φ m)) f fun j hj => by simp [f, wSeq, hj]
      _ ≤ 1 := hwN_sum (φ m)
  have hw_summable : Summable w := summable_of_sum_le (fun j => hw_nonneg j) hw_sum_le
  have hw_tsum_le : ∑' j, w j ≤ 1 := hw_summable.tsum_le_of_sum_le hw_sum_le
  have hzero_row : ∀ j k : ℕ, w j = 0 → a j k = 0 := by
    intro j k hwj0
    have hlim : Tendsto (fun m => C ^ p * ((wSeq (φ m) j : ℝ) + ((φ m : ℝ) + 1)⁻¹) ^ (s - 1))
        atTop (𝓝 (C ^ p * (w j + 0) ^ (s - 1))) := by
      refine tendsto_const_nhds.mul ?_
      exact ((hw_tendsto j).add hε_tendsto).rpow_const (Or.inr hs_sub.le)
    have hle : a j k ^ p ≤ C ^ p * (w j + 0) ^ (s - 1) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Filter.eventually_ge_atTop (max j k + 1)] with m hm
      have hlt : max j k < φ m := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hm) (hφ_mono.id_le m)
      have hjlt : j < φ m := (le_max_left j k).trans_lt hlt
      have hklt : k < φ m := (le_max_right j k).trans_lt hlt
      let u : Fin (φ m) → ℝ := fun i => if i.1 = k then 1 else 0
      have hu_nonneg : ∀ i, 0 ≤ u i := fun i => by dsimp [u]; split_ifs <;> norm_num
      have hu_sum : ∑ i : Fin (φ m), u i ≤ 1 := by
        have : ∑ i : Fin (φ m), u i = 1 := by
          rw [Finset.sum_eq_single ⟨k, hklt⟩]
          · simp [u]
          · intro i _ hi
            have : i.1 ≠ k := fun h => hi (Fin.ext h)
            simp [u, this]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact this.le
      have hbd := hwN_bd (φ m) u hu_nonneg hu_sum
      have hsingle := Finset.single_le_sum
        (f := fun i : Fin (φ m) =>
          (wN (φ m) i + ((φ m : ℝ) + 1)⁻¹) ^ (-(s - 1)) *
            (∑ l : Fin (φ m), a i.1 l.1 * u l ^ (1 / p)) ^ p)
        (fun i _ => mul_nonneg
          (Real.rpow_nonneg (add_nonneg (hwN_nonneg (φ m) i) (by positivity)) _)
          (Real.rpow_nonneg (Finset.sum_nonneg fun l _ =>
            mul_nonneg (ha i.1 l.1) (Real.rpow_nonneg (hu_nonneg l) _)) _))
        (Finset.mem_univ ⟨j, hjlt⟩)
      have hinner : ∑ l : Fin (φ m), a j l.1 * u l ^ (1 / p) = a j k := by
        rw [Finset.sum_eq_single ⟨k, hklt⟩]
        · simp [u]
        · intro l _ hl
          have : l.1 ≠ k := fun h => hl (Fin.ext h)
          simp [u, this, Real.zero_rpow (inv_ne_zero hp0.ne')]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hterm_le :
          (wN (φ m) ⟨j, hjlt⟩ + ((φ m : ℝ) + 1)⁻¹) ^ (-(s - 1)) * a j k ^ p ≤ C ^ p := by
        dsimp only at hsingle
        rw [hinner] at hsingle
        exact hsingle.trans hbd
      have hden_pos : 0 < wN (φ m) ⟨j, hjlt⟩ + ((φ m : ℝ) + 1)⁻¹ :=
        add_pos_of_nonneg_of_pos (hwN_nonneg (φ m) ⟨j, hjlt⟩) (inv_pos.2 (by positivity))
      have hmul := mul_le_mul_of_nonneg_right hterm_le
        (Real.rpow_pos_of_pos hden_pos (s - 1)).le
      have hcancel :
          (wN (φ m) ⟨j, hjlt⟩ + ((φ m : ℝ) + 1)⁻¹) ^ (-(s - 1)) * a j k ^ p *
            (wN (φ m) ⟨j, hjlt⟩ + ((φ m : ℝ) + 1)⁻¹) ^ (s - 1) = a j k ^ p := by
        rw [mul_right_comm, ← Real.rpow_add hden_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [hcancel] at hmul
      simpa [wSeq, hjlt] using hmul
    rw [hwj0, add_zero, Real.zero_rpow hs_sub.ne', mul_zero] at hle
    have hap0 : a j k ^ p = 0 := le_antisymm hle (Real.rpow_nonneg (ha j k) _)
    exact (Real.rpow_eq_zero (ha j k) hp0.ne').1 hap0
  let d : ℕ → ℝ := fun j => w j ^ (1 / r)
  let b : ℕ → ℕ → ℝ := fun j k => if w j = 0 then 0 else a j k / d j
  have hd_nonneg : ∀ j, 0 ≤ d j := fun j => Real.rpow_nonneg (hw_nonneg j) _
  have hb_nonneg : ∀ j k, 0 ≤ b j k := fun j k => by
    dsimp [b]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (ha j k) (hd_nonneg j)
  have hdb : ∀ j k, d j * b j k = a j k := fun j k => by
    dsimp [b]
    split_ifs with hw0
    · rw [mul_zero, hzero_row j k hw0]
    · have hwpos : 0 < w j := lt_of_le_of_ne (hw_nonneg j) (Ne.symm hw0)
      have hdpos : 0 < d j := Real.rpow_pos_of_pos hwpos _
      exact mul_div_cancel₀ _ hdpos.ne'
  have hdr : ∀ j, d j ^ r = w j := fun j => by
    dsimp [d]
    rw [← Real.rpow_mul (hw_nonneg j), one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  refine ⟨d, b, hd_nonneg, hb_nonneg, hdb, ?_, ?_, ?_⟩
  · simpa only [hdr] using hw_summable
  · simpa only [hdr] using hw_tsum_le
  · intro J K x hx
    let J' : Finset ℕ := J.filter (fun j => w j ≠ 0)
    have hsum_eq : ∑ j ∈ J, (∑ k ∈ K, b j k * x k) ^ p =
        ∑ j ∈ J', w j ^ (-(s - 1)) * (∑ k ∈ K, a j k * x k) ^ p := by
      rw [← Finset.sum_filter_add_sum_filter_not J (fun j => w j ≠ 0)]
      have hzero_part : ∑ j ∈ J.filter (fun j => ¬w j ≠ 0), (∑ k ∈ K, b j k * x k) ^ p = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hw0 : w j = 0 := not_not.1 (Finset.mem_filter.1 hj).2
        have hb0 : ∑ k ∈ K, b j k * x k = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [b, hw0]
        rw [hb0, Real.zero_rpow hp0.ne']
      rw [hzero_part, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hw0 : w j ≠ 0 := (Finset.mem_filter.1 hj).2
      have hwpos : 0 < w j := lt_of_le_of_ne (hw_nonneg j) (Ne.symm hw0)
      have hdpos : 0 < d j := Real.rpow_pos_of_pos hwpos _
      have hinner : ∑ k ∈ K, b j k * x k = (∑ k ∈ K, a j k * x k) / d j := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [b, hw0, div_mul_eq_mul_div]
      rw [hinner, Real.div_rpow (Finset.sum_nonneg fun k _ => mul_nonneg (ha j k) (hx k)) hdpos.le]
      have hdp : d j ^ p = w j ^ (s - 1) := by
        dsimp [d]
        rw [← Real.rpow_mul hwpos.le, one_div_mul_eq_div, hp_div_r]
      rw [hdp, div_eq_mul_inv, ← Real.rpow_neg hwpos.le, mul_comm]
    rw [hsum_eq]
    set Sx : ℝ := ∑ k ∈ K, x k ^ p
    have hSx_nonneg : 0 ≤ Sx := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hx k) _
    rcases eq_or_lt_of_le hSx_nonneg with hSx0 | hSx_pos
    · have hx0 : ∀ k ∈ K, x k = 0 := fun k hk => by
        have hkp : x k ^ p = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
            Real.rpow_nonneg (hx i) p).1 hSx0.symm k hk
        exact (Real.rpow_eq_zero (hx k) hp0.ne').1 hkp
      have hlhs0 : ∑ j ∈ J', w j ^ (-(s - 1)) * (∑ k ∈ K, a j k * x k) ^ p = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have : ∑ k ∈ K, a j k * x k = 0 :=
          Finset.sum_eq_zero fun k hk => by rw [hx0 k hk, mul_zero]
        rw [this, Real.zero_rpow hp0.ne', mul_zero]
      rw [hlhs0, ← hSx0, mul_zero]
    · let y : ℕ → ℝ := fun k => x k / Sx ^ (1 / p)
      have hy_nonneg : ∀ k, 0 ≤ y k := fun k =>
        div_nonneg (hx k) (Real.rpow_nonneg hSx_pos.le _)
      have hy_sum : ∑ k ∈ K, y k ^ p = 1 := by
        have : ∑ k ∈ K, y k ^ p = Sx / Sx := by
          dsimp [y]
          have hden : (Sx ^ (1 / p)) ^ p = Sx := by
            rw [← Real.rpow_mul hSx_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
          simp_rw [Real.div_rpow (hx _) (Real.rpow_nonneg hSx_pos.le _), hden]
          rw [← Finset.sum_div]
        rw [this, div_self hSx_pos.ne']
      have hlim : Tendsto
          (fun m => ∑ j ∈ J',
            ((wSeq (φ m) j : ℝ) + ((φ m : ℝ) + 1)⁻¹) ^ (-(s - 1)) *
              (∑ k ∈ K, a j k * y k) ^ p)
          atTop
          (𝓝 (∑ j ∈ J', w j ^ (-(s - 1)) * (∑ k ∈ K, a j k * y k) ^ p)) := by
        refine tendsto_sum_finset J' fun j hj => ?_
        have hw0 : w j ≠ 0 := (Finset.mem_filter.1 hj).2
        have hadd : Tendsto (fun m => (wSeq (φ m) j : ℝ) + ((φ m : ℝ) + 1)⁻¹) atTop (𝓝 (w j)) := by
          simpa using (hw_tendsto j).add hε_tendsto
        exact (hadd.rpow_const (Or.inl hw0)).mul tendsto_const_nhds
      have hunit : ∑ j ∈ J', w j ^ (-(s - 1)) * (∑ k ∈ K, a j k * y k) ^ p ≤ C ^ p := by
        refine le_of_tendsto hlim ?_
        let M := max (J'.sup id) (K.sup id) + 1
        filter_upwards [Filter.eventually_ge_atTop M] with m hm
        have hM : M ≤ φ m := hm.trans (hφ_mono.id_le m)
        have hJlt : ∀ j ∈ J', j < φ m := fun j hj =>
          Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hj).trans
            (le_max_left _ _))) hM
        have hKlt : ∀ k ∈ K, k < φ m := fun k hk =>
          Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hk).trans
            (le_max_right _ _))) hM
        let u : Fin (φ m) → ℝ := fun i => if i.1 ∈ K then y i.1 ^ p else 0
        have hu_nonneg : ∀ i, 0 ≤ u i := fun i => by
          dsimp [u]
          split_ifs
          · exact Real.rpow_nonneg (hy_nonneg i.1) _
          · exact le_rfl
        have hu_sum : ∑ i : Fin (φ m), u i ≤ 1 := by
          have : ∑ i : Fin (φ m), u i = ∑ k ∈ K, y k ^ p := by
            rw [Fin.sum_univ_eq_sum_range (fun k => if k ∈ K then y k ^ p else 0)]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext k
            simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
            exact hKlt k
          rw [this, hy_sum]
        have hbd := hwN_bd (φ m) u hu_nonneg hu_sum
        have hinner : ∀ j : ℕ,
            ∑ k : Fin (φ m), a j k.1 * u k ^ (1 / p) = ∑ k ∈ K, a j k * y k := fun j => by
          rw [Fin.sum_univ_eq_sum_range
            (fun k => a j k * (if k ∈ K then y k ^ p else 0) ^ (1 / p))]
          have hterm_eq : ∀ k : ℕ,
              a j k * (if k ∈ K then y k ^ p else 0) ^ (1 / p) =
                if k ∈ K then a j k * y k else 0 := fun k => by
            split_ifs
            · rw [← Real.rpow_mul (hy_nonneg k), mul_one_div_cancel hp0.ne', Real.rpow_one]
            · rw [Real.zero_rpow (one_div_pos.2 hp0).ne', mul_zero]
          simp_rw [hterm_eq, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
          exact hKlt k
        calc
          ∑ j ∈ J',
              ((wSeq (φ m) j : ℝ) + ((φ m : ℝ) + 1)⁻¹) ^ (-(s - 1)) *
                (∑ k ∈ K, a j k * y k) ^ p
            ≤ ∑ j ∈ Finset.range (φ m),
                ((wSeq (φ m) j : ℝ) + ((φ m : ℝ) + 1)⁻¹) ^ (-(s - 1)) *
                  (∑ k ∈ K, a j k * y k) ^ p :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun j hj => Finset.mem_range.2 (hJlt j hj))
                (fun j _ _ => mul_nonneg
                  (Real.rpow_nonneg (add_nonneg (wSeq (φ m) j).2.1 (by positivity)) _)
                  (Real.rpow_nonneg
                    (Finset.sum_nonneg fun k _ => mul_nonneg (ha j k) (hy_nonneg k)) _))
          _ = ∑ j : Fin (φ m),
                (wN (φ m) j + ((φ m : ℝ) + 1)⁻¹) ^ (-(s - 1)) *
                  (∑ k : Fin (φ m), a j.1 k.1 * u k ^ (1 / p)) ^ p := by
              symm
              refine sum_fin_eq_range
                (fun j => (wN (φ m) j + ((φ m : ℝ) + 1)⁻¹) ^ (-(s - 1)) *
                  (∑ k : Fin (φ m), a j.1 k.1 * u k ^ (1 / p)) ^ p)
                (fun j => ((wSeq (φ m) j : ℝ) + ((φ m : ℝ) + 1)⁻¹) ^ (-(s - 1)) *
                  (∑ k ∈ K, a j k * y k) ^ p) ?_
              intro j hj
              rw [hinner j]
              simp [wSeq, hj]
          _ ≤ C ^ p := hbd
      have hscale : ∑ j ∈ J', w j ^ (-(s - 1)) * (∑ k ∈ K, a j k * x k) ^ p =
          Sx * ∑ j ∈ J', w j ^ (-(s - 1)) * (∑ k ∈ K, a j k * y k) ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hax : ∑ k ∈ K, a j k * x k = Sx ^ (1 / p) * ∑ k ∈ K, a j k * y k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [y]
          rw [mul_left_comm, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hSx_pos _).ne']
        rw [hax, Real.mul_rpow (Real.rpow_nonneg hSx_pos.le _)
          (Finset.sum_nonneg fun k _ => mul_nonneg (ha j k) (hy_nonneg k)),
          ← Real.rpow_mul hSx_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
        ring
      rw [hscale, mul_comm (C ^ p) Sx]
      exact mul_le_mul_of_nonneg_left hunit hSx_pos.le

/-! ### 3. Constructing Positive Operators on $\ell_p$ from Matrix Bounds -/

private theorem exists_positiveOp_of_matrix_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C) (b : ℕ → ℕ → ℝ) (hb : ∀ j k, 0 ≤ b j k)
    (hbound : ∀ (J K : Finset ℕ) (x : ℕ → ℝ), (∀ k, 0 ≤ x k) →
      ∑ j ∈ J, (∑ k ∈ K, b j k * x k) ^ p.toReal ≤ C ^ p.toReal * ∑ k ∈ K, x k ^ p.toReal) :
    ∃ B : SeqLp p →L[ℂ] SeqLp p,
      IsPositiveOperator B ∧ ‖B‖ ≤ C ∧ ∀ j k, matrixEntry B j k = (b j k : ℂ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hsum_real : ∀ (x : SeqLp p) (j : ℕ), Summable (fun k => b j k * ‖x k‖) := fun x j => by
    refine summable_of_sum_le (c := C * ‖x‖)
      (fun k => mul_nonneg (hb j k) (norm_nonneg _)) fun K => ?_
    have h1 := hbound {j} K (fun k => ‖x k‖) (fun _ => norm_nonneg _)
    simp only [Finset.sum_singleton] at h1
    have h2 : (∑ k ∈ K, b j k * ‖x k‖) ^ p.toReal ≤ (C * ‖x‖) ^ p.toReal := by
      calc
        (∑ k ∈ K, b j k * ‖x k‖) ^ p.toReal
          ≤ C ^ p.toReal * ∑ k ∈ K, ‖x k‖ ^ p.toReal := h1
        _ ≤ C ^ p.toReal * ‖x‖ ^ p.toReal := by
            gcongr
            exact lp.sum_rpow_le_norm_rpow hp_pos x K
        _ = (C * ‖x‖) ^ p.toReal := by rw [Real.mul_rpow hC (lp.norm_nonneg' x)]
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg
      (Finset.sum_nonneg fun k _ => mul_nonneg (hb j k) (norm_nonneg _)) _) h2
      (one_div_nonneg.2 hp_pos.le)
    rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ => mul_nonneg (hb j k) (norm_nonneg _)),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (mul_nonneg hC (lp.norm_nonneg' x)),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h3
    exact h3
  have hsum_norm : ∀ (x : SeqLp p) (j : ℕ), Summable (fun k => ‖(b j k : ℂ) * x k‖) :=
    fun x j => by
      simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb j _)] using hsum_real x j
  have hsum_c : ∀ (x : SeqLp p) (j : ℕ), Summable (fun k => (b j k : ℂ) * x k) := fun x j =>
    Summable.of_norm (hsum_norm x j)
  have hfin_bound : ∀ (x : SeqLp p) (J : Finset ℕ),
      ∑ j ∈ J, ‖∑' k, (b j k : ℂ) * x k‖ ^ p.toReal ≤ (C * ‖x‖) ^ p.toReal := fun x J => by
    have htsum_bd : ∑ j ∈ J, (∑' k, b j k * ‖x k‖) ^ p.toReal ≤ (C * ‖x‖) ^ p.toReal := by
      have hlim : Tendsto
          (fun M : ℕ => ∑ j ∈ J, (∑ k ∈ Finset.range M, b j k * ‖x k‖) ^ p.toReal)
          atTop (𝓝 (∑ j ∈ J, (∑' k, b j k * ‖x k‖) ^ p.toReal)) := by
        refine tendsto_sum_finset J fun j _ => ?_
        exact ((hsum_real x j).hasSum.tendsto_sum_nat).rpow_const (Or.inr hp_pos.le)
      refine le_of_tendsto hlim (.of_forall fun M => ?_)
      calc
        ∑ j ∈ J, (∑ k ∈ Finset.range M, b j k * ‖x k‖) ^ p.toReal
          ≤ C ^ p.toReal * ∑ k ∈ Finset.range M, ‖x k‖ ^ p.toReal :=
            hbound J (Finset.range M) (fun k => ‖x k‖) (fun _ => norm_nonneg _)
        _ ≤ C ^ p.toReal * ‖x‖ ^ p.toReal := by
            gcongr
            exact lp.sum_rpow_le_norm_rpow hp_pos x (Finset.range M)
        _ = (C * ‖x‖) ^ p.toReal := by rw [Real.mul_rpow hC (lp.norm_nonneg' x)]
    refine (Finset.sum_le_sum fun j _ => ?_).trans htsum_bd
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
    calc
      ‖∑' k, (b j k : ℂ) * x k‖ ≤ ∑' k, ‖(b j k : ℂ) * x k‖ :=
        norm_tsum_le_tsum_norm (hsum_norm x j)
      _ = ∑' k, b j k * ‖x k‖ := by
        congr 1; ext k
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb j k)]
  let Bfun : SeqLp p → SeqLp p := fun x =>
    ⟨fun j => ∑' k, (b j k : ℂ) * x k, memℓp_gen' (hfin_bound x)⟩
  let Blin : SeqLp p →ₗ[ℂ] SeqLp p :=
    { toFun := Bfun
      map_add' := fun x y => by
        ext j
        change ∑' k, (b j k : ℂ) * (x k + y k) =
          (∑' k, (b j k : ℂ) * x k) + ∑' k, (b j k : ℂ) * y k
        simp_rw [mul_add]
        exact (hsum_c x j).tsum_add (hsum_c y j)
      map_smul' := fun c x => by
        ext j
        change ∑' k, (b j k : ℂ) * (c * x k) = c * ∑' k, (b j k : ℂ) * x k
        simp_rw [mul_left_comm (b j _ : ℂ) c]
        exact tsum_mul_left }
  let B : SeqLp p →L[ℂ] SeqLp p :=
    LinearMap.mkContinuous Blin C fun x =>
      lp.norm_le_of_forall_sum_le hp_pos (mul_nonneg hC (lp.norm_nonneg' x)) (hfin_bound x)
  have hentry : ∀ j k, matrixEntry B j k = (b j k : ℂ) := fun j k => by
    rw [matrixEntry_def]
    change ∑' n, (b j n : ℂ) * basisVec p k n = (b j k : ℂ)
    rw [tsum_eq_single k]
    · simp [basisVec_apply]
    · intro n hn; simp [basisVec_apply, hn]
  refine ⟨B, ?_, LinearMap.mkContinuous_norm_le _ hC _, hentry⟩
  rw [isPositiveOperator_iff_hasNonnegEntries_of_ne_top hp_top, hasNonnegEntries_iff]
  intro j k
  rw [hentry j k]
  exact ⟨by simpa using hb j k, by simp⟩

private theorem exists_positiveOp_infty_of_row_sum {b : ℕ → ℕ → ℝ} (hb : ∀ j k, 0 ≤ b j k)
    (hrow : ∀ j, Summable (b j) ∧ ∑' k, b j k ≤ 1) :
    ∃ B : SeqLp ∞ →L[ℂ] SeqLp ∞,
      IsPositiveOperator B ∧ ‖B‖ ≤ 1 ∧ ∀ j k, matrixEntry B j k = (b j k : ℂ) := by
  have hsum_norm : ∀ (x : SeqLp ∞) (j : ℕ), Summable (fun k => ‖(b j k : ℂ) * x k‖) :=
    fun x j => by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((hrow j).1.mul_right ‖x‖)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb j k)]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x k) (hb j k)
  have hsum_c : ∀ (x : SeqLp ∞) (j : ℕ), Summable (fun k => (b j k : ℂ) * x k) := fun x j =>
    Summable.of_norm (hsum_norm x j)
  have hcoord_le : ∀ (x : SeqLp ∞) (j : ℕ), ‖∑' k, (b j k : ℂ) * x k‖ ≤ 1 * ‖x‖ := fun x j => by
    calc
      ‖∑' k, (b j k : ℂ) * x k‖
        ≤ ∑' k, ‖(b j k : ℂ) * x k‖ := norm_tsum_le_tsum_norm (hsum_norm x j)
      _ ≤ ∑' k, b j k * ‖x‖ := by
          refine Summable.tsum_le_tsum (fun k => ?_) (hsum_norm x j) ((hrow j).1.mul_right ‖x‖)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb j k)]
          exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x k) (hb j k)
      _ = (∑' k, b j k) * ‖x‖ := tsum_mul_right
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hrow j).2 (lp.norm_nonneg' x)
  let Bfun : SeqLp ∞ → SeqLp ∞ := fun x =>
    ⟨fun j => ∑' k, (b j k : ℂ) * x k, memℓp_infty ⟨1 * ‖x‖, by
      rintro _ ⟨j, rfl⟩; exact hcoord_le x j⟩⟩
  let Blin : SeqLp ∞ →ₗ[ℂ] SeqLp ∞ :=
    { toFun := Bfun
      map_add' := fun x y => by
        ext j
        change ∑' k, (b j k : ℂ) * (x k + y k) =
          (∑' k, (b j k : ℂ) * x k) + ∑' k, (b j k : ℂ) * y k
        simp_rw [mul_add]
        exact (hsum_c x j).tsum_add (hsum_c y j)
      map_smul' := fun c x => by
        ext j
        change ∑' k, (b j k : ℂ) * (c * x k) = c * ∑' k, (b j k : ℂ) * x k
        simp_rw [mul_left_comm (b j _ : ℂ) c]
        exact tsum_mul_left }
  let B : SeqLp ∞ →L[ℂ] SeqLp ∞ :=
    LinearMap.mkContinuous Blin 1 fun x =>
      lp.norm_le_of_forall_le (mul_nonneg zero_le_one (lp.norm_nonneg' x)) (hcoord_le x)
  have hentry : ∀ j k, matrixEntry B j k = (b j k : ℂ) := fun j k => by
    rw [matrixEntry_def]
    change ∑' n, (b j n : ℂ) * basisVec ∞ k n = (b j k : ℂ)
    rw [tsum_eq_single k]
    · simp [basisVec_apply]
    · intro n hn; simp [basisVec_apply, hn]
  refine ⟨B, ?_, LinearMap.mkContinuous_norm_le _ zero_le_one _, hentry⟩
  rw [isPositiveOperator_iff, hasNonnegEntries_iff, isMatrixRepresented_iff]
  refine ⟨fun j k => ?_, fun x j => ?_⟩
  · rw [hentry j k]
    exact ⟨by simpa using hb j k, by simp⟩
  · have hhs := (hsum_c x j).hasSum
    refine hhs.congr_fun fun k => ?_
    rw [hentry j k]

/-! ### 4. Bounded Positive Operators and Full-Range Maurey Factorization (`0 < q ≤ p ≤ ∞`) -/

/-- A bounded positive matrix-represented linear operator $A : \ell_p \to \ell_q$ for any
$0 < q \le \infty$ and $1 \le p \le \infty$ (covering the quasi-Banach regime $0 < q < 1$ as well
as the Banach regime $1 \le q \le \infty$). -/
structure BoundedPositiveOp (p q : ℝ≥0∞) [Fact (1 ≤ p)] (hq : q ≠ 0) where
  /-- The underlying $\mathbb{C}$-linear map $\ell_p \to \ell_q$. -/
  toLinearMap : SeqLp p →ₗ[ℂ] SeqLp q
  /-- Existence of a finite operator quasi-norm bound $\|A x\|_q \le C \|x\|_p$. -/
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : SeqLp p, ‖toLinearMap x‖ ≤ C * ‖x‖
  /-- Every matrix entry $a_{j,k} = (A e_k)_j$ is a non-negative real number. -/
  entries_nonneg : ∀ j k : ℕ,
    0 ≤ (toLinearMap (basisVec p k) j).re ∧ (toLinearMap (basisVec p k) j).im = 0
  /-- Matrix representation $(A x)_j = \sum_{k=0}^\infty a_{j,k} x_k$ for every $x \in \ell_p$. -/
  matrix_rep : ∀ (x : SeqLp p) (j : ℕ),
    HasSum (fun k : ℕ => toLinearMap (basisVec p k) j * x k) (toLinearMap x j)

/-- The operator quasi-norm $\|A\|_{p,q} = \inf \{C \ge 0 : \|A x\|_q \le C \|x\|_p\}$. -/
noncomputable def BoundedPositiveOp.opQuasiNorm {p q : ℝ≥0∞} [Fact (1 ≤ p)] {hq : q ≠ 0}
    (A : BoundedPositiveOp p q hq) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ x : SeqLp p, ‖A.toLinearMap x‖ ≤ C * ‖x‖}

theorem BoundedPositiveOp.opQuasiNorm_nonneg {p q : ℝ≥0∞} [Fact (1 ≤ p)] {hq : q ≠ 0}
    (A : BoundedPositiveOp p q hq) :
    0 ≤ A.opQuasiNorm :=
  Real.sInf_nonneg fun _ hC => hC.1

theorem BoundedPositiveOp.le_opQuasiNorm {p q : ℝ≥0∞} [Fact (1 ≤ p)] {hq : q ≠ 0}
    (A : BoundedPositiveOp p q hq) (x : SeqLp p) :
    ‖A.toLinearMap x‖ ≤ A.opQuasiNorm * ‖x‖ := by
  rcases eq_or_lt_of_le (lp.norm_nonneg' x) with hx0 | hxpos
  · have hx : x = 0 := lp.norm_eq_zero_iff.1 hx0.symm
    rw [hx, map_zero, lp.norm_zero, lp.norm_zero, mul_zero]
  · have hle : ‖A.toLinearMap x‖ / ‖x‖ ≤ A.opQuasiNorm := by
      refine le_csInf A.bounded fun C hC => ?_
      exact (div_le_iff₀ hxpos).2 (hC.2 x)
    exact (div_le_iff₀ hxpos).1 hle

theorem BoundedPositiveOp.opQuasiNorm_le_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] {hq : q ≠ 0}
    (A : BoundedPositiveOp p q hq) {C : ℝ} (hC : 0 ≤ C) :
    A.opQuasiNorm ≤ C ↔ ∀ x : SeqLp p, ‖A.toLinearMap x‖ ≤ C * ‖x‖ := by
  constructor
  · intro hAC x
    exact (A.le_opQuasiNorm x).trans (mul_le_mul_of_nonneg_right hAC (lp.norm_nonneg' x))
  · intro hx
    exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨hC, hx⟩

/-- Embed a Banach positive continuous linear operator $A \in \mathcal{B}(\ell_p, \ell_q)$
($1 \le p, q \le \infty$) into `BoundedPositiveOp`. -/
def BoundedPositiveOp.ofCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsPositiveOperator A) :
    BoundedPositiveOp p q (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' where
  toLinearMap := A.toLinearMap
  bounded := ⟨‖A‖, norm_nonneg A, fun x => A.le_opNorm x⟩
  entries_nonneg := fun j k => by
    simpa only [matrixEntry_def, ContinuousLinearMap.coe_coe] using
      ((hasNonnegEntries_iff A).1 ((isPositiveOperator_iff A).1 hA).1) j k
  matrix_rep := fun x j => by
    simpa only [matrixEntry_def, ContinuousLinearMap.coe_coe] using
      ((isMatrixRepresented_iff A).1 ((isPositiveOperator_iff A).1 hA).2) x j

@[simp]
theorem BoundedPositiveOp.opQuasiNorm_ofCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsPositiveOperator A) :
    (BoundedPositiveOp.ofCLM hA).opQuasiNorm = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · rw [BoundedPositiveOp.opQuasiNorm_le_iff _ (norm_nonneg A)]
    exact fun x => A.le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound A (BoundedPositiveOp.ofCLM hA).opQuasiNorm_nonneg ?_
    exact fun x => (BoundedPositiveOp.ofCLM hA).le_opQuasiNorm x

/-- A Maurey factorization $A = \mathrm{diag}(d) \circ B$ of a bounded positive operator
$A : \ell_p \to \ell_q$ in the full range $0 < q \le p \le \infty$, $p \ge 1$, where
$B \in \mathcal{B}(\ell_p, \ell_p)$ is positive and $d \in \ell_r^+$ with $1/r = 1/q - 1/p$. -/
structure MaureyFactorizationGeneral {p q r : ℝ≥0∞} [Fact (1 ≤ p)] {hq : q ≠ 0}
    (h : IsDiffExponent p q r) (A : BoundedPositiveOp p q hq) where
  /-- The diagonal weight sequence $d \in \ell_r$. -/
  d : SeqLp r
  /-- The diagonal weight sequence $d$ has non-negative entries. -/
  d_nonneg : IsNonnegSeq d
  /-- The bounded linear operator $B \in \mathcal{B}(\ell_p, \ell_p)$. -/
  B : SeqLp p →L[ℂ] SeqLp p
  /-- The operator $B$ is a positive matrix-represented operator. -/
  B_pos : IsPositiveOperator B
  /-- The pointwise factorization $A x = \mathrm{diag}(d)(B x)$ for all $x \in \ell_p$. -/
  apply_eq : ∀ x : SeqLp p, diagSeq hq h d (B x) = A.toLinearMap x

theorem MaureyFactorizationGeneral.norm_op_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] {hq : q ≠ 0}
    {h : IsDiffExponent p q r} {A : BoundedPositiveOp p q hq}
    (F : MaureyFactorizationGeneral h A) :
    A.opQuasiNorm ≤ ‖F.d‖ * ‖F.B‖ := by
  rw [A.opQuasiNorm_le_iff (mul_nonneg (lp.norm_nonneg' F.d) (norm_nonneg F.B))]
  intro x
  rw [← F.apply_eq x]
  calc
    ‖diagSeq hq h F.d (F.B x)‖ ≤ ‖F.d‖ * ‖F.B x‖ := norm_diagSeq_le hq h F.d (F.B x)
    _ ≤ ‖F.d‖ * (‖F.B‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (F.B.le_opNorm x) (lp.norm_nonneg' F.d)
    _ = (‖F.d‖ * ‖F.B‖) * ‖x‖ := by ring

private noncomputable def oneSeqInfty : SeqLp ∞ :=
  ⟨fun _ => (1 : ℂ), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩

private theorem norm_oneSeqInfty : ‖oneSeqInfty‖ = 1 := by
  refine le_antisymm ?_ ?_
  · exact lp.norm_le_of_forall_le zero_le_one fun _ => by simp [oneSeqInfty]
  · simpa [oneSeqInfty] using lp.norm_apply_le_norm ENNReal.top_ne_zero oneSeqInfty 0

/-- **Theorem 3 (Maurey, existence with sharp bound, full range $0 < q \le p \le \infty$,
$p \ge 1$)**: Every bounded positive operator $A : \ell_p \to \ell_q$ admits a factorization
$A = \mathrm{diag}(d) \circ B$ with $d \in \ell_r^+$, $B \in \mathcal{B}(\ell_p, \ell_p)^+$, and
$\|d\|_r \|B\|_{p,p} \le \|A\|_{p,q}$. -/
theorem exists_maureyFactorizationGeneral_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] {hq : q ≠ 0}
    (hqp : q ≤ p) (h : IsDiffExponent p q r) (A : BoundedPositiveOp p q hq) :
    ∃ F : MaureyFactorizationGeneral h A, ‖F.d‖ * ‖F.B‖ ≤ A.opQuasiNorm := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rcases eq_or_lt_of_le hqp with rfl | hqp_lt
  · -- Case 1: `q = p` (so `r = ∞`)
    have hr_top : r = ∞ := by
      have hinv : r⁻¹ + q⁻¹ = q⁻¹ := (isDiffExponent_iff q q r).1 h
      have hq_inv_ne_top : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hq
      have hr_inv : r⁻¹ = 0 :=
        (ENNReal.add_left_inj hq_inv_ne_top).1 (hinv.trans (zero_add _).symm)
      exact ENNReal.inv_eq_zero.1 hr_inv
    subst hr_top
    let B : SeqLp q →L[ℂ] SeqLp q :=
      LinearMap.mkContinuous A.toLinearMap A.opQuasiNorm A.le_opQuasiNorm
    have hB_pos : IsPositiveOperator B := by
      rw [isPositiveOperator_iff, hasNonnegEntries_iff, isMatrixRepresented_iff]
      refine ⟨fun j k => ?_, fun x j => ?_⟩
      · simpa only [matrixEntry_def, B, LinearMap.mkContinuous_apply] using A.entries_nonneg j k
      · simpa only [matrixEntry_def, B, LinearMap.mkContinuous_apply] using A.matrix_rep x j
    have hone_nn : IsNonnegSeq oneSeqInfty := by
      rw [isNonnegSeq_iff]
      intro _
      exact ⟨by simp [oneSeqInfty], by simp [oneSeqInfty]⟩
    refine ⟨⟨oneSeqInfty, hone_nn, B, hB_pos, fun x => ?_⟩, ?_⟩
    · ext j
      simp [diagSeq_apply, oneSeqInfty, B]
    · rw [norm_oneSeqInfty, one_mul]
      exact LinearMap.mkContinuous_norm_le _ A.opQuasiNorm_nonneg A.le_opQuasiNorm
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · -- Case 2: `p = ∞` and `0 < q < ∞` (so `r = q`)
      have hrq : r = q := inv_injective (by simpa [isDiffExponent_iff] using h)
      subst hrq
      let d : SeqLp r := A.toLinearMap oneSeqInfty
      have hhasSum_d : ∀ j : ℕ,
          HasSum (fun k : ℕ => A.toLinearMap (basisVec ∞ k) j) (d j) := fun j => by
        simpa [d, oneSeqInfty] using A.matrix_rep oneSeqInfty j
      have hhasSum_re : ∀ j : ℕ,
          HasSum (fun k : ℕ => (A.toLinearMap (basisVec ∞ k) j).re) (d j).re := fun j =>
        (hhasSum_d j).map Complex.reCLM Complex.reCLM.continuous
      have hhasSum_im : ∀ j : ℕ, HasSum (fun _ : ℕ => (0 : ℝ)) (d j).im := fun j =>
        ((hhasSum_d j).map Complex.imCLM Complex.imCLM.continuous).congr_fun fun k =>
          ((A.entries_nonneg j k).2).symm
      have hd_nonneg : IsNonnegSeq d := by
        rw [isNonnegSeq_iff]
        intro j
        exact ⟨by
            rw [← (hhasSum_re j).tsum_eq]
            exact tsum_nonneg fun k => (A.entries_nonneg j k).1,
          (hhasSum_im j).unique hasSum_zero⟩
      let a : ℕ → ℕ → ℝ := fun j k => (A.toLinearMap (basisVec ∞ k) j).re
      let b : ℕ → ℕ → ℝ := fun j k => if (d j).re = 0 then 0 else a j k / (d j).re
      have hb_nonneg : ∀ j k, 0 ≤ b j k := fun j k => by
        dsimp [b]
        split_ifs
        · exact le_rfl
        · exact div_nonneg (A.entries_nonneg j k).1 (hd_nonneg.re_nonneg j)
      have hrow : ∀ j, Summable (b j) ∧ ∑' k, b j k ≤ 1 := fun j => by
        dsimp [b]
        split_ifs with hd0
        · exact ⟨summable_zero, by simp⟩
        · have hhs : HasSum (fun k => a j k / (d j).re) ((d j).re / (d j).re) :=
            (hhasSum_re j).div_const (d j).re
          rw [div_self hd0] at hhs
          exact ⟨hhs.summable, hhs.tsum_eq.le⟩
      obtain ⟨B, hB_pos, hB_norm, hB_entry⟩ := exists_positiveOp_infty_of_row_sum hb_nonneg hrow
      have hdb : ∀ j k, d j * (b j k : ℂ) = A.toLinearMap (basisVec ∞ k) j := fun j k => by
        have hA_real : A.toLinearMap (basisVec ∞ k) j = (a j k : ℂ) := by
          apply Complex.ext
          · simp [a]
          · simp [(A.entries_nonneg j k).2]
        rw [hd_nonneg.eq_ofReal j, hA_real, ← Complex.ofReal_mul]
        congr 1
        dsimp [b]
        split_ifs with hd0
        · rw [hd0, zero_mul]
          have hle : a j k ≤ (d j).re :=
            le_hasSum (hhasSum_re j) k fun n _ => (A.entries_nonneg j n).1
          rw [hd0] at hle
          exact (le_antisymm hle (A.entries_nonneg j k).1).symm
        · exact mul_div_cancel₀ _ hd0
      have hB_rep : IsMatrixRepresented B := ((isPositiveOperator_iff B).1 hB_pos).2
      refine ⟨⟨d, hd_nonneg, B, hB_pos, fun x => ?_⟩, ?_⟩
      · ext j
        rw [diagSeq_apply, hB_rep.apply_eq_tsum x j, ← tsum_mul_left]
        have hfun : (fun k => d j * (matrixEntry B j k * x k)) =
            (fun k => A.toLinearMap (basisVec ∞ k) j * x k) := by
          ext k
          rw [hB_entry j k, ← mul_assoc, hdb j k]
        rw [hfun]
        exact (A.matrix_rep x j).tsum_eq
      · calc
          ‖d‖ * ‖B‖ ≤ ‖d‖ * 1 := mul_le_mul_of_nonneg_left hB_norm (lp.norm_nonneg' d)
          _ = ‖A.toLinearMap oneSeqInfty‖ := mul_one _
          _ ≤ A.opQuasiNorm * ‖oneSeqInfty‖ := A.le_opQuasiNorm oneSeqInfty
          _ = A.opQuasiNorm := by rw [norm_oneSeqInfty, mul_one]
    · -- Case 3: `0 < q < p < ∞`, `1 ≤ p`
      have hq_top : q ≠ ∞ := (hqp_lt.trans_le le_top).ne
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq hq_top
      have hp_ge_one : 1 ≤ p.toReal := by
        have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal :=
          (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).2 Fact.out
        simpa using h1
      have hqp_real : q.toReal < p.toReal := (ENNReal.toReal_lt_toReal hq_top hp_top).2 hqp_lt
      have hdiff : r⁻¹ + p⁻¹ = q⁻¹ := (isDiffExponent_iff p q r).1 h
      have hr0 : r ≠ 0 := by
        intro hr
        have : q⁻¹ = ∞ := by rw [← hdiff, hr, ENNReal.inv_zero, top_add]
        exact hq (ENNReal.inv_eq_top.1 this)
      have hr_top : r ≠ ∞ := by
        intro hr
        have : p = q := inv_injective (by simpa [hr] using hdiff)
        exact hqp_lt.ne' this
      have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
      have hr_real : r.toReal = (q.toReal⁻¹ - p.toReal⁻¹)⁻¹ := by
        have h1 : (r⁻¹ + p⁻¹).toReal = (q⁻¹).toReal := congrArg ENNReal.toReal hdiff
        rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hr0) (ENNReal.inv_ne_top.2 hp0),
          ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv] at h1
        have h2 : r.toReal⁻¹ = q.toReal⁻¹ - p.toReal⁻¹ := eq_sub_of_add_eq h1
        rw [← inv_inv r.toReal, h2]
      let a : ℕ → ℕ → ℝ := fun j k => (A.toLinearMap (basisVec p k) j).re
      have ha_nonneg : ∀ j k, 0 ≤ a j k := fun j k => (A.entries_nonneg j k).1
      have hA_real : ∀ j k, A.toLinearMap (basisVec p k) j = (a j k : ℂ) := fun j k => by
        apply Complex.ext
        · simp [a]
        · simp [(A.entries_nonneg j k).2]
      have hfin_bound : ∀ (N : ℕ) (x : Fin N → ℝ), (∀ k, 0 ≤ x k) →
          ∑ j : Fin N, (∑ k : Fin N, a j.1 k.1 * x k) ^ q.toReal ≤
            A.opQuasiNorm ^ q.toReal * (∑ k : Fin N, x k ^ p.toReal) ^ (q.toReal / p.toReal) := by
        intro N x hx
        let f : ℕ → ℂ := fun k => if hk : k < N then (x ⟨k, hk⟩ : ℂ) else 0
        let v : SeqLp p := ∑ k ∈ Finset.range N, lp.single p k (f k)
        have hv_norm : ‖v‖ ^ p.toReal = ∑ k : Fin N, x k ^ p.toReal := by
          rw [lp.norm_sum_single hp_pos f (Finset.range N)]
          symm
          refine sum_fin_eq_range (fun k => x k ^ p.toReal) (fun k => ‖f k‖ ^ p.toReal) ?_
          intro k hk
          simp [f, hk, Real.norm_of_nonneg (hx ⟨k, hk⟩)]
        have hv_apply : ∀ j : Fin N,
            A.toLinearMap v j.1 = ((∑ k : Fin N, a j.1 k.1 * x k : ℝ) : ℂ) := fun j => by
          have h1 : A.toLinearMap v =
              ∑ k ∈ Finset.range N, A.toLinearMap (lp.single p k (f k)) := map_sum ..
          rw [h1, lp.coeFn_sum, Finset.sum_apply, Complex.ofReal_sum]
          symm
          refine sum_fin_eq_range (fun k => ((a j.1 k.1 * x k : ℝ) : ℂ))
            (fun k => A.toLinearMap (lp.single p k (f k)) j.1) ?_
          intro k hk
          rw [single_eq_smul_basisVec, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            hA_real j.1 k]
          simp [f, hk, mul_comm]
        have hsum_Av : ∑ j : Fin N, (∑ k : Fin N, a j.1 k.1 * x k) ^ q.toReal =
            ∑ j ∈ Finset.range N, ‖A.toLinearMap v j‖ ^ q.toReal := by
          refine sum_fin_eq_range (fun j => (∑ k : Fin N, a j.1 k.1 * x k) ^ q.toReal)
            (fun j => ‖A.toLinearMap v j‖ ^ q.toReal) ?_
          intro j hj
          have hnn : 0 ≤ ∑ k : Fin N, a j k.1 * x k :=
            Finset.sum_nonneg fun k _ => mul_nonneg (ha_nonneg j k.1) (hx k)
          rw [hv_apply ⟨j, hj⟩, Complex.norm_real, Real.norm_of_nonneg hnn]
        rw [hsum_Av]
        calc
          ∑ j ∈ Finset.range N, ‖A.toLinearMap v j‖ ^ q.toReal
            ≤ ‖A.toLinearMap v‖ ^ q.toReal :=
              lp.sum_rpow_le_norm_rpow hq_pos (A.toLinearMap v) (Finset.range N)
          _ ≤ (A.opQuasiNorm * ‖v‖) ^ q.toReal :=
              Real.rpow_le_rpow (lp.norm_nonneg' _) (A.le_opQuasiNorm v) hq_pos.le
          _ = A.opQuasiNorm ^ q.toReal * ‖v‖ ^ q.toReal :=
              Real.mul_rpow A.opQuasiNorm_nonneg (lp.norm_nonneg' v)
          _ = A.opQuasiNorm ^ q.toReal *
                (∑ k : Fin N, x k ^ p.toReal) ^ (q.toReal / p.toReal) := by
              congr 1
              rw [← hv_norm, ← Real.rpow_mul (lp.norm_nonneg' v), mul_div_cancel₀ _ hp_pos.ne']
      obtain ⟨dR, b, hdR_nonneg, hb_nonneg, hdb, hdR_sum, hdR_tsum, hb_bd⟩ :=
        exists_matrix_factorization_of_lt hp_ge_one hq_pos hqp_real A.opQuasiNorm_nonneg
          a ha_nonneg hfin_bound
      rw [← hr_real] at hdR_sum hdR_tsum
      have hd_mem : Memℓp (fun j => (dR j : ℂ)) r := by
        refine memℓp_gen (p := r) ?_
        simpa only [Complex.norm_real, Real.norm_of_nonneg (hdR_nonneg _)] using hdR_sum
      let d : SeqLp r := ⟨fun j => (dR j : ℂ), hd_mem⟩
      have hd_nonneg : IsNonnegSeq d := by
        rw [isNonnegSeq_iff]
        intro j
        exact ⟨by simpa [d] using hdR_nonneg j, by simp [d]⟩
      have hd_norm : ‖d‖ ≤ 1 := by
        refine lp.norm_le_of_tsum_le hr_pos zero_le_one ?_
        have hdj : ∀ j, ‖d j‖ ^ r.toReal = dR j ^ r.toReal := fun j => by
          change ‖(dR j : ℂ)‖ ^ r.toReal = dR j ^ r.toReal
          rw [Complex.norm_real, Real.norm_of_nonneg (hdR_nonneg j)]
        simpa only [hdj, Real.one_rpow] using hdR_tsum
      obtain ⟨B, hB_pos, hB_norm, hB_entry⟩ :=
        exists_positiveOp_of_matrix_bound hp_top A.opQuasiNorm_nonneg b hb_nonneg hb_bd
      have hB_rep : IsMatrixRepresented B := ((isPositiveOperator_iff B).1 hB_pos).2
      refine ⟨⟨d, hd_nonneg, B, hB_pos, fun x => ?_⟩, ?_⟩
      · ext j
        rw [diagSeq_apply, hB_rep.apply_eq_tsum x j, ← tsum_mul_left]
        have hfun : (fun k => d j * (matrixEntry B j k * x k)) =
            (fun k => A.toLinearMap (basisVec p k) j * x k) := by
          ext k
          rw [hB_entry j k, ← mul_assoc, hA_real j k]
          change ((dR j : ℂ) * (b j k : ℂ)) * x k = (a j k : ℂ) * x k
          rw [← Complex.ofReal_mul, hdb j k]
        rw [hfun]
        exact (A.matrix_rep x j).tsum_eq
      · calc
          ‖d‖ * ‖B‖ ≤ 1 * A.opQuasiNorm :=
            mul_le_mul hd_norm hB_norm (norm_nonneg B) zero_le_one
          _ = A.opQuasiNorm := one_mul _

/-- **Theorem 3 (Maurey, infimum formula, full range $0 < q \le p \le \infty$, $p \ge 1$)**:
For every bounded positive operator $A : \ell_p \to \ell_q$ with $0 < q \le p \le \infty$,
$p \ge 1$, and $1/r = 1/q - 1/p$,
$$\|A\|_{p,q} = \inf \|d\|_r \cdot \|B\|_{p,p},$$
where the infimum is taken over all factorizations $A = \mathrm{diag}(d) \circ B$. -/
theorem maurey_factorization_general_inf {p q r : ℝ≥0∞} [Fact (1 ≤ p)] {hq : q ≠ 0}
    (hqp : q ≤ p) (h : IsDiffExponent p q r) (A : BoundedPositiveOp p q hq) :
    A.opQuasiNorm = ⨅ F : MaureyFactorizationGeneral h A, ‖F.d‖ * ‖F.B‖ := by
  obtain ⟨F₀, hF₀⟩ := exists_maureyFactorizationGeneral_le hqp h A
  have : Nonempty (MaureyFactorizationGeneral h A) := ⟨F₀⟩
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun F => F.norm_op_le
  · have hbdd : BddBelow (Set.range fun F : MaureyFactorizationGeneral h A => ‖F.d‖ * ‖F.B‖) :=
      ⟨0, by rintro _ ⟨F, rfl⟩; exact mul_nonneg (lp.norm_nonneg' F.d) (norm_nonneg F.B)⟩
    exact (ciInf_le hbdd F₀).trans hF₀

/-! ### 5. Banach-Space Theorem 3 (`1 ≤ q ≤ p ≤ ∞`) -/

/-- **Theorem 3 (Maurey, Banach-space existence with sharp bound, $1 \le q \le p \le \infty$)**:
Every positive operator $A \in \mathcal{B}(\ell_p, \ell_q)$ admits a factorization $A = D B$ with
$D = \mathrm{diag}(d)$, $d \in \ell_r^+$, $B \in \mathcal{B}(\ell_p, \ell_p)^+$, and
$\|d\|_r \|B\|_{p,p} \le \|A\|_{p,q}$. -/
theorem exists_maureyFactorization_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (h : IsDiffExponent p q r)
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsPositiveOperator A) :
    ∃ F : MaureyFactorization h A, ‖F.d‖ * ‖F.B‖ ≤ ‖A‖ := by
  obtain ⟨F, hF⟩ := exists_maureyFactorizationGeneral_le hqp h (BoundedPositiveOp.ofCLM hA)
  rw [BoundedPositiveOp.opQuasiNorm_ofCLM] at hF
  have hcomp : (diagOp p q r h F.d).comp F.B = A := by
    ext x j
    have hxj := congrArg (fun y : SeqLp q => y j) (F.apply_eq x)
    simpa only [ContinuousLinearMap.comp_apply, diagOp_apply, diagSeq_apply,
      BoundedPositiveOp.ofCLM, ContinuousLinearMap.coe_coe] using hxj
  exact ⟨⟨F.d, F.d_nonneg, F.B, F.B_pos, hcomp⟩, hF⟩

/-- Every positive operator $A \in \mathcal{B}(\ell_p, \ell_q)$ ($1 \le q \le p \le \infty$) admits
at least one Maurey factorization $A = D B$. -/
theorem maurey_factorization_nonempty {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (h : IsDiffExponent p q r)
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsPositiveOperator A) :
    Nonempty (MaureyFactorization h A) :=
  let ⟨F, _⟩ := exists_maureyFactorization_le hqp h hA
  ⟨F⟩

/-- **Theorem 3 (Maurey, infimum formula, $1 \le q \le p \le \infty$)**:
For every positive operator $A \in \mathcal{B}(\ell_p, \ell_q)$ with $1 \le q \le p \le \infty$
and $1/r = 1/q - 1/p$,
$$\|A\|_{p,q} = \inf \|d\|_r \cdot \|B\|_{p,p},$$
where the infimum is taken over all Maurey factorizations $A = \mathrm{diag}(d) \circ B$. -/
theorem maurey_factorization_inf {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (h : IsDiffExponent p q r)
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsPositiveOperator A) :
    ‖A‖ = ⨅ F : MaureyFactorization h A, ‖F.d‖ * ‖F.B‖ := by
  obtain ⟨F₀, hF₀⟩ := exists_maureyFactorization_le hqp h hA
  have : Nonempty (MaureyFactorization h A) := ⟨F₀⟩
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun F => F.norm_op_le
  · have hbdd : BddBelow (Set.range fun F : MaureyFactorization h A => ‖F.d‖ * ‖F.B‖) :=
      ⟨0, by rintro _ ⟨F, rfl⟩; exact mul_nonneg (lp.norm_nonneg' F.d) (norm_nonneg F.B)⟩
    exact (ciInf_le hbdd F₀).trans hF₀

end Papers.arxiv_1208_3246
