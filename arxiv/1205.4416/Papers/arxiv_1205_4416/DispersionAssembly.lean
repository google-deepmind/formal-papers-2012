/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.FourierCircleMethod
public import Papers.arxiv_1205_4416.LocalAnalysis
public import Papers.arxiv_1205_4416.MinorArcDispersion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 8–9: Combined Diagonal and Off-Diagonal Dispersion Assembly

Combines `minorArc_pairExpSum_dispersion_mod`, `norm_pairExpSum_le_card`, and
`offdiag_pairExpSum_sum_le` to bound the coprime-residue $L^2$ dispersion sum at
$q = q_0 u_0$ ($\gcd(q_0, u_0) = 1$) in terms of the diagonal term $u_0$ and the
Ramanujan-sum divisor-saved off-diagonal term $2 d(u_0) L$.
-/

public section

namespace Papers.arxiv_1205_4416

/-- **Combined Diagonal + Off-Diagonal Pair-Sum Dispersion Bound (`Apoll19.tex`, §§8–9)**:
For $q = q_0 u_0$ with $\gcd(q_0, u_0) = 1$, weights $\|w_f\| \le W_{\max}$, curvature
differences $|a_{f'} - a_f| \le L$, and multiplicity $\le M_a$ per curvature value,
$$
\sum_{(r, q_0 u_0) = 1} \left\|\sum_{f \in F} w_f \, \mathcal{S}_f(q_0, r u_0; n_f, m_f) \,
  e_{q_0 u_0}(-r a_f)\right\|^2 \le
  W_{\max}^2 \, |F| \, M_a \, q_0 \, (u_0 + 2 d(u_0) L).
$$ -/
theorem dispersion_diag_offdiag_bound {ι : Type*} (F : Finset ι)
    {q₀ u₀ : ℕ} (hq₀ : 1 ≤ q₀) (hu₀ : 1 ≤ u₀) (hcop : Nat.Coprime q₀ u₀)
    (A B C a n m : ι → ℤ) (w : ι → ℂ) (W_max : ℝ) (L M_a : ℕ)
    (hW_nn : 0 ≤ W_max)
    (hW : ∀ f ∈ F, ‖w f‖ ≤ W_max)
    (hdiff : ∀ f ∈ F, ∀ f' ∈ F, (a f' - a f).natAbs ≤ L)
    (hmult : ∀ a₀ : ℤ, (F.filter (fun f ↦ a f = a₀)).card ≤ M_a) :
    ∑ r ∈ (Finset.range (q₀ * u₀)).filter (fun r ↦ Nat.Coprime r (q₀ * u₀)),
      ‖∑ f ∈ F, w f * expSumQuad (A f) (B f) (C f) q₀ ((r : ℤ) * (u₀ : ℤ)) (n f) (m f) *
        addCharMod (q₀ * u₀) (-(r : ℤ) * a f)‖ ^ 2 ≤
      W_max ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) *
        ((u₀ : ℝ) + 2 * (u₀.divisors.card : ℝ) * (L : ℝ)) := by
  classical
  let pairBound : ι → ι → ℝ := fun f f' ↦
    ‖pairExpSum (q₀ * u₀) q₀ (A f) (B f) (C f) (a f)
      (A f') (B f') (C f') (a f') (n f) (m f) (n f') (m f') (u₀ : ℤ)‖
  let D_bound : ℝ := W_max ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) * (u₀ : ℝ)
  let O_bound : ℝ :=
    W_max ^ 2 * (2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) * (u₀.divisors.card : ℝ) * (L : ℝ))
  have hw_pair : ∀ f ∈ F, ∀ f' ∈ F, ‖w f‖ * ‖w f'‖ ≤ W_max ^ 2 := by
    intro f hf f' hf'
    calc ‖w f‖ * ‖w f'‖ ≤ W_max * W_max :=
          mul_le_mul (hW f hf) (hW f' hf') (norm_nonneg _) hW_nn
      _ = W_max ^ 2 := (sq W_max).symm
  have hdiag :
      ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
        ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2 ≤ D_bound := by
    have h1 :
        ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
          ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2 ≤
        ∑ _p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
          W_max ^ 2 * ((q₀ * u₀ : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hmem := Finset.mem_product.mp (Finset.filter_subset _ _ hp)
      have hpb : pairBound p.1 p.2 ≤ ((q₀ * u₀ : ℕ) : ℝ) :=
        norm_pairExpSum_le_card (q₀ * u₀) hq₀ _ _ _ _ _ _ _ _ _ _ _ _ _
      exact mul_le_mul (hw_pair p.1 hmem.1 p.2 hmem.2) hpb
        (norm_nonneg _) (sq_nonneg W_max)
    have hcard :
        ((F ×ˢ F).filter (fun p ↦ a p.1 = a p.2)).card ≤ F.card * M_a := by
      have hsub : (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2) =
          F.biUnion (fun f ↦ (F.filter (fun f' ↦ a f' = a f)).map
            ⟨fun f' ↦ (f, f'), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) := by
        ext ⟨f, f'⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨hf, hf'⟩, heq⟩
          exact ⟨f, hf, f', ⟨hf', heq.symm⟩, rfl⟩
        · rintro ⟨g, hg, x, ⟨hx, heq⟩, hpair⟩
          rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
          exact ⟨⟨hg, hx⟩, heq.symm⟩
      rw [hsub]
      calc (F.biUnion (fun f ↦ (F.filter (fun f' ↦ a f' = a f)).map
              ⟨fun f' ↦ (f, f'), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩)).card
          ≤ ∑ f ∈ F, ((F.filter (fun f' ↦ a f' = a f)).map
              ⟨fun f' ↦ (f, f'), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩).card :=
            Finset.card_biUnion_le
        _ = ∑ f ∈ F, (F.filter (fun f' ↦ a f' = a f)).card := by
            refine Finset.sum_congr rfl fun f _ ↦ Finset.card_map _
        _ ≤ ∑ _f ∈ F, M_a := Finset.sum_le_sum fun f _ ↦ hmult (a f)
        _ = F.card * M_a := by rw [Finset.sum_const, smul_eq_mul]
    calc ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
          ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2
        ≤ ∑ _p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 = a p.2),
            W_max ^ 2 * ((q₀ * u₀ : ℕ) : ℝ) := h1
      _ = (((F ×ˢ F).filter (fun p ↦ a p.1 = a p.2)).card : ℝ) *
            (W_max ^ 2 * ((q₀ * u₀ : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((F.card * M_a : ℕ) : ℝ) * (W_max ^ 2 * ((q₀ * u₀ : ℕ) : ℝ)) := by
          gcongr
      _ = D_bound := by dsimp only [D_bound]; push_cast; ring
  have hoff :
      ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
        ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2 ≤ O_bound := by
    have h1 :
        ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
          ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2 ≤
        ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
          W_max ^ 2 * pairBound p.1 p.2 := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hmem := Finset.mem_product.mp (Finset.filter_subset _ _ hp)
      exact mul_le_mul_of_nonneg_right (hw_pair p.1 hmem.1 p.2 hmem.2) (norm_nonneg _)
    have h2 := offdiag_pairExpSum_sum_le F hq₀ hu₀ hcop A B C a n m L M_a hdiff hmult
    calc ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
          ‖w p.1‖ * ‖w p.2‖ * pairBound p.1 p.2
        ≤ ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2),
            W_max ^ 2 * pairBound p.1 p.2 := h1
      _ = W_max ^ 2 * ∑ p ∈ (F ×ˢ F).filter (fun p ↦ a p.1 ≠ a p.2), pairBound p.1 p.2 := by
          rw [← Finset.mul_sum]
      _ ≤ O_bound := mul_le_mul_of_nonneg_left h2 (sq_nonneg W_max)
  have hdisp := minorArc_pairExpSum_dispersion_mod F (q₀ * u₀) q₀ A B C a n m w (u₀ : ℤ)
    pairBound D_bound O_bound (fun _ _ _ _ ↦ le_rfl) hdiag hoff
  calc ∑ r ∈ (Finset.range (q₀ * u₀)).filter (fun r ↦ Nat.Coprime r (q₀ * u₀)),
          ‖∑ f ∈ F, w f * expSumQuad (A f) (B f) (C f) q₀ ((r : ℤ) * (u₀ : ℤ)) (n f) (m f) *
            addCharMod (q₀ * u₀) (-(r : ℤ) * a f)‖ ^ 2
      ≤ D_bound + O_bound := hdisp
    _ = W_max ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) *
          ((u₀ : ℝ) + 2 * (u₀.divisors.card : ℝ) * (L : ℝ)) := by
        dsimp only [D_bound, O_bound]; ring

/-- **Sections 8–9 Integrated Dyadic Pair-Sum Dispersion Bound (`thm:IQX`, `thm:IQM`)**:
Integrates `dispersion_diag_offdiag_bound` over $\beta \in [-B(q_0, u_0), B(q_0, u_0)]$ and sums
over coprime modulus factorizations $(q_0, u_0) \in Q_{\mathrm{pairs}}$. -/
theorem dispersion_dyadic_integral_bound {ι : Type*} (Q_pairs : Finset (ℕ × ℕ)) (F : Finset ι)
    (A B_f C_f a n m : ι → ℤ) (w : ℕ → ℕ → ι → ℝ → ℂ)
    (B W_max : ℕ → ℕ → ℝ) (L M_a : ℕ)
    (hQ : ∀ p ∈ Q_pairs, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2)
    (hB : ∀ p ∈ Q_pairs, 0 ≤ B p.1 p.2)
    (hW_nn : ∀ p ∈ Q_pairs, 0 ≤ W_max p.1 p.2)
    (hW : ∀ p ∈ Q_pairs, ∀ β ∈ Set.Icc (-B p.1 p.2) (B p.1 p.2),
      ∀ f ∈ F, ‖w p.1 p.2 f β‖ ≤ W_max p.1 p.2)
    (hdiff : ∀ f ∈ F, ∀ f' ∈ F, (a f' - a f).natAbs ≤ L)
    (hmult : ∀ a₀ : ℤ, (F.filter (fun f ↦ a f = a₀)).card ≤ M_a)
    (hint : ∀ p ∈ Q_pairs,
      IntervalIntegrable
        (fun β ↦ ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
          ‖∑ f ∈ F, w p.1 p.2 f β *
            expSumQuad (A f) (B_f f) (C_f f) p.1 ((r : ℤ) * (p.2 : ℤ)) (n f) (m f) *
            addCharMod (p.1 * p.2) (-(r : ℤ) * a f)‖ ^ 2)
        MeasureTheory.volume (-B p.1 p.2) (B p.1 p.2)) :
    ∑ p ∈ Q_pairs,
      ∫ β in (-B p.1 p.2)..(B p.1 p.2),
        ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
          ‖∑ f ∈ F, w p.1 p.2 f β *
            expSumQuad (A f) (B_f f) (C_f f) p.1 ((r : ℤ) * (p.2 : ℤ)) (n f) (m f) *
            addCharMod (p.1 * p.2) (-(r : ℤ) * a f)‖ ^ 2 ≤
      ∑ p ∈ Q_pairs,
        2 * B p.1 p.2 * W_max p.1 p.2 ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) *
          ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) := by
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rcases hQ p hp with ⟨hq₀, hu₀, hcop⟩
  have hBp : 0 ≤ B p.1 p.2 := hB p hp
  have hle_on : ∀ β ∈ Set.Icc (-B p.1 p.2) (B p.1 p.2),
      (∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
        ‖∑ f ∈ F, w p.1 p.2 f β *
          expSumQuad (A f) (B_f f) (C_f f) p.1 ((r : ℤ) * (p.2 : ℤ)) (n f) (m f) *
          addCharMod (p.1 * p.2) (-(r : ℤ) * a f)‖ ^ 2) ≤
      W_max p.1 p.2 ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) *
        ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) := by
    intro β hβ
    exact dispersion_diag_offdiag_bound F hq₀ hu₀ hcop A B_f C_f a n m
      (fun f ↦ w p.1 p.2 f β) (W_max p.1 p.2) L M_a (hW_nn p hp) (hW p hp β hβ) hdiff hmult
  calc ∫ β in (-B p.1 p.2)..(B p.1 p.2),
          ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
            ‖∑ f ∈ F, w p.1 p.2 f β *
              expSumQuad (A f) (B_f f) (C_f f) p.1 ((r : ℤ) * (p.2 : ℤ)) (n f) (m f) *
              addCharMod (p.1 * p.2) (-(r : ℤ) * a f)‖ ^ 2
      ≤ ∫ _β in (-B p.1 p.2)..(B p.1 p.2),
          W_max p.1 p.2 ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) *
            ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) :=
          intervalIntegral.integral_mono_on (by linarith) (hint p hp)
            intervalIntegrable_const hle_on
    _ = (B p.1 p.2 - (-B p.1 p.2)) *
          (W_max p.1 p.2 ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) *
            ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = 2 * B p.1 p.2 * W_max p.1 p.2 ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) *
          ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) := by ring

/-- **Section 9 Explicit Incomplete-Sum Dispersion Bound (`eq:cRsq2`–`eq:IQbnd2`, `thm:IQM`)**:
Combines `incomplete_sum_dispersion`, `norm_pairExpSum_le_card`, and `offdiag_pairExpSum_sum_le`
at $q = q_0 u_0$ ($\gcd(q_0, u_0) = 1$) with uniform Fourier coefficient bound
$\|w_f(u) \lambda_f(n, m; u)\| \le \Lambda_{\max}$, curvature spread $L$, and multiplicity $M_a$:
$$
\sum_{(r, q_0 u_0) = 1} \left\|\sum_{u \in U_{\mathrm{set}}} \sum_{f \in F}
  w_f(u) e_{q_0 u_0}(-r a_f) \sum_{(x,y) \in S_{f,u}} W_{f,u}(x,y) e_{q_0}(r u_0 f(x,y))\right\|^2
  \le |U_{\mathrm{set}}|^2 \Lambda_{\max}^2 |F| M_a q_0^5 (u_0 + 2 d(u_0) L).
$$ -/
theorem thm_9_1_incomplete_dispersion {ι ν : Type*} (U_set : Finset ν) (F : Finset ι)
    {q₀ u₀ : ℕ} (hq₀ : 1 ≤ q₀) (hu₀ : 1 ≤ u₀) (hcop : Nat.Coprime q₀ u₀)
    (A B C a : ι → ℤ)
    (S : ι → ν → Finset (ℤ × ℤ)) (W : ι → ν → ℤ × ℤ → ℂ) (w_f : ι → ν → ℂ)
    (Λ_max : ℝ) (L M_a : ℕ)
    (hΛ_nn : 0 ≤ Λ_max)
    (hΛ : ∀ u ∈ U_set, ∀ f ∈ F, ∀ n m : ℕ, n < q₀ → m < q₀ →
      ‖w_f f u * ∑ xy ∈ S f u, W f u xy *
        addCharMod q₀ (-((n : ℤ) * xy.1) - (m : ℤ) * xy.2)‖ ≤ Λ_max)
    (hdiff : ∀ f ∈ F, ∀ f' ∈ F, (a f' - a f).natAbs ≤ L)
    (hmult : ∀ a₀ : ℤ, (F.filter (fun f ↦ a f = a₀)).card ≤ M_a) :
    ∑ r ∈ (Finset.range (q₀ * u₀)).filter (fun r ↦ Nat.Coprime r (q₀ * u₀)),
      ‖∑ u ∈ U_set, ∑ f ∈ F, w_f f u * addCharMod (q₀ * u₀) (-(r : ℤ) * a f) *
        ∑ xy ∈ S f u, W f u xy *
          addCharMod q₀ ((r : ℤ) * (u₀ : ℤ) *
            (A f * xy.1 ^ 2 + 2 * B f * xy.1 * xy.2 + C f * xy.2 ^ 2))‖ ^ 2 ≤
      (U_set.card : ℝ) ^ 2 * Λ_max ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) ^ 5 *
        ((u₀ : ℝ) + 2 * (u₀.divisors.card : ℝ) * (L : ℝ)) := by
  classical
  let F' := F ×ˢ (Finset.range q₀ ×ˢ Finset.range q₀)
  let pairBound : ν → (ι × ℕ × ℕ) → (ι × ℕ × ℕ) → ℝ := fun _ x y ↦
    ‖pairExpSum (q₀ * u₀) q₀ (A x.1) (B x.1) (C x.1) (a x.1)
      (A y.1) (B y.1) (C y.1) (a y.1) (x.2.1 : ℤ) (x.2.2 : ℤ) (y.2.1 : ℤ) (y.2.2 : ℤ)
      (u₀ : ℤ)‖
  let D_bound : ℝ := Λ_max ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) ^ 5 * (u₀ : ℝ)
  let O_bound : ℝ :=
    Λ_max ^ 2 * (2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) ^ 5 * (u₀.divisors.card : ℝ) * (L : ℝ))
  have hΛ_pair : ∀ u ∈ U_set, ∀ x ∈ F', ∀ y ∈ F',
      ‖w_f x.1 u * ∑ xy ∈ S x.1 u, W x.1 u xy *
          addCharMod q₀ (-((x.2.1 : ℤ) * xy.1) - (x.2.2 : ℤ) * xy.2)‖ *
        ‖w_f y.1 u * ∑ xy ∈ S y.1 u, W y.1 u xy *
          addCharMod q₀ (-((y.2.1 : ℤ) * xy.1) - (y.2.2 : ℤ) * xy.2)‖ ≤ Λ_max ^ 2 := by
    intro u hu x hx y hy
    rcases Finset.mem_product.mp hx with ⟨hxF, hxnm⟩
    rcases Finset.mem_product.mp hxnm with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp hy with ⟨hyF, hynm⟩
    rcases Finset.mem_product.mp hynm with ⟨hy1, hy2⟩
    have h1 := hΛ u hu x.1 hxF x.2.1 x.2.2 (Finset.mem_range.mp hx1) (Finset.mem_range.mp hx2)
    have h2 := hΛ u hu y.1 hyF y.2.1 y.2.2 (Finset.mem_range.mp hy1) (Finset.mem_range.mp hy2)
    calc _ ≤ Λ_max * Λ_max := mul_le_mul h1 h2 (norm_nonneg _) hΛ_nn
      _ = Λ_max ^ 2 := (sq Λ_max).symm
  have hdiag : ∀ u ∈ U_set,
      ∑ p ∈ (F' ×ˢ F').filter (fun p ↦ a p.1.1 = a p.2.1),
        ‖w_f p.1.1 u * ∑ xy ∈ S p.1.1 u, W p.1.1 u xy *
            addCharMod q₀ (-((p.1.2.1 : ℤ) * xy.1) - (p.1.2.2 : ℤ) * xy.2)‖ *
          ‖w_f p.2.1 u * ∑ xy ∈ S p.2.1 u, W p.2.1 u xy *
            addCharMod q₀ (-((p.2.2.1 : ℤ) * xy.1) - (p.2.2.2 : ℤ) * xy.2)‖ *
          pairBound u p.1 p.2 ≤ D_bound := by
    intro u hu
    have h1 :
        ∑ p ∈ (F' ×ˢ F').filter (fun p ↦ a p.1.1 = a p.2.1),
          ‖w_f p.1.1 u * ∑ xy ∈ S p.1.1 u, W p.1.1 u xy *
              addCharMod q₀ (-((p.1.2.1 : ℤ) * xy.1) - (p.1.2.2 : ℤ) * xy.2)‖ *
            ‖w_f p.2.1 u * ∑ xy ∈ S p.2.1 u, W p.2.1 u xy *
              addCharMod q₀ (-((p.2.2.1 : ℤ) * xy.1) - (p.2.2.2 : ℤ) * xy.2)‖ *
            pairBound u p.1 p.2 ≤
        ∑ _p ∈ (F' ×ˢ F').filter (fun p ↦ a p.1.1 = a p.2.1),
          Λ_max ^ 2 * ((q₀ * u₀ : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hmem := Finset.mem_product.mp (Finset.filter_subset _ _ hp)
      have hpb : pairBound u p.1 p.2 ≤ ((q₀ * u₀ : ℕ) : ℝ) :=
        norm_pairExpSum_le_card (q₀ * u₀) hq₀ _ _ _ _ _ _ _ _ _ _ _ _ _
      exact mul_le_mul (hΛ_pair u hu p.1 hmem.1 p.2 hmem.2) hpb
        (norm_nonneg _) (sq_nonneg Λ_max)
    have hcard :
        ((F' ×ˢ F').filter (fun p ↦ a p.1.1 = a p.2.1)).card ≤ F.card * M_a * q₀ ^ 4 := by
      have hF'_mult : ∀ a₀ : ℤ, (F'.filter (fun x ↦ a x.1 = a₀)).card ≤ M_a * q₀ ^ 2 := by
        intro a₀
        have hsub : F'.filter (fun x ↦ a x.1 = a₀) =
            (F.filter (fun f ↦ a f = a₀)) ×ˢ (Finset.range q₀ ×ˢ Finset.range q₀) := by
          ext ⟨f, n, m⟩
          simp only [F', Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          tauto
        rw [hsub, Finset.card_product, Finset.card_product, Finset.card_range]
        calc (F.filter (fun f ↦ a f = a₀)).card * (q₀ * q₀)
            ≤ M_a * (q₀ * q₀) := Nat.mul_le_mul_right _ (hmult a₀)
          _ = M_a * q₀ ^ 2 := by ring
      have hsub : (F' ×ˢ F').filter (fun p ↦ a p.1.1 = a p.2.1) =
          F'.biUnion (fun x ↦ (F'.filter (fun y ↦ a y.1 = a x.1)).map
            ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨hx, hy⟩, heq⟩
          exact ⟨x, hx, y, ⟨hy, heq.symm⟩, rfl⟩
        · rintro ⟨z, hz, w, ⟨hw, heq⟩, hpair⟩
          rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
          exact ⟨⟨hz, hw⟩, heq.symm⟩
      rw [hsub]
      calc (F'.biUnion (fun x ↦ (F'.filter (fun y ↦ a y.1 = a x.1)).map
              ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩)).card
          ≤ ∑ x ∈ F', ((F'.filter (fun y ↦ a y.1 = a x.1)).map
              ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩).card :=
            Finset.card_biUnion_le
        _ = ∑ x ∈ F', (F'.filter (fun y ↦ a y.1 = a x.1)).card := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.card_map _
        _ ≤ ∑ _x ∈ F', (M_a * q₀ ^ 2) := Finset.sum_le_sum fun x _ ↦ hF'_mult (a x.1)
        _ = F'.card * (M_a * q₀ ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ = F.card * M_a * q₀ ^ 4 := by
            simp only [F', Finset.card_product, Finset.card_range]
            ring
    calc ∑ p ∈ (F' ×ˢ F').filter (fun p ↦ a p.1.1 = a p.2.1),
          ‖w_f p.1.1 u * ∑ xy ∈ S p.1.1 u, W p.1.1 u xy *
              addCharMod q₀ (-((p.1.2.1 : ℤ) * xy.1) - (p.1.2.2 : ℤ) * xy.2)‖ *
            ‖w_f p.2.1 u * ∑ xy ∈ S p.2.1 u, W p.2.1 u xy *
              addCharMod q₀ (-((p.2.2.1 : ℤ) * xy.1) - (p.2.2.2 : ℤ) * xy.2)‖ *
            pairBound u p.1 p.2
        ≤ ∑ _p ∈ (F' ×ˢ F').filter (fun p ↦ a p.1.1 = a p.2.1),
            Λ_max ^ 2 * ((q₀ * u₀ : ℕ) : ℝ) := h1
      _ = (((F' ×ˢ F').filter (fun p ↦ a p.1.1 = a p.2.1)).card : ℝ) *
            (Λ_max ^ 2 * ((q₀ * u₀ : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((F.card * M_a * q₀ ^ 4 : ℕ) : ℝ) * (Λ_max ^ 2 * ((q₀ * u₀ : ℕ) : ℝ)) := by
          gcongr
      _ = D_bound := by dsimp only [D_bound]; push_cast; ring
  have hoff : ∀ u ∈ U_set,
      ∑ p ∈ (F' ×ˢ F').filter (fun p ↦ a p.1.1 ≠ a p.2.1),
        ‖w_f p.1.1 u * ∑ xy ∈ S p.1.1 u, W p.1.1 u xy *
            addCharMod q₀ (-((p.1.2.1 : ℤ) * xy.1) - (p.1.2.2 : ℤ) * xy.2)‖ *
          ‖w_f p.2.1 u * ∑ xy ∈ S p.2.1 u, W p.2.1 u xy *
            addCharMod q₀ (-((p.2.2.1 : ℤ) * xy.1) - (p.2.2.2 : ℤ) * xy.2)‖ *
          pairBound u p.1 p.2 ≤ O_bound := by
    intro u hu
    have h1 :
        ∑ p ∈ (F' ×ˢ F').filter (fun p ↦ a p.1.1 ≠ a p.2.1),
          ‖w_f p.1.1 u * ∑ xy ∈ S p.1.1 u, W p.1.1 u xy *
              addCharMod q₀ (-((p.1.2.1 : ℤ) * xy.1) - (p.1.2.2 : ℤ) * xy.2)‖ *
            ‖w_f p.2.1 u * ∑ xy ∈ S p.2.1 u, W p.2.1 u xy *
              addCharMod q₀ (-((p.2.2.1 : ℤ) * xy.1) - (p.2.2.2 : ℤ) * xy.2)‖ *
            pairBound u p.1 p.2 ≤
        ∑ p ∈ (F' ×ˢ F').filter (fun p ↦ a p.1.1 ≠ a p.2.1),
          Λ_max ^ 2 * pairBound u p.1 p.2 := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hmem := Finset.mem_product.mp (Finset.filter_subset _ _ hp)
      exact mul_le_mul_of_nonneg_right (hΛ_pair u hu p.1 hmem.1 p.2 hmem.2) (norm_nonneg _)
    let Q4 := (Finset.range q₀ ×ˢ Finset.range q₀) ×ˢ (Finset.range q₀ ×ˢ Finset.range q₀)
    have hsum_pair :
        ∑ p ∈ (F' ×ˢ F').filter (fun p ↦ a p.1.1 ≠ a p.2.1), pairBound u p.1 p.2 =
        ∑ q4 ∈ Q4,
          ∑ pp ∈ (F ×ˢ F).filter (fun pp ↦ a pp.1 ≠ a pp.2),
            ‖pairExpSum (q₀ * u₀) q₀ (A pp.1) (B pp.1) (C pp.1) (a pp.1)
              (A pp.2) (B pp.2) (C pp.2) (a pp.2)
              (q4.1.1 : ℤ) (q4.1.2 : ℤ) (q4.2.1 : ℤ) (q4.2.2 : ℤ) (u₀ : ℤ)‖ := by
      let e : (ι × ℕ × ℕ) × (ι × ℕ × ℕ) ≃ ((ℕ × ℕ) × (ℕ × ℕ)) × (ι × ι) :=
        { toFun := fun p ↦ ((p.1.2, p.2.2), (p.1.1, p.2.1))
          invFun := fun q ↦ ((q.2.1, q.1.1), (q.2.2, q.1.2))
          left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ ↦ rfl }
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ e p) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, F', Q4, Finset.mem_range, e] at hp ⊢
        tauto
      · intro p₁ _ p₂ _ h
        exact e.injective h
      · intro q hq
        refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
        simp only [Finset.mem_filter, Finset.mem_product, F', Q4, Finset.mem_range, e] at hq ⊢
        tauto
      · intro p _
        rfl
    have hper_q4 : ∀ q4 ∈ Q4,
        ∑ pp ∈ (F ×ˢ F).filter (fun pp ↦ a pp.1 ≠ a pp.2),
          ‖pairExpSum (q₀ * u₀) q₀ (A pp.1) (B pp.1) (C pp.1) (a pp.1)
            (A pp.2) (B pp.2) (C pp.2) (a pp.2)
            (q4.1.1 : ℤ) (q4.1.2 : ℤ) (q4.2.1 : ℤ) (q4.2.2 : ℤ) (u₀ : ℤ)‖ ≤
          2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) * (u₀.divisors.card : ℝ) * (L : ℝ) := by
      intro q4 _
      calc ∑ pp ∈ (F ×ˢ F).filter (fun pp ↦ a pp.1 ≠ a pp.2),
              ‖pairExpSum (q₀ * u₀) q₀ (A pp.1) (B pp.1) (C pp.1) (a pp.1)
                (A pp.2) (B pp.2) (C pp.2) (a pp.2)
                (q4.1.1 : ℤ) (q4.1.2 : ℤ) (q4.2.1 : ℤ) (q4.2.2 : ℤ) (u₀ : ℤ)‖
          ≤ ∑ pp ∈ (F ×ˢ F).filter (fun pp ↦ a pp.1 ≠ a pp.2),
              (q₀ : ℝ) * (Nat.gcd u₀ (a pp.2 - a pp.1).natAbs : ℝ) := by
            refine Finset.sum_le_sum fun pp _ ↦ ?_
            exact norm_pairExpSum_mul_coprime_le hq₀ hu₀ hcop _ _ _ _ _ _ _ _ _ _ _ _
        _ ≤ 2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) * (u₀.divisors.card : ℝ) * (L : ℝ) :=
            offdiag_gcd_sum_le F q₀ hu₀ a L M_a hdiff hmult
    have h2 :
        ∑ p ∈ (F' ×ˢ F').filter (fun p ↦ a p.1.1 ≠ a p.2.1), pairBound u p.1 p.2 ≤
          2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) ^ 5 * (u₀.divisors.card : ℝ) * (L : ℝ) := by
      rw [hsum_pair]
      calc ∑ q4 ∈ Q4,
              ∑ pp ∈ (F ×ˢ F).filter (fun pp ↦ a pp.1 ≠ a pp.2),
                ‖pairExpSum (q₀ * u₀) q₀ (A pp.1) (B pp.1) (C pp.1) (a pp.1)
                  (A pp.2) (B pp.2) (C pp.2) (a pp.2)
                  (q4.1.1 : ℤ) (q4.1.2 : ℤ) (q4.2.1 : ℤ) (q4.2.2 : ℤ) (u₀ : ℤ)‖
          ≤ ∑ _q4 ∈ Q4,
              (2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) * (u₀.divisors.card : ℝ) * (L : ℝ)) :=
            Finset.sum_le_sum hper_q4
        _ = (Q4.card : ℝ) *
              (2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) * (u₀.divisors.card : ℝ) * (L : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) ^ 5 * (u₀.divisors.card : ℝ) * (L : ℝ) := by
            have hQ4 : (Q4.card : ℝ) = (q₀ : ℝ) ^ 4 := by
              simp only [Q4, Finset.card_product, Finset.card_range]
              push_cast; ring
            rw [hQ4]; ring
    calc ∑ p ∈ (F' ×ˢ F').filter (fun p ↦ a p.1.1 ≠ a p.2.1),
          ‖w_f p.1.1 u * ∑ xy ∈ S p.1.1 u, W p.1.1 u xy *
              addCharMod q₀ (-((p.1.2.1 : ℤ) * xy.1) - (p.1.2.2 : ℤ) * xy.2)‖ *
            ‖w_f p.2.1 u * ∑ xy ∈ S p.2.1 u, W p.2.1 u xy *
              addCharMod q₀ (-((p.2.2.1 : ℤ) * xy.1) - (p.2.2.2 : ℤ) * xy.2)‖ *
            pairBound u p.1 p.2
        ≤ ∑ p ∈ (F' ×ˢ F').filter (fun p ↦ a p.1.1 ≠ a p.2.1),
            Λ_max ^ 2 * pairBound u p.1 p.2 := h1
      _ = Λ_max ^ 2 * ∑ p ∈ (F' ×ˢ F').filter (fun p ↦ a p.1.1 ≠ a p.2.1),
            pairBound u p.1 p.2 := by rw [← Finset.mul_sum]
      _ ≤ O_bound := mul_le_mul_of_nonneg_left h2 (sq_nonneg Λ_max)
  have hdisp := incomplete_sum_dispersion U_set F (q₀ * u₀) q₀ hq₀ A B C a S W w_f (u₀ : ℤ)
    (fun _ ↦ D_bound) (fun _ ↦ O_bound) pairBound (fun _ _ _ _ _ _ ↦ le_rfl) hdiag hoff
  calc ∑ r ∈ (Finset.range (q₀ * u₀)).filter (fun r ↦ Nat.Coprime r (q₀ * u₀)),
          ‖∑ u ∈ U_set, ∑ f ∈ F, w_f f u * addCharMod (q₀ * u₀) (-(r : ℤ) * a f) *
            ∑ xy ∈ S f u, W f u xy *
              addCharMod q₀ ((r : ℤ) * (u₀ : ℤ) *
                (A f * xy.1 ^ 2 + 2 * B f * xy.1 * xy.2 + C f * xy.2 ^ 2))‖ ^ 2
      ≤ (U_set.card : ℝ) * ∑ _u ∈ U_set, (D_bound + O_bound) := hdisp
    _ = (U_set.card : ℝ) ^ 2 * Λ_max ^ 2 * (F.card : ℝ) * (M_a : ℝ) * (q₀ : ℝ) ^ 5 *
          ((u₀ : ℝ) + 2 * (u₀.divisors.card : ℝ) * (L : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        dsimp only [D_bound, O_bound]
        ring

/-- **Section 7 Small-$q$ Decay-to-$L^2$ Assembly (`thm:IQ0`, `Apoll19.tex:3905-3995`)**:
Derives the full small-$q$ minor-arc $L^2$ bound `thm_7_1_IQ0_full` directly from the
combined inner-and-tail decay hypothesis
$$\|R(q, r, \beta)\| \le \frac{C U^2 T^{\delta - 1}}{\sqrt{q}}
  \min\!\left(\frac{N}{K_0}, \frac{1}{|\beta|}\right)$$
on $[-B(q), B(q)]$. -/
theorem thm_7_1_IQ0_from_decay (Q₀ : ℕ) (R : ℕ → ℕ → ℝ → ℂ) (B : ℕ → ℝ)
    (C U N K₀ Tdelta1 : ℝ)
    (hC : 0 ≤ C) (hT : 0 ≤ Tdelta1)
    (hN : 0 < N) (hK₀ : 0 < K₀)
    (hB : ∀ q ∈ Finset.Ico 1 Q₀, K₀ / N ≤ B q)
    (hR_int_in : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) MeasureTheory.volume (-K₀ / N) (K₀ / N))
    (hR_int_pos : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) MeasureTheory.volume (K₀ / N) (B q))
    (hR_int_neg : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) MeasureTheory.volume (-B q) (-K₀ / N))
    (hdecay : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (-B q) (B q), β ≠ 0 →
        ‖R q r β‖ ≤ C * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) * min (N / K₀) (1 / |β|))
    (hdecay0 : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ‖R q r 0‖ ≤ C * (N / K₀) * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ)) :
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-B q)..(-K₀ / N), ‖R q r β‖ ^ 2) ≤
      4 * C ^ 2 * (Q₀ : ℝ) * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by
  refine thm_7_1_IQ0_full Q₀ R B C U N K₀ Tdelta1 hN hK₀ hB
    hR_int_in hR_int_pos hR_int_neg ?_ ?_ ?_
  · intro q hq r hr β hβ
    by_cases h0 : β = 0
    · subst h0; exact hdecay0 q hq r hr
    · have hBq : K₀ / N ≤ B q := hB q hq
      have hkn : -K₀ / N = -(K₀ / N) := by ring
      have hβ_sub : β ∈ Set.Icc (-B q) (B q) :=
        ⟨by linarith [hβ.1, hkn], by linarith [hβ.2]⟩
      have hd := hdecay q hq r hr β hβ_sub h0
      have hmin : min (N / K₀) (1 / |β|) ≤ N / K₀ := min_le_left _ _
      have hpre : 0 ≤ C * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) := by positivity
      calc ‖R q r β‖
          ≤ C * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) * min (N / K₀) (1 / |β|) := hd
        _ ≤ C * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) * (N / K₀) :=
            mul_le_mul_of_nonneg_left hmin hpre
        _ = C * (N / K₀) * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) := by ring
  · intro q hq r hr β hβ
    have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ.1
    have hkn : 0 ≤ K₀ / N := by positivity
    have hβ_sub : β ∈ Set.Icc (-B q) (B q) :=
      ⟨by linarith [hB q hq, hβ.1], hβ.2⟩
    have hd := hdecay q hq r hr β hβ_sub hβ_pos.ne'
    have hmin : min (N / K₀) (1 / |β|) ≤ 1 / β := by
      rw [abs_of_pos hβ_pos]
      exact min_le_right _ _
    have hpre : 0 ≤ C * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) := by positivity
    calc ‖R q r β‖
        ≤ C * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) * min (N / K₀) (1 / |β|) := hd
      _ ≤ C * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) * (1 / β) :=
          mul_le_mul_of_nonneg_left hmin hpre
      _ = C * U ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * β) := by ring
  · intro q hq r hr β hβ
    have hkn : -K₀ / N = -(K₀ / N) := by ring
    have hβ_neg : β < 0 := by linarith [hβ.2, hkn, show (0 : ℝ) < K₀ / N by positivity]
    have hB_pos : 0 ≤ B q := le_trans (by positivity) (hB q hq)
    have hβ_sub : β ∈ Set.Icc (-B q) (B q) :=
      ⟨hβ.1, by linarith [hB_pos, hβ_neg]⟩
    have hd := hdecay q hq r hr β hβ_sub hβ_neg.ne
    have hmin : min (N / K₀) (1 / |β|) ≤ 1 / (-β) := by
      rw [abs_of_neg hβ_neg]
      exact min_le_right _ _
    have hpre : 0 ≤ C * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) := by positivity
    calc ‖R q r β‖
        ≤ C * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) * min (N / K₀) (1 / |β|) := hd
      _ ≤ C * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) * (1 / (-β)) :=
          mul_le_mul_of_nonneg_left hmin hpre
      _ = C * U ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * (-β)) := by ring

/-- **Section 9 Integrated Dyadic Incomplete-Sum Dispersion Bound (`thm:IQM`)**:
Integrates `thm_9_1_incomplete_dispersion` over $\beta \in [-B(q_0, u_0), B(q_0, u_0)]$ and
sums over coprime modulus factorizations $(q_0, u_0) \in Q_{\mathrm{pairs}}$. -/
theorem thm_9_1_incomplete_dyadic_integral_bound {ι ν : Type*}
    (Q_pairs : Finset (ℕ × ℕ)) (U_set : ℕ → ℕ → Finset ν) (F : Finset ι)
    (A B_f C_f a : ι → ℤ)
    (S : ℕ → ℕ → ι → ν → Finset (ℤ × ℤ)) (W : ℕ → ℕ → ι → ν → ℝ → ℤ × ℤ → ℂ)
    (w_f : ℕ → ℕ → ι → ν → ℝ → ℂ)
    (B Λ_max : ℕ → ℕ → ℝ) (L M_a : ℕ)
    (hQ : ∀ p ∈ Q_pairs, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2)
    (hB : ∀ p ∈ Q_pairs, 0 ≤ B p.1 p.2)
    (hΛ_nn : ∀ p ∈ Q_pairs, 0 ≤ Λ_max p.1 p.2)
    (hΛ : ∀ p ∈ Q_pairs, ∀ β ∈ Set.Icc (-B p.1 p.2) (B p.1 p.2),
      ∀ u ∈ U_set p.1 p.2, ∀ f ∈ F, ∀ n m : ℕ, n < p.1 → m < p.1 →
        ‖w_f p.1 p.2 f u β * ∑ xy ∈ S p.1 p.2 f u, W p.1 p.2 f u β xy *
          addCharMod p.1 (-((n : ℤ) * xy.1) - (m : ℤ) * xy.2)‖ ≤ Λ_max p.1 p.2)
    (hdiff : ∀ f ∈ F, ∀ f' ∈ F, (a f' - a f).natAbs ≤ L)
    (hmult : ∀ a₀ : ℤ, (F.filter (fun f ↦ a f = a₀)).card ≤ M_a)
    (hint : ∀ p ∈ Q_pairs,
      IntervalIntegrable
        (fun β ↦ ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
          ‖∑ u ∈ U_set p.1 p.2, ∑ f ∈ F,
            w_f p.1 p.2 f u β * addCharMod (p.1 * p.2) (-(r : ℤ) * a f) *
              ∑ xy ∈ S p.1 p.2 f u, W p.1 p.2 f u β xy *
                addCharMod p.1 ((r : ℤ) * (p.2 : ℤ) *
                  (A f * xy.1 ^ 2 + 2 * B_f f * xy.1 * xy.2 + C_f f * xy.2 ^ 2))‖ ^ 2)
        MeasureTheory.volume (-B p.1 p.2) (B p.1 p.2)) :
    ∑ p ∈ Q_pairs,
      ∫ β in (-B p.1 p.2)..(B p.1 p.2),
        ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
          ‖∑ u ∈ U_set p.1 p.2, ∑ f ∈ F,
            w_f p.1 p.2 f u β * addCharMod (p.1 * p.2) (-(r : ℤ) * a f) *
              ∑ xy ∈ S p.1 p.2 f u, W p.1 p.2 f u β xy *
                addCharMod p.1 ((r : ℤ) * (p.2 : ℤ) *
                  (A f * xy.1 ^ 2 + 2 * B_f f * xy.1 * xy.2 + C_f f * xy.2 ^ 2))‖ ^ 2 ≤
      ∑ p ∈ Q_pairs,
        2 * B p.1 p.2 * ((U_set p.1 p.2).card : ℝ) ^ 2 * Λ_max p.1 p.2 ^ 2 *
          (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) ^ 5 *
          ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) := by
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rcases hQ p hp with ⟨hq₀, hu₀, hcop⟩
  have hBp : 0 ≤ B p.1 p.2 := hB p hp
  have hle_on : ∀ β ∈ Set.Icc (-B p.1 p.2) (B p.1 p.2),
      (∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
        ‖∑ u ∈ U_set p.1 p.2, ∑ f ∈ F,
          w_f p.1 p.2 f u β * addCharMod (p.1 * p.2) (-(r : ℤ) * a f) *
            ∑ xy ∈ S p.1 p.2 f u, W p.1 p.2 f u β xy *
              addCharMod p.1 ((r : ℤ) * (p.2 : ℤ) *
                (A f * xy.1 ^ 2 + 2 * B_f f * xy.1 * xy.2 + C_f f * xy.2 ^ 2))‖ ^ 2) ≤
      ((U_set p.1 p.2).card : ℝ) ^ 2 * Λ_max p.1 p.2 ^ 2 *
        (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) ^ 5 *
        ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) := by
    intro β hβ
    exact thm_9_1_incomplete_dispersion (U_set p.1 p.2) F hq₀ hu₀ hcop A B_f C_f a
      (S p.1 p.2) (fun f u ↦ W p.1 p.2 f u β) (fun f u ↦ w_f p.1 p.2 f u β)
      (Λ_max p.1 p.2) L M_a (hΛ_nn p hp) (hΛ p hp β hβ) hdiff hmult
  calc ∫ β in (-B p.1 p.2)..(B p.1 p.2),
          ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
            ‖∑ u ∈ U_set p.1 p.2, ∑ f ∈ F,
              w_f p.1 p.2 f u β * addCharMod (p.1 * p.2) (-(r : ℤ) * a f) *
                ∑ xy ∈ S p.1 p.2 f u, W p.1 p.2 f u β xy *
                  addCharMod p.1 ((r : ℤ) * (p.2 : ℤ) *
                    (A f * xy.1 ^ 2 + 2 * B_f f * xy.1 * xy.2 + C_f f * xy.2 ^ 2))‖ ^ 2
      ≤ ∫ _β in (-B p.1 p.2)..(B p.1 p.2),
          ((U_set p.1 p.2).card : ℝ) ^ 2 * Λ_max p.1 p.2 ^ 2 *
            (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) ^ 5 *
            ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) :=
          intervalIntegral.integral_mono_on (by linarith) (hint p hp)
            intervalIntegrable_const hle_on
    _ = (B p.1 p.2 - (-B p.1 p.2)) *
          (((U_set p.1 p.2).card : ℝ) ^ 2 * Λ_max p.1 p.2 ^ 2 *
            (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) ^ 5 *
            ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = 2 * B p.1 p.2 * ((U_set p.1 p.2).card : ℝ) ^ 2 * Λ_max p.1 p.2 ^ 2 *
          (F.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) ^ 5 *
          ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) := by ring

/-- **Sections 7–9 Three-Regime Minor-Arc $L^2$ Assembly (`thm:IQ0`, `thm:IQX`, `thm:IQM`)**:
Combines the small-$q$ bound ($q < Q_0$), the intermediate dyadic dispersion bounds
($Q_0 \le Q < X$), and the large-$q$ incomplete-sum dispersion bounds ($X \le Q < M$)
into a single minor-arc $L^2$ power-saving bound. -/
theorem minorArc_three_regime_L2_bound {J_mid J_hi : Type*}
    (S_mid : Finset J_mid) (S_hi : Finset J_hi)
    (I_Q0 : ℝ) (I_mid : J_mid → ℝ) (I_hi : J_hi → ℝ)
    (B_Q0 : ℝ) (B_mid : J_mid → ℝ) (B_hi : J_hi → ℝ)
    (N Tdelta1 η C₃ : ℝ)
    (h0 : I_Q0 ≤ B_Q0)
    (hmid : ∀ j ∈ S_mid, I_mid j ≤ B_mid j)
    (hhi : ∀ j ∈ S_hi, I_hi j ≤ B_hi j)
    (htot : B_Q0 + ∑ j ∈ S_mid, B_mid j + ∑ j ∈ S_hi, B_hi j ≤
      C₃ * (N + 1) * Tdelta1 ^ 2 * (N + 1) ^ (-η)) :
    I_Q0 + ∑ j ∈ S_mid, I_mid j + ∑ j ∈ S_hi, I_hi j ≤
      C₃ * (N + 1) * Tdelta1 ^ 2 * (N + 1) ^ (-η) := by
  have h1 := minorArc_dyadic_assembly S_mid I_Q0 I_mid B_Q0 B_mid h0 hmid
  have h2 := Finset.sum_le_sum hhi
  linarith

/-- Square-root decay of the Fejér kernel:
$(N/K_0)\sqrt{\hat{\mathfrak{t}}((N/K_0)\beta)} \le \min(N/K_0, 1/|\beta|)$ for $\beta \neq 0$
and $N, K_0 > 0$. -/
theorem hatFuncFT_sqrt_min_bound {N K₀ β : ℝ} (hN : 0 < N) (hK₀ : 0 < K₀) (hβ : β ≠ 0) :
    (N / K₀) * Real.sqrt (hatFuncFT (N / K₀ * β)) ≤ min (N / K₀) (1 / |β|) := by
  have hNK_pos : 0 < N / K₀ := div_pos hN hK₀
  have hsqrt_le_one : Real.sqrt (hatFuncFT (N / K₀ * β)) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (hatFuncFT_le_one _)
  have h1 : (N / K₀) * Real.sqrt (hatFuncFT (N / K₀ * β)) ≤ N / K₀ :=
    mul_le_of_le_one_right hNK_pos.le hsqrt_le_one
  have harg_ne : N / K₀ * β ≠ 0 := mul_ne_zero hNK_pos.ne' hβ
  have hdec := hatFuncFT_decay harg_ne
  have hsqrt_dec : Real.sqrt (hatFuncFT (N / K₀ * β)) ≤ 1 / (Real.pi * (N / K₀ * |β|)) := by
    have hpi_pos : 0 < Real.pi * (N / K₀ * |β|) := by positivity
    have hsq : 1 / (Real.pi * (N / K₀ * β)) ^ 2 = (1 / (Real.pi * (N / K₀ * |β|))) ^ 2 := by
      rw [div_pow, one_pow]
      congr 1
      have habs : |Real.pi * (N / K₀ * β)| = Real.pi * (N / K₀ * |β|) := by
        rw [abs_mul, abs_of_pos Real.pi_pos, abs_mul, abs_of_pos hNK_pos]
      rw [← sq_abs (Real.pi * (N / K₀ * β)), habs]
    calc Real.sqrt (hatFuncFT (N / K₀ * β))
        ≤ Real.sqrt (1 / (Real.pi * (N / K₀ * β)) ^ 2) := Real.sqrt_le_sqrt hdec
      _ = Real.sqrt ((1 / (Real.pi * (N / K₀ * |β|))) ^ 2) := by rw [hsq]
      _ = 1 / (Real.pi * (N / K₀ * |β|)) := Real.sqrt_sq (by positivity)
  have h2 : (N / K₀) * Real.sqrt (hatFuncFT (N / K₀ * β)) ≤ 1 / |β| := by
    have hpi1 : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
    calc (N / K₀) * Real.sqrt (hatFuncFT (N / K₀ * β))
        ≤ (N / K₀) * (1 / (Real.pi * (N / K₀ * |β|))) :=
          mul_le_mul_of_nonneg_left hsqrt_dec hNK_pos.le
      _ = 1 / (Real.pi * |β|) := by
          field_simp [hNK_pos.ne', hβ]
      _ ≤ 1 / (1 * |β|) := by
          gcongr
      _ = 1 / |β| := by rw [one_mul]
  exact le_min h1 h2

/-- **Section 7 Small-$q$ $L^2$ Bound from $\hat{\mathfrak{t}}$ Decay (`thm:IQ0`)**:
Derives `thm_7_1_IQ0_from_decay` when the pointwise remainder bound is controlled by
$\frac{C U^2 T^{\delta - 1}}{\sqrt{q}} \frac{N}{K_0} \sqrt{\hat{\mathfrak{t}}((N/K_0)\beta)}$.
-/
theorem thm_7_1_IQ0_from_hatFuncFT (Q₀ : ℕ) (R : ℕ → ℕ → ℝ → ℂ) (B : ℕ → ℝ)
    (C U N K₀ Tdelta1 : ℝ)
    (hC : 0 ≤ C) (hT : 0 ≤ Tdelta1)
    (hN : 0 < N) (hK₀ : 0 < K₀)
    (hB : ∀ q ∈ Finset.Ico 1 Q₀, K₀ / N ≤ B q)
    (hR_int_in : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) MeasureTheory.volume (-K₀ / N) (K₀ / N))
    (hR_int_pos : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) MeasureTheory.volume (K₀ / N) (B q))
    (hR_int_neg : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) MeasureTheory.volume (-B q) (-K₀ / N))
    (hhat : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (-B q) (B q),
        ‖R q r β‖ ≤
          C * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) *
            ((N / K₀) * Real.sqrt (hatFuncFT (N / K₀ * β)))) :
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-B q)..(-K₀ / N), ‖R q r β‖ ^ 2) ≤
      4 * C ^ 2 * (Q₀ : ℝ) * U ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by
  refine thm_7_1_IQ0_from_decay Q₀ R B C U N K₀ Tdelta1 hC hT hN hK₀ hB
    hR_int_in hR_int_pos hR_int_neg ?_ ?_
  · intro q hq r hr β hβ hβ0
    have hpre : 0 ≤ C * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) := by positivity
    exact (hhat q hq r hr β hβ).trans
      (mul_le_mul_of_nonneg_left (hatFuncFT_sqrt_min_bound hN hK₀ hβ0) hpre)
  · intro q hq r hr
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-B q) (B q) := by
      have hBq := hB q hq
      have hKN : 0 ≤ K₀ / N := (div_pos hK₀ hN).le
      exact ⟨by linarith, by linarith⟩
    have h0 := hhat q hq r hr 0 h0_mem
    have hft0 : hatFuncFT (N / K₀ * 0) = 1 := by
      simp [hatFuncFT]
    rw [hft0, Real.sqrt_one, mul_one] at h0
    calc ‖R q r 0‖ ≤ C * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) * (N / K₀) := h0
      _ = C * (N / K₀) * U ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) := by ring

/-- **Section 7 Proposition (`eq:hatRfuBnd`, `Apoll19.tex:3839-3901`)**:
Assuming $u^2 q_0 = u_0 q$ with $u_0 \ge 1$, a frequency box of size $\le C_{\mathrm{box}} u^2$,
stationary-phase bounds $\|\mathcal{J}_f\| \le C_J / (|\beta| T)$, and quadratic exponential sum
bounds $\|\mathcal{S}_f\| \le C_S / \sqrt{q_0}$, the normalized Fourier transform satisfies
$$
\left\|\hat{\mathcal{R}}_{f, u}\!\left(\frac{r}{q} + \beta\right)\right\|
  \le (C_{\mathrm{box}} C_J C_S) \frac{u}{\sqrt{q} |\beta| T}.
$$ -/
theorem prop_7_2_hatRfu_bound {q u q₀ u₀ : ℕ} (hq : 1 ≤ q) (hu : 1 ≤ u)
    (hq₀ : 1 ≤ q₀) (hu₀ : 1 ≤ u₀) (hrel : u ^ 2 * q₀ = u₀ * q)
    (nm_box : Finset (ℤ × ℤ)) (cJ cS : ℤ × ℤ → ℂ)
    (Rhat_fu : ℂ) (C_box C_J C_S β T : ℝ)
    (hC_box : 0 ≤ C_box) (hC_J : 0 ≤ C_J) (hC_S : 0 ≤ C_S) (hβ : β ≠ 0) (hT : 0 < T)
    (hrepr : ‖Rhat_fu‖ ≤ (1 / (u : ℝ) ^ 2) * ∑ nm ∈ nm_box, ‖cJ nm‖ * ‖cS nm‖)
    (hbox : (nm_box.card : ℝ) ≤ C_box * (u : ℝ) ^ 2)
    (hcJ : ∀ nm ∈ nm_box, ‖cJ nm‖ ≤ C_J / (|β| * T))
    (hcS : ∀ nm ∈ nm_box, ‖cS nm‖ ≤ C_S / Real.sqrt (q₀ : ℝ)) :
    ‖Rhat_fu‖ ≤ C_box * C_J * C_S * (u : ℝ) / (Real.sqrt (q : ℝ) * |β| * T) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
  have hu₀_ge : (1 : ℝ) ≤ (u₀ : ℝ) := by exact_mod_cast hu₀
  have habs_pos : 0 < |β| := abs_pos.mpr hβ
  have hrel_r : (u : ℝ) ^ 2 * (q₀ : ℝ) = (u₀ : ℝ) * (q : ℝ) := by exact_mod_cast hrel
  have hsqrt_le : 1 / Real.sqrt (q₀ : ℝ) ≤ (u : ℝ) / Real.sqrt (q : ℝ) := by
    have hq₀_eq : (q₀ : ℝ) = (u₀ : ℝ) * (q : ℝ) / (u : ℝ) ^ 2 := by
      field_simp [hu_pos.ne']
      linarith
    have h1 : (q : ℝ) / (u : ℝ) ^ 2 ≤ (q₀ : ℝ) := by
      rw [hq₀_eq, div_le_div_iff_of_pos_right (by positivity)]
      exact le_mul_of_one_le_left hq_pos.le hu₀_ge
    have hsqrt_inv : Real.sqrt ((q : ℝ) / (u : ℝ) ^ 2) ≤ Real.sqrt (q₀ : ℝ) :=
      Real.sqrt_le_sqrt h1
    have hsqrt_lhs : Real.sqrt ((q : ℝ) / (u : ℝ) ^ 2) = Real.sqrt (q : ℝ) / (u : ℝ) := by
      rw [Real.sqrt_div hq_pos.le, Real.sqrt_sq hu_pos.le]
    rw [hsqrt_lhs] at hsqrt_inv
    have hpos_lhs : 0 < Real.sqrt (q : ℝ) / (u : ℝ) := by positivity
    calc 1 / Real.sqrt (q₀ : ℝ)
        ≤ 1 / (Real.sqrt (q : ℝ) / (u : ℝ)) := one_div_le_one_div_of_le hpos_lhs hsqrt_inv
      _ = (u : ℝ) / Real.sqrt (q : ℝ) := by rw [one_div_div]
  have hterm : ∀ nm ∈ nm_box,
      ‖cJ nm‖ * ‖cS nm‖ ≤ (C_J / (|β| * T)) * (C_S / Real.sqrt (q₀ : ℝ)) := by
    intro nm hnm
    exact mul_le_mul (hcJ nm hnm) (hcS nm hnm) (norm_nonneg _) (by positivity)
  have hsum : ∑ nm ∈ nm_box, ‖cJ nm‖ * ‖cS nm‖ ≤
      (nm_box.card : ℝ) * ((C_J / (|β| * T)) * (C_S / Real.sqrt (q₀ : ℝ))) := by
    calc ∑ nm ∈ nm_box, ‖cJ nm‖ * ‖cS nm‖
        ≤ ∑ _nm ∈ nm_box, ((C_J / (|β| * T)) * (C_S / Real.sqrt (q₀ : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (nm_box.card : ℝ) * ((C_J / (|β| * T)) * (C_S / Real.sqrt (q₀ : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc ‖Rhat_fu‖
      ≤ (1 / (u : ℝ) ^ 2) * ∑ nm ∈ nm_box, ‖cJ nm‖ * ‖cS nm‖ := hrepr
    _ ≤ (1 / (u : ℝ) ^ 2) *
          ((nm_box.card : ℝ) * ((C_J / (|β| * T)) * (C_S / Real.sqrt (q₀ : ℝ)))) := by
        gcongr
    _ ≤ (1 / (u : ℝ) ^ 2) *
          ((C_box * (u : ℝ) ^ 2) *
            ((C_J / (|β| * T)) * (C_S * ((u : ℝ) / Real.sqrt (q : ℝ))))) := by
        gcongr
        calc C_S / Real.sqrt (q₀ : ℝ)
            = C_S * (1 / Real.sqrt (q₀ : ℝ)) := by ring
          _ ≤ C_S * ((u : ℝ) / Real.sqrt (q : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le hC_S
    _ = C_box * C_J * C_S * (u : ℝ) / (Real.sqrt (q : ℝ) * |β| * T) := by
        field_simp [hu_pos.ne', hq_pos.ne', habs_pos.ne', hT.ne']

/-- **Section 9 Diagonal Collision Bound from Proposition 5.14 (`thm:IQM`, `eq:eqeq`)**:
Combines `prop_5_14` (bounding the number of colliding tuples $(f', m, n, m', n')$ with
$a_{f'} = a$ and $f(m, -n) = f'(m', -n')$ by $C_{\mathrm{rep}} d(4a^2)(2M^2 + 6aM)$) with
`norm_pairExpSum_le_card` to bound the diagonal pair-exponential sum over a collision set
$S \subseteq \iota \times \{0,\dots,M-1\}^4$. -/
theorem thm_9_1_diag_from_prop_5_14 {ι : Type*} (S : Finset (ι × ℕ × ℕ × ℕ × ℕ))
    {q₀ u₀ : ℕ} (hq₀ : 1 ≤ q₀)
    (A B C : ℤ) (a M : ℕ) (ha : 1 ≤ a) (hM : 1 ≤ M)
    (hprim : Int.gcd A (Int.gcd B C) = 1) (hdisc : A * C - B ^ 2 = (a : ℤ) ^ 2)
    (A' B' C' : ι → ℤ) (a_fn : ι → ℤ) (a_val : ℤ)
    (w : ι × ℕ × ℕ × ℕ × ℕ → ℝ) (W_max C_rep : ℝ)
    (hW_nn : 0 ≤ W_max) (hC_rep : 0 ≤ C_rep)
    (hw : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ W_max)
    (hS_sub : ∀ x ∈ S, x.2.1 < M ∧ x.2.2.1 < M)
    (hfiber : ∀ m n : ℕ, m < M → n < M →
      ((S.filter (fun x ↦ x.2.1 = m ∧ x.2.2.1 = n)).card : ℝ) ≤
        C_rep * Real.sqrt (Nat.gcd (A * (m : ℤ) ^ 2 - 2 * B * (m : ℤ) * (n : ℤ) +
          C * (n : ℤ) ^ 2).natAbs (4 * a ^ 2))) :
    ∑ x ∈ S, w x *
        ‖pairExpSum (q₀ * u₀) q₀ A B C a_val
          (A' x.1) (B' x.1) (C' x.1) (a_fn x.1)
          (x.2.1 : ℤ) (x.2.2.1 : ℤ) (x.2.2.2.1 : ℤ) (x.2.2.2.2 : ℤ) (u₀ : ℤ)‖ ≤
      W_max * ((q₀ * u₀ : ℕ) : ℝ) *
        (C_rep * ((4 * a ^ 2).divisors.card : ℝ) * (2 * (M : ℝ) ^ 2 + 6 * (a : ℝ) * (M : ℝ))) := by
  have hterm : ∀ x ∈ S, w x *
      ‖pairExpSum (q₀ * u₀) q₀ A B C a_val
        (A' x.1) (B' x.1) (C' x.1) (a_fn x.1)
        (x.2.1 : ℤ) (x.2.2.1 : ℤ) (x.2.2.2.1 : ℤ) (x.2.2.2.2 : ℤ) (u₀ : ℤ)‖ ≤
      W_max * ((q₀ * u₀ : ℕ) : ℝ) := by
    intro x hx
    have hpb := norm_pairExpSum_le_card (q₀ * u₀) hq₀ A B C a_val
      (A' x.1) (B' x.1) (C' x.1) (a_fn x.1)
      (x.2.1 : ℤ) (x.2.2.1 : ℤ) (x.2.2.2.1 : ℤ) (x.2.2.2.2 : ℤ) (u₀ : ℤ)
    exact mul_le_mul (hw x hx).2 hpb (norm_nonneg _) hW_nn
  have hsum : ∑ x ∈ S, w x *
      ‖pairExpSum (q₀ * u₀) q₀ A B C a_val
        (A' x.1) (B' x.1) (C' x.1) (a_fn x.1)
        (x.2.1 : ℤ) (x.2.2.1 : ℤ) (x.2.2.2.1 : ℤ) (x.2.2.2.2 : ℤ) (u₀ : ℤ)‖ ≤
      (S.card : ℝ) * (W_max * ((q₀ * u₀ : ℕ) : ℝ)) := by
    calc ∑ x ∈ S, w x *
          ‖pairExpSum (q₀ * u₀) q₀ A B C a_val
            (A' x.1) (B' x.1) (C' x.1) (a_fn x.1)
            (x.2.1 : ℤ) (x.2.2.1 : ℤ) (x.2.2.2.1 : ℤ) (x.2.2.2.2 : ℤ) (u₀ : ℤ)‖
        ≤ ∑ _x ∈ S, W_max * ((q₀ * u₀ : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (W_max * ((q₀ * u₀ : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have h514 := prop_5_14 S A B C a M ha hM hprim hdisc C_rep hC_rep hS_sub hfiber
  have hpre : 0 ≤ W_max * ((q₀ * u₀ : ℕ) : ℝ) := by positivity
  refine hsum.trans ?_
  rw [mul_comm (S.card : ℝ)]
  exact mul_le_mul_of_nonneg_left h514 hpre

/-- **Section 7 `I_{Q_0}` Bound from Proposition 7.2 (`thm_7_1_IQ0_from_prop_7_2`)**:
Sums `prop_7_2_hatRfu_bound` over `u ∈ U_set q ⊆ [1, U_nat]` and `f ∈ F_set` with
`|F_set| ≤ C_F * T * Tdelta1`, feeding both the `|β|⁻¹` tail and the `β = 0` bound
directly into `thm_7_1_IQ0_from_decay`. -/
theorem thm_7_1_IQ0_from_prop_7_2 {ι : Type*} (Q₀ U_nat : ℕ)
    (R : ℕ → ℕ → ℝ → ℂ) (B : ℕ → ℝ)
    (U_set : ℕ → Finset ℕ) (F_set : Finset ι)
    (Rhat_fu : ℕ → ℕ → ℕ → ι → ℝ → ℂ)
    (C_box C_J C_S C_F N K₀ T Tdelta1 : ℝ)
    (hC_box : 0 ≤ C_box) (hC_J : 0 ≤ C_J) (hC_S : 0 ≤ C_S) (hC_F : 0 ≤ C_F)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hT : 0 < T) (hTdelta : 0 ≤ Tdelta1)
    (hB : ∀ q ∈ Finset.Ico 1 Q₀, K₀ / N ≤ B q)
    (hU_sub : ∀ q ∈ Finset.Ico 1 Q₀, U_set q ⊆ Finset.Ico 1 (U_nat + 1))
    (hF_card : (F_set.card : ℝ) ≤ C_F * T * Tdelta1)
    (hR_eq : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (-B q) (B q),
        R q r β = ∑ u ∈ U_set q, ∑ f ∈ F_set, Rhat_fu q r u f β)
    (hR_int_in : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) MeasureTheory.volume (-K₀ / N) (K₀ / N))
    (hR_int_pos : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) MeasureTheory.volume (K₀ / N) (B q))
    (hR_int_neg : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      IntervalIntegrable (fun β ↦ ‖R q r β‖ ^ 2) MeasureTheory.volume (-B q) (-K₀ / N))
    (hfu : ∀ q ∈ Finset.Ico 1 Q₀, ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ u ∈ U_set q, ∃ q₀ u₀ : ℕ, 1 ≤ q₀ ∧ 1 ≤ u₀ ∧ u ^ 2 * q₀ = u₀ * q ∧
        ∀ f ∈ F_set, ∀ β ∈ Set.Icc (-B q) (B q),
          ∃ (nm_box : Finset (ℤ × ℤ)) (cJ cS : ℤ × ℤ → ℂ),
            ‖Rhat_fu q r u f β‖ ≤
              (1 / (u : ℝ) ^ 2) * ∑ nm ∈ nm_box, ‖cJ nm‖ * ‖cS nm‖ ∧
            (nm_box.card : ℝ) ≤ C_box * (u : ℝ) ^ 2 ∧
            (∀ nm ∈ nm_box, ‖cS nm‖ ≤ C_S / Real.sqrt (q₀ : ℝ)) ∧
            (∀ nm ∈ nm_box, ‖cJ nm‖ ≤ C_J * (N / K₀) / T) ∧
            (β ≠ 0 → ∀ nm ∈ nm_box, ‖cJ nm‖ ≤ C_J / (|β| * T))) :
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-B q)..(-K₀ / N), ‖R q r β‖ ^ 2) ≤
      4 * (C_box * C_J * C_S * C_F) ^ 2 * (Q₀ : ℝ) * (U_nat : ℝ) ^ 4 *
        (N / K₀) * Tdelta1 ^ 2 := by
  have hC : 0 ≤ C_box * C_J * C_S * C_F := by positivity
  refine thm_7_1_IQ0_from_decay Q₀ R B (C_box * C_J * C_S * C_F) (U_nat : ℝ) N K₀ Tdelta1
    hC hTdelta hN hK₀ hB hR_int_in hR_int_pos hR_int_neg ?_ ?_
  · intro q hq r hr β hβ hβ0
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hU_sum : ∑ u ∈ U_set q, (u : ℝ) ≤ (U_nat : ℝ) ^ 2 := by
      calc ∑ u ∈ U_set q, (u : ℝ)
          ≤ ∑ u ∈ Finset.Ico 1 (U_nat + 1), (u : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (hU_sub q hq) (fun _ _ _ ↦ by positivity)
        _ ≤ ∑ _u ∈ Finset.Ico 1 (U_nat + 1), (U_nat : ℝ) := by
            refine Finset.sum_le_sum (fun u hu ↦ ?_)
            exact_mod_cast Nat.le_of_lt_succ (Finset.mem_Ico.mp hu).2
        _ = (U_nat : ℝ) ^ 2 := by
            rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
            ring
    have hterm_le : ∀ u ∈ U_set q, ∀ f ∈ F_set,
        ‖Rhat_fu q r u f β‖ ≤
          C_box * C_J * C_S * (u : ℝ) / Real.sqrt (q : ℝ) / T *
            min (N / K₀) (1 / |β|) := by
      intro u hu f hf
      have hu1 : 1 ≤ u := (Finset.mem_Ico.mp (hU_sub q hq hu)).1
      obtain ⟨q₀, u₀, hq₀, hu₀, hrel, hbox_fn⟩ := hfu q hq r hr u hu
      obtain ⟨nm_box, cJ, cS, hrepr, hbox, hcS, hcJ_small, hcJ_dec⟩ := hbox_fn f hf β hβ
      have hsmall : ‖Rhat_fu q r u f β‖ ≤
          C_box * C_J * C_S * (u : ℝ) / (Real.sqrt (q : ℝ) * (K₀ / N) * T) := by
        simpa [abs_of_pos (div_pos hK₀ hN)] using
          prop_7_2_hatRfu_bound hq1 hu1 hq₀ hu₀ hrel nm_box cJ cS
            (Rhat_fu q r u f β) C_box C_J C_S (K₀ / N) T
            hC_box hC_J hC_S (div_pos hK₀ hN).ne' hT hrepr hbox
            (fun nm hnm ↦ by
              rw [abs_of_pos (div_pos hK₀ hN)]
              calc ‖cJ nm‖ ≤ C_J * (N / K₀) / T := hcJ_small nm hnm
                _ = C_J / (K₀ / N * T) := by field_simp)
            hcS
      have hdec : ‖Rhat_fu q r u f β‖ ≤
          C_box * C_J * C_S * (u : ℝ) / (Real.sqrt (q : ℝ) * |β| * T) :=
        prop_7_2_hatRfu_bound hq1 hu1 hq₀ hu₀ hrel nm_box cJ cS
          (Rhat_fu q r u f β) C_box C_J C_S β T
          hC_box hC_J hC_S hβ0 hT hrepr hbox (hcJ_dec hβ0) hcS
      rcases le_total (N / K₀) (1 / |β|) with hle | hle
      · rw [min_eq_left hle]
        calc ‖Rhat_fu q r u f β‖
            ≤ C_box * C_J * C_S * (u : ℝ) / (Real.sqrt (q : ℝ) * (K₀ / N) * T) := hsmall
          _ = C_box * C_J * C_S * (u : ℝ) / Real.sqrt (q : ℝ) / T * (N / K₀) := by field_simp
      · rw [min_eq_right hle]
        calc ‖Rhat_fu q r u f β‖
            ≤ C_box * C_J * C_S * (u : ℝ) / (Real.sqrt (q : ℝ) * |β| * T) := hdec
          _ = C_box * C_J * C_S * (u : ℝ) / Real.sqrt (q : ℝ) / T * (1 / |β|) := by field_simp
    have hnorm : ‖R q r β‖ ≤ ∑ u ∈ U_set q, ∑ f ∈ F_set, ‖Rhat_fu q r u f β‖ := by
      rw [hR_eq q hq r hr β hβ]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ ↦ norm_sum_le _ _))
    have hsum1 : ∑ u ∈ U_set q, ∑ f ∈ F_set, ‖Rhat_fu q r u f β‖ ≤
        ∑ u ∈ U_set q, (F_set.card : ℝ) *
          (C_box * C_J * C_S * (u : ℝ) / Real.sqrt (q : ℝ) / T * min (N / K₀) (1 / |β|)) := by
      refine Finset.sum_le_sum (fun u hu ↦ ?_)
      calc ∑ f ∈ F_set, ‖Rhat_fu q r u f β‖
          ≤ ∑ _f ∈ F_set, (C_box * C_J * C_S * (u : ℝ) / Real.sqrt (q : ℝ) / T *
              min (N / K₀) (1 / |β|)) := Finset.sum_le_sum (fun f hf ↦ hterm_le u hu f hf)
        _ = (F_set.card : ℝ) * (C_box * C_J * C_S * (u : ℝ) / Real.sqrt (q : ℝ) / T *
              min (N / K₀) (1 / |β|)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : (∑ u ∈ U_set q, (F_set.card : ℝ) *
          (C_box * C_J * C_S * (u : ℝ) / Real.sqrt (q : ℝ) / T * min (N / K₀) (1 / |β|))) =
        ((F_set.card : ℝ) * (C_box * C_J * C_S / Real.sqrt (q : ℝ) / T *
          min (N / K₀) (1 / |β|))) * ∑ u ∈ U_set q, (u : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ ↦ ?_)
      ring
    have hpre_nn : 0 ≤ (F_set.card : ℝ) * (C_box * C_J * C_S / Real.sqrt (q : ℝ) / T *
        min (N / K₀) (1 / |β|)) := by positivity
    have hmin_nn : 0 ≤ min (N / K₀) (1 / |β|) := by positivity
    calc ‖R q r β‖
        ≤ ((F_set.card : ℝ) * (C_box * C_J * C_S / Real.sqrt (q : ℝ) / T *
            min (N / K₀) (1 / |β|))) * ∑ u ∈ U_set q, (u : ℝ) := hnorm.trans (hsum1.trans_eq hsum2)
      _ ≤ ((C_F * T * Tdelta1) * (C_box * C_J * C_S / Real.sqrt (q : ℝ) / T *
            min (N / K₀) (1 / |β|))) * (U_nat : ℝ) ^ 2 := by
          gcongr
      _ = (C_box * C_J * C_S * C_F) * (U_nat : ℝ) ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) *
            min (N / K₀) (1 / |β|) := by
          field_simp [hT.ne']
  · intro q hq r hr
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-B q) (B q) := by
      have hBq := hB q hq
      have hKN : 0 ≤ K₀ / N := (div_pos hK₀ hN).le
      exact ⟨by linarith, by linarith⟩
    have hU_sum : ∑ u ∈ U_set q, (u : ℝ) ≤ (U_nat : ℝ) ^ 2 := by
      calc ∑ u ∈ U_set q, (u : ℝ)
          ≤ ∑ u ∈ Finset.Ico 1 (U_nat + 1), (u : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (hU_sub q hq) (fun _ _ _ ↦ by positivity)
        _ ≤ ∑ _u ∈ Finset.Ico 1 (U_nat + 1), (U_nat : ℝ) := by
            refine Finset.sum_le_sum (fun u hu ↦ ?_)
            exact_mod_cast Nat.le_of_lt_succ (Finset.mem_Ico.mp hu).2
        _ = (U_nat : ℝ) ^ 2 := by
            rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
            ring
    have hterm_le : ∀ u ∈ U_set q, ∀ f ∈ F_set,
        ‖Rhat_fu q r u f 0‖ ≤
          C_box * C_J * C_S * (u : ℝ) / (Real.sqrt (q : ℝ) * (K₀ / N) * T) := by
      intro u hu f hf
      have hu1 : 1 ≤ u := (Finset.mem_Ico.mp (hU_sub q hq hu)).1
      obtain ⟨q₀, u₀, hq₀, hu₀, hrel, hbox_fn⟩ := hfu q hq r hr u hu
      obtain ⟨nm_box, cJ, cS, hrepr, hbox, hcS, hcJ_small, _⟩ := hbox_fn f hf 0 h0_mem
      simpa [abs_of_pos (div_pos hK₀ hN)] using
        prop_7_2_hatRfu_bound hq1 hu1 hq₀ hu₀ hrel nm_box cJ cS
          (Rhat_fu q r u f 0) C_box C_J C_S (K₀ / N) T
          hC_box hC_J hC_S (div_pos hK₀ hN).ne' hT hrepr hbox
          (fun nm hnm ↦ by
            rw [abs_of_pos (div_pos hK₀ hN)]
            calc ‖cJ nm‖ ≤ C_J * (N / K₀) / T := hcJ_small nm hnm
              _ = C_J / (K₀ / N * T) := by field_simp)
          hcS
    have hnorm : ‖R q r 0‖ ≤ ∑ u ∈ U_set q, ∑ f ∈ F_set, ‖Rhat_fu q r u f 0‖ := by
      rw [hR_eq q hq r hr 0 h0_mem]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ ↦ norm_sum_le _ _))
    have hsum1 : ∑ u ∈ U_set q, ∑ f ∈ F_set, ‖Rhat_fu q r u f 0‖ ≤
        ∑ u ∈ U_set q, (F_set.card : ℝ) *
          (C_box * C_J * C_S * (u : ℝ) / (Real.sqrt (q : ℝ) * (K₀ / N) * T)) := by
      refine Finset.sum_le_sum (fun u hu ↦ ?_)
      calc ∑ f ∈ F_set, ‖Rhat_fu q r u f 0‖
          ≤ ∑ _f ∈ F_set, (C_box * C_J * C_S * (u : ℝ) / (Real.sqrt (q : ℝ) * (K₀ / N) * T)) :=
            Finset.sum_le_sum (fun f hf ↦ hterm_le u hu f hf)
        _ = (F_set.card : ℝ) *
              (C_box * C_J * C_S * (u : ℝ) / (Real.sqrt (q : ℝ) * (K₀ / N) * T)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : (∑ u ∈ U_set q, (F_set.card : ℝ) *
          (C_box * C_J * C_S * (u : ℝ) / (Real.sqrt (q : ℝ) * (K₀ / N) * T))) =
        ((F_set.card : ℝ) * (C_box * C_J * C_S / (Real.sqrt (q : ℝ) * (K₀ / N) * T))) *
          ∑ u ∈ U_set q, (u : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ ↦ ?_)
      ring
    have hpre_nn : 0 ≤ (F_set.card : ℝ) *
        (C_box * C_J * C_S / (Real.sqrt (q : ℝ) * (K₀ / N) * T)) := by positivity
    calc ‖R q r 0‖
        ≤ ((F_set.card : ℝ) * (C_box * C_J * C_S / (Real.sqrt (q : ℝ) * (K₀ / N) * T))) *
            ∑ u ∈ U_set q, (u : ℝ) := hnorm.trans (hsum1.trans_eq hsum2)
      _ ≤ ((C_F * T * Tdelta1) * (C_box * C_J * C_S / (Real.sqrt (q : ℝ) * (K₀ / N) * T))) *
            (U_nat : ℝ) ^ 2 := by
          gcongr
      _ = (C_box * C_J * C_S * C_F) * (N / K₀) * (U_nat : ℝ) ^ 2 * Tdelta1 /
            Real.sqrt (q : ℝ) := by
          field_simp [hT.ne', hK₀.ne', hN.ne']

/-- **Major-Arc Spike Partition Collapse**: Under $2 K_0 Q_0^2 \le N$, on any single major arc
$(q, r)$ with $1 \le q < Q_0$, $\gcd(r, q) = 1$, and $\hat{\varphi}(\dots) \ne 0$, the sum of
all major-arc hat spikes equals the $(q, r)$-term alone. -/
theorem farey_majorArc_sum_eq_single {Q₀ q r : ℕ} {N K₀ θ : ℝ}
    (hN : 0 < N) (hK₀ : 0 < K₀)
    (hq : 1 ≤ q) (hqQ : q < Q₀) (hr : r < q) (hcr : Nat.Coprime r q)
    (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (hsupp : hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ))) ≠ 0) :
    (∑ q' ∈ Finset.Ico 1 Q₀,
      ∑ r' ∈ (Finset.range q').filter (fun r' ↦ Nat.Coprime r' q'),
        hatFunc (N / K₀ * (θ - (r' : ℝ) / (q' : ℝ)))) =
      hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ))) := by
  have hq_mem : q ∈ Finset.Ico 1 Q₀ := Finset.mem_Ico.mpr ⟨hq, hqQ⟩
  have hr_mem : r ∈ (Finset.range q).filter (fun r' ↦ Nat.Coprime r' q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hcr⟩
  rw [← Finset.add_sum_erase _ _ hq_mem]
  have hrest_zero :
      ∑ q' ∈ (Finset.Ico 1 Q₀).erase q,
        ∑ r' ∈ (Finset.range q').filter (fun r' ↦ Nat.Coprime r' q'),
          hatFunc (N / K₀ * (θ - (r' : ℝ) / (q' : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun q' hq' ↦ ?_
    have hq'_ne : q' ≠ q := (Finset.mem_erase.mp hq').1
    have hq'_mem := Finset.mem_Ico.mp (Finset.mem_erase.mp hq').2
    refine Finset.sum_eq_zero fun r' hr' ↦ ?_
    have hcr' := (Finset.mem_filter.mp hr').2
    exact farey_hatFunc_disjoint hN hK₀ hq hqQ hq'_mem.1 hq'_mem.2 hcr hcr'
      (fun hpair ↦ hq'_ne ((Prod.ext_iff.mp hpair).1.symm)) hdisj hsupp
  rw [hrest_zero, add_zero, ← Finset.add_sum_erase _ _ hr_mem]
  have hinner_zero :
      ∑ r' ∈ ((Finset.range q).filter (fun r' ↦ Nat.Coprime r' q)).erase r,
        hatFunc (N / K₀ * (θ - (r' : ℝ) / (q : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun r' hr' ↦ ?_
    have hr'_ne : r' ≠ r := (Finset.mem_erase.mp hr').1
    have hcr' := (Finset.mem_filter.mp (Finset.mem_erase.mp hr').2).2
    exact farey_hatFunc_disjoint hN hK₀ hq hqQ hq hqQ hcr hcr'
      (fun hpair ↦ hr'_ne ((Prod.ext_iff.mp hpair).2.symm)) hdisj hsupp
  rw [hinner_zero, add_zero]

/-- **Major-Arc Spike Bound**: Under $2 K_0 Q_0^2 \le N$, the sum of all hat-function major-arc
spikes is bounded between $0$ and $1$ everywhere on $\mathbb{R}$. -/
theorem farey_majorArc_sum_le_one {Q₀ : ℕ} {N K₀ θ : ℝ}
    (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) :
    ∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ))) ≤ 1 := by
  by_cases hzero : ∀ q ∈ Finset.Ico 1 Q₀,
      ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ))) = 0
  · have hsum0 :
        ∑ q ∈ Finset.Ico 1 Q₀,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ))) = 0 :=
      Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun r hr ↦ hzero q hq r hr
    rw [hsum0]
    exact zero_le_one
  · push Not at hzero
    rcases hzero with ⟨q, hq, r, hr, hsupp⟩
    have hq_mem := Finset.mem_Ico.mp hq
    have hr_mem := Finset.mem_filter.mp hr
    rw [farey_majorArc_sum_eq_single hN hK₀ hq_mem.1 hq_mem.2
      (Finset.mem_range.mp hr_mem.1) hr_mem.2 hdisj hsupp]
    exact hatFunc_le_one _

/-- **Interior Major-Arc Integral Identity**: On any interior arc $r/q$ ($1 \le r < q$,
$K_0 / N \le 1 / q$), the unit-interval integral against the rescaled hat spike equals the
local $\beta \in [-K_0/N, K_0/N]$ integral. -/
theorem majorArc_interior_integral_eq {q r : ℕ} {N K₀ : ℝ} (f : ℝ → ℂ)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hr1 : 1 ≤ r) (hrq : r < q)
    (hKN_le : K₀ / N ≤ 1 / (q : ℝ)) (hf : Continuous f) :
    ∫ θ in (0 : ℝ)..1,
      (hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ))) : ℂ) * f θ =
    ∫ β in (-K₀ / N)..(K₀ / N),
      (hatFunc (N / K₀ * β) : ℂ) * f ((r : ℝ) / (q : ℝ) + β) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast lt_trans Nat.zero_lt_one (lt_of_le_of_lt hr1 hrq)
  let c : ℝ := (r : ℝ) / (q : ℝ)
  let g : ℝ → ℂ := fun β ↦ (hatFunc (N / K₀ * β) : ℂ) * f (c + β)
  have hg_cont : Continuous g := by
    refine Continuous.mul (Complex.continuous_ofReal.comp ?_)
      (hf.comp (continuous_const.add continuous_id))
    unfold hatFunc
    fun_prop
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
    fun a b ↦ hg_cont.intervalIntegrable a b
  have hshift :
      ∫ θ in (0 : ℝ)..1, (hatFunc (N / K₀ * (θ - c)) : ℂ) * f θ =
      ∫ β in (0 - c)..(1 - c), g β := by
    have heq : (fun θ : ℝ ↦ (hatFunc (N / K₀ * (θ - c)) : ℂ) * f θ) =
        fun θ ↦ g (θ - c) := by
      ext θ
      simp [g, c]
    rw [heq]
    exact intervalIntegral.integral_comp_sub_right g c
  have hc_ge : K₀ / N ≤ c := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    exact hKN_le.trans (div_le_div_of_nonneg_right h1 hq_pos.le)
  have hc_le : c ≤ 1 - K₀ / N := by
    have hr_le : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hrq
    have h1 : c + 1 / (q : ℝ) ≤ 1 := by
      dsimp only [c]
      rw [← add_div, div_le_one hq_pos]
      exact hr_le
    linarith
  have hleft : ∫ β in (0 - c)..(-K₀ / N), g β = 0 := by
    rw [intervalIntegral.integral_congr (fun β hβ ↦ ?_), intervalIntegral.integral_zero]
    rw [neg_div] at hβ
    rw [Set.uIcc_of_le (by linarith)] at hβ
    have hle : β ≤ -(K₀ / N) := hβ.2
    have hhat0 : hatFunc (N / K₀ * β) = 0 := by
      refine hatFunc_eq_zero_of_one_le ?_
      have hNK_pos : 0 < N / K₀ := div_pos hN hK₀
      rw [abs_mul, abs_of_pos hNK_pos]
      have habs : K₀ / N ≤ |β| := by
        have hneg : K₀ / N ≤ -β := by linarith
        exact hneg.trans (neg_le_abs β)
      calc (1 : ℝ) = N / K₀ * (K₀ / N) := by field_simp [hN.ne', hK₀.ne']
        _ ≤ N / K₀ * |β| := mul_le_mul_of_nonneg_left habs hNK_pos.le
    simp [g, hhat0]
  have hright : ∫ β in (K₀ / N)..(1 - c), g β = 0 := by
    rw [intervalIntegral.integral_congr (fun β hβ ↦ ?_), intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le (by linarith)] at hβ
    have hge : K₀ / N ≤ β := hβ.1
    have hhat0 : hatFunc (N / K₀ * β) = 0 := by
      refine hatFunc_eq_zero_of_one_le ?_
      have hNK_pos : 0 < N / K₀ := div_pos hN hK₀
      rw [abs_mul, abs_of_pos hNK_pos]
      have habs : K₀ / N ≤ |β| := hge.trans (le_abs_self β)
      calc (1 : ℝ) = N / K₀ * (K₀ / N) := by field_simp [hN.ne', hK₀.ne']
        _ ≤ N / K₀ * |β| := mul_le_mul_of_nonneg_left habs hNK_pos.le
    simp [g, hhat0]
  rw [hshift]
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int (0 - c) (-K₀ / N)) (hg_int (-K₀ / N) (K₀ / N))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int (0 - c) (K₀ / N)) (hg_int (K₀ / N) (1 - c))
  rw [hleft, zero_add] at h1
  rw [← h1, hright, add_zero] at h2
  exact h2.symm

/-- **Origin Major-Arc Wrap-Around Integral Identity**: For a $1$-periodic continuous function
$f : \mathbb{R} \to \mathbb{C}$ and $K_0 / N \le 1 / 2$, the unit-interval integral against the
wrap-around hat spike $\hat{\varphi}(N \theta / K_0) + \hat{\varphi}(N (\theta - 1) / K_0)$ equals
the local $\beta \in [-K_0/N, K_0/N]$ integral. -/
theorem majorArc_origin_integral_eq {N K₀ : ℝ} (f : ℝ → ℂ)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hKN_le : K₀ / N ≤ 1 / 2)
    (hf : Continuous f) (hper : ∀ θ : ℝ, f (θ + 1) = f θ) :
    ∫ θ in (0 : ℝ)..1,
      ((hatFunc (N / K₀ * θ) + hatFunc (N / K₀ * (θ - 1)) : ℝ) : ℂ) * f θ =
    ∫ β in (-K₀ / N)..(K₀ / N),
      (hatFunc (N / K₀ * β) : ℂ) * f β := by
  let g : ℝ → ℂ := fun β ↦ (hatFunc (N / K₀ * β) : ℂ) * f β
  have hhat_cont : Continuous hatFunc := by unfold hatFunc; fun_prop
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp (hhat_cont.comp (continuous_const.mul continuous_id))).mul hf
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
    fun a b ↦ hg_cont.intervalIntegrable a b
  have hg1_cont : Continuous (fun θ : ℝ ↦ (hatFunc (N / K₀ * (θ - 1)) : ℂ) * f θ) :=
    (Complex.continuous_ofReal.comp
      (hhat_cont.comp (continuous_const.mul (continuous_id.sub continuous_const)))).mul hf
  have hsplit_int :
      ∫ θ in (0 : ℝ)..1,
        ((hatFunc (N / K₀ * θ) + hatFunc (N / K₀ * (θ - 1)) : ℝ) : ℂ) * f θ =
      (∫ θ in (0 : ℝ)..1, g θ) +
        (∫ θ in (0 : ℝ)..1, (hatFunc (N / K₀ * (θ - 1)) : ℂ) * f θ) := by
    have heq : (fun θ : ℝ ↦
        ((hatFunc (N / K₀ * θ) + hatFunc (N / K₀ * (θ - 1)) : ℝ) : ℂ) * f θ) =
        fun θ ↦ g θ + (hatFunc (N / K₀ * (θ - 1)) : ℂ) * f θ := by
      ext θ
      simp [g, Complex.ofReal_add, add_mul]
    rw [heq]
    exact intervalIntegral.integral_add (hg_int 0 1) (hg1_cont.intervalIntegrable 0 1)
  have hzero_right : ∫ θ in (K₀ / N)..1, g θ = 0 := by
    rw [intervalIntegral.integral_congr (fun θ hθ ↦ ?_), intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le (by linarith)] at hθ
    have hge : K₀ / N ≤ θ := hθ.1
    have hhat0 : hatFunc (N / K₀ * θ) = 0 := by
      refine hatFunc_eq_zero_of_one_le ?_
      have hNK_pos : 0 < N / K₀ := div_pos hN hK₀
      rw [abs_mul, abs_of_pos hNK_pos]
      have habs : K₀ / N ≤ |θ| := hge.trans (le_abs_self θ)
      calc (1 : ℝ) = N / K₀ * (K₀ / N) := by field_simp [hN.ne', hK₀.ne']
        _ ≤ N / K₀ * |θ| := mul_le_mul_of_nonneg_left habs hNK_pos.le
    simp [g, hhat0]
  have hpart1 : ∫ θ in (0 : ℝ)..1, g θ = ∫ β in (0 : ℝ)..(K₀ / N), g β := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int 0 (K₀ / N)) (hg_int (K₀ / N) 1)
    rw [hzero_right, add_zero] at h1
    exact h1.symm
  have hshift2 :
      ∫ θ in (0 : ℝ)..1, (hatFunc (N / K₀ * (θ - 1)) : ℂ) * f θ =
      ∫ β in (-1 : ℝ)..0, g β := by
    have heq : (fun θ : ℝ ↦ (hatFunc (N / K₀ * (θ - 1)) : ℂ) * f θ) =
        fun θ ↦ g (θ - 1) := by
      ext θ
      dsimp only [g]
      congr 1
      have hp := hper (θ - 1)
      rw [sub_add_cancel] at hp
      exact hp
    rw [heq, intervalIntegral.integral_comp_sub_right g 1]
    norm_num
  have hzero_left : ∫ β in (-1 : ℝ)..(-K₀ / N), g β = 0 := by
    rw [intervalIntegral.integral_congr (fun β hβ ↦ ?_), intervalIntegral.integral_zero]
    rw [neg_div] at hβ
    rw [Set.uIcc_of_le (by linarith)] at hβ
    have hle : β ≤ -(K₀ / N) := hβ.2
    have hhat0 : hatFunc (N / K₀ * β) = 0 := by
      refine hatFunc_eq_zero_of_one_le ?_
      have hNK_pos : 0 < N / K₀ := div_pos hN hK₀
      rw [abs_mul, abs_of_pos hNK_pos]
      have habs : K₀ / N ≤ |β| := by
        have hneg : K₀ / N ≤ -β := by linarith
        exact hneg.trans (neg_le_abs β)
      calc (1 : ℝ) = N / K₀ * (K₀ / N) := by field_simp [hN.ne', hK₀.ne']
        _ ≤ N / K₀ * |β| := mul_le_mul_of_nonneg_left habs hNK_pos.le
    simp [g, hhat0]
  have hpart2 : ∫ β in (-1 : ℝ)..0, g β = ∫ β in (-K₀ / N)..0, g β := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int (-1) (-K₀ / N)) (hg_int (-K₀ / N) 0)
    rw [hzero_left, zero_add] at h1
    exact h1.symm
  rw [hsplit_int, hpart1, hshift2, hpart2, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hg_int (-K₀ / N) 0) (hg_int 0 (K₀ / N))

/-- Periodic Farey major-arc spike function $T_{\mathrm{arc}}(\theta)$ on $[0, 1]$: sums the
rescaled hat spikes over all reduced fractions $r/q$ with $1 \le q < Q_0$, wrapping the $0/1$
arc around $0 \equiv 1 \pmod 1$. -/
@[expose] noncomputable def fareySpike (Q₀ : ℕ) (N K₀ θ : ℝ) : ℂ :=
  ((∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        if q = 1 ∧ r = 0 then hatFunc (N / K₀ * θ) + hatFunc (N / K₀ * (θ - 1))
        else hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ))) : ℝ) : ℂ)

private lemma intervalIntegrable_finset_sum_01' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ a ∈ s, IntervalIntegrable (f a) MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun θ ↦ ∑ a ∈ s, f a θ) MeasureTheory.volume 0 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp [intervalIntegrable_const]
  | @insert a s ha ih =>
    have heq : (fun θ ↦ ∑ b ∈ insert a s, f b θ) =
        fun θ ↦ f a θ + ∑ b ∈ s, f b θ := by
      ext θ; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_01' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ a ∈ s, IntervalIntegrable (f a) MeasureTheory.volume 0 1) :
    ∫ θ in (0 : ℝ)..1, ∑ a ∈ s, f a θ = ∑ a ∈ s, ∫ θ in (0 : ℝ)..1, f a θ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun θ ↦ ∑ b ∈ insert a s, f b θ) =
        fun θ ↦ f a θ + ∑ b ∈ s, f b θ := by
      ext θ; exact Finset.sum_insert ha
    rw [heq, intervalIntegral.integral_add
      (hf a (Finset.mem_insert_self a s))
      (intervalIntegrable_finset_sum_01' s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      Finset.sum_insert ha, ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- **Exact Major-Arc Integral Identity (`M_N = Re(majorArcTerm)`)**:
Under $2 K_0 Q_0^2 \le N$ and $2 \le Q_0$, for $R(\theta) = \sum_{\gamma \in F} e(n_\gamma \theta)$
with integer curvatures $n_\gamma \in \mathbb{Z}$, the analytic major-arc Fourier coefficient
`majorArcTerm (fareySpike Q₀ N K₀) R n` equals the exact local $\beta$-integral sum over
$1 \le q < Q_0$, $(r, q) = 1$, $\gamma \in F$. -/
theorem majorArcTerm_eq_local_sum {G : Type*} (F : Finset G) (n_γ : G → ℤ) (n : ℤ)
    (Q₀ : ℕ) (N K₀ : ℝ)
    (hQ₀ : 2 ≤ Q₀) (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) :
    let Rhat : ℝ → ℂ := fun θ ↦
      ∑ γ ∈ F, Complex.exp (2 * Real.pi * Complex.I * θ * (n_γ γ : ℝ))
    majorArcTerm (fareySpike Q₀ N K₀) Rhat n =
      ∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∑ γ ∈ F,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r : ℤ) * (n_γ γ - n) : ℤ) : ℝ) / (q : ℝ)) *
            ∫ β in (-K₀ / N)..(K₀ / N),
              (hatFunc (N / K₀ * β) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * β * ((n_γ γ - n : ℤ) : ℝ)) := by
  intro Rhat
  have hQ_ge2 : (2 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ₀
  have hKN_half : K₀ / N ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by nlinarith
    have h1 : 2 * K₀ * 4 ≤ N := (mul_le_mul_of_nonneg_left h4 (by positivity)).trans hdisj
    rw [div_le_div_iff₀ hN (by norm_num)]
    linarith
  have hKN_q : ∀ q ∈ Finset.Ico 1 Q₀, K₀ / N ≤ 1 / (q : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have hqQ : q < Q₀ := (Finset.mem_Ico.mp hq).2
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hq_le : (q : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by
      have h1 : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hqQ.le
      nlinarith
    have hKN_Q : K₀ / N ≤ 1 / (Q₀ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hN (by positivity)]
      linarith
    exact hKN_Q.trans (div_le_div_of_nonneg_left zero_le_one hq_pos hq_le)
  have hhat_cont : Continuous hatFunc := by unfold hatFunc; fun_prop
  have hexp_cont : ∀ m : ℤ,
      Continuous (fun θ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * θ * (m : ℝ))) := by
    intro m; fun_prop
  have hterm_int : ∀ q ∈ Finset.Ico 1 Q₀,
      ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), ∀ γ ∈ F,
      IntervalIntegrable (fun θ : ℝ ↦
        ((if q = 1 ∧ r = 0 then hatFunc (N / K₀ * θ) + hatFunc (N / K₀ * (θ - 1))
          else hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ))) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * θ * ((n_γ γ - n : ℤ) : ℝ)))
        MeasureTheory.volume 0 1 := by
    intro q _ r _ γ _
    refine Continuous.intervalIntegrable ?_ 0 1
    refine Continuous.mul (Complex.continuous_ofReal.comp ?_) (hexp_cont _)
    split_ifs
    · exact (hhat_cont.comp (continuous_const.mul continuous_id)).add
        (hhat_cont.comp (continuous_const.mul (continuous_id.sub continuous_const)))
    · exact hhat_cont.comp (continuous_const.mul (continuous_id.sub continuous_const))
  dsimp only [majorArcTerm, fourierCoeffUnit]
  have hrew : (fun θ : ℝ ↦ fareySpike Q₀ N K₀ θ * Rhat θ *
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℤ) * θ)) =
      fun θ : ℝ ↦ ∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∑ γ ∈ F,
            ((if q = 1 ∧ r = 0 then hatFunc (N / K₀ * θ) + hatFunc (N / K₀ * (θ - 1))
              else hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ))) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * θ * ((n_γ γ - n : ℤ) : ℝ)) := by
    ext θ
    simp only [fareySpike, Rhat, Complex.ofReal_sum]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hrew, integral_finset_sum_01' (Finset.Ico 1 Q₀) _]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [integral_finset_sum_01' ((Finset.range q).filter (fun r ↦ Nat.Coprime r q)) _]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [integral_finset_sum_01' F _]
      · refine Finset.sum_congr rfl fun γ _ ↦ ?_
        have hq_mem := Finset.mem_Ico.mp hq
        have hr_mem := Finset.mem_filter.mp hr
        have hr_lt : r < q := Finset.mem_range.mp hr_mem.1
        by_cases hqr : q = 1 ∧ r = 0
        · rcases hqr with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [show ((0 : ℕ) : ℤ) * (n_γ γ - n) = 0 by simp,
            show (2 * Real.pi * Complex.I * (((0 : ℤ) : ℝ) : ℂ) / ((1 : ℕ) : ℝ)) = 0 by simp,
            Complex.exp_zero, one_mul]
          refine majorArc_origin_integral_eq
            (fun θ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * θ * ((n_γ γ - n : ℤ) : ℝ)))
            hN hK₀ hKN_half (hexp_cont _) (fun θ ↦ ?_)
          have heq : 2 * Real.pi * Complex.I * ((θ + 1 : ℝ) : ℂ) * ((n_γ γ - n : ℤ) : ℝ) =
              2 * Real.pi * Complex.I * (θ : ℂ) * ((n_γ γ - n : ℤ) : ℝ) +
                ((n_γ γ - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; ring
          rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        · have hr1 : 1 ≤ r := by
            by_contra hr0
            have hr_eq : r = 0 := by omega
            subst hr_eq
            have hq_eq : q = 1 := by simpa using hr_mem.2
            exact hqr ⟨hq_eq, rfl⟩
          simp only [hqr, ↓reduceIte]
          rw [majorArc_interior_integral_eq
            (fun θ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * θ * ((n_γ γ - n : ℤ) : ℝ)))
            hN hK₀ hr1 hr_lt (hKN_q q hq) (hexp_cont _)]
          have heq_int :
              (fun β : ℝ ↦ (hatFunc (N / K₀ * β) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
                  ((n_γ γ - n : ℤ) : ℝ))) =
              fun β : ℝ ↦
                Complex.exp (2 * Real.pi * Complex.I *
                  (((r : ℤ) * (n_γ γ - n) : ℤ) : ℝ) / (q : ℝ)) *
                ((hatFunc (N / K₀ * β) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * β * ((n_γ γ - n : ℤ) : ℝ))) := by
            ext β
            have harg :
                2 * Real.pi * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
                    ((n_γ γ - n : ℤ) : ℝ) =
                  2 * Real.pi * Complex.I *
                      (((r : ℤ) * (n_γ γ - n) : ℤ) : ℝ) / (q : ℝ) +
                    2 * Real.pi * Complex.I * β * ((n_γ γ - n : ℤ) : ℝ) := by
              push_cast; ring
            rw [harg, Complex.exp_add]
            ring
          rw [heq_int, intervalIntegral.integral_const_mul]
      · exact fun γ hγ ↦ hterm_int q hq r hr γ hγ
    · exact fun r hr ↦ intervalIntegrable_finset_sum_01' F _ fun γ hγ ↦ hterm_int q hq r hr γ hγ
  · exact fun q hq ↦ intervalIntegrable_finset_sum_01' _ _ fun r hr ↦
      intervalIntegrable_finset_sum_01' F _ fun γ hγ ↦ hterm_int q hq r hr γ hγ

end Papers.arxiv_1205_4416
