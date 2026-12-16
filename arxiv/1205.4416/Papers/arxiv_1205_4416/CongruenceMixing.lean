/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.SpectralTransference
public import Papers.arxiv_1205_4416.PattersonSullivan
public import Papers.arxiv_1205_4416.Section4Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Congruence-Quotient Mixing from Finite-Group Spectral Gap & $\mathbb{H}^3$ Ball Counting

Bridges the finite-group random-walk equidistribution (`cayleyAvg_iter_pointwise_equidist` in
`SpectralTransference.lean`) to hyperbolic-ball coset equidistribution on
$\mathrm{SL}_2(\mathbb{C})$ convolved with a $K$-step Cayley walk `finProd`, using
`abs_h3Dist_basepoint_mul_sub_le` and `h3Annulus_card_le_of_ballCounting`.
-/

public section

namespace Papers.arxiv_1205_4416

open Finset

private lemma finProd_cons {G : Type*} [Monoid G] {K : ℕ} (s : G) (w : Fin K → G) :
    finProd (Fin.cons s w) = s * finProd w := by
  simp [finProd]

private lemma finProd_map_monoidHom {G H : Type*} [Monoid G] [Monoid H] (φ : G →* H) :
    ∀ {K : ℕ} (w : Fin K → G), φ (finProd w) = finProd (fun i ↦ φ (w i))
  | 0, _ => by simp [finProd]
  | _ + 1, w => by
    simp only [finProd, map_mul]
    congr 1
    exact finProd_map_monoidHom φ (fun i ↦ w i.succ)

/-- Expresses the `K`-th iterate `(cayleyAvg S)^[K] f g` as the normalized sum over `K`-tuples
`w ∈ Fintype.piFinset (fun _ : Fin K ↦ S)` of `f (finProd w * g)`. -/
theorem cayleyAvg_iter_eq_finProd_sum {G : Type*} [Group G]
    (S : Finset G) (hS_ne : S.Nonempty) (K : ℕ) (f : G → ℝ) (g : G) :
    (cayleyAvg S)^[K] f g =
      (∑ w ∈ Fintype.piFinset (fun _ : Fin K ↦ S), f (finProd w * g)) / (S.card : ℝ) ^ K := by
  induction K generalizing f with
  | zero =>
    simp [finProd]
  | succ K ih =>
    rw [Function.iterate_succ_apply, ih (cayleyAvg S f)]
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    have hnum :
        (∑ w ∈ Fintype.piFinset (fun _ : Fin K ↦ S), cayleyAvg S f (finProd w * g)) =
          (∑ w ∈ Fintype.piFinset (fun _ : Fin (K + 1) ↦ S), f (finProd w * g)) /
            (S.card : ℝ) := by
      simp only [cayleyAvg, div_eq_mul_inv, ← Finset.sum_mul]
      congr 1
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ Fin.cons p.2 p.1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
        intro i
        refine Fin.cases ?_ ?_ i
        · exact hp.2
        · exact hp.1
      · intro p₁ _ p₂ _ h
        ext i
        · have := congr_fun h i.succ
          simpa using this
        · have := congr_fun h 0
          simpa using this
      · intro a ha
        simp only [Fintype.mem_piFinset] at ha
        refine ⟨((fun i ↦ a i.succ), a 0), ?_, ?_⟩
        · simp only [Finset.mem_product, Fintype.mem_piFinset]
          exact ⟨fun i ↦ ha i.succ, ha 0⟩
        · ext i
          refine Fin.cases rfl (fun _ ↦ rfl) i
      · intro p _
        rw [finProd_cons, mul_assoc]
    rw [hnum, div_div, pow_succ', mul_comm (S.card : ℝ)]

/-- Hyperbolic-distance triangle bound for a `K`-step product `finProd w` of elements of `S`. -/
theorem h3Dist_basepoint_finProd_le
    (S : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)) (η_step : ℝ)
    (hstep : ∀ s ∈ S, h3Dist (h3Act s h3Basepoint) h3Basepoint ≤ η_step) :
    ∀ {K : ℕ} (w : Fin K → Matrix.SpecialLinearGroup (Fin 2) ℂ),
      (∀ i, w i ∈ S) → h3Dist (h3Act (finProd w) h3Basepoint) h3Basepoint ≤ (K : ℝ) * η_step
  | 0, _, _ => by simp [finProd, h3Act_one, h3Dist_self]
  | K + 1, w, hw => by
    have h1 := h3Dist_basepoint_mul_le (w 0) (finProd (fun i ↦ w i.succ))
    have h2 := hstep (w 0) (hw 0)
    have h3 := h3Dist_basepoint_finProd_le S η_step hstep (fun i ↦ w i.succ) (fun i ↦ hw i.succ)
    change h3Dist (h3Act (w 0 * finProd (fun i ↦ w i.succ)) h3Basepoint) h3Basepoint ≤
      ((K + 1 : ℕ) : ℝ) * η_step
    push_cast
    linarith [h1, h2, h3]

/-- **Random-Walk Convolution Coset Equidistribution**:
convolving a base finset `F_base ⊆ SL₂(ℂ)` with `K`-step Cayley words `w ∈ S^K` (where
`coset` is injective on `S` and `S.image coset` has $L^2$ spectral contraction `ρ` on the
finite group `G`, and each step in `S` moves the basepoint `j` by at most `η_step`) yields
ball-level coset equidistribution up to `(F_base.card) * |S|^K * |ρ|^K` plus `|S|^K` times
the `K * η_step`-annulus cardinality of `F_base`. -/
theorem walk_coset_h3Ball_equidist
    (F_base S : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {G : Type*} [Fintype G] [Group G] [DecidableEq G]
    (coset : Matrix.SpecialLinearGroup (Fin 2) ℂ →* G)
    (hS_ne : S.Nonempty) (hInj : Set.InjOn coset S)
    {ρ : ℝ}
    (hgap : ∀ φ : G → ℝ, (∑ g : G, φ g = 0) →
      ∑ g : G, (cayleyAvg (S.image coset) φ g) ^ 2 ≤ ρ ^ 2 * ∑ g : G, φ g ^ 2)
    (η_step : ℝ)
    (hη_step : ∀ s ∈ S, h3Dist (h3Act s h3Basepoint) h3Basepoint ≤ η_step)
    (K : ℕ) (γ₀ : G) (t : ℝ) :
    let W_K := Fintype.piFinset (fun _ : Fin K ↦ S)
    let F_walk := W_K ×ˢ F_base
    let d : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ :=
      fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint
    |(((F_walk.filter (fun x ↦ coset (finProd x.1 * x.2) = γ₀ ∧
          d (finProd x.1 * x.2) ≤ t)).card : ℝ) -
        (1 / (Fintype.card G : ℝ)) *
          ((F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ t)).card : ℝ))| ≤
      (F_base.card : ℝ) * (S.card : ℝ) ^ K * |ρ| ^ K +
        (S.card : ℝ) ^ K *
          ((F_base.filter (fun g ↦
            t - (K : ℝ) * η_step < d g ∧ d g ≤ t + (K : ℝ) * η_step)).card : ℝ) := by
  classical
  intro W_K F_walk d
  have hS_G_ne : (S.image coset).Nonempty := hS_ne.image coset
  have hcard_SG : (S.image coset).card = S.card := Finset.card_image_of_injOn hInj
  have hW_card : W_K.card = S.card ^ K := by
    simp [W_K, Fintype.card_piFinset]
  have hSG_pow : ((S.image coset).card : ℝ) ^ K = (S.card : ℝ) ^ K := by rw [hcard_SG]
  have hwalk_eq : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      ((W_K.filter (fun w ↦ coset (finProd w * g) = γ₀)).card : ℝ) =
        (S.card : ℝ) ^ K *
          (cayleyAvg (S.image coset))^[K] (fun x ↦ if x = γ₀ then (1 : ℝ) else 0) (coset g) := by
    intro g
    rw [cayleyAvg_iter_eq_finProd_sum (S.image coset) hS_G_ne K _ (coset g), hSG_pow]
    have hS_pos : (0 : ℝ) < (S.card : ℝ) ^ K := pow_pos (Nat.cast_pos.mpr hS_ne.card_pos) K
    rw [mul_div_cancel₀ _ hS_pos.ne']
    have hsum_bij :
        (∑ w ∈ Fintype.piFinset (fun _ : Fin K ↦ S.image coset),
          if finProd w * coset g = γ₀ then (1 : ℝ) else 0) =
        ∑ w ∈ W_K, if coset (finProd w * g) = γ₀ then (1 : ℝ) else 0 := by
      symm
      refine Finset.sum_bij (fun w _ i ↦ coset (w i)) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [W_K, Fintype.mem_piFinset] at hw ⊢
        intro i
        exact Finset.mem_image_of_mem coset (hw i)
      · intro w₁ hw₁ w₂ hw₂ heq
        simp only [W_K, Fintype.mem_piFinset] at hw₁ hw₂
        funext i
        exact hInj (hw₁ i) (hw₂ i) (congr_fun heq i)
      · intro u hu
        simp only [Fintype.mem_piFinset, Finset.mem_image] at hu
        choose w hw_mem hw_eq using hu
        refine ⟨w, Fintype.mem_piFinset.mpr hw_mem, funext hw_eq⟩
      · intro w _
        rw [map_mul, finProd_map_monoidHom]
    rw [hsum_bij]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  let F_in := F_base.filter (fun g ↦ d g ≤ t - (K : ℝ) * η_step)
  let F_bdry := F_base.filter (fun g ↦
    t - (K : ℝ) * η_step < d g ∧ d g ≤ t + (K : ℝ) * η_step)
  have hF_in_sub : F_in ⊆ F_base := Finset.filter_subset _ _
  have hF_bdry_sub : F_bdry ⊆ F_base := Finset.filter_subset _ _
  have hterm_diff : ∀ g ∈ F_base,
      |((W_K.filter (fun w ↦ coset (finProd w * g) = γ₀ ∧ d (finProd w * g) ≤ t)).card : ℝ) -
        (1 / (Fintype.card G : ℝ)) *
          ((W_K.filter (fun w ↦ d (finProd w * g) ≤ t)).card : ℝ)| ≤
      if d g ≤ t - (K : ℝ) * η_step then (S.card : ℝ) ^ K * |ρ| ^ K
      else if t + (K : ℝ) * η_step < d g then 0
      else (S.card : ℝ) ^ K := by
    intro g _
    by_cases hin : d g ≤ t - (K : ℝ) * η_step
    · simp only [hin, ↓reduceIte]
      have hd_all : ∀ w ∈ W_K, d (finProd w * g) ≤ t := by
        intro w hw
        have hw_dist := h3Dist_basepoint_finProd_le S η_step hη_step w (Fintype.mem_piFinset.mp hw)
        have htri := h3Dist_basepoint_mul_le (finProd w) g
        change d (finProd w * g) ≤ t
        dsimp only [d] at hin htri ⊢
        linarith
      have hf1 : W_K.filter (fun w ↦ coset (finProd w * g) = γ₀ ∧ d (finProd w * g) ≤ t) =
          W_K.filter (fun w ↦ coset (finProd w * g) = γ₀) := by
        ext w
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hw, hc, _⟩ ↦ ⟨hw, hc⟩, fun ⟨hw, hc⟩ ↦ ⟨hw, hc, hd_all w hw⟩⟩
      have hf2 : W_K.filter (fun w ↦ d (finProd w * g) ≤ t) = W_K :=
        Finset.filter_eq_self.mpr hd_all
      rw [hf1, hf2, hwalk_eq g, hW_card, Nat.cast_pow,
        mul_comm (1 / (Fintype.card G : ℝ)) ((S.card : ℝ) ^ K), ← mul_sub]
      rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) K)]
      exact mul_le_mul_of_nonneg_left
        (cayleyAvg_iter_pointwise_equidist (S.image coset) hS_G_ne hgap K γ₀ (coset g))
        (pow_nonneg (Nat.cast_nonneg _) K)
    · simp only [hin, ↓reduceIte]
      by_cases hout : t + (K : ℝ) * η_step < d g
      · simp only [hout, ↓reduceIte]
        have hd_none : ∀ w ∈ W_K, ¬ d (finProd w * g) ≤ t := by
          intro w hw hle
          have hw_dist := h3Dist_basepoint_finProd_le S η_step hη_step w
            (Fintype.mem_piFinset.mp hw)
          have hrev := abs_h3Dist_basepoint_mul_sub_le (finProd w) g
          have hrev' : d g - d (finProd w * g) ≤ d (finProd w) := (abs_sub_le_iff.mp hrev).2
          dsimp only [d] at hout hle hw_dist hrev'
          linarith
        have hf1 : W_K.filter (fun w ↦ coset (finProd w * g) = γ₀ ∧ d (finProd w * g) ≤ t) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun w hw ⟨_, hle⟩ ↦ hd_none w hw hle
        have hf2 : W_K.filter (fun w ↦ d (finProd w * g) ≤ t) = ∅ :=
          Finset.filter_eq_empty_iff.mpr hd_none
        rw [hf1, hf2]
        simp
      · simp only [hout, ↓reduceIte]
        set a : ℝ :=
          ((W_K.filter (fun w ↦ coset (finProd w * g) = γ₀ ∧ d (finProd w * g) ≤ t)).card : ℝ)
        set b : ℝ := (1 / (Fintype.card G : ℝ)) *
          ((W_K.filter (fun w ↦ d (finProd w * g) ≤ t)).card : ℝ)
        have ha0 : 0 ≤ a := Nat.cast_nonneg _
        have ha_le : a ≤ (S.card : ℝ) ^ K := by
          have hc : (W_K.filter (fun w ↦ coset (finProd w * g) = γ₀ ∧
              d (finProd w * g) ≤ t)).card ≤ W_K.card := Finset.card_filter_le _ _
          have hc' : ((W_K.filter (fun w ↦ coset (finProd w * g) = γ₀ ∧
              d (finProd w * g) ≤ t)).card : ℝ) ≤ (W_K.card : ℝ) := by exact_mod_cast hc
          simpa [a, hW_card, Nat.cast_pow] using hc'
        have hb0 : 0 ≤ b := by positivity
        have hG_ge1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) := by
          have : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨γ₀⟩
          exact_mod_cast this
        have hb_le : b ≤ (S.card : ℝ) ^ K := by
          have hc : (W_K.filter (fun w ↦ d (finProd w * g) ≤ t)).card ≤ W_K.card :=
            Finset.card_filter_le _ _
          have hc' :
              ((W_K.filter (fun w ↦ d (finProd w * g) ≤ t)).card : ℝ) ≤ (S.card : ℝ) ^ K := by
            have : ((W_K.filter (fun w ↦ d (finProd w * g) ≤ t)).card : ℝ) ≤ (W_K.card : ℝ) := by
              exact_mod_cast hc
            simpa [hW_card, Nat.cast_pow] using this
          have hinv : 1 / (Fintype.card G : ℝ) ≤ 1 := div_le_one_of_le₀ hG_ge1 (by positivity)
          calc b = (1 / (Fintype.card G : ℝ)) *
                ((W_K.filter (fun w ↦ d (finProd w * g) ≤ t)).card : ℝ) := rfl
            _ ≤ 1 * (S.card : ℝ) ^ K := mul_le_mul hinv hc' (Nat.cast_nonneg _) zero_le_one
            _ = (S.card : ℝ) ^ K := one_mul _
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsum_decomp₁ :
      ((F_walk.filter (fun x ↦ coset (finProd x.1 * x.2) = γ₀ ∧
          d (finProd x.1 * x.2) ≤ t)).card : ℝ) =
        ∑ g ∈ F_base, ((W_K.filter (fun w ↦
          coset (finProd w * g) = γ₀ ∧ d (finProd w * g) ≤ t)).card : ℝ) := by
    have hc : (F_walk.filter (fun x ↦ coset (finProd x.1 * x.2) = γ₀ ∧
          d (finProd x.1 * x.2) ≤ t)).card =
        ∑ g ∈ F_base, (W_K.filter (fun w ↦
          coset (finProd w * g) = γ₀ ∧ d (finProd w * g) ≤ t)).card := by
      simp only [Finset.card_filter, F_walk, Finset.sum_product_right]
    exact_mod_cast hc
  have hsum_decomp₂ :
      ((F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ t)).card : ℝ) =
        ∑ g ∈ F_base, ((W_K.filter (fun w ↦ d (finProd w * g) ≤ t)).card : ℝ) := by
    have hc : (F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ t)).card =
        ∑ g ∈ F_base, (W_K.filter (fun w ↦ d (finProd w * g) ≤ t)).card := by
      simp only [Finset.card_filter, F_walk, Finset.sum_product_right]
    exact_mod_cast hc
  rw [hsum_decomp₁, hsum_decomp₂, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ g ∈ F_base,
        |((W_K.filter (fun w ↦ coset (finProd w * g) = γ₀ ∧ d (finProd w * g) ≤ t)).card : ℝ) -
          (1 / (Fintype.card G : ℝ)) *
            ((W_K.filter (fun w ↦ d (finProd w * g) ≤ t)).card : ℝ)|
      ≤ ∑ g ∈ F_base,
          (if d g ≤ t - (K : ℝ) * η_step then (S.card : ℝ) ^ K * |ρ| ^ K
           else if t + (K : ℝ) * η_step < d g then 0
           else (S.card : ℝ) ^ K) := Finset.sum_le_sum hterm_diff
    _ ≤ ∑ g ∈ F_base, ((S.card : ℝ) ^ K * |ρ| ^ K +
          if t - (K : ℝ) * η_step < d g ∧ d g ≤ t + (K : ℝ) * η_step
          then (S.card : ℝ) ^ K else 0) := by
        refine Finset.sum_le_sum fun g _ ↦ ?_
        by_cases hin : d g ≤ t - (K : ℝ) * η_step
        · have hnot : ¬ (t - (K : ℝ) * η_step < d g ∧ d g ≤ t + (K : ℝ) * η_step) := by
            intro ⟨h1, _⟩; linarith
          simp [hin, hnot]
        · by_cases hout : t + (K : ℝ) * η_step < d g
          · have hnot : ¬ (t - (K : ℝ) * η_step < d g ∧ d g ≤ t + (K : ℝ) * η_step) := by
              intro ⟨_, h2⟩; linarith
            simp only [hin, hout, hnot, ↓reduceIte, add_zero]
            positivity
          · have hbd : t - (K : ℝ) * η_step < d g ∧ d g ≤ t + (K : ℝ) * η_step :=
              ⟨lt_of_not_ge hin, le_of_not_gt hout⟩
            simp only [hin, hout, hbd.1, hbd.2, and_self, ↓reduceIte]
            have hnn : 0 ≤ (S.card : ℝ) ^ K * |ρ| ^ K := by positivity
            linarith
    _ = (F_base.card : ℝ) * (S.card : ℝ) ^ K * |ρ| ^ K +
          (S.card : ℝ) ^ K * (F_bdry.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have hsum_bdry : (∑ g ∈ F_base,
            if t - (K : ℝ) * η_step < d g ∧ d g ≤ t + (K : ℝ) * η_step
            then (S.card : ℝ) ^ K else 0) = (S.card : ℝ) ^ K * (F_bdry.card : ℝ) := by
          rw [← Finset.sum_filter]
          simp only [F_bdry, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hsum_bdry]
        ring

/-- **Random-Walk Convolution Coset Equidistribution with Effective Ball Counting**:
combines `walk_coset_h3Ball_equidist` with `annulus_h3BallCard_bound` (`PattersonSullivan.lean`)
when `F_base` satisfies effective hyperbolic-ball counting `hcount_1`. -/
theorem walk_coset_h3Ball_equidist_of_hcount
    (F_base S : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {G : Type*} [Fintype G] [Group G] [DecidableEq G]
    (coset : Matrix.SpecialLinearGroup (Fin 2) ℂ →* G)
    (hS_ne : S.Nonempty) (hInj : Set.InjOn coset S)
    {ρ : ℝ}
    (hgap : ∀ φ : G → ℝ, (∑ g : G, φ g = 0) →
      ∑ g : G, (cayleyAvg (S.image coset) φ g) ^ 2 ≤ ρ ^ 2 * ∑ g : G, φ g ^ 2)
    (η_step : ℝ) (hη_pos : 0 < η_step)
    (hη_step : ∀ s ∈ S, h3Dist (h3Act s h3Basepoint) h3Basepoint ≤ η_step)
    (δ Θ₀ C_main C_err : ℝ)
    (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ ≤ δ)
    (hC_main : 0 ≤ C_main) (hC_err : 0 ≤ C_err)
    (hcount_1 : ∀ r : ℝ, 0 ≤ r →
      |((F_base.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (K : ℕ) (hK : 1 ≤ K) (γ₀ : G) (t : ℝ) (ht_ge : 1 ≤ t) (hKη_le : (K : ℝ) * η_step ≤ 1) :
    let W_K := Fintype.piFinset (fun _ : Fin K ↦ S)
    let F_walk := W_K ×ˢ F_base
    let d : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ :=
      fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint
    |(((F_walk.filter (fun x ↦ coset (finProd x.1 * x.2) = γ₀ ∧
          d (finProd x.1 * x.2) ≤ t)).card : ℝ) -
        (1 / (Fintype.card G : ℝ)) *
          ((F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ t)).card : ℝ))| ≤
      (F_base.card : ℝ) * (S.card : ℝ) ^ K * |ρ| ^ K +
        (S.card : ℝ) ^ K * (C_main * (Real.exp 2 + 1) * δ * ((K : ℝ) * η_step * (Real.exp t) ^ δ) +
          2 * C_err * Real.exp 2 * (Real.exp t) ^ Θ₀) := by
  intro W_K F_walk d
  have hwalk := walk_coset_h3Ball_equidist F_base S coset hS_ne hInj hgap η_step hη_step K γ₀ t
  have hKη_pos : 0 < (K : ℝ) * η_step := mul_pos (Nat.cast_pos.mpr hK) hη_pos
  have hann := h3Annulus_card_le_of_ballCounting F_base t ((K : ℝ) * η_step) δ Θ₀ C_main C_err
    ht_ge hKη_pos hKη_le hδ0 hδ2 hΘ0 hΘδ hC_main hC_err hcount_1
  have hS_pow_nn : 0 ≤ (S.card : ℝ) ^ K := pow_nonneg (Nat.cast_nonneg _) K
  calc |(((F_walk.filter (fun x ↦ coset (finProd x.1 * x.2) = γ₀ ∧
            d (finProd x.1 * x.2) ≤ t)).card : ℝ) -
          (1 / (Fintype.card G : ℝ)) *
            ((F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ t)).card : ℝ))|
      ≤ (F_base.card : ℝ) * (S.card : ℝ) ^ K * |ρ| ^ K +
          (S.card : ℝ) ^ K *
            ((F_base.filter (fun g ↦
              t - (K : ℝ) * η_step < d g ∧ d g ≤ t + (K : ℝ) * η_step)).card : ℝ) := hwalk
    _ ≤ (F_base.card : ℝ) * (S.card : ℝ) ^ K * |ρ| ^ K +
          (S.card : ℝ) ^ K *
            (C_main * (Real.exp 2 + 1) * δ * ((K : ℝ) * η_step * (Real.exp t) ^ δ) +
              2 * C_err * Real.exp 2 * (Real.exp t) ^ Θ₀) := by gcongr

/-- **Power-Saving Walk Equidistribution on `B_R`**:
specializes `walk_coset_h3Ball_equidist_of_hcount` when `|F_base| ≤ C_base * (e^R)^δ`,
`|ρ|^K ≤ (e^R)^(-ε_gap)`, and `K * η_step ≤ (e^R)^(-ε_η)`, obtaining a uniform
`(e^R)^Θ₁` equidistribution bound for all `1 ≤ t ≤ R` with
`Θ₁ = max (δ - ε_gap) (max (δ - ε_η) Θ₀)`. -/
theorem walk_coset_h3Ball_equidist_power_saving
    (F_base S : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {G : Type*} [Fintype G] [Group G] [DecidableEq G]
    (coset : Matrix.SpecialLinearGroup (Fin 2) ℂ →* G)
    (hS_ne : S.Nonempty) (hInj : Set.InjOn coset S)
    {ρ : ℝ}
    (hgap : ∀ φ : G → ℝ, (∑ g : G, φ g = 0) →
      ∑ g : G, (cayleyAvg (S.image coset) φ g) ^ 2 ≤ ρ ^ 2 * ∑ g : G, φ g ^ 2)
    (η_step : ℝ) (hη_pos : 0 < η_step)
    (hη_step : ∀ s ∈ S, h3Dist (h3Act s h3Basepoint) h3Basepoint ≤ η_step)
    (R δ Θ₀ C_main C_err C_base ε_gap ε_η : ℝ)
    (hR : 0 ≤ R) (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ ≤ δ)
    (hC_main : 0 ≤ C_main) (hC_err : 0 ≤ C_err) (hC_base : 0 ≤ C_base)
    (hcount_1 : ∀ r : ℝ, 0 ≤ r →
      |((F_base.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (hF_base_le : (F_base.card : ℝ) ≤ C_base * (Real.exp R) ^ δ)
    (K : ℕ) (hK : 1 ≤ K)
    (hρ_pow : |ρ| ^ K ≤ (Real.exp R) ^ (-ε_gap))
    (hKη_le : (K : ℝ) * η_step ≤ 1)
    (hKη_pow : (K : ℝ) * η_step ≤ (Real.exp R) ^ (-ε_η))
    (γ₀ : G) (t : ℝ) (ht1 : 1 ≤ t) (htR : t ≤ R) :
    let W_K := Fintype.piFinset (fun _ : Fin K ↦ S)
    let F_walk := W_K ×ˢ F_base
    let d : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ :=
      fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint
    let Θ₁ : ℝ := max (δ - ε_gap) (max (δ - ε_η) Θ₀)
    |(((F_walk.filter (fun x ↦ coset (finProd x.1 * x.2) = γ₀ ∧
          d (finProd x.1 * x.2) ≤ t)).card : ℝ) -
        (1 / (Fintype.card G : ℝ)) *
          ((F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ t)).card : ℝ))| ≤
      (S.card : ℝ) ^ K * (C_base + C_main * (Real.exp 2 + 1) * δ + 2 * C_err * Real.exp 2) *
        (Real.exp R) ^ Θ₁ := by
  intro W_K F_walk d Θ₁
  have hmain := walk_coset_h3Ball_equidist_of_hcount F_base S coset hS_ne hInj hgap
    η_step hη_pos hη_step δ Θ₀ C_main C_err hδ0 hδ2 hΘ0 hΘδ hC_main hC_err hcount_1
    K hK γ₀ t ht1 hKη_le
  have hY_ge1 : (1 : ℝ) ≤ Real.exp R := Real.one_le_exp hR
  have hY_pos : 0 < Real.exp R := Real.exp_pos R
  have hYt_le : Real.exp t ≤ Real.exp R := Real.exp_le_exp.mpr htR
  have hYt_pos : 0 < Real.exp t := Real.exp_pos t
  have hΘ₁_gap : δ - ε_gap ≤ Θ₁ := le_max_left _ _
  have hΘ₁_η : δ - ε_η ≤ Θ₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hΘ₁_0 : Θ₀ ≤ Θ₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hterm1 : (F_base.card : ℝ) * (S.card : ℝ) ^ K * |ρ| ^ K ≤
      (S.card : ℝ) ^ K * C_base * (Real.exp R) ^ Θ₁ := by
    have hmul : (F_base.card : ℝ) * |ρ| ^ K ≤ C_base * (Real.exp R) ^ (δ - ε_gap) := by
      calc (F_base.card : ℝ) * |ρ| ^ K
          ≤ (C_base * (Real.exp R) ^ δ) * (Real.exp R) ^ (-ε_gap) :=
            mul_le_mul hF_base_le hρ_pow (pow_nonneg (abs_nonneg _) K) (by positivity)
        _ = C_base * ((Real.exp R) ^ δ * (Real.exp R) ^ (-ε_gap)) := by ring
        _ = C_base * (Real.exp R) ^ (δ - ε_gap) := by
            rw [← Real.rpow_add hY_pos, sub_eq_add_neg]
    have hpow : (Real.exp R) ^ (δ - ε_gap) ≤ (Real.exp R) ^ Θ₁ :=
      Real.rpow_le_rpow_of_exponent_le hY_ge1 hΘ₁_gap
    have hS_pow_nn : 0 ≤ (S.card : ℝ) ^ K := pow_nonneg (Nat.cast_nonneg _) K
    calc (F_base.card : ℝ) * (S.card : ℝ) ^ K * |ρ| ^ K
        = (S.card : ℝ) ^ K * ((F_base.card : ℝ) * |ρ| ^ K) := by ring
      _ ≤ (S.card : ℝ) ^ K * (C_base * (Real.exp R) ^ Θ₁) :=
          mul_le_mul_of_nonneg_left (hmul.trans (mul_le_mul_of_nonneg_left hpow hC_base)) hS_pow_nn
      _ = (S.card : ℝ) ^ K * C_base * (Real.exp R) ^ Θ₁ := by ring
  have hterm2 : (K : ℝ) * η_step * (Real.exp t) ^ δ ≤ (Real.exp R) ^ Θ₁ := by
    have h1 : (Real.exp t) ^ δ ≤ (Real.exp R) ^ δ :=
      Real.rpow_le_rpow hYt_pos.le hYt_le hδ0
    have h2 : (K : ℝ) * η_step * (Real.exp t) ^ δ ≤ (Real.exp R) ^ (-ε_η) * (Real.exp R) ^ δ :=
      mul_le_mul hKη_pow h1 (Real.rpow_nonneg hYt_pos.le _) (Real.rpow_nonneg hY_pos.le _)
    rw [← Real.rpow_add hY_pos, neg_add_eq_sub] at h2
    exact h2.trans (Real.rpow_le_rpow_of_exponent_le hY_ge1 hΘ₁_η)
  have hterm3 : (Real.exp t) ^ Θ₀ ≤ (Real.exp R) ^ Θ₁ := by
    have h1 : (Real.exp t) ^ Θ₀ ≤ (Real.exp R) ^ Θ₀ :=
      Real.rpow_le_rpow hYt_pos.le hYt_le hΘ0
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hY_ge1 hΘ₁_0)
  have hS_pow_nn : 0 ≤ (S.card : ℝ) ^ K := pow_nonneg (Nat.cast_nonneg _) K
  have hC1_nn : 0 ≤ C_main * (Real.exp 2 + 1) * δ := by positivity
  have hC2_nn : 0 ≤ 2 * C_err * Real.exp 2 := by positivity
  calc |(((F_walk.filter (fun x ↦ coset (finProd x.1 * x.2) = γ₀ ∧
            d (finProd x.1 * x.2) ≤ t)).card : ℝ) -
          (1 / (Fintype.card G : ℝ)) *
            ((F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ t)).card : ℝ))|
      ≤ (F_base.card : ℝ) * (S.card : ℝ) ^ K * |ρ| ^ K +
          (S.card : ℝ) ^ K *
            (C_main * (Real.exp 2 + 1) * δ * ((K : ℝ) * η_step * (Real.exp t) ^ δ) +
              2 * C_err * Real.exp 2 * (Real.exp t) ^ Θ₀) := hmain
    _ ≤ (S.card : ℝ) ^ K * C_base * (Real.exp R) ^ Θ₁ +
          (S.card : ℝ) ^ K * (C_main * (Real.exp 2 + 1) * δ * (Real.exp R) ^ Θ₁ +
            2 * C_err * Real.exp 2 * (Real.exp R) ^ Θ₁) := by gcongr
    _ = (S.card : ℝ) ^ K * (C_base + C_main * (Real.exp 2 + 1) * δ + 2 * C_err * Real.exp 2) *
          (Real.exp R) ^ Θ₁ := by ring

private lemma card_image_filter_eq {α β : Type*} [DecidableEq β]
    (A : Finset α) (f : α → β) (hf : Set.InjOn f A)
    (P : β → Prop) [DecidablePred P] :
    ((A.image f).filter P).card = (A.filter (fun a ↦ P (f a))).card := by
  have himg : (A.image f).filter P = (A.filter (fun a ↦ P (f a))).image f := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hP⟩
      exact ⟨a, ⟨ha, hP⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hP⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hP⟩
  rw [himg, Finset.card_image_of_injOn (hf.mono (Finset.filter_subset _ _))]

/-- **Image-Set Power-Saving Walk Equidistribution on `B_R`**:
lifts `walk_coset_h3Ball_equidist_power_saving` to the concrete image finset
`F := (W_K ×ˢ F_base).image (fun p ↦ finProd p.1 * p.2)` in $\mathrm{SL}_2(\mathbb{C})$
when the multiplication map is injective on `W_K ×ˢ F_base`. -/
theorem walk_image_coset_h3Ball_equidist_power_saving
    (F_base S : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {G : Type*} [Fintype G] [Group G] [DecidableEq G]
    (coset : Matrix.SpecialLinearGroup (Fin 2) ℂ →* G)
    (hS_ne : S.Nonempty) (hInj : Set.InjOn coset S)
    {ρ : ℝ}
    (hgap : ∀ φ : G → ℝ, (∑ g : G, φ g = 0) →
      ∑ g : G, (cayleyAvg (S.image coset) φ g) ^ 2 ≤ ρ ^ 2 * ∑ g : G, φ g ^ 2)
    (η_step : ℝ) (hη_pos : 0 < η_step)
    (hη_step : ∀ s ∈ S, h3Dist (h3Act s h3Basepoint) h3Basepoint ≤ η_step)
    (R δ Θ₀ C_main C_err C_base ε_gap ε_η : ℝ)
    (hR : 0 ≤ R) (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ ≤ δ)
    (hC_main : 0 ≤ C_main) (hC_err : 0 ≤ C_err) (hC_base : 0 ≤ C_base)
    (hcount_1 : ∀ r : ℝ, 0 ≤ r →
      |((F_base.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (hF_base_le : (F_base.card : ℝ) ≤ C_base * (Real.exp R) ^ δ)
    (K : ℕ) (hK : 1 ≤ K)
    (hρ_pow : |ρ| ^ K ≤ (Real.exp R) ^ (-ε_gap))
    (hKη_le : (K : ℝ) * η_step ≤ 1)
    (hKη_pow : (K : ℝ) * η_step ≤ (Real.exp R) ^ (-ε_η))
    (hProd_inj : Set.InjOn
      (fun p : (Fin K → Matrix.SpecialLinearGroup (Fin 2) ℂ) ×
          Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ finProd p.1 * p.2)
      ↑(Fintype.piFinset (fun _ : Fin K ↦ S) ×ˢ F_base))
    (γ₀ : G) (t : ℝ) (ht1 : 1 ≤ t) (htR : t ≤ R) :
    let W_K := Fintype.piFinset (fun _ : Fin K ↦ S)
    let F := (W_K ×ˢ F_base).image (fun p ↦ finProd p.1 * p.2)
    let d : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ :=
      fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint
    let Θ₁ : ℝ := max (δ - ε_gap) (max (δ - ε_η) Θ₀)
    |(((F.filter (fun γ ↦ coset γ = γ₀)).filter (fun g ↦ d g ≤ t)).card : ℝ) -
        (1 / (Fintype.card G : ℝ)) * ((F.filter (fun g ↦ d g ≤ t)).card : ℝ)| ≤
      (S.card : ℝ) ^ K * (C_base + C_main * (Real.exp 2 + 1) * δ + 2 * C_err * Real.exp 2) *
        (Real.exp R) ^ Θ₁ := by
  classical
  intro W_K F d Θ₁
  have heq₁ : ((F.filter (fun γ ↦ coset γ = γ₀)).filter (fun g ↦ d g ≤ t)).card =
      ((W_K ×ˢ F_base).filter (fun p ↦
        coset (finProd p.1 * p.2) = γ₀ ∧ d (finProd p.1 * p.2) ≤ t)).card := by
    rw [Finset.filter_filter]
    exact card_image_filter_eq (W_K ×ˢ F_base) (fun p ↦ finProd p.1 * p.2) hProd_inj
      (fun g ↦ coset g = γ₀ ∧ d g ≤ t)
  have heq₂ : (F.filter (fun g ↦ d g ≤ t)).card =
      ((W_K ×ˢ F_base).filter (fun p ↦ d (finProd p.1 * p.2) ≤ t)).card :=
    card_image_filter_eq (W_K ×ˢ F_base) (fun p ↦ finProd p.1 * p.2) hProd_inj
      (fun g ↦ d g ≤ t)
  rw [heq₁, heq₂]
  exact walk_coset_h3Ball_equidist_power_saving F_base S coset hS_ne hInj hgap
    η_step hη_pos hη_step R δ Θ₀ C_main C_err C_base ε_gap ε_η
    hR hδ0 hδ2 hΘ0 hΘδ hC_main hC_err hC_base hcount_1 hF_base_le
    K hK hρ_pow hKη_le hKη_pow γ₀ t ht1 htR

/-- **Walk Hyperbolic-Ball Counting Transfer**:
if `F_base` satisfies effective $\mathbb{H}^3$-ball counting with exponent `δ` and error `Θ₀`,
and `∀ s ∈ S, d(s·j, j) ≤ η_step` with `K * η_step ≤ 1`, then the `K`-step convolved walk
`F_walk = W_K ×ˢ F_base` satisfies effective $\mathbb{H}^3$-ball counting for all `r ≥ 1`
with main term `|S|^K * C_main * exp (δ * r)` and boundary/error term
`|S|^K * (C_main * Real.exp 2 * δ * (K * η_step) * exp (δ * r) +`
`C_err * Real.exp 2 * exp (Θ₀ * r))`. -/
theorem walk_h3BallCount_of_hcount
    (F_base S : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (η_step : ℝ) (hη_nn : 0 ≤ η_step)
    (hη_step : ∀ s ∈ S, h3Dist (h3Act s h3Basepoint) h3Basepoint ≤ η_step)
    (δ Θ₀ C_main C_err : ℝ)
    (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ ≤ δ)
    (hC_main : 0 ≤ C_main) (hC_err : 0 ≤ C_err)
    (hcount_1 : ∀ r : ℝ, 0 ≤ r →
      |((F_base.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (K : ℕ) (hKη_le : (K : ℝ) * η_step ≤ 1) (r : ℝ) (hr : 1 ≤ r) :
    let W_K := Fintype.piFinset (fun _ : Fin K ↦ S)
    let F_walk := W_K ×ˢ F_base
    let d : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ :=
      fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint
    |((F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ r)).card : ℝ) -
        (S.card : ℝ) ^ K * C_main * Real.exp (δ * r)| ≤
      (S.card : ℝ) ^ K *
        (C_main * Real.exp 2 * δ * ((K : ℝ) * η_step) * Real.exp (δ * r) +
          C_err * Real.exp 2 * Real.exp (Θ₀ * r)) := by
  classical
  intro W_K F_walk d
  let η : ℝ := (K : ℝ) * η_step
  have hη_nn' : 0 ≤ η := mul_nonneg (Nat.cast_nonneg K) hη_nn
  have hr_sub_nn : 0 ≤ r - η := by linarith
  have hr_add_nn : 0 ≤ r + η := by linarith
  have hW_card : (W_K.card : ℝ) = (S.card : ℝ) ^ K := by
    simp [W_K, Fintype.card_piFinset]
  have hsub_in : W_K ×ˢ (F_base.filter (fun g ↦ d g ≤ r - η)) ⊆
      F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ r) := by
    intro x hx
    simp only [Finset.mem_product, Finset.mem_filter, F_walk] at hx ⊢
    refine ⟨⟨hx.1, hx.2.1⟩, ?_⟩
    have hw := h3Dist_basepoint_finProd_le S η_step hη_step x.1 (Fintype.mem_piFinset.mp hx.1)
    have htri := h3Dist_basepoint_mul_le (finProd x.1) x.2
    have hdx2 : d x.2 ≤ r - η := hx.2.2
    dsimp only [d, η] at hdx2 htri ⊢
    linarith
  have hsub_out : F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ r) ⊆
      W_K ×ˢ (F_base.filter (fun g ↦ d g ≤ r + η)) := by
    intro x hx
    simp only [Finset.mem_product, Finset.mem_filter, F_walk] at hx ⊢
    refine ⟨hx.1.1, hx.1.2, ?_⟩
    have hw := h3Dist_basepoint_finProd_le S η_step hη_step x.1 (Fintype.mem_piFinset.mp hx.1.1)
    have hrev := abs_h3Dist_basepoint_mul_sub_le (finProd x.1) x.2
    have hrev' : d x.2 - d (finProd x.1 * x.2) ≤ d (finProd x.1) := (abs_sub_le_iff.mp hrev).2
    have hdx12 : d (finProd x.1 * x.2) ≤ r := hx.2
    dsimp only [d, η] at hdx12 hrev' ⊢
    linarith
  have hcard_lb : (S.card : ℝ) ^ K * ((F_base.filter (fun g ↦ d g ≤ r - η)).card : ℝ) ≤
      ((F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ r)).card : ℝ) := by
    have h1 : (W_K ×ˢ (F_base.filter (fun g ↦ d g ≤ r - η))).card ≤
        (F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ r)).card :=
      Finset.card_le_card hsub_in
    have h1' : ((W_K ×ˢ (F_base.filter (fun g ↦ d g ≤ r - η))).card : ℝ) ≤
        ((F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ r)).card : ℝ) := by
      exact_mod_cast h1
    simpa [Finset.card_product, hW_card] using h1'
  have hcard_ub : ((F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ r)).card : ℝ) ≤
      (S.card : ℝ) ^ K * ((F_base.filter (fun g ↦ d g ≤ r + η)).card : ℝ) := by
    have h1 : (F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ r)).card ≤
        (W_K ×ˢ (F_base.filter (fun g ↦ d g ≤ r + η))).card :=
      Finset.card_le_card hsub_out
    have h1' : ((F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ r)).card : ℝ) ≤
        ((W_K ×ˢ (F_base.filter (fun g ↦ d g ≤ r + η))).card : ℝ) := by
      exact_mod_cast h1
    simpa [Finset.card_product, hW_card] using h1'
  have hc_sub := (abs_sub_le_iff.mp (hcount_1 (r - η) hr_sub_nn)).2
  have hc_add := (abs_sub_le_iff.mp (hcount_1 (r + η) hr_add_nn)).1
  have hδη_le2 : δ * η ≤ 2 := by
    calc δ * η ≤ 2 * 1 := mul_le_mul hδ2 hKη_le hη_nn' zero_le_two
      _ = 2 := by ring
  have hΘη_le2 : Θ₀ * η ≤ 2 := by
    calc Θ₀ * η ≤ δ * η := mul_le_mul_of_nonneg_right hΘδ hη_nn'
      _ ≤ 2 := hδη_le2
  have hexp_add_diff : Real.exp (δ * (r + η)) - Real.exp (δ * r) ≤
      Real.exp 2 * δ * η * Real.exp (δ * r) := by
    have h1 : 1 - Real.exp (-(δ * η)) ≤ δ * η := by
      linarith [Real.add_one_le_exp (-(δ * η))]
    have h2 : Real.exp (δ * η) - 1 = Real.exp (δ * η) * (1 - Real.exp (-(δ * η))) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 : Real.exp (δ * η) - 1 ≤ Real.exp 2 * (δ * η) := by
      have h0 : 0 ≤ 1 - Real.exp (-(δ * η)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ0 hη_nn')))
      rw [h2]
      exact mul_le_mul (Real.exp_le_exp.mpr hδη_le2) h1 h0 (Real.exp_pos 2).le
    calc Real.exp (δ * (r + η)) - Real.exp (δ * r)
        = (Real.exp (δ * η) - 1) * Real.exp (δ * r) := by
          rw [mul_add, Real.exp_add]; ring
      _ ≤ (Real.exp 2 * (δ * η)) * Real.exp (δ * r) := by gcongr
      _ = Real.exp 2 * δ * η * Real.exp (δ * r) := by ring
  have hexp_sub_diff : Real.exp (δ * r) - Real.exp (δ * (r - η)) ≤
      Real.exp 2 * δ * η * Real.exp (δ * r) := by
    have h1 : 1 - Real.exp (-(δ * η)) ≤ δ * η := by
      linarith [Real.add_one_le_exp (-(δ * η))]
    have h2 : δ * η ≤ Real.exp 2 * (δ * η) := by
      have h1_le_e2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      nlinarith [mul_nonneg hδ0 hη_nn']
    calc Real.exp (δ * r) - Real.exp (δ * (r - η))
        = (1 - Real.exp (-(δ * η))) * Real.exp (δ * r) := by
          rw [mul_sub, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]; ring
      _ ≤ (Real.exp 2 * (δ * η)) * Real.exp (δ * r) := by gcongr; linarith
      _ = Real.exp 2 * δ * η * Real.exp (δ * r) := by ring
  have hΘ_add : Real.exp (Θ₀ * (r + η)) ≤ Real.exp 2 * Real.exp (Θ₀ * r) := by
    calc Real.exp (Θ₀ * (r + η)) = Real.exp (Θ₀ * η) * Real.exp (Θ₀ * r) := by
          rw [mul_add, Real.exp_add]; ring
      _ ≤ Real.exp 2 * Real.exp (Θ₀ * r) := by gcongr
  have hΘ_sub : Real.exp (Θ₀ * (r - η)) ≤ Real.exp 2 * Real.exp (Θ₀ * r) := by
    have hle : Θ₀ * (r - η) ≤ Θ₀ * r + 2 := by nlinarith
    calc Real.exp (Θ₀ * (r - η)) ≤ Real.exp (Θ₀ * r + 2) := Real.exp_le_exp.mpr hle
      _ = Real.exp 2 * Real.exp (Θ₀ * r) := by rw [Real.exp_add, mul_comm]
  have hS_pow_nn : 0 ≤ (S.card : ℝ) ^ K := pow_nonneg (Nat.cast_nonneg _) K
  have hub : ((F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ r)).card : ℝ) -
      (S.card : ℝ) ^ K * C_main * Real.exp (δ * r) ≤
      (S.card : ℝ) ^ K *
        (C_main * Real.exp 2 * δ * η * Real.exp (δ * r) +
          C_err * Real.exp 2 * Real.exp (Θ₀ * r)) := by
    have hF_ub : ((F_base.filter (fun g ↦ d g ≤ r + η)).card : ℝ) - C_main * Real.exp (δ * r) ≤
        C_main * Real.exp 2 * δ * η * Real.exp (δ * r) +
          C_err * Real.exp 2 * Real.exp (Θ₀ * r) := by
      have h1 : ((F_base.filter (fun g ↦ d g ≤ r + η)).card : ℝ) ≤
          C_main * Real.exp (δ * (r + η)) + C_err * Real.exp (Θ₀ * (r + η)) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hexp_add_diff hC_main,
        mul_le_mul_of_nonneg_left hΘ_add hC_err]
    calc ((F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ r)).card : ℝ) -
          (S.card : ℝ) ^ K * C_main * Real.exp (δ * r)
        ≤ (S.card : ℝ) ^ K * ((F_base.filter (fun g ↦ d g ≤ r + η)).card : ℝ) -
            (S.card : ℝ) ^ K * C_main * Real.exp (δ * r) := by linarith
      _ = (S.card : ℝ) ^ K *
            (((F_base.filter (fun g ↦ d g ≤ r + η)).card : ℝ) - C_main * Real.exp (δ * r)) := by
          ring
      _ ≤ (S.card : ℝ) ^ K *
            (C_main * Real.exp 2 * δ * η * Real.exp (δ * r) +
              C_err * Real.exp 2 * Real.exp (Θ₀ * r)) :=
          mul_le_mul_of_nonneg_left hF_ub hS_pow_nn
  have hlb : (S.card : ℝ) ^ K * C_main * Real.exp (δ * r) -
      ((F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ r)).card : ℝ) ≤
      (S.card : ℝ) ^ K *
        (C_main * Real.exp 2 * δ * η * Real.exp (δ * r) +
          C_err * Real.exp 2 * Real.exp (Θ₀ * r)) := by
    have hF_lb : C_main * Real.exp (δ * r) - ((F_base.filter (fun g ↦ d g ≤ r - η)).card : ℝ) ≤
        C_main * Real.exp 2 * δ * η * Real.exp (δ * r) +
          C_err * Real.exp 2 * Real.exp (Θ₀ * r) := by
      have h1 : C_main * Real.exp (δ * (r - η)) -
          ((F_base.filter (fun g ↦ d g ≤ r - η)).card : ℝ) ≤
          C_err * Real.exp (Θ₀ * (r - η)) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hexp_sub_diff hC_main,
        mul_le_mul_of_nonneg_left hΘ_sub hC_err]
    calc (S.card : ℝ) ^ K * C_main * Real.exp (δ * r) -
          ((F_walk.filter (fun x ↦ d (finProd x.1 * x.2) ≤ r)).card : ℝ)
        ≤ (S.card : ℝ) ^ K * C_main * Real.exp (δ * r) -
            (S.card : ℝ) ^ K * ((F_base.filter (fun g ↦ d g ≤ r - η)).card : ℝ) := by linarith
      _ = (S.card : ℝ) ^ K *
            (C_main * Real.exp (δ * r) - ((F_base.filter (fun g ↦ d g ≤ r - η)).card : ℝ)) := by
          ring
      _ ≤ (S.card : ℝ) ^ K *
            (C_main * Real.exp 2 * δ * η * Real.exp (δ * r) +
              C_err * Real.exp 2 * Real.exp (Θ₀ * r)) :=
          mul_le_mul_of_nonneg_left hF_lb hS_pow_nn
  exact abs_sub_le_iff.mpr ⟨hub, hlb⟩

/-- **Image-Set Walk Hyperbolic-Ball Counting Transfer**:
lifts `walk_h3BallCount_of_hcount` to `F := (W_K ×ˢ F_base).image (fun p ↦ finProd p.1 * p.2)`
when the multiplication map is injective on `W_K ×ˢ F_base`. -/
theorem walk_image_h3BallCount_of_hcount
    (F_base S : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (η_step : ℝ) (hη_nn : 0 ≤ η_step)
    (hη_step : ∀ s ∈ S, h3Dist (h3Act s h3Basepoint) h3Basepoint ≤ η_step)
    (δ Θ₀ C_main C_err : ℝ)
    (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ ≤ δ)
    (hC_main : 0 ≤ C_main) (hC_err : 0 ≤ C_err)
    (hcount_1 : ∀ r : ℝ, 0 ≤ r →
      |((F_base.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (K : ℕ) (hKη_le : (K : ℝ) * η_step ≤ 1)
    (hProd_inj : Set.InjOn
      (fun p : (Fin K → Matrix.SpecialLinearGroup (Fin 2) ℂ) ×
          Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ finProd p.1 * p.2)
      ↑(Fintype.piFinset (fun _ : Fin K ↦ S) ×ˢ F_base))
    (r : ℝ) (hr : 1 ≤ r) :
    let W_K := Fintype.piFinset (fun _ : Fin K ↦ S)
    let F := (W_K ×ˢ F_base).image (fun p ↦ finProd p.1 * p.2)
    let d : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ :=
      fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint
    |((F.filter (fun g ↦ d g ≤ r)).card : ℝ) -
        (S.card : ℝ) ^ K * C_main * Real.exp (δ * r)| ≤
      (S.card : ℝ) ^ K *
        (C_main * Real.exp 2 * δ * ((K : ℝ) * η_step) * Real.exp (δ * r) +
          C_err * Real.exp 2 * Real.exp (Θ₀ * r)) := by
  classical
  intro W_K F d
  have heq : (F.filter (fun g ↦ d g ≤ r)).card =
      ((W_K ×ˢ F_base).filter (fun p ↦ d (finProd p.1 * p.2) ≤ r)).card :=
    card_image_filter_eq (W_K ×ˢ F_base) (fun p ↦ finProd p.1 * p.2) hProd_inj
      (fun g ↦ d g ≤ r)
  rw [heq]
  exact walk_h3BallCount_of_hcount F_base S η_step hη_nn hη_step δ Θ₀ C_main C_err
    hδ0 hδ2 hΘ0 hΘδ hC_main hC_err hcount_1 K hKη_le r hr

/-- **Full-Range `[0, R]` Image-Set Power-Saving Walk Equidistribution**:
extends `walk_image_coset_h3Ball_equidist_power_saving` to all `0 ≤ t ≤ R` (including
`0 ≤ t < 1` via `walk_image_h3BallCount_of_hcount` at `r = 1`), matching the exact
`hequidist` signature required by `hatFuncFT_shell_mix_of_ball_equidist` and
`majorArc_lower_with_fareySpike_of_equidist`. -/
theorem walk_image_coset_h3Ball_equidist_full
    (F_base S : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    {G : Type*} [Fintype G] [Group G] [DecidableEq G]
    (coset : Matrix.SpecialLinearGroup (Fin 2) ℂ →* G)
    (hS_ne : S.Nonempty) (hInj : Set.InjOn coset S)
    {ρ : ℝ}
    (hgap : ∀ φ : G → ℝ, (∑ g : G, φ g = 0) →
      ∑ g : G, (cayleyAvg (S.image coset) φ g) ^ 2 ≤ ρ ^ 2 * ∑ g : G, φ g ^ 2)
    (η_step : ℝ) (hη_pos : 0 < η_step)
    (hη_step : ∀ s ∈ S, h3Dist (h3Act s h3Basepoint) h3Basepoint ≤ η_step)
    (R δ Θ₀ C_main C_err C_base ε_gap ε_η : ℝ)
    (hR : 0 ≤ R) (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ ≤ δ)
    (hC_main : 0 ≤ C_main) (hC_err : 0 ≤ C_err) (hC_base : 0 ≤ C_base)
    (hcount_1 : ∀ r : ℝ, 0 ≤ r →
      |((F_base.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (hF_base_le : (F_base.card : ℝ) ≤ C_base * (Real.exp R) ^ δ)
    (K : ℕ) (hK : 1 ≤ K)
    (hρ_pow : |ρ| ^ K ≤ (Real.exp R) ^ (-ε_gap))
    (hKη_le : (K : ℝ) * η_step ≤ 1)
    (hKη_pow : (K : ℝ) * η_step ≤ (Real.exp R) ^ (-ε_η))
    (hProd_inj : Set.InjOn
      (fun p : (Fin K → Matrix.SpecialLinearGroup (Fin 2) ℂ) ×
          Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ finProd p.1 * p.2)
      ↑(Fintype.piFinset (fun _ : Fin K ↦ S) ×ˢ F_base))
    (γ₀ : G) (t : ℝ) (_ht0 : 0 ≤ t) (htR : t ≤ R) :
    let W_K := Fintype.piFinset (fun _ : Fin K ↦ S)
    let F := (W_K ×ˢ F_base).image (fun p ↦ finProd p.1 * p.2)
    let d : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ :=
      fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint
    let Θ₁ : ℝ := max (δ - ε_gap) (max (δ - ε_η) Θ₀)
    let C_mix_0 : ℝ :=
      max (C_base + C_main * (Real.exp 2 + 1) * δ + 2 * C_err * Real.exp 2)
        (C_main * Real.exp 2 + 2 * C_main * Real.exp 4 + C_err * Real.exp 4)
    |(((F.filter (fun γ ↦ coset γ = γ₀)).filter (fun g ↦ d g ≤ t)).card : ℝ) -
        (1 / (Fintype.card G : ℝ)) * ((F.filter (fun g ↦ d g ≤ t)).card : ℝ)| ≤
      (S.card : ℝ) ^ K * C_mix_0 * (Real.exp R) ^ Θ₁ := by
  classical
  intro W_K F d Θ₁ C_mix_0
  have hS_pow_nn : 0 ≤ (S.card : ℝ) ^ K := pow_nonneg (Nat.cast_nonneg _) K
  have hY_ge1 : (1 : ℝ) ≤ Real.exp R := Real.one_le_exp hR
  have hΘ₁_nn : 0 ≤ Θ₁ := le_trans hΘ0 ((le_max_right _ _).trans (le_max_right _ _))
  have hYΘ₁_ge1 : (1 : ℝ) ≤ (Real.exp R) ^ Θ₁ := Real.one_le_rpow hY_ge1 hΘ₁_nn
  by_cases ht1 : 1 ≤ t
  · have hmain := walk_image_coset_h3Ball_equidist_power_saving F_base S coset hS_ne hInj hgap
      η_step hη_pos hη_step R δ Θ₀ C_main C_err C_base ε_gap ε_η
      hR hδ0 hδ2 hΘ0 hΘδ hC_main hC_err hC_base hcount_1 hF_base_le
      K hK hρ_pow hKη_le hKη_pow hProd_inj γ₀ t ht1 htR
    refine hmain.trans ?_
    have hC_le : C_base + C_main * (Real.exp 2 + 1) * δ + 2 * C_err * Real.exp 2 ≤ C_mix_0 :=
      le_max_left _ _
    gcongr
  · have ht_lt1 : t < 1 := lt_of_not_ge ht1
    have hball1 := walk_image_h3BallCount_of_hcount F_base S η_step hη_pos.le hη_step
      δ Θ₀ C_main C_err hδ0 hδ2 hΘ0 hΘδ hC_main hC_err hcount_1 K hKη_le hProd_inj 1 le_rfl
    have hball1_ub : ((F.filter (fun g ↦ d g ≤ 1)).card : ℝ) ≤
        (S.card : ℝ) ^ K * (C_main * Real.exp 2 + 2 * C_main * Real.exp 4 +
          C_err * Real.exp 4) := by
      have h1 : ((F.filter (fun g ↦ d g ≤ 1)).card : ℝ) ≤
          (S.card : ℝ) ^ K * C_main * Real.exp (δ * 1) +
            (S.card : ℝ) ^ K *
              (C_main * Real.exp 2 * δ * ((K : ℝ) * η_step) * Real.exp (δ * 1) +
                C_err * Real.exp 2 * Real.exp (Θ₀ * 1)) := by
        linarith [(abs_sub_le_iff.mp hball1).1]
      have hexpδ : Real.exp (δ * 1) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      have hexpΘ : Real.exp (Θ₀ * 1) ≤ Real.exp 2 :=
        Real.exp_le_exp.mpr (by linarith [hΘδ])
      have hexp4 : Real.exp 2 * Real.exp 2 = Real.exp 4 := by
        rw [← Real.exp_add]; norm_num
      have hterm_a : C_main * Real.exp (δ * 1) ≤ C_main * Real.exp 2 := by gcongr
      have hterm_b : C_main * Real.exp 2 * δ * ((K : ℝ) * η_step) * Real.exp (δ * 1) ≤
          2 * C_main * Real.exp 4 := by
        have hKη_nn : 0 ≤ (K : ℝ) * η_step := mul_nonneg (Nat.cast_nonneg K) hη_pos.le
        calc C_main * Real.exp 2 * δ * ((K : ℝ) * η_step) * Real.exp (δ * 1)
            ≤ C_main * Real.exp 2 * 2 * 1 * Real.exp 2 := by gcongr
          _ = 2 * C_main * (Real.exp 2 * Real.exp 2) := by ring
          _ = 2 * C_main * Real.exp 4 := by rw [hexp4]
      have hterm_c : C_err * Real.exp 2 * Real.exp (Θ₀ * 1) ≤ C_err * Real.exp 4 := by
        calc C_err * Real.exp 2 * Real.exp (Θ₀ * 1)
            ≤ C_err * Real.exp 2 * Real.exp 2 := by gcongr
          _ = C_err * Real.exp 4 := by rw [mul_assoc, hexp4]
      calc ((F.filter (fun g ↦ d g ≤ 1)).card : ℝ)
          ≤ (S.card : ℝ) ^ K * (C_main * Real.exp (δ * 1) +
              (C_main * Real.exp 2 * δ * ((K : ℝ) * η_step) * Real.exp (δ * 1) +
                C_err * Real.exp 2 * Real.exp (Θ₀ * 1))) := by linarith
        _ ≤ (S.card : ℝ) ^ K * (C_main * Real.exp 2 +
              (2 * C_main * Real.exp 4 + C_err * Real.exp 4)) := by gcongr
        _ = (S.card : ℝ) ^ K * (C_main * Real.exp 2 + 2 * C_main * Real.exp 4 +
              C_err * Real.exp 4) := by ring
    set a : ℝ := (((F.filter (fun γ ↦ coset γ = γ₀)).filter (fun g ↦ d g ≤ t)).card : ℝ)
    set b : ℝ := (1 / (Fintype.card G : ℝ)) * ((F.filter (fun g ↦ d g ≤ t)).card : ℝ)
    have hFt_le_F1 : ((F.filter (fun g ↦ d g ≤ t)).card : ℝ) ≤
        ((F.filter (fun g ↦ d g ≤ 1)).card : ℝ) := by
      refine Nat.cast_le.mpr (Finset.card_le_card fun g hg ↦ ?_)
      simp only [Finset.mem_filter] at hg ⊢
      exact ⟨hg.1, hg.2.trans ht_lt1.le⟩
    have ha0 : 0 ≤ a := Nat.cast_nonneg _
    have ha_le : a ≤ ((F.filter (fun g ↦ d g ≤ 1)).card : ℝ) := by
      have h1 : ((F.filter (fun γ ↦ coset γ = γ₀)).filter (fun g ↦ d g ≤ t)).card ≤
          (F.filter (fun g ↦ d g ≤ t)).card := by
        refine Finset.card_le_card ?_
        intro g hg
        simp only [Finset.mem_filter] at hg ⊢
        exact ⟨hg.1.1, hg.2⟩
      exact (Nat.cast_le.mpr h1).trans hFt_le_F1
    have hb0 : 0 ≤ b := by positivity
    have hG_ge1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨γ₀⟩
    have hinv_le : 1 / (Fintype.card G : ℝ) ≤ 1 := div_le_one_of_le₀ hG_ge1 (by positivity)
    have hb_le : b ≤ ((F.filter (fun g ↦ d g ≤ 1)).card : ℝ) := by
      calc b = (1 / (Fintype.card G : ℝ)) * ((F.filter (fun g ↦ d g ≤ t)).card : ℝ) := rfl
        _ ≤ 1 * ((F.filter (fun g ↦ d g ≤ 1)).card : ℝ) :=
          mul_le_mul hinv_le hFt_le_F1 (Nat.cast_nonneg _) zero_le_one
        _ = ((F.filter (fun g ↦ d g ≤ 1)).card : ℝ) := one_mul _
    have hab : |a - b| ≤ ((F.filter (fun g ↦ d g ≤ 1)).card : ℝ) :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hC_le : C_main * Real.exp 2 + 2 * C_main * Real.exp 4 + C_err * Real.exp 4 ≤ C_mix_0 :=
      le_max_right _ _
    have hC_nn : 0 ≤ C_mix_0 := le_trans (by positivity) hC_le
    calc |a - b|
        ≤ ((F.filter (fun g ↦ d g ≤ 1)).card : ℝ) := hab
      _ ≤ (S.card : ℝ) ^ K * (C_main * Real.exp 2 + 2 * C_main * Real.exp 4 +
            C_err * Real.exp 4) := hball1_ub
      _ ≤ (S.card : ℝ) ^ K * C_mix_0 := by gcongr
      _ = (S.card : ℝ) ^ K * C_mix_0 * 1 := (mul_one _).symm
      _ ≤ (S.card : ℝ) ^ K * C_mix_0 * (Real.exp R) ^ Θ₁ := by gcongr

end Papers.arxiv_1205_4416
