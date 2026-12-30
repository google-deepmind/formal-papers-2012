/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Spectral Gap Transference on Finite Groups (Appendix A, Lemma A.2)

Formalizes **Lemma A.2** (`lm_transference`) from Péter P. Varjú's Appendix A to
Bourgain–Kontorovich (`arXiv:1205.4416v2`): if a finite group $G$ factors as a product of
subgroups $G = G_1 G_2 \cdots G_k$, then a combinatorial spectral gap on each
$(G_i, S \cap G_i)$ transfers to a combinatorial spectral gap on $(G, S)$ with loss
bounded by $\min_i \frac{|S \cap G_i|}{|S|} \cdot \frac{\mathrm{gap}_i}{2 k^2}$.
-/

public section

namespace Papers.arxiv_1205_4416

private lemma sum_left_mul_eq {G : Type*} [Fintype G] [Group G] (g₀ : G) (f : G → ℝ) :
    ∑ g : G, f (g₀ * g) = ∑ g : G, f g :=
  Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ (fun _ ↦ rfl)

private lemma diff_sq_identity {G : Type*} [Fintype G] [Group G] (g₀ : G) (f : G → ℝ) :
    ∑ g : G, (f (g₀ * g) - f g) ^ 2 =
      2 * ∑ g : G, f g ^ 2 - 2 * ∑ g : G, f (g₀ * g) * f g := by
  have h1 : ∀ g : G, (f (g₀ * g) - f g) ^ 2 = f (g₀ * g) ^ 2 + f g ^ 2 - 2 * (f (g₀ * g) * f g) :=
    fun g ↦ by ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : ∑ g : G, f (g₀ * g) ^ 2 = ∑ g : G, f g ^ 2 := sum_left_mul_eq g₀ (fun g ↦ f g ^ 2)
  rw [hsq]
  ring

private lemma inner_le_norm_sq {G : Type*} [Fintype G] [Group G] (g₀ : G) (f : G → ℝ) :
    ∑ g : G, f (g₀ * g) * f g ≤ ∑ g : G, f g ^ 2 := by
  have hnn : 0 ≤ ∑ g : G, (f (g₀ * g) - f g) ^ 2 :=
    Finset.sum_nonneg fun g _ ↦ sq_nonneg _
  rw [diff_sq_identity] at hnn
  linarith

private lemma exists_shift_nonpos_inner {G : Type*} [Fintype G] [Group G] (f : G → ℝ)
    (hf0 : ∑ g : G, f g = 0) :
    ∃ g₀ : G, ∑ g : G, f (g₀⁻¹ * g) * f g ≤ 0 := by
  have hsum : ∑ g₀ : G, ∑ g : G, f (g₀⁻¹ * g) * f g = 0 := by
    calc ∑ g₀ : G, ∑ g : G, f (g₀⁻¹ * g) * f g
        = ∑ g : G, ∑ g₀ : G, f (g₀⁻¹ * g) * f g := Finset.sum_comm
      _ = ∑ g : G, (∑ g₀ : G, f (g₀⁻¹ * g)) * f g := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ g : G, (∑ u : G, f u) * f g := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          congr 1
          exact Fintype.sum_equiv
            { toFun := fun g₀ ↦ g₀⁻¹ * g
              invFun := fun u ↦ g * u⁻¹
              left_inv := fun g₀ ↦ by simp
              right_inv := fun u ↦ by simp } _ _ (fun _ ↦ rfl)
      _ = 0 := by simp [hf0]
  by_contra hpos
  push Not at hpos
  have hgt : 0 < ∑ g₀ : G, ∑ g : G, f (g₀⁻¹ * g) * f g :=
    Finset.sum_pos (fun g₀ _ ↦ hpos g₀) Finset.univ_nonempty
  linarith

/-- Finite product of elements in `G` indexed by `Fin k`. -/
@[expose] def finProd {G : Type*} [Monoid G] : {k : ℕ} → (Fin k → G) → G
  | 0, _ => 1
  | _ + 1, a => a 0 * finProd (fun i ↦ a i.succ)

private lemma add_sq_le_weighted {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    (x + y) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * (y ^ 2 + x ^ 2 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsq : 0 ≤ ((k : ℝ) * y - x) ^ 2 / (k : ℝ) := div_nonneg (sq_nonneg _) hk_pos.le
  have hid : ((k + 1 : ℕ) : ℝ) * (y ^ 2 + x ^ 2 / (k : ℝ)) - (x + y) ^ 2 =
      ((k : ℝ) * y - x) ^ 2 / (k : ℝ) := by
    push_cast
    field_simp
    ring
  linarith

private lemma diff_sq_finProd_le {G : Type*} [Fintype G] [Group G]
    (k : ℕ) (h : Fin k → G) (f : G → ℝ) :
    ∑ g : G, (f ((finProd h)⁻¹ * g) - f g) ^ 2 ≤
      (k : ℝ) * ∑ i : Fin k, ∑ g : G, (f ((h i)⁻¹ * g) - f g) ^ 2 := by
  induction k with
  | zero =>
    simp [finProd]
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp [finProd]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      let t := finProd (fun i : Fin k ↦ h i.succ)
      have hprod : (finProd h)⁻¹ = t⁻¹ * (h 0)⁻¹ := by
        simp [finProd, t, mul_inv_rev]
      have hpt : ∀ g : G, (f ((finProd h)⁻¹ * g) - f g) ^ 2 ≤
          ((k + 1 : ℕ) : ℝ) *
            ((f ((h 0)⁻¹ * g) - f g) ^ 2 +
              (f (t⁻¹ * ((h 0)⁻¹ * g)) - f ((h 0)⁻¹ * g)) ^ 2 / (k : ℝ)) := by
        intro g
        have heq : f ((finProd h)⁻¹ * g) - f g =
            (f (t⁻¹ * ((h 0)⁻¹ * g)) - f ((h 0)⁻¹ * g)) + (f ((h 0)⁻¹ * g) - f g) := by
          rw [hprod, mul_assoc]; ring
        rw [heq]
        exact add_sq_le_weighted hk1 _ _
      have hshift : ∑ g : G, (f (t⁻¹ * ((h 0)⁻¹ * g)) - f ((h 0)⁻¹ * g)) ^ 2 =
          ∑ g : G, (f (t⁻¹ * g) - f g) ^ 2 :=
        sum_left_mul_eq (h 0)⁻¹ (fun g ↦ (f (t⁻¹ * g) - f g) ^ 2)
      have hih := ih (fun i : Fin k ↦ h i.succ)
      calc ∑ g : G, (f ((finProd h)⁻¹ * g) - f g) ^ 2
          ≤ ∑ g : G, ((k + 1 : ℕ) : ℝ) *
              ((f ((h 0)⁻¹ * g) - f g) ^ 2 +
                (f (t⁻¹ * ((h 0)⁻¹ * g)) - f ((h 0)⁻¹ * g)) ^ 2 / (k : ℝ)) :=
            Finset.sum_le_sum fun g _ ↦ hpt g
        _ = ((k + 1 : ℕ) : ℝ) *
              (∑ g : G, (f ((h 0)⁻¹ * g) - f g) ^ 2 +
                (∑ g : G, (f (t⁻¹ * ((h 0)⁻¹ * g)) - f ((h 0)⁻¹ * g)) ^ 2) / (k : ℝ)) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
        _ = ((k + 1 : ℕ) : ℝ) *
              (∑ g : G, (f ((h 0)⁻¹ * g) - f g) ^ 2 +
                (∑ g : G, (f (t⁻¹ * g) - f g) ^ 2) / (k : ℝ)) := by rw [hshift]
        _ ≤ ((k + 1 : ℕ) : ℝ) *
              (∑ g : G, (f ((h 0)⁻¹ * g) - f g) ^ 2 +
                ((k : ℝ) * ∑ i : Fin k, ∑ g : G, (f ((h i.succ)⁻¹ * g) - f g) ^ 2) / (k : ℝ)) := by
            gcongr
        _ = ((k + 1 : ℕ) : ℝ) *
              ∑ i : Fin (k + 1), ∑ g : G, (f ((h i)⁻¹ * g) - f g) ^ 2 := by
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
            rw [mul_div_cancel_left₀ _ hk_ne, ← Fin.sum_univ_succ (fun i : Fin (k + 1) ↦
              ∑ g : G, (f ((h i)⁻¹ * g) - f g) ^ 2)]

private lemma exists_factor_step_lb {G : Type*} [Fintype G] [Group G]
    (k : ℕ) (hk : 1 ≤ k) (h : Fin k → G) (f : G → ℝ)
    (hf_norm : 2 * ∑ g : G, f g ^ 2 ≤ ∑ g : G, (f ((finProd h)⁻¹ * g) - f g) ^ 2) :
    ∃ i₀ : Fin k,
      2 * (∑ g : G, f g ^ 2) ≤ (k : ℝ) ^ 2 * ∑ g : G, (f ((h i₀)⁻¹ * g) - f g) ^ 2 := by
  have hle := diff_sq_finProd_le k h f
  by_contra hlt
  push Not at hlt
  have hsum : ∑ i : Fin k, (k : ℝ) ^ 2 * ∑ g : G, (f ((h i)⁻¹ * g) - f g) ^ 2 <
      ∑ _i : Fin k, 2 * ∑ g : G, f g ^ 2 :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i _ ↦ hlt i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  nlinarith

private lemma subgroup_avg_inv {G : Type*} [Group G]
    (H₀ : Subgroup G) [Fintype H₀] (f : G → ℝ) (y : H₀) (g : G) :
    (∑ x : H₀, f (x.val * (y.val * g))) / (Fintype.card H₀ : ℝ) =
      (∑ x : H₀, f (x.val * g)) / (Fintype.card H₀ : ℝ) := by
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight y) _ _ (fun x ↦ by simp [mul_assoc])

private lemma subgroup_orth_mean_zero {G : Type*} [Fintype G] [Group G]
    (H₀ : Subgroup G) [Fintype H₀] (u v : G → ℝ)
    (hu : ∀ x : H₀, ∀ g : G, u (x.val * g) = u g)
    (hv : ∀ g : G, ∑ x : H₀, v (x.val * g) = 0) :
    ∑ g : G, u g * v g = 0 := by
  have hH₀_pos : (0 : ℝ) < Fintype.card H₀ := Nat.cast_pos.mpr Fintype.card_pos
  have hN_sum : (Fintype.card H₀ : ℝ) * ∑ g : G, u g * v g = 0 := by
    calc (Fintype.card H₀ : ℝ) * ∑ g : G, u g * v g
        = ∑ _x : H₀, ∑ g : G, u g * v g := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ x : H₀, ∑ g : G, u (x.val * g) * v (x.val * g) :=
          Finset.sum_congr rfl fun x _ ↦ (sum_left_mul_eq x.val (fun g ↦ u g * v g)).symm
      _ = ∑ x : H₀, ∑ g : G, u g * v (x.val * g) :=
          Finset.sum_congr rfl fun x _ ↦
            Finset.sum_congr rfl fun g _ ↦ by rw [hu x g]
      _ = ∑ g : G, u g * ∑ x : H₀, v (x.val * g) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun g _ ↦ by rw [Finset.mul_sum]
      _ = 0 := by simp [hv]
  exact (mul_eq_zero.mp hN_sum).resolve_left hH₀_pos.ne'

private lemma subgroup_gap_lift {G : Type*} [Fintype G] [Group G]
    (H₀ : Subgroup G) [Fintype H₀] (S₀ : Finset G)
    (hS₀_sub : ∀ s ∈ S₀, s ∈ H₀) (γ : ℝ) (f₂ : G → ℝ)
    (hf₂_mean : ∀ g : G, ∑ x : H₀, f₂ (x.val * g) = 0)
    (hgap : ∀ φ : H₀ → ℝ, (∑ x : H₀, φ x = 0) →
      γ * ∑ x : H₀, φ x ^ 2 ≤
        ∑ x : H₀, φ x ^ 2 -
          (∑ s : S₀, ∑ x : H₀,
            φ ⟨s.val * x.val, H₀.mul_mem (hS₀_sub s.val s.property) x.property⟩ * φ x) /
            (S₀.card : ℝ)) :
    γ * ∑ g : G, f₂ g ^ 2 ≤
      ∑ g : G, f₂ g ^ 2 - (∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g) / (S₀.card : ℝ) := by
  have hH₀_pos : (0 : ℝ) < Fintype.card H₀ := Nat.cast_pos.mpr Fintype.card_pos
  let N : ℝ := Fintype.card H₀
  have hcoset : ∀ g : G,
      γ * ∑ x : H₀, f₂ (x.val * g) ^ 2 ≤
        ∑ x : H₀, f₂ (x.val * g) ^ 2 -
          (∑ s : S₀, ∑ x : H₀, f₂ (s.val * (x.val * g)) * f₂ (x.val * g)) / (S₀.card : ℝ) :=
    fun g ↦ by simpa [mul_assoc] using hgap (fun x ↦ f₂ (x.val * g)) (hf₂_mean g)
  have hsum_g := Finset.sum_le_sum fun g (_ : g ∈ (Finset.univ : Finset G)) ↦ hcoset g
  have hnorm_f₂ : ∑ g : G, ∑ x : H₀, f₂ (x.val * g) ^ 2 = N * ∑ g : G, f₂ g ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ x : H₀, ∑ g : G, f₂ (x.val * g) ^ 2
        = ∑ _x : H₀, ∑ g : G, f₂ g ^ 2 :=
          Finset.sum_congr rfl fun x _ ↦ sum_left_mul_eq x.val (fun g ↦ f₂ g ^ 2)
      _ = N * ∑ g : G, f₂ g ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hinner_f₂ : ∑ g : G, ∑ s : S₀, ∑ x : H₀, f₂ (s.val * (x.val * g)) * f₂ (x.val * g) =
      N * ∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g := by
    rw [Finset.sum_comm]
    calc ∑ s : S₀, ∑ g : G, ∑ x : H₀, f₂ (s.val * (x.val * g)) * f₂ (x.val * g)
        = ∑ s : S₀, ∑ x : H₀, ∑ g : G, f₂ (s.val * (x.val * g)) * f₂ (x.val * g) :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
      _ = ∑ s : S₀, ∑ _x : H₀, ∑ g : G, f₂ (s.val * g) * f₂ g :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun x _ ↦
            sum_left_mul_eq x.val (fun g ↦ f₂ (s.val * g) * f₂ g)
      _ = N * ∑ s : S₀, ∑ g : G, f₂ (s.val * g) * f₂ g := by
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          rfl
      _ = N * ∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g :=
          congrArg (N * ·) (Finset.sum_coe_sort S₀ (fun s ↦ ∑ g : G, f₂ (s * g) * f₂ g))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum_g
  simp_rw [div_eq_mul_inv] at hsum_g
  rw [← Finset.sum_mul] at hsum_g
  simp_rw [← div_eq_mul_inv] at hsum_g
  rw [hnorm_f₂, hinner_f₂] at hsum_g
  have h1 : N * (γ * ∑ g : G, f₂ g ^ 2) ≤
      N * (∑ g : G, f₂ g ^ 2 - (∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g) / (S₀.card : ℝ)) := by
    calc N * (γ * ∑ g : G, f₂ g ^ 2) = γ * (N * ∑ g : G, f₂ g ^ 2) := by ring
      _ ≤ N * ∑ g : G, f₂ g ^ 2 -
            (N * ∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g) / (S₀.card : ℝ) := hsum_g
      _ = N * (∑ g : G, f₂ g ^ 2 -
            (∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g) / (S₀.card : ℝ)) := by ring
  exact le_of_mul_le_mul_left h1 hH₀_pos

private lemma subgroup_sub_eq_of_orth {G : Type*} [Fintype G] [Group G]
    (H₀ : Subgroup G) (f f₁ f₂ : G → ℝ)
    (hf_eq : ∀ g : G, f g = f₁ g + f₂ g)
    (hf₁_inv : ∀ x : H₀, ∀ g : G, f₁ (x.val * g) = f₁ g)
    (hf₁_orth : ∀ u : G → ℝ, (∀ x : H₀, ∀ g : G, u (x.val * g) = u g) →
      ∑ g : G, u g * f₂ g = 0)
    (s : G) (hsH : s ∈ H₀) :
    ∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g =
      ∑ g : G, f₂ g ^ 2 - ∑ g : G, f₂ (s * g) * f₂ g := by
  have hnorm_split : ∑ g : G, f g ^ 2 = ∑ g : G, f₁ g ^ 2 + ∑ g : G, f₂ g ^ 2 := by
    have hpt : ∀ g : G, f g ^ 2 = f₁ g ^ 2 + f₂ g ^ 2 + 2 * (f₁ g * f₂ g) := fun g ↦ by
      rw [hf_eq g]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hf₁_orth f₁ hf₁_inv, mul_zero, add_zero]
  have hinner_split : ∑ g : G, f (s * g) * f g =
      ∑ g : G, f₁ g ^ 2 + ∑ g : G, f₂ (s * g) * f₂ g := by
    have h1 : ∀ g : G, f₁ (s * g) = f₁ g := fun g ↦ hf₁_inv ⟨s, hsH⟩ g
    have hpt : ∀ g : G, f (s * g) * f g =
        f₁ g ^ 2 + f₂ (s * g) * f₂ g + f₁ g * f₂ g + f₁ (s * g) * f₂ (s * g) := fun g ↦ by
      rw [hf_eq (s * g), hf_eq g, h1 g]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [hf₁_orth f₁ hf₁_inv, sum_left_mul_eq s (fun g ↦ f₁ g * f₂ g),
      hf₁_orth f₁ hf₁_inv, add_zero, add_zero]
  rw [hnorm_split, hinner_split]
  ring

/-- **Lemma A.2 (Varjú's Spectral Gap Transference, `lm_transference`)**:
Let $G$ be a finite group, $S \subseteq G$ a nonempty subset, and $H_0, \dots, H_{k-1} \le G$
($k \ge 1$) subgroups such that every $g \in G$ can be written as $g = h_0 \cdots h_{k-1}$
with $h_i \in H_i$. Suppose each $(H_i, S \cap H_i)$ has Rayleigh-quotient spectral gap
at least $\mathrm{gap}_i \ge 0$ on mean-zero functions on $H_i$. Then for every
mean-zero function $f : G \to \mathbb{R}$,
$$
\|f\|_2^2 - \frac{1}{|S|} \sum_{s \in S} \langle \pi(s) f, f \rangle
\ge \left( \min_{i < k} \frac{|S \cap H_i|}{|S|} \cdot \frac{\mathrm{gap}_i}{2 k^2} \right)
\|f\|_2^2.
$$ -/
theorem lemma_A_2_transference {G : Type*} [Fintype G] [Group G]
    (S : Finset G) (hS_ne : S.Nonempty) (k : ℕ) [NeZero k]
    (H : Fin k → Subgroup G) [∀ i, Fintype (H i)] [∀ i, DecidablePred (· ∈ H i)]
    (hgen : ∀ g : G, ∃ h : Fin k → G, (∀ i, h i ∈ H i) ∧ finProd h = g)
    (gap : Fin k → ℝ) (hgap_nn : ∀ i, 0 ≤ gap i)
    (hgap : ∀ i : Fin k, ∀ φ : H i → ℝ, (∑ x : H i, φ x = 0) →
      (S.filter (· ∈ H i)).Nonempty →
      gap i * ∑ x : H i, φ x ^ 2 ≤
        ∑ x : H i, φ x ^ 2 -
          (∑ s : S.filter (· ∈ H i), ∑ x : H i,
            φ ⟨s.val * x.val, (H i).mul_mem (Finset.mem_filter.mp s.property).right x.property⟩ *
              φ x) /
            ((S.filter (· ∈ H i)).card : ℝ))
    (f : G → ℝ) (hf0 : ∑ g : G, f g = 0) :
    (Finset.univ.inf' Finset.univ_nonempty fun i : Fin k ↦
        ((S.filter (· ∈ H i)).card : ℝ) / (S.card : ℝ) * (gap i / (2 * (k : ℝ) ^ 2))) *
      ∑ g : G, f g ^ 2 ≤
      ∑ g : G, f g ^ 2 - (∑ s ∈ S, ∑ g : G, f (s * g) * f g) / (S.card : ℝ) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have hnorm_nn : 0 ≤ ∑ g : G, f g ^ 2 := Finset.sum_nonneg fun g _ ↦ sq_nonneg _
  have hrhs_nn : 0 ≤ ∑ g : G, f g ^ 2 - (∑ s ∈ S, ∑ g : G, f (s * g) * f g) / (S.card : ℝ) := by
    have hsum_le : ∑ s ∈ S, ∑ g : G, f (s * g) * f g ≤ (S.card : ℝ) * ∑ g : G, f g ^ 2 := by
      calc ∑ s ∈ S, ∑ g : G, f (s * g) * f g
          ≤ ∑ _s ∈ S, ∑ g : G, f g ^ 2 := Finset.sum_le_sum fun s _ ↦ inner_le_norm_sq s f
        _ = (S.card : ℝ) * ∑ g : G, f g ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [sub_nonneg, div_le_iff₀ hS_pos]
    linarith
  rcases exists_shift_nonpos_inner f hf0 with ⟨g₀, hg₀⟩
  have hdiff_lb : 2 * ∑ g : G, f g ^ 2 ≤ ∑ g : G, (f (g₀⁻¹ * g) - f g) ^ 2 := by
    rw [diff_sq_identity]; linarith
  rcases hgen g₀ with ⟨h, hh, rfl⟩
  rcases exists_factor_step_lb k hk h f hdiff_lb with ⟨i₀, hi₀⟩
  let H₀ := H i₀
  let S₀ := S.filter (· ∈ H₀)
  by_cases hS₀ : S₀.Nonempty
  · have hS₀_pos : (0 : ℝ) < S₀.card := Nat.cast_pos.mpr hS₀.card_pos
    have hH₀_pos : (0 : ℝ) < Fintype.card H₀ := Nat.cast_pos.mpr Fintype.card_pos
    let f₁ : G → ℝ := fun g ↦ (∑ x : H₀, f (x.val * g)) / (Fintype.card H₀ : ℝ)
    let f₂ : G → ℝ := fun g ↦ f g - f₁ g
    have hf₁_inv : ∀ y : H₀, ∀ g : G, f₁ (y.val * g) = f₁ g :=
      fun y g ↦ subgroup_avg_inv H₀ f y g
    have hf₂_diff : ∀ g : G, f₂ ((h i₀)⁻¹ * g) - f₂ g = f ((h i₀)⁻¹ * g) - f g := by
      intro g
      have hy : f₁ ((h i₀)⁻¹ * g) = f₁ g := hf₁_inv ⟨(h i₀)⁻¹, H₀.inv_mem (hh i₀)⟩ g
      dsimp [f₂]; linarith
    have hf₂_lb : ∑ g : G, f g ^ 2 ≤ 2 * (k : ℝ) ^ 2 * ∑ g : G, f₂ g ^ 2 := by
      have h4 : ∑ g : G, (f ((h i₀)⁻¹ * g) - f g) ^ 2 ≤ 4 * ∑ g : G, f₂ g ^ 2 := by
        have hpt : ∀ g : G, (f ((h i₀)⁻¹ * g) - f g) ^ 2 ≤
            2 * f₂ ((h i₀)⁻¹ * g) ^ 2 + 2 * f₂ g ^ 2 := by
          intro g
          rw [← hf₂_diff g]
          have : 0 ≤ (f₂ ((h i₀)⁻¹ * g) + f₂ g) ^ 2 := sq_nonneg _
          linarith
        calc ∑ g : G, (f ((h i₀)⁻¹ * g) - f g) ^ 2
            ≤ ∑ g : G, (2 * f₂ ((h i₀)⁻¹ * g) ^ 2 + 2 * f₂ g ^ 2) :=
              Finset.sum_le_sum fun g _ ↦ hpt g
          _ = 2 * ∑ g : G, f₂ ((h i₀)⁻¹ * g) ^ 2 + 2 * ∑ g : G, f₂ g ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = 4 * ∑ g : G, f₂ g ^ 2 := by
              rw [sum_left_mul_eq (h i₀)⁻¹ (fun g ↦ f₂ g ^ 2)]; ring
      nlinarith
    have hf₂_mean : ∀ g : G, ∑ x : H₀, f₂ (x.val * g) = 0 := by
      intro g
      have h1 : ∀ x : H₀, f₁ (x.val * g) = f₁ g := fun x ↦ hf₁_inv x g
      simp only [f₂, Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [f₁]
      rw [mul_div_cancel₀ _ hH₀_pos.ne']
      ring
    have hf₁_orth : ∀ u : G → ℝ, (∀ x : H₀, ∀ g : G, u (x.val * g) = u g) →
        ∑ g : G, u g * f₂ g = 0 :=
      fun u hu ↦ subgroup_orth_mean_zero H₀ u f₂ hu hf₂_mean
    have hgap_f₂ : gap i₀ * ∑ g : G, f₂ g ^ 2 ≤
        ∑ g : G, f₂ g ^ 2 - (∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g) / (S₀.card : ℝ) :=
      subgroup_gap_lift H₀ S₀ (fun s hs ↦ (Finset.mem_filter.mp hs).right) (gap i₀) f₂
        hf₂_mean (fun φ hφ ↦ hgap i₀ φ hφ hS₀)
    have hf_sub_eq : ∀ s ∈ S₀,
        ∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g =
          ∑ g : G, f₂ g ^ 2 - ∑ g : G, f₂ (s * g) * f₂ g := by
      intro s hs
      obtain ⟨_, hsH⟩ := Finset.mem_filter.mp hs
      exact subgroup_sub_eq_of_orth H₀ f f₁ f₂ (fun g ↦ by dsimp [f₂]; ring)
        hf₁_inv hf₁_orth s hsH
    have hS_split : ∑ s ∈ S, (∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g) ≥
        ∑ s ∈ S₀, (∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g) := by
      have hsub_nn : ∀ s ∈ S, 0 ≤ ∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g :=
        fun s _ ↦ sub_nonneg.mpr (inner_le_norm_sq s f)
      have hS_eq := Finset.sum_filter_add_sum_filter_not S (· ∈ H₀)
        (fun s ↦ ∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g)
      have hrest_nn : 0 ≤ ∑ s ∈ S.filter (fun s ↦ s ∉ H₀),
          (∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g) := by
        refine Finset.sum_nonneg fun s hs ↦ ?_
        obtain ⟨hsS, _⟩ := Finset.mem_filter.mp hs
        exact hsub_nn s hsS
      linarith
    have hS₀_sum : ∑ s ∈ S₀, (∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g) =
        (S₀.card : ℝ) * ∑ g : G, f₂ g ^ 2 - ∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g := by
      rw [Finset.sum_congr rfl hf_sub_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hS₀_lb : (S₀.card : ℝ) * (gap i₀ * ∑ g : G, f₂ g ^ 2) ≤
        ∑ s ∈ S₀, (∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g) := by
      rw [hS₀_sum]
      have := mul_le_mul_of_nonneg_left hgap_f₂ hS₀_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hS₀_pos.ne'] at this
      exact this
    have hS_total : (S₀.card : ℝ) * (gap i₀ / (2 * (k : ℝ) ^ 2) * ∑ g : G, f g ^ 2) ≤
        ∑ s ∈ S, (∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g) := by
      have hk2_pos : (0 : ℝ) < 2 * (k : ℝ) ^ 2 := by positivity
      have hgap_f : gap i₀ / (2 * (k : ℝ) ^ 2) * ∑ g : G, f g ^ 2 ≤
          gap i₀ * ∑ g : G, f₂ g ^ 2 := by
        calc gap i₀ / (2 * (k : ℝ) ^ 2) * ∑ g : G, f g ^ 2
            = gap i₀ * ((∑ g : G, f g ^ 2) / (2 * (k : ℝ) ^ 2)) := by ring
          _ ≤ gap i₀ * ∑ g : G, f₂ g ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (hgap_nn i₀)
              rw [div_le_iff₀ hk2_pos]; linarith
      exact (mul_le_mul_of_nonneg_left hgap_f hS₀_pos.le).trans (hS₀_lb.trans hS_split)
    have hdiv : ((S₀.card : ℝ) / (S.card : ℝ) * (gap i₀ / (2 * (k : ℝ) ^ 2))) *
        ∑ g : G, f g ^ 2 ≤
        ∑ g : G, f g ^ 2 - (∑ s ∈ S, ∑ g : G, f (s * g) * f g) / (S.card : ℝ) := by
      have hrhs_eq : ∑ g : G, f g ^ 2 - (∑ s ∈ S, ∑ g : G, f (s * g) * f g) / (S.card : ℝ) =
          (∑ s ∈ S, (∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g)) / (S.card : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hS_pos.ne']
      rw [hrhs_eq, show ((S₀.card : ℝ) / (S.card : ℝ) * (gap i₀ / (2 * (k : ℝ) ^ 2))) *
            ∑ g : G, f g ^ 2 =
          ((S₀.card : ℝ) * (gap i₀ / (2 * (k : ℝ) ^ 2) * ∑ g : G, f g ^ 2)) / (S.card : ℝ) by ring]
      exact div_le_div_of_nonneg_right hS_total hS_pos.le
    have hinf_le : (Finset.univ.inf' hk_ne fun i : Fin k ↦
          ((S.filter (· ∈ H i)).card : ℝ) / (S.card : ℝ) * (gap i / (2 * (k : ℝ) ^ 2))) ≤
        ((S₀.card : ℝ) / (S.card : ℝ) * (gap i₀ / (2 * (k : ℝ) ^ 2))) :=
      Finset.inf'_le _ (Finset.mem_univ i₀)
    exact (mul_le_mul_of_nonneg_right hinf_le hnorm_nn).trans hdiv
  · have hcard0 : S₀.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS₀)
    have hinf_le : (Finset.univ.inf' hk_ne fun i : Fin k ↦
          ((S.filter (· ∈ H i)).card : ℝ) / (S.card : ℝ) * (gap i / (2 * (k : ℝ) ^ 2))) ≤ 0 := by
      have hle := Finset.inf'_le (f := fun i : Fin k ↦
          ((S.filter (· ∈ H i)).card : ℝ) / (S.card : ℝ) * (gap i / (2 * (k : ℝ) ^ 2)))
        (Finset.mem_univ i₀)
      have hcard0' : (S.filter (· ∈ H i₀)).card = 0 := hcard0
      exact hle.trans (by rw [hcard0']; norm_num)
    exact (mul_nonpos_of_nonpos_of_nonneg hinf_le hnorm_nn).trans hrhs_nn

/-- The normalized Cayley averaging operator
$(T_S f)(g) = \frac{1}{|S|} \sum_{s \in S} f(s g)$ on $G$. -/
@[expose] noncomputable def cayleyAvg {G : Type*} [Group G]
    (S : Finset G) (f : G → ℝ) (g : G) : ℝ :=
  (∑ s ∈ S, f (s * g)) / (S.card : ℝ)

/-- **Lemma A.2 (Eigenvalue Form, `lm_transference`)**:
If $\lambda_1'$ is an eigenvalue of `cayleyAvg S` corresponding to a nonzero mean-zero
eigenfunction $f : G \to \mathbb{R}$, and each $(H_i, S \cap H_i)$ has spectral gap
$1 - \lambda_{\mathrm{sub}}(i) \ge 0$ on mean-zero functions on $H_i$, then
$$
1 - \lambda_1' \ge \min_{i < k} \left( \frac{|S \cap H_i|}{|S|} \cdot
  \frac{1 - \lambda_{\mathrm{sub}}(i)}{2 k^2} \right).
$$ -/
theorem lemma_A_2_eigenvalue {G : Type*} [Fintype G] [Group G]
    (S : Finset G) (hS_ne : S.Nonempty) (k : ℕ) [NeZero k]
    (H : Fin k → Subgroup G) [∀ i, Fintype (H i)] [∀ i, DecidablePred (· ∈ H i)]
    (hgen : ∀ g : G, ∃ h : Fin k → G, (∀ i, h i ∈ H i) ∧ finProd h = g)
    (lamSub : Fin k → ℝ) (hlam_le : ∀ i, lamSub i ≤ 1)
    (hgap : ∀ i : Fin k, ∀ φ : H i → ℝ, (∑ x : H i, φ x = 0) →
      (S.filter (· ∈ H i)).Nonempty →
      (1 - lamSub i) * ∑ x : H i, φ x ^ 2 ≤
        ∑ x : H i, φ x ^ 2 -
          (∑ s : S.filter (· ∈ H i), ∑ x : H i,
            φ ⟨s.val * x.val, (H i).mul_mem (Finset.mem_filter.mp s.property).right x.property⟩ *
              φ x) /
            ((S.filter (· ∈ H i)).card : ℝ))
    (lam : ℝ) (f : G → ℝ) (hf_ne : ∃ g : G, f g ≠ 0) (hf0 : ∑ g : G, f g = 0)
    (heig : ∀ g : G, cayleyAvg S f g = lam * f g) :
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin k ↦
      ((S.filter (· ∈ H i)).card : ℝ) / (S.card : ℝ) *
        ((1 - lamSub i) / (2 * (k : ℝ) ^ 2))) ≤ 1 - lam := by
  have hmain := lemma_A_2_transference S hS_ne k H hgen (fun i ↦ 1 - lamSub i)
    (fun i ↦ sub_nonneg.mpr (hlam_le i)) hgap f hf0
  have hinner : (∑ s ∈ S, ∑ g : G, f (s * g) * f g) / (S.card : ℝ) =
      lam * ∑ g : G, f g ^ 2 := by
    calc (∑ s ∈ S, ∑ g : G, f (s * g) * f g) / (S.card : ℝ)
        = (∑ g : G, (∑ s ∈ S, f (s * g)) * f g) / (S.card : ℝ) := by
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_mul]
      _ = ∑ g : G, cayleyAvg S f g * f g := by
          simp_rw [cayleyAvg, div_eq_mul_inv, Finset.sum_mul]
          exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ g : G, (lam * f g) * f g := Finset.sum_congr rfl fun g _ ↦ by rw [heig g]
      _ = lam * ∑ g : G, f g ^ 2 := by
          simp_rw [mul_assoc, ← sq]
          rw [← Finset.mul_sum]
  rw [hinner, show ∑ g : G, f g ^ 2 - lam * ∑ g : G, f g ^ 2 =
    (1 - lam) * ∑ g : G, f g ^ 2 by ring] at hmain
  rcases hf_ne with ⟨g₀, hg₀⟩
  have hnorm_pos : 0 < ∑ g : G, f g ^ 2 :=
    Finset.sum_pos' (fun g _ ↦ sq_nonneg (f g)) ⟨g₀, Finset.mem_univ g₀, sq_pos_of_ne_zero hg₀⟩
  exact le_of_mul_le_mul_right hmain hnorm_pos

/-- Left-invariance of `cayleyAvg S` on mean-zero functions on a finite group $G$. -/
theorem cayleyAvg_sum_eq {G : Type*} [Fintype G] [Group G]
    (S : Finset G) (hS_ne : S.Nonempty) (f : G → ℝ) :
    ∑ g : G, cayleyAvg S f g = ∑ g : G, f g := by
  dsimp only [cayleyAvg]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_comm]
  have hshift : ∀ s ∈ S, ∑ g : G, f (s * g) = ∑ g : G, f g := fun s _ ↦
    Equiv.sum_comp (Equiv.mulLeft s) f
  rw [Finset.sum_congr rfl hshift, Finset.sum_const, nsmul_eq_mul]
  have hS_pos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'
  field_simp [hS_pos]

/-- **Iterated $L^2$ spectral contraction** for `cayleyAvg S` on mean-zero functions:
if `∑ g, (cayleyAvg S φ g) ^ 2 ≤ ρ ^ 2 * ∑ g, φ g ^ 2` for all mean-zero `φ`, then the $n$-fold
iterate `Nat.iterate (cayleyAvg S) n f` satisfies
`∑ g, ((cayleyAvg S)^[n] f g) ^ 2 ≤ (ρ ^ 2) ^ n * ∑ g, f g ^ 2`. -/
theorem cayleyAvg_iter_l2_decay {G : Type*} [Fintype G] [Group G]
    (S : Finset G) (hS_ne : S.Nonempty) {ρ : ℝ}
    (hstep : ∀ φ : G → ℝ, (∑ g : G, φ g = 0) →
      ∑ g : G, (cayleyAvg S φ g) ^ 2 ≤ ρ ^ 2 * ∑ g : G, φ g ^ 2)
    (n : ℕ) (f : G → ℝ) (hf0 : ∑ g : G, f g = 0) :
    ∑ g : G, ((cayleyAvg S)^[n] f g) ^ 2 ≤ (ρ ^ 2) ^ n * ∑ g : G, f g ^ 2 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hmean : ∑ g : G, cayleyAvg S f g = 0 := by
      rw [cayleyAvg_sum_eq S hS_ne f, hf0]
    have h1 := ih (cayleyAvg S f) hmean
    have h2 := hstep f hf0
    have hpow_nn : 0 ≤ (ρ ^ 2) ^ n := pow_nonneg (sq_nonneg ρ) n
    calc ∑ g : G, ((cayleyAvg S)^[n] (cayleyAvg S f) g) ^ 2
        ≤ (ρ ^ 2) ^ n * ∑ g : G, (cayleyAvg S f g) ^ 2 := h1
      _ ≤ (ρ ^ 2) ^ n * (ρ ^ 2 * ∑ g : G, f g ^ 2) := mul_le_mul_of_nonneg_left h2 hpow_nn
      _ = (ρ ^ 2) ^ (n + 1) * ∑ g : G, f g ^ 2 := by rw [pow_succ]; ring

private lemma cayleyAvg_const {G : Type*} [Group G]
    (S : Finset G) (hS_ne : S.Nonempty) (c : ℝ) (g : G) :
    cayleyAvg S (fun _ ↦ c) g = c := by
  dsimp only [cayleyAvg]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hS_pos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'
  field_simp [hS_pos]

private lemma cayleyAvg_sub {G : Type*} [Group G]
    (S : Finset G) (f₁ f₂ : G → ℝ) (g : G) :
    cayleyAvg S (fun x ↦ f₁ x - f₂ x) g = cayleyAvg S f₁ g - cayleyAvg S f₂ g := by
  dsimp only [cayleyAvg]
  rw [Finset.sum_sub_distrib, sub_div]

/-- **Pointwise random-walk equidistribution** on a finite group $G$ from an $L^2$ spectral
contraction `ρ`: the $n$-step Cayley walk probability of landing in `g₀` from `g` satisfies
`|(cayleyAvg S)^[n] 1_{g₀} g - 1 / |G|| ≤ |ρ| ^ n`. -/
theorem cayleyAvg_iter_pointwise_equidist {G : Type*} [Fintype G] [Group G] [DecidableEq G]
    (S : Finset G) (hS_ne : S.Nonempty) {ρ : ℝ}
    (hstep : ∀ φ : G → ℝ, (∑ g : G, φ g = 0) →
      ∑ g : G, (cayleyAvg S φ g) ^ 2 ≤ ρ ^ 2 * ∑ g : G, φ g ^ 2)
    (n : ℕ) (g₀ g : G) :
    |(cayleyAvg S)^[n] (fun x ↦ if x = g₀ then (1 : ℝ) else 0) g -
        1 / (Fintype.card G : ℝ)| ≤ |ρ| ^ n := by
  let ind : G → ℝ := fun x ↦ if x = g₀ then 1 else 0
  let avg : G → ℝ := fun _ ↦ 1 / (Fintype.card G : ℝ)
  let f : G → ℝ := fun x ↦ ind x - avg x
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨g₀⟩)
  have hf0 : ∑ x : G, f x = 0 := by
    dsimp only [f, ind, avg]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
    ring
  have hf_l2 : ∑ x : G, f x ^ 2 ≤ 1 := by
    have hexp : ∀ x : G, f x ^ 2 = ind x ^ 2 - 2 * avg x * ind x + avg x ^ 2 := fun x ↦ by
      dsimp only [f]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ x : G, ind x ^ 2 = 1 := by
      have hind_sq : ∀ x : G, ind x ^ 2 = ind x := fun x ↦ by
        dsimp only [ind]; split_ifs <;> norm_num
      simp_rw [hind_sq, ind]
      simp
    have h2 : ∑ x : G, 2 * avg x * ind x = 2 / (Fintype.card G : ℝ) := by
      have hterm : ∀ x : G, 2 * avg x * ind x =
          if x = g₀ then 2 / (Fintype.card G : ℝ) else 0 := fun x ↦ by
        dsimp only [avg, ind]; split_ifs <;> ring
      simp_rw [hterm]
      simp
    have h3 : ∑ x : G, avg x ^ 2 = 1 / (Fintype.card G : ℝ) := by
      dsimp only [avg]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
    rw [h1, h2, h3]
    have hinv_pos : 0 ≤ 1 / (Fintype.card G : ℝ) := by positivity
    have h21 : 2 / (Fintype.card G : ℝ) = 2 * (1 / (Fintype.card G : ℝ)) := by ring
    linarith
  have hiter_sub : ∀ m : ℕ, ∀ x : G,
      (cayleyAvg S)^[m] f x = (cayleyAvg S)^[m] ind x - 1 / (Fintype.card G : ℝ) := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfun : (cayleyAvg S)^[m] f =
          fun y ↦ (cayleyAvg S)^[m] ind y - 1 / (Fintype.card G : ℝ) := funext ih
      rw [hfun, cayleyAvg_sub, cayleyAvg_const S hS_ne]
  have hdec := cayleyAvg_iter_l2_decay S hS_ne hstep n f hf0
  have hpt_sq : ((cayleyAvg S)^[n] f g) ^ 2 ≤ (|ρ| ^ n) ^ 2 := by
    have h1 : ((cayleyAvg S)^[n] f g) ^ 2 ≤ ∑ x : G, ((cayleyAvg S)^[n] f x) ^ 2 :=
      Finset.single_le_sum (fun x _ ↦ sq_nonneg _) (Finset.mem_univ g)
    have h2 : (ρ ^ 2) ^ n * ∑ x : G, f x ^ 2 ≤ (ρ ^ 2) ^ n * 1 :=
      mul_le_mul_of_nonneg_left hf_l2 (pow_nonneg (sq_nonneg ρ) n)
    have h3 : (ρ ^ 2) ^ n = (|ρ| ^ n) ^ 2 := by
      rw [← sq_abs ρ, ← pow_mul, ← pow_mul, mul_comm]
    linarith
  rw [← hiter_sub n g]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hpt_sq (pow_nonneg (abs_nonneg ρ) n))

/-- $L^2$-contractivity of `cayleyAvg S` for any nonempty `S : Finset G`. -/
theorem cayleyAvg_l2_le {G : Type*} [Fintype G] [Group G]
    (S : Finset G) (hS_ne : S.Nonempty) (f : G → ℝ) :
    ∑ g : G, (cayleyAvg S f g) ^ 2 ≤ ∑ g : G, f g ^ 2 := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hpt : ∀ g : G, (cayleyAvg S f g) ^ 2 ≤
      (∑ s ∈ S, f (s * g) ^ 2) / (S.card : ℝ) := by
    intro g
    dsimp only [cayleyAvg]
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hS_pos) hS_pos]
    have hcs : (∑ s ∈ S, f (s * g)) ^ 2 ≤ (S.card : ℝ) * ∑ s ∈ S, f (s * g) ^ 2 := by
      have hnn : 0 ≤ ∑ s ∈ S, ∑ t ∈ S, (f (s * g) - f (t * g)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hid : ∑ s ∈ S, ∑ t ∈ S, (f (s * g) - f (t * g)) ^ 2 =
          2 * (S.card : ℝ) * ∑ s ∈ S, f (s * g) ^ 2 - 2 * (∑ s ∈ S, f (s * g)) ^ 2 := by
        have hterm : ∀ s t : G, (f (s * g) - f (t * g)) ^ 2 =
            f (s * g) ^ 2 - 2 * (f (s * g) * f (t * g)) + f (t * g) ^ 2 := fun s t ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith
    nlinarith
  calc ∑ g : G, (cayleyAvg S f g) ^ 2
      ≤ ∑ g : G, (∑ s ∈ S, f (s * g) ^ 2) / (S.card : ℝ) :=
        Finset.sum_le_sum fun g _ ↦ hpt g
    _ = (∑ s ∈ S, ∑ g : G, f (s * g) ^ 2) / (S.card : ℝ) := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_comm]
    _ = (∑ _s ∈ S, ∑ g : G, f g ^ 2) / (S.card : ℝ) := by
        congr 1
        exact Finset.sum_congr rfl fun s _ ↦ sum_left_mul_eq s (fun x ↦ f x ^ 2)
    _ = ∑ g : G, f g ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp [hS_pos.ne']

/-- The lazy Cayley averaging operator $\frac{1}{2}(I + T_S)$. -/
@[expose] noncomputable def lazyCayleyAvg {G : Type*} [Group G]
    (S : Finset G) (f : G → ℝ) (g : G) : ℝ :=
  (f g + cayleyAvg S f g) / 2

private lemma lazyCayleyAvg_sum_eq {G : Type*} [Fintype G] [Group G]
    (S : Finset G) (hS_ne : S.Nonempty) (f : G → ℝ) :
    ∑ g : G, lazyCayleyAvg S f g = ∑ g : G, f g := by
  dsimp only [lazyCayleyAvg]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, cayleyAvg_sum_eq S hS_ne f]
  ring

private lemma lazyCayleyAvg_const {G : Type*} [Group G]
    (S : Finset G) (hS_ne : S.Nonempty) (c : ℝ) (g : G) :
    lazyCayleyAvg S (fun _ ↦ c) g = c := by
  dsimp only [lazyCayleyAvg]
  rw [cayleyAvg_const S hS_ne]
  ring

private lemma lazyCayleyAvg_sub {G : Type*} [Group G]
    (S : Finset G) (f₁ f₂ : G → ℝ) (g : G) :
    lazyCayleyAvg S (fun x ↦ f₁ x - f₂ x) g =
      lazyCayleyAvg S f₁ g - lazyCayleyAvg S f₂ g := by
  dsimp only [lazyCayleyAvg]
  rw [cayleyAvg_sub]
  ring

/-- $L^2$ spectral contraction for `lazyCayleyAvg S` from a spectral gap `c_gap` of
$I - T_S$ without requiring $S$ to be symmetric or invoking the finite spectral theorem. -/
theorem lazyCayleyAvg_l2_contraction {G : Type*} [Fintype G] [Group G]
    (S : Finset G) (hS_ne : S.Nonempty) (f : G → ℝ) {c_gap : ℝ}
    (hgap : c_gap * ∑ g : G, f g ^ 2 ≤
      ∑ g : G, f g ^ 2 - (∑ s ∈ S, ∑ g : G, f (s * g) * f g) / (S.card : ℝ)) :
    ∑ g : G, (lazyCayleyAvg S f g) ^ 2 ≤ (1 - c_gap / 2) * ∑ g : G, f g ^ 2 := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hinner : ∑ g : G, f g * cayleyAvg S f g =
      (∑ s ∈ S, ∑ g : G, f (s * g) * f g) / (S.card : ℝ) := by
    calc ∑ g : G, f g * cayleyAvg S f g
        = ∑ g : G, (∑ s ∈ S, f g * f (s * g)) / (S.card : ℝ) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          dsimp only [cayleyAvg]
          rw [mul_div_assoc', Finset.mul_sum]
      _ = (∑ s ∈ S, ∑ g : G, f (s * g) * f g) / (S.card : ℝ) := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, Finset.sum_comm]
          congr 2
          funext s
          exact Finset.sum_congr rfl fun g _ ↦ mul_comm (f g) (f (s * g))
  have hexp : ∀ g : G, (lazyCayleyAvg S f g) ^ 2 =
      (f g ^ 2 + 2 * (f g * cayleyAvg S f g) + (cayleyAvg S f g) ^ 2) * (4 : ℝ)⁻¹ := fun g ↦ by
    dsimp only [lazyCayleyAvg]; ring
  simp_rw [hexp]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hl2 := cayleyAvg_l2_le S hS_ne f
  rw [hinner]
  linarith

/-- Pointwise equidistribution for the iterated lazy Cayley random walk from a subgroup
spectral-gap decomposition (`lemma_A_2_transference`). -/
theorem lemma_A_2_pointwise_equidist {G : Type*} [Fintype G] [Group G] [DecidableEq G]
    (S : Finset G) (hS_ne : S.Nonempty) (k : ℕ) [NeZero k]
    (H : Fin k → Subgroup G) [∀ i, Fintype (H i)] [∀ i, DecidablePred (· ∈ H i)]
    (hgen : ∀ g : G, ∃ h : Fin k → G, (∀ i, h i ∈ H i) ∧ finProd h = g)
    (gap : Fin k → ℝ) (hgap_nn : ∀ i, 0 ≤ gap i)
    (hgap : ∀ i : Fin k, ∀ φ : H i → ℝ, (∑ x : H i, φ x = 0) →
      (S.filter (· ∈ H i)).Nonempty →
      gap i * ∑ x : H i, φ x ^ 2 ≤
        ∑ x : H i, φ x ^ 2 -
          (∑ s : S.filter (· ∈ H i), ∑ x : H i,
            φ ⟨s.val * x.val, (H i).mul_mem (Finset.mem_filter.mp s.property).right x.property⟩ *
              φ x) /
            ((S.filter (· ∈ H i)).card : ℝ))
    (n : ℕ) (g₀ g : G) :
    let c_gap : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin k ↦
      ((S.filter (· ∈ H i)).card : ℝ) / (S.card : ℝ) * (gap i / (2 * (k : ℝ) ^ 2))
    |(lazyCayleyAvg S)^[n] (fun x ↦ if x = g₀ then (1 : ℝ) else 0) g -
        1 / (Fintype.card G : ℝ)| ≤ (Real.sqrt (1 - c_gap / 2)) ^ n := by
  intro c_gap
  let ind : G → ℝ := fun x ↦ if x = g₀ then 1 else 0
  let avg : G → ℝ := fun _ ↦ 1 / (Fintype.card G : ℝ)
  let f : G → ℝ := fun x ↦ ind x - avg x
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨g₀⟩)
  have hf0 : ∑ x : G, f x = 0 := by
    dsimp only [f, ind, avg]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
    ring
  have hf_l2 : ∑ x : G, f x ^ 2 ≤ 1 := by
    have hexp : ∀ x : G, f x ^ 2 = ind x ^ 2 - 2 * avg x * ind x + avg x ^ 2 := fun x ↦ by
      dsimp only [f]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ x : G, ind x ^ 2 = 1 := by
      have hind_sq : ∀ x : G, ind x ^ 2 = ind x := fun x ↦ by
        dsimp only [ind]; split_ifs <;> norm_num
      simp_rw [hind_sq, ind]
      simp
    have h2 : ∑ x : G, 2 * avg x * ind x = 2 / (Fintype.card G : ℝ) := by
      have hterm : ∀ x : G, 2 * avg x * ind x =
          if x = g₀ then 2 / (Fintype.card G : ℝ) else 0 := fun x ↦ by
        dsimp only [avg, ind]; split_ifs <;> ring
      simp_rw [hterm]
      simp
    have h3 : ∑ x : G, avg x ^ 2 = 1 / (Fintype.card G : ℝ) := by
      dsimp only [avg]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
    rw [h1, h2, h3]
    have hinv_pos : 0 ≤ 1 / (Fintype.card G : ℝ) := by positivity
    have h21 : 2 / (Fintype.card G : ℝ) = 2 * (1 / (Fintype.card G : ℝ)) := by ring
    linarith
  have hc_nn : 0 ≤ c_gap := by
    dsimp only [c_gap]
    rw [Finset.le_inf'_iff]
    intro i _
    have := hgap_nn i
    positivity
  have hiter_sub : ∀ m : ℕ, ∀ x : G,
      (lazyCayleyAvg S)^[m] f x =
        (lazyCayleyAvg S)^[m] ind x - 1 / (Fintype.card G : ℝ) := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfun : (lazyCayleyAvg S)^[m] f =
          fun y ↦ (lazyCayleyAvg S)^[m] ind y - 1 / (Fintype.card G : ℝ) := funext ih
      rw [hfun, lazyCayleyAvg_sub, lazyCayleyAvg_const S hS_ne]
  by_cases hcard1 : Fintype.card G = 1
  · have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    have hind_const : ind = fun _ ↦ (1 : ℝ) := by
      ext x
      simp [ind, Subsingleton.elim x g₀]
    have hiter1 : ∀ m : ℕ, ∀ x : G, (lazyCayleyAvg S)^[m] (fun _ ↦ (1 : ℝ)) x = 1 := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply', funext ih, lazyCayleyAvg_const S hS_ne]
    change |(lazyCayleyAvg S)^[n] ind g - 1 / (Fintype.card G : ℝ)| ≤ _
    rw [hind_const, hiter1 n g, hcard1]
    simp only [Nat.cast_one, div_one, sub_self, abs_zero]
    exact pow_nonneg (Real.sqrt_nonneg _) n
  · have hcard2 : 2 ≤ Fintype.card G := by
      have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨g₀⟩
      omega
    have hfg₀_ne : f g₀ ≠ 0 := by
      dsimp only [f, ind, avg]
      simp only [↓reduceIte]
      have hgt1 : (1 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast hcard2
      intro h0
      have h1 : (1 : ℝ) / (Fintype.card G : ℝ) = 1 := by linarith
      rw [div_eq_one_iff_eq (by positivity)] at h1
      linarith
    have hf_l2_pos : 0 < ∑ x : G, f x ^ 2 :=
      Finset.sum_pos' (fun x _ ↦ sq_nonneg (f x))
        ⟨g₀, Finset.mem_univ g₀, sq_pos_of_ne_zero hfg₀_ne⟩
    have hstep : ∀ φ : G → ℝ, (∑ x : G, φ x = 0) →
        ∑ x : G, (lazyCayleyAvg S φ x) ^ 2 ≤ (1 - c_gap / 2) * ∑ x : G, φ x ^ 2 := by
      intro φ hφ0
      exact lazyCayleyAvg_l2_contraction S hS_ne φ
        (lemma_A_2_transference S hS_ne k H hgen gap hgap_nn hgap φ hφ0)
    have h1c_nn : 0 ≤ 1 - c_gap / 2 := by
      have hl := hstep f hf0
      have hnn : 0 ≤ ∑ x : G, (lazyCayleyAvg S f x) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    have hdecay : ∀ m : ℕ, ∑ x : G, ((lazyCayleyAvg S)^[m] f x) ^ 2 ≤
        (1 - c_gap / 2) ^ m * ∑ x : G, f x ^ 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hsum0 : ∑ x : G, (lazyCayleyAvg S)^[m] f x = 0 := by
          clear ih
          induction m with
          | zero => exact hf0
          | succ m ihm =>
            rw [Function.iterate_succ']
            change ∑ x : G, lazyCayleyAvg S ((lazyCayleyAvg S)^[m] f) x = 0
            rw [lazyCayleyAvg_sum_eq S hS_ne, ihm]
        rw [Function.iterate_succ_apply']
        calc ∑ x : G, (lazyCayleyAvg S ((lazyCayleyAvg S)^[m] f) x) ^ 2
            ≤ (1 - c_gap / 2) * ∑ x : G, ((lazyCayleyAvg S)^[m] f x) ^ 2 :=
              hstep _ hsum0
          _ ≤ (1 - c_gap / 2) * ((1 - c_gap / 2) ^ m * ∑ x : G, f x ^ 2) :=
              mul_le_mul_of_nonneg_left ih h1c_nn
          _ = (1 - c_gap / 2) ^ (m + 1) * ∑ x : G, f x ^ 2 := by ring
    have hpt_sq : ((lazyCayleyAvg S)^[n] f g) ^ 2 ≤ (Real.sqrt (1 - c_gap / 2) ^ n) ^ 2 := by
      have h1 : ((lazyCayleyAvg S)^[n] f g) ^ 2 ≤ ∑ x : G, ((lazyCayleyAvg S)^[n] f x) ^ 2 :=
        Finset.single_le_sum (fun x _ ↦ sq_nonneg _) (Finset.mem_univ g)
      have h2 : (1 - c_gap / 2) ^ n * ∑ x : G, f x ^ 2 ≤ (1 - c_gap / 2) ^ n * 1 :=
        mul_le_mul_of_nonneg_left hf_l2 (pow_nonneg h1c_nn n)
      have h3 : (Real.sqrt (1 - c_gap / 2) ^ n) ^ 2 = (1 - c_gap / 2) ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt h1c_nn]
      linarith [hdecay n]
    rw [← hiter_sub n g]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hpt_sq (pow_nonneg (Real.sqrt_nonneg _) n))

end Papers.arxiv_1205_4416
