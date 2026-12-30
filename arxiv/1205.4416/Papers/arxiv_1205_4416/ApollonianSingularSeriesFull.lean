/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianSingularSeriesEven
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Full-Modulus Truncated Singular Series (`1 ≤ q < Q₀`, Even & Odd)

Combines `ApollonianSingularSeriesOdd` (all odd moduli) and `ApollonianSingularSeriesEven`
(universal CRT splitting, `apollonianLocalDensityFull`, and 2-adic vanishing for `k ≥ 12`)
to establish the **unconditional full-modulus truncated singular-series lower bound** over
**all** moduli `1 ≤ q < Q₀` (even and odd):
- `sum_ramanujanSum_pow_two`: exact telescoping orthogonality for powers of `2`,
- `sum_apollonianLocalDensityFull_pow_two_eq_count` &
  `sum_apollonianLocalDensityFull_pow_two_ge`: exact count and positive lower bound for
  `∑_{a = 0}^{11} apollonianLocalDensityFull v₀ i n (2 ^ a)` whenever `n` is locally
  represented modulo `2 ^ 11`,
- `apollonian_singularSeries_full_decomp`: exact decomposition of
  `∑_{1 ≤ q < Q₀} apollonianLocalDensityFull v₀ i n q` into 12 shifted odd-modulus sums,
- `apollonian_singularSeries_odd_diff_bound`: Rankin-trick bound on
  `‖S_odd(Q₂) - S_odd(Q₁)‖ ≤ K * n^ε / √Q₁`, and
- `apollonian_singularSeries_full_lower`: unconditional lower bound
  `c_S * n ^ (-ε) ≤ Re(∑_{1 ≤ q < Q₀} apollonianLocalDensityFull v₀ i n q)` whenever
  `n` is locally represented modulo `3` and modulo `2 ^ 11` and `C_Q * n ^ (4 * ε) ≤ Q₀`.
-/

public section

namespace Papers.arxiv_1205_4416

open Finset

/-! ### 1. Exact 2-Adic Orthogonality and Positivity -/

/-- Exact telescoping orthogonality for Ramanujan sums at powers of `2`:
`∑_{a = 0}^{K} ramanujanSum (2 ^ a) m = if 2 ^ K ∣ m then 2 ^ K else 0`. -/
theorem sum_ramanujanSum_pow_two (K : ℕ) (m : ℤ) :
    ∑ a ∈ Finset.range (K + 1), ramanujanSum (2 ^ a) m =
      if ((2 ^ K : ℕ) : ℤ) ∣ m then ((2 ^ K : ℕ) : ℂ) else 0 := by
  induction K with
  | zero =>
    simp [ramanujanSum_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpp := ramanujanSum_prime_pow Nat.prime_two (k := k + 1) (by omega) m
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at hpp
    rw [hpp]
    by_cases h1 : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ m
    · have h0 : ((2 ^ k : ℕ) : ℤ) ∣ m :=
        dvd_trans (by exact_mod_cast pow_dvd_pow 2 (Nat.le_succ k)) h1
      simp only [h0, h1, ↓reduceIte]; ring
    · by_cases h0 : ((2 ^ k : ℕ) : ℤ) ∣ m
      · simp only [h0, h1, ↓reduceIte]; ring
      · simp only [h0, h1, ↓reduceIte]; ring

theorem apollonianLocalDensityFull_im_eq_zero (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    (q : ℕ) [Fintype (varjuGammaBar (4 * q))] :
    (apollonianLocalDensityFull v₀ i n q).im = 0 := by
  dsimp only [apollonianLocalDensityFull, localModularDensity]
  simp only [Complex.mul_im, one_div, Complex.inv_im, Complex.natCast_im,
    neg_zero, zero_div, zero_mul, add_zero, Complex.im_sum]
  rw [Finset.sum_eq_zero (fun g _ ↦ ramanujanSum_isReal q _), mul_zero]

theorem apollonianLocalDensityFull_norm_le (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    (q : ℕ) [Fintype (varjuGammaBar (4 * q))] :
    ‖apollonianLocalDensityFull v₀ i n q‖ ≤ (q : ℝ) := by
  dsimp only [apollonianLocalDensityFull, localModularDensity]
  have hcard_pos : (0 : ℝ) < (Fintype.card (varjuGammaBar (4 * q)) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, Finset.card_univ]
  have hsum : ‖∑ g : varjuGammaBar (4 * q),
      ramanujanSum q (apollonianSpinPhaseFull v₀ i q g - n)‖ ≤
      (Fintype.card (varjuGammaBar (4 * q)) : ℝ) * (q : ℝ) := by
    calc ‖∑ g : varjuGammaBar (4 * q), ramanujanSum q (apollonianSpinPhaseFull v₀ i q g - n)‖
        ≤ ∑ g : varjuGammaBar (4 * q),
            ‖ramanujanSum q (apollonianSpinPhaseFull v₀ i q g - n)‖ := norm_sum_le _ _
      _ ≤ ∑ _g : varjuGammaBar (4 * q), (q : ℝ) :=
            Finset.sum_le_sum fun g _ ↦
              (ramanujanSum_norm_le q _).trans (by exact_mod_cast Nat.totient_le q)
      _ = (Fintype.card (varjuGammaBar (4 * q)) : ℝ) * (q : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (Fintype.card (varjuGammaBar (4 * q)) : ℝ)⁻¹ *
        ‖∑ g : varjuGammaBar (4 * q), ramanujanSum q (apollonianSpinPhaseFull v₀ i q g - n)‖
      ≤ (Fintype.card (varjuGammaBar (4 * q)) : ℝ)⁻¹ *
          ((Fintype.card (varjuGammaBar (4 * q)) : ℝ) * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (q : ℝ) := by field_simp [hcard_pos.ne']

/-- Average invariance along any surjective group homomorphism `φ : G →* H` between finite groups:
`(1 / |G|) ∑ g : G, f (φ g) = (1 / |H|) ∑ h : H, f h`. -/
private lemma avg_comp_surjective_hom {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H]
    (φ : G →* H) (hsurj : Function.Surjective φ) (f : H → ℂ) :
    (1 / (Fintype.card G : ℂ)) * ∑ g : G, f (φ g) =
      (1 / (Fintype.card H : ℂ)) * ∑ h : H, f h := by
  classical
  have hfib_card : ∀ h : H, (Finset.univ.filter (fun g : G ↦ φ g = h)).card =
      (Finset.univ.filter (fun g : G ↦ φ g = 1)).card := by
    intro h
    obtain ⟨g₀, rfl⟩ := hsurj h
    refine Finset.card_bij (fun g _ ↦ g₀⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [map_mul, map_inv, hg, inv_mul_cancel]
    · intro g₁ _ g₂ _ heq
      exact mul_left_cancel heq
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨g₀ * g, ?_, inv_mul_cancel_left g₀ g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hg, mul_one]
  set Kcard : ℕ := (Finset.univ.filter (fun g : G ↦ φ g = 1)).card
  have hGcard : Fintype.card G = Fintype.card H * Kcard := by
    calc Fintype.card G = (Finset.univ : Finset G).card := rfl
      _ = ∑ h : H, (Finset.univ.filter (fun g : G ↦ φ g = h)).card :=
          Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
      _ = ∑ _h : H, Kcard := Finset.sum_congr rfl fun h _ ↦ hfib_card h
      _ = Fintype.card H * Kcard := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsum : ∑ g : G, f (φ g) = (Kcard : ℂ) * ∑ h : H, f h := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    calc ∑ h : H, ∑ g ∈ Finset.univ.filter (fun g : G ↦ φ g = h), f (φ g)
        = ∑ h : H, ∑ _g ∈ Finset.univ.filter (fun g : G ↦ φ g = h), f h := by
          refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun g hg ↦ ?_
          rw [(Finset.mem_filter.mp hg).2]
      _ = ∑ h : H, (Kcard : ℂ) * f h := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [Finset.sum_const, hfib_card h, nsmul_eq_mul]
      _ = (Kcard : ℂ) * ∑ h : H, f h := (Finset.mul_sum _ _ _).symm
  have hKpos : (Kcard : ℂ) ≠ 0 := by
    have h1 : 1 ∈ Finset.univ.filter (fun g : G ↦ φ g = 1) := by simp
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, h1⟩).ne'
  rw [hsum, hGcard, Nat.cast_mul]
  field_simp [hKpos]

private lemma sl2GaussianMod_reduce_full {d q : ℕ} (hd : d ∣ q)
    (g : Matrix.SpecialLinearGroup (Fin 2) GaussianInt) :
    sl2ZiReduce hd (sl2GaussianMod q g) = sl2GaussianMod d g := by
  ext r c
  · simp only [sl2ZiReduce, ziModReduce, sl2GaussianMod, gaussianToZiMod,
      Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, map_intCast]
  · simp only [sl2ZiReduce, ziModReduce, sl2GaussianMod, gaussianToZiMod,
      Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, map_intCast]

/-- Exact local count formula for the sum of 2-adic Apollonian densities up to `2 ^ K`:
$$\sum_{a = 0}^{K} \mathrm{apollonianLocalDensityFull}(v_0, i, n, 2^a) =
  \frac{2^K \cdot \#\{g \in \bar\Gamma(4 \cdot 2^K) : 2^K \mid \mathrm{phase}(g) - n\}}
       {|\bar\Gamma(4 \cdot 2^K)|}.$$ -/
theorem sum_apollonianLocalDensityFull_pow_two_eq_count (K : ℕ)
    (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    [instK : Fintype (varjuGammaBar (4 * 2 ^ K))] :
    ∑ a ∈ Finset.range (K + 1),
      apollonianLocalDensityFull0 v₀ i n (2 ^ a) =
      ((2 ^ K : ℕ) : ℂ) *
        (((Finset.univ : Finset (varjuGammaBar (4 * 2 ^ K))).filter
          (fun g ↦ ((2 ^ K : ℕ) : ℤ) ∣
            apollonianSpinPhaseFull v₀ i (2 ^ K) g - n)).card : ℂ) /
        (@Fintype.card (varjuGammaBar (4 * 2 ^ K)) instK : ℂ) := by
  classical
  have hterm : ∀ a ∈ Finset.range (K + 1),
      apollonianLocalDensityFull0 v₀ i n (2 ^ a) =
        (1 / (Fintype.card (varjuGammaBar (4 * 2 ^ K)) : ℂ)) *
          ∑ g : varjuGammaBar (4 * 2 ^ K),
            ramanujanSum (2 ^ a) (apollonianSpinPhaseFull v₀ i (2 ^ K) g - n) := by
    intro a ha
    have haK : a ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h2a_ne : 2 ^ a ≠ 0 := pow_ne_zero a (by norm_num)
    have : NeZero (4 * 2 ^ a) := ⟨by positivity⟩
    have : Finite (varjuGammaBar (4 * 2 ^ a)) := finite_varjuGammaBar_of_neZero (4 * 2 ^ a)
    let : Fintype (varjuGammaBar (4 * 2 ^ a)) := Fintype.ofFinite _
    rw [apollonianLocalDensityFull0_eq v₀ i n h2a_ne]
    have hdvd : 4 * 2 ^ a ∣ 4 * 2 ^ K := mul_dvd_mul_left 4 (pow_dvd_pow 2 haK)
    let φ : varjuGammaBar (4 * 2 ^ K) →* varjuGammaBar (4 * 2 ^ a) :=
      { toFun := fun g ↦ ⟨sl2ZiReduce hdvd g.val, sl2ZiReduce_mem_varjuGammaBar hdvd g.property⟩
        map_one' := Subtype.ext (map_one (sl2ZiReduce hdvd))
        map_mul' := fun x y ↦ Subtype.ext (map_mul (sl2ZiReduce hdvd) x.val y.val) }
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨x, hx_mem, hx_eq⟩ := exists_lift_varjuGammaBar hdvd y.property
      exact ⟨⟨x, hx_mem⟩, Subtype.ext hx_eq⟩
    dsimp only [apollonianLocalDensityFull, localModularDensity]
    rw [Finset.card_univ, ← avg_comp_surjective_hom φ hsurj
      (fun h ↦ ramanujanSum (2 ^ a) (apollonianSpinPhaseFull v₀ i (2 ^ a) h - n))]
    refine congrArg ((1 / (Fintype.card (varjuGammaBar (4 * 2 ^ K)) : ℂ)) * ·) ?_
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    refine ramanujanSum_modEq (Nat.one_le_pow a 2 (by norm_num)) ?_
    let lift := (apollonianSpinMod_surjective (4 * 2 ^ K) g).choose
    have hlift : apollonianSpinMod (4 * 2 ^ K) lift = g :=
      (apollonianSpinMod_surjective (4 * 2 ^ K) g).choose_spec
    have hred : apollonianSpinMod (4 * 2 ^ a) lift = φ g := by
      apply Subtype.ext
      change sl2GaussianMod (4 * 2 ^ a) lift.val = sl2ZiReduce hdvd g.val
      rw [← congr_arg Subtype.val hlift]
      exact (sl2GaussianMod_reduce_full hdvd lift.val).symm
    have hc := apollonianSpinToSO_curv_modEq_phaseFull v₀ i (2 ^ a) lift
    rw [hred] at hc
    exact hc.symm.sub_right n
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ g : varjuGammaBar (4 * 2 ^ K),
      ∑ a ∈ Finset.range (K + 1),
        ramanujanSum (2 ^ a) (apollonianSpinPhaseFull v₀ i (2 ^ K) g - n) =
      if ((2 ^ K : ℕ) : ℤ) ∣ apollonianSpinPhaseFull v₀ i (2 ^ K) g - n then
        ((2 ^ K : ℕ) : ℂ)
      else 0 := fun g ↦ sum_ramanujanSum_pow_two K _
  simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hdiv : ∀ a b c : ℂ, 1 / c * (b * a) = a * b / c := fun _ _ _ ↦ by ring
  exact hdiv _ _ _

/-- Positive lower bound on the 2-adic Euler factor
`∑_{a = 0}^{11} (apollonianLocalDensityFull v₀ i n (2 ^ a)).re` whenever `n` is locally
represented modulo `2 ^ 11`. -/
theorem sum_apollonianLocalDensityFull_pow_two_ge
    (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    (hrep : ∃ g : varjuGammaBar (4 * 2 ^ 11),
      ((2 ^ 11 : ℕ) : ℤ) ∣ apollonianSpinPhaseFull v₀ i (2 ^ 11) g - n) :
    ((2 ^ 11 : ℕ) : ℝ) / (((4 * 2 ^ 11 : ℕ) ^ 8 : ℕ) : ℝ) ≤
      ∑ a ∈ Finset.range 12,
        (apollonianLocalDensityFull0 v₀ i n (2 ^ a)).re := by
  classical
  have : NeZero (4 * 2 ^ 11) := ⟨by norm_num⟩
  have : Finite (varjuGammaBar (4 * 2 ^ 11)) := finite_varjuGammaBar_of_neZero (4 * 2 ^ 11)
  let : Fintype (varjuGammaBar (4 * 2 ^ 11)) := Fintype.ofFinite _
  have heq := congr_arg Complex.re
    (sum_apollonianLocalDensityFull_pow_two_eq_count 11 v₀ i n)
  rw [Complex.re_sum] at heq
  rw [heq]
  have hrhs_re : (((2 ^ 11 : ℕ) : ℂ) *
      (((Finset.univ : Finset (varjuGammaBar (4 * 2 ^ 11))).filter
        (fun g ↦ ((2 ^ 11 : ℕ) : ℤ) ∣
          apollonianSpinPhaseFull v₀ i (2 ^ 11) g - n)).card : ℂ) /
      (Fintype.card (varjuGammaBar (4 * 2 ^ 11)) : ℂ)).re =
    ((2 ^ 11 : ℕ) : ℝ) *
      (((Finset.univ : Finset (varjuGammaBar (4 * 2 ^ 11))).filter
        (fun g ↦ ((2 ^ 11 : ℕ) : ℤ) ∣
          apollonianSpinPhaseFull v₀ i (2 ^ 11) g - n)).card : ℝ) /
      (Fintype.card (varjuGammaBar (4 * 2 ^ 11)) : ℝ) := by
    have hcast : (((2 ^ 11 : ℕ) : ℂ) *
        (((Finset.univ : Finset (varjuGammaBar (4 * 2 ^ 11))).filter
          (fun g ↦ ((2 ^ 11 : ℕ) : ℤ) ∣
            apollonianSpinPhaseFull v₀ i (2 ^ 11) g - n)).card : ℂ) /
        (Fintype.card (varjuGammaBar (4 * 2 ^ 11)) : ℂ)) =
      (((2 ^ 11 : ℕ) : ℝ) *
        (((Finset.univ : Finset (varjuGammaBar (4 * 2 ^ 11))).filter
          (fun g ↦ ((2 ^ 11 : ℕ) : ℤ) ∣
            apollonianSpinPhaseFull v₀ i (2 ^ 11) g - n)).card : ℝ) /
        (Fintype.card (varjuGammaBar (4 * 2 ^ 11)) : ℝ) : ℝ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  rw [hrhs_re]
  obtain ⟨g₀, hg₀⟩ := hrep
  have hcnt_ge1 : (1 : ℝ) ≤
      (((Finset.univ : Finset (varjuGammaBar (4 * 2 ^ 11))).filter
        (fun g ↦ ((2 ^ 11 : ℕ) : ℤ) ∣
          apollonianSpinPhaseFull v₀ i (2 ^ 11) g - n)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀⟩⟩
  have hcard_le : Fintype.card (varjuGammaBar (4 * 2 ^ 11)) ≤ (4 * 2 ^ 11) ^ 8 := by
    let emb : varjuGammaBar (4 * 2 ^ 11) →
        (Fin 2 → Fin 2 → ZMod (4 * 2 ^ 11) × ZMod (4 * 2 ^ 11)) :=
      fun g r c ↦ ((g.val.val r c).re, (g.val.val r c).im)
    have hemb : Function.Injective emb := by
      intro g₁ g₂ h
      apply Subtype.ext; apply Matrix.SpecialLinearGroup.ext; intro r c
      have hrc := congr_fun (congr_fun h r) c
      exact ZiMod.ext (congr_arg Prod.fst hrc) (congr_arg Prod.snd hrc)
    have hle := Fintype.card_le_of_injective emb hemb
    have hrhs : Fintype.card (Fin 2 → Fin 2 → ZMod (4 * 2 ^ 11) × ZMod (4 * 2 ^ 11)) =
        (4 * 2 ^ 11) ^ 8 := by
      simp [ZMod.card]
    omega
  have hcard_pos : (0 : ℝ) < (Fintype.card (varjuGammaBar (4 * 2 ^ 11)) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hcard_leR : (Fintype.card (varjuGammaBar (4 * 2 ^ 11)) : ℝ) ≤
      (((4 * 2 ^ 11 : ℕ) ^ 8 : ℕ) : ℝ) := by exact_mod_cast hcard_le
  calc ((2 ^ 11 : ℕ) : ℝ) / (((4 * 2 ^ 11 : ℕ) ^ 8 : ℕ) : ℝ)
      ≤ ((2 ^ 11 : ℕ) : ℝ) / (Fintype.card (varjuGammaBar (4 * 2 ^ 11)) : ℝ) := by
        gcongr
    _ = ((2 ^ 11 : ℕ) : ℝ) * 1 / (Fintype.card (varjuGammaBar (4 * 2 ^ 11)) : ℝ) := by ring
    _ ≤ ((2 ^ 11 : ℕ) : ℝ) *
        (((Finset.univ : Finset (varjuGammaBar (4 * 2 ^ 11))).filter
          (fun g ↦ ((2 ^ 11 : ℕ) : ℤ) ∣
            apollonianSpinPhaseFull v₀ i (2 ^ 11) g - n)).card : ℝ) /
        (Fintype.card (varjuGammaBar (4 * 2 ^ 11)) : ℝ) := by
        gcongr

/-! ### 2. Exact 2-Adic Decomposition of the Full Truncated Singular Series -/

/-- Unique factorization of `q ≥ 1` into `2 ^ a * q_odd` with `Odd q_odd`. -/
private lemma nat_pow_two_mul_odd (q : ℕ) (hq : 1 ≤ q) :
    ∃ a q_odd : ℕ, Odd q_odd ∧ q = 2 ^ a * q_odd := by
  have hq0 : q ≠ 0 := by omega
  let a := q.factorization 2
  have hdvd : 2 ^ a ∣ q := Nat.ordProj_dvd q 2
  refine ⟨a, q / 2 ^ a, ?_, (Nat.mul_div_cancel' hdvd).symm⟩
  rw [Nat.odd_iff]
  by_contra h
  have h2 : 2 ∣ q / 2 ^ a := Nat.dvd_of_mod_eq_zero (by omega)
  have hpow : 2 ^ (a + 1) ∣ q := by
    rcases h2 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc q = 2 ^ a * (q / 2 ^ a) := (Nat.mul_div_cancel' hdvd).symm
      _ = 2 ^ a * (2 * k) := by rw [hk]
      _ = 2 ^ (a + 1) * k := by rw [pow_succ]; ring
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq0).mp hpow
  omega

/-- Exact decomposition of `∑_{1 ≤ q < Q₀} apollonianLocalDensityFull v₀ i n q` into the 12
shifted odd-modulus sums (using 2-adic vanishing for all `a ≥ 12`). -/
theorem apollonian_singularSeries_full_decomp {Q₀ : ℕ}
    (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    (hdesc : descartesForm v₀ = 0)
    (hprim2 : ∃ j : Fin 4, ¬ (2 : ℤ) ∣ v₀ j) :
    ∑ q ∈ Finset.Ico 1 Q₀,
        apollonianLocalDensityFull0 v₀ i n q =
      ∑ a ∈ Finset.range 12,
        apollonianLocalDensityFull0 v₀ i n (2 ^ a) *
          ∑ q' ∈ (Finset.Ico 1 ((Q₀ + 2 ^ a - 1) / 2 ^ a)).filter Odd,
            apollonianLocalDensity0 v₀ i n q' := by
  classical
  let S_good := (Finset.Ico 1 Q₀).filter (fun q ↦ q.factorization 2 < 12)
  have hzero_bad : ∀ q ∈ Finset.Ico 1 Q₀, ¬ q.factorization 2 < 12 →
      apollonianLocalDensityFull0 v₀ i n q = 0 := by
    intro q hq hbad
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have hq0 : q ≠ 0 := by omega
    let a := q.factorization 2
    have ha12 : 12 ≤ a := by omega
    have hdvd : 2 ^ a ∣ q := Nat.ordProj_dvd q 2
    let q_odd := q / 2 ^ a
    have hq_eq : q = 2 ^ a * q_odd := (Nat.mul_div_cancel' hdvd).symm
    have hodd : Odd q_odd := by
      rw [Nat.odd_iff]
      by_contra h
      have h2 : 2 ∣ q_odd := Nat.dvd_of_mod_eq_zero (by omega)
      have hpow : 2 ^ (a + 1) ∣ q := by
        rcases h2 with ⟨k, hk⟩
        exact ⟨k, by rw [hq_eq, hk, pow_succ]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq0).mp hpow
      omega
    have hq_odd_pos : 1 ≤ q_odd := by
      rcases hodd with ⟨m, hm⟩; omega
    have hcop : Nat.Coprime (2 ^ a) q_odd :=
      (Nat.coprime_two_right.mpr hodd).symm.pow_left a
    have : NeZero (4 * (2 ^ a * q_odd)) := ⟨by rw [← hq_eq]; omega⟩
    have : NeZero (4 * 2 ^ a) := ⟨by positivity⟩
    have : NeZero q_odd := ⟨by omega⟩
    have : Finite (varjuGammaBar (4 * (2 ^ a * q_odd))) := finite_varjuGammaBar_of_neZero _
    have : Finite (varjuGammaBar (4 * 2 ^ a)) := finite_varjuGammaBar_of_neZero _
    have : Finite (varjuGammaBar q_odd) := finite_varjuGammaBar_of_neZero _
    let : Fintype (varjuGammaBar (4 * (2 ^ a * q_odd))) := Fintype.ofFinite _
    let : Fintype (varjuGammaBar (4 * 2 ^ a)) := Fintype.ofFinite _
    let : Fintype (varjuGammaBar q_odd) := Fintype.ofFinite _
    have hmul := apollonianLocalDensityFull_mul_odd v₀ i n
      (Nat.one_le_pow a 2 (by norm_num)) hq_odd_pos hodd hcop
    have hv := apollonianLocalDensityFull_pow_two_eq_zero ha12 v₀ hdesc hprim2 i n
    rw [hq_eq, apollonianLocalDensityFull0_eq v₀ i n (by rw [← hq_eq]; exact hq0), hmul, hv,
      zero_mul]
  have hfilt : ∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 v₀ i n q =
      ∑ q ∈ S_good, apollonianLocalDensityFull0 v₀ i n q := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 Q₀)
      (fun q ↦ q.factorization 2 < 12)]
    have h2 : ∑ q ∈ (Finset.Ico 1 Q₀).filter (fun q ↦ ¬ q.factorization 2 < 12),
        apollonianLocalDensityFull0 v₀ i n q = 0 :=
      Finset.sum_eq_zero fun q hq ↦ hzero_bad q (Finset.mem_filter.mp hq).1
        (Finset.mem_filter.mp hq).2
    rw [h2, add_zero]
  rw [hfilt]
  -- Partition S_good by a = q.factorization 2 ∈ Finset.range 12
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : ℕ ↦ q.factorization 2)
    (t := Finset.range 12) (fun q hq ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hq).2)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun q _ ↦ q / 2 ^ a) ?_ ?_ ?_ ?_
  · intro q hq
    have hq1 := (Finset.mem_filter.mp hq).1
    have hqa : q.factorization 2 = a := (Finset.mem_filter.mp hq).2
    have hq_ico := (Finset.mem_filter.mp hq1).1
    have hq_ge1 : 1 ≤ q := (Finset.mem_Ico.mp hq_ico).1
    have hq_lt : q < Q₀ := (Finset.mem_Ico.mp hq_ico).2
    have hq0 : q ≠ 0 := by omega
    have hdvd : 2 ^ a ∣ q := hqa ▸ Nat.ordProj_dvd q 2
    have hmul : 2 ^ a * (q / 2 ^ a) = q := Nat.mul_div_cancel' hdvd
    have h2a_pos : 0 < 2 ^ a := by positivity
    have hodd : Odd (q / 2 ^ a) := by
      rw [Nat.odd_iff]
      by_contra h
      have h2 : 2 ∣ q / 2 ^ a := Nat.dvd_of_mod_eq_zero (by omega)
      have hpow : 2 ^ (a + 1) ∣ q := by
        rcases h2 with ⟨k, hk⟩
        exact ⟨k, by rw [← hmul, hk, pow_succ]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq0).mp hpow
      omega
    have hge1 : 1 ≤ q / 2 ^ a := by rcases hodd with ⟨m, hm⟩; omega
    have hlt : q / 2 ^ a < (Q₀ + 2 ^ a - 1) / 2 ^ a := by
      have h1 : (q / 2 ^ a) * 2 ^ a = q := by rw [mul_comm, hmul]
      have h2 : (q / 2 ^ a + 1) * 2 ^ a = q + 2 ^ a := by rw [add_mul, one_mul, h1]
      have hle : (q / 2 ^ a + 1) * 2 ^ a ≤ Q₀ + 2 ^ a - 1 := by omega
      exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le h2a_pos).mpr hle)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge1, hlt⟩, hodd⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    have ha₁ : q₁.factorization 2 = a := (Finset.mem_filter.mp hq₁).2
    have ha₂ : q₂.factorization 2 = a := (Finset.mem_filter.mp hq₂).2
    have hd₁ : 2 ^ a ∣ q₁ := ha₁ ▸ Nat.ordProj_dvd q₁ 2
    have hd₂ : 2 ^ a ∣ q₂ := ha₂ ▸ Nat.ordProj_dvd q₂ 2
    rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq]
  · intro q' hq'
    have hq'_ico := (Finset.mem_filter.mp hq').1
    have hodd : Odd q' := (Finset.mem_filter.mp hq').2
    have hq'_ge1 : 1 ≤ q' := (Finset.mem_Ico.mp hq'_ico).1
    have hq'_lt : q' < (Q₀ + 2 ^ a - 1) / 2 ^ a := (Finset.mem_Ico.mp hq'_ico).2
    have h2a_pos : 0 < 2 ^ a := by positivity
    have hprod_lt : 2 ^ a * q' < Q₀ := by
      have hle : q' + 1 ≤ (Q₀ + 2 ^ a - 1) / 2 ^ a := hq'_lt
      have hmul_le : (q' + 1) * 2 ^ a ≤ Q₀ + 2 ^ a - 1 :=
        (Nat.le_div_iff_mul_le h2a_pos).mp hle
      have : (q' + 1) * 2 ^ a = 2 ^ a * q' + 2 ^ a := by ring
      omega
    have hfac : (2 ^ a * q').factorization 2 = a := by
      rw [Nat.factorization_mul (by positivity) (by omega), add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      have h0 : q'.factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro h2
        rcases hodd with ⟨m, hm⟩; omega
      omega
    refine ⟨2 ^ a * q', ?_, Nat.mul_div_cancel_left q' h2a_pos⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨Nat.mul_pos h2a_pos hq'_ge1, hprod_lt⟩, ?_⟩, hfac⟩
    rw [hfac]
    exact Finset.mem_range.mp ha
  · intro q hq
    have hqa : q.factorization 2 = a := (Finset.mem_filter.mp hq).2
    have hq_ico := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hq_ge1 : 1 ≤ q := (Finset.mem_Ico.mp hq_ico).1
    have hq0 : q ≠ 0 := by omega
    have hdvd : 2 ^ a ∣ q := hqa ▸ Nat.ordProj_dvd q 2
    have hq_eq : q = 2 ^ a * (q / 2 ^ a) := (Nat.mul_div_cancel' hdvd).symm
    have hodd : Odd (q / 2 ^ a) := by
      rw [Nat.odd_iff]
      by_contra h
      have h2 : 2 ∣ q / 2 ^ a := Nat.dvd_of_mod_eq_zero (by omega)
      have hpow : 2 ^ (a + 1) ∣ q := by
        rcases h2 with ⟨k, hk⟩
        exact ⟨k, by rw [hq_eq, hk, pow_succ]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq0).mp hpow
      omega
    have hq'_pos : 1 ≤ q / 2 ^ a := by rcases hodd with ⟨m, hm⟩; omega
    have hcop : Nat.Coprime (2 ^ a) (q / 2 ^ a) :=
      (Nat.coprime_two_right.mpr hodd).symm.pow_left a
    have : NeZero (4 * (2 ^ a * (q / 2 ^ a))) := ⟨by rw [← hq_eq]; omega⟩
    have : NeZero (4 * 2 ^ a) := ⟨by positivity⟩
    have : NeZero (q / 2 ^ a) := ⟨by omega⟩
    have : Finite (varjuGammaBar (4 * (2 ^ a * (q / 2 ^ a)))) := finite_varjuGammaBar_of_neZero _
    have : Finite (varjuGammaBar (4 * 2 ^ a)) := finite_varjuGammaBar_of_neZero _
    have : Finite (varjuGammaBar (q / 2 ^ a)) := finite_varjuGammaBar_of_neZero _
    let : Fintype (varjuGammaBar (4 * (2 ^ a * (q / 2 ^ a)))) := Fintype.ofFinite _
    let : Fintype (varjuGammaBar (4 * 2 ^ a)) := Fintype.ofFinite _
    let : Fintype (varjuGammaBar (q / 2 ^ a)) := Fintype.ofFinite _
    have hmul := apollonianLocalDensityFull_mul_odd v₀ i n
      (Nat.one_le_pow a 2 (by norm_num)) hq'_pos hodd hcop
    conv_lhs => rw [hq_eq]
    rw [apollonianLocalDensityFull0_eq v₀ i n (by rw [← hq_eq]; exact hq0),
      apollonianLocalDensityFull0_eq v₀ i n (pow_ne_zero a (by norm_num)),
      apollonianLocalDensity0_eq v₀ i n (by omega), hmul]

/-! ### 3. Rankin-Trick Difference Bound for Odd-Modulus Truncated Sums -/

private lemma prod_one_add_le_exp_sum_full {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∏ x ∈ s, (1 + f x) ≤ Real.exp (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h1 : 1 + f a ≤ Real.exp (f a) := by linarith [Real.add_one_le_exp (f a)]
    have h2 : ∏ x ∈ s, (1 + f x) ≤ Real.exp (∑ x ∈ s, f x) :=
      ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul h1 h2
      (Finset.prod_nonneg fun x hx ↦ by linarith [hf x (Finset.mem_insert_of_mem hx)])
      (Real.exp_nonneg _)

/-- Rankin-trick bound on the difference of two coprime-to-6 truncated sums:
for `1 ≤ Q₁ ≤ Q₂`,
`‖S_6(Q₂) - S_6(Q₁)‖ ≤ C_half * Real.exp 4 * n ^ ε / √Q₁`. -/
theorem apollonian_coprime_six_diff_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ K_6 : ℝ, 0 < K_6 ∧
      ∀ (n Q₁ Q₂ : ℕ) (v₀ : Fin 4 → ℤ) (i : Fin 4),
        1 ≤ n → 1 ≤ Q₁ → Q₁ ≤ Q₂ →
        descartesForm v₀ = 0 →
        (∀ p, Nat.Prime p → 5 ≤ p → p < Q₂ → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) →
        ‖(∑ q ∈ (Finset.Ico 1 Q₂).filter (fun q ↦ Nat.Coprime q 6),
            apollonianLocalDensity0 v₀ i (n : ℤ) q) -
          (∑ q ∈ (Finset.Ico 1 Q₁).filter (fun q ↦ Nat.Coprime q 6),
            apollonianLocalDensity0 v₀ i (n : ℤ) q)‖ ≤
          K_6 * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ) := by
  obtain ⟨C_half, hC_half_pos, hhalf⟩ := prod_one_add_inv_sqrt_le_rpow ε hε
  refine ⟨C_half * Real.exp 4, by positivity, fun n Q₁ Q₂ v₀ i hn hQ₁ hQ₁₂ hdesc hprim ↦ ?_⟩
  classical
  let A₁ := (Finset.Ico 1 Q₁).filter (fun q ↦ Nat.Coprime q 6)
  let A₂ := (Finset.Ico 1 Q₂).filter (fun q ↦ Nat.Coprime q 6)
  have hsub : A₁ ⊆ A₂ := by
    intro q hq
    simp only [A₁, A₂, Finset.mem_filter, Finset.mem_Ico] at hq ⊢
    exact ⟨⟨hq.1.1, lt_of_lt_of_le hq.1.2 hQ₁₂⟩, hq.2⟩
  have hsdiff : (∑ q ∈ A₂, apollonianLocalDensity0 v₀ i (n : ℤ) q) -
      (∑ q ∈ A₁, apollonianLocalDensity0 v₀ i (n : ℤ) q) =
      ∑ q ∈ A₂ \ A₁, apollonianLocalDensity0 v₀ i (n : ℤ) q := by
    rw [← Finset.sum_sdiff hsub]; ring
  rw [hsdiff]
  let P := (Finset.Ico 5 Q₂).filter Nat.Prime
  have hsqrtQ₁_pos : 0 < Real.sqrt (Q₁ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hQ₁)
  -- Bound each nonzero term in A₂ \ A₁ by √q / √Q₁ * ‖λ(q)‖ and inject into P.powerset
  let T := (A₂ \ A₁).filter Squarefree
  have hnorm_filt : ‖∑ q ∈ A₂ \ A₁, apollonianLocalDensity0 v₀ i (n : ℤ) q‖ ≤
      ∑ q ∈ T, ‖apollonianLocalDensity0 v₀ i (n : ℤ) q‖ := by
    calc ‖∑ q ∈ A₂ \ A₁, apollonianLocalDensity0 v₀ i (n : ℤ) q‖
        ≤ ∑ q ∈ A₂ \ A₁, ‖apollonianLocalDensity0 v₀ i (n : ℤ) q‖ := norm_sum_le _ _
      _ = ∑ q ∈ T, ‖apollonianLocalDensity0 v₀ i (n : ℤ) q‖ := by
          rw [← Finset.sum_filter_add_sum_filter_not (A₂ \ A₁) Squarefree]
          have h0 : ∑ q ∈ (A₂ \ A₁).filter (fun q ↦ ¬ Squarefree q),
              ‖apollonianLocalDensity0 v₀ i (n : ℤ) q‖ = 0 := by
            refine Finset.sum_eq_zero fun q hq ↦ ?_
            have hq_mem := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
            have hq_ico := (Finset.mem_filter.mp hq_mem).1
            have hq_cop := (Finset.mem_filter.mp hq_mem).2
            have hq_nsf := (Finset.mem_filter.mp hq).2
            rw [apollonianLocalDensity_eq_zero_of_not_squarefree (Finset.mem_Ico.mp hq_ico).1
              hq_cop hq_nsf v₀ hdesc (fun p hp hpd ↦ hprim p hp (by
                have hp2 : p ≠ 2 := fun h ↦ by
                  subst h
                  exact absurd (Nat.dvd_gcd hpd (by norm_num : 2 ∣ 6)) (by rw [hq_cop]; decide)
                have hp3 : p ≠ 3 := fun h ↦ by
                  subst h
                  exact absurd (Nat.dvd_gcd hpd (by norm_num : 3 ∣ 6)) (by rw [hq_cop]; decide)
                have hp2' := hp.two_le
                have hp4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hp (by decide)
                omega)
                (lt_of_le_of_lt (Nat.le_of_dvd (by have := (Finset.mem_Ico.mp hq_ico).1; omega) hpd)
                  (Finset.mem_Ico.mp hq_ico).2)) i (n : ℤ), norm_zero]
          rw [h0, add_zero]
  have hrankin : ∑ q ∈ T, ‖apollonianLocalDensity0 v₀ i (n : ℤ) q‖ ≤
      (∑ q ∈ T, Real.sqrt (q : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) q‖) /
        Real.sqrt (Q₁ : ℝ) := by
    rw [le_div_iff₀ hsqrtQ₁_pos, Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq_sdiff := (Finset.mem_filter.mp hq).1
    have hq_ge : Q₁ ≤ q := by
      have h1 := (Finset.mem_sdiff.mp hq_sdiff).1
      have h2 := (Finset.mem_sdiff.mp hq_sdiff).2
      simp only [A₁, A₂, Finset.mem_filter, Finset.mem_Ico] at h1 h2
      by_contra hlt
      exact h2 ⟨⟨h1.1.1, by omega⟩, h1.2⟩
    have hsq_le : Real.sqrt (Q₁ : ℝ) ≤ Real.sqrt (q : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hq_ge)
    calc ‖apollonianLocalDensity0 v₀ i (n : ℤ) q‖ * Real.sqrt (Q₁ : ℝ)
        ≤ ‖apollonianLocalDensity0 v₀ i (n : ℤ) q‖ * Real.sqrt (q : ℝ) :=
          mul_le_mul_of_nonneg_left hsq_le (norm_nonneg _)
      _ = Real.sqrt (q : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) q‖ := mul_comm _ _
  -- Map each squarefree q ∈ T to its prime factor Finset S ⊆ P
  let w : ℕ → ℝ := fun p ↦ Real.sqrt (p : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) p‖
  have hw_nn : ∀ p, 0 ≤ w p := fun p ↦ by positivity
  have hsum_pow : ∑ q ∈ T, Real.sqrt (q : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) q‖ ≤
      ∑ S ∈ P.powerset, ∏ p ∈ S, w p := by
    have hinj : ∀ q ∈ T,
        q.primeFactors ∈ P.powerset ∧
        Real.sqrt (q : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) q‖ =
          ∏ p ∈ q.primeFactors, w p := by
      intro q hq
      have hq_sf : Squarefree q := (Finset.mem_filter.mp hq).2
      have hq_mem := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
      have hq_ico := (Finset.mem_filter.mp hq_mem).1
      have hq_cop : Nat.Coprime q 6 := (Finset.mem_filter.mp hq_mem).2
      have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq_ico).1
      have hq_lt : q < Q₂ := (Finset.mem_Ico.mp hq_ico).2
      have hsubP : q.primeFactors ⊆ P := by
        intro p hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        have hp_lt : p < Q₂ := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hp_dvd) hq_lt
        have hp5 : 5 ≤ p := by
          have hp2 : p ≠ 2 := fun h ↦ by
            subst h
            exact absurd (Nat.dvd_gcd hp_dvd (by norm_num : 2 ∣ 6)) (by rw [hq_cop]; decide)
          have hp3 : p ≠ 3 := fun h ↦ by
            subst h
            exact absurd (Nat.dvd_gcd hp_dvd (by norm_num : 3 ∣ 6)) (by rw [hq_cop]; decide)
          have hp2' := hp_pr.two_le
          have hp4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hp_pr (by decide)
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp5, hp_lt⟩, hp_pr⟩
      have hprod_eq : ∏ p ∈ q.primeFactors, p = q := Nat.prod_primeFactors_of_squarefree hq_sf
      have hlam_eq : apollonianLocalDensity0 v₀ i (n : ℤ) q =
          ∏ p ∈ q.primeFactors, apollonianLocalDensity0 v₀ i (n : ℤ) p := by
        have hmul_prod : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p) →
            apollonianLocalDensity0 v₀ i (n : ℤ) (∏ p ∈ S, p) =
              ∏ p ∈ S, apollonianLocalDensity0 v₀ i (n : ℤ) p := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro _
            rw [Finset.prod_empty, Finset.prod_empty]
            have : Finite (varjuGammaBar 1) := finite_varjuGammaBar_of_neZero 1
            let : Fintype (varjuGammaBar 1) := Fintype.ofFinite _
            rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) one_ne_zero]
            exact apollonianLocalDensity_one v₀ i (n : ℤ) _
          | @insert p S hpS ih =>
            intro hS
            rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
            have hp_pr : Nat.Prime p := (hS p (Finset.mem_insert_self p S)).1
            have hp5 : 5 ≤ p := (hS p (Finset.mem_insert_self p S)).2
            have hp_cop6 : Nat.Coprime p 6 :=
              hp_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
                have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hd
                have h6 : p ≠ 6 := fun h ↦ by subst h; exact absurd hp_pr (by decide)
                have h5 : p ≠ 5 := fun h ↦ by subst h; exact absurd hd (by decide)
                omega
            have hS_cop6 : Nat.Coprime (∏ r ∈ S, r) 6 := by
              refine Nat.Coprime.prod_left fun r hr ↦ ?_
              have hr_pr := (hS r (Finset.mem_insert_of_mem hr)).1
              have hr5 := (hS r (Finset.mem_insert_of_mem hr)).2
              exact hr_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
                have hle : r ≤ 6 := Nat.le_of_dvd (by norm_num) hd
                have h6 : r ≠ 6 := fun h ↦ by subst h; exact absurd hr_pr (by decide)
                have h5 : r ≠ 5 := fun h ↦ by subst h; exact absurd hd (by decide)
                omega
            have hcop_pS : Nat.Coprime p (∏ r ∈ S, r) := by
              refine Nat.Coprime.prod_right fun r hr ↦ ?_
              have hr_pr := (hS r (Finset.mem_insert_of_mem hr)).1
              exact (Nat.coprime_primes hp_pr hr_pr).mpr (fun h ↦ hpS (h ▸ hr))
            have hS_pos : 1 ≤ ∏ r ∈ S, r :=
              Finset.one_le_prod fun r hr ↦ (hS r (Finset.mem_insert_of_mem hr)).1.pos
            have hp_pos : 1 ≤ p := hp_pr.pos
            have : NeZero p := ⟨hp_pr.ne_zero⟩
            have : NeZero (∏ r ∈ S, r) := ⟨by omega⟩
            have : NeZero (p * ∏ r ∈ S, r) := ⟨by have := Nat.mul_pos hp_pos hS_pos; omega⟩
            have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
            have : Finite (varjuGammaBar (∏ r ∈ S, r)) := finite_varjuGammaBar_of_neZero _
            have : Finite (varjuGammaBar (p * ∏ r ∈ S, r)) := finite_varjuGammaBar_of_neZero _
            let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
            let : Fintype (varjuGammaBar (∏ r ∈ S, r)) := Fintype.ofFinite _
            let : Fintype (varjuGammaBar (p * ∏ r ∈ S, r)) := Fintype.ofFinite _
            rw [apollonianLocalDensity0_eq v₀ i (n : ℤ)
                (by have := Nat.mul_pos hp_pos hS_pos; omega),
              apollonianLocalDensity_mul_coprime_six v₀ i (n : ℤ) hp_pr.pos hS_pos
                hcop_pS hp_cop6 hS_cop6,
              ← apollonianLocalDensity0_eq v₀ i (n : ℤ) hp_pr.ne_zero,
              ← apollonianLocalDensity0_eq v₀ i (n : ℤ) (by omega : ∏ r ∈ S, r ≠ 0),
              ih (fun r hr ↦ hS r (Finset.mem_insert_of_mem hr))]
        conv_lhs => rw [← hprod_eq]
        exact hmul_prod q.primeFactors fun p hp ↦
          ⟨(Finset.mem_filter.mp (hsubP hp)).2,
            (Finset.mem_Ico.mp (Finset.mem_filter.mp (hsubP hp)).1).1⟩
      have hsqrt_prod : Real.sqrt (q : ℝ) = ∏ p ∈ q.primeFactors, Real.sqrt (p : ℝ) := by
        have haux : ∀ S : Finset ℕ, Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ) =
            ∏ p ∈ S, Real.sqrt (p : ℝ) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert p S hpS ih =>
            rw [Finset.prod_insert hpS, Finset.prod_insert hpS, Nat.cast_mul,
              Real.sqrt_mul (Nat.cast_nonneg p), ih]
        conv_lhs => rw [← hprod_eq]
        exact haux q.primeFactors
      refine ⟨Finset.mem_powerset.mpr hsubP, ?_⟩
      rw [hsqrt_prod, hlam_eq, norm_prod, ← Finset.prod_mul_distrib]
    calc ∑ q ∈ T, Real.sqrt (q : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) q‖
        = ∑ q ∈ T, ∏ p ∈ q.primeFactors, w p :=
          Finset.sum_congr rfl fun q hq ↦ (hinj q hq).2
      _ = ∑ S ∈ T.image Nat.primeFactors, ∏ p ∈ S, w p := by
          rw [Finset.sum_image]
          intro q₁ hq₁ q₂ hq₂ heq
          rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hq₁).2,
            ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hq₂).2, heq]
      _ ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, w p :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr fun q hq ↦ (hinj q hq).1)
            (fun S _ _ ↦ Finset.prod_nonneg fun p _ ↦ hw_nn p)
  -- Bound ∑ S ∈ P.powerset, ∏ p ∈ S, w p = ∏ p ∈ P, (1 + w p) ≤ C_half * exp 4 * n^ε
  have hprod_expand : ∑ S ∈ P.powerset, ∏ p ∈ S, w p = ∏ p ∈ P, (1 + w p) := by
    rw [Finset.prod_one_add]
  have hprod_bound : ∏ p ∈ P, (1 + w p) ≤ C_half * Real.exp 4 * (n : ℝ) ^ ε := by
    let P_dvd := P.filter (fun p ↦ p ∣ n)
    let P_ndvd := P.filter (fun p ↦ ¬ p ∣ n)
    have hsplit : ∏ p ∈ P, (1 + w p) =
        (∏ p ∈ P_dvd, (1 + w p)) * (∏ p ∈ P_ndvd, (1 + w p)) :=
      (Finset.prod_filter_mul_prod_filter_not P (fun p ↦ p ∣ n) (fun p ↦ 1 + w p)).symm
    rw [hsplit]
    have hdvd_le : ∏ p ∈ P_dvd, (1 + w p) ≤ C_half * (n : ℝ) ^ ε := by
      have hsub_pf : P_dvd ⊆ n.primeFactors := fun p hp ↦
        Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
          (Finset.mem_filter.mp hp).2, by omega⟩
      have h1 : ∏ p ∈ P_dvd, (1 + w p) ≤ ∏ p ∈ P_dvd, (1 + 1 / Real.sqrt (p : ℝ)) := by
        gcongr with p hp
        have hp_mem := (Finset.mem_filter.mp hp).1
        have hp_pr := (Finset.mem_filter.mp hp_mem).2
        have hp5 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1).1
        have hp_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1).2
        have hp_dvd : (p : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr (Finset.mem_filter.mp hp).2
        have hne : NeZero p := ⟨hp_pr.ne_zero⟩
        have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
        let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
        have hbn := apollonianLocalDensity_norm_le_prime_dvd hp_pr hp5 v₀ hdesc
          (hprim p hp_pr hp5 hp_lt) i (n := (n : ℤ)) hp_dvd
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
        have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
        have hmul : Real.sqrt (p : ℝ) * (1 / (p : ℝ)) = 1 / Real.sqrt (p : ℝ) := by
          rw [mul_one_div, div_eq_div_iff hp_pos.ne' hsq_pos.ne', one_mul,
            Real.mul_self_sqrt hp_pos.le]
        have hle := mul_le_mul_of_nonneg_left hbn hsq_pos.le
        dsimp only [w]
        rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) hp_pr.ne_zero]
        linarith
      exact h1.trans (hhalf n P_dvd hn hsub_pf)
    have hndvd_le : ∏ p ∈ P_ndvd, (1 + w p) ≤ Real.exp 4 := by
      have h1 : ∏ p ∈ P_ndvd, (1 + w p) ≤ Real.exp (∑ p ∈ P_ndvd, w p) :=
        prod_one_add_le_exp_sum_full P_ndvd w (fun p _ ↦ hw_nn p)
      have h2 : ∑ p ∈ P_ndvd, w p ≤ 4 := by
        calc ∑ p ∈ P_ndvd, w p
            ≤ ∑ p ∈ P_ndvd, (2 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hp_mem := (Finset.mem_filter.mp hp).1
              have hp_pr := (Finset.mem_filter.mp hp_mem).2
              have hp5 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1).1
              have hp_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1).2
              have hp_ndvd : ¬ (p : ℤ) ∣ (n : ℤ) := fun hd ↦
                (Finset.mem_filter.mp hp).2 (Int.ofNat_dvd.mp hd)
              have hne : NeZero p := ⟨hp_pr.ne_zero⟩
              have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
              let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
              have hbn := apollonianLocalDensity_norm_le_prime_not_dvd hp_pr hp5 v₀ hdesc
                (hprim p hp_pr hp5 hp_lt) i (n := (n : ℤ)) hp_ndvd
              have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
              have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
              have hmul : Real.sqrt (p : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) =
                  (2 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
                have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
                  Real.mul_self_sqrt hp_pos.le
                field_simp [hp_pos.ne', hsq_pos.ne']
                nlinarith
              dsimp only [w]
              rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) hp_pr.ne_zero]
              calc Real.sqrt (p : ℝ) * ‖apollonianLocalDensity v₀ i (n : ℤ) p‖
                  ≤ Real.sqrt (p : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_left hbn hsq_pos.le
                _ = (2 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) := hmul
          _ ≤ 4 := sum_two_div_mul_sqrt_le_four P_ndvd fun p hp ↦
                (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
      exact h1.trans (Real.exp_le_exp.mpr h2)
    have hmul := mul_le_mul hdvd_le hndvd_le
      (Finset.prod_nonneg fun p _ ↦ by linarith [hw_nn p]) (by positivity)
    linarith
  calc ‖∑ q ∈ A₂ \ A₁, apollonianLocalDensity0 v₀ i (n : ℤ) q‖
      ≤ ∑ q ∈ T, ‖apollonianLocalDensity0 v₀ i (n : ℤ) q‖ := hnorm_filt
    _ ≤ (∑ q ∈ T, Real.sqrt (q : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) q‖) /
          Real.sqrt (Q₁ : ℝ) := hrankin
    _ ≤ (C_half * Real.exp 4 * (n : ℝ) ^ ε) / Real.sqrt (Q₁ : ℝ) := by
          gcongr
          calc ∑ q ∈ T, Real.sqrt (q : ℝ) * ‖apollonianLocalDensity0 v₀ i (n : ℤ) q‖
              ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, w p := hsum_pow
            _ = ∏ p ∈ P, (1 + w p) := hprod_expand
            _ ≤ C_half * Real.exp 4 * (n : ℝ) ^ ε := hprod_bound

/-! ### 4. Unconditional Full-Modulus Truncated Singular-Series Lower Bound -/

/-- **Unconditional Full-Modulus Truncated Singular-Series Lower Bound (`1 ≤ q < Q₀`, Even & Odd)**:
for every `ε > 0`, there exist constants `c_S > 0` and `C_Q > 0` such that for every `n ≥ 1`,
every `Q₀ ≥ 2 ^ 13` with `C_Q * n ^ (4 * ε) ≤ Q₀`, every primitive Descartes quadruple `v₀`,
and every coordinate `i` such that `n` is locally represented modulo `3` and modulo `2 ^ 11`,
$$c_S \cdot n^{-\varepsilon} \le
  \mathrm{Re}\!\left(\sum_{1 \le q < Q_0}
    \mathrm{apollonianLocalDensityFull}(v_0, i, n, q)\right).$$ -/
theorem apollonian_singularSeries_full_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ c_S C_Q : ℝ, 0 < c_S ∧ 0 < C_Q ∧
      ∀ (n Q₀ : ℕ) (v₀ : Fin 4 → ℤ) (i : Fin 4),
        1 ≤ n → 2 ^ 13 ≤ Q₀ →
        C_Q * (n : ℝ) ^ (4 * ε) ≤ (Q₀ : ℝ) →
        descartesForm v₀ = 0 →
        (∀ p, Nat.Prime p → p < Q₀ → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) →
        (∃ g : varjuGammaBar 3, apollonianSpinPhase v₀ i 3 g ≡ (n : ℤ) [ZMOD 3]) →
        (∃ g : varjuGammaBar (4 * 2 ^ 11),
          ((2 ^ 11 : ℕ) : ℤ) ∣ apollonianSpinPhaseFull v₀ i (2 ^ 11) g - (n : ℤ)) →
        c_S * (n : ℝ) ^ (-ε) ≤
          (∑ q ∈ Finset.Ico 1 Q₀,
            apollonianLocalDensityFull0 v₀ i (n : ℤ) q).re := by
  obtain ⟨c_odd, C_odd, hc_odd_pos, hC_odd_pos, hlow_odd⟩ :=
    apollonian_singularSeries_odd_lower ε hε
  obtain ⟨K_6, hK_6_pos, hdiff6⟩ := apollonian_coprime_six_diff_bound ε hε
  let c2 : ℝ := ((2 ^ 11 : ℕ) : ℝ) / (((4 * 2 ^ 11 : ℕ) ^ 8 : ℕ) : ℝ)
  have hc2_pos : 0 < c2 := by positivity
  let c_S : ℝ := (1 / 2 : ℝ) * c2 * c_odd
  have hc_S_pos : 0 < c_S := by positivity
  -- Odd difference bound constant: total error over 12 terms ≤ 12 * 2^11 * (1 + 3√3) * K_6
  let K_tot : ℝ := 12 * (2 ^ 11 : ℝ) * (1 + 3 * Real.sqrt 3) * K_6
  have hK_tot_pos : 0 < K_tot := by positivity
  let C_Q : ℝ := max (2 ^ 11 * C_odd) (2 ^ 11 * (2 * K_tot / (c2 * c_odd)) ^ 2)
  have hC_Q_pos : 0 < C_Q := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c_S, C_Q, hc_S_pos, hC_Q_pos,
    fun n Q₀ v₀ i hn hQ₀ hQ₀_ge hdesc hprim hrep3 hrep2 ↦ ?_⟩
  have hprim2 : ∃ j : Fin 4, ¬ (2 : ℤ) ∣ v₀ j := hprim 2 Nat.prime_two (by omega)
  rw [apollonian_singularSeries_full_decomp v₀ i (n : ℤ) hdesc hprim2]
  let Qmin : ℕ := (Q₀ + 2 ^ 11 - 1) / 2 ^ 11
  have hQmin_ge3 : 3 ≤ Qmin := by omega
  have hQmin_ge_div : (Q₀ : ℝ) / (2 ^ 11 : ℝ) ≤ (Qmin : ℝ) := by
    have h1 : Q₀ ≤ 2 ^ 11 * Qmin := by omega
    have h1R : (Q₀ : ℝ) ≤ (2 ^ 11 : ℝ) * (Qmin : ℝ) := by exact_mod_cast h1
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hQmin_ge_Codd : C_odd * (n : ℝ) ^ (4 * ε) ≤ (Qmin : ℝ) := by
    have h1 : 2 ^ 11 * C_odd ≤ C_Q := le_max_left _ _
    have h2 : 2 ^ 11 * C_odd * (n : ℝ) ^ (4 * ε) ≤ (Q₀ : ℝ) :=
      (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hQ₀_ge
    linarith
  let Sodd : ℕ → ℂ := fun M ↦
    ∑ q' ∈ (Finset.Ico 1 M).filter Odd, apollonianLocalDensity0 v₀ i (n : ℤ) q'
  let f2 : ℕ → ℂ := fun a ↦ apollonianLocalDensityFull0 v₀ i (n : ℤ) (2 ^ a)
  let Qa : ℕ → ℕ := fun a ↦ (Q₀ + 2 ^ a - 1) / 2 ^ a
  -- Split into main term `(∑ f2 a) * Sodd Qmin` plus shifted-tail error terms
  have hsplit : (∑ a ∈ Finset.range 12, f2 a * Sodd (Qa a)).re =
      (∑ a ∈ Finset.range 12, (f2 a).re) * (Sodd Qmin).re +
        ∑ a ∈ Finset.range 12, (f2 a * (Sodd (Qa a) - Sodd Qmin)).re := by
    have h1 : ∑ a ∈ Finset.range 12, f2 a * Sodd (Qa a) =
        (∑ a ∈ Finset.range 12, f2 a) * Sodd Qmin +
          ∑ a ∈ Finset.range 12, f2 a * (Sodd (Qa a) - Sodd Qmin) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h1, Complex.add_re, Complex.mul_re, Complex.re_sum, Complex.im_sum]
    have him0 : ∑ a ∈ Finset.range 12, (f2 a).im = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      dsimp only [f2]
      have : NeZero (4 * 2 ^ a) := ⟨by positivity⟩
      have : Finite (varjuGammaBar (4 * 2 ^ a)) := finite_varjuGammaBar_of_neZero _
      let : Fintype (varjuGammaBar (4 * 2 ^ a)) := Fintype.ofFinite _
      rw [apollonianLocalDensityFull0_eq v₀ i (n : ℤ) (pow_ne_zero a (by norm_num))]
      exact apollonianLocalDensityFull_im_eq_zero v₀ i (n : ℤ) (2 ^ a)
    rw [him0, zero_mul, sub_zero, Complex.re_sum, Complex.re_sum]
  rw [hsplit]
  -- Main term lower bound
  have hSmin_ge : c_odd * (n : ℝ) ^ (-ε) ≤ (Sodd Qmin).re :=
    hlow_odd n Qmin v₀ i hn hQmin_ge3 hQmin_ge_Codd hdesc
      (fun p hp hp3 hpQ ↦ hprim p hp (lt_of_lt_of_le hpQ (by omega))) hrep3
  have hf2_sum_ge : c2 ≤ ∑ a ∈ Finset.range 12, (f2 a).re :=
    sum_apollonianLocalDensityFull_pow_two_ge v₀ i (n : ℤ) hrep2
  have hmain : c2 * c_odd * (n : ℝ) ^ (-ε) ≤
      (∑ a ∈ Finset.range 12, (f2 a).re) * (Sodd Qmin).re := by
    have h1 := mul_le_mul hf2_sum_ge hSmin_ge (by positivity) (by linarith)
    linarith
  -- Error term upper bound: each term in ∑_{a < 12} |(f2 a * (Sodd (Qa a) - Sodd Qmin)).re|
  have hdiff_odd : ∀ a ∈ Finset.range 12,
      ‖Sodd (Qa a) - Sodd Qmin‖ ≤ (1 + 3 * Real.sqrt 3) * K_6 * (n : ℝ) ^ ε /
        Real.sqrt (Qmin : ℝ) := by
    intro a ha
    have ha11 : a ≤ 11 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hQa_le_Q₀ : Qa a ≤ Q₀ := by
      dsimp only [Qa]
      have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
      refine Nat.div_le_of_le_mul ?_
      have hQ1 : 1 ≤ Q₀ := by omega
      have h1 : Q₀ + 2 ^ a - 1 ≤ Q₀ * 2 ^ a := by
        zify [show 1 ≤ Q₀ + 2 ^ a by omega]
        nlinarith
      rw [mul_comm] at h1
      exact h1
    have hQmin_le_Qa : Qmin ≤ Qa a := by
      dsimp only [Qmin, Qa]
      have h2a_le : 2 ^ a ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) ha11
      have h2a_pos : 0 < 2 ^ a := by positivity
      have h211_pos : 0 < 2 ^ 11 := by positivity
      rw [Nat.le_div_iff_mul_le h2a_pos]
      have h1 : (Q₀ + 2 ^ 11 - 1) / 2 ^ 11 * 2 ^ 11 ≤ Q₀ + 2 ^ 11 - 1 :=
        Nat.div_mul_le_self _ _
      have h2 : ((Q₀ + 2 ^ 11 - 1) / 2 ^ 11) * 2 ^ a ≤ Q₀ + 2 ^ a - 1 := by
        have hq_le : (Q₀ + 2 ^ 11 - 1) / 2 ^ 11 ≤ (Q₀ - 1) / 2 ^ 11 + 1 := by omega
        have hmul1 : ((Q₀ - 1) / 2 ^ 11) * 2 ^ a ≤ Q₀ - 1 := by
          calc ((Q₀ - 1) / 2 ^ 11) * 2 ^ a
              ≤ ((Q₀ - 1) / 2 ^ 11) * 2 ^ 11 := Nat.mul_le_mul_left _ h2a_le
            _ ≤ Q₀ - 1 := Nat.div_mul_le_self _ _
        calc ((Q₀ + 2 ^ 11 - 1) / 2 ^ 11) * 2 ^ a
            ≤ ((Q₀ - 1) / 2 ^ 11 + 1) * 2 ^ a := Nat.mul_le_mul_right _ hq_le
          _ = ((Q₀ - 1) / 2 ^ 11) * 2 ^ a + 2 ^ a := by ring
          _ ≤ (Q₀ - 1) + 2 ^ a := Nat.add_le_add_right hmul1 _
          _ = Q₀ + 2 ^ a - 1 := by omega
      exact h2
    -- Decompose Sodd (Qa a) and Sodd Qmin via apollonian_singularSeries_odd_decomp
    have hprim3 : ∀ p, Nat.Prime p → 3 ≤ p → p < Qa a → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j :=
      fun p hp _ hpQ ↦ hprim p hp (lt_of_lt_of_le hpQ hQa_le_Q₀)
    have hdec1 := apollonian_singularSeries_odd_decomp (Q₀ := Qa a) v₀ i (n : ℤ) hdesc hprim3
    have hdec2 := apollonian_singularSeries_odd_decomp (Q₀ := Qmin) v₀ i (n : ℤ) hdesc
      (fun p hp hp3 hpQ ↦ hprim3 p hp hp3 (lt_of_lt_of_le hpQ hQmin_le_Qa))
    dsimp only [Sodd]
    rw [hdec1, hdec2]
    let S6 : ℕ → ℂ := fun M ↦
      ∑ q' ∈ (Finset.Ico 1 M).filter (fun q ↦ Nat.Coprime q 6),
        apollonianLocalDensity0 v₀ i (n : ℤ) q'
    have hrearr : (S6 (Qa a) + apollonianLocalDensity0 v₀ i (n : ℤ) 3 * S6 ((Qa a + 2) / 3)) -
        (S6 Qmin + apollonianLocalDensity0 v₀ i (n : ℤ) 3 * S6 ((Qmin + 2) / 3)) =
        (S6 (Qa a) - S6 Qmin) +
          apollonianLocalDensity0 v₀ i (n : ℤ) 3 *
            (S6 ((Qa a + 2) / 3) - S6 ((Qmin + 2) / 3)) := by
      ring
    change ‖(S6 (Qa a) + apollonianLocalDensity0 v₀ i (n : ℤ) 3 * S6 ((Qa a + 2) / 3)) -
        (S6 Qmin + apollonianLocalDensity0 v₀ i (n : ℤ) 3 * S6 ((Qmin + 2) / 3))‖ ≤ _
    rw [hrearr]
    have h1 := hdiff6 n Qmin (Qa a) v₀ i hn (by omega) hQmin_le_Qa hdesc
      (fun p hp hp5 hpQ ↦ hprim3 p hp (by omega) hpQ)
    have h2 := hdiff6 n ((Qmin + 2) / 3) ((Qa a + 2) / 3) v₀ i hn (by omega)
      (Nat.div_le_div_right (by omega)) hdesc
      (fun p hp hp5 hpQ ↦ hprim3 p hp (by omega) (by omega))
    have hf3_le : ‖apollonianLocalDensity0 v₀ i (n : ℤ) 3‖ ≤ 3 := by
      have : Finite (varjuGammaBar 3) := finite_varjuGammaBar_of_neZero 3
      have : Finite (varjuGammaBar (4 * 3)) := finite_varjuGammaBar_of_neZero (4 * 3)
      let : Fintype (varjuGammaBar 3) := Fintype.ofFinite _
      let : Fintype (varjuGammaBar (4 * 3)) := Fintype.ofFinite _
      rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) (by decide)]
      have hfull := apollonianLocalDensityFull_norm_le v₀ i (n : ℤ) 3
      rw [apollonianLocalDensityFull_eq_odd v₀ i (n : ℤ) (by norm_num) (by decide)] at hfull
      simpa using hfull
    have hsqrt3 : Real.sqrt (Qmin : ℝ) / Real.sqrt 3 ≤ Real.sqrt (((Qmin + 2) / 3 : ℕ) : ℝ) := by
      rw [← Real.sqrt_div (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hle : Qmin ≤ 3 * ((Qmin + 2) / 3) := by omega
      have hleR : (Qmin : ℝ) ≤ 3 * (((Qmin + 2) / 3 : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrtQmin_pos : 0 < Real.sqrt (Qmin : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < Qmin by omega))
    have h2' : ‖S6 ((Qa a + 2) / 3) - S6 ((Qmin + 2) / 3)‖ ≤
        Real.sqrt 3 * (K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ)) := by
      calc ‖S6 ((Qa a + 2) / 3) - S6 ((Qmin + 2) / 3)‖
          ≤ K_6 * (n : ℝ) ^ ε / Real.sqrt (((Qmin + 2) / 3 : ℕ) : ℝ) := h2
        _ ≤ K_6 * (n : ℝ) ^ ε / (Real.sqrt (Qmin : ℝ) / Real.sqrt 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt3
        _ = Real.sqrt 3 * (K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ)) := by
            field_simp [hsqrt3_pos.ne', hsqrtQmin_pos.ne']
    calc ‖(S6 (Qa a) - S6 Qmin) +
            apollonianLocalDensity0 v₀ i (n : ℤ) 3 *
              (S6 ((Qa a + 2) / 3) - S6 ((Qmin + 2) / 3))‖
        ≤ ‖S6 (Qa a) - S6 Qmin‖ +
            ‖apollonianLocalDensity0 v₀ i (n : ℤ) 3‖ *
              ‖S6 ((Qa a + 2) / 3) - S6 ((Qmin + 2) / 3)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) +
            3 * (Real.sqrt 3 * (K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ))) :=
          add_le_add h1 (mul_le_mul hf3_le h2' (norm_nonneg _) (by positivity))
      _ = (1 + 3 * Real.sqrt 3) * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) := by ring
  have herr_sum : -(K_tot * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ)) ≤
      ∑ a ∈ Finset.range 12, (f2 a * (Sodd (Qa a) - Sodd Qmin)).re := by
    have habs : |∑ a ∈ Finset.range 12, (f2 a * (Sodd (Qa a) - Sodd Qmin)).re| ≤
        K_tot * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) := by
      calc |∑ a ∈ Finset.range 12, (f2 a * (Sodd (Qa a) - Sodd Qmin)).re|
          ≤ ∑ a ∈ Finset.range 12, |(f2 a * (Sodd (Qa a) - Sodd Qmin)).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Finset.range 12, ‖f2 a * (Sodd (Qa a) - Sodd Qmin)‖ :=
            Finset.sum_le_sum fun a _ ↦ Complex.abs_re_le_norm _
        _ ≤ ∑ _a ∈ Finset.range 12,
              (2 ^ 11 : ℝ) *
                ((1 + 3 * Real.sqrt 3) * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ)) := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            rw [norm_mul]
            have hf2_le : ‖f2 a‖ ≤ (2 ^ 11 : ℝ) := by
              dsimp only [f2]
              have : NeZero (4 * 2 ^ a) := ⟨by positivity⟩
              have : Finite (varjuGammaBar (4 * 2 ^ a)) := finite_varjuGammaBar_of_neZero _
              let : Fintype (varjuGammaBar (4 * 2 ^ a)) := Fintype.ofFinite _
              rw [apollonianLocalDensityFull0_eq v₀ i (n : ℤ) (pow_ne_zero a (by norm_num))]
              have h1 := apollonianLocalDensityFull_norm_le v₀ i (n : ℤ) (2 ^ a)
              have ha11 : a ≤ 11 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              have h2le : ((2 ^ a : ℕ) : ℝ) ≤ (2 ^ 11 : ℝ) := by
                exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ha11
              exact h1.trans h2le
            exact mul_le_mul hf2_le (hdiff_odd a ha) (norm_nonneg _) (by positivity)
        _ = K_tot * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp only [K_tot]; ring
    exact (abs_le.mp habs).1
  -- Show K_tot * n^ε / √Qmin ≤ (1/2) * c2 * c_odd * n^(-ε)
  have herr_le : K_tot * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) ≤
      (1 / 2 : ℝ) * c2 * c_odd * (n : ℝ) ^ (-ε) := by
    have hQmin_lb : (2 * K_tot / (c2 * c_odd)) ^ 2 * (n : ℝ) ^ (4 * ε) ≤ (Qmin : ℝ) := by
      have h1 : 2 ^ 11 * (2 * K_tot / (c2 * c_odd)) ^ 2 ≤ C_Q := le_max_right _ _
      have h2 : 2 ^ 11 * (2 * K_tot / (c2 * c_odd)) ^ 2 * (n : ℝ) ^ (4 * ε) ≤ (Q₀ : ℝ) :=
        (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hQ₀_ge
      linarith
    have hsqrt_lb : (2 * K_tot / (c2 * c_odd)) * (n : ℝ) ^ (2 * ε) ≤ Real.sqrt (Qmin : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 * K_tot / (c2 * c_odd)) * (n : ℝ) ^ (2 * ε))]
      refine Real.sqrt_le_sqrt ?_
      have hsq : ((2 * K_tot / (c2 * c_odd)) * (n : ℝ) ^ (2 * ε)) ^ 2 =
          (2 * K_tot / (c2 * c_odd)) ^ 2 * (n : ℝ) ^ (4 * ε) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 * ε)) 2, ← Real.rpow_mul hn_pos.le]
        congr 2; ring
      rw [hsq]
      exact hQmin_lb
    have hsqrtQ_pos : 0 < Real.sqrt (Qmin : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < Qmin by omega))
    rw [div_le_iff₀ hsqrtQ_pos]
    have hpow : (n : ℝ) ^ (-ε) * (n : ℝ) ^ (2 * ε) = (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hmul : (1 / 2 : ℝ) * c2 * c_odd * (n : ℝ) ^ (-ε) *
        ((2 * K_tot / (c2 * c_odd)) * (n : ℝ) ^ (2 * ε)) = K_tot * (n : ℝ) ^ ε := by
      have hcc : c2 * c_odd ≠ 0 := (mul_pos hc2_pos hc_odd_pos).ne'
      calc (1 / 2 : ℝ) * c2 * c_odd * (n : ℝ) ^ (-ε) *
            ((2 * K_tot / (c2 * c_odd)) * (n : ℝ) ^ (2 * ε))
          = (c2 * c_odd * (K_tot / (c2 * c_odd))) * ((n : ℝ) ^ (-ε) * (n : ℝ) ^ (2 * ε)) := by ring
        _ = K_tot * (n : ℝ) ^ ε := by rw [mul_div_cancel₀ _ hcc, hpow]
    calc K_tot * (n : ℝ) ^ ε
        = (1 / 2 : ℝ) * c2 * c_odd * (n : ℝ) ^ (-ε) *
            ((2 * K_tot / (c2 * c_odd)) * (n : ℝ) ^ (2 * ε)) := hmul.symm
      _ ≤ (1 / 2 : ℝ) * c2 * c_odd * (n : ℝ) ^ (-ε) * Real.sqrt (Qmin : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_lb (by positivity)
  calc c_S * (n : ℝ) ^ (-ε)
      = c2 * c_odd * (n : ℝ) ^ (-ε) + -((1 / 2 : ℝ) * c2 * c_odd * (n : ℝ) ^ (-ε)) := by
        dsimp only [c_S]; ring
    _ ≤ (∑ a ∈ Finset.range 12, (f2 a).re) * (Sodd Qmin).re +
          -(K_tot * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ)) :=
        add_le_add hmain (neg_le_neg herr_le)
    _ ≤ (∑ a ∈ Finset.range 12, (f2 a).re) * (Sodd Qmin).re +
          ∑ a ∈ Finset.range 12, (f2 a * (Sodd (Qa a) - Sodd Qmin)).re :=
        add_le_add le_rfl herr_sum

/-- **Unconditional Non-Negativity Up to Tail Error for Any Coordinate `i : Fin 4`**:
even when `n` is *not* locally represented at coordinate `i`, the full truncated singular series
satisfies `-(C_neg * n ^ ε / √Q₀) ≤ Re(∑_{1 ≤ q < Q₀} apollonianLocalDensityFull0 v₀ i n q)`
once `C_Q * n ^ (4 * ε) ≤ Q₀`. -/
theorem apollonian_singularSeries_full_nonneg_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ C_neg C_Q : ℝ, 0 < C_neg ∧ 0 < C_Q ∧
      ∀ (n Q₀ : ℕ) (v₀ : Fin 4 → ℤ) (i : Fin 4),
        1 ≤ n → 2 ^ 13 ≤ Q₀ →
        C_Q * (n : ℝ) ^ (4 * ε) ≤ (Q₀ : ℝ) →
        descartesForm v₀ = 0 →
        (∀ p, Nat.Prime p → p < Q₀ → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) →
        -(C_neg * (n : ℝ) ^ ε / Real.sqrt (Q₀ : ℝ)) ≤
          (∑ q ∈ Finset.Ico 1 Q₀,
            apollonianLocalDensityFull0 v₀ i (n : ℤ) q).re := by
  obtain ⟨c_6, C_6, hc_6_pos, hC_6_pos, hlow_6⟩ :=
    apollonian_singularSeries_coprime_six_lower ε hε
  obtain ⟨K_6, hK_6_pos, hdiff6⟩ := apollonian_coprime_six_diff_bound ε hε
  let K_tot : ℝ := 12 * (2 ^ 11 : ℝ) * (1 + 3 * Real.sqrt 3) * K_6
  let C_neg : ℝ := (Real.sqrt (2 ^ 11 : ℝ)) *
    (12 * (2 ^ 11 : ℝ) * (Real.sqrt 3 * K_6) + K_tot)
  let C_Q : ℝ := 3 * 2 ^ 11 * C_6
  refine ⟨C_neg, C_Q, by positivity, by positivity,
    fun n Q₀ v₀ i hn hQ₀ hQ₀_ge hdesc hprim ↦ ?_⟩
  have hprim2 : ∃ j : Fin 4, ¬ (2 : ℤ) ∣ v₀ j := hprim 2 Nat.prime_two (by omega)
  rw [apollonian_singularSeries_full_decomp v₀ i (n : ℤ) hdesc hprim2]
  let Qmin : ℕ := (Q₀ + 2 ^ 11 - 1) / 2 ^ 11
  have hQmin_ge3 : 3 ≤ Qmin := by omega
  have hQmin_ge_div : (Q₀ : ℝ) / (2 ^ 11 : ℝ) ≤ (Qmin : ℝ) := by
    have h1 : Q₀ ≤ 2 ^ 11 * Qmin := by omega
    have h1R : (Q₀ : ℝ) ≤ (2 ^ 11 : ℝ) * (Qmin : ℝ) := by exact_mod_cast h1
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let Sodd : ℕ → ℂ := fun M ↦
    ∑ q' ∈ (Finset.Ico 1 M).filter Odd, apollonianLocalDensity0 v₀ i (n : ℤ) q'
  let f2 : ℕ → ℂ := fun a ↦ apollonianLocalDensityFull0 v₀ i (n : ℤ) (2 ^ a)
  let Qa : ℕ → ℕ := fun a ↦ (Q₀ + 2 ^ a - 1) / 2 ^ a
  have hsplit : (∑ a ∈ Finset.range 12, f2 a * Sodd (Qa a)).re =
      (∑ a ∈ Finset.range 12, (f2 a).re) * (Sodd Qmin).re +
        ∑ a ∈ Finset.range 12, (f2 a * (Sodd (Qa a) - Sodd Qmin)).re := by
    have h1 : ∑ a ∈ Finset.range 12, f2 a * Sodd (Qa a) =
        (∑ a ∈ Finset.range 12, f2 a) * Sodd Qmin +
          ∑ a ∈ Finset.range 12, f2 a * (Sodd (Qa a) - Sodd Qmin) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h1, Complex.add_re, Complex.mul_re, Complex.re_sum, Complex.im_sum]
    have him0 : ∑ a ∈ Finset.range 12, (f2 a).im = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      dsimp only [f2]
      have : NeZero (4 * 2 ^ a) := ⟨by positivity⟩
      have : Finite (varjuGammaBar (4 * 2 ^ a)) := finite_varjuGammaBar_of_neZero _
      let : Fintype (varjuGammaBar (4 * 2 ^ a)) := Fintype.ofFinite _
      rw [apollonianLocalDensityFull0_eq v₀ i (n : ℤ) (pow_ne_zero a (by norm_num))]
      exact apollonianLocalDensityFull_im_eq_zero v₀ i (n : ℤ) (2 ^ a)
    rw [him0, zero_mul, sub_zero, Complex.re_sum, Complex.re_sum]
  rw [hsplit]
  -- 2-adic factor is always ≥ 0 and ≤ 12 * 2^11
  have hf2_sum_nonneg : 0 ≤ ∑ a ∈ Finset.range 12, (f2 a).re := by
    have : NeZero (4 * 2 ^ 11) := ⟨by norm_num⟩
    have : Finite (varjuGammaBar (4 * 2 ^ 11)) := finite_varjuGammaBar_of_neZero _
    let : Fintype (varjuGammaBar (4 * 2 ^ 11)) := Fintype.ofFinite _
    have hcnt := sum_apollonianLocalDensityFull_pow_two_eq_count 11 v₀ i (n : ℤ)
    rw [← Complex.re_sum]
    dsimp only [f2]
    rw [hcnt]
    have hre :
        (((2 ^ 11 : ℕ) : ℂ) *
          (((Finset.univ : Finset (varjuGammaBar (4 * 2 ^ 11))).filter
            (fun g ↦ ((2 ^ 11 : ℕ) : ℤ) ∣
              apollonianSpinPhaseFull v₀ i (2 ^ 11) g - (n : ℤ))).card : ℂ) /
          (Fintype.card (varjuGammaBar (4 * 2 ^ 11)) : ℂ)).re =
        ((2 ^ 11 : ℕ) : ℝ) *
          (((Finset.univ : Finset (varjuGammaBar (4 * 2 ^ 11))).filter
            (fun g ↦ ((2 ^ 11 : ℕ) : ℤ) ∣
              apollonianSpinPhaseFull v₀ i (2 ^ 11) g - (n : ℤ))).card : ℝ) /
          (Fintype.card (varjuGammaBar (4 * 2 ^ 11)) : ℝ) := by
      have hcast :
          ((2 ^ 11 : ℕ) : ℂ) *
            (((Finset.univ : Finset (varjuGammaBar (4 * 2 ^ 11))).filter
              (fun g ↦ ((2 ^ 11 : ℕ) : ℤ) ∣
                apollonianSpinPhaseFull v₀ i (2 ^ 11) g - (n : ℤ))).card : ℂ) /
            (Fintype.card (varjuGammaBar (4 * 2 ^ 11)) : ℂ) =
          ((((2 ^ 11 : ℕ) : ℝ) *
            (((Finset.univ : Finset (varjuGammaBar (4 * 2 ^ 11))).filter
              (fun g ↦ ((2 ^ 11 : ℕ) : ℤ) ∣
                apollonianSpinPhaseFull v₀ i (2 ^ 11) g - (n : ℤ))).card : ℝ) /
            (Fintype.card (varjuGammaBar (4 * 2 ^ 11)) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hre]
    positivity
  have hf2_le_all : ∀ a ∈ Finset.range 12, ‖f2 a‖ ≤ (2 ^ 11 : ℝ) := by
    intro a ha
    dsimp only [f2]
    have : NeZero (4 * 2 ^ a) := ⟨by positivity⟩
    have : Finite (varjuGammaBar (4 * 2 ^ a)) := finite_varjuGammaBar_of_neZero _
    let : Fintype (varjuGammaBar (4 * 2 ^ a)) := Fintype.ofFinite _
    rw [apollonianLocalDensityFull0_eq v₀ i (n : ℤ) (pow_ne_zero a (by norm_num))]
    have h1 := apollonianLocalDensityFull_norm_le v₀ i (n : ℤ) (2 ^ a)
    have ha11 : a ≤ 11 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h2le : ((2 ^ a : ℕ) : ℝ) ≤ (2 ^ 11 : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ha11
    exact h1.trans h2le
  have hf2_sum_le : ∑ a ∈ Finset.range 12, (f2 a).re ≤ 12 * (2 ^ 11 : ℝ) := by
    calc ∑ a ∈ Finset.range 12, (f2 a).re
        ≤ ∑ a ∈ Finset.range 12, ‖f2 a‖ :=
          Finset.sum_le_sum fun a _ ↦ Complex.re_le_norm _
      _ ≤ ∑ _a ∈ Finset.range 12, (2 ^ 11 : ℝ) :=
          Finset.sum_le_sum fun a ha ↦ hf2_le_all a ha
      _ = 12 * (2 ^ 11 : ℝ) := by simp
  -- Bound (Sodd Qmin).re ≥ -(√3 * K_6 * n^ε / √Qmin)
  have hSmin_ge : -(Real.sqrt 3 * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ)) ≤ (Sodd Qmin).re := by
    let Q3 : ℕ := (Qmin + 2) / 3
    have hQ3_pos : 1 ≤ Q3 := by omega
    have hQ3_le : Q3 ≤ Qmin := by omega
    have hprim_min : ∀ p, Nat.Prime p → 3 ≤ p → p < Qmin → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j :=
      fun p hp _ hpQ ↦ hprim p hp (lt_of_lt_of_le hpQ (by omega))
    have hdecomp_odd :=
      apollonian_singularSeries_odd_decomp (Q₀ := Qmin) v₀ i (n : ℤ) hdesc hprim_min
    let S6 : ℕ → ℂ := fun M ↦
      ∑ q' ∈ (Finset.Ico 1 M).filter (fun q ↦ Nat.Coprime q 6),
        apollonianLocalDensity0 v₀ i (n : ℤ) q'
    have hSodd_eq : Sodd Qmin = (1 + apollonianLocalDensity0 v₀ i (n : ℤ) 3) * S6 Q3 +
        (S6 Qmin - S6 Q3) := by
      dsimp only [Sodd, S6, Q3]; rw [hdecomp_odd]; ring
    rw [hSodd_eq, Complex.add_re, Complex.mul_re]
    have : NeZero (3 : ℕ) := ⟨by norm_num⟩
    have : Finite (varjuGammaBar 3) := finite_varjuGammaBar_of_neZero 3
    let : Fintype (varjuGammaBar 3) := Fintype.ofFinite _
    have hf3_eq : apollonianLocalDensity0 v₀ i (n : ℤ) 3 = apollonianLocalDensity v₀ i (n : ℤ) 3 :=
      apollonianLocalDensity0_eq v₀ i (n : ℤ) (by norm_num)
    have hf3_cnt := one_add_apollonianLocalDensity_prime_eq_count (p := 3) (by decide) v₀ i (n : ℤ)
    have hf3_im : (1 + apollonianLocalDensity0 v₀ i (n : ℤ) 3).im = 0 := by
      rw [hf3_eq, hf3_cnt]
      have hcast :
          (((3 : ℕ) : ℂ) / (Fintype.card (varjuGammaBar 3) : ℂ)) *
            (((Finset.univ : Finset (varjuGammaBar 3)).filter
              (fun g ↦ apollonianSpinPhase v₀ i 3 g ≡ (n : ℤ) [ZMOD ((3 : ℕ) : ℤ)])).card : ℂ) =
          (((((3 : ℕ) : ℝ) / (Fintype.card (varjuGammaBar 3) : ℝ)) *
            (((Finset.univ : Finset (varjuGammaBar 3)).filter
              (fun g ↦ apollonianSpinPhase v₀ i 3 g ≡ (n : ℤ) [ZMOD ((3 : ℕ) : ℤ)])).card : ℝ)
            : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_im]
    have hf3_nonneg : 0 ≤ (1 + apollonianLocalDensity0 v₀ i (n : ℤ) 3).re := by
      rw [hf3_eq, hf3_cnt]
      have hcast :
          (((3 : ℕ) : ℂ) / (Fintype.card (varjuGammaBar 3) : ℂ)) *
            (((Finset.univ : Finset (varjuGammaBar 3)).filter
              (fun g ↦ apollonianSpinPhase v₀ i 3 g ≡ (n : ℤ) [ZMOD ((3 : ℕ) : ℤ)])).card : ℂ) =
          (((((3 : ℕ) : ℝ) / (Fintype.card (varjuGammaBar 3) : ℝ)) *
            (((Finset.univ : Finset (varjuGammaBar 3)).filter
              (fun g ↦ apollonianSpinPhase v₀ i 3 g ≡ (n : ℤ) [ZMOD ((3 : ℕ) : ℤ)])).card : ℝ)
            : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
      positivity
    rw [hf3_im, zero_mul, sub_zero]
    have hQ3_ge : C_6 * (n : ℝ) ^ (4 * ε) ≤ (Q3 : ℝ) := by
      have h1 : Qmin ≤ 3 * Q3 := by omega
      have h1R : (Qmin : ℝ) ≤ 3 * (Q3 : ℝ) := by exact_mod_cast h1
      dsimp only [C_Q] at hQ₀_ge
      linarith
    have hS6_pos : 0 ≤ (S6 Q3).re := by
      have hlow := hlow_6 n Q3 v₀ i hn hQ3_pos hQ3_ge hdesc
        (fun p hp _ hpQ ↦ hprim p hp (lt_of_lt_of_le hpQ (by omega)))
      exact le_trans (by positivity) hlow
    have hdiff_le : ‖S6 Qmin - S6 Q3‖ ≤ K_6 * (n : ℝ) ^ ε / Real.sqrt (Q3 : ℝ) :=
      hdiff6 n Q3 Qmin v₀ i hn hQ3_pos hQ3_le hdesc
        (fun p hp _ hpQ ↦ hprim p hp (lt_of_lt_of_le hpQ (by omega)))
    have hsqrt_rel : Real.sqrt (Qmin : ℝ) / Real.sqrt 3 ≤ Real.sqrt (Q3 : ℝ) := by
      rw [← Real.sqrt_div (by positivity : (0 : ℝ) ≤ (Qmin : ℝ))]
      refine Real.sqrt_le_sqrt ?_
      have h1 : Qmin ≤ 3 * Q3 := by omega
      have h1R : (Qmin : ℝ) ≤ 3 * (Q3 : ℝ) := by exact_mod_cast h1
      linarith
    have hsqrt_Q3_pos : 0 < Real.sqrt (Q3 : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < Q3 by omega))
    have hsqrt_Qmin_pos : 0 < Real.sqrt (Qmin : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < Qmin by omega))
    have hdiff_le2 : ‖S6 Qmin - S6 Q3‖ ≤
        Real.sqrt 3 * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) := by
      calc ‖S6 Qmin - S6 Q3‖
          ≤ K_6 * (n : ℝ) ^ ε / Real.sqrt (Q3 : ℝ) := hdiff_le
        _ ≤ K_6 * (n : ℝ) ^ ε / (Real.sqrt (Qmin : ℝ) / Real.sqrt 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_rel
        _ = Real.sqrt 3 * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) := by
            rw [div_div_eq_mul_div]; ring
    have hre_ge : -(Real.sqrt 3 * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ)) ≤
        (S6 Qmin - S6 Q3).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans hdiff_le2)).1
    nlinarith [mul_nonneg hf3_nonneg hS6_pos]
  -- Bound the shifted-tail error ∑ a < 12, (f2 a * (Sodd (Qa a) - Sodd Qmin)).re
  have hdiff_odd : ∀ a ∈ Finset.range 12,
      ‖Sodd (Qa a) - Sodd Qmin‖ ≤ (1 + 3 * Real.sqrt 3) * K_6 * (n : ℝ) ^ ε /
        Real.sqrt (Qmin : ℝ) := by
    intro a ha
    have ha11 : a ≤ 11 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hQa_le_Q₀ : Qa a ≤ Q₀ := by
      dsimp only [Qa]
      have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
      refine Nat.div_le_of_le_mul ?_
      have h1 : Q₀ + 2 ^ a - 1 ≤ Q₀ * 2 ^ a := by
        zify [show 1 ≤ Q₀ + 2 ^ a by omega]
        nlinarith
      rw [mul_comm] at h1
      exact h1
    have hQmin_le_Qa : Qmin ≤ Qa a := by
      dsimp only [Qmin, Qa]
      have h2a_le : 2 ^ a ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) ha11
      have h2a_pos : 0 < 2 ^ a := by positivity
      rw [Nat.le_div_iff_mul_le h2a_pos]
      have hq_le : (Q₀ + 2 ^ 11 - 1) / 2 ^ 11 ≤ (Q₀ - 1) / 2 ^ 11 + 1 := by omega
      have hmul1 : ((Q₀ - 1) / 2 ^ 11) * 2 ^ a ≤ Q₀ - 1 :=
        (Nat.mul_le_mul_left _ h2a_le).trans (Nat.div_mul_le_self _ _)
      calc ((Q₀ + 2 ^ 11 - 1) / 2 ^ 11) * 2 ^ a
          ≤ ((Q₀ - 1) / 2 ^ 11 + 1) * 2 ^ a := Nat.mul_le_mul_right _ hq_le
        _ = ((Q₀ - 1) / 2 ^ 11) * 2 ^ a + 2 ^ a := by ring
        _ ≤ (Q₀ - 1) + 2 ^ a := Nat.add_le_add_right hmul1 _
        _ = Q₀ + 2 ^ a - 1 := by omega
    have hprim3 : ∀ p, Nat.Prime p → 3 ≤ p → p < Qa a → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j :=
      fun p hp _ hpQ ↦ hprim p hp (lt_of_lt_of_le hpQ hQa_le_Q₀)
    have hprim3' : ∀ p, Nat.Prime p → 3 ≤ p → p < Qmin → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j :=
      fun p hp _ hpQ ↦ hprim p hp (lt_of_lt_of_le hpQ (hQmin_le_Qa.trans hQa_le_Q₀))
    have hda := apollonian_singularSeries_odd_decomp (Q₀ := Qa a) v₀ i (n : ℤ) hdesc hprim3
    have hdm := apollonian_singularSeries_odd_decomp (Q₀ := Qmin) v₀ i (n : ℤ) hdesc hprim3'
    let S6 : ℕ → ℂ := fun M ↦
      ∑ q' ∈ (Finset.Ico 1 M).filter (fun q ↦ Nat.Coprime q 6),
        apollonianLocalDensity0 v₀ i (n : ℤ) q'
    have hsub_eq : Sodd (Qa a) - Sodd Qmin =
        (S6 (Qa a) - S6 Qmin) +
          apollonianLocalDensity0 v₀ i (n : ℤ) 3 *
            (S6 ((Qa a + 2) / 3) - S6 ((Qmin + 2) / 3)) := by
      dsimp only [Sodd, S6]; rw [hda, hdm]; ring
    rw [hsub_eq]
    have h1 : ‖S6 (Qa a) - S6 Qmin‖ ≤ K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) :=
      hdiff6 n Qmin (Qa a) v₀ i hn (by omega) hQmin_le_Qa hdesc
        (fun p hp _ hpQ ↦ hprim p hp (lt_of_lt_of_le hpQ hQa_le_Q₀))
    have hQ3_le : (Qmin + 2) / 3 ≤ (Qa a + 2) / 3 := Nat.div_le_div_right (by omega)
    have h2 : ‖S6 ((Qa a + 2) / 3) - S6 ((Qmin + 2) / 3)‖ ≤
        K_6 * (n : ℝ) ^ ε / Real.sqrt (((Qmin + 2) / 3 : ℕ) : ℝ) :=
      hdiff6 n ((Qmin + 2) / 3) ((Qa a + 2) / 3) v₀ i hn (by omega) hQ3_le hdesc
        (fun p hp _ hpQ ↦ hprim p hp (lt_of_lt_of_le hpQ (by omega)))
    have hf3_le : ‖apollonianLocalDensity0 v₀ i (n : ℤ) 3‖ ≤ (3 : ℝ) := by
      have : NeZero (3 : ℕ) := ⟨by norm_num⟩
      have : Finite (varjuGammaBar 3) := finite_varjuGammaBar_of_neZero 3
      let : Fintype (varjuGammaBar 3) := Fintype.ofFinite _
      rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) (by norm_num)]
      have hcard_pos : (0 : ℝ) < (Fintype.card (varjuGammaBar 3) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := varjuGammaBar 3)
      calc ‖apollonianLocalDensity v₀ i (n : ℤ) 3‖
          = (1 / (Fintype.card (varjuGammaBar 3) : ℝ)) *
              ‖∑ g : varjuGammaBar 3, ramanujanSum 3 (apollonianSpinPhase v₀ i 3 g - (n : ℤ))‖ := by
            unfold apollonianLocalDensity localModularDensity
            rw [Finset.card_univ, norm_mul, norm_div, norm_one, Complex.norm_natCast]
        _ ≤ (1 / (Fintype.card (varjuGammaBar 3) : ℝ)) *
              ∑ _g : varjuGammaBar 3, (3 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ ↦
              (ramanujanSum_norm_le 3 _).trans (by exact_mod_cast Nat.totient_le 3))
        _ = (3 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp
    have hsqrt_rel : Real.sqrt (Qmin : ℝ) / Real.sqrt 3 ≤
        Real.sqrt (((Qmin + 2) / 3 : ℕ) : ℝ) := by
      rw [← Real.sqrt_div (by positivity : (0 : ℝ) ≤ (Qmin : ℝ))]
      refine Real.sqrt_le_sqrt ?_
      have h1 : Qmin ≤ 3 * ((Qmin + 2) / 3) := by omega
      have h1R : (Qmin : ℝ) ≤ 3 * (((Qmin + 2) / 3 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have h2' : ‖S6 ((Qa a + 2) / 3) - S6 ((Qmin + 2) / 3)‖ ≤
        Real.sqrt 3 * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) := by
      calc ‖S6 ((Qa a + 2) / 3) - S6 ((Qmin + 2) / 3)‖
          ≤ K_6 * (n : ℝ) ^ ε / Real.sqrt (((Qmin + 2) / 3 : ℕ) : ℝ) := h2
        _ ≤ K_6 * (n : ℝ) ^ ε / (Real.sqrt (Qmin : ℝ) / Real.sqrt 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_rel
        _ = Real.sqrt 3 * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) := by
            rw [div_div_eq_mul_div]; ring
    calc ‖(S6 (Qa a) - S6 Qmin) +
          apollonianLocalDensity0 v₀ i (n : ℤ) 3 *
            (S6 ((Qa a + 2) / 3) - S6 ((Qmin + 2) / 3))‖
        ≤ ‖S6 (Qa a) - S6 Qmin‖ +
          ‖apollonianLocalDensity0 v₀ i (n : ℤ) 3‖ *
            ‖S6 ((Qa a + 2) / 3) - S6 ((Qmin + 2) / 3)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) +
          3 * (Real.sqrt 3 * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ)) :=
          add_le_add h1 (mul_le_mul hf3_le h2' (norm_nonneg _) (by positivity))
      _ = (1 + 3 * Real.sqrt 3) * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) := by ring
  have herr_sum : -(K_tot * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ)) ≤
      ∑ a ∈ Finset.range 12, (f2 a * (Sodd (Qa a) - Sodd Qmin)).re := by
    have habs : |∑ a ∈ Finset.range 12, (f2 a * (Sodd (Qa a) - Sodd Qmin)).re| ≤
        K_tot * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) := by
      calc |∑ a ∈ Finset.range 12, (f2 a * (Sodd (Qa a) - Sodd Qmin)).re|
          ≤ ∑ a ∈ Finset.range 12, |(f2 a * (Sodd (Qa a) - Sodd Qmin)).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Finset.range 12, ‖f2 a * (Sodd (Qa a) - Sodd Qmin)‖ :=
            Finset.sum_le_sum fun a _ ↦ Complex.abs_re_le_norm _
        _ ≤ ∑ _a ∈ Finset.range 12,
              (2 ^ 11 : ℝ) *
                ((1 + 3 * Real.sqrt 3) * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ)) :=
            Finset.sum_le_sum fun a ha ↦ by
              rw [norm_mul]
              exact mul_le_mul (hf2_le_all a ha) (hdiff_odd a ha) (norm_nonneg _) (by positivity)
        _ = K_tot * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp only [K_tot]; ring
    exact (abs_le.mp habs).1
  have hmain_ge : -(12 * (2 ^ 11 : ℝ) * (Real.sqrt 3 * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ))) ≤
      (∑ a ∈ Finset.range 12, (f2 a).re) * (Sodd Qmin).re := by
    have h1 := mul_le_mul_of_nonneg_left hSmin_ge hf2_sum_nonneg
    have h2 : -(12 * (2 ^ 11 : ℝ) * (Real.sqrt 3 * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ))) ≤
        (∑ a ∈ Finset.range 12, (f2 a).re) *
          -(Real.sqrt 3 * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ)) := by
      have : (∑ a ∈ Finset.range 12, (f2 a).re) *
          (Real.sqrt 3 * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ)) ≤
          12 * (2 ^ 11 : ℝ) * (Real.sqrt 3 * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ)) :=
        mul_le_mul_of_nonneg_right hf2_sum_le (by positivity)
      linarith
    exact h2.trans h1
  have hsqrt_Qmin : Real.sqrt (Q₀ : ℝ) / Real.sqrt (2 ^ 11 : ℝ) ≤ Real.sqrt (Qmin : ℝ) := by
    rw [← Real.sqrt_div (by positivity : (0 : ℝ) ≤ (Q₀ : ℝ))]
    exact Real.sqrt_le_sqrt hQmin_ge_div
  have hcomb : (12 * (2 ^ 11 : ℝ) * (Real.sqrt 3 * K_6) + K_tot) * (n : ℝ) ^ ε /
        Real.sqrt (Qmin : ℝ) ≤ C_neg * (n : ℝ) ^ ε / Real.sqrt (Q₀ : ℝ) := by
    calc (12 * (2 ^ 11 : ℝ) * (Real.sqrt 3 * K_6) + K_tot) * (n : ℝ) ^ ε /
          Real.sqrt (Qmin : ℝ)
        ≤ (12 * (2 ^ 11 : ℝ) * (Real.sqrt 3 * K_6) + K_tot) * (n : ℝ) ^ ε /
          (Real.sqrt (Q₀ : ℝ) / Real.sqrt (2 ^ 11 : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_Qmin
      _ = C_neg * (n : ℝ) ^ ε / Real.sqrt (Q₀ : ℝ) := by
          dsimp only [C_neg]; rw [div_div_eq_mul_div]; ring
  have hsum_eq : 12 * (2 ^ 11 : ℝ) * (Real.sqrt 3 * K_6 * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ)) +
      K_tot * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) =
      (12 * (2 ^ 11 : ℝ) * (Real.sqrt 3 * K_6) + K_tot) * (n : ℝ) ^ ε / Real.sqrt (Qmin : ℝ) := by
    ring
  linarith

end Papers.arxiv_1205_4416
